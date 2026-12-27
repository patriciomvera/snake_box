import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 1026915284316102788) (lf 125358017388676) (lf 128108608659625)) (node (node (lf 92919001325701) (lf 139650862661696) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 14966989007) (lf 8389615707)) (node (lf 99516339658901) (lf 270245118056103956) (lf 1117015867454554264) (lf 3162395)) (node (lf 33537051025429) (lf 139101174472877) (lf 140202833862871) (lf 3244363))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 5436399685) (lf 16980484301)) (node (node (lf 113261375774854) (lf 136354475212896) (lf 113261375774854) (lf 113261375774854)) (lf 16040468655) (lf 15101206733) (lf 139104060407996)) (node (lf 47830433718279) (lf 12752183446) (lf 53332555817045) (lf 3309861)) (node (lf 8117414157133615890572) (lf 11732417495893935570990) (lf 123709890961569) (lf 3244383))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 468400752277372936) (lf 1794253) (lf 140203773452495)) (node (lf 1812127763) (lf 11215908654132681342992) (lf 50583239802948) (lf 140203706269886)) (node (lf 963853893275631750) (lf 12819325083) (lf 105180088500219139439820828) (lf 3244337)) (node (lf 10625756967207516176400) (lf 1581121) (lf 468429893160960036) (lf 3244399))) (node (node (node (lf 22541666164743) (lf 105565330604086) (lf 22541666164743) (lf 22541666164743)) (lf 12483674284) (lf 15906480325) (lf 811059)) (node (lf 46731190542357) (lf 12953460881) (lf 122060287959238) (lf 3244301)) (node (lf 972865490711117960) (lf 68723570810925) (lf 9298167940976811344076) (lf 3244351)) (node (lf 55528894308389) (lf 869299194305052832) (lf 130857454854310) (lf 117657408552976)))) (node (node (node (node (lf 1106053) (lf 1277980) (lf 1106053) (lf 1106053)) (lf 25841275035655) (lf 5302181895) (lf 16712016101)) (node (node (lf 756688309476966532) (lf 126458065109076) (lf 756688309476966532) (lf 756688309476966532)) (lf 3288719399) (lf 16040714383) (lf 8255135803)) (node (lf 117110136316053) (lf 1499191) (lf 8255152219) (lf 3293467)) (node (lf 51129505521685) (lf 139100905906333) (lf 1008928926708973774) (lf 3211601))) (node (node (node (lf 11074084997) (lf 1572928) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 5436383241) (lf 1957999)) (node (node (lf 2951695242168969052172) (lf 136354743648356) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12819226767) (lf 5839167571) (lf 69827243532351)) (node (lf 10256632912558071889926) (lf 4228358203) (lf 51133398294557) (lf 3227943)) (node (lf 53328528777241) (lf 11732696719620923899950) (lf 1013431976714698912) (lf 3342687))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (lf 1044931881915957412) (lf 5436448837) (lf 15906709713)) (node (lf 10134659219) (lf 106114751783057) (lf 990910679573102740) (lf 3219847)) (node (lf 18143619768329) (lf 35738222026781) (lf 139103322218715) (lf 3162419)) (node (lf 106113677893777) (lf 35738221944865) (lf 61029942616135) (lf 3252619))) (node (node (node (lf 1140924421) (lf 125356540198966) (lf 1140924421) (lf 1140924421)) (lf 3288702989) (lf 1695823) (lf 2040037)) (node (lf 29139004465157) (lf 3959873587) (lf 122060220711062) (lf 3178773)) (node (lf 1270064576834273307) (lf 95509714830349899919622172) (lf 69825498701915) (lf 3350935)) (node (lf 55528894275589) (lf 5704884293) (lf 1908841) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (lf 56627600613383) (lf 56630687948871) (lf 1941613)) (node (node (lf 9887797121271134814221) (lf 123159664394326) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 3154436111) (lf 6510223437) (lf 68727732019261)) (node (lf 7822122132367603810436) (lf 34638307581975) (lf 6376087579) (lf 3244321)) (node (lf 3394471143134332141580) (lf 1564735) (lf 53332690051105) (lf 3227987))) (node (node (node (lf 11074183301) (lf 1867876) (lf 11074183301) (lf 11074183301)) (lf 1035927981531652230) (lf 57179302821896) (lf 1648386740300070990)) (node (node (lf 7674566190327676371080) (lf 139653412798566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622121) (lf 5839151123) (lf 69827176415294)) (node (lf 100615582834835) (lf 4228341811) (lf 53332555767837) (lf 3162411)) (node (lf 35736342700049) (lf 106115691372719) (lf 194620404039779) (lf 3342691))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (lf 1044931881915941000) (lf 7315497029) (lf 1071986469257216176)) (node (lf 15944596496403) (lf 97318390276241) (lf 52232641372183) (lf 3293443)) (node (lf 17593863946248) (lf 68723570860061) (lf 123709890928845) (lf 3309875)) (node (lf 123705863905425) (lf 35738289045536) (lf 61029808136231) (lf 3342715))) (node (node (node (lf 22541666230281) (lf 139650191573046) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 6375989319) (lf 2072789)) (node (lf 83417800140907063963435012) (lf 1482805) (lf 123709622509721) (lf 3293461)) (node (lf 120409073885339) (lf 106115557187741) (lf 69825364451415) (lf 3342661)) (node (lf 99517413531813) (lf 5704818693) (lf 8121032807) (lf 1245208)))) (node (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (lf 10847144907794660253702) (lf 118211393151111) (lf 1639378441399271468)) (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 4058562945784431820814) (lf 12396644407632502292496) (lf 68727664902204)) (node (lf 1237015) (lf 34088551759894) (lf 14832853147) (lf 3178789)) (node (lf 8117288054694580748428) (lf 69823350956087) (lf 53332622934048) (lf 3277149))) (node (node (node (lf 1543577607) (lf 2080894) (lf 1543577607) (lf 1543577607)) (lf 26940786663433) (lf 745549) (lf 16040911055)) (node (lf 1204243) (lf 26941055115281) (lf 51132995625029) (lf 17114710238)) (node (lf 118209782161559) (lf 8254873627) (lf 68725718556749) (lf 3309867)) (node (lf 10625612834976674545680) (lf 140200551833775) (lf 55531981545509) (lf 3309933))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 163831125229612) (lf 14832771277) (lf 1007715)) (node (lf 46731190509587) (lf 11879686289) (lf 51682885550102) (lf 3178761)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 123709890863261) (lf 3309885)) (node (lf 1351717) (lf 106115691323553) (lf 495453140528185382) (lf 92368640737296))) (node (node (node (lf 79790579942186610048679940) (lf 125357211287616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 6375989263) (lf 1745077)) (node (lf 99516071190675) (lf 33538661720085) (lf 136904298930329) (lf 3227927)) (node (lf 119859250954395) (lf 106115557138605) (lf 12913288357382577635406) (lf 3293511)) (node (lf 125906229469349) (lf 11953940565911115702276) (lf 66527500738601) (lf 105563317338136))))) (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 1026919682631049348) (lf 1630279) (lf 16712016103)) (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 14966972615) (lf 8389615675)) (node (lf 117108525703317) (lf 32988905898004) (lf 1794139) (lf 3195163)) (node (lf 51129237069845) (lf 139101174472861) (lf 140202833862863) (lf 3260747))) (node (node (node (lf 2508919334607006007301) (lf 1376296) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 100616656707719) (lf 7047012421) (lf 16980484269)) (node (node (lf 44533509529617) (lf 138553498501216) (lf 44533509529617) (lf 44533509529617)) (lf 12819226791) (lf 123709085556881) (lf 2089087)) (node (lf 47832447000599) (lf 12282282134) (lf 68725987057755) (lf 3326245)) (node (lf 1318945) (lf 96114251527134608856891438) (lf 1013431976714764496) (lf 3277151))) (node (node (node (lf 4764917767) (lf 123156577386536) (lf 4764917767) (lf 4764917767)) (lf 468400752277356552) (lf 1794255) (lf 140203773452463)) (node (lf 3422740499) (lf 106114751783081) (lf 50583239802900) (lf 3162371)) (node (lf 1253401) (lf 104466222637210) (lf 105181121531399715726917660) (lf 3260721)) (node (lf 88521223381137) (lf 35738356260913) (lf 486445941139210276) (lf 3285391))) (node (node (node (lf 1677795335) (lf 116560447045686) (lf 1677795335) (lf 1677795335)) (lf 1417261) (lf 13758931085) (lf 679987)) (node (lf 29138736029701) (lf 3691421747) (lf 999917878962077846) (lf 3260685)) (node (lf 1269787) (lf 68723570810909) (lf 9298154428528259072156) (lf 3277119)) (node (lf 55528088969221) (lf 106115624206496) (lf 1071984270166769830) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 6912925767) (lf 15638241449)) (node (node (lf 756688309946753158) (lf 136353669906516) (lf 756688309946753158) (lf 756688309946753158)) (lf 4228259887) (lf 1712209) (lf 13946306041455445753914)) (node (lf 99516339626117) (lf 34638307680295) (lf 6241869851) (lf 3326235)) (node (lf 51131384602653) (lf 7084401006900703232156) (lf 1144037465621479630) (lf 3293521))) (node (node (node (lf 13221568645) (lf 1736788) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 7046995977) (lf 69826438291535)) (node (node (lf 2951695242168969052168) (lf 138553766936676) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16040583343) (lf 6107603027) (lf 69826438225983)) (node (lf 10256777027746147745798) (lf 4094124083) (lf 68725718605853) (lf 3260711)) (node (lf 35736342732817) (lf 11732696719070832541742) (lf 1013431976446263456) (lf 3162467))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 6241787981) (lf 15906513073)) (node (lf 10403111059) (lf 12953460911) (lf 1761367) (lf 3227907)) (node (lf 18143619751945) (lf 68723839311931) (lf 123709890977949) (lf 3195187)) (node (lf 123705863938193) (lf 292768064666468384) (lf 61029808365639) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 126456051843126) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 5436465223) (lf 2040021)) (node (lf 46731190509573) (lf 3691405331) (lf 123709622509781) (lf 3195157)) (node (lf 1270064576834265106) (lf 95509714816837451367415836) (lf 53332690001999) (lf 3178821)) (node (lf 10773132750418941878276) (lf 6778626117) (lf 66527500755045) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 56630687883271) (lf 68726792429645)) (node (node (lf 9887797121271134789636) (lf 125358687682646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449468967) (lf 5436448785) (lf 68727731888189)) (node (lf 7822230220957885309074) (lf 34088551858214) (lf 8255135771) (lf 3277089)) (node (lf 103914654638235) (lf 35738356244535) (lf 53332689952801) (lf 3277139))) (node (node (node (lf 13221798021) (lf 1884262) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 57179973926920) (lf 1648378493358686254)) (node (node (lf 7674638256168252850316) (lf 139654620758136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 6107586579) (lf 69826371108926)) (node (lf 118207768879251) (lf 4228341787) (lf 68725987057741) (lf 3195179)) (node (lf 53328528744465) (lf 140200686117047) (lf 1876069) (lf 3178861))) (node (node (node (lf 13355835527) (lf 117659824472116) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 7315628109) (lf 130857723101360)) (node (lf 29138736029715) (lf 11879686313) (lf 51682885648454) (lf 3318163)) (node (lf 17593863929864) (lf 35738221977645) (lf 139103322218709) (lf 3178813)) (node (lf 123708011454617) (lf 35738154827808) (lf 495453140528414790) (lf 83572547584016))) (node (node (node (lf 1677860873) (lf 116561118134336) (lf 1677860873) (lf 1677860873)) (lf 7315365933) (lf 7449731143) (lf 2072757)) (node (lf 83418980732527781374738436) (lf 33538661834789) (lf 136903762043033) (lf 3326229)) (node (lf 120409073868947) (lf 139101174472891) (lf 69825364418639) (lf 3162439)) (node (lf 95119098552453) (lf 6778560517) (lf 66527500754985) (lf 92369177608216)))) (node (node (node (node (lf 4630618117) (lf 126454307012636) (lf 4630618117) (lf 4630618117)) (lf 10847144912192706764806) (lf 127008023044231) (lf 16980484325)) (node (node (lf 918828892453732493) (lf 139652339056726) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702695) (lf 15101206735) (lf 68727664771132)) (node (lf 30238247673875) (lf 105015642742935) (lf 14967070875) (lf 3195173)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 53332622835744) (lf 3293533))) (node (node (node (lf 2617319431) (lf 98967321215016) (lf 2617319431) (lf 2617319431)) (lf 26940786647049) (lf 745551) (lf 16040911023)) (node (lf 1543675923) (lf 35737416605713) (lf 51132995624981) (lf 17114710206)) (node (lf 118209782145171) (lf 4501284810151336230938) (lf 51132995575837) (lf 3326251)) (node (lf 10625756950164750401552) (lf 864796144299327662) (lf 59930162274341) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 136351522422836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 15906513101) (lf 1007699)) (node (lf 46732801122323) (lf 106114751733905) (lf 122610110881991) (lf 3211529)) (node (lf 972865490711134356) (lf 68723839311917) (lf 139103322218653) (lf 3326269)) (node (lf 29140078370853) (lf 869299194305052832) (lf 128108608413863) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 126456722931776) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 7449731087) (lf 2039929)) (node (lf 117108257235091) (lf 32988906012708) (lf 1117015867454570708) (lf 3277079)) (node (lf 119859250946194) (lf 106115557138589) (lf 123710025195735) (lf 3342663)) (node (lf 125905424130181) (lf 117111747289221) (lf 7047258153) (lf 116558433779736))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 1368103) (lf 5839118407) (lf 15638257833)) (node (node (lf 684626317392527492) (lf 123159530176596) (lf 684626317392527492) (lf 684626317392527492)) (lf 8707709976289488437388) (lf 16040714439) (lf 8523833435)) (node (lf 99516071190661) (lf 12148056213) (lf 6376104027) (lf 3244315)) (node (lf 51131384569883) (lf 103915996946589) (lf 140202699612375) (lf 3293515))) (node (node (node (lf 9463472261) (lf 1474612) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 4765294601) (lf 15906480301)) (node (node (lf 2951623176328392572936) (lf 139653010145376) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11745419407) (lf 14027432081) (lf 69827243663455)) (node (lf 47832446984211) (lf 104465886920854) (lf 53332555816989) (lf 3162407)) (node (lf 18143888220177) (lf 11732696719620923932726) (lf 8302034753247350751392) (lf 3293535))) (node (node (node (lf 4765048839) (lf 125355600674856) (lf 4765048839) (lf 4765048839)) (lf 97318121808009) (lf 14631420108) (lf 16040960209)) (node (lf 5570224147) (lf 97318524493969) (lf 46734747664404) (lf 3187075)) (node (lf 18143619768341) (lf 1548349) (lf 105181121517887267174711324) (lf 3309873)) (node (lf 106113677893785) (lf 35738356260897) (lf 1062977070777794724) (lf 3309935))) (node (node (node (lf 2751537159) (lf 117659958689846) (lf 2751537159) (lf 2751537159)) (lf 3288703013) (lf 15906611405) (lf 67076786634802)) (node (lf 46730922074117) (lf 3959857203) (lf 122060287959190) (lf 3211535)) (node (lf 1270046982634954770) (lf 68723570745373) (lf 1826911) (lf 3309887)) (node (lf 29140078338053) (lf 106115489988768) (lf 127558852591782) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 30239321546759) (lf 5839052807) (lf 16712016041)) (node (node (lf 756688309946753156) (lf 138552693194836) (lf 756688309946753156) (lf 756688309946753156)) (lf 7449485359) (lf 6510223439) (lf 2072701)) (node (lf 117108525670533) (lf 34638307680279) (lf 6376087635) (lf 3178785)) (node (lf 51131384569877) (lf 9298023808194401697964) (lf 1843297) (lf 3342673))) (node (node (node (lf 11074117765) (lf 1753174) (lf 11074117765) (lf 11074117765)) (lf 819750800968704134) (lf 57179973926980) (lf 69826438291503)) (node (node (lf 114910844559501) (lf 139653278580836) (lf 114910844559501) (lf 114910844559501)) (lf 16040452239) (lf 5704933395) (lf 69827176546398)) (node (lf 10256777044238889312262) (lf 4094124059) (lf 53332555767885) (lf 3309863)) (node (lf 53328528777233) (lf 106115691405495) (lf 1013430876934635680) (lf 3228003))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 1044928033423917192) (lf 7315529805) (lf 130857723298000)) (node (lf 84672462880915) (lf 11879702673) (lf 52232641470487) (lf 3252619)) (node (lf 17593863946260) (lf 33539064504349) (lf 121510733455517) (lf 3227955)) (node (lf 123708011454621) (lf 35738289143856) (lf 61029808365607) (lf 3219847))) (node (node (node (lf 1677795333) (lf 136351656640566) (lf 1677795333) (lf 1677795333)) (lf 4094009381) (lf 6376005711) (lf 2039989)) (node (lf 46732801187861) (lf 3959840787) (lf 119311441764505) (lf 3227925)) (node (lf 102814874558611) (lf 95509714830349899516968988) (lf 69825498701911) (lf 3227973)) (node (lf 10773348923201055662084) (lf 5167947781) (lf 7047274597) (lf 139647641436176)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 56628540137479) (lf 12027736550504854511622) (lf 68726792429613)) (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 53331750395921) (lf 68726792364093)) (node (lf 7822230220957683957892) (lf 34088551858198) (lf 4501428942933745877018) (lf 3293473)) (node (lf 103914386137229) (lf 69823350956091) (lf 53332555735073) (lf 3178845))) (node (node (node (lf 7231862348606289805445) (lf 2031736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 57179973910536) (lf 1648386740299874350)) (node (node (lf 7674638256168252850312) (lf 139654889193596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 12470404365078758055954) (lf 572024230268092478)) (node (lf 100615582834823) (lf 8254906427) (lf 53332555702301) (lf 3244331)) (node (lf 53330676293657) (lf 140200686117039) (lf 59930162520133) (lf 3195245))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 6241755149) (lf 130857454665904)) (node (lf 46730922074131) (lf 106114751766673) (lf 51682885648406) (lf 3326211)) (node (lf 119307280490633) (lf 35738221977629) (lf 123709890928797) (lf 3244349)) (node (lf 123708011454609) (lf 106115691421873) (lf 495453140528414758) (lf 85771570872336))) (node (node (node (lf 2751602697) (lf 117660629778496) (lf 2751602697) (lf 2751602697)) (lf 11879686309) (lf 5302181903) (lf 1876181)) (node (lf 83418980840616371454885892) (lf 33538661834773) (lf 123709622493337) (lf 3162391)) (node (lf 102265051635858) (lf 103916399665309) (lf 12913153249393756520526) (lf 3211591)) (node (lf 125905692598437) (lf 55531042086981) (lf 7047274537) (lf 98966247473176)))) (node (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 10847144912193109417990) (lf 117661570228358) (lf 15906676941)) (node (node (lf 1216014783430647814) (lf 125359358771296) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819243183) (lf 123709085573265) (lf 563017030879117372)) (node (lf 47830433718291) (lf 104465886920854) (lf 122060556427418) (lf 3227941)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 53332488618016) (lf 3342685))) (node (node (node (lf 4764803079) (lf 100066832859176) (lf 4764803079) (lf 4764803079)) (lf 468400752277372964) (lf 181425459019852) (lf 17114718415)) (node (lf 3422724115) (lf 35737416572945) (lf 46734814781461) (lf 17114579134)) (node (lf 118209782145159) (lf 12819341499) (lf 68725718556701) (lf 3178801)) (node (lf 10625756967207516209176) (lf 1144019871287689390) (lf 486445941139456068) (lf 3162479))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 14027432077) (lf 1007667)) (node (lf 15944596496389) (lf 12953460905) (lf 119311441649815) (lf 3178765)) (node (lf 972861642219094152) (lf 68723839311901) (lf 121510330736797) (lf 3162431)) (node (lf 55528357437477) (lf 106115624304816) (lf 131407143297191) (lf 105562780467216))) (node (node (node (lf 92919001325703) (lf 136352327729216) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 4058707078566841466894) (lf 16712007896)) (node (lf 99516339626131) (lf 32988906012692) (lf 1008925627905638552) (lf 3293463)) (node (lf 1286173) (lf 139101174472885) (lf 140202833862875) (lf 3162443)) (node (lf 99517413499013) (lf 125358554316997) (lf 8121032745) (lf 117657945423896))))) (node (node (node (node (node (lf 141838207991812) (lf 139648178307096) (lf 141838207991812) (lf 141838207991812)) (lf 30239724216359) (lf 6912860231) (lf 136904835915945)) (node (node (lf 756683911430455428) (lf 125358553464916) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 13893165199) (lf 8523833403)) (node (lf 117108257235077) (lf 103366241058964) (lf 6241869907) (lf 3277083)) (node (lf 33537319477269) (lf 139100905971869) (lf 140202699579599) (lf 3342667))) (node (node (node (lf 10000343173) (lf 1490998) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 5436399625) (lf 1135037413527748780)) (node (node (lf 2951695233922430500872) (lf 126459138850916) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040452263) (lf 15101206673) (lf 69827243663423)) (node (lf 47832446984199) (lf 1531963) (lf 68725718605909) (lf 3211559)) (node (lf 35736342732825) (lf 11732696719620923932718) (lf 1013431976714764448) (lf 3318163))) (node (node (node (lf 9597689991) (lf 126455112319016) (lf 9597689991) (lf 9597689991)) (lf 792726454291169416) (lf 1679437) (lf 16040927441)) (node (lf 3025491222364862709779) (lf 11879702697) (lf 50583239688212) (lf 3195139)) (node (lf 13745439023113) (lf 35738222026805) (lf 123709890978005) (lf 3326257)) (node (lf 123705863938201) (lf 35738356162593) (lf 1892455) (lf 3342703))) (node (node (node (lf 13745036271621) (lf 123157516910646) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 15906480269) (lf 2072825)) (node (lf 46732801155093) (lf 3557187603) (lf 118761685827734) (lf 3244303)) (node (lf 1270064574820999186) (lf 95507501207548606221221916) (lf 53332690034775) (lf 3326271)) (node (lf 55528894341157) (lf 1613893) (lf 130857387475110) (lf 126453501706256)))) (node (node (node (node (lf 9798992004) (lf 100066027552796) (lf 9798992004) (lf 9798992004)) (lf 56628540153895) (lf 6912794631) (lf 1117020816129425576)) (node (node (lf 9887797121270329483268) (lf 139652204838996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 53331750412305) (lf 68727732019293)) (node (lf 117110136348821) (lf 30239992635415) (lf 8255168603) (lf 3211553)) (node (lf 2213753419977885646860) (lf 9298010295745849426076) (lf 53332690051153) (lf 3162451))) (node (node (node (lf 13221601413) (lf 1835104) (lf 13221601413) (lf 13221601413)) (lf 1035923583082487942) (lf 43985163288584) (lf 69826438094895)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 6107619411) (lf 69827176546366)) (node (lf 10256777044238822162438) (lf 8254890043) (lf 68725987057749) (lf 3326247)) (node (lf 53330676293661) (lf 140200686117051) (lf 6913040483) (lf 3309923))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957384) (lf 6241755205) (lf 130857723297968)) (node (lf 1220629) (lf 106114751766697) (lf 47834326425623) (lf 3260675)) (node (lf 13745371906056) (lf 68723570860085) (lf 139103053766813) (lf 3277107)) (node (lf 106113677861009) (lf 35738289143840) (lf 56631493189671) (lf 3309947))) (node (node (node (lf 2751537157) (lf 138550679928886) (lf 2751537157) (lf 2751537157)) (lf 3020201997) (lf 7449747535) (lf 2072805)) (node (lf 46732801122309) (lf 11289668611578937106450) (lf 136904298930391) (lf 3277077)) (node (lf 120407060603027) (lf 106115557187765) (lf 69825498701903) (lf 3293509)) (node (lf 10773348927599370608644) (lf 6778691653) (lf 57731273498665) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 10846928735012546469894) (lf 127008023109831) (lf 1639370194458083372)) (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 6510223377) (lf 68727664902236)) (node (lf 7822230220957885309060) (lf 30239925518358) (lf 14967087323) (lf 3326241)) (node (lf 6936696433977169445004) (lf 35738356211759) (lf 53332622934096) (lf 3244381))) (node (node (node (lf 1105927) (lf 2064508) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 647245) (lf 17114718439)) (node (lf 7674638256168252833928) (lf 35737416605737) (lf 1744981) (lf 140203773386943)) (node (lf 118207768879239) (lf 3959840795) (lf 68725987057693) (lf 3260715)) (node (lf 53330676293649) (lf 140200551866551) (lf 59930162520101) (lf 3244397))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 483375) (lf 14027432133) (lf 129757943038128)) (node (lf 29139004465171) (lf 12953460909) (lf 47834259308566) (lf 3350935)) (node (lf 720660063086346376) (lf 68723839311925) (lf 139103322218701) (lf 3277117)) (node (lf 864779649611399312) (lf 106115691421857) (lf 468430992672604198) (lf 1179664))) (node (node (node (lf 2751668233) (lf 123158187999296) (lf 2751668233) (lf 2751668233)) (lf 12685025453) (lf 7449862223) (lf 1876149)) (node (lf 86321931657363) (lf 29140480991253) (lf 136903762026649) (lf 3211543)) (node (lf 119857237680274) (lf 139100906021021) (lf 12913288357932669026382) (lf 3227975)) (node (lf 99517145063557) (lf 55531042021381) (lf 8121032805) (lf 100065759117336)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 126457663250566) (lf 15906676909)) (node (node (lf 113809185431687) (lf 126458870415456) (lf 113809185431687) (lf 113809185431687)) (lf 11879702671) (lf 14027448465) (lf 68726725247036)) (node (lf 30238247673863) (lf 12752183462) (lf 1810525) (lf 3260709)) (node (lf 8117414155484147122316) (lf 69823216672815) (lf 123710025179297) (lf 3211615))) (node (node (node (lf 1543626759) (lf 105564391079976) (lf 1543626759) (lf 1543626759)) (lf 468396903785332744) (lf 1695949) (lf 17114718383)) (node (lf 5570207763) (lf 11215841098488869093392) (lf 51132995510293) (lf 140203706269886)) (node (lf 819738705199775878) (lf 12685107355) (lf 68725718491165) (lf 3211569)) (node (lf 10625756967207516209168) (lf 1144019321196298414) (lf 486445941139456036) (lf 3211631))) (node (node (node (lf 22541129293831) (lf 139650057355316) (lf 22541129293831) (lf 22541129293831)) (lf 1532079) (lf 14832738501) (lf 811091)) (node (lf 29139004497941) (lf 11879653521) (lf 122609976533143) (lf 3195149)) (node (lf 972865490711134344) (lf 33538661785629) (lf 139103053652125) (lf 3211583)) (node (lf 29139809902597) (lf 106115624304800) (lf 130857454854342) (lf 116557896908816))) (node (node (node (lf 84122371432581) (lf 138551351017536) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 14027448519) (lf 8523849851)) (node (lf 86321931657349) (lf 29140413874196) (lf 1117012018962530456) (lf 3326231)) (node (lf 18143888236565) (lf 106115557073053) (lf 123710025162959) (lf 3195211)) (node (lf 1026919682631073957) (lf 116561924366468) (lf 15638257893) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a45bc40b09a5 0xc1a45cc4110ad6 0x7f608581fd070a 0x22ee08581f7060d) (w 0x135245ec67f0d61 0x9f40cb48bf8952 0x196c26048c184f6 0xed413048c38d2e)) (q (w 0x196c35843af875e 0x231e07382fc918b 0x161c27048c985c6 0x233620584d89197) (w 0xee435d82a70649 0x1a841bb838904c2 0xe7c1038312919f 0x1c6439a81ed04b2))) (q (q (w 0x1b0c36586c50d9a 0xcfc0bd48d1800e 0xc52469c1990342 0x198c26a48d58cba) (w 0x2366171831491af 0x3a46dc4a90985 0xbf246ec0f9020a 0x1f0c39548df81be)) (q (w 0x23862d785d28e57 0x20ba471c7cd0efd 0x21dc0af88e583a6 0x239c0e9882891cf) (w 0x197c2e048e782be 0x144c19c816a91d3 0x144e32d86ac8673 0xe6435848eb89a6)))) (q (q (q (w 0x1c0e3e6870291db 0x71440448ef8f3e 0x4a2479c82911e3 0x40441248f58dee) (w 0x23e637b812a91ef 0xc4a47dc2cf04c1 0xf9247ec2950522 0xb8c17f48ff85ba)) (q (w 0x240e30d86a09203 0x222a369c6d30df9 0x1e1237ec6670ce2 0x96421e87390f4e) (w 0x19cc333885a9117 0x11d423d88ea90b7 0x11ee16e83dc88eb 0xc82475c1f1060d))) (q (q (w 0x1b5c39d49058722 0x19842e0473b84b2 0x24261c883d0920f 0x111237cc7c90df1) (w 0x1bfa2a6c54d0aba 0x242e09486ff8dae 0x1a82486c27504c1 0x24462af890f8c42)) (q (w 0x982489c21f0639 0x74c4274915876e 0x71443b491790aa 0x71c4174919838e) (w 0x247630886a09237 0x1ac248fc4a90989 0x155c2d149218d0a 0x24962a784449247))))) (q (q (q (q (w 0x962493c6630989 0xa8c1df47398e72 0x5bc28e4929867a 0x4dc099800e82df) (w 0x3a496c82d1257 0xf92497c1350262 0x1a6a498c1c50706 0xbf2499c53706c6)) (q (w 0x784181493585c6 0x41c07d800e926f 0x24ee33f869a9273 0xc4a49ec39907a1) (w 0xa6c1ed493f8732 0x3dc00749418546 0x24ea4a2c0ff1287 0x3fc0b0494786ae))) (q (q (w 0x252e33182fc9293 0x253621e88e30f7d 0x1d43e9494f8c66 0x254e3e486ca92a3) (w 0x1e024aac1e10479 0x254e21e800712a6 0x1c36386c911e9 0x23d617182fa8d93)) (q (w 0x134a4abc6590b7d 0xb8c18949598ada 0xddc1c4826092b7 0x25762af892486ef) (w 0x1b524afc1e10b81 0x197c2de46d58dae 0x1aba4b0c4c10daf 0x12a426949638c66)))) (q (q (q (w 0x259e1cc895a92cb 0x25a629880ed0985 0xf7a4b5c6210889 0x19b4412496d875a) (w 0x25c61f7887892df 0xf824b9c39112b5 0x18942224975868a 0x25de32a864f08fe)) (q (w 0x25e632a82790c99 0x136e33e84db0d71 0x25ee32689790c4d 0x1ae44bec4830839) (w 0x2606335882a92ff 0x13624c1c35707a5 0x5424c2c56d0246 0x17ec11f49878232))) (q (q (w 0x262e1f784c09313 0x1a5a4c6c0e11019 0xd5c34d498f8cfe 0x264e33f852f1323) (w 0x1b3439ac73504b1 0x131a4cac0070d96 0x14bc073899787de 0x1b3436580069333)) (q (w 0x1b364cc88308d97 0x130a4cdc96f0cd2 0x266c3f8499d8cc6 0xa6c1ee499b9302) (w 0xb5c130499f8546 0x26764ce82fe9343 0x268e03b85fb0861 0x25624d2c3ef0861)))))) (q (q (q (q (q (w 0xfbc42b49a78952 0x26ae39d87c69353 0x1a5a4d6c3ef10d1 0x1dc12049af88a2) (w 0x26ce1c886ae9363 0x16724dac0e71201 0x197417e49b7892e 0x26441ab80e71373)) (q (w 0x26ee33083129323 0x26f6261865b0d2d 0x10c24dfc6590b79 0x1e0421e49c180ee) (w 0xdbe1b782608f03 0xdd61c2837504c1 0x13044e1c65b0d35 0x271e12e83ba938b))) (q (q (w 0x19324e4c531098d 0x249c17f49cb88b2 0x273e07382fe939b 0x1f624c6c0e71319) (w 0x131a3ecc07700e6 0x197435849d181c2 0x275629684c093a7 0x1b0e36286c3000d)) (q (w 0x199c41b46c5823e 0x130a4cdc99b13af 0x14c42cc49d98a62 0x277609184d693b7) (w 0x15942cc49df8952 0x278e08f815093c3 0x26aa4f2c531101d 0x1ac414b8633072a)))) (q (q (q (w 0x1b40a949e78d5a 0x27ae171831693d3 0xc5a4c4c1e11311 0x5424f6c4d70cc6) (w 0x38c0a949ef80ee 0x27ce04b80b293e3 0xbf44fac65d0d35 0x1c063e5870093ef)) (q (w 0x2ca4fcc12313d9 0x1dc0a949fb85b2 0x24de49b881893fb 0x20fa4ffc0771311) (w 0x1862500c861044a 0x1fc0584a038f66 0x5b60b683bc940b 0xc5a503c11902ad))) (q (q (w 0x3b417e4a098232 0x283649d88389417 0x18ca476c8ed1051 0x238c3cf4a0f9356) (w 0x15e62bc88e3887a 0x2812508c2a5015d 0xcfc1c64a05812a 0x285615e83d29427)) (q (w 0x134a50bc3631021 0xde41b74a198cb6 0x10fc23f897a86df 0x19f433484f3083a) (w 0x266c2ee85db00b2 0x20ba4cdc9d70d1a 0x136c4bf4a1b8b02 0x20e42ee85db00b2))))) (q (q (q (q (w 0x176e1f384c889b7 0x177617f86610b7d 0x193a4bfc53d11b5 0x28250ec65508b6) (w 0x197c2e94a1f854a 0xb241b74a2189ae 0x203a511c3e307be 0xb541d74a2581c2)) (q (w 0xdec513c3df07ca 0x28ae16583e29453 0x982516c53d0985 0x502517c3ad0762) (w 0x1382518c00b0012 0xdc41304a338afe 0x28d61f183df04ee 0x131251bc57b09c1))) (q (q (w 0xc1a51cc3ef11d2 0x1af213ac3e504ea 0x28f61d98a3b8b02 0x167e274859f09cd) (w 0xdc61b8837f04c1 0x131251fc2d707c9 0x7341f24a4192e2 0x15c02c83229487)) (q (w 0x18ac316888a948b 0x292632f85d6948f 0x57a525c6030cf9 0xec41b84a4d8096) (w 0x25b2527c3e307ca 0xb5c165826106e2 0xb2c1b7496d949e 0x28fe1bc8a3e94a3)))) (q (q (q (w 0x16aa529c49b0b55 0x16b252ac49b0afe 0x169a52bc4a10ab2 0xc8a52cc57b0a96) (w 0x9c0ad4a5b8232 0x13e45254a5d82be 0xeb41d889a094bf 0xc7a4d0c3df07ca)) (q (w 0x292426b4a618452 0x299629e893a94c7 0x982533c4030bad 0xecc18f4a69875a) (w 0x29b627584e494d7 0x29be0138029060d 0x135a538c4f102bd 0xa744864a738816))) (q (q (w 0x29d61d78a2a921b 0x1aea53bc6370d71 0x116c2d64a798542 0x1b5636a800688b7) (w 0xb2c1f182ab0ca5 0x29f603a843494f7 0x29fe1a2839107bd 0xdba540c22b0645)) (q (w 0x2a0e1f283e30762 0x2452542c40b0bb1 0xa8c19149158772 0x16bc2ea4a878642) (w 0x2a2e14d831c9513 0x175a546c9150641 0x2a462058a8f8b5e 0x442549c3b30641))))))) (q (q (q (q (q (q (w 0x28aa54ac00d0012 0xe041b982610762 0xe041b982609457 0x2a660768a2c952f) (w 0x2a6e12d825f071d 0xf8a53cca79152d 0x1aba545c3b11516 0xd744074a9d8cfe)) (q (w 0x29444d04a9f90de 0xfbc4554a519506 0xb413e82009507 0x1460288a1e8403) (w 0x2a4213ec1c31409 0x15cc23a4a058bda 0x1b46368800688eb 0x1a363c6c7000d))) (q (q (w 0x1cc412c40078d9e 0x1cc639982588d9f 0xbba12cc73704b1 0x1d3c17747338e9a) (w 0x1d2e3a582ee8e6f 0xbba3a6c75105dd 0x1df421e42ef8e92 0x1d3e3bf843c8e93)) (q (w 0x10f23a8c7830879 0x1e1c21e477d8f0a 0x1dfe3c884b4887b 0x12d23c1c7930969) (w 0x1eb42d844b58f1e 0x1e1e3d885b08f0b 0x16c23c7c7af0b61 0x1f4434545b18f56)))) (q (q (q (w 0x1a2e3e7868a8f23 0x1bd23aec7cb0eb9 0x1f2c39246f58f96 0x1dce3e587728e4b) (w 0x1b3a3c9c7cb0f79 0x1f2c17746cf8f96 0x1d263e5874885df 0x16c225ac7cb0969)) (q (w 0x1f3436f45b18f96 0x1bae3e686ea8dbf 0x1ed238dc7cd0e35 0x1f3436347ab8f9a) (w 0x1cc63e687308d8f 0x1d3a3a5c7cd0e95 0x1f24376474f8f9a 0x1c763e4871c8ddb))) (q (q (w 0x1db2394c7c90e51 0x1f243bb476d8f92 0x1cce3e487328eef 0x1e123bfc7c90efd) (w 0x1f0c38f47858f92 0x1b8e3e186e28e3f 0x1a3a1c7c30e85 0x1f0c12c40078f86)) (q (w 0x1d463e1875084b3 0x1c22378c7a70de1 0x1e9c38a47098f4e 0x1dbe3d3876e8e2b) (w 0x1e2a3bcc7a70ef1 0x1e9c3cd478b8f4e 0x1e963d387a48f37 0x1df2368c7a70da1))))) (q (q (q (q (w 0x1da43b3477d8f4e 0x1c8e3b487228ecf 0x1cba385c7690e15 0x1da4379472f8ed2) (w 0x1d6e3b4875a8de7 0x1d1a38bc7690e2d 0xf5453c47478ed2 0x1da633082fe87ab)) (q (w 0x11122eec1e10bb9 0x7842e147a78c7a 0x78448382fa8f5b 0x1ec62c184448f5f) (w 0x1ed61aa8357103d 0x1ef617382e51329 0x1f0e18182fd03be 0x1ec23e4c2250bc9))) (q (q (w 0xd541e947b18afa 0x1f36083800e8f97 0x170413584511115 0xaac1dd47cf8b7e) (w 0x1b2a3e8c6b90d7a 0x13642588a1f881a 0xfbc4564a7989aa 0x2a862fb88ac9523)) (q (w 0x21a2551c5f71061 0x126c2d14aa58bee 0x215a554c583154f 0x8942f04aab8bee) (w 0xed41f14aad8c6e 0xf5654b83d5076b 0xf7c16482d514d1 0xec41f142d587ca)))) (q (q (q (w 0xb5454b82c90763 0xf561ea83de8593 0x29a618382010341 0x2abe2df86590d2d) (w 0x2ac625684ab12a5 0x1702559c0e102a5 0x33c32f830703b2 0x13a255ac4c70982)) (q (w 0x249c17e4ab78aca 0x82c10889949573 0x2af608d86ca9577 0x248255fc39107b5) (w 0x1a9c33249218ad2 0x30606081668d4f 0x2b060a782390631 0x2a22561c0dd02a5))) (q (q (w 0xba44ca4ac5841e 0x2b2600386fa958f 0x51418a4acb825e 0x47c36a4acd8986) (w 0x54c0a880e501aa 0x46c06a814c959f 0x1ac03086d495a3 0x2b3e5688acf15a7)) (q (w 0x1b54174811b0629 0x77410682070e76 0x2b46121824103c6 0x46c56ac2eb0629) (w 0x2b5c5698ad095af 0x2b4e103873495a3 0x166256cc5210981 0x2b762908adb8ad2)))))) (q (q (q (q (q (w 0x247256fc21d0479 0x95c1d44ae18a3e 0xecc41c43a5874a 0x198c18a43a9904e) (w 0x2b962da866495c7 0xdac573c2590ead 0x2bae00386ee95d3 0x1b4256dc52515b5)) (q (w 0x19741894aed81a2 0x2bc61f7843495df 0x83418b4af380ee 0x3941068ac695eb) (w 0x2b5c5608319062a 0x2b1e0d488089583 0x2af257bc1c90fad 0x2be618b8abd823e))) (q (q (w 0xc3417580f5029d 0x1bb411f81e315f2 0x2bf6297859c95f7 0x1b3c57fc75306cd) (w 0x1b2a581c32f1603 0x1cd410680e501aa 0x196c34183170986 0xca45804b058cba)) (q (w 0x2b065608b050d36 0x8d439a8afb0625 0x196434185bf0476 0x9643b14afb8cba) (w 0xca4583c3a7160b 0x1a7c58186969613 0x118c01784009607 0x1a6c34085789617)))) (q (q (q (w 0xca43574b0d9276 0x2c3e3be85790e72 0xd44588c6830d35 0x2c5636887209627) (w 0xa343574b1783de 0xa343594b198516 0x2c761608b1b8516 0x2b3632e865b1599)) (q (w 0x2c7e35786290ca5 0x8fa590c74f0f11 0x2c8e03081510082 0x2582592c623075d) (w 0x19cc41b4b2787de 0x280e3a48a029653 0x262a595c26b089a 0x9ac5014b2d8956))) (q (q (w 0xa245778b18965f 0x18cc3564aef8516 0x1f3c32c85af1663 0x1efc160825504ca) (w 0x1cf23e7c74f0e7e 0x2cd61608b338d9e 0x186259bc01f0b85 0x7c0a94b3984d6)) (q (w 0xcc439987349677 0x2cfe1f986c6967b 0x175a5a0c3b30d79 0x1d1c21e4b438cc2) (w 0x99c30982c1168b 0x15a42b786971632 0xf6a5a3c67f1276 0x20a45a4c3a906f6))))) (q (q (q (q (w 0x2d2e0da81a3158e 0x2d3614582890631 0xa241604ac19582 0x16ec363823f0e7e) (w 0x46c08f84c707ee 0x9ac5608149028a 0x2b341458b029583 0x2b0434f869704ce)) (q (w 0xabc1788b471696 0x2b060d981b50352 0x51408f80230d95 0x2442da85b70292) (w 0xcac36f8665062a 0x2cd456b873f0e82 0x2b361358b090582 0x47c00381e3047d))) (q (q (w 0x2b5c18c87570292 0x95c145828906ce 0x2c34340850d159a 0x2c3613586130af2) (w 0x8d45a7c28b0625 0x2abc133865d15f6 0x12d257dc69f0d2e 0x1a6c5668b0915ae)) (q (w 0xb0459a873d0d06 0x1d525a8c61304d6 0x1a6c0f183670d96 0x52408f865d047e) (w 0xa2456b83190626 0x2d445a9c2570516 0x2bec1358b0d0876 0x6cc5608b471696)))) (q (q (q (w 0xabc17881a9036a 0x2d1c1a5888a9583 0x11b449d82671632 0x1a5c30985690b3a) (w 0x175c3194afb8cfe 0x1040218b0f0b6e 0x54406a812f1646 0x2c6457d807102a6)) (q (w 0x1d4437d893b04ce 0x184c2b4877d0f8a 0x1674236867f0d2e 0x1674236843d159e) (w 0x19fc34b86130ad2 0x222c1a880f4959f 0x1ba437d812f0002 0x54405d87490ea2))) (q (q (w 0xbc457d807102a6 0x2c642b4859d08da 0x1a5c309893b04ce 0x2c7a57dcacf0cfe) (w 0x2c3633f82af0786 0xba431985af0cc9 0x1df43e2888b161e 0x54405d87510f06)) (q (w 0x2c345a3807102a6 0x18443098acf15f6 0x15a434b8b1904ce 0x11b4245867f1276) (w 0x99c34f4acf8b3a 0x15e2586c61515f7 0x2c3e2ce846d165a 0x2cb630983f512c1)))))))) (q (q (q (q (q (q (q (w 0xd2c5884b0f961e 0x268c5628414968f 0x3d400083f3025e 0x54c0a880bb16a3) (w 0x1dcc3c9863500ee 0x1cf458986eb0dea 0x2c341608b350e7e 0x268a375c59d08da)) (q (w 0x78c2dd8acb0086 0x54c0a8823f0176 0x1dec20a89a28ee7 0x16ec08f8ac50daa) (w 0x8fc3b9811b03c6 0x1a0434b807702a2 0x1dce2ce846d0af2 0x184c22489bf0d2d))) (q (q (w 0xa341448772958b 0x167456282f10dd6 0x1dbc3a246eb9582 0x1a6c1ae8b508ee7) (w 0x54444580bb0d02 0x1f1c31a807702a6 0x1cec37886d30ef2 0x1674562846d0e72)) (q (w 0xbc437582b1168e 0x1992375cac1161a 0x2bac07a4b518b6e 0x2c3c24b86ea95d7) (w 0x2ca4560859d159e 0x2c6c1948b348dd7 0xc1a560c93b117a 0x2c345a94acf83b2)))) (q (q (q (w 0x83459f85c0961f 0x197c2598313046a 0x1a6c566874f1612 0x1cfc34182e9091a) (w 0x2c3c1608b03166a 0x6cc0da81a9161a 0x6cc5608b4b158a 0x1bac2cc8597036a)) (q (w 0xabc1788b29161a 0x2b0602185d68dd7 0x2b3614682891511 0x2c3603580e502a5) (w 0x2ac2587c5af0b7d 0x2cfe26184c707ea 0x11c45a9c4770ba5 0x2d5e57589fc96ab))) (q (q (w 0x207a59dc06b1675 0x2b025acc37d06f6 0x1b2c3a04ac18082 0x2d761c8831296b7) (w 0x19525afc335074d 0x16bc2de4b618c6e 0x2cde0f18b3696c7 0x21ba5b2c48d0f01)) (q (w 0x114c2e14b678ce6 0x3442a24b69889e 0x1d44365879901aa 0xe8435740d18f02) (w 0x141c05f84b496d7 0x46c3634b6d8976 0x11cc2194b6f823e 0xe543df896296e3))))) (q (q (q (q (w 0x2c3c32c888b0e9e 0x1eea5b9cb690b7e 0x222a5bacb390e76 0x1a1c3584b77891a) (w 0x2dbc18b4b79872a 0x2cd416082e90e7e 0xc5c11c814e96df 0x2df65ac830696f7)) (q (w 0x1afa5bfc4530b79 0x16bc5604b818c6e 0x2e161c987349707 0x12d45b680c5029d) (w 0xca434c85b70cca 0x22f439e8b350662 0x14bc0d985910582 0x99433f8b190a46))) (q (q (w 0x163c2478b30970f 0x1d0c04982c1014a 0x1ba437787930dc6 0x2bac07a803f1706) (w 0x2e1c0a881530176 0x14bc132823b03c6 0x19fc58c85370a66 0x123e03b8432807f)) (q (w 0x164435687cf08e6 0x148c29981b30b2a 0x4ba3c9c67f1632 0x16bc10e872d0da6) (w 0x2bac59d87cf8b82 0x544598c1530176 0x2c8c33f8b19047e 0x2e2630a85c2970f)))) (q (q (q (w 0x15bc2cd846f0d59 0x185413386989717 0x83c1888962971b 0x1c411f8151170e) (w 0x1d3c39e87bf0582 0xfc3c98b8b0e92 0x148c299852f05e2 0x19fc5c68b190a6e)) (q (w 0x1e4e3a486e8807f 0x5440a980bb01ea 0xf3a5c3c23b03c6 0x222c34a8b8f872a) (w 0x6d45c58b8716e6 0x14cc29782f1007e 0x2e3458c85370a46 0x16ec21a403f8cfe))) (q (q (w 0x19743ab83670d32 0x2b5c189811f000e 0x2dbc12b828b169a 0xbc40d985951696) (w 0x99429b803f055e 0x1d5e0f182350476 0x1a625a8c68f16a1 0x12342194b6f937e)) (q (w 0x2bac37480430e92 0x5440a980bb01ea 0x14cc178875701eb 0x8ec29785370a46) (w 0x6d407a475783c6 0xbc411d81e30eae 0x14bc29b85230a66 0x1d5e05d8aea81eb)))))) (q (q (q (q (q (w 0x1ac59d87cf047d 0x1d5c4fe47cf8006 0x14dc17887cf15d7 0x27bc0da8b230a5e) (w 0x46c5ab47cf836a 0xc4434a83ce96af 0x1ac59d823f0b86 0x2c8c3e789ef16ae)) (q (w 0x14dc17881b50562 0x1bac59480f50a5e 0x2d5e1788aea8f9f 0x87416087290e81) (w 0x170c14485af04d6 0x1ac59d823f0b82 0x2cc411f4b5796ae 0xbc45ab80710566))) (q (q (w 0xabc5a58b2313de 0x1cfc38181669663 0x1a5459a82c10676 0xc3c188865904d6) (w 0x8fc2e085c30512 0x46c575806b1676 0x2d2e24b843495d7 0x1c40a987571676)) (q (w 0xbc459189ef15d6 0x2bae29785370a46 0x255e30a89571719 0x1b1c04883f30045) (w 0xa24160873f0dbe 0x51408d811f047e 0x16d421a40238292 0x52c58486650d32)))) (q (q (q (w 0x1cf45bd831516da 0x2cd4160868305d2 0x16544ab8023169a 0x1f3c5988aeb0366) (w 0x14cc29b803f01ea 0x8e3758b290a5e 0x278a01fc2290649 0x8c418409180c2)) (q (w 0x3d600e823e8047 0x90a36fc26b15f5 0x1d5a375c1e300d6 0x9040a881530082) (w 0x90a3abc6eb00ee 0x1d5a3e7c30703b2 0x33c567475785e2 0x166a567c1530486))) (q (q (w 0xb2c1304aeb891a 0x2c8e33c882a95f7 0x1ac2598c1b51051 0x14bc5944b3b8722) (w 0x138a591cb2316af 0x8c3ab4b738232 0xc9402c84e88eaf 0x1444047819096f7)) (q (w 0x1b2c36a843d0dc2 0x774248848d092e 0x16742cc80410176 0x54c37582430482) (w 0x2b3c1a2807702a2 0x2c8c011875700ee 0x112422689608dd7 0x13040208ab08eaf))))) (q (q (q (q (w 0x1d5c24681510482 0xfbc0a980e5086a 0x2c8c01186eb00ee 0x1a24584869a8dd7) (w 0x1dec3a7873115a2 0x10d424684150eea 0x2c0c2dd86130862 0x6a41078207041a)) (q (w 0x90c0ee8241036a 0xb843ed496180ee 0x2b1c5a483a9063e 0x6cc0d182f112c2) (w 0x258603b8241040a 0x174431983291355 0x123435686b1052e 0x16ec21884350b26))) (q (q (w 0x258449d867f0d2e 0x1dc12181dd0482 0x2b1e3e0863292c3 0x1aba567c56f0d61) (w 0x18f435c4ad18d0e 0x2e1e59886ea9607 0x2ca24d9c6291365 0x2c8c3758b8712c2)) (q (w 0x230a011c8310046 0x185a375c449089a 0x9cc4b0c77d0f72 0x2e1e3e386329647) (w 0x26525c6c5f91061 0x11344454b9186b6 0x8e5c680229727 0x1ce25c6c34b171d)))) (q (q (q (w 0x17825c7c2b1056e 0x20d2114c63b0452 0xeac1e740238046 0x2e5e3b183aa972b) (w 0xf425ccc50109c9 0x245435e4b9b872e 0x2e7e1ac8738973b 0x222a5d0c0431595)) (q (w 0x60428a4ba396f2 0x2e9625584c08303 0x1aea5d3c3af0d79 0x10c25d4c2d7075e) (w 0x16bc2e04bab87e6 0x2ebe107823e975b 0x4645d8c40309c5 0x2ed61cc88bc9767))) (q (q (w 0x2e22011c66d0045 0x8241204b8983ba 0x15bc2b4877c976f 0x2e6e1588b9a9773) (w 0x2eee2b785690f01 0x2b625dec6290d65 0xba41894ad98956 0x2f0653b8832977f)) (q (w 0x2f0e29684910b39 0x2f160728ab10981 0x16725e3c52f0b31 0x14dc2cc4495892a) (w 0x2bee16b8afa9793 0x4645e5c40309d1 0x2f3e297886e979b 0x2f4655a83451389))))))) (q (q (q (q (q (q (w 0x20e44048a290fad 0x2f4e17083e49453 0x1a5a166c2cd0165 0x19fc3564bd58d02) (w 0x2f6631e897a97af 0x10525edc0990341 0x2d1415f477b8ef6 0x2d2e0398b4a968b)) (q (w 0x123421684710b35 0x2f7e56683d097bb 0x2f861f586130b79 0x166a5f1c5af16a9) (w 0x1dbc3dc4be596aa 0x184c1fa88c297cf 0xe5c109831297d3 0x2fb610a831697d7))) (q (q (w 0x1ce439a86d1157a 0x11bc23585d297df 0x18d25f2cbe517e3 0x87c18f4bf38f7e) (w 0x2fde2c284e097eb 0x2ab20f5c27103d5 0x18a42ea4aad8c0a 0x2fe634d86590d82)) (q (w 0x1a8c2ef84db0bc1 0x2fee1ab869889b7 0x15c24184df0839 0x2ff6065817a89bf) (w 0x1b3c5ffc7b30c2d 0x6cc24b859a9803 0x30161cc83ce9807 0x9d2603c1190639)))) (q (q (q (w 0xf5213ac3af06f2 0x28ac4d043d58766 0xecc5458a349457 0x302e31b8ba89813) (w 0x107a606c40b1349 0x1394273857f009a 0x30462508444981f 0x304e191804b02b9)) (q (w 0x1a8260ac13909c9 0x1fc0b04c178c46 0x306e09c84e69833 0x30761bf8a7506e1) (w 0x139460fc483083d 0xebc1ef4c2189ce 0x211a612ca3f1847 0x1240b048478be2))) (q (q (w 0x292445b4c2782b6 0x46418e82051493 0x22f4614c8cd0722 0x1782615c40b0be2) (w 0x1e4a4cdc5df1336 0x12a445b4793891a 0x3fc03f8156985b 0x27461f789d0985f)) (q (w 0x280a618c055045d 0x48436a4c3384e2 0x10f453c8c35823a 0x11d423e4c378f02) (w 0x19f433584fc88eb 0x13f638e878088fb 0x8ba61cc3ef0b81 0x754164429b8536))))) (q (q (q (q (w 0x30ee09e84e68593 0x30f629185670b31 0x30fe1ad86df07a5 0x3106282850d0985) (w 0xf941ef83411219 0x2ace0d48ab29887 0x532622c1d30b4d 0x3844e44c47836a)) (q (w 0x312627c8c449393 0xc1a625c4a70b51 0x126c2224c4d83f2 0x31462c186be989f) (w 0xe0c3504c538c7a 0x310e621830698ab 0x3fc0d0802502b1 0x316624e85aa98af))) (q (q (w 0x316e272848309cd 0x1af262ec2bd07a1 0x7342d44c5f8682 0x138402b84e498c3) (w 0x106620c84e298c7 0x16b2632c05509cd 0x18dc26d4c678942 0x31a6039815089b7)) (q (w 0xbf2635c56d1769 0xd8c17e4c6d86aa 0x31c61a2891098df 0xf3a22dc45b0d41) (w 0x12842d24c73834e 0x31be1718c6e98eb 0x168a63bc37d11fd 0xa743294c798b02)))) (q (q (q (w 0x15fc09b841898f7 0x31f62bd851c8833 0xf3263fc05d02b1 0x15f428e4c818732) (w 0x3216306867c9907 0x1992643c3990629 0x26405b4c898cfe 0x237a646c4a51917)) (q (w 0x1bb43aa4c8f85c6 0x324e04a81969923 0x183a64ac1d90b89 0x18f432a4c978466) (w 0x326e20f84e09933 0x32760e281010335 0x304a64fc52f0981 0x187c2e24c13826a))) (q (q (w 0x328e24585a89943 0xc72652c2930c69 0xecc18e4b3b9676 0x32a61128322994f) (w 0x162a60dc04d1835 0x160c5814cab8882 0x32be394821c995b 0x32c624c878b0e59)) (q (w 0x2f62659c357079d 0xc5a5ecc43f0936 0x2640cc4cb591ae 0x2ec4ca4cb78ab2) (w 0xc4c5f583170726 0x23ee16188fa9973 0x10f265dc4a909ad 0x222a65ec4530a0a)))))) (q (q (q (q (q (w 0x204265fc39d073e 0xa4c10b4cc1870e 0x1f5a661c5d30bae 0x6d43f84cc5836e) (w 0x36c07786d4998f 0x332e29789c49993 0x1aea63ec54918f9 0x235c18a4ccd922a)) (q (w 0x1b5465e4ccf8246 0x1a6c17e8699003a 0x941234cd185f6 0x1ef417e4025805a) (w 0x1ef633f8932805b 0x56a669c3610d35 0x843644cd589f6 0xbf418182e305ce))) (q (q (w 0x13c42714cd7897e 0x18043e44cd98272 0x49c57a81ec99b7 0x1ce439a86d10e3a) (w 0x337e138869e99bb 0xf7a670c36105f6 0xe3260ec3b3183a 0x135a12fc25b04be)) (q (w 0xe360938317008a 0x24ea671c77d0d15 0x160466c4ce58a3e 0x69c1ae83ce99b3) (w 0x144e28984d499cf 0x57a674c07102a5 0x18dc35d4ceb9836 0x33be228842c99db)))) (q (q (q (w 0x1afa678c7510f05 0xf8a679c6290aca 0xde41d74cf583a6 0x19fc2b686ac99ef) (w 0x33ee29788da99f3 0x2f4267ec6170d31 0x54a67fc3ef0bee 0x10842cb4d01834a)) (q (w 0x27860d189e09a07 0x309451f8a7506dd 0x29d64a68634947f 0x30962f084850839) (w 0x341616e8605049d 0xf82683cc250f91 0xd1448e4d098392 0x176e06785da9a17))) (q (q (w 0x16b2686c63f152d 0x1a1433244818902 0x3446245859a9a1f 0x27da26dc60309b5) (w 0xd145704d138a5e 0x188c31b8ccc95c3 0x188425086569a2b 0x116e2ab845a9a2f)) (q (w 0x34660e884a70b55 0x2c2a68dc3831221 0x684585c4c90cea 0x347e31b841e9a3b) (w 0x2a22547c5eb151d 0x17ac5c14d218bd6 0x32761bd8c9c9707 0x2c3a65bc1cb196d))))) (q (q (q (q (w 0x14e45f44d238bd6 0x2bce2fd8af297d3 0x3072692c49b1821 0x6c462e4c1d838a) (w 0x255e13289569a4f 0x232604c1cd1811 0x45a045c08b0012 0x2cb2046c1130016)) (q (w 0x112c3ab41138a72 0x1d5e2258ac4822f 0x2402375c5390dd5 0x14b421e4ac583c2) (w 0x16bc4af4b2d8a42 0x37606e8aec92bf 0x2542423c5fd108d 0x17ac4af495180ee))) (q (q (w 0x262c57087ac95db 0x34a62fb8ae18f5e 0x34ae32085830d71 0xca405d8ac11329) (w 0x8f417f82fb0516 0x83c171895b062e 0x8f413382fa9a5b 0x34b610782e31a5a)) (q (w 0xbfa697cacd0479 0x8fc1718d2d0026 0x7842d7820f0bde 0x1b543c386649a5b) (w 0x10342058125061a 0xfc426984d5117a 0x12a426084a907de 0x34c60f482fe861b)))) (q (q (q (w 0x34ce1088061047d 0x22fa69ac20f062d 0x12a44c54d378246 0x34ee03b814e9a73) (w 0x47426b4d3d8246 0x169a69fc40b0962 0xcac1894d4189fe 0x26ec2ea4d438652)) (q (w 0x3516146828b1377 0x16bc6a3c40b0ba5 0x352e091814e9a93 0x35362a485570889) (w 0x34662c084f11a31 0x45600680090229 0x4746a7c41112a5 0x15da6a8c8bf09a6))) (q (q (w 0xc5a6a9c74f0f3e 0x13026aac12505d6 0x2e426abc539135e 0x130c260869b003e) (w 0x1b0c37480f09723 0x259423684329ab3 0x9940f74d5b880a 0x357e15c84989abb)) (q (w 0x2c5a6b0c71903dd 0x99407280e701aa 0x1dc120823f029e 0x30660828c18962f) (w 0x358e09980f902b5 0x5826b2c1231969 0x16726b3c4f503a6 0x35a629b8497035a))))))))) (q (q (q (q (q (q (q (q (w 0x20e26b5c2dd048d 0x35be4168d6d8ada 0x20226b8c8bd106d 0x18626b9c7d7035a) (w 0x197c2e085bd04e2 0x120624085a69aeb 0x48c09281271ab1 0x35e62c084e89aef)) (q (w 0x35ee25085590b51 0x35f6283850d0b2d 0x1e0a6bfc0e70bb9 0xd6c34d47838a1a) (w 0xc4c020812a9b03 0x1642714d83862a 0x1342714d8580aa 0x15c43564d878092))) (q (q (w 0x23543574d898d0a 0x15c42b9888a9b17 0x363e2fb842c9b1b 0x1662463c2e5118d) (w 0x16226c8c59b0896 0x1cb410c45898a2e 0x1d443cc4d938da2 0x365628b858a8f33)) (q (w 0x17826cbc40f0bad 0x7b26ccc2250c02 0x1ca410b4b15962a 0x142467142178e6a) (w 0x57a59fc665167e 0x254a671c00f00fa 0xe4c5c74d9b88d6 0x2f226cec3cf07a6)))) (q (q (q (w 0xdc45214d9f835e 0xc5c33085d49487 0x368e0f082fe9b43 0x204a686cd0d0d75) (w 0x16b26d2c0e701be 0x5626d3c1d309e2 0x15026d4c1371b0e 0x142c6d5c7490f2a)) (q (w 0xbf400e8b149b5b 0x11fc68f4daf85f6 0x131417c85c29a3f 0x134a6d8c3ef0bee) (w 0x1e1a6d9c573080a 0x36d6205840d1992 0x48400a82650059 0x36de0a681530606))) (q (q (w 0xbea5cbc259172d 0x2ec6ac4db983ce 0x15ac2b387809b77 0x36fe14686329b7b) (w 0x370629e80ed13ed 0x282a6e1c9150d81 0xfa44a94a0b86aa 0x130407580d91b8b)) (q (w 0x103420284a912fe 0xb8c09183149b8f 0x372e0f0899c9b93 0x17826e6c04d0839) (w 0x7841214dcf8bfe 0x374e09c83229ba3 0xc326eac5cd0625 0x256a186c67f0ada))))) (q (q (q (q (w 0x39c0a74dd7841e 0x376e10782409bb3 0xc826eec34f0e71 0x359a618c31f1862) (w 0x41c0b04ddf820e 0x378e0ea85ac9bc3 0x379618b866313b9 0x19926f3c4b10cc9)) (q (w 0x49426a4de98f0a 0x293602a8a4c9bd7 0x37b609980fb02b9 0x135a6f7c13902bd) (w 0x11b44a94df18d92 0x37d62aa85a89be7 0x27726fbc9d30625 0x10726fcc12315c6))) (q (q (w 0x9b43984dfb89de 0xbe42634dfd8e4e 0x38061cb888a9bff 0x16fa701c4d10631) (w 0x1cea702c26d04e6 0x22da703c34706a6 0xb9c55d4e09918a 0x14bc4c84e0b85ca)) (q (w 0x383e0da83d09c1b 0x24fa708cc631935 0x222a709c20f1686 0xfbc4af4e1586b6) (w 0x23e636388f89c2f 0x102c5244e1985d6 0x104c0938a629493 0x386e38e873494c7)))) (q (q (q (w 0x387634085270d2d 0x2d0e1078b430625 0x90a70fc1390639 0x36c3644e2180ee) (w 0x384c7018df69c47 0x3192701c20f0732 0x16420f4c6580b2 0x389e17c83d29c4b)) (q (w 0x1cb2714c67f0d31 0x291a715ccc30da2 0x197c6a34e2d8a46 0x15b42cb4e2f916e) (w 0x38ce0738ab89c63 0xbea71ac663116d 0x14c20f4e3783c2 0x38e61f784c480a7))) (q (q (w 0x34c5f74e3b81ce 0x46c0a64e3d81c6 0x39062978cfe9c7f 0x254a615c56d1855) (w 0xb9417d4e4381a6 0x15bc31586ac9c8b 0x39c1f78ab89c8f 0x255e4ab89949c93)) (q (w 0xfbc725c5271749 0x12bc2b884d29c9b 0xb9c5654e4f8816 0x77415b82429ca3) (w 0x2c8659084989ca7 0x2e0c26881231985 0xfdc2e04e558b5e 0x104c5474e5783c6)))))) (q (q (q (q (q (w 0x113c2ce4e598422 0x2d6a72dc491086a 0x2d6e15f806d00c6 0x231a72ec39515a1) (w 0x1dc21a4e5f869e 0x398e14782409cc3 0x399639a820d0d95 0x399e34085050d2d)) (q (w 0x39a6341834f0d31 0x1072735c3450d41 0x6d46594e6d80ae 0x39c60b3833a9cdf) (w 0x48c01e803b1bc9 0xcce19981689ce7 0x39d610c87310e4d 0x39de1cd83950e71))) (q (q (w 0x32ea73cc94d1b7d 0x12a46ab4e7b9706 0x39fe01584c89cfb 0x3152740c4730879) (w 0x129c3294e838ab6 0x3a1e13282fa9d0b 0x1752744c3ef0f5d 0x83c6aa4e8b8cb2)) (q (w 0x3a3e03a84329d1b 0x10f224ac5330929 0x49c3654e918ace 0xf3411a895a9d27) (w 0x3a5e10a8a629d2b 0x3a6614782970ba9 0x360a6cbc2111b2d 0xfc42634ac99592)))) (q (q (q (w 0x23a61f788e89d37 0x25a262ec1b718b9 0x1b2a74eca0b0cc6 0x4840a74e9f81de) (w 0x1141204ea180c2 0x3a960218dba9d47 0x3a9e25488bf09a6 0x3aa600981e30485)) (q (w 0xf32755c0210485 0x135a756c3d1030e 0x3ac645f8eaf88e2 0x1ce2759c20d0d8d) (w 0x1b44147832904da 0xf441e982410486 0x3ad60a281470242 0x30d436a841309ad))) (q (q (w 0x90401c8cba9d6f 0xf3275cc2110826 0x3aee3a683310656 0xfd42608cbd0b79) (w 0x135c238850f0f02 0x3942548eb5117e 0x1b2c75d866501aa 0x3942548eb70da2)) (q (w 0x3aee2d78eb901aa 0x130219bc3370a29 0x18d275ec3f516fe 0x8d45448a8f08e6) (w 0x1eec3e38b391a46 0x15c45bc4ebf959a 0x2a243158739087a 0x3afc59c8d23046a))))) (q (q (q (q (w 0xadc75b86d10f76 0x3540728e590562 0x3afe25485af1d7a 0x354411a84771511) (w 0x12fc29385c10f02 0xadc2548739168e 0x1b2c36885af0562 0x3af475f80d501ca)) (q (w 0x2a2625485af1cb2 0x1e041e781451d61 0xd2c33285270662 0x1b2c39c8683168e) (w 0x35407284a90da2 0x3ac628486649cb3 0x2d4a75fc7990a85 0x3adc21e8d510822))) (q (q (w 0x11cc5eb4b538952 0x3b062b984d31aa3 0x150a73dc4131cf5 0x134c61a8c410f3a) (w 0x130c262844f09ae 0x10ec2a14ec38952 0x3b1e2548e389d8b 0x3b1a764c4710e91)) (q (w 0x303275dc2f11d76 0x2a2475d4c0d80ee 0x1847514a899d8e 0x3a8e61a86d509ae) (w 0x95c147836b0795 0x51c7298241043a 0x149c28288bf028a 0x1b1c21e87550e4e)))) (q (q (q (w 0x268c20684050d96 0x2bcc1f7898b022e 0x38417884a91d46 0x2b421b5c0d501ca) (w 0x394e73b85731b7e 0x19643574ebb8e6a 0x1f1c21e8dbf1d7a 0x198475e874e9d97)) (q (w 0x1a1c319833b0f7e 0x1c2c39d816715a2 0x1a0434d4ecb9d96 0x3b2c6a94ecd8a4e) (w 0x1b543c684989d97 0x45c4d1840d080a 0x3540728af307de 0x3421b5c36b057a))) (q (q (w 0x262c20681170a0a 0x11c407284a915e6 0x3b1c544836a81a3 0x11ac290878086d7) (w 0x166c2698d910b32 0x45c2ce478d8952 0x1e342b58dbd165a 0x6d40908c350d96)) (q (w 0x3941b581b513de 0x10f21b5cec701aa 0xdac411478d9c9a 0x2a2636a878c86d7) (w 0x1302767c6150d31 0x2a22768c43d07ea 0x11c457980d1022e 0x902068c0d501ca))))))) (q (q (q (q (q (q (w 0x8340308319078e 0x277476380d10122 0x208c09188bf0952 0xdf4660436b86d6) (w 0x197419b874c9983 0x203c5498810866f 0xcdc3324ed39042 0x19cc41b85270d02)) (q (w 0x395c75e86d116a6 0x47417884a90b5e 0x398a19bc8bf0242 0xcc43a64b539636) (w 0x3b5619088269cc7 0x3b5e5eb88290752 0x8fc12182890439 0xdac66083069db3))) (q (q (w 0x3b640ec80e1019e 0x47407286c70e4e 0x48419b8ec7028e 0x15642224337917e) (w 0x3b5a76dc54b1983 0x20dc0898a8908e6 0x48476380e5066e 0x22fc2698119023a)) (q (w 0x21da19bc36b0952 0x1e5276bc7dd1896 0x31042a18ec31d92 0x12a426184c5089e) (w 0x53461a8b2c9d87 0x12a426185910ad6 0x1b54030814e9dbb 0x46476a4edf986a)))) (q (q (q (w 0x8fa76ac4d70752 0x18426b8ee1808a 0x51c76c4ee38242 0x34436384d70e4e) (w 0x35407284a91dc6 0xcac1778afe9dcb 0x16ec2dc869d0cca 0x2bfe282850f0982)) (q (w 0x398c1948b510d31 0x2c6439c863315a2 0x20a2731c1dd0cfe 0x398c2a14ee786d6) (w 0x1df475187950f7e 0x15cc21e87490e9e 0x39407084a90ae2 0x263a731cee501aa))) (q (q (w 0x12a473184c10b76 0x3b52731c1131dca 0x44c7318d5308e2 0x33c0ec8b7d15fe) (w 0x38406a8ee503ba 0x398e25482f11d8e 0x1a7c34b868306cd 0x130421e85bb0eb6)) (q (w 0x2bfc731852f0ad6 0x7747738b7d0226 0x38406a8ee503b2 0xcdc6068ec7019e) (w 0xcde1b582f10952 0x1cc46c6875f074d 0x9040ee828b1d7a 0x3b8c18c866105d2))))) (q (q (q (q (w 0x344106838d00c2 0x22fc25489dd1d8e 0x208c1b583370246 0x7342ad8d4081a3) (w 0xdae3ca8542866f 0x19940f782550e99 0x1c9c39085091db2 0x1e1c03b8405186e)) (q (w 0x48c61a86c70da2 0x113c2698121023a 0x2df6337886895ff 0x303620583f115fd) (w 0x1ecc67ec68319f9 0x398e29387491116 0x131275ec6830d31 0x134c17884c3181a))) (q (q (w 0x872606c8bf0952 0x35740f7824104a6 0x2e3c75a4ed59db2 0x47409086d116f2) (w 0x9b41d583ca9dcb 0x35740f7825504a6 0x1a0c29c869a8797 0x19cc41b8e590696)) (q (w 0x82c2e782b7171e 0x3b941e5823f0486 0x1d7c3908ed51052 0x51c36386d10e4e) (w 0xbc460680e5028a 0x48408e812301a2 0x303625484d3117e 0xabc72cc37d07c9)))) (q (q (q (w 0x8458682430346 0xbc46168aff002e 0x12a426184c5117e 0x134c2058afe985b) (w 0x2d265a48ed295ff 0x3b961e0883717ae 0x3b9e21e872f1db1 0x3b94774c5d108e6)) (q (w 0xabc41b897f0a4e 0x2c3411f82430346 0x30b457f80170042 0xbc426184c5089e) (w 0x22fc09081230232 0x3b52616c4a909a6 0x1b4439387210816 0x30b407281470d8e))) (q (q (w 0x48c08e8121181a 0xbc425488bf09a6 0x11b421e4c0d81a2 0x30b62688c35091e) (w 0x2b44772c5cd0cc9 0x398c1b54eeb8656 0x30419d436b8e92 0x1ecc38086cf1ddb)) (q (w 0x198432c86990c2e 0xdac23b85d3106e 0x20a41e482b7078e 0xa242c884d10ce6) (w 0x69c0d28ed69ddf 0x8fc28f85651dde 0x68c00b80210486 0x113c6168b0d0b22)))))) (q (q (q (q (q (w 0x130c06884c51882 0x2ca276bcc0d0952 0xadc30b87311d7a 0x1c9c3d588290792) (w 0x2c340918ed71db2 0x84121823f0512 0x130c2278c2d002e 0x3446068c411d42)) (q (w 0x2a7276bc4a9098a 0xdac194832b1dca 0x15dc15c867f1116 0x1c5c3d18ed9037e) (w 0x12a421e87510e5e 0x90c11f82890b22 0x2d261e08b489dcb 0x20dc5a485731dc9))) (q (q (w 0x90c15781a30ce6 0x396441b4ee58782 0x3b5c7728a2d1cb3 0x2c3412181a3055e) (w 0x48c61680170042 0x303462080d10232 0x130c262844f1d42 0x33f2516cd3b0952)) (q (w 0x2e3c15b8cfd8696 0x36f42a188291d6a 0x1e543dc86cb01c2 0x39406a86d10d86) (w 0xf3a76bc5050242 0x8fc1ca86871dd6 0x20a475a8d5d171e 0x10dc2968eb58aee)))) (q (q (q (w 0x51460685051dae 0x1c8476a84a90f3e 0x35436387270da2 0x48451680e5028e) (w 0x3b5e17880d10246 0xf2c12182bd0931 0x10ec2b8848f1052 0x1b2c2688c2d1b7a)) (q (w 0x1b4439087890ebe 0xbc409181210d8e 0x1e7c0a28eb48797 0x1c9c36887211daa) (w 0x48c09081470d8e 0x10e4224859d05e2 0x3b5c26083cb086e 0x39460680d10952))) (q (q (w 0x28b40a3814501aa 0x3ad60e6882e8797 0x3ad45a482af0f9d 0x10f42b98ed306f6) (w 0x1a723e7c3c10a0a 0x90c0f7827104da 0x20dc75a8b49055e 0x143c2b886731da6)) (q (w 0xbc46de87cf185a 0x1f3e1e081230232 0x263c5a4c4510981 0x12a42bb8b290a72) (w 0x167276bc439086e 0x2cb42608ee58892 0xf2c3e784371dae 0x1b54365879f0e42))))) (q (q (q (q (w 0x34425486c70da2 0x39407080cf181a 0x51c0a2812101aa 0x357477143cb945a) (w 0x1f3e3918ea30daa 0x3a8e21e844b1cc1 0x34407280d50f9e 0xf2c26b847105e2)) (q (w 0x12fc60685050952 0xe643574ed7945a 0x3bae34586649dc7 0x1b4439387211da9) (w 0x102c2068eef8d8e 0xfa421e4ef180ee 0x135c23885711de7 0x35477884d69deb))) (q (q (w 0x3bd2778c4a901ca 0x19dc5414ef58952 0x9c4136869d0ce6 0xba439c8b8f0486) (w 0x1b4458b8665040e 0x1dc205840d0f0e 0x3bc477a85770a1e 0x303426b84711052)) (q (w 0x3541e587cf0f52 0xbc40688a2d01ca 0x3bc62548ed70982 0x1f3c26b84711de5) (w 0x28b407280d50796 0x3b5c26082f101a2 0x3bc460685670952 0x3bc60da89ee9daf)))) (q (q (q (w 0x11c425f85051d45 0x39406a87cf09ae 0x10f2751c4a905e2 0x9bc0534ef78ae2) (w 0xba439c82b90486 0x3bdc2bb850f0cca 0x6fc76a8207013a 0x1b9438787270e42)) (q (w 0x1e1c36386d1162e 0xfa4210840d02a2 0x3a8c26080770816 0x1ea426b847101c2) (w 0xbc407280d50f9e 0x902372c3c10952 0x130258bc23f1aba 0x159c5968ea39de6))) (q (q (w 0x11c43e78ed70dca 0x39406a83cb09ae 0xbc42548c0d145a 0x10940a740d181a2) (w 0x5c0a943cb89ae 0x13142618edd0b22 0x34441146e58952 0x12a41e584c481a3)) (q (w 0xd9c12983a68f9f 0x1b1c368875f0eb2 0x26c414783cc945b 0xbcc39c8829171e) (w 0x150c284866505ca 0x1e3c0be8edf0f3a 0x102c76c81db0da2 0x47421286c70e4e)))))))) (q (q (q (q (q (q (q (w 0x48c22784d30242 0x22fc26284c315fe 0x149c61b42f38952 0x134c763840505e6) (w 0x12a426184c5089e 0x7841aa830285e7 0x3b5e2948c36981b 0x202425484d3080a)) (q (w 0x130c262844f05e6 0x2b9c1b442f38952 0x209276ec26715cf 0xc0a76fc3c90606) (w 0x3b7c4144ef38316 0x5c0108b0d0486 0xbce25484c505e6 0xbcc76fc0e71049))) (q (q (w 0x9cc30c42f381a2 0x78477dc3031df3 0x30d43dd88251afe 0x130c262844f117e) (w 0xa440534d7f8952 0xb9439c82b30482 0x24c0df85090cca 0x3b640ed8ed70a86)) (q (w 0x102c21084050f1e 0x35fc57f842502a6 0x1e7436883c10246 0x1b1c393870f186a) (w 0x134c08e86c30dba 0x131422788bf0242 0x30da148c4a90986 0x113c1488527080a)))) (q (q (q (w 0x12a426984c3098a 0xca414b83a08523 0x1b7649d8bd7117a 0x3b72148cedf0521) (w 0x273c18182e50316 0x222a57fc3c1104a 0xf6a6bfcbd708e6 0xd141b08d7f0752)) (q (w 0x20944e7830305ca 0xabc1448aff0a4e 0x113c010823f0486 0x2c3426184c50346) (w 0xbcc14880e500d6 0x12a445f84d30246 0x30b41e5429181a2 0x130c262844f1882))) (q (q (w 0x1d32179c2910952 0x39f421e43cb8da2 0x1d362b885730cfe 0xbce17980d11dbd) (w 0x3b6257fc0d11049 0x1cc423b87270ba6 0x8fc12182891116 0x19841728267161b)) (q (w 0x90c57f89cf0606 0x53c227802109a2 0x130c2628c411a96 0xbcc00080e500d6) (w 0x10f2148c4a90522 0x2b9a179cc35080a 0x90c17282670512 0x844e78303047e))))) (q (q (q (q (w 0x10940a981b505e6 0x1314290852d0a5e 0x20944b480e70986 0x30b625488bf09a6) (w 0x30b457f80e70dc9 0xc0a068c0d10522 0x3a02148c35303ce 0x39dc35886b30a12)) (q (w 0xa5c6bf4aff8da2 0x208a616cbd7117a 0x1d9c1d04d7f81a2 0x3a062398297087a) (w 0x2012767c35b1d9d 0x3b763fa8ed78ce6 0x29a277ecd7f0fe1 0xdec5344eff870a))) (q (q (w 0x1ca476a4f018202 0x3c0e3a487810e32 0x3c16332830f162d 0x1e1c38c872f1da9) (w 0x2ef42f14f078b62 0x19942848f02977b 0x3c0e77780c31e0e 0x1e1c39085091e09)) (q (w 0x49436a86d1087a 0x1014212840b1e06 0x3c0e021844f0952 0x217442bc66f10ad) (w 0x3c2636981289e0b 0x134c45f83f11e05 0x19dc43c4f038952 0xd2c1b5484f909e)))) (q (q (q (w 0x3af21b5c5271116 0x33f43984f0b8696 0x3b643938cfd8f56 0xa2415b836b0822) (w 0x5c0108243047e 0x10144a94f0d889e 0x3c0c2624f0f87e2 0x3b1e76384a90986)) (q (w 0x3962781c32316cd 0x19cc4514e5983a6 0x310a72cc8251cb2 0x24640808c9d06f6) (w 0x2032621c3c11da6 0x215442f884d1812 0x1b5457f480d9886 0x1044105888a95ff))) (q (q (w 0x310e65787349813 0x3aaa64ec32f0cc9 0x7147804caf802e 0x8ae11585e49d57) (w 0x254a769ca2f0641 0x254e07585290a76 0x1b2207ac01301e9 0x741214f0181d6)) (q (w 0x3c245c74f118026 0x3c4e191886e9e13 0x149c2028b210869 0x19cc7898f158a72) (w 0x3c4411f82bd040a 0x12fc7538013003a 0x12a426988bf0232 0x134c02180bb1e02)))))) (q (q (q (q (q (w 0x20da789c8bf0952 0x3c4415e86731e2a 0x134c25f8ea70026 0x6246ce4f158952) (w 0x2ec07586d1031a 0x22fc25484d30086 0x35fc4148f131e2a 0x4647814f139d8e)) (q (w 0x3c563938ed89e07 0x11cc2e883111dcd 0x14e42938bd7117a 0x3b9e11f8043100a) (w 0x3aae40f86771d55 0x14e42938ee917ad 0x8fc021851f1d56 0x3a9c009801d1dce))) (q (q (w 0x12a426982f11d8e 0x35c2755cd7f117e 0x8fc3398eab0622 0x35fc7538013003a) (w 0xbc478988bf1d8e 0x35c420289529ae3 0x22fc05d84d30086 0x35c61788ec70952)) (q (w 0x134c755c0430d91 0x1a1431986b49dcf 0x2e3c7564ee98876 0x3b9c4148b790732) (w 0x7c6dd80bb0da2 0x134c0218d710982 0xbc476388bf0952 0xa5c39a4f179afe)))) (q (q (q (w 0x2f5c45e8b1306ca 0x12a47734f1994ca 0xacc39a4ee7917e 0x3c7678c88049e37) (w 0x3ba278ccf191145 0x2c5c78782070622 0x1f1c1f783e90816 0x10c36887210daa)) (q (w 0x3c7e45f84a909a6 0x4640e9815700ba 0x3c6425484c1117e 0x3c5c3398f1d1dce) (w 0x7c0218dbb0d96 0x22fc05d84c109a6 0x3b1c0678d7f0952 0xc0a6b8cd7105e2))) (q (q (w 0x274a78bc1db06a6 0xbfc18182430786 0x388a78cc0170042 0x3c6457f4e2381de) (w 0x2bfe2628f17089e 0xc0a6b8cd711049 0x10f278cc1db04ce 0x1acc35884730d0a)) (q (w 0x3c8613582429e3b 0xac41e1873b1e39 0x1a142398ebe9e47 0x902792c6b10d66) (w 0x1ca4212840b043a 0x3c8c792839b0e6a 0x3ba2791cb791416 0x23447878257073a))))) (q (q (q (q (w 0x7840ed87c70816 0xb8c09289010daa 0x113c45f84d30086 0x3ba625484c3098a) (w 0xfa47878db51a1d 0x3c9e06d84a907de 0x3bbe00f83ef1ddd 0x83c794c4730c65)) (q (w 0xba434383130d6a 0x3c7a35ac257073a 0x3c7e25484d3084a 0x3bee0f08efb0bb9) (w 0x3ba648081df1dd1 0x3b62795ca2b10d1 0x1c9c796c4250816 0xfbc6944f2f8d8e))) (q (q (w 0xb8c0ed88d09a53 0x3cc6337883091a3 0x3cce6b884a91a52 0x21fa468c1e111a1) (w 0x22fc26980431e46 0x12a426184c5089e 0xd3c6164f2385fa 0xbf47918f358a4e)) (q (w 0x77c0ed8ee705ce 0x130c262844f09a6 0xd846164f238952 0xb9457f887f0a4e) (w 0x3c8c17f830305ce 0x113c45f84d30086 0x30b625484c3098a 0xb9c17e8f35106d)))) (q (q (q (w 0x130c262844f09a6 0x14a41b44f238952 0x3b642e88c0917ae 0x1cd436787290ea6) (w 0x90c17282891e32 0x5c17f8303047e 0x22fc269804303be 0x12a426184c5089e)) (q (w 0xbfc0ed8f229e6b 0xf0479a8ee705ce 0x134c0218e23185a 0x1cd2616c8bf0952) (w 0x3c8e45e8361073e 0x1ad446882fb106e 0x3bc66486cb0f8e 0x30b417181251dd2))) (q (q (w 0x134c0218f331ae2 0x30b66bf84a9117e 0x3b626b8c0bb1e01 0x1bec3a7872b1172) (w 0x1ca476c48b98dee 0x3c0611f87351812 0x2b6429688b90251 0x4c00f801d0982)) (q (w 0x134c0218d711d4e 0x22e645f80bb0952 0x36ec2988f1f0981 0x2ec25484d30086) (w 0x39e26b8c8b9117e 0x83c29686b308e6 0x8fc2608ad90622 0x4c00f801d1e22))))))) (q (q (q (q (q (q (w 0x35fc76388b91ae2 0x30b425484d3117e 0x1a1c19486b09173 0x39dc14986b29ae3) (w 0x109458d83690482 0x2cb43be888b0eb6 0x35c4297852d0a42 0x3b9c17382fd080a)) (q (w 0x25a426981df03b6 0x39e625484c3098a 0xb9c57f8f351dcd 0x10c2618e7905fe) (w 0x388c45f84a909a6 0x22fc25484d30086 0xda4133823c95ff 0x3ca273cc3990622))) (q (q (w 0x375c4ad86b3040e 0x234417d8f231cf2 0x1b2c3e387550d6a 0x49477480ef1992) (w 0x22e44b48aff05c6 0x12a426980431afe 0x26b235acc2d117e 0x345446748b98cde)) (q (w 0x19bc4568819114e 0x18dc2ef4aff9172 0x1b2268ac5ff185b 0x90a73cc04303be) (w 0xb9475580171e12 0x39e60218e7905fe 0x22d44378a9310fd 0x3c3c294852715fe)))) (q (q (q (w 0x113c28f81e10816 0x10c79784c495ff 0x3aae45f84a909a6 0x1d4c294852706d1) (w 0x3c6414486cf1e02 0x3aac00b823f0486 0x2bfc17f830305ca 0x131422781191cf2)) (q (w 0x12a426980430986 0x10143a44aff917e 0x39e622785430f2a 0x102c755c77d0f1d) (w 0x3ba63328ee7880a 0x3c262278e790d26 0x149c78ccf31106d 0x3baa78fc4a91e12))) (q (q (w 0x3bae2028ee70efa 0x3c7c54c8529069a 0xb9c17f82fd03c2 0x130c262844f15fe) (w 0x35fc76384a909a6 0x3be43d74aff8d6a 0x14e429387809e3f 0xae615c8f1a9e47)) (q (w 0x3c6e44e855b1031 0x3c12722c34f1c89 0x10947774f139e26 0xd4434e4eef8816) (w 0x10dc76243518d06 0x3ca605282c09d8b 0x2ec6bf80ef0d91 0x12a4269804315fe))))) (q (q (q (q (w 0x112c6584f2f917e 0x3c4421a8ed9057a 0x254c7538013003a 0x10142058eef0982) (w 0x2ec3644cb18952 0x12a426980431e67 0x35fc6584f35917e 0x134c0218aff0176)) (q (w 0x32c679788bf0952 0x87279bc23b1e51 0x1014205843d0e5e 0x20a440687f09e73) (w 0x3ac00f84c10a3e 0x2bfc35a8d7f1e6a 0x3cbc45f84a90232 0x1e3c758480d9962))) (q (q (w 0x13140f0844f1e1e 0x12a417189010986 0x8dc21a4aff8816 0x112c797c95b1963) (w 0x14243c885430726 0x12a40f08db50cca 0x3cd625f879d05c6 0xa62569cad30479)) (q (w 0x2e3c1cb820711fa 0xfa4787868919ba 0x3cd46da84c10cca 0x1014205863115fe) (w 0x1b543e386d10952 0x76c0f082e31416 0x142419787908c63 0x20dc2ad88089e6b)))) (q (q (q (w 0x3cf6103823c9e77 0x3cfe07781df1201 0x2bfe79f86d115fd 0x4940938f3f0c61) (w 0xd1c5c78ad28c63 0x2b4e17182fb06a6 0x3c8c34f8b490879 0x2b4c17c86311d9a)) (q (w 0x1b4436586d50952 0x4940938aff1e7e 0xcd47974631880a 0x14242a187910896) (w 0x2b4e076879d097e 0x81c4ad828b0481 0xfa421e868919ba 0x76c56984c1084a))) (q (q (w 0x2b4e20282e30952 0x130413384250485 0xbec1978f3506d2 0x3b417184a915a6) (w 0x3c8c3408ea295a7 0xb8c6da866515a6 0x2b4e20287550952 0x1eb47918b691df1)) (q (w 0x7841f7898b1d12 0x12a4202863115a6 0x3cfc36586d50f76 0x18c6092812715fe) (w 0x1a7a569c2950139 0x254c2604aff88a2 0x262a5a4c243084a 0xf047894ef992a6)))))) (q (q (q (q (q (w 0x3cd633988249e5f 0x6427a0c8e502ad 0xf3433281c10672 0x2c5c0538311061e) (w 0x254c26084250842 0x9b41378253013a 0x1c143738b4903de 0x1b4439086cb0e22)) (q (w 0x2e3c3448f0e813b 0xfa458b830f0cca 0xf0478984c1084a 0x102c3c7809d0e42) (w 0x3b1c75384050da2 0x49c26986b50c62 0x35fc40688bf024a 0x7040c844218952))) (q (q (w 0x1cd415c826704d2 0xc3c33283390d12 0xfa47878b17040e 0x10844a984c1084a) (w 0x1014205878f013a 0x134c3188ec71d4e 0x1c4438286b50952 0x49436887210d96)) (q (w 0x203445f81271afe 0x3b343408180813b 0x371c0c0c53d0952 0x3b1c753809d0a7a) (w 0x1ad425484d30c62 0x27640688bf1afe 0x64625484051df1 0x2720e0c65d0d2d)))) (q (q (q (w 0x4946bf8ea70322 0x134c3188ec7024e 0x1ad440688bf0952 0x7c79784c0813b) (w 0x134c3188ec7013a 0x12a440686b5117e 0x64472c88288323 0x3c441578d7f1dba)) (q (w 0x134c3188ec7013a 0x12a440686b5117e 0x1a0c6af873a8323 0x10f43a786650f12) (w 0x64479185270f0a 0x3c4420284350896 0x83c103801f0982 0x74009823f061e))) (q (q (w 0x134c3188ec7013a 0x12a440688bf0d6a 0x126415e836c8323 0x142c3ad878b0676) (w 0x2dd459587bb0f72 0x3bb2134c26b0c32 0x1e3434a888b0e16 0x101421a82691c9a)) (q (w 0x196413584a90982 0x64472b8b3716d2 0x13041038311061e 0x7478880eb047e) (w 0x3b1c04e8013003e 0x203445f84d30c62 0x130204ec6b50952 0x327417e41919a06))))) (q (q (q (q (w 0x3b9c78782e71dd6 0x2cb466484c50952 0x101425485210a5a 0x22fc26980430322) (w 0x14bc0c842698952 0x64625484d304d2 0x642134cf2b10f1 0x36720c8c09d0d6a)) (q (w 0x1df42ca8665065e 0x101421a8eeb1dce 0x8147828f03061e 0x4c00e823f09a6) (w 0x35fc25488bf1d4e 0x14bc29685210d6a 0x3b1c25f809d0a62 0x71440f43398322))) (q (q (w 0x2d6476e83e50ce6 0x90c1578f051052 0x35fc7538013003a 0x14bc19c81911d8e) (w 0x134a0c8c09d0a62 0x27425484c11a06 0x7c75241918322 0x12a445f84c109a6)) (q (w 0x1b543dd8efa8673 0x14b429783f705ce 0x78426184c505fe 0x12fc78f87ac8843) (w 0x108466487bb0a5a 0x12a426988bf0086 0x142e0e2896c8843 0x18c6403882110e2)))) (q (q (q (w 0x12a404e84211315 0x14bc4c544218322 0x27425484210d13 0xf242cd44218322) (w 0xc44060833b06da 0x1c04392875b043a 0x2dd423587b30f76 0xa240218b2f1672)) (q (w 0x198432c85af04d6 0x3aa472b8b37047e 0x14c47538013003a 0x2746bf85210a5a) (w 0x22fc2108ec70322 0x6444c584a909a6 0x6046cd436d8952 0x130419c859707ee))) (q (q (w 0x10c1b6852f17d2 0x12a445f80bb09a6 0x3b1c0c8809d1afe 0x19bc456409d8842) (w 0xfa42068f0e8303 0x3b8219cc4d70323 0xfbc570436d807a 0xe411f44218952)) (w 0xd6b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,8412530502476195242009),(18,792726454290980997),(22,18135842856281024290144260),(31,1040435979809579158),(40,13825794191),(41,126457663250575),(69,92369178460297),(70,954862087519273109),(72,247720521641435143),(78,50779349004306307181355049),(96,1270064574820999191),(104,50779349004302458756079641),(110,1823973793681547270),(122,468396903785209861),(137,563007134804648013),(138,954862087519248519),(139,468429892288651341),(182,76773873955536453938405523),(183,999920078253432979),(192,139654956302436),(200,3320805793169309999122),(224,68726725247027),(245,10773389459995748507652),(254,99517413433477),(256,125355601207437),(267,17531416839961858464342022),(276,127558852468911),(277,1044962120432017543),(300,220455974060076),(303,1135012671898681519),(308,9335079409979715223606),(314,9408708777335462297748),(318,7674552683927042113669),(328,454899300049461268),(333,1035925232349929606),(348,1783457341564592145),(356,1139534413736370321),(358,7674633752568625479820),(362,869298094457749649),(375,14351828127814722674706),(377,27204041017110587913723908),(390,38388006895682650913808439),(409,1270064577169817627),(411,5132063715993626837453504102244504),(412,27204041057649034826792978),(424,563009333223710749),(437,170157800757758147670517743929882518585372),(438,468413396661075975),(439,106115557138606),(440,106115557081245),(442,103915996954781),(443,139100905914525),(454,391858251249369095),(466,1432213955031851062),(468,106115690905654),(471,140200686117036),(472,869295345209041056),(474,1148524019664150688),(485,17531416866987303042596868),(490,1148557006153900192),(524,8302007728900203028615),(528,76468395468304023711817769),(542,224306412503116),(557,9335065929974206136480),(570,38387453479846891496267846),(573,106115624304809),(574,1121523865598214296),(576,1013430876934627488),(583,468418346409599001),(586,563003284902903825),(602,14351972260597132320786),(621,17114800359),(623,14966907031),(638,161084493905996),(645,106115154288793),(649,572017632124526614),(678,121510330744989),(700,4649007398023202455628),(708,1008928926910300366),(719,1013428126947221654),(728,213861857525859),(749,990910679572062229),(750,3984965149811403989012),(792,9371815253445391384600),(836,563005485268770898),(837,14905536733288342437946),(851,4685972948162437439538),(858,3837107435809445961735),(865,213856219611140),(866,14351814601070975533060),(867,216055242866692),(868,1992356458997280194564),(869,218254266122244),(870,8412278300896995483673),(871,213858904293420),(872,222652312633348),(873,3318039),(874,224851335888900),(875,486445941139333188),(878,96114288695359378257608758),(879,68725651152941),(881,3285261),(882,3579096240098713477140),(885,68725181653069),(886,3252501),(888,3318037),(889,3350805),(890,3186967),(892,3252503),(894,16979525716),(895,3350807),(896,3186971),(897,3219739),(900,3318043),(901,3350811),(906,3318049),(907,3350817),(909,3219749),(910,3252517),(911,3285285),(913,3350821),(914,3186983),(916,3252519),(917,3285287),(919,3350823),(920,216057927548972),(921,14646976032994075500562),(922,217707194990636),(923,14757656497436332810258),(924,222105241501740),(925,224854020571180),(929,3285297),(931,3350833),(932,213861052039244),(933,14499402080404399087634),(934,15053115190025522962517),(935,216060075294796),(936,220458121805900),(939,563007134804615245),(941,3350845),(942,3187007),(947,3350847),(948,54429382639636),(950,3252549),(951,3318085),(953,2662705),(955,3252551),(956,3318087),(957,15053002578593220976646),(958,222657145061452),(959,14647120165776485146642),(960,217709342736460),(961,14757823148216879308818),(962,218259904036963),(963,224307217989731),(965,3318097),(967,222108194734179),(968,15053110685878018850874),(969,1247550429136035916),(972,191870819483724),(973,3318109),(978,3318111),(979,140203773345996),(981,3219821),(982,3984965149812410720297),(983,3837377668281373466665),(984,140202833862860),(986,1134992872366907445),(990,572025878662783005),(993,18135842856281025699545094),(996,1044962120432017577),(997,292763116058705949),(998,959350843269857414),(999,391859898503315476),(1000,1148539963656585398),(1004,92368640614409),(1059,126455112474729),(1063,105559827677236),(1067,139100301328436),(1069,16979525684),(1093,3320765255823988736044),(1115,56631157776466),(1116,1139510766987681846),(1117,846776247090651269),(1118,69827377741886),(1119,51682885672982),(1120,6383316631413488566420),(1121,563009333223923780),(1122,69825297276990),(1123,382838957635182617),(1124,382838957366747161),(1125,1148536666665377990),(1126,56631157776406),(1127,77078356115904377541337238),(1128,2576009637333004807194080471728132),(1129,66498963579883003948712076),(1130,67624126308374),(1131,51682885394454),(1132,34088551882774),(1133,50583374045204),(1134,99516071190662),(1135,270245118056046617),(1136,495453140528439366),(1137,192970331111500),(1138,106113677860960),(1139,7969682573058013659200),(1140,468429892288667684),(1141,846776247359185044),(1142,864760955631550519),(1143,2875675),(1144,106113677860892),(1145,88520954216476),(1146,32989040255012),(1147,86321931657268),(1148,3172948079714691497988),(1149,106115355779241),(1150,30239925592079),(1151,106115489931424),(1152,30240126828564),(1153,139103590645948),(1154,12282150975),(1155,468429891147554852),(1156,105007722922016),(1157,15089679859869974413318),(1158,105015844151461),(1159,139102986543292),(1160,139101979771037),(1161,855784546259771542),(1162,140200551833772),(1163,6641553030194527731764),(1164,725165861937872960),(1165,88521223381088),(1166,139102986403949),(1167,47834460618772),(1168,69825498669118),(1169,9335065933273479381197),(1170,1139532215585702045),(1171,46733808001044),(1172,1144019321397624999),(1173,118207768879236),(1174,84122774044758),(1175,100615582834820),(1176,1139516820409262233),(1177,563017030140600349),(1178,32989040254996),(1179,68914527372429977790414868),(1180,117108257235078),(1181,69827377725500),(1182,571992890495336480),(1183,571992890495352870),(1184,869298093920936096),(1185,707149264137011332),(1186,86321931657350),(1187,572025878327337013),(1188,7969714102104837128325),(1189,45633759518740),(1190,201766424133708),(1191,4095636601008770613294),(1192,83572547723273),(1193,28110661603829374198628358),(1194,3837377660034230853670),(1195,2535558722512147150374194114510852),(1196,572010484829143110),(1197,34088551882790),(1198,139103053660317),(1199,3837386693623106936873),(1200,4021840617514677665836),(1201,110621398517228526578941998),(1202,51682885673030),(1203,571992890495377446),(1204,436895898602479645),(1205,139104127500494),(1206,106115154313373),(1207,2039860),(1208,1026926273861558336),(1209,105007051874342),(1210,869299193499615293),(1211,8781695134059420057773),(1212,130857454665901),(1213,9298230997419579539660),(1214,122609909424262),(1215,562997787881611284),(1216,2039892),(1217,562985691106377760),(1218,4685909891719534927897),(1219,83015275585544),(1220,454892702174330888),(1221,55531511914578),(1222,810733700538114069),(1223,69827377856604),(1224,4612100396326712680473),(1225,4686035998007666155573),(1226,2140029502323630850052),(1227,55531511914516),(1228,4612140935321770958873),(1229,1121527164670107745),(1230,414377898519330836),(1231,106115489980583),(1232,106115490046112),(1233,454902049835130905),(1234,468429892288561160),(1235,572010484829167686),(1236,1026919676791791668),(1237,201764276387884),(1238,1026920776303419446),(1239,563017029805252677),(1240,468400752277372953),(1241,131404458352762),(1242,382836208453320729),(1243,53332488224785),(1244,67623992074260),(1245,4058752127206357917734),(1246,563009333223923732),(1247,554002134774620228),(1248,468412848717242393),(1249,68725651431484),(1250,563000536661000252),(1251,864796144030826669),(1252,436895897662758937),(1253,1071986469257322701),(1254,382843355278901268),(1255,382835108740366361),(1256,454914145603788825),(1257,69825297104947),(1258,436895898602676292),(1259,2039932),(1260,436895898602283028),(1261,436900846605959197),(1262,391858252256043033),(1263,391859901523484697),(1264,122606351818844),(1265,247715573369208839),(1266,6715317457704702353462),(1267,38387896237737305700835372),(1268,17593863929861),(1269,30240126844950),(1270,391851654179504150),(1271,22542136057878),(1272,238708374114467845),(1273,62870636653085369849487502),(1274,68725651243059),(1275,563000534983155732),(1276,391851654179504153),(1277,7674624745369370738828),(1278,22542136057876),(1279,454892702174330905),(1280,8523260544995784310824),(1281,4575283472122610548780),(1282,56631627538470),(1283,720660062952030231),(1284,83016819294246),(1285,382841706011574301),(1286,139646366089276),(1287,4095636594410358423596),(1288,53199193175658590463164552),(1289,9298023808193998979227),(1290,292766963879641105),(1291,7084252354570109820981),(1292,67626274054214),(1293,140202699579488),(1294,130857454641328),(1295,1787976885586771972),(1296,4058752127208035762198),(1297,869299193835159697),(1298,6715317451105014849557),(1299,1148524020469334161),(1300,7121258451953827151888),(1301,139101174423712),(1302,20936639163825941913905646681003704324),(1303,106115691372716),(1304,117657945956485),(1305,1013428677844263110),(1306,869299193365397661),(1307,1013430327178879174),(1308,468429892288282644),(1309,140202833797310),(1310,1148541614467588279),(1311,140200686035104),(1312,8412580035474758303764),(1313,1013416030843027613),(1314,13356163207),(1315,38387490413869084560539692),(1316,468430992404308006),(1317,16711999704),(1318,972869339471618183),(1319,869295345208918173),(1320,106115154485408),(1321,1013431976446255264),(1322,1013428677844263072),(1323,1013428677172789405),(1324,8302021240249377882269),(1325,12282282007),(1326,972865490711134341),(1327,136904701649049),(1328,127006345191599),(1329,3837386685925653004295),(1330,572025877857533981),(1331,896273507364388902),(1332,564567155771003225575670390932),(1333,140200686051494),(1334,1013431976379195542),(1335,103366240837765),(1336,8302003195060381991048),(1337,56630687973398),(1338,4649079455616703496238),(1339,17114652894),(1340,1787980734951243780),(1341,1062963874222170272),(1342,468418346275381265),(1343,106113610014781),(1344,127005875159175),(1345,1135032458745126981),(1346,495453140528324646),(1347,12282355862),(1348,309515538334588153195650924548),(1349,869295345141809302),(1350,140200014872726),(1351,544992186539229222),(1352,1144039658134085701),(1353,140200686051478),(1354,954848893111279751),(1355,139101174472878),(1356,562996688168853533),(1357,1135011022027219100),(1358,69827377872958),(1359,9297978754048064987190),(1360,1144039658134380649),(1361,15301812329),(1362,1026920778719633462),(1363,1013431976714764495),(1364,1148541614803321039),(1365,1026919679208005684),(1366,140203236188329),(1367,4612172464368527310884),(1368,3136320334185749331972),(1369,436895895045480456),(1370,56826191711672146827321412),(1371,118210788769887),(1372,382843355748802580),(1373,31131979875570177766735876),(1374,1787959290313760772),(1375,869298093987987519),(1376,468430992672219143),(1377,144131132672245765),(1378,454893802491289620),(1379,1783486482179801134),(1380,212944427136656475319624056836),(1381,3173083187703512612868),(1382,468430992873758767),(1383,572024229395554366),(1384,69826370846779),(1385,1216014784571498502),(1386,34088551628819),(1387,34088551653395),(1388,53332421550148),(1389,572010485097168925),(1390,572010485097603104),(1391,5963285945831363328468749115490310),(1393,45633893752854),(1394,4501496501875354673202),(1395,37479061866046405432672284),(1396,37478951172067865758367772),(1397,53332622827552),(1398,4464575992129231691817),(1399,69822679752751),(1400,468429892288643080),(1401,454910296977645593),(1402,247725470047715335),(1403,106113677893648),(1404,14646962519995230396420),(1405,12953534641),(1406,563003285440167968),(1407,563000536124137532),(1408,19345063877848428137775132),(1409,17114579151),(1410,175375997321260),(1411,4648867771589467684908),(1412,4648867771589669011500),(1413,990910679572709517),(1414,9500853508487851755403542096947454462464077398022),(1415,486445941273698340),(1416,68725651243067),(1417,68725651234845),(1418,30224768984008543076139012),(1419,722988418703555085364703068164),(1420,69827176046639),(1421,69825296998447),(1422,91883048187080092137390096),(1423,8707800048278948495422),(1424,3542180230654153293840),(1425,4021840617514677665853),(1426,1148557009106772159),(1427,486445941139406933),(1428,1482876),(1430,1837521980522930254),(1432,105559626096665),(1433,167679415926828),(1434,2361444477154332344336),(1435,3984965149810598518789),(1437,6752256010987735302238),(1438,19042574141505591390339090),(1439,11510708177673530382704159784512483238466725920772),(1440,140202632290487),(1441,3837386676580274069545),(1442,222852783928976735628062687248),(1443,68725651284027),(1445,468427692124086289),(1446,30239858483222),(1447,247725470584791078),(1448,37782953708079925550268453),(1449,38387232118904810627211272),(1450,468430992672809039),(1451,99512312635477),(1453,121332028120386471392262094857),(1454,105007051849766),(1455,11732696752056584101934),(1456,1148545463832150192),(1457,486445941273698372),(1458,1783478784793124940),(1459,100067705847862),(1460,468429892825489444),(1461,787368252881775604444546121774),(1462,1751951388109856789),(1463,4612172464368527114300),(1464,499956738612125704),(1465,999917878962077719),(1466,37480722140567033904218156),(1467,29319771904421380357472300),(1468,69825297129531),(1469,8191322747112812363911),(1470,139100435546166),(1471,3837377684776262672452),(1472,140203236507838),(1473,544992186538844167),(1474,14610114074992051601452),(1475,1837529677708247086),(1476,4612154448318535409705),(1477,572024229395554336),(1478,572025876515348512),(1479,1819489987478298665),(1480,20771662115917615945649282286008549382),(1481,32946549363266367393218604),(1482,787367948547166693104191651872),(1483,4648863265240792809516),(1484,74961665957369359715467414),(1485,292764215503298592),(1486,140202632208556),(1487,14905261979072094126109),(1488,3173159765939943784452),(1489,314465183056012789434441646124),(1490,50583642480708),(1491,140202632290476),(1492,140203706032305),(1493,468429891281420293),(1494,468430992873914404),(1495,3837386668332527419400),(1496,999917878961684551),(1497,999917878961037335),(1498,572025878461554743),(1499,3837138965954975301639),(1500,1824027674583752780),(1501,1783495277937418316),(1502,70126220825214540153864254),(1503,34088820334630),(1504,17114579046),(1505,53332018831392),(1506,227806659780211167906844811270),(1507,563003286044188704),(1508,563003286043754525),(1509,122060220317767),(1510,122060219670551),(1511,9297978721614351212598),(1512,54708505492010290301804612),(1513,106115489857681),(1514,68726725247067),(1515,69827377872990),(1516,9408974512256620175567),(1517,66498484090639526938181777),(1518,468427692862636064),(1519,31435871794158843363450912),(1520,563007134804754509),(1521,468430992874135631),(1522,3837386691975785865248),(1523,2990405),(1524,68726255427661),(1525,463906499438460975),(1526,463901001544548359),(1527,2089231806845254059076751080964100),(1528,468430992672694351),(1529,1765480330611507246),(1530,104465886994601),(1531,1148538315999994054),(1532,5172564151737207253092909745405990),(1533,563017030878896181),(1534,119859250946199),(1535,1747456585514975276),(1536,4021840609816753848364),(1537,53332622385169),(1538,571992890830938144),(1539,104465886920727),(1540,2089311044680134223620899460161575),(1541,140203236270257),(1542,3726535066004918345748),(1543,8486515702584237539465),(1544,123709689569486),(1545,972878135094837383),(1546,999917878961954969),(1547,139102986404013),(1548,7969808679346279424133),(1549,7969961814377993674887),(1550,1148524020133765273),(1551,126458804101254),(1552,1035946675980648582),(1553,1148524020469432480),(1554,8560329699376254730374),(1555,972865490711117959),(1556,55312193634059060834254911),(1557,55313042283380487756718167),(1558,140203303690438),(1559,5903665252851260727429),(1560,1035932380182200488),(1561,4575283472122610548773),(1562,1842020078028251140),(1563,28413077566733106960080900),(1564,468429893161099300),(1565,972895730301067399),(1566,563003285842878496),(1567,563000535318634528),(1568,52232909922324),(1569,30829748465705265861550086),(1570,8302034753247350628505),(1571,436884899660742676),(1572,9187491980684071280793),(1573,1013431976714305681),(1574,1031427680908943508),(1575,123709689569484),(1576,1148548761964372158),(1577,140202833731774),(1578,1139540462862344349),(1579,544758906216522944908151144581),(1580,8302034751047723122833),(1581,118761685901462),(1582,436884902143926289),(1583,140202632241307),(1584,8302034753246813757597),(1585,122060287959175),(1586,118761685573767),(1587,1013430876934611104),(1588,17593863946257),(1589,4686035998007800373303),(1590,292763116192899092),(1591,562980193548083220),(1592,139101979516989),(1593,292768064666312729),(1594,8302034753247350726816),(1595,1139516820744904864),(1596,9408852908468806017232),(1597,1071986467646464175),(1598,1139534415481462938),(1599,7969714099905612644361),(1600,571992890830938160),(1601,1148541614803345562),(1602,16711876777),(1603,571992890495352854),(1604,572025878730129458),(1605,62871706577752443885592712),(1606,7563957791726800871560),(1607,270246217769000985),(1608,2597141),(1609,56825417187140972093513861),(1610,1062977070777794597),(1611,1117020816129425449),(1612,1148545462288638128),(1613,8486502191785355886726),(1614,441397847553171506),(1615,563003285440184388),(1616,1044961020786090148),(1617,1013431976714305617),(1618,1648386740299874343),(1619,1148524020133838998),(1620,127005875314838),(1621,1144037465621381325),(1622,17114603727),(1623,468412297619251205),(1624,3837283092687923503141),(1625,562985691710398496),(1626,423386197419933718),(1627,8301958157414907936913),(1628,2089249138005804045390101610545156),(1629,47834460635158),(1630,1837528577726980174),(1631,38386715538020300621275180),(1632,1013431426824650909),(1633,727940178971584252433408524294),(1634,79171347292193),(1635,83569393803297),(1636,1842018980395655174),(1637,563003285440069692),(1638,140203705950380),(1639,423386197889835033),(1640,2535603286540910613948541442342918),(1641,563017029805056045),(1642,614085967227608350223638904980),(1643,230282539526668469289428901894),(1644,9408852905718818726041),(1645,1040457421293019305),(1646,16617114660564635238629881849370001412),(1647,563000534983090213),(1648,563000534513369133),(1649,65288229979346952348909700),(1650,121504558719036),(1651,562985691710201881),(1652,184665178586120209),(1653,65289927183388373549236359),(1654,17114652862),(1655,490949539357368390),(1656,27204004159657838140555282),(1657,140200484135007),(1658,1013416031782568089),(1659,1148524020670898357),(1660,572025879535558743),(1661,563003285574426644),(1662,118781573913557492344143916),(1663,6678284371163511226453),(1664,130618134431408136),(1666,1040437628137422984),(1667,70126220897281482859790470),(1668,7121298999746992775313),(1669,139102985756733),(1670,1148557006153957565),(1671,572011034853392434),(1672,114905475432480),(1673,4612122914324513988628),(1674,140203236565190),(1675,1139538264174731440),(1676,1148541614467260561),(1677,139101979811997),(1678,66498890031614532596768916),(1679,1148549310646378630),(1680,544996034964398118),(1681,544994935452770340),(1682,15101280465),(1683,292768063391211537),(1684,76469022657601430123618345),(1685,140203236532431),(1686,463926290647785513),(1687,31435871794148946349441060),(1688,454892702778163205),(1689,3837386660635610390535),(1690,463901001544704022),(1691,423386199433338905),(1692,55531511930965),(1693,22541666271252),(1694,391843406902665236),(1695,56630687506451),(1696,614086269754247217548077826200),(1697,33539064520742),(1698,3837386668333064380454),(1699,495453140528414807),(1700,495453140528439383),(1701,391843405828882440),(1702,139103322218702),(1703,255042852133805447216663412740),(1704,572025878461669447),(1705,4649011904371877331020),(1706,47832447107091),(1707,563017029335531597),(1708,15717068780756244143063044),(1709,468422195707240456),(1710,10773348927599706152964),(1712,14315123789751604518916),(1713,7969961813278951940243),(1714,423386197419933721),(1715,8301994206003069091976),(1716,68725986533393),(1717,869287647956467848),(1718,139644487065687),(1719,139652338819167),(1720,69825297096763),(1721,85771571437601),(1722,110016824845891427021455428),(1723,26296165952668867930267652),(1724,1148541614467629206),(1725,1013431975707672733),(1726,53332421533776),(1727,6198651001501764984857),(1728,563017029805154349),(1729,84023517582450822507331602),(1730,999917878961823879),(1731,999917878961578119),(1732,69826371084375),(1733,572017629976780822),(1734,38386900045993434027507756),(1735,544991085618315332),(1736,53332622811168),(1737,30829305680793252013326340),(1738,1144037465621504206),(1739,468430992672366599),(1740,1071983720276615337),(1742,14905261978522136944672),(1743,563003286044024861),(1744,4058752127205888016406),(1745,454892702778335252),(1746,954848886466486293),(1747,8302025743298779947161),(1748,67103352950413652806238343),(1749,29017651170518961356374044),(1750,29017651143494064922656795),(1751,247606143699950350403966746630),(1752,36573990994972750910038069),(1753,69824827506767),(1754,30226798337552225449451541),(1755,215419702678525960755936960532),(1756,454896551270432813),(1757,15717068780757343856017412),(1758,1783478785128718412),(1759,1648378493358686257),(1760,562996686692458525),(1761,1148548761762848940),(1762,27203967239140392348729348),(1764,391847256133115929),(1765,3726656680787848798228),(1766,117661570228361),(1767,130857387729062),(1768,3837377660034230853640),(1769,118209782268057),(1770,4095641109555126394930),(1771,463904850171043881),(1772,382835107062530056),(1773,3837386668332997222408),(1774,14905532195049400811564),(1775,8301994206003068993669),(1776,7969952794534355206277),(1777,8302025743848535761041),(1778,3210048751038498021398),(1779,549493036447842323),(1780,14647264289761727758386),(1781,423386199232012307),(1782,7969961830870668173448),(1783,7969961814378463568008),(1784,215426352397745645625091866628),(1785,28715308994614063085436932),(1786,8302034749398522790045),(1787,572008833883758630),(1788,391851654649405465),(1789,9187491977934352736390),(1790,1328595429071634469),(1791,3394583752918373408805),(1792,222852783929048802568889098284),(1793,38387232159450402621153321),(1794,468429893160902701),(1795,1842007985816510510),(1796,572013783833829438),(1797,31131795439656287464644612),(1798,4612122914324849532953),(1799,436884902143983641),(1800,1035949974583173326),(1801,38387232159441056772317225),(1802,309512213530320782689804173358),(1803,3837386693624247787561),(1804,25993934493259411985842180),(1805,161082346160172),(1806,68726725238869),(1807,968378385771577497),(1808,468400752277356569),(1809,25691666153874806527926278),(1810,126457663250599),(1811,2398315446753254703125),(1812,69827377856572),(1813,2109625644049131880372248789434372),(1814,2576175538225075449395465706487852),(1815,495453140528382039),(1816,572010485164728400),(1817,382843355748802585),(1818,56631157776435),(1819,454896551270432809),(1820,55531042127892),(1821,454910297111961625),(1822,2089231806845364757556692634509333),(1823,247715573369307155),(1824,6678284371163511267413),(1825,222852783928994738480156295172),(1826,68723436593188),(1827,572024229798355023),(1828,454910295635566617),(1829,68725584339012),(1830,68726255476821),(1831,69825901322327),(1832,25993897608793307228454916),(1833,67133437463520789185177407016944410668),(1834,48851583274180361919220573648344784919),(1835,3837377684775725506565),(1837,468427692728123400),(1838,69826370871355),(1839,562996686625349657),(1840,468418346275381273),(1841,2535548816574977482903601574953004),(1842,143617668984422448746939432964),(1843,68726725271643),(1844,68726724976693),(1845,139104060407869),(1846,117661570228375),(1847,4612122903329531928601),(1848,5719941592802475300182913255178258),(1849,391843405828792327),(1850,30829748429675369062522886),(1851,1819524072808636460),(1852,307038147393944828785136803868),(1853,4464575992130507022343),(1854,563017029469773901),(1855,8117540287059636330629),(1856,274849892356520640150032039990),(1857,1139540463197888669),(1858,1071986468787191953),(1859,270245118056210477),(1860,3837377677627222302761),(1861,554003234286264358),(1862,463918594066292755),(1863,468418346409598993),(1864,15052980065543490486348),(1865,14647106637931078631428),(1866,19647332235249081842475045),(1867,468430991934283783),(1868,468430992672546863),(1869,50583239294981),(1870,436895897461628957),(1871,14647097629632178044934),(1872,391835709247488007),(1873,15052957544796440379470),(1876,3837377657284981858309),(1877,3763586205431351590988),(1878,292768063861006357),(1879,427889798859579414),(1880,441403896880578610),(1881,14499388562457818710020),(1882,106113677893728),(1883,123616465476733266517180420),(1884,31435871731119442756968455),(1885,549962109153704292830125639209693422665772),(1886,68726724984891),(1887,37480242601799905253621788),(1888,572025877991931983),(1889,2515256504055548257719871319736324),(1890,12839492374438441771036),(1892,1751952487889862727),(1893,42788241224567475544499296963469074238724731139003534442770956306),(1894,68725584339004),(1895,563017030409134125),(1896,123314160257375714595717198),(1897,106115154411670),(1898,400220582430492951235215441899464352120836),(1899,99516003876888),(1900,727940178934492589958258294790),(1901,123709890871453),(1902,83571205636120),(1903,98961750958101),(1905,572024230267854903),(1906,436899746557763616),(1907,3689794720588882346055),(1908,302087596051928944325132083250),(1911,141571921717745186412815046549984075988998),(1912,436884900734509078),(1913,3431333108283651366932),(1914,123315119501576697106964502),(1915,15053115173532311601228),(1918,6198790622437203173461),(1919,564567155512712779746717704340),(1920,9500764294615695641006561732046626002703617163270),(1923,17282032998601409581726821136954605572),(1924,136128899390811753019663568973790565515292),(1925,68726725025851),(1926,766325601607584820784932305292845008233857394197324152837),(1927,222855504344233872805989597190),(1928,468400752277233669),(1930,970576426634427123838486642694),(1931,292763115857453076),(1932,1015908),(1933,9335079443514820132892),(1934,15053115172981817532478),(1936,4021858607171692167176),(1937,1783494178157273166),(1938,2576173057811192995662985037332508),(1939,2576081446922891215255984782090246),(1940,50512286591066231371096169223242743816),(1942,5963285941298518788792386056388614),(1944,2072676),(1945,1992356458997481521156),(1946,2072628),(1947,413796651754014567392019858821846929621004),(1948,222855504012169952133688647686),(1949,123709890199580),(1950,3837170491702525632548),(1951,382836208453361669),(1952,7121132345668179918944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad2210c421106d 0xdb61b684d70082 0x2022210c4211e31 0x5b406646b5838e) (w 0x1e361c1890282db 0x20360ed835f0605 0xfdc65e82e70da9 0x130c26285dd05fe)) (q (w 0x11c46f84ae183c2 0x2b841fb82e71657 0x78425484c505fe 0x2cbe09280c695c3) (w 0x18d259cc12509ad 0x83c6eb85d9052e 0x143c3328db50f1e 0x1f1c25482e30876))) (q (q (w 0x199419a87909693 0xb8c4ad85d90f0e 0x2d661f484c0866b 0x77c78b86c317fd) (w 0x2ffe17e82e70606 0x222c0328b8f176d 0xac43674bb78efa 0x10430b82410f66)) (q (w 0x2edc23884d70072 0xb9434c8bff176f 0xd5c78b82fd0cba 0xb9c7878df097ff) (w 0x291c2ec4d038952 0x1e143cf820b0aee 0x357e3c0874f1116 0x1e1c2ec82370865)))) (q (q (q (w 0x8ec11b82989b37 0x1d9c39d83a50866 0x11e423b85731b36 0x3c243328d5f08da) (w 0xbf40ed834f0d26 0x14bc54c8d0305fe 0x3104261853917fe 0x12625ffc4a9098a)) (q (w 0x82421982410566 0x222c20680650f12 0xe42194d038e9e 0x37c623684d71b8f) (w 0xb946818e5988e2 0x340a752c36d03b6 0xbf41a78f091be2 0x2ffc1b681db1d4a))) (q (q (w 0x130c29c852f1532 0x2ffe25484c51882 0xd841448f011619 0x8fc121866105ca) (w 0x77c00b82ff0606 0x310429c8bff0002 0x2c3625484c3098a 0x1c9c3648f2d09ad)) (q (w 0x12a417b836d0d8e 0x3c8a5ffc0db01de 0x12a41b686cb1656 0x1304595c0db01de) (w 0x2c3425482f717fe 0x340e228861697ff 0xd5c6708df18d3e 0x143c3324ea58f76))))) (q (q (q (q (w 0x135c0c88db51d4f 0x12a406d80ef0d92 0x373e31b8dce9b6b 0x2ffe5868bff1b69) (w 0x3b3434f8451176d 0x1a7a5dbc4a9168e 0x39646a94db58c2e 0x3b3457f84a91d8f)) (q (w 0x2ffc1b682f91276 0x108458684a9097e 0x2582770cd7f013a 0x15ac2b3869f08a2) (w 0xdb40ed82f91dc2 0x108458684bf17fe 0x2ffe2548d7f013a 0x3b86238812909ad))) (q (q (w 0x3324003843d0df6 0x3bae06d80ef0952 0x3bb620680650861 0x398e29c82b11cc5) (w 0x398c1e68e770aed 0x14bc3be874f0f3e 0x2e52731c5390a0a 0x96438a87630376)) (q (w 0x1e143db4b958e72 0x3be633286990c2e 0x3baa77dc3a51ce1 0x130428285391dda) (w 0x2746bf8b0d17fe 0x262a586c4a90842 0x7841b68ae11656 0x2746bf84a9161a)))) (q (q (q (w 0x1b546cd4ae18842 0x357c092846d08ee 0x1a4c784866509ae 0x14bc29c81db069e) (w 0x13144808c4105fa 0xe3479f8a990986 0x1762586c4a905c6 0x11b42164b2b841e)) (q (w 0x12fc7918bff88e2 0xe3458680db0d96 0x366e79f84a905c6 0x3cfc06d86d11691) (w 0xe345868cc90e9a 0x1ce25a4c4a905c6 0xbe41a782b91e7a 0x1674670869f0372))) (q (q (w 0x10f42bb844908a2 0x36d215cc7a905c6 0x10dc17182fb03b6 0x256c145823c9b6b) (w 0xbe41b08739040e 0x1e1c33286831b6a 0xae423884771656 0x366c2608ea51692)) (q (w 0x1b2c3dd874d0e1a 0x36c66486c30da2 0x2a6404e8d7f161a 0xb8c1c68f3f0842) (w 0x256a15ccae10952 0x1ce410389550516 0x36c1a783610da2 0xae40f0890105f6)))))) (q (q (q (q (q (w 0x2b841718f3f071a 0x3b5215cc4a90842 0x108626b8a73084a 0x1ffa570c6d50186) (w 0x1cac76c4b0d9a82 0x2c5c02084d69693 0x1c842068d9b80ca 0x36d60008e590efa)) (q (w 0xae4752cf35106d 0x3c0633b88aa9dab 0x2ec390872d0841 0x1b2477784d68843) (w 0x1084777c01f0952 0x7c1f48db50efa 0x3644a944218952 0x3c0e354866492a7))) (q (q (w 0x2b52782c6430d71 0xbac7818ad5824a 0x3c0c1f886d49e07 0x8fa784c4a90f1e) (w 0x355436a8021002e 0x3c3c1078f089e1f 0x135c01e8b169e13 0x1c6c3638127041a)) (q (w 0x3c7e15c88249e27 0x18a43308b5d0d7d 0x2d761078b2b0bae 0x1b52795c5490889) (w 0x2b5477a8319041a 0xadc75d4ef58732 0x1b2c3688ead0562 0x1efc77a81271aee)))) (q (q (q (w 0x2b54254801f1e26 0xf3a75dce030732 0x217a0c6c18d0312 0xe4435e485f8ce6) (w 0x8cc3468ed49deb 0x3cbe225842c9e5b 0x199279ec2e90cc9 0xa5c1894b5f96be)) (q (w 0x2cac2eb86350cc2 0x3d40784f43841e 0x3b9421e4f459aaa 0x7c6ac86d5035e) (w 0x2f45af8ad49dcb 0x7c78786d5040e 0x36f43c28db50ece 0x159c2b6856b087a))) (q (q (w 0xae404e84a907d2 0x1c7c0f74b5f8466 0x2d7c2104f0f8dde 0x159c2b582b901a2) (w 0x7ba5afc233013a 0x327c41b4f4784e2 0x2d7e79684a916be 0x3c430b83510e6d)) (q (w 0x16c437887bb0cca 0x1c84391871f04ca 0x10458b82410e32 0x14206806509ae) (w 0x10821a8c01f06da 0x12a472c83510a1e 0x3b5415c809d01a2 0x3c1a1a8c4bf0466))))) (q (q (q (q (w 0x2f426b8665084a 0x3442548eef0176 0x143c00f82330572 0x34415c809d0842) (w 0x3aba39bc3510466 0x2741a887371e66 0x12a411980d1003e 0x11c46cd435187d2)) (q (w 0x1ba437787490e3e 0x1cde002800101e2 0x11c47738c891aa5 0x3ccc6ac84d7017a) (w 0x1d3c3698ee0962f 0x7476c87270e5a 0x1cdc58b80030026 0x14f42828539162f))) (q (q (w 0x12a476a83510982 0x8cc04e80d10572 0x103426b4c8996be 0x39662548d9b824e) (w 0x1a5c76682730c2d 0x10f4119809d0a1e 0x3abe72c86d50f76 0x1744148f410fe1)) (q (w 0x11c426b81191ab6 0x34425480d91d5e 0x2d7c0678233013a 0x3abe00f84bf1912) (w 0x95419486170d39 0x1e143b387b7074e 0x354c28786650f0e 0x263c1398cbe8d3b)))) (q (q (q (w 0x81c34e85711276 0x356405e8d5515aa 0x35dc26b84711cb2 0xae404e84a91d5e) (w 0x32245af823301a2 0x3cb441b801f097e 0x14e441b469d87d2 0x1aba3b3c5051aa6)) (q (w 0x35641858f111b7e 0x8343e28f030cca 0x1bcc7a2877d0f0a 0x19fc29e85391e46) (w 0x34415c84a90e9a 0x3966119809d0a0a 0x8cc04e8767106e 0x1a742608b5f1e5a))) (q (q (w 0x10b23b3c4a91912 0x1d9c238846d0d3a 0x3cf234ec233013a 0xd9430b47678d06) (w 0x2b0432c86970d36 0x1d2436a8a730f66 0x61c34f4b5f887a 0x2d7c22484510b3a)) (q (w 0x2742b3856b01b2 0x327c00f852f0466 0x2ec0784b5f8952 0x7c21e86f314e6) (w 0x3ae438f8d5c9913 0x3c46ac86ef06da 0x8cc06882b90952 0x764157823c8e3f))))))) (q (q (q (q (q (q (w 0xc7a6aec30707b6 0x28fc6ae8871040a 0x3a34412884f0752 0x1a7c0d183450e3e) (w 0x322422484510b3a 0x14bc64f801f16be 0x33c15c80d10952 0x159c2b6856b0d3a)) (q (w 0x3cb441b8233013a 0x2d7e47287f0909f 0x32260e281d3102d 0x2d7c6aeca51104d) (w 0x34441288291d5f 0x213e42782330572 0x3d0a75cc11914e5 0x1efc2058b2b08ee))) (q (q (w 0x27436a874d1e26 0x298c11982b901ea 0x213c34e820f1aaa 0x1a7679688370952) (w 0x32240ab805d0865 0x40451f8820909f 0x11b426b8119109e 0x2746208d5308e2)) (q (w 0x130c67d8c890a72 0x25fc41482330952 0x734586484f8d3a 0x12dc42787ff0fde) (w 0x1594068867b0996 0x33ec4148233013a 0x12a4261851f12fe 0x8cc78f484f8d3a)))) (q (q (q (w 0x213e7968837109e 0x3c22531ceaf1049 0x12a43a6877d1b6a 0x2742b985710572) (w 0x298c757c5390466 0x34425488db098a 0x15b4414869d0572 0x3b54119809d109e)) (q (w 0x344210469d8466 0x2742b3856b0572 0x213e2548c9f0466 0xd747728c3f176d) (w 0x34415c80d9035e 0x14bc04e85670ad6 0x12a464f82330d3a 0x2ede746871e94c7))) (q (q (w 0x2b5418c820d1dc9 0x90c7a3869e9d1b 0x1c745c7842506b6 0x15ac6de877d1116) (w 0x1a7a770cb470ace 0x1124228859d078a 0x135c74683971dc2 0x7c4278a631aee)) (q (w 0x15ac2b3852f193e 0x34415c809d0952 0x3bba427c69d0466 0x3b3434f84511b6a) (w 0x36429e835d0982 0x34415c809d0952 0x3c2531c69d0466 0x327e002836d1e1e))))) (q (q (q (q (w 0xd4438f80bb14e5 0x12a4260801f14c6 0x135c2388d5286a3 0xae42548dbb0e3f) (w 0x274282884f01a2 0x1bda746c5390466 0x135c67ec12919fa 0xac415b836b08e2)) (q (w 0x1cdc74680031e22 0x12a41a885050a72 0x8cc06882b9013a 0xd46531884f0d3a) (w 0x3d1c75683110479 0x1b4426b8719171e 0x15dc1c684710d86 0x1a6c34f879f0cba))) (q (q (w 0x2c4c1ae8f131d9a 0x12a406c80eb0a7a 0x1a7411982b9013a 0x15da3cfc351109e) (w 0x1cd43d187851d4e 0x2f46aa820704b2 0x135c2388c9f1ab2 0x11446a947a39aee)) (q (w 0x1e8c1ad8ecd0d3e 0x11c45db8b47109e 0x130400f8d7709ae 0xd44068879f0572) (w 0x8cc04e84a90d3a 0x12a46bb871e8f47 0x1e7c1a8884f0572 0x14e4119809d0a0a)))) (q (q (q (w 0x37a439a4b138f46 0x327e1a58693176f 0x1a0c0dd8715171d 0xc4464f8ef9079e) (w 0x11c426b8de9861e 0xadc15e820f06d6 0x2c4c78880f50562 0x12a43cf87a30a72)) (q (w 0x1a7411980d1013a 0x29ca1a8c351109e 0x39f458b87371b76 0x15c44278a630cfe) (w 0x3441a884a90572 0xdaa39bc233013a 0x1cdc78882b1056e 0xae425484210982))) (q (q (w 0x15cc2b8884f01a2 0xd4433f8e7d013a 0xdae53182330d3a 0x3aec7018e590981) (w 0x12a41a8857306d6 0x1a7411982b9013a 0xdae0dd83d086a3 0x7bc11e8075051e)) (q (w 0x1e1c15887230e2e 0x19941ad8f07193e 0x8e41b544218d26 0x1d8c1d5843300ea) (w 0x82c39c82590e2a 0x1b2406184210bb2 0x11c4236847709ae 0xd6c1a58db51aa6)))))) (q (q (q (q (q (w 0xac415e8b9486d7 0x1cde03a81ba8843 0x9040f787210e2a 0xa3c621479f847a) (w 0x10841e683d30f3e 0xf4a210cef90d06 0x10cc03a82390376 0x1a6430b87bb0e2e)) (q (w 0x10842e985d90cb2 0x1c5474781ba8473 0xf341e983ab0eca 0x8e412a8253056e) (w 0x11dc26b86c90186 0x36d46a9847108da 0x310406882b906d6 0x14e44bf8cfb013a))) (q (q (w 0x1a7425483510986 0xadc67e42398466 0x3c3412184d70562 0x33ec0018021002e) (w 0x14e42628db512fe 0x1a741a88c410986 0x8cc068809d0572 0xd6c6af436b8952)) (q (w 0x1cdc12143ab8696 0x1a6415b827107a6 0x199477383ab1cc6 0x1c8c397871715c2) (w 0x8e42b9867f0e9a 0x34415c8db506d6 0x33ec04e8c41098a 0xd44261853912fe)))) (q (q (q (w 0x8e6119869d0952 0xd6c1b5c3970e71 0x6ec5c78d9d07a2 0x1c3c3c780750ece) (w 0x25fc78986d11ab6 0x11dc59582b91b6a 0x354c23884d7024a 0x33ec62084c51d5e)) (q (w 0x3441a884c30a72 0x12a4119869d013a 0xaf46f443ab8472 0x90c11f82b1056e) (w 0x2cac1d58021002e 0x354c238847709ae 0x33ec62084c51d5e 0x12a4261853912fe))) (q (q (w 0x2741a8869d0472 0x8cc76a823301a2 0x90401c84d68473 0x12a44c5823886a3) (w 0x8e425486888757 0x1a266048d2e8843 0x354a34ec2c115bd 0x95c794479f8a0a)) (q (w 0x1c441778093037a 0x1bb45a886e30e86 0xdb412086e90dde 0x3ccc020803901e2) (w 0x11b423c84d70176 0xbbe30a879f08e2 0x1c0c39887611df5 0xa2476c87270e52))))) (q (q (q (q (w 0x395c07a86610b5e 0x4009801d1d52 0x1a3c30a82ef0006 0x27428284a916de) (w 0x8e4297853d0a72 0x12fc11980d10572 0x2ec38f42ef8756 0x27428284a90e3f)) (q (w 0x8cc1d5852f0a72 0x10401c82408f3f 0x6f426b82571e6e 0x11b423c809306ce) (w 0x1d0c3ac871108e2 0x1bc437687490dc6 0x3c46ac86e90dde 0x2cdc2e181dd0f3e))) (q (q (w 0x141425482ef0d2a 0x14bc29e8539013a 0x8cc06882b90472 0x2a72049c3ab097e) (w 0x8f4177c293051e 0x1a74371c67f1632 0x18545a88ed900ea 0xca44b1469d96de)) (q (w 0x170c0ee836704ae 0x19942d7869d0d2a 0x1f1433f8005017a 0x16bc76c469d8efa) (w 0x4009801d1cae 0x1d1c34e86ef81e2 0x1d3439786f30eb6 0x141425480930ae6)))) (q (q (q (w 0x8e429e8539013a 0x12fc11980d10572 0x1a2439c40938756 0x1a3c30a866505da) (w 0x2b92176c5af0b7e 0x24c71c46898d1e 0xd42049c2390952 0x1b3c5c784710412)) (q (w 0x356437486f10e92 0xfbc11c435181e2 0xbb45a885bc8d3b 0xa3c79c42ed8b5e) (w 0x1c7a3acc23d079a 0x1ca4377471f8a0a 0x2d2437d46ef8dda 0xdb46ac81290026))) (q (q (w 0x6ec59e83ce8df7 0x9045b782bd16a2 0x10401c82570696 0x740ee8d5906a2) (w 0x11dc26b88e10df6 0x1bbc3888f2308e2 0x12a434e84c50e3e 0x8e408980d10572)) (q (w 0x24c1d585050842 0x1d6237dc233013a 0x185434a8d8d1ca6 0x1df43e285c30dc6) (w 0xf42371c5050ae6 0x2e3c14982410e6e 0x2dbc357834b1116 0x1b8c0ee8b511cee)))))))) (q (q (q (q (q (q (q (w 0x2ec05e84d705da 0x12a4002869d098a 0x15cc3be867f0842 0xeac28282390226) (w 0x34437d874d0e2e 0x7761198093013a 0x199434c834b0e65 0x1b2c1b685b90b76)) (q (w 0x77437784c507ee 0x1bec2b9867f0f02 0x27425483ab0a0a 0x8e408980d10572) (w 0x262a049c2330126 0x12a404981dd8a7a 0x32fc6a940938472 0x11c41f78b8905db))) (q (q (w 0x12a40928ad509ae 0x14bc11c80930226 0x1086119809d0a0a 0x3b2a371c65d0d31) (w 0x8cc04e84a905da 0x1bbe11c80930226 0x1c54052c1bd0149 0xb0237dc739166a)) (q (w 0x1c043a1870d014a 0x1bec19d80c10e0e 0x11b423c84d70622 0x3d410386ef08e2) (w 0x356400980191d52 0x185434a86610b5e 0x170c2e0836d0d1e 0x141429780d10572)))) (q (q (q (w 0xeac2108233013a 0x24c254869d098a 0x3b2437440198472 0x746bb80f109ae) (w 0x108434e84c50032 0x27425483ab0a0a 0x44c11980d10572 0x1a7a00cc2390126)) (q (w 0x77400c40a58a7a 0x1cc200cc2390952 0x6ec38787031ce2 0x11c426b8311079e) (w 0x3d415882bd0dde 0x19842d78d591d52 0x34415c85c106da 0x274282852f0032))) (q (q (w 0x1314210853d0466 0x1a3c04984a90d3a 0xeac34a82390c2a 0x2d4417483508377) (w 0x34430a81bb003a 0x141400c81130572 0x108429e8233013a 0x12a434e84c50756)) (q (w 0xd42049c2390126 0x2dbc59b834b06b6 0x108434e84c50126 0x12a41d585050a7a) (w 0x8cc15c809d01a2 0x6600c82390226 0x6600c82331da9 0x23fa049c9530989))))) (q (q (q (q (w 0x130a04ec37b039a 0x6441140d181ce 0x776171838c8377 0xdfc1d742399992) (w 0xae616e83e307ca 0x34e41a8c6771061 0x108675a88088757 0xeac347cedf0fe1)) (q (w 0xf9416783ae8d3b 0x1a7426146ef87be 0x33846d7469d8952 0xd141d482e303ba) (w 0x20240e283e507c6 0x209441b80ed01b6 0x322237dc0190952 0x1bea38fc91701da))) (q (q (w 0x1a740dd835105ba 0x7d465046fb9a72 0x338444547338c16 0x12a437d84c28e6f) (w 0x10e42bb46fb9052 0xce42604759886e 0x2d0425488270246 0xce63468edd01aa)) (q (w 0x1fdc0ee8cc91da1 0x2d04254833901ce 0x12a42b585670986 0x1fba19cc5650df6) (w 0x39c07687ff066e 0x19ec26584b71e6a 0x1bec19c88db0aca 0x38419b88208673)))) (q (q (q (w 0x22942618807096e 0x12a426583391ada 0xcde37d85650cf6 0x215c1be8c4d1061) (w 0x3bf406787f101ce 0x1bec19b84a90986 0xebc47d83e2866f 0xce6377838106e6)) (q (w 0x1bbe26186730e3e 0x25a419cc8f10671 0x12a40dd8673104a 0x211238fc6fb066e) (w 0x1c7c37780190cde 0xcdc37d84a91a72 0x66c1a088fa8ddf 0xe0c2ad893107be))) (q (q (w 0x33c42f80ed1042 0x23ea38fc8a503a6 0x1e7e1f283df075a 0xdcc54b88fb0761) (w 0x1c7c26143b18f3e 0xcdc377884b1ada 0x20a437d80190952 0x1a8432286b8866f)) (q (w 0x39c3fb46ef8b52 0x8e238fc84d0df7 0x49c5a642398952 0xe5c56a83d10d96) (w 0x2d1c61f87388f47 0x330a3d1c7a3109f 0x16ec0f648579582 0xbec670871d10bf)))))) (q (q (q (q (q (w 0x1a6c228865d1b7a 0xf3a48bc3570d3e 0x213e42783d30516 0x21bc4b1c3570d3d) (w 0xf1446a4a63909a 0x21a246ace7d0d3e 0x114446a4adf8cee 0x20c246ac4a90982)) (q (w 0x197417d4ae19316 0x209448b883695cb 0x130400f80190756 0x245e19b88db0952) (w 0x11c441389dd0fe1 0x12a448b8b139aa6 0x2cde21284c0962f 0x20c259ec4a909ae))) (q (q (w 0xf1418c80451512 0x1fc406a8b3d02a2 0x7e44138d7709ae 0x1a6c1a2835d060e) (w 0x7c06782f1066e 0x3bf446d84a90982 0x2a2658b850f0876 0x12a426085b31505)) (q (w 0x26b2544ca891e02 0x12a42608adf0b66 0x6ac03c8d5a95bf 0x1b0c36886d9109e) (w 0x2ec6bb812706ba 0xbc400c847109ae 0x236c25484c1003e 0xe5c18c484f8286)))) (q (q (q (w 0x356437480450d9e 0x1cec3c34b1781e2 0x19941cb85b50b9e 0x2c5c05e8ad51aaa) (w 0x36041ae8d7709ae 0x354c2878e671d9a 0xcdc5a38adf109e 0x130400f82f1122e)) (q (w 0x20dc0a188db0952 0x1e943d140bd9512 0x35dc2bb88d50f42 0x10dc00f869f06ba) (w 0x12a426084510872 0x2f42548b588b6b 0x174c300886a817b 0x21a423884770b8a))) (q (q (w 0xbec0ec85bb1aa6 0x1a6c766865d0cb2 0x213453183570c22 0xf9c48b8019107a) (w 0x12a419b80bd0982 0xbec2dd8dae8f43 0xb8c4b1835719c2 0x130426180db03ba)) (q (w 0x1e8441287a38952 0x1e8619b80bd0032 0x114453189630b69 0x130426189170f42) (w 0x16d62548337017a 0xbec6d782650799 0x1994109878e8f43 0xd1c1a9868b0e6a))))) (q (q (q (q (w 0x16cc19a83110f42 0x11c423b84d71506 0x1b2c00c84a91aa6 0x1ea417187590da2) (w 0x1a2e2e78218866b 0x134418a8317072e 0xc4431a85d88eb3 0x1ce2426c2e30f42)) (q (w 0x2134427c34706a6 0x2a0c2d9878f17d6 0x143c332875909ae 0x1b4439683350876) (w 0x8e40ee82e30f8e 0x16d4437885d01b6 0x130400f89170032 0x12a419b80bd0986))) (q (q (w 0xcd669c8830817b 0x16d63ff80e710a9 0x1a6a396c7bb0c2d 0xeac412475995ca) (w 0x3b347638eea8757 0xeac4b1835708a2 0x236c260869d0286 0xc2448b83370952)) (q (w 0x2a3a05ec837017a 0x171219bc8e1194a 0x1fd21d5c60b0c36 0x1a764c687ef01da) (w 0x1afa426c0e71001 0x19bc05e48558c52 0x246c40440bd866a 0x20240e187d690bb)))) (q (q (q (w 0x1bbe1bb86ee91ab 0x1a3442e88091e76 0x2f248bc6bd0772 0x12a4589491b96ae) (w 0x20dc05e85390a0a 0x2ca2531c91b0ce6 0x2f42828d530a72 0x1746ad4a899236)) (q (w 0x46442e810102ae 0x2a2440484711976 0x2ca2531ca631236 0x298e05e8a630a7a) (w 0x3bfa544c91b105d 0x71c5ce8a8f8cee 0x6477e880b0202 0x8142ec883295bf))) (q (q (w 0x32ec08c83231952 0x14146a9847108ee 0x14f456f80bd0a72 0x298c2b280bd0a3e) (w 0x23aa48dca891236 0x23ae1dc891506ea 0x2ca2531c2230645 0x14e46a9491b9236)) (q (w 0x11c405e85050a5e 0x246c41249df93be 0x2f4297882e9237 0x2b541998b2e9513) (w 0xbfc26280210d96 0x12a40ee82e30472 0xbc434743338e16 0x2b7c37287f095bf))))))) (q (q (q (q (q (q (w 0x48c3e746e59236 0x1b96372882e9627 0x3cc473d8a7710d5 0xf544144b1790de) (w 0x2f021eac8f3106e 0x20dc59ecf311cf6 0x2a242b58b2d1992 0x2d262b280bd1236)) (q (w 0x16bc59fc347167d 0x29dc173886b05fa 0x131479883f70d96 0x2cfc17e4b5790de) (w 0xfdc2d786cb05ce 0x12a45ab4b3f898a 0xce44308b490aca 0x2a244378019107a))) (q (q (w 0x2cb429687810666 0x141429886e50ad6 0x159458b891b017a 0x14b43c083331512) (w 0x246c298856b165a 0x2f0219cc0bd0a0a 0x12a45a48f31167e 0x1e0454483d5106e)) (q (w 0x15ac282891b0a5a 0x1b9419c80bd0a62 0x2a2441b8b3d0aca 0x131219cc82f0aca) (w 0x15dc22787a91992 0x1e5a1eac5051aa6 0xf54762879d0666 0x15de25481dd0a0a)))) (q (q (q (w 0x3504372c1cd1051 0x159433d84cb096e 0x202405e83390a3e 0x1a3c1458db68f2f) (w 0x68c1e783d30fe2 0x159458647a985e2 0x1c640f64a898b1a 0x1b0c2dd8271161b)) (q (w 0xc0c32e80210d32 0x48408e8e3305fa 0x2a2258bc01901ce 0xd5c65d8b170f52) (w 0x12dc6a984710f2e 0x141428f867b0996 0x14e419c858d1236 0x99c1b44797817a))) (q (q (w 0x1c5c0df82e5014e 0x54c17f83030eb6 0x5c010801b0f3a 0x131423684791d8a) (w 0x39c761800107aa 0x163448d80bd0952 0x86c14c401b8672 0xf141a987250d9e)) (q (w 0x1e5417285d30792 0xc0c238847908ee 0x150c0a982ff0ed2 0x5c01080011d7e) (w 0x131400d8ec3089e 0x12a43cb87f101ce 0x246c05e85050032 0x209a00dc3390b1a))))) (q (q (q (q (w 0x1f2a053c8291682 0x9bc016808f056a 0x1b84382816b031e 0x231c18180210d96) (w 0x4740538355034e 0x354c23884d70242 0x159425487f1098a 0x3b419c858d0a0a)) (q (w 0x2f400d853b1236 0x203c15c88608037 0x307441f408f907a 0xae4414421b9016) (w 0x2174047821b1012 0x336c43d408f8b1a 0x6c00c808e8437 0x12fc5ff408f8672))) (q (q (w 0x13146e38cd68573 0x11c423684d70572 0x163428284a91aa6 0x14e419c801b0286) (w 0x23c48d8357017a 0x10b401e83d488f3 0x21ba1eacbff086a 0x3c1443545439172)) (q (w 0x150c216840b0dde 0x11e443785a90916 0x6c35a851f0aca 0x20ca23cc0bd0672) (w 0xbf43308ca90ba6 0x135c08c88230572 0x12a46a9847108ee 0xce42c685050032)))) (q (q (q (w 0xd5c05e853908f2 0x20da047c08f1236 0x11e4047858d122e 0x202419c801b0aca) (w 0x23e2b280a68037 0x11c423b85d31781 0x19842c685651aa6 0xce4282808f1416)) (q (w 0x2f400d853b1236 0x1b0c1b08b0c8037 0xfbc1f88cd71202 0x354c23683d5097e) (w 0x135c09285390a0a 0x141400c8d5308e2 0x14e425481dd0b1a 0x2f448d801b13be))) (q (q (w 0x1a2c332408f8672 0x2f404785768573 0x246c00d83390b1a 0x19942dc81ec811f) (w 0x1b5436187910e32 0xd340c2835f165e 0x240417e84c50042 0xb8c04780ed0a7a)) (q (w 0x12a448d801b03ba 0x6e05e85050032 0x20e2047c5af1985 0xe0c3cf401b8036) (w 0x34dc3f840bd839a 0xce6393808e830b 0x33521eac4850d71 0x236c06785990346)))))) (q (q (q (q (q (w 0x163433d84cb096e 0x233a23cc8bf0232 0x10c71145438c46 0x1fda345c4d30aef) (w 0x1a0428a46b5944a 0x20cc3028c2c8dc3 0x2022377c4030816 0x1bbc0dd47698202)) (q (w 0x1e4615789088ddf 0x6c25486ef09a5 0x10140c880928037 0x2272049c5290952) (w 0x388a377c89f19b6 0xb9c0c847958286 0x3b3425482fd098a 0x1e8c2028f228f2f))) (q (q (w 0x2ec07786cb0f2a 0x10c00c83570f2e 0x1e5e1a98db88f2b 0x1e8e5418cdb115d) (w 0x335a3d4cf230981 0x1e8c43748b986aa 0x6e00d88388f47 0x2a5a467c5311041)) (q (w 0x862484c79f1516 0x355456a8917851e 0x30d4235843c9237 0x3942cd8add1b22) (w 0x22fc3f8856d028a 0x12a400d89590ada 0xfc461b8ed693bf 0x113c67d856d1b66)))) (q (q (q (w 0x277c2618521098a 0x277e412801b0952 0x15cc2b88a1f0f01 0x1fc407280d51cfa) (w 0x1d32512c01b0cfe 0x289426b8a89986a 0x6c25487f101ca 0x277c2108d5c944b)) (q (w 0x1fc24efca2512fe 0x20a451289df1626 0x277e4128b29104a 0xc5c354839f0571) (w 0x3c8c36e42b9862a 0x1fc407286cb0ec2 0x11cc45f80430176 0x6c269867f0d5a))) (q (q (w 0x277c59481850952 0x19942e5878e830b 0x35c475e83310d12 0x1ab2198c67f0d5a) (w 0x1a2625484d31d02 0xcc434481250321 0x134c35684730efa 0x22fc29c8527098a)) (q (w 0x12a433f88bd11b6 0x61459486898036 0x20220c2c82513be 0x20bc570853d013a) (w 0x202204ec4a9189a 0x2741a2837b14ca 0x20da04ec01b0ada 0x15b447286dd98ee))))) (q (q (q (q (w 0x289604e89df8036 0x254e4a986d51d45 0x272512c0cf1449 0x277c512897f0ed2) (w 0x254a04ec1850376 0x20a2075c0eb01b2 0x23c204ec825013a 0x61447284790a62)) (q (w 0x9141ed4479813a 0x102c4a74245860e 0x9141a2893b0a4e 0x134c5eb8473052e) (w 0xe4408c8e7d02ae 0x12a433f88bd117e 0x61404e84790036 0x6ec23c86dd0376))) (q (q (w 0x102c09287a2848b 0x100c40f85290322 0x22fc46d84c509a6 0x4043448c770952) (w 0x6ec23c8245019e 0x2094414809d030a 0x6161498218813b 0x91610c872f170d)) (q (w 0xc642e88293008a 0x15cc25484d71b16 0x11e600c801b0732 0xfc426280130861) (w 0x1b761f88dc48d13 0x11cc2e882930489 0x641cc86b31bee 0x22fc25484d30086)))) (q (q (q (w 0x39436a42458036 0x740f5476981aa 0x200c2d785c10b7a 0x1da471c41eb9002) (w 0x1fc433b8831081a 0x12a400d84d70e9a 0x254e33988ae8b83 0x19cc455497f9952)) (q (w 0x17062e08b2893bf 0x1da4512c6dd0989 0x15cc2b884a90e9a 0x2d9c090811d0036) (w 0x7aa532c5c10fee 0x39454441eb8e46 0x1d341f781ea9517 0x2a2c00d80191002))) (q (q (w 0x46465486770036 0x7ae0dd8a650b82 0x20044018b83011d 0x2a241fb83509517) (w 0x13143a6872f1516 0x6c00c84a903d6 0x464654867709a2 0x7ae0dd8a650b82)) (q (w 0x19941e7832b0e95 0x16bc39386ab0d4a 0x277c4a98e5511c2 0x134400c84a9028a) (w 0x4740908a25023a 0x19dc65481eb0fe2 0x12a42e0811914ca 0x15cc2b881bb013a))))))))) (q (q (q (q (q (q (q (q (w 0x48c3f841eb8036 0x7ae0f5809d08f2 0x17064018cdb1001 0x36044c783ef0c2d) (w 0x39f43be87b9097e 0x26cc2f346a58cfe 0x209c4198225063e 0x19fc26b840314e6)) (q (w 0x4a400080f08e97 0x130429e874b0176 0x15c40dd84a90d4a 0x1d3437f86f30ae6) (w 0x6c04e81eb0286 0x13141f7835083d7 0x7ae25481eb06a3 0x103426b80390861))) (q (q (w 0x7ae0f58b288d4b 0x1a2426280eb1aed 0xe6456a84a90dba 0x1344093809d0036) (w 0x15c42b981eb08f2 0x2e42075c01b013a 0x4a41cd86f91e46 0x10c5bc867f117a)) (q (w 0x6c45f84a909a6 0x7ae14b86328253 0x22fc05d81291651 0x50c00d84a91b66) (w 0x3ba223cc09d01d6 0x1be6254867f0a4e 0xd46254847906a1 0x149c21e80e51869)))) (q (q (q (w 0x130433f8e7d0252 0x22fc25484c50176 0x25fc5b341298036 0x32a440144798232) (w 0x4a423c474b8fee 0x36cc26988bf0816 0x343a094c01b0952 0x30d41e584798f0e)) (q (w 0x4741f883ef0322 0x6ec205874b0252 0x134c021811916f2 0x27407588bf0952) (w 0x3ac12283510036 0x93204ec825013a 0x20c45b481d90c0a 0x174419822519b6))) (q (q (w 0x135c53984350806 0x13147758e230896 0x15c404e84a90d4a 0x28aa075c1430036) (w 0x4a641b882911ca 0x13120ddc2691155 0x27417884a90d1e 0x9a4075882684d3)) (q (w 0x55a075c4a90982 0x9a606780ed10ba 0xf321a8c27105f5 0x16a21e5c6af1b7e) (w 0x3ac411468f8936 0x9c40f640eb8032 0x1a961ab83030d32 0xe40d584990865))))) (q (q (q (q (w 0x5ac13784d7031e 0xb940f686dd0322 0xd54505830305ce 0x15b404e80190952) (w 0x1c1c3a78789097e 0x113c21e87230ea2 0xfc400d85730ae2 0x25b4414416b87de)) (q (w 0xfc41f786a5031f 0x6c33f809d0032 0x15b429e885d1012 0x113c21e8723097e) (w 0x9be00d85730ae2 0x15cc75f816b0251 0x9bc2b68571089e 0x2c641e641298036))) (q (q (w 0x4a609480ea82d7 0xd5c42e818f1011 0x27400d893b06c6 0x3c0fd83aa84df) (w 0x10ca1d5c131026a 0x64479d805d1946 0x236c06d80ed04d2 0x217457083ab013a)) (q (w 0x9bc41b88db01da 0x159404e84a90252 0xf9c00d85710ada 0x6c2b6882f01d6) (w 0x64417386f88253 0x4a4413426987de 0x9c4010885e8253 0x9be1ab86990606)))) (q (q (q (w 0x202441486e512d9 0x12fc13784a91532 0x6c33f874d0e46 0x20bc00c809d01d6) (w 0x1fc21d5c01b0ada 0x27409483ab01a2 0x3bcc4f843ab8952 0x1f3c61a80170042)) (q (w 0x113c21e84bf013a 0x1fc400d85730ae2 0x15c42b6844f1d7e 0x4a4075801b0ae6) (w 0x2b7c46d40eb8756 0x209c094809d01d6 0x3c8a075c0191046 0x130406d80ef0d96))) (q (q (w 0x9bc1d04129898a 0x1df438e875f0662 0x12fc2938f230e9e 0x4a414b867f1cfa) (w 0x134c0218bd708e6 0x3bc4ca426f8952 0x130c6698d7101b6 0x10c14b826f1276)) (q (w 0x22f445f84d317ae 0x6c00c84a90cfe 0x22ba137c0eb013a 0x89440d887b017a) (w 0xcc60738576817b 0x12a445f84c509a6 0x2eda1d5c0eb013a 0x335c364835305ce)))))) (q (q (q (q (q (w 0x3c9473c839b0d0a 0x2de4021844f0952 0x15de20583ef07e2 0x39e405e86851675) (w 0x2e1c6c440bd8b1a 0x15dc73c839b186a 0x102c1f8844f1e4a 0x14a417988b88aef)) (q (w 0x15dc1f88043089e 0x12a4269801b1b66 0xbce04e80eb117e 0x86c52045778b1a) (w 0x242461b8b5e8437 0x1e8c10d80bd0a52 0x12fc1f88db30816 0x100c08c858d089e))) (q (q (w 0x22fc2bb84a909a6 0xeac13780eb0036 0xb9c0f682fe817b 0x335c364872306a6) (w 0x27400c82f3165a 0xfc445f8043097e 0x134c00d8db307de 0x338a179c0eb0952)) (q (w 0x1b2447880b914ba 0x1bbc29881190286 0x102c27d82f30436 0x132c25b83f107de) (w 0xeac25f826f0cf6 0x10c2018143017a 0x3ac45f84a909a6 0x148461b85c08437)))) (q (q (q (w 0x36cc201840b0dde 0xfc41f784a909a6 0x86c05e801b089e 0x2f641380eb0756) (w 0x344075868b117d 0x27405e84a90986 0xbcc71184c4817b 0x3bf46bf809d0f2a)) (q (w 0x22fc25484d30086 0x9a2068c0eb017a 0x19fc73e81290a4e 0x2122094c4a91b66) (w 0x20fc0e981291456 0x3bf404e801b01a2 0x12a42698043107a 0x3ac00c80bd117e))) (q (q (w 0x86e71184c281a3 0x10c6bf809d01a2 0x2f445f84a909a6 0x9b40f640d181d6) (w 0x1c8c17f82fd04d3 0xfbc0c88b2d05ce 0x14842548db307e2 0x134c00d83ab097e)) (q (w 0x12a4068884301d6 0x86c00c80bd013a 0x134c0218d7f013a 0x3ac05e88bf0952) (w 0x1e1c6d88db8817b 0xe743988cbd0cca 0x1c9c397828f0d52 0x102c15c8317062a))))) (q (q (q (q (w 0x15cc17184a909a2 0x1b74797843c81a3 0x135c34481250daa 0x12a40ee801901a2) (w 0x15cc2b8809d017a 0xe7c31940d18036 0x1f1c75f8f1d1b12 0x256c0c286b281d7)) (q (w 0x2a41338e86830b 0xe7c1ce8ad30e6a 0x115421a8079030a 0x1c9c0de80eb0896) (w 0x1b1c37387110db2 0x3bc11c86cb0d86 0x9141718019098a 0x6c094840b1b66))) (q (q (w 0x12a40ee89650126 0x2f404e88bf024a 0x1b7436a84788033 0x102c00c83f107de) (w 0x774171801b1b66 0x22fc09289650952 0x1e0200cc0bd013a 0x2cb429685210666)) (q (w 0x7746d980930032 0x259469b801b0952 0x2f404e88bf024a 0x15cc36e401981a2) (w 0x774260801b0ae2 0x12a400c84c301b6 0x2592049c09d017a 0x130426180931e4e)))) (q (q (q (w 0x12a40ee82e30032 0x6605e809d0036 0xdc200dc1cd12d9 0x24e3cf8a4f0586) (w 0x2763038c250bc9 0x2a60e384f902b5 0xc7c12382771229 0x34600c8834817b)) (q (w 0x2c02049c1cd0125 0x113c75f40eb84e6 0x61633680d08253 0x32400481350221) (w 0x6160c288248223 0x17820c8c52f0985 0x17421841bd8c76 0x8e60db89b68437))) (q (q (w 0x10b2122c4a70b59 0x13e4642426f889a 0xbce2978bd08573 0xc32199c565116d) (w 0xdd4183430d8a5e 0x15b445e41018202 0x112e06788da8757 0x312a22ac2930d5d)) (q (w 0xaac1bb44798396 0x17062b28a768aef 0x53a0b5c39b02d5 0x18a42f1463b80c6) (w 0x1a2e1cc88d88d13 0x2ae204ec2250139 0xfbc66546a58042 0x1b66522800e8d93))))))) (q (q (q (q (q (q (w 0x175a373c3931c01 0x222a377c4310076 0x131237cc5390a4e 0xd1455f45b98b72) (w 0x1d2e1478b088e0f 0x48c345474d862e 0x1e26303867c8ea3 0x20c2364c3570d91)) (q (w 0x14f469c47958cd2 0x1e8e29e87ee8f3f 0x1f3e0e2837107c9 0x265241ec4131a9d) (w 0x100c344485f842a 0xbfc1a981ec8d13 0x386c0f648b985fa 0x131409484c291b7))) (q (q (w 0xdae1c9836a9213 0xc0a4a9c3450341 0xb8c505497f802a 0x26de1368ae69367) (w 0x28bc1ee49df8652 0x1a84512c2dd0c46 0x293e33380d09483 0x2342532cdfd0431)) (q (w 0x125c53e48d183be 0x180c30488a694fb 0x2a260d98ce88c13 0x30c2545ce3910d1) (w 0x1f0a4cfc31f133e 0xdf44124abf901a 0xe2431f8ccc86fb 0x342c2ee438986ee)))) (q (q (q (w 0x3bc6984ad38606 0x2c06333883495bf 0x18dc6768b250c9d 0x17e44114b179816) (w 0x19bc5514b259062 0x293e5808a4f1653 0x22a2597c5f10031 0x9a446448a98cde)) (q (w 0x39c5894b3b936a 0x14760b8851c967b 0x375a587c5ef161d 0x8143444b3f8732) (w 0x2d5e42e85ac9693 0x39da5acc6d1109d 0x1840a84b5f8efa 0x2da6497815e80c3))) (q (q (w 0x16b25c3c2e51115 0xe2a5c4c4f9038e 0x76c17d438b867a 0x2e5628d817a9723) (w 0x13a25dbc0650481 0x13b460a4bc18b0a 0x23ce0be88f297a3 0x37b24afc5ef12bd)) (q (w 0x9ac5ba4bff89da 0x30262f98dda96eb 0x3512605c5fb1c2d 0x1448d4c1d8426) (w 0x28b61948a2c9237 0x3702612c5ed1a91 0x14c42ce4c2d86c6 0x310e1ff85c49863))))) (q (q (q (q (w 0x6c4626c07302a5 0x32a42428e6c98ef 0x5a264fcd9919b6 0x77c17f432d865a) (w 0x328e0d78c049943 0x5623d3c7a70d71 0x3b44074ca580fe 0x26e61e289b8997b)) (q (w 0x25646fb8b490d65 0x17dc00c4cc38ada 0x335e551801899ab 0x134a671c5f1114d) (w 0x17c443545c98b92 0x21662f8885899d3 0x2002671c5f719c5 0x71c08a4cfd8bee))) (q (q (w 0x2b4e0f08ad2822b 0xb2685c2e705fd 0xa46148830303d2 0x872687c12109a9) (w 0xc4264421d8076 0x34be527882a8063 0x293c69bc6711055 0x350648283ce9a73)) (q (w 0x3b626a2c5f90bb9 0x15c3e44d4983be 0x98204ec607013a 0x8946834607853a) (w 0x2dd65ba85be8f93 0x154e2a9855b1025 0x2e7a683c84f0521 0xd7c39c4b9f8692)))) (q (q (q (w 0xfcc4834d4f869a 0x31a483c1e91a62 0x115c2004d5b85ce 0x357e17282fc9abb) (w 0x144c20186290bcd 0x12c46c94d6d89b2 0x9b41948e749aef 0x352c49a828f1ce6)) (q (w 0xb8c4808dc9062e 0x2d242894d4b8246 0x13541cf8d769693 0x333e0918ccf196a) (w 0xd4c181826507a5 0xdce1b98afa9aef 0x330e2b688c51985 0xc5c6bfc04509b1))) (q (q (w 0x1b944084d81824e 0x36c615e82429b17 0x2b1a6dac1b5079d 0x13642898a7908e6) (w 0x2b1e3638f1494f3 0xfe26dbc14b0869 0x11242184db98ed6 0x18609080609b83)) (q (w 0x144c26a82971189 0x76c66e4a7994f2 0x35fc6674cdd83c2 0x90a667c123196a) (w 0xe545c74d7f9c4e 0x33726e2c3d3079e 0xe244884cdd85c6 0xbec0ed87349bb7)))))) (q (q (q (q (q (w 0x37b625784d49bd3 0x1ba40794df78ae2 0x7417d4dfd8d86 0x12c46f54e019bfa) (w 0x166c56d8b649bd7 0x12c426a4b659b22 0x256a701cdfd1e66 0x2bd270bc39f040e)) (q (w 0x74c5154af5824e 0x1ebc2ed83029c37 0x35c07486d08bb7 0x12042224e239a9e) (w 0xd141aa845b0aa6 0x389e1718e368aa7 0x34d2729c0e91a61 0x34b44184d3585c6))) (q (q (w 0x395632f84d29a5b 0x1f9a72cc1cf07c5 0x9741df4e63892e 0xebc6864e6d84b6) (w 0x96c4e34d0d8702 0x37c0d489fc938f 0x1eb61f387ac9ce3 0x2882739c57d14ed)) (q (w 0x102c4fc4cf399e6 0xe4442a4e79841e 0x39ee1ce873890ab 0x3672740c1cf1455) (w 0x14d42ce4d9d973e 0xac41e845358922 0x2e6e5cd8d9c9d0f 0x36c26cec1af1011)))) (q (q (q (w 0x16bc5f24db180ea 0x3a1e1cd8e869d1b 0x37f2688cd110ca5 0x83c6d04e8f9bd6) (w 0x15163cc85449b43 0x2b0a3ccc06b1869 0x1ac4f84ac380d6 0xd6415b83d280d7)) (q (w 0x7ae0f586ac9d47 0x1662753c65b118a 0x24d2292c5670a4a 0x2a5a754c18b0312) (w 0x2d41f283e30552 0x380670089349d5b 0x3a4a33cc6791049 0xa4c5f94e93824a))) (q (q (w 0x2fce6128a050e9e 0x10cc216801707f1 0x3ad61c987309d5f 0x3aee757876d1b79) (w 0x1b6c36384b11671 0x10b4219801700f2 0xf3a03cc40b1d2e 0x34c36a46db86aa)) (q (w 0x17dc40c4b3981c6 0x3afe2f888b09d7b 0x54a761c5f11005 0x102c4e0497f92fe) (w 0x3b1e61a87709383 0x29ca764c0dd173d 0x3a4c5f64ae395c6 0xe4c1b587350da2))))) (q (q (q (q (w 0x1b6e0d386da9d97 0x13625d5c06d1755 0x38aa209c1210826 0x351a715c40b1a7e) (w 0x1aac26c4ed18cb2 0x37e60918df91442 0x107276ac2af1901 0x3b5e2ef85e100b2)) (q (w 0x1b4276cc39b0799 0xc7a4f4c0dd13d2 0x2ec6fe4edd844a 0x2cce59982be9dbf) (w 0x3b860d781b70fa9 0x3b96343839d0d61 0x4041628a11048d 0x20c0e1809503ee))) (q (q (w 0x28461d98cec858b 0x3b9e0f085fb1871 0x2b2a774c52f0d35 0x17cc2e94eeb818a) (w 0x3bbe27584e08ba7 0x130a779c6390bbd 0x81c732494b9296 0x3be63088bfa9ccb)) (q (w 0x1e04791852b1bf9 0x11b472a4efb8d96 0x6dc2cd4e5597e2 0x1374522841c9dfb) (w 0x17842f283230c72 0x38c7328af889bb 0x5d257cc2e301a6 0xcfe065833f0326)))) (q (q (q (w 0x17b61f785ed16c5 0x209277fcc63083d 0x10b2780c8270d16 0x2aaa780cf0112e2) (w 0x20e2555caa513d6 0x17841028aab1e02 0x1a8433986490c8a 0x46419f81390806)) (q (w 0x384453b84e509c2 0x19bc622848b18fa 0x152422185a30b4e 0x54a322ca4f105a) (w 0x214c0398aab81ce 0x982780c7e10ffa 0x318c09f841f0452 0x188c32484e509c2))) (q (q (w 0x31f40b881930d42 0x5bc2d185a70886 0x293c780416f8a92 0x68c0eb867302de) (w 0x168c25386450b4e 0x100c21641938a92 0x20042fb83ef09c2 0x293c2d1848b0ffa)) (q (w 0x8a632285490cde 0x1a841d6864b07b9 0x32c19f813f02ea 0x168c63e84e518c6) (w 0x4fe2a485a7039a 0x224c03985f715e1 0x64c114813f0fc2 0x168c245866f094e)))))))) (q (q (q (q (q (q (w 0x64e3228a4f0a92 0x169c253813f03ad 0x4fe0b785490b46 0x4fc0b7c667112d) (w 0x21b209fc193149e 0x216c43e88b30d16 0x139408c81391496 0x31140b78e1114ee)) (q (w 0x110c5278193027e 0x10ca09fcd370a92 0x39420b7c151179a 0xbf401c806d05c6) (w 0x53a0c9c14d02a6 0x6c43eb41d78232 0x244a322c8290453 0x29041eb8a97067e))) (q (q (w 0x3c09e8b7a867f 0x19bc1fe81ff006a 0x5d412e83410136 0xfc13040358882) (w 0xe0460b403f945e 0x13a420f803f0137 0xd400680cb02e6 0x23419f80358116)) (q (w 0x19cc22181d5039a 0x13ac2788c7d0a92 0xd201fc57b027e 0x312c339808d0886) (w 0x4fc27584f118fa 0xd61d8857b0a92 0x2bec3118a2f07c1 0xd41c18e8302e2)))) (q (q (q (w 0x214a01ac03f18fa 0x1bf201fc851149e 0x3132045c897149e 0x20543f087fd01be) (w 0x68c01a867310a6 0x1f7a0b9c1d303aa 0x34e40b9417580e6 0x9e451741739456)) (q (w 0x7fe1c1893107be 0xec40738d451081 0x184452788930ffa 0x199c0458673007e) (w 0x734338866f03fe 0xfe01a81731d06 0x19c401f8d391105 0x15fc3474035806a))) (q (q (w 0x26241448242807f 0x54a0b9c1e100ee 0xeb40bc41ff8346 0x9e609d8321019a) (w 0x15fc27285a11481 0xf5c1d8859f1c4a 0xec465483210646 0xf741a188fa867f)) (q (w 0x7cc01282848687 0xf6418d8a25001e 0x5dc1d88343145e 0x4f401a809304f2) (w 0xfbc5b14025867e 0xf5c5fa8a9682ef 0xec4339808d004a 0x9669b84b70126))))) (q (q (q (q (w 0x1f841d881a31899 0x24c40a80e10592 0x9469b8a4f0ffa 0x236527882c804b) (w 0x2c6412040939a6e 0x131a13cc20903e7 0x372c4d442c9931a 0xb26418898d0592)) (q (w 0xb2440589d11089 0x1fcc6e588008593 0x19cc16487f50d3a 0x156c28f80251a6e) (w 0x200456987f48593 0x2b4c412433f8fe6 0x2c9416486730d3a 0x20c40128b011a6e))) (q (q (w 0x131430886d68687 0xe0671983450d42 0x2c9441d884507de 0x34dc34e833f0686) (w 0xb243398b01164a 0x24442224025804a 0x73401a803f067f 0x24c16480250706)) (q (w 0xd7c0f640258cde 0x9670d8024806b 0x13c40e98a551a99 0x12046088da6807f) (w 0x74c01f85a70af6 0x15fc62c403f89e2 0xd0e2508da68593 0x177a09fc57b027d)))) (q (q (q (w 0x323a1d8c641082e 0x25f435f43d786c6 0x1a2426943d99a2a 0x4c0a643fd97ae) (w 0x2d1c39a444182a2 0x1646e74481987e 0xd845c8459f9a2a 0x192e7478e028b43)) (q (w 0x175a339c5230879 0x2e0c0a8803b007a 0x27145a38e148d13 0x1fce5a683d08dfb) (w 0x544174803b1329 0x1fcc18a83190882 0x6443a444195ae 0x304c08a8a4c8fe7))) (q (q (w 0xc8419182a3045e 0x28d208ac4f90572 0x3240a047f5839a 0x21060d88a149077) (w 0x76432e8ef90b89 0x21161ab830305fa 0x38e2428c35705f5 0x22da429cee70cbe)) (q (w 0x13c42d5485b96aa 0x12bc28284d290db 0x23ee2278f2e912f 0x15d2489c4531b55) (w 0x160435c48e391c6 0x132428f869e92fb 0x2f4460f84e6931b 0x26324d4c4ed0272)))))) (q (q (q (q (q (w 0x10b24c6c3e70b76 0x238a512cbf1080e 0x3bc5644a358c56 0x222a520c2e301b6) (w 0x12b46c14ad388e2 0x2bee06d8e9e95e3 0x2d3610a840f0bb1 0x36c5bdc4ad0985)) (q (w 0x2fc623f841e9723 0x21b25fac9c30985 0xe74568486d8b02 0x305e07388529827) (w 0xbf25eac52317a9 0x1322349c65d0d26 0x16045364c1f8aaa 0x15ec2a385a69897))) (q (q (w 0x12bc2b88d0e989b 0x37c06985410da2 0x15063cd80e301ce 0x247628f891d0b79) (w 0x38e41a284c70cbe 0x35407286d098b3 0x343e03b8dd8991f 0x35162578e6709a5)) (q (w 0x318a60fc4f5183d 0x196c26b4da78af6 0x372e2538de289af 0x33fa531c13514c5) (w 0x3b44934de38a7a 0x34c3634e039416 0x16bc74c8bde9c2b 0xc064fa830097bf)))) (q (q (q (w 0x285270dc9f51c6d 0x14bc45a4a15836e 0x3a3e47484c09ca3 0x38ae03680631c55) (w 0x3a7e24885330b39 0xc2773c4171de5 0x1040a840318066 0x1dc0b7403380c6)) (q (w 0x28ce20b8a329de7 0x111277cc55118cd 0x3c0652a8ef9189a 0x3c0e139826b07a5) (w 0x23624f1c06313c5 0x32c0cb4f058722 0xd8c1814f078192 0x14640bd4f0981be))) (q (q (w 0x3a46748859882f7 0x38c786c34f1cc9 0x240447a85a101a6 0x2142787c2e3062e) (w 0x17f47104f1385c6 0x66450981a09e2b 0x1d363a683148333 0x17411b8a0902b1)) (q (w 0x284e22483f89413 0x307a78fc57b09c9 0x9941814c1f8206 0x199c4544f2384ce) (w 0x3c961ae8c049153 0x1bae29786eb0b39 0xefa156c2ad0141 0x1dc55943bf867a))))) (q (q (q (q (w 0x3c9e15582609567 0x2f4a794c76918ed 0x319c2224bd38392 0x19541408f2698cf) (w 0x30e2793c33d0cae 0x106c61d4f2d83b2 0x3cbe1b883e09877 0x16b279bc2e91cc9)) (q (w 0xed43e74f399982 0x3bfc5fb4f3b838a 0xab624482ac97ef 0x122603680630d95) (w 0x1382200c6750801 0x167c20e4eff89da 0x11fc4654f3d9a2a 0x100620084c89197))) (q (q (w 0x32aa5f6cac117d9 0x26fc3584cab887e 0x3d061708d08937f 0x3d0e31e85870d71) (w 0x7bc1f8801d0989 0x27561f489d49e8b 0x1ac2773c5ff1dcd 0x11cc21641eb83d6)) (q (w 0x3d1e2b7848d0d5a 0x10527a4c1b507a5 0x10562168435007a 0x3d2e2b7848d0b2d) (w 0x30127a6c41b09cd 0x4ec1914c05836a 0x3a161708e849e9f 0x2da73fc1071cfd)))) (q (q (q (w 0x170a7a8c1cf05c2 0x3a643574f5384da 0x31d62b28c749eab 0x30147abc26707a1) (w 0x3d660da83990882 0x2d92634c1b318d1 0x2c4694b659776 0x2f7c36584808017)) (q (w 0x2b34344899491a7 0x118c1ff49958b5e 0x38c70a4463805e 0x2f7e2358e54959b) (w 0x181e19e82770c0d 0x27c407180151201 0x178c26f83249c2b 0x53a26fc605044a))) (q (q (w 0x2f9c5094e558fb2 0x8413885bb1a06 0x35c414b89aa97cf 0x15c46c488bd03d6) (w 0x197c42b4d898cfe 0x10c242bc4d909a6 0x8aa7adc0770bfa 0x4d4540422b8836)) (q (w 0x3d7e3dd8d029ebb 0x3d8625585270dc1 0xa3423b8505129d 0x114c1e686b10d5e) (w 0xd5c49d867f17f6 0x1ec7 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,66498963579883003948662917),(12,66527433515093),(13,123708011634845),(17,8412530502476195242009),(18,139103321989303),(22,18135842856281024290144260),(24,990910679572848773),(25,21442624430087),(26,722987208338893936035987955716),(31,1139534415212847257),(40,13825794191),(41,126457663250575),(48,391835709717291015),(53,238713322386694149),(60,257522661221307960915172458512),(69,139104865665144),(70,16980295765),(71,727940178971597763232290635782),(72,247720521641435143),(73,2072790),(77,139102986444973),(78,9187518997881305768087),(82,563009332753956893),(83,140202631233590),(84,9187491944945446731924),(94,77075994693944123780792456),(96,1270064574820999191),(104,136346421878869),(110,1823973793681547270),(117,32945590042491546430193692),(122,468396903785209861),(128,815247201072816281),(136,7822243731756700311687),(137,563007134804648013),(138,616563661100736914985005031574),(139,468429892288651341),(148,37480242601799905253564444),(159,1139534415481471191),(181,572024227247915055),(182,628931575443754630663082508435),(183,67103315556981958162718728),(185,3837377660034163744793),(186,954842291477094409),(187,486445941273698389),(189,121508518387858),(192,139654956302436),(194,57180443811892),(198,418870503634346005),(199,100616052645952),(200,563003285440184340),(201,3173110225794890932244),(204,5111711971772587458231506138464396),(221,8412435941728367149110),(222,127558852403366),(224,68726725247027),(235,83014805782536),(238,391858251249393671),(245,13503588686185123004494),(249,38387896246718663949074440),(254,99517413433477),(255,88512363921416),(256,125355601207437),(267,17531416839961858464342022),(269,75323526398020),(270,10847144912193109417993),(276,79169199546393),(277,1044962121572868231),(284,53332488495121),(290,1013430876934242449),(300,220455974060076),(303,1135012671898681519),(308,10773348932546904498180),(311,490949539155984452),(314,9408708777335462297748),(316,38387896246718663948828679),(318,7674552683927042113669),(328,30527775292244086690578438),(333,1035925232349929606),(342,16040190086),(348,136904298537113),(354,6678482549341814923397),(356,8302007728900203085969),(358,7674633752568625479820),(362,869298094457749649),(374,237713202851774116047855476780),(375,69827377356839),(377,54708505492010290637348932),(384,4612100382582011887636),(390,4686035998007800537143),(406,1270064577035599899),(408,3136266277794537988117),(409,122602459422802),(410,125350500294741),(411,906210194384796718875747663942),(412,970576426671532297112518983686),(415,1139530566318129309),(417,8302025743298578620569),(424,490925348289396781),(437,1819489987813892140),(438,3837314625581896466439),(439,106115557138606),(440,106115557081245),(441,139101174472881),(442,103915996954781),(443,139100905914525),(446,139101174472756),(448,5131994354776956119706213340618772),(452,1148557005885464733),(453,7084410015749225414812),(454,391858251249369095),(466,1432213955031851062),(468,106115690905654),(469,572025878663061566),(471,140200686117036),(472,1148545463832207567),(474,1148524019664150688),(479,1144019321397625006),(485,906210496653136089734894305340),(490,140202632405191),(491,562980193548083225),(492,77077802691069118000906374),(510,574473999819390250738065793106),(512,8117540287063394517124),(521,463922444504342535),(522,98531291680774055686422596),(524,8302007728900203028615),(528,106113677393948),(542,224306412503116),(544,19647332212725034982252566),(549,81919790997589),(554,572024227046481959),(557,9335065929974206136480),(561,14228693133),(570,38387453479846891496267846),(572,1013431976714281105),(573,106115624304809),(574,1121523865598214296),(576,14610384306913283522592),(580,218254735982601),(583,468418346409599001),(586,563003284902903825),(602,14351972260597132320786),(619,67625804152854),(621,17114800359),(622,1044962121707085990),(623,8781690633207967834281),(638,161084493905996),(645,106115154288793),(649,572017632124526614),(654,999920078253678749),(658,436899197472735261),(666,53331481591837),(672,8214690355266556165292223898001429),(673,77078356043826441867206806),(674,37480131907821365579317276),(678,121510330744989),(681,5132006768635977921441615959269429),(699,1139542110183596189),(700,4649007398023202455628),(708,1008928926910300366),(719,140203236565127),(720,562979093835259945),(728,213861857525859),(730,8264952076524132671509),(732,3726688205987186515988),(736,17114652767),(740,4095650118955552137298),(745,4464607518428148318249),(749,4462664967279476049690038114787364),(750,3984965149811403989012),(758,59380540940373),(771,12819341489),(772,136904834859108),(792,9371815253445391384600),(797,13745371906055),(802,105562780213273),(805,232759024621407228233905127428),(825,15053106167432971141196),(828,1744948),(836,299612925378856203508879925255),(837,571992890495377430),(839,1013431976714690720),(841,563017579627978772),(846,810733705034899477),(850,3136216737647807332357),(851,4685972948162437439538),(858,6715317487940734992405),(865,213856219611140),(866,14351814601070975533060),(867,216055242866692),(868,4612140935321771057205),(869,218254266122244),(870,8412278300896995483673),(871,213858904293420),(872,222652312633348),(873,3318039),(874,224851335888900),(875,486445941139333188),(876,109413689081988),(877,292768064196550681),(878,3320796782121629925382),(879,68725651152941),(880,4612109407376003186714),(881,68726724984883),(882,123705863938112),(883,27203708975713965157310508),(885,563003285440143392),(886,3252501),(887,3837386691973973835783),(888,3318037),(889,3350805),(890,3186967),(892,37782363340203724858834988),(893,6715299436706505596949),(894,2535529008627654552108231844962350),(895,3350807),(896,3186971),(897,3219739),(899,869291495843684413),(900,3318043),(901,3350811),(906,3318049),(907,3350817),(909,3219749),(910,3252517),(911,6715425574331791884309),(913,3350821),(914,3186983),(916,3252519),(917,3285287),(918,1837528578062385196),(919,3350823),(920,216057927548972),(921,125907236135081),(922,217707194990636),(923,2535529008627396288674104045092910),(924,222105241501740),(925,224854020571180),(929,3285297),(931,3350833),(932,213861052039244),(933,4648867771589668995111),(934,38083524775852071021019158),(935,216060075294796),(936,4685864843627626668057),(939,563007134804615245),(940,563000534983155748),(941,3350845),(942,3187007),(947,563003834994483255),(948,1842018978516606982),(950,3252549),(951,3318085),(953,2662705),(955,3252551),(956,3318087),(957,15053002578593220976646),(958,222657145061452),(959,14647120165776485146642),(960,217709342736460),(961,14757823148216879308818),(962,218259904036963),(963,224307217989731),(964,136904701575337),(965,3318097),(966,1139536614571647133),(967,222108194734179),(968,105015239254048),(969,1247550429136035916),(970,2039908),(971,454899300049502253),(972,15089828488003660734473),(973,3318109),(975,563005484597682205),(976,2028401911310838193864330094723078),(977,5756068766866458976280),(978,3318111),(979,140202632495308),(980,14610384303066133938244),(981,3219821),(982,7268503610982702424105),(983,3837377668281373466665),(984,140202833862860),(986,1134992872366907445),(990,572025878662783005),(993,18135842856281025699545094),(996,8560329699375181013126),(997,292763116058705949),(998,959350843269857414),(999,869291496783978649),(1000,1148539963656585398),(1004,92368640614409),(1017,7896071221203576725568),(1018,1013416031782551709),(1030,238715522013962260),(1053,963853893275656326),(1054,31133160660864922755940356),(1056,292766963879583761),(1058,70126147029208501911461908),(1059,126455112474729),(1062,8412399899736201928725),(1063,1819489987679658030),(1064,562985691106394148),(1065,454910295165706260),(1066,140202631618623),(1067,727940178971566247381821734952),(1068,1035926878462746676),(1069,3837386691975114801231),(1070,88520954478620),(1071,255033179546521786635035754500),(1078,9408852905719489626265),(1093,3320765255823988736044),(1099,51133398310982),(1108,16979525732),(1115,56631157776466),(1116,722987208486467894123423760388),(1117,846776247090651269),(1118,69827377741886),(1119,51682885672982),(1120,6383316631413488566420),(1121,563009333223923780),(1122,69825297276990),(1123,382838957635182617),(1124,382838957366747161),(1125,1148536666665394383),(1126,56631157776406),(1127,9371648620262064889941),(1128,314454301432251563378183651334),(1129,20771297059784267152073342978625683460),(1130,88520953921552),(1131,51682885394454),(1132,34088551882774),(1133,30225285519868054475153412),(1134,99516071190662),(1135,270245118056046617),(1136,495453140528439366),(1137,3542202753600629358668),(1138,106113677860960),(1139,7969682573058013659200),(1140,468429892288667684),(1141,77076068480927015890034836),(1142,864760955631550519),(1143,2875675),(1144,106113677860892),(1145,88521223381056),(1146,32989040255012),(1147,86321931657268),(1148,3172948079714691497988),(1149,57180846399558),(1150,30239925592079),(1151,106115489931424),(1152,30240126828564),(1153,139103590645948),(1154,12282150975),(1155,468429890140667909),(1156,307038147283241843596432998420),(1157,15089679859869974413318),(1158,105015844151461),(1159,139102986543292),(1160,139101979771037),(1161,32946770778245046251143196),(1162,140200551833772),(1163,10847144917140509089798),(1164,725165861937872960),(1165,10847144930335655264275),(1166,76471494534826903252738116),(1167,47834460618772),(1168,69825498669118),(1169,9335065933273479381197),(1170,1139532215585702045),(1171,46733808001044),(1172,1144019321397624999),(1173,118207768879236),(1174,84122774044758),(1175,100615582834820),(1176,1139516820409262233),(1177,563017030140600349),(1178,32989040254996),(1179,68914527372429977790414868),(1180,117108257235078),(1181,69827377725500),(1182,571992890495336480),(1183,571992890495352870),(1184,869298093920936096),(1185,707149264137011332),(1186,86321931657350),(1187,572025878327337013),(1188,7969714102104837128325),(1189,414377898989232148),(1190,201766424133708),(1191,4095636601008770613294),(1192,83572547723273),(1193,8117288054694178029629),(1194,3837377660034230853670),(1195,2535558722512147150374194114510852),(1196,572010484829143110),(1197,34088551882790),(1198,139103053660317),(1199,463926291520200745),(1200,4021840617514677665836),(1201,563009333223759925),(1202,51682885673030),(1203,571992890495377446),(1204,436895898602479645),(1205,139104127500494),(1206,106115154313373),(1207,2039860),(1208,1026926273861558336),(1209,105007051874342),(1210,869299193499615293),(1211,8781695134059420057773),(1212,130857454665901),(1213,9298230997419579539660),(1214,140203706294487),(1215,2213847997219260760069),(1216,2039892),(1217,562985691106377760),(1218,4685909891719534927897),(1219,83015275585544),(1220,454892702174330888),(1221,55531511914578),(1222,534854477731978009061391564837),(1223,69827377856604),(1224,4612100396326712680473),(1225,4686035998007666155573),(1226,164713947643017690817911123478180001890308),(1227,55531511914516),(1228,4612140935321770958873),(1229,1121527164670107745),(1230,414377898519330836),(1231,8486371573100698853544),(1232,106115490046112),(1233,454902049835130905),(1234,468429892288561160),(1235,572010484829167686),(1236,8486470664936548933766),(1237,201764276387884),(1238,1026920776303419446),(1239,563017029805252677),(1240,468400752277372953),(1241,382841706145816605),(1242,382836208453320729),(1243,37479061866046405432614940),(1244,4538191810746502094868),(1245,4058752127206357917734),(1246,563009333223923732),(1247,38387379737914290452594750),(1248,3837386685926525444121),(1249,68725651431484),(1250,563000536661000252),(1251,105565935550637),(1252,436895897662758937),(1253,1071986469257322701),(1254,382843355278901268),(1255,382835108740366361),(1256,454914145603788825),(1257,69825297104947),(1258,53332018872397),(1259,2039932),(1260,436895898602283028),(1261,436900846605959197),(1262,391858252256043033),(1263,37479061875055253954797596),(1264,122606351818844),(1265,30238717452295),(1266,6715317457704702353462),(1267,38387896237737305700835372),(1268,14942006830837409136646),(1269,30240126844950),(1270,391851654179504150),(1271,22542136057878),(1272,238708374114467845),(1273,62870636653085369849487502),(1274,68725651243059),(1275,563000534983155732),(1276,391851654179504153),(1277,7674624745369370738828),(1278,22542136057876),(1279,454892702174330905),(1280,8523260544995784310824),(1281,4575283472122610548780),(1282,56631627538470),(1283,720660062952030231),(1284,4381396661448205217491428005158921),(1285,382841706011574301),(1286,139646366089276),(1287,4095636594410358423596),(1288,140203236270263),(1289,11953940565911451246596),(1290,436884902009708561),(1291,7084252354570109820981),(1292,67626274054214),(1293,140202699579488),(1294,130857454641328),(1295,1787976885586771972),(1296,4058752127208035762198),(1297,869299193835159697),(1298,468430992672677956),(1299,1148524020469334161),(1300,7121258451953827151888),(1301,139101174423712),(1302,2555742085427971398002517810921476),(1303,106115691372716),(1304,117657945956485),(1305,1040455223477985487),(1306,314470321470442572765213671500),(1307,1013430327178879174),(1308,468429892288282644),(1309,140202833797310),(1310,1148541614467588279),(1311,140200686035104),(1312,212951378718396210410770571270),(1313,1013416030843027613),(1314,13356163207),(1315,38387490413869084560539692),(1316,468430992404308006),(1317,16711999704),(1318,972869339471618183),(1319,16979255381),(1320,106115154485408),(1321,1013431976446255264),(1322,1013428677844263072),(1323,1013428677172789405),(1324,8302021240249377882269),(1325,12282282007),(1326,972865490711134341),(1327,136904701649049),(1328,127006345191599),(1329,100616656593031),(1330,252558206272996199300352745478),(1331,896273507364388902),(1332,564567155771003225575670390932),(1333,140200686051494),(1334,1013431976379195542),(1335,103366240837765),(1336,8302003195060381991048),(1337,56630687973398),(1338,4649079455616703496238),(1339,17114652894),(1340,4685932413567103057924),(1341,1062963874222170272),(1342,468427692124217361),(1343,106113610014781),(1344,127005875159175),(1345,1135032458745126981),(1346,495453140528324646),(1347,12282355862),(1348,436871705521192977),(1349,8412534999478484516884),(1350,140200014872726),(1351,66497598579374392717058196),(1352,1144039658134085701),(1353,140200686051478),(1354,954848893111279751),(1355,139101174472878),(1356,562996688168853533),(1357,1135011022027219100),(1358,69827377872958),(1359,9297978754048064987190),(1360,1144039658134380649),(1361,15301812329),(1362,1026920778719633462),(1363,1013431976714764495),(1364,1148541614803321039),(1365,382835107532316680),(1366,140203236188329),(1367,4612172464368527310884),(1368,3136320334185749331972),(1369,436895895850819609),(1370,56826191711672146827321412),(1371,118210788769887),(1372,382843355748802580),(1373,31131979875570177766735876),(1374,1787959290313760772),(1375,18135842856279375626797062),(1376,468430992672219143),(1377,184665178854596613),(1378,454893802491289620),(1379,2109623154869799301617614323761156),(1380,212944427136656475319624056836),(1381,3173083187703512612868),(1382,1769943792292634630),(1383,572024229395554366),(1384,69826370846779),(1385,28715308972093318854197292),(1386,47832917008403),(1387,34088551653395),(1388,53332421550148),(1389,572010485097168925),(1390,572010485097603104),(1391,454910295165779973),(1392,125350500278354),(1393,463918594536169494),(1394,67623992074276),(1395,37479061866046405432672284),(1396,37478951172067865758367772),(1397,53332622827552),(1398,4464575992129231691817),(1399,69822679752751),(1400,688320656884113472759416635416),(1401,454910296977645593),(1402,391843407506776071),(1403,106113677893648),(1404,982941922646356913473246666773),(1405,1787975784867209222),(1406,563003285440167968),(1407,563000536124137532),(1408,2072696),(1409,17114579151),(1410,175375997321260),(1411,4648867771589467684908),(1412,4648867771589669011500),(1413,990910679572709517),(1414,14315123785353289572356),(1415,486445391383175204),(1416,68725651243067),(1417,391859900516605972),(1418,30224768984008543076139012),(1419,1148557008771539137),(1420,69827176046639),(1421,69825296998447),(1422,91883048187080092137390096),(1423,8707800048278948495422),(1424,3542180230654153293840),(1425,4021840617514677665853),(1426,125355600846953),(1427,486445941139406933),(1428,16979533929),(1429,4058752127206894788649),(1430,1837521980522930254),(1431,66527366406229),(1432,105559626096665),(1433,2140043014223769698320),(1434,2361444477154332344336),(1435,414377900465774601),(1436,1842001386330562566),(1437,722987209224346665920328048644),(1438,391859900516835353),(1439,4685936901221664596009),(1440,140202632290487),(1441,3837386676580274069545),(1442,222852783928976735628062687248),(1443,68725651284027),(1444,574473998380395573308752715798),(1445,468427692124086289),(1446,495453140528062471),(1447,247725470584791078),(1448,37782953708079925550268453),(1449,38387232118904810627211272),(1450,468430992672809039),(1451,68010194893607202269691932),(1452,19647295310230786880356356),(1453,121332028120386471392262094857),(1454,77077211823232327721869353),(1455,38386715538020300755558444),(1456,1148545463832150192),(1457,486445941273698372),(1458,14610393316862055415837),(1459,100067705847862),(1460,7969817686545534091396),(1461,787368252881775604444546121774),(1462,1751951388109856789),(1463,4612172464368527114300),(1464,499956738612125704),(1465,999917878962077719),(1466,2515276312909971341079932716826660),(1467,29319771904421380357472300),(1468,69825297129531),(1469,50583239294995),(1470,139100435546166),(1471,3837377684776262672452),(1472,140203236507838),(1473,544992186538844167),(1474,14610114074992051601452),(1475,27203708975707367282163756),(1476,9187491979583754051737),(1477,572024229395554336),(1478,572025876515348512),(1479,1819489987478298665),(1480,50583239565331),(1481,32946549363266367393218604),(1482,122608030015634),(1483,4648863265240792809516),(1484,74961665957369359715467414),(1485,14905261975772418277405),(1486,140202632208556),(1487,1819489987679600669),(1488,3173159765939943784452),(1489,314465183056012789434441646124),(1490,50583642480708),(1491,140202632290476),(1492,140203706032305),(1493,468429891281559557),(1494,468430992873914404),(1495,3837386668332527419400),(1496,999917878961684551),(1497,999917878961037335),(1498,572025878461554743),(1499,468400752277372935),(1500,1824027674583752780),(1501,1783495277937418316),(1502,70126220825214540153864254),(1503,34088820334630),(1504,1148538315932745878),(1505,53332018831392),(1506,227806659780211167906844811270),(1507,563003286044188704),(1508,563003286043754525),(1509,122060220317767),(1510,122060219670551),(1511,9297978721614351212598),(1512,999917329071923353),(1513,106115489833105),(1514,68726725288027),(1515,69827377872990),(1516,9408974512256620175567),(1517,66498484090639526938181777),(1518,468427692862636064),(1519,468430991934496847),(1520,563007134804754509),(1521,468430992874135631),(1522,3837386691975785865248),(1523,490938544308133925),(1524,68726255427661),(1525,463906499438460975),(1526,3837386691972967055367),(1527,2089231806845254059076751080964100),(1528,126457864577158),(1529,38084963802053049397657676),(1530,563000536660934676),(1531,77077507502626044578029774),(1532,5172564151737207253092909745405990),(1533,563017030878896181),(1534,119859250946199),(1535,968391028141875336),(1536,4021840609816753848364),(1537,53332622385169),(1538,4685909879624235933721),(1539,104465886920727),(1540,4464575966839121977352),(1541,463926292661051433),(1542,3726535066004918345748),(1543,8486515702584237539465),(1544,123709689569486),(1545,69826370822199),(1546,999917878961954969),(1547,454910295165706265),(1548,7969808679346279424133),(1549,7969961814377993674887),(1550,468430989786751023),(1551,1013427027301343385),(1552,1035946675980648582),(1553,1148524020469432480),(1554,60480052568151),(1555,972865490711117959),(1556,55312193634059060834254911),(1557,55313042283380487756718167),(1558,68725181423645),(1559,5903665252851260727429),(1560,436895898468089885),(1561,4575283472122610548773),(1562,1842020078028251140),(1563,28413077566733106960080900),(1564,468429893161099300),(1565,1040450275608289415),(1566,563003285842878496),(1567,563000535318634528),(1568,52232909922324),(1569,71335183677954199131553924),(1570,8302034753247350628505),(1571,436884899660742676),(1572,9187491980684071280793),(1573,1148541614467752086),(1574,8302021240249378316448),(1575,123709689569484),(1576,1148548761964372158),(1577,140202833731774),(1578,1139540462862344349),(1579,544758906216522944908151144581),(1580,76468395468302923059404820),(1581,118761685901462),(1582,436884902143926289),(1583,140202632241307),(1584,8302034753246813757597),(1585,122060287959175),(1586,118761685573767),(1587,8302025744948584366240),(1588,53327991848977),(1589,4686035998007800373303),(1590,292763116192899092),(1591,562980193548083220),(1592,139101979516989),(1593,292768064666312729),(1594,8302025743848334164063),(1595,35735805788177),(1596,9408852908468806017232),(1597,1071986467646464175),(1598,1139534415481462938),(1599,7969714099905612644361),(1600,571992890830938160),(1601,1148541614803345562),(1602,16711876777),(1603,571992890495352854),(1604,869283249036984348),(1605,62871706577752443885592712),(1606,7563957791726800871560),(1607,1824004580007124998),(1608,2597141),(1609,56825417187140972093513861),(1610,1062977070777794597),(1611,1117020816129425449),(1612,1148545462288638128),(1613,8486502191785355886726),(1614,441397847553171506),(1615,1040457422366761129),(1616,238718270792957957),(1617,4685909879624235933725),(1618,65287897906426778783719557),(1619,1148524020133838998),(1620,127005875314838),(1621,139653010940109),(1622,17114603727),(1623,468412297619251205),(1624,3837283092687923503141),(1625,562985691710398496),(1626,423386197419933718),(1627,8301958157414907936913),(1628,2089249138005804045390101610545156),(1629,47834460635158),(1630,6715317451105015078933),(1631,38386715538020300621275180),(1632,1013431426824650909),(1633,70126220505421030774784055),(1634,79171347292193),(1635,83569393803297),(1636,1842018980395655174),(1637,563003285440069692),(1638,140203705950380),(1639,314467601055266492132563820548),(1640,2535603286540910613948541442342918),(1641,563017029805056045),(1642,66527232188501),(1643,125352446451797),(1644,9408852905718818726041),(1645,1040457421293019305),(1646,1764713253186938012756388855562244),(1647,563000534983090213),(1648,563000534513369133),(1649,126459139006569),(1650,121504558719036),(1651,562985691710201881),(1652,1035927977974374454),(1653,65289927183388373549236359),(1654,17114652862),(1655,490949539357368390),(1656,27204004159657838140555282),(1657,631406847849362325410199158806),(1658,1013416031782568089),(1659,1148524020670898357),(1660,572025879535558743),(1661,563003285574426644),(1662,1026904286045216792),(1663,6678284371163511226453),(1664,130618134431408136),(1665,1639370194458026028),(1666,1040437628137422984),(1667,122105234316143551899140102),(1668,7121298999746992775313),(1669,29139474219027),(1670,140204712665277),(1671,382835108136296470),(1672,8781713125361339580448),(1673,4612122914324513988628),(1674,140203236565190),(1675,1139538264174731440),(1676,1148541614467260561),(1677,139101979811997),(1678,66498890031614532596768916),(1679,1148549310646378630),(1680,544996034964398118),(1681,544994935452770340),(1682,15101280465),(1683,292768063391211537),(1684,76469022657601430123618345),(1685,140203236532431),(1686,1026877343580725289),(1687,16980279383),(1688,454892702778163205),(1689,3837386660635610390535),(1690,463901001746030614),(1691,2072660),(1692,2072663),(1693,22541666271252),(1694,391843406902665236),(1695,56630687506451),(1696,824241199543451680),(1697,33539064520742),(1698,563009333156831302),(1699,495453140528414807),(1700,5963285945831363350983996258435077),(1701,30830818381368988665061396),(1702,139103322218702),(1703,1819487788119474205),(1704,572025878461669447),(1705,4649011904371877331020),(1706,47832447107091),(1707,563017029335531597),(1708,15717068780756244143063044),(1709,3025504733163744821267),(1710,125358352932996),(1711,32989308690452),(1712,14315123789751604518916),(1713,7969961813278951940243),(1714,423386197419933721),(1715,8301994206003069091976),(1716,68725986533393),(1717,869287647956467848),(1718,8523143429417253658646),(1719,139652338819167),(1720,69825297096763),(1721,85771571437601),(1722,110016824845891427021455428),(1723,292763115857379348),(1724,1148541614467629206),(1725,1013431975707672733),(1726,53332421533776),(1727,257511175171498902040569094152),(1728,423386197420032007),(1729,84023517582450822507331602),(1730,999917878961823879),(1731,999917878961578119),(1732,314474552673895213422917165100),(1733,1013415480079679516),(1734,38386900045993434027507756),(1735,544991085618315332),(1736,53332622811168),(1737,30829305680793252013326340),(1738,1144037465621504206),(1739,468430992672366599),(1740,1071983720276615337),(1741,47834259185671),(1742,85768417058849),(1743,563003286044024861),(1744,4058752127205888040982),(1745,454892702778335252),(1746,954848886466486293),(1747,1013430327178879111),(1748,67103352950413652806238343),(1749,29017651170518961356374044),(1750,29017651143494064922656795),(1751,247606143699950350403966746630),(1752,468410098126192657),(1753,69824827506767),(1754,436884902144081945),(1755,3837283092687386517525),(1756,14315123807345938309124),(1757,15717068780757343856017412),(1758,1783478785128718412),(1759,1648378493358686257),(1760,468418896635412488),(1761,1148548761762848940),(1762,14905541204448148529184),(1763,468418346409451527),(1764,391847256133115929),(1765,1013430876934512785),(1766,117661570228361),(1767,140203236565158),(1768,3837377660034230853640),(1769,118209782268057),(1770,4095641109555126394930),(1771,463904850171043881),(1772,382835107062530056),(1773,1148557006959206557),(1774,14905532195049400811564),(1775,8301994206003068993669),(1776,7969952794534355206277),(1777,6678284371163511169053),(1778,3210048751038498021398),(1779,549493036447842323),(1780,119685870012375052243550249),(1781,51682885427219),(1782,51683154124822),(1783,7969961814378463568008),(1784,110016861721360227189096492),(1785,28715308994614063085436932),(1786,8302034749398522790045),(1787,69825095983126),(1788,38387232159450402956697625),(1789,9187491977934352736390),(1790,25388475337673277540712452),(1791,3394583752918373408805),(1792,1703870976136140161012897509687302),(1793,382843356084346909),(1794,468429893160902701),(1795,1842007985816510510),(1796,572013783833829438),(1797,31131795439656287464644612),(1798,4612122914324849532953),(1799,436884902143983641),(1800,1035949974583173326),(1801,38387232159441056772317225),(1802,247727118711201797),(1803,571987392802971689),(1804,25993934493259411985842180),(1805,4612140932571314167849),(1806,68726725238869),(1807,968378385771577497),(1808,468400752277356569),(1809,2250741493063529701382),(1810,126457663250599),(1811,454896551404675113),(1812,69827377856572),(1813,257522661627167855184418381833),(1814,2576175538225075449395465706487852),(1815,495453140528382039),(1816,572010485164728400),(1817,382843355748802585),(1818,56631157776435),(1819,454896551270432809),(1820,55531042127892),(1821,454910297111961625),(1822,2089231806845364757556692634509333),(1823,247715573369307155),(1824,6678284371163511267413),(1825,222852783928994738480156295172),(1826,68723436593188),(1827,572024229798355023),(1828,454910295635566617),(1829,68725584339012),(1830,68726255476821),(1831,69825901322327),(1832,9372080965826292457557),(1833,454892702778236933),(1834,756683903913345044),(1835,3837377684775725506565),(1836,869299193499558033),(1837,468427692728123400),(1838,69826370871355),(1839,562996686625349657),(1840,468418346275381273),(1841,1035907085978312785),(1842,17531453724441157293981700),(1843,68726725271643),(1844,68726724976693),(1845,139104060407869),(1846,139650796011693),(1847,4612122903329531928601),(1848,436878303664775193),(1849,140203236532443),(1850,30829748429675369062522886),(1851,1819524072808636460),(1852,463918594066292761),(1853,14905541203348301398060),(1854,563017029469773901),(1855,8117540287059971874949),(1856,1139516820878991505),(1857,1139540463197888669),(1858,1071986468787331217),(1859,571992889958408224),(1860,3837377677627222302761),(1861,554003234286264358),(1862,3837386693625053306912),(1863,3837377681477190844452),(1864,123314012683421475182051360),(1865,1787976884513071108),(1866,19647332235249081842475045),(1867,468430991934283783),(1868,468430992672546863),(1869,50583239294981),(1870,436895897461628957),(1871,68725986926624),(1872,391835709247488007),(1873,292758717542432797),(1874,1015860),(1875,13503588675189469765710),(1876,418865005472260125),(1877,3763586205431351590988),(1878,76472232805451454317994120),(1879,97926828761958442332684358),(1880,441403896880578610),(1881,14499388562457818710020),(1882,14499433610549794291756),(1883,123616465476733266517180420),(1884,83020040822866),(1885,2109618216107587199033608698953798),(1886,1026906485068472348),(1887,1144040757646008425),(1888,572025877991931983),(1889,1035911485299957784),(1890,12839492374438441771036),(1891,1463717709329129476),(1892,19647295278696244109811718),(1893,17115575176317557277088818839498670084),(1894,68725584339004),(1895,563017030409134125),(1896,554003234286264407),(1897,106115154411670),(1898,797206957395509303),(1899,1071984270166900942),(1900,571992890830880815),(1901,123709890871453),(1902,127006345191593),(1903,25388475337674377253666820),(1904,702640713217089569),(1905,572024230267854903),(1906,69825297080375),(1907,127008962699471),(1908,563017030140862524),(1909,3173213809135472132100),(1910,468422194566078471),(1911,1013431976379195590),(1912,436884900734509078),(1913,67103315556981958766755865),(1914,17114579007),(1915,15053115173532311601228),(1916,1013428677710028960),(1917,2535531480880623379406947543465988),(1918,436900846270685201),(1919,999917329072046233),(1920,1013428677844312224),(1921,59927746158624),(1922,105007051874326),(1923,6936696433976968110220),(1924,562979092895604761),(1925,68726725025851),(1926,2535452245765937192140834678652932),(1927,37780961243518592415375382),(1928,468400752277233669),(1929,562985691240636452),(1930,544961945942655001),(1931,292763115857453076),(1932,1015908),(1933,9335079443514820132892),(1934,15053115172981817532478),(1935,1013430327178879126),(1936,4021858607171692167176),(1937,29140346839060),(1938,4686035980413466574877),(1939,1044949475578585264),(1940,15089819493998545477638),(1941,1139534415615606988),(1942,743151119899574357),(1943,7121298993149788815517),(1944,2072676),(1945,1992356458997481521156),(1946,2072628),(1947,16624611785777595736539140),(1948,68010121106630910988779677),(1949,1148524019664003225),(1950,1148544913942167758),(1951,382836208453361669),(1952,869299194304897169),(1953,17114521807),(1954,88255274563533723457126437),(1955,4686022491057880162372),(1956,436884902009765913),(1957,69825498677327),(1958,1040450275608019079),(1959,118209782268051),(1960,7674714813513627435144),(1961,3984965149812410785837),(1962,38387896273771601955930159),(1963,292768064733552672),(1964,4685909879623900143638),(1965,544974042382540825),(1966,127005875183751),(1967,1837528578062327852),(1968,563001636575420442),(1969,4686036000755103023157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c34f828b1725 0x2e4e61f8b4707a6 0x27b2075c32901d5 0xb224f6c03d0076) (w 0x37c68042c983aa 0xf2c229894c9ecb 0x141433f893b0d32 0x22f423b867f0d36)) (q (w 0x198c6cd43cb953a 0x3d9e2c08478929b 0x16642cd852316ed 0x245c18b4b779b22) (w 0x2f142634917862a 0x36fc57789aa978b 0x263c1f6826e9357 0x291c39c88fb0da2))) (q (q (w 0x9ac34c426f8c5a 0x1d9a1f6c35b079a 0x9bc26682e91baa 0x22f456a8ae30ae2) (w 0x9ba266ce970816 0x1aac6f588b7095e 0x102c74b84cd073a 0x185c1f9842c84df)) (q (w 0x33ba266c77d08de 0x2b8e47d898f089a 0x13342378dc70d95 0x134c25784b11116) (w 0x36343dd8bd709b2 0x133639c873b0e6a 0x22f4269c29717ad 0x22e333808a99df)))) (q (q (q (w 0x21b26e3c55b08f1 0x17dc4d2486d83a6 0x27062fa89c0934b 0x33aa6eac6071e4d) (w 0xfbc7474ceb826a 0x342e0698d0a9d1f 0x38aa1ecc59f07b1 0x17ac3444e2b80ee)) (q (w 0xe0607383808d13 0x2824cac5eb1329 0xa7e05b80b1053e 0x3252793c5f1115d) (w 0x12fc4b187590c22 0x301a7b4c35707ce 0x301e54e8cbb0722 0x20da7b5ca4f106d))) (q (q (w 0x2a72603ca4f180e 0x14f44044905920a 0x3dbe2f988329edb 0x1ea27b8c54b18c1) (w 0x17245eb47a98d96 0x39cc69289788b93 0x9427b9c5e90c6e 0x195c25083ff0056)) (q (w 0xb4c30f873303ea 0x17a47b9884719c6 0x137c1ec8b2487ff 0x17c441943d98c6e) (w 0x2e7448a83d909bf 0x12dc00c83ff0996 0x1cce597883287b3 0x160c3998f3d1545))))) (q (q (q (q (w 0x1ae4399c0190996 0x3dce2f8881a965f 0x12a45278a99106d 0x147254cc0191ee6) (w 0x19dc42c4f758a96 0x11146718f751532 0x9843998a770c7a 0x12dc1ff8b2f0c7e)) (q (w 0x2a6442c4b2f8032 0x168c27f8677038e 0x1284265867b0b52 0x1ccc53b8b2f19c6) (w 0x240227fc019096e 0x7640fc885901da 0x156422f8f730b8a 0x33a4597861d09fe))) (q (q (w 0x1ccc53b884719c6 0xf6600c85e907b2 0x247a22fceab0cc9 0x15c421e86dd1992) (w 0x12a41fe8e7d1d82 0xb9c32e80190bd2 0x13fe11380371ed6 0x1cce2658c9f10e1)) (q (w 0x36642018629180d 0x15c43be484799b6 0x19943c78db307fa 0x21bc1fec67f1cfa) (w 0x293c39984ff108e 0x171c00c85e90952 0xff227fc2270b66 0x171c00c85e90952)))) (q (q (q (w 0xb8c11385b31ed6 0xf6441c83d909fe 0x621fec677104a 0xff441184ff8bfa) (w 0x1f1c77b81ea87fb 0x641fe8aa28ae3 0x263c669861687fb 0x36c6648efb0f76)) (q (w 0x1b72399c67f01de 0x149c65d845f0186 0x12a448f84c30846 0x30e00c85f71cfa) (w 0x17a426587c9104d 0x17f441183fd0032 0x1e3e2548d9b0032 0x12a4760867f0185))) (q (q (w 0x30c3b485708187 0x39f42548ec10b8e 0x1ea22b8c78f0cfe 0x101421180e501aa) (w 0x1f2443889dd1626 0x132c2fe85711096 0xf6400c85e90952 0x20e21fec78f07fa)) (q (w 0x1ccc41243d987b2 0x16cc2e386770186 0x19fc73e84a91d82 0xf6466b878f07fa) (w 0x17c44198a4f106e 0x9c447a40c38032 0x1a6a1ecc3611c52 0x21d21fec6810a0a)))))) (q (q (q (q (q (w 0x108e43e88730186 0x237a2b8cb4f0479 0xca418a473386c6 0x414183432b8656) (w 0x45652f81148f1f 0xb323d4c58118c5 0x15fc2d242cd894e 0x15fc55345a5893a)) (q (w 0x211e2388d508f93 0x21660c381891275 0x21f6237846d17ad 0x176246fcd39103d) (w 0x10c248fc28f052e 0x254a54cc4331426 0x29fc17e49538a3e 0x374253fc2e3062a))) (q (q (w 0x17442894aa78bf6 0x137611284dc8a27 0x27b2589cbeb1d95 0x388c48049ed8072) (w 0x30a47044b2f91ea 0x1b725a7c40b0ada 0x131c26184ab095a 0x1b4406e8e3e980f)) (q (w 0x2b0e0d38ac31736 0x19e0a98067057d 0x1b3c36880dd0e7a 0x46c49e8aef173e) (w 0x3d641a48359023e 0x2d6206ec1b5180a 0x2b0c06e43599c2a 0x36fa06ecf59023e)))) (q (q (q (w 0x2b3c10c872f0f8e 0x2ba41978d431cba 0xd2c56789aa8e5f 0x99c1cc867f153a) (w 0x47c1ac82670e5e 0x2b5c49e8aef1eb2 0x3740da8c050732 0xd662f58b6281bb)) (q (w 0x131c71c84531561 0x14e4590472f87de 0x1da43bd49ab8a4e 0x5343cc81528ed3) (w 0xa0c23386268ef7 0x18547028e288507 0x1e662b68cee88cf 0x2cc05b80470559))) (q (q (w 0x12246e084329587 0x18d43df87c10e9e 0xfac3ab8434959f 0xfee1fd84c88eaf) (w 0x15825b1cc8f0e71 0x3d7a5cdc43f0886 0x185c70e4c058e76 0x7aa614c7bb087a)) (q (w 0x1a6a64fc77d0f8a 0x3ae33f898f01d6 0x27ea66dc5fd091d 0x3fc6524d51812e) (w 0x36665ef843c994b 0x17625c9cb930b39 0x1a5a2ecc289051a 0x366e2998597089a))))) (q (q (q (q (w 0x175a6dfc0990165 0x198c32f8317179a 0x37061cb86ce979b 0x1942578c66315e1) (w 0x2ecc18c4dd18c3a 0xe6410785f31c26 0x18ee08f863a9767 0x1312702c4570991)) (q (w 0x121c0294e139562 0xd7c2378cbe80a7 0x112449a88c50d5a 0x25a4263865b0956) (w 0x11be298859701da 0x294a2b8c2070ae1 0x3b449a4a538b06 0x28fe51f88249c3b))) (q (q (w 0x31ba347c5830d1d 0x15f46224e2381da 0x209273ec5471c7f 0x113c4d7436f86de) (w 0x3aae69c8836935f 0x3132765c11b17dd 0xe7419d4c4d89d6 0x2bd277bc68705d2)) (q (w 0x14c4446494d929a 0x2b541cb8b849eb3 0x1c8438e86f101e6 0x192a378c01d03da) (w 0x129c05a464b9b02 0x2e1674a88f4816b 0x3d322a8c55107f5 0xbac79b4e95826e)))) (q (q (q (w 0x344e0738d129e6f 0x30027afcd03098d 0x8c27bac5a11c6e 0x51c11f42318546) (w 0x46c08f88d11202 0x83c4ad8d35073a 0x22f46cd8cbe9eef 0xa627bcc67f07b2)) (q (w 0x23f43168213183a 0x385455e4299873e 0x2c461a78b1091fb 0x169a787c1e11e1d) (w 0x26da7bdc1cd0aaa 0xc5c18a832b051e 0x1a543d684c88657 0xa3c42f47ad8a3e))) (q (q (w 0x217e17188d9062e 0x5c224811f1be5 0x16740a984ad0956 0x27644e489db029a) (w 0x27260d4853101c2 0x1ccc1b1853713e9 0x27d61738de693b3 0x189a6f3c5811739)) (q (w 0x30c4154df388ca 0x20927bfc82d1efb 0x145c2d64a6f94de 0x39c4ce45178b56) (w 0x32561f38c949f03 0x30c4094f838c22 0x29444124f85902a 0x2254061888894a3))))))) (q (q (q (q (q (q (w 0x3e264238a0e9f0f 0x2582780c4eb1e01 0x130c26389af0956 0x1a6c4ce827303c2) (w 0x6827c5c67f137a 0xe827c6c19702f6 0x9c41814f8f8ebe 0x3e4e1b08e291f23)) (q (w 0x1c1e45e87071275 0x3e5629785371025 0x2252697cd2f1059 0x14cc7164f979a72) (w 0x3e3e3988f8e9c5b 0x38c7214f99917a 0x1dc0da8aaa9c87 0x3a1c4278dc49557))) (q (q (w 0x3e6e67c882c9b8b 0x37ea7cec65d17f5 0x1c7c5454f9f890a 0x1b5e43489ad0dae) (w 0x2abc2ee80cf0f59 0x128c2d645dd83c2 0x1eb67ce82fc8e3f 0x2a2e43c8c1710e5)) (q (w 0x386a2edc1e10bb5 0x29827cec5db0a3e 0x305c40c4a618772 0x8e01188249f43) (w 0x37ec21f849b12f5 0x180c33485df12f7 0x2a2c3fc4dfb9496 0x25ee7cf897a9517)))) (q (q (q (w 0xc0a420c8410fad 0x3e7e0f0836301da 0x212c4568c17100d 0x25ee02b897a9097) (w 0x208a41fca8b107d 0x8143f8883113fe 0x25ec277809d0bca 0x20943338a5f1496)) (q (w 0x180c33488270cda 0x2414425409d905e 0x45441584db1952 0x19a433688250cd6) (w 0x2a046fd8629106e 0x2764178667013a 0x3ce208ac0e71055 0x27441345178a2e))) (q (q (w 0x24161ba81a0813b 0x180c41384dd0cf9 0x2742c6847c89bb 0x2a44665447d8c06) (w 0x21d24bdc3571326 0x25ee4bd888119f2 0x22b4318879f1135 0x50c415897b1f36)) (q (w 0x19b4412866908fa 0x2744cd862909b6 0x199c33588370c06 0x54c5e987d888fb) (w 0x20c40738c171016 0x30b41a289a10346 0x20fa318c7f11a26 0x14bc4258631128e))))) (q (q (q (q (w 0x19a433e84f31056 0x209c3368825013a 0x136c33584dd0c06 0x13cc33e409d88fa) (w 0x21244468c17100a 0x199c23e809d1156 0x19b441286690cd6 0x2b1a04ec4dd0c06)) (q (w 0x1dc2fd89890066 0x1dc0a980d301c6 0xd5c70d447d83c2 0x101620284cc89bb) (w 0x1df46e244cd93ce 0x18e420b85e28c07 0x18c670680228bc7 0x19b61ab8ee91055))) (q (q (w 0x1f665278cfb106d 0x37b23c4c4ef0f11 0x15341fd483f8ace 0xd5c49a43fb888a) (w 0x49c20684d88a9b 0x212648d80f2881b 0x1fc2425c4f31495 0x29024a3c82f14be)) (q (w 0x259c17f897b8082 0x262617183990d16 0xc4a4cdc4db1071 0x25ee171831512f6) (w 0x2686345811909d1 0xc6228bcc110a2d 0x314252fc3151e6e 0xd5c5c24a818c82)))) (q (q (q (w 0x2f4e1b08f0c9523 0x2ad44124c5185f6 0x212e425882c956b 0x136c41c830d1055) (w 0x212c27b8947013a 0x289c67b8a2289b7 0x292c26d89d69097 0x14bc74744db8fe2)) (q (w 0x15124a3c1e10bf6 0x349a511c59b0a0a 0xd7440a4a278732 0x72c38f4a4b90ea) (w 0x1c7e23b88e28397 0x33de4398a4f10e9 0x210a67dc4930879 0x1b44f84843982e))) (q (q (w 0x210e421889c93e3 0x31461718c51062d 0xb8c3338733106d 0x349e26d809d12de) (w 0x20aa6f6c3e9197d 0x1b344154dfb982e 0x136c4b789d70cd6 0xb2472a46cd8cd2)) (q (w 0x11142bf841716e6 0x39c0e68a5914ae 0xb2627784db12de 0x210c1648fa11015) (w 0x20ba164c96f09b6 0xb2633482c90f12 0x1e26164866b1109 0x73452c8a330a2d)))))) (q (q (q (q (q (w 0x19ac409451789de 0xb2616487890a2e 0xd5c33588c91025 0x25bc26d809d1022) (w 0x147c0d185a68a2f 0xd5c1cc893b1966 0x3b6c6c585a68f13 0x23b22d3ca330f12)) (q (w 0x27433f85a70aca 0x20dc28b84ef12de 0x20bc4cd82c90cce 0xb264168d270d9a) (w 0x81c39a8af91a79 0x145e1718123062e 0x1a622d3c7491b71 0x145a1a8c36106a2))) (q (q (w 0x1cd228bc2e30b42 0xb8c2d0893515f2 0x19ac59e882a8d9b 0x25bc04e84db0592) (w 0x13841ea8e10813b 0x24ec0c482fc8593 0x6261ae82e31e4a 0x168c2d581c70ac5)) (q (w 0x37021eac443087e 0x15640e5443f8726 0x136e1bd88248397 0x1e022b1c1a915cd) (w 0xe343658daf0c26 0x196c34080d701d2 0x338434d89350d3e 0x28622d1c2e306c6)))) (q (q (q (w 0xd8c2d1869b08d6 0x194c30f860e8d03 0x11fe23f841712ee 0x183e0e482e11915) (w 0xd141bd88c91049 0x40c276815a86f7 0x1b4071814e8f13 0x84c10a8b629017)) (q (w 0xf8c1b983de9087 0x23b62dd84c686e7 0x198432f85b9139d 0x1345f845b981ce) (w 0x14c04b89f3015e 0x3ba4591898e92ef 0x15a433f852f15c6 0x163c64f499b8ade))) (q (q (w 0x32342224a19891a 0x1114250892294af 0x18fc63d86ba9247 0x2c8e2b58aea95f3) (w 0x2fda59ec35713ed 0xbf25b1c4430b0a 0xf4c1458d77170e 0x148c2cc4b73879e)) (q (w 0x2fde3318350970f 0x1542087c10f1209 0x20aa083c4f5020e 0x17c46fc45518032) (w 0x37c6bb49058816 0x9945724c7b834e 0xd4c78183d317f6 0x322e465886c95cb))))) (q (q (q (q (w 0x20921c2c3851049 0x7f441241f183e2 0xde61bc882483fb 0x2092084c1091049) (w 0x22ec4124307860e 0x42e08588249177 0x209207ec0fd1049 0x41441240f981f2)) (q (w 0x19de33b8824820b 0x2092182c3051049 0xbc41c741f783ee 0x7e60fc8824871f) (w 0x2092101c2f10405 0xdd44124387870e 0x2a6e1788a9a86eb 0x20925b3cb671049))) (q (q (w 0x28a4412427584ea 0x29a653488249453 0x97a46ec8dd1049 0x358c412425f85e2) (w 0x306660c8824991b 0x209264fccff1049 0xbc42da4cff9c82 0x1a76178869c8b6b)) (q (w 0x2092547ca8f1049 0x40441248eb91d6 0xe2e178838a8203 0x662162c2c51049) (w 0x1e3c412419985e2 0x349e6f188248f1f 0x2092178c2f10dad 0xbcc41246d79096)))) (q (q (q (w 0x43e087882485e7 0x24f45778b9f18e5 0x34c2412c1a70732 0x273a1fbc3f7124e) (w 0x5c00a84c50cc6 0x249e2788b629097 0x19fc357871f1179 0x21f442384328e3f)) (q (w 0x31ce55e814e973f 0x1a9607786a50605 0xc0a6b1cc4111c5 0x14f45fa4d8b83b6) (w 0x37060398f649b73 0x1712468c39d11a1 0x115e30e865708ae 0x111230ec0e31941))) (q (q (w 0x14dc2d14ca1943a 0x15ac34085968b47 0x3b722d1c5370b46 0x2edc368468191d6) (w 0x152c23c4de39cca 0x2eac30b4df98afa 0x1ce473387b30da2 0xba45718a470d9e)) (q (w 0xc6418a85d1042a 0x22f456b8a9d0c5a 0x14ac51a4e118be2 0x28d649d8a9d117a) (w 0xd7451a853f1275 0x32d45a484d8946b 0x32d665f8a9c9693 0x1e02720c5850d71)))))))) (q (q (q (q (q (q (q (w 0x38c0a286cb1b22 0x209c01288289b23 0xe6c1cf8837105e 0xc5c5f688f89cab) (w 0x207276ec663095a 0x17ec747481d9f0a 0x3c860ed8f209e1b 0x160443684591889)) (q (w 0x3116229861690db 0x3c961ab869b17f6 0x2c3279bcb8b1115 0x25ec47a8b0d887e) (w 0x181c3274f3981de 0x3da466546078d76 0x193e2978b3d06ae 0x256a7b4c3c90479))) (q (q (w 0x5827c2c293052e 0x7846224f9b91ee 0x311612a8e451cd2 0x38ea23dc47b133d) (w 0xd8c437499f9562 0x14dc4fb4e3b901e 0x24ec4524fa186c6 0x26142898cce9f47)) (q (w 0x38c2b681231aca 0x1dec0308b388a27 0x261601e86d48ef7 0x3cda667c4971df9) (w 0x14cc291826b171a 0x2fec0da816b07a6 0x9ae33f83571276 0x1b3c5dc84d31241)))) (q (q (q (w 0x3d2c3d987b912c2 0x357a269c6950c2e 0x9cc2694d65868e 0x14bc4c78d9b0652) (w 0x134e33f88bd1dd2 0x68277ec0e718ed 0x23d279bc0950216 0x11b46144fa584ca)) (q (w 0x30562788c149f4f 0x20960d389e91049 0x107a4f4c0e712f5 0x28de2778a371b4e) (w 0x369e1f484910859 0x252a7abcf57079d 0x37746ac4fa981da 0x61c009814b0da2))) (q (q (w 0x355c5e18435095a 0x301c4b083e90922 0x266c4c7840f04e6 0x15a42b7852f1dd2) (w 0x3a2a6eec67f0be2 0x28da7d5cb190512 0x301a221c09d0886 0x18b454e4a37806e)) (q (w 0x3ebe09d84e89f5b 0x7b425583e909f9 0x3e0426184c70042 0x10446c44fd81ce) (w 0x338479c4fb192b6 0x3ce61ab8b3d05c6 0x258c0f687230e59 0x3ba432d875913aa))))) (q (q (q (q (w 0x2cf407783570b66 0x275632e8ce08e5b 0x1cb61ab8ee90e5a 0x2bc27d9cafb180d) (w 0x1d3c37b89c9197e 0x3d1c3c04af18956 0x28ec2bb86a09f6b 0xfda2bbc55b12fa)) (q (w 0x9cc7a943f781de 0x37fe6ff8e8e9ea7 0x10527dbc6591e8d 0x16f43ba86591432) (w 0x14b4501874f02ee 0x186457d87b69433 0x196421685bd0812 0x14b450c8f47091a))) (q (q (w 0xd5c2558a028c33 0x280a50ccab9098a 0x3ee625584bb1386 0x2d4433285091405) (w 0xbe417b8fb90982 0x2692284c2711432 0x131a235c43508d6 0x30b464f46958d2a)) (q (w 0x17f45db4a198a7a 0x243e2ab890e976f 0x19c464fc03f1a5d 0x316470e4fb98fe2) (w 0x31661f787ef0d3a 0x15d27ddc09d1065 0x143e35786b30a1e 0x7a42de863b0e5d)))) (q (q (q (w 0x2a8c1f789010b72 0x267a7dec0e71062 0x16e40f48dff16fe 0x19bc7de4b7f87de) (w 0x2c0469b84691f72 0x3ee63378ce29bff 0x2ca422284431069 0x17a416e8d171bfe)) (q (w 0x2ca445485fb1046 0x1fea045cb290116 0x24d4454cda50d3a 0x188468d86a1068a) (w 0x16e42de45578aae 0x240c308883107de 0x22c46483450d42 0x200a2decdff1e56))) (q (q (w 0x9840bb8941037a 0x31840b886110c92 0x31640e68e830706 0x31f404d866f1002) (w 0x16f422285490af6 0x20ac046808b1bfe 0x1112045cc9f0aae 0x19c4045408d9df2)) (q (w 0x20d20b8cf350117 0x2b5c412417792de 0x28945bf454993c6 0x2fb41f78e49136a) (w 0x3ad22abc2e30b5e 0x245c46c8727072e 0x16f617180050176 0x2c4c18884b114e5)))))) (q (q (q (q (q (w 0x1d040d582be8c93 0xe7c22a895a8e83 0xc361868f6a88ab 0x1e04590876d1d5d) (w 0x18ac2b98474904b 0x12fc6af447590fa 0x2612589c34b168e 0x261621a842d0026)) (q (w 0x10b4009803d1ab1 0x14bc4de4b7f886a 0x31861cc8f62937b 0x245a362c11b0d89) (w 0x1b144f58dd90076 0xee59d87190e4a 0x1c961cf83d91cf5 0x207a5e7cbcf10c5))) (q (q (w 0x218a64fcf951eb2 0x293c44d49e593ca 0x30c4324d59911e 0xea6ffc86710c6) (w 0x17ec7ce403b85c6 0x1b455e8b649cf7 0x2d960a9814d0a6a 0x208a741c04d09cd)) (q (w 0x9d435e4eb584a2 0x3db450642758b02 0x9d453784db068a 0x13c40b088371056) (w 0x41441781d31e6a 0x3a13ac679105a 0x20bc27881d3191a 0x229213ac82d04ea)))) (q (q (q (w 0x205c29e893b147e 0x28fe2f88b42941b 0x3cae2fb86771139 0x20da693cd271139) (w 0xd141be84db141a 0x4dc0aa8f4c941b 0x19dc693883682ab 0x28341ef4d279e6a)) (q (w 0xb744114a0d910a 0x3d36212823e85bb 0x19dc0808f2d1139 0xc4c3308d27102e) (w 0xe4447f8823041e 0x1f3a47fc96f1142 0x76402e8243055e 0x4dc47b810102ae))) (q (q (w 0x90c15783e48f9f 0xc1409b815700ba 0x8dc235430583b2 0x78c29d83131562) (w 0x38e451c8ab50cc6 0x33c33b889d07de 0x1f3c40b8305060e 0x22847958391006e)) (q (w 0xc164428a0d12de 0x208c03e82271a09 0x283447f889f060a 0x22144b788a11e56) (w 0x14ee20d85e6860b 0x17403e8baf1045 0x7e60fc88228f9f 0x100c51c8a3f113a))))) (q (q (q (q (w 0x1f3c0ab805b019e 0x349c40b405b83b2 0x16c18387cf91ee 0xaac154853b113e) (w 0xe4409b83051282 0x25bc4508f2b141a 0x1f3c0ab405b910a 0x16c43383230096)) (q (w 0x22144b788a1026e 0x20b433c827511ca 0xebc29e8fa28097 0x136c1bc8837102e) (w 0x2834025834506fa 0x12e33c888511ca 0x34942d6846514f5 0xb2c1f2405b86de))) (q (q (w 0x30240aa88b08557 0x1f4411805d117a 0xe4415788bd10e2 0x111402d83df07ca) (w 0x15942bd85810afe 0x4dc0af8ceb1b0e 0xfc2788837184e 0x9d4025817703a6)) (q (w 0x12344b0404b905a 0x55633c882a80b7 0x33fc13ac6771061 0x12c182c1550597) (w 0x4e4543404b9d4a 0x25bc025883486df 0xdf67be88348097 0x2274456830d10d1)))) (q (q (q (w 0x20d466b882a88cb 0x25bc02586790cee 0x14ee6b9882e8097 0x1f3e4598ebf0031) (w 0x208a03ec07d1045 0x19a4570460d8c1a 0xcd2450c52f0952 0x20bc3348c490a3e)) (q (w 0xae615c8822866b 0x3eec45083330669 0x15641a143358952 0x110c52a8343888a) (w 0x3224605889f1036 0x208c025809d1f3e 0xcd441684f3190a 0x208a450c6691062))) (q (q (w 0x19a44508831128e 0x20b4279804b190a 0x257c4554335866a 0x32143348a831046) (w 0x20b42798667115e 0x27402583351ed6 0x1a7a19ac66b1056 0x194a450c3630a6e)) (q (w 0x1b6441348b18c3e 0x2ffc007813709ce 0x7846b588228db3 0x22ce455890103b2) (w 0x22cc49a836311e1 0x19c433a8c650096 0x574067815f0db2 0x93441146d9826e))))))) (q (q (q (q (q (q (w 0x12ee25d8b50849b 0x178420182051bc9 0x177e31b81230bbe 0x1aee35d87911439) (w 0x2a323c8c32915a1 0xadc39d48b38272 0x381c1e783d3072a 0xb5c14248ff9d0e)) (q (w 0x25062788c8a850b 0x3b8c4a3c477141d 0xb24e9c65d13a6 0xe41e78c7b0516) (w 0xd540a9814d07a6 0x3846dc4a0d81be 0x28e600e8ede941f 0x29ee46c8a3f9f62))) (q (q (w 0x2a0e18f821f06e9 0x24ec29385390e3d 0x20bc41c88370186 0x20dc1828176956b) (w 0x128c6df43059e6a 0x96c1508dc295a3 0x2b4251810f0f62 0x1ec423c40ad8aaa)) (q (w 0x2d405680b10132 0x3c1c7c640ad8aaa 0x2c612e8385012e 0x614416813914e1) (w 0x19e42f4882f1056 0x68c16881f104a2 0x1e7c41540b58106 0x19dc33c88371062)))) (q (q (q (w 0x2d4459882d1e6a 0x3a087c7f1060a 0x20720c2c809058a 0x19e4162881712de) (w 0x2a34098810f001e 0x298c18280b51166 0x207429d40b58fe2 0x2f409c831b1506)) (q (w 0x2043c7815712de 0x68c08281f70cf2 0x19e440e84fa817b 0xc840ad88eb12de) (w 0x43c278853a821f 0xc8407c815b11d6 0x68c05e800f0262 0x6ac3eb40bd94c6))) (q (q (w 0x2d63f880b5017a 0x13e405ec37d1059 0x1645268cd909ea 0x1665438323045e) (w 0x13e42f780d11055 0x19dc60c883109ea 0x4d4098882d001e 0x20cc3eb80590272)) (q (w 0xc140d181ab105e 0x34605a88230fe2 0x3e653984a91055 0x902087c82f09ea) (w 0x5843eb805d057a 0xc7c102810f1832 0x7f441889150bde 0x4c4416800f0cee))))) (q (q (q (q (w 0x23dc08c8139026a 0x20bc419880900b2 0x1fc405a80d11046 0x202202cc1a3060a) (w 0x111205ac059034e 0x1afc2be858315a2 0xa6c1dc82a5054e 0x8a40d18323045e)) (q (w 0x27ea068c059016a 0x1564222849d013e 0x11e204fc0970a96 0x25c04f819d172a) (w 0x3448a83b7070a 0x68c11480d10642 0x3a006c0b500b2 0x23ac11181fd01fa))) (q (q (w 0x341908323151a 0x1640da882f016a 0x160c24e85a8801b 0x32c65b8c83088a) (w 0x27e518800f1076 0x2b441580c302ed 0x20b404f804f0092 0x2e7422580b0809f)) (q (w 0x1554222882b0b06 0x27e28f854b0ab2 0x13a056c0c302a9 0x3b6a027c82d013e) (w 0x2c448a8f6718a6 0x4ec09e800f0216 0x344178229009e 0x68c02c8143036a)))) (q (q (q (w 0x3602c81a71012 0x65c5fe825d1999 0x298408083750402 0x179a027c67711ee) (w 0x13c0a0805500ae 0x340d186371ce6 0xc1a027c00d155a 0xee448a83751182)) (q (w 0x66c5408eda80ab 0x32dc32287f080af 0x1afc2be8583088a 0x15402b83750c86) (w 0x13c06481310196 0x13e00681a30782 0x15640481a70fe1 0x1f5c41584f51831))) (q (q (w 0x20b400781ab0186 0x1540d18809106a 0x1547ae813100af 0x13e006809d009e) (w 0x3cdc76d86410d81 0xdd432186be80b3 0x42c058891500b2 0x1543f8800f0452)) (q (w 0x4e42c0813b027a 0x13e00681a3009e 0x4e402cccc7105d 0x2c60278058813f) (w 0x65c5c083b702f5 0x29a45cd82010b12 0x1a041ba86790202 0x4c479a88f714c2)))))) (q (q (q (q (q (w 0x3433b81a30162 0x20ba04fc04f013e 0x27c02780b19b3a 0x35e423f8444809f) (w 0x16046f38d7b05b2 0x27e7398637013a 0x27c056c0ad1059 0x32a404e8229106a)) (q (w 0x1fc40d1800d009e 0x20ba04fc05900aa 0x11644f980b5998a 0x2e6c28c80510ac2) (w 0x404547890d1182 0x2c479a88f70cf2 0xc8c5438ca90346 0x27c546825d0642))) (q (q (w 0x3b6a028c00d009e 0x32a447b8a8f1a56 0x13c402b40b1951a 0x3d7404e815b019a) (w 0x13c04f80510162 0x5e202bc1a3001a 0x2c446e80571ce6 0x3d74546825d00a2)) (q (w 0x68c006804f013e 0x13e427880bc809f 0x1fc3eb405189ea 0x4c4404800f0356) (w 0x68c0ad8c2702c2 0x444526832280af 0x14402b810911ba 0x30c3ef40518346)))) (q (q (q (w 0x2f202bc7e10fd2 0x2a40ad84f109ea 0x14602888f70346 0x4e44b780ad1069) (w 0x3e4419405180a2 0x46441a809d09ee 0x55204fc139105a 0x6bc0c28b250032)) (q (w 0x306404f882f105a 0x4c40078677016a 0x1440d18139026a 0x1f8c0d58816813f) (w 0xa454381011dc2 0x68c082815700fe 0x20ba03fc09f00a2 0x23dc6ce40a980a2))) (q (q (w 0x2c66ce80a8815b 0x2a1c190816d001d 0x2c405a815700f6 0x13c0d180a9015a) (w 0x1fc04f80510782 0x1ee15282cc80a3 0xc841c88ab71179 0x1fe41c813d148a)) (q (w 0x208c33b8b251361 0x3f4066409f840a 0xc8c04f88bb001e 0x3c0858c92813f) (w 0xef41a0809f0276 0x20b411481a30782 0x2ad41e483450186 0x3a941c8868d0b1a))))) (q (q (q (q (w 0x27e02780510fe2 0x3c04a8a6f015d 0x2a1c154829d0276 0xe4455a8345013e) (w 0x1a34114858d0346 0x3a94061882d00fe 0x27e02780510fe2 0x147c0ec8f691275)) (q (w 0x3cdc1838823164a 0x25403d83751176 0x814007810b0cee 0x27c190831f0276) (w 0x68c061882d00fe 0x1443f88ea50452 0x1640aa804f1072 0x14402a817700a2))) (q (q (w 0x14621c8574809f 0x15630989af06b1 0x371c2bd857f067d 0x1fe69c886480f7) (w 0x151c27a8e3f1cd9 0x25ec7d88c06813f 0x26ac794843c8153 0x2e1a056cbc51c96)) (q (w 0x1cbc2f640af87fa 0xf3c17c84c48163 0x1ee41b585c31aea 0x2f0c5ee877d1406) (w 0xb8c3cb83ef15b2 0x3261f78380817b 0x30ba065c1c31949 0x4341fd40cd8386)))) (q (q (q (w 0x3e6252860e81a3 0x5ca07ec4f110d9 0x17dc59341098bf6 0x4361468faa8217) (w 0xcda087c3570f59 0x14bc4d541118bd6 0x50633f816a8277 0x11d20aac5f708d5)) (q (w 0x77c66e416b8822 0x5ce2f8826e82db 0x212a0bbc5f70ead 0x39c520417981ca) (w 0x6162d7868882f7 0x3e720cdc43b1b11 0xb3c41141ab8bba 0x806169882283fb))) (q (q (w 0x208a0f8c1f11045 0xb6c41142518586 0x9be305882284bb 0x208a14dc6011045) (w 0xb7c411429d8c0a 0xa9616388228543 0x208a041c0831045 0x7dc41140818102)) (q (w 0x87e10f882283ef 0x208a110c2211045 0x8944114227844e 0x7d60fa8822844b) (w 0x208a0fdc1fb1045 0x92441142238446 0x91e12388228493 0x208a127c24f1045))))))))) (q (q (q (q (q (q (q (q (w 0x8cc116424b8496 0x8be119822e845b 0x222043c233010d 0x3c8471440898466) (w 0xb74127423386c2 0xaa611285e4854f 0x11ea161c62d1ea9 0xb7479d42c58766)) (q (w 0x3e1410985d4858f 0xb3e24b8432859b 0x8b2168cbb903d5 0x1e4c5bf422d8546) (w 0x78c05f835d01e2 0x39344cb898b1996 0x2fa429783ef1d1e 0x332c17c8996817f))) (q (q (w 0x78e1f7852f1d1e 0xfbc2f686951c91 0x1044ab42a381ce 0x27fc0848aa71c8a) (w 0x3c3a169c07703c2 0x120216ccac5028a 0x1b443658b8f188a 0x1ac3dd87c301a6)) (q (w 0x1861ab877b00c2 0x274a16dcb191665 0xc5418c82e90526 0x11b41fe8b9285bf) (w 0x263c2bc431b8b3a 0x614469433797aa 0xdd618d859886b3 0x4442578eb70f8d)))) (q (q (q (w 0x44669f840b17e6 0xe647718ecf05bd 0x202c6c942df8cfe 0x92a1bec0450816) (w 0x3a125c20103ea 0xa601483819e9e 0x2c21c0c0810701 0x62c5bd4385880e)) (q (w 0x1b14361814d0656 0x38468043b98c76 0xef61b68ac681c3 0x37c1aa897f1419) (w 0x2dec36843fb834e 0x18ac47043fd991e 0x12e425e899c8823 0x982225c1e115da))) (q (q (w 0x1eba152c201054a 0x7841f78f0d12a6 0xc0f6446b8bf6 0x1b4c367812b0e32) (w 0xbfc427834706a6 0x27a418a821505fa 0x258a095c2e30626 0x13bc3e442158a5e)) (q (w 0x2dc02380b288eb 0x27742e789ea808f 0x22205bc65f0246 0x3ec0ad447b804e) (w 0x11fe0408dde81f7 0x35b207dc13101f5 0x3a240c22514b6 0x7b224ecb6900fa))))) (q (q (q (q (w 0x391417e84a3803a 0x1c6c398834f05ca 0x146603e86d889ef 0x14ee111813d0639) (w 0xb9c7058041158d 0x7846d18907029e 0x53a2a3c9ff00ee 0xf8a01ec03d0086)) (q (w 0xd5c7ce45618766 0x3614117457d8bf2 0x160e306867c845f 0x162609a8223194d) (w 0x16a60048c1b0db1 0x2d228cc0090a31 0x37845b445c38542 0x4140fb83068bbb))) (q (q (w 0x1260248e82820b 0x24e20fbc2250701 0xe060ad815f00fa 0x56c0af807d1289) (w 0x17ae2248b208bcf 0x17be112829d049d 0x7e010801f1201 0x240449a834f02d9)) (q (w 0x18061a78d5e8bf7 0x2a4a302c76d07f1 0xc2c324460b8262 0x2e3c1b58bbe8617) (w 0xd6c732460d856e 0xa6c2f2460f8696 0xe6c7d645e5844a 0x14069802c8c83)))) (q (q (q (w 0x191669f84888c87 0x23845eb8e9915a5 0x19fc2d78a470d5e 0x18540f385be8c93) (w 0x104e2b684128b7f 0x382340c5f1113d 0xb74498407180e2 0x8fc02f8b348d13)) (q (w 0x2cbc06b8e6512aa 0x368c2b8835f069a 0xb8c7298e2703c2 0x153c28e87d08d2b) (w 0x181c350451d8b0a 0xa7472084450c42 0x26722a7cf430c6e 0x181e0f080ed0a62))) (q (q (w 0x289461946c19062 0x1b662d785ed175a 0x181c14e82a51941 0x18dc1db8ddb1022) (w 0x19c44398f3519da 0x1a8414e89ca8e37 0x1884408838b0c0e 0x153c1a28e368717)) (q (w 0xb8c1c5855f1222 0x21cc38d89c710c2 0x39046768f4310f2 0xe2e79a86710c6e) (w 0xd3436582cd0e69 0x2b7c0f3894b16f6 0x3b42d782e31202 0x153e0f883ae859b)))))) (q (q (q (q (q (w 0x2c5229dc3b30a75 0x9ec101455f87e2 0x9ee72084448407 0x1c6e31e88cb0ca9) (w 0xc1a397c21f063d 0x20822a7c3dd0a9e 0x1d5e1a283831c3a 0x1e3e0f088e91a51)) (q (w 0x6f20c0c6070301 0x26ea0dec29d0442 0x13c42704221841e 0x2b02270c57f082e) (w 0x94431457f8cbe 0xa92303c87302e2 0x1e4e3268653192e 0x21a43088e6b1c91))) (q (q (w 0xbc63fb866f05e2 0x53c261857f180d 0x13f22bfc5f100ee 0x1e7e4a589d106be) (w 0x249c63c8aa91821 0x80432b47ad89e2 0x3ea2100c26f0c3e 0xf5232bc81f0f6a)) (q (w 0x1ea464d43d58936 0x2f7c08847a98b02 0x38ac5f08bab0866 0x1ec62d785f10816) (w 0x1b5a013c0270109 0x74c1f2408583aa 0x21ac15188688daf 0x7346bd47d190c6)))) (q (q (q (w 0x250449384448fbf 0x238412588008fd3 0x191c3148403009a 0x3dc47208bc11a3e) (w 0xd14142404d8b02 0x17141f384631572 0x1f4413781f50c3e 0x1fa2125c8630df6)) (q (w 0x22c464b40fd81fa 0xa1624d863d0caa 0x100c231c1191af1 0x16041078b5d0632) (w 0x27c52984448b8b 0x33d477c833d071e 0x12c0e98f3b0dae 0x3cba04fc2dd09ea))) (q (q (w 0x39f42224647839a 0x1fa627a81d31df2 0xb745b08a1d189d 0x208e31b8e73053a) (w 0x194a41dc58114ed 0x11fc24e484b8c4a 0x3ee27a81d301f6 0xa0413f8ac30f25)) (q (w 0x37541d68a2f04de 0x75425382d507c6 0x6c40f8dc10fd6 0x187461b43ad85ba) (w 0x127645b8663095e 0xd0a3c9c4570889 0xd0e0e98a5514b2 0x3ec124892919e9))))) (q (q (q (q (w 0x21b614e82dd0dae 0x1f4458c081001d 0x88c09e832280fb 0x22ee33088b8827b) (w 0x14bc364872d1125 0x1fcc43948c18032 0x218c00c88648fe7 0xfdc51280b09197)) (q (w 0x2c609585af07de 0x234e4f482e317d6 0x237606d84bf1309 0x3ce2470c39113d1) (w 0x1c62474c6c90a5e 0x3ad21dccb3b0772 0x9bc0fc82a10106 0x1b62475c8690fb6))) (q (q (w 0x19bc43489ad15b2 0x2ada483c68d10d6 0x147c6e985991c4a 0xe441e783450d42) (w 0x4e454686230642 0x2f0c483490d9e86 0x2f94284490d921a 0x16bc2f683ef1872)) (q (w 0x22545e1866f1126 0x21a2284c019121a 0x2f3c437872d0d92 0xd5c29783748bdb) (w 0x14262848375906e 0x19dc0f881011031 0x1cb647588b306de 0x8e439683ef05e5)))) (q (q (q (w 0x70c5b442f38a5e 0x13ec4658a4b0106 0x41411c82f30fc2 0x166418d834506ba) (w 0x142479a88370a5e 0x150a082c0190cf6 0x2a346ce8ddb124a 0x20b47a188270272)) (q (w 0x7b438e87b685e7 0x1d646658d0309f7 0x854364852f0d4a 0x2a34131883706ae) (w 0x230441b45098272 0xbcc18285ed0a12 0x3c9a082c019020a 0x19dc2f48fb90c9e))) (q (q (w 0x41608282f399c6 0x2f4144812b114d 0x19bc1c8895b07a2 0x6466785650d7a) (w 0x70c52b43058d1a 0x1f9428e82a10106 0x1a3418480bd1032 0x19bc0a183051e86)) (q (w 0x2f444943059366 0x19bc3468019060a 0x7e408043059e6a 0xf4460e881b114e) (w 0x30a439d8287072e 0x11b418d835d19fe 0x30fc2ce8599168e 0xdd441b852f0dd6))))))) (q (q (q (q (q (q (w 0x295a080c105060a 0x1f9c02e851d0542 0x165436c84351036 0x3d0c34681a30a5a) (w 0x2fb4419428787de 0x36c2db836b0da2 0x265c0858e8f13d2 0xfdc3cb8ad9050e)) (q (w 0x6dc184883107de 0x6433782e3035e 0x40400c882d0217 0x20da080cf35020a) (w 0x64082814311d2 0xb2c41b41058202 0xbcc0808105050f 0x241c6ed88088203))) (q (q (w 0x3d0c5b18445088e 0x2322082c019105a 0x2f4400881918e2 0x42c74e868d0cde) (w 0x2f67a18b63088a 0x155c085c66f1125 0x41405e87fd112a 0x6433d85011d3a)) (q (w 0xdd205ecf350202 0x35dc765410580b2 0x2f40808104860b 0x3c9a05ec0bd050e) (w 0xbcc05e41019f72 0x4162838eb0817b 0x15141c9818d1a0d 0x1e5c082888b0efa)))) (q (q (q (w 0x2f8c445428785c6 0x2bc1c98b0d16ee 0xd5c6598ae51d3e 0x3c4c00e82e317d6) (w 0x20aa179c5f10a9a 0x2ec416740bd817a 0x31a403985650232 0x3a3427b43759806)) (q (w 0xa2c15f873f0e9e 0x39bc4c18ae5015e 0x20a21fbc1b506ae 0x3e0c26340bd817a) (w 0x20ba283cf81137a 0x156c17840bd817a 0x28ec1c886db101e 0x207a284c86f0fee))) (q (q (w 0xe8a2a1c80507f6 0x12240a943a3960a 0x151639c8735191e 0x16de0a288430631) (w 0x278c1e88c1d0a89 0x249c491454595ae 0x21bc2848cad09e2 0x160460a45098b02)) (q (w 0x18c5608dd88bdb 0xb9c0f687190d86 0x392417e83030cc2 0x1a942f687f101ce) (w 0x1b664198de704c6 0xb262c084f10591 0x32b42bb851d12d5 0x232416488050fde))))) (q (q (q (q (w 0x2f436c85091366 0x2f4061882d0202 0x188c6a686a08593 0xd0463e45099e86) (w 0x142431f844504c2 0x28ec4be8f43121e 0x1eb41ea8cc084c3 0x14262c084f1124e)) (q (w 0x14761a28261106d 0x30c41680bd0592 0x9bc42242c9817a 0x1bec71987d107ce) (w 0x2f440785090fee 0xb2461683570d1a 0x13ee27d8f248aef 0x39244c883030d26))) (q (q (w 0x1fc41ab86a501ce 0xb246f38263182a 0x28ea349c0bd0b02 0x1a4c2bb893511c2) (w 0xb2405e83570186 0x15de061882c8593 0x2f406182c91059 0x36e2349cea50593)) (q (w 0x1ea236cc80f153e 0x2f42c084f107aa 0xeea1eac6930d1a 0x3904641863f18be) (w 0x32621ddc5810a96 0x7e422b84450936 0xe4451d445784de 0x118a2a5c3cf0937)))) (q (q (q (w 0x33c31e814d083e 0x152c1a283070d72 0x13c09e85810fe2 0x2f44138de703e2) (w 0x194a183c3d50592 0x1fc2231c6270c7a 0x118c22243d587aa 0xabc6bd84a708ae)) (q (w 0xf3c1e681a30452 0x160435e83910776 0x115c4e38a3a88af 0x2f41648a0f1012) (w 0x1a4c18383090d1a 0x35ec3d342c987aa 0x151441944578346 0x16041c883bb08ae))) (q (q (w 0x20242c086bd0612 0xb241ad835d0696 0x1a4c18380bd07aa 0x20ac05e857709be) (w 0xb261498216817b 0x308a05ec0bd1051 0x7c263430783fa 0x115e68682c487ab)) (q (w 0x21a2231c9e5193e 0x32f426fc66f132e 0x3cec02582c510de 0x151468688368a8b) (w 0x2f416e8f3b08c6 0x228c22b886688c7 0x207a231c0bd08c6 0x15161a28d0d1c3a)))))) (q (q (q (q (q (w 0x19bc29882cd1061 0x3ec42f888371012 0x152e2a283dd0722 0x152c40d8e631861) (w 0x152e2a283e50346 0x26c44e851f0599 0x227c451866f0be2 0x73c7d8854b1912)) (q (w 0xf741f28391075e 0x3cec02584630a8a 0x2022166c0bd05ba 0x3cec0258463985a) (w 0xb3616680bd05ba 0x151640284570fed 0x152e4138457106d 0x11144008d1b18b1))) (q (q (w 0x17c44028f430cde 0x189c2ab8f188c4f 0x20cc5b18ea50be2 0x1cbc1b8454b8a96) (w 0x1fdc3f783b3058a 0xdd457b896c8aaf 0x30b42ab88271012 0xd1468946278be2)) (q (w 0x189c4358803058a 0x189e33b8800858b 0xebc1d9820110d1 0x2bf42b2848b0d7a) (w 0x6a45144201978e 0x189c10081a30366 0x80616286a319fe 0x764234826f0f25)))) (q (q (q (w 0x1fc44da84fd1062 0x338441985f103c6 0x14bc5b182dd05c6 0x19ec280854b0402) (w 0x1e4a162c0bd059a 0x20047a1826f03f2 0x28a20fccb6305ba 0xdd44e4880915ee)) (q (w 0x33fc0fc88330be2 0x152c3518201058a 0x2f4166867b0a02 0xc1c1f241f9905e) (w 0xee2100c1cd09b6 0xb164da88c905c6 0xb362a28c2d0aad 0x982183c3ad10dd))) (q (q (w 0x28f412543759a1a 0x2e9c33d82cd060e 0x7e407e83750b02 0x1343d3424b817a) (w 0x23644ad8119040a 0x1fbc3ef86470722 0xb7440188051c46 0xdd42c08ba704b6)) (q (w 0x187c621404d81fa 0x2fbc418801104de 0x202410982a30fbe 0xe4456b895b1066) (w 0x20dc71186010d7a 0x13407389b503b2 0xffc131824b05c6 0x7e41ba8581174e))))) (q (q (q (q (w 0x9c123404d817a 0xf742a78a950462 0x8041bc81f1010a 0x2f416e804b1682) (w 0x7e42c08ba7009a 0x2522013c82b017a 0x1f475a404d838a 0x33a4180860b03b2)) (q (w 0x3dcc07685a306c6 0xb744178f3b0a5e 0x3f600c85e91ed6 0x3b0c07387d90d01) (w 0x2f4416801901fa 0x9c7bf882b004e 0x6433b8ce281fb 0x7c607e8027105a))) (q (q (w 0x19dc1028a05110d 0x11dc56741f994d6 0x288469f883f09b2 0x218c09189f90426) (w 0x1fec20585f103f2 0x7c44448883110a 0x3f402580270d46 0x6940a841f1817a)) (q (w 0x218c02b81750246 0x20743fd81f9010a 0x20b47c382010186 0x9c07e804b03e2) (w 0x2e72013c67b017a 0x111435085850c46 0x376c1c48f4312ba 0x21647e814c80af)))) (q (q (q (w 0x43a05ecf431a99 0x391207ec6011802 0x38c5cb868309f6 0x1cfc15f849501fa) (w 0x3d241e7828b09ee 0x5d61ab81b515ca 0x33820d2c0191059 0x258a0f8cae50b22)) (q (w 0x7c432541f98c26 0x3c4c00e82e30de2 0x1ad436c41f18a9a 0x292100c86116ce) (w 0x29633d881d1496 0x1492109c1c71f35 0x2f3c2834231835e 0x30b4402424b90de))) (q (q (w 0x9443fa425b8fde 0x236a128c1cd07c6 0x24d4480860106c2 0xb361128dd284df) (w 0x1aea180c0850e69 0x39042228a1d0b86 0x9c14e86371e86 0x26b45e789c4860f)) (q (w 0x27121bcc68d10ce 0xfbc2fb8b6f0976 0x3c4c2a688e9113a 0x9ea1c4c35705c6) (w 0x18dc43f8f430716 0xc1e183882884f7 0xa8432a849f1dad 0x1ae42b28ccf0fc2)))))))) (q (q (q (q (q (q (q (w 0xa7431b8f6b1122 0xa74327438b804e 0x1f415285ee875b 0xc8c18f8131076e) (w 0x335442643b7844a 0xeb41bc83b70ffa 0x9c706852f167a 0x2c321bcc38b06ae)) (q (w 0xe342fb87a119c2 0x36c07780190952 0x2cf41c482e31e26 0x383429783ad06f2) (w 0x9c1c58357105e 0x1b546144379860e 0xfc41f4812519c2 0xb8c0ee84c11976))) (q (q (w 0x3cf42018a0108d2 0x17dc43c8d151b9e 0x21fc29788750952 0xde443b87f319ee) (w 0x17820eec027060e 0xde631b8307844a 0x20ec2bb4389853a 0x77601381dd0717)) (q (w 0x18dc72083b10889 0xeb607389bc871b 0x20dc29785c10b2d 0x20bc5b08b170916) (w 0x77401382dd053a 0x77601381dd1046 0x20bc0ee82cb1d49 0xec669788368597)))) (q (q (q (w 0xe321dccaa51195 0xb7431b829d143a 0x68c0ce80a4871b 0x30c33d84230d76) (w 0xcf4250864d0c22 0x37cc67682830682 0x28744bc864d054a 0x19dc5ec84450942)) (q (w 0x39cc41d8f35106e 0x7740138637053a 0x9c16588230596 0x29ec21f86e8814b) (w 0x6762de801d01e6 0x1b2a0eec1f103ce 0x281a0f3c7291236 0x81411389eb128a))) (q (q (w 0x296052882a844f 0x168c78981dd0a99 0xa0e1088bb683bb 0x131a152cef51bad) (w 0x1392165c2ff192a 0xd0669a833d8232 0xb21ffc1c317b5 0x12fc658449595f6)) (q (w 0x1a0c77444bb85f6 0x1cd2292c34f0a0f 0x15165c886cb1622 0x11ae23580cf10a5) (w 0x83c18c88551b41 0x153e6dd81908a97 0xa7a2dec04f104d 0x19411f40898112))))) (q (q (q (q (w 0x17cc19e854a853f 0x55402180ac867b 0xfbc5798151134a 0x323c4fe40ad80ee) (w 0x1be42bf40918122 0xc6423982e9028a 0xf1c1108b430626 0xac415b860d0122)) (q (w 0x2462f9820f1362 0x19922a5cf111d35 0x183a2bfc2eb095a 0x2cba2e0c9b10a96) (w 0x20f22e1c2e30ae2 0x4432d84b11b36 0x24bc41f84d509b2 0x37f42fd40118232))) (q (q (w 0x3962258c2e315ea 0x32bc4e644d58766 0x2922f9c1df01de 0x15c404460d8bfa) (w 0x20b441b860f904e 0x189e33788368c47 0x29433786c10c1d 0x183e752882f106e)) (q (w 0x18fe7b5863d905a 0x1ecc1478bb70d85 0x8540ed8d03172e 0x13043ac86c91626) (w 0x27dc07780db1386 0x29435183570a5e 0x2b62323c82f0c7e 0xa3c2bc82410852)))) (q (q (q (w 0x1bac2cc8b9708da 0x209c027859d187e 0x14bc05286a3168e 0x17f431f86470996) (w 0x3dbc052464d814a 0x6942fc82748cab 0x20bc32380a50c9a 0x76c74c83a284eb)) (q (w 0x191e34d87590cb2 0x8f432f82f90321 0xd841d18abb1d32 0x2e442f985250c8e) (w 0x142c40d43a38a5e 0x1fda285c87b1006 0x2942323c8610096 0xc82326cb4113c2))) (q (q (w 0x284441446818272 0x872350c8270d27 0x7844aa8243051e 0x209c350850a843b) (w 0x39c1b08f5e8d43 0x8743508d13075a 0x1d7c3d5852f0746 0x9d41d287630e56)) (q (w 0x18fc0528c2d0d46 0x20a210ec0a50bfa 0xe9641383a38c9a 0x18fc2978275043a) (w 0x9d627f882c843b 0x2caa10ec21d105d 0x10a4212859b08ee 0x2e441e284c5165a)))))) (q (q (q (q (q (w 0x32e447c8495095a 0x8f40ed87350e76 0x302469a820f0072 0xb8c79f83970726) (w 0x13fe6768832875b 0x8741c880a5075a 0x36c73243ad8996 0x6d478b83008c7f)) (q (w 0xe4c05283ad01ce 0x1834752821d072e 0x332c2d08c048603 0xd5c17186c9042a) (w 0x1a8621f8d60875b 0x54350835b19bd 0x1a86604820f047a 0x1ad62978df11995))) (q (q (w 0x1bac2cc8fa70b39 0x1ecc35a83c50d77 0xe5c1c9843f0e76 0x373c418443f8a5e) (w 0x9c411e82051066 0x1a8421f835b0d3e 0xe5c18083ad0a5e 0x2fc052821d0726)) (q (w 0xe4c1cb8301075a 0x10fa350c0a5043a 0x8c7a485b306b6 0xc041d684cb0d42) (w 0x29410e8393072e 0x17f40d280a50bfa 0xca431f4301814a 0x3c647138ac512aa)))) (q (q (q (w 0x29410e8f3f0c1a 0x1b443b283a6887f 0x240411e80db041a 0x10fc12a825303b6) (w 0x1a8c10e80a51e7e 0x10fe75283010c1a 0x3cfc01c807711f1 0x17f4120463f9722)) (q (w 0x168473289eb0c7e 0x3cfc17185251722 0x3d142b8463f8a5e 0x1ecc3dd86cf0e46) (w 0x1ad44e1865d0d06 0x26f2350c52f0d36 0x378a360c52f1ebe 0x1d541b386c101b2))) (q (q (w 0x1c84391871d0f76 0xca43a5823d03de 0x15c458341ef8d42 0x1a7c32e86830b76) (w 0x1a0e297869b1996 0x1a8629788ed1379 0xbae17580bb062d 0x3c61b38c9101e1)) (q (w 0xcdc2bc85bb15b1 0x61c4ed859d08da 0x8f435082eb01e2 0x8c34183290e96) (w 0x18fc0f785b30226 0x1672078c52f0a96 0x61e21480750372 0x1b1c38a83fd01b2))))) (q (q (q (q (w 0x8341d3875f0eca 0x1a7c138823d0486 0x14bc2a58bf51996 0x61a06cc25304aa) (w 0x28b43b280d50e2a 0x26f4461820d074e 0xd94139823d0486 0x14bc2a580d904da)) (q (w 0x18fc078825304aa 0x29435184cb0bfa 0x9d421f8301043a 0x14e460040d5814a) (w 0x20ba06cc69b0d32 0x3c624d80d581aa 0x356078857701a9 0x3c64378a3d10fd))) (q (q (w 0x188a0c3ca3b1059 0x7be41783d1035e 0x7bc10ec3570b79 0x6406a83d1079a) (w 0x209c22b882883df 0x175a129c83719da 0x130c263865f084a 0x8f41208bf905f2)) (q (w 0x2e442f985251576 0x7bc41442758a5e 0x29413a88328603 0x193441342759702) (w 0x20bc2978275062f 0x9d60f782530602 0x30b4413896d1011 0x159429785990346)))) (q (q (q (w 0xc04417852f062e 0x7be0f7825304ea 0x153a129cdd71065 0x30241078039179a) (w 0x20c213ac52f0a96 0xbac6c14301817e 0x1bfc4de81c1040e 0x123421e89611116)) (q (w 0x65c0b18f61017e 0x36742cb88f70132 0xd140d180190a5e 0x2d41e6834b06ae) (w 0x111c1e880590286 0x2946eb84fe816b 0x2e4473241639d4a 0x65e297895b0a4a))) (q (q (w 0x2d0a175cf3f105e 0x165c27f8c09084e 0x159405280d50a5e 0x7bc0b186bd105e) (w 0x15c6ce41ef81aa 0xf444178837104e 0xecc43f405781aa 0xea4414431790de)) (q (w 0x7bc02b83298d46 0xf4410e83cc80af 0xcde03286dc843b 0x35402b821d0651) (w 0x884419405783de 0x29435c8a770c52 0x161419f8d9c843b 0x8b210ecf43043a))))))) (q (q (q (q (q (w 0xc04110cdcf0b3e 0x6bc18482751066 0x383c10e883706ae 0x2941e883cd068a) (w 0x2d4222422d81aa 0x8b42b285870b0a 0x20dc297854b14be 0xd141e881ef043a)) (q (w 0x15c06a80a5079a 0x94c05240b5905e 0x22aa116cea514ee 0x35cc04d81a308d6) (w 0x129422e84590b36 0x2ea431286530916 0x20cc110827b075e 0x3a9405283091bae))) (q (q (w 0x161c2c286b7088a 0x2cda04dc22d0aca 0x30241078b43179a 0x12c5cc422d8a5e) (w 0xc4c75986f684a7 0x130405d86631b06 0x8c1298971098e 0x19ec11688330442)) (q (w 0x14bc2a583090032 0x46405280d50136 0x2ea4245884a845b 0x20a42cb8445075e) (w 0x15942c385850d6e 0xbac2a58a5f045a 0x7bc06a809b0a5e 0x20bc05a8057014a)))) (q (q (q (w 0x209a02bc019105a 0x13c41b882d043a 0xd141ad8353105e 0x6406a83d1079a) (w 0x6431e40b580ae 0x14bc1b0875883df 0x87605281db03de 0x7bc10e852f0749)) (q (w 0x87602b80b5105e 0x58a116c3af1051 0x26e00c882d0136 0x1a5a0b1c2e30b41) (w 0x13fa129c69b04e6 0x1974189820f045a 0x35404d852f04a6 0x29405a805704c6))) (q (q (w 0xf3202bc82f043a 0x2d602b80d50a3a 0x20b210ec04f07a1 0xf32116c019016a) (w 0xeec3d3425386ae 0x13c54f8d7b1476 0xf041e883cd0346 0x8b412985810d1a)) (q (w 0x37fa139c0d500ae 0x8b41298273043a 0x87602b858d01aa 0x2b5c347851f0b81) (w 0x35ec1dd8803088a 0xc241e0881b0a12 0x28ec1a282610b02 0x171405a883b06ba))))) (q (q (q (w 0x8741e683d10346 0x69406a80a500ae 0x1eb45458f34816b 0xdd405e8a770cde) (w 0x3c605280f10b02 0x61e02b8019030d 0x1a8c1d480b51051 0x20ec41940b5830e)) (q (w 0x15c41680b50b8a 0x17f406a80a50032 0x355c6004057814a 0x12c40040b58382) (w 0x8546028cca81ab 0x188a0c3c3570a4a 0x20bc0d2ce9d0032 0x8ec20384308383))) (q (w 0x2c4c722845312c2 0x3b3415b8f0b168e 0x19646cb421586ae 0x85439a80d9092a) (w 0xd5c35282b70562 0x16cc0c3889f042b 0x15c0e082b70562 0xc3cea5014a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,66498963579883003948662917),(6,9408875406115842981921),(8,453132301362529157024077037655),(12,66527433515093),(13,123708011634845),(15,37936842579973),(17,8412152194057900466201),(18,139103321989303),(19,1148544363044741160),(20,7932924201697455186054),(22,18135842856281024290144260),(24,990910679572848773),(25,21442624430087),(26,722987208338893936035987955716),(29,252569994295902161458660843524),(30,39034340671495),(31,1139534415212847257),(35,7674638256168252833927),(36,118761685328007),(37,12953264180),(38,7969862720892540354693),(39,100609676443681),(40,12913153249393488019533),(41,15436669071),(42,4612235524109293625421),(43,1148534461332889648),(44,123155503390753),(45,32946918370212034235695148),(48,20770952164723053391646307299595911193),(51,6165973851538228195355205413535749),(53,238713322386694149),(56,382828510261223441),(60,257522661221307960915172458512),(61,9335065929423309217937),(62,84122438541352),(63,139102583701558),(64,84121834528808),(65,84122371432488),(66,14646962521644095184916),(67,648593671881523241),(68,4219251277218374272736782174945321),(69,1139534413735321653),(70,8302016736649616670880),(71,727940178971597763232290635782),(72,309521583627800532147629269017),(73,2072790),(77,42373442543525871189116040800207618103),(78,2040039),(79,631425590664173867841575133224),(82,140201960611880),(83,140202631233590),(84,227806962269929492498805596184),(86,20771641855794257657849651403285594137),(87,563003285842657312),(88,9500909248099851882183932091612895396122754973702),(90,20771662135726772305156717921708654636),(91,3800475183379724541977),(94,1148557008301695191),(95,2535558722513586158551977687326744),(96,1270064574820999191),(97,123703179010133),(100,76472675126447619791298585),(101,7969700589106730508421),(102,707149264204210309),(104,8043753310768690602117),(106,1026926824623865880),(108,309521885748574968614087933996),(110,38387158345440414719606809),(112,382821912922955784),(117,314474552304838721562902642716),(120,631417430045952046083581935670),(122,468396903785209861),(124,923344037020311688),(125,8301994206005082398760),(126,309515235771033296773925142548),(128,126452159684713),(130,53882311630898),(131,1013427027905290373),(132,454892702577008665),(133,139102583029846),(134,572014334193311791),(135,563009331411722260),(136,2555883222683184024679523463405572),(137,563007134804648013),(138,116551789518869),(139,468429892288651341),(148,37480242601799905253564444),(149,140212952265871653763376019686322193367064),(157,4612104899927413997584),(158,118209782013992),(159,1139534415481471191),(160,572025876515356719),(170,4464566976134622248968),(177,562980193548214313),(181,572025879065714767),(182,215419098289421144135301373970),(183,67103315556981958162718728),(184,139103321989175),(185,314474553374961569013124489260),(186,2555893125296656269965773613891609),(187,563016480653418504),(188,382835107062423557),(189,25995041347460474903633926),(192,628950009164080207415518502941),(194,4464575992126815543303),(195,347126234209462509515464238578823437230134),(196,4686035980413466746909),(198,418870503634346005),(199,100616052645952),(200,563003285440184340),(201,3173110225794890932244),(203,2535541386516041477569866304397316),(204,5111711971772292256281481385705525),(205,38388006918200099294650412),(206,138849163916191448371292902729755555725333),(210,5172321494634762135420485643976757),(213,534854476883351222128501760041),(221,8412435941728367149110),(222,15503581224),(229,1013428677172764817),(235,83014805782536),(238,20771256480105547841791388050602131480),(241,4612154448320481894453),(243,119989651124386389173518340),(245,13503588686185123004494),(247,631417127703420359566414225462),(248,170157800778025701690986824958767591030808),(249,38387896246718663949074440),(250,125905692565544),(251,69823399006939383589814312),(252,4612140932572455116853),(253,125905155432488),(254,106114751766568),(255,88512363921416),(256,623979814954490648690279497780),(257,1026924629963341877),(265,8302007697010741805108),(266,2535558723118159748823734599163945),(267,17531416839961858464342022),(269,75323526398020),(271,100617059360808),(272,9408879935012694573097),(273,100616522227752),(274,127005875298344),(275,4685650138779482936293456611811368),(276,79169199546393),(277,1044962121572868231),(279,69521425955105633276846121),(280,436899197473005597),(281,38388006927186405009727496),(284,53332488495121),(290,1013430876934242449),(291,792724804889280552),(292,1044931881714614312),(293,343043178113380474553989186668034059870228),(294,1044926384022028328),(295,1044931881714384936),(296,1013416031782412328),(300,220455974060076),(301,9297861658260072210456),(302,106114751537192),(303,1135012671898640437),(304,1148557008301646012),(308,10773348932546904498180),(309,4686035998006323879961),(311,309515234996215998633901981700),(316,38387896246718663948828679),(318,7674552683927042113669),(321,544992182982221831),(322,631424381922875744841203294249),(323,1382783692670064114370316242290899302249512966),(328,30527775292244086690578438),(332,4685941425712012869679),(333,128108608659496),(334,15638257704),(335,468396903785332743),(336,11879456808),(337,4612149944720048955417),(338,9408839333337687826473),(339,1044941227563221032),(340,1044962120432017448),(341,106115489980576),(342,16040190086),(348,136904298405928),(353,4686022491058282971183),(354,20605062386095712718060445839332114436),(355,1148524018388901928),(356,33549831559837081724575750),(357,584377824689260301902013677588),(358,1040449723704746024),(359,468427692258238472),(360,1002842053219675251196144762956),(361,2535558722511962646893115463581700),(362,869298094457749649),(364,37782658352987170354241561),(365,38387896039554180803002384),(366,12953460776),(367,38388006918205595376345110),(374,237713202851774116047855476780),(375,69827377356839),(376,626464157513780670857512140853),(377,2535600813079384681211148806455328),(386,1148576860777745168995188323105316881930813444),(387,1071984270166646824),(389,255041944627725441412058374148),(390,572010484829167671),(395,9408974489709651165238),(397,37782510959200007860224032),(404,140200550858806),(405,307028474806638644704122732566),(406,1270064577035599899),(408,3136266277794537988117),(409,122602459422802),(410,16711688345),(411,27203967239140393892331529),(412,970576426671532297112518983686),(414,631416523388494332407526645801),(416,67103352950382310147399721),(417,8302007728899263537305),(424,563017027187785773),(428,170161290143531123540902925155333061099524),(437,1819489987813892140),(438,3837314625581896466439),(439,118209782341785),(440,106115557081245),(441,139101174481056),(443,139100905914525),(444,1148545463831945256),(445,7121294479098827431961),(446,1764745439023238241396491630592018),(448,7969952794534355320872),(450,31133566480224592909615108),(451,139100905775156),(452,140203236188200),(453,1148544913672970325),(454,1148544913002471464),(455,9298010295745312423989),(465,9408663689656168611892),(466,9408276377337556549684),(468,106115690905654),(469,572025878663061566),(470,2535541386516152171546207559467049),(472,14363033724),(474,1148524019664150688),(475,1148544910854660136),(476,8412679184492260171830),(478,17282032966409830625524029471575834628),(479,1144019321397625006),(485,4686036000755103023164),(490,3394583745771010686981),(491,562980193548083225),(492,572025875844210733),(502,563017027993190445),(507,20771297059783057635957929537093967888),(509,35737684910105),(510,14942277077601376845828),(511,66498484090637877402304657),(512,8117540287063394517124),(514,21104030004188359786763105756271460396),(518,51682885427207),(520,4685941425715100115014),(521,4685936918815997894663),(522,98531291680774055686422596),(524,8302007728900203028615),(528,106113677393948),(529,9150598488138068787264),(542,224306412503116),(544,19647332212725034982252566),(545,136904298946775),(549,36573806527532013881565225),(554,572024226576769071),(557,9335065929974206136480),(559,302088200883787143912926838834),(561,85770296270901),(562,76775202269732942950096981),(563,4686036001857030864941),(567,38386973864499873858363421),(570,1121520017039089871),(572,1013431976714281105),(573,684629066171596841),(574,30831334885699452972302361),(575,8301994206003068969000),(576,8523219990610918957096),(580,218254735982601),(583,468418346409599001),(586,982950083080106754056984248324),(589,140202833797183),(590,255044061059634071796221026329),(593,10773348923201055662101),(600,170155640518781988822831235071070005510148),(602,14351972260597132320786),(605,17281850419771033361853865310298628117),(614,11602063208964857975671800951727438177526618636332),(617,4686035999657739141205),(618,9408708772937080184977),(619,67625804152854),(621,106115556941876),(622,4612140932571649712169),(623,9334872207012454121492),(624,1040455223410811033),(635,118781573913544846685339688),(637,2535603288051588241590765597532164),(638,247615816287224993892413014041),(643,563003285440004155),(645,8486326488717590757400),(647,105785695184723516353790014),(649,314466089639593440526574231573),(651,37782141857665005685907481),(652,65289927318514504312086568),(658,563003285439995957),(666,53331481591837),(669,9408807857626910089256),(672,8214690355266556165292223898001429),(673,9297861658262689554485),(674,309512818251381413798393987076),(675,257522055540791441498568859668),(676,38385793128747474153087001),(678,562985691240636436),(680,116556353568855),(681,5132006768635977921441615959269429),(683,631418940391299570660844732440),(687,247613700076591728398025506822),(688,1148524020133920928),(689,2515258970565492374187919058149401),(696,3837170492802037260324),(699,123709420413013),(700,4649007398023202455628),(702,534854476883409767271974215721),(703,549493036313665555),(705,16711876648),(708,9408708772935536533544),(721,37782510923150869070675997),(722,68010194893611054184792209),(723,30226466282644251840389124),(724,65289927318514506325500039),(728,213861857525859),(730,8264825944947502260245),(731,2089298657723290842374773225496597),(732,454917993894682649),(735,4612154448320548741165),(737,31434100690541789248200710),(738,631417430045465645774994333737),(740,38388006931717495716503634),(745,4464607518428148318249),(748,468430990793383983),(749,544758907138607916221928480809),(750,7969952807179208827016),(751,9408884439704853209113),(753,1044962121573064870),(754,1040457421293019176),(755,7969714102104837242920),(757,3542180230654153236496),(758,1148541614467506329),(759,1040432131048800296),(765,309511305987302251089151295506),(768,68723436593172),(769,314463973687462303788863660064),(770,14647165200672710238212),(771,1139534415010627648),(772,136904834859108),(773,1148524020133732499),(774,140201960611945),(775,631417127814497142426288431158),(780,11602052034090598922057724543400923929888315244565),(782,238718270792998917),(787,1876092),(792,564538440425052069116923682841),(797,30238247649287),(800,572025879065534511),(801,18135842856281024625795076),(802,1787985682753593353),(803,819690320177823768),(804,2576175536109455283082613892792364),(805,1906761929699564254969570930106372),(807,70126146709437536547643445),(810,1148544363044741225),(811,76168082578369572420198453),(822,7821982504282990583861),(825,15053106167432971141196),(827,1876020),(828,1744948),(832,118210252169369),(836,1139516819134160936),(837,571992890495377430),(839,1148541614803247264),(841,140203236188224),(842,31435797840543864150368285),(846,702645110458195989),(850,46733271146501),(851,4685972948162437439538),(858,110016861721362977041907756),(861,1010196854678518975968399687712),(864,110016861721362977041776660),(865,213856219611140),(866,1751930493294796804),(867,216055242866692),(868,4612140935321771057205),(869,218254266122244),(870,309503145848709327832360493081),(871,213858904293420),(872,222652312633348),(873,3318039),(874,224851335888900),(875,1013416031648350361),(878,3320796782121629925382),(879,68725651152941),(880,4612109407376003186714),(881,68726724984883),(882,123705863938112),(883,27203708975713965157310508),(886,3252501),(887,3837386691973973835783),(889,3350805),(890,3186967),(892,37782363340203724858834988),(894,2535529008627654552108231844962350),(895,3350807),(896,3186971),(897,3219739),(899,58337164770965571198763100),(900,3318043),(901,3350811),(906,3318049),(907,3350817),(909,9408884431467107180720),(910,3252517),(911,38388006891177951707627582),(914,14905541237433698803765),(916,3252519),(919,104465886994472),(920,216057927548972),(921,562979093835128857),(922,217707194990636),(923,2535529008627396288674104045092910),(924,222105241501740),(925,224854020571180),(928,980468157966578024442530897949),(929,3285297),(931,3350833),(932,213861052039244),(934,38083524775852071021019158),(935,216060075294796),(936,4685864843627626668057),(939,628950011636358267000452472885),(940,563000534983155748),(941,3350845),(942,3187007),(947,563003834994483255),(948,252565763055637102942576877574),(950,3252549),(951,3318085),(953,2662705),(955,3252551),(956,3318087),(957,15089828494601804316697),(958,222657145061452),(959,14647120165776485146642),(960,217709342736460),(961,14757823148216879308818),(962,218259904036963),(963,224307217989731),(964,7933059306387204677782),(965,3318097),(966,1139536614571647133),(967,76469022671121025300078633),(968,69826370838587),(970,2039908),(971,454899300049502253),(972,572025878663061551),(973,3318109),(975,227806659780107569722520969236),(977,5756068766866458976280),(978,3318111),(979,140202632495308),(980,9408875429215721939150),(982,9408875429215990374553),(983,3837377668281373466665),(984,311998673296354778566795640857),(986,1134992872366907445),(990,572025878662783005),(993,18135842856281025699545094),(996,1013430876934693071),(997,292763116058705949),(998,959350843269857414),(999,9372063008604333727829),(1004,53332153114644),(1012,9408852904619844051097),(1017,7896161332229927927872),(1029,29138736037893),(1030,238715522013962260),(1042,2109618215805171263175116624281616),(1053,140203236532439),(1055,53332421566486),(1056,648554084496121881),(1059,69827377619015),(1060,400217923933899419159321293008491755249668),(1063,1819489987679658030),(1064,562985691106394148),(1065,454910295165706260),(1067,727940178971566247381821734952),(1068,572025874367619093),(1069,3837386691975114801231),(1070,88520954478620),(1071,255033179546553311831286497284),(1078,628943363725050130487401717800),(1086,69827377635407),(1093,3320765255823988736044),(1099,51133398310982),(1104,563009333559205917),(1108,954848893110493205),(1112,689131016531525672),(1115,56631157776466),(1116,722987208486467894123423760388),(1117,722987209740900535980469157892),(1118,69827377741886),(1119,51682885672982),(1122,69825297276990),(1123,382838957635182617),(1124,382838957366747161),(1126,56631157776406),(1127,9371648620262064889941),(1128,314455812589526081664652034054),(1129,141574580194053826960681857043696468557830),(1130,88520953921552),(1131,51682885394454),(1132,34088551882774),(1134,123616502397244664659222549),(1135,85770229178396),(1137,3542202753600629358668),(1138,106113677860960),(1139,7969682573058013659200),(1140,2535541386819121527738010626752536),(1143,2875675),(1144,106113677860892),(1145,88521223381056),(1146,32989040255012),(1147,86321931657268),(1149,57180846399558),(1151,15090008645184774283296),(1152,30240126828564),(1153,139103590645948),(1154,4686017986907825692697),(1156,307038147283241843596432998420),(1157,15089679859869974413318),(1159,139103322087612),(1161,32946770778245046251143196),(1163,88859811125191751070040070),(1164,725165861937872960),(1166,76471494534826903252738116),(1167,468430990793498671),(1168,69825498669118),(1173,118207768879236),(1174,84122774044758),(1175,100615582834820),(1177,563017030140600349),(1178,32989040254996),(1179,68914527372429977790414868),(1180,117108257235078),(1181,69827377725500),(1182,571992890495336480),(1183,571992890495352870),(1185,707149264137011332),(1186,86321931657350),(1187,4095636603756207259692),(1189,414377898989232148),(1190,47832447131655),(1191,4095636601008770613294),(1192,83572547723273),(1196,572010484829143110),(1197,34088551882790),(1199,463926291520200745),(1200,4021840617514677665836),(1201,563009333223759925),(1202,51682885673030),(1203,571992890495377446),(1204,436895898602479645),(1207,2039860),(1208,1026926273861558336),(1209,105007051874342),(1210,869299193499615293),(1211,69520577224711166858862737),(1216,2039892),(1217,562985691106377760),(1218,15089905070640688439314),(1219,83015275585544),(1220,314462765019847561098163421208),(1221,55531511914578),(1222,534854477731978009061391564837),(1223,69827377856604),(1225,4686035998007666155573),(1226,20106662774517447867734071207283277828),(1227,55531511914516),(1228,4612140935321770958873),(1229,314474552747722727613100892230),(1230,414377898519330836),(1231,250089580487348004608691716100),(1232,67103315980346163873636405),(1233,454902049835130905),(1234,544991085953859592),(1235,572010484829167686),(1236,8486470664936548933766),(1238,1026920776303419446),(1239,68727664648261),(1240,468400752277372953),(1241,382841706145816605),(1242,382836208453320729),(1243,37479061866046405432614940),(1244,4538191810746502094868),(1247,38387379737914290452594750),(1248,463918594938707993),(1249,68725651431484),(1252,436895896790343705),(1255,382835108740366361),(1256,454914145603788825),(1258,563017579560869933),(1259,2039932),(1260,563003283292266521),(1261,436900846605959197),(1262,391858252256043033),(1263,37479061875055253954797596),(1265,30238717452295),(1267,38387896237737305700835372),(1268,3173222820734921252885),(1269,30240126844950),(1270,47832446869511),(1271,22542136057878),(1272,29139205824517),(1273,62870636653085369849487502),(1274,549493036447866899),(1275,563000534983155732),(1278,22542136057876),(1279,454892702174330905),(1282,56631627538470),(1284,4381396661448205217491428005158921),(1285,382841706011574301),(1289,11953940565911451246596),(1290,436884902009708561),(1291,7084252354570109820981),(1292,563016480653484061),(1293,140202699579488),(1295,1787976885586771972),(1296,4058752127208035762198),(1297,2515258979331053215718157349814300),(1299,4685765758937326624785),(1301,139101174423712),(1303,106115691372716),(1305,1040455223477985487),(1306,314474552710811219017844899869),(1307,608036532934787092),(1308,25388807397082652425232390),(1309,140202833797310),(1311,1703875927896297243987201950408725),(1313,1013416030843027613),(1314,13356163207),(1315,38387490413869084560539692),(1316,468430992404308006),(1319,16979255381),(1320,106115154313268),(1321,1148541614534811808),(1322,1013428677844263072),(1326,972865490711134341),(1330,252558206272996199300352745478),(1331,896273507364388902),(1334,1013431976379195542),(1337,56630687973398),(1338,4649079455616703496238),(1339,17114652894),(1340,4685932413567103057924),(1341,207992666979528472166406488085),(1342,468427692124217361),(1343,7121163818632392917012),(1346,495453140528324646),(1348,436871705521192977),(1352,4611978786491718869033),(1355,139101174472878),(1356,97926828761958441661038596),(1357,1135011021691519029),(1358,69827377872958),(1360,1144039658134380649),(1361,15301812329),(1362,1026920778719633462),(1363,454892702644117512),(1365,3579051192005664514073),(1367,4612172464368527310884),(1368,3136320334185749331972),(1369,436895895850819609),(1372,382843355748802580),(1373,31131979875570177766735876),(1374,1787959290313760772),(1375,18135842856279375626797062),(1376,468430992672219143),(1378,454893802491289620),(1380,212944427136656475319624056836),(1381,3173083187703512612868),(1382,1769943792292634630),(1383,2555858464184223903071264458350610),(1386,47832917008403),(1387,34088551653395),(1388,53332421550148),(1389,572010485097168925),(1390,572010485097603104),(1391,454910295165779973),(1393,572025879132741702),(1394,562985691106353184),(1395,37479061866046405432672284),(1396,37478951172067865758367772),(1397,53332622827552),(1399,69822679752751),(1400,21103462039768473187642116909790756893),(1401,454910296977645593),(1402,391843407506776071),(1403,106113677893648),(1404,140203571937455),(1405,1787975784867209222),(1407,563000536124137532),(1408,2072696),(1409,17114579151),(1411,4648867771589467684908),(1412,4648867771589669011500),(1413,990910679572709517),(1415,486445391383175204),(1416,68725651234869),(1420,69827176046639),(1421,69825296998447),(1422,91883048187080092137390096),(1423,8707800048278948495422),(1424,3542180230654153293840),(1425,53332153065504),(1428,16979533929),(1430,1837521980522930254),(1432,105559626096665),(1434,2361444477154332344336),(1436,1842001386330562566),(1437,722987209224346665920328048644),(1438,563000535318700052),(1439,4685936901221664596009),(1440,140202632290487),(1442,222852783928976735628062687248),(1443,68725651284027),(1444,70126220505419381507285014),(1445,468427692124086289),(1446,495453140528062471),(1447,6752080345311889596503),(1448,37782953708079925550268453),(1449,38387232118904810627211272),(1450,468430992672809039),(1451,68010194893607202269691932),(1452,19647295310230786880356356),(1453,121332028120386471392262094857),(1454,77077211823232327721869353),(1455,38386715538020300755558444),(1458,38386973688830349587718164),(1461,787368252881775604444546121774),(1462,1751951388109856789),(1464,499956738612125704),(1465,222852783929048800919285923860),(1466,2515276312909971341079932716826660),(1467,37782510954677715259981856),(1468,69825297129531),(1469,50583239294995),(1470,139100435546166),(1472,140203236507838),(1473,544992186538844167),(1474,2398355985748178935849),(1475,563003286044237856),(1476,9187491979583754051737),(1477,572024229395554336),(1478,572025876515348512),(1479,1819489987478298665),(1480,50583239565331),(1483,4648863265240792809516),(1487,572025879132758024),(1488,3173159765939943784452),(1489,314465183056012789434441646124),(1490,50583642480708),(1491,140202632290476),(1497,4503229787092090940668270696914985),(1498,572025878461554743),(1499,544961945942671367),(1500,1824027674583752780),(1501,1783495277937418316),(1502,70126220825214540153864254),(1505,53332018831392),(1508,563003286043754525),(1509,122060220317767),(1512,999917329071923353),(1513,309503447969474753250602401796),(1515,69827377872990),(1516,9408974512256620175567),(1518,468427692862636064),(1519,468430991934496847),(1520,563007134804754509),(1523,490938544308133925),(1524,68726255427661),(1525,463906499438460975),(1527,2089231806845254059076751080964100),(1528,126457864577158),(1529,38084963802053049397657676),(1531,563017029201076269),(1532,5172564151737207253092909745405990),(1533,563017030878896181),(1535,968391028141875336),(1536,4021840609816753848364),(1537,53332622385169),(1539,414377900196921350),(1541,463926292661051433),(1542,3726535066004918345748),(1543,8486515702584237539465),(1544,123709689569486),(1545,69826370822199),(1547,454910295165706265),(1550,468430989786751023),(1551,1013427027301343385),(1552,1035946675980648582),(1554,60480052568151),(1555,972865490711117959),(1557,55313042283380487756718167),(1558,68725181423645),(1562,1842020078028251140),(1564,468429893161099300),(1565,1040450275608289415),(1566,563003285842878496),(1568,52232909922324),(1570,13429792686745225437225),(1571,436884899660742676),(1573,1148541614467752086),(1574,1013430327111753888),(1576,309501634506904309066553769988),(1578,1139540462862344349),(1579,544758906216522944908151144581),(1581,118761685901462),(1582,436884902143926289),(1584,4686036000755102965813),(1585,122060287959175),(1587,8302025744948584366240),(1589,4686035998007800373303),(1590,292763116192899092),(1591,562980193548083220),(1593,14646962506250126950404),(1594,8302025743848334164063),(1595,35735805788177),(1599,7969714099905612644361),(1600,571992890830938160),(1603,571992890495352854),(1606,7969961801733610037300),(1607,1824004580007124998),(1611,1117020816129425449),(1614,441397847553171506),(1615,1135023664799686749),(1617,4685909879624235933725),(1619,1148524020133838998),(1621,139653010940109),(1623,468412297619251205),(1625,562985691710398496),(1626,314474552969038610054706028588),(1628,2089249138005804045390101610545156),(1631,38386715538020300621275180),(1633,70126220505421030774784055),(1634,79171347292193),(1636,1842018980395655174),(1637,563003285440069692),(1639,53332622712849),(1640,2535603286540910613948541442342918),(1641,563017029805056045),(1645,544979540074897433),(1648,563000534513369133),(1649,126459139006569),(1650,121504558719036),(1651,562985691710201881),(1652,1035927977974374454),(1653,7969961814378463568007),(1654,17114652862),(1655,69827377741871),(1656,27204004159657838140555282),(1657,631406847849362325410199158806),(1658,1013416031782568089),(1659,1139528367697559616),(1660,572025879535558743),(1661,1837518131426869265),(1662,1026904286045216792),(1663,4612231009514147192884),(1665,1639370194458026028),(1667,122105234316143551899140102),(1668,7121298999746992775313),(1669,29139474259987),(1671,382835108136296470),(1672,8781713125361339580448),(1673,4612122914324513988633),(1674,140203236565190),(1675,1139538264174731440),(1676,1148541614467260561),(1678,66498890031614532596768916),(1680,544996034964398118),(1681,544994935452770340),(1682,15101280465),(1686,1026877343580725289),(1687,16980295892),(1688,454892702778163205),(1689,3837386660635610390535),(1691,2072660),(1692,2072663),(1693,22541666271252),(1694,391843406902665236),(1695,56630687506451),(1696,824241199543451680),(1697,33539064520742),(1698,563009333156831302),(1699,495453140528414807),(1700,5963285945831363350983996258435077),(1701,30830818381368988665061396),(1702,139103322218702),(1703,1819487788119474205),(1704,7674624745370176069774),(1705,4649011904371877331020),(1706,47832447107091),(1707,563017029335531597),(1708,1144053407936053374),(1709,3025504733163744821267),(1710,125358352932996),(1713,29017724939481407440912404),(1714,35738087759892),(1715,8301994206003069091976),(1716,68725986533393),(1719,139652338819167),(1720,69825297096763),(1721,85771571437601),(1723,292763115857379348),(1726,53332421533776),(1727,257511175171498902040569094152),(1728,423386197420032007),(1729,84023517582450822507331602),(1731,999917878961578119),(1733,270245117720600596),(1734,38386900045993434027507756),(1735,544991085618315332),(1736,16118796218247631296296920847959080966),(1738,1144037465621504206),(1740,123314270987379752888311884),(1741,563017030140936269),(1742,85768417058849),(1743,563003286044024861),(1746,954848886466486293),(1747,468427693265363014),(1748,67103352950413652806238343),(1749,29017651170518961356374044),(1750,29017651143494064922656795),(1751,247606143699950350403966746630),(1752,468410098126192657),(1753,69824827506767),(1754,436884902144081945),(1755,3837283092687386517525),(1758,1783478785128718412),(1760,29139004497937),(1761,1148548761762848940),(1762,14905541204447678767136),(1764,391847256133115929),(1765,1013430876934512785),(1766,117661570228361),(1768,8781695140107338227888),(1769,118209782268057),(1771,463904850171043881),(1774,2576175541247390011945037823909934),(1779,1148541614467506348),(1780,119685870012375052243550249),(1781,51682885427219),(1782,314463973945725730219746582572),(1783,7969961814378463568008),(1786,8302034749398522790045),(1787,69825095983126),(1788,1148541614735728785),(1789,954818649896853529),(1790,25388475337673277540712452),(1791,7896161326732369723446),(1792,1703870976136140161012897509687302),(1793,382843356084346909),(1794,8117540287063730528404),(1795,1842007985816510510),(1796,572013783833829438),(1797,31131795439656287464644612),(1799,436884902143983641),(1800,2576175541247389840785158816604182),(1801,25692551701197325070286852),(1802,247727118711201797),(1803,571987392802971689),(1804,25993934493259411985842180),(1805,4612140932571314167849),(1806,382838957366747165),(1807,968378385771577497),(1808,468400752277356569),(1811,454896551404675113),(1812,69827377856572),(1813,31435871780660138572193801),(1814,314474553005990655443782287404),(1815,495453140528382039),(1816,572010485164728400),(1817,382843355748802585),(1818,56631157776435),(1819,454896551270432809),(1820,55531042127892),(1821,9297978754047796494389),(1822,2089231806845364757556692634509333),(1824,140203706245335),(1825,27203708975707365537128454),(1826,68723436593188),(1827,572024229798355023),(1828,454910295635566617),(1830,68726255476821),(1831,69825901322327),(1832,9372080965826292457557),(1834,572025328839942191),(1835,3837377684775725506565),(1836,869299193499558033),(1837,468427692728123400),(1838,69826370871355),(1839,562996686625349657),(1840,468418346275381273),(1842,17531453724441157293981700),(1843,68726725271643),(1844,68726724976693),(1847,4612122903329531928601),(1848,436878303664775193),(1850,30829748429675369062522886),(1851,1819524072808636460),(1852,463918594066292761),(1853,65289853135170858488602665),(1855,8117540287059971874949),(1856,1139516820878991505),(1857,972895727079465095),(1858,1071986468787331217),(1859,571992889958408224),(1860,3837377677627222302761),(1861,554003234286264358),(1863,468429892758446116),(1864,123314012683421475182051360),(1865,1787976884513071108),(1866,1040450275608043655),(1867,468430991934283783),(1868,468430992672546863),(1870,436895897461628957),(1871,68725986926624),(1872,391835709247488007),(1873,292758717542432797),(1874,1015860),(1875,13503588675189469765710),(1876,418865005472260125),(1877,1015895),(1878,76472232805451454317994120),(1879,97926828761958442332684358),(1882,1044931881580167208),(1883,123616465476733266517180420),(1884,83020040822866),(1885,2109618216107587199033608698953798),(1886,1026906485068472348),(1887,1144040757646008425),(1888,572025877991931983),(1890,12839492374438441771036),(1891,1463717709329129476),(1892,19647295278696244109811718),(1894,68725584339004),(1895,563017030409134125),(1896,554003234286264407),(1897,106115154411670),(1898,797206957395509303),(1899,1071984270166900942),(1900,571992890830880815),(1901,123709890871453),(1902,17282053276055325211179728296827092996),(1905,572024230267854903),(1906,69825297080375),(1907,127008962699471),(1909,3173213809135472132100),(1910,468422194566078471),(1911,1013431976379195590),(1912,436884900734509078),(1913,67103315556981958766755865),(1914,17114579007),(1915,571990141984759834),(1917,2535531480880623379406947543465988),(1918,382841706011369489),(1919,999917329072046233),(1920,123709488275616),(1921,59927746158624),(1922,105007051874326),(1924,562979092895604761),(1928,468400752277233669),(1929,562985691240636452),(1930,544961945942655001),(1931,292763115857453076),(1933,9335079443514820132892),(1934,15053115172981817532478),(1935,1013430327178879126),(1936,4021858611570007154696),(1937,29140346839060),(1939,1135033558257049705),(1944,2072676),(1945,1992356458997481521156),(1946,2072628),(1949,1148524019664003225),(1950,1148544913942167758),(1951,382836208453361669),(1952,869299194304897169),(1953,17114521807),(1955,4686022491057880162372),(1957,69825498677327),(1958,3837242560841032974372),(1960,7674714813513627435144),(1961,468429891147636781),(1963,35738289020960),(1965,544974042382540825),(1969,4686036000755103023157),(1970,238706724847099912),(1973,8322211925),(1977,1035913684323213340),(1978,2535571094356827459098052686889001),(1979,38387232159432809629687833),(1980,314474552489441285133971152949),(1981,8302034751048126046365),(1982,123709286195287),(1984,414377898519330841),(1986,61026586763311),(1988,314474553005986137548154847276),(1989,314474552304933305401481699348),(1991,2361467000100808409132),(1992,490925348289355796),(1993,572025875709927444),(1994,954848891298914397),(1995,139103657705574),(1996,314474552378625695109095997484),(1998,534854476883333206077973372969),(2000,563003283292266516),(2002,270246217769164845),(2007,999917328065290387),(2008,34088551882759),(2009,14647129172425581174790),(2010,980486899010267923875134799940),(2011,4685941423515808424004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aea0e0c66f10dd 0x1cec3d986b50792 0x8762978b470d9e 0x16cc15882b7105e) (w 0x61e0c38057014a 0x142c55d805f047d 0x39c07782f915f6 0x2cd43d986c10d6a)) (q (w 0x2e4461687350d9e 0x29458880570dbe 0x3a2c285405f8a5e 0x3be2978d130d36) (w 0x64426082f91e99 0x14bc2ea85d90cbe 0x21ea0c8c28d0512 0x6443f3881b1a12))) (q (q (w 0xa3415980ef068a 0xabc413805f0512 0xca40528c2d00ae 0x14bc2d983a500bf) (w 0x3be41781870c1e 0x198417283f516e9 0x61e0f08e370f5e 0x64641781a51d49)) (q (w 0x18c410e86c9017d 0x69615b82b10032 0x20ba116c4bf0605 0x15c0528191034a) (w 0x112c332419181de 0x9ce43582538b5e 0xbd413982530a15 0x1d644ce8f810d22)))) (q (q (q (w 0x30b402f81e1155e 0xe8a02fc52f014a 0x94e01186470a5e 0x20bc00c80a500be) (w 0x20b407781910c1e 0x17e05285fd0032 0x1b44647811b188d 0x294696883281df)) (q (w 0x17c3138ea50323 0xa2c1d68b0684e7 0x1b7c79f8525032e 0x18c405f41978a5e) (w 0x64158821d0b66 0x65c05fc52f0dbe 0x9d635180a500ae 0x197433182e90169))) (q (q (w 0x2c1c5848506816b 0x83c60e80b50626 0x262a05ac52f0dbe 0x16bc0118e571dba) (w 0x20cc10780b50b66 0x1a8c297819704ea 0x20bc00c80a500ae 0x17e32a805f04e6)) (q (w 0x2e1431083c91a21 0x39041c88565088a 0x3d0c6768f350d72 0x15c41b8637055e) (w 0x20b405281ef00be 0xe4467640b58032 0x7bc02f80b50136 0x16cc0d2409b905e))))) (q (q (q (q (w 0x2d615882b7043a 0x165c222848b1ba1 0x3b9c5c085650b0a 0x17c31b852f0bfe) (w 0x8820d2c057055e 0x2d441681a50d26 0x6405280570136 0x78c418405f80be)) (q (w 0x17c129805f0136 0x6402b80a5016a 0x35443c40b58136 0xc4c1458b3481ab) (w 0x29f411a86631a86 0xfbc747898b1996 0x17c01180d50a5e 0x2d40cb86df017e))) (q (q (w 0x15c05286a30a5e 0x1eba02fc09b0032 0xd5c0f08e1b045a 0x17e02f882e8137) (w 0x393437e823b02a9 0x2fa415883ef1d1e 0x2fe6398734816b 0x17e05285fd00bd)) (q (w 0x150a06acb7d10dd 0x19bc3f587ad08f2 0x3b6c32b41978b02 0xa140cb851f017a) (w 0x29415e82af0cf6 0x20c402f8de700ae 0x17c41d8ea501aa 0x2f602f80c3105a)))) (q (q (q (w 0xd141308c0b115d 0x29475282b1030e 0x20ec02f80bd00ae 0x17c061882d00be) (w 0x30c078882c817b 0x183405e40d580be 0x64479a40bd81aa 0x20ec41b80bd0cde)) (q (w 0x17c061882d00be 0x15c10a886a817b 0x11e206ac0a5017a 0x8543f3881b1db6) (w 0xaf4157867b050a 0x29402f858100ae 0x3546f380bd185a 0x15643d340d580be))) (q (q (w 0x346410084791bf2 0x3c62c0868d0fb6 0x35641880d50ced 0x14f43e984790fdd) (w 0x163405a80ad0a3e 0x2f45f48057057a 0x17b400680a500be 0xf0405e809b01e2)) (q (w 0x160402b80a5057a 0x17a006c0d500be 0x2942fe800d1076 0x13c419e87e6801b) (w 0x2b62c080a51a32 0xf0c20386f917f1 0x17145ae83910726 0xadc1588803041e)))))) (q (q (q (q (q (w 0x24441940b58b02 0x3405680bd016a 0x17c02b80a5057a 0x2942fe805f1076) (w 0x29a006c05f0aee 0x34061882d0b02 0x126c2e2400d80be 0x20b4052800d1066)) (q (w 0x17a006c05f0186 0x17f400640578716 0x3641580a500ae 0xe5c1c983570d99) (w 0x2b94158806080af 0x139408c8f0480bf 0x29ec78940618d7a 0x2fac1828c468123))) (q (q (w 0x13a2052c1b505c6 0x29e2018427130e 0x1532056c07316b5 0x1dbc75740918122) (w 0x222c1c98826816b 0xf3c057828b1d3e 0x2f61ab898315ca 0x2f46ce827d1989)) (q (w 0x107c0078469106e 0x318c0298bf10266 0x342768eff09ca 0x201402c82f280a7) (w 0x19c402987f71006 0x14dc18d40d5801a 0x19e2078c35d1b3e 0x20a4417800d01aa)))) (q (q (q (w 0x5c32180ac81ab 0x5e2468bdd02de 0x385449a83470149 0x9941b540a5836a) (w 0x213c6da83d311ea 0x2fac05280d30da2 0x21bc4f182e31c2a 0xfda0b7c1b5115e)) (q (w 0x391473485bb1696 0x33a45cb81751d3e 0x39bc1458ae510d6 0x1b420bac1b51306) (w 0x38541b580d313c6 0x39bc57281750a9a 0x20bc35181b502de 0x35606a800d0ce2))) (q (q (w 0x5be41b86710019 0x3540bac6790019 0x61e03982ce81ab 0x6460068bd10fe1) (w 0x3c20cbc1fb1d69 0x36ac39b40f1835e 0x7be2448430834b 0x20a20fdca230b39)) (q (w 0x2bdc4bb40d581aa 0x3cec3f881870fae 0x23620c3c40305ba 0x61c27481191dea) (w 0x20220c3cba7104e 0x13b43f8820193b2 0x61c41b882700c2 0x354417800d0ce2))))) (q (q (q (q (w 0x27ac10285e080c3 0x3427684e50232 0x2b941cb801681ab 0xd5c73783d3017a) (w 0x3543f88829036a 0x18dc3388837104e 0x20bc006838d053a 0x6742a6406180c2)) (q (w 0x3563fc8f1301e2 0x19e20c3cabd13d5 0x338a030c00d00c2 0x83e006819d8cea) (w 0x85600686751545 0x3c4c4c1826501a9 0x85403040d58fee 0x15e466783f680c3))) (q (q (w 0x1a8c26580171066 0x2b941e983cf0516 0x1fc474f8357015e 0x2f4402c800d17a2) (w 0x5e030816f001a 0x39a210acb410ff1 0xf7210ec25512c2 0xb745d383b306fe)) (q (w 0x8544ec88291012 0x1845e8816f002e 0x1841c4882f001a 0x17a41bc820f002f) (w 0x3433c8061002e 0x20ec58187a8802f 0x5e006801709d6 0x21ea02bc0571521)))) (q (q (q (w 0x23641c88b8100a6 0x5c33888270682 0x3427684e50232 0x107c64b871a80a7) (w 0x14c5d382d714ee 0x13b477f8c630cea 0x14e00b800d0cf6 0x1fdc1528a771005)) (q (w 0x1812029c01700a6 0x12347ad878105a6 0x29c74f80af01a6 0x27bc4fe806b1de6) (w 0x3425b8357036a 0x18641480170bfa 0x5c41382a51065 0xb644f882d2814f))) (q (q (w 0x209c41888d915ae 0x2e041c882210bfa 0x5bc0298017014e 0x5bc03087f080a7) (w 0x2d04006805317a2 0x14e0ba882f00a6 0x21ba030c6f30ee1 0x126c46c40a78ce2)) (q (w 0x14c6258119014e 0x3dec43040a7801a 0x21a473d8e3b06ae 0x2be34684eb0cea) (w 0x14a0baca3b00a5 0x5c053800d015e 0x23641c88174814f 0x14c6258119014e))))))) (q (q (q (q (q (q (w 0x122c2d540a7801a 0x1dc0a88cdb0346 0x340538678815f 0x13ac00b80af0322) (w 0x3bbc2018c4b0232 0x58200bc053001a 0x24aa029cbff0f9a 0x2354404815b01a2)) (q (w 0x3c42a68ccf019e 0x5c2c285870aca 0x209c417800d09da 0x5bc41480170b02) (w 0x16417980d4814f 0x12dc05387f90ffe 0x5c2c0816f104e 0x2bac05e40a7801a))) (q (q (w 0x20a40a18059105e 0x5c2c08565014e 0x20c02940a782de 0x14e27681a31ae6) (w 0x11c05983b50141 0xb7479d87f0815f 0x14dc0298598817b 0x1fc440484ed0a32)) (q (w 0x5c2b2800d017a 0x5a029c0a702de 0x26405740bd9436 0x129416e8af7015f) (w 0x276460188090fae 0x159405380bd00a6 0x5c2c38585088a 0xedc4d4405382de)))) (q (q (q (w 0x343f8813d014f 0x12345a240d180a6 0x2b942cd8b870516 0xd5c02c8db507a6) (w 0x111422385811052 0x50c0b785870b0a 0x34400b85651806 0x34600b8581105e)) (q (w 0xdc41008bc90aad 0xf7405e872f0346 0xb741c680a70ac2 0xc24068853b0766) (w 0x5c2b2800d00a6 0x14e006867902de 0x20a41ab8b8f07a5 0x1d243be87b3188a))) (q (q (w 0x161c2c28445088e 0x1664291859b091a 0x5bc00b856500a6 0x118457c8370814f) (w 0x40c0e284c91a3a 0x342768809017b 0x2f242c38585088a 0x166428f859b0916)) (q (w 0x2ba068c0170aca 0x1fbc3e982e10392 0x122c24b80a701a2 0x11142b2859b1792) (w 0x5bc00b85870b0a 0x2be33a8830814f 0x20a41ab80d19f3a 0x1643fc40d589da))))) (q (q (q (q (w 0x381405e40d581aa 0x16a05ec55d0206 0x1a542cb89c30dc2 0x3e84450817f02c6) (w 0x202441383630a6e 0x2f46b982e109aa 0x111c2b2800d09da 0x5c2c38585088a)) (q (w 0x1fc41e080530bfa 0x16040b780a701aa 0x3400b80530bfa 0x20c202dc00d0cf2) (w 0x34c33a816f05a6 0x344fe89ef00d6 0x29e02985fd00b6 0x11c044847b0015))) (q (q (w 0xb8407c80990aba 0x2cc43eb8809094a 0x50c22281a30352 0x29c33a80228017) (w 0x132c02d8c030016 0x16142c38565001a 0x228a005c053002e 0x20ba011c3570ce2)) (q (w 0x2e00b85810016 0x258200bc357142d 0x2082029c98f19a6 0x16e440888f1d3a) (w 0x3eba044c8cf111d 0x17403e84330806 0xf440868e068133 0x29e6bb8e77079e)))) (q (q (q (w 0x1c7424482691a15 0x5e42b78bbb133e 0x10a470940bd80c6 0x220206ac59b091a) (w 0x2c41c40f98d12 0x3e607c88b4827b 0xad445c865d05b5 0x213c1f883ef07a2)) (q (w 0x2dcc20a8e77068e 0x10f446e80a71aee 0x29e2ce8bc315ba 0x20a40b7c689106d) (w 0x1c743bb80a702eb 0x2f0c2658bbb1772 0x29e2ce852f0ade 0x265c6bb81ed1339))) (q (q (w 0x64609c815682ff 0x209a0e4c3990151 0x1f5a100c8d50322 0x724100820f8106) (w 0x5f4265817f019e 0x3ecc000871d092e 0x163c2b78bc31776 0x14c0b7417f814e)) (q (w 0x15bc4cb84c30cb6 0x24ac04a8f5082df 0x5f446a81570fae 0x20a40b780cf041e) (w 0x122c5e18add02fe 0x1fc405384970b1e 0x2c6c1e840a7827a 0x5be3be8ba31cee)))))) (q (q (q (q (q (w 0x19840f5840f0ddd 0x12fc13282fb0cba 0xd4c6bb83d31992 0x1f1421e859902de) (w 0x2b742cd848d0efa 0x26dc49a416f9786 0x6541f2417f9202 0x3d4404a892b02ae)) (q (w 0x71434487eb0106 0x122c414809585ba 0xfbc4df41958b36 0x3d0430888010722) (w 0x20141c18c551206 0x5bc0ca87f90fa6 0x125c246851f0276 0x4f4053859b0b32))) (q (q (w 0x2f40c940a79056 0x39c0a98bc30996 0x18c09e80bd81aa 0x39c5e1815300da) (w 0x3d02053c0a71056 0x14c440440d58706 0xd44a541938b3a 0x20240768997133a)) (q (w 0x20dc3de8808806b 0x19fc0f18052832b 0xd2029c5690ade 0x64c2c78fb30002) (w 0x2f0c3be8bbb0e42 0x29c09e85690ade 0xa840e78eac806b 0x1f54408881f0106)))) (q (q (q (w 0x125c246813b0fde 0x276c2cc816f0916 0x29c09e80350b36 0x301c246859c806b) (w 0x18c5e180bd0112 0xd46d2815300da 0xd641580a70016 0x29e0678a371289)) (q (w 0x20c06689430321 0x3e145328934817b 0x10435989e911a6 0x321c4c489670732) (w 0x374a09dcb7905c6 0x209c09c80bd0446 0x132c2c8813b0fae 0x28da0c9c1b70346))) (q (q (w 0x4e40c880bd019e 0x7243eb88270106 0x3d2c0db81a30996 0x4f42c680590326) (w 0x3e1435940bd806a 0x14bc0ba4193873e 0x2640c841cf817a 0x68c2b28593104e)) (q (w 0xb7438380948133 0x165c24584971052 0x3d2c0d180a70132 0x12f422f4099827a) (w 0x26145a683e907de 0x1052053c2e31992 0x1c946ee83e90ef2 0xe7c7a5805303c6))))) (q (q (q (q (w 0x164c05481750323 0x2520f1cf4b0996 0x6e441487150e4a 0x165c24584970152) (w 0x3d2c0be84cb03c6 0xd40e78099027a 0x1b1a04ac7f1017a 0x27a437b84c7003e)) (q (w 0x2e441718fb11b06 0x2f66b888c68133 0x73e4cb826d09f9 0x20da0f1c2f110dd) (w 0x147c29781e31456 0xd40d180950286 0x3e040e7894a83c7 0x20e459881e31e96))) (q (q (w 0x25407380350016 0xfc41f782c4839f 0x14bc1958149086a 0xb8c07381b50b2a) (w 0x157a0f1c9b51192 0x8065c884c7132e 0x78e31d826d03c6 0xd40e788c9136a)) (q (w 0x25604a80e702fa 0x14bc772819302fd 0x7d475a41938b22 0x25604a882a839f) (w 0x387c1ed821f152d 0x22043f683a904ba 0x6bc0d688b5100e 0x20844388c2d0352)))) (q (q (q (w 0x1aca0fac1a30016 0x20a2107c6ad1372 0x209c0d181951456 0x25401a81f51b3a) (w 0x4ec2c8809883eb 0xf040da805b0732 0x25401a800b0996 0x9741ed413b83ea)) (q (w 0x2643f683450722 0x22402d81ad1c3a 0x68c00584cb1042 0x7d4754880880b7) (w 0x37b20d6c035012a 0x2a426384ab06be 0x3d2c07689691c3a 0xdcc41b40a99022))) (q (q (w 0x8861f48af0842b 0x68c26581910429 0x2a404c83910b26 0x7d409d805b035a) (w 0x2a62658035012a 0x16c054846f1011 0x16e01a809503ea 0x369446481e3139d)) (q (w 0x7d4171805b0352 0xd64158095006a 0x17c441382cd1065 0x92202dc7f1006a) (w 0x70455240298052 0x12b421584c4812b 0x54c01c81791596 0x132c01a81b5029a)))))))) (q (q (q (q (q (q (q (w 0x92a054c05b01ce 0x17a455280950d1a 0x25602d80e7006a 0xb74153822b0051) (w 0x3afc44082250053 0x73a09dc5e90016 0x8946718ed305ba 0x46402e88290646)) (q (w 0x39c2f4814d02a6 0x17dc7a584fc82f3 0x20dc33f852f19a6 0x5e40d188291456) (w 0x16c05480950276 0x19bc45a405b806a 0x2c2658aa111d2 0x83a04ac05b006a))) (q (q (w 0x2bbc14983d10b22 0xd1c08085c71cea 0x27a44c4893504da 0x264c4b38fb10132) (w 0xd426580950732 0x17dc59d409580b6 0x385408f80ef0e42 0x25407381b5188e)) (q (w 0x26204ac05b006a 0x6f41b883db0722 0x71407c82dd0a5e 0x132c75f8881100e) (w 0x25441440a98016 0x33f4337880481df 0x7141ed40f982ea 0xd141c887f10203)))) (q (q (q (w 0x3e4297893b0132 0x132c05480ef05ba 0x2a604a805b006a 0x18ec3378e510401) (w 0x273c13680e71542 0x2b9a077c8c905c6 0x14bc32d8ee508aa 0x385426384c50b22)) (q (w 0x273c13680e7003e 0xea07cc8c905c6 0x3bc07c85f70be2 0x2c0be80950152) (w 0x207a04ac05b006a 0x26cc4c98ebd0cde 0xb2c30d8f268153 0x3dcc29880ed185a))) (q (q (w 0x2a8a077c5e919c6 0xb741ed40f98c4e 0x4ee47883450722 0x24ec04c87ef1022) (w 0x2a407c8f950f7a 0x16c04a84cb027a 0x272475e40a9806a 0xec64f83d481f3)) (q (w 0x369407c85b30cde 0x25407785c70152 0x20ac01a805b05c6 0xee3c88ae6806b) (w 0x16e08c8d0f0fe1 0x222a04ac8dd1e2d 0x10cc6208471052a 0x2ac17c834706a6))))) (q (q (q (q (w 0x1d424b8ccf1786 0xaf450a8c5d1b62 0x23fc59640a9836e 0x2cb2055c56f0b22) (w 0x14843158a47012a 0x12ec74540958a5a 0x1ab410783c50cba 0x2de42ca80950d66)) (q (w 0xa0a04ac0ab02de 0x3be4a58c070792 0x10d4219840f0db9 0x3bc067815700ba) (w 0x180a077cb910b3a 0x3e62b484910b26 0x55e21683370865 0x3d2c2b480f901dd))) (q (q (w 0x2e3c1418fb281df 0x1c120bac77d0f02 0xf1c0b282831f66 0x12ac34289210a2a) (w 0x2de42cb849102ea 0x2e447a580ef02de 0x2a605488d5012a 0x7841f78fb71871)) (q (w 0x5960f08e8e81df 0x2cb446e88531e61 0x5d4077883082eb 0x4b406340ef8cde) (w 0xa4c32e8bb70dba 0x7ac75384151116 0x1dd40b48f17041e 0x1bfc46e87c5171e)))) (q (q (q (w 0x2cb43be874f0e16 0x16545bc852d0a42 0x356a0bac0ab02de 0x1c24365812d02d2) (w 0xfc425c80650da6 0x10b421987390e6a 0x3c5c10784730c5e 0xf1457d8de882f3)) (q (w 0x3c74204865d0736 0x12fc46e842d1e8e 0x2de42ca817502f2 0x148429680ab02de) (w 0x5e65e5815682eb 0x4e42b2856901f2 0x90c0ed8ba281f3 0x3ecc5db80650412))) (q (q (w 0x2de43be8781171e 0x10a40ed82428323 0x248456c89e7078e 0x165c24881910d0a) (w 0x2e447a580f902de 0x132c01a80a902ea 0x4e40a1813d02fa 0x28ac3f540a9904e)) (q (w 0x76c1b440f98fba 0x101c32c85d28323 0x3e20d6ce470c56 0x8fa0dbc7dd038a) (w 0xbf20e7c0650422 0x4b417380c7065a 0xfc425c840f0daa 0x148403a8a7d0866)))))) (q (q (q (q (q (w 0x125c46e86ff0e16 0x1a94141849483c7 0x95412b8d710582 0x20dc740882883eb) (w 0x14bc59681e3036e 0x209c0a1817d0996 0xd409e81ad0152 0x99408682c083c7)) (q (w 0x1d147d98283039e 0x55c5dc8bbb092e 0x15942b48bcb1b4e 0xe820abcb91035a) (w 0x24840fa840f123e 0x1d3c3ae87431f66 0x1c3c38687130e22 0x166424b84910372))) (q (q (w 0x6b40f181570b2e 0x50c09e817d006a 0x55e05488270272 0x14bc2c780ef106d) (w 0xbf40c882fe81df 0x9040ed8b1c8323 0x10c40228a7d047e 0x64425f8cc900ca)) (q (w 0x3bc0f5865d0d0e 0x1df43ad87470f8a 0x1484297817d165a 0x3dc0d040ef8a5a) (w 0xdfc0668097001e 0x22bc2ff8ed30456 0x33609c866f10fe 0x214c30c8f530f5d)))) (q (q (q (w 0x73e290852f07de 0x1b0c0968169018d 0x6443a986f50e02 0x1024356865d0d0e) (w 0xfc425f84b908e6 0x3e403a8a7d0866 0x68c0e781bb019a 0x3bc2b7848d0b36)) (q (w 0xd428f852f0a42 0x209c09e817d0996 0x31e0ab80a90286 0x15a42b28f4b02f1) (w 0x14c31381ba819b 0x4f447980cd0922 0x2e4405488270272 0x14e01a80c702ca))) (q (q (w 0x187c6a882ad0ca1 0xb842ff8ed30456 0x6ec337887f115e 0x122c24b81a3036e) (w 0x14c26985970b32 0x2a40ab80c702ca 0x209c09e80350272 0x20043c687f880a7)) (q (w 0xb9c36e40a9900a 0x123c7308191081e 0x2a242ca859103ea 0x1d1c05480e713fa) (w 0x6b459687810eb6 0x14bc28f817d012a 0x5d2063c52d0a42 0x2d4c78e40cd9556))))) (q (q (q (q (w 0x64417e875b136e 0xfc456582e71a16 0x123c73080bd007a 0x343c4fe85950b22) (w 0x33405480e700ee 0x14bc29681cf018e 0x1fc2054c17d0a3e 0x16c27240c79556)) (q (w 0x7cc4db405b8aca 0x252c60380410cb6 0x343c7c080bd0986 0x134c3f880e700ee) (w 0x3d2c0b280c700b6 0x4f402985010152 0x132c01a858d0cf6 0x19bc40c405382fa))) (q (q (w 0x327c29881cf00b7 0x132c01a800b0112 0x22d2054c0530113 0x2f64108c2d0302) (w 0x31e0298e9d1011 0x203c4348c2d0381 0x20444788a2a819b 0x19413c888a81df)) (q (w 0x301c32d83e9069a 0x20344b484c71296 0x3be2b480ef01da 0xd3435682971f1d) (w 0x25a44a5865b118a 0x28ac40880ed101a 0x3d2c07785990346 0x3360b280cd032a)))) (q (q (q (w 0x16c559866f1001 0x207c559825a80b7 0x33434e8f8b00b6 0x2a40b28f4b018e) (w 0x2c01a8053017a 0x253c2ca8b7080a7 0x254359823702de 0xe644b380ab1312)) (q (w 0x132c555813d1c2e 0x14b42908053006a 0x3ec4558845e80b7 0x1a1c1ce8b8b1bae) (w 0x3cfc171817f0326 0x385c29685210a5e 0x1d5c48188ac812b 0x2a645a88810f1e))) (q (q (w 0x2ae41480d50fad 0x76c36a820d053d 0x14b42908cbf165a 0x19457d8710818f) (w 0x12345ee84350372 0x27a425f8a7d018e 0x73c04a80e701b6 0x14bc02d80a91e7e)) (q (w 0xd400584cb0a3e 0x72202dc17d00a6 0x132c555813d1e96 0x301c1068d4280cb) (w 0x10f204ac93502fe 0x15a435586a9014e 0x27aa053cf4b0b2e 0x266c2a28bd30086))))))) (q (q (q (q (q (q (w 0x2a649d83d909a6 0x29f424b83e9014d 0x29c0558836814f 0x132c04a89e90722) (w 0x4f470b8f4b1722 0x2e4479f80a902fa 0x19409e8e1702ca 0x16e029803500b6)) (q (w 0xe645c28fb116b1 0x16c04440659c2e 0x25a411084c68113 0x20247a580ed101a) (w 0x2c2658089017a 0x14e02d803500a6 0x277c17f405b9056 0xfe47a3408985fa))) (q (q (w 0x1ee40ef89610ede 0xd3c6228e451c6e 0x19fc12a82e51cd2 0x1fc204ac5230a66) (w 0x2b0409740a78272 0x2ae4c088348153 0x2f658088370a5e 0x11d45c484431821)) (q (w 0x3361f884fa818f 0x1fc206ac0bd105d 0x11140e583571082 0x13bc28f84750886) (w 0x31c06a8667106e 0x160a06dc0d50a3e 0x35406d80ef89de 0x205c29e89d681b7)))) (q (q (q (w 0xd5c334893681f3 0x3bc34e89d70a7a 0x36c05e898101f2 0x128429e8b5681df) (w 0x110c3338445106e 0x3e4279851f08ea 0x2f406d80ef1302 0x302c40140bd906a)) (q (w 0x21fa06dc09d182e 0x3be43988770a5e 0x223a07cc3611b15 0x103c721412d9ca2) (w 0x841fc4157880e 0x59407182fe82cb 0x1e8c3fd416987f2 0x160c4a881fe82df))) (q (q (w 0x20dc0b78da51b96 0x16b40e6866b0cce 0x11d422184450942 0x147c41a80d509de) (w 0x24aa06ac0bd1052 0x5be0b0815b0102 0x21ca0bac4f10685 0x199c07741798cd6)) (q (w 0x35441a83350cd6 0x14f40bc40ef817a 0xcd44088667106e 0x35441a80ef018e) (w 0x1cd205ec51f017a 0x902063c34f06c2 0xab474240d5966a 0x9fc14080470166))))) (q (q (q (q (w 0x75416a83e3145e 0x3a456440b3894e 0x1062077c2e301ae 0x434120417989e2) (w 0x16d44cb417f8416 0xd546514181910a 0x1fc44cc882a8323 0x19a44eb88310cd6)) (q (w 0x60444e4193906a 0x19a42c1866b09de 0x60641a80bd0326 0x1fea0c9cdfb1061) (w 0x19a4418819301b6 0x36e41a81810cd6 0x60644e8c171109 0x64e4158c1710d1))) (q (q (w 0x6de4478c171159 0x21ec4398c0b10f1 0x20da0ddc335013a 0x6ec333883109ba) (w 0x13cc2c186690cd6 0x2f605e883501b6 0x30d206dc0df1a75 0x6fc78480db03be)) (q (w 0xa6c2f040db8ef6 0x244c34c41bb844a 0x3320e0c67f1276 0x2ae4724830304e2) (w 0x2f5a066c357021e 0xb8426a41c9929e 0x73e11283228397 0x282098c13100f9)))) (q (q (q (w 0x9dc04b89f3008e 0x11e0d0819904be 0x177204bc2e10165 0x20b2041c1d10106) (w 0xcd43f840a1817a 0x3a7c21e41a19052 0x756338883683a3 0x20cc7b582a31061)) (q (w 0x19a405080ab013a 0x39c066409d906a 0x3360a087c28143 0x7420f1c1a902a5) (w 0x3bc40358b23186a 0x175a035c1b5187a 0xb8c70041d18526 0x20d404e81a083e7))) (q (q (w 0x7d604e87f08343 0x1b9a0ffc58f1d75 0x20d2105c315107e 0x15ac5f942118f2a) (w 0xae43f842158ace 0x24c41b4221905e 0x14bc4c582108127 0x20b405584a91ed6)) (q (w 0x20d41108223817a 0x3a24304409d813a 0xd5c04e867d0bd2 0x20b40558f6b0342) (w 0x20bc41a81f509f2 0x8420fac0bd0446 0xd5c0fa85f51d12 0x2ac7b5809d0342)))))) (q (q (q (q (q (w 0x3ed204ec0bd105a 0x148c5a885bb0efe 0x24ec714867f0a66 0x2d92055c8f505c6) (w 0x144c6a540bd8352 0x6a60228a988343 0x1c9c12b82191a85 0x46c3a986c706d2)) (q (w 0x7d6136832b0d8a 0x31c0c3ce75030d 0x7d433f834f08aa 0xbfc698826d017a) (w 0x1cd205ec2e30c76 0x3ec473a4187830e 0x59c55e87048423 0xe7419d856911b2))) (q (q (w 0x23d400e86871dca 0xb8c17e80d301be 0x8865718bb88433 0x16c43328d7d0969) (w 0x10ca111c1ed0e32 0x8fa115c40f00c6 0xbe43b786d10352 0x17f4588869b0e72)) (q (w 0x3e5c45741a9813a 0xc097880a845b 0x102c67988cc846b 0x1a2c08d80648477) (w 0x18ec1b081868487 0x180405f4187926a 0x314410688d0817f 0x34c0a289eb062a)))) (q (q (q (w 0x92e171861d017e 0x54c031806d0059 0x94e303888c805b 0x94a11ac23503d9) (w 0x352436542578ce2 0x287c218425b8e52 0x2a6212ec5a70f02 0x37043f3425f9d8e)) (q (w 0x1b8c17e42619036 0x51e0a3825e84d3 0x92a12fc65b1c71 0x251c54e424b9c2e) (w 0x10ba138cf8f117a 0x9ce4d781bf0926 0x2ce458887bb1889 0x9d669e894d0a2e))) (q (q (w 0xbe417b820919a1 0x2c642b98f150482 0x1dc04e85fd19de 0x1ee2104c67f01a6) (w 0x39a462284530a82 0x9d403b81a904e2 0x82433f80d301c6 0x39146c68a788353)) (q (w 0x6a40f082d302ee 0x2742fe82090466 0x6a606980e300ee 0x185c08e825b0f6d) (w 0x43c0a7854708a6 0x17f47508b3d1e2e 0x43e13a8077013a 0x291c445891f1539))))) (q (q (q (q (w 0x5ac7278ae31f26 0x274300840b0be2 0x2c446708648823b 0x3adc6d5825d0cc6) (w 0x10f407180df0c8a 0x393c571811d0f02 0x34fc20585f102d6 0x133c2184209813a)) (q (w 0x7c00a8665122e 0xb8c13787850002 0x24d406387291202 0x9de337889c84b7) (w 0x7d40d98d311146 0xb8c0398dc102a6 0x31dc480863b126a 0x1f7406e87e283eb))) (q (q (w 0x21dc1cf856281bb 0x24fc4ad8d4302a6 0x92475a820500ba 0x7640fa80dd0542) (w 0xb8c49a890104da 0xd444a40dd853a 0x220a0fac09d113e 0x9e604e8885006a)) (q (w 0xd405e810b1131 0x39c1e0882f013a 0x39c46480dd04f2 0x3760ea81f504f2) (w 0x42e03981b302a5 0x20da06ec0dd104d 0x16e448e41f58116 0x94c4b88879098e)))) (q (q (q (w 0x92415087d684f7 0x9ec49f8c77040a 0x7d414e82e30cde 0x24040ec8935068a) (w 0x814150824884fb 0x21fc77e893f0fd6 0x24040ec827d111a 0x4540fa829d05c6)) (q (w 0x37606e81d51066 0x39c178851f09bd 0x374437867110c6 0x45609e809c81bb) (w 0x4f4416427d905a 0x2194005887084ff 0x37606e827c8503 0xa6112829d0051))) (q (q (w 0x2e8421842859052 0xd4417415182a2 0xa26416809d03aa 0x39c719834504f5) (w 0x20c213dc25312e2 0x19bc064c82b0192 0x8942f18d4d051b 0x20cc0ea8837053a)) (q (w 0x37641680dd0512 0x37441b8b290139 0x22d4005889881bb 0x2cc6e087ea852b) (w 0xa5e16e801b103e 0x222206eceab01b9 0x16a14fc09d00a6 0xa8604e85fd0ce2))))))))) (q (q (q (q (q (q (q (q (w 0x19bc15086710301 0x9ea0c0c82d01ba 0xb8c045861d0486 0x17f478d80c88117) (w 0xfec6fd858d013a 0x22c0c9802504f6 0x2742fe86710cde 0x22e41b80dd0302)) (q (w 0x2c3378671036d 0x22c14a882d013a 0x29e2045c0dd013a 0x3aac04540c99016) (w 0x37633183bc8117 0x7ac31985691969 0x60633f8e9f1716 0x38c06985950445))) (q (q (w 0x19fc49a88f51276 0x3a9a0c9c3d905c6 0x6de3bf87830876 0x6dc00180d3030d) (w 0x31c12c87850cca 0x1efc0c08193069e 0x11541ec82e309ee 0x2b3404241878cfe)) (q (w 0x6044f187bf0f82 0x64e33f845507b2 0x46c0a280bd0155 0x7aa055c09d0bee) (w 0x2b8c2198bb910fa 0x46e25b8186817b 0x18c02287c70179 0xe743928e750e76)))) (q (q (q (w 0x64c05588d913d6 0xf6425b811b0bee 0x19fc04e845518c2 0x14bc31d8200808b) (w 0x11413c80e7136a 0x116045882f07b2 0x38a2055ccf116a1 0x209a05ec3610c2a)) (q (w 0xa144164045808a 0x114417826b1066 0x92c0c940458116 0x2742fe80770466) (w 0x42472282708237 0x17f403b823303c2 0x46c4134109813a 0x46e41780450116))) (q (q (w 0x19fc58c82ef0481 0x2c442928094830f 0x61c119826b04e2 0x64e04e85fd00ee) (w 0xd3c46386751109 0x8cc0848271113a 0x2742fe8077030e 0x64c41741b78326)) (q (w 0x11408d808b0612 0xf8473a8972808b 0xdec300863b0237 0x1084780420181ce) (w 0x90e2c688290447 0x180431d83450235 0x22a446482dd0842 0xf5c2c688131022))))) (q (q (q (q (w 0x22c33f845507b2 0xb74100882a8237 0x20a433f845507b2 0xf5c121811b0dca) (w 0x20b4045804518c2 0x2cc130411b904e 0x20a416e801b0052 0xa608d8045105a)) (q (w 0xb9c192848903ad 0x75e7c982fd0e6a 0x1cd42448aa30861 0xaa441884031d9e) (w 0x34c264867507ce 0xe441ca81d7019e 0x13ac14e82251ec6 0x147c0a0867f1066))) (q (q (w 0x75e04e83571276 0x20aa050c67f0141 0x10c20ebc0a103ae 0x12242fb8291007a) (w 0x1cd460082e70b76 0x5047c982fd0606 0x24ec33f8bfb08a6 0x20b201ec09d06ae)) (q (w 0x22c08d802903ae 0xf5c4134029808a 0x39c05f411b8486 0x2fe171861d1056) (w 0x2fc4318e5f04e1 0x20b40c382330236 0x2742fe80450116 0x209a022c02900ee)))) (q (q (q (w 0x22c014804500ae 0x16c45b68664808b 0x18045888c450f66 0x19fc084827105ca) (w 0x17f403b81870466 0xc24014808b013a 0xf1c23e4057808a 0x114c1ca8c01154e)) (q (w 0xd5c5fd8f631276 0x61c022830900ae 0xa42fe80770466 0xa604e808b0cfe) (w 0xbb438a806304e5 0x1b44019837d0ae6 0x37dc4f580c90e4a 0x372422a80e301a6))) (q (q (w 0xf5c6a583d90246 0x22c413867f0342 0x180413840338052 0x15b424040459f26) (w 0xcc014882f1066 0x764784880880af 0x98414e82250492 0x20a416e801b0166)) (q (w 0xce045803300ae 0x11202bc275036d 0x1dc0c380190352 0x163404e82750bfa) (w 0xa4045803300ae 0x116300803c8067 0x70202bc26b105d 0x5143318df71b66)))))) (q (q (q (q (q (w 0x150473b8ae506a2 0x3d8c1fd8395007a 0x2fec1ab893b08a6 0x15c2c6803d8cfe) (w 0x6401e40578142 0x1d4402b85fd0326 0x22c04e80290066 0x220400588748053)) (q (w 0xf6014827c8067 0x15e448800b1149 0x209a05fc0291071 0x2fc31b85df060e) (w 0x2fe01e8833053a 0x20e441483a919d9 0xa404582751066 0x35fa064c03d017e))) (q (q (w 0x37471b405f80be 0x1a3c79e40dd83c2 0x3440488310aaa 0x17c06e81a31072) (w 0x34c419806b105e 0x9d408783fb01c6 0x17f403b80c906ae 0xa401e84cb017e)) (q (w 0x1e7a014c09d0116 0x156c6a6880f08d2 0x94c07382f10a3e 0xa42f880250ce2) (w 0xa5c437403d813a 0xa240fa803d00bf 0xd3c10c403d9052 0x22e1718e3c80d7)))) (q (q (q (w 0x2f8433284b30c91 0x202c42f826f0b5e 0xa641ec867f0116 0x2fe04e82e30be2) (w 0x12442ca8c01131d 0x52400f8d31086a 0x22c04280bf157a 0xb8c2f882990e6a)) (q (w 0x1ae04e806b07b2 0x263c5eb85cb0209 0x124c3be8c011cce 0x34c42188435080e) (w 0x2af40a481bf003e 0x1cd405f8715010a 0x17c414c86010e72 0x2741eb83d905c6))) (q (q (w 0x114c3158dac817f 0x39a45888c131dee 0x2fc073808b069e 0xa641ec83d700d6) (w 0x1ae04e85f105c6 0x8d2045caf70329 0x263c24886130456 0x2a7445e8e2d1772)) (q (w 0x1cd47c786d30e3a 0x3e4c30085f10e72 0x2a40a740c9813a 0x1ce439a86d30912) (w 0x342c17f86610586 0xbf2054c09d0be2 0x2a74330839112ea 0x2a4064862d0586))))) (q (q (q (q (w 0x19fc34685f10116 0x1804085806b05ba 0x27401e80291f26 0x22f420782208117) (w 0x17c439c8f8f0da2 0x3a7c4d78db68153 0x15a40ab40c98922 0x18b454e8bd7123e)) (q (w 0x2742f8867f0192 0x148c055821c81bb 0xb947228e691622 0x1e042d381ee8157) (w 0x2f4669852302ae 0x34c07180e71c8e 0x2742f8867f0192 0x391c06e80ab0152))) (q (q (w 0x32406980e301ce 0x2a604e85f10cfe 0xa401e806b0116 0x144438f406b905e) (w 0xe7477b8ee508a6 0x2fbc1a78e691622 0xf6405f80e301a6 0x2742f882e30532)) (q (w 0x349458f408b8b1a 0x15d42818e670c22 0x2a7445e87a50c56 0x163433f8f8f0e72) (w 0xbf421089748157 0xe4474c86610e66 0x1634055862d153a 0x2742f88f930c02)))) (q (q (q (w 0x204a055c08b05ba 0x37c11188630036 0x20b404580ab01ce 0xf4014806b0b1a) (w 0x83a01ec27d1052 0x101c2e8849900a2 0x122400f84350862 0x2fbc3c587a5010a)) (q (w 0xd1c42780a50e6a 0x24d44b38ad704da 0xb8c14c83991202 0x14604e8c770be2) (w 0x16bc69086a71c1d 0x1c7439f88b9057e 0x27439a8731042e 0x4341cd8e0e80d7))) (q (q (w 0xb9c062806a810b 0x31dc0168acb068e 0x18c6bb814d00a2 0x2140da815300da) (w 0x2b02016c09d0be2 0x4bc0008b831176 0x2742f88489029e 0x34dc41b406b8e3a)) (q (w 0x22e40478385010b 0x1ac001800505ce 0x1cd4369871d0e52 0xf401485f10e72) (w 0x24240424003813a 0x196432d868516aa 0x18b472a86b30d5e 0xa41fd802d0be2))))))) (q (q (q (q (q (q (w 0x144001809d007a 0xe014803d1aca 0x130c28f828d106d 0xbf433181d51056) (w 0xd4c04e80290be2 0x2a62001c03d0006 0x1b44244840f030a 0x2a62002c7350ede)) (q (w 0x1dbc368802d881e 0x39dc056899500a3 0xf3c1e98e55072a 0x14440b3406b8be2) (w 0xb945bc86870676 0xafc39f87030e62 0x104424c408b879a 0x8ac2188a9907d6))) (q (q (w 0x1dbc3c586d1081e 0x17c40028738811f 0x43472a83d0800b 0xd1c04e85f1000a) (w 0xc0738084814b 0x19045c680048007 0x22c0478e76810b 0x17c404281b10296)) (q (w 0x38c1ab80a10c82 0x9ac02280d301be 0x13ac5854085813a 0x20240cc882b0117) (w 0x68c06783c100b2 0x2141318ae5105a 0x24ec28f80a10d1a 0xc02280df06ae)))) (q (q (q (w 0xe13e8029007a 0xa3c71581e30111 0x292470486630cbe 0x24142f8856d12b2) (w 0xf604e840b023a 0x21fa022cd391145 0x1660228d3900be 0x274482811d007a)) (q (w 0x23343158d90807b 0x17c42b684131c5e 0x17e04e8e4f1a7e 0xf402f820900b1) (w 0x27448285f10032 0x16603f886e807b 0x1aa03fc11d1d55 0x29ca035c09d014a))) (q (q (w 0xbec6918663028e 0xd4c78183d304ca 0x8240718d3f00d6 0x102c2f8801900be) (w 0x15cc2f5406b813a 0x52c46684310866 0x17c03581b1028a 0x17c4727803d00fe)) (q (w 0x2a6201ec09d0816 0x1c84361876f00c6 0x104164405f8e32 0x198c6a385d714e6) (w 0x17c40f682ff0cc2 0x217a020c09d0816 0x240449a880b04da 0x18e3008d3f0246))))) (q (q (q (q (w 0x19846a382c90bad 0x8418182ff06c2 0x17c4000806d0862 0x8604e86010816) (w 0x1ae1b08f9104d1 0x1ec4010805f0082 0x64205860100c6 0x3aac04e8d3f0be2)) (q (w 0x2d545674021807a 0x2334510891f095e 0x48c6e480b713ba 0x27469f840b0be2) (w 0x11dc0e88ace8083 0x29cc510865f095e 0x34fc20585f1119a 0x2b3419c405f813a))) (q (q (w 0x10402f8121028e 0x102c01e802101c6 0xc04e85f10032 0x3c8c57340038052) (w 0x388418182e5021a 0x39c42f881df0c3a 0x8604e89fd036a 0xec57385cb1939)) (q (w 0x31417e81db007b 0x8456582e71a16 0x1dc0bf8f77029e 0x27f40da8e710be2) (w 0x2a72010c40f013a 0x2cd47c782410ba2 0x3ddc010860101f2 0x42c2f8807702fe)))) (q (q (q (w 0x8604e89fd036a 0x2cd43308d7105f9 0x2742f882831582 0x1f0c6b88ae68083) (w 0x3c8c71040418082 0x18047cc406383b6 0x8466d85930082 0x27f4738810b036a)) (q (w 0x5fc7bb8063029e 0x8604e85f100ee 0x143a020c6850ae9 0x3e3c3d282410ba2) (w 0x37041a68d4f166a 0x103c3e184070042 0x3ddc03b817f00c6 0xf2036c09d0be2))) (q (q (w 0x2b9c172861d1dd6 0x103c3e1814f00da 0x3ddc03b817f00c6 0x1aba01ec09d0be2) (w 0x26c42e8820f0082 0x213c1e283c90f4a 0x103c20387c3007a 0x1dc0bf806313fa)) (q (w 0xf6010809d0be2 0x1f0c17e86611581 0x32bc1fe81648083 0x2cd43b78f150506) (w 0x37041a68d4f0316 0x53c031804113fa 0x336c22485f100ee 0x902036c09d1eb6)))))) (q (q (q (q (q (w 0x1c5c2e681bf0146 0x284c28687710cca 0x35c430e8d6311c6 0x2b9c31582e5065e) (w 0x151c4fe806d0076 0x3ddc0bf80410042 0x17c403b814f00c6 0xf47ad8cdb0892)) (q (w 0x3b145c8403b813a 0x32bc3658a990932 0x1dbc3c5879b0506 0x359442783c90e6a) (w 0x112401d83fb18ee 0x27f401e8cdb1eb6 0x5fc02080210a8e 0x1dc0a780631eee))) (q (q (w 0x399a01dc09d0be2 0x18ac2ba84391802 0x3e3c35886af0f4a 0xd5c1a7867f0e72) (w 0x151c01080410076 0x1dc0a78f7702fe 0x9fc04e85f100c6 0x860018029013a)) (q (w 0x6140b487730581 0x2b2c0a884970506 0x1472d82e503f6 0x3ddc03b817f13de) (w 0x1604e81ad0be2 0x199201dcabb01a9 0x17442e786ad0f06 0x1c39f82c10482)))) (q (q (q (w 0xb94073840f159a 0x34c0bf803b0d0e 0x2742f8807701c6 0x1d1c1608282800f) (w 0x2a643b587710d86 0x336c2c98d711c6e 0x6cc01d82e5000e 0x38c07380a9000a)) (q (w 0x1dc0bf80d301be 0x1604e85f11eee 0x2aec39c89ff00a1 0x39c03b809d0be2) (w 0x20ba003c0d301c6 0x14073883704ae 0x1b0c3b7802c800b 0x38dc62287b30f72))) (q (q (w 0xb94002834f1622 0x34c07180e7000e 0x2742f8807702fe 0x2a642e88b6a800b) (w 0xbec3b8875f0cba 0x2c3c1338b39159a 0x3c847108d33047e 0x39c002825503b6)) (q (w 0x1dc0bf8f7701c6 0x59a002c09d0be2 0x18ac288857511de 0x1a1c72e8db50676) (w 0xd1c1728b79072a 0x76c15b8e20805b 0x5fc002802d000e 0x37c03b809d0be2))))) (q (q (q (q (w 0x8404e827f01a6 0x237a002c0030052 0x68c0d882531bea 0x2c843bd80451eca) (w 0x393c2b6843d0412 0x1594245801900ee 0x2f7c4e08449093a 0x27420585f119b6)) (q (w 0x1c5c15980da800f 0x1eec71086011802 0x3aac6a28d0317ce 0x18c224809d0032) (w 0x34e46fa888c8043 0xfec59e882f11be 0x151c6a988970042 0x27f403181a30b26))) (q (q (w 0x159424580191cf2 0x2f7c4e08449093a 0x1c20585f119b6 0x4440a34021813a) (w 0x1c02f802101c6 0x6466d8bdf0892 0xc002840b1382 0xe04e80290be2)) (q (w 0x2b6c5dc8aeb0ef9 0xc3f840058a6a 0x211c1f582d08007 0x125c33f82cf086a) (w 0x24d41368900800f 0xa61cc89e88043 0xb61a98fa51901 0x5dc2b9856d05d9)))) (q (q (q (w 0x79c4f6840d1f62 0x96c0f487350336 0x11544808601126a 0x10ba01dc09d0cfe) (w 0x211c43e801f0026 0x2d240f587351d26 0x4e33f84551dca 0x30046c685f70999)) (q (w 0x28fc18a403d8cfe 0x106171839d1c8a 0x23d47d880291471 0xe6434581890a9a) (w 0x16445c6402986ae 0x391c2918ba31116 0x16bc2df40458cfe 0x5ac0b98cb480a3))) (q (q (w 0x17c4727840b15c6 0x216c77d405f813a 0x79447d86590cb6 0x23d40928ce106a2) (w 0x102c1718e970042 0x861b0809d0be2 0xf340f986cb0e81 0x32e41858ad51966)) (q (w 0x2fac2a68f13003a 0x17c400c82e31d2e 0x702031c357013a 0x1df40228e77031a) (w 0x393c49d8641023a 0x64205816b15c6 0x1161ab809d0be2 0x29cc4e188fb03fd)))))))) (q (q (q (q (q (w 0x17c400c840b119a 0x7fc71a406d813a 0x102c4fb82fd00ff 0x21604e85f10032) (w 0x28e46d7807f0eb1 0x2742f880190816 0x22603680850176 0x12442998aff0859)) (q (w 0x19fc5fb8958811f 0x47442c81c08143 0x17c400c816b1c9e 0xd42051c357013a) (w 0x102c171802109ae 0x6e403a80068043 0x1ce438787bf0302 0x39143de8e170e62))) (q (q (w 0x1e04e85fd03c2 0x2742fe80951621 0xe54229803c812b 0xf2c714893b0282) (w 0x1e6404a8738807b 0x25604e85fd0032 0x87403a817f1115 0x2742fe8ae3104a)) (q (w 0x7847228648814b 0x2b8c3be8095014a 0x17f400c8e4f02d6 0x366204ac40b013a) (w 0x646008eaf1a8a 0x1cec3b8840b013a 0x1ee45ef80b4814b 0x23ec44b8c4512c2)))) (q (q (q (w 0x17f400c8b111cd2 0x1afa054c40b013a 0x175c314865f0666 0x2092055c40b150a) (w 0x14411980a100ea 0x393c0b58ae3012a 0x102c04e85fd0032 0xac448f83cc80a3)) (q (w 0x1a6c31a8ed0812b 0x1cec21b88fb0f8e 0x2742fe80a9014a 0x382a028c0510816) (w 0x257c5028e3707e6 0x128c49a405180a2 0x94c44240a191ea 0xe641088966814b))) (q (q (w 0x8142b28bbc8153 0x2d61cc89671342 0x2de410800b1029 0x3a4405fc5330ce5) (w 0x3264ea8cd2818b 0x332069c00d1071 0x1ac07e40cd86ae 0x3567be809c80d7)) (q (w 0xddc3e4890f0889 0x172206dc13f0ab6 0x37e00c80dd8952 0x26e04e85f90135) (w 0x12140e781350839 0xc0dd85e5059a 0x39e551809c81c7 0xb7467a83bf0dad))))) (q (q (q (w 0x3e4630882881f3 0xc04e800b037a 0x111463a86b281fb 0x3c7c0e38edb0c52) (w 0x81408c881f0bc2 0xb8c4b3868b1416 0xa54437888d0732 0x19d407c866f10fe)) (q (w 0x2740058ee7037a 0x3a084c00309e2 0x4cc09b807d009a 0x80c436404d8bce) (w 0x42e16e847f0dae 0xc1668c61104d 0x6f406d880e821b 0x21bc43183ef1c06))) (q (q (w 0xc16684f110d2 0x50c0778c6c821f 0xe647d882e30006 0x345c1a28ed481df) (w 0x251463f4111921e 0x223440f89a5038e 0x111407781111156 0x100c20b841b1e3e)) (w 0x43c34580b50232 0xa74278810d03aa 0x2d608a809d0006 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1245237),(2,1824027674583236637),(3,172884213652326751529127009242116211941400),(5,17114521721),(6,17114497145),(8,453132301362529157024077037655),(9,4081352191751641219620080945896588036842815509),(11,864776898751209525),(12,66527433515093),(13,123708011634845),(15,37936842579973),(16,37782732284079753585336344),(17,8265100664523429748789),(18,139103321989303),(19,1148544363044741160),(20,38388006846128209458012184),(22,571992890495377453),(24,990910679572848773),(25,864760405808562240),(26,7933054781343073214504),(29,21104029991808354930891396656312680468),(30,314474553374921027818908778540),(31,1139534415212847257),(32,2576175530063202664345054533058581),(34,38388006922701498422304812),(35,343041183845441343247662490591969305264181),(36,118761685328007),(37,12953264180),(38,65289927228424370091401256),(39,100609676443681),(40,309516142871203859369279455273),(41,64987584768766307017072693),(42,4612235524109293625421),(43,1008875593884500054),(44,117659959001142),(45,7933054781343543337013),(47,38388006922701497751216172),(48,2662677),(49,2535556242401086492404921938542616),(50,38385793097221177853755396),(51,6165973851538228195355205413535749),(53,37782621554081212985098260),(54,309516143350985857164577775638),(56,382828510261223441),(60,257522661221307960915172458512),(61,9335065929423309217937),(62,84122438541352),(63,17282053281010410209491125149985456179),(64,84121834528808),(65,68010047306130069816221736),(66,2535556246331276141901017701064724),(67,648593671881523241),(68,11419130166154468798140174874905356071814792675334),(69,8302025743299115122829),(70,8302016736649616670880),(71,4612154446120116338748),(72,309510399661912958936715329560),(73,1753212),(74,31435871654547254780747817),(75,123708011634833),(76,27808467073957205939494936),(77,4612140928723359014953),(78,983093),(79,631425590664173867841575133224),(80,88255274450928889432997928),(81,314474552710811219567600640033),(82,954831297166606400),(83,118209782145048),(84,2576118579078961000194774382510120),(85,9408695218702589288486),(86,14811038588914364183625737),(87,1744996),(88,9500909248099851882183932091612895396122754973702),(89,1013416031312806033),(90,4685801187111459914026200586428456),(91,702630819223224348),(94,572025878931218477),(95,1837537373954220110),(96,1270064574820999191),(97,123703179010133),(98,123315045723607601053794336),(99,1783494176009527342),(100,68725651185709),(101,7969700589106730508421),(102,314474551308664991540586905606),(104,65289853135172507756044329),(105,14228111481),(106,123709285916725),(108,309521885748574968614087933996),(109,9335065929974877110429),(110,38388006931717495716503637),(111,38388007003775089754431573),(112,382821912922955784),(113,1040457420285321256),(115,15301681205),(117,314474552304838721562902642716),(119,4685860340027999297565),(120,68725986828317),(122,468396903785209861),(124,76775091449656917210898472),(125,8301994206005082398760),(126,38386022452819495159484801585638711336),(128,7121298999746992775321),(130,53882311630898),(131,1013427027905290373),(132,38552297681425551853055500360834523176),(133,5152304036542747845609471248605224),(134,571993282598685974076638797864),(137,563007134804648013),(138,14429438005),(139,468429892288651341),(148,37480242601799905253564444),(149,140212952265871653763376019686322193367064),(150,9372081013107238641757),(152,824242854582886440),(157,7121132297833584853020),(158,14429438073),(159,1139534415481471191),(170,4464566976134622248968),(177,562980193548214313),(181,572025879065714767),(182,215419098289421144135301373970),(183,7969961801733610045480),(184,139103321989175),(185,314474553374961569013124489260),(186,1013428126611644569),(187,563016480653418504),(188,1013428127551135879),(189,25995041347460474903633926),(196,4686035980413466746909),(199,100616052645952),(200,4685909879623900373021),(202,1134992876527951925),(203,8560320671282050932776),(205,38388006918200099294650412),(206,126458132373609),(210,170157136022043512554270080264434698534940),(213,534854476883351222128501760041),(221,1071983720276615208),(222,15503581224),(228,314474552673908725871066841134),(229,1148524020133732497),(231,127005875159080),(234,1745020),(238,20771256480105547841791388050602131480),(243,119989651124386389173518340),(245,13503588686185123004494),(248,170157800778025701690986824958767591030808),(251,69823399006939383589814312),(252,4612140932572455116853),(254,106114751766568),(255,2109618216107587226056855999053894),(261,1967609156697905367639404285624342),(265,8302007697010741805108),(266,38084963802056898225299532),(267,17531416839961858464342022),(269,75323526398020),(270,37782621617138756137476149),(271,100617059360808),(274,127005875298344),(275,4685650138779482936293456611811368),(276,79169199546393),(278,126458199507046),(279,69521425955105633276846121),(280,436899197473005597),(281,38388006927186405009727496),(284,53332488495121),(285,9408695218702589288470),(290,1013430876934242449),(291,792724804889280552),(294,1044926384022028328),(295,1044931881714384936),(296,1013416031782412328),(297,1013426472713093184),(302,17281992409019775822141281111954751492),(303,67626743799828),(315,139103254118496),(316,8265096155427519242280),(318,8456421429),(319,8456708182),(320,819724409534857270),(323,1382783692670064114370316242290899302249512966),(330,1134976383652405334),(332,4685941425712012869679),(333,128108608659496),(334,15638257704),(335,69521167682613175105888309),(339,1044941227563221032),(341,106115489980576),(355,1148524018388901928),(358,1040449723704746024),(366,12953460776),(367,38388006918205595376345110),(390,572010484829167671),(395,9408974489709651165238),(408,3136266277794537988117),(428,170161290143531123540902925155333061099524),(437,1819489987813892140),(438,3837314625581896466439),(439,118209782341785),(440,106115557081245),(448,7969952794534355320872),(451,139100905775156),(455,9298010295745312423989),(469,572025878663061566),(472,14363033724),(475,1148544910854660136),(476,8412679184492260171830),(485,4686036000755103023164),(492,572025875844210733),(502,563017027993190445),(511,66498484090637877402304657),(512,8117540287063394517124),(514,21104030004188359786763105756271460396),(528,106113677393948),(529,9150598488138068787264),(542,224306412503116),(544,19647332212725034982252566),(554,572024226576769071),(557,9335065929974206136480),(561,85770296270901),(562,76775202269732942950096981),(563,4686036001857030864941),(576,8523219990610918957096),(600,170155640518781988822831235071070005510148),(617,4686035999657739141205),(621,106115556941876),(624,1040455223410811033),(652,65289927318514504312086568),(666,53331481591837),(676,38385793128747474153087001),(678,562985691240636436),(680,116556353568855),(681,5132006768635977921441615959269429),(696,3837170492802037260324),(702,534854476883409767271974215721),(703,549493036313665555),(708,9408708772935536533544),(721,37782510923150869070675997),(722,68010194893611054184792209),(724,65289927318514506325500039),(731,2089298657723290842374773225496597),(735,4612154448320548741165),(737,31434100690541789248200710),(740,38388006931717495716503634),(749,544758907138607916221928480809),(750,7969952807179208827016),(754,1040457421293019176),(759,1040432131048800296),(765,309511305987302251089151295506),(768,68723436593172),(773,1148524020133732499),(800,572025879065534511),(804,2576175536109455283082613892792364),(805,1906761929699564254969570930106372),(807,70126146709437536547643445),(822,7821982504282990583861),(827,1876020),(828,1744948),(832,118210252169369),(837,571992890495377430),(842,31435797840543864150368285),(865,213856219611140),(869,218254266122244),(871,213858904293420),(872,222652312633348),(874,224851335888900),(875,1013416031648350361),(886,3252501),(901,3350811),(906,3318049),(910,3252517),(911,38388006891177951707627582),(916,3252519),(920,216057927548972),(922,217707194990636),(924,222105241501740),(925,224854020571180),(934,38083524775852071021019158),(935,216060075294796),(947,563003834994483255),(948,252565763055637102942576877574),(950,3252549),(958,222657145061452),(960,217709342736460),(962,218259904036963),(963,224307217989731),(964,7933059306387204677782),(967,76469022671121025300078633),(971,454899300049502253),(972,572025878663061551),(973,3318109),(983,3837377668281373466665),(986,1134992872366907445),(990,572025878662783005),(993,18135842856281025699545094),(997,292763116058705949),(999,9372063008604333727829),(1004,53332153114644),(1012,9408852904619844051097),(1017,7896161332229927927872),(1055,53332421566486),(1059,69827377619015),(1060,400217923933899419159321293008491755249668),(1064,562985691106394148),(1067,727940178971566247381821734952),(1070,88520954478620),(1071,255033179546553311831286497284),(1086,69827377635407),(1093,3320765255823988736044),(1104,563009333559205917),(1112,689131016531525672),(1115,56631157776466),(1118,69827377741886),(1119,51682885672982),(1126,56631157776406),(1130,88520953921552),(1131,51682885394454),(1132,34088551882774),(1137,3542202753600629358668),(1138,106113677860960),(1139,7969682573058013659200),(1144,106113677860892),(1145,88521223381056),(1146,32989040255012),(1147,86321931657268),(1156,307038147283241843596432998420),(1157,15089679859869974413318),(1159,139103322087612),(1163,88859811125191751070040070),(1164,725165861937872960),(1174,84122774044758),(1175,100615582834820),(1177,563017030140600349),(1178,32989040254996),(1180,117108257235078),(1181,69827377725500),(1182,571992890495336480),(1183,571992890495352870),(1187,4095636603756207259692),(1192,83572547723273),(1196,572010484829143110),(1197,34088551882790),(1201,563009333223759925),(1202,51682885673030),(1203,571992890495377446),(1207,2039860),(1217,562985691106377760),(1221,55531511914578),(1222,534854477731978009061391564837),(1225,4686035998007666155573),(1233,454902049835130905),(1234,544991085953859592),(1235,572010484829167686),(1236,8486470664936548933766),(1238,1026920776303419446),(1241,382841706145816605),(1256,454914145603788825),(1265,30238717452295),(1268,3173222820734921252885),(1269,30240126844950),(1270,47832446869511),(1274,549493036447866899),(1282,56631627538470),(1284,4381396661448205217491428005158921),(1290,436884902009708561),(1292,563016480653484061),(1299,4685765758937326624785),(1305,1040455223477985487),(1306,314474552710811219017844899869),(1308,25388807397082652425232390),(1313,1013416030843027613),(1314,13356163207),(1319,16979255381),(1320,106115154313268),(1321,1148541614534811808),(1322,1013428677844263072),(1326,972865490711134341),(1331,896273507364388902),(1334,1013431976379195542),(1338,4649079455616703496238),(1343,7121163818632392917012),(1352,4611978786491718869033),(1356,97926828761958441661038596),(1357,1135011021691519029),(1358,69827377872958),(1360,1144039658134380649),(1363,454892702644117512),(1374,1787959290313760772),(1375,18135842856279375626797062),(1376,468430992672219143),(1378,454893802491289620),(1387,34088551653395),(1391,454910295165779973),(1393,572025879132741702),(1396,37478951172067865758367772),(1399,69822679752751),(1401,454910296977645593),(1402,391843407506776071),(1405,1787975784867209222),(1411,4648867771589467684908),(1416,68725651234869),(1424,3542180230654153293840),(1425,53332153065504),(1434,2361444477154332344336),(1439,4685936901221664596009),(1447,6752080345311889596503),(1455,38386715538020300755558444),(1465,222852783929048800919285923860),(1467,37782510954677715259981856),(1468,69825297129531),(1469,50583239294995),(1474,2398355985748178935849),(1478,572025876515348512),(1487,572025879132758024),(1490,50583642480708),(1497,4503229787092090940668270696914985),(1498,572025878461554743),(1512,999917329071923353),(1515,69827377872990),(1516,9408974512256620175567),(1519,468430991934496847),(1520,563007134804754509),(1524,68726255427661),(1525,463906499438460975),(1533,563017030878896181),(1542,3726535066004918345748),(1543,8486515702584237539465),(1545,69826370822199),(1551,1013427027301343385),(1552,1035946675980648582),(1554,60480052568151),(1555,972865490711117959),(1557,55313042283380487756718167),(1558,68725181423645),(1565,1040450275608289415),(1574,1013430327111753888),(1579,544758906216522944908151144581),(1581,118761685901462),(1584,4686036000755102965813),(1587,8302025744948584366240),(1589,4686035998007800373303),(1591,562980193548083220),(1603,571992890495352854),(1606,7969961801733610037300),(1619,1148524020133838998),(1621,139653010940109),(1633,70126220505421030774784055),(1639,53332622712849),(1649,126459139006569),(1650,121504558719036),(1651,562985691710201881),(1652,1035927977974374454),(1653,7969961814378463568007),(1658,1013416031782568089),(1659,1139528367697559616),(1660,572025879535558743),(1661,1837518131426869265),(1663,4612231009514147192884),(1667,122105234316143551899140102),(1674,140203236565190),(1686,1026877343580725289),(1687,16980295892),(1692,2072663),(1696,824241199543451680),(1697,33539064520742),(1704,7674624745370176069774),(1706,47832447107091),(1707,563017029335531597),(1708,1144053407936053374),(1710,125358352932996),(1713,29017724939481407440912404),(1714,35738087759892),(1715,8301994206003069091976),(1716,68725986533393),(1719,139652338819167),(1728,423386197420032007),(1731,999917878961578119),(1734,38386900045993434027507756),(1735,544991085618315332),(1738,1144037465621504206),(1741,563017030140936269),(1742,85768417058849),(1748,67103352950413652806238343),(1758,1783478785128718412),(1761,1148548761762848940),(1762,14905541204447678767136),(1766,117661570228361),(1781,51682885427219),(1783,7969961814378463568008),(1790,25388475337673277540712452),(1791,7896161326732369723446),(1795,1842007985816510510),(1800,2576175541247389840785158816604182),(1803,571987392802971689),(1804,25993934493259411985842180),(1805,4612140932571314167849),(1806,382838957366747165),(1811,454896551404675113),(1812,69827377856572),(1815,495453140528382039),(1816,572010485164728400),(1819,454896551270432809),(1826,68723436593188),(1830,68726255476821),(1831,69825901322327),(1836,869299193499558033),(1842,17531453724441157293981700),(1855,8117540287059971874949),(1857,972895727079465095),(1859,571992889958408224),(1865,1787976884513071108),(1866,1040450275608043655),(1867,468430991934283783),(1871,68725986926624),(1873,292758717542432797),(1874,1015860),(1877,1015895),(1884,83020040822866),(1887,1144040757646008425),(1888,572025877991931983),(1890,12839492374438441771036),(1892,19647295278696244109811718),(1894,68725584339004),(1895,563017030409134125),(1899,1071984270166900942),(1900,571992890830880815),(1905,572024230267854903),(1906,69825297080375),(1910,468422194566078471),(1915,571990141984759834),(1921,59927746158624),(1928,468400752277233669),(1931,292763115857453076),(1935,1013430327178879126),(1939,1135033558257049705),(1944,2072676),(1945,1992356458997481521156),(1946,2072628),(1950,1148544913942167758),(1951,382836208453361669),(1952,869299194304897169),(1963,35738289020960),(1969,4686036000755103023157),(1973,8322211925),(1978,2535571094356827459098052686889001),(1980,314474552489441285133971152949),(1982,123709286195287),(1988,314474553005986137548154847276),(2008,34088551882759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2712254 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb7407c8a9b0dad 0xb3404e800b02ea 0x1a3441480f98006 0x21bc01f8860821f) (w 0x46e07c887e8223 0x36c1a28e1d1021 0x4fc22281bd121e 0x754129811b007e)) (q (w 0xb3427884e10222 0x20b405a810f0006 0x21f46c740b59066 0x2d441740db908e) (w 0x3e407e8860816b 0x38c084868d021a 0x20e441680b50536 0x274416800b1066))) (q (q (w 0x1360268002816b 0xc7a05ac0b5105d 0x2f401e40e3844a 0xe440718869007b) (w 0x27405a83571ec6 0x2f605a8d39106e 0x2464018801719c9 0x21fc04085dd049a)) (q (w 0x8940e780fb125e 0xc41784f51a72 0x42c4304031853a 0xc351882f0062) (w 0x73c09882a68063 0x108c071c29d044a 0x19ec05e80311bfe 0x2d4001882f0996)))) (q (q (q (w 0x318441b4031813a 0x245a05ec0b51a72 0x5dc57189ed09a2 0x1c9c3df80131b1a) (w 0x19fc22a82e30e62 0x4e04e83d90076 0x3bdc02081831621 0x21e401d8013069e)) (q (w 0xc41780c30286 0x27401880b507b2 0xee08580028027 0xec43f80e70025) (w 0x1a8c417829d017a 0x20ac05a8d390062 0x27405a882f0186 0xc07d88288027))) (q (q (w 0x20e201dc8270063 0x3b5a05ec003076e 0xa7441c863717b2 0x20bc0098d390996) (w 0x1ed449a4013816a 0x39e00180cf0206 0xa009c6750025 0x4c06a40f98702)) (q (w 0x4e41980b5105e 0x35609c81f702b9 0x3a5407ec939104e 0x426001882d09da) (w 0x13b461d893901a9 0x2f605e882681ab 0x21a402c83570079 0x19d405e856d0902))))) (q (q (q (q (w 0x4242e380130996 0x50c0ee403d813a 0x20dc084c0130006 0xf425b85c71a72) (w 0xbf2085c09d04fe 0xc0a182fb1472 0x43e27684e4821b 0xa4c35985651ade)) (q (w 0x3ec408683470152 0x4640c8802d127e 0x171c009800311b2 0xe6435182e3096e) (w 0x9f201ec10b007a 0x1ca4424410b9d56 0x49c08641118dda 0x50c325411b85c6))) (q (q (w 0xbf417d801d0006 0x14cc588411d85c6 0xa3c08e8dbd074e 0x1d8408d88d913d6) (w 0xbec17e801d0222 0x168c17180030286 0xf441441118026 0x125c03484348243)) (q (w 0x23c416e83e48247 0x4441a280130b46 0x171c25b803d04fa 0x2f400181210216) (w 0x10bc42380be817b 0x6e424b80691c62 0x1cec001814316ee 0xf643cc87390e2a)))) (q (q (q (w 0x79c00f856d1dca 0x168c3cc811d018e 0x360469c84b710fe 0x1a6009856d05c6) (w 0x168c45e813b0239 0x20dc085c0030ada 0x2f401e84b700d2 0x1a669c85c70026)) (q (w 0x2f42b6848110c1 0xf403485c70026 0x1a603488268223 0x1a40e781310bdd) (w 0x1a6088800305ba 0x20449687891059 0x93a040c00300d2 0xa740018081044e))) (q (q (w 0x23c4404812105ba 0x132040c0030242 0x24cc040404d838a 0x2f433f85c70026) (w 0x354430408183aa 0x1a441640bd90ea 0x13b428c80fc81ab 0x1a404080bd01aa)) (q (w 0x21ca01ec003007a 0x1192034cc6b061a 0x2204254864f1316 0x1634034888f025a) (w 0x1a3404e8309001a 0xf42e38013105a 0x115412f889280d3 0x5ec6b280a90cde)))))) (q (q (q (q (q (w 0xb46618fb104f2 0x20dc67b8d590732 0x1634006829d00d2 0x27401e85c70026) (w 0x171c009803d006a 0x34c04e4069813a 0x3e244b24081807a 0x15b467c810b1dca)) (q (w 0x19fc22a83d90026 0x171c034882d0153 0xd401e83b10102 0x27401e85c70026) (w 0x2f64c9886280d3 0xf4034848110c2 0x20dc2e380130ada 0xf4697882d0102))) (q (q (w 0xa9c31c8dcc8103 0x89455085e50376 0x226c43880190bd2 0x27401e800d111e) (w 0x134a069c08100d2 0x120443183b90b66 0x34c2b6809d00d2 0xf441b85c70026)) (q (w 0xf4071886281a7 0x1a6001808100d2 0x1a60348a4f01a5 0x15b43ec8331117d) (w 0x1a44164081934e 0x171c009803d006a 0x42443d403d813a 0x2fc0fc4069807a)))) (q (q (q (w 0x15ac2b3873b0efa 0x24408e839306d6 0x2fac0f8879706ae 0x168c17180030286) (w 0x1a625b80691052 0x23d41e982650141 0x36f421e871d1c0e 0x2fac2c98491042a)) (q (w 0x2462b3856b05c6 0x113c0ff85af050d 0x24403c842d0472 0x3a5c00181430ad6) (w 0x24620582e317d6 0x1e45ef849114e9 0x22dc7178ccf095e 0x8b443f8beb0122))) (q (q (w 0xc0a180691e4e 0x34e417184b7007a 0x840314069813a 0x4c41480030286) (w 0x18e0348d39106e 0x168c00182c71011 0x18c69c88371072 0x74010885e80d3)) (q (w 0x1f447a83270172 0x359c0fe8345071e 0x33c1288cf507be 0x50c46c8a7f0722) (w 0x13d407c81191a72 0x3afa00ec00303a6 0xf4001809d013e 0x23641c8823a80f3))))) (q (q (q (q (w 0x46403c801d116a 0x20bc0e984f501f2 0x34e403180690026 0x7641683090006) (w 0xc2ee813101f1 0x263410d824680c7 0xbf417d80cf03b2 0x1e601e883280d3)) (q (w 0x85a048c2151199 0x244560810d05ca 0x30945028be10526 0xd5c25b85af0b7e) (w 0x184079409181e2 0x2ec00080391532 0x43403f80c88003 0x23c04280010112))) (q (q (w 0xc0a1840b00da 0xd5c25b809100c3 0x1e404e85f101e2 0x3ae203fc01d1052) (w 0xe44034831d0cc6 0x68c4c183cf055e 0x2814102882700c6 0x102c00184f506ae)) (q (w 0x1fc417819d015e 0x27401e882900f2 0x1a669c8837003a 0x1f9a03fc01d104d) (w 0x2aa042c81b1ad2 0x2261d98ca7040a 0x22604481190475 0xecc1638e59010a)))) (q (q (q (w 0x20e416e8003007a 0x1a403f80fb105e 0x65c00740858006 0xb742c4860b00fa) (w 0x2142f48ce31d7e 0x1a401e809d00fe 0xc5c044407d8006 0x3c9c1168059116a)) (q (w 0x34e400e803d00fa 0x20b403483c1013a 0x21841ec8172803b 0x16604e8cf910f6) (w 0x5ac30a8e4f1115 0x2fec5bc8ce900c2 0x164635835700f2 0x15b449987991b36))) (q (q (w 0x19fc04e84b7007a 0x8402f4061803a 0xc0a188610043 0x1140518f0280d3) (w 0x4c03483571c52 0x34e441b801d00c2 0x1c9c727874e80c3 0x102c3158ae310ae)) (q (w 0x42c4358ce917ae 0x1f601e809d0ada 0x8600181430041 0x1f4009882f0076) (w 0x1841e0801d096e 0x27201dcd39106e 0xaec02240619856 0x20c01883d30fae))))))) (q (q (q (q (q (q (w 0x18c0e380170346 0x184417800309ea 0xc601d801d00f2 0x40418e821f06e1) (w 0x2746158078808b 0x7401880fb105e 0x34e441b80030076 0x1f3c447401d905a)) (q (w 0x16463580bc8063 0x6241ab811a8077 0x37fc03480c30d16 0xc401d8013105e) (w 0xf400e867b004e 0x1724054403b813a 0x1f4254801919d2 0x16601e809d0ada))) (q (q (w 0x16400980211bfd 0x19ec0188eab0076 0x27401e801d004e 0xee7be882e8043) (w 0x74013867b0061 0x2222013c09d007a 0x3743f940318102 0x19b42b6809d10e6)) (q (w 0xc2400e803d0062 0xec013867f0042 0x2d3a02cc01d013a 0x1641d840618be2) (w 0xc40094059803a 0x84184801d007a 0x1144094013804e 0xeac1c887bd0022)))) (q (q (q (w 0x842b682dd003a 0x16400980270006 0x9c04e856d01be 0x7404e803b0026) (w 0x3dac03080a48023 0x1641e08011045a 0xf400e8021004e 0x4f4008c82d013a)) (q (w 0xa44134013813a 0x20a400ec0030286 0x75400884cb0026 0x44265801c8027) (w 0x27401a8010803b 0x4fc2a940218026 0x221427881c7021a 0x9e17180031026))) (q (q (w 0x50c44689e90161 0x447d884cb0006 0x26476289088063 0x1e6c256857f0d0a) (w 0x16bc56f8d070da2 0xc401389e90256 0x3bc34582991f62 0xc0a182e30732)) (q (w 0x132c01080b50026 0x319a013c8270022 0x9c414403194aa 0x71c09f8030804f) (w 0x26cc27880b70ab6 0xa04019829500ae 0x2c0018027111e 0x132c0108013013a))))) (q (q (q (q (w 0x7441440138022 0x44265827f0026 0x17c404e4013813a 0x4e009803d1066) (w 0x27400881d50069 0x440268002803b 0xd427680219012 0xc008809d0f7a)) (q (w 0x4409e8013003a 0xfc417401d813a 0x9e0088003106e 0x5ba018c4f1105d) (w 0x440108c6f019e 0x9c018800311ca 0x4c00e80110006 0x29142734013904e))) (q (q (w 0xf401a84ed1352 0xc0098139013a 0xf4607401d8022 0x4400180130272) (w 0x37bc0d18d408043 0x4400180130272 0xce00e882e804f 0x239c42e8355004d)) (q (w 0x4e401980211bde 0x7400880030026 0x44001801d0062 0x4e34588268023) (w 0x447438355157d 0x218c59f8872803b 0x274008829f00a6 0xa433888ae8043)))) (q (q (q (w 0x440018143167e 0x20a401088270996 0x333c00288d48043 0x56c2b281a31b8a) (w 0xc74a8939021e 0x46400940058022 0x16c0108829000a 0x274265827f013a)) (q (w 0x3b140828128800b 0x12b45bd8787098a 0x3cfc57d8065158a 0x381c39a88850f3a) (w 0x8345c283470046 0x2cfc1cc802901de 0xb8c01689671c2e 0x50c433805710ee))) (q (q (w 0x27400884cb0006 0x8e276805a8043 0x2740018021000a 0x860818400800b) (w 0x1004067801d1011 0x32ac6ca80211b3a 0x2404e800b0006 0x4e462d8c21006e)) (q (w 0x1f5a004c00317a2 0x67c1a2801d942a 0x65400880030196 0x1004264802f0ce2) (w 0x32ac2c58d950a36 0x2c0048c3b1272 0x4e462d8bd1013a 0x16c41480050006)))))) (q (q (q (q (q (w 0x3b62002c82f013a 0x452004c0110562 0x2740018023000a 0x1c7c1ca80d8800b) (w 0x3b34714893b08a6 0x24008867f0136 0x16002882e8043 0x4478b80090f85)) (q (w 0x464009827e8013 0x13c404e84cb02b6 0x4e0018005038e 0x39fc6ae8047010d) (w 0x19c40248c5b0116 0x4433a8555183e 0xc0e384f102b2 0x16941ff84448047))) (q (q (w 0x9e00181c709e2 0x315c0138e83010d 0xd5c41b40278ab6 0x3c7c0088345004e) (w 0x71c278813902b2 0x8cc01040278006 0x132c2c6882b106e 0x8c008802700ba)) (q (w 0x71c278813902b2 0x8600280130006 0x4415e8aa71e61 0x8c12287d68047) (w 0x56402e80210ab6 0x71c27880130272 0x4e08a8003000a 0x15ec222845b106d)))) (q (q (q (w 0x71c278815f1b0e 0x241a2813702f2 0x3c5c0078037019a 0xc07b80ff0022) (w 0x9fc0028013019e 0x2ba004c09d0996 0x24ec415851f0bb6 0x1ed44048837185a)) (q (w 0x24001800509e2 0x303479840058022 0x44338882b01da 0x9fc00480051012) (w 0x17f4414809d0996 0x42002c09d0022 0x20cc33780099a5a 0x8602d809c8027))) (q (q (w 0x22009c013106d 0x20aa004c8330cea 0x20bc011c17508c6 0x4c00280030042) (w 0x20c2004c8270012 0x440a18675000e 0xc2e380050782 0x58c00484cb04fe)) (q (w 0x1e04e801103aa 0x23944178f1f0119 0xc276800518b6 0x31342224013800e) (w 0x3c0e98a33020e 0x140098133105e 0xc27680091d2a 0x260108007800e))))) (q (q (q (q (w 0xc3c7803f04ed 0x2404e8011000a 0x1c00480a5106e 0x12009c0050782) (w 0x24009882f0046 0x1e4138003000e 0x24e42008e7f02b9 0x16a462d8cab1b2a)) (q (w 0x16c09c84ed17a2 0x27400580030b1a 0x264178007000a 0x57c6758097010d) (w 0x240e984f114ba 0x1c09c80050022 0x27400885fd0006 0x20a2003c093000b))) (q (q (w 0x21d2004c82d18d6 0x1400181430052 0x1c00280088017 0x113422884348013) (w 0x2fc105823712c6 0x28e439d856b13d6 0x3c41cb8393023a 0x2a441ab854d10a2)) (q (w 0x2bd40b180030286 0x9f4414801105c6 0x2625b80070012 0x3b04021890b017d) (w 0x198c17388d712b2 0x38a46cd83951eea 0x19fc1d5856d1276 0x4400181430f32)))) (q (q (q (w 0xdb46fe401386ae 0xc0c33182e707e6 0x50c0f08e370f5e 0x209a010c0110006) (w 0x2c13f40098012 0x19d440c400b813a 0x584007802b183e 0x2e406b885d184e)) (q (w 0xe5c1c988f502da 0xd5c2a680e70afa 0x1a3404e80111522 0x20a4001882f09ea) (w 0x209c00480070016 0x50c02086008013 0x3ec4086400b8006 0x20b2007c2e311b2))) (q (q (w 0x211c7bc4023800a 0x3d4188883f09b2 0x37ac39a85fb0d96 0x1ef41d5856d0016) (w 0xb8c57a81631c2e 0x48c59a40278022 0x3a4c2fd801f1e22 0xd3c063874d024a)) (q (w 0xa6008816305c6 0x15ac58885330439 0x3c08e883f160e 0x440b180290236) (w 0x2c8c062400f804e 0x90403a81b91d3e 0x1b54361828b0e1a 0x15c46aa895b03be)))))))) (q (q (q (q (q (q (w 0xc0a1800f040e 0x3e00882e315ea 0x78471385710051 0x165a014c2e30022) (w 0x185c226808f09a2 0x1b5473287bb13d6 0x228406b80e91622 0x3c637853706c6)) (q (w 0xb8c57a81630052 0xf0401180270022 0x33ec59a400f896e 0x1bc7888b9f086a) (w 0x17ec25884af003e 0x1cec3c289f50cca 0x385c171800b0e6a 0x440b1805f0cfe))) (q (q (w 0x972005c0030286 0x2824295853f173e 0x33c06b80e91276 0x2c63783630b86) (w 0x441718af50006 0x184c20281a48017 0x1a540d58e450336 0x17c00581e11c4e)) (q (w 0x58c17183c1096e 0x3c41784f503a6 0x8c0088e170006 0x20e452987e88017) (w 0x20bc00184f503a6 0x1c004800b001e 0x15440114009904e 0x72004c09d0012)))) (q (q (q (w 0x44417800706ae 0x3c440008f328017 0x23c028806b056e 0xc24205806d012a) (w 0x50c1ab80190012 0x27400880230006 0x121c6a88dc28003 0x3cf468a849f0906)) (q (w 0x1441c88330c6e 0x16cc00080030386 0xc2441780070026 0x600580230012) (w 0x6400080211061 0x274011800706ae 0x15f405740019012 0x4404e800309ea))) (q (q (w 0x63a000c001000e 0x4004800311e6 0xfe477640019012 0x35c17286d51c6e) (w 0x2dcc445876d01d2 0x2c8c158843d0f02 0x6bc3e585351d46 0x4400c823106aa)) (q (w 0x274011882f0002 0x386c33a8878800b 0x5f400b882f0a6e 0x34e443f80110002) (w 0x1f92002c0050046 0xd8c70d8d690cea 0x44003882f0a6e 0x19d4456400b8002))))) (q (q (q (q (w 0x14004800b0396 0xd8c29b8e1b0f7a 0x20bc00380110002 0x13d406840058006) (w 0x1c1b18003000a 0x6441580110002 0x272000c09d0046 0x600080110bfa)) (q (w 0x19e2001c5651765 0x44b740058002 0x19da004c835000f 0x69c2a4400b8002) (w 0xc45e400f8732 0x12c41440038732 0x479a40118002 0x5e00083868027))) (q (q (w 0x2ba200cc00114a1 0x4646401d8002 0x860008cfe803f 0x23da011c00101d5) (w 0x426d40278002 0xae0008ea48053 0x84a016c001009d 0xabc12040018002)) (q (w 0xa47a083e112a2 0xd6c4a3402f839a 0xf2c45e8a9d0696 0x1a1428286b08063) (w 0x5146ab8d628067 0xd649f83190cc6 0xde41b81711051 0x14e429388e30391)))) (q (q (q (w 0x1c2c0608c868077 0x10f4174834b1dee 0x14415403d9116 0x1cf47648066807f) (w 0x1cd4367811f157a 0x2bbc13383490882 0x1061cc893d079e 0x20c40098021106d)) (q (w 0x1c7a010c03f0016 0x20ba021ce4d17d2 0x17443b440218042 0x54c0aa8d431826) (w 0x2bbc056801d134a 0x24f41e78f5713c6 0xfbc007839915ae 0x760108834801f))) (q (q (w 0x72010c00b1061 0x69c020401d800e 0xa4c01a83d08083 0xe6400e858d15de) (w 0x19fc7718bb508ee 0x36a400f88b0806b 0x13c401381c70002 0x20ac50c88088003)) (q (w 0x8445e85650002 0x10a000c399003a 0x29c41583210722 0x400e858d104e) (w 0x20b401580050042 0x5401c8e188003 0x81c120823d127e 0xc01882df0562)))))) (q (q (q (q (q (w 0x842fc802b0732 0x15942e3822e8007 0xc8c1c888bd0062 0x4e4743868106de) (w 0x209c00e84f1005a 0xac00e84f10006 0x243f8882d0002 0x8a2000c7f10022)) (q (w 0x202400b800f00f6 0x14020882b106e 0xe00e80010042 0x45c59080331749) (w 0x1dc57983ef02aa 0x17e4002882b144e 0x400e858d0006 0xd62001c3990042))) (q (q (w 0x16bc07287670b6e 0xc46b184ab0066 0x339c01a8be9007a 0x22f423b801d0b1a) (w 0x2b5c33f83ed153a 0x261cc80010042 0x1994271830f14cd 0xf4708850d0232)) (q (w 0x16bc51a864100aa 0x22f423b85650b1a 0xe6433f83ed153a 0x2441584eb0042) (w 0x29b2007c01d0002 0x20ac00782df0232 0x7445e85650012 0xc2fb83990042)))) (q (q (q (w 0x36c5af40038042 0x16344d680431c9a 0x2fa433f8ecf003a 0x36c44540098016) (w 0x10c1f78e4d0736 0x19fc767801d0b1a 0x240168b8d17d2 0xc0158021007e)) (q (w 0x2600e80370007 0x163438f839d0c91 0x119c33f8055003a 0x2864011400b8b5e) (w 0xe7c06d800b0076 0x163402183ef1c9a 0x2401f8021003a 0x2601085f70006))) (q (q (w 0x382005c01310dd 0x2cc40f87eb00e6 0xb7400580250036 0x14a4590400f9052) (w 0x21fa008c07113a2 0x6c40f40138026 0x45c008800b004a 0xfbc03b8af302aa)) (q (w 0x742c6800f0026 0xfc01080090006 0xc414400b8002 0xa41558a428007) (w 0x286440482dd039a 0xc010800b003a 0x1744017400f807e 0xe445eb81eb101e))))) (q (q (w 0x108402188e30032 0x268c008874f0f7e 0xfbc7268af301b6 0x19fc0898003001e) (w 0x742c6803f0016 0x2401080010286 0x20d441680210bee 0x30c01f4001800e)) (w 0x1c41a8001003a 0x1400640019072 0x388350002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h79 h92 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3932,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z932 u81 81),(R (R Z1761 u97 97) u100 100),Z2677⟩,⟨⟨Z181,Z4078,Z181,Z181⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨Z497,(R (R Z1313 u58 58) u154 154),(R Z2275 u100 100),Z3441⟩,⟨Z677,Z1541,Z2414,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R u36 Z1819 36),(R u120 Z2793 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4138,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1159 85),(R u120 Z2051 120),(R (R Z3208 u125 125) u128 128)⟩,⟨Z521,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2330,Z3495⟩,⟨Z723,(R Z1574 u15 15),Z2474,Z3753⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),Z2849⟩,⟨(R u1 Z417 1),(R Z1206 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z560 u79 79),(R u85 Z1487 85),Z2351,Z3547⟩,⟨(R Z802 u15 15),Z1606,(R (R Z2565 u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨Z149,Z4050,Z149,Z149⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨Z472,(R u120 Z1228 120),(R (R Z2217 u105 105) u123 123),Z3375⟩,⟨(R Z617 u92 92),Z1518,Z2376,Z3609⟩,⟨Z898,(R Z1656 u128 128),(R (R Z2642 u113 113) u123 123),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3940 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z942,(R u36 Z1772 36),(R u120 Z2684 120)⟩,⟨⟨(R Z191 u100 100),Z4117,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R u57 Z3124 57)⟩,⟨Z501,Z1341,(R u37 Z2284 37),Z3447⟩,⟨Z684,Z1546,(R Z2430 u79 79),Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3966 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R u36 Z1831 36),Z2806⟩,⟨⟨(R Z377 u136 136),Z4145,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1169 85),(R u57 Z2067 57),Z3227⟩,⟨(R Z533 u15 15),(R u21 Z1449 21),Z2336,Z3501⟩,⟨Z790,(R Z1578 u15 15),(R Z2485 u128 128),Z3757⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1037 u92 92),(R u37 Z1906 37),(R u120 Z2897 120)⟩,⟨(R u65 Z434 65),Z1216,(R Z2165 u105 105),Z3320⟩,⟨Z570,Z1503,Z2358,Z3553⟩,⟨Z817,Z1620,Z2600,Z3854⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4057,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1079 21),Z1958,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z476,(R u57 Z1248 57),(R (R Z2222 u105 105) u123 123),Z3412⟩,⟨(R (R Z642 u5 5) u15 15),Z1524,Z2385,Z3613⟩,⟨Z903,(R u36 Z1723 36),Z2647,Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,Z946,Z1782,Z2753⟩,⟨⟨(R Z271 u5 5),Z4124,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1141 21),(R u36 Z2022 36),Z3167⟩,⟨Z507,Z1358,(R u37 Z2291 37),Z3471⟩,⟨(R Z695 u142 142),Z1553,Z2439,Z3701⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3973 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z988 u81 81),(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,Z1187,(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z541,(R u21 Z1458 21),Z2342,Z3517⟩,⟨Z794,Z1584,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1041 u92 92),(R u37 Z1911 37),(R u120 Z2908 120)⟩,⟨Z460,Z1220,Z2188,Z3325⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1510,Z2366,Z3560⟩,⟨Z821,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z3872⟩⟩,⟨⟨⟨Z158,Z4064,Z158,Z158⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z480,Z1288,Z2256,Z3418⟩,⟨Z654,Z1529,Z2394,Z3641⟩,⟨Z920,(R u36 Z1727 36),(R u36 Z2655 36),(R (R Z3919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3953,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z959 u17 17),Z1809,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z288,Z4131,Z288,Z288⟩,(R Z1154 u151 151),(R Z2035 u56 56),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z512,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3488⟩,⟨Z719,Z1560,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3980 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,Z995,(R u37 Z1875 37),(R u120 Z2838 120)⟩,⟨Z406,Z1194,Z2122,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z548,(R u21 Z1467 21),Z2346,Z3524⟩,⟨(R Z798 u15 15),Z1597,Z2551,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨Z466,(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨Z613,Z1514,Z2370,Z3603⟩,⟨Z883,Z1640,(R (R Z2619 u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨Z162,Z4071,Z162,Z162⟩,(R u85 Z1106 85),(R u37 Z1973 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z488,Z1305,Z2268,Z3425⟩,⟨(R (R Z668 u69 69) u79 79),Z1537,(R Z2408 u15 15),Z3649⟩,⟨Z924,(R Z1737 u33 33),Z2662,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3933,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z934 u81 81),Z1765,(R u120 Z2678 120)⟩,⟨⟨Z184,Z4114,Z184,Z184⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u57 Z3112 57)⟩,⟨Z498,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3443⟩,⟨Z678,Z1542,Z2416,Z3666⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z3963 u15 15) u79 79),(R Z61 u130 130),(R Z61 u130 130)⟩,Z970,(R u36 Z1821 36),(R u120 Z2794 120)⟩,⟨⟨Z373,Z4139,Z373,Z373⟩,(R u85 Z1166 85),Z2052,Z3211⟩,⟨Z522,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2332,Z3496⟩,⟨Z777,Z1575,(R Z2482 u128 128),Z3754⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4025,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),Z2850⟩,⟨(R u1 Z420 1),Z1213,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3317⟩,⟨Z565,(R (R Z1496 u89 89) u125 125),Z2353,Z3548⟩,⟨Z814,Z1608,(R (R Z2567 u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4054,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1076,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨Z473,(R u57 Z1239 57),(R Z2218 u105 105),Z3376⟩,⟨Z618,Z1519,Z2380,Z3610⟩,⟨Z899,(R (R Z1657 u92 92) u128 128),(R Z2643 u113 113),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u36 Z1773 36),(R u120 Z2686 120)⟩,⟨⟨(R Z192 u100 100),Z4121,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1131 21),Z2011,(R Z3129 u53 53)⟩,⟨Z502,Z1352,(R u37 Z2285 37),Z3449⟩,⟨Z687,Z1547,(R Z2432 u79 79),Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3970 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u36 Z1834 36),Z2823⟩,⟨⟨(R Z378 u136 136),Z4146,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1170 85),(R u57 Z2070 57),Z3231⟩,⟨(R Z534 u15 15),(R u21 Z1452 21),Z2339,Z3503⟩,⟨Z791,(R Z1579 u15 15),(R Z2486 u128 128),Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u37 Z1907 37),(R u120 Z2901 120)⟩,⟨(R u65 Z443 65),(R u120 Z1217 120),Z2170,Z3321⟩,⟨Z576,Z1504,Z2359,Z3555⟩,⟨Z818,(R (R Z1627 u28 28) u160 160),Z2606,Z3866⟩⟩,⟨⟨⟨Z155,Z4058,Z155,Z155⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z477,(R u57 Z1251 57),Z2250,Z3413⟩,⟨(R (R Z644 u5 5) u15 15),Z1525,Z2387,Z3632⟩,⟨(R Z904 u17 17),(R u36 Z1724 36),Z2649,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3950,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,Z1785,Z2770⟩,⟨⟨(R Z272 u5 5),Z4125,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1142 21),(R u36 Z2024 36),Z3168⟩,⟨Z508,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2296 37),Z3472⟩,⟨Z700,Z1554,Z2444,Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3974 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z403,Z4166,Z403,Z403⟩,Z1188,(R u57 Z2083 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z542,(R u21 Z1461 21),Z2343,Z3519⟩,⟨Z795,Z1586,Z2541,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R u37 Z1913 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z462,(R u120 Z1221 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1511,Z2367,Z3598⟩,⟨Z822,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4068,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z481,Z1293,Z2259,Z3420⟩,⟨Z663,Z1530,Z2399,Z3642⟩,⟨Z921,(R u36 Z1728 36),Z2656,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3954,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z960 u17 17),Z1811,(R u120 Z2790 120)⟩,⟨⟨(R Z297 u69 69),Z4132,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1156 85),(R u120 Z2045 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z515,Z1384,(R u101 Z2317 101),Z3489⟩,⟨Z720,Z1562,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3747⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4017,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1001,(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨(R u1 Z408 1),Z1196,Z2124,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z554,(R Z1470 u157 157),Z2347,Z3525⟩,⟨(R Z799 u15 15),(R Z1600 u79 79),Z2560,Z3817⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨Z469,Z1225,Z2201,Z3352⟩,⟨(R Z614 u92 92),Z1515,Z2371,Z3604⟩,⟨Z894,(R Z1653 u92 92),Z2630,Z3902⟩⟩,⟨⟨⟨Z172,Z4072,Z172,Z172⟩,(R u85 Z1107 85),(R u37 Z1974 37),Z3052⟩,⟨Z489,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2270 u100 100),Z3427⟩,⟨(R (R Z670 u69 69) u79 79),Z1538,Z2409,Z3651⟩,⟨Z925,Z1756,(R u36 Z2663 36),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,(R u36 Z1770 36),(R u120 Z2680 120)⟩,⟨⟨(R Z189 u100 100),Z4115,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1128,(R u101 Z1996 101),(R u57 Z3117 57)⟩,⟨Z499,(R u122 Z1334 122),(R u37 Z2278 37),Z3445⟩,⟨Z681,Z1543,Z2420,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3964 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,(R u36 Z1822 36),(R u120 Z2795 120)⟩,⟨⟨(R Z375 u136 136),Z4140,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1167 85),(R u120 Z2053 120),Z3225⟩,⟨Z528,(R (R Z1393 u89 89) u123 123),Z2333,Z3498⟩,⟨Z788,(R Z1576 u15 15),Z2483,Z3755⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2888 120)⟩,⟨(R u1 Z421 1),Z1214,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3318⟩,⟨Z566,Z1500,Z2354,Z3550⟩,⟨Z815,Z1609,(R Z2590 u113 113),Z3824⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4055,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z474,(R u57 Z1242 57),(R (R Z2219 u105 105) u123 123),Z3384⟩,⟨(R (R Z639 u5 5) u15 15),Z1520,Z2382,Z3611⟩,⟨Z900,(R (R Z1658 u92 92) u128 128),(R (R Z2644 u113 113) u123 123),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,(R u36 Z1774 36),(R u120 Z2691 120)⟩,⟨⟨(R Z193 u100 100),Z4122,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1133 21),(R u36 Z2016 36),Z3158⟩,⟨Z503,Z1353,(R u37 Z2287 37),Z3469⟩,⟨Z690,Z1548,Z2435,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3971 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2824⟩,⟨⟨Z395,Z4147,Z395,Z395⟩,(R u85 Z1171 85),(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z537 u15 15),(R u21 Z1455 21),Z2340,Z3505⟩,⟨Z792,Z1580,(R Z2487 u128 128),Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u92 92),(R u37 Z1908 37),(R (R u120 Z2906 120) u128 128)⟩,⟨(R (R Z455 u89 89) u105 105),(R u120 Z1218 120),Z2183,Z3322⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1506,Z2362,Z3557⟩,⟨Z819,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2607,Z3868⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4062,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z478,(R u57 Z1254 57),Z2253,Z3415⟩,⟨Z650,Z1526,Z2388,Z3635⟩,⟨(R Z906 u17 17),(R u36 Z1725 36),(R u36 Z2650 36),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3951,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R Z1791 u33 33),Z2771⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,(R u21 Z1143 21),Z2026,Z3178⟩,⟨Z510,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3473⟩,⟨Z714,Z1557,Z2450,Z3742⟩⟩,⟨⟨⟨Z87,(R (R Z3978 u15 15) u79 79),Z87,Z87⟩,Z990,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z404,Z4167,Z404,Z404⟩,Z1190,(R Z2086 u33 33),(R (R Z3237 u59 59) u191 191)⟩,⟨Z546,(R u21 Z1462 21),Z2344,Z3521⟩,⟨Z796,Z1588,Z2547,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),(R u37 Z1914 37),(R (R u120 Z2910 120) u128 128)⟩,⟨Z463,Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨Z606,Z1512,Z2368,Z3601⟩,⟨Z823,Z1634,(R (R Z2616 u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4069,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z484,Z1294,Z2262,Z3422⟩,⟨(R (R Z665 u69 69) u79 79),Z1532,(R Z2404 u15 15),Z3644⟩,⟨Z922,Z1729,(R u36 Z2657 36),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z962 u17 17),(R (R Z1813 u97 97) u100 100),(R u120 Z2791 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4133,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1157 85),Z2046,(R (R Z3183 u58 58) u190 190)⟩,⟨Z516,(R (R Z1388 u89 89) u92 92),(R (R Z2325 u105 105) u125 125),Z3491⟩,⟨Z721,Z1566,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1011 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2840 120)⟩,⟨(R u1 Z414 1),Z1199,Z2126,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z558,(R u85 Z1475 85),Z2348,Z3545⟩,⟨(R Z800 u15 15),(R Z1603 u79 79),(R (R Z2562 u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u85 Z1062 85),(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨Z470,(R u120 Z1226 120),Z2205,Z3372⟩,⟨(R Z615 u92 92),Z1516,Z2373,Z3606⟩,⟨Z896,(R (R Z1654 u92 92) u128 128),Z2639,Z3903⟩⟩,⟨⟨⟨Z175,Z4076,Z175,Z175⟩,(R u85 Z1108 85),(R Z1983 u167 167),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨Z491,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2271 u100 100),Z3428⟩,⟨Z671,Z1539,Z2411,Z3661⟩,⟨Z926,(R (R Z1759 u97 97) u100 100),(R u36 Z2667 36),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3939,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z941,(R u36 Z1771 36),Z2682⟩,⟨⟨(R Z190 u100 100),Z4116,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1129,(R u101 Z1997 101),(R u57 Z3118 57)⟩,⟨Z500,(R (R Z1335 u89 89) u92 92),(R u37 Z2281 37),Z3446⟩,⟨Z683,Z1545,Z2425,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3965 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,(R u36 Z1825 36),(R Z2804 u117 117)⟩,⟨⟨(R Z376 u136 136),Z4141,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1168 85),(R u120 Z2057 120),Z3226⟩,⟨Z532,Z1447,Z2335,Z3500⟩,⟨Z789,(R Z1577 u15 15),(R Z2484 u128 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1036 u92 92),Z1905,(R u120 Z2891 120)⟩,⟨(R Z429 u137 137),(R u120 Z1215 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3319⟩,⟨Z567,Z1501,Z2356,Z3551⟩,⟨Z816,Z1614,Z2594,Z3825⟩⟩,⟨⟨⟨Z152,Z4056,Z152,Z152⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z475,(R u57 Z1245 57),(R (R Z2220 u105 105) u123 123),Z3385⟩,⟨(R (R Z640 u5 5) u15 15),Z1521,Z2383,Z3612⟩,⟨Z901,Z1712,(R (R Z2646 u113 113) u123 123),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3945,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z945,(R u36 Z1775 36),(R Z2697 u100 100)⟩,⟨⟨(R Z270 u5 5),Z4123,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),Z2020,Z3166⟩,⟨Z504,Z1355,(R u37 Z2290 37),Z3470⟩,⟨(R Z692 u142 142),Z1551,Z2437,Z3697⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3972 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z985 u81 81),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2826⟩,⟨⟨Z400,Z4152,Z400,Z400⟩,Z1182,(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z538 u15 15),(R u21 Z1456 21),Z2341,Z3506⟩,⟨Z793,Z1583,(R u57 Z2490 57),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1040 u92 92),(R u37 Z1910 37),(R (R u120 Z2907 120) u128 128)⟩,⟨Z459,Z1219,Z2185,Z3323⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1507,Z2365,Z3559⟩,⟨Z820,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2610,Z3871⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4063,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1082 21),(R u37 Z1961 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z479,(R Z1256 u17 17),Z2255,Z3417⟩,⟨Z651,Z1527,Z2390,Z3639⟩,⟨(R Z908 u17 17),(R u36 Z1726 36),Z2651,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z957 u17 17),Z1808,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z287,Z4130,Z287,Z287⟩,(R u21 Z1144 21),(R u36 Z2029 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z511,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3475⟩,⟨Z718,Z1558,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩⟩,⟨⟨⟨Z88,(R (R Z3979 u15 15) u79 79),Z88,Z88⟩,Z992,(R u37 Z1873 37),(R u120 Z2837 120)⟩,⟨Z405,Z1193,Z2117,Z3257⟩,⟨Z547,(R u21 Z1464 21),Z2345,Z3522⟩,⟨Z797,Z1592,Z2548,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1050 21),(R u101 Z1932 101),(R (R u120 Z2911 120) u128 128)⟩,⟨Z465,(R u120 Z1223 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨(R Z612 u92 92),Z1513,Z2369,Z3602⟩,⟨(R Z824 u79 79),Z1635,(R (R Z2618 u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4070,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z486,Z1296,Z2265,Z3424⟩,⟨(R (R Z666 u69 69) u79 79),Z1536,(R Z2406 u15 15),Z3645⟩,⟨Z923,Z1732,(R u36 Z2661 36),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R (R Z1814 u97 97) u100 100),(R u120 Z2792 120)⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,(R u85 Z1158 85),(R u120 Z2047 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z520,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2329,Z3493⟩,⟨Z722,Z1571,Z2468,Z3752⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4019,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1889 101),(R u120 Z2841 120)⟩,⟨(R u1 Z415 1),(R Z1205 u56 56),Z2135,(R (R Z3261 u125 125) u128 128)⟩,⟨(R Z559 u79 79),(R u85 Z1481 85),Z2349,Z3546⟩,⟨(R Z801 u15 15),(R Z1605 u79 79),(R (R Z2563 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨Z147,Z4049,Z147,Z147⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨Z471,(R u120 Z1227 120),Z2214,Z3373⟩,⟨(R Z616 u92 92),Z1517,Z2375,Z3608⟩,⟨Z897,(R (R Z1655 u92 92) u128 128),(R (R Z2641 u113 113) u123 123),Z3907⟩⟩,⟨⟨⟨Z178,Z4077,Z178,Z178⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u57 Z3106 57)⟩,⟨Z496,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2273 u100 100),Z3430⟩,⟨Z672,Z1540,Z2413,Z3663⟩,⟨(R Z931 u81 81),(R (R Z1760 u97 97) u100 100),(R u120 Z2674 120),Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
