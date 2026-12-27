import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 53330676293657) (lf 1925315) (lf 53330676293657) (lf 53330676293657)) (lf 12953575583) (lf 14967038159)) (node (node (lf 92919001391241) (lf 3506533) (lf 92919001391241) (lf 92919001391241)) (lf 1035927981531660455) (lf 127008023060679) (lf 1925227)) (node (node (lf 5704458245) (lf 105563317338136) (lf 5704458245) (lf 5704458245)) (lf 3154436111) (lf 13758931085) (lf 8389615707)) (node (node (lf 50031738740763) (lf 13087604776) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 136903762043081) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3539273) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 126458065109076) (lf 303139) (lf 303139)) (lf 106115691421857) (lf 59930162274341)) (node (node (lf 918828891648401540) (lf 3260783) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104447385737) (lf 12101532530700077023240) (lf 16980484269)) (node (node (lf 30238247673863) (lf 98966515908636) (lf 30238247673863) (lf 30238247673863)) (lf 1450033) (lf 14966972615) (lf 16040845503)) (node (node (lf 4093911069) (lf 116560312827956) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 6376087635) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 16643981408) (lf 95119098552453) (lf 95119098552453)) (lf 46734412161093) (lf 131407143297191)) (node (node (lf 927837191354310790) (lf 3539321) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 745549) (lf 16040960209)) (node (node (lf 118207768879251) (lf 98966650126366) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 14027432137) (lf 3260675)) (node (node (lf 52228882882575) (lf 125356540198966) (lf 52228882882575) (lf 52228882882575)) (lf 139101174472891) (lf 68725987057749) (lf 3326251))) (node (node (node (lf 40134925950981) (lf 3293535) (lf 40134925950981) (lf 40134925950981)) (lf 56627600613383) (lf 8412634141899923931268) (lf 66527500509225)) (node (node (lf 417811) (lf 105562780467216) (lf 417811) (lf 417811)) (lf 11879686309) (lf 1925339) (lf 679987)) (node (node (lf 1261025489527685128) (lf 12214255651) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12617949348) (lf 52232641372183) (lf 3244303)) (node (node (lf 8191210140627843072142) (lf 136352327729216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356244511) (lf 139103053652125) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972785569808) (lf 16913031292) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 105015642808479) (lf 53332690051153)) (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1384489) (lf 127007486173319) (lf 1007723)) (node (node (lf 5704687645) (lf 116558433779736) (lf 5704687645) (lf 5704687645)) (lf 7449468943) (lf 5436465223) (lf 2072701)) (node (node (lf 87421711769747) (lf 11275075624) (lf 87421711769747) (lf 87421711769747)) (lf 4228341787) (lf 119311307448473) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 106115624304816) (lf 13134568224772871192612)) (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (lf 8560081976655523119240) (lf 119311039013063) (lf 1957999)) (node (node (lf 47830836371475) (lf 109961632350236) (lf 47830836371475) (lf 47830836371475)) (lf 26941055115281) (lf 14966972559) (lf 15973728446)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 35738221977629) (lf 14967087323) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 125905424130181) (lf 15772450916) (lf 125905424130181) (lf 125905424130181)) (lf 55530236715013) (lf 1071984270166769830)) (node (node (lf 44533509398537) (lf 3342715) (lf 44533509398537) (lf 44533509398537)) (lf 128655344124076) (lf 876623) (lf 16040730801)) (node (node (lf 100615582834823) (lf 109961766567966) (lf 100615582834823) (lf 100615582834823)) (lf 7084346957107568115856) (lf 5839167571) (lf 3350935)) (node (node (lf 86441664234464075638292494) (lf 136351656640566) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115557138589) (lf 68725987057693) (lf 3178801))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (lf 88859811084653856798556166) (lf 56630151028807) (lf 15638257865)) (node (node (lf 10403111059) (lf 117657408552976) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 6241787981) (lf 2040021)) (node (node (lf 119307817394313) (lf 14227767331) (lf 119307817394313) (lf 119307817394313)) (lf 30239992635415) (lf 1540282755446259734) (lf 3490065)) (node (node (lf 35736342749213) (lf 14227767363) (lf 35736342749213) (lf 35736342749213)) (lf 34638576148511) (lf 53332690034775) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 88521357598865) (lf 125357748158536) (lf 88521357598865) (lf 88521357598865)) (lf 7084410014100092207262) (lf 6510321745)) (node (node (lf 9887797121271134789636) (lf 3195245) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786647049) (lf 8486466157489704943750) (lf 68726792429645)) (node (node (lf 10182981059645553131524) (lf 126454038577176) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 16040468655) (lf 6375989319) (lf 68727732019261)) (node (node (lf 120407060603027) (lf 15771959336) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665754) (lf 977398781112287384) (lf 3490079))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (node (lf 55528894308389) (lf 14362173526) (lf 55528894308389) (lf 55528894308389)) (lf 106115489988768) (lf 57731273252903)) (node (node (lf 9961593105863934074886) (lf 3539315) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 385069) (lf 8560262142083443769540) (lf 16040911055)) (node (node (lf 47832447049751) (lf 125354795368476) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 53331750412305) (lf 8389402689)) (node (node (lf 990879889489084556) (lf 138550545711156) (lf 990879889489084556) (lf 990879889489084556)) (lf 68723570810925) (lf 1810525) (lf 3457321))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026915284316102788) (lf 15772467302) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 97926090784102505085681668) (lf 57731273498697)) (node (node (lf 82209907429036952849072136) (lf 3211649) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288702989) (lf 1695949) (lf 130857723101360)) (node (node (lf 100615985488007) (lf 125354929586206) (lf 100615985488007) (lf 100615985488007)) (lf 3959873587) (lf 5839151123) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 109964048269376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 139101174472861) (lf 105181121531399715726917660) (lf 3326257))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 110510650499207) (lf 110510650499207)) (lf 127005338443943) (lf 56630687948871) (lf 15638241481)) (node (node (lf 5704458259) (lf 136349106503696) (lf 5704458259) (lf 5704458259)) (lf 15906218125) (lf 5167947789) (lf 2072757)) (node (node (lf 118757524684936) (lf 15435874339) (lf 118757524684936) (lf 118757524684936)) (lf 1396146124410372118) (lf 122060287959238) (lf 3277077)) (node (node (lf 53328528793625) (lf 786499) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405495) (lf 53332689936415) (lf 3244349)))) (node (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 4362575921) (lf 106993846205060452603936802)) (node (node (lf 112710479126669) (lf 3342701) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331913224) (lf 44535120453641) (lf 16980484325)) (node (node (lf 47830433718291) (lf 138548666662936) (lf 47830433718291) (lf 47830433718291)) (lf 12819226767) (lf 6375989263) (lf 68726792364093)) (node (node (lf 981886983952629915) (lf 105565196386356) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466222637210) (lf 1794139) (lf 3178789))) (node (node (node (lf 4764917767) (lf 3375445) (lf 4764917767) (lf 4764917767)) (node (lf 88253503491431971867082756) (lf 15301640288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 811075) (lf 13208364209916567142438)) (node (node (lf 96217938911367) (lf 3424633) (lf 96217938911367) (lf 96217938911367)) (lf 483375) (lf 8560262142083443769480) (lf 16040911055)) (node (node (lf 84023517546404981246148614) (lf 136349911810076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 106114751766697) (lf 12396644407632502292552) (lf 3187075)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (lf 95509714830349899919622172) (lf 68725718605909) (lf 3195179))) (node (node (node (lf 40133852209159) (lf 3162463) (lf 40133852209159) (lf 40133852209159)) (node (lf 30239724216359) (lf 16644923512) (lf 30239724216359) (lf 30239724216359)) (lf 112713432342661) (lf 57731273269289)) (node (node (lf 7674638256168252850312) (lf 85771570872336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234853) (lf 1695939) (lf 1007699)) (node (node (lf 7895918115861830975622) (lf 136350046027806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094074931) (lf 6241820741) (lf 3178765)) (node (node (lf 122606218043535) (lf 125357211287616) (lf 122606218043535) (lf 122606218043535)) (lf 9298023808194401632412) (lf 139103053766813) (lf 3391797))) (node (node (node (lf 110510650499205) (lf 3342691) (lf 110510650499205) (lf 110510650499205)) (lf 127005875364007) (lf 98531217785703672605851654) (lf 16712016041)) (node (node (lf 1946361861) (lf 10200834072) (lf 1946361861) (lf 1946361861)) (lf 4228259887) (lf 14832771277) (lf 2039929)) (node (node (lf 17044376608787) (lf 98967321215016) (lf 17044376608787) (lf 17044376608787)) (lf 12752183446) (lf 122060220711062) (lf 3375385)) (node (node (lf 53328528777241) (lf 15435874371) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372703) (lf 12913148743045081579550) (lf 3277119))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 87045020344130017658339344) (lf 16643981379) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911309471) (lf 14967038111)) (node (node (lf 110511187435657) (lf 3539301) (lf 110511187435657) (lf 110511187435657)) (lf 1035923583082487942) (lf 118210990497927) (lf 893035)) (node (node (lf 5704687641) (lf 10201096216) (lf 5704687641) (lf 5704687641)) (lf 7449468967) (lf 14832738445) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 109962437656616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228358203) (lf 119311441666201) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 14227955796) (lf 319523) (lf 319523)) (lf 106115691323553) (lf 13134568226422340206660)) (node (node (lf 918828892453732493) (lf 3285391) (lf 918828892453732493) (lf 918828892453732493)) (lf 128104984289417) (lf 12101532530700077006856) (lf 15906480301)) (node (node (lf 47830433718279) (lf 100066027552796) (lf 47830433718279) (lf 47830433718279)) (lf 35737416622121) (lf 16040714439) (lf 1949918)) (node (node (lf 6241394717) (lf 117659824472116) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 8255168603) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 125905692598437) (lf 16912449632) (lf 125905692598437) (lf 125905692598437)) (lf 55530505183301) (lf 130857454854342)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 1532077) (lf 876621) (lf 16040960177)) (node (node (lf 87421443301511) (lf 100066161770526) (lf 87421443301511) (lf 87421443301511)) (lf 12953460905) (lf 14027432081) (lf 3285391)) (node (node (lf 52231030431767) (lf 126456051843126) (lf 52231030431767) (lf 52231030431767)) (lf 103916399665309) (lf 53332555767837) (lf 3391789))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 8412670172895966150788) (lf 15638257893)) (node (node (lf 679955) (lf 9664225296) (lf 679955) (lf 679955)) (lf 12685025453) (lf 1053962173398220994) (lf 1666398938913718322)) (node (node (lf 88520954929289) (lf 12885426211) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 1540282755446358086) (lf 3260687)) (node (node (lf 1318945) (lf 138551351017536) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 995415378645057692) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 116561655005256) (lf 88521357631641) (lf 88521357631641)) (lf 12819292335) (lf 6510338141)) (node (node (lf 24740957921293) (lf 3506535) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663461) (lf 127008023044231) (lf 1941739)) (node (node (lf 5704687621) (lf 117657945423896) (lf 5704687621) (lf 5704687621)) (lf 91277957943850287122137102) (lf 6376005711) (lf 8389615709)) (node (node (lf 102815008792731) (lf 125355600674856) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 136903762026649) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 14362083414) (lf 29140078370853) (lf 29140078370853)) (lf 106115624304800) (lf 13134568226422339960868)) (node (node (lf 43432789811215) (lf 3359091) (lf 43432789811215) (lf 43432789811215)) (lf 1044928033423917192) (lf 128106595147913) (lf 1648378493627318350)) (node (node (lf 47832446984211) (lf 116558702215196) (lf 47832446984211) (lf 47832446984211)) (lf 35737416572945) (lf 16040714383) (lf 15973728446)) (node (node (lf 85837127663781805736280076) (lf 12080472116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 14832853147) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3539287) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 136354743648356) (lf 99517413499013) (lf 99517413499013)) (lf 55531042086981) (lf 130857387475110)) (node (node (lf 82209907356971112272592904) (lf 3391869) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1417261) (lf 745539) (lf 15906513073)) (node (node (lf 118207768879239) (lf 116558836432926) (lf 118207768879239) (lf 118207768879239)) (lf 3691421747) (lf 6107603027) (lf 3416479)) (node (node (lf 86441664369572614550798358) (lf 138550679928886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472885) (lf 68725718556749) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811120685952352403462) (lf 56630687899719) (lf 15638257833)) (node (node (lf 10335994003) (lf 9664462864) (lf 10335994003) (lf 10335994003)) (lf 15906218149) (lf 7315529805) (lf 2039989)) (node (node (lf 87971199107208) (lf 14362001443) (lf 87971199107208) (lf 87971199107208)) (lf 34638307581975) (lf 122610110881991) (lf 3522833)) (node (node (lf 53328528793629) (lf 14228676692) (lf 53328528793629) (lf 53328528793629)) (lf 34638307647519) (lf 53332690034719) (lf 3359035)))) (node (node (node (node (lf 106662426886276) (lf 3260743) (lf 106662426886276) (lf 106662426886276)) (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 1581121) (lf 6510321697)) (node (node (lf 86321394720901) (lf 3244397) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331929636) (lf 1646665) (lf 68726792429613)) (node (node (lf 1237015) (lf 10201423896) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 7449731143) (lf 68727731888189)) (node (node (lf 120409073885339) (lf 136350717116456) (lf 120409073885339) (lf 120409073885339)) (lf 12819341499) (lf 1117012018962530456) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 55528088969221) (lf 15772336214) (lf 55528088969221) (lf 55528088969221)) (lf 565315) (lf 13208364209916567371846)) (node (node (lf 9961593105864873598982) (lf 3252619) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483373) (lf 7969930299079227113608) (lf 16040911023)) (node (node (lf 47832446984199) (lf 126454307012636) (lf 47832446984199) (lf 47832446984199)) (lf 11879702697) (lf 53331750395977) (lf 8120967233)) (node (node (lf 990895282853224602) (lf 105565330604086) (lf 990895282853224602) (lf 990895282853224602)) (lf 68723570810909) (lf 53332555817045) (lf 3506473))) (node (node (node (lf 1122313) (lf 3244381) (lf 1122313) (lf 1122313)) (node (lf 1026919682362613892) (lf 136354877866086) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 97926681079912863791333380) (lf 57731273498665)) (node (node (lf 6493974569610265067656) (lf 3309953) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315267629) (lf 1679555) (lf 130857454665904)) (node (node (lf 118209782210711) (lf 126454441230366) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 6107586579) (lf 3490055)) (node (node (lf 88521357615255) (lf 116561118134336) (lf 88521357615255) (lf 88521357615255)) (lf 103915996946589) (lf 105181121517887267174711324) (lf 3277107))) (node (node (node (lf 92919001325703) (lf 3195235) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 56630151012359) (lf 15638241449)) (node (node (lf 3557007379) (lf 138548129792016) (lf 3557007379) (lf 3557007379)) (lf 8707709976289488437388) (lf 7315628109) (lf 1876181)) (node (node (lf 972865490711134344) (lf 1925155) (lf 972865490711134344) (lf 972865490711134344)) (lf 1396149973036613654) (lf 122060287959190) (lf 3211543)) (node (node (lf 35736342749201) (lf 1597536) (lf 35736342749201) (lf 35736342749201)) (lf 106115691405471) (lf 52232909938719) (lf 3326269)))) (node (node (node (node (lf 106501) (lf 3424585) (lf 106501) (lf 106501)) (node (lf 106113677893777) (lf 117661971955796) (lf 106113677893777) (lf 106113677893777)) (lf 4362575905) (lf 1876069)) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (lf 92919941079177) (lf 12101532530700077023300) (lf 15906676941)) (node (node (lf 17044108140551) (lf 86871887822876) (lf 17044108140551) (lf 17044108140551)) (lf 16040583343) (lf 14027448519) (lf 14020088513050138345532)) (node (node (lf 981886983952621714) (lf 12080144436) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 6376104027) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 15435874400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1614019) (lf 131407277777095)) (node (node (lf 927828394321764486) (lf 3449251) (lf 927828394321764486) (lf 927828394321764486)) (lf 876591) (lf 8560262142083443753096) (lf 16040911023)) (node (node (lf 84023517546408279781031942) (lf 138548935098396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879686313) (lf 12396576851988690042896) (lf 3195139)) (node (node (lf 52231030448159) (lf 116560447045686) (lf 52231030448159) (lf 52231030448159)) (lf 95509714830349899516968988) (lf 51133398294557) (lf 3244331))) (node (node (node (lf 40134925950983) (lf 3211615) (lf 40134925950983) (lf 40134925950983)) (node (lf 56628003282983) (lf 16912449643) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853765) (lf 66527500738633)) (node (node (lf 7674638256168252833928) (lf 86871082516496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009357) (lf 1794255) (lf 1007667)) (node (node (lf 1253401) (lf 138549069316126) (lf 1253401) (lf 1253401)) (lf 3557187621) (lf 1531274456545771588) (lf 3244301)) (node (node (lf 122608365592719) (lf 126456722931776) (lf 122608365592719) (lf 122608365592719)) (lf 9298010295745849426076) (lf 139103053717709) (lf 3473717))) (node (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427527) (lf 98531217821735768159698950) (lf 15638012073)) (node (node (lf 3557007385) (lf 92369177608216) (lf 3557007385) (lf 3557007385)) (lf 3288719375) (lf 15906513101) (lf 25233924200)) (node (node (lf 32437673631771) (lf 100066832859176) (lf 32437673631771) (lf 32437673631771)) (lf 12282282134) (lf 119311441764553) (lf 3408153)) (node (node (lf 35736342732817) (lf 15436636262) (lf 35736342732817) (lf 35736342732817)) (lf 12953575607) (lf 14967070935) (lf 3326271))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195205) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87046201075363972919820312) (lf 16644595832) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 12819325111) (lf 14966972575)) (node (node (lf 110512261177481) (lf 3359079) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981128999046) (lf 127007083520135) (lf 909419)) (node (node (lf 3557007365) (lf 13087473688) (lf 3557007365) (lf 3557007365)) (lf 4228243471) (lf 15906480269) (lf 8255135803)) (node (node (lf 10404369013426366930962) (lf 116559507521576) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124083) (lf 136903762043033) (lf 3162395))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 15772319828) (lf 417827) (lf 417827)) (lf 106115557105825) (lf 13134568226422340206628)) (node (node (lf 918828892453707908) (lf 3309935) (lf 918828892453707908) (lf 918828892453707908)) (lf 792726454291169416) (lf 114912455614661) (lf 139104127393965)) (node (node (lf 47832447000599) (lf 105563585773596) (lf 47832447000599) (lf 47832447000599)) (lf 26941189333009) (lf 13893165199) (lf 1949886)) (node (node (lf 4093878285) (lf 12080382004) (lf 4093878285) (lf 4093878285)) (lf 68723570860061) (lf 6376087579) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063557) (lf 126459138850916) (lf 99517145063557) (lf 99517145063557)) (lf 55531042054213) (lf 130857454854310)) (node (node (lf 44531361898505) (lf 3219847) (lf 44531361898505) (lf 44531361898505)) (lf 1925293) (lf 647235) (lf 16040927441)) (node (node (lf 100615985504407) (lf 105563719991326) (lf 100615985504407) (lf 100615985504407)) (lf 11879653521) (lf 14027399313) (lf 3293443)) (node (node (lf 52231030431759) (lf 12214689846) (lf 52231030431759) (lf 52231030431759)) (lf 139100906021021) (lf 68725987057741) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3342687) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137479) (lf 1630279) (lf 128108608659657)) (node (node (lf 1812127763) (lf 13087408144) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 1679437) (lf 2072825)) (node (node (lf 119307817394327) (lf 1597475) (lf 119307817394327) (lf 119307817394327)) (lf 34638307680295) (lf 1540282755446358038) (lf 3326223)) (node (node (lf 18144022470681) (lf 13422362691) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211743) (lf 1135028616763637916) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 88521357631633) (lf 117661166649416) (lf 88521357631633) (lf 88521357631633)) (lf 12819292319) (lf 6510338129)) (node (node (lf 42333143965709) (lf 3539303) (lf 42333143965709) (lf 42333143965709)) (lf 22542605918217) (lf 7896134315035445444742) (lf 1958123)) (node (node (lf 10182836931263069306884) (lf 10201333784) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 11879702695) (lf 7449747535) (lf 8389615677)) (node (node (lf 120407194837147) (lf 126455112319016) (lf 120407194837147) (lf 120407194837147)) (lf 3959840795) (lf 136903761928345) (lf 3359007))) (node (node (node (lf 882795696314450053) (lf 3342667) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 869299194305052832) (lf 1062977070777794724)) (node (node (lf 25840603750407) (lf 3391859) (lf 25840603750407) (lf 25840603750407)) (lf 1044931881915957384) (lf 119311039013061) (lf 1648378493627121710)) (node (node (lf 30238650327047) (lf 117658213859356) (lf 30238650327047) (lf 30238650327047)) (lf 11215908654132681343016) (lf 1712209) (lf 8389599329)) (node (node (lf 121506840682637) (lf 15772057652) (lf 121506840682637) (lf 121506840682637)) (lf 35738221912093) (lf 14967070875) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 55530505150469) (lf 1908841)) (node (node (lf 82209907429028706310520840) (lf 3416479) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3288703013) (lf 876635) (lf 130857723298000)) (node (node (lf 118209782161559) (lf 117658348077086) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 5704933395) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 12885450816) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115557073053) (lf 51132995575837) (lf 3244337))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100617059377319) (lf 47833655336967) (lf 136904835915945)) (node (node (lf 1946361875) (lf 125353990062096) (lf 1946361875) (lf 1946361875)) (lf 12684992653) (lf 6241755205) (lf 2072805)) (node (node (lf 972865490711134344) (lf 786467) (lf 972865490711134344) (lf 972865490711134344)) (lf 1396149973036711974) (lf 122610110881943) (lf 3178773)) (node (node (lf 18144022437905) (lf 14362001475) (lf 18144022437905) (lf 18144022437905)) (lf 11732417495893935570990) (lf 53332690001999) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 106113677910161) (lf 15772221512) (lf 106113677910161) (lf 106113677910161)) (lf 4362592317) (lf 12986944728738600452128)) (node (node (lf 112709673787525) (lf 3260781) (lf 112709673787525) (lf 112709673787525)) (lf 10920940888539839889416) (lf 44535120453701) (lf 13429720636300764741676)) (node (node (lf 17044108140563) (lf 15771828248) (lf 17044108140563) (lf 17044108140563)) (lf 11745419407) (lf 5302181903) (lf 8389501021)) (node (node (lf 120407194820755) (lf 138549740404776) (lf 120407194820755) (lf 120407194820755)) (lf 12685107355) (lf 1117012018962432152) (lf 3178785))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 581699) (lf 13208364209916567371814)) (node (node (lf 87420906365063) (lf 3375481) (lf 87420906365063) (lf 87420906365063)) (lf 876589) (lf 8560226109437932765320) (lf 1958095)) (node (node (lf 84022336846697872777953286) (lf 10469859356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783057) (lf 53331750395921) (lf 211114554818624)) (node (node (lf 990895282651873420) (lf 12214362166) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723570745373) (lf 68725987057755) (lf 3522857))) (node (node (node (lf 22541129293831) (lf 3277149) (lf 22541129293831) (lf 22541129293831)) (node (lf 1026919682631049348) (lf 138553901154406) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 117111747322053) (lf 66527500755017)) (node (node (lf 7674638247921714299016) (lf 3342721) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009381) (lf 1794253) (lf 129757943038128)) (node (node (lf 118209782145159) (lf 10604077086) (lf 118209782145159) (lf 118209782145159)) (lf 92484965266054652776169490) (lf 1744981) (lf 3178761)) (node (node (lf 122606352326807) (lf 117660629778496) (lf 122606352326807) (lf 122606352326807)) (lf 139100905971869) (lf 139103053766869) (lf 3309875))) (node (node (node (lf 110511187370119) (lf 3228003) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 56630687883271) (lf 128108474212521)) (node (node (lf 5704491027) (lf 85772107743256) (lf 5704491027) (lf 5704491027)) (lf 1433647) (lf 7315496973) (lf 1876149)) (node (node (lf 118757994471560) (lf 16643981347) (lf 118757994471560) (lf 118757994471560)) (lf 11437260579116744491030) (lf 118761685827734) (lf 3227927)) (node (node (lf 53328528793617) (lf 15301640259) (lf 53328528793617) (lf 53328528793617)) (lf 12953575611) (lf 52232641437727) (lf 3211583)))) (node (node (node (node (lf 303109) (lf 3457353) (lf 303109) (lf 303109)) (node (lf 106113677861009) (lf 14227865684) (lf 106113677861009) (lf 106113677861009)) (lf 11806208975238779502624) (lf 59930162520133)) (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402149) (lf 12101424440460528091144) (lf 15906676909)) (node (node (lf 30238650343447) (lf 10469269532) (lf 30238650343447) (lf 30238650343447)) (lf 16040452239) (lf 14966989007) (lf 16980484317)) (node (node (lf 4093878299) (lf 13087703092) (lf 4093878299) (lf 4093878299)) (lf 35738222026805) (lf 8255152219) (lf 3227941))) (node (node (node (lf 79187223900077411688054791) (lf 3473749) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88255274414894044026257412) (lf 876640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1630403) (lf 131407277777063)) (node (node (lf 927837190414786694) (lf 3473785) (lf 927837190414786694) (lf 927837190414786694)) (lf 876603) (lf 647245) (lf 16040714415)) (node (node (lf 87421443301523) (lf 10603487262) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 12396644407632502292496) (lf 3227907)) (node (node (lf 34636696870935) (lf 117659958689846) (lf 34636696870935) (lf 34636696870935)) (lf 106115557187765) (lf 68725718605853) (lf 3260715))) (node (node (node (lf 13745036271621) (lf 3244383) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239321546759) (lf 16913358972) (lf 30239321546759) (lf 30239321546759)) (lf 125907571875973) (lf 66527500738601)) (node (node (lf 188435) (lf 98965710602256) (lf 188435) (lf 188435)) (lf 7315365933) (lf 1925327) (lf 811091)) (node (node (lf 2214797335) (lf 11274616867) (lf 2214797335) (lf 2214797335)) (lf 4094074917) (lf 120960776315076) (lf 3162383)) (node (node (lf 7010483411371519295630) (lf 12885778496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1564735) (lf 121510330736797) (lf 3506485))) (node (node (node (lf 110511187370117) (lf 3391845) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298439) (lf 118211393167559) (lf 136904835670185)) (node (node (lf 5704491033) (lf 98966247473176) (lf 5704491033) (lf 5704491033)) (lf 7449485359) (lf 14027432077) (lf 16712016089)) (node (node (lf 50029859676187) (lf 105564391079976) (lf 50029859676187) (lf 50029859676187)) (lf 104465886920854) (lf 136903762043093) (lf 3424537)) (node (node (lf 53328528777233) (lf 876611) (lf 53328528777233) (lf 53328528777233)) (lf 106115691307167) (lf 122610245099679) (lf 3350935))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 16912449603) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 12819325087) (lf 1004422578034032798)) (node (node (lf 110512261243017) (lf 3408231) (lf 110512261243017) (lf 110512261243017)) (lf 1035927981531652230) (lf 127008023109831) (lf 876643)) (node (node (lf 5704491013) (lf 109961363914776) (lf 5704491013) (lf 5704491013)) (lf 7449600047) (lf 1695823) (lf 13946297033705294348346)) (node (node (lf 10404369013426501148690) (lf 117659019165736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254890043) (lf 136903762026697) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 811043) (lf 136353669906516) (lf 811043) (lf 811043)) (lf 869299194305052832) (lf 13134550210374361710628)) (node (node (lf 17043571204103) (lf 3342703) (lf 17043571204103) (lf 17043571204103)) (lf 1044931881915957412) (lf 119310502125765) (lf 9298226494919463764140)) (node (node (lf 30238650327059) (lf 10469531676) (lf 30238650327059) (lf 30238650327059)) (lf 35737416605737) (lf 16040845519) (lf 1818814)) (node (node (lf 6241361933) (lf 125356405981236) (lf 6241361933) (lf 6241361933)) (lf 35738221977645) (lf 104576584825608357357961242) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 15301697636) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692805) (lf 127558852591782)) (node (node (lf 26940249612297) (lf 3309947) (lf 26940249612297) (lf 26940249612297)) (lf 1532079) (lf 745551) (lf 16040927409)) (node (node (lf 118208171548823) (lf 10603749406) (lf 118208171548823) (lf 118208171548823)) (lf 12953460881) (lf 941365585509941392) (lf 3326211)) (node (node (lf 86440483642843358226989070) (lf 15772074038) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115557138605) (lf 53332555702301) (lf 3522863))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (lf 88858040197222780681601030) (lf 47834058006599) (lf 16712016103)) (node (node (lf 3422740499) (lf 116557896908816) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 5436448837) (lf 2040037)) (node (node (lf 119307280507017) (lf 13422362659) (lf 119307280507017) (lf 119307280507017)) (lf 34638307680279) (lf 1540278906820018198) (lf 3457297)) (node (node (lf 18144022470673) (lf 13423370312) (lf 18144022470673) (lf 18144022470673)) (lf 35738356146207) (lf 1826911) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 106113677910173) (lf 13422559304) (lf 106113677910173) (lf 106113677910173)) (lf 12819226783) (lf 6510338081)) (node (node (lf 9887797121270329483268) (lf 3178861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663433) (lf 8486430125394151096454) (lf 1941613)) (node (node (lf 10182981046451145162756) (lf 125354526933016) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 12819243183) (lf 5436465167) (lf 68727732019293)) (node (node (lf 102814874558611) (lf 11275165736) (lf 102814874558611) (lf 102814874558611)) (lf 8254873627) (lf 1117012018962530504) (lf 3408159))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 29139809902597) (lf 126458199326806) (lf 29139809902597) (lf 29139809902597)) (lf 106115624206496) (lf 1892455)) (node (node (lf 43432789794823) (lf 3506547) (lf 43432789794823) (lf 43432789794823)) (lf 1044931881915941000) (lf 119311039013001) (lf 1958119)) (node (node (lf 47830836371463) (lf 10469769244) (lf 47830836371463) (lf 47830836371463)) (lf 11215908654132681342992) (lf 53331750412361) (lf 8389599297)) (node (node (lf 846764701413228684) (lf 136351522422836) (lf 846764701413228684) (lf 846764701413228684)) (lf 33538661785629) (lf 122060556427418) (lf 3408169))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 15435915366) (lf 125906229436549) (lf 125906229436549)) (lf 55531042021381) (lf 66527500755045)) (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094042157) (lf 12175328519692063703106) (lf 130857723297968)) (node (node (lf 118209782145171) (lf 10603986974) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 6107619411) (lf 3547567)) (node (node (lf 86441664369572614550765582) (lf 13087801408) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472877) (lf 68725718556701) (lf 3260721))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (lf 96218610196615) (lf 56629748359175) (lf 16712016101)) (node (node (lf 3556974611) (lf 15771762704) (lf 3556974611) (lf 3556974611)) (lf 15906349229) (lf 7315497029) (lf 2072789)) (node (node (lf 118757994471574) (lf 15301640227) (lf 118757994471574) (lf 118757994471574)) (lf 1396149973036711958) (lf 122609976533143) (lf 3227925)) (node (node (lf 35736342749209) (lf 14362894422) (lf 35736342749209) (lf 35736342749209)) (lf 11732417495893935505438) (lf 53332690001951) (lf 3178813)))) (node (node (node (node (lf 73733) (lf 3375433) (lf 73733) (lf 73733)) (node (lf 88521223381137) (lf 136352864600136) (lf 88521223381137) (lf 88521223381137)) (lf 4362592305) (lf 6913040483)) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929608) (lf 40136939708425) (lf 13429788191944845393964)) (node (node (lf 30238247673875) (lf 136349643374616) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 7449862223) (lf 8389500989)) (node (node (lf 981871590655615122) (lf 100067638165556) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 1117012018828214424) (lf 3244321))) (node (node (node (lf 2617434119) (lf 3342673) (lf 2617434119) (lf 2617434119)) (node (lf 55528894275589) (lf 138552827412566) (lf 55528894275589) (lf 55528894275589)) (lf 680003) (lf 13208337187768711561254)) (node (node (lf 96217938927759) (lf 3408249) (lf 96217938927759) (lf 96217938927759)) (lf 385059) (lf 8560262138234951729288) (lf 1958063)) (node (node (lf 84023517438318590189256710) (lf 15771861020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460911) (lf 53331750363153) (lf 3162371)) (node (node (lf 990895282853224588) (lf 13087719478) (lf 990895282853224588) (lf 990895282853224588)) (lf 95507501207548606221221916) (lf 53332555816989) (lf 3162411))) (node (node (node (lf 22541666164743) (lf 3342685) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368103) (lf 16643981419) (lf 1368103) (lf 1368103)) (lf 125907840344261) (lf 66527500754985)) (node (node (lf 7674638256168252850316) (lf 83572547584016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3020201997) (lf 1925325) (lf 1007715)) (node (node (lf 6715326495144419672198) (lf 15771877406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 6241820755) (lf 3211529)) (node (node (lf 105014031999119) (lf 12885688384) (lf 105014031999119) (lf 105014031999119)) (lf 139100905906333) (lf 121510733455517) (lf 3375413))) (node (node (node (lf 110512261111943) (lf 3309923) (lf 110512261111943) (lf 110512261111943)) (lf 127004935774343) (lf 98530627489893313900199942) (lf 16712016073)) (node (node (lf 5704687635) (lf 86871619387416) (lf 5704687635) (lf 5704687635)) (lf 3288719399) (lf 14027432133) (lf 1745077)) (node (node (lf 1269787) (lf 16912449571) (lf 1269787) (lf 1269787)) (lf 12752183462) (lf 999917878962077846) (lf 3277079)) (node (node (lf 53330676293663) (lf 15302418532) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 12913153249393756454942) (lf 3244351)))) (node (node (node (node (lf 565253) (lf 3490121) (lf 565253) (lf 565253)) (node (lf 725166411895472272) (lf 125358553464916) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115691421873) (lf 55531981545509)) (node (node (lf 918820095555379332) (lf 3244399) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318121808009) (lf 12101532526851584983048) (lf 16980484301)) (node (node (lf 47830836387863) (lf 92369446043676) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715618958) (lf 16040730831) (lf 139104060407996)) (node (node (lf 6241361947) (lf 109963242962996) (lf 6241361947) (lf 6241361947)) (lf 35738222026781) (lf 6241869851) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 99517413531813) (lf 1925216) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 128108608413863)) (node (node (lf 927837191354318991) (lf 3506553) (lf 927837191354318991) (lf 927837191354318991)) (lf 10994736881380318609442) (lf 630851) (lf 16040960233)) (node (node (lf 100615582834835) (lf 92369580261406) (lf 100615582834835) (lf 100615582834835)) (lf 12953460909) (lf 14027448521) (lf 3252619)) (node (node (lf 34636696838159) (lf 12214599734) (lf 34636696838159) (lf 34636696838159)) (lf 106115557187741) (lf 53332555767885) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 3277151) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540153895) (lf 138555109113976) (lf 56628540153895) (lf 56628540153895)) (lf 117111747289221) (lf 57731139051561)) (node (node (lf 221203) (lf 100065222246416) (lf 221203) (lf 221203)) (lf 90673421238059478307602444) (lf 1794243) (lf 811059)) (node (node (lf 1677910025) (lf 12080021539) (lf 1677910025) (lf 1677910025)) (lf 1387141674136125476) (lf 1761367) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 15772155968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 139103053717661) (lf 3522869))) (node (node (node (lf 110512261111941) (lf 3457381) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704134) (lf 127007486189767) (lf 9150634525732254580904)) (node (node (lf 3556974597) (lf 100065759117336) (lf 3556974597) (lf 3556974597)) (lf 4228243495) (lf 15906480325) (lf 16712007896)) (node (node (lf 50029859659795) (lf 11274838056) (lf 50029859659795) (lf 50029859659795)) (lf 104465886920854) (lf 119311441764505) (lf 3473689)) (node (node (lf 53328528744465) (lf 1925187) (lf 53328528744465) (lf 53328528744465)) (lf 12953575599) (lf 14967070879) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158a383c6890e0d 0x17b42b14a6188d6 0x15242b24a6388e2 0xfd41ff82c894cb) (w 0x29a6466887c94cf 0x1de43a888430ad1 0x29b62f78a6b82c2 0x15c2537c5ef0ad1)) (q (w 0x233c4214a718c02 0xdc253ac81714e7 0x1f8253bc6370dbe 0x29ee3bc8a79919e) (w 0xdfa465c8cd1195 0xb242058725062e 0x29f638f83c507ae 0x159253fca730ef1))) (q (q (w 0xd2c1b74a818dc2 0x15ca542c1311507 0x4c42b34a87828e 0x29be08f8a6e9513) (w 0x26c23d4c8a30f51 0x1a644d34a8b8dca 0x1bc452f4a8d9362 0xb22548c6eb151f)) (q (w 0x5ca1f9c3f307fa 0x185c31943fd8426 0x162c2c68a0a9527 0x285c2c48a26952b) (w 0x161c4844a97952a 0x2a5e54b8917120e 0x2434520858d141d 0x210c46788389533)))) (q (q (q (w 0x2a7635b831e9537 0x225254fc8c51049 0x253a44ac8551146 0x10040ee4aa18426) (w 0x1d4445586e29547 0x283c2c48a1c9157 0x283c2c18a2a954b 0x2aa62418050954f)) (q (w 0x180c555c4010e4d 0x22244548846955b 0x2ac653c87d6955f 0xfec559c6af0e49) (w 0x2ade4a18953156b 0x1bfa55cc40d06f9 0x1b743134abb8cfa 0x2afe2068378957b))) (q (q (w 0x2762560c8cd1075 0x19d64be89d10cea 0x61a436c86f10d9 0x2afc4d94ac38572) (w 0x2b1e2408574958b 0x1d8a551c2131545 0x193c51c47438e86 0x2b2610c891a8ec7)) (q (w 0x77209ac7730269 0x19dc37f41dd8416 0x2b3619c82c89597 0x2b3e4cf858d135d) (w 0xdb2568ca2514cd 0x1572569c3050602 0xd0c2184ad588aa 0x2b663f0836c95af))))) (q (q (q (q (w 0x1c7a56dc6eb1515 0x1bbc5134add8d32 0x2682570c6e515bf 0x20aa571c6f10dde) (w 0xafc26787bf10c6 0x1a3435b82c895cb 0x2ba637289ae95cf 0xd0c2144aeb8de2)) (q (w 0x2bbe241801295db 0x1b3a578c23f06c1 0x10ba579c6990d6e 0x1f0257ac2130802) (w 0x22da3e0c2bf0e92 0x24ea57bc7d9119a 0x1b7c3134af98de2 0x2a1e3018a8695f7))) (q (q (w 0x12e23bac8b30ee9 0xb2257ec4b709ee 0x23343ec4aff85c2 0x281650280129603) (w 0x2c0e2f0869f0e3d 0x2c162c1858d1469 0x2c1450b85851419 0x21fc454883c941b)) (q (w 0x2c1e20282c8960b 0x20fa584c6ff122d 0x170448c483f90de 0x2bbe21e8aee9617) (w 0x275a586c343055d 0x82c4a74b0f8432 0x2c4e347871e9623 0x221245cc8bb1171)))) (q (q (q (w 0x2c5e43d8b15919e 0x1efc15f4b198c6e 0x2c6e0c885ae8f7f 0xaba58ec33b055d) (w 0x10ba58fc339047e 0xcec36a4b218686 0xbac3674b238d42 0x2c9e33d82af164b)) (q (w 0x2ca633d83430559 0x2cae10c83d10861 0x1eba56ac5dd15a9 0x1f6614987d9119a) (w 0x2cb622a85410975 0x1cf240dc8bb1035 0x143dd8b2f9166 0x1459788269663))) (q (q (w 0x8414a4b2f899e 0x2cd61a5835e9667 0x206259bc8b3104d 0x16ba59cc83b119a) (w 0xdb259dc18d0bb2 0xf5c1644b3d8696 0x8c43134b3f878a 0x1d1e3a487469683)) (q (w 0x21f42ad86dd0c45 0x21223a4c74b1076 0x20ee3f3874b90de 0x1b3a43ec2310525) (w 0x197c3134b438d1e 0xfc42154b458462 0x15ac254848c968f 0x299c19f86d31612)))))) (q (q (q (q (q (w 0x13c21e87311202 0x1c8c3928521122a 0x2464320863f0df2 0x1f9c1b94b098dca) (w 0x4942b188490e9a 0x179c23289a30a92 0x15ac37f474d87ba 0x95c37589970e9a)) (q (w 0x11144e8474d8c7e 0x40c3a64b4993b2 0x2d2e2a485628e9b 0x2c24320874d0e49) (w 0x1b323a6c6410e46 0xb943664b098d46 0x2d3e1648b4d8da6 0x164430384a909c2))) (q (q (w 0x14842b58405081a 0x9e437f87230e4a 0x190431f85550e9a 0x1bfc2b587228e9b) (w 0x1b345a686a696a3 0x1bfc37384a9169b 0x181c24684d509c2 0x13c21e87230a42)) (q (w 0xb2458484e296a7 0x1bfc37484a9144a 0x1c8c29085ff091a 0x10f41898b53080e) (w 0x1c942af8709009e 0x2c263a686410c7e 0x2d445a9c6e91435 0x190431f874d1612)))) (q (q (q (w 0x2d5641d83709613 0x2d5e092834b0ad2 0x29b25acc51b0da5 0x21bc40f4a6d823e) (w 0x1e0a5aec7b316b7 0xf341f947838e9e 0x2d7e1078431085e 0x24825b0c4450ab5)) (q (w 0x1cf40024b6381fa 0x1d4456c473d8e7e 0xc4c18684288e7f 0x2d962a386cc95b3) (w 0x1a9a5b3c52d0d99 0x2da636786d309f6 0x77a5b5c65f093d 0x18c0b04b6d8316))) (q (q (w 0x2dae0348b6a96df 0x2dc64cf8445134d 0x26e25b9c7c1114d 0x1ed25bac9c1088a) (w 0x1d3c3f447b58e9e 0x1d3e3a787de8fd3 0xafa3efcb31057d 0x1b7c1b647bb8f76)) (q (w 0x2dde034849e9663 0xb22413c827099d 0xf0c1644b79877a 0x277c49283c387a6) (w 0x2df6534881896f7 0x1eba5bfcb5b0935 0x22a440e4b8194d2 0x2d8a5c1c77f103b))))) (q (q (q (q (w 0x7e44924b638206 0x29ec0b04b858402 0x2e262df855a970f 0x1cde39c87370009) (w 0x1b9c56d82311499 0x1ec645487b08e73 0x179c3944b8b8efe 0x2e3e5aa8566971b)) (q (w 0x5825c8c3fb0e49 0x8542134b938242 0x29b60f88a6c972b 0x250a3bec8bb0ef9) (w 0xd2c1b848bb823e 0x2e660348160972f 0xa52584cb091451 0xdc25cdc2310cbe))) (q (q (w 0x2c223a8c7510fc2 0x35a3a6c6e50e9a 0x230c3c24b09812e 0x2e765c181608f0b) (w 0x25f25cfc0691735 0x1d325d0c9b304ea 0x233c40b474d8dd2 0x123429087229747)) (q (w 0x13c21e86ff0b0a 0x2e963a686410c7e 0x18fc3a6858d0dfd 0x233c3d6474d974a) (w 0x1bfa3f0c7e1174b 0xf9459e4ba78b0a 0x2eae029816a9753 0x17e42678a9f10b5)))) (q (q (q (w 0xdd441d8566953f 0x2eb640b849a9077 0x252a5bcc3c716f1 0x10145a74baf8262) (w 0x26fa5a7ca3f0626 0x28ac4d28b4f16ae 0x123424984a91532 0x1c9439185e70a42)) (q (w 0x95c37f8b510dd6 0x13c21e84650df2 0x18fe3a686410c7e 0x21ea5a7c7b50525) (w 0x5141bc4b51919e 0x1b4c27d86ce9763 0x2ed617082509767 0x2ede2b386dd0c65))) (q (q (w 0x5625dcc337085d 0x128a5ddc009000e 0x53c5024b399672 0xf2c52e8b78977b) (w 0x2f06437888a977f 0x2f0e3748b631341 0x2f161df83cd0591 0x25125e3c33f0861)) (q (w 0x23144024ac5958a 0x2f265578566900b 0x2f0440f4bcb8c72 0x44c08f8ac4903f) (w 0x134027837a958b 0x2f3636e86369783 0x127a5e7c6670dfd 0xc4c1414bd194ea))))))) (q (q (q (q (q (q (w 0x15d41bd83791782 0x222c31b4bd3829a 0x212642486df10de 0x10bc21883f71789) (w 0xb245e28b4697ab 0x2f5e5ea833f066e 0x20ee2b388491075 0x2852424c3c7178d)) (q (w 0x2c143114bc78cee 0x10c419f83f2960b 0x22a44444bd98856 0x2e965d288849113) (w 0xde418681490505 0x1f40ba4bdb86ee 0x29c05487de97bb 0x72c0e7817b02f2))) (q (q (w 0x1194325417983ce 0x2f86354872297bf 0xfec392863d06ed 0x2f8e089837a8c7b) (w 0x22a443f4be584ae 0x2f9e2d8855c90ff 0xde25f4c30d085d 0x2f342b34beb8226)) (q (w 0x15a453988b497db 0x2fc61f882c897df 0xdda5f9c18b0731 0x8c1b04bf587f6) (w 0x2fe60c581b297ef 0x159c3138b511085 0x210e30b846b088a 0x191a57fc30f15fd)))) (q (q (q (w 0x299c5dc4b51808a 0x2fee357864a9773 0x125fec6af0e45 0x19c25147478e8e) (w 0xfdc5f4837697ff 0x300605a80d897d3 0xddc35b86af0505 0x102c5834c038e4a)) (q (w 0x30163548724960f 0x1c94603c31706ed 0x185c31a4c098816 0x1ffe40087fe9817) (w 0xde2606c30d06f9 0x185c31b4c0f960e 0xde2609c46b1823 0x2e8c24f4c1587f6))) (q (q (w 0x22166098445110a 0x2e8e1e783c10591 0xf6e16082c707b5 0x30361fb8c0d085d) (w 0x2e8a60bca750941 0x20043c94c19866e 0x306e1ee87268f27 0x201a60ec6db06de)) (q (w 0x2cde22984cf166e 0x272a60fc145157d 0x1c9a610c95b0262 0x270a611c2c9080e) (w 0x2932612c9530262 0x942613ca19088a 0x1242013c02705d2 0x10f424742e9887a))))) (q (q (q (q (w 0x123621e848c891f 0x1182231c43b08c5 0x1a2c35344618876 0x1a9e37287388923) (w 0x1a5234bc6830d2d 0x88c13346958d06 0x9ae111826a84cf 0xd52134c22304d1)) (q (w 0x10cc2294355844a 0x11de21a847688a7 0x11e223dc43508f5 0x88411c4479886a) (w 0x1ab634286ac8473 0x1aaa228c43308a1 0x1a1c30c46ab8d0a 0x8ee110823a8c33))) (q (q (w 0x304a11ec2210479 0xcec59347398ca2 0x2b160928ac4964f 0x125e1c6eb1785) (w 0x1cec00247458e8a 0x163a080048e77 0xafa01ec7530079 0x1ee415f47418f6e)) (q (w 0xafe3de82be8ea7 0xb7a3dbc7c305bd 0x1f1c18542df8f8a 0x1ee63e983548617) (w 0xe421aac7d506a9 0x1fb41c847bd8fd6 0x1f0e41184ce8723 0x133a3e2c825099d)))) (q (q (q (w 0x20ac26747c79052 0x133e41684ce8fa7 0x169a3eac84d0b4d 0x21442d347eb909e) (w 0x1fb643a86188b4f 0x1862411c8790c31 0x21dc30c482590e6 0x20a645686e28c33)) (q (w 0x1b8a415c8b10dc5 0x232438346e3915e 0x1c1e4638706905b 0x1ef23c6c8cf0f19) (w 0x233c3ea47bd919e 0x1ede46687b68fab 0x20a23f5c8cd0fd5 0x22a43b34829919a))) (q (q (w 0x1da643787688ecf 0x1e423c0c86f0f01 0x21bc01e479190de 0x169e43785a6807b) (w 0x1daa3c5c8010f15 0x200416f476b9002 0xc2e400830a85bf 0x1e8a3aec8c30eb9)) (q (w 0x230c40647a39186 0x203646188589003 0x1d02426c8c31135 0x230c3e147419186) (w 0x1e6e462879a8f87 0x1cea427c8c51121 0x23143a9473b918a 0x1f1646287c48ea7)))))) (q (q (q (q (q (w 0x1dba412c8c51049 0x22cc3ce476f9166 0x1e9e45987a68f3b 0x2042403c8b3100d) (w 0x22cc3f648119166 0x214645188a08fdb 0x204a3e7c8a30f9d 0x228c00248139146)) (q (w 0xafe45182be800b 0x20223e3c8a30f8d 0x218c41a480990c6 0x21664318860906b) (w 0x1f4a3a2c8630e89 0x1ff43fd47d390c6 0x1d963fe87648ff7 0x1e223d0c7fd0f41))) (q (q (w 0x1ff43f947898ffa 0x1f463fe87d08fe7 0x4a3feca010025 0x10ec00944d989b2) (w 0x21864b280128877 0x4a21ec43d0025 0x137c00944d389a6 0x218e4c0801289bf)) (q (w 0x4a437c9f70025 0x27ac009487393ce 0x21de4e7801290eb 0x4a43cca090025) (w 0x26dc009489193de 0x22864fd80129137 0x4a451c9050025 0x267400948a993e6)))) (q (q (q (w 0x4e4728012915b 0x138a008c01109c5 0x3c271400b8016 0x138e1138822801f) (w 0x209230cc2270c31 0x89c3f64823844e 0x209632888428fdb 0xd7a421c2310c55)) (q (w 0x2c04534823115f6 0x3c0088a04915f 0x10ea458ca590016 0x2812459c149027e) (w 0xdba461c149027e 0x191a462c3e50262 0x1fa41b748c784ea 0xb4c2778ae49193))) (q (q (w 0x233631286270d06 0x19ac467c6af0d9d 0x1c9c18d841091cb 0x11b439e49058e46) (w 0x25962b285690aa2 0x26062fa85f30fa5 0x524459843d096d 0x196c50c48b3827e)) (q (w 0x101457f499d949a 0x19ac15682ab06ee 0xffc217440584ea 0x273e5d18c19136f) (w 0x10ac19a833d17e1 0x273c21549e78862 0x27ae0898574939f 0x6da4f7c80308a1))))) (q (q (q (q (w 0x2cba4f9c361004e 0x189a4fbc54d0a96 0x156c36e83610452 0x1f7a4fdcac114d2) (w 0xb2212dc25b04c2 0x1cf219ec33d066a 0x3940c14a01822e 0x60e12f8c0a81cb)) (q (w 0x1c8a504c117165d 0x1f7a57dc6a90bce 0x8841494bf186a2 0x17f459d4c138446) (w 0x296419e88f08bfb 0x254410a88ec9677 0x4ec002877691db 0x3c409087469833))) (q (q (w 0x1d1a614c1610202 0x3c4614805f00ae 0x30ae1a9836e9853 0xfe41bc4c2d822e) (w 0x156a618c153185f 0x180c3934c338b66 0x2c4e2d88b12986b 0x30de1fd84011285)) (q (w 0xdba61cc5fb1161 0x18744554c3b8dc2 0x30fe0028770987b 0x1142052c5010149) (w 0x310631186250466 0x836470820d1249 0x29c2621c25f0c6d 0x4443b4c4588fa)))) (q (q (q (w 0x128a623c00b001e 0xdc2624c069088a 0x1e406d4c4b84ba 0x1c460040798126) (w 0x3006200842c80e3 0x248a626c09701a5 0x2e160fc8b851862 0x15e2627c3f9084d)) (q (w 0x2d418a82830c82 0x10341bf81e10e56 0x58205ac1530c06 0x25ba18ac0570236) (w 0x190611082270c4a 0xdba500c1211401 0x2e1448d4c51823a 0x24ea5c2c1f903e2))) (q (q (w 0x31561e48c5381fa 0xe0c1f782bf0ff1 0x315e30b826a857f 0x118262cc3dd0859) (w 0x1792230c5010052 0x5545de45018b52 0x10dc219855a8bcb 0xad415d832e977b)) (q (w 0x316e08d8b2e856b 0xa5262eca670e4d 0x1e0c02b8161006e 0x1a845334c5f8f6a) (w 0x318e206872698c3 0x3002632cc3112b5 0x213c3e54c67841e 0x13ac634c32f0d2e)))))))) (q (q (q (q (q (q (q (w 0x223c34b4c6b85a6 0xb4c2758c6d8f86 0x17c14a4c6f8d06 0xcbc22882f718e3) (w 0x226444b87d11012 0xb4c31084ef0d2e 0x31b63418c6c98e7 0x31b263ac3f30859)) (q (w 0x8a414a4c7785a6 0x25c19782f305ee 0x1f2263cc3210596 0x18aa63dc32f0e82) (w 0x1f0c4174c7d803e 0x1f1421c8c4098ff 0x201629d8831100a 0x18ac36f828b06d9))) (q (q (w 0x29a446087e90c46 0xb4c34b4c81916e 0x11443a3880a9907 0x15ca642c433003e) (w 0x2ff44e14c878af6 0x58414783709913 0x31f2645c7830fd2 0x48439d8c7d8466)) (q (w 0x10cc5b54c8d822e 0x1f3c15a4b6b886a 0xad62fc8a9f10be 0x276a647c6870c49) (w 0x1c8c35486af0306 0x324e1fd87269923 0x2a7a64ac6df0c6d 0xf242134a9f98b6)))) (q (q (q (w 0xbdc1b94c5b986e 0xbe41b64c9785f2 0x88c11082949933 0x152c5b0853a9937) (w 0x1a442258748993b 0x328610a8c00993f 0x45408d82330e79 0x14ec0348161052a)) (q (w 0x328e3e18827105e 0x189a61fcc3f0221 0x251262bc29518ae 0x30c455b4ca58c06) (w 0x238410680b49863 0x2d66448c31128a 0x3064106c0390c6d 0xa44145816101e2))) (q (q (w 0x29a458a81010c4a 0x1bec30b88b7116a 0x2ef407e8289016a 0x213c6418781107e) (w 0x318c4a240b58f96 0x32a66448c31194f 0x2d425e84c10bf1 0x1bec45f87c9101a)) (q (w 0xbdc60540b58bce 0x2d41978cab85fa 0x32a437d88b5162a 0x48464540b58bce) (w 0x31ec3e583510e76 0x1bc44ad4cad865e 0x22d458a8c911556 0x179c05a8caf8df6))))) (q (q (q (q (w 0x189443f88bc816b 0x3172658c6170df6 0x2c546488aab12ae 0x32c465486fb116a) (w 0x32ce16582d3059a 0x2d44b18aab1279 0x1cea05ac5e71966 0x24f619787cb01e2)) (q (w 0x27ec62ac3cb18a9 0x31e45834cb3916e 0x24945bd82910e4e 0x189c4ef88e101fa) (w 0x1d2436e868f1966 0x133c3e5844b0ab6 0x322407887470e76 0xbd417e82f71816))) (q (q (w 0x2c5453487b5127a 0x2b045de8101116a 0x23043c18315116e 0x277464989c4927b) (w 0x2dec49e86fa96f7 0x112c0788b2e927b 0x40418a8bbd0ab6 0x230445b87831582)) (q (w 0x32ce5df836098f3 0x233249ec5e71279 0x2ef41488c790576 0x58436f86e106a2) (w 0x1e0c6458ac114d2 0x47437d88c1116e 0x10dc36e88cc8577 0x1bec45b8c7914d2)))) (q (q (q (w 0x24f415982b1059a 0xaee2f382bb16f6 0x32c249ec6f112ed 0x13046058c830516) (w 0x2c5465585f90d5a 0x18ca63cc6fb116a 0x31e42888cb58a2e 0x213c406884d18f3)) (q (w 0x32ac19787cb0f92 0x185c37d88b5162a 0x8cc2268626901b 0x17e442e82b50e7a) (w 0x21366418c80856b 0x1b7c15a8433097e 0x30b41b9836d0242 0x1f3c19782f905ee))) (q (q (w 0x17e442d885f109e 0x22dc53488c10fd2 0x322c6418c8c856b 0x31ec3e58351109e) (w 0x1f3e26084cb065e 0x11ec64184a11881 0x1d1c40588151132 0x31ca620c2910466)) (q (w 0x1894313829500d2 0x48436f8c41191b 0xbdc616837306da 0x23043da87e905f2) (w 0x22fc5ad88b714d2 0x13343e74c418df6 0xad426584c11882 0x22dc53488c1101a)))))) (q (q (q (q (q (w 0x128464242b58df6 0x1cec119805f0c56 0x322c6418121022e 0x31ec3e58351109e) (w 0x226442647cf865e 0x8cc2508747190a 0x30b445f8b5b0522 0x1b7c64688c10fd2)) (q (w 0xbdc1b9836d0242 0x132428887cf05f2 0x2d6c15a84bd098a 0x22fc3f487b514d2) (w 0x32a437d88c1116e 0xad62f3893d101a 0x30fa3e7c06908a1 0x7c2d2880d8356))) (q (q (w 0x21340c3880c909b 0x45c00f873d0f0e 0x18ac36f84391916 0x1e2c62f8a690c4a) (w 0x32a437d88c1116e 0xb4416682cf1962 0x2d415a82b305a6 0x2d62f3893d06ae)) (q (w 0x8cc0b080dd0e8d 0x7c3e741878522 0xbdc0c3862b052a 0x133c40387d1065e) (w 0x278a15acc6d104e 0xbd465942d18de2 0x37439e87cd065e 0x8a4148823302c2)))) (q (q (q (w 0xf2c1e4893a8f9f 0x71c1ee84290fa3 0x1d7406f80ed0162 0xcbc3e587c90e76) (w 0x32223aec93d0642 0x1d74655880d9926 0x1d7618a816100be 0x1e8c02f844d18ad)) (q (w 0xcbc3e587c90e76 0x32ac60a8c88889b 0x1d740898115089a 0x2c5418a82b50f9e) (w 0x1e0c3da879314d2 0x1bec46088b7116a 0x10a215acb7b127a 0x324c4da444d87f6))) (q (q (w 0xb34658880c8ebb 0xb443ae82b505a6 0x189c6398624856b 0x58436f80690522) (w 0x1e0c3da8c8b14d2 0x47437d88c1116e 0x17ac2f882bb056a 0x24f4306860f016a)) (q (w 0x2d6399872d0bce 0x31e215ac0370419 0x1dd4427885110ba 0xad409d87730eee) (w 0x1e0c58a816101ba 0x185c37d88c1116a 0x32a15dc5e71952 0x2cc26087758122))))) (q (q (q (q (w 0x14643ba480d8bf2 0x1d6c3b0880d097a 0x3f4614873d10ca 0x45c0908101177a) (w 0x32a3bac06302c2 0x1cec3a1801b0166 0xe423a1c85b10be 0xd4406581a51836)) (q (w 0x30fc3b087bb0166 0x22e419485e70e7a 0x17e42d185a5099a 0x1bec460876b0e86) (w 0x1d9444c45a5864a 0x18ac06586970166 0x1694119801f0036 0xca43a185f90982))) (q (q (w 0x29a4460876b064a 0x281a2d2c6fb116e 0x306c64045f98de2 0x6c39e88931906) (w 0x146425080cb190a 0x17e42d284bd0a22 0x58409081170eea 0x1e0c3b58ac116b6)) (q (w 0x1bec46088b7117e 0x179c49e83570576 0xaee192832900c6 0x1d242d2c8b70df5) (w 0x112c3b580cb09ea 0x1d0e46086fa89eb 0x70408a8a9f09ea 0x13d603181610202)))) (q (q (q (w 0x1d963c088bf0df5 0x1d744e644f589ea 0x30fc0468a9e8ebb 0x70408a80cb0036) (w 0x1e0c3b5831502c2 0x1d7427a86fb1182 0x179c49e835716f6 0x230200dc2bb00c6)) (q (w 0x23637d81610f06 0x17ac2f8801b023a 0x183405a80630576 0x6e39687330c1e) (w 0x26cc05ac40d1869 0x316c5c242bb928a 0x8340b044f583c6 0xb34148828b0f9e))) (q (q (w 0x32ac30a8c6b0c4a 0x1e0c5348b1510da 0x230445b88b5117e 0x32a43ae86170df6) (w 0xc8415d84f5127a 0x17c63018ab6841b 0x58415a80dd1831 0x1894219801f0522)) (q (w 0x185463586410c46 0x29a458a886d1956 0x22dc45a88bf0f06 0x17c430b86fb1182) (w 0xc8415d84f5041a 0x8cc00f8626841b 0x58415a80dd1832 0x22d43c18a69162a))))))) (q (q (q (q (q (q (w 0x185c37d88c1116e 0x1d7649e8ca90eba 0x204c35684770c65 0x14c409d877710a2) (w 0x185415a80dd0a6e 0x1e0c58a886d02c2 0x1bec46088b5117e 0xc943ae85f10c2e)) (q (w 0xaec27a820d00c6 0x31ac312413b8642 0x322c64b82910dbe 0x8363c187e902c2) (w 0x1bc427ac60312b5 0x139c2284531995e 0x18ac2758c828be3 0x1d1c449880b0be2))) (q (q (w 0x1cb429845f18e7a 0x31ac32045318e66 0xf741b642b7856e 0x1dd63458c608ebb) (w 0x1b4a3e7c38b07dd 0x185c311480d8d5e 0x1ccc298813a909b 0x6140e6413b8e5a)) (q (w 0x131c28783ed0a63 0x1114197853b0566 0x213e635874909ce 0x61426384c11939) (w 0xae417c82fb039a 0x1e1c3e68833109e 0x3c407e873d0fee 0x2b045de8101062a)))) (q (q (q (w 0x9ac0348294909f 0xcbc1668cb10be2 0x1cf439d87cd0f4a 0x1f5465145f198d6) (w 0x18ac36b868709ce 0xa44147850f0c4a 0x37c08a81610392 0x31f418a85f101c6)) (q (w 0x2dac40240df98d6 0x13144fe84bf0996 0x31c206fcc6b01be 0x223c44c8737030e) (w 0x72665982d0830f 0x73c0af82950452 0xbd417c82f705f6 0x185415b884f01be))) (q (q (w 0x1e4c5348b5b10da 0x22d445f87830f6a 0x7c437d88c1116e 0x273455a89f881bf) (w 0x72660481c8856f 0x1bea25fc6f11395 0xa54262c7b1117a 0x8a41bd82570be3)) (q (w 0x12fc0b081130392 0x37c03181f10eca 0x1854031820c81bf 0x1e0c534886d02c2) (w 0x1bec46088b7117e 0x4ec0f880df023a 0x6e399872d0036 0x37e27684f30c55))))) (q (q (q (q (w 0x215407880ed0ba5 0x4ee41387c70e7a 0x322a0e4c2d318d1 0x1b7c343801f1412) (w 0x31dc32086250c56 0x242106cc5f01be 0x1f0444c44ed834e 0x442320c6831906)) (q (w 0x296a088c5b30b6e 0x1d6c27645b78de2 0x484656873d0196 0x1e0c0b080dd0ed6) (w 0x20162ac8c8489db 0xd82427c6130035 0x30c415d48518fa2 0x3054168485d897e))) (q (q (w 0xbec0e749fd897e 0x13cc3114a0985f2 0x27f4089808c953f 0x16fc2e38c3e956f) (w 0x143b88111099e 0x58408b81210e8e 0x44637d88c10f06 0x13d42e3c6af0e51)) (q (w 0x3294648477194aa 0x1ca4354818296d7 0x256c27a84010ee2 0x4745b58b858de2) (w 0x22d43c18b1502c2 0xa4455b86fb1182 0x1bc437b8a28956f 0x3062614c5b31833)))) (q (q (q (w 0x15c614813b0b7e 0x3192614c16100be 0x174a618c2bb0de2 0x1144076880710a6) (w 0x18aa076c559100a 0x1e4c5348a090392 0x3b437d88c1116e 0x18c25e84c71862)) (q (w 0x30a4034805f00ae 0x12fc2db876502c2 0xaec61b837881db 0x3b408989fc8393) (w 0x189a076c60b156e 0x1b7c1a98069100a 0x317c3c18c8b02c2 0x1fcc1dd485381be))) (q (q (w 0x320c32088990722 0x3e42cf859d05a6 0x22e4088820d18fa 0xda41b582f701be) (w 0x29a442987b5052a 0x44637d88c1116e 0x1bc452e8a670ee1 0x128428a84ed0596)) (q (w 0x320c31588050a5e 0x317c2db873d1126 0x214c08e811701be 0x1ed414a825f05ee) (w 0x320c44a85d2841b 0x8340808c7d01f2 0x16dc1ab8111098e 0x2dac06f88bf16b6)))))) (q (q (q (q (q (w 0x22dc5348853023a 0x1bec45a8b151182 0xfbc1598cac81f3 0x189436f836d05f2) (w 0x140c387f91906 0x3e402f8063051e 0x37c4298117023a 0x1e0c3da8c5f14d2)) (q (w 0x1bec46088b70fd2 0x16dc4278ab701da 0x6e49e85f90036 0x19a4076c4810c85) (w 0x185c15a40f98d5e 0x61e30189428223 0x6a106c5450969 0x1a4250401b8e66))) (q (q (w 0x13b63418c8e8723 0x10ea2e9c52f0941 0x1c64315443b8056 0x1fe629b84a28ee3) (w 0x2e4a00dc72d0035 0x7414a480580ae 0x44007886e909f 0x1bc452648538016)) (q (w 0x6c45cc72d112b 0x8cc02f82988037 0x2ade2bd8ac693fb 0x30625b5cb5b117d) (w 0x1abc3244b938e5a 0x30c626282989853 0xb2261ac20f0335 0x23c0d54c41866e)))) (q (q (q (w 0x311e4ef8c4698af 0x13ae27384eb0e91 0x316e399872d13c5 0x25c5334c5f8de2) (w 0x24ec10d80db085a 0x2aaa630ca5d0fa2 0x12fa632c95b09ea 0x31a6089811d182a)) (q (w 0x23cc2a2834718c1 0x584029806301fa 0x28646328c690eca 0x317c5c9872d0de2) (w 0x8a439688508ecb 0x1d9403480fd1862 0x6e00d8b9318be 0x188a262c4c5052d))) (q (q (w 0xdc23b2c6830d0e 0x19a46144b93823a 0x318635a87229863 0x30241414c698c02) (w 0x18bc0e4837702aa 0x72642e84bf186e 0x1bec25fc8891179 0xaec6528c9110bb)) (q (w 0x22d458a8b848577 0x80415d48bd8df6 0x72215dc01b03e2 0x804144872d117a) (w 0x6e15d801b03e2 0x10f20e4c25706fd 0x6c45c42bb8022 0x6c32e88b88037))))) (q (q (q (q (w 0xc8c19387be8037 0x2c00788909173 0x1c9245eca330022 0x1bc451b4b858d6a) (w 0x319a00dc01b0e5a 0x190a635c3c9068e 0x1cc44f04c718d5e 0x11542594c738036)) (q (w 0x17ec02088b10a82 0x120c62285710aea 0x31de583872688ab 0x1f5263cc5970ae5) (w 0x152c2ad4c81833a 0x17842ec88b09917 0x6c6398a90991b 0x323e3c881ce98e7))) (q (q (w 0xfec60a81551805 0x128c08e8b9c9923 0x5845c18c48993b 0x289c63c81130c1a) (w 0x292c32f815b0dee 0x18362f38a1700d2 0x60c5c1cba5052d 0x1aa43578a5304be)) (q (w 0x6c3068a3498f3 0x170437b8a268c1b 0x189436b871a9947 0x29a416982cd059e) (w 0x6043e24ca59196 0xcbc1f487cb0396 0x14bc2998ca518f6 0x21ac50486150a6e)))) (q (q (q (w 0x1dec3bc877d0f1a 0x18523c6c11d02c2 0x14dc4458a0990da 0x294c10a88f10306) (w 0xf1c35486af085a 0x180c2008c5d0e52 0xc84651878d12b2 0x280c52c8a5712ea)) (q (w 0x1a4525865f0826 0xa2464889c9142e 0x32a653387248f1b 0x1a8c6544cad867e) (w 0x1c8c2fd86011162 0x21ac30a852d0da2 0x197c63c8cad0efa 0x1004394477d94b2))) (q (q (w 0x58408e89590c06 0x1e3463c8ca30efa 0x285c0348a4b0cbe 0x2a441448c911392) (w 0x31cc00d8a350c1a 0x1df6224849e8c1b 0x179c3c6cc931391 0x22245f0818298f3)) (q (w 0x306c1b98be18fca 0x23c46508959023a 0x317419f83c700c6 0x328e12f8a590bce) (w 0x582657c5e71555 0x2e1c1b94cb78f02 0x256408e8c1b170f 0x294c12f8ca3195e))))))))) (q (q (q (q (q (q (q (q (w 0x28d463c85e701f2 0x28d407c8a530ca6 0x2e561a38b9498f3 0x31cc00d8c791495) (w 0x144c31b4c798c1a 0x97c30b86530306 0xd4c1f587de9947 0x4745c9837306a2)) (q (w 0x17c02b8be1195f 0xb2c5018a5712ea 0x296462e825f0ca6 0x1fa460d837297c3) (w 0xf745c34cb9823a 0x22340c186a90e52 0x194c08e8be11972 0x2f8607c8a5304be))) (q (q (w 0x2f865f08aab12b1 0x32e633486af1765 0x8b414982d30c49 0x1fa43da8a69195e) (w 0x1b8a657c88d110e 0x1c042da817f0b4e 0x1f1452f83530aa6 0x1b44407869f0e76)) (q (w 0x18dc65186a908ee 0x295c4ba8caf0306 0x97c30b84e51406 0x32e4529817f8ca6) (w 0x15c03188f1068e 0x17e2a0849300be 0x169e3578cad1971 0x5fc05784730079)))) (q (q (q (w 0xa5c14a83210466 0x328c446888b0f6a 0x2dca01ec25f023a 0xd441f586ad045a) (w 0x2e4c1b98183052a 0x1dfc53c8b150f62 0xf412f811d0ef2 0x169c52981610ca6)) (q (w 0x22c408e854100be 0x17ec301860112b2 0xa2464889c917c2 0x292c52c8a5712ea) (w 0x124c639801b146a 0x185201ecc790c1a 0x120425c405f8a5a 0x150445840af8cd2))) (q (q (w 0x31ac478417f8a7e 0x7fc49c89e112b2 0xf40fc820103e2 0x1cc4514401b8036) (w 0x11ce3988a4c807b 0xc5407881010e79 0x6e375801a862b 0xdb4306c7e91119)) (q (w 0x2dce20787268dc7 0x1eb25f0c54b1865 0x2e04313473f8e7e 0x30ce11082271936) (w 0x252a639c11d170d 0x1ba44e94c798c06 0x97c5c186369923 0x5825c1c6530c2e))))) (q (q (q (q (w 0x32be14b8c9b9716 0x310265cc28306f5 0x97c6394c41867e 0x32ee346872298e7) (w 0x185265ec5c11395 0x29a43114cbf90d2 0x330e1a384309983 0xaee23e84830575)) (q (w 0x331657e8463096d 0x191c321831704fd 0x12e401284b0998f 0x12e604c81b6804b) (w 0x28da664c6b70e49 0x103c3924ccb8e62 0x2752667c6b7199b 0x4744a64cd18e62))) (q (q (w 0x1fe603287f8929b 0x188a669c4691969 0x27a266ac4430d22 0x20fc2ad4cd7977a) (w 0x98c1b64cd99102 0x9941b84cdb87c6 0x1eec3a28a0119bb 0x14243194cdf8f7e)) (q (w 0x2274356450d8a1a 0x338e136837699c3 0x8e2672c5fb0ae1 0x18fc322423985b2) (w 0x148c247463f8c86 0x11c060463b8c76 0x14841744ce78a52 0x273e1fd89ce99d3)))) (q (q (q (w 0x32b2675c14d02dd 0x1142474ced8d5e 0x2d460218b5099df 0x15ca678c69b0da9) (w 0x1a8438f4cf3829a 0x33de0a6857499eb 0x15cc67cc521091d 0x299c2154cfb8aea)) (q (w 0x4c45324cfd9092 0x5bc020817499ff 0x298457d86329a03 0x200c2294afb88d6) (w 0x2f345304d038e6e 0x190c3a68644979b 0x298454d8b609a0b 0x301e18d8c069a0f))) (q (q (w 0x2fd2684c46b0ad1 0x12c1414d0b84f2 0x2fd41bc8c071a1b 0xde2687c3fb1722) (w 0x34461fd87270ada 0x1d1a689c2d918d9 0x133c4b281190246 0x1ba42c84965904e)) (q (w 0x2abc3194d158dfe 0xcf42184d178ad2 0x2abc31b433d8436 0x1ca41888bc49a33) (w 0x2d7c10784010856 0x347619b84289a37 0x2ede5398b15176d 0x128268fc30d0505)))))) (q (q (q (q (q (w 0x98c5f84d21902e 0x2fc61b9836f185a 0x348e111822506d9 0x2bfa692c1250acd) (w 0x349e218842b072e 0x27d2694ca791169 0xe5c3934d2b8dce 0x34be03d81749a5b)) (q (w 0x3492698c5c11779 0x1ca2699c437086a 0x22d437d4d358d6e 0x157269cca731a6f) (w 0x10d45444d3b88b6 0x11fc3214a89886e 0x1974313447f8d72 0x34fe12383609a7b))) (q (q (w 0x2ef26a0c57f150d 0xd82544ca891536 0x1cb44f84d279a4e 0x1bbc5034d43940e) (w 0x65a6a2c9f10e5a 0x1bea6a3c2190426 0x8c469e4b6b96d6 0x331a69ec4390866)) (q (w 0x29a42d24d498902 0x35361e8871e9a97 0x249c6a7c3431655 0x354669885c3140e) (w 0x5c26a9c34315e9 0x170c66b4d55810e 0x27a410c89f1124e 0x10e421a8c4299af)))) (q (q (q (w 0x17e639685f89aaf 0xd826accd391a49 0xe540cc4d5b8796 0x1ad430287289abb) (w 0x1cb43768a069abf 0x358e1ee836e9ac3 0x212a6b0cd6113e1 0x1d3c44148c99192)) (q (w 0x15cc29085749acb 0x31461a58c509acf 0x29c26b4c7e91509 0x19646ab4d6b890e) (w 0x35b629187229aaf 0x34aa6b7cccf0591 0x1342b94d2b8ca2 0x1e443f3404d8ae2))) (q (q (w 0x35c6375899a8f23 0x281a6b9c0450ae9 0x12c2ba4d758dca 0xf4456e89f49aef) (w 0x18fe357863e95bb 0x2d2c24d86090ab5 0x22045398b5b107e 0x10d45a2865f10f6)) (q (w 0x182621c8433086e 0x5826bcc6670c7d 0x40c6b84d7b80ca 0x238c1a286d29afb) (w 0x18cc29685370d52 0x10e421984350936 0x34f456e43459a56 0x17e44bf89271336))))) (q (q (q (q (w 0x2ef42d88d510b86 0x1cb45038ac114d2 0x238e32789f88bf3 0x21142b185e718b9) (w 0x1ccc4e685f90d42 0x1c7c21b89ff086a 0x2b7633086fa8bf3 0x1e460e5879106dd)) (q (w 0x1b52695c3c91a7d 0x5040754d518686 0xaac19982869aff 0x197437d4d81855e) (w 0x361618786d09b07 0x1bfa6c3c4810c91 0x355c4fc4d898cf2 0x355e33b866713ca))) (q (q (w 0x221c5348b451ae1 0x34c454d8d329ae3 0x2b2a6c5c9e91206 0x161c6c54d8d8b02) (w 0x27b44f889b50b1a 0x1b945038acb1b1a 0x27d46b88d569b17 0x1bfc33c866f12fe)) (q (w 0x27944da84390866 0x18244fa49b59b16 0x27c437586e71336 0x16144f68d8b13ca) (w 0x18264da858b13d2 0x2c5440e834513f1 0x34c441c883d0c7e 0x25fc33c86e5140e)))) (q (q (q (w 0x27a46c589e50c12 0xd164da89f10b16 0x36a304c5910dfd 0x35f44f449b58132) (w 0xd161a289030dd2 0x40c6abc6f11335 0x280c4f8872d140e 0x14fc3694d71868a)) (q (w 0x362e37789e89afb 0x27c43968a071ae2 0xa9a6b8c3451406 0xa2433f4d8f84ae) (w 0xd146a28a029b23 0x238e47186fa9a8b 0x10a453386a111ca 0x27d46c1897f0686))) (q (q (w 0x2b0445b89ff0dda 0x16c46a289e90ab6 0x1ccc4e68433086e 0x280c4f8872d140e) (w 0x4244cd4d93868a 0x364c1e883cb124e 0x1ccc39689cd140e 0x27a41a28a0313e2)) (q (w 0x350c5014d459a8a 0x17e46c54d43868a 0x350c6a28d711206 0x17e61a28a0313e2) (w 0x10e4219864f0c45 0x364e1ff8cc89b17 0x27342fc8d959746 0x280c4f889ff0e66))))))) (q (q (q (q (q (q (w 0xaba2fccd43068a 0x21c2c180af0d96 0x8a4326865b13ca 0x18a4311897f13f2) (w 0x10cc5348d3d1b16 0x27b46b889030872 0x1a3c1a28a030bf2 0x1ccc65489cc815f)) (q (w 0xd1450189f113fe 0x238c6a186a10d5e 0xd1450180af116e 0x1c7c6ca89cc815f) (w 0x280c4f889ff0e66 0xd166a18d45068a 0x350c4fa8d57015e 0x350c34c8344815f))) (q (q (w 0x95c14b40af815e 0x33b41a18bda868b 0x2bc4ff83fb085e 0x18a618186ac8bf3) (w 0x1b2e6b086e71405 0xade0578733056d 0x44c12b8ab9128d 0x159c60888e38bde)) (q (w 0x10d45398b150ac6 0x251e32780af086e 0x27342fc86ef19ad 0x20e43968733140e) (w 0x35d215bc2b7128e 0x20e437489e91a62 0x251e1ad88288bf3 0x158c2b388e30c6d)))) (q (q (q (w 0x10d42fc8a73162a 0x17e60578439086e 0x25fc471c58d1575 0x17e4328865313ca) (w 0x17e46bc89f88bf3 0x1b2c4fa82b71406 0x17e61fd837c856f 0x2bc39983fb1399)) (q (w 0x2bc0a683790d97 0xde24f2c2b713da 0x32a60578bdb829a 0x1d342478abb0505) (w 0x15cc2ba85211782 0xc4c0578585029a 0x27b44f28a031952 0x2bc0a6837b056e))) (q (q (w 0xade4f882b713da 0x33da3a6c27506f5 0xf2449349e5808a 0x32a6540837093db) (w 0x3c005801110e9 0x101c5f94cd7944a 0xf7c06e87de9a63 0x34f61b68cdb06e2)) (q (w 0x127a566c3311599 0x350e39c846b051a 0x99a1eac3d51249 0x351631986370606) (w 0x355e07b810b0e8d 0x2c00780111145 0x2c1c3924d61922a 0x35d6540836e9ae3))))) (q (q (q (q (w 0x5ac0b780830b1d 0x4cc625823a9b17 0x1efc3dd87450f3a 0xdc401d85668477) (w 0x230445a87e914e6 0x142423c4d958266 0x1f9c3a58a649b2f 0x366e54281311b33)) (q (w 0x15a2412c5491049 0x2abe2358739155e 0x36764bb873112d9 0x29b25e4cbc90c6d) (w 0x338a6cfc06908d6 0x1cb44b64ce387ee 0x1bac6d1c9751b43 0x369e22286269b4b))) (q (q (w 0xa0a113c2270442 0x369449e463d8c7a 0x9cc0748158927b 0x3696399896c82b3) (w 0x35244b84da992ea 0x2574330865712ce 0x29e469b4d498c9a 0x1bec69483709a6f)) (q (w 0x36b611282231b57 0x10aa5aacb550ac9 0x1aa45c64daf8426 0x36c63748968971b) (w 0x31d26d9c6af16d1 0x2ee45bc4c758426 0x2c82424ccfd1092 0x148c2464bb987f6)))) (q (q (q (w 0x1cc0b545238c8a 0x1ad46be4cfd8292 0x368437489749afb 0x18fc4b84da192d2) (w 0x2d8441c8b150e72 0x1b9c2c6896f12ce 0x17042a482230dfe 0x89a31fc96d1b42)) (q (w 0x25bc4b88739162e 0x19dc337866712ce 0x368431f864d0446 0xd0c21342239b46) (w 0x18fe08188f8884f 0x24f44af8da10446 0x24f4081895e8447 0x1974376896e92db))) (q (q (w 0x258c595891c92e3 0xd7c19084190212 0x23043da874f1826 0x25dc11089710df6) (w 0x24f44af82250446 0x10aa6d0c96d11f2 0x10544b18db58432 0x2b3220ac39b07ba)) (q (w 0x25cc5958219168e 0x2d1e6d2896292e7 0x1054691896112e6 0x4246a7891c882b) (w 0x2d1c4bb893d12be 0x23e41118da112ba 0x1d3c1af497392da 0x21c2c74b479182)))))) (q (q (q (q (q (w 0x25d26d0c16f02d6 0x10544ae497392e6 0x4241cd891d12e2 0x40c1af86fb11f2) (w 0x24f44af8221044a 0x25c61cd8428882b 0x1fa43a788b70829 0xf741908970882b)) (q (w 0x1d3c6918c1306be 0x88411287e90f6a 0x25ca110c93d12be 0x89611189770dca) (w 0x16961af8b010b49 0x25a24b8c6b71745 0x25dc11289738dde 0x1b946ce42238446))) (q (q (w 0x304e32f8226844b 0x1bfc4b485850c7d 0x24f44af86790dd2 0x30ca31fc22312d6) (w 0x259c222865f00d2 0x16142c0896f11f2 0x88c4b586ff0dce 0x2f4a619c63f12ba)) (q (w 0x25844b688f90b0a 0x259c60988830442 0x19bc33b866712de 0x88c4b58c330c9a) (w 0x18fc4ae822512c6 0x8966d482219b62 0x21846d68d2f1a91 0x5340a5814112c2)))) (q (q (q (w 0x88c4b5816f0226 0x258c10c822112ea 0x257c084891d044a 0x8963778969127a) (w 0x8844ba865b044d 0x18fe1cd8b12844f 0x2aca430c141158d 0x29a420a491d87ba)) (q (w 0x1bb44b782271106 0x15fc4b4822112ea 0x25ac112858312ce 0x40c4b942238446) (w 0x35c2112c93d12be 0x23e2113c6a10d5e 0x2c0a111c223044a 0x88c4bb422587a2))) (q (q (w 0x157437984608447 0x8846d14415836e 0xadc48142218446 0xade21c86188447) (w 0x138a230c4390fd9 0x10e441144e38872 0x7660ec8ce68c33 0x21823f6cd330445)) (q (w 0x193c60848238b06 0x23e63278c0a90c3 0x3282088c64f0221 0x193c6584903868e) (w 0x257632f8c48927b 0x2f5a22ac57b08a9 0x194c0c1495f8432 0x169e26b85a68307))))) (q (q (q (q (w 0x13aa4b0c5cb193d 0x197452244eb89d2 0x16fc26749638cae 0x185c5a049678b66) (w 0x25ae3278d4b12d3 0x25b6443884515f5 0x22bc5b0863f1085 0x1bec45b8ac114d2)) (q (w 0xad43ef496f8cb6 0xd7c17c838301ba 0x1d3c59e83710526 0x97c1a587e90f6a) (w 0xb3c1af47df8442 0x1ed43a787df0526 0xa4a3efc25f0696 0x194c65583070e7e))) (q (q (w 0x1d1239fc18304be 0xdc400f82b501ba 0x1eb45348a790c4e 0xd8c057834b0f5e) (w 0x97c32982310c2e 0x5c3ef49738442 0x20aa4bac363015e 0x1d1422887010a9a)) (q (w 0x6424b84ef1906 0x220c3138625119a 0xa54149803512ea 0x1d04404888f12e6) (w 0x328c1b180af0f7e 0x185c12f86530c6e 0x1a14118834b0e7e 0x20aa2a6c2210306)))) (q (q (q (w 0x20aa2a9c7050aa6 0x201c381845113ee 0x884277882718da 0x1cdc2a589ee8e7f) (w 0x1cfc38285531056 0x125c27782d30a9a 0x25d444186270c4a 0x1a146518363015e)) (q (w 0xa5401a82930306 0x185c12f86530c6e 0x2ce42ad454b8442 0x1cfe2a484450aa7) (w 0x201e13080570529 0x189a466c2211a05 0x2c5440e887f1a86 0x15245b08839107a))) (q (q (w 0x29cc65449738c2e 0x355c4b3497794f2 0x159a4f7c22116c2 0x11ac563c5510232) (w 0x29fe53f8a6495f7 0xe161c1838506d9 0xbf417c8b310c69 0x18ce23586329627)) (q (w 0x26fc51d81831311 0x18ce30b86329663 0x256a429ca4910a5 0x2ce648c89cb183e) (w 0xaaa5a0c1190ac9 0xdba608c07304e6 0x304e08e86fb1a52 0x158c08c8471165d)))))))) (q (q (q (q (q (q (q (w 0x17da597c22114ca 0x159a619c7c510b6 0x18341b84c4988d6 0x16e42ad4c9f8e72) (w 0xd4c1b84ca1899e 0x1db40864ca98256 0x1282658c2210e6e 0x339e2338b4b0a16)) (q (w 0x14f2681c2cd0479 0x25dc45a4d238652 0x2992694c1251b06 0x44c5574d339a72) (w 0x350e1a182a49a73 0x21226a4c72d14b1 0x7f448d4d4b94ba 0x7d446c48db91b6))) (q (q (w 0x4a46dc8db03d6 0x23bc007800b0022 0x4ac0998cb08027 0x9d45fa48ef824a) (w 0x12c02785769b3b 0x10402285769b47 0x47c2f985649b4b 0x36b640a84789b53)) (q (w 0xd46d8c1010e8e 0x36de11080f102c2 0xdcc616803b1b61 0x29cc6928db70376) (w 0x230445a87e90f06 0x47c2a486fb1a66 0x7bc0b04db18442 0x8840bc41ef823e)))) (q (q (q (w 0x96e110825a82f3 0x1239bc2210e6d 0x88439d40058442 0x27de11089f68e77) (w 0x1cf23a3c2210e8d 0x8843a2473d8442 0x1efe11087be8e8b 0x1eea3e0c2210f81)) (q (w 0x8843a047bb8442 0x1d4e11087528e83 0x22e2572c22115c9 0x88463d48b98442) (w 0xc56110831498f7 0x30fa09dc2210275 0x8846424c3f8442 0x19061108640990b))) (q (q (w 0x280215fc221057d 0x88466f4a018442 0x2fc61108bf099bf 0x34f24b2c22112c9) (w 0x8846ab4d3d8442 0x886110823a9aaf 0x28d211dc5a90c0d 0x242a6dbc9170afe)) (q (w 0x15f66db857d0b16 0x36de03982730559 0x36e650d85851211 0x7326ddc7450f7d) (w 0x15f46dc40b18162 0x8c44c34db98df2 0x14dc4794dbd945a 0x355c2674dbf9432))))) (q (q (q (q (w 0x189427786969b83 0x370e118861712d2 0x1efc3c383090a61 0x1d52298c7450e7a) (w 0x1b603687558e6e 0x230c502807302e5 0x3c45441739a5e 0x34be51f80110016)) (q (w 0x371634f85410d99 0x126a6e3c747099d 0x23ea6e4c52f08ce 0x86c2164dcb95da) (w 0xdc436f86349b9b 0x230445a87e9162a 0x23fc54288f69b9f 0x37461ee83fb0802))) (q (q (w 0xa9a4b8c9710e49 0x24aa011c2ad0046 0x37560818dd381f6 0x375e17882ef036d) (w 0x52c6d18da51551 0x11b46ab84e29b47 0x1cec09a4da588d6 0x9dc2458646826b)) (q (w 0x376e06e8cb09bb3 0x37762f685e9104d 0x371a395cb070e55 0x156c08380f50882) (w 0x377e23684670a92 0x378622d85890ab9 0x378e1a5812506dd 0x34126f2c3fb138d)))) (q (q (q (w 0x379e51f868d0cce 0x26426f4c6df1689 0x2840d74deb8686 0x5bc3fe808301d2) (w 0x24dc5ee8d0102ea 0xb140818109122a 0x95c32547fd89ae 0x128c5ae829897bb)) (q (w 0x198c42984450462 0x151c29b80670d9a 0xc844c883470026 0x1374697868b0d1a) (w 0xd0c50a84e109ae 0x37ae3308dea96bb 0x379c52c8a1516ba 0x170438f8a5c96bb))) (q (q (w 0x2d726f6c68b0b62 0x1ff620f84230ffa 0x137426b872d1a5d 0x37be52c8b5d89c2) (w 0x28943778a5d1bce 0x34dc54247fd8ffa 0x1b3425486429be3 0x1a343268deb142a)) (q (w 0x18b45244deb8d16 0x129c14982290462 0x1a34322864304ae 0x1bec46087b50d16) (w 0xd0c52c89910cd2 0x29643fe8deb0642 0x198c32244a79bce 0x8c412b8a491be7)))))) (q (q (q (q (q (w 0x23043da8299052e 0xa626fac68d0df6 0x19c6fa4df78462 0xd0c4c883470026) (w 0x1ff46f584a7142a 0x138426e84d70642 0x190a253cde714b2 0xdb23fec645009e)) (q (w 0x2d7452e4deb9a6e 0x129c4d68a590de2 0x204423c44a79bce 0x2d3c4604b5d904e) (w 0x209450a4b4f9b06 0x37bc2c5858d144a 0x138412788530452 0x37d61b084dd09ae))) (q (q (w 0x37d445e856d0e45 0x5ac0ba8a5d0226 0x135c3468bf70de2 0xdea6fac4e109ba) (w 0x35246974df9829a 0x138426e84d70b0a 0x181a6a4c6f114ba 0x138426e8cbb0802)) (q (w 0x9426a4cd491bf7 0xb141b08175053e 0x35242538a511bea 0xa7e37a8423083e) (w 0xb161a5825f1bd5 0xa5a6a4c6ef14b9 0x97c59e87e18fc2 0xc8402982a31322)))) (q (q (q (w 0x1f841b742a38c9a 0x5d23f0c34b04be 0x14c0ba42a38546 0x1bfc52c86570fc2) (w 0x271c1a189910546 0xc840b7811307f6 0x129c528842307ba 0x2cf2151c29f135a)) (q (w 0x157c6fd47e184be 0x1a341a38b649bd7 0x160c34584dd09ae 0x137426b8deb117a) (w 0x379245ec2a309c2 0x1bec46087e90fc2 0x26443268a5107ba 0x37b429b873e96cb))) (q (q (w 0x34bc519806710a6 0x16145e3866f144a 0x26445b28a590b16 0x135c1a383430026) (w 0x129c20f84e109ba 0x1934151829f135a 0x4741b9429f917a 0x7b463942a384be)) (q (w 0x10041fd8957138e 0x4c4c8806307ba 0xa7c6b083470686 0x294426b84dd09c2) (w 0x7b40b04013894e 0x107e3468724853f 0x97c69440138026 0x1cfe12f8296894f))))) (q (q (q (q (w 0x214e1bb8d0d06f1 0x297245ec0fb126d 0x4944bb4b658de2 0x34363a38dac98e7) (w 0x34a61b886e11a49 0x5c26d6c12b0ac9 0x85c0b64de58282 0x37b63998a3e9bd7)) (q (w 0x28fc009873313bd 0x29646f689de9beb 0x37f63998a589bf7 0x49461dcc3b1a49) (w 0x22d453988c10fd2 0x21842b083729bff 0xb5416e86249c03 0x4c39889de9c07))) (q (q (w 0x37d452c86e514ba 0x1b9452e4013947e 0xd341a7825a9beb 0x11dc3a388149c0b) (w 0x382622289689c0f 0x1aa5e6c46b1799 0x4cc5f647558eaa 0x17046fa4bed88ea)) (q (w 0x1a341ee87249beb 0x2c5464a836c9c17 0x1bec46088b50fd2 0x38042534e0d84be) (w 0x2c5446087e904be 0x51c2bb4e0f916a 0x384e03482989c23 0x38562ba8cef02d9)))) (q (q (q (w 0x35da70bc25b0525 0x2c545e64e19809e 0x19644b94bcd94e6 0x21f45d28c0a9c37) (w 0x1a2c34686ce9c3b 0x1d143d54e1f8026 0x1f7c5e989c69c43 0x40c0858b15122a)) (q (w 0x25cc441887b1466 0x11144c889690462 0x27fc3408bc70cf2 0x294430b8e1f0c9a) (w 0x26b45128df51bce 0x387c37586e90dfa 0x19bc5244681947e 0x156a337ce1f0d02))) (q (q (w 0x2df424d46818a92 0x2ac41af46fd8c46 0x25ce21f8be68fbf 0x123a558c23106bd) (w 0x8c43ef4bc78092 0x7c61f47df8696 0x2574251825d03ca 0x30b4628837302c2)) (q (w 0x22fc3f4878316b6 0x255c6c1811d1182 0xfec2008069138e 0x26445248a1507ba) (w 0x239433186690e4a 0x19343378a5913fe 0x1a34368852d0d9e 0x22f24ffc0130d16))))))) (q (q (q (q (q (q (w 0x86c2f148bd87a2 0x135c218871f0dde 0x2856009868b09c2 0x28525f3c3fb17d5) (w 0x137426b8547117a 0x22f65b289ad14ba 0x19ec45e866f1bdd 0x1a2c34686d10d9e)) (q (w 0x1a345c848bd8026 0x10041518956942b 0x23043f4841f07ba 0x4c367864d0df6) (w 0x19bc52c868b0d1a 0x28544e388bd1322 0x24544ef89ff14a2 0x189c11c8622883f))) (q (q (w 0x22f60778dc68473 0x322a48ac34d06bd 0x22e24ffc4450b72 0xc9c14c4beb8e8a) (w 0x31fc29e4c3f845a 0x15840928d4498ff 0x189a088c6170222 0x21826f3c233089e)) (q (w 0x37d61308def88ea 0x107a711c7ff0839 0x107e3378a591bda 0x37b63dd825d0e79) (w 0x389608c81230e8d 0x1c9465d840d0c0d 0x32ee27084dd0d1a 0x49401a80331a51)))) (q (q (q (w 0x389e1cd83609a53 0xf742008a8512ad 0x387e3268e1e92af 0x1282714c6d70c69) (w 0x157c65d4e2b80ce 0x38b604180d89977 0x2d926fdc66f1bf5 0x29644d68b658e5a)) (q (w 0x1cf2717ca3f0cde 0x19bc6fe4e318266 0x181c3944dfd947e 0x138426e868d15ea) (w 0x277c4ab841f0026 0x23043f4855f1bfa 0x38bc65d89c70df6 0x2fb24abc66f14b2))) (q (q (w 0xc1c31a49df84ca 0x7241494cbb85fe 0xa2c1af41c98f6a 0x2d9452c4dfd967a) (w 0x35525b2ca3f0cde 0x198c5244d558b06 0x1f841af8a510462 0x1d0c1a587e90e9e)) (q (w 0x1a3450a89c70d9e 0x382c6fd80130d16 0x19bc52c8b65135a 0x8a415247439322) (w 0x1d3c59e835f04ae 0x20437d88c10fd2 0x1b3c1a5867b0a8e 0x1d0c50a89c70da2))))) (q (q (q (q (w 0x37ec7058b65135a 0x1a2c26e84d70d1a 0x107c3378a590026 0x185c4ba829489bb) (w 0x178c38f468d8462 0x1cb42188a5d0432 0x1a2c27084d70aaa 0x13741cd8a3f0026)) (q (w 0x37ec20f866f14b2 0x135e10c816e8027 0x135c49b83b31a91 0x28cc0098a250afe) (w 0x2d944d684dd12ae 0xdba009cdfb083e 0x1bec46087e91c16 0xd2c3378a590226))) (q (q (w 0x107c009814d138e 0x2d944d689571466 0x107e2228abc8027 0x42c39e44d796c2) (w 0x4e70f801289bb 0x11e401a803b052d 0x1d1c2b3881509c3 0x376a337c05702be)) (q (w 0x152469985630072 0x88c37d88b514e6 0x5c11982988d17 0xa5c12e873a8e87) (w 0x1444270866f101e 0x349408080f114ca 0x19be3f68549024a 0x159a3f6c8cd0ab5)))) (q (q (q (w 0x24de712874708ea 0x133c229859b1915 0xe343ea49579016 0x112c54f855a871b) (w 0x26463788a4292eb 0x1ee445549ad8e5e 0x1ab215ec689057a 0xa2c60588610a26)) (q (w 0x22644538c83127a 0x114c65047b99956 0xa3460549c79016 0x32d250ac68509da) (w 0xaf44138b2f08e2 0x29cc2a480050e7a 0x21542e84a25962a 0x164c25b47c78f8e))) (q (q (w 0x28ce26385d090ab 0x28fe40a885709c2 0x26b2524c445141d 0x1a1c15e4a518e66) (w 0x1d942cd813a857b 0x11145b0846d09d6 0x29a4560854912ba 0x40445f8b5b116e)) (q (w 0x27fc23c413b8a22 0x1d1c52cc815099e 0x2a7e225855a94bb 0x1a146e34abd899e) (w 0x2d9612f81831952 0x4ec275876514b9 0x2b04686895d088a 0x22fc5ad88b714d2)))))) (q (q (q (q (q (w 0x4ee07881010a22 0xfe41be83210689 0x278c4ad87d1189e 0xf2c1ea43459396) (w 0x1b6c1c6835487ab 0x248c60a8924871b 0x24ec107834489d7 0x22aa1a2c9e312b6)) (q (w 0xd142dc8701071a 0x289407e815f0de2 0x185c6f389750e8a 0x22d452883570a92) (w 0x29a456088c10f6a 0x46408986fb116e 0xd16699811f0246 0x25764f185c113ad))) (q (q (w 0x272c4f18c2f12b5 0x328660a89be989f 0xa5414c82f704d5 0xf561ea8360996b) (w 0x32d411480fd14a2 0x464080873b0f4a 0x34cc091834502be 0x352637d88c10f6a)) (q (w 0x2ae413c83c306c1 0x13ac4d9894513b6 0x240c46f42798026 0x9e41e48c151286) (w 0x142428a80cb09d6 0x313c4b08a5d0122 0x32d4114822d1a92 0x143d28759057a)))) (q (q (q (w 0x5740af873b0e6e 0x47c1a280fd0202 0x158c08981190246 0x29441ab85491a66) (w 0x2b04460876b0f6a 0x1bec45a8a73116e 0xd160258bf484f3 0x2fd412b86ad1815)) (q (w 0x275c4df88b5162a 0x227445583550572 0x1d1426385e90b46 0x25d40788a250e76) (w 0x152430b8df51bce 0x29a45608a5106ae 0x1bec45a8b15116e 0xec14a4a2584f2))) (q (q (w 0x48c02b8567189f 0x1e940af8cb49a93 0x352409d873b0ace 0x29cc46087b50a92) (w 0x37ee0788101116a 0xf54705cc5b13ad 0x29446fd822901fa 0xf5637d8279144a)) (q (w 0x4c1b083c718ed 0x37ec11485e7137e 0xf54428872d0df6 0x289407e8dfb0452) (w 0xd8213cc6fb04f2 0x189c07e822913da 0x29a42198439139a 0x1fd46d483ee87ab))))) (q (q (q (q (w 0x1cec18384cf06a2 0x60c49b897506e2 0x185c12f8df51c1e 0x29a456088c10fd2) (w 0x34942888b15116e 0x29cc0928a650a92 0x3c408086fb116a 0x1d4c3fa83ee8873)) (q (w 0xa5c1168db105f2 0x3524236837306a2 0x4ec12e8d9500ae 0x23043da87e90872) (w 0x29942a48d250a22 0x1bec45a8a73024a 0x78c62c83728873 0x19bc402825d0642))) (q (q (w 0x60c22283c90276 0x1a143b289dd126a 0x349453280fd0872 0x2c541ea8279024a) (w 0x1e0c3da8a6914e6 0x230445b88b50fd2 0x4ee52885490df6 0x44c08f8c2f127d)) (q (w 0x25ec528897d1a66 0x179c64942798276 0x29444be897b04f2 0x17a44c442798276) (w 0x185c49b8975099e 0x3494288898f12fe 0x29cc0928a650a92 0x19be20085c68873)))) (q (q (w 0x179c4c485ef127e 0x4040788439131a 0x299445b8ac114d2 0x1bec45a8a73024a) (w 0x294409d897d04f2 0xa5c158826a8277 0x9e665a8d03047a 0x251221cc0e50f79)) (w 0x428c9b31572 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,235),(13,8412530502476195242009),(17,1044931881915957381),(18,8560262142083443769477),(19,125355601207437),(30,1135023660840157249),(38,122060287959175),(47,12987449133546267705376),(54,178283314408939000453610389508),(56,62871559003799854343397511),(60,62871559003799854209179781),(70,4464580457792821968904),(82,887303695062114436),(87,1491011),(88,389327891109150983242244042177918917541894),(90,14429905055),(111,13134550210374026240036),(114,10404368998033204142103),(118,1071984270166909129),(124,15503909065),(136,487333201014058060041471658415940423589911),(154,163424406791147737239764647940),(157,448185073570311969668955021337),(172,529893651406141811864989008023),(185,614083548232077333611320328312),(188,389300641935207681905832873525591345864708),(191,1117012568382709880),(193,13208364209366676987945),(195,1004420926617862174),(228,1072113504749754941048067792932),(236,122607224676495),(238,57429843203460139597349006),(247,10330568530181138620424),(262,8560194582591139094664),(272,28317776298909169624835092882556359134184931999748),(273,548888),(274,139101979811997),(275,1139541013557993655),(284,7221260807318735326679160785797124),(285,1004424227301474462),(286,10773348927599370608644),(301,2150190453584585897409895756611588),(307,10846928735012546469894),(308,10847144907794660253702),(309,10847144912193109417990),(316,3300910509964962717898521519793856967237222404),(335,10330316306611169271816),(337,93695551328666361425813529),(346,13208337187768711176199),(347,222108194734179),(349,70730204196258027646017668),(350,124836348752399673659392018),(351,32038895686789422668677150),(354,36573843430014714292641833),(360,105565263986752),(367,130870204740245898366582796),(372,1035945575865442438),(389,130870278536229392593764366),(394,983009019136208714960300400665),(414,8633945524590729207953),(418,106115154239623),(426,14905230450026009223186),(450,1396149423549374502),(454,68629589608636693250689688603432738834),(456,99135754491495030974652441),(481,1053946228801650845),(490,1032496700494722388863717212185),(493,1135011022027219100),(505,1053948428495978655),(510,7969862721992052097160),(514,1053969318680010888),(522,66498890031621131545608349),(527,107598235323379625314820132),(531,869299194304995488),(540,562193327914918579519153949902667639914519),(541,108312969494662),(542,109411205955716),(550,106115490046128),(552,11953868503918762827780),(553,11953940561512800755716),(554,9150553451591300604024),(560,218259904036963),(561,1026937276964839556),(569,1135032457134612545),(571,12027664488512367419398),(572,12027736546106405347334),(573,12027736550504854511622),(575,127558852665545),(582,963883583378350214),(583,1035941177416278150),(584,1135037413527748780),(595,299612623073582792313586130969),(604,8117490733720645378193),(607,3088743),(610,4464580466589988864008),(615,15053020595190753755202),(617,112709740839044),(619,881516070503235680685217357860),(620,113809252466820),(622,14647097636781151109126),(623,120406322233476),(624,6612798422729536300421297610293289),(625,224307217989731),(629,702644009537290268),(630,1603340298196131876),(634,1135029716073283614),(640,1135029716476592284),(646,13208337187768711651407),(657,70126220897290830721892486),(664,1753257968495126248690778603419513006452332608870556942340),(677,59488956659663841706005026728650768388),(678,886396201694690895436865437737),(681,257519336601526065335468851208),(702,977398225181523992),(722,4464580473187864035364),(723,127007351972033),(731,12147720299),(739,15503966398),(745,99135754568059523376398344),(754,9150553435095270719608),(760,4464580462741496823816),(764,106115154362518),(766,1139531116677685405),(772,9187523501482879549592),(774,2941239),(780,216060880781411),(788,201218077605927),(793,108202919607636520111628361),(797,1076488417469587590),(798,70427050260019001909633158),(799,139095536541757),(800,37480722140567033904218156),(823,127008492757151),(826,8597047484457519939624),(832,1531274456680013892),(837,2454429081982990357641964999081988),(838,589428548463732511108972005697780283940902),(842,1639370194458083372),(843,1639378441399271468),(851,136897519493157),(853,201218077802574),(854,201218077605934),(869,105011481419843),(881,1616826354777866278),(894,267426484283635819374929559620),(899,1819522427433730106),(917,1071985369074294956),(923,1751936540138848260),(924,13208332683068834390054),(925,1769950938648330244),(926,1787965337157812228),(927,89464348038150891925479432),(928,1751958533056086060),(929,10920940921525859852293),(930,1823994134176776196),(931,1842008532686258180),(932,126034501659974905484714052),(933,3514711),(934,127005875314838),(935,3547445),(936,1860016886029533206),(937,1769972931565568044),(938,178283313818643190094904737796),(942,1396220891536703526),(945,1026887242541228128),(946,1603340298196131908),(947,3481873),(948,3514641),(949,3547409),(951,3252501),(952,881451090740431394915691765796),(954,139104127295679),(958,99135754586070623149162501),(960,3514649),(961,3547417),(962,3186971),(964,3350811),(965,3547421),(966,1117014766331559990),(968,232751467765222564116929134614),(969,3547423),(973,3219749),(974,3252517),(976,3350821),(977,3186983),(979,3252519),(980,3285287),(984,3481897),(986,3547433),(987,126034501461787381667758092),(988,67797889194714520402310277521419411497),(989,1783483730447679532),(990,124826092160020613624643610),(991,1819512527466643500),(992,1842030525603495980),(993,14352044320389790793794),(994,14499618272979467206722),(995,2515281263158786803703400460992540),(999,11732683208822041722910),(1000,869298644079050780),(1001,14942340130748496445506),(1002,124826092304153396034289690),(1004,11400556238304780271652),(1007,11474329710398745780265),(1008,11437445230550093045801),(1012,3547447),(1013,126035018123768025208995866),(1014,462800636228615779887016488839898437042180),(1017,3350845),(1020,99135754568056224505602065),(1021,3350847),(1022,130857454854279),(1023,3547457),(1024,3187015),(1026,10330424401798990340103),(1027,89464348038143194538647559),(1028,3318085),(1030,127558852673712),(1032,3252551),(1033,3285319),(1037,3449161),(1038,3481929),(1039,2941257),(1041,1040449724912705683),(1042,31133566489239492302766102),(1043,14610298737421724516418),(1044,1878068121400131634),(1045,1945622115810689074),(1046,1837536825943212090),(1050,3318097),(1053,2109625640725028670359478737354774),(1055,3514709),(1057,107598382910851808959569961),(1060,128655813943456),(1062,13134568226422474448964),(1063,10920940888539839660037),(1064,7084297404310278815774),(1065,1035932380182200488),(1066,5030612050569196355788775116439688),(1068,3318111),(1070,24093073512),(1072,13208413748962578186278),(1073,756685010740740136),(1078,3514721),(1079,1026900988382969956),(1081,900800198816596040),(1082,954843394345042004),(1083,864771401797632064),(1084,1134987379439861884),(1086,89464348029142593159110694),(1087,3481957),(1090,2109625644956453574011460675485704),(1092,3481959),(1096,963850593599782998),(1098,125356473286756),(1101,819735405523927094),(1104,1035908187637710950),(1105,684627416702812184),(1108,80273342496864),(1109,1860053722890649650),(1110,810728206269186100),(1111,126034354072493372836585513),(1112,1117012568181407864),(1113,574469467639090998014450401412),(1116,14905446628855839596585),(1117,6715326459403781218327),(1118,2150158270771006118239077379653636),(1121,9150409303414520447096),(1122,11437373174605322534943),(1123,1044962120432017577),(1124,1544768760739938326),(1125,3416445),(1126,247610980104290664207699984388),(1127,129757943226544),(1133,711654512695975969),(1137,136902687924377),(1138,129757875667113),(1142,8412584580857035210768),(1143,26296571794562482897608708),(1148,13208413752811003355174),(1153,106115489849489),(1154,999904682876256414),(1162,1387141674538803236),(1166,1892415),(1179,8296352310013454361379438493581316),(1182,544994935452770340),(1187,15385134050509878370341),(1190,7895918079571503816727),(1195,555397317154975466006884425784626829082628),(1198,1135012665455452224),(1199,1053948427958984857),(1200,15385147564608570695757),(1201,1035953266741813289),(1202,465523892125557326400555437718122614956036),(1203,123314344747336099095494722),(1204,107598235332395619655786537),(1205,4464575992129231691817),(1206,125732122626613409284243529),(1207,5131749241741892940382403631161385),(1208,1139539361538752701),(1209,118761550749765),(1210,881516070503235683983752314957),(1211,15237433991081509568534),(1216,122407650373614628820762655),(1224,12147720288),(1230,9298185943824139755625),(1238,99513923272769),(1242,62871706577752443885592712),(1243,106114684674208),(1251,4549814825290597214354594864633513172867235844),(1255,1139539361538695328),(1263,108211478896886720403791879),(1266,7969961814377993674887),(1267,8633945524590527905937),(1269,118761685827607),(1271,462801633332184016474644802302622160035846),(1273,68916889132202542184530077),(1275,262468981064678267941168398340),(1277,1032498818955718821412696924228),(1278,89464348029139843910148101),(1279,12544348975607361216585),(1280,14647012062339038109700),(1282,1116972980930379896),(1284,15827743316089871400992),(1286,977365239832690760),(1290,886472666474349641591039533065),(1305,105181121531399714988720156),(1311,37271592431024742972193084475093835429611324121116),(1316,900775457254449221),(1324,4549814825290597219311190835733957231352758278),(1326,31058303734153268455932658215818346623107611017220),(1328,12618036868861838114889),(1329,12618036870511105556559),(1330,1540282755446382614),(1331,128655814025388),(1332,3416421),(1333,28412966809682178847457288),(1334,3579060201952221798408),(1335,12618009843414641926169),(1336,118761685901510),(1337,3383639),(1338,2810185),(1339,886458763716739087168616841238),(1340,3383607),(1341,2547993),(1342,76473266007791357574488214),(1343,1265563178176782358),(1344,1540282755446104086),(1345,1396149973036736534),(1346,11437373172956055117855),(1347,118761685508249),(1348,3394592769463879655455),(1349,136901278269492),(1350,1067452076055625780),(1351,136351589564536),(1352,12147720312),(1353,13208364209916567396422),(1354,1121515614495211592),(1355,977347095474798616),(1356,977347096280104984),(1357,2810197),(1358,855780697969049742),(1359,12544240884268099321933),(1360,869283249036984350),(1361,7121159369465303056526),(1362,977365238222061640),(1363,977365238222078024),(1364,64987179143083960426365063),(1365,14899749023),(1366,14429986975),(1367,31133566520765789206003734),(1368,11363649245956354228265),(1369,1892542),(1370,15503728823),(1371,1040449725718405270),(1372,100616455315606),(1373,136903694819497),(1374,67797524066769768186090470068779073602),(1375,12282224790),(1376,3416405),(1377,10404369007379187195922),(1378,864738961506115607),(1379,1540278906014343187),(1380,7121168378863580069916),(1381,16711876809),(1382,1053948428160475305),(1383,8006697660043565269044),(1384,954869236693827668),(1385,1396146124410445839),(1386,972894631259349149),(1387,106115489931424),(1388,106115489980583),(1389,16711122996),(1390,206716306792489),(1391,139104864895060),(1392,16979525716),(1393,16979230772),(1394,262470492037476332793191841836),(1395,16040542380),(1396,139100301492276),(1397,16979525684),(1398,106115624304809),(1399,968384434159108228),(1400,103366241132713),(1401,1139538264442929327),(1402,106114684543129),(1403,3088693),(1404,99516272312348),(1405,12618036865012607426579),(1406,8560262140434176327816),(1407,1053947328648847525),(1408,3416373),(1409,139101979771037),(1410,12581165904211053658180),(1411,128655679742124),(1412,62870636653085369849487502),(1413,9297843613625530097688),(1414,1044941227764777096),(1415,725165861937872960),(1416,725165861937872926),(1417,886458763716739078921877053478),(1418,3383655),(1419,2941285),(1420,13171443699621292458022),(1421,999920078253432979),(1422,1044930232648499336),(1423,8560158544446727987336),(1424,106115624149152),(1425,1139538263033618601),(1426,1071984266475577509),(1427,1071967223843987592),(1428,905329639316308104),(1429,1139516820409262233),(1430,8560262144832491298952),(1431,31240779577655527425639675988981227375052806209540),(1432,108207347177530716070912096),(1433,89464347885020807342129157),(1434,1387141674270367780),(1435,2150183033198643116711202311913476),(1436,1134975279442411544),(1437,9150454357554480742416),(1438,1396149973036736550),(1439,1139539361270186141),(1440,12617996332616565071891),(1441,130857454403693),(1442,107598124629397786098835497),(1443,1697890048424689700),(1444,8412616123095850721344),(1445,1540282755446382662),(1446,76171108339870595209101516),(1447,36573843420999817516859428),(1448,127558852092039),(1449,136903559659604),(1450,28412966863738020437475350),(1451,28412966809694825110355993),(1452,1071984268556165296),(1453,3514697),(1454,2150187984958800258232302042628102),(1455,1053948427489239197),(1456,12544240884268099321929),(1457,98966516178969),(1458,32704555890997843541900107150508521062232009785348),(1459,130857723297873),(1460,76171108339870595208839340),(1461,22079807592),(1462,67102393593621030745907350),(1463,10330361346455935041553),(1464,8412616116498780954676),(1465,14899601567),(1466,8412616117598292582454),(1467,99135754459968184181399577),(1468,1053948428361834670),(1469,122052971855926),(1470,2924873),(1471,15827774833589406449732),(1472,2924841),(1473,31133566412661804285370376),(1474,1695934),(1475,18740379517029239962648584),(1476,12544222866021097775172),(1477,2433305),(1478,12751593567),(1479,26297162157928486757777430),(1480,15973490871),(1481,11437229051169768464409),(1482,869299194304913553),(1483,1396146124611698710),(1484,10330505466592283009046),(1485,89464237222577360865640456),(1486,1481701871268839432),(1487,89464237222577360865640473),(1488,8523260544995784310824),(1489,1139539361538744494),(1490,2941225),(1491,136904768675993),(1492,11437274089915827929119),(1493,87971199107081),(1494,15200585535083281694788),(1495,7822131103828367826967),(1496,104465886863513),(1497,130857454641328),(1498,1026918033095172228),(1499,124825649627337670324174870),(1500,106115154387104),(1501,963857191877664901),(1502,186923151433795),(1503,869298644079460476),(1504,13356163207),(1505,136899667066905),(1506,1053948428361777309),(1507,1035941177416278159),(1508,257522661627167870579594543126),(1509,272378244514514778272773226518),(1510,124825428261900238379884582),(1511,16711999704),(1512,12654934849062871531528),(1513,8486475169635688054937),(1514,8633945521841279074461),(1515,1053948427959009437),(1516,1053948428294553759),(1517,118210252169369),(1518,130857387474983),(1519,130857387212871),(1520,1531277205727518788),(1521,12282282007),(1522,12281241623),(1523,12953509911),(1524,106115154436256),(1525,2150098845719447346883892655210500),(1526,886468435123296013547863326727),(1527,1697908742404227094),(1528,421967749342159460831587756568784098344964),(1529,855787295844065437),(1530,12953510054),(1531,103366240837765),(1532,8117414171977224282269),(1533,15503769766),(1534,1892574),(1535,99135754491495030840434705),(1536,869298093987987615),(1537,104465886937222),(1538,1556591),(1539,16040517807),(1540,1499311),(1541,13208364209916567396390),(1542,869295345141809302),(1543,128655142781078),(1544,8560113501852780404871),(1545,36573843245363280944029721),(1546,12953510038),(1547,12654934852911363571720),(1548,12147720276),(1549,1818687),(1550,1396237938530377750),(1551,12282224793),(1552,9297978755151536250903),(1553,1053964370273730719),(1554,8486322015906839584791),(1555,9298185943824139460677),(1556,127558852591782),(1557,1396149973036482579),(1558,1396149973036507155),(1559,106115154305174),(1560,127007083511974),(1561,262472306053458110236139733022),(1562,65893578449967793822720146),(1563,106115690315806),(1564,9150589481488167305336),(1565,846844681832268996679970267158),(1566,124826092371712337643085874),(1567,89464348029149190027550728),(1568,128655813984433),(1569,108202698242201285109932073),(1570,118761685901513),(1571,981897982156210240),(1572,12618036865013211799574),(1573,11437229051169969717255),(1574,53199119357155448965939336),(1575,89464347894028006462652423),(1576,11437260579116945760281),(1577,1134992876326527001),(1578,7121294492295584456729),(1579,386605299826214757733571640212996665507844),(1581,138551350992993),(1582,128657760198828),(1583,105565263962209),(1584,1818831),(1585,14899667103),(1586,1135025316550377502),(1587,869298093987979421),(1588,1761487),(1589,869294244556415121),(1590,37480722203628425615786028),(1591,37480722203630075017445425),(1592,15571148998),(1593,15237433991081509568537),(1594,70729281737441757120159897),(1595,128657760116908),(1596,1004420928631373854),(1597,32038895664264827462058000),(1598,13134568226422339739653),(1599,262472305868950137102397882384),(1600,1022575348155624620312901427229),(1601,1639378441399271473),(1602,3099395317541934088198),(1603,999917329072070806),(1604,122058005332022),(1605,1531274456948449348),(1606,9335169515514481582200),(1607,129660762420795607546511374),(1608,136902083248192),(1609,14899749047),(1610,13208337187766832357414),(1611,1396146124343336982),(1612,11437229051170506792998),(1613,1337586683192983560),(1614,2109568691251464597811078703030280),(1615,255046176679795867854066466838),(1616,106112939196470),(1617,13208332683068297371689),(1618,126035128849273411609174061),(1619,999904682673963038),(1620,1396163716931960851),(1621,13208337187768912715823),(1622,130857588760753),(1623,257506036793998641153001570312),(1624,19949194611139032089935876),(1625,869294245563105404),(1626,6004321182859828938078344638955526),(1627,1932061834005889032),(1628,8486326528306989678726),(1629,13208337187768711503919),(1630,9297978721614351212598),(1631,15348127970173423058976),(1632,15385071003414905503812),(1633,106115489857681),(1634,574473094970082794893887996036),(1635,8560329690579020873862),(1636,1556655),(1637,1135024760351801409),(1638,15973343391),(1639,1433759),(1640,963875881762955350),(1641,108202698242201286787850313),(1642,107599010100150317097787465),(1643,981901280825409620),(1644,1607835650211070020),(1645,11437445232199360462895),(1646,11437445226701466550279),(1647,3456759802610970293228846808983953707041439748),(1648,215511728767022),(1649,106115154436265),(1650,120411020517574),(1651,846850122625723134857041223688),(1652,1035950524204638342),(1653,972895729294246041),(1654,128658364178609),(1655,1035941177416278153),(1656,1044961021591658672),(1657,999917878961954969),(1658,139102986404013),(1659,972895730301067417),(1660,1035950523265114246),(1661,8486475169636828758150),(1662,824251651280019591),(1663,12617996332616766644255),(1664,118757994471559),(1665,10773348927599706152964),(1666,1121527164670107745),(1667,255046176938135870873455444041),(1668,12618036868861838041110),(1669,127006546518191),(1670,252563344724350999821138575364),(1671,126456790704296),(1672,119311441600695),(1673,37480722203628425615786021),(1674,1121523864927010968),(1675,272378244514564324466885181462),(1676,12654934865557425012774),(1677,1053964371548692637),(1678,106115624304815),(1679,1035925232349929606),(1680,15200585535083281694728),(1681,831924723608170158329017245737),(1682,12617964804669589348377),(1683,8633945524590393688219),(1684,103374594950219900188172295),(1685,1031430429688012957),(1686,14899699867),(1687,119860593524832),(1688,103366643671197),(1689,4464580491881843695638),(1690,14899724463),(1691,20871848040),(1692,45640750174646680762785830),(1693,990910679573143685),(1694,421967749342159461738282148311800177803268),(1695,125906699329705),(1696,118211795476633),(1697,869287647956467848),(1698,7261830578286269596025549368918022),(1699,8043649699386536173714),(1701,1135013221117460604),(1702,1139540462862344349),(1703,1139516819939500185),(1704,1062977069368484009),(1705,106114214781081),(1706,968384432145899670),(1707,1842018981268332550),(1708,36573843357968116377640985),(1709,139101174407332),(1710,981888633220071579),(1711,13893091487),(1712,981897982155882520),(1713,1396220891536703510),(1714,2924853),(1715,118761685901462),(1716,15975272215088604815391),(1717,127008090284239),(1718,14899863751),(1719,128655344107679),(1720,130857588678828),(1721,972895727079465095),(1722,103374594981762692249214998),(1723,972895730300936327),(1724,2040039),(1725,10330505461644010897425),(1726,127557242003632),(1727,118207836004499),(1728,70126183859670450447646854),(1729,206716307021865),(1730,1071986467646464175),(1731,8781695141207319584934),(1732,16711876777),(1733,74961296977421648721526929),(1734,16711868617),(1735,1044931881915940903),(1736,9150634525732254580777),(1737,1581231),(1738,13909236889828251287559),(1739,12027736547755672788998),(1740,1400671166997897238),(1741,28412966877252667945951263),(1742,127006546518185),(1743,31133418915280303409061913),(1744,74961296977426596993638550),(1745,67103352950436192794558599),(1746,247617931981227831982626979893),(1747,107598235323386772274618404),(1748,12617982821817683009561),(1749,4464580470438883541014),(1750,12617996332616565317651),(1751,869299194304913561),(1752,164713947622700627054478782081040935804953),(1753,76170960756910256521871532),(1754,869299194304897177),(1755,8560113505701406646407),(1756,1121515609998917656),(1757,262463237744553761983627837444),(1758,8412679160296561352741),(1759,9298059812248247607377),(1760,262470492295739762522475372550),(1761,7383678546517717019819654160678953),(1762,1139541563179376841),(1763,262470492037476332790507159556),(1764,99135754568063921825587268),(1765,7121298999745381203992),(1766,7121298999746992775313),(1767,113945317250806005604073494),(1768,93698872323617310477033496),(1769,954848888547090457),(1770,116558701961241),(1771,1067474069577007261),(1772,1044962121572753543),(1773,19949194611139032425480196),(1774,119687567288493311217205314),(1775,56494339984085082945044353139148865565),(1776,990909029500002437),(1777,11437373172956055117849),(1778,972895727280873608),(1779,107598235323386772274356229),(1780,107598124516805045628854313),(1781,7969700589106730508424),(1782,17613609726801645310645872814238875652),(1783,108203325431501441642840071),(1784,36573843357957120254713887),(1785,130857387729062),(1786,108203325431501441642864647),(1787,89464348029142593159110664),(1788,118209782268057),(1790,6288309566936781686715703032684585),(1791,13909236883231651323929),(1792,59489240657964740403864085509127462950),(1793,13134550210374361653293),(1794,2150190453584401461496005454520324),(1795,212949263467218831024366600196),(1796,881444743842984925567394422825),(1797,138551350992960),(1798,36573843430019112808931369),(1800,8191327264457341788313),(1801,89464347903039054343864345),(1802,569517707998561919609278242966),(1803,3300654586388159899674493626128887334977028100),(1804,118761685573767),(1805,255046176864326375480163336233),(1806,272378244514577812723161440294),(1808,1328598175166021636),(1809,15975173135897138167840),(1810,15089828501747556081668),(1811,12148047933),(1812,13208422760010325221414),(1813,99135754491495030974652433),(1814,62871559003799853940744334),(1816,119989097627488584571437060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253a4f6cca71365 0x12f42fb4a25841e 0x1bb45214a518982 0x1e7c13c4c599472) (w 0x329e39d87450f4a 0x5826a4c6f5184d 0x340c14a460f8c1e 0x34343cf825f0e7e)) (q (w 0x19c442a4dfb8e8a 0x387e37a8a469c1f 0x10aa717c6f51471 0x340c14b4e3387f6) (w 0x1bd444a4e35852a 0x38e618383ee9c6f 0x4ec717872d1c6d 0x6424b88cc8277))) (q (q (w 0x38de39689949c5f 0x29a46868a15099d 0x10d445a8b15116e 0x38ee08189a4942b) (w 0xb7434b4e3d8276 0x390626685d09c7f 0xd52721c8990d2d 0xfe455943558e8a)) (q (w 0x2cbc39989a91332 0x1c943638c00965f 0x1cb425889b107a2 0x185421f8b710a5a) (w 0xfe410785b317c2 0x4044d58b2e87f3 0x15242b184350246 0x265c37d88b514e6)))) (q (q (q (w 0x34cc08f8941024a 0x12c42258b888963 0x22dc560861b07f2 0x155437c855f0b26) (w 0x4944cb846502b6 0x26645b1811f1282 0x158c699815d0e66 0x29cc45f886d0a92)) (q (w 0x23321fcc6fb116a 0x259c2ad861509ce 0xfe413c846b08e2 0x1cec3a287a50f3e) (w 0x4040ae815f1c4a 0x2b0446087b51356 0x49445f886d116e 0x10d469981230232))) (q (q (w 0x22d453985490ac6 0x10aa08cc1030df6 0x576200820f07a2 0x5740afc72d1361) (w 0x25045b187331332 0x38f409d81190bde 0x19a442a41198206 0x464081897882bb)) (q (w 0x26444d2413b8276 0xfe60098c0e84f3 0x27ca258c3071815 0x24bc58788558792) (w 0x1bb44d349f38826 0x30a25c4c9b1165f 0x283c51d86658cca 0x233271eca39181f))))) (q (q (q (q (w 0x38bc235825f1666 0x111c2338dc69667 0x391e12b8e3c9c8b 0x392659c86f11349) (w 0x158c2328c0f13e5 0x2662607c9a50a92 0x199452a4e4b8e66 0x1bc448c46659432)) (q (w 0x86442a4e4d91fa 0x1b0e361872490ab 0x26aa42ac85515f1 0x21547264af98b6e) (w 0x30544e5485585a2 0x16ec2e68dc69c9f 0x5c42745cd820e 0x5c00e8298909f))) (q (q (w 0x394e1bd89be9ca3 0x31fe2338c7f0945 0x7414a82571ca5 0x34cc089868b002e) (w 0x395637d88c10f6a 0x22e414b80cf00d5 0x7341f383e104d6 0x142428a846708e2)) (q (w 0x1d5c3d282bd0b9a 0x4d439d8745000a 0x41c0d181a7033e 0x1ed406e82231caa) (w 0xe4460876b0f26 0x1bec45a8a730ac6 0x22aa035cd330a92 0x283a0d3c6890d0e)))) (q (q (q (w 0x31fc51d87579862 0x290c2e585b9034e 0x95c1b4825f0de2 0x7472882950656) (w 0x1564111868b002e 0x2d6c46087b51a66 0x15242b18465117e 0x1bec45a8a7300d6)) (q (w 0x8b423884e280d7 0xa4c45585cd0f76 0xd9c1b58707034e 0x152420e83df07c6) (w 0x173c2dd81a90346 0x41c3a2873d0e8e 0x26420d1c03901ba 0x275c03581a98b9e))) (q (q (w 0x1e9465a45bb8276 0x264622084ce8e0f 0xa62192c3250f75 0x11146534c7f85a6) (w 0x18fc4574ca7803e 0x270231fc55b1086 0x32d272ac013139e 0x1d5272bc49708d6)) (q (w 0x396e14c8e59819e 0xb6e11182cf05b6 0x26624b7c44512dd 0x89c53e4e5d85a2) (w 0x89e0098931148a 0x1072638c66318e1 0xa5c1f3875503e6 0x1d1439e88b90f76)))))) (q (q (q (q (q (w 0x89c4e04e5f8446 0x88c12d8e5e844f 0x39863768a389cbf 0x398e397823118b1) (w 0x2952113c6ed044d 0x95c1138bfb97f6 0x1cbc1a688b90526 0xe742ce882c844f)) (q (w 0x3694113835f1156 0x22d4084854908d6 0x1bec460874f0f6a 0x42c3a28d5708ca) (w 0x89e39785b101ee 0xf7473081c91395 0xa643aa81f3083a 0x1ffc1a683591172))) (q (q (w 0x1cbc11187450f6a 0x343425e8a3e9ccb 0xe9c1ce829304b6 0x89c732835f0832) (w 0x1ed407b810b0212 0x355c37d88c10e9e 0x22ba113c72f0446 0x37c3158a3f9c7e)) (q (w 0x29a40898e63044e 0x42c09a86fb116e 0xe46ab889901ee 0x89e39785590446) (w 0x1cbc11384c31c81 0xe46ab88570212 0x1c2c39a42278446 0x23542a48da51156)))) (q (q (q (w 0x11c415b4e3f86b6 0x172c38589c71156 0xf444d9470b8a92 0x4c6b84e419246) (w 0x2c1e0098b069ae3 0x38fc385c70b0e69 0x22dc56088b506b6 0x42c07b87450df6)) (q (w 0x38fe1118d5711aa 0x398e2e585b9104d 0x1cf42338e658e6a 0x3dc0858d5711aa) (w 0xdfe583837e9ccf 0x391e3da8e470525 0x391c192c3290649 0x271c2388cb50eaa))) (q (q (w 0x15241a687350b96 0x1cf423288b71582 0x1cec3d28d5711aa 0x38fc73380f70216) (w 0x88c37d88c10f6a 0x2b0445a8e670e16 0x3dc3a286fb116e 0x88c6ab88d50216)) (q (w 0x24d44af89dc938f 0x38fe0098913138a 0x18ac45787190e69 0x89c71f89c70462) (w 0x22dc53481090ab2 0xe46ab88d50df6 0x1cbc5fd42278446 0x22e414b82571cc2))))) (q (q (q (q (w 0x110441388ab0e0a 0x119c23584971b4a 0x23043da88b50a92 0x271e1ad84650df6) (w 0x2fee34c86710c59 0x290c1148a39141e 0x3dc3a2873d138e 0x10fc11180390216)) (q (w 0x22dc56082270ab6 0x271e39785490df6 0xd6445c87b71cbd 0x1ede1118745069a) (w 0x10641d3839d1c2d 0x13c468687b706be 0x395c46684bd09de 0x1d3c3da87ff138e))) (q (q (w 0x1cec3d281351182 0x88c07b810b0072 0x22dc56082270ab6 0x1ede51e85490df6) (w 0x107450a81bd0fd5 0x1d5413581f308e2 0x1a5c14c82930562 0xd341ac86251172)) (q (w 0x1ed43ff86db0dbe 0x22643a281351182 0x88c01c873b0f4a 0x22dc534823109da) (w 0x365c18080ce83e7 0x370c04887bb0eaa 0xe9c1ce82990526 0x7cc1af84190836)))) (q (q (q (w 0x8c4222844b09da 0x1ed4084872f0f6e 0x29a4460876b0e9e 0x1d6c6ab8899102a) (w 0x42c07b80390e7a 0x158c113855b0446 0x2b0469988b514e6 0x7ce2a486fb116e)) (q (w 0x209c45587010e69 0x15242338da50882 0x5ac483435986b6 0x1be40b58e0e8837) (w 0x158c232855f0aaa 0x156c21f88b514e6 0x14c2a488b71582 0x78c0298a390836))) (q (q (w 0xc1c17e8531052e 0x1b5c3dd825b0c6a 0x44c39a871b0e06 0x232c46087930f6a) (w 0x38fc39e8135162a 0x12f468684ef0982 0x22dc560855b119a 0x158c1118d330072)) (q (w 0x152437d88b514e6 0x8ac1ae835905fb 0x235408580f70e7a 0x156c11180391aae) (w 0x22d45398563044e 0x1bec45b8ac11a66 0x4240f98e3f0a92 0xbf41d1825a8837))))))) (q (q (q (q (q (q (w 0x233425e8d0d1c7e 0xe445b8ac10ab6 0x29cc2b182231a66 0x1cd42a486fb116a) (w 0x14c41d882de8a63 0x233427884ef0526 0x1ed439d87a51cae 0x29cc2b180391182)) (q (w 0x156c1118d33116a 0x152437d88b71582 0xc943aa42df8e6a 0xbf429883a3052a) (w 0x1e9472b8e3f0e7a 0x2b042ad82230e76 0x158c6998039116e 0x1ed42a488b514e6))) (q (q (w 0xb7c39a86fb1182 0xfb410480b085fb 0xacc1588329030a 0x4d43c982df05fa) (w 0x1e5c3c387610fee 0x233426084bd0e7a 0x1ed439d87a51cae 0x29cc2b180391182)) (q (w 0x2b042ad8d33116a 0x88c2a486fb116e 0xe46ab88d50836 0x89c11180f70216) (w 0x34cc45a8a730ac6 0x4240f985490df6 0x95c5f18d328163 0x1bec46087b50526)))) (q (q (q (w 0x4ec0588231137e 0xbdc3aa82948413 0x88c39e87bb064a 0xbf61d1891485bf) (w 0x1cd41048ca505be 0x1d3c3da80f70216 0xe46ab88d51182 0x4240f98e3f0446)) (q (w 0x156c05884450462 0x22d45398563044e 0x22dc560813b1a66 0x32d2058c5490df6) (w 0x16ec5c441f38eaa 0x10740de81aa8413 0x340c1d682d7037b 0x96a113c1e9047a))) (q (q (w 0x6fc20e83ad073e 0xa641498755019e 0x6aa067c1e90446 0x33c20c88b902f6) (w 0x12f427384f11a1a 0xaf41138e57119a 0x140f487a50f3e 0x376c09a873b0e8a)) (q (w 0x88c104855b003e 0x1cbc20980b10276 0x1e2c3da87ff01ba 0x22dc56088c10ed6) (w 0x22d453985630072 0x33e69985490df6 0x11c40e6891d1351 0x16ec0cf85cd0a2a))))) (q (q (q (q (w 0x1e4c06e813b0446 0x29cc2b180391182 0x34cc2a486fb116a 0xf841f387ba833f) (w 0xc043aa8296837f 0x6743dd81cd0152 0x6fc0f4841d073e 0x315a0dfc2230e7a)) (q (w 0x106445c832b02f6 0x156c5b0844b037e 0x7a43ad82bd033e 0x4d439e8745000a) (w 0x88c00e822d1bb6 0x37420980b10276 0x1e2c3c987b50ffe 0xe445b8ac11182))) (q (q (w 0x1bec45a8a730ac6 0x5ee0678d330a92 0x104c05885bb1349 0xeb404581bc833f) (w 0x88c14c81bf0eaa 0x7ca0dec1e901ba 0x1e940de832b0f72 0x376c09a87470e76)) (q (w 0x156c5b0801f0896 0x33c0bd84ed033e 0x29cc58a85630072 0x1e4c3c58ac114d2) (w 0x22d406e87ff0f6a 0x1bec69988c1116e 0x4ec11185490e5e 0x125c65340b18162)))) (q (q (q (w 0x235439a40cf88d6 0xe9438d417b8e8e 0x32844eb419f8e06 0x2c60588d330226) (w 0x7320dec4bd1465 0x7320dfc2ff0602 0x6fc14982fb05f2 0xcba0dfc7930f6a)) (q (w 0x7a629c80cb8196 0xa4a104ce59052d 0x89e111825b05be 0x732104c2230411) (w 0x1d54183830903ce 0x343412d82971816 0x1cf43dd84c702fa 0xa3425142d78446))) (q (q (w 0xf7c27482fb967a 0x22ac2ce882d0ba2 0xd2c2a482311b4a 0x1eea180c55910ae) (w 0xe74184c29304b2 0xd2c1af8419074e 0x964569830a8653 0x1c1411088b907c6)) (q (w 0x156c45584411c8a 0x11ac35583011b4a 0x22dc56087e908ce 0x22d40d388bf16b6) (w 0x1d1c45387450a92 0xd2c37d88c10212 0x34f2180c22b0462 0x6f43f643a584be)))))) (q (q (q (q (q (w 0xe9468683e1897a 0xca4118822b0602 0x1ed43f4872f0212 0x22dc56088c10e9e) (w 0x1bec45a834b034e 0x1d1c42b873d0a92 0xca61c3882c8603 0x88c73243e78b3a)) (q (w 0x22d41a581a70276 0x119c46a85490df6 0xb3c1c387ba8833 0xa641af88ab04b2) (w 0x125c1ac82b7052a 0x11ac20c855b16c2 0x2b04460874f0f6a 0x22d41a581a7116e))) (q (q (w 0x1d1439e85490df6 0x88c180874711aa 0x69c38543598276 0x23543a288b50696) (w 0x2b041ac83010e8e 0x4ec11186fb116e 0x5ea20cc2310a92 0xc1c110441b8446)) (q (w 0x1c6c36b87030c6a 0x343412f87e10836 0x156c46684bd09de 0x8c4115835d0832) (w 0x69c58a88cb0fd2 0xd6418088b50696 0x1bec46088b71582 0x4ec111812b0266)))) (q (q (q (w 0x89c15b44198a92 0x1c341d183b11156 0x1d141a581a702f6 0xb7c184417b8446) (w 0x145416d87350746 0x5ec2a58d0d1b2e 0x424102841906be 0x23543cb830106b2)) (q (w 0x88c3a3873d102a 0x4cc098812b0276 0x23043b5874f0f6a 0x22d41a581a7162a) (w 0xc220bdc5490df6 0xd7c1d3839d1172 0xa3459e43018696 0x13a41c582fa8613))) (q (q (w 0x15642ce85d1105a 0xa5a17dc10910ae 0x88412c8b3d05f2 0x125c22084cf0e0a) (w 0x152411582fb0ab6 0xa6217dc4670696 0xee42ad82cf092e 0xbec1af838707ce)) (q (w 0xbee084834b0a92 0x398c38089910ab5 0x69c6d288ab05f6 0x119c3f885490696) (w 0x1d1c42b83e085f7 0x7a604881e886b3 0xb7a1f0c3050165 0x396a167c2cf070a))))) (q (q (q (q (w 0xa3c06544198446 0xbe43dd40cb8832 0x5ee085817a8837 0x69c45587011bbd) (w 0x156c24b8e3506d2 0x1ed415b8c590b9e 0x1a2c45b8ac11182 0x4ac3a2879f02f6)) (q (w 0x34cc099813b0446 0x22d4539856308d6 0x14c62a480b10df6 0x11145b087650b99) (w 0x4ac11184670a62 0x22dc5348ac10266 0x158c0bd813b0d16 0x152437d88b514e6))) (q (q (w 0x9e2298c0b11a66 0x22d4539856302f6 0x2c469985490df6 0x1c6c3568e288b3b) (w 0xa4c11e82d50562 0x67c12f8755064a 0x130c2778d0d1bf6 0x173c2ad88cd097a)) (q (w 0x2b0446087b50b3a 0x1a2c58a88b71196 0x22d4539856302f6 0x229c39e85490df6) (w 0x4ac3a2879f0e8e 0x34cc099813b0446 0x107211ec5310162 0x1b6c1b387d5033a)))) (q (q (q (w 0x133c39a83a503f6 0x25d43aa822d0b9a 0x185c39f8b4f0d0a 0x2c54686825f0306) (w 0xb56111874711aa 0xd9c1b4830b0f75 0x1d5c598436786a2 0xe2c2ddc36d04ae)) (q (w 0x1d1c2328363105a 0x131c09582230266 0x17362a485630a26 0x7ec3dd839f0839) (w 0xa4c3aa825906d6 0x1734455861f0532 0x132439e8b1506ce 0x8f416a85150a26))) (q (q (w 0x4cc3f48a690a62 0x1ed40d1855b0256 0x5ec34588c10ffe 0x34cc45a8a730ac6) (w 0x22dc560813b0446 0x68e2a480b10df6 0x1d541b581fb0839 0x8b41d68c3f0526)) (q (w 0x4cc09582230346 0x1a2c46087b50ffe 0x29cc2b1817b0276 0x34cc2a486fb116a) (w 0x1cd411e85310162 0x88c099874711aa 0x2c4699812b0276 0x7ee35681828347)))))))) (q (q (q (q (q (q (q (w 0xb563a388a71a1a 0x144c45c83510b75 0x105c19182d50992 0x2c5446087e906c6) (w 0x22d4539856308ca 0x14c43a285490df6 0x88c09981a3047a 0x2c4699812b0276)) (q (w 0xdb41c588aa8347 0x23540d187348647 0x4ec11181330e8e 0x68e0588d330256) (w 0x1c043108c810e35 0x343412f8b65169e 0xd9e5398563162a 0x188412c819f0f75))) (q (q (w 0xe7e14c8297045a 0x24421d6caa102d5 0x14c1d6890702ba 0x132423889d7073e) (w 0x157c2aa86f906ce 0x1ed43f481310226 0x158c23288cb1182 0x4ac39e88b514e6)) (q (w 0x25841118d330266 0x1a2c2e7855b087e 0x152437d88b71582 0x343465582d482bb) (w 0x2434550843086cf 0xcbc56181aa882f 0x30f2047c207011e 0xc941a8819f0e06)))) (q (q (q (w 0x275c20b839b011e 0x32941b384c70992 0x25842ad815d0642 0x8f40d1872f0b9e) (w 0x23043c581310a62 0x2c5445b88cb1582 0x29cc2b1817b0d16 0x1d6c2a486fb116a)) (q (w 0x1cf43e687970f0e 0x2c469981330256 0x6aa047c13b0446 0xd441c2836d0712) (w 0x97c3aa80c7064a 0x12f42788d0d1bf6 0x88c39e8559119a 0x1c0c69187c0818f))) (q (q (w 0x133c3e288ab1062 0x167473185b908c2 0x88c23384a309d2 0x394445f8b5b0276) (w 0x22dc560801f0ab6 0xda40d3825f04b2 0x23043da8017052a 0x29cc2b1808f003a)) (q (w 0x2c437d88b51a66 0x119471e415d8a92 0x1bec45a8a730ac6 0x303c48641a38a92) (w 0x5740d1420793ae 0x5c14a825f04ae 0x23c00e88c10f6a 0xeea0aec0b10df6))))) (q (q (q (q (w 0x20d43de853d0656 0x226444b859f0fe6 0xb4c34b864118de 0x2b943c484388347) (w 0x68c4ff8a590e32 0x15242ad84670946 0x1ac4d241a385a6 0x37c36b81a3040e)) (q (w 0x69c0ae8de718fa 0xdac12f83690b62 0xa542ad825704b2 0x7c00e8e51020e) (w 0x158c0bd808f002e 0x2b045348a7316b6 0x22fc09881330f6a 0x34cc46088b7116a))) (q (q (w 0x88c2a480b10df6 0x30544e2406b8276 0x2c637689d8811f 0x1bb4487415d93c6) (w 0x68e0b7891902f7 0x81e52386ed14b5 0x69c4ee834b011d 0x8f66ab8966811f)) (q (w 0x44c0d1436788ce 0x156c24a861503c6 0x88c399808f06ce 0x2b0445f886d0226) (w 0x34cc2b18039116e 0x152437d88b514e6 0x1be42af84930b1e 0x9aa047c72d0aaa)))) (q (q (q (w 0xd6c0c28293037e 0x7320d1c7b5069a 0x22ac416838f0716 0x4d430987930346) (w 0x1cec3d2873d0f0e 0x29120d1c22301ba 0x19920dfca111862 0x2cf412b81bf0dda)) (q (w 0xd2c455882d0716 0x298c28a82b70346 0x3743a284650fd2 0x88c53985630072) (w 0xd6c19281f28347 0x1cec3d2873d069a 0x7d419741bf8446 0xe2c15982b9039a))) (q (q (w 0x6fc455882d071e 0xadc39e87cd026a 0x6fe11180dd0e8a 0x20b41f3838b1bf9) (w 0xadc0df834b1156 0x259c53185150346 0x355c3a28733040e 0x88c2d980dd0216)) (q (w 0x1d3c3c987b50fd2 0x158c01c81091182 0x152437d88b514e6 0x27620d1c08f1a66) (w 0x2fec4e841bf9caa 0x6fe37681be83e7 0x1be448c8d8b11e5 0x6fc103c1130abe)))))) (q (q (q (q (q (w 0x88c2aa813503ea 0x42c06e8039037f 0x3102197c1e30e66 0x27641e8842d17e6) (w 0xd9e009893112a2 0x3c43c43898dda 0x1ca42ff800b0022 0x18b425a86c10a7e)) (q (w 0x308450c8a4d0ce2 0xa4c1ee82290712 0x1cfc12f87e100a6 0x1fa419783630262) (w 0x119408488c10f6a 0x12f468684e5087e 0x139c30a81e30e66 0x158c01c810b119a))) (q (q (w 0x37404788b514e6 0x2b042ad82231a66 0x22fc4368549116e 0x4ec03581a30df6) (w 0x1ccc0df432f8026 0xf346b741bf83c6 0x316c610893b085a 0xf741f783810712)) (q (w 0x4c412f87e11626 0xcbc19081bf06c6 0x343430a873303c6 0x23343fb84bd09ce) (w 0x156c06e810b0e7a 0x23043f482230346 0x42445f886d162a 0x158c01c88b71582)))) (q (q (q (w 0x152437d88b514e6 0x4ec035808f1a66 0x23e035872d0026 0x24ea0d1c73300d5) (w 0x393421886f10432 0xc845c482d10fa2 0x23043da801d0532 0x4ec34580170df6)) (q (w 0x170c2e081a3011e 0x139c30a41a380d6 0x33c09a88cd03d6 0xe400f80dd0446) (w 0x6fe3788b88819f 0x78c0df816f1231 0x124c24a858f0c2a 0x44c2af85550df2))) (q (q (w 0x156c45a8a730ac6 0x21b42a488b71582 0x68c69986fb117e 0x6fe09d806b011e) (w 0x37ec30a81fd0ea9 0x88c46684bd09ce 0xb4439681be85a3 0x7c01c868b019e)) (q (w 0x29cc436855b0ac6 0x22fc06e87b51582 0x34cc46088b7116a 0x1ac09d85490df6) (w 0x210a047c1a3011e 0x22642df8559147e 0x34cc01c82231aae 0x152445a8a730ac6))))) (q (q (q (q (w 0x33e37d88b714d2 0x68e14c87b91969 0x6fe4d98b070391 0x2840058a671709) (w 0x390410c81af044a 0x4c1bf88ff1246 0x7340bb837f1396 0xac412b83ed037e)) (q (w 0x21f42cc82cb0566 0x32406284cf1b86 0x7d430a85091b2e 0x4d40d187550186) (w 0x13b43c987b50226 0x1fdc44c88150462 0xe439d87a50e7a 0x333c13f40c58446))) (q (q (w 0x5ac3348c2900ea 0x24045a4894513b6 0x2f400380a08193 0xb240c581dd035e) (w 0x319c112833f066e 0x30c44a989330802 0x100455940a18026 0x6fe50989490347)) (q (w 0x7265a783850649 0x6fc0508c311221 0x309c6188a548143 0x3240e482570142) (w 0x18540f182030186 0x34346cb839b0a0e 0xd2c098854b06be 0x44c30d80c506c6)))) (q (q (q (w 0x22fc4368b150fd2 0x355c40a84650212 0x1ccc111873d0f2e 0x34cc01c810b01ee) (w 0x1d3c45a8a730ac6 0x29a427688c10f6a 0x156c2258b610462 0x2b0409d806b019e)) (q (w 0x23c2a486fb116e 0xeea050c06b0e5a 0xdac07287bd0e66 0x1e8c3f9826b0262) (w 0x190444788990f0a 0xb4c17b80391906 0xa5436f86d70c2e 0x743a18de718fa))) (q (q (w 0x16fc2e1868b002e 0x23c035813b0b66 0x23043da8d330142 0x29cc2b188b714d2) (w 0x3162a486fb116a 0xb5c0458e030355 0xe340be88ab0e0a 0x133c29d86170f72)) (q (w 0x7ac30a85091b2e 0x1d1458a8135057a 0x1d1c41b8815000a 0x2502045c2230072) (w 0x81c37889a90346 0x276a064c1311cba 0x322067cb491862 0x18540f181fd0aaa))))))) (q (q (q (q (q (q (w 0xe43a388151b2e 0x1a2c04587330446 0x2d842ad844f0896 0x29cc2b180c51582) (w 0x22dc53488bf10da 0x23043da87930f16 0x28437d88b501ba 0x152409d806b011e)) (q (w 0x100439240c99a66 0x3974659894101cb 0x1aa45a782f50452 0x1ee40c1825f05aa) (w 0x22c09880c914c6 0x23043c587930f6a 0x22fc4368b1514d2 0x112c035873316c2))) (q (q (w 0x156c22787470d16 0x23c45b8ac1018a 0x22d453985630072 0x4ec11185490df6) (w 0x1cb40508d3301ba 0x318c4a8406b80d6 0x3912045c6ed1382 0x355a047c44108da)) (q (w 0x23c2678567025e 0x28607b85490882 0x253a062c5f50be6 0x313a064c9bf18c6) (w 0x4bc2b38135806a 0x17d42f984cf1aae 0x88c22580c90a92 0x18fa0bec2310bce)))) (q (q (q (w 0x5f40d5ca691582 0x29a411884ed0a92 0x6fe5fe895282fb 0x37d40df8c631911) (w 0x6ac2258ddd0e7a 0x22d458a85e70a92 0x22dc534823109da 0x88c0be85ef0df6)) (q (w 0x29cc46087b5116e 0x3dc08586fb116a 0xdc018829482fb 0x256a09ac1350ace) (w 0x17bc04589cb18c6 0x256a045c5e718b2 0x290c0d5cc630bde 0x22c2f3817d1396))) (q (q (w 0x2762045c13b00d6 0x24ea0bec9c11926 0x278c48c89cb12be 0x14c14b41bf8026) (w 0xf7c18484a08393 0x20b4288850b06b2 0x22ac2d188650bee 0xc0411583a509c6)) (q (w 0x2b043da87e9118a 0x69c45f8b5b116e 0x1d146ab8109116a 0xd2c6ca80f70e7a) (w 0x1d3c08582230a92 0x3432101c6fb1182 0xac61b8820784be 0x4c42fa80c50ace))))) (q (q (q (q (w 0x31607b834b0a92 0x1f8431c83070d59 0x369415b82bd84be 0x13042d189571156) (w 0xd2c0d38b15098e 0x20b2168c8a70a92 0x18e427188ab0716 0xb561a58b15167a)) (q (w 0x138c1af83291155 0x128416a825f051a 0x1444285851706b2 0xb56432834b0bee) (w 0x1d146ab810905a2 0xd2c0d380c501ee 0xb5e1118a730a92 0x159c1b882fb040d))) (q (q (w 0x29cc2a482d50262 0x1cf46ab81090696 0x156c2cd81bd01ee 0x1ed43f4820305ae) (w 0x22fc5ad88b71582 0x355c42b8109116a 0x23043a7810b00d6 0x152437d834b1b2a)) (q (w 0x80e09d82230116 0x2762103c5610561 0x10041b341f383e6 0x7cc376895111da) (w 0x30840d18a5483e7 0xa2c06681f313c6 0xd7c59e8229051a 0xae41c3838b0166)))) (q (q (q (w 0xd8c27188ab105a 0x81c2b382bd0696 0x110427384f10e66 0x37744b3855b087e) (w 0x80c2f785ed0bd2 0x1cec39e88a70ebe 0x88c08480f71aae 0x1dac3f4806b0276)) (q (w 0x2c5453988b71582 0x69c460874f0216 0x1bec1a58d95116a 0x7a2066c08b0a92) (w 0xb6c0488419051e 0x1cdc3e487590a72 0x8c412c80b30446 0x1114225873b0ebe))) (q (q (w 0x88c39b8795040a 0x8c4167887c8167 0x68c41b80b28347 0x15241a581a7088a) (w 0xb6c04880ca8167 0x964059850b0a32 0x112c06282050346 0xd2c0d38a73088a)) (q (w 0x355c08482310a92 0x1cdc3e487950eb2 0x1742059c22301ee 0x156a065c0df0b36) (w 0x8c42a480cb0166 0x88c6ab88570212 0x37744b38a9e8167 0x1cf418080b30bda)))))) (q (q (q (q (q (w 0xd7c07b8d570e8a 0x69c6ca80cd0462 0x1524045834b0216 0x22d4035813b0446) (w 0x1dac3a787b50fd2 0x22dc5348ac11182 0x30544eb408b8df6 0x32e3578df28167)) (q (w 0x275c066cc93137d 0x1cb40d1c5e701bf 0x1ac045872f03d3 0x11b402d849e83e7) (w 0x81e12f86388407 0x96459e82f90411 0xd2c11580910442 0x24611187370eb2))) (q (q (w 0x1c0c048871306bd 0x81410384e31156 0x145c2fa849b0e5e 0x398c288850b0a32) (w 0x1fa42e085590b96 0x2d6c58a876b0f6a 0x22d40d38109117e 0x1cdc3ca873d1aae)) (q (w 0x15241a58d9501ee 0x23043a7810b0446 0x1fa416840918df6 0x42c07b87451582) (w 0xd2c6ca8d571182 0x1bec45b8549116a 0x219439685f6840b 0x88460d830a8517)))) (q (q (q (w 0xd7c1158291051a 0x1d3c3f485e70446 0x88628b85190696 0x96459e82f90525) (w 0x8841ae83b10f7e 0x81c27188ab0e06 0x142c28b84530942 0x81414584bd0a22)) (q (w 0x202c048855b018a 0x88c07b8d570e8a 0x1ed43f4806b0276 0x22fc5ad8b1514e6) (w 0x42c45b8ac10116 0x365445a81a71182 0x7cc2a486fb0696 0x21f417c8b3c8123))) (q (q (w 0xec43a287bf04b2 0x8c41af80f70746 0x42c0d38d950122 0x1d3c04581f30696) (w 0x230445a87e90f6a 0x4ec11185490df6 0x2460a488a88117 0x38d422988090f3d)) (q (w 0x159c01880370942 0x31600085110a16 0x16c71a80370acd 0x1f4c59b879f08da) (w 0x2662000c001018a 0x21e20f9c9971926 0x1bd452642058292 0x46e342219362))))) (q (q (q (q (w 0x882145c5f30bea 0x88604589a50de2 0x179c4cb8c631281 0x307c4a2428d8bde) (w 0x1bc4146428f9202 0x4ec11085ef1672 0x30aa110c08b00d6 0x6414a428d8256)) (q (w 0x8665487470042 0xa464d380cb1351 0xac600f808f1a19 0x95c12f80cb14a9) (w 0xb3e01a8e34857b 0xb3c2b342d184ba 0x1e6c39d813304ba 0xb5612f8478859f))) (q (q (w 0x200c16880211002 0x13344ab84530f42 0x8440b642d78982 0x24344a7858f11d6) (w 0x339c02980670423 0x4c53342db8926 0xb2600982c885f7 0xfca180c01314f9)) (q (w 0x4c5af43098026 0xca60098b688617 0xf0a197c013167d 0x4c5bc43598026) (w 0xe1e0098bc4870b 0x2f521c4c0131699 0x4c5ec438d8026 0xeee0098afe874b)))) (q (q (q (w 0x308a1e1c0131745 0x4c20243e78026 0x2e009800a87db 0x3a1f9c01313cd) (w 0x4c008400f8026 0x10160098cac8023 0x310220cc01318b9 0x4c42444398026)) (q (w 0x12560098cec88a7 0x2f5a264c013139d 0x4c15d44cd8026 0x14c60098c768577) (w 0x346a29ec0131a4d 0x4c19e459d8026 0x167e009895e867b 0x31d22dcc0131599))) (q (q (w 0x4c6d945bb8026 0x1746009872a8b9b 0x31ea009c01312e1 0x1e7464b8325059a) (w 0x4d416884e106a2 0x203c158808f1b2a 0x1ed43f48549059e 0x7c45a8a731182)) (q (w 0xac61a888aa811f 0x26a2168c3510645 0xc8e4a089990cde 0xc8a31fc7cf1155) (w 0x179c04586658de2 0xa240358e610bde 0x1b7c183836c8d17 0x97c10386370d5a))))))))) (q (q (q (q (q (q (q (q (w 0xdcc1f082088d57 0x7f43558561018e 0x139c22084f10eaa 0x17bc3b5878b099e) (w 0x1ac73085e90bda 0x1d7c01088a71962 0x1e6471a8549059e 0x29cc58a8bed0e6e)) (q (w 0x88c3f48ca9116a 0x7c12f808b0232 0x88437d88c10f6a 0x81a1f0c2890e12) (w 0xf8426186851666 0x1a2c12f8ca917da 0x1ed43f481190446 0x22d458a8a731182))) (q (q (w 0xa2438482210df6 0x1c24376889487c3 0x32a4427810c8d17 0x97c34583228e0b) (w 0x2be43e1876d0e0a 0xf842ad85c30b7e 0x464111808b0a92 0x23043da87e90bce)) (q (w 0x88437d88b71582 0x17a42f685ef0e12 0x1ccc144806b1cc2 0x18fc14642219cc2) (w 0x843a3825901c2 0x114a010c7fb003e 0x278c4ad83e18426 0x22c39689b11232)))) (q (q (q (w 0x1ac2f782210232 0x1cb452d463f8512 0x24609f80908d17 0x38d2385ce1f1355) (w 0x13842b380370062 0x159a018c1351a06 0x6840e3470d88f2 0xe141b0419d833a)) (q (w 0x18fc0d1806a838f 0x11b416b41a38512 0x152409980010ace 0x464111808b00d6) (w 0x23043da87e90512 0x22d453988b71582 0x637d88bf16b6 0x1be42aa855f0421))) (q (q (w 0xda471a805300ce 0x1ed404581190226 0xa2424986fb1182 0x1c6c16c8c7e8423) (w 0x38d412c87bf076a 0xd4410885671c5e 0x133c3cc85a31156 0x1cdc3a288cd09c6)) (q (w 0x232c03580010e8e 0x1ed445a8a73116e 0x88c04586fb1182 0x8462a482890232) (w 0x159c466811305b5 0x3d41088511018a 0x1be42a4855f0aaa 0x1ac08c82230116))))) (q (q (q (q (w 0x23043da863f0512 0x22fc5ad88b514e6 0x7c2ac81a30df6 0xe0c34a871a818b) (w 0x1fec44983ef0566 0x168c45584e308c2 0x32a414682591866 0x14440008cb101c2)) (q (w 0x152406288ef0ace 0x464111808b00d6 0x23043f4863f0512 0x22d453988b71196) (w 0x7c2ac81a30df6 0x2efa000c63f147a 0x1004394842b0d76 0x8840008a42818b))) (q (q (w 0xc401040018c7e 0x21943cd86191026 0x29cc2fb885b10be 0x12f42608441003e) (w 0x22c03585490002 0x18fc14481190446 0x23043da87e9116a 0x28ea000c1a30df6)) (q (w 0x10aa018ca390196 0x307445542118792 0xa2c15b82db81c2 0x1fa42f382231302) (w 0x22fc5ad88c10f6a 0x464035808b003e 0x29cc00081310512 0x15240d186fb116a)))) (q (q (q (w 0x307430c88aa856f 0xc0708479101e 0x1fa42f38223011e 0x11042f985f51182) (w 0x159c035870b056e 0x22d453980010262 0x22c2a481a30df6 0x290a000c2890232)) (q (w 0x166c1118c330b96 0x884144806b0232 0x2b04000855b0c7e 0x23e2a486fb116e) (w 0x23bc42782570061 0x464111808b0b9e 0x156c46087b50c7e 0x159c00088b71582))) (q (q (w 0xa24035808f0a22 0x68c37d88b514e6 0x18fc1108a430a92 0x23e38182b08063) (w 0x5c7288d230945 0xac416d810c8563 0x9645ae808f0f7e 0x1184417870504ba)) (q (w 0x398c4c087c30ede 0x31642b385cf0b96 0x22c01881310bea 0x18fc2f381190446) (w 0x29cc46087b50fd2 0x166c45f8b5b116a 0x22dc56080010ab6 0x1ac2a481a30df6)))))) (q (q (q (q (q (w 0xa24045870b0512 0xc614789b28003 0x24ba147caa11219 0x145c35542b18432) (w 0xb5c2fb42b7840e 0x18fc15b851108d6 0x1ac167889d10b6 0x213c65885cf0ab6)) (q (w 0x22c08c82230f6a 0x29cc58a8bed0512 0x412f8ca9116a 0x2b040d188c10fd2) (w 0xade2a486fb116e 0x6ec0e280c70411 0x31242b384e709e2 0x1524098828b06e6))) (q (q (w 0x2d6c3b5878b00d6 0x1ed44278cb1117e 0xa2404581190446 0x22d45398b1517da) (w 0x23043f4825f1952 0x173c2ad82b70df6 0x32a45f6884f1962 0x22c2a481a304be)) (q (w 0x414481190446 0x2b0446087b50fd2 0x22d458a8a73116e 0xa24045870b0df6) (w 0x6110863f1486 0x10aa063c00b1159 0xf8c3df41a38fa2 0xade39780008517)))) (q (q (q (w 0x104c15b8c5b18b1 0x1382000c2210002 0x4bc0ce856705f2 0x204439e80ad1bea) (w 0x2b64138c3315ca 0x67614481e900d5 0x275a0f4ce03076d 0x88648689a513e6)) (q (w 0xd84013853d035d 0x9e30d82190792 0xf4c1ac8c070ba1 0x26944df892f06c2) (w 0x676397819c856f 0xfbc30e83830e35 0x17cc2d187fb0042 0x96412f8b5d14b2))) (q (q (w 0x88c0018ca9051a 0x1ed43f488b50232 0x2d844b088cb1182 0x360c45b8ac10ab6) (w 0x14442a48001033a 0xa5a010c28900d6 0xd441b9822d0836 0x365412e8135006a)) (q (w 0x840868cb10ede 0x156c22788ef0ace 0x464111808b0a92 0x23043da87e90512) (w 0x22d453988b71582 0x86000819d1b06 0x43657283e91865 0x186c2e085b10441))))) (q (q (q (q (w 0x8414481190116 0x9645a740218002 0x23c110c2df0f76 0x1ed445a861d0d26) (w 0x88c39e8d831182 0x23043da8220859f 0x886111873d1b06 0x88436b83b50e35)) (q (w 0x4d4167819f0c4a 0x232c53488c10f6a 0x360c45a8a73116e 0xdcc1828208833f) (w 0x275a110c259192e 0x275a167c90d075a 0xa5c16bc321082e 0x88408982cf00a6))) (q (q (w 0xe6c0d081a50a72 0x209c2f985a30e36 0x23043b587b50fd2 0x377441988cb0c42) (w 0x1eec12c806b12c2 0x187c04782230e7a 0x41c0cf822d116a 0x2b045b0855b01ea)) (q (w 0x842e78d83116e 0x42a482890232 0x14c1674221833a 0x1b6c1b682f9073e) (w 0xb3e12c85cf0e36 0x6840d282d70411 0x159c08982cf0736 0x144428585190bea)))) (q (q (q (w 0x37743dd82590442 0x1fa403582230e7a 0x2584460876b0f6a 0x187c047822d14e6) (w 0x41c0cf8621116a 0xa2408c8b6101ea 0x173c2a48ac10ab6 0x360c45b88cb0042)) (q (w 0xafa0d0c001033a 0x1cb464b80ad0be6 0x144401a871b052e 0x9742b383730db6) (w 0x23c0d081331b2a 0x67c116861f0c42 0x2d842ad80f5020e 0x1ac2a480210b9e))) (q (q (w 0x1fa414481190446 0x2b0446087930f6a 0x29cc45b89611196 0x6746c188b5162a) (w 0x389c38d40218002 0x8a401389350b9e 0x244c4d589dd09da 0x46401086830d12)) (q (w 0x232c53482890116 0x1cbc0008d83116e 0x6fc37881f28043 0x179c08c808b01ea) (w 0x9e010828900d6 0x4d401882291ab5 0x377459c873d03e6 0xc62f382230bde))))))) (q (q (q (q (q (q (w 0x32cc4e58d0b14a9 0x8a472e81f30de2 0x209c39e81351bea 0x88c72485f50be6) (w 0x112c01380310bce 0x464045806b089e 0x1ed401080010512 0x22d458a8a731182)) (q (w 0x2b042ad85490df6 0x9e2a486fb116e 0xc0958b650e19 0x138417c87be8063) (w 0x159c1a88373045a 0x365412e81351bea 0x2044018873d0266 0x17b42f48ddd0fa6))) (q (q (w 0x29cc46087b50fd2 0xc66c188b5162a 0x275c14781a30645 0xf742888b5d0be6) (w 0xa3407a856704be 0x1524001812b1952 0x3802001c5e70446 0x60c12f82d11c72)) (q (w 0x2952056cb150c2e 0xa3c378895b018a 0x152405689d70646 0x23043f488b50bce) (w 0x17cc41340c59b06 0x88c3fb80c50bea 0x1fd4062419d8896 0xbe408687530be6)))) (q (q (q (w 0xdcc116851109c2 0x4d46fa856706a2 0x1cf40998d9504ba 0x2c543da819d1022) (w 0x88c22780310006 0x2b045b0855b0896 0x22d45398549116e 0x46c188c10fd2)) (q (w 0x1ac0458021004e 0x7ca001c2890232 0x16c42f385c310aa 0x186c010800304f2) (w 0x464035808b0002 0x215419140278512 0x170c4b387fb015a 0x22c2a485ef0bda))) (q (q (w 0x186c2f381190446 0x1ac00185b10042 0x23043f488b50512 0x9e400080271b06) (w 0x1ccc144808b0042 0x40108a428003 0x1abc4d440038de2 0x22c00189a4804f)) (q (w 0x21e2000c2890002 0x3c45040038022 0xf9a018c00b0022 0x26aa035c727081e) (w 0x296c144808b0de2 0x23ea000c0210002 0x2462010c0010276 0x24dc267408b8e5a))))) (q (q (q (q (w 0x156c5de80f10896 0x276a056c5490202 0x237a062c9c31926 0x4366ce892318d6) (w 0x3140868ba1019d 0x119401a816103fe 0x133c39e8e250ace 0x3f4078844b104e)) (q (w 0x29cc080855b015a 0x22d43c18ac107aa 0x152437d88c1116e 0x17b430d85e70002) (w 0x1cb44ad40cf8bd2 0x8404580cf021b 0x46635b8384819f 0x23dc20087291b96))) (q (q (w 0xd4307413b9202 0x2b4692844b16ba 0x2b045398b610ab6 0x230445b88b50f06) (w 0x2bc09d81250df6 0x17b42f480cf06c6 0x33e2f380010a92 0x10045f483850855)) (q (w 0x240447b88ff051e 0x67642e8a928277 0x112c61985110a2e 0x67e2a4855b177a) (w 0x112c31186910e69 0x4442b384351866 0x217c42c87a911a6 0x185c00085490bee)))) (q (q (q (w 0x144428b8a928223 0x29cc58a887f0222 0x4460cf8839107a 0x8420cfcba110a1) (w 0x3140cf8c37144a 0x3f4000811309d6 0x68661b85c6833f 0x159a0d1c40d06ed)) (q (w 0x112c6198511033e 0x2b041ea8a730ab6 0x44437d88b7116a 0x99a088c5e70a92) (w 0x1d141aa87ab0572 0x185c549863508ea 0xc0c6f78354833f 0x229c0cf86ad0572))) (q (q (w 0x2c5408080e1126e 0x152445b88b51052 0x22d453986170002 0x68a070c3570df6) (w 0x6844a289b31742 0x132c2d180e1018a 0x179c0008111098e 0x16e2062c0cf0276)) (q (w 0x1004217842b077a 0x38648088f7051e 0x2fc43df83650961 0x1fbc0f4871b0d26) (w 0x20a439b874506a2 0xd8c057861708ea 0x4464658a69024a 0xdcc0f183dd1641)))))) (q (q (q (q (q (w 0x2974694803b02c2 0x2bc1ab8a430222 0x1e0c3f4812506c6 0x34940808b151182) (w 0x3c407e88b514e6 0x22dc560855b0896 0x168c4eb85490df6 0x349422585111866)) (q (w 0x22d45608a730ab6 0x2bc07086fb116e 0x152406780c506c6 0x2b46d840c58042) (w 0x22d45608a7316c2 0x152454486fb116e 0x179c48680df019f 0x3142f985f50bde))) (q (q (w 0x22c081815e818b 0x324c47f408b818a 0x2d8c2ce894081c3 0x38607081030277) (w 0x168c3948111004d 0x26c44a08c330802 0x3f4078844b0a22 0x4042ad8d250206)) (q (w 0x1fa45608a73162a 0x1bec46088b7116a 0x3841b180af121a 0x22c06285e70a92) (w 0x26640818900804f 0x38671d890c8117 0x31404580270bde 0x3161f0893e804f)))) (q (q (q (w 0x354c4ad41118002 0x9c088872d033f 0x56c14784528223 0x44601381110343) (w 0x25e4084859d123d 0xd2c6ca41a5927e 0x1cb40cf8994837f 0x253a0cfc0270002)) (q (w 0x40d2834315ea 0x9c0cf81110bce 0x1444285849a8223 0x4460888e0a833f) (w 0x26220d2c1bf1aad 0x1adc14341e98002 0x2c7c59483290b9a 0x1d1c043867b005e))) (q (q (w 0x25845b084cf141e 0x56c111861b1582 0x46421442098686 0x19ec58f82fb0652) (w 0x28ea08cc343010e 0x283c624821197fa 0x4c410488450232 0x37c08380f51926)) (q (w 0x7a430d85490562 0xbea07aca4308a6 0x8262178431078e 0xce41c282fb0855) (w 0x25ea104c2090662 0x247c6ab859f037e 0x22dc4b08109099e 0x15244ca89790df6))))) (q (q (q (q (w 0x8860ad82230002 0x2694133c1090561 0xbea15cc5ef051f 0xd0c2178431079a) (w 0x42416bc92f059f 0x2a6c62442db934a 0x17bc15c82da85bf 0x17cc2f380f50442)) (q (w 0x9c08885ef0bea 0x9e08885ef13ae 0x293448c8c551a7d 0x3d601380210e5a) (w 0x3f451c8d2b125d 0xf1c20c4111921a 0x44401042219a7e 0xe1a07ac0f5004e))) (q (q (w 0xd0c3948c670d6e 0x42447a81118802 0x8447e82b991ee 0x40c088894085b7) (w 0x179c2f782db16c6 0x1a7417d41118042 0x3d4088890c85b7 0x4400780c6860b)) (q (w 0x44471d8304818f 0x17bc06240f581ea 0x2622062c00103d2 0x179c2ce893f0bde) (w 0x4464bc8109123e 0x31607a8001018a 0x28e2086c5ef0219 0x2bd408642218442)))) (q (q (q (w 0x179c1a18221021b 0x239403982868443 0x1a74182c2af054e 0x269c33982fb0486) (w 0xc8e1ff83fb0686 0x90c34e86730609 0xd0c1c382fb1262 0xc8c08483ff07f6)) (q (w 0x4341478431085e 0x3d406282210686 0x334c6194027804e 0x382a062c6d70b46) (w 0x2b43324027804e 0x22dc45a8ac114e6 0x2b63848e4d0df6 0x22dc6ab8ac11579))) (q (q (w 0x40c47f86fb037e 0x324c0578549015a 0x9c2f785ed0bd2 0x1bc409d40ad8bce) (w 0x17d42f980ce81eb 0x179c72680cd01ea 0x40c48640cd8e12 0x9c05680cd019f)) (q (w 0x1c2415c8e4c815b 0x3362f785e70042 0x34fc4a8859d1261 0x3f40818b2f0796) (w 0x17bc01085e7019a 0x28e2066c027015a 0x243471d83cb1a7e 0x2b40108027019a)))))))) (q (q (q (w 0x2b5c1e085b8815b 0x2504066c21315ea 0x2c008886281eb 0xbec2dc842e821b) (w 0x4ee56b83cf0782 0x8860f486f1051e 0x44600086f10221 0x4ec15cc2131591)) (q (w 0xc1637880f50212 0x9c05685ef0222 0x2b605680270442 0x9c05686f10115) (w 0x95c12482aa8223 0x4f40a1837110ee 0x2744043816b0226 0x112c22089d90cea))) (q (w 0x2b046ab855b099e 0x230445b81bf0fd2 0x307c4d986fb0696 0x266408489250416) (w 0x25f44e685490de2 0x13d8002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,76170370343991457789018236),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,139101174481085),(13,8412530502476195242009),(16,6198790622437203173461),(17,1044931881915957381),(18,8560262142083443769477),(19,5111466833650099579308785602830400),(24,1035947774888738918),(30,1135023660840157249),(38,122060287959175),(47,12987449133546267705376),(53,14899576991),(54,178283314408939000453610389508),(56,62871559003799854343397511),(60,62871559003799854209179781),(69,864790094702878784),(70,4464580457792821968904),(71,15237573608719084118071),(72,824242854582845536),(80,465523892044420259741250120420371722575903),(82,887303695062114436),(86,3914804667034651024295897776955456),(87,1491011),(88,139101106634816),(89,100615381057600),(90,14429905055),(98,487304788461412013409728815734035967393822),(99,981897982156111924),(100,122052233576478),(101,15504023718),(102,1139516819939516569),(103,83569326858293),(111,122052233658422),(112,98966247833685),(114,15973490847),(118,1071984270166909129),(122,76471679344578599114407966),(124,15503909065),(134,8043708269822064246824),(136,3083225873284932536914060474228800),(140,76170739256348889683665049),(154,846840451219166216171825692679),(157,139101174309024),(158,23112135728278970635487639890702473305264495378496),(172,529893651406141811864989008023),(174,105561438584896),(175,1135006070264832052),(185,614083548232077333611320328312),(188,389300641935207681905832873525591345864708),(189,139098422280216),(190,1026942767542566966),(191,1117012568382709880),(193,13208364209366676987945),(195,1004420926617862174),(206,4464607518978239930438),(207,12101532538946816909380),(208,869294244153262110),(209,12282282143),(210,1012748896604056063545394520117),(211,227056332455986),(212,815204315354013725),(213,76170517814317273087467607),(222,12839492374438441771036),(223,13909236889828251312135),(227,106115020210340),(228,10921089541962830520358),(236,122607224676495),(238,57429843203460139597349006),(244,6198651001502368981077),(247,10330568530181138620424),(249,999898077618159668),(253,906280311418238056168472035369),(257,99135754523020228232028167),(258,76169078833186381616939132),(259,108202919607636518030991401),(260,106115020169376),(262,8560194582591139094664),(264,14899003488),(273,548888),(274,139101979811997),(275,27038962371691806019827908198121344988148683292676),(284,7221260807318735326679160785797124),(285,1004424227301474462),(286,262472608211103519599787155462),(301,2150190453584585897409895756611588),(307,7121168376110976245813),(308,10847144907794660253702),(309,10847144912193109417990),(316,8322285620),(325,122105418783589787358388268),(326,1396163717401862163),(327,7121253948905768091733),(328,810739199237718068),(335,10330316306611169271816),(337,93695551328666361425813529),(344,869283249036984348),(346,13208337187768711176199),(347,8191093011846112116764),(348,869283249036443676),(349,8043748802220925706372),(350,9298190405637694103591),(351,32038895686789422668677150),(354,36573843430014714292641833),(356,12483674284),(359,106114214789277),(360,124833028297934009629335590),(362,807160482324201356930176049158),(363,869287647553257500),(365,130307497402559),(367,12581143376865792696342),(372,1035945575865442438),(381,12953575596),(382,1387177408666705956),(384,9335115471767653818518),(386,9334921788944116523038),(388,106115691282591),(389,106114684543133),(394,983009019136208714960300400665),(401,58337718263382866656002100),(402,14610298719827592028177),(404,9298230997419579277484),(407,139100905914525),(414,869298094659051665),(418,106115154239623),(428,103915996954781),(435,626466575660603831891800604700),(447,100616858026134),(450,106115557138606),(451,106115557081245),(452,9298230997419579539660),(454,869295345208918173),(456,99135754491495030974652441),(466,106115489857695),(477,105015844151461),(481,139101174472878),(493,1135011022027219100),(502,127005875314824),(505,869298094457749649),(508,12282331286),(510,7969862721992052097160),(514,15973490865),(522,66498890031621131545608349),(524,14899749036),(527,107598235323379625314820132),(531,869299194304995488),(540,12953534641),(541,108312969494662),(542,109411205955716),(550,106115490046128),(552,11953868503918762827780),(553,12953493664),(554,9150553451591300604024),(561,1026937276964839556),(569,1135032457134612545),(571,12027664488512367419398),(573,12027736550504854511622),(575,127558852665545),(582,963883583378350214),(583,1035941177416278150),(584,1135037413527748780),(586,15503728817),(595,299612623073582792313586130969),(604,8117490733720645378193),(607,3088743),(610,4464580466589988864008),(612,139101174423712),(614,106115154313373),(615,15053020595190753755202),(617,112709740839044),(619,881516070503235680685217357860),(620,113809252466820),(622,14647097636781151109126),(623,120406322233476),(630,1603340298196131876),(634,1135029716073283614),(640,1135029716476592284),(646,13208337187768711651407),(657,70126220897290830721892486),(664,14899667116),(677,59488956659663841706005026728650768388),(678,886396201694690895436865437737),(681,257519336601526065335468851208),(702,977398225181523992),(718,122058743996573),(719,106115154288793),(722,4464580473187864035364),(723,127007351972033),(731,12147720299),(732,106115355779241),(733,7121289985950399848601),(739,15503966398),(742,9298203975272059240620),(745,99135754568059523376398344),(754,9150553435095270719608),(760,4464580462741496823816),(764,106115154362518),(766,1139531116677685405),(772,9187523501482879549592),(774,2941239),(788,201218077605927),(793,108202919607636520111628361),(797,1076488417469587590),(798,70427050260019001909633158),(800,37480722140567033904218156),(823,127008492757151),(832,1531274456680013892),(837,138546586148961),(838,589428548463732511108972005697780283940902),(843,1639378441399271468),(851,136897519493157),(854,201218077605934),(865,15906357425),(869,105011481419843),(881,1616826354777866278),(894,267426484283635819374929559620),(899,7951437456570546440298380358909958),(923,1751936540138848260),(924,13208332683068834390054),(925,1769950938648330244),(926,1787965337157812228),(927,89464348038150891925479432),(928,1751958533056086060),(930,1823994134176776196),(931,1842008532686258180),(932,126034501659974905484714052),(933,3514711),(934,127005875314838),(935,3547445),(936,1860016886029533206),(937,1769972931565568044),(942,1396220891536703526),(945,1026887242541228128),(946,1603340298196131908),(947,3481873),(948,3514641),(952,881451090740431394915691765796),(954,139104127295679),(958,99135754586070623149162501),(960,3514649),(961,3547417),(966,1117014766331559990),(968,232751467765222564116929134614),(969,3547423),(979,3252519),(984,3481897),(986,3547433),(989,1783483730447679532),(991,1819512527466643500),(994,14499618272979467206722),(995,2515281263158786803703400460992540),(1000,869298644079050780),(1001,14942340130748496445506),(1004,11400556238304780271652),(1007,11474329710398745780265),(1008,11437445230550093045801),(1012,3547447),(1017,3350845),(1020,99135754568056224505602065),(1022,130857454854279),(1023,3547457),(1026,10330424401798990340103),(1027,89464348038143194538647559),(1030,127558852673712),(1032,3252551),(1037,3449161),(1038,3481929),(1039,2941257),(1041,1040449724912705683),(1042,31133566489239492302766102),(1043,14610298737421724516418),(1044,1878068121400131634),(1045,1945622115810689074),(1053,2109625640725028670359478737354774),(1055,3514709),(1057,107598382910851808959569961),(1062,13134568226422474448964),(1063,1333122667058085893),(1065,1035932380182200488),(1070,24093073512),(1072,13208413748962578186278),(1078,3514721),(1079,1026900988382969956),(1081,900800198816596040),(1082,954843394345042004),(1083,864771401797632064),(1084,1134987379439861884),(1086,89464348029142593159110694),(1087,3481957),(1090,2109625644956453574011460675485704),(1092,3481959),(1096,963850593599782998),(1101,819735405523927094),(1105,684627416702812184),(1108,80273342496864),(1109,1860053722890649650),(1111,126034354072493372836585513),(1112,1117012568181407864),(1113,574469467639090998014450401412),(1116,14905446628855839596585),(1117,6715326459403781218327),(1118,2150158270771006118239077379653636),(1121,9150409303414520447096),(1122,11437373174605322534943),(1123,1044962120432017577),(1124,1544768760739938326),(1125,3416445),(1127,129757943226544),(1133,711654512695975969),(1137,136902687924377),(1138,129757875667113),(1148,13208413752811003355174),(1153,106115489849489),(1154,999904682876256414),(1179,8296352310013454361379438493581316),(1182,544994935452770340),(1187,15385134050509878370341),(1190,7895918079571503816727),(1198,1135012665455452224),(1200,15385147564608570695757),(1201,1035953266741813289),(1202,465523892125557326400555437718122614956036),(1203,123314344747336099095494722),(1204,107598235332395619655786537),(1205,4464575992129231691817),(1206,125732122626613409284243529),(1207,626434233611070915574023757865),(1209,118761550749765),(1210,881516070503235683983752314957),(1211,15237433991081509568534),(1230,9298185943824139755625),(1238,99513923272769),(1242,62871706577752443885592712),(1243,106114684674208),(1263,108211478896886720403791879),(1266,7969961814377993674887),(1269,118761685827607),(1270,999904674687926302),(1271,462801633332184016474644802302622160035846),(1275,262468981064678267941168398340),(1277,1032498818955718821412696924228),(1278,89464348029139843910148101),(1279,12544348975607361216585),(1280,14647012062339038109700),(1282,1116972980930379896),(1284,15827743316089871400992),(1286,977365239832690760),(1298,869283249305419806),(1316,900775457254449221),(1320,1576312652513779742),(1328,12618036868861838114889),(1329,12618036870511105556559),(1330,1540282755446382614),(1332,3416421),(1333,28412966809682178847457288),(1334,3579060201952221798408),(1335,12618009843414641926169),(1336,118761685901510),(1337,3383639),(1338,2810185),(1339,886458763716739087168616841238),(1340,3383607),(1341,2547993),(1343,1265563178176782358),(1344,1540282755446104086),(1345,1396149973036736534),(1346,11437373172956055117855),(1347,118761685508249),(1349,136901278269492),(1350,1067452076055625780),(1351,136351589564536),(1352,12147720312),(1353,13208364209916567396422),(1354,1121515614495211592),(1355,977347095474798616),(1356,977347096280104984),(1357,2810197),(1358,855780697969049742),(1360,869283249036984350),(1361,7121159369465303056526),(1362,977365238222061640),(1363,977365238222078024),(1364,64987179143083960426365063),(1365,14899749023),(1366,14429986975),(1367,31133566520765789206003734),(1368,11363649245956354228265),(1369,1892542),(1370,15503728823),(1371,1040449725718405270),(1372,100616455315606),(1373,136903694819497),(1375,12282224790),(1376,3416405),(1378,864738961506115607),(1379,1540278906014343187),(1381,16711876809),(1383,8006697660043565269044),(1384,954869236693827668),(1386,972894631259349149),(1387,106115489931424),(1388,106115489980583),(1389,16711122996),(1390,206716306792489),(1391,139104864895060),(1392,16979525716),(1393,16979230772),(1395,16040542380),(1396,139100301492276),(1397,16979525684),(1398,106115624304809),(1399,968384434159108228),(1400,103366241132713),(1401,1139538264442929327),(1402,106114684543129),(1403,3088693),(1405,12618036865012607426579),(1406,8560262140434176327816),(1408,3416373),(1409,139101979771037),(1410,12581165904211053658180),(1411,12819292332),(1412,62870636653085369849487502),(1413,9297843613625530097688),(1414,1044941227764777096),(1415,725165861937872960),(1416,725165861937872926),(1417,886458763716739078921877053478),(1418,3383655),(1419,2941285),(1420,13171443699621292458022),(1421,999920078253432979),(1422,1044930232648499336),(1423,8560158544446727987336),(1424,106115624149152),(1425,1139538263033618601),(1426,1071984266475577509),(1427,1071967223843987592),(1428,905329639316308104),(1429,1139516820409262233),(1430,8560262144832491298952),(1434,1387141674270367780),(1436,1134975279442411544),(1437,9150454357554480742416),(1438,1396149973036736550),(1440,12617996332616565071891),(1441,130857454403693),(1442,107598124629397786098835497),(1443,1697890048424689700),(1444,8412616123095850721344),(1445,1540282755446382662),(1448,127558852092039),(1449,136903559659604),(1450,28412966863738020437475350),(1451,28412966809694825110355993),(1452,1071984268556165296),(1453,3514697),(1456,12544240884268099321929),(1457,98966516178969),(1459,130857723297873),(1461,22079807592),(1462,67102393593621030745907350),(1463,10330361346455935041553),(1464,8412616116498780954676),(1465,14899601567),(1466,8412616117598292582454),(1467,99135754459968184181399577),(1469,122052971855926),(1470,2924873),(1471,15827774833589406449732),(1472,2924841),(1473,31133566412661804285370376),(1475,18740379517029239962648584),(1477,2433305),(1478,12751593567),(1479,26297162157928486757777430),(1480,15973490871),(1481,11437229051169768464409),(1482,869299194304913553),(1483,1396146124611698710),(1484,10330505466592283009046),(1485,89464237222577360865640456),(1486,1481701871268839432),(1487,89464237222577360865640473),(1490,2941225),(1491,136904768675993),(1492,11437274089915827929119),(1493,87971199107081),(1494,15200585535083281694788),(1495,7822131103828367826967),(1496,104465886863513),(1497,130857454641328),(1498,1026918033095172228),(1499,124825649627337670324174870),(1500,106115154387104),(1501,963857191877664901),(1503,869298644079460476),(1504,13356163207),(1505,136899667066905),(1507,1035941177416278159),(1508,257522661627167870579594543126),(1509,272378244514514778272773226518),(1510,124825428261900238379884582),(1511,16711999704),(1512,12654934849062871531528),(1513,8486475169635688054937),(1517,118210252169369),(1518,130857387474983),(1519,130857387212871),(1520,1531277205727518788),(1521,12282282007),(1522,12281241623),(1523,12953509911),(1525,2150098845719447346883892655210500),(1527,1697908742404227094),(1529,855787295844065437),(1530,12953510054),(1531,103366240837765),(1532,8117414171977224282269),(1534,1892574),(1535,99135754491495030840434705),(1536,869298093987987615),(1537,104465886937222),(1538,1556591),(1539,16040517807),(1540,1499311),(1542,869295345141809302),(1544,8560113501852780404871),(1545,36573843245363280944029721),(1546,12953510038),(1547,12654934852911363571720),(1548,12147720276),(1551,12282224793),(1552,9297978755151536250903),(1554,8486322015906839584791),(1555,9298185943824139460677),(1556,127558852591782),(1558,1396149973036507155),(1559,106115154305174),(1560,127007083511974),(1561,262472306053458110236139733022),(1562,65893578449967793822720146),(1563,106115690315806),(1564,9150589481488167305336),(1565,846844681832268996679970267158),(1569,108202698242201285109932073),(1570,118761685901513),(1571,981897982156210240),(1572,12618036865013211799574),(1573,11437229051169969717255),(1574,53199119357155448965939336),(1576,11437260579116945760281),(1577,1134992876326527001),(1581,138551350992993),(1583,105565263962209),(1584,1818831),(1585,14899667103),(1586,1135025316550377502),(1587,869298093987979421),(1588,1761487),(1590,37480722203628425615786028),(1592,15504023750),(1593,15237433991081509568537),(1596,1004420928631373854),(1597,32038895664264827462058000),(1601,1639378441399271473),(1602,3099395317541934088198),(1603,999917329072070806),(1605,1531274456948449348),(1606,9335169515514481582200),(1607,129660762420795607546511374),(1608,136902083248192),(1609,14899749047),(1610,13208337187766832357414),(1612,11437229051170506792998),(1613,1337586683192983560),(1614,2109568691251464597811078703030280),(1615,255046176679795867854066466838),(1617,13208332683068297371689),(1618,126035128849273411609174061),(1620,1396163716931960851),(1623,257506036793998641153001570312),(1625,869294245563105404),(1627,1932061834005889032),(1628,8486326528306989678726),(1629,13208337187768711503919),(1630,9297978721614351212598),(1631,15348127970173423058976),(1632,15385071003414905503812),(1633,106115489857681),(1634,574473094970082794893887996036),(1635,8560329690579020873862),(1636,1556655),(1637,1135024760351801409),(1638,15973343391),(1639,1433759),(1640,963875881762955350),(1642,107599010100150317097787465),(1643,981901280825409620),(1644,1607835650211070020),(1645,11437445232199360462895),(1646,11437445226701466550279),(1647,3456759802610970293228846808983953707041439748),(1648,215511728767022),(1649,106115154436265),(1650,120411020517574),(1652,1035950524204638342),(1653,972895729294246041),(1655,1035941177416278153),(1656,1044961021591658672),(1657,999917878961954969),(1658,139102986404013),(1659,972895730301067417),(1660,1035950523265114246),(1661,8486475169636828758150),(1662,824251651280019591),(1663,12617996332616766644255),(1664,118757994471559),(1666,1121527164670107745),(1667,255046176938135870873455444041),(1668,12618036868861838041110),(1670,252563344724350999821138575364),(1671,126456790704296),(1672,119311441600695),(1673,37480722203628425615786021),(1674,1121523864927010968),(1675,272378244514564324466885181462),(1676,12654934865557425012774),(1678,106115624304815),(1679,1035925232349929606),(1680,15200585535083281694728),(1682,12617964804669589348377),(1684,103374594950219900188172295),(1686,14899699867),(1687,119860593524832),(1688,103366643671197),(1689,4464580491881843695638),(1690,14899724463),(1691,20871848040),(1692,45640750174646680762785830),(1693,990910679573143685),(1694,421967749342159461738282148311800177803268),(1696,118211795476633),(1697,869287647956467848),(1698,7261830578286269596025549368918022),(1699,8043649699386536173714),(1700,9298059832589212622917),(1701,1135013221117460604),(1702,1139540462862344349),(1703,1139516819939500185),(1704,1062977069368484009),(1705,106114214781081),(1706,968384432145899670),(1707,1842018981268332550),(1708,36573843357968116377640985),(1710,981888633220071579),(1711,13893091487),(1712,981897982155882520),(1713,1396220891536703510),(1714,2924853),(1715,118761685901462),(1716,15975272215088604815391),(1717,127008090284239),(1718,14899863751),(1720,15973408940),(1721,972895727079465095),(1722,103374594981762692249214998),(1723,972895730300936327),(1724,2040039),(1725,10330505461644010897425),(1726,127557242003632),(1727,118207836004499),(1728,70126183859670450447646854),(1729,206716307021865),(1730,1071986467646464175),(1731,8781695141207319584934),(1732,16711876777),(1734,16711868617),(1735,1044931881915940903),(1736,9150634525732254580777),(1737,1581231),(1740,1400671166997897238),(1741,28412966877252667945951263),(1743,31133418915280303409061913),(1744,74961296977426596993638550),(1745,67103352950436192794558599),(1747,107598235323386772274618404),(1748,12617982821817683009561),(1749,4464580470438883541014),(1750,12617996332616565317651),(1751,869299194304913561),(1754,869299194304897177),(1755,8560113505701406646407),(1756,1121515609998917656),(1757,262463237744553761983627837444),(1758,8412679160296561352741),(1759,9298059812248247607377),(1760,262470492295739762522475372550),(1761,7383678546517717019819654160678953),(1762,1139541563179376841),(1763,262470492037476332790507159556),(1764,99135754568063921825587268),(1766,7121298999746992775313),(1767,113945317250806005604073494),(1768,93698872323617310477033496),(1769,954848888547090457),(1770,116558701961241),(1771,1067474069577007261),(1772,1044962121572753543),(1774,119687567288493311217205314),(1776,990909029500002437),(1777,11437373172956055117849),(1778,972895727280873608),(1779,107598235323386772274356229),(1780,107598124516805045628854313),(1781,7969700589106730508424),(1782,17613609726801645310645872814238875652),(1784,36573843357957120254713887),(1786,108203325431501441642864647),(1787,89464348029142593159110664),(1788,118209782268057),(1791,13909236883231651323929),(1794,2150190453584401461496005454520324),(1795,212949263467218831024366600196),(1796,881444743842984925567394422825),(1798,36573843430019112808931369),(1800,8191327264457341788313),(1801,89464347903039054343864345),(1802,569517707998561919609278242966),(1804,118761685573767),(1805,255046176864326375480163336233),(1806,272378244514577812723161440294),(1808,1328598175166021636),(1809,15975173135897138167840),(1813,99135754491495030974652433),(1814,62871559003799853940744334),(1816,119989097627488584571437060),(1817,106115490046112),(1818,6004316231099598000573751083728900),(1819,1134999473195065384),(1824,9334903781686459678748),(1825,1837536825003573292),(1829,864790092622602292),(1830,83571205636120),(1831,1135013219036790838),(1833,91269532221494),(1838,105561438289972),(1840,16979361888),(1841,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2512110c6170c49 0x17bc2f685e9027a 0x275c08880ad004e 0x74c0ac4027815a) (w 0xde4164839906ee 0x4462a481a4815b 0x159a09ec2b51a89 0x9a0acc747006a)) (q (w 0x5640f741a58e66 0x5662a480f1023e 0xe005800f0005 0x694013872f1485) (w 0xe741d387be83a7 0x103c20382c883df 0x2a4c314886086ab 0xe0e37881d286cb))) (q (q (w 0x189a1cfc46d0acd 0x1bb44c543ad8c2e 0x23d408488fc876b 0x40c48743b796c6) (w 0x6944df43d3934e 0x145c549821087ab 0x8421f0c5e70a22 0x168c41482118c2e)) (q (w 0x23142f383e11866 0x219452888b5162a 0x152445b80af0222 0x1fa41ea834b118a) (w 0x69401386fb1182 0x6941c189a51472 0xf563548728834b 0x24ba1f0c133073d)))) (q (q (q (w 0x1bb40d243e79622 0xcbc38f41a583a6 0x1c7c2ec8d2e87df 0x1ad419786a11606) (w 0x105e205892f160e 0x1c8c39389a50212 0x74c1c181a50e66 0x182c013c5e7004e)) (q (w 0x74e2a48d58834b 0x29cc4df8d251219 0x30cc28886fb116a 0x172c057859b0a92) (w 0x34a43a34383804e 0x4c40b080f10202 0xec080873c8837 0x106c0dd828d06e6))) (q (q (w 0x22d43f4878314e6 0x4c40e986fb1182 0x133c41389bf121a 0x166c2e580af0bea) (w 0x1bc45218383004e 0x26b458741bb834a 0xa3639789d683a7 0x74c3788a4305ae)) (q (w 0x74e0008989125e 0x9c0e985cf04f1 0x28ea0ddc1bb034a 0x44c12b82751796) (w 0x2afc288851706ee 0x27c44a78c33081a 0x37e1b180de83a7 0x22d43c18a7302b1))))) (q (q (q (q (w 0x37c37d81011182 0x172c0e985f5099e 0x9c2cd85e70a92 0x44c489f10376) (w 0x69413c81a5121a 0x91404883f881bf 0x6a415b4091847e 0x44c480df0122)) (q (w 0xd8c0d280270bce 0xd6457840df8376 0x26920acc40b160e 0x25b206fc0df034a) (w 0x33c06f41a99582 0x2c3a0ddc0270b82 0xb3c4c441d38e5e 0x24bc0dd81d30002))) (q (q (w 0xa3401385c10b9e 0xb220ddc0270b82 0x3820e9c3330676 0x38606f8357034a) (w 0xade15c820b1289 0x2b04730821112e9 0x1f1c37d88b714d2 0x88c013859b0a92)) (q (w 0x290c06485f502b6 0x179c07081a50376 0x2192064c0df0212 0x8462cd85f71aae) (w 0x8440de811110ad 0x4ea088c549037e 0x44446289d7161e 0x290c0ad8223125e)))) (q (q (q (w 0x42446087e90696 0x6944c480c90df6 0x9c00081bb01c2 0x4bc1cf402781be) (w 0x26cc09d89ca8193 0x102420182c881bf 0x446190841c81c3 0x278c0ac87d115d9)) (q (w 0x56637889cb1276 0x2d8c1fd83d115d9 0x5644cb808b1362 0x1cb40108e4d01fa) (w 0x305456241a58e66 0x4ec4d841bb8226 0xcc419c80ac837b 0xeda056c3fb0852))) (q (q (w 0x23fc48c80ad07a2 0x40c48c813b0abe 0xd5c010808b0e5a 0xf44213408b834a) (w 0x6fe33d84b6834b 0x3932045c7330115 0x49469942118e5a 0x1cb40d28918859f)) (q (w 0x23d447b820f0042 0x4c46e889010212 0x1bec4608d330fd2 0x1ccc16789010422) (w 0x34ca010c0270116 0x44bd897d17ce 0x26c46a789208117 0x26620acce5d02b2)))))) (q (q (q (q (q (w 0x56c59c86f101ea 0x36fc37a811881eb 0x4c21441a59362 0x265c108c3fb0686) (w 0x69610e81a50de2 0x18540d282090379 0x7ac37d88bf10da 0x1cb404581591cba)) (q (w 0x3d6045872d01ea 0x3d42e085c302b1 0x84449d40f58116 0x133406f41599246) (w 0x37e39681590432 0x56617485211ad9 0x44bd8c1512f9 0x6f608480de834b))) (q (q (w 0x1c9c39285270c0d 0x276468389d085af 0xe0e2a486730cf6 0x15041cfc5d9188d) (w 0x298449289d10602 0x15244338a730212 0xc04581839e8807 0x311a204c6a107ae)) (q (w 0x27b447085ff0a86 0x24940f581fd128a 0x147c20186150812 0xe0c59186cf0a5a) (w 0xcec35088e513b6 0x6f44f189b307f2 0x34cc08981a50e5a 0x247c10c84c8834b)))) (q (q (q (w 0x37c4bd897d132a 0x1a8418040df8002 0x34ca0fec3f9037b 0x24940fe83838226) (w 0x170c06f89e31366 0x3d40d285b10b82 0x14a400780bc81bf 0x209c55181df0b32)) (q (w 0xcdc21c844b0316 0x240c21686ed06ce 0x298c48f83d1044a 0x2acc4bc898d0212) (w 0x1cf439689950de2 0x88c2a4855b003e 0x84c2008a7302b6 0x10b207ac97d127e))) (q (q (w 0x247c1e88d4d0d86 0x16c42e085c3132a 0x24fc200821301ea 0x4c409581331582) (w 0x34cc45b88b50226 0x37c000897d0df6 0x308207ac0270042 0x4c4182872d1aa6)) (q (w 0x8406f83631a66 0x311a0d2c0f5004e 0x317a0fec5ff0c0a 0xadc6d04305834a) (w 0xc144cc8109124a 0x44c37c855f0aaa 0x3d40d28d330262 0x86013802101be))))) (q (q (q (q (w 0x1c7a06fc09908c5 0xcec35082af05ce 0x1ccc01040f58cf6 0x6960138d328043) (w 0x44c60a81bb1201 0x69601081a5137e 0x9b410483850159 0xb3c48642b797ea)) (q (w 0x8401381a5059f 0x9b404881c6834b 0x22c4df89d717ea 0x292451c408b934a) (w 0x275c37886f50232 0x29944228ac10ab6 0x6844eb40918a92 0xac2048c0910262))) (q (q (w 0x1bc452182090b9e 0x22c0f4809113ae 0x26940138021034a 0x2afc4a7408b8042) (w 0x44c48689bf023e 0xb3c01080271a66 0x34ba048c021004e 0x22a0d0c5ff0c0a)) (q (w 0x844d28021135a 0x69610289ca8117 0x3682059c3830165 0x2cc4df81311542) (w 0x15544eb83831a66 0x44c486f90abe 0x283c33d8d7c8167 0x16c42ec8b611a5e)))) (q (q (q (w 0x6f419d8b031472 0x42449783d70dda 0x1bec45b8ac10a92 0x26244df811307f2) (w 0x34cc3978a430002 0x22c04880270166 0x15546d040b38042 0x7a637c81c78abe)) (q (w 0x8161d3823506bd 0x4c408483e703d1 0x24469981130166 0x8401380011312) (w 0xcec36740218116 0x432013c66b0d5e 0xfc4164408b801e 0x2ce17f82688123))) (q (q (w 0xa92048c3f70121 0x1d1a086c26f00e6 0x25d20f4c0f10202 0x9a65348ac10c2e) (w 0xb3e08483e702d5 0x3dc085873d1cc5 0x2f442b143058ab6 0x353c494436788d6)) (q (w 0x209a1c1c9d11432 0x18d452743f18f4e 0x1a1c342825704ea 0x29cc58a8a8117c6) (w 0x1a2445b88b51052 0x1cb451e43f78d0e 0x1ccc51e44038042 0x16da20dc0210813))))))) (q (q (q (q (q (q (w 0x100e01089ab0806 0x22d2204c40913b9 0x69e1a586fb034e 0x179c20d8c9313b9) (w 0x152420181a7138a 0xfdc37d441b8042 0x69c4e28001131e 0x106c01085490806)) (q (w 0x19b429186468003 0x24e407e89168043 0xfde21f84b4834f 0x2d82201c4590965) (w 0x230c1fc41a98352 0x109e6bc89a88837 0x106a227cce30709 0x191220dc23f048a))) (q (q (w 0x34c416444618d66 0x12c62f78a6488f3 0x346469244c18262 0x132e2ff88b08993) (w 0xb7e2a482df16c1 0x138603d807310f1 0x2d9a271ccd90c4d 0x11ac319849b0d52)) (q (w 0x13ae0f484ce89cf 0x20ea278c03b1a19 0x95228bc47504ca 0xab41708021000e) (w 0x2c142ad45198556 0x148e55589408a43 0x15245b08a9b07c1 0xf842368bd08a73)))) (q (q (q (w 0x185c2a481a887c3 0x14f60008a408353 0x113c1b0459b8dd6 0x2a3c39889e10836) (w 0x1cc415b89e08837 0x42af8a910836 0x166c37580011392 0x106e38a8cc0856f)) (q (w 0x185c273868f0a41 0x207441c8b15088a 0x139e2a48b61107a 0x294a290c83f16c1) (w 0x168e2f3859b97fa 0x115e34d84570c59 0x14dc37a8119142d 0x299453988670c2a))) (q (q (w 0x256447881310bde 0x8240f18213043a 0x10a457882fa8233 0x2c7c17d45b78792) (w 0x4642db81a68ba3 0x1cc42e089e10686 0x2ff208cc0010e12 0x168c53245b78bce)) (q (w 0x2d8441c8a7305be 0x181426545a38a92 0x74e20381d28997 0xadc29e81191521) (w 0x106c42241198002 0x4663758118856f 0xe1a106c0850419 0x2e4405683b7180e))))) (q (q (q (q (w 0xca220dc55f1772 0xe1c1e685f78d6e 0x179c2f785228c0b 0x1efc0c084ce8a47) (w 0x14340f487450152 0x145c0e581cf0596 0xf7417d861511ba 0x222443381f10436)) (q (w 0x2b5c214879304d2 0x21144238a731282 0x40418586051096 0x148c5e18a6501e2) (w 0x23f420d8997024a 0x269c30b81a9159e 0x35e437386ff1352 0x17044cc83430cf2))) (q (q (w 0x266c2a489a50e62 0x408c89af1362 0xb7c15b8c488303 0x2ba20e5c5490c2e) (w 0x46608c81810002 0x312441289471089 0x189a0c0c6170a92 0x7a6534882906b6)) (q (w 0x12dc25d851b05d1 0x8613a8020856f 0x29941b8851109e1 0xd6e1a585490ace) (w 0x2e3a20dc5491a0d 0xce23683e10066 0x37746e48a7514c9 0x42c6ab873d12ce)))) (q (q (q (w 0xcc1f0c5bf01ee 0xce2a4834b088a 0xa1a25bca750935 0xf946cd430d861a) (w 0x188a307c5ef09e3 0x60416f86198e1e 0x21145348617088a 0xc120c0c5491892)) (q (w 0x2b043a580a10192 0x1f8c3f385f50be6 0x15241f28a851b36 0x3262038b6c8143) (w 0x416fc73114bd 0xc1600089e10a7a 0x864203c1091271 0xffc1c384068be7))) (q (q (w 0x245c2f98431085e 0xc1408c83430002 0x17d62a086d4860b 0xc1608c81030609) (w 0x9d40108b510a31 0x28ea010c6e70cda 0x18640f445198e62 0x139c30b896d14d2)) (q (w 0x124c22280210a32 0x4641ab85490abe 0x2a6228cc3050cf2 0x1bfc00085190e62) (w 0x28e228cc3050cf2 0xc1437385190e62 0x4f466a83f08a33 0x21fc1f8c5ed0bd2)))))) (q (q (q (q (q (w 0x185c235841b162a 0x276c41c883d0302 0x17044e8802116c2 0x24044eb89d911c6) (w 0x15242af82230a32 0xd8c08c83570512 0x3452010c3050dce 0x8228cc4930cf2)) (q (w 0x312010c1190206 0x205c52881e9162a 0x14c24f83671032 0x4cc6ab82cf10ca) (w 0x11ac05086170226 0x26fc51d84450302 0x2bc2a4890d141e 0x2432050c7310232))) (q (q (w 0xc1405088e30e62 0x28e2050c3051af2 0xc1439880c58dce 0x8408c81030142) (w 0x377411b873c8143 0x106c66a84e30256 0x14e422286170302 0x17045b0883d10fe)) (q (w 0x35e44ed41e98a92 0x26cc057811903d2 0x238c4e889d70042 0x8605083051202) (w 0x841b3c6e713b1 0x46408180a1060a 0x184425b8a608043 0x152423581a90c16)))) (q (q (q (w 0x238c50c84451486 0x28601083051232 0x840508d7914a9 0x1b9c52640a1860a) (w 0x8418280a10353 0x8408181188043 0xe1c18d83288043 0x2862178431079a)) (q (w 0xd5c084828f125e 0x2b5a147c61b0686 0x35e451d44b7870e 0x243433c828e8a73) (w 0xa3e18280210232 0x1bfc60a81651771 0x309425846198cf2 0x10c2258caf512a6))) (q (q (w 0x12c230ec219070e 0x186453983431af2 0x15242e08b611072 0x12de10c84b68963) (w 0xa3c18284b10041 0x6041f8841a8963 0xa2430b81e908d6 0x21fc41c8b150232)) (q (w 0x17042a48b61107a 0x19e425886088303 0x157c2aa84930302 0x6061478223060a) (w 0x7a64718d791425 0x7a41f8cd791221 0x24a410c80a083d3 0x186c33c83430212))))) (q (q (q (q (w 0xcc421740a191c6 0x2c9a198c4b707fe 0x12c63698329095e 0x2ee40568387076d) (w 0x1c0426740ad8abe 0x21146ab89611052 0x345c532851708e2 0x10a42f7813107ba)) (q (w 0x1524185860511ee 0xd2c30b82230c36 0x1adc05688ff076e 0xd5c1a184b10d52) (w 0x2aec33e81e90c36 0x46414780a1120e 0x40c18280210302 0x238c50840a18232))) (q (q (w 0x8643028ad6815b 0xd0c08489310303 0x164405081190dce 0x1bfc2aa855f0926) (w 0x7a618280210cf2 0x7a437380ad121d 0x46408180a1060a 0x2b610c83308143)) (q (w 0x19e46bc84e714a9 0x24ec2e188e31432 0x24620f4ca43015a 0x29340f4828f8206) (w 0x46401080a10dce 0x11c46e34021860a 0x9946dd40a188ea 0x156c0bf83f683d3)))) (q (q (q (w 0x2312182c5b10bb2 0xcc609885ef1b32 0xfb21fbc8c914c9 0x12c63a688c300f6) (w 0x272450180330b45 0x179c2f7895918c6 0x2e3a019c1190002 0x166c25bc26508ea)) (q (w 0x15244b38d5709cf 0x318c4e4834b1406 0xf7c1f18dba8a2f 0xdbc102835b13be) (w 0x1fa43a78a73162a 0x145c2ad88411072 0x318c4e4834b1406 0x42c07b80010a92))) (q (q (w 0x139c39e435b8232 0xcc1ad844b1bba 0x17b450180f70216 0x256463189c90696) (w 0x152408c85e70bde 0x3344f040338002 0x336c356435b922e 0x2c545fe8a531526)) (q (w 0x156c42088390fd2 0x229c4b384cf0896 0x4cc6ab834b1406 0x27241ad80330ac2) (w 0x17b42f4895918c6 0x15242f3853d0bde 0x450180210232 0xd6e35082c88067)))))))) (q (q (q (q (q (q (q (w 0x294c35480a11525 0x280c07a83ed1ae2 0x2c1c2cc82d689cf 0x9a418280f509ce) (w 0x21144238ac11112 0x842a4855f14ca 0x42449c810b01ee 0xfb4529867b0232)) (q (w 0xfb40ac83058002 0x5cc03d858f02b3 0x33f409f81451186 0x42af85551b42) (w 0x128c01a849a82e7 0x11145b0853707c2 0x56450b43e18a92 0x211c560881d07c2))) (q (q (w 0x280c2af8a65108a 0x24e410b88f10416 0x58c00081190212 0x2c8a0acc14902e6) (w 0x8433d83050952 0xf8450b808702e2 0x21144238ac1103a 0x85c4788a0314ca)) (q (w 0x42449c81730416 0x40ac83f90232 0x5ce5598a5282b3 0x3dc0858745096e) (w 0x1efc1a58a030a92 0xf7c1f1874f040a 0x29941fb884b07ba 0x40ac89c90696)))) (q (q (q (w 0x2b420341598232 0x245c08c815913c2 0xce29e80330002 0x1abc0accdc50995) (w 0xf7c145430597fa 0xf7e35d8ccc8517 0x1b3a0e3c113038d 0xbcc35a837b053a)) (q (w 0x2c0c0d685d91162 0xf5c0de86a10676 0x256409889c907f2 0x42449c81c70416) (w 0x44c00080210232 0x71e58184ca835b 0x448b81ad0065 0x292c37680208067))) (q (q (w 0x318a019c0010066 0x1bb452541ad8bce 0x17bc0d6895887c3 0x4640818032835b) (w 0x8601086e50067 0x2b2a1cfc5e1073d 0x2c542a543e38b1a 0x12de09984b687ef)) (q (w 0x156438f868f1085 0x11b45c744e78b62 0x14dc5ff451784ba 0x21ec3da83f68a7b) (w 0x185c11886251106 0x1b1c20243f78696 0xb4653c82d08ac3 0x214a2c7c1ff16dd))))) (q (q (q (q (w 0x35c22cdc37715b2 0xf5e19783d70d6e 0x2c1a2d1c4630969 0x260a304cab30d42) (w 0x1b4a30cc8fb0b1a 0x2e4164461f8d62 0x4cc12e8b548173 0x24e424a8b2a8c43)) (q (w 0x452989170212 0x2ad44e446238dca 0x43118aea8c53 0x18d637889ae8c47) (w 0x5aa31fc21312b1 0x1dd4367464780ea 0x199624a86af1566 0x294c311866d8c9a))) (q (q (w 0x1aa436746758dca 0x193433289108cfb 0x197451c46838c46 0x16e415646879312) (w 0x1a5637689628d13 0x2b4355c1091265 0x1a0c3368695131a 0x25e233ac6750c46)) (q (w 0x26a2341c9a70cba 0x188c33a866d0de2 0x17e433805e8c47 0x1ec44448de70a95) (w 0x185c3f187e514d2 0x10aa336c34b0462 0xdc41ee81310c7e 0xd2c12f866d0fc2)))) (q (q (q (w 0x19d61fd859a8c7f 0x19d44e4863f0c69 0x245c31786ed1496 0x18fe52b80331326) (w 0x18d234ac65307c1 0xd0c59589390212 0x18fc34a8993122e 0xc8a31fc6e50c46)) (q (w 0x1bb449886f10212 0xed41a18b2b0852 0x432b864f02f6 0x30320bdc6230c7e) (w 0x101a191c213028a 0xed61e589af07a2 0x1b3a31fc6e502f6 0x1a64344c689062e))) (q (q (w 0x24c42dc80870786 0xf04384891f0706 0x16e4579438387a2 0xf0447d890f0786) (w 0x1a5408483828d2b 0x193c32b864d02f6 0xe0e311863f0002 0x21c1e185b90d11)) (q (w 0x267c47e8979151a 0xf2c1e087090706 0x193c32b864d02f6 0x5ee311863f0002) (w 0x185c7048a6912d9 0xe0e1f086590a92 0x17cc1c18ad71325 0x1b9448b817b0c46)))))) (q (q (q (q (q (w 0xe0e37283b515d6 0x5ec1c186550001 0x19a4332417b8c46 0xed648188f08707) (w 0x1b940bd8103135d 0x16e660488528783 0xe621e0c6f10781 0x3c43945f38b5a)) (q (w 0x26a2311c0110016 0x193432781030cca 0x1bb41e9463f8002 0xf04378815b0c7e) (w 0x1974058417b82f6 0x2c632d80b08783 0x25146cd83ed1365 0x179c6e283dd03fa))) (q (q (w 0x19345fe86af1566 0x25f448080871332 0x405889d10782 0x2c60bd86e513c2) (w 0x2c44ed864f02b9 0x1b944f080010e12 0x1a8401340b182f6 0x5ec0818998804f)) (q (w 0x14fc30f40b18162 0x2c637880b082bb 0x285a0bdc6a11ae1 0x1b3a0fec6670cd2) (w 0x27221e0c6a105c6 0x25641e08d711b36 0x2acc18285e707ba 0x22c2182cbfd0d5e)))) (q (q (q (w 0x6cc0db818d013a 0x5ec38f409d991a 0x22c418985a904fe 0x190c6e28645090a) (w 0x1abc559830508fe 0x64c2d7417b97fa 0x2bac0bd8a16831b 0x1f820bdc1fd0dca)) (q (w 0x194c11041938cda 0xc1623a86368443 0xf064d78103122d 0x25641e9c4cb18c5) (w 0x24e41138b030252 0x295c1d483a7073a 0x1ebc5348dc287db 0x4bc6ab83ed1132))) (q (q (w 0x194c1188a030e12 0x2c0c1e989590216 0xfb61d381091272 0x1ed44448305044d) (w 0xfb4532884b108e 0x295c1d3839d04b6 0x194c11880b11406 0x89e07b810b0c2e)) (q (w 0x12d4267859902fd 0x1194271843f0896 0x1524531856312ce 0xfb630b8a0314ae) (w 0x1b5406186b70691 0x14b4286853b0d9a 0x370c30a868f0596 0x222443384e70442))))) (q (q (q (q (w 0x211c5398a6904d2 0x194c1188709108a 0x30e44c88370c2e 0xfb403a8c091971) (w 0x44c0978d570186 0x285c50184130a92 0x25640fb86530462 0x42449c8b0307a6)) (q (w 0x2c45258a53035a 0x355c130830484d3 0x299442380c31112 0x280c209854904d2) (w 0x25640fb86170ca6 0x42449c8b0307a6 0x2c45258a53035a 0x220c1908e228187))) (q (q (w 0xb2c3508dc30da2 0xb5c35a83dd160e 0xf4c32987091162 0x6f435f8d7084d3) (w 0x5fc13441bd8e3e 0x355c44c81bd0bb2 0x280c2af8113025e 0x24e458183d312b2)) (q (w 0x444368417f8212 0x22c416b86b507ba 0x1a3c296871f0bb2 0x219c27382210c2a) (w 0x211453987ff14d2 0x30c0bf8a651096 0xf4c4ac81f7044e 0x56c08489391606)))) (q (q (q (w 0x2c450b855f0782 0x294c32989af0462 0x1b940d68a4b02f6 0x30c1eb84068187) (w 0x1b9452086e5135e 0xc9c3ec82048187 0x19b425b810b1a7a 0x30c4e4834b04be)) (q (w 0x292c52982310ca6 0x1b9452b8a03135e 0x1bb4058854902f6 0x44637289928187) (w 0x2dfc44540c38186 0x372410189ee82f7 0x197c2a48b5b107e 0x2f7c24d417f888a))) (q (q (w 0x1a5c43e853304ae 0x355c3a288991172 0x29cc40e86b1026a 0x176441c883d1162) (w 0x2c0c273871f16c2 0x24e407b810b0e12 0x294c3d985490212 0x197c315868f1c12)) (q (w 0xd7c1ce839b040a 0x11144408b450dbe 0x295c501817f0fba 0x256209ac0b10462) (w 0x4d4520417f87be 0x1b944d7899307c2 0x1a9438f40c38186 0x2ec209ac32f0592))))))) (q (q (q (q (q (q (w 0x8ac1af40e181c2 0x6f62d6819a835b 0x145a101c05b052d 0x183c0bf42278266) (w 0x2920bfc32f1482 0x17ec2bc40298052 0x9a62bf8cf2814b 0x25a2182c67108ad)) (q (w 0x160c6d143278ca6 0xf062bf8de48693 0x19021e9c43713ed 0x153c6d443df85a6) (w 0xfb632b873e87c3 0x11e2203c65f1c11 0x10d4050435986b2 0x10d61318b128143))) (q (q (w 0xfda21bc6531c39 0x8c42a543f78ca6 0x11e6328863288af 0x19b223fc4451c35) (w 0xf4430244e38ca6 0x145e12b8bcc89cf 0x115a010c6510041 0x1ca229dcb150f62)) (q (w 0x74e35a8d7d03a6 0x2c9c07a86b51919 0xb242f982d681eb 0x302407a8b070a62) (w 0x183431b40f587ae 0x152e3a8877885af 0x49426486df171d 0x30e37880c28993)))) (q (q (q (w 0x267a2b1c1091245 0x24c2302c9290212 0x564394461f8212 0x1aa0acc6b7081e) (w 0x2c0c26581d3013a 0x3d204ec159065e 0x27207ac087183e 0xd2c19889590416)) (q (w 0x2c42af80f51392 0x295c06180330c9a 0x245c08489391482 0x26bc50b86e50206) (w 0x245a04ec6f10dca 0x194452981030962 0x30c01986ed1496 0x3d6372809d14ae))) (q (q (w 0x183c0bf81c712b1 0x294c5fe80f51392 0x24e43768a4b0ca2 0x30c01980b10212) (w 0x2743728a4114ae 0x2c2019c6e50c6a 0x434380330e66 0x2c1a04ec6ed0066)) (q (w 0x253a013cab3004e 0x26fc6e284f10342 0x2ff40138a0f0bce 0x269451c865b0d5e) (w 0x27439980010c9a 0x26a2013c0330162 0x28ea04ec9a70c9e 0x439980c38ec6))))) (q (q (q (q (w 0x9e01380330162 0x9a058c0871639 0x1ccc4d240278dda 0x9e378802681eb) (w 0x56632d864f1425 0x56450886551489 0x5fe583837682b3 0x197c4d341a184ea)) (q (w 0xe7445c41c792f2 0xcc604981b683a7 0xa9c01182eb04a9 0xc3e18782c88047) (w 0xb22207c43d118d 0xebc3df44b185ce 0xcac14c44f18742 0x1642368a6a8c1f))) (q (q (w 0x18d639d87068c67 0x42319c1230c65 0xf5c581463f9636 0x19b609288ba8c83) (w 0x1a2626884d50c0d 0x176e2ea85db018d 0x88c39b876d021d 0x1a662a88dac8d2b)) (q (w 0x1d32358c6e106bd 0x14ac02846c3827e 0x312a244c4890c96 0xe6c457452b8266) (w 0x3cc08287448d8f 0xd2c55844f189e2 0xd3e1a78c848daf 0x115a36dc25f12ed)))) (q (q (q (w 0x1f943d88889020a 0x147436846df8696 0xf3c17d80128e07 0x2de05b8a9c8e0b) (w 0xd2c32b825f1b55 0x14a408680ba8e0f 0x1adc18f82290e52 0x10a41cd83c306be)) (q (w 0x25dc542825707ba 0xd2c46088b50fd2 0x4ec10e83430262 0x1a3c118893c8177) (w 0x1c2e0438b288277 0x10ba36dc1310db5 0x97c5e6470d843a 0x4c45f786fa8e1f))) (q (q (w 0x1fa45398d748e27 0x1cae37d88c1116a 0x373c37d473f8cba 0x1d36092858e8e87) (w 0x1d464788065142d 0x88444187b5109d 0x97c329823107ee 0xde412b8d3887ef)) (q (w 0x1d3c558475586ee 0x1ce45d28b9a8eaf 0x1d6e5ce84a08eb3 0x2e3c1b886dd05ad) (w 0x161e2c38aba85af 0x132626486e105ad 0x169233ac7050ce9 0x34dc59e45a58696)))))) (q (q (q (q (q (w 0x1d8612f87388ebf 0x197c11984490c4d 0x15a45f287388c4f 0x1d8e2358a73162a) (w 0x13223b5c4011abd 0x1dbe12f84c9824a 0x132612f846b0991 0x37fc5db83dd07a9)) (q (w 0x6d21eac125116a 0xc840e44775986a 0x26ec3548b908393 0x252a3c2c76108f2) (w 0xf7420089bb150a 0x28843578ab31722 0x22d43f48b150f0a 0x26145718add1182))) (q (q (w 0x15a23c2c6ef004e 0x1c4c4a547898bce 0x1c8c39285e70802 0x22d458a84790d52) (w 0x196c37780270df6 0x19ac332478b88d6 0x11344dd878b1442 0x274c3c283430e0a)) (q (w 0x2b8401386ef0e66 0x1bbc5058a1f143a 0x119461d4785804e 0x1de43248a7914e6) (w 0x4945c3816104ae 0x1e1637687848f17 0x1e22264c6590991 0x49445a83d514e6)))) (q (q (q (w 0x1ed412f868c87ab 0x1a3437889a08d1b 0x360c46088b5162a 0x261450f865d1446) (w 0x9c3c283831442 0x19d44dd47898dde 0x1bbc3c283830f12 0x1bb40138ae1004e)) (q (w 0x1ccc3728a268ceb 0x287433a878993a6 0x2ea33ac6ef004e 0x2874066894b0bde) (w 0x8444dd86f11342 0x1d3c37780270cea 0xf446e940bb9182 0x6fc0158cc4819b))) (q (q (w 0x78c0b080530552 0xf7412b80cd085a 0xf546f1837108ca 0x2ec4848593024a) (w 0x1bec46087e90f06 0x26ec510834b0c9e 0x19ec1a183831342 0x157c51386f10422)) (q (w 0x1bbc50f86750f0a 0x1e2437686e5004e 0x2ee3778027143a 0x2e32066c7571181) (w 0x13b434641bf87ba 0x19c30743838462 0x1c7c347893c8b27 0x576334815c8c1f))))) (q (q (q (q (w 0x19d620082130859 0xd3e558834f115d 0x10c421783190785 0xd04040821d01b2) (w 0x1d5e5598a4e8787 0x293a3c2c12b1c61 0x33823c4c68508f2 0x11e439c87c50606)) (q (w 0x11ac1ea47898f12 0x25dc31885688f2b 0x193c4ec463194e6 0x11ac5bb479793b6) (w 0x1e76710813c8f37 0x1e7e29f85410015 0x15a23d0c4e5099d 0x2d02091c12308ea))) (q (q (w 0xdac31c47a38aa2 0x2ac21b5cb15176e 0xfec3ab47a789e2 0x1ccc4ee4757938a) (w 0x10263ab84088f53 0x295a3abc3870851 0x10265278d790812 0x28f4399856d16f5)) (q (w 0x1bb434547ab9462 0x1ea660a87a88f6f 0x1eae51e89c50f56 0x2c5454984650ae9) (w 0x1a1432786fb116a 0x1ee43db8a468f73 0x288c377868a8f6f 0x1bd44d547b98206)))) (q (q (q (w 0x1bc434547b98f72 0xd424b8c848d17 0x2c540b087651526 0x40c077878314d2) (w 0x1bec46088b7116a 0x291c327868b1356 0x54c4aa81f10f72 0x28f43d587b70226)) (q (w 0x28c44e286850986 0x1b9c52341538812 0x1ba40818a228813 0x130c37589aa8987) (w 0x54e489815314ae 0x295c4e2814d0f51 0x2772261ca3d0dca 0x296c0a68c150e62))) (q (q (w 0x27140a984c3147a 0x2c5c27641539462 0x1a1432982311526 0x9b41a187568987) (w 0x10a41cc843889db 0x87c231820c8d0b 0x2ee40ea8bbb0d12 0x12c174885309da)) (q (w 0x1c945fa86b50d6e 0x30546bc83fb1926 0x1bfc2c0858d0dce 0x37b2106c67713a6) (w 0x16f434a42e984b2 0x88c39e88271cc6 0xba4500837088c7 0x13b61a580ef01fe))))))))) (q (q (q (q (q (q (q (q (w 0x774294803f0179 0x9fa0b3c16703be 0x7763228643009e 0x123a2decb430e35) (w 0xf3c67a4645809a 0x28d40198ae0879f 0x239c0328a0a8067 0x2e6c17b82988d17)) (q (w 0x213214cc23100d2 0x1bc45b142f7888a 0xa7e031829e8eaf 0x121e35c84870c85) (w 0x2fa321c01702c1 0x32a0edc1db0a52 0x6b2294cc71009e 0x9c4dd41ad8762))) (q (q (w 0x1cc450e4765937a 0xfec4e947a99452 0x1ede1c3892a8f57 0x28743dcc6e50079) (w 0x28742f787548f7b 0x288437383fb143e 0x252c0a68a1b1af2 0x274c1068a0b028a)) (q (w 0x1eaa106c3790f7a 0x83650e820d0f72 0x1e223aacbcd10cd 0x2c5466a8c490b42) (w 0x1de42858a6914e6 0x29ac0b0875b0ef6 0x11ac32886170c5e 0x16861c3842a8a17)))) (q (q (q (w 0x26123d5cd791441 0x157c24985911b12 0x95c0d147b9841a 0x1a453687591296) (w 0x11ac37589a10f72 0x8344848a1d0f56 0x1ec20741a3943e 0x1b0c13a82ab1822)) (q (w 0x1ee633c8b0c881f 0x1ef630085fb018d 0x1d4a3e0c0bb1345 0x11dc1e9880f05a2) (w 0x884169829285a3 0x29a446087b5045a 0xd443a9422d916e 0x1ab415a889d06e2))) (q (q (w 0x1fa445a800105a2 0x39c70342d19182 0xfb41b9836d006a 0x1fa412f84351976) (w 0x369a073c2d10f6a 0x33e42ba42d19aca 0x9a62bf814d04d2 0x1434169c4690935)) (q (w 0x11de00f8e04886b 0x18e226ec0f709b9 0x1bea286c26508de 0x146c24747538cae) (w 0x328c58b84068f87 0x1f1e0ab85788f8b 0x1f6a3e4c80b08a1 0x14ee1a587d70a76))))) (q (q (q (q (w 0x1d123e6c6030af1 0x10c2078c0f10202 0x297a3e7c42b0776 0xffc1ec47d58176) (w 0x30523ecc3930582 0x5244484345868a 0x3bc39d47eb827e 0x29a420f855a8fdb)) (q (w 0x97c5cb441f9582 0x1fc6015855c8fdf 0x12ea19ac335070d 0x11ac16b47f58f3e) (w 0x152c0b047f784be 0x2e6a02cc05904ca 0x2a2a5c0691936 0x5c23fdc5dd0bae))) (q (q (w 0x3a40d7480180a6 0x66e2d5819a9007 0x384a404c3a305d1 0x97c58c480f8cc2) (w 0x204e3298617064e 0x2ac440984490a75 0x1a8c2fa44498696 0xaec23e800a8beb)) (q (w 0x147427c80c68577 0x11fc4d4447d8b52 0x11fc4cf45a9934e 0x204e33386771352) (w 0x1ef240bc31b0591 0x86c66148259766 0x10041518940905b 0xbbc40b482f87ba)))) (q (q (q (w 0x205e1c986d50da6 0x3021f6c06707d9 0x35c06d86b5007e 0xffc17782ed0da2) (w 0x2bd4218842f05f6 0x2ffa418c347043a 0x20c444588dd16b6 0x20ce35486c50306)) (q (w 0x83c21c85f30c0d 0x1c9c21584290d6a 0x112c27545f38e4a 0x156c30a850f014e) (w 0x1e4c5608867039e 0x1664425884514e6 0x19b46be80c714ca 0xfec21c89410bea))) (q (q (w 0xf741fa840105f6 0x20b446e81ff0be6 0x15244d289ab1336 0x6ec4cb41cf9346) (w 0x19dc0e741bb824a 0x26942e0855b16e2 0x152437389a71516 0x21145608d93070e)) (q (w 0x6ec37489a114ca 0x26bc4d1841311fa 0x6ec29189a48377 0xfd421c41bb9346) (w 0x6ec10c861d0856 0x269a0ddcd93070e 0x1abc4d481830dce 0xf7458a87250d52)))))) (q (q (q (q (q (w 0x18c2c78b870ef2 0x86c4a088dd023a 0x26bc4d281e3041e 0x112e301859c839f) (w 0xf7439286b70b41 0x26940f88069170e 0x6ec2258941023a 0x30140c144eb839e)) (q (w 0x143e53c8b15105e 0x1e406d80df0975 0x237402983470a8a 0x143c3bc858f02c2) (w 0x2f3c4d486e7134e 0x267c33b85810dd2 0x26940f881cf09d6 0x6ec2258941023a))) (q (q (w 0x199c4124079935e 0x37e3578bfd092a 0x37c4d4825f00f1 0x265a03cc9af0376) (w 0x37c14480791a1e 0x327203cc9af0376 0x23744cb80650a6e 0x2dc4416844d0ca2)) (q (w 0x139c4d389a1133e 0x1b9c33c86e90b02 0x1e44bc8d890686 0x112c4a089a503e2) (w 0x26bc0dd80df1352 0x73e4db861c80f3 0x161410c86ff0ac2 0x6ec4d7807911fa)))) (q (q (q (w 0x6ee10c81ce80f3 0x23f20e7c5811575 0x24846c4858501fa 0x26bc37489a100f2) (w 0x1b143de872289d7 0x1d72287c8310a86 0x208439286e10fd2 0x19c29e88330aa6)) (q (w 0x97c28788dd0a6e 0x16145e986ff132e 0x71c5b880fd11fa 0x37c37389a9134e) (w 0x2a2c03c89210b92 0x268424984eb12f2 0x37e4d789a50dd2 0x26bc06f8d8d133d))) (q (q (w 0x269c328842681bf 0x4664d586e70232 0x25e43738d790b51 0x2a2c2e7899f0232) (w 0x268403c8921135e 0xeda08cc0df1346 0x26bc4d081190b1a 0x4664d786e900f2)) (q (w 0x1ba44bc88131341 0x1b9c37f8d89134e 0x1e44908a8b0b92 0x37c4d189af0232) (w 0xe1c4904079934a 0x466347867c81bf 0x83c1d28337070d 0xcd41f941c78616))))) (q (q (q (q (w 0x358c216430b871a 0xfce39689a4866b 0x432b8ab51351 0xffc392442780f2) (w 0x14a435784eb84fe 0x195c4d484270522 0x1e4000865d0d06 0xfcc4d842918512)) (q (w 0x1e436a869f07e7 0x328c07344278a82 0x2c546f381830c6e 0x22dc45a822d14d2) (w 0x269c30b86fb1182 0x266c27284270ce2 0x265c12f84931356 0x268c07c89a90cae))) (q (q (w 0x15c2073c0790522 0x8b612f886108ca 0x109e4d386ed02bd 0x1bec45a8b15045a) (w 0x3e44d48657132e 0xa444d187bd00f2 0x23e418289a6845b 0x101414986a90452)) (q (w 0x2c5411680e70642 0x1bec46088b50f6a 0x26a412f8657134a 0xa444d1858301f2) (w 0x2372073c079132e 0x12541a389a907da 0x109a116c0790642 0x150c46e853d088a)))) (q (q (q (w 0x1cda182c0790cc2 0x125c71a879901ba 0x23043da899b088e 0xfb612f86610df6) (w 0x209c42780dd0e79 0x143423483ed17c2 0x26a412f87430c72 0x1a6c36886a90d5e)) (q (w 0x1ed44d5899b134e 0x2c5445b8ac11182 0x139433086fb116a 0x14f441888dc81bb) (w 0x269418280dd088a 0x1ed411688bf16b6 0x1e433086fb1182 0x3764cb80e7133e))) (q (q (w 0x19fc0c1811905ed 0x186c4cf82891352 0x267c33086f917fa 0x1abc33186ce8233) (w 0x44c23280a4860b 0x1ad43a18639018e 0x26a412f87230d52 0x267c330869d060a)) (q (w 0x4644d343058f7a 0x3743de8419060a 0x1ed45348b15045a 0x1bec46088b7116a) (w 0x265c073899f0cc2 0x37614889a300f2 0x374073c3fb17b5 0x1d5a06ec2911346))))))) (q (q (q (q (q (q (w 0x269439689b1044a 0x23f414889a30f7a 0x1e208cc07901ba 0x4640f9422d8e5a) (w 0xfca0f9c41306c6 0x265c41784290026 0x1d4c46087e903e6 0x1e44d480dd11fa)) (q (w 0xcfc08c84188027 0x37c21840138026 0x47404681e303ca 0xfec20089971282) (w 0x46420c87290582 0x3e44cf866100d2 0x23f400984950d5e 0xa444d1807901ba))) (q (q (w 0x3762a08cf08027 0x1c8a06fc64519c9 0x1c2a08cc47d0a3e 0x151c05f8349050e) (w 0x4c4bc8431043a 0x1abc3828c93155a 0x1c8c4cc86c90d6e 0x13e43e0847d0e66)) (q (w 0x4644d285db1342 0x176c2ec89a1076e 0x46627c8119018e 0x12320f2c58319e5) (w 0xfca0f9cc710a52 0x146c53841198232 0x2a2c39889a48523 0xad615a8cdc860b)))) (q (q (q (w 0x1abc6e287bd17f9 0x26bc04e87c10c9a 0x27637687091516 0x1c2454580f5135d) (w 0xd2615d857681eb 0x26bc33d8d511c95 0x1a7c2a087091516 0x25e40098e4a87db)) (q (w 0x1c2454589af07da 0x1ef437789a51342 0x19ec6a843ed8f82 0x360c08c83f392f2) (w 0x2c5435088b50e3e 0x1aa454984190e0a 0xfb407a89990e46 0x119437689a7013a))) (q (q (w 0x26bc3e084811352 0xeda04ec7091516 0x27457185710b06 0x6341ad409d8f82) (w 0x2c0c06385d90e3e 0xc6c04e80f5865e 0xfca04ec7270e46 0x1bbc4d08e4b0026)) (q (w 0x2743de85410d3e 0x1c2454589af0f82 0xd1c6e6409d934a 0x1804630809c8637) (w 0x1c8a04ec09d0f82 0x198c243435b8c02 0x1c7c3828e4a87db 0xfca213c69f07e7))))) (q (q (q (q (w 0x16bc69682c90d42 0x2a2c4d787230d6e 0x109c06343f38e12 0x1c2454589af07e6) (w 0x31c21387bc818f 0x2a2c4d789a50f82 0x1c8436843f38e12 0x1c144bc8aed0686)) (q (w 0x1a7c39989990026 0x26bc08c87c10f7a 0x15c2213c7091516 0x2a4a223c57902ca) (w 0x14dc223846502f6 0x25e41e18ad711ba 0x196c4cc80130e0a 0x1c8c354809d133e))) (q (q (w 0x26bc5fe89a90f82 0x109c39987091516 0x4642ed89a116e2 0x269c04e89a507e6) (w 0x4e3848a8b135e 0x1c8c35b80f5076d 0x31c00985db1342 0x128c01a847a813b)) (q (w 0x1f040af40c78936 0x31a400940f58abe 0x4660a7837a8027 0x53e10e834701b5) (w 0x6ca0afc1ff1af5 0xc64060417b870e 0xf0e1098da08367 0xff21f9c0ff0fd9)))) (q (q (q (w 0xb8c18743fd828e 0x12ac67742e38726 0x1e22187cd670aea 0x6422844278c5e) (w 0x45408d873c8033 0x11463988a2a822b 0x242a23ecab912b1 0x261a246c909004e)) (q (w 0x28d224bc985004e 0x1052255ca27004e 0xdc2287c2190bba 0x76a059c36f0166) (w 0x1b9401941db8632 0xc660a687ea8067 0x4d206ec67101b9 0x19643cd41358bc2))) (q (q (w 0x148e17188168a3f 0x107a22bc34b08ad 0x19643fb441f888a 0x16a66b38e148b43) (w 0x1a321c1c6530705 0x48402c45db8ca6 0xd3e580834e80b3 0x17ce50c865514a9)) (q (w 0x181e52a864f1499 0x187648c81031361 0x18de526865d1329 0x19f650c86611329) (w 0x19fe21e8cf71135 0x1a0e51c83271475 0xa4a346c09106ed 0x52c45446e19932)))))) (q (q (q (q (q (w 0xf8441347578282 0x25843c0874b062a 0x28a218ac7e30fce 0x19142b8475d8dd2) (w 0x1e2632f8df68c8b 0x115a3cdc07d02d9 0x1f9444487b101fe 0x2c5453b47c186e2)) (q (w 0x1d4c46088b50fd2 0x20a23f5c65704be 0xd440718c2d0716 0x8e43cc87410e6e) (w 0xeb4426801d05b2 0x10da071ca690c2e 0x179c0d5423984be 0x319c19f83588357))) (q (q (w 0x179c2f7895b16e6 0x44c0928e4e85b3 0xd662e88aec86a3 0x14c1ac86f50c6d) (w 0x2994425878302c2 0x24ec3e882d906a2 0x193452180fd0c3a 0x290c62d800102b6)) (q (w 0x17fc00142d994be 0xe1c35b8b731766 0x10045ca83470ed6 0x278c0ff88f30c9a) (w 0x256c0fc893b0402 0x452182d903e2 0xb841fc420194be 0x21e40d28c111b6e)))) (q (q (q (w 0x2c42f942d986c6 0x181a058c64d081e 0x90412182d90d86 0x290a058c64d0162) (w 0xaba170ca5f18b6 0x138416c83430492 0xfe40d0813f0c0e 0x2b62058c64d0162)) (q (w 0x12c14381bb07b6 0x181c38586f50686 0x2aca0d0c0b10be6 0xb661a188e505b6) (w 0x80448c82e10342 0x173216dca5f0002 0xd0c3578087164e 0x19340d082db133a))) (q (q (w 0x80448c8a5f0002 0x1abc30341a185c2 0x185429686f50da6 0x42443383431362) (w 0x17bc2e18cff14e6 0x78c10c895b1276 0x272c0d08da10786 0x15542af82e10162)) (q (w 0x297c000864d1486 0x13aa058c2011232 0x32c62d86af156a 0x18dc32b8a550a52) (w 0x297c00080b1132a 0x6866bc80b19486 0x68452a86530351 0x6a20d0c9950162))))) (q (q (q (q (w 0x26c44ca80b10462 0x74e0e989e28403 0x265405884e30351 0xe9c14541a99362) (w 0x296c1cd83a513c6 0x1ec45d5829485b7 0x82c16d8b350fb6 0x424085893b0e8a)) (q (w 0x308448c82db940e 0x1f841b88113024a 0x97c1b181a10352 0x26c41a584b7132a) (w 0x26c407b82010a92 0x2d2c2328c288353 0x16dc058866714e6 0x7bc1d289e28403))) (q (q (w 0x8043eb835f0736 0xd8c52d8c210416 0x278a100c2570696 0xf741cd81ef1b6a) (w 0x1fa43a7836f06be 0x1d141008a651096 0x1874084810b1276 0x281c52d825d04b2)) (q (w 0x295407b85b70696 0xe940e941ef9362 0x1ec41af82930736 0x82c3f187e51602) (w 0xb6c49d874506da 0x281c52d81090216 0x2d540898c210696 0xd8c0d080f703de)))) (q (q (q (w 0x24641a585490c42 0x6a452a85b70206 0x2c435389951362 0x2c437c8a91132a) (w 0x6a63a688f28343 0x74e23a81331791 0x34120f7cadb0161 0x17fc39342018d5e)) (q (w 0xf8c14781ee85b7 0x1d8c43d42e18162 0x295452684070356 0x26545218d790dce) (w 0x7bc05881a11396 0x29520d0c2e11432 0x1b9c6bc8a4d0042 0x246452d83e31432))) (q (q (w 0x2b6c08180b10342 0x68660c80218162 0x18da0d5c4f11669 0x3e451b41ef8de6) (w 0x1be40f78a290162 0x265432b8a550cfa 0x52c0a088788163 0xb863cf84b283df)) (q (w 0x26720d0c1a1146d 0x1b2407643518dea 0x19ec6c08025055e 0x942408d80804b) (w 0x52c0f782450cf6 0x28dc2c18d55029a 0x21c37b8a290042 0x3b66a58c5a804b)))))))) (q (q (q (q (q (q (w 0x2efc1acc4211991 0xd8452180ed18b6 0x17ec6ae8aec86db 0x84c10c841905f6) (w 0x7bc075823f18b6 0x28dc1b6824510f2 0x3b437b8a290042 0x107c65f436d9486)) (q (w 0x91c20c8a4d0bce 0x32ca1c5c229047e 0x24ec2e1838b021a 0x87410c83431b7e) (w 0x5ac0f18a4318b6 0xd441b6814b00e6 0x1bdc5148021146e 0x297a012c0251432))) (q (q (w 0x96012810d8dd6 0x2952076c0ed1485 0x3b4086435197fa 0xdb662d810c81db) (w 0xe2e52a825f10c1 0xe2a1b6c36d1485 0xc2328dbf0b4e 0x18042ba8a4d0c2a)) (q (w 0x15cc37a85e70bf6 0x22d445f8b1510da 0x78c4ca8e4f0df6 0x43410e80250162) (w 0x290c10c893b0b86 0x8451b80ed06da 0x36fa1c5c6f71452 0x1854001852d0806)))) (q (q (q (w 0x179c2b785fb0c02 0x11943f583508787 0x22fc43683c30ae2 0x7bc0b189cb0df6) (w 0x28dc1c58113029a 0x2c40f189950042 0x170c086821d004a 0x1bdc51482191276)) (q (w 0xd46076836d1486 0x22fc5ad8d490a79 0xd442c18a190df6 0x2c44ca8021146e) (w 0x43410e88f3004a 0xdb452186f71452 0x6c515402581da 0x2c630d81031346))) (q (q (w 0x1242076c7310041 0x26c2086c2f10a0a 0x8b62aa822d15c6 0x174a1a8c6dd0c4d) (w 0x2f7414a436d88ce 0x1572119c65f0466 0xc144cc438b88be 0x37aa03cc6f900f2)) (q (w 0x1e0c14f40838106 0xf0e2e08680860b 0x8ca201c0610ef9 0x8ce201806108ca) (w 0x282201c5371c55 0x29bc08f87a30c86 0x1c2207c5ef03e2 0x15a2038c3470a8a))))) (q (q (q (q (w 0x3d44d74437823e 0x4a07ac9a500f2 0x26bc39689b10dda 0x3d44d189a500f2) (w 0x1ef411283b68027 0x26c43768c69013a 0x268403c89af0e5a 0x3d44d189a5045a)) (q (w 0x26bc4d28e4b0026 0x19ac406401380f2 0x10c14340798686 0x3d627b855c813b) (w 0x7b603281ed0119 0x28aa116c525178d 0x1bc4012845f8e5a 0x11d43758a3488eb))) (q (q (w 0x1fa43da86e088eb 0x424496425984b2 0x114e22980128903 0x776357866303b9) (w 0x28b21c2c3850025 0x2bb44c344b38dda 0x28ba25bca310bb6 0x1a8417d84b71566)) (q (w 0x22d458a87050e3e 0x28b400986fb1182 0x28ba25bc6f10dda 0x2acc6de87050c1e) (w 0x1bc400983fb0422 0x28ba270c6ed145a 0x12dc326864f0cca 0x1bb451684e1137a)))) (q (q (q (w 0x1c74381823a896f 0x1abc24a8bfd0802 0x2b424044e19566 0x13ac081890a89d7) (w 0x29a458a8383130e 0x1bec46088b7116a 0x193c50d86f10026 0x12cc25b84e1145e)) (q (w 0x12ce37880128707 0x16e21c1c6ef0705 0x26f4108c3fb0422 0xe0e25b84e10706) (w 0xe0e1c1845f146d 0xe0c4ea87331455 0xf2e1e5801288bf 0x1d0a058c0b11435))) (q (q (w 0x170c51444b784be 0x13ae3008c3889c3 0x5245c883170c79 0xfec60a83770dfe) (w 0x2a5437586048293 0x8e2278c58d0b3e 0x284c19084050d52 0x1b9c5088d790376)) (q (w 0x56c30c81091252 0x181227bc58d152a 0x4c27b83430376 0x13de3758a950b1a) (w 0x163427b84f11371 0x6ec3028a0a89e3 0x1bfc2b086eb0dd2 0x28a2278c3e309e2)))))) (q (q (q (q (q (w 0x12c227bca370042 0x12bc59487b90626 0x10bc21883930a46 0xe4e33b83431576) (w 0x10c417d83cd1ba9 0x26ea258c6e9085e 0x214c51086a90472 0x1b9c6bc8725143e)) (q (w 0x10e41fa8103130a 0xe4c2588321066e 0x97c3e044b18dd2 0x148e29a86148a0b) (w 0x282a258c4b108a5 0x214a292c6e90206 0x14922c6c3db07f6 0x243a258c4530962))) (q (q (w 0x16e627884b10dce 0x241c37c8a971595 0x174e56589068ba3 0xafc38882591055) (w 0xdc429d81311562 0x138c0c986930216 0x97c30b865307ee 0xafe1a585490462)) (q (w 0x23ec489841307e2 0x2ad42c643f18726 0x23fa2c6c4cd1c66 0xe4c1ab858d07e2) (w 0x1604485848d09ee 0x16e42e885550ba6 0x114c27884b1120e 0xfc60818a1c8727)))) (q (q (q (w 0x2612258c313050d 0x40c50d458d8206 0x28841008a1c8b73 0x1d3447342018cee) (w 0x3ec495821b143a 0x97c10045d18ef2 0x40c2e88a7906e2 0x14942dc834b024a)) (q (w 0x40c4dd42018726 0x14946c682010ba3 0x30bc4a542018b1a 0x166a2e9c113023e) (w 0x2ac41cd83fb156a 0x1de45808a731502 0x239c2f7858f0ef6 0x24ac107821b1296))) (q (q (w 0x286c50e85d301f6 0x16042c68103143e 0x149433b82010dfe 0x80637486e70726) (w 0x12bc3608b270921 0x9543dc458d8a82 0x87a2c7c00700ee 0x324c1c3837903aa)) (q (w 0x1dc143844d07f6 0x13fc25a4085810a 0x1064248858f19d2 0xc5c04287b905d6) (w 0xd0c2c680230da6 0x1b9c55d81cf0cee 0xb6c10f40859af2 0x954214879f070e))))) (q (q (q (q (w 0x18520eac54505f6 0x219c02e80a10b8a 0x31cc5c38b5701de 0x28844dd88e70bde) (w 0x40c4a58a23143a 0x16642dc83dd0cda 0x10a41438401001e 0x95c0ea82e7089a)) (q (w 0x12bc35b8b290f72 0x1b3c29685450a82 0x35e46be80850daa 0x2aec37284f70dce) (w 0x8041a18587039e 0x78c27885250cee 0xdd202ec3570726 0x23dc09885ef1b32))) (q (q (w 0x23fc1ee84010696 0x754173844d0852 0x1adc59487b904ae 0x21436a86cf095e) (w 0xd0c33b83570dce 0x12344858909121a 0x21655d8587039e 0x244415f8d0f11fd)) (q (w 0x843738d79121e 0x24242c0890b091a 0x244c20986e91596 0x2462050c8fb120e) (w 0x21405041cf8176 0xe4c278805d120e 0x216375801280bb 0xd2c282405d80ba)))) (q (q (q (w 0x17ec58d8aee8143 0xdc417f81e883ab 0x15ca0f4c34b1506 0xbec1cc42018bf6) (w 0xcfc2fa42bf8592 0x10c020837c862f 0xdd61fd842e8087 0x2fe21c9c6f70025)) (q (w 0x83c19b8439070e 0x12360128918841f 0x24aa282c24b06c1 0x347a292c5c10b92) (w 0x16062148aed092a 0x2fd42c0844f1805 0x2fd2227c3fb068a 0x16061fd83450b02))) (q (w 0x28aa227c44f0025 0x13bc00c45878176 0x321200cc93d075a 0x3fc45e458d89de) (w 0xb1f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1135026966690889852),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,1474612),(12,59157217612753264864292968906874978313),(13,8412530502476195242009),(16,138546787311701),(17,71637415128336662732808358),(18,138550613057660),(19,16979255381),(20,108313439338637),(24,1035947774888738918),(25,16980295800),(30,1135023660840157249),(33,104465886683271),(38,122060287959175),(44,31132533327436932286980103),(46,16711688264),(47,15201058422391413899296),(53,14899576991),(54,178283314408939000453610389508),(56,7416460400330923974791),(60,127007553233065),(65,7969898749689559433361),(66,2039860),(69,981897982156013608),(70,4464580457792821968904),(71,15237573608719084118071),(72,106115691372716),(78,1035927981531652233),(80,31133566345106709893292054),(82,120410953269398),(86,106114214764697),(87,1491011),(88,7896161282199799537689),(89,767611684168060962188527058950),(90,14429905055),(91,7010555477762455625873),(92,837764099362381959),(93,2072663),(97,1035953266741813344),(98,16710926432),(99,6653437518339196800118881595760708),(100,8191196629828961018006),(101,15504023718),(102,13909299928128272351273),(103,83569326858293),(110,125907840344240),(111,69521425968616984666554568),(112,100616857968793),(113,312064763353001452994820997300640330659934752020307974),(114,15973490847),(115,118210453495961),(118,1134960438250479681),(120,1824004582758621190),(122,990910679573209293),(124,15503909065),(134,138554371768461),(136,139099496185896),(138,14647012049144898576388),(140,118209782268051),(145,12618036868861837647879),(154,1139523418150256797),(157,8744301683124866555945),(158,7261830578286269596025549368918039),(164,9187451432342023110809),(167,7674714813513627435144),(169,7181353014),(172,1035953272043544681),(174,127007486189744),(175,10330613570575056158737),(179,36059163474342033440765002573530923145),(185,136352193511526),(188,389300641935207681905832873525591345864708),(189,8117436682828535537818),(190,1026942767542566966),(191,12282331302),(192,623991905909953896149295538329),(193,13208364209366676987945),(195,1004420926617862174),(198,999920078253678749),(201,257522661737839316826474324009),(205,995397782834733202),(206,4464607518978239930438),(207,12101532538946816909380),(208,138552827879548),(209,75264044941172009836642377),(210,76167972019532010070442038),(211,1116978479696379989),(212,5679698654328172285917706078986265),(213,6247244621162348395399592877989894),(214,11363757328498919055401),(217,927846537203146886),(221,106114684526745),(222,1004404982089474194),(223,7449862207),(227,12953313437),(228,10921269704093625294886),(229,2535558723118196651330077731618838),(231,83571205922840),(233,257522661627167870578587910151),(234,66499000721093323551645828),(236,122607224676495),(237,122608365469839),(238,1040457420219203752),(242,999917328266616985),(244,421967749342159459622661977496996930535428),(246,36573843294889681027776529),(247,9298127371192272715900),(249,1040457422366949576),(253,906280311418238056168472035369),(254,128108607766600),(256,120411020517526),(257,89464347903039054343880711),(258,11363649248705133297709),(259,108202919607636518030991401),(260,106115020169376),(262,1121512867729973332),(263,990898032773161117),(264,139103657533623),(272,13134568225872583925796),(273,548888),(274,139101979811997),(275,26297162171439285639913479),(278,126457260597391),(281,6653363282440613975439819894235141),(284,33249260523575288963399721),(285,1004424227301474462),(286,262472608211103519599787155462),(300,130870057143776410199203876),(301,2150190453584585897409895756611588),(307,7121168376110976245813),(308,69521167687169556727668870),(309,10847144912193109417990),(316,8322285620),(325,14905446628856175190060),(326,105561505865824),(327,1134990677303271477),(328,118761685917903),(332,732891939054826197901163962393),(335,10330361345906179227665),(337,93695551328666361425813529),(344,869283249036984348),(346,886458763716739102561779728391),(347,574473699433001609407595872390),(348,869283249036443676),(349,981902929958609095),(350,9298190405637694103591),(351,869298093853868186),(354,36573843430014714292641833),(356,12483674284),(359,46246947236024010383204382),(360,93393356942914879471820836),(361,99135754595081671299113028),(362,807160482324201356930176049158),(363,257522661221262924919569956886),(364,127008962519209),(365,14698397855),(367,1135043453593067585),(368,65894427067769522454855813),(369,12819341489),(372,2150098843603716459575852614696964),(379,107598382910852910686052425),(381,12953575596),(382,1387177408666705956),(384,9335115471767653818518),(386,15975065032461302022161),(388,106115691282591),(389,869295344135151761),(390,1035927981732978822),(391,8597218685024631701641),(394,28409332016491339223692379561339399893000701337625),(395,1044947826982265005),(396,824242854582845526),(397,869299194304897169),(401,869295345141801113),(402,14610298719827592028177),(403,13134545706772720951337),(404,9298230997419579277484),(407,139100905914525),(408,8117414157133615865989),(410,767581161964500669508966826006),(414,869298094659051665),(418,12953510023),(420,67103426741923787264565398),(423,69288118900976797830923147639467089926),(424,13134536689678197006341),(426,12819202207),(428,106115557089441),(429,15973671119),(434,906280312082334367367880622150),(435,136902083379264),(437,1022571721747150195295640870967),(438,99135754568063921825587208),(442,106115154444448),(447,100616858026134),(449,117660697174102),(450,106115557081140),(451,106115557081245),(452,9298230997419579539660),(453,990910679573176453),(454,869295345208918173),(456,99135754491495030974652441),(457,1744948),(463,9335047910077265846336),(466,106115489857695),(470,13134550211474074664996),(474,9150454358652784410640),(475,98966516727893),(477,105015844151461),(480,968391028141875336),(481,12544348973408069525572),(485,139101174472756),(487,139102986444973),(489,32039670540121858879045636),(490,113945095885364726375833625),(491,139100905988253),(493,1135011022027219100),(495,4575283464424686755886),(496,1540281106178498585),(497,16711753881),(499,725163659088871452),(502,127008962699471),(503,1139540462862188701),(504,116554675429401),(505,1769950940997296134),(507,3984960646211910934569),(508,12282331286),(510,7969961819875954598024),(513,99135754568056224639950865),(514,15973490865),(515,107598198429891477224464425),(516,16710983780),(519,56830176156968597781785874137180528665),(522,66498890031621131545608349),(523,9335128966623616827420),(524,14899749036),(525,31133566520768538924982345),(527,126034354072506568654004260),(531,7261357684284088551168453196193858),(538,886464203882927368394676707396),(539,12617996332615759814681),(540,12953534641),(541,108312969494662),(542,109411205955716),(547,999917328065110169),(548,255046176163273525740431646761),(549,118210453299357),(550,106115490046128),(551,12953509940),(552,117656133484609),(553,12953321524),(554,9150553451591300604024),(555,886454532439467932373360123908),(559,14362288214),(560,127558852403366),(561,2535563671855190644014079054757892),(569,1135032457134612545),(570,117659892129878),(571,2150190454491575450563941530673191),(572,13208364209366677250121),(573,12027736550504854511622),(574,9150409310561278820382),(575,31133566511758590756855849),(576,963856087936311349),(579,127558852731087),(580,8523328098446211088519),(582,138550612819992),(583,1035941177416278150),(584,1135037413527748780),(586,15503728817),(587,1139528367697362984),(595,299612623073582792313586130969),(597,1139547059529613432),(600,1035932929870848134),(601,2072628),(603,36574064795469738422902806),(604,8117490733720645378193),(607,3088743),(608,12618009843415648755743),(609,3948067158065498464297),(610,4464580466589988864008),(612,3800421132487614603289),(613,1117015316825890936),(614,106115154313373),(615,15053020595190753755202),(617,112709740839044),(619,881516070503235680685217357860),(620,113809252466820),(622,1787975785739886598),(623,120406322233476),(624,9298113844446847803421),(625,93997782959226897801060393),(627,8560316177031829520541),(629,1117015317564457080),(630,65969227100266819955277148344132378649),(632,136902150922312),(634,1135029716073283614),(635,138552828133500),(640,1135029716476592284),(642,103366241132677),(645,20771276772418671401920975528800731144),(646,108202919607636518232317959),(647,534854479835244654021854863513),(651,124827752556162073682960457),(652,1121513966302068809),(655,99135717629532080812924953),(656,15827761329388399509577),(657,106389051217826614702506001),(658,954848891298914397),(660,15504023687),(661,11437373169107428777991),(664,14899667116),(668,16710942816),(669,93393320049403090404974596),(670,99135754568056224505733137),(677,250085952787394322802864758806),(678,886396201694690895436865437737),(681,257519336601526065335468851208),(688,15637946545),(689,819740899793092661),(702,977398225181523992),(704,12953551031),(707,16980295776),(710,4021768550024430632966),(711,262470492037476332792856125446),(713,89464347903048400192700433),(717,8486371573100698853544),(718,122058743996573),(719,106115154288793),(720,31133049917338539434254358),(721,4706083592785844875715963922743428),(722,4464580473187998277668),(723,127007351972033),(724,69521204589664901858009238),(731,1892447),(733,7121289985950399848601),(734,940906369503238031822543355964),(739,15503966398),(742,9298203975272059240620),(744,954863180184985625),(749,1072164276793168497290850508841),(754,9150553435095270719608),(760,4464580462741496823816),(761,9298194951023394496617),(763,9298203973619302129836),(764,106115154362518),(766,1139531116677685405),(770,900818891990278216),(771,9298194966416557285481),(772,139104127606967),(774,2941239),(783,1026906483659022389),(785,981897982156275784),(787,13134536697924534214661),(788,1117019714133884982),(792,124825465155388385798840342),(793,3468379739159299039239),(794,402911604467305548626650698080924291088388),(797,1076488417469587590),(799,8191345273908451582099),(800,139101979730077),(801,1261025489527685125),(802,8486502191785355886792),(803,905311496300576903),(822,819741999438700567),(823,127008492757151),(826,869298093987979417),(831,65289927048272686871511094),(833,107602884474849399105036329),(834,106115624304794),(835,1026913082138239072),(836,122609909473438),(837,7822320286348798533641),(838,106115154411686),(842,3099179118368118587396),(843,1639378441399271468),(844,1540282755446136851),(853,1035913683047981109),(854,201218077605934),(856,1387154318989631524),(867,126037490032514844821200937),(869,105011481419843),(875,11363649245956488470569),(877,124825391327875843876003871),(879,93997782959210404992327709),(881,1616826354777866278),(894,267426484283635819374929559620),(898,16980123837),(899,4464575966839457521686),(902,869299193499558033),(903,1022569908321486752808014635049),(905,36573843389496062548303903),(917,36573843389496062011432982),(924,13208332683068834390054),(925,1769950938648330244),(926,1787965337157812228),(927,299612018352387029025778114582),(928,1751958533056086060),(929,36574064795469738422878230),(930,1823994134176776196),(931,1842008532686258180),(932,126034501659974905484714052),(933,3514711),(934,84628386433217748785111057),(935,3547445),(936,9150485859658302169097),(937,206716307038249),(938,106691540967680800759291942),(939,968358042658701408),(940,255046176679795866753950859272),(941,257515709381291294091886379016),(942,138555176222804),(943,4464580474287509905446),(944,108202661339699891323461673),(946,1139528367697477686),(947,3481873),(948,3514641),(949,13893116063),(951,31435871731111196889522201),(952,881451090740431394915691765796),(954,4462669912998103529003875686301836),(960,3514649),(961,3547417),(962,14647106643980540108804),(964,89464237222577361335427080),(965,4827787959666002072814074915397640),(966,1117014766331559990),(968,232751467765222564116929134614),(969,3547423),(970,113945095885364726577160217),(971,8486529200182671515712),(973,7969898751338826875013),(974,3991974965117418947939198830384207515460091908),(975,119860794826885),(976,15053466460350761779266),(977,1540282755445891091),(979,51177428023221085351112044226535464966),(980,138552692867137),(981,136903425572948),(984,3481897),(986,3547433),(987,7822288785896458846236),(989,1783483730447679532),(991,1819512527466643500),(993,1035942826683719814),(994,255046176606035923052932800553),(995,549710364511243523566135820422),(996,15052921508301967499268),(998,118210788843670),(999,869298094659117216),(1000,869298644079050780),(1001,14942340130748496445506),(1002,136347764326487),(1004,1135012122142826652),(1007,11474329710398745780265),(1008,11437445230550093045801),(1012,3547447),(1013,4464575975085928947734),(1015,11437445226701668032534),(1016,990910679572848773),(1017,3350845),(1018,70125741290952663082532997),(1020,99135754568056224505602065),(1021,995412629462950021),(1022,130857454854279),(1023,3547457),(1024,118757524684809),(1025,6936696433976968110220),(1026,10330424401798990340103),(1027,89464348038143194538647559),(1028,170158797070203461017491916287379673071620),(1030,127558852673712),(1031,89464975092337560468619289),(1032,3252551),(1037,3449161),(1038,3481929),(1039,2941257),(1041,1040449724912705683),(1043,14610298737421724516418),(1044,1878068121400131634),(1046,106115489833105),(1055,3514709),(1057,107598382910851808959569961),(1062,13134568226422474448964),(1063,1333122667058085893),(1070,24093073512),(1072,13208413748962578186278),(1078,3514721),(1079,1026900988382969956),(1081,900800198816596040),(1082,954843394345042004),(1083,864771401797632064),(1084,1134987379439861884),(1086,89464348029142593159110694),(1087,3481957),(1090,2109625644956453574011460675485704),(1092,3481959),(1096,963850593599782998),(1105,684627416702812184),(1108,80273342496864),(1109,1860053722890649650),(1111,126034354072493372836585513),(1112,1117012568181407864),(1113,574469467639090998014450401412),(1116,14905446628855839596585),(1121,9150409303414520447096),(1125,3416445),(1127,129757943226544),(1133,711654512695975969),(1138,129757875667113),(1148,13208413752811003355174),(1153,106115489849489),(1154,999904682876256414),(1179,8296352310013454361379438493581316),(1182,544994935452770340),(1190,7895918079571503816727),(1198,1135012665455452224),(1201,1035953266741813289),(1202,465523892125557326400555437718122614956036),(1203,123314344747336099095494722),(1205,4464575992129231691817),(1207,626434233611070915574023757865),(1209,118761550749765),(1211,15237433991081509568534),(1230,9298185943824139755625),(1242,62871706577752443885592712),(1243,106114684674208),(1263,108211478896886720403791879),(1266,7969961814377993674887),(1269,118761685827607),(1277,1032498818955718821412696924228),(1278,89464348029139843910148101),(1279,12544348975607361216585),(1282,1116972980930379896),(1284,15827743316089871400992),(1286,977365239832690760),(1298,869283249305419806),(1328,12618036868861838114889),(1330,1540282755446382614),(1332,3416421),(1334,3579060201952221798408),(1335,12618009843414641926169),(1337,3383639),(1340,3383607),(1341,2547993),(1343,1265563178176782358),(1344,1540282755446104086),(1345,1396149973036736534),(1346,11437373172956055117855),(1347,118761685508249),(1353,13208364209916567396422),(1361,7121159369465303056526),(1362,977365238222061640),(1363,977365238222078024),(1364,64987179143083960426365063),(1366,14429986975),(1367,31133566520765789206003734),(1368,11363649245956354228265),(1369,1892542),(1370,15503728823),(1371,1040449725718405270),(1375,12282224790),(1376,3416405),(1379,1540278906014343187),(1384,954869236693827668),(1386,972894631259349149),(1387,106115489931424),(1388,106115489980583),(1390,206716306792489),(1391,139104864895060),(1392,16979525716),(1395,16040542380),(1398,106115624304809),(1399,968384434159108228),(1402,106114684543129),(1403,3088693),(1405,12618036865012607426579),(1406,8560262140434176327816),(1408,3416373),(1409,139101979771037),(1412,62870636653085369849487502),(1413,9297843613625530097688),(1414,1044941227764777096),(1415,725165861937872960),(1418,3383655),(1419,2941285),(1421,999920078253432979),(1423,8560158544446727987336),(1424,106115624149152),(1426,1071984266475577509),(1429,1139516820409262233),(1430,8560262144832491298952),(1434,1387141674270367780),(1437,9150454357554480742416),(1438,1396149973036736550),(1443,1697890048424689700),(1444,8412616123095850721344),(1445,1540282755446382662),(1449,136903559659604),(1450,28412966863738020437475350),(1451,28412966809694825110355993),(1452,1071984268556165296),(1453,3514697),(1456,12544240884268099321929),(1461,22079807592),(1466,8412616117598292582454),(1470,2924873),(1472,2924841),(1473,31133566412661804285370376),(1475,18740379517029239962648584),(1477,2433305),(1478,12751593567),(1481,11437229051169768464409),(1483,1396146124611698710),(1484,10330505466592283009046),(1485,89464237222577360865640456),(1487,89464237222577360865640473),(1491,136904768675993),(1492,11437274089915827929119),(1494,15200585535083281694788),(1495,7822131103828367826967),(1497,130857454641328),(1498,1026918033095172228),(1504,13356163207),(1510,124825428261900238379884582),(1513,8486475169635688054937),(1518,130857387474983),(1519,130857387212871),(1520,1531277205727518788),(1523,12953509911),(1525,2150098845719447346883892655210500),(1529,855787295844065437),(1530,12953510054),(1531,103366240837765),(1534,1892574),(1535,99135754491495030840434705),(1536,869298093987987615),(1538,1556591),(1545,36573843245363280944029721),(1546,12953510038),(1547,12654934852911363571720),(1548,12147720276),(1551,12282224793),(1552,9297978755151536250903),(1555,9298185943824139460677),(1556,127558852591782),(1559,106115154305174),(1560,127007083511974),(1561,262472306053458110236139733022),(1563,106115690315806),(1569,108202698242201285109932073),(1570,118761685901513),(1571,981897982156210240),(1574,53199119357155448965939336),(1576,11437260579116945760281),(1577,1134992876326527001),(1581,138551350992993),(1586,1135025316550377502),(1587,869298093987979421),(1588,1761487),(1590,37480722203628425615786028),(1592,15504023750),(1596,1004420928631373854),(1597,32038895664264827462058000),(1601,1639378441399271473),(1602,3099395317541934088198),(1603,999917329072070806),(1605,1531274456948449348),(1606,9335169515514481582200),(1607,129660762420795607546511374),(1608,136902083248192),(1609,14899749047),(1610,13208337187766832357414),(1615,255046176679795867854066466838),(1618,126035128849273411609174061),(1620,1396163716931960851),(1623,257506036793998641153001570312),(1627,1932061834005889032),(1630,9297978721614351212598),(1631,15348127970173423058976),(1633,106115489857681),(1634,574473094970082794893887996036),(1635,8560329690579020873862),(1636,1556655),(1637,1135024760351801409),(1639,1433759),(1640,963875881762955350),(1642,107599010100150317097787465),(1643,981901280825409620),(1645,11437445232199360462895),(1647,3456759802610970293228846808983953707041439748),(1650,120411020517574),(1653,972895729294246041),(1658,139102986404013),(1661,8486475169636828758150),(1664,118757994471559),(1668,12618036868861838041110),(1672,119311441600695),(1673,37480722203628425615786021),(1674,1121523864927010968),(1675,272378244514564324466885181462),(1678,106115624304815),(1680,15200585535083281694728),(1686,14899699867),(1687,119860593524832),(1690,14899724463),(1693,990910679573143685),(1696,118211795476633),(1697,869287647956467848),(1699,8043649699386536173714),(1702,1139540462862344349),(1707,1842018981268332550),(1711,13893091487),(1712,981897982155882520),(1715,118761685901462),(1716,15975272215088604815391),(1717,127008090284239),(1718,14899863751),(1720,15973408940),(1721,972895727079465095),(1723,972895730300936327),(1724,2040039),(1726,127557242003632),(1727,118207836004499),(1729,206716307021865),(1730,1071986467646464175),(1731,8781695141207319584934),(1732,16711876777),(1734,16711868617),(1735,1044931881915940903),(1736,9150634525732254580777),(1737,1581231),(1741,28412966877252667945951263),(1743,31133418915280303409061913),(1747,107598235323386772274618404),(1751,869299194304913561),(1756,1121515609998917656),(1759,9298059812248247607377),(1760,262470492295739762522475372550),(1770,116558701961241),(1771,1067474069577007261),(1772,1044962121572753543),(1774,119687567288493311217205314),(1776,990909029500002437),(1777,11437373172956055117849),(1780,107598124516805045628854313),(1784,36573843357957120254713887),(1786,108203325431501441642864647),(1788,118209782268057),(1798,36573843430019112808931369),(1800,8191327264457341788313),(1804,118761685573767),(1814,62871559003799853940744334),(1819,1134999473195065384),(1824,9334903781686459678748),(1825,1837536825003573292),(1830,83571205636120),(1833,91269532221494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274a0d1c1a31415 0x14843ee45998206 0x21fc2e084d68a43 0x135e3ee883f0fb6) (w 0x2e6200dc01b0025 0x16e650c895b03e2 0x24020cdc19b035d 0x68c50d41af8b32)) (q (w 0x166608188f68347 0x2462194cb250651 0x9643dd45d3974e 0x135c17e8841035a) (w 0xd2c32f823116c2 0x3b601380ec8beb 0xe2a248c2ef0921 0x2b5a1c5c00b0ff6))) (q (q (w 0x7e60f181f90f6e 0x11b6099846d0ad1 0xa2c099801d0e89 0xdc4654835f040a) (w 0x2bc3f4874f167a 0x1e9a00ec34b06c6 0x1fa43a782590a56 0x8c41a58363015e)) (q (w 0x2bc1d888088267 0x13742fa428b86c6 0xd2c1b180af044e 0x2062113c5c10a92) (w 0x6da295c53d083e 0x42c14545f58eea 0x8a459a460f81ee 0x260c22289848c33)))) (q (q (q (w 0x1886092894c8c3b 0xd6a058c0b11459 0x78c65b435b8d72 0xeec1b784310fce) (w 0x4742dc43bb87ba 0x18f639889948c6f 0x7c42a580ef0515 0x2c0436b428b823a)) (q (w 0x3fc5cc877b0516 0x1912145c11d03e2 0xada322c5711ada 0x40c00942b788b6) (w 0x116e37486eb130a 0x22a1e4c3c90025 0x42448f46658bf6 0x158422d88fb0376))) (q (q (w 0x1ba44c286eb0026 0x2e9c08188fa88b7 0x1ba4009898508b6 0x33241c3445b8dd6) (w 0x335421346678636 0x2c5443f85ed0bd2 0x170441c883d0836 0x194430e89890786)) (q (w 0x26544c2898b0c2e 0x261c37286e90dce 0x124c6bc898d12fe 0x38da1e1c45b00ba) (w 0x116e1e189930dde 0x18761e1872d1325 0x1bc400981091309 0x116e22d861d132a))))) (q (q (q (q (w 0x17842ec8c690115 0x1062045c6ef092e 0x31a4350869f0cca 0x125c1e8808b0e3e) (w 0xd1c4da408b8dde 0x22c71b44978436 0x116c1e18993123e 0x116e21c8c668117)) (q (w 0x4a30ec11d03d9 0x22c4c4436186c2 0x19963348d868117 0x2c2406980450f85) (w 0x25f2069c22d012e 0x22e4c487330116 0x8b635b8d850e49 0x25f431e808b0221))) (q (q (w 0x262404589930786 0x1ae301806a8117 0x37e26d85fb01bd 0x2a02088c40d05b5) (w 0x92c00943c38226 0x8fe11f80128497 0x4a1dec3bd0025 0x1bd400943c7878e)) (q (w 0x91612280128c7b 0x4a123c2470025 0x93c009424d849a 0x94e1ab8252849f) (w 0x4a12ac35704a9 0x2fdc009467d963e 0xf6e1ab83da8d03 0x4a353c9fb0025)))) (q (q (q (w 0x1f4400946b99832 0xede1ab83b68d87 0x1812104c2090025 0xd5c011460586ae) (w 0x9601280128047 0x4a1abc48d0025 0x684009447588ea 0x4e28280128343)) (q (w 0x6ca246c7ab144d 0x7240b541b383ae 0xfac3df416b885e 0x1d143bb813707d2) (w 0x1b8c0c14005800a 0x109418f413784be 0x72616383d90fb2 0x1d120ebc6031c21))) (q (q (w 0x3112101c2e90406 0x2ec16f42c78af6 0xf662418cc4863f 0xf7a212c21d08a5) (w 0x1f841fb82f90702 0x287c11c82c90dbe 0x24ac35486b70966 0x2c0c39286ed1442)) (q (w 0x13945148ab30e0a 0x141657b86d685f3 0x287466b872d05f1 0x106456885fb0c02) (w 0x1b862fd872285f3 0xf745c383bb1b1d 0xf3419e84290d16 0xb040fc811d1baa)))))) (q (q (q (q (q (w 0x1b3a0fcc34b0586 0x345c12b86a90046 0x4c423585ef155e 0x194430b81f91b72) (w 0x1b9c6c48a1d143e 0x124c1a18679010a 0x8e2468a2700ba 0x7e657a8aad1a29)) (q (w 0x324c1bc856d0345 0x139c21441a387f6 0x252c0118dd515a2 0xd0c2af8aad1b72) (w 0x68c4dd80850cf2 0x17424986e71b12 0x7e45d7433d944e 0x1c942f386a91a2e))) (q (q (w 0x8c4a541f98e4e 0x11ac0fc840105f6 0x68c4dd833d1436 0x362450f86170ca2) (w 0x12341a186790dce 0x8e513805d0926 0x1f6c29d887f0c4d 0x6ec49583b30dae)) (q (w 0x1b9437f8a290ac2 0x185c02e80850b0a 0x28720d1cd791442 0x288408e80a10036) (w 0x7e630d855f1af2 0x68e0fc81a31211 0x287a0fcc6f90045 0x26140d1833d8dce)))) (q (q (q (w 0x31e42ce41a383f2 0x9c01041f99296 0x9e32f841e8043 0xb0c4788b3b1899) (w 0xf340cd81b68777 0x4b41b8419b8586 0x1dc420f41b784ba 0x5b2345c44514d2)) (q (w 0x1b8e03a85830296 0x1a5c1dc87f31131 0xc6618c8c148773 0x2752375c6710fe9) (w 0x1b9451a46f188a2 0x1bc637886f5946e 0x60237bc6e71469 0x11d433c84810686))) (q (q (w 0x1c24378815b1b72 0x28d437b8d89146a 0x11d63728a368303 0x2120c0ca350302) (w 0x2ffc40c8a69080e 0x28b432c8537088a 0x35e451786e700ba 0x87437488e91436)) (q (w 0x28d40c089871456 0x120637a8a2b19a2 0x1bc639282e30d9d 0x7e193801f08ad) (w 0xce51580331995 0xcc4ea848108a5 0x4245a98a348deb 0x29e43f046f58dea))))) (q (q (q (q (w 0x10ac14b83dd0f5a 0x10e447483bf00ce 0x97c32c8321068e 0x167c4de80850376) (w 0x261c6bc8a2f00ba 0xcc4ea84810302 0xce37a892d146a 0xc1c3af418188be)) (q (w 0x2bb42cd42978606 0xeb4077858c8607 0x185c32781030c4a 0x261c37480b08857) (w 0x17448586e70a32 0x27540c0845f146a 0x19b431089bc8163 0x120617d8aec8303))) (q (q (w 0x1cbc6be840513ad 0x93431645198d6a 0xf84207458d8d3a 0xd601a8746881f) (w 0x126a25cc5dd0971 0x2a0a2cdc4410a66 0xcba310cb3d006e 0x150434f8b03045a)) (q (w 0x1bd61ae841e8cdb 0x1bde50b8d091469 0x1efa381c24506c1 0x80e1b180af0406) (w 0x2a12385c7470f91 0x874716471187d2 0x197c6ec808a8e3b 0x194417b47378c9a)))) (q (q (q (w 0x126c00b803485ef 0x32f44dd40358946 0x1494270893a8ec7 0x149601d849e89c3) (w 0xe0c019477180b6 0x1dd66b981708707 0xd661b083590709 0x29023bbc1750056)) (q (w 0x107c45b477d810a 0xb8450787998df6 0x1a1c20c856f0bf6 0x8a412582451472) (w 0x173c0428a4106b2 0x28743bb84b3004a 0x92e0b881750562 0x92a157c2af0115))) (q (q (w 0x58c2ba424b8c7a 0x1aec188848f085e 0xe1417d87250d7a 0x92c340807d078e) (w 0xc4666483848497 0x360a1acc3c705f6 0xac42e7841f116e 0x22c51c868708a6)) (q (w 0xd843818229049e 0x1614520802506b2 0x28741258aa70966 0x1062125c3930706) (w 0xf1c1de81990b5a 0xd842408250877b 0x8043cc8aa68d77 0xb0c11f81990d0e))))))) (q (q (q (q (q (q (w 0x8a431e8a390d76 0xac42e783bd06c2 0x104c2298b0f0426 0x946bf8a1d0eae) (w 0xe0c1c988a90966 0x15d2125c77d0496 0x1adc0e443bd8296 0x2c3c1e583c7070a)) (q (w 0x195470641c98826 0x22c11f82a48d77 0xf7417d84230d76 0x283c51d81c90d0a) (w 0x122c022804f0092 0x351c1de84650906 0x3418c8201137e 0x214520814b000e))) (q (q (w 0xbea024c3830496 0x7262108361047e 0x22c033825f0be1 0x87447581c9077b) (w 0x72621083610452 0x52c02881db088d 0x19c2f841db8916 0x108e12b82770116)) (q (w 0x23ac0e48a3b03b6 0x10841b08229043a 0x28e20e4c0851482 0x26fa0edc65b0c7a) (w 0x1c0ed81c90632 0xe0c12580851482 0x7260248169154e 0x360c18ccaed0115)))) (q (q (q (w 0x11141d68a69116e 0x10861b082290caa 0x108451c82470779 0xc4432a83610452) (w 0x26fc10e88eb1476 0x214520814b06f2 0x14418e864a8623 0x2fa13dc38504f6)) (q (w 0x144244864b063a 0x9ec1b082290846 0x76c10e88eb0426 0x5a40e483110916) (w 0x29040a58049154e 0x92c1c98a1d010a 0xd0c04540498706 0x726123808a80a3))) (q (q (w 0x114a0edcbb50861 0x86422940498092 0x92e3968048848f 0xd82009c3c70025) (w 0x12cc012424f849e 0x65a125c24b04f7 0x92188c6030bf6 0x183462143bd8e5a)) (q (w 0x5040a58a048843 0x197c222852a8847 0x14ae17d87248913 0x17c652584890115) (w 0xd84114824f0e06 0xfd45768250849f 0x35fc0cc863d0586 0x194439b8a528333))))) (q (q (q (q (w 0x18f45254251883e 0x21a40cc8a0504a2 0x78c2f385fb0c2a 0x8a429b82130432) (w 0x942e0824f06c2 0x114c21288f10966 0x9460428393144e 0x106411f824d0be1)) (q (w 0x17041b0822904a2 0x12cc212802511e2 0x28340428393144e 0xe0c024824b06b2) (w 0x9362e0827a804b 0x108c50282010331 0x2142298213048e 0x17ec2b782e08333))) (q (q (w 0x93c20c8171142e 0x66400986810056 0xe4c513824d06c2 0xae042842511e2) (w 0x94015814b0ee9 0xe0c024824b06b2 0xae2758722804b 0x76a024c1430c8d)) (q (w 0x16ea0a1c3610426 0x6661b0823f0686 0x50e0cc863d0285 0x50c00983091b5d) (w 0x1a1c11f84808027 0x941de8a1d0002 0x18f4259839306c2 0xbec68e82c88287)))) (q (q (q (w 0x41c3c981788333 0x272409884c11096 0x10a416583dd07f6 0x17bc52b84390332) (w 0x16b429388b0820f 0xe6439387250d12 0x23c449c810707ea 0x289c22984250432)) (q (w 0xe4c520801312b2 0x157c0ad8223010a 0x14742a34013804a 0x1c8c3688689020f) (w 0xd640a1801282f3 0x24bc0f388ea8027 0x292a0a1c8db129e 0x230c60a41998de6))) (q (q (w 0x1ce039808a83b7 0x4a0f3c72d1151 0x19e404542478212 0x291411389c28497) (w 0x22c51d86e7099a 0x91c4998219015a 0x13c46bc8a4f0026 0x6ec084891a844f)) (q (w 0x4c17d8401067e 0x5ac08985a0849b 0x2c84045865904be 0x179c530884b0f6a) (w 0x93412382b90e4e 0xd2c27882270a92 0x1684045416b8026 0x2b4498424d8696)))))) (q (q (q (q (q (w 0x106c084824d0dce 0x4c0b585ef0262 0x5ae2e084f1044e 0x93e4e0859f1261) (w 0x179c0568c931245 0x93c23f841b0116 0x17040b581090dce 0x5ae27882270026)) (q (w 0x24bc09880ad0499 0x24bc0e38013129e 0x5ac12384f1044e 0x26fc2cf892e844f) (w 0x5ae0b58247044e 0x187a113c2310911 0x21ac40d8bff088a 0x6ec04581430c2a))) (q (q (w 0x170400985611b12 0x1bfc32686e70a6e 0x35e432285e7155a 0x1be40b580330b0a) (w 0x23620a1c4f10926 0x1bfc2b081bb0212 0xcc2c280130286 0x1f820a1c6f902d6)) (q (w 0x24cc49883dd09c6 0x5240dd842f1246 0x4c6c483470116 0x1614373821d1af2) (w 0x50c37c816b0066 0x24ba0a1c0130212 0x15840a4c1bb0212 0x16140a186ff0026)))) (q (q (q (w 0x50e37c816b0066 0x21ec0b5cb150bb5 0x293419389cb1106 0x1b9c613808b17a6) (w 0x296c27884931b12 0xcc2c286e514aa 0x35e400981430042 0xc3c1fe41438df2)) (q (w 0x91e2c28d79028e 0x50c126c6e50eb9 0x1be40a18022849f 0x96463d82028047) (w 0x18403383a30f6a 0x1d64224888d0256 0xd2c2358761193e 0x1a4c118825f0ca2))) (q (q (w 0x91c4a5406187ee 0xcc6dc81a30dfe 0x8344dd86f902b6 0x184045412b8286) (w 0x93c00984130046 0x26ec37c848d1446 0x50c09584f1041a 0x28e2011c143067a)) (q (w 0x8a030c9bf0892 0x350c04540238dd2 0x50e0a581708257 0x22a101c2ab0115) (w 0x12545ac42479642 0x198c63886af03e6 0x198c5d98d2e83e7 0x49c19a424f87da))))) (q (q (q (q (w 0x2434087894f0562 0x24bc3b684ed18ce 0x1a2c1d987410f76 0x8c44f88a3d05fa) (w 0x43e36b839b0696 0xf3c128c4f90da1 0x31a417d8d2f0d4a 0x1abc37084950e4a)) (q (w 0x9640d6810e84f7 0x1ed43a78b5b0466 0x230445b88bf0fd2 0x2904330834b15ba) (w 0x3d2087c2311af2 0x8ce35186d109f2 0x19ac27d84871a5d 0x1b8424a88e500f2))) (q (q (w 0x187448640798d5e 0x43c2a1802511d6 0x26fc4a780258da2 0x10641fd84010d46) (w 0x290c045855f0b8e 0x93c3438a3904f6 0x283c6bc8a41092a 0x1e41ad8d2f0b4e)) (q (w 0x87a087c6af0dc2 0xaae2178379029a 0xfec3518025137d 0x180c4a78ab305f6) (w 0x34bc2d38a0f021e 0x93c51c868706b6 0x1e43708a430116 0x2904357855f04f6)))) (q (q (q (w 0x1caa012c4951af2 0x35e4520865b0b6e 0x10044a7813107ba 0xfec4df80251456) (w 0x14c0f1878a80f3 0x4c33e8209121a 0xfec4df82fb07ba 0x3ec0da892e821f)) (q (w 0x24340438b0c8413 0x1cfc045810f0412 0x28ac4a7813107ba 0x124408683fb137e) (w 0x1b3c175861b0b0e 0x35e452082fb0d5e 0x100411d85e70cd2 0x34bc5fe85ad004a))) (q (q (w 0x283c2d3849502ba 0xb640ee407980f2 0xffc1fd80791472 0x25da03cc6af0e4a) (w 0x5541be410f8262 0x155c37a88ae82bb 0x1bec4b78445116e 0x1f9a0eec08b0cba)) (q (w 0x17bc5428131191e 0x93e19f82f28413 0x21ca13dc669198d 0x2ec448858303ba) (w 0x27ac5cb42b190de 0x9ec018825f09c6 0x19fc1b181dd0c46 0x10f405d88910562)))))))) (q (q (q (q (q (q (q (w 0x21bc26984df09b2 0x1bbc43a40318116 0x40c64240318062 0x25ac08b812109de) (w 0x45e00d83f70e0e 0x22a090c6ef10f1 0x40c43a41dd8cf6 0x1f32158c12104f7)) (q (w 0x178c1e742b9828e 0x1bb401880ad0902 0x358439988770e0a 0x21e426f81210562) (w 0xc645484d909a6 0x137c01886e51161 0xc626c84d310f2 0x3932023c0470365))) (q (q (w 0x99c00940ad8026 0x1c610a80708243 0x34720d9c543092d 0x197c14c421587fe) (w 0xa6610d830a84cf 0x1c3a158c45d0dd5 0x9940e942d98cb2 0x20e2c1808283a7)) (q (w 0x59a16ec2dd0771 0x193c1b2416782d2 0x1611180048613 0x111401086510395) (w 0xc2e19c808a8397 0x22a19ac33b0115 0x8fc04542418482 0xce61a0808a847f)))) (q (q (q (w 0x22a19dc6730115 0xccc04543418cd6 0x206040808a8667 0x22a043c0870115) (w 0x1bc045407b80f6 0x1de03b808a80df 0x22a122c2450115 0x9bc045426d84da)) (q (w 0x9c6138808a84df 0x22a13bc2770115 0x90c045427584ea 0x926124808a8487) (w 0x22a03fc07f0115 0xa6c04542a18542 0xa7614e808a8537 0x22a139c2730115))) (q (q (w 0xa9404542a7854e 0xab6156808a854b 0xa12045c2a90115 0xa2414042858512) (w 0x9fe144827e8503 0x94a141c2890505 0xa2404442538512 0x21e401884b28113)) (q (w 0x134c697872d0063 0xab2144c4d909be 0x9cc43b42a980a2 0x2c5c6d343439366) (w 0xc0a1b2c6170e72 0x1440dd437d87f6 0xc4e189827e8707 0x109a1ccc05b17d5))))) (q (q (q (q (w 0x1cc445443b98b36 0x281401188770062 0x1ba450243bd8512 0xef4451827b0512) (w 0x1bfa144c08504f7 0xa2450243bd8496 0xc601881e70513 0xc242a78937114d)) (q (w 0x2bec2358b15084e 0x6fc1b941e794e6 0x97c0c184a7037f 0x12fc47c4183824a) (w 0xaba184ca4d0df6 0x8c402883ed83ba 0x13dc3798a4d0342 0x202c62d80190452))) (q (q (w 0x5c09187a30e8e 0x7c42f7808d00a6 0x293408f8021140e 0x22d453988b714d2) (w 0x1bcc31786070df6 0x662af84f71432 0x233a1fec6f31499 0xce41c6442585d6)) (q (w 0x9cc01843398436 0x244401189da884f 0xcd4157443d9af2 0x1206304871e88bb) (w 0x197c5cd839910f9 0xe6c2d884808733 0xba44e483ab14be 0x1ebc1cc825b14a6)))) (q (q (q (w 0x295c07b839d074e 0x323424044898216 0x42449c88270a0e 0x27241d58a5f0736) (w 0xe6412d8a5305d2 0x3dc1ce83a70f5e 0x210a240c10b14ae 0x322c41e887f0d2e)) (q (w 0x197c22284890902 0x137444983a70756 0x12f429980c68903 0x11146ab88150902) (w 0xe6412d88190cbe 0x3dc1ce83a70f5e 0xe643b8810b14ae 0x197c2228a57073a))) (q (q (w 0x20643d7810b01ee 0x16c292829484b7 0xd7a02dc8190f5e 0xd341e989670a42) (w 0x127c45c85330a12 0x8c422287890946 0x42c3a28d570cbe 0x12f434b439d81ee)) (q (w 0x21fc203884308f6 0xd341af87db09ae 0x197c11884450566 0x192c35983ee8567) (w 0x297c4218c8d0d1e 0x11143ed84d710fe 0x11f21a6c65f0462 0x9ac0a682ff03a2)))))) (q (q (q (q (q (w 0xd3436b89c90272 0x67c28a818514a6 0xcc28384c708d2 0x20643c781091272) (w 0x1cec3d287730f0e 0xacc1cc825708ca 0x13744498d57102a 0x1114118865f00b6)) (q (w 0x3dc08587af04b6 0x4e60ad822314ae 0x20f43ed86b116c1 0x259c063832710fe) (w 0x355c40a84990272 0x8c432f805b073a 0x1ebc40c825b088a 0x31e0ad822314ae))) (q (q (w 0x1d3c43f8de906bd 0x259c2ad8841107a 0x126c2cd852f07a6 0x96c02d8d57018e) (w 0x295c0ad82231032 0x42c32f8231088a 0x285c5068348818f 0x4e626d84d10abe)) (q (w 0x6160038589056d 0x285c51a846b086d 0x74613a8bf4833f 0x50a12dc21919d5) (w 0x9cc0ae426b80e6 0x203c4fe870a82bb 0x1441ba42b38cba 0x34ea15bc72f13ae)))) (q (q (q (w 0x175c0ea43498ff6 0x756163834919ca 0xd360ea82c71a5d 0xe66397807913ad) (w 0x275c5878d9302f5 0x34020bdc1910e5e 0x5ec454872f161e 0x161c5218d2f0bae)) (q (w 0x5ee1a48ad5069a 0x21c3978b0f02e9 0x2e5a0c8c5871486 0x97c09887170fbe) (w 0x253c26689bf07ee 0x2c3c1cc8a3b0ed6 0x28e40c8872f13ae 0x161c5218a2b0de6))) (q (q (w 0x5ee0bd8ad5069a 0x4641bc840b0505 0x21c03a80311046 0x4660a6817100fa) (w 0x3aa0c8c09b0335 0x2f04247418f831e 0xd366bc814d0aea 0x29a43d88889003d)) (q (w 0xd321bcc7e30fca 0x1b9c520434d9ace 0xe9e543894e873b 0x26fc1f281930109) (w 0x194c01189d7029a 0x28740b88d791476 0xd26622807d0692 0x26fa1e9c8011705))))) (q (q (q (q (w 0x23ac19583d30232 0x1d5c2ba84650106 0x28ec1ce8a390692 0x290401189d71af2) (w 0x18042bb4083874e 0x46610082bb1a5e 0x1c7a15dc6e91481 0x21c157432b89f2)) (q (w 0x121413b86488693 0xc5c0a58118873b 0xfec17d83ff050e 0x120c143411980f2) (w 0x17ec69782ab15fa 0xb9c10e83db0832 0x464214842f0e0a 0x7746be82ad055e))) (q (q (w 0x2bd403c8013010e 0x3864143411980a2 0xe9e09280a08557 0x1f820a1c9e50285) (w 0xc2c12a43d38842 0x4c0c282ad0406 0x221450e430b8de6 0x4fc1bd86e904ae)) (q (w 0x14c039807b1152 0x35e451d865108d6 0xabc186820287df 0xc360e580c48407) (w 0x283c6bc8a3b0226 0x102e1de858b143a 0x28ec50781310619 0xef42c58a1d1af2)))) (q (q (q (w 0x4f63d2813c861b 0x21ec0858b150f39 0x185c114823f1b4e 0x92c22e44218ca2) (w 0x4bc0948421086f 0x1b9c51c83ef0396 0x253c18689bf07f2 0x28ec507846b13e2)) (q (w 0xef42c58a1d1af2 0x1cc21b41298816 0x4be1608d79050e 0x4bc1258335054d) (w 0x4be094840b157e 0x1ce41d5801d1119 0x28f43738a39010a 0x3844df8d791476))) (q (q (w 0x283c01189d704ae 0xef42c58a1d0042 0x59a00ec12f0252 0x92c153833306aa) (w 0x1cc04088a90312 0x2874084892f059e 0x6e420583bd0b16 0x21400e812f0252)) (q (w 0x185c32882d0803b 0xeac1a58a3906be 0x4be114823f0486 0x6240c580b90511) (w 0x179c1aa81df03c2 0xf9c3eb8a731696 0xd2c084835f125e 0x8c4eb86f90756))))))) (q (q (q (q (q (q (w 0x846bc8a3b08d6 0x13a461940b98372 0x1c0424d843516c2 0x22ac5ad883f1696) (w 0x22041b48a73162a 0x11146d3836510f6 0x28e430b86510396 0x27c409780b90392)) (q (w 0x11ac01189d7147a 0x15246bc8a3b141e 0xef42c58a1d0042 0x8a409481b90816) (w 0xb3c11f40b9803a 0x26fc729829b01c2 0x4a40dc801d0172 0x102c1de858b143a))) (q (q (w 0xc3458a813c803b 0xb3c43d80370e76 0x72c6d3836501ee 0x92451c86170ca2) (w 0x11ac4f88229048a 0x28746bc8a3b141e 0x5420583bd0b16 0xfe201bc01d00f6)) (q (w 0x7403d840b086e 0x92c10140b9806e 0x1c03d80370172 0x761f18d79003a) (w 0x2c545ad843508c5 0x21ec4408a6900b6 0x111408580f70b96 0x2874010847f080e)))) (q (q (q (w 0x56c51e82310dd2 0x741f18a0f0cb2 0x2146bc8a3b0c2e 0x1bcc51c401d818a) (w 0x450e88f9006f 0x22ca05cc01d1482 0x16240b881dd030a 0x14442b24129810e)) (q (w 0x7c01b412f8ace 0x28740898c15137e 0x23043da86570002 0x22d458a88b714d2) (w 0x1e451d80130ea6 0x2e200fc01d1482 0x22d458a8657180a 0x7c3f789bf07f6))) (q (q (w 0x28ec3a988c10fd2 0x74520801300f2 0x2e412b83768173 0x7c3f789bf07f6) (w 0x29043a988c10fd2 0x1e451d8013003a 0x21c0ee830a803f 0xdac5c685688173)) (q (w 0x1fa41a5836f07ba 0x1bec45a8a731182 0x11ac009801d1482 0x2bd209ec0791476) (w 0x4c44a7816780a2 0x26fc05c8a0f027a 0x157c0008a1d17ea 0x7c03c801d1482))))) (q (q (q (q (w 0x21c15440b984ae 0x2e43268655141e 0x28ec00e8a4104ae 0x287205cc01f00f2) (w 0x30c37980510292 0x1e4009801d1482 0x8a45a34149803e 0xabc1a586fb0766)) (q (w 0x1440ee89bf125e 0x2874552812902f6 0x283c04381490002 0x29042af85871486) (w 0x7c03c8013003a 0x2c5464a835e8253 0x1bec46088b50e9e 0x11ac05c82af0452))) (q (q (w 0x1e451d81290caa 0x7c0dd892f0766 0x29042c38a430026 0x1ce20a4c55f003a) (w 0x2e419d8a3910ba 0x1e451d81290caa 0x2e600e8a41003e 0x4f209fc13f1829)) (q (w 0xc409f89bf0262 0x2e40a4807300f6 0x195400f8167129e 0x290403c8a3b0252) (w 0xa3400f8051003a 0x7452085871486 0x8d4312401d8abe 0xd7438d401f8d26)))) (q (q (q (w 0x1b6453488cb0c4a 0x9451d40b98dba 0x1bcc061402593ae 0x1b34378832a8253) (w 0x1abc2fd8d2f0d3e 0x161c09ec35b17fa 0x52632683991486 0x5ee25284ad0ae1)) (q (w 0x62625d856b0969 0x1a74316817b0da9 0x5ee2fd84190486 0x275c02880dd1a5e) (w 0x1bb4521872f0a32 0x283c32b80c30c9a 0x62e0a48a3b0caa 0x7448681030c79))) (q (q (w 0x30c0948a2b143a 0xfc2061c1490316 0x2caa094c4b30dde 0x15463d414980a2) (w 0x3cc174887d052a 0x9641d783a10356 0x4143da86d70462 0x24ba02ac34b0e9e)) (q (w 0x115c39d814901e6 0x1fa43da8b15056a 0x1bec08588c1116a 0x185c1be89bf0696) (w 0x1bbc4688a39143a 0x9439a80790dda 0x1c2420980c313e2 0x4a448680130b0e)))))) (q (q (q (q (q (w 0x95c09540258e0a 0x1d5c1b887ef00f6 0x3ce009834b0226 0x46608c826b19f5) (w 0x364c51c83870dae 0xe6c03c857f0de6 0xcdc4db41298026 0x424090892f070e)) (q (w 0x8a40798129143a 0x23043f4874f06be 0x1e451d834b0df6 0x26fa079c0130736) (w 0xe1a079c0f301ce 0x3ec49781219b26 0x3ce079890d06b2 0x7741d886190115))) (q (q (w 0x283c077805319be 0x28940f6808d07d2 0xc6c21688eb03c6 0xf74028825705fe) (w 0x2a0c3838b9701fe 0x24bc3f48a3d13e2 0x1bec460874f01f6 0x112c4a741298696)) (q (w 0x3ec4978129023a 0x12095c0791476 0x97c3f081ad109e 0x1d3c3da87e90696) (w 0x49c09686fb1182 0x112c4a783830293 0x157c03c8a3b147a 0x52408c418b921a)))) (q (q (q (w 0x28742bf8d41129e 0x44c0c5892f0212 0x157c03c8a3b147a 0xf7418c4119921a) (w 0x4ac08c8a830fde 0x28ec37d88c10fd2 0x8fc1b0411980f2 0x4ae028842905f6)) (q (w 0x78c32188050e75 0x1014356842d113a 0x144c183835307ba 0x12dc1b883730d52) (w 0x23043c187e90fd6 0x253a0a4c25f0df6 0x4ac0a4811d155a 0x27c408c8013121a))) (q (q (w 0x26fa08cc0791476 0x290c079811906fa 0x1e41be40f380f2 0x1fa40df89768233) (w 0x230445a825f096e 0x49409486fb0256 0x1e451d8119137e 0xe1208cc01d121a)) (q (w 0x24bc07d83c70bee 0x60c02881dd09ce 0x11ac50786f31472 0x22d41ea87e9162a) (w 0x1e451d86fb1182 0x744868001143a 0x1a32094ca430232 0x4ae1e3838504da))))) (q (q (q (q (w 0x11ac11483ed141d 0x2a042b4805306be 0xfe42f38113011a 0x23043a780510832) (w 0x28ec37d88b514e6 0x62e00e890d00f2 0x6fe1e680fb125d 0xadc0f1812b0316)) (q (w 0x4641cd801d121a 0x3cc5158129137e 0x62e01280c31486 0x7448681bf0231) (w 0x2a045588036837f 0x6fc20c85e717ce 0x4641cd8001143a 0x22d453988c10e9e))) (q (q (w 0x28ac03c8a3b0ea6 0x4a44df818b089e 0x9452180f31456 0x11dc47c40018186) (w 0x27c451c86831562 0x29a4460874f147a 0x1d4c45a8b15116e 0xb2c37683a91476)) (q (w 0x1f844df8531082e 0x28ec3a988c10fd2 0x1c9c5fe86a907ba 0x962c385fb0dc2) (w 0xde37781091439 0x26fc51c85050df5 0x2c0c32086ed0736 0x946978037125e)))) (q (q (q (w 0x161c63489d704f2 0xd0409e40259486 0x1b8420b8726806f 0x31a43208d2f0bf6) (w 0x6344824079925e 0x3ce2fd85d90bfa 0x150434b82f7141d 0xcbc11684dd1126)) (q (w 0x1bbc34f8b03143a 0x8140798d2f09ca 0x1e44df834b056a 0x1fa463489f1125e) (w 0x22dc53488c10e9e 0x275c37d88b5162a 0x9401b8a3b0c2e 0x28e40848a430b0e))) (q (q (w 0x1bb452186ef143a 0x1cbc52184b31486 0x6061800113ae 0x123c2cb81410149) (w 0x5042b9402581be 0x9407e89010b06 0x1be42fd85d513a6 0xde317839f124a)) (q (w 0x12cc03cc10913a5 0xe7c061c9250dde 0x1bc438f411998d2 0xd043708c470d3e) (w 0x2492094cc690d5e 0x1adc197813d8212 0x12cc34f86f10317 0x274a0c6c6ef13a6))))))))) (q (q (q (q (q (q (q (q (w 0x133a0c5c6ef0316 0x4b45f08d57086a 0x1e445608b1516b6 0x5dc45b88b5117e) (w 0x390407586fb0696 0x7d408489250602 0xb8c368854311c2 0x179c0c5872507ba)) (q (w 0xae40a089450af2 0x123c5a481031202 0x1c7c0c681dd13a2 0x1bbc34f84b313a6) (w 0x27340188c6909ca 0x276c30b864f13ba 0x2402096c9d90252 0x65407e841103ca))) (q (q (w 0x24944e980251a5a 0x1c9c37785af0d6e 0x311c2fd86e11636 0x1be408c8129025a) (w 0x466376803118d2 0x30a03cc0791249 0x2ff44ed80371636 0x360a01bcc690bf6)) (q (w 0xe6c72086d715ee 0x4244928b030c82 0x311c37784b313a6 0x31a44ec8119006e) (w 0x1b5a01bc0310dda 0xb7428240c38e9e 0xdfc49e87531246 0xe0407482831266)))) (q (q (q (w 0xbec16482bf1566 0xc41298231049e 0x10d463641199262 0x2c545ad8be1046a) (w 0x22fc560841f0e92 0x111430b88b7116a 0x24cc49486fb025b 0x1b54357864d03ba)) (q (w 0x249c08c80510da2 0x8942728d931262 0x140c27c85b10966 0x165a08cc69f0e3e) (w 0x10c43908645088e 0x77431d81778852 0x14436886d50d5e 0x12cc08481188317))) (q (q (w 0x46417c89ba8233 0x2acc074828306fe 0x94c12782fb057e 0x1c7c27c85030316) (w 0x1be4377869f0966 0x364c38280310dda 0x12dc4dd40e9806e 0x40c48841199442)) (q (w 0x4642b184b7031b 0x151438e80eb0226 0x94c4b1824f013e 0x12a40524119867e) (w 0x87c3e741958402 0x27c12781950282 0x4640ee86d50a8a 0x17642ea85ab004a))))) (q (q (q (q (w 0xfd41e7833f0d42 0x106464986a90966 0x17ec370872717fa 0x1c1406080e90022) (w 0xc401b8aad1b26 0x963768c690df2 0x10640288241055d 0x258c03f8797006f)) (q (w 0x29e445a86fb0c9a 0x44c39383dd1506 0x116403e82e0813f 0x15bc2b6800b02ae) (w 0x31a404f85fb0c06 0xc44342409f8012 0x3063938705044a 0x99409684350479))) (q (q (w 0x274c4e88b490c2e 0x3044ee89d913b6 0x17ec00584e50dde 0xdbc5cb83dd0e4e) (w 0x22fc3f48b1516b6 0x56437d88c1116a 0x2bc0048c69013e 0x1cb439981130696)) (q (w 0x62204fc0bb08be 0x3752060c1dd00fe 0x3a64ed8911044a 0x1c1438f84f90315) (w 0x243a08cc69f0dde 0x115c12f89511726 0x2c5407481af0232 0x230445a87e90f6a)))) (q (q (q (w 0xd2c37686f90df6 0x116406040e98dde 0x3a44b181590f3e 0x31a42fd86030016) (w 0x22a074c0150dda 0x1fc20c812d8482 0x258c0ac879700a2 0x14409641578c9a)) (q (w 0x4b603f81dd0832 0x240421582290405 0x188409689d913b6 0x230445b87e914d2) (w 0x124c0ee807f0df6 0x123c2bc407f82ae 0x97c0c68a20825b 0x4b4643807f0ebe))) (q (q (w 0x1c9c1ee84b102ae 0x1fe3768c6901d2 0x31a42b985830259 0x276c0c989d281d3) (w 0x1c84368856113b2 0x894355412d87ba 0x81c0abc9db1442 0x4b439286a910ba)) (q (w 0xb8425d896308ca 0x160c3cf84590182 0x2c34f86ef00fa 0x12060cc690bf6) (w 0xa4c01c822b024e 0x1aa41908207096e 0x2c543da86cd0daa 0x1fa43f0825f116a)))))) (q (q (q (q (q (w 0xcaa01cc6fb1182 0x25444ec80390e0a 0x36440ab8457148e 0x1ed434f86ef0df2) (w 0x1bec45a8b151182 0x10d4689412d82b2 0x55e30b82f7075a 0x27445a48be113b6)) (q (w 0x4b408c89d913a6 0x2b045348b1516b6 0x1bec45b88b5117e 0x139437780c102b2) (w 0x3a42fd86030016 0x1be404f807f02b6 0x9400a86ed18d2 0x1ccc39680bb08be))) (q (q (w 0x26ea00ac0af0002 0x1bbc112807f8ac6 0x30608489ba813f 0xf3c2ec85d500fd) (w 0x27c00585fb0832 0x9463480151366 0x1ccc39680bb08be 0x123c05240158002)) (q (w 0x1fe2fd81e5029a 0x240408186ef13a5 0x31a42fd8c9300fe 0x1904377807880ff) (w 0x844634807f0016 0x2ec22f8025002a 0x12cc00087330e5a 0x12cc320813c802b)))) (q (q (q (w 0x360a03cc6ef13a6 0x2c0c094839b019a 0x26cc1a5813d0bc2 0x1bbc4ec89d300f2) (w 0x94438f40798966 0x1a7c03c8705092a 0x1abc370800b00f3 0x1bb46348025002a)) (q (w 0x1ccc39680bb08be 0x1e400740158002 0x9663486af0dc2 0x1bec45b841f0c09) (w 0x67450f40798c3e 0x5dc23280791442 0x1b54354864d03ba 0xcfc11482530da2))) (q (q (w 0x13e428182bf049e 0x89438f81970b62 0x1354377869f0966 0x364c55686ed0df2) (w 0x8a415240798e0a 0x24243a780730356 0x304c460825704c6 0xd2c32786fb0ebe)) (q (w 0x288c50f894b1256 0x1fe01789bb1442 0x2942328a930d55 0x1fa458a836f0226) (w 0xd2c37d88c1116a 0x27c32786aa813f 0x324c012809f8ac6 0x12cc1ee86e10d52))))) (q (q (q (q (w 0x10641e785d90e4e 0x9403f861f0bf6 0xcfc1ee8c93155a 0x17542ec87270966) (w 0x1fe2fd8419079e 0x258c52282c502f9 0x28841a58136819b 0x1fc066809f1376)) (q (w 0x12cc1e785d90baa 0x106435483dd0d96 0x17ec37087271926 0x346348079001e) (w 0x1bb400a8025000e 0x439980bb08be 0x23040b588b480f3 0x27e4ee86fb00ff))) (q (q (w 0x424492839f0601 0x24f434786ef13a6 0x8c404f89b302aa 0xf5c6fc83b6813f) (w 0x1c00689b30686 0x1a5c5a4884c819b 0x3c11684e50a82 0x249444980f3065e)) (q (w 0x2cd4084823509ba 0x230445b874f14d2 0xe6c06683630df6 0x27c4e6802f0e3e) (w 0x276401289db0f2e 0xe5c2d7402598d2 0x17ec3938531120a 0x1a8434f806b001e)))) (q (q (q (w 0x4f2012cc69004a 0x31a43768025073e 0x1e437789d30966 0x1ccc05d845f002a) (w 0x52200ac0010e5a 0x2aa2012ca550cae 0xa3a035c28100ea 0xdf44e540758376)) (q (w 0x1cb403a8c5a80f3 0x293461380e280eb 0xcec0ee82630fd2 0x12dc3a188c1116e) (w 0xd144e5811d0df6 0x1abc52a807506ae 0x1b54368864d0d52 0x256c0178a5b140e))) (q (q (w 0x316c2aa84f70896 0x18744e5409f8e5a 0x17cc03a8357068a 0x155427b844b12b6) (w 0x3363968a1918b6 0x14f45ad88bf1b05 0x29344ce8c270682 0x33435785290d9e)) (q (w 0x15042a18a1911e6 0x165a071c72d013e 0xa4429f85790296 0x1b44007851b0c02) (w 0x1d400940e98dc2 0x17ec0268c5b0b2e 0x1be407486b5001e 0x542aa84f701c6))))))) (q (q (q (q (q (q (w 0xab203ac0010e5a 0x40c2c68a4d022e 0x12bc25689190096 0x1d42498583032a) (w 0x10640268c931396 0x27c00786c50bf6 0x3a435786b514aa 0x8462d86f901c6)) (q (w 0x1cb400a855509ee 0x1a742d1404d8002 0x17ec05284190082 0x340038aef001e) (w 0x1da03ac6c10d7e 0x1a6c25a8a4d022e 0x1afc360807509fe 0x1c57784930042))) (q (q (w 0x1d6006855509ee 0x2ecc526811703b9 0x1d4370800f0d36 0x124c2aa84f70042) (w 0x1cb462d8a5500f2 0x169c370800e80eb 0x6ec48c40798d5e 0x13dc62d807900ea)) (q (w 0x23ca03ac72d0aaa 0x1cb462d80cd105a 0x3c351852a813f 0x1d404f86af0dc2) (w 0x1cb42aa84f718b6 0x155427b804d18d2 0x136000872d002a 0xdf4262825f1395)))) (q (q (q (w 0x1d652a865700ce 0x1ae1be814b00d5 0x6c26282bd1395 0x24641478063068a) (w 0x195c03a8a1900d6 0x295435a88f3017e 0xcdc24a8405068e 0x84026832100a2)) (q (w 0x316c2aa84f70896 0x13600a80010e5a 0x2954526813b0da1 0x1e406e854103ba) (w 0x1ae370800f1766 0x5462d81210099 0xfec0ae404d8002 0x24ec07e835680eb))) (q (q (w 0x1cb4026893b0212 0x227a026c001002a 0x1ac35680b10f0a 0x218435482970a26) (w 0xab412b8309172e 0x22d43f48b15020a 0x1dc50386fb1182 0x193c02881dd1afa)) (q (w 0x9cc154406b949a 0x2e4a03cc07703ba 0x319c156895b04ae 0x6ec27387e91232) (w 0x1ac37d893b1182 0x1dc0ee80510c9e 0x1e44e5834b149a 0x774357839c80d7))))) (q (q (q (q (w 0x2bbc2bd8d7680f3 0x295403581a1055a 0x1bcc0ee807700f2 0x1ae0288007001a) (w 0x15fc27a811d1231 0x13c1558b970af2 0x272c12b804b04de 0x15e430e84f4809f)) (q (w 0x1bc020891911e6 0x13c1568073008a 0x272c37d88c10fd2 0x10632a862f00ea) (w 0x95c027c5ef021d 0x1cc57a82ad12b6 0x1bec45a83d5039e 0x9cc02182ac80df))) (q (q (w 0x11ac03789cb07f6 0x195451480410162 0x23cc1ee831a8083 0x319c4ad861d18a2) (w 0x2cd407d839b1276 0x1bec460874f0fd2 0x10435c406f8caa 0x28a40358a1900a2)) (q (w 0x106396873318b6 0x3bc1f4823503d1 0x296c5038c5100de 0x1fa435c8077823a) (w 0x1bec04680171182 0x195402881f1023a 0x24642bf826a802f 0x28a403a89cb002e)))) (q (q (q (w 0xa941738254802f 0xfec1be82730086 0x11ac2f787131396 0x1c00b80b10342) (w 0x286432a862f00a2 0x5e5268a2900d6 0x2464021c0fb1275 0x319457a81c70342)) (q (w 0x10419d801712b6 0x1cb43998c5b00a2 0xbac022808a802f 0x9dc2e686cf1852) (w 0x295435785290682 0x316c3968051002e 0x10635787fc802f 0xfec4e58c210e7d))) (q (q (w 0x17bc392804587ba 0x14a452686af0162 0x4742a5406b8372 0x15fc48c801b03e2) (w 0x95c13e8e191396 0x122c325855f149a 0x286429486af00d6 0x1b5a020c0410cd2)) (q (w 0x73c05686750736 0x104072895a80d7 0xd5a020ca290d5e 0x1fc3f48b150306) (w 0x296c6c188c1116a 0x272c0a88c1480eb 0x319405883fd00ea 0x28a462d873312b6)))))) (q (q (q (q (q (w 0x17e203cc0170e5a 0x272c0d288b50a2e 0x195c0e7871315ba 0x2c46cf846b0bde) (w 0x2fe1fe8a28813f 0x50c4e5807f0ea5 0x296c05689190afe 0xacc44c8c82819b)) (q (w 0x13bc07f80ef0e8e 0x8c4460893d0f6a 0x33400d896b0ea6 0x28a40178a070abe) (w 0x69460a402f8c36 0x6403a81cf1396 0x2fc01780b1013e 0x5c0208a5500f2))) (q (q (w 0x1ccc0068007009a 0x400a8c5b0e5a 0x30541e18ab0801b 0x22d453988c10e9e) (w 0xdf41cd83fd0ea6 0x18bc2f786db1396 0x17e200bc753116a 0xbe0a283230506)) (q (w 0xbc4e5807507f9 0x5e317801712b6 0x2ff433a85e70089 0x173436782ef0e4a) (w 0x1abc3798669149a 0x114216402f892a 0x256c1cd82190bde 0x4cc0358ab11276)))) (q (q (q (w 0x2b40e78a5b0696 0x2ad44e540418e9e 0x2b7452688c10082 0xbc50c81f30cc2) (w 0x2b400b8a55092a 0x16e200bca29039e 0x2acc1fd84011842 0x198437d88c10f06)) (q (w 0xdb40f3402f8926 0x22fc5348b5b0c4e 0x1bec30b88b7116a 0x1a43308a07149a) (w 0xb6c00184e50de6 0x367c4ad8c370ed6 0x28a40178a550992 0x3439980b1002e))) (q (q (w 0x4396801518b6 0x1060778c84805f 0x113c001896b09ca 0x256c4e5876b0222) (w 0x2c5400c80751bea 0x293432e86fb116a 0x272a00cca290de6 0xe2455a85450352)) (q (w 0x295435785a70cd2 0x1bec46087830032 0x28643798a4d0cba 0x1ccc0588017005e) (w 0x54514800d18b6 0xa00bc0010e5a 0x6635785a70dc2 0x13bc3da88070081))))) (q (q (q (q (w 0x1d4c4b5893d1182 0x19742af801b0462 0x39c4e5402f949a 0x2b448c875300fe) (w 0x293400c8a55005e 0x296c50c86f3058e 0x44c3f740199452 0x23044e58cfb0fd2)) (q (w 0x246456e82690afe 0xbe52a8493015a 0x3194020c1b90c6d 0xbc24988c10f06) (w 0x2e4c53d8040808b 0x1143a9404192b6 0x2f9c2dc404594aa 0x1340dc8c64809b))) (q (q (w 0x272c3a988c10f06 0x124c52a802f008a 0x11612b854a805f 0x19ba026c1f10119) (w 0x132035c95b09ea 0x2932026c66100d2 0xe2c379893b00aa 0x15fc0f788c11ad6)) (q (w 0x13405689190df6 0x198452d8a070226 0xe6c287407580d6 0x293402a86d71276) (w 0x359c3a780030de6 0x246437d857f1182 0x15652d8a07015a 0x154026c11d0099)))) (q (q (q (w 0x2ad44e5806b00ea 0x198401786af0dc2 0x5c51480190926 0x5462d872d0e66) (w 0x390a00bc00d0002 0x9c3a3862b09e6 0x42c07b825d14d2 0x8c46c1875f116e)) (q (w 0x2934613899d1432 0xb2c13f80cb0cca 0x2acc1ee82fb07fe 0x272c0568a070d5e) (w 0x155427b891901ce 0x1b2408580388033 0x1a6c4ad842d0ac2 0xc2258219070e))) (q (q (w 0x119408480a51276 0x1aa435b86b50c72 0xf743f781130e4a 0x1d7c3f48b15149a) (w 0x97c46088b500fe 0x6452a86570ea6 0x2b448c80e71396 0x155427b802114b6)) (q (w 0x1d0c08e8c648033 0x1abc52a865704be 0xa3c00d40278d52 0x1345d98a190ce2) (w 0x1ca430084f50006 0x8401384050dc2 0x9e0ad855509ee 0x40c1c280f90049)))))))) (q (q (q (q (q (w 0x256c026811d1432 0x281c013840107fe 0x1b0a012c55509ee 0x272c081858101fa) (w 0x1cb400b8019004a 0x34000801518b6 0x35f42cb8290802f 0x20343708bb30006)) (q (w 0x13dc02886af0682 0x1ad414886d28033 0xbec11f82a6804b 0xe141be8429050e) (w 0x1adc081802780a2 0x37c01280031766 0x6427b80510b2e 0x9637c815b0aaa))) (q (q (w 0x1adc3708bb30005 0x946be8103004e 0x155400c84f700a2 0x314a001c6f902b6) (w 0x2dac3fc88f30436 0x309c0818a1908a6 0xc326833b03ba 0x23043f480768007)) (q (w 0x319403782370df6 0x1bec62d879508be 0xdda00cc72d1432 0xe1c021402584da) (w 0xfec013c02506fa 0x293452a80191396 0x193419d834103ba 0x6662d80510e5a)))) (q (q (q (w 0x9a017c6f30c0d 0x117a013c3fb156a 0x1cb4092811d18ca 0x1bcc273403998b6) (w 0x10e21480fb1276 0xab415784250961 0x7c43c0816100a6 0x1004541895b0fce)) (q (w 0x14402183dd05f6 0x272c01c80271396 0xc5148019004e 0x5462d800d002e) (w 0xc35c80010e5a 0x316c00b800d0e5a 0x852001c001002a 0xf040bc401987b6))) (q (q (w 0x1c8436781dd0542 0x10c410e842915ea 0x7bc2b9402780a2 0x2c040d540398afe) (w 0x8243f180a9014e 0x9c01c80b1150a 0x8a417582410062 0x256c0f58a5b140e)) (q (w 0xf740dd893b15ea 0x10c410e88f305f6 0x14421483fb1396 0x37c45fe802e804f) (w 0x12c2021c9cb12b6 0x1ec01b82a50682 0x2bd4021845f0072 0xfec1ee872d00a2))))) (q (q (q (w 0x13f4368403998b6 0x41a021c6a305e6 0x13636786d103ba 0x15632683491339) (w 0xabc3698087020d 0x37c467d845e80d7 0x12c4152816902c6 0x154035834103ba)) (q (w 0x1c84021804d0d3a 0xbec4e580270072 0x10a410e83dd07f6 0x2b400687330862) (w 0xc48c8af512b6 0x1cb462d801700a2 0x33ea013c0150002 0x11ac22f857f03de))) (q (q (w 0x1bec45f8b5b0942 0x14c03d80811b7e 0xe63968a1914aa 0x11ac21f8bcd1759) (w 0x36fc058802d0bde 0x4fc38682690062 0xa9412b828707f6 0x77452a8a190072)) (q (w 0x256c399864d0682 0x1440dd801915ea 0xe2016cc5b0e5a 0x1b3c04386af005e) (w 0xbbc176802d055e 0x10e62d80510e5a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991328),(1,991257),(2,17614015387373118663031096323856187396),(5,119860593524869),(6,1106041),(7,119860593524871),(8,119860593524883),(9,12953264180),(10,2072697),(11,991273),(12,1135013220714774581),(13,8412152194057900466201),(14,10268442711),(15,107599010100150317097590829),(16,8322211925),(17,16711688345),(18,104465886994472),(19,14295728249),(20,108313439338637),(21,1117023563901665400),(22,343043343942242543003149624851866096934952),(23,9298194958170220077161),(24,9798992004),(25,117658012811350),(26,1012734087889932559898324254738),(27,8560289155430508175400),(28,343042845481833255342415152839569441562664),(30,1135023660840157249),(32,41874738740372113024059007991328063513),(33,343040020385497536471560031290576228229160),(34,413502501191725629286950051862),(35,113262516691087),(36,905311496703254663),(39,15237447501880391680031),(40,12953460776),(44,31132533327436932286980103),(45,125732122491488924701327367),(46,16711688264),(47,15201058422391413899296),(48,4624840030940262693820149789007913),(54,178283314408939000453610389508),(56,905329638645047431),(57,84121834545192),(61,84121834528808),(64,84122371432488),(65,534855084150386831967992414249),(66,2039860),(67,110511187370024),(68,7379382251952721133609),(69,8560081975006121230376),(71,15237573608719084118071),(72,106115691372716),(78,1035927981531652233),(80,31133566345106709893292054),(82,120410953269398),(86,106111194005528),(87,1491011),(88,14362001472),(89,767611684168060962188527058950),(90,14429905055),(91,7010555477762455625873),(92,1032479775680835256241600749621),(93,2072663),(96,954863180184985629),(97,15975335264383876374569),(98,16710926432),(99,4638892586826274743027346898052912275341615145),(100,8191196629828961018006),(101,15504023718),(103,83569326858293),(105,569512871704852527901645709457),(110,125907840344240),(111,1035948325315731656),(112,100616857968793),(115,118210453495961),(118,53332153114689),(120,1824004582758621190),(121,9335038907825813635229),(122,990910679573209293),(124,15503909065),(134,138554371768461),(135,15237433991081509568543),(136,14698340511),(138,14647012049144898576388),(144,12953559197),(145,12618036868861837647879),(149,869298644212678696),(151,1540278906820091926),(154,1139523418150256797),(156,614085362801569509209841533000),(159,106115154256019),(167,7674714813513627435144),(169,7181353014),(171,32705069114395361789558216706421112410616195743810),(175,10330613570575056158737),(179,106113543643176),(185,136352193511526),(189,574473397312231673791985877032),(191,12282331302),(192,963870386418819095),(194,574473699359210129510244614277),(195,1004420926617862174),(199,102814874517651),(200,58337054090518173519593605),(204,136353737015396),(205,58337054090518173519593612),(207,6937198167393267421107041014636569),(209,75263565325831590744875039),(211,1116978479696379989),(214,11363757328498919055401),(215,954868684319883317),(217,923344037020311688),(219,11437229051169969790983),(221,106114684526745),(222,1004404982089474194),(227,12953313437),(232,127006546518056),(233,31435871780660140451487751),(234,8080646800016091455645),(235,972895730300870809),(236,122607224676495),(237,9150454355903602786424),(238,15638011944),(249,1040457422366900417),(252,7933054820929518600222),(253,906280311418238056168472035369),(254,128108607766600),(256,120411020517526),(262,1121512867729973332),(263,990898032773161117),(266,12953551023),(272,13134568225872583925796),(273,548888),(274,139101979811997),(275,250093207781356225953725227025),(278,15839396015),(281,8781623073717005713581),(284,33249260523575288963399721),(285,1004424227301474462),(287,95118829191208),(288,95118829854760),(291,106115624075304),(293,16712015912),(294,16711123028),(298,1026915284114505781),(301,7969961819877565243545),(307,89464237222577361268318233),(308,69521167687169556727668870),(309,972895727280775208),(312,127005338427432),(314,127005875298344),(317,80273342496821),(322,1035927981061619753),(325,20771337619650504671431755893536186393),(327,1134990677303271477),(332,106115154288785),(334,128104313167912),(335,10330361345906179227665),(337,93695551328666361425813529),(338,792724804889280552),(339,1044931881714614312),(341,8486475169635620995239),(342,1044931881714384936),(343,1044931881580167208),(344,8449590689238487203973),(349,14295171168),(356,12483674284),(361,99135754595081671299113028),(362,807160482324201356930176049158),(363,257522661221262924919569956886),(364,124825391327875845084078121),(367,1135043453593067585),(369,12819341489),(381,12953575596),(382,1387177408666705956),(385,1035934029919518903),(386,15975065032461302022161),(391,8597218685024631701641),(393,860287595594170409),(394,28409332016491339223692379561339399893000701337625),(395,1044947826982265005),(397,869299194304897169),(399,1116958684795822145),(402,14610298719827592028177),(403,13134545706772720951337),(404,9298230997419579277477),(407,139100905914525),(408,8117414157133615865989),(412,869295343933726760),(413,15638241320),(414,136903425556564),(416,15638257704),(422,75263602232834391981367446),(423,69288118900976797830923147639467089926),(424,13134536689678197006341),(427,138546787024920),(432,12617809972),(435,136902083379264),(438,99135754568063921825587208),(442,106115154444448),(444,11474338740137988890665),(446,126456790745271),(449,106113409425448),(450,106115557081140),(451,106115557081245),(454,869295345208918173),(456,99135754491495030974652441),(457,1744948),(466,106115489857695),(467,31133566489222998286213145),(474,9150454358652784410640),(475,85772108210229),(476,32704756599066092315322349122932154342444039192642),(477,5030515478852723785504544193970192),(478,16711876648),(484,106115556941876),(485,139101174472756),(487,139102986444973),(489,257522661627091298389806456873),(491,139100905988253),(492,4706083593995028985776417889378436),(495,4575283464424686755886),(496,1540281106178498585),(497,16711753881),(504,116554675429401),(505,1769950940997296134),(507,3984960646211910934569),(508,12282331286),(513,99135754568056224639950865),(515,107598198429891477224464425),(516,16710983780),(519,6937277362911205783907758458003481),(522,66498890031621131545608349),(524,14899749036),(525,31133566520768538924982345),(527,126034354072506568654004260),(529,9150553418602596302968),(531,824250550828695592),(540,12953534641),(541,108312969494662),(542,136896043286552),(548,255046176163273525740431646761),(549,118210453299357),(550,106115490046128),(552,117656133484609),(553,12953321524),(554,9150553451591300604024),(557,869298094659068061),(560,127558852403366),(566,12617996332615961337863),(569,1135032457134612545),(570,136903559970902),(572,13208364209366677250121),(579,127558852731087),(583,1035941177416278150),(586,15503728817),(597,1139547059529613432),(601,2072628),(604,7859236316688711655569),(608,12618009843415648755743),(609,3948067158065498464297),(612,3800421132487614603289),(613,1117015316825890936),(614,106115154313373),(615,15053020595190753755202),(622,1787975785739886598),(624,1135023664799686749),(625,93997782959226897801060393),(627,8560316177031829520541),(629,1117015317564457080),(635,138552828133500),(640,1135029716476592284),(645,20771276772418671401920975528800731144),(646,108202919607636518232317959),(655,99135717629532080812924953),(657,106389051217826614702506001),(660,15504023687),(664,14899667116),(668,16710942816),(669,93393320049403090404974596),(670,99135754568056224505733137),(678,886396201694690895436865437737),(681,257519336601526065335468851208),(688,15637946545),(702,977398225181523992),(704,12953551031),(711,262470492037476332792856125446),(713,89464347903048400192700433),(716,711652309712936990),(718,122058743996573),(719,106115154288793),(720,31133049917338539434254358),(722,4464580473187998277668),(723,127007351972033),(724,69521204589664901858009238),(734,940906369503238031822543355964),(739,15503966398),(742,9298203975272059240620),(744,954863180184985625),(745,9298280537014607511576),(749,1072164276793168497290850508841),(754,9150553435095270719608),(762,544759510864026309692587393164),(764,106115154362518),(766,1139531116677685405),(774,2941239),(775,309517049491786098745931014183),(787,13134536697924534214661),(788,1117019714133884982),(792,124825465155388385798840342),(793,3468379739159299039239),(794,402911604467305548626650698080924291088388),(798,1876020),(799,8191345273908451582099),(800,139101979730077),(801,1261025489527685125),(802,1035949974583173320),(819,106115624050833),(822,139101979877533),(823,127008492757151),(842,3099179118368118587396),(844,1540282755446136851),(851,1032498816114906718314271637556),(854,201218077605934),(867,126037490032514844821200937),(875,11363649245956488470569),(877,124825391327875843876003871),(879,93997782959210404992327709),(880,15973703895),(881,968384431541919879),(888,130857723297981),(891,846825948168123464490605592598),(894,267426484283635819374929559620),(898,16980123837),(902,869299193499558033),(904,11437373171306787676191),(926,1787965337157812228),(933,3514711),(934,84628386433217748785111057),(935,3547445),(936,9150485859658302169097),(938,106691540967680800759291942),(940,255046176679795866753950859272),(941,257515709381291294091886379016),(945,9298113876332685008950),(946,1139528367697477686),(947,3481873),(948,3514641),(949,13893116063),(951,31435871731111196889522201),(961,3547417),(964,89464237222577361335427080),(965,4827787959666002072814074915397640),(966,1117014766331559990),(969,3547423),(973,7969898751338826875013),(976,15053466460350761779266),(977,1540282755445891091),(980,138552692867137),(984,3481897),(986,3547433),(989,1783483730447679532),(994,255046176606035923052932800553),(995,549710364511243523566135820422),(1001,14942340130748496445506),(1002,136347764326487),(1004,1135012122142826652),(1007,11474329710398745780265),(1008,11437445230550093045801),(1012,3547447),(1015,11437445226701668032534),(1016,990910679572848773),(1020,99135754568056224505602065),(1023,3547457),(1025,6936696433976968110220),(1030,127558852673712),(1032,3252551),(1037,3449161),(1038,3481929),(1039,2941257),(1043,14610298737421724516418),(1044,1878068121400131634),(1046,106115489833105),(1055,3514709),(1078,3514721),(1087,3481957),(1092,3481959),(1112,1117012568181407864),(1125,3416445),(1133,711654512695975969),(1153,106115489849489),(1154,999904682876256414),(1198,1135012665455452224),(1202,465523892125557326400555437718122614956036),(1203,123314344747336099095494722),(1209,118761550749765),(1211,15237433991081509568534),(1263,108211478896886720403791879),(1269,118761685827607),(1279,12544348975607361216585),(1282,1116972980930379896),(1284,15827743316089871400992),(1328,12618036868861838114889),(1330,1540282755446382614),(1332,3416421),(1334,3579060201952221798408),(1335,12618009843414641926169),(1337,3383639),(1340,3383607),(1343,1265563178176782358),(1361,7121159369465303056526),(1366,14429986975),(1368,11363649245956354228265),(1369,1892542),(1370,15503728823),(1371,1040449725718405270),(1376,3416405),(1379,1540278906014343187),(1386,972894631259349149),(1388,106115489980583),(1391,139104864895060),(1392,16979525716),(1395,16040542380),(1402,106114684543129),(1408,3416373),(1409,139101979771037),(1413,9297843613625530097688),(1418,3383655),(1430,8560262144832491298952),(1434,1387141674270367780),(1450,28412966863738020437475350),(1451,28412966809694825110355993),(1453,3514697),(1456,12544240884268099321929),(1466,8412616117598292582454),(1470,2924873),(1472,2924841),(1477,2433305),(1484,10330505466592283009046),(1487,89464237222577360865640473),(1491,136904768675993),(1492,11437274089915827929119),(1497,130857454641328),(1518,130857387474983),(1519,130857387212871),(1520,1531277205727518788),(1529,855787295844065437),(1534,1892574),(1536,869298093987987615),(1538,1556591),(1546,12953510038),(1547,12654934852911363571720),(1551,12282224793),(1555,9298185943824139460677),(1559,106115154305174),(1560,127007083511974),(1563,106115690315806),(1570,118761685901513),(1576,11437260579116945760281),(1581,138551350992993),(1588,1761487),(1597,32038895664264827462058000),(1602,3099395317541934088198),(1606,9335169515514481582200),(1608,136902083248192),(1609,14899749047),(1618,126035128849273411609174061),(1620,1396163716931960851),(1623,257506036793998641153001570312),(1631,15348127970173423058976),(1633,106115489857681),(1639,1433759),(1645,11437445232199360462895),(1647,3456759802610970293228846808983953707041439748),(1653,972895729294246041),(1658,139102986404013),(1661,8486475169636828758150),(1672,119311441600695),(1674,1121523864927010968),(1680,15200585535083281694728),(1690,14899724463),(1696,118211795476633),(1702,1139540462862344349),(1707,1842018981268332550),(1711,13893091487),(1716,15975272215088604815391),(1717,127008090284239),(1720,15973408940),(1724,2040039),(1726,127557242003632),(1734,16711868617),(1737,1581231),(1741,28412966877252667945951263),(1743,31133418915280303409061913),(1747,107598235323386772274618404),(1760,262470492295739762522475372550),(1770,116558701961241),(1771,1067474069577007261),(1774,119687567288493311217205314),(1776,990909029500002437),(1777,11437373172956055117849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ec0b180eb0061 0x5941fc404d855e 0x140c15282870aba 0xb401c80a30052) (w 0x134326834103ba 0xb242178395043a 0x6ec00c804305f6 0x272a014cc5b00a2)) (q (w 0x193414e817f0b4a 0x8ec2ae402d8452 0xfe421d86b502ca 0x2ad413484191ae2) (w 0x10e0288af5027e 0x10c01c82870559 0xbc1cd802d085e 0x1440dd80191566))) (q (q (w 0x246401482e705f6 0x3400b8003015a 0x1cb400a8c5b004e 0x140401b402f8002) (w 0x21c12a87f1165a 0xb401786f30b12 0x9c1cd802905ce 0x14448c81bb001a)) (q (w 0x1cb400180ad002e 0x3600a800118b6 0x1440dd81091275 0x2b448c800d1452) (w 0x5462d80170006 0x1182000c0010e5a 0x14c2001c34104e2 0xa3c514400d99ea)))) (q (q (q (w 0x295426489ca802b 0x3c0058030802f 0x3fc4b2400b8022 0x9ea007ca610a9e) (w 0xaba008c07300f6 0x109a013c2e505d6 0x28aa014c37b0482 0x156401a402d803a)) (q (w 0x2f840ab402f81ee 0x123c31f87c68063 0xaba01bc4db09aa 0xe1a01cc3f90052) (w 0x961fd837d004a 0x2a021c21902e9 0x13663480f30cda 0x2c2fd85d90019))) (q (q (w 0x36634864107ae 0x35f406e817b0015 0xe202ac1dd00a2 0xe6043813f029a) (w 0x2c2a285ff043d 0x1adc69a8bb30da6 0x35f422983850fb2 0x1ae1e483cb0026)) (q (w 0x26fa016c02d1219 0x121c005406f8e62 0x2ecc039c6af0dc2 0x1d602886af0682) (w 0x1c3203bc5eb1b81 0x1674491407987f6 0x1ee4d98943030e 0x1fe06585290625))))) (q (q (q (q (w 0x3a046c34b0359 0xe1a007c06906da 0x157420a84ff045a 0x27e2ee80f50432) (w 0x235a051c3d10635 0x8c420f40a78206 0x2b619d8a4a8153 0x355c017881f0a19)) (q (w 0x259c3e988a50d5a 0xf7a017c5bf0b66 0x20a420e81cd071e 0x208440c87ff0f26) (w 0x11a4055849b0dfa 0xf944788557005e 0x294c4ac85430c2e 0xbd40018ccf045a))) (q (q (w 0x1a7c581839b065e 0x22c450b834b088a 0x13407989c91496 0x280c00686ed18d2) (w 0x184c30886e514ae 0x16fc38484130c16 0x1bc43598a528007 0x1a7c5818651065e)) (q (w 0x292c4588a170157 0x1bb4634804d01e6 0x22c205fc64d001a 0x31a40798a4b0156) (w 0x2fa055c64d0dda 0x2b7c37280030826 0x170c56f40038dca 0xe37280031272)))) (q (q (q (w 0x2b5445840cb85be 0x3362bd8c4503aa 0x28a206ec469104d 0x92c2e986e90206) (w 0xe00180cb0e62 0x32e39886ef14bd 0x289a026c00d0099 0x39606580e38206)) (q (w 0x3a63988ae114bd 0x111406386c71605 0x134525802b142e 0x294c05f86ed0d5e) (w 0x297c00184130abe 0x24e407289170e62 0xba075c0e90b86 0xd2c3e284e319b6))) (q (q (w 0x1344e48a4b142e 0x184405f800d0dda 0x3a42e1893901d6 0x104c52b8a0314be) (w 0x33aa017c7310006 0x1b9452a40bf8b0a 0xbc075cd790e62 0x1cc4126802e81eb)) (q (w 0x41e3728014820b 0x30c44141178aaa 0x126c26e80dc8187 0x29a45ad805b0c22) (w 0x309c50c83271102 0x8c452d815b0446 0x16cc2df8a4d0ca6 0x45c37286e707c6)))))) (q (q (q (q (q (w 0x1cc401780f5020a 0x1ba450e40038006 0x33c06ec003005f 0x1b9c03040f58006) (w 0x20c0eb8a0f08ca 0x28ec1d5820b017e 0x164a030c5851af2 0x8c432984071702)) (q (w 0x1b9c0418a39141e 0x28ec05f821711d6 0x312041c5851af2 0x26fc12f8ba909c6) (w 0x28ec030894f0106 0x16141de40619af2 0x1b9452180f500c2 0x290a030c0dd0006))) (q (q (w 0xbc49785cf0dca 0xc52080610006 0xbe4ae89d28007 0x18652a85c11441) (w 0xba041cb0b1211 0x4841be40dd8dd2 0x7e207ac4e11af2 0x170402041058346)) (q (w 0xd2c12f844b020a 0x17424980f50ec6 0x1066bc806109c2 0x186234846f0b1d) (w 0x412020c6e90081 0x139c1be87630206 0x138412580510dce 0x37402086e91af2)))) (q (q (q (w 0x10437480828083 0xfc2020c0030dca 0x106020890d0576 0xf3c11284eb0831) (w 0x289c2e189390107 0x29042d880dd8dde 0x3d6020800313c2 0x24c1df81bd0361)) (q (w 0x24e004821b0662 0x26c1be80370be9 0x112c20c82c3079a 0x26003800900ea) (w 0x47429b80610eb5 0x364c1c3837d1392 0x2404988f10ea2 0x16d42e28a0314ae))) (q (q (w 0x245c225895903e2 0x285c3798a4b0ca2 0x289c2e48939019a 0x290407a8a5f0b82) (w 0x278403a8a530b62 0x292004c0410006 0xc6c1dd88b1008e 0x1d4410d81b301a6)) (q (w 0x11a43ad805300ca 0x1642c785070a5e 0xdf44e4834b023a 0x1445018a57079a) (w 0x7c403a8a53142e 0x1d4201bc44b12b2 0x1d6a023c0530366 0x1642c784690a5e))))) (q (q (q (q (w 0x1960f8834b023a 0x1944e485e507f1 0xdc20c84eb008e 0x17145018a570012) (w 0x112c4ac89170b6a 0x285c3798a4b0ca2 0x289c2e48939019a 0x290407a8a5f0b82)) (q (w 0xc4f0807514a6 0x1fc52940098082 0x295c4e480650852 0x324c48b80691406) (w 0x112c4ac80cd142e 0xde20c833f079a 0xdc525828b0f19 0x33450b891714ae))) (q (q (w 0x289a01bc44b12b2 0xe42023c5c10de6 0x5cc030822116fa 0xa2c4e483fb0e2a) (w 0x295c0238a4b0462 0x285c2da85c51406 0x25642e08a27019a 0x24e400189e10896)) (q (w 0xfc04440478b92 0x24c0d9809901ae 0x14dc478821b068e 0xdc27580470a5a) (w 0x278422585b50b8a 0x240668a170006 0x289c2e48939122e 0x290407a8a5f0b82)))) (q (q (q (w 0x2eca01bc0410b62 0x294c3578073092a 0x285c01b864d0cb2 0x289c49c8009019a) (w 0x3d452f85c10b92 0xc0208a4113c2 0x16c406e8a5e8013 0xde520800313c2)) (q (w 0x5d40b781410021 0x1c64061403f8012 0x2ada020c3f7064e 0x1052023cde10846) (w 0x10452980470242 0x1bcc21f8a4b007e 0x86412d855d1392 0x172451389390afa))) (q (q (w 0x157c52080370b82 0x2784004815b0b62 0x1b9401740378006 0x2401b80230dd2) (w 0x3ec49c40038006 0x150c04a80d48013 0x245a017c4eb03b2 0x40c56f40098012)) (q (w 0x175c0054037922e 0x112c004403f8bba 0xe8c1d887ba8083 0x3440e28614808f) (w 0x7c450b87510a6e 0x11c59a406591e2 0x1941f5832d059a 0x29e43b3887118a2))))))) (q (q (q (q (q (q (w 0x1de43bf87831602 0x295c478815f0ef6 0x91a023ca17023a 0x200c2bc40658436) (w 0x34c25c819b09d6 0x19417d83cd012e 0x1cf43e580470436 0x33450b805907e6)) (q (w 0x40c07f80ef144e 0x1442098a030006 0x1d452981f10696 0x290448b804112b2) (w 0xde01b8a5f0012 0xdc4e480750049 0x3944f040258012 0x9601289171482))) (q (q (w 0xde398804d14bd 0x14dc39e803b0941 0x2e7c6528c7b0f76 0x207417e82670f12) (w 0x1dec3bf8b010f62 0xee32f823100d2 0x21b406881c10c29 0x14dc3c487b30ed2)) (q (w 0x110c2f580608083 0x18d43fc84a10c2a 0x1f743d8881d10da 0x10419282fd0fb6) (w 0x3bc0f880690a6e 0x46c145865f0462 0x23c2020c0ff022a 0xec5cc80410cce)))) (q (q (q (w 0x292c14589c907f6 0x7c407f80ef0de6 0x1bbc52f844b12b2 0x945018a570006) (w 0x245c5208a170012 0x39448b80e313c2 0x38a012ca41122e 0x940048917019a)) (q (w 0x11e0e38938804b 0x1f72026c6010271 0x8a429b8b351412 0x4401782a511e2) (w 0x19140a084230bce 0x9ac00c8cfb050e 0x272450b800300a2 0x157c0ad857d13c2))) (q (q (w 0x7ac3778a5f0766 0x29040128d4112b2 0x27ac3f7402f9272 0x292c22486df08ca) (w 0x297c1d9802f0de6 0x56c2af857d0dde 0x294c50b8939004a 0x1bb452f402f9392)) (q (w 0x1860848a2680b3 0xbea017c939005e 0x1b840058ab30466 0x15f435784951ad6) (w 0x184012815b0abe 0xbe4f08939005e 0x278401780e70049 0x1960658060805f))))) (q (q (q (q (w 0xbe5208939005e 0xaaa03fc52f05a5 0xf62044c70515b2 0x64143800708aa) (w 0xab402a80390112 0x160c0ee8051010e 0x1e4f08025005e 0xd3c1f488870a99)) (q (w 0x1a4434987e1036e 0xfdc36f86530766 0x1bbc525895914be 0x942aa86f31a82) (w 0xd2c01784931272 0x1c07389c900c2 0x294c012893913c2 0x1c0328938800f))) (q (q (w 0x1e01780f91482 0x5bc0a080110085 0xbe01280070432 0x278400383830049) (w 0x31a464680828073 0x11bc23480768087 0x14f425086150882 0x1f943f3881d10da)) (q (w 0x7d429b80670cb2 0x234117800480ab 0x21c43da874f052a 0x6dc0e181270c2a) (w 0x7d402a87e10fde 0x97c32c80670a6e 0xd1c0dd40058696 0x16513800511e2)))) (q (q (q (w 0x280c001855f0afe 0x112c4ac815b14ae 0x9410c84cd1392 0x156003804314be) (w 0x108c032c1910831 0x27c2d484eb0282 0x154002844b0432 0x13344e4804314be)) (q (w 0x86401c844b12b2 0x280c001855f13c2 0x1c012815b14ae 0x22c2002ca1714a6) (w 0x31a42fe8ccf026a 0x51c30180c905be 0x206c01840438416 0x21ac5608a69162a))) (q (q (w 0x179c30a886910ce 0xf1411689050a5a 0x2c0c34f8445065e 0x1bb44588a4b09ca) (w 0x31a400680f30156 0x363988a0314be 0xc600380430049 0x7dc00680e90009)) (q (w 0x1c001803112b2 0x142098a1714a6 0xbc4f040059482 0x2ecc18b8ae6801b) (w 0x28140c7830f0872 0x1e6c45886e302da 0x160c249804d0402 0x1c4f080250432)))))) (q (q (q (q (q (w 0x17ec032402f800a 0x1f42718a4b0562 0x44c0a084230fde 0x3342258a27005e) (w 0x3410c825b1392 0x160c529800713c2 0x1a006c025000a 0x142098a41006e)) (q (w 0xb8c5d94005801a 0x1abc559802b1606 0xe41a0800705be 0x31a006c0051482) (w 0xc2af865f0152 0x290450b800d004a 0x1424a81ba801b 0x1e4f08025000e))) (q (q (w 0x9600380cb1481 0x34525873100b1 0x1c5208025144e 0x2872002c00501f2) (w 0x8344dd4007819e 0x9610b80be801b 0xae4a881c71261 0x2882017c6e9020d)) (q (w 0xc66bc843d0206 0x243c01bc103143d 0x10e0d1894a8073 0x136153809d055d) (w 0xd435a87a10a8d 0xbac29b86cf0daa 0x20b44ff82fb11ae 0x139c41f807f0852)))) (q (q (q (w 0x3dc44088191226 0x369c20f8103076e 0x10c222804d0452 0xc401c86170ca2) (w 0x1ba46bc8363015e 0x1b9c02e8051005e 0xbe1258aad1b26 0xbc68885d111fd)) (q (w 0x1ba40d786e9077a 0x1e3748006805f 0xbe0028003005e 0x6ba01ac6e90009) (w 0x166402140398dd2 0xda021c11d155a 0x1ea01bc0430142 0x10e0dc80b50182))) (q (q (w 0x7c447380411731 0x287c4a5803b0532 0x3fc6ea80ef13d2 0x54c02185d10206) (w 0x1b9c0188015006e 0x56372805d0abe 0xd1c10d838d11fd 0x221c05383b70bb6)) (q (w 0x101c05482271106 0x242432c86e7121e 0xd400a89131222 0x1740178d790006) (w 0xe40028007000a 0x1bc4e54015800a 0xc63988a54805f 0x1ba437281030079))))) (q (q (q (q (w 0x140038005002a 0x1b943988918800f 0x1400a8007121a 0x2ea2003c0051b1a) (w 0x97c4ad8a4d06f2 0x944d940158e62 0x221c08485db124a 0x101c05488e11106)) (q (w 0x274c4ec8651044e 0x35e44e889db13ba 0x1ba407580258046 0xd62c283bd0dce) (w 0x1c9c23283dd07a5 0x194c00a860303ae 0x9437284730c2e 0x16141de86e70dd2))) (q (q (w 0x31a40054015806a 0x1fc5f084cf09ca 0x16c40c883f1aae 0x101c11880a91102) (w 0x26e44e08b750cb2 0x35e406f815b0446 0xd42c283bd0dce 0x54006855f02a6)) (q (w 0x5341a6400d8dd2 0x1f7c3f040158b0a 0x275c4df83e50756 0x253c5218a3b018a) (w 0x35e40118d410dde 0x9600a8585077a 0x21fc08586271415 0x185c36b87db0a76)))) (q (q (q (w 0x290c1d580c5137e 0x944eb85390dca 0x16141de8015001a 0x19dc5d3400d8046) (w 0xc0028007001a 0x5845c586348007 0x28d2002c0690c66 0x3600180078faa)) (q (w 0x11a00ac0fb122d 0x964f0891701f6 0x8a411a80ad0115 0x337c52f83b1166a) (w 0x98c02980ef0dde 0x2d5c53680ff04ae 0x295c501834b0e22 0x944ac85ef122e))) (q (q (w 0x1440018a3508d6 0x25cc24e403593c2 0x23c43a885370c2a 0xce44e44037942e) (w 0x278400a8939006a 0x289c01b8d9f144e 0x1d3c40e88670206 0x212c4238a730fd2)) (q (w 0x7c4529846b033e 0x944ac85ef122e 0xc2ca8a17146a 0x119c2e2858e802b) (w 0x21b453783e10c2a 0x1e9405987e70e96 0x18cc406852d07e6 0x295c50189c90696)))))))) (q (q (q (q (q (q (q (w 0x17bc48b81f1023e 0x18bc50b802512b2 0xc51a80bb14be 0x541a089e100a2) (w 0xd600a89e103a2 0x1abc32580451495 0x1a4536846503e6 0x278450b8015006a)) (q (w 0x256448b81f1023e 0x560018a35004a 0x98c00f80ff19bd 0x43c31887110f46) (w 0x1de45348a7914e6 0xd2c2f7811f0ef6 0x14d465f401f8c2e 0x1714348806d0172))) (q (q (w 0x18c420789df0aca 0x5842f78a73162a 0x47c00f80ef0c86 0x148c036403583e2) (w 0x17bc20781230b8a 0x7c408f864302c2 0xec411a8b34806f 0x1c446f183eb19be)) (q (w 0x219c01b884b0fd2 0x190c07780350fae 0x1bcc525800d003e 0x280c1a58103144e) (w 0x245c0f8811f14ae 0x54249802512b2 0x7e0018a3514a6 0x77400484e70899)))) (q (q (q (w 0x7c4e489e100a2 0x245c07180150de6 0x2ff42d681b48013 0x22c4367803f05e2) (w 0x1abc6be85cd09ce 0x289c49c86f30b4e 0x77448b810301f6 0x2ec4f08051002a)) (q (w 0x260018a350012 0x28c441830511e1 0xf3c34780910442 0x321200fc5df1a9a) (w 0xc9c11081230d22 0x1dec3bc8a6914e6 0xc741c340358462 0x2441a3831b0da2))) (q (q (w 0x36c06c8097021a 0x23c42a283470436 0xd40b0829f00a6 0x3ec49c801f14be) (w 0x28411889c901de 0x40c51386f31496 0x7c408f89e114a6 0x944ac85ef122e)) (q (w 0x542498003146a 0x18c3c5401f8012 0x20b421488f107ba 0x1bcc24a86af09ce) (w 0x40c07d8a271272 0x245c0f889e11392 0x7f4004802512b2 0x28d400f80150926))))) (q (q (q (q (w 0x278400f8ab50006 0x1cc400340099482 0x1e00180091482 0x261a5825f05ad) (w 0xaba00ac167000d 0xd0435781f30652 0xbb417d401f80a2 0x874661814f085e)) (q (w 0x1854296853711e2 0x294c37b8a7310ce 0x7e50b8051003e 0x1b641a086af0b79) (w 0x29cc37b856514a6 0x185443488671196 0x7c04088f10a6e 0x1c2400385c903d6))) (q (q (w 0x25642f78a1700a2 0x7e0018a35002a 0x1c00f83831271 0x173401386ce803f) (w 0x5c2012c0510d5e 0x10a41fd82870096 0x940c2825505ce 0xab400185890de6)) (q (w 0x7740288087055e 0x18400383830032 0x1c00f83831272 0x66006870913c2) (w 0x19ba00fc0091391 0x95c5ef40258bce 0x1f5c53989770ad2 0x7cc3578a4b1562)))) (q (q (q (w 0x28d41a585a114a6 0x7a013ca170006 0x294c2358659183e 0x1c0018a35004a) (w 0x196460b86f6803f 0x294c033853708d6 0x2bd41a3849511e2 0x28d450b8007003e)) (q (w 0xd1c03c401f8006 0xd420188f0806b 0x2442389c9103a 0x1c23586590dee) (w 0x260018a35142e 0x2452980270c51 0x28d400f89590bde 0x664513401f8006))) (q (q (w 0xc8411c8109004f 0x307c57a89391392 0x1ca452986a9038e 0x17bc4ac8401004a) (w 0x1c0018a350bce 0x169c26585c6804b 0x152401340358802 0x97c3eb8b550dae)) (q (w 0xd2c0018a350db6 0x42436f8026806f 0x3844e440278fde 0x2bd449c833f004e) (w 0x1c01a8a53038e 0x37840ed4027803e 0x1c9439386b50476 0x1c1fd8003144e)))))) (q (q (q (q (q (w 0xdc4e489390212 0x94013895914a6 0xdc4e4859f003e 0x9c4ac800714a6) (w 0x35a44384037804a 0x1724559861507ba 0x14b42a2893911b6 0x2ad440681bb1392)) (q (w 0x256401b81fd092a 0xc51a8025004e 0x6400f8493000e 0x278200cc9e1001a) (w 0x19343aa401f802a 0x172429b82af0c2a 0x4412b88f105ce 0x1e4181893903c6))) (q (q (w 0xfec09f85f907f2 0x1c529838306ea 0x4c44e485ef0226 0x460288003146a) (w 0x2724008827506f5 0x3400f89590262 0x27840018a35142e 0xfe2008c0190226)) (q (w 0x4c44e4813f0052 0x774157801512b2 0x28d4008808700a2 0x44c4f080070006) (w 0xb6469040118032 0x14dc033846b0cb2 0x294c0ef85e7002b 0x10e424a88f1072a)))) (q (q (q (w 0x2bd420083a5068e 0x1c09889590426 0xc51a8a170226 0x9660a89c8803f) (w 0x6408989e1003e 0x12405e40118022 0x10e419b83951546 0x2bd43b583a5068e)) (q (w 0x4c4012401f8426 0x44c008801f12b2 0x1c0018a350032 0x16744ac401193c2) (w 0x294a00cc5e70bde 0x240c24a88f1002a 0xd4434a40159802 0x1d2c34c846d0aca))) (q (q (w 0x366c3f187e714d2 0x10b452583dd06de 0x24529849503e6 0x6400a89590262) (w 0xe0c26689c90696 0x341d989390432 0x56c0018a35142e 0x441cd89e1000e)) (q (w 0x563078b548013 0x7e2a6860d0fdd 0x30043b5803f041d 0x35f401f8dd6804b) (w 0x1abc24a85cd0d9e 0x4c400f8a5303fa 0x1bcc525802512b2 0x27241c18493146a))))) (q (q (q (q (w 0xc0038219099a 0x116c2008bf2803f 0x4c400a402593c2 0x289c2a4802512b2) (w 0x13344e4834b003e 0x24e410c83830032 0x1c241d983a30762 0x441cd8009001a)) (q (w 0xc51a8a5713c2 0xc51a831f000e 0x8c4ec40079482 0x8c4e94009921e) (w 0xcc485400d9212 0x241c01189d08023 0x7e0188a3a802b 0x11d422880030161))) (q (q (w 0xef2011c0070006 0x1ba400340258b22 0xa63728006804f 0x56c24980270049) (w 0x3242012c003000e 0x1c012803180ba 0x1ba43d440258206 0x40c01280070dca)) (q (w 0xce29c8006804b 0xcc01bc4c9137d 0x40c3748a208067 0x3a01cc0071af2) (w 0x19644458b5b0e96 0x3ec0e38922801f 0x942648d9f1286 0xe426489b30046)))) (q (q (q (w 0x28ec01cc0250046 0xe401b80071af2 0x5a01bc0250046 0x1c6bc86e50e62) (w 0xcc01280370046 0x276200bc0250046 0x26cc09286e70142 0x1740118d7913b6)) (q (w 0x5e0128007002e 0x1c6bc86e5003d 0xe9c19e401f802e 0x9400380230206) (w 0xba00fc027003e 0x5c001801f0eca 0x30bc4a94017804e 0x5c0118113023e))) (q (q (w 0x106200fc0071af2 0x1449985e7079a 0x78c07f80fb01de 0x19342b08231085e) (w 0x7c1be8d15148a 0xc4ed83fb0dce 0xd8c011815b1af2 0x942498007002e)) (q (w 0xd9c373802a800b 0xd8c61b8376803f 0x3c60284788057 0x357c00584e51bba) (w 0xac4a28111081a 0x1d6412b82610e7a 0x3ec07f80ef003e 0x367c003801700d2))))))) (q (q (q (q (q (q (w 0x2e0118025000a 0x11ac00584c30811 0x940118007000a 0xdf436389f4800b) (w 0x147c32c86e71032 0x35e421989f9139a 0x1c00b80250046 0x47c0f1850a8017)) (q (w 0xfec2b0802b085e 0xc0148d151486 0x124c003801702b6 0x94034875904ae) (w 0x14e406289d70046 0xc4003800b000a 0x13da002c103000e 0x9c014800b8e62))) (q (q (w 0x2872002c0050006 0x160818005004e 0x2a006c6e90019 0x3401380030dca) (w 0x140168007000a 0x20741dc400b8006 0x20f42f485ed162a 0x19445b0841b1072)) (q (w 0x88c21e800908d6 0x1cc401085c10a92 0x4401080070dce 0xb40058003000a) (w 0x2402004c003000a 0x1c004805d01da 0xc00280110016 0x360018005005a)))) (q (q (q (w 0x1400483e30029 0x74398800d000e 0x14008800b0042 0xe000800d0006) (w 0x448b4005810a 0x260018392800f 0xb52005c0030c79 0x15446548ac7025e)) (q (w 0xd8c05788110e7a 0x8423a400d824a 0x460008a26801f 0x12ca00ac00306c1) (w 0xc1c240178006 0x7e00186a6803b 0xd5a00dc0030035 0xc00940238006))) (q (q (w 0x96001823e8027 0x4aa013c00300d5 0x452040038006 0x28d42648a168053) (w 0x13dc00784aa8057 0x8e3988022801f 0x289a016c0011495 0x582017c15b034e)) (q (w 0x15c078403194fe 0x4c48b40318062 0x2c016403393c2 0x400b8a5e805b) (w 0x30c201bc0290e62 0x1401b403988ca 0xee0048010806f 0x10a4026802505f5))))) (q (q (q (q (w 0x1d40ee8027042a 0xdc00089e100a2 0x23c440c87f8807b 0x2904090882d003e) (w 0x69c0058a4b088a 0x297c52985c10ca2 0x27840ad801700ea 0x292c01b80331482)) (q (w 0x285c005803b0002 0x5200fc001007a 0x9c21482fb004a 0x44f0805103ba) (w 0x640174015806e 0x2d8441c8a7314ca 0x27845258015142e 0x17042a480370066))) (q (q (w 0xec2aa80011482 0x28d400781250016 0x272401b8033003e 0x5601d85550002) (w 0x540e8800306f9 0x1401b800113c2 0x95c01c8a528007 0x17bc02786db14de)) (q (w 0x4200ac00314e6 0x8a008c009000a 0x2f740274017802e 0x1abc0b084650ef2) (w 0x256452981f114da 0x157c0c089c90056 0x6c01440198006 0x5c005c0030016)))) (q (q (q (w 0xc7c0008a4113c2 0x5e0008a4113c2 0x1dbc15184710629 0x6e00180110ca6) (w 0x7ea00bc005002d 0xc41f58889114a 0x17bc0f8801b108e 0x1dbc23881250982)) (q (w 0x6e00880030ca6 0x23c19281010019 0x1de46578a7914e6 0x15243a6806303fe) (w 0x360088003024a 0x1a009c013002d 0x5c249805d0016 0x2dc00e401f8026))) (q (q (w 0x10044818347050a 0x344ac88f100e2 0x18bc1b180af0036 0x840008a5704be) (w 0x185c2a4865303a6 0x174003801f005a 0x4400180170926 0x1740008a410026)) (q (w 0x17a006c0170926 0x7c400a800f0b82 0x290400586d30bde 0x1abc334895900e6) (w 0x294c01a85a7092a 0x174003800d0002 0x5c00480110926 0x14003400d8026)))))) (q (q (w 0xed400c40078026 0x17042a981210a6e 0x3f401085491272 0x2c222865f00d2) (w 0xd8c0168a171482 0x5c0008007001a 0xe00280030022 0x5c00085811391)) (w 0x401781210006 0x140038009002e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h28 h44 h58 h59 h64 h81 h92 h112 h120 h122 h123 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z796,Z4094,Z796,Z796⟩,(R u127 Z1589 127),(R u127 Z2425 127)⟩,⟨⟨Z184,Z3782,Z184,Z184⟩,(R Z984 u81 81),Z1799,Z2700⟩,⟨⟨(R u10 Z474 10),Z3925,(R u10 Z474 10),(R u10 Z474 10)⟩,(R u21 Z1141 21),(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨⟨Z634,Z4021,Z634,Z634⟩,Z1447,Z2257,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4117,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1635,Z2560⟩,⟨⟨(R Z296 u69 69),Z3822,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1031,(R Z1843 u44 44),(R u120 Z2794 120)⟩,⟨⟨Z520,Z3944,Z520,Z520⟩,Z1182,(R u101 Z1995 101),(R u127 Z3257 127)⟩,⟨⟨(R u10 Z683 10),Z4039,(R u10 Z683 10),(R u10 Z683 10)⟩,Z1506,(R u37 Z2287 37),Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,(R Z4138 u112 112),Z921,Z921⟩,Z1723,Z2639⟩,⟨⟨(R Z352 u69 69),Z3864,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨⟨Z542,Z3964,Z542,Z542⟩,Z1225,(R u120 Z2049 120),Z3323⟩,⟨⟨Z742,Z4057,Z742,Z742⟩,Z1530,Z2341,Z3525⟩⟩,⟨⟨⟨Z157,Z3755,Z157,Z157⟩,Z946,Z1761,Z2667⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3903,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u85 Z1103 85),(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3985,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R (R Z1335 u74 74) u89 89) u92 92),Z2188,Z3385⟩,⟨⟨Z775,Z4076,Z775,Z775⟩,Z1556,Z2375,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z803,Z4100,Z803,Z803⟩,Z1596,Z2437⟩,⟨⟨Z191,Z3789,Z191,Z191⟩,Z989,Z1810,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u10 Z478 10),Z3929,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u21 Z1145 21),(R u37 Z1959 37),Z3158⟩,⟨⟨Z645,(R Z4025 u112 112),Z645,Z645⟩,(R u21 Z1461 21),Z2264,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z4122,Z883,Z883⟩,(R (R Z1654 u92 92) u128 128),(R Z2566 u58 58)⟩,⟨⟨Z308,Z3830,Z308,Z308⟩,Z1038,Z1849,Z2806⟩,⟨⟨Z525,Z3949,Z525,Z525⟩,Z1194,(R u101 Z1999 101),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨(R u10 Z690 10),Z4043,(R u10 Z690 10),(R u10 Z690 10)⟩,Z1512,(R u101 Z2304 101),Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z925,Z4143,Z925,Z925⟩,Z1728,(R Z2645 u123 123)⟩,⟨⟨Z372,Z3872,Z372,Z372⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1880 37),(R u120 Z2895 120)⟩,⟨⟨Z546,Z3969,Z546,Z546⟩,Z1229,(R u57 Z2067 57),Z3328⟩,⟨⟨Z746,Z4062,Z746,Z746⟩,Z1538,Z2345,Z3545⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,Z959,Z1771,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z443 65),Z3908,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1108 85),(R u37 Z1907 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z609,Z3995,Z609,Z609⟩,Z1355,(R (R Z2195 u44 44) u59 59),Z3397⟩,⟨⟨Z780,Z4081,Z780,Z780⟩,Z1565,Z2383,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z4106,Z808,Z808⟩,Z1600,(R u64 Z2449 64)⟩,⟨⟨(R Z272 u5 5),Z3811,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1001,Z1817,Z2770⟩,⟨⟨(R u10 Z484 10),Z3933,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z3167⟩,⟨⟨Z651,Z4029,Z651,Z651⟩,Z1470,(R Z2271 u112 112),Z3465⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z898,Z4127,Z898,Z898⟩,(R (R Z1658 u92 92) u128 128),Z2604⟩,⟨⟨(R Z323 u5 5),Z3841,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1044 21),Z1865,(R u120 Z2838 120)⟩,⟨⟨Z531,Z3953,Z531,Z531⟩,Z1213,Z2020,(R u64 Z3280 64)⟩,⟨⟨(R Z719 u74 74),Z4048,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1518,Z2329,Z3512⟩⟩,⟨⟨⟨Z139,Z3739,Z139,Z139⟩,⟨(R Z932 u81 81),Z4149,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1734,Z2650⟩,⟨⟨Z378,Z3888,Z378,Z378⟩,(R u21 Z1079 21),(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z555,Z3973,Z555,Z555⟩,(R u57 Z1248 57),(R u57 Z2080 57),Z3341⟩,⟨⟨Z750,Z4067,Z750,Z750⟩,Z1542,Z2353,Z3551⟩⟩,⟨⟨⟨Z174,Z3764,Z174,Z174⟩,Z969,Z1782,(R u120 Z2685 120)⟩,⟨⟨(R u10 Z463 10),Z3915,(R u10 Z463 10),(R u10 Z463 10)⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4003,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2217 u105 105) u123 123),Z3417⟩,⟨⟨Z784,(R Z4085 u112 112),Z784,Z784⟩,Z1580,Z2391,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z815,Z4112,Z815,Z815⟩,(R u64 Z1621 64),Z2511⟩,⟨⟨Z288,Z3817,Z288,Z288⟩,(R Z1015 u28 28),Z1825,(R u120 Z2790 120)⟩,⟨⟨Z516,Z3938,Z516,Z516⟩,(R u85 Z1169 85),(R u37 Z1973 37),Z3178⟩,⟨⟨(R Z668 u69 69),Z4035,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1496 u89 89) u125 125),Z2276,Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3707,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z904,(R Z4133 u112 112),Z904,Z904⟩,(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59)⟩,⟨⟨Z343,Z3860,Z343,Z343⟩,(R u21 Z1050 21),Z1869,(R u127 Z2849 127)⟩,⟨⟨Z536,Z3958,Z536,Z536⟩,Z1219,(R Z2032 u56 56),Z3318⟩,⟨⟨Z724,Z4053,Z724,Z724⟩,Z1524,Z2335,Z3519⟩⟩,⟨⟨⟨Z150,Z3750,Z150,Z150⟩,⟨Z941,Z4157,Z941,Z941⟩,Z1751,Z2657⟩,⟨⟨Z404,Z3896,Z404,Z404⟩,(R u21 Z1083 21),(R u101 Z1894 101),(R u57 Z2924 57)⟩,⟨⟨Z560,Z3978,Z560,Z560⟩,(R u10 Z1294 10),(R u10 Z2135 10),Z3372⟩,⟨⟨Z768,Z4071,Z768,Z768⟩,Z1550,Z2365,Z3564⟩⟩,⟨⟨⟨Z180,Z3774,Z180,Z180⟩,Z980,Z1788,(R u120 Z2691 120)⟩,⟨⟨(R u10 Z470 10),Z3920,(R u10 Z470 10),(R u10 Z470 10)⟩,(R u21 Z1131 21),(R u101 Z1933 101),Z3052⟩,⟨⟨Z619,Z4017,Z619,Z619⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2222 u105 105) u123 123),Z3432⟩,⟨⟨Z790,Z4089,Z790,Z790⟩,Z1585,(R Z2408 u63 63),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z798,Z4097,Z798,Z798⟩,Z1591,(R u127 Z2427 127)⟩,⟨⟨Z185,Z3783,Z185,Z185⟩,(R Z985 u81 81),Z1800,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u10 Z475 10),Z3926,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u21 Z1142 21),(R u101 Z1940 101),(R u57 Z3112 57)⟩,⟨⟨(R Z640 u5 5),Z4022,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1449 21),Z2258,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4118,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1640,(R Z2562 u58 58)⟩,⟨⟨(R Z297 u69 69),Z3823,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1034,(R Z1844 u44 44),(R u120 Z2795 120)⟩,⟨⟨Z521,Z3945,Z521,Z521⟩,Z1187,(R u101 Z1996 101),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u10 Z684 10),Z4040,(R u10 Z684 10),(R u10 Z684 10)⟩,Z1507,(R u37 Z2290 37),Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,(R Z4139 u112 112),Z922,Z922⟩,Z1724,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,(R u85 Z1062 85),(R u37 Z1876 37),(R u120 Z2889 120)⟩,⟨⟨Z543,Z3965,Z543,Z543⟩,(R u120 Z1226 120),(R u120 Z2053 120),Z3324⟩,⟨⟨Z743,Z4058,Z743,Z743⟩,Z1532,Z2342,Z3528⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,Z954,Z1763,(R u120 Z2674 120)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3904,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z596,Z3987,Z596,Z596⟩,Z1341,(R (R Z2191 u44 44) u59 59),Z3386⟩,⟨⟨Z777,Z4077,Z777,Z777⟩,Z1558,(R Z2377 u112 112),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z4103,Z804,Z804⟩,(R u127 Z1597 127),(R u64 Z2438 64)⟩,⟨⟨Z261,Z3791,Z261,Z261⟩,Z990,Z1811,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u10 Z479 10),Z3930,(R u10 Z479 10),(R u10 Z479 10)⟩,Z1154,(R u37 Z1960 37),(R u64 Z3161 64)⟩,⟨⟨Z647,Z4026,Z647,Z647⟩,(R u21 Z1462 21),Z2265,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,(R Z4124 u112 112),Z894,Z894⟩,(R (R Z1655 u92 92) u128 128),(R Z2567 u58 58)⟩,⟨⟨Z309,Z3833,Z309,Z309⟩,(R Z1039 u92 92),Z1854,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z528,Z3950,Z528,Z528⟩,Z1199,(R u101 Z2000 101),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z695,Z4044,Z695,Z695⟩,Z1513,(R u101 Z2311 101),Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z4145,Z926,Z926⟩,Z1729,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z375,Z3874,Z375,Z375⟩,Z1076,(R u37 Z1882 37),(R u120 Z2901 120)⟩,⟨⟨Z547,Z3970,Z547,Z547⟩,(R u57 Z1239 57),(R u57 Z2070 57),Z3331⟩,⟨⟨Z747,Z4063,Z747,Z747⟩,Z1539,Z2346,Z3546⟩⟩,⟨⟨⟨Z163,Z3760,Z163,Z163⟩,Z962,Z1773,(R u120 Z2680 120)⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z3909 u112 112),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,(R u85 Z1109 85),(R u37 Z1908 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z3997,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1358,Z2201,Z3399⟩,⟨⟨Z781,Z4082,Z781,Z781⟩,Z1570,Z2386,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3647,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z809,Z4107,Z809,Z809⟩,Z1606,(R u64 Z2451 64)⟩,⟨⟨Z284,Z3813,Z284,Z284⟩,(R Z1011 u28 28),Z1818,Z2771⟩,⟨⟨Z512,Z3934,Z512,Z512⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z3168⟩,⟨⟨Z654,Z4031,Z654,Z654⟩,(R u85 Z1475 85),(R Z2272 u112 112),Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z899,Z4128,Z899,Z899⟩,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59)⟩,⟨⟨(R Z326 u5 5),Z3854,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1046 21),Z1866,(R u120 Z2839 120)⟩,⟨⟨Z532,Z3954,Z532,Z532⟩,(R u120 Z1215 120),Z2022,(R u64 Z3283 64)⟩,⟨⟨(R Z720 u74 74),Z4050,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1519,Z2330,Z3514⟩⟩,⟨⟨⟨Z141,Z3745,Z141,Z141⟩,⟨(R Z933 u81 81),Z4151,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1735,Z2651⟩,⟨⟨Z400,Z3891,Z400,Z400⟩,(R u21 Z1080 21),(R u101 Z1890 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z557,Z3974,Z557,Z557⟩,(R u57 Z1251 57),(R u57 Z2083 57),Z3347⟩,⟨⟨Z751,Z4068,Z751,Z751⟩,Z1543,Z2354,Z3559⟩⟩,⟨⟨⟨Z175,Z3767,Z175,Z175⟩,Z970,Z1784,(R u120 Z2686 120)⟩,⟨⟨(R u10 Z465 10),Z3916,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1128,(R u37 Z1913 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z616 u92 92),Z4006,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2219 u105 105) u123 123),Z3424⟩,⟨⟨Z785,(R Z4086 u112 112),Z785,Z785⟩,Z1582,Z2395,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3654,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z817,Z4114,Z817,Z817⟩,(R u64 Z1622 64),Z2541⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,Z1018,(R Z1839 u44 44),(R u120 Z2791 120)⟩,⟨⟨Z517,Z3940,Z517,Z517⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R Z3183 u58 58)⟩,⟨⟨(R Z670 u69 69),Z4036,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1500,(R u37 Z2278 37),Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,(R Z4134 u112 112),Z906,Z906⟩,(R u101 (R u65 Z1692 65) 101),Z2626⟩,⟨⟨(R Z348 u69 69),Z3861,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1052 21),Z1870,(R u127 Z2850 127)⟩,⟨⟨Z538,Z3959,Z538,Z538⟩,(R u120 Z1221 120),(R Z2034 u56 56),Z3319⟩,⟨⟨Z734,Z4054,Z734,Z734⟩,Z1526,Z2336,Z3521⟩⟩,⟨⟨⟨Z151,Z3752,Z151,Z151⟩,⟨Z943,Z4158,Z943,Z943⟩,Z1753,Z2661⟩,⟨⟨Z405,Z3897,Z405,Z405⟩,(R u21 Z1084 21),(R u101 Z1895 101),(R u57 Z2925 57)⟩,⟨⟨Z565,Z3979,Z565,Z565⟩,(R u10 Z1296 10),(R (R Z2138 u44 44) u58 58),Z3375⟩,⟨⟨Z770,Z4072,Z770,Z770⟩,Z1551,Z2372,Z3568⟩⟩,⟨⟨⟨Z181,Z3775,Z181,Z181⟩,Z981,Z1791,(R u120 Z2692 120)⟩,⟨⟨(R u10 Z471 10),Z3922,(R u10 Z471 10),(R u10 Z471 10)⟩,(R u21 Z1132 21),(R u101 Z1934 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z621,Z4018,Z621,Z621⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2251,Z3433⟩,⟨⟨Z791,Z4090,Z791,Z791⟩,(R u127 Z1586 127),(R u127 Z2420 127),Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3633,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z800,Z4098,Z800,Z800⟩,(R u127 Z1592 127),(R u127 Z2428 127)⟩,⟨⟨Z186,Z3784,Z186,Z186⟩,(R Z986 u81 81),Z1801,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u10 Z476 10),Z3927,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u21 Z1143 21),(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨⟨(R Z643 u5 5),Z4023,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1452 21),Z2259,Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4119,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1646,(R Z2563 u58 58)⟩,⟨⟨(R Z298 u69 69),Z3824,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1036 u92 92),Z1845,Z2799⟩,⟨⟨Z522,Z3946,Z522,Z522⟩,Z1188,(R u101 Z1997 101),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u10 Z688 10),(R Z4041 u112 112),(R u10 Z688 10),(R u10 Z688 10)⟩,Z1510,(R u37 Z2291 37),Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z923,Z4141,Z923,Z923⟩,Z1726,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,(R u85 Z1064 85),(R u37 Z1878 37),(R u120 Z2891 120)⟩,⟨⟨Z544,Z3966,Z544,Z544⟩,(R u120 Z1227 120),(R u120 Z2056 120),Z3325⟩,⟨⟨Z744,Z4059,Z744,Z744⟩,Z1536,Z2343,Z3534⟩⟩,⟨⟨⟨Z159,Z3757,Z159,Z159⟩,Z956,Z1765,Z2676⟩,⟨⟨(R u1 Z417 1),Z3905,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1106 85),Z1905,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z598,Z3990,Z598,Z598⟩,Z1352,(R (R Z2193 u44 44) u59 59),Z3390⟩,⟨⟨Z778,Z4079,Z778,Z778⟩,Z1559,(R Z2379 u112 112),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,Z4104,Z805,Z805⟩,(R u127 Z1598 127),(R u64 Z2443 64)⟩,⟨⟨Z262,Z3792,Z262,Z262⟩,Z992,Z1813,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u10 Z480 10),(R Z3931 u112 112),(R u10 Z480 10),(R u10 Z480 10)⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u64 Z3162 64)⟩,⟨⟨Z648,Z4027,Z648,Z648⟩,(R u21 Z1464 21),Z2269,Z3460⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3670,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z896,Z4125,Z896,Z896⟩,(R Z1656 u128 128),(R Z2590 u113 113)⟩,⟨⟨Z317,Z3835,Z317,Z317⟩,(R Z1040 u92 92),Z1855,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z529,Z3951,Z529,Z529⟩,(R Z1204 u56 56),Z2011,(R u64 Z3276 64)⟩,⟨⟨Z712,Z4045,Z712,Z712⟩,Z1514,(R u101 Z2317 101),Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,Z4146,Z927,Z927⟩,Z1731,Z2647⟩,⟨⟨Z376,Z3875,Z376,Z376⟩,(R u21 Z1077 21),(R u37 Z1885 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z548,Z3971,Z548,Z548⟩,(R u57 Z1242 57),(R u57 Z2074 57),Z3337⟩,⟨⟨Z748,Z4065,Z748,Z748⟩,Z1540,Z2347,Z3547⟩⟩,⟨⟨⟨Z164,Z3762,Z164,Z164⟩,Z967,Z1774,Z2682⟩,⟨⟨(R u10 Z460 10),Z3910,(R u10 Z460 10),(R u10 Z460 10)⟩,(R u85 Z1110 85),(R u37 Z1910 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z613 u74 74),(R Z3999 u112 112),(R Z613 u74 74),(R Z613 u74 74)⟩,(R (R Z1363 u28 28) u59 59),Z2203,Z3412⟩,⟨⟨Z782,Z4083,Z782,Z782⟩,(R Z1575 u63 63),Z2387,Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z811,Z4109,Z811,Z811⟩,(R u64 Z1610 64),(R Z2457 u44 44)⟩,⟨⟨Z286,Z3814,Z286,Z286⟩,(R Z1013 u28 28),Z1819,(R Z2776 u56 56)⟩,⟨⟨Z513,Z3935,Z513,Z513⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R u64 Z3172 64)⟩,⟨⟨Z657,Z4032,Z657,Z657⟩,(R u85 Z1481 85),(R Z2274 u112 112),Z3469⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,Z4130,Z901,Z901⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59)⟩,⟨⟨Z331,Z3858,Z331,Z331⟩,(R u21 Z1048 21),Z1867,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z533,Z3955,Z533,Z533⟩,Z1216,Z2026,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R Z722 u74 74),Z4051,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1520,Z2332,Z3515⟩⟩,⟨⟨⟨Z147,Z3746,Z147,Z147⟩,⟨(R Z934 u81 81),Z4152,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1749,Z2655⟩,⟨⟨Z402,Z3892,Z402,Z402⟩,(R u21 Z1081 21),(R u101 Z1891 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z558,Z3975,Z558,Z558⟩,Z1256,Z2117,Z3351⟩,⟨⟨Z757,Z4069,Z757,Z757⟩,Z1545,Z2361,Z3560⟩⟩,⟨⟨⟨Z176,Z3769,Z176,Z176⟩,Z971,Z1785,Z2689⟩,⟨⟨(R u10 Z466 10),Z3918,(R u10 Z466 10),(R u10 Z466 10)⟩,Z1129,(R u37 Z1915 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4011,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,(R Z1367 u59 59),(R (R Z2220 u105 105) u123 123),Z3425⟩,⟨⟨Z786,Z4087,Z786,Z786⟩,(R u127 Z1583 127),Z2400,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3656,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z820,(R Z4115 u112 112),Z820,Z820⟩,(R Z1627 u28 28),Z2547⟩,⟨⟨Z293,Z3820,Z293,Z293⟩,Z1019,(R Z1840 u44 44),(R u120 Z2792 120)⟩,⟨⟨Z518,Z3941,Z518,Z518⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R u122 Z3201 122)⟩,⟨⟨(R u10 Z677 10),Z4037,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1501,(R u37 Z2284 37),Z3491⟩⟩,⟨⟨⟨Z113,Z3712,Z113,Z113⟩,⟨Z908,(R Z4135 u112 112),Z908,Z908⟩,(R u101 (R u65 Z1698 65) 101),Z2627⟩,⟨⟨(R Z349 u69 69),Z3862,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1057 21),(R u37 Z1873 37),(R u127 Z2852 127)⟩,⟨⟨Z539,Z3961,Z539,Z539⟩,Z1222,(R Z2035 u56 56),Z3321⟩,⟨⟨Z736,Z4055,Z736,Z736⟩,Z1527,Z2339,Z3522⟩⟩,⟨⟨⟨Z152,Z3753,Z152,Z152⟩,⟨Z944,Z4159,Z944,Z944⟩,Z1754,Z2662⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3901,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R u57 Z2926 57)⟩,⟨⟨(R u10 Z566 10),Z3981,(R u10 Z566 10),(R u10 Z566 10)⟩,(R u10 Z1305 10),(R (R Z2165 u74 74) u105 105),Z3382⟩,⟨⟨Z771,Z4073,Z771,Z771⟩,Z1553,Z2373,Z3569⟩⟩,⟨⟨⟨Z182,Z3776,Z182,Z182⟩,Z982,Z1796,Z2693⟩,⟨⟨(R u10 Z472 10),Z3923,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u21 Z1133 21),(R u101 Z1935 101),(R u122 Z3092 122)⟩,⟨⟨Z622,Z4019,Z622,Z622⟩,(R (R Z1392 u92 92) u123 123),Z2252,Z3434⟩,⟨⟨Z792,Z4091,Z792,Z792⟩,Z1587,Z2421,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z802,Z4099,Z802,Z802⟩,(R u127 Z1595 127),(R Z2430 u112 112)⟩,⟨⟨Z187,Z3786,Z187,Z187⟩,(R Z988 u81 81),Z1808,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u10 Z477 10),Z3928,(R u10 Z477 10),(R u10 Z477 10)⟩,(R u21 Z1144 21),Z1958,(R Z3129 u63 63)⟩,⟨⟨(R Z644 u5 5),Z4024,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1456 21),Z2263,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4121,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1653 u92 92),(R Z2565 u58 58)⟩,⟨⟨Z305,Z3825,Z305,Z305⟩,(R Z1037 u92 92),Z1846,Z2804⟩,⟨⟨Z524,Z3947,Z524,Z524⟩,Z1193,(R u101 Z1998 101),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u10 Z689 10),Z4042,(R u10 Z689 10),(R u10 Z689 10)⟩,Z1511,Z2299,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,Z4142,Z924,Z924⟩,Z1727,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z370,Z3871,Z370,Z370⟩,(R u85 Z1066 85),(R u37 Z1879 37),(R u120 Z2892 120)⟩,⟨⟨Z545,Z3967,Z545,Z545⟩,(R u120 Z1228 120),(R Z2059 u112 112),Z3327⟩,⟨⟨Z745,Z4060,Z745,Z745⟩,Z1537,Z2344,Z3543⟩⟩,⟨⟨⟨Z160,Z3758,Z160,Z160⟩,Z957,Z1770,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z420 1),Z3907,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z600,Z3993,Z600,Z600⟩,Z1353,(R (R Z2194 u44 44) u59 59),Z3395⟩,⟨⟨Z779,Z4080,Z779,Z779⟩,Z1561,Z2382,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z806,(R Z4105 u112 112),Z806,Z806⟩,(R u127 Z1599 127),(R u64 Z2445 64)⟩,⟨⟨(R Z270 u5 5),Z3810,(R Z270 u5 5),(R Z270 u5 5)⟩,Z995,Z1814,Z2753⟩,⟨⟨(R u10 Z481 10),Z3932,(R u10 Z481 10),(R u10 Z481 10)⟩,(R u85 Z1157 85),(R u37 Z1962 37),Z3166⟩,⟨⟨Z650,Z4028,Z650,Z650⟩,(R u21 Z1467 21),(R Z2270 u112 112),Z3462⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z897,Z4126,Z897,Z897⟩,(R (R Z1657 u92 92) u128 128),Z2594⟩,⟨⟨Z318,Z3840,Z318,Z318⟩,(R Z1041 u92 92),Z1862,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z530,(R Z3952 u112 112),Z530,Z530⟩,(R Z1206 u56 56),Z2016,(R u64 Z3277 64)⟩,⟨⟨(R Z718 u74 74),Z4047,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1517,(R (R Z2325 u105 105) u125 125),Z3509⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,Z4148,Z929,Z929⟩,Z1732,Z2649⟩,⟨⟨Z377,Z3881,Z377,Z377⟩,(R u21 Z1078 21),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z554,(R Z3972 u112 112),Z554,Z554⟩,(R u57 Z1245 57),(R u57 Z2076 57),Z3339⟩,⟨⟨Z749,Z4066,Z749,Z749⟩,Z1541,Z2348,Z3548⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,Z968,Z1775,(R u120 Z2684 120)⟩,⟨⟨(R u10 Z462 10),Z3913,(R u10 Z462 10),(R u10 Z462 10)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4001,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,(R (R Z1364 u28 28) u59 59),Z2214,Z3415⟩,⟨⟨Z783,Z4084,Z783,Z783⟩,(R Z1577 u63 63),Z2389,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3652,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z814,Z4111,Z814,Z814⟩,(R u64 Z1615 64),(R u57 Z2490 57)⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,(R Z1014 u28 28),Z1822,(R Z2777 u56 56)⟩,⟨⟨Z515,Z3937,Z515,Z515⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R u64 Z3173 64)⟩,⟨⟨(R Z666 u69 69),Z4034,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1487 85),(R Z2275 u112 112),Z3471⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z903,Z4131,Z903,Z903⟩,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59)⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,(R u21 Z1049 21),Z1868,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z534,Z3956,Z534,Z534⟩,(R u120 Z1217 120),Z2029,Z3317⟩,⟨⟨(R Z723 u74 74),Z4052,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1521,Z2333,Z3517⟩⟩,⟨⟨⟨Z149,Z3749,Z149,Z149⟩,⟨Z936,Z4156,Z936,Z936⟩,Z1750,Z2656⟩,⟨⟨Z403,Z3895,Z403,Z403⟩,(R u21 Z1082 21),(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨⟨Z559,Z3976,Z559,Z559⟩,Z1288,(R u10 Z2124 10),Z3352⟩,⟨⟨Z767,(R Z4070 u112 112),Z767,Z767⟩,Z1546,Z2362,Z3563⟩⟩,⟨⟨⟨Z177,Z3773,Z177,Z177⟩,Z972,Z1787,(R u120 Z2690 120)⟩,⟨⟨(R u10 Z469 10),Z3919,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u21 Z1130 21),(R u101 Z1932 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2221 u123 123),Z3427⟩,⟨⟨Z787,Z4088,Z787,Z787⟩,Z1584,(R Z2406 u63 63),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3658,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z825 u112 112),Z4116,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1634,Z2551⟩,⟨⟨(R Z295 u69 69),Z3821,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1027,(R Z1842 u44 44),(R u120 Z2793 120)⟩,⟨⟨Z519,Z3943,Z519,Z519⟩,Z1180,(R u101 Z1987 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u10 Z678 10),Z4038,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1503,(R u37 Z2285 37),Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z920,(R Z4136 u112 112),Z920,Z920⟩,Z1712,Z2630⟩,⟨⟨(R Z350 u69 69),Z3863,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1874 37),(R u120 Z2886 120)⟩,⟨⟨Z541,Z3963,Z541,Z541⟩,(R u120 Z1223 120),(R u120 Z2043 120),Z3322⟩,⟨⟨Z741,(R Z4056 u112 112),Z741,Z741⟩,Z1529,Z2340,Z3524⟩⟩,⟨⟨⟨Z155,Z3754,Z155,Z155⟩,⟨Z945,Z4165,Z945,Z945⟩,Z1756,Z2663⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3902,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1102,(R u101 Z1898 101),(R u57 Z2927 57)⟩,⟨⟨(R u10 Z567 10),Z3983,(R u10 Z567 10),(R u10 Z567 10)⟩,(R (R Z1310 u28 28) u58 58),Z2170,Z3384⟩,⟨⟨Z773,Z4074,Z773,Z773⟩,Z1554,Z2374,Z3570⟩⟩,⟨⟨⟨Z183,Z3780,Z183,Z183⟩,(R Z983 u81 81),Z1797,Z2697⟩,⟨⟨(R u10 Z473 10),Z3924,(R u10 Z473 10),(R u10 Z473 10)⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z631,Z4020,Z631,Z631⟩,(R (R Z1393 u89 89) u123 123),Z2253,Z3436⟩,⟨⟨Z795,Z4092,Z795,Z795⟩,(R u127 Z1588 127),(R u127 Z2424 127),Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
