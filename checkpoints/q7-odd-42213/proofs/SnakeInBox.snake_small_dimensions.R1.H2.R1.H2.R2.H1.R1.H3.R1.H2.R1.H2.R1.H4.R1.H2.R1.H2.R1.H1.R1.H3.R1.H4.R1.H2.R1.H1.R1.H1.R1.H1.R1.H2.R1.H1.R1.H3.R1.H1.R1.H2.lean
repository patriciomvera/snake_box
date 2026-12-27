import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2612671 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 6641602578041397330052) (lf 132505178595529) (lf 3244363)) (node (lf 7379382255801213173892) (lf 106114751783081) (lf 53332690001951) (lf 92369580261406)) (node (lf 117110136316053) (lf 106115557138589) (lf 7584210991) (lf 117659958689846)) (node (lf 120409073901723) (lf 56630687899719) (lf 3514795) (lf 16107110512))) (node (node (lf 4630683653) (lf 792726454291169416) (lf 14430150867) (lf 3318163)) (node (lf 96216999387271) (lf 12550840499) (lf 1004422578034032798) (lf 12215148598)) (node (lf 47832447000599) (lf 4362592311) (lf 2023603) (lf 14362001475)) (node (lf 720662262378037388) (lf 936859236700815496) (lf 3473689) (lf 720662262378037388))) (node (node (lf 11208302727) (lf 12684992677) (lf 1540282755446259734) (lf 3187075)) (node (lf 10134659219) (lf 170428463505430) (lf 15839543460) (lf 1335416)) (node (lf 100615985488019) (lf 1441187619047702576) (lf 16980598971) (lf 13422649416)) (node (lf 106113677910173) (lf 6241787981) (lf 3195179) (lf 106113677910173))) (node (node (lf 84122371432583) (lf 12819226791) (lf 53332555767885) (lf 109961363914776)) (node (lf 46732801155093) (lf 35738222026805) (lf 7583899689) (lf 100067638165556)) (node (lf 153933305774088) (lf 1859779) (lf 141304224686273) (lf 15772336214)) (node (lf 123708011454609) (lf 16040714439) (lf 3277117) (lf 123708011454609)))) (node (node (node (lf 1204359) (lf 88859811084653856798556166) (lf 132505178595473) (lf 3178833)) (node (lf 86321394720901) (lf 132503030849681) (lf 6376087639) (lf 13087522846)) (node (lf 117110136283269) (lf 139101174472861) (lf 132507191861423) (lf 12214796342)) (node (lf 33537050976269) (lf 118211393167559) (lf 3293453) (lf 33537050976269))) (node (node (lf 11074117765) (lf 96768365985928) (lf 14430134419) (lf 3473761)) (node (lf 10035389073414974177288) (lf 1482805) (lf 193520556818524) (lf 1597603)) (node (lf 84022336846697872777953286) (lf 4228341791) (lf 1859795) (lf 1597542)) (node (lf 846764701413179532) (lf 647245) (lf 3293467) (lf 846764701413179532))) (node (node (lf 13355901063) (lf 8707709976289488437388) (lf 1108007568553951382) (lf 3359103)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 7449927751) (lf 100066832859176)) (node (lf 118208171532423) (lf 106115557105825) (lf 141304224768189) (lf 138551887888456)) (node (lf 123705863954585) (lf 15906513101) (lf 3326251) (lf 123705863954585))) (node (node (lf 110511187370119) (lf 1450033) (lf 53332555702301) (lf 10201382936)) (node (lf 83418980840616371454885892) (lf 35738221977629) (lf 1958123) (lf 109963242962996)) (node (lf 84122707067016) (lf 117111747322053) (lf 141304157438144) (lf 15033221216)) (node (lf 1351843) (lf 1712209) (lf 3440961) (lf 1351843)))) (node (node (node (lf 1597587) (lf 100616656707719) (lf 132506252353741) (lf 3539285)) (node (lf 774704907479523460) (lf 132504104607917) (lf 123710025195679) (lf 123155906297886)) (node (lf 17044108140563) (lf 139100905906333) (lf 1153054011731837136) (lf 116561118134336)) (node (lf 10478020865789331144716) (lf 963883583311200390) (lf 3522833) (lf 10478020865789331144716))) (node (node (lf 13221798021) (lf 1532079) (lf 14295908500) (lf 3244399)) (node (lf 7674566190327676371080) (lf 103366241173668) (lf 123709957996704) (lf 14228414548)) (node (lf 100615582834835) (lf 106115691372719) (lf 991317) (lf 983107)) (node (lf 10551960982613777367054) (lf 1679555) (lf 3440925) (lf 10551960982613777367054))) (node (node (lf 40133852209159) (lf 7449485359) (lf 1794139) (lf 3539327)) (node (lf 46730922074131) (lf 1107989974220062870) (lf 8121098343) (lf 109962437656616)) (node (lf 7896026205551422750854) (lf 9445602264933595480224) (lf 140754468946108) (lf 14227955796)) (node (lf 88521223381137) (lf 5436465223) (lf 3375413) (lf 88521223381137))) (node (node (lf 110510650499205) (lf 35737416605737) (lf 105181121517887267174711324) (lf 109961632350236)) (node (lf 99516339626131) (lf 95509714816837451367415836) (lf 16175177933) (lf 12080431156)) (node (lf 32437673631771) (lf 117111478853765) (lf 3195139) (lf 876646)) (node (lf 1351717) (lf 53331750395977) (lf 3547567) (lf 1351717)))) (node (node (node (lf 2483101701) (lf 1384489) (lf 123709085524113) (lf 3539287)) (node (lf 25840603766799) (lf 132503030800529) (lf 122610245099679) (lf 11274616867)) (node (lf 30238650343447) (lf 35738356244535) (lf 1153054011597390000) (lf 12885884992)) (node (lf 103914654638235) (lf 12101424440460528091144) (lf 3277079) (lf 103914654638235))) (node (node (lf 2617434119) (lf 4094009381) (lf 1761367) (lf 3482023)) (node (lf 7674638256168252833928) (lf 103366241058964) (lf 140752589553824) (lf 1925283)) (node (lf 118208171548823) (lf 105015642808479) (lf 696373) (lf 116561655005256)) (node (lf 8191210140627843104918) (lf 1794243) (lf 3211559) (lf 8191210140627843104918))) (node (node (lf 22541666230281) (lf 11879702695) (lf 1126021967331868826) (lf 92369177608216)) (node (lf 29139004497941) (lf 12819341499) (lf 8121016361) (lf 11275124776)) (node (lf 1261021641035644936) (lf 581699) (lf 25636487230) (lf 138552693194836)) (node (lf 123708011454621) (lf 14966989007) (lf 3359031) (lf 123708011454621))) (node (node (lf 92919001391241) (lf 62126769446953) (lf 6510338139) (lf 131951865233436)) (node (lf 99516339658901) (lf 103916399665309) (lf 16980484301) (lf 105565330604086)) (node (lf 102815008792731) (lf 14295801989) (lf 3293443) (lf 16912449638)) (node (lf 12148088997) (lf 53331750363153) (lf 3424585) (lf 12148088997))))) (node (node (node (node (lf 1106053) (lf 1368103) (lf 114912858284177) (lf 3260747)) (node (lf 7379454313395251101828) (lf 132503030849705) (lf 6510338127) (lf 98966650126366)) (node (lf 99516339626117) (lf 139101174472885) (lf 7449927759) (lf 123157516910646)) (node (lf 837756402579759250) (lf 47833655336967) (lf 3547567) (lf 138554572243056))) (node (node (lf 10000343173) (lf 96768366002340) (lf 14698586323) (lf 3375457)) (node (lf 113809185431687) (lf 12148170899) (lf 1843297) (lf 12886237248)) (node (lf 47832446984211) (lf 4362592303) (lf 2056419) (lf 14362894422)) (node (lf 846764701413228692) (lf 110514207752328) (lf 3490073) (lf 846764701413228692))) (node (node (lf 13355786375) (lf 11611185293) (lf 1540282755446259734) (lf 3219847)) (node (lf 10403094675) (lf 170427993604118) (lf 15168209060) (lf 16912449571)) (node (lf 118208171532435) (lf 175926223028272) (lf 16846119099) (lf 15772221512)) (node (lf 123705863954589) (lf 5436448781) (lf 3244331) (lf 123705863954589))) (node (node (lf 92918464454791) (lf 11745419407) (lf 68725987057749) (lf 116558433779736)) (node (lf 29139004465157) (lf 35738222026781) (lf 8120770601) (lf 105565196386356)) (node (lf 720660063086346376) (lf 1613893) (lf 141304224555201) (lf 131955757547606)) (node (lf 7084274890716363292816) (lf 13893165199) (lf 3350935) (lf 7084274890716363292816)))) (node (node (node (lf 1335431) (lf 88859811120685952352403462) (lf 123709085556937) (lf 3375445)) (node (lf 95118293082253) (lf 106114751766697) (lf 6376054815) (lf 109961766567966)) (node (lf 6641530511650192507012) (lf 103915996946589) (lf 131407344681134) (lf 138550679928886)) (node (lf 51129237020685) (lf 113812943986823) (lf 3211535) (lf 51129237020685))) (node (node (lf 13221601413) (lf 385069) (lf 1744981) (lf 3490145)) (node (lf 10035389090457605750792) (lf 1387141674136010772) (lf 193520556818512) (lf 13422362659)) (node (lf 84023517438318590189256710) (lf 4228309023) (lf 1859763) (lf 876611)) (node (lf 1302559) (lf 745549) (lf 3326235) (lf 1302559))) (node (node (lf 13356032135) (lf 1433647) (lf 1108003719927611542) (lf 3383707)) (node (lf 1220629) (lf 1107989974220161190) (lf 7449927719) (lf 105564391079976)) (node (lf 118209782210711) (lf 869299194305052832) (lf 141304224653501) (lf 117661971955796)) (node (lf 106113677910161) (lf 15906480325) (lf 3178801) (lf 106113677910161))) (node (node (lf 110512261111943) (lf 35737416622121) (lf 68725987057693) (lf 131951596797976)) (node (lf 86321931657363) (lf 35738221912093) (lf 1925347) (lf 116560312827956)) (node (lf 87971199107208) (lf 13758963909) (lf 141303352131776) (lf 131956428636256)) (node (lf 1368227) (lf 53331750412361) (lf 3473729) (lf 1368227)))) (node (node (node (lf 873787397950718084) (lf 100617059360903) (lf 123709085556881) (lf 3359063)) (node (lf 918828891648401540) (lf 132503030833297) (lf 123710025162959) (lf 10604036126)) (node (lf 30238247673875) (lf 7084401006900703232156) (lf 1153054011731837104) (lf 117660629778496)) (node (lf 10478164980977407000588) (lf 1646665) (lf 3178773) (lf 10478164980977407000588))) (node (node (lf 7231862348606289805445) (lf 1053944579064430754) (lf 117112082825364) (lf 3285391)) (node (lf 7674638247921714299016) (lf 103366241173652) (lf 140752589668512) (lf 14362632278)) (node (lf 118207768879251) (lf 106115691372703) (lf 991285) (lf 1597560)) (node (lf 88521357615255) (lf 1794253) (lf 3522845) (lf 88521357615255))) (node (node (lf 13745036271621) (lf 7449468967) (lf 6376104027) (lf 116557896908816)) (node (lf 29139004465171) (lf 9076653868811560468630) (lf 7584145481) (lf 116559507521576)) (node (lf 1253401) (lf 1153027620231053472) (lf 139105000063164) (lf 15772319828)) (node (lf 106113677893785) (lf 7449747535) (lf 3391797) (lf 106113677893785))) (node (node (lf 92919001325701) (lf 35737416605713) (lf 105181121531399715324264476) (lf 116558702215196)) (node (lf 117108525670547) (lf 106115557187765) (lf 16175177901) (lf 131953475846196)) (node (lf 10404369013426366930962) (lf 13490495621) (lf 3227907) (lf 1925222)) (node (lf 99517413531813) (lf 62128917192781) (lf 3227973) (lf 99517413531813)))) (node (node (node (lf 4630585349) (lf 3288670247) (lf 132505178546321) (lf 3277149)) (node (lf 9961593105863934074886) (lf 132504104607889) (lf 122609976598687) (lf 11275624488)) (node (lf 47830836387863) (lf 4362592315) (lf 2056439) (lf 13422362691)) (node (lf 88521223348365) (lf 114912455614601) (lf 3375385) (lf 88521223348365))) (node (node (lf 4764917767) (lf 11879686309) (lf 188022797295686) (lf 3309941)) (node (lf 1204243) (lf 1499191) (lf 15906660549) (lf 16107044899)) (node (lf 100615582834823) (lf 1581121) (lf 1675407239156498484) (lf 117661166649416)) (node (lf 8191210140627843072142) (lf 1053962173398220994) (lf 3309863) (lf 8191210140627843072142))) (node (node (lf 40133852274697) (lf 12819243183) (lf 53332555817045) (lf 98966247473176)) (node (lf 46731190542357) (lf 12685107355) (lf 6912811049) (lf 131952670539816)) (node (lf 153933305790484) (lf 1614019) (lf 25636356158) (lf 123159664394326)) (node (lf 106113677861009) (lf 16040730831) (lf 3424567) (lf 106113677861009))) (node (node (lf 110511187435657) (lf 62125695639569) (lf 53332690034719) (lf 10469965852)) (node (lf 117108525703317) (lf 139100906021045) (lf 16980484269) (lf 12214362166)) (node (lf 120407194837147) (lf 7822338331541218279556) (lf 3326211) (lf 16108052592)) (node (lf 11342749829) (lf 62128917192721) (lf 3539273) (lf 11342749829))))) (node (node (node (node (lf 1335429) (lf 56628540153895) (lf 132506252353743) (lf 3293515)) (node (lf 1155085) (lf 106114751783057) (lf 53332689936415) (lf 100066161770526)) (node (lf 117108525670533) (lf 106115557073053) (lf 7449927727) (lf 12214648886)) (node (lf 981886983952621714) (lf 56630687948871) (lf 3383707) (lf 16912449656))) (node (node (lf 11074084997) (lf 92919873962120) (lf 14295916691) (lf 3408225)) (node (lf 96217938927759) (lf 12282388627) (lf 1585320401457348688) (lf 548899)) (node (lf 47832447049751) (lf 4362592287) (lf 2056403) (lf 15033172035)) (node (lf 846764701413228684) (lf 114362699792520) (lf 3522841) (lf 846764701413228684))) (node (node (lf 13355835527) (lf 15906218149) (lf 1108007568553951430) (lf 3391869)) (node (lf 10403111059) (lf 1396149973036613654) (lf 129757540286628) (lf 16912769148)) (node (lf 118209782145171) (lf 175926223011888) (lf 2072701) (lf 131954818023496)) (node (lf 88521357598865) (lf 6241755205) (lf 3260715) (lf 88521357598865))) (node (node (lf 110510650499207) (lf 16040452263) (lf 53332555767837) (lf 117657945423896)) (node (lf 46731190509573) (lf 68723839311931) (lf 909419) (lf 12080144436)) (node (lf 720660063086346376) (lf 46734143692805) (lf 141303419248833) (lf 14362280022)) (node (lf 8265006124671624773776) (lf 16040845519) (lf 3375425) (lf 8265006124671624773776)))) (node (node (node (lf 1597575) (lf 100617059377319) (lf 132505178579145) (lf 3391829)) (node (lf 112710479126669) (lf 132503030833321) (lf 105784551419033653416149022) (lf 116558836432926)) (node (lf 7822122132367603810436) (lf 139100905971885) (lf 1974385) (lf 12885450816)) (node (lf 51131384569877) (lf 118210990497927) (lf 3440913) (lf 51131384569877))) (node (node (lf 11074183301) (lf 10994736881380318609442) (lf 1531274456545656852) (lf 3514795)) (node (lf 10035389090457605734408) (lf 103915996995749) (lf 193520556802128) (lf 13423108168)) (node (lf 84023517546408279781031942) (lf 106115691405495) (lf 1728691) (lf 16107044931)) (node (lf 10551960965571011592206) (lf 12175328519692063703106) (lf 3375389) (lf 10551960965571011592206))) (node (node (lf 1122313) (lf 3288719399) (lf 1108007568553853078) (lf 3441023)) (node (lf 15944596496403) (lf 1107989974220161174) (lf 6912794663) (lf 11274838056)) (node (lf 118209782145159) (lf 1153027620231151792) (lf 140754468946156) (lf 123159530176596)) (node (lf 123705863954577) (lf 13758931085) (lf 3211569) (lf 123705863954577))) (node (node (lf 84122371432581) (lf 35737416622097) (lf 68725718491165) (lf 10201530392)) (node (lf 99516071190675) (lf 68723839311917) (lf 1941613) (lf 117659824472116)) (node (lf 87971199090824) (lf 112713432342661) (lf 3162371) (lf 15033368672)) (node (lf 1466531) (lf 62128917192783) (lf 3506497) (lf 1466531)))) (node (node (node (lf 1089541) (lf 783718705347707014) (lf 132505178579089) (lf 3424599)) (node (lf 918828892453707908) (lf 106114751733905) (lf 123710025162911) (lf 131951999451166)) (node (lf 47830433718291) (lf 9298023808194401632412) (lf 1085498367919390896) (lf 12885737536)) (node (lf 10478164998020038606868) (lf 44535120453641) (lf 3277077) (lf 10478164998020038606868))) (node (node (lf 1105927) (lf 1417261) (lf 117112082825364) (lf 3309935)) (node (lf 7674638256168252850316) (lf 99517749035156) (lf 1153045214564843680) (lf 835619)) (node (lf 87421443301511) (lf 106115691307167) (lf 1024085) (lf 16912449603)) (node (lf 122608365592727) (lf 1695939) (lf 3490079) (lf 122608365592727))) (node (node (lf 22541666164741) (lf 4228243471) (lf 6241869851) (lf 9664659472)) (node (lf 46731190509587) (lf 4228358203) (lf 7584145449) (lf 117659019165736)) (node (lf 13745439023113) (lf 1153027620096835744) (lf 140754468831420) (lf 131955623329876)) (node (lf 123705863938201) (lf 7449731143) (lf 3424565) (lf 123705863938201))) (node (node (lf 110511187370117) (lf 62126769446957) (lf 1826911) (lf 117658213859356)) (node (lf 117110136283283) (lf 106115557187741) (lf 139104396091597) (lf 12080578612)) (node (lf 10404369013426501148690) (lf 14295867589) (lf 3252619) (lf 16107044966)) (node (lf 11611218085) (lf 53331750395921) (lf 3227975) (lf 11611218085)))) (node (node (node (lf 1409392645) (lf 10920688686960707141640) (lf 132506252353681) (lf 3293533)) (node (lf 9961593105864873598982) (lf 8855234388183685070992) (lf 1008928926708973774) (lf 12080021539)) (node (lf 30238247673863) (lf 35738356211759) (lf 2023651) (lf 14227767363)) (node (lf 103914654638229) (lf 114362699792580) (lf 3408153) (lf 103914654638229))) (node (node (lf 9597689991) (lf 12685025453) (lf 188022797295638) (lf 3252619)) (node (lf 1543675923) (lf 1396149973036613654) (lf 15906414757) (lf 16107462768)) (node (lf 118207768879239) (lf 1441187619047702576) (lf 16577650871) (lf 123158724870216)) (node (lf 88521357631641) (lf 1679437) (lf 3506473) (lf 88521357631641))) (node (node (lf 40134926082057) (lf 11879702671) (lf 68725987057755) (lf 105563317338136)) (node (lf 29138736029701) (lf 9224227824150620029082) (lf 8121098313) (lf 11275272232)) (node (lf 1261021641035644936) (lf 1630403) (lf 210014103650366) (lf 14362132566)) (node (lf 123705863905425) (lf 14027448463) (lf 3506487) (lf 123705863905425))) (node (node (lf 110512261177481) (lf 62126769446929) (lf 53332690001999) (lf 138548935098396)) (node (lf 99516071190661) (lf 139100906021021) (lf 7584211047) (lf 109963377180726)) (node (lf 102815008776339) (lf 1630279) (lf 3350935) (lf 983147)) (node (lf 12148121765) (lf 101553901283135817486237712) (lf 3162443) (lf 12148121765))))) (node (node (node (node (lf 1597573) (lf 56628540137479) (lf 123709085573265) (lf 3342667)) (node (lf 9887797121270329483268) (lf 132504104607919) (lf 6510338079) (lf 10603749406)) (node (lf 117110136348821) (lf 139101174472877) (lf 110620845065368920025317422) (lf 131953610063926)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 3178761) (lf 1286173))) (node (node (lf 13221568645) (lf 96768366002312) (lf 14698602707) (lf 3440993)) (node (lf 113810124972175) (lf 12550824083) (lf 1585320401457348688) (lf 1335363)) (node (lf 47832446984199) (lf 4228341815) (lf 2056371) (lf 835651)) (node (lf 846763051944411276) (lf 114362699776136) (lf 3244315) (lf 846763051944411276))) (node (node (lf 11208417415) (lf 12684992653) (lf 999917328870719638) (lf 3416479)) (node (lf 14161207443) (lf 105015642742935) (lf 15839297700) (lf 98967321215016)) (node (lf 100615985488007) (lf 106115691421857) (lf 1711436585126035516) (lf 13422755912)) (node (lf 106113677910169) (lf 14027432133) (lf 3309867) (lf 106113677910169))) (node (node (lf 92919001325703) (lf 8781505959783715618958) (lf 68725987057741) (lf 123155503644696)) (node (lf 83418980732527781374738436) (lf 35738221977645) (lf 1941739) (lf 13087703092)) (node (lf 87971199107220) (lf 11953832472922519257092) (lf 141304157569248) (lf 138552827412566)) (node (lf 319523) (lf 8781650092566125265038) (lf 3408193) (lf 319523)))) (node (node (node (lf 1335443) (lf 96218610196615) (lf 114912724066449) (lf 3424597)) (node (lf 112710479093893) (lf 106114751766673) (lf 123710025195735) (lf 117658348077086)) (node (lf 1237015) (lf 139100905971869) (lf 141303419363505) (lf 109964048269376)) (node (lf 51131384569869) (lf 927851487757353094) (lf 3457297) (lf 51131384569869))) (node (node (lf 13221666949) (lf 1433773) (lf 14295908548) (lf 3539297)) (node (lf 6493974569610265067656) (lf 103915996881045) (lf 140752589668560) (lf 14227767331)) (node (lf 87421443301523) (lf 106115691405471) (lf 1024121) (lf 16107724912)) (node (lf 10551960982613777399830) (lf 1695949) (lf 3391773) (lf 10551960982613777399830))) (node (node (lf 22541666164743) (lf 4228259887) (lf 9076798001593970114710) (lf 3506559)) (node (lf 29138736029715) (lf 1107986125593821334) (lf 61029808136231) (lf 13087604776)) (node (lf 6715326495144419672198) (lf 1153027620231151776) (lf 1153060609606910140) (lf 14227914836)) (node (lf 123708011454623) (lf 1062963875027648652) (lf 3244337) (lf 123708011454623))) (node (node (lf 92918464454789) (lf 62126769446959) (lf 105181121531399715726983196) (lf 138548666662936)) (node (lf 117108257235091) (lf 68723839311901) (lf 16980517101) (lf 123157382692916)) (node (lf 17044376608787) (lf 14295834821) (lf 3187075) (lf 138553498501216)) (node (lf 1859747) (lf 53331750412305) (lf 3522881) (lf 1859747)))) (node (node (node (lf 1409359877) (lf 819750800901554310) (lf 132506252353737) (lf 3490135)) (node (lf 17043571204103) (lf 132504104607913) (lf 123710025097375) (lf 10604183582)) (node (lf 17044108140551) (lf 1564735) (lf 9445818464107209818288) (lf 131954281152576)) (node (lf 88521223397525) (lf 5436416009) (lf 3211543) (lf 88521223397525))) (node (node (lf 1543577607) (lf 3288703013) (lf 14295793812) (lf 3342703)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 1153045214564843680) (lf 1335398)) (node (lf 100615985504407) (lf 105015911309471) (lf 1024053) (lf 16913031292)) (node (lf 7010483411371519295630) (lf 1794255) (lf 3522847) (lf 7010483411371519295630))) (node (node (lf 40133852209157) (lf 7449600047) (lf 14967070875) (lf 10939990040)) (node (lf 15944596496389) (lf 4094124059) (lf 8121016393) (lf 123156577386536)) (node (lf 1261021641035644936) (lf 565315) (lf 25636487262) (lf 14228062292)) (node (lf 106113677893777) (lf 14027448519) (lf 3522869) (lf 106113677893777))) (node (node (lf 110512261111941) (lf 35737416572945) (lf 53332690034775) (lf 10469818396)) (node (lf 86321931657349) (lf 139101174472891) (lf 139104396091565) (lf 138550545711156)) (node (lf 87421711769747) (lf 117111747289221) (lf 3260675) (lf 983142)) (node (lf 99517145063557) (lf 62128917192777) (lf 3375433) (lf 99517145063557)))) (node (node (node (lf 2483134469) (lf 97318121808009) (lf 8855378520966094717072) (lf 3211615)) (node (lf 87420906365063) (lf 12282405043) (lf 1008928926708908190) (lf 12080930868)) (node (lf 47830433718279) (lf 35738356211743) (lf 2023635) (lf 14228676692)) (node (lf 6936696433977169445004) (lf 936859236700815496) (lf 3424537) (lf 6936696433977169445004))) (node (node (lf 10134560903) (lf 15906250925) (lf 188022327394326) (lf 3449251)) (node (lf 1812127763) (lf 170428463505446) (lf 15839543492) (lf 983075)) (node (lf 118209782161559) (lf 175926223028284) (lf 16980599003) (lf 13422608456)) (node (lf 88521357631633) (lf 5436448837) (lf 3162411) (lf 88521357631633))) (node (node (lf 79791760605864921497911300) (lf 16040468655) (lf 53332555816989) (lf 10201096216)) (node (lf 46730922074117) (lf 1548349) (lf 8121098281) (lf 138549740404776)) (node (lf 153933305790472) (lf 1728707) (lf 141304224686305) (lf 14362173526)) (node (lf 123708011454617) (lf 14966972615) (lf 3522871) (lf 123708011454617))) (node (node (lf 110512261243017) (lf 91882494582086001678942224) (lf 6510338135) (lf 10940039198)) (node (lf 117108257235077) (lf 106115557138605) (lf 7584211023) (lf 116560447045686)) (node (lf 120407194820755) (lf 47834058006599) (lf 3449251) (lf 1925240)) (node (lf 12148056197) (lf 123709085573321) (lf 3195211) (lf 12148056197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ea3c3c31f067d 0x134438347898702 0xb7c2a9478b8e0a 0xb2429082d08f1b) (w 0x167c31f86268593 0xb323c7c4a905a3 0xcac2ad4791853e 0x6ec02483e68f27)) (q (w 0x96c12f8185092e 0x184c22047958462 0x1e5e0af859b0b0a 0x120422047998902) (w 0x1e7632586128f37 0x166c3cfc64b0bb1 0x1e8e0ad87a18582 0x19123d2c4870f25))) (q (q (w 0x4840ad46458c8e 0x1ea627e85588f4f 0x14fc3d5c4ef0a99 0x65c06181828f5b) (w 0x1ebe3ce859a832f 0x19342ad47b1887a 0x10c23d9c6150afe 0x1ede2a687b58a4a)) (q (w 0x19223dcc1250581 0x4d400947bb8c96 0x1ecc21e47bd825e 0x1f06092848b0f7f) (w 0x111e223851f0899 0x10ca226c4930712 0x1e6a3e1c10906e2 0x19242ae479b8236)))) (q (q (q (w 0x13bc37b47c58b0a 0x13bc3ac47c78de6 0x146c2a647c98eaa 0x1f360e4816a8f97) (w 0x1f3e19783350465 0x1f461b781f9098d 0x10c22d7c6470b5d 0x1f142f247d38202)) (q (w 0x73c38c433d867a 0x179a3eac76d0d2e 0x190c2ff47d78c8e 0x1f6e32586228fb3) (w 0x1f7e25587dd8c92 0x17942c286490ab5 0x175631f85d48fc3 0x12fa3f1c6470c19))) (q (q (w 0x1f6c30947e589de 0x10ea253c4a70fb7 0x1f1431147e78fb6 0x18ae316862a8f8b) (w 0x1f7c2ad47e98bda 0xda61b4842e8fd7 0x156a3f6c38d088d 0x192c2f247ef8642)) (q (w 0x16142f283428c97 0x165c09446498c92 0x165e3cf85e48253 0x148415947f1857e) (w 0x1fd614582328fe7 0x12e23fbc3210685 0x40436347f9882e 0x40437447fb8da6))))) (q (q (q (q (w 0x4043ab47fd8e72 0x13bc2aa47ff8dea 0x1bcc08087549003 0x171c31086049007) (w 0xb3a402c22d075a 0xa8c15948078422 0x4a405c0f51013 0xc0c2a8480d871a)) (q (w 0x15fc307842c901f 0x64e23281930b62 0x15fe116857d0b91 0x10ea2e4c4210861) (w 0x844164460f86fa 0xc3c2a848118666 0x20562a082329027 0x157240bc47f0955))) (q (q (w 0x8ec119481989fa 0x174e32385d29037 0x191e36087330025 0xb22399c30f0565) (w 0xa7c399481d841a 0x207e324855c8e67 0x2032410c6490ab5 0x7ac112480d86ba)) (q (w 0x123c3f6482383d2 0x209e0ea8164904b 0xb3a414c4ef0a21 0x1162415c51f0a5a) (w 0x171c116482d8a7e 0x1614309843c8b8f 0x12ac418c623105f 0x74c07c816c9067)))) (q (q (q (w 0x19fc3448012906b 0x4e609c813d0266 0x1acc39187bd0d1d 0x14f416741398272) (w 0x7ac0f686a10cff 0x74c18483548d13 0x20de2cb833e8f7b 0x59241cc321067d)) (q (w 0xde4219483b80f6 0xaf62cb82bc907b 0x176441fc321057d 0x20dc15f48418b0a) (w 0x115c24e48378642 0x110c2c186189087 0x21042f248458bbe 0x211e1b784c29083))) (q (q (w 0x10ea424c47f0875 0xafc2ee85810c2e 0x18522c0c32108fe 0x212e32686158c7e) (w 0x10ea426c3250685 0x17e2427c5850c26 0x18fc2ed45f98c7e 0x214615f85db8c9a)) (q (w 0x18f42b948538ab6 0x8ca42ac0010b86 0x180242bc2fb061a 0xa7c15a48598c7a) (w 0x21760bd845890b7 0x8ca42fc4f9097d 0x156a17ec2fd0622 0x121c3f548618fba)))))) (q (q (q (q (q (w 0x15ea431c3250fd7 0x18b430b457b8afa 0x185e07888088afb 0x12a4404c7e9067d) (w 0x1f9e3f384a890cb 0x16923ccc11b0f31 0xfec25545a58b06 0x15d42b9800090cf)) (q (w 0x98412c834c8ae7 0x1e3e3c781608aeb 0x57a0dcc1790371 0x121c347486980b2) (w 0x15fc31b486b88fe 0x21be14f82b090db 0x175a2efc5830bbd 0x215411645838b06))) (q (q (w 0x21560fe886e8baf 0xeb22e1c5c30459 0xbcc11946018c02 0xc2c17c823290e3) (w 0x90612082b28617 0x6a2439c08b0491 0x17a41a148758112 0x21e616884ac90ef)) (q (w 0x13ec260487b82c2 0x21fe3f1859c90fb 0x15b62b7856d0001 0x10fa2b7c3330695) (w 0x220609087a70f5e 0x57a441c4650951 0x72c1a54885823a 0x167e31f859e910f)))) (q (q (q (w 0xc7c162463f8bd2 0x222e23f87e69113 0x1a12306c7d70c19 0xc6c43646858236) (w 0x155c2ad82570a0e 0x1f5e02b816084af 0x130a309c64b0c25 0x18fc0af464b86f2)) (q (w 0x1764161486d868a 0x5dc0d145858b0a 0x11043ed84aa8bb3 0x223e14980b4911b) (w 0x156a448c379086d 0x322449c325090e 0x225e079889582ee 0x10c23f4c7e90959))) (q (q (w 0xcac3e04899884a 0x226e0bd81a28f83 0x187a44ec4210891 0x21c230fc3ad0fb2) (w 0xaf41a147d985fe 0x21c624a84b0857b 0x156a44fc4210865 0xac2450c48b064a)) (q (w 0x8fc2a785270476 0x228e05280b68477 0x191a452c4fd0aad 0xc1411948a7828a) (w 0xb432342f585ea 0xa7c159886f0182 0x22a6020816a860b 0xbd2455c48b0f25))))) (q (q (q (q (w 0x22b61a983550662 0x1f3a457c40b0971 0x22c61a783550522 0x12da344c13f0d11) (w 0x175a459c4050926 0x5c40b780970132 0x59a04bc1af0362 0xae204cc16b0046)) (q (w 0x9641a9416f81f2 0x6c629382b282e3 0xcb419882910465 0x15422ebc34f06aa) (w 0xcb411948b58ac6 0x22e60bc82dc916f 0xae2425c84b0879 0x1cfa45dc023004a))) (q (q (w 0x1d6245ec4e309b2 0x153a45fc52f0a62 0x96c40d48c189de 0xacc15c82a11037) (w 0x40421948c386aa 0x231e29582b0918b 0x12e2464c52b0569 0x15ec00048cb8792)) (q (w 0x233629a87568af7 0x233e19881710595 0x6ea468c7c10d2d 0x27c05b48d3814a) (w 0x235e0ff82b491ab 0xa7c3c88261059d 0xcf627e833c91b3 0x146c2a088d90465)))) (q (q (q (w 0x90612082b491b7 0xcf624583250679 0xd042f7c5f10bdd 0x96416448dd8ca2) (w 0x122c42588a091bf 0x23861b784329097 0x238e0e787cf06a5 0x8ca344c2bb0d11)) (q (w 0xd4a472c30705ee 0x10ca46fc33111be 0x237445048e7804e 0x17c42db48dd864a) (w 0xeb442c85f28b6f 0xc94324436786ce 0x137c3a245f39142 0x148c262464989c6))) (q (q (w 0x139c2a748598a9a 0xd3c15988c30a4e 0xa8c0a848c38606 0x13a428548e9853e) (w 0xe461ae839089d3 0xdea1c7c35d071d 0x7ac10b437b86b6 0x8560f58214842f)) (q (w 0x206a100c1e90401 0x79c105450b83d2 0x79e0f382088417 0x141a104c359070d) (w 0x51c408438789ca 0x8ee186823a8a0f 0x212ec25d0f29 0x15c400045798af2))))))) (q (q (q (q (q (q (w 0x62bb80008ae3 0x8b22bbc5bf0459 0x171411645bf8b82 0x17062fe83ac845b) (w 0xeb22e2c5ff0759 0x18141d645fd8c06 0xeb630383ac8bff 0x163a29dc63b0a75)) (q (w 0x18b42d1458f8c72 0x16d631685b48b47 0x16422d9c5f10b65 0x19042bb45918be2) (w 0x170632085c08aef 0x16fa2b8c6430ae1 0x190c2e245bf8c86 0x17c631e85f48b8b))) (q (q (w 0x8b2000c6330001 0x18cc2fe422d8c66 0x162631085888beb 0x18722d4c6210b51) (w 0x18842bc45fd8c42 0x17fe31085fe8af3 0x4a2d5c5e30b55 0xd7c00943b5876a)) (q (w 0xd6e1ad801286bf 0x4a1aec35d0025 0xec4009436186c2 0xee61dc80128763) (w 0x4a2f1c6cf0025 0x1cdc00946038e3e 0x181e39780128c0b 0x4a30ec7230025)))) (q (q (q (w 0x1b9c00946218e52 0x4600883ba8027 0xeea316c6a90775 0x341dd4007800e) (w 0xeee35c862c801b 0x178a1b0c1ef06c1 0x1ac430145e38d36 0x181636286048c07)) (q (w 0x1872303c6bd0c0d 0x1adc310461d8d66 0x4e34f80128c43 0xe9a12ec00904b9) (w 0x191a316c41706de 0x1dfc003800d0022 0x105c1b983a68c67 0x4ec09886468c73))) (q (q (w 0x18f62ef82c08c77 0xcac3dc46418ca2 0x1aa615182b48c87 0x7dc15a46b783f2) (w 0x1b3e20284ae8d73 0x1f4c373c42506b5 0xa3c45b471f886e 0x1c8e1aa834f050a)) (q (w 0xa14394c33106a5 0xac2391c72311ca 0x21fc216472f805a 0x36c3cac1610e6f) (w 0x8fc40a481188ca 0x8ca40ac5550aa2 0x15ca147c28f050a 0x11e42ad481b8226))))) (q (q (q (q (w 0xfb41f983ac90ff 0x23ae2938552916f 0x582476c5250895 0x11ec25448ef81ae) (w 0x23c613c834488f7 0x14fc24c842710b9 0x10a40a180c891e7 0x23d607881770546)) (q (w 0x1b043bf828f0ca9 0x4b4000859891ef 0x23e63ee84a8825b 0x23ee22d847910fe) (w 0x12a247ec1130581 0x240622d88ff88f2 0x56a23dc45b08f5 0x1542481c0d10222))) (q (q (w 0x8b42f049058a82 0x42ca422d85e2 0x1084083843085e3 0x178622f88fe8b2b) (w 0x18ca47fc3cd0129 0x1124483c49b0932 0x242e06685789213 0x243604480710171)) (q (w 0x12b246ac06511a9 0xca42ad490f87e6 0x13c08b815e8653 0x206e08e881a9223) (w 0xb02489c0cb0869 0x1fb248ac1190656 0x235432347ed8292 0x52432348d5921a)))) (q (q (q (w 0x53445341438286 0x93c12885588293 0x229e2bb85ca849f 0xff61fe85c10c11) (w 0x3a22e0c29f0565 0x37c0b040e985e2 0xc0c2e042f180aa 0x173e2b985ce8c13)) (q (w 0x21ba48bc3eb0c01 0x158438349198606 0x11c2385c70b0df2 0x15cc30d80d1019a) (w 0x1c3248dc6010bea 0x247639a872d0ac2 0x247e15b85270aa1 0x13942ab49218606))) (q (q (w 0x248e18d855a89cb 0x120c25583d30aad 0x249618d833e87a7 0xd6a05ec0bd01d1) (w 0x1740b049278062 0x221602788849253 0x227a495c4870951 0x14f43c8492d86c6)) (q (w 0x24c60e08184925f 0xb4a493c1e9124d 0x102405a49338296 0x441ae4935814e) (w 0x24961728924926f 0x24e613582710b8d 0x44003800d0c39 0xcc41a647618ec2)))))) (q (q (q (q (q (w 0x23560df88d49277 0x52629e81490891 0x112a49ec0f511c1 0x24fe29e838d029a) (w 0xcfa4a0c5ef067d 0x248c40249438fc2 0x25163dd87ee9247 0x154a4a3c63f02c1)) (q (w 0x241c22349498a82 0x1e7c160494b8286 0x253e1a1894d8bca 0x18ca4a8c7a102bd) (w 0x1e924a9c401081a 0x15042a747a58bb6 0x23e647c855a92ab 0x153a4abc9470685))) (q (q (w 0x2566119885709ee 0x244448182f10ae5 0x244600689269207 0x1e7c4adc3210581) (w 0x11e42ff495d8b36 0x11e4300495f8906 0x177c15f49618906 0x259623584a892c7)) (q (w 0xa4614882870465 0x259e0f681e90561 0x25a60b082d10955 0x24da4b5c3010571) (w 0x181a49bc389071a 0x25b63bd8011001a 0x1f0a4b7c0f506b9 0x167c43b49718842)))) (q (q (q (w 0x19420d83a490ef 0xe94013839c92e7 0x253e190894e92eb 0x25de1928487103d) (w 0xaca219c0f50865 0x534223472f8e5e 0x1f742ab4979871a 0x25ee27e87dd8952)) (q (w 0x1f724bec09f015d 0x121c47c497f88ea 0x260e08c868e9303 0x261608c831f0581) (w 0xb0a453c8a704fd 0x170c2bc881b040e 0x9cc1a249878b8e 0x121624284aa9313))) (q (q (w 0x22224c5c20d0595 0xf841c748898232 0x263e1fc84aa931b 0x125c4c8c3ff096d) (w 0x26561ef83909327 0x265e03a80fd02d9 0x15324ccc5631185 0xa44394499b8abe)) (q (w 0x175e2eb82f711ca 0x104400680070105 0x135c36c4729883a 0xb3c0208168933b) (w 0x20c641884a8933f 0x5b22ebc5610bad 0x1a41af49a180da 0x269609a816a9347))))) (q (q (q (q (w 0x20624d3c061038a 0x1b424d4c325090e 0xfc0b649ab933a 0x137436d49ad82ce) (w 0x3dc0368162935f 0x5040a385e29363 0x26ce210844a8bc7 0x11024dac36f086d)) (q (w 0x11c10a49b78702 0x26e6090843c842b 0x10f408a811f0af5 0x108421749bb875a) (w 0x72c147834a937b 0x27061b7842e937f 0x270e437832d0a15 0x235a391c1e10e45))) (q (q (w 0x11dc41849c58206 0xbc218445d88ba 0x1cdc0ad49c7885e 0x56a39bc0db08ca) (w 0xc7c1a149c981b2 0x36c232842c9397 0x11fc19087b2939b 0x27460e484b2939f)) (q (w 0x1862441c47f1105 0x1204418463d8c7a 0x14cc39849d3824a 0x275e298871c93ab) (w 0x10da4ecc52f0e69 0x1b924edc10506e2 0x157c3d549dd8a66 0x278620e84b493bf)))) (q (q (q (w 0x7e415c49e38abe 0x212423f87b293cb 0x279e19087b386b2 0x27a636684d90e4d) (w 0x15424f5c2450401 0x135c39349ed8612 0x131c4f7c36f0e36 0x27ce27c855293e3)) (q (w 0x56a25bc407096d 0xf7c22547af8f5e 0xc7c47c49f58892 0x1ebe3d7844293ef) (w 0x27e62f387e31399 0xd0a4a6c94d067d 0xc843d449fb84ee 0x1114024844893fb))) (q (q (w 0x28061ba842e93ff 0x6bc2dac5b50bb9 0x261608c8985063e 0x57a501c4ef0981) (w 0xdbc25f4a0580b6 0x16061028580940f 0x22923f7c47f0fdd 0x40421b4a0988fe)) (q (w 0x227e1b7889e9417 0x1cc2506c42106d1 0x3ec2184a0f8a62 0x14cc3e986e49423) (w 0x284e298871d0842 0x1c6a508c4211421 0x1f3c1a54a1589ba 0x286620083a6942f)))))))) (q (q (q (q (q (q (q (w 0x1cc250dc5250aa1 0x27643984a139426 0x287e1848800943b 0x288628d852513fd) (w 0xb02511c1990aa1 0x15522dac1af0b6a 0x12543f648cb9196 0x289e1b5839e944b)) (q (w 0xa5c28c4a298816 0x1094021835e9457 0x27044238025073a 0x1c6c20b862d06de) (w 0x18b64eb86a709c6 0x7e426084ef13b1 0x26d2316c62d0d9a 0x266c4ec46a78202))) (q (q (w 0x14c438e842f0976 0x12ee31685230a52 0x3b415184290191 0x209400640c98266) (w 0x9841a9462d889a 0x13bc4aa46cd8446 0x18e603a8638904b 0x4f41c68a290c59)) (q (w 0x1a9c38e462d80d2 0x109447049558a62 0x26f4440872093af 0xdbc21b83590196) (w 0x197c4ecc5310e3a 0x20b24aac6fb12aa 0x1374396482d891e 0x27744aa871b0976)))) (q (q (q (w 0x25564ff835c8977 0x190e09288450c85 0x211621785250a99 0x1cc2514c3c70792) (w 0xc842ac44bb8976 0x28be3ef855c945b 0x28c620a808d0171 0x229a519c30f1001)) (q (w 0x27c2352c72b0d4a 0x1cd427789e903f2 0x283c38e87310a5e 0x1c6a395c73113ba) (w 0x1cac39684dd13b2 0x144a38dc7310df6 0x3fc41e472b8a12 0x1cd624084a88e5b))) (q (q (w 0x1c7448e86a71429 0x1a1c0e38531069e 0x1c3418b832b0606 0x275437289e70f66) (w 0x151438d865f0df6 0x1cc425d8725143a 0x1a1e08085c88977 0x197a353c36f1379)) (q (w 0x12ec390871b1426 0x1bee21384488977 0x13a2386c529097d 0x27ac25f471b84be) (w 0x275a390c5290986 0x1a40b5472581de 0x1b92453c13b0f67 0x14c4299871d1416))))) (q (q (q (q (w 0x4ec4cf46e58e62 0x267e2af8800923b 0x127a4eac1010569 0x14f444e49d78766) (w 0x1b944f7873093b3 0x7e407682b48dcb 0x1b94507871c93bb 0x1c7612182008dcb)) (q (w 0x216a4f3c17d05b9 0x4430149e983f2 0x27ae3a9800d000e 0x27be0fc82a10561) (w 0x25223fac2810fe9 0x20b24a4c23305fa 0x102c006482d884e 0x13743ba49f187fe))) (q (q (w 0x1c4b64a0b89ae 0x11fc21e477b8ef6 0x17742be843c92db 0x1ee63dc8a0f824a) (w 0x235a450c7bb1141 0xe043cc4a1381fa 0xcc44c54a1580ba 0x16413b89569317)) (q (w 0x2dc0cd80b292af 0x66e09f844a8167 0x201a35cc1090d71 0x7e448c4807829a) (w 0x7dc0118224943b 0x1b0e29786c283ef 0x212a51ac25b0445 0x136435a4a378236)))) (q (q (q (w 0x17c62f886309473 0x582318c4ef0d85 0x135c35a46c380b2 0x28f629682b49477) (w 0x1ad635d84d10d69 0xd3a35dc1fd10f9 0x1f443574a3f838e 0x14c431886990d56)) (q (w 0x1ad435f8a391476 0x176c2ac46318d7e 0x1aae1e5837a8d33 0x24f2357c3f90959) (w 0x71c50b46b5884a 0x24f617989ee8fa3 0x243a35fc5330d7d 0x11fc252490f88c2))) (q (q (w 0x28e60ed8352942f 0xcfa51dc3d90971 0xf042384a41864a 0x29161f484aa9487) (w 0x291e27a84110a31 0x18c631886bf0d39 0x201a32fc6e50cbd 0xedc12e469d8a7a)) (q (w 0x1afe080871e84bb 0x2672372c4050e51 0xa04366471f89c6 0x1c8e2b187228d9b) (w 0x1b92394c2a313b9 0x1f432a46e5882e 0x1ac32348078dba 0x7cc48c499d8dba)))))) (q (q (q (q (q (w 0x116c23083ac93bb 0x18c406b890a9493 0x244600889109217 0x6c618781b11025) (w 0x204a4d5c8bd1355 0xf2c2aa4a4b8a7e 0x1ec63d8815a949b 0x18c413f86a50b9d)) (q (w 0x1a9608a843c8b9f 0x25ba21fc381087d 0x3f44d0496f8212 0x4cc07681669343) (w 0x29460ef816c949f 0x1dba3edc7db0881 0x14bc3b6476f8a5e 0xad4296843094a7))) (q (q (w 0x12ca52ac10103f2 0x104425a4a3b9476 0x1f7e3ef88a494af 0xb0415f80390255) (w 0x1ade07a86b68257 0x2966023804b088d 0x296e01f8043088d 0xb1619581250589)) (q (w 0x1a52ec4890aad 0x1532203c413080e 0x14a421a4a5f89f6 0x12ac1e084a894c3) (w 0x95e318825694c7 0x15b204bc631012d 0x18c4000456d8c62 0x15c631885708003)))) (q (q (q (w 0x15ca2bdc6310af5 0x18c42bc45738c62 0x171e31885c68af3 0x170a2bfc6310afd) (w 0x18c42bb45c38c62 0x16fe31885be8aef 0x248a096c6310259 0x18c440249238c62)) (q (w 0x24e63188938900b 0x240a116c6310459 0x18c448d49038c62 0x3a631880e89237) (w 0x206a05ec6310179 0x18c44c3481b8c62 0x18c631889ba930f 0x290c2fac5f50c35))) (q (q (w 0x25064a086508c37 0x161a449c3251126 0xeb202fc05f0ada 0xc6449c45878af6) (w 0x11224ddc33f068a 0x10a6214853d028a 0x2762521c1df0971 0x15c409449d9827e)) (q (w 0x299608d87b08253 0x11de23e84770c01 0x1e1a533c251070d 0x165e18f82c10b2e) (w 0xdc421b8023073d 0x1e1e084843486e3 0x1dfa0cfc093033d 0x3040b64a698a62))))) (q (q (q (q (w 0x81415f4a6b82d6 0x29be3dd87a894db 0x139e27584e7140d 0xb2a0aec5a502b9) (w 0x85614f8791042a 0x5b2275c0ff14a1 0xbc1bd4a0781fe 0x22a602388a894e3)) (q (w 0x30e01780c306b9 0x11024a7c121129d 0x271a539c47f139e 0x139c3a14a758842) (w 0xb9c2bf44e789ae 0x1e743c4474385c2 0xb94176880494ef 0x29e608d879685cb))) (q (q (w 0x1f7a53dc5210561 0x15723efc47f07ee 0x11fc09083210c82 0x29fe3ce843e94fb) (w 0x11fc53984cf10a5 0x29ce090832114fa 0x285a53ec1f10555 0x22142bc4a1787ee)) (q (w 0x2a0e4a383449503 0x56a022c045071d 0x52c44e4a858226 0x140c2ab4a878a7a) (w 0x50444b4a898906 0x173244bc425054a 0x9fc02b80510ae2 0x45408f857a8b9b)))) (q (q (q (w 0x22963dd88a49517 0x12b24dcc79d1371 0x16fc2dc4a8d88c2 0xc6c2e345b983ce) (w 0x4144484a8f8646 0x2a4e1f68a489523 0x609580010b31 0x1dca095c79d12d9)) (q (w 0x1dfc534875309ce 0x16662bc8a8e89cf 0x1d4e21d83d50aad 0x182448c802d0219) (w 0x1dfe2af8a328ee7 0x1462519c179036d 0x3e43994a6989de 0xc0c2b183548e67))) (q (q (w 0x236e27388da952b 0xcb419881eb0465 0x2a5e27382cd059e 0x156a54cc1df1529) (w 0xb542ad4a9b864e 0x2a7e27784c6953b 0x2162550c2550139 0x13bc40082df14fa)) (q (w 0x1314014871c94fb 0x21e04381908e3b 0x8ca551c523097d 0x139c3e7423389ce) (w 0xbf627382fc8f9f 0x1f62185c4e70615 0x139c17a47d989ce 0x22b627388ac85eb))))))) (q (q (q (q (q (q (w 0x142a458c4e71161 0x139c471450b89ce 0x239627388e491c7 0x1a42bc4e710ad) (w 0x139c40a400789ce 0xa3e273828e902b 0x42006c4e70019 0x139c4ac401189ce)) (q (w 0x1b9627386e492b3 0x175a148c4e70521 0x139c49b45d789ce 0x18b6273862c926f) (w 0x1c8a4dfc4e7137d 0x139c4e1472389ce 0x1fd627387f49387 0x25224f8c4e713e1))) (q (q (w 0x139c203494989ce 0x1f4627387d0880f 0x171a273c4e71221 0x7844f04911863a) (w 0x2a96087816693c3 0x2a9e0fa84f3098d 0x1fd2554c93d0fe9 0x2aae1aa834f065a)) (q (w 0x171a019c0890065 0x892556c2e105ce 0x1e40b64aaf841e 0xa0c14682329563) (w 0x2ad608d89c89567 0x68c04581790465 0x21ba55bc2fd0352 0xcdc1194ab983f2)))) (q (q (q (w 0xc3c4f243378672 0xcb619682329577 0x298c54583d10759 0x11fc06f84ab1202) (w 0x2464362435986b2 0x1fd41144abd83d2 0x1f3a55fc1f9127a 0x28fc1aa828b8516)) (q (w 0x2b063fa88e2947f 0xcb2561c30705ee 0x37c2bd432d8662 0x14042ac4ac581a2) (w 0x207619c881c8a03 0x8ca563c07f0f99 0x2a8a0dcc3370372 0xd42551c7ab09de))) (q (q (w 0xa0417a43518522 0x59a17acaab115a 0x191a456c1370392 0x19b2555c1470282) (w 0x10ea564c67b01b6 0x15f4315843d06b2 0xa7c4c587d886b3 0x267406082c88877)) (q (w 0x7dc111822504b6 0x8340fc89e90432 0x1e143a38ab910ae 0x7d443e41f78d82) (w 0x4bc09a86469317 0x19b40e489971597 0x274c34b4acd8e8e 0x2b4620e84b8959f))))) (q (q (q (q (w 0x2b1e3a38acd158d 0x2b1a566c4970c65 0x142428b4ac782a6 0x2b5623f883095a7) (w 0x10f256bc0670c8d 0x19ea4e7c47f139e 0x273a56cc4651026 0x2dc32a4adb8242)) (q (w 0x2b7e020864695bb 0x8ca0b7c30f02dd 0x21f41194ae189f6 0x1a5c092884a95c7) (w 0x27bc4638ae29097 0x894114825910ae 0x2b960fc807f15c7 0xd6c119899d155d))) (q (q (w 0x130c43e82a3005e 0x27bc15c88c70562 0x21f60fc86c10432 0xc2e07c830b0571) (w 0x208e0fc882315c5 0x1aaa0aec15d0c31 0x1aae26184c1005e 0x27be28e8521056a)) (q (w 0x11f41f683851119 0x2abe29886f4870b 0xd0a43bc87702bd 0x76417a4ae384de) (w 0x1a8e55e86a285eb 0xd82573c0ed0c8d 0x208c501807300ce 0x1dda411c1f90e52)))) (q (q (q (w 0x131a574c7470702 0x1aaa575c4f106d6 0x10fa4f2c9e5118e 0xdcc263443f8c7a) (w 0x1474261463d83f6 0x2bbe12c821695db 0x18ca578c3fb0959 0x9f45414af3880a)) (q (w 0x23443844a8380b6 0x2bde20884b895eb 0x6824a3c947067d 0x7ac11141a182f6) (w 0x9f41a141eb83d2 0x158c23f876c95f3 0xe943a34afb8e32 0x1341be83e9072a))) (q (q (w 0x18940b088490956 0x182c3f185a50f3a 0x122c34b460b8c22 0x1db445787468c23) (w 0x264c248863295fb 0xc6618c89109327 0x24463b689d10cd9 0x27464ef85231405)) (q (w 0x1d1c4888afd1325 0x24463b6866d0392 0xd3a4c9c48b14c9 0x73c56183550516) (w 0x205612d88148517 0x2a541a7823b0f9d 0x219c16886c2952b 0x5760ae843c9587)))))) (q (q (q (q (q (w 0x240402783ed1235 0x57c41884ab121e 0x188c30c85a501be 0x2bf623f843d0f3a) (w 0x153c1a684f70f9d 0x2bfe29c86f48a9f 0x230a580c4650cf5 0x2b3a461c1d301f2)) (q (w 0xd3c1aa823b0f9e 0x10f2567c3030d82 0x195409283f9094e 0x2b3c0e381db0d2e) (w 0x230c33d846508fe 0x14c43bb44a78d82 0x2b3e09286969187 0x2c0e1b981ff0985))) (q (q (w 0x1462582c01b0859 0xa441b584e70802 0x139e26084bf0a7e 0x2c1e0f481ef1405) (w 0x1c0a584c6490da1 0x148c27347038f82 0x139e27788c1104a 0x2c2e36c84df0ee9)) (q (w 0x1e02586c91111a1 0x2c3e36084d509ce 0x2c4636e8ae515fd 0x1b0433688c3161e) (w 0x13545884b138e8e 0x1d1c58985610f02 0x2c46461866d0d82 0x2c42345c4e70d15)))) (q (q (q (w 0x4dc46f4b118a62 0xc0c57f4b13838e 0x2c462988b11162b 0x7f4253832d0e11) (w 0xd3454c82b10eda 0x209446082910a4e 0x49421f44a78d82 0xc5c3e787090d2e)) (q (w 0x2a641a7823b1386 0x1e043ef876d03be 0x14e437a86c1094e 0x2c543368b111186) (w 0x1e043ef876c894f 0x230c25385610ac6 0x1efa253c5311622 0x100c46a47bf88fe))) (q (q (w 0x5ec0bb808d0c66 0x2bf24e1c1a30352 0x32c30487090242 0x2a66398877d0a8a) (w 0xc5c38481210f7d 0x1b0447b89bf0ade 0x4322b7c6550396 0x1cbc159817902fa)) (q (w 0x150419782a105ba 0x299456186970ade 0x5f654c81530856 0x1b7429c887d0de9) (w 0x21f436e42dd961e 0x2bec2538aff02fa 0x158c3b685610f02 0x5f63a3877705ba))))) (q (q (q (q (w 0x5f216ec41714d1 0x2c1c35e417d962a 0xd422b7c4df094f 0x14c40be43518f9e) (w 0x1cbe2988afe82fb 0xa423dfc4db0eed 0x1efc0be487d904a 0x26fe0fc89e491ef)) (q (w 0x10ac1c9872f0606 0x5f647b86dd02fa 0x5f247bc4d30eed 0xdac42f417d8a62) (w 0x5f4298871890bf 0x279627b823282fb 0xb12451c2891145 0x154a162c48b141e))) (q (q (w 0x96428a4a0f8a7e 0x2a661c0858094d3 0x12aa57dc3370375 0x92c40243ef87de) (w 0x2b862a08ae0960f 0x1662587c4f90a99 0x17bc13c834305e2 0x13c0ae45998b4a)) (q (w 0x176c40c415d823e 0x2a2c54945db94da 0x56c17884a90956 0x17a42f6859f0c56) (w 0x13e027815e9033 0x8e410e84d50415 0x15e419185bb151e 0x47c0aa8343068a)))) (q (q (q (w 0x37c57e85ed0b7a 0x15141ac894f01a2 0x82e23f817d04f2 0x155211cc05d12d1) (w 0x253e17e855115c2 0x2ab211cc3f70471 0x2341e74a9384de 0x2b8627c836b081e)) (q (w 0x61207bc0f710e9 0xac47f418588ae 0x1ae614f86b890eb 0x291a47fc29f1425) (w 0x157c16e4a138abe 0x4a632f812885bb 0x28fa1abc35706cd 0x6fc4e14367838e))) (q (q (w 0x95e27282569387 0xa2a272c30f0c2d 0xdf41ce428b8ac6 0x3e43f94a3f86c6) (w 0x1e843d347f3861e 0x15542a089e48f43 0x279617e87a78aa2 0x185632686151091)) (q (w 0x582326c1f91405 0x149c1694a4780b6 0x12445664afd8a36 0x2c462918552959b) (w 0x28fe2168a3f1115 0x8cc57e826514d1 0x148c2a086bb066e 0xc3c50789530aa6))))))))) (q (q (q (q (q (q (q (q (w 0x9962778aff0d82 0x106c2d286c30ca9 0x11944418a3f0c5e 0x1c2430582650cf6) (w 0x9964c9869708fe 0x1e74305c7890eed 0x1d1c02e81610b36 0x18ba132c47f04ca)) (q (w 0x166644182eb0b32 0x2bf43bb8ad912f5 0x5e446a823304b2 0x100c05381b702ee) (w 0x6fc3608ae10c66 0x8e43a342599496 0x19ec116823504b2 0xc5c16a83230b32))) (q (q (w 0x20641a183450caa 0x1e042b582791586 0x1a5c087811504ca 0x19b44c9815d0f62) (w 0xcec398877d0a8a 0x11fc3848aff0552 0x1e020aec17d0eda 0x14743bb84fd0fca)) (q (w 0x156c1b183170f22 0x43c3f187bb085a 0x1f7441886250c46 0x1ccc33d84651106) (w 0x7da11ac47f15fe 0x1b7457f85450726 0xc3c580888a8473 0x8e457f8ab915d2)))) (q (q (q (w 0x1db411a815d0dba 0x148c35d415d8e12 0x215c41288c10466 0x13bc288825f046b) (w 0x2bfc360841705ba 0x1b7211cc15d0abe 0x8e43a382598f7e 0x9960fc89d08473)) (q (w 0x230415881fd11b5 0x99411c42d5853e 0x1dda0aec15d15fe 0x9963c0823989aa) (w 0xe4c0fb86dd02ba 0x7de57f87090a8a 0x6e619b88d30371 0x10645708acd0961))) (q (q (w 0x144647b8780885b 0x5760fb874702ba 0x22b404c88a715cd 0x1dda04cc1370392) (w 0x1e820fbc81f09fa 0x5f433681210642 0x17c41c3459982ba 0x1aee10287768be3)) (q (w 0x2b9436e832110a6 0x5742cc86c115fe 0x2c323c4c17d08fe 0xe4c3c4876d0abe) (w 0x1e260ae859902a6 0x17943dd87a90eed 0x9e43d0c3210686 0x1b7440cc7810f53))))) (q (q (q (q (w 0x16643c486c115ca 0x5760be815d15fe 0x1e042cc882304b1 0x23dc0ae874715fe) (w 0x166a0aec15d0e8e 0x81441b42598b0a 0x166602c88768b0b 0x9c4116ca9d0459)) (q (w 0x1e261a1833f04d6 0x15e410189390439 0x43c0aa811f05a6 0x55428d855282ab) (w 0x12ac28183fc82ab 0x1694311855710d2 0x18643ce845b08c2 0x55423f843d1062))) (q (q (w 0x34406f83930eee 0xa7c18d83170b7a 0x193c3c483210e12 0x11fc06d83590bda) (w 0x13bc07086f50a8a 0x5740be820b0f02 0x292206dc77d0e62 0x12ac2548a8b07d6)) (q (w 0x1e742d2862302be 0x1d1c02e860b0c32 0xc3c15c81f101b6 0x2b2406f80e10dea) (w 0x1df40ae80cb0cda 0x36e23f86dd0e62 0xc9419489390681 0x1eec01d81290af2)))) (q (q (q (w 0x188c44588310bde 0x220c23282df0c5e 0x19ec15980e501aa 0x32c15d8733053e) (w 0x11fc398877d02ba 0x157206ac15302fa 0x8142c084c910a2 0x1c2423f83210eee)) (q (w 0x1dda06ac0d502fa 0x35457f40e59532 0x35636e876d01b6 0x36e1fd87e915f1) (w 0x2b32094c3210bb5 0x72425c84b30822 0x70c56684b482ab 0x3840d886f48417))) (q (q (w 0x574065866d1592 0x8764b186188363 0x5560d8815501a9 0x554169c4e10f01) (w 0x1b7406a84a31222 0x277a0aac1b102a6 0x23fc120863b11b6 0xb12120c6c1053e)) (q (w 0x1ddc1208709040a 0x1b7406a815d0196 0x2bfc0aa86970362 0xb7c19e87768363) (w 0x1f04384829f0566 0x5f40d8878104f2 0x1a5c36e815d0196 0x24a0aacaff02aa)))))) (q (q (q (q (q (w 0x84c2168afd13e6 0xc3c3608aab066e 0x97431940938386 0x166432a8ae11386) (w 0x24c38483210242 0x5e4323823313e2 0x68c0d4817b02ee 0xc3c13c86c10386)) (q (w 0xd0c309843c8127 0x5e608d848b064a 0x24c0bdc4e10e8d 0x7f40ff81790d2e) (w 0x19b4564830f0572 0x1c6413c815d0196 0x157c3c086dd0ac6 0x24e57f80d502aa))) (q (q (w 0x9e404c87a10e11 0x158c0bd86dd0e32 0x5542af87810dba 0x24e0498aff01aa) (w 0x1a5c245832503ed 0x158c38c82790126 0x5542af87810dba 0x32c55d409381aa)) (q (w 0x26657f809302ba 0x26456488230125 0x1d1a06acaff02ba 0x3543c088f715ca) (w 0x57457f80991592 0x1da2049c6c10126 0x1b6a04cc6d709b2 0x2c2206ac4d109b2)))) (q (q (q (w 0x1a6a0aac649135e 0x1244259415d8ade 0x24e298809282f3 0x5f628e852b0599) (w 0x8ca0d1c18108b1 0x1bc20d8c857120a 0xb2a0fbc6f309a2 0x152c0d8820d146a)) (q (w 0x130c2638aed03de 0x2ae4186829f03f2 0x1d14268873e8363 0x97608a87b08483) (w 0x4a162c4251129 0x18ca0a0c1470282 0x3cc44c41478846 0x169431788168653))) (q (q (w 0xb421b433d82c2 0x1bc2016c3790c96 0x14cc37143598a66 0xe561ca8848885b) (w 0xd0a248c5330cb5 0x2a3c25ac33f1526 0x22408281a889c3 0x6ec1ec80b68113)) (q (w 0x14cc377454b814e 0xd3c40a83548adf 0x16f622a88b68b03 0x166a12dc25b0465) (w 0x2a3a095c15b0256 0xbac2e345db84ea 0x176c1a245c785c6 0x8ac55645db867e))))) (q (q (q (q (w 0x42a115c4e10bb6 0x10dc292842513da 0x13861b785631382 0x191a2ecc0f30bb1) (w 0x8dc1a245db81e6 0x26e211bc2e70556 0x25740ad460b88fe 0x19260e689e28c27)) (q (w 0xeec006801106b5 0x1d5a34dc37906ea 0xe0c3cb46d78a66 0x7642c0438380a2) (w 0x2b42c8862e8db7 0x13e08f804e8dc7 0x29121c1c11f0705 0x108c42e46ef8c46))) (q (q (w 0x2bcc10546f38a7e 0xc242b186da8f13 0x1a1609086848db7 0x197c2b6859301cd) (w 0x6fc55b4017802e 0x12ac2f0891681cf 0x14cc3c0456d94c6 0x2c604f80b08b27)) (q (w 0x2ba32fc07315ad 0x158c2c040af8142 0x1ee619587b88f43 0x10ba3f4c5330c8d) (w 0x441dd835f06b6 0x1eb4208800d000e 0x20562af84b91476 0x15542a084f706a1)))) (q (q (q (w 0x1b5c37543518aa2 0xdbc38688e089ef 0x108c21746d789de 0x205e12c815a8e1b) (w 0x145a40fc0d914c9 0xa5c1a6485187b2 0x21de40f866c90bb 0x166a441ca770c45)) (q (w 0x7041a8488b94ee 0x6dc42181ba86a3 0xac20dbc0a50a96 0x1f3c293854b83e6) (w 0xc0c14b885d0a9e 0x195402d87468a9f 0xd7c08584349087 0xeec0088007001a))) (q (q (w 0x1a6a42ec4f90d36 0x22563d58aa30a7e 0x10ba469c1df1029 0xa4456948db8a4a) (w 0x1e9a148c2f711ca 0x1cac11947a791ca 0x148c2a0898b1566 0x1cac47248f789de)) (q (w 0xc0c158472b852e 0x190a482c1e903da 0x23dc44a46438916 0x2be03080ae9223) (w 0x77c51d43b98772 0x9065058240922f 0x203c0fc85270561 0xffc257495d8606))))))) (q (q (q (q (q (q (w 0x25ee060810a92c7 0x51e4e08963028d 0x3bc14280af06b5 0x10c44e388e510ea) (w 0x1c342a88a5f13da 0x107c319853f0846 0x77c48b84b91452 0x21dc33d40af8d82)) (q (w 0x69e49881a690eb 0x211243bc20d11c9 0xd7a422c69b10ba 0x2c3c00689318776) (w 0x10bc1948a910a4a 0x175a422c69b108a 0xa1c47245d783be 0xd4618483509317))) (q (q (w 0x12b24d7c5c71375 0x270e1f889bb88d2 0xc74135c26b0685 0x35c54549af935e) (w 0x17c410449e38d86 0x2124267825307aa 0xc84093855d057e 0x2622104c47f12da)) (q (w 0x94e1fe880505d6 0x1e7c3ce87bb0411 0x9ae191826a8413 0xabe42c82af0869) (w 0xf56157836f1355 0x1eac29284ef0d8e 0x1bc2267c5331002 0xf54267853309b2)))) (q (q (q (w 0x13bc3d588010a4a 0x133e144823287ab 0x28e22f8c1010dad 0x2c2a142c32d050a) (w 0xf561ea880581aa 0x1a7a42cc8db0aa1 0x9d418c48db92ce 0x18c24b3c345067e)) (q (w 0x26ea1cac39511de 0x17d423843f387e6 0x25b44f183fc88e3 0x12ac1e98395075a) (w 0xe5623f85e114c6 0x23ba2fac06102c5 0x1eec1e9463180aa 0x1eec2cf839491df))) (q (q (w 0x94c2f285e90f3a 0x9dc410831b0646 0x11fc2f084ab07fa 0xe1c545863684a7) (w 0x9ac3188557087a 0x17bc2d2879d0f76 0x11fc129862f0c46 0xf4430a425389b2)) (q (w 0xe1e23f84ab07a6 0x188c3ce87bb0ea5 0xd121c3c47f070e 0x95c1cac2eb04e2) (w 0x188c2f787bb09b2 0xea423f8a630c5e 0x1b2c2b0880484af 0x158438a43a987aa))))) (q (q (q (q (w 0xf541d484d91616 0x1b5c29987fa8753 0xf46049871f0da2 0x26ac26c85f106b1) (w 0x5f21e8c80507a2 0x29cc36485e3066e 0x12fc0ff81fd0db2 0x1c7c368836f153e)) (q (w 0x28dc29986810d8e 0xf440ae83a90cb2 0xe1c129415d89de 0x19a433b877104ae) (w 0x57427184d90e4e 0x57628683d10752 0x41408383110401 0x12fc2918a610aa6))) (q (q (w 0x5744d5836f153e 0x128c1ea856b09de 0x22da0aec3a90676 0x94e25584a908be) (w 0x259c2e3831d15c5 0x158451542578bfe 0xdbc03f83a68623 0x144c1ed8894863b)) (q (w 0xc462b082970622 0x27221c3c52910bd 0x33c2bd43a98242 0x15842a743d181ba) (w 0xe861b783a087ab 0x155e03580770c0d 0x1ba4273872b1129 0x13442a2869f0f8e)))) (q (q (q (w 0x574299856109ae 0x7de29981f68bc7 0x178e21683590bc6 0x17c638384dd0df9) (w 0xf1e1e483c7097d 0x11fc10486ef0639 0x57429986e10dd2 0x124426b84d10bc6)) (q (w 0x29cc370420986b2 0xd6410485e30a66 0x197418188c68413 0xd6641181f90c9a) (w 0x1984248c36f153d 0x135c0ae882303f2 0x11fc3dc868a8bc7 0x1c3c18183d50ac2))) (q (q (w 0x7e42538a9f06de 0x139a1eac50d02ba 0x1be438586fd0606 0x14342a283d50d42) (w 0x8242f18a7309ae 0x1bf40fc84908bc7 0x8240ae84d70bc6 0x8241ac815c8923)) (q (w 0x12ac1cb83d486b3 0x182c2cd862302be 0xd64382812108fe 0x19a21acc4910412) (w 0x1244104815d1046 0xf5456d870487ab 0x19aa1acc49106b2 0x56a1eac66909a2)))))) (q (q (q (q (q (w 0x4844dc859b1226 0x14a457283d508fe 0x9041b7884703de 0xd643c5815d03f2) (w 0xe1c1b442098412 0xe8c1eb8391001a 0xdbc03f831d0e1a 0x1c5426b870e86b3)) (q (w 0xda4277831086d3 0xb2c43b84e68623 0x14342538561065a 0x12fc28e852b085a) (w 0xc441b78aa70362 0xc46104815d09de 0xe1e21280f50861 0x1ba21eac00706bd))) (q (q (w 0x1982216c6f109ae 0x10b2248c66909ae 0x5040be45e38a66 0x196c51b8683066e) (w 0x18f455384bf0a66 0x10e42f1836f06b2 0x129c27783110412 0x88a0a0c15d0a1a)) (q (w 0xbec42b8ab3041a 0x129c0a081f91572 0x506286820902ba 0x9041b781b103ed) (w 0x5060a0820902ba 0x27044d540998132 0x13bc04c899b0a4a 0x57648585c68133)))) (q (q (q (w 0x5f61d380430739 0x264585809901a9 0x356482869e8133 0x1434253891113bd) (w 0x14a442341b18abe 0x7e42b741f79382 0x1dac39e836f153e 0x8260a084d109ae)) (q (w 0x181c188c9f1074d 0x1c3421281fb0aae 0x9041b789c103ee 0x26410481b109a2) (w 0x188403583108413 0x7dc386842503f6 0x6c4120836f1382 0x50404c82090ed2))) (q (q (w 0x242c3eb85788133 0x6c61e585528283 0x172a104c5610e31 0x235a13fc27f0aee) (w 0x108422243118212 0xf2e34d89bc86b3 0x1d042abc4d70ee1 0x1df429887510d4e)) (q (w 0x9840b8456f8ebe 0xb6c0cc818282e3 0x1544062c1b3018a 0x289458186468367) (w 0xedc3d6841e8aef 0xc4a2e3c9c10766 0x14742a88a5f0aee 0x6cc0bf81810df6))))) (q (q (q (q (w 0x73c0e1853f105a 0x108c2e3417f8966 0x107a189c7570303 0x1d940bf857793be) (w 0xecc1db83130126 0x12cc0e684af0a7e 0xecc1db857682ff 0x13443a745c78a7e)) (q (w 0x171a2f1c7550b97 0x182e25784b3039a 0x182c20b85e302fd 0x14c40bf460b895e) (w 0x12bc0e681810c16 0x65c0b4417f8966 0x111c1cd855105b6 0x5fc29f882d0366))) (q (q (w 0xe3a0d9c4b3095e 0x3140c184470012 0x20b2062c55105b6 0x60e29f84b31446) (w 0x3121cdc0c51059 0x5fc259853f076e 0x1d94062c183105a 0x2bfa0c1c5310126)) (q (w 0x15440cc81e3101e 0x60c20c8765105a 0x5fc25784b30a7e 0x1d920c1c5310126) (w 0x60c29880930366 0x6641cd87648333 0x24c298818303aa 0x5fc259853f076e)))) (q (q (q (w 0xedc0ee85768307 0x12bc259853f0766 0x1c4404c87128333 0x116417d81968367) (w 0x26421184310dda 0x28dc3a541e38a7e 0x15440f1868d0cc6 0x171c0f081b30a7e)) (q (w 0x12cc257817f0332 0x3162998183018a 0x10c422c82db032d 0x15443ab853f0846) (w 0x5fc259853f018a 0x178c18940c58306 0x31420b84190302 0x1bb2062c183095e))) (q (q (w 0x123c062417f8a66 0x1bb20c0c563018b 0x1d920c1c6eb0126 0x14cc0c141978a66) (w 0x65c37641998132 0x158c29f8181101e 0x19b440f86f4832f 0x203c33d86970916)) (q (w 0x77c0e785630a7e 0x203c0cb8199032e 0x6ce2b1853f0302 0x78e04c80930c05) (w 0x1a5a16dc0930ead 0x5e423a86f510ea 0x65c0d9880f0966 0x5e60a9853f0ac6)))))))) (q (q (q (q (q (q (q (w 0x19b4189828511c9 0xc1c0d984b90d82 0x158c0cb80930aa2 0x2ba0bcc1790a7e) (w 0x158c336875711a6 0x65c0cc8178815f 0x158c29f8181101e 0x5e62b1853f13da)) (q (w 0x60637580990de9 0x6040cbc53305b5 0x7f4196834e8333 0x21720d9c9190606) (w 0x6644f6854d1476 0xa162b181790366 0x149c28d88cf11c9 0x134c3c042db8ac6))) (q (q (w 0x267c189c7770e8e 0x149404c89c105b6 0x158c0d98181032e 0x2643604197850a) (w 0x12f442c41b38d62 0x158c48c83030aaa 0xb6e1ef8370850b 0x158c0a384e107fe)) (q (w 0xe043cb4147875e 0x1ddc0a3874700b6 0x5e42b18285108a 0x46c24580990cda) (w 0x2643ea866d0caa 0x65c0f0833b0946 0x14cc0c041478366 0x6060a38757143a)))) (q (q (q (w 0x1d3a0ccc1470331 0x30416a875509aa 0x66430487730606 0x7640a381810da6) (w 0x51e2b181b3032e 0x15d4165851b1169 0xcb41a6887d053a 0xa7c181856303fa)) (q (w 0x151455e87231232 0x65e1c484448303 0x108453a810b0861 0x293451d83ba8333) (w 0x26f40cc830903b2 0x158c00786b30d62 0xa1624989628367 0x211214ec18109ed))) (q (q (w 0x108453a81490926 0x10a44aa42d58eca 0x29d4422849306b2 0xb521acc53d0842) (w 0x158c0bc835902fe 0x5e40c081b3053a 0x28740bf429d828e 0x287416a81b306b2)) (q (w 0xa740a381790ac6 0x1dcc0a28a9682ff 0x13dc0d9c29f13ba 0x1d2c358853d05ea) (w 0x158c0a3829d02fe 0x1cbc29e81b2828f 0x51c215856305ea 0x1a7c29986c082ff))))) (q (q (q (q (w 0xcec2a2817f0d46 0x6ce1f0851682ff 0x1d9214ec5310cd9 0x51c16ac0930a62) (w 0x124c0cb417f82fe 0x51c0c08afe832f 0x25d41af417f82fe 0xe240cb89790852)) (q (w 0x606249853d07fe 0x5fa0cbc4931321 0x1aca0a3c1470a62 0x24c358417f8d12) (w 0x14f40cd42f58d66 0x10bc4f580930ec2 0x1c1ad835d06be 0x22bc51d83bb0022))) (q (q (w 0x77c0bc8563114e 0x4fc250419b828e 0x232c4728b1311be 0x12cc51d84b9083e) (w 0x66c0ef81790ac6 0x5e60a387230bae 0x51c0bc868905e9 0x5e404c817e85eb)) (q (w 0x54c17a842b015e 0x4a057c19b028e 0x341c740138a72 0x14c4384414787ae) (w 0xeec1ad89bc82f3 0x101c4f5800d0022 0x28a420f417f8826 0x123c0bf84f7102a)))) (q (q (q (w 0x1cbc52184b31476 0x16020bfc1df0ac6 0x5fc154830311b6 0x1d5a0bfc56303be) (w 0xbd6299819b8a72 0xd66217853113d5 0xeec1af863306b6 0xdc6003800d0022)) (q (w 0x5fc0cb80c5115e 0x53a0bfc56303be 0x3141ac439b892a 0xd6c1da86330ac6) (w 0x321acc563018a 0x3141ac83b7850a 0x73c0a743598ac6 0x2c1dd8197089a))) (q (q (w 0xd641db835e829f 0x3140bf80af029e 0xfc513414f8ac6 0x23b21acc38d0816) (w 0xf862a683b78a36 0xd641c6856309f2 0x7a4490801286b3 0x4341ac83b10c06)) (q (w 0x53c50688af03b2 0x44003817f0ac6 0x1572009c563018a 0x5820a7c48309fe) (w 0x18bc2d280df160a 0xd6a1acc6250fc6 0x25321d8c14d028a 0x15ac2aa44078642)))))) (q (q (q (q (q (w 0xc1e18387ce8827 0x11362a082f713cd 0x12860ff88c90c95 0x12f61ae835f0889) (w 0x166a270c2e91125 0x13de06c815b14fe 0x153604980990e99 0xa7c21d854b0659)) (q (w 0x2aa4110454b925e 0x1bb404c81828abb 0x7ae14b81ea8307 0x1b122bac5310d61) (w 0x187c24645778a5e 0x14cc4ea869e891b 0x3c0f481ed0c06 0x1b04298800b000a))) (q (q (w 0x7a442341ed8cae 0x257c54741ef83de 0x1426e86468b8f 0x17922ebc00b001e) (w 0x14bc323460994de 0xc9e19385588c17 0x18742eb86a70d59 0x3c002864703c6)) (q (w 0x1432385750016 0x191c2bb800b001e 0x78e0058005001e 0x12ca2bac4d10c41) (w 0x9f41a24577891e 0x106620c88708baf 0x37e06880df0af1 0xd522adc6410ab5)))) (q (q (q (w 0x191a285c34f0a16 0x10ec55c45758aea 0x187e08a805e8c2b 0x27fa310c49313fd) (w 0x14d43c24637891e 0x19ba320c0930c7b 0x148c0d8464d8a5e 0x4cc39683608363)) (q (w 0x14a428e844913fe 0x19c039861c8caf 0x15c606785708cb3 0xaca058c0650161) (w 0x12b22a4c5270a92 0x1bea233c3f108ce 0xfac446465b8932 0xe40af465d88fa))) (q (q (w 0x14f42a5403980a2 0x10ce21284328a97 0x1a6a330c48f0df5 0x3ec21b46698932) (w 0x10c401386e68d03 0x75434089ad02da 0x24dc1c48006804f 0x1a261ba84368d07)) (q (w 0x2b42345c27d11b9 0x9dc2f9469f83ba 0x1a864a285e48be7 0x291a351c93509d1) (w 0x42a356c3f910f2 0x14bc37b46c58006 0x19a624d86688d8f 0x21f20c1c1830d8d))))) (q (q (q (q (w 0x10b2363c28711ca 0x32c218442d8d4e 0x15c02885728d93 0x2a400e81608d97) (w 0x1584363401d80a6 0x1b1e24384aa8153 0x275a03ac0751345 0x23c1e746d1875e)) (q (w 0x15843d3408f86da 0x120c1f584a486db 0x2561238094894b 0x10d2123c32b145d) (w 0x3ce1b7842501e6 0x23e236bc0ff11cd 0x20f236cc4870656 0x3ec41346e18842))) (q (q (w 0x10b621686f48dcf 0x1162362c0090d89 0x15b2061c42f0186 0xc844fd445992c2) (w 0xac1e6837a8dd3 0xf3606e857086f7 0x304011803f0c05 0xb6411e825a8183)) (q (w 0xb66297875884b7 0x28ca058c40f0161 0x15c60df828f065e 0x19d2301c71d079d) (w 0x15ca33ac66501b2 0x11ba08bc111022e 0x1e121d5c4730756 0x14bc466446f8a62)))) (q (q (q (w 0x1bb6297876688e7 0x192e261864b06b5 0x7fc303c5750c0d 0x78c35e464b8c96) (w 0x1bbe29787828d7b 0xada378c5310f01 0x2152186c1fd061a 0x1d52196c32d0fb2)) (q (w 0x14c436946f78a62 0x1bee29887108df3 0x3c607881030c0d 0x19921bdc37b0989) (w 0x12fa385c6630126 0xb4c3a347158d36 0x5560aa86dd0e3b 0x1d9238fc5370f09))) (q (q (w 0xed2391c7570126 0x1a321dac0ef01fe 0x158c54a47278f82 0x582395c1cf0606) (w 0xecc24e472d81b2 0x13c2b943b3875e 0x4d42fa449d8c62 0xacc1518574826b)) (q (w 0x129a2fac2b903fe 0x14c432041e383c6 0x7ae0f586bc894f 0x3da320c495150d) (w 0x42425040f783a2 0x1136197844c8943 0x106231bc4270c6d 0x14f44994419839a))))))) (q (q (q (q (q (q (w 0xcb6198832c8e5f 0x23da198c56109cd 0x15841a841e383c6 0x6e60df81b886a3) (w 0x1972148c5610521 0x9dc2cc437f86fe 0xabe157855489cf 0x1de21e0c3c10c35)) (q (w 0x1c122ccc74909ae 0x1de230dc6fd09ae 0x1fe232ec78309a2 0xbb44c446fd83be) (w 0x19c426b867685db 0x19de00386068ce3 0x1d063a784d90da5 0x2b12123c487048d))) (q (q (w 0x5840af8749823a 0x1d4e1f88a8c8ea3 0x1442bd8ac51509 0xae23a8c75100ae) (w 0x234058475f81fa 0xc844a08a2c8163 0x24c04c874e8ec3 0x1114205838e8ee3)) (q (w 0x146c1d784af1442 0x1f84520438f8a4a 0x2643694773864a 0xc8421f46d38dbe) (w 0x1e0e0ee8ab0887f 0x27023c5c27d0fed 0x17bc37447a78846 0x169431788ee8f73)))) (q (q (q (w 0x38453247c78b36 0x1f8603f8abe8faf 0x1fee2378a550eb1 0x1b7e36f84d90ef1) (w 0x15cc2bd847704a5 0x108c3e940e981d2 0x1e143fd86de88ef 0x1b5c0128a3c8ae7)) (q (w 0x71409a457b8202 0x1b5e2378758826b 0x19fa36fc13d0f65 0x1743c7467f853e) (w 0xdde1bb84368f1f 0x2602267c293099d 0x1ee432847b3864a 0x1f6c39a47b98fde))) (q (q (w 0x1d441d647358902 0x1f6e045888e8ea3 0x12aa3fdc9030c01 0x10b40c1480587d6) (w 0x60e37a8aaf0dd6 0x85a216c11b0881 0xf8c02242178082 0xf8e298874a808b)) (q (w 0x110615180ed0565 0x1bae18185611001 0x60a37ac55f1051 0x24f40c147d98fb2) (w 0x208e18181829043 0x188631b86210019 0x18de08c832b0f45 0x12ba413c4650eb1))))) (q (q (q (q (w 0x13d41e748298abe 0x1a44d24415882a 0x4be097860680d3 0x2a41aa406980d2) (w 0x1e9448a43558606 0x2834142877a8f4b 0x1dea416c563018a 0x65e06281971196)) (q (w 0x20f604c80930ea9 0x181a259c1d90965 0x21564cb8a4f0dbe 0x1bba42ec9ad0c0d) (w 0x21c63c0885f907a 0x1bbc1818563032d 0x164c0c188710ec6 0x1d8a0cbc7810e8a))) (q (q (w 0xe2c1ce430390be 0x1d8c41686ee90bf 0x1bdc0e786950f82 0x65e3c08745032e) (w 0x2152377c3030f01 0x28343bd482d838e 0x181c3f6849b0932 0x60c1c3818312e2)) (q (w 0x1d142c986ef0dee 0x1e94335477b8f02 0x1a543a286ef10aa 0x60c0cb876b0ef6) (w 0x14c440147ed8b26 0x1d5423288f890ab 0xcac2438855113e 0x19ac0e986790f02)))) (q (q (q (w 0x1a543f6876b0f4a 0x164c0cb86ef0ef6 0x25c437b41978e8a 0x24bc0a681450c0e) (w 0x1e0418186bd065a 0x65c38387450306 0x60a0cbc7810a66 0x51430343038a66)) (q (w 0x14c43314593829a 0x10401f82c88cd7 0x1d16298874e8ddf 0x19ba3bdc9590305) (w 0x11ac339466f8ae6 0x14c43a6467388c6 0x21563b8875c8fdb 0x12a22a6c54d0eb5))) (q (q (w 0xca42ba47c58f8a 0x1a9424e457593b6 0x9e07d80268d4b 0xada438c4870f1d) (w 0x25aa43ac2a301ea 0x59a43bc183020e 0x1eec516412f825e 0x21f60e581ba90f3)) (q (w 0xc0452788bb10b9 0x20d60e9883501f2 0x60a0d3c1a70351 0x268409741a98566) (w 0x260a097c1c5134e 0x27c41ea42b38242 0x24c21eac40b07fe 0x3433b488f800e)))))) (q (q (q (q (q (w 0x229e0908ad48cef 0x27233bc0110ced 0x13fc51748af8b16 0x161e487858689ff) (w 0x22d638880930e25 0x1792447c00d111d 0x2184363487990f2 0x19da363c4870656)) (q (w 0xb44578440b8816 0x3d435442d18d86 0x14fc06184308d53 0x28bc2de87c48187) (w 0x29040d782d70afe 0x9bc13a85ef0b6e 0x121c4d489770ca2 0x68a137c4fd064a))) (q (q (w 0x60a0d1c4270932 0xbfc15842758602 0xcbc45c442783fa 0x91a180c3010542) (w 0x14bc36e424789fa 0x14bc29886d2865f 0x1d241d644998daa 0xd4c4c5834e8b7b)) (q (w 0x1b4c35386d4869f 0xcbe36e842b065e 0x60a369c6f90db9 0x41c0c145958b2a) (w 0x1be62088828820f 0x60a23ec47d1009 0xa8c0c140f981f2 0xdde07f83768547)))) (q (q (q (w 0x14cc0c1854f0e4d 0x153e04986b10ac2 0x2acc41282fb0605 0x29cc2a6855f05ba) (w 0x153c45a43038872 0x13443a087550606 0x24c35884390e9e 0x153e06c82368607)) (q (w 0x60a0f9c1f30305 0xad40c142b18562 0x1d063c88182856b 0x60a179c2f30305) (w 0x4040c142ff85fe 0xade15b81828203 0x42a15cc2b90305 0x40c0c1410b8552))) (q (q (w 0x3b607681828207 0x60a07ac0f50305 0x4240c140fd81fa 0xa7e14f81828213) (w 0x60a156c2ad0305 0xbe40c142a18542 0xbee17d818285f3 0x60a0fcc1f90305)) (q (w 0x7fc0c141fd83fa 0x806154820083ff 0x60a187c30f0305 0x204c0c147498fa6) (w 0x1f4e43781828f23 0x60a409c85b0305 0x23140c148299176 0x8ee11d818290b7))))) (q (q (q (q (w 0x60a42bc8570305 0x23640c14305860a 0x21be463818290c3 0x60a45ac8c90305) (w 0x1afc0c148b991ea 0x22ee47481828d7f 0x60a462c92f0305 0x17040c148c79232)) (q (w 0x1ad635a81828b83 0x60a3e1c7c30305 0x265c0c148c9923e 0x203e4078182919f) (w 0x60a064c0c90305 0x1a1c0c148d3938a 0x1c8615487208d0f 0x60a46bc9710305))) (q (q (w 0x1ca40c148d993d2 0x1dfe3bf81828e53 0x60a46dca550305 0x1adc0c148df949e) (w 0x239e4b781828d6f 0x60a35cc6b90305 0x1e1c0c14215842a 0x23a653d81828f0f)) (q (w 0x60a476c8ff0305 0x10ec0c147338e66 0x23be55f81828877 0x60a47acac70305) (w 0x2ae40c146178c2e 0x23e64cc818291ef 0x60a185c30b0305 0x5bc0c148ff93de)))) (q (q (q (w 0x24164df818282df 0x60a3f9c7f30305 0x2c0c0c144e589ca 0x24464ae81829217) (w 0x2112157c2af0305 0x8d40c148458552 0x12862508182846b 0x60a2aec55d0305)) (q (w 0xaa44bd454b8a96 0x66615481989227 0x60a1c3c3870305 0x10cc0c145498a92) (w 0x202e40581828867 0x60a196c32d0305 0x18540c1472b8e56 0x192e32581828c2b))) (q (q (w 0x60a301c2a90c05 0x3c40c1430d861a 0xaa615486c481e3 0x60a2fac5f50305) (w 0x11dc0c143118622 0x19fe33f818288ef 0x60a2b9c5730305 0x1d7c0c146c5947a)) (q (w 0x15ee2bd81828ebf 0x60a337c66f0305 0x20b40c1435586aa 0x1bae3758182905b) (w 0x60a43ac8750305 0x1f840c144418882 0x20d641a81828fc3 0x60a097c12f0305)))))))))) (q (q (q (q (q (q (w 0x109c0c146a98d52 0x60e1808182884f 0x1d92180c7270e95 0x16c396491595ea) (w 0x232c51d86768e5b 0xffc20548cb8ac6 0xa8417c82b687ff 0x192c29488e085f3)) (q (w 0xe741d3804311ce 0x22d4261439d8866 0x117c2ff853a8817 0x25943f3847d1386) (w 0xe0421587310efa 0x117e3b6879d0c46 0x11f61f483fb15b9 0xfec23e85710ca9))) (q (q (w 0x1d1a23ec1c10d82 0x276c2ed453b9252 0x176e0ef88ce8ae3 0x1a92325c0ff1121) (w 0x17942f4879d0b3e 0x178453189228d4b 0x16943e387bb0c5e 0x1f1e13583950b36)) (q (w 0x127212ec0cd04b9 0x1cc43be86a50f8e 0x14cc38f449d84ba 0x65e0cb87168d4b) (w 0x114e23684530919 0xb62236c1c314ad 0x208c0d4448d8606 0x208c35883308e2f)))) (q (q (q (w 0x172e2e587568d63 0x298c30047c78eaa 0x24e049846e8fcf 0x26f44fa86610d35) (w 0x148415a446f8842 0x224629b80928cc3 0x84c18288230c79 0x185410a88c50596)) (q (w 0x1d9429e86c1065a 0x84e384829f094e 0xa7c34e83050a95 0x85629e86c10876) (w 0x10ee1b584f1097d 0x25320b2c13d02c9 0x1bac376454b85d2 0x1d9438984df0ec6))) (q (q (w 0x1d9230ac8db0daa 0xc1c458469d8a5e 0x5ba183c561069e 0x1fc4374416f83f2) (w 0x1ba642086e8869f 0x1bb618780f90351 0xb12389c3790f0d 0x138c39d42c58546)) (q (w 0x40436288e10ec7 0x13643ae47878eca 0x1b1438947f18eca 0x4e40b4471383f2) (w 0x1b5439486590e26 0x1d7209cc1010fe2 0x22d4423873b09ae 0x19663b2810103f2))))) (q (q (q (q (w 0x1c4e32c87870da9 0x196436a84e30ec9 0x24742cb87008cb3 0x187236ac169021e) (w 0x147c03a86d503fe 0x196439d872511c2 0x1acc16f8713055a 0x4e609c86150202)) (q (w 0x4e40d4852d0e91 0x4e63b283e30202 0xe7c1c583b51369 0xdbc39281ef00ea) (w 0x1240808168855b 0xe7c21082ad0722 0x1c940f7807506de 0x180c27c86a48717))) (q (q (w 0xc74156888f0716 0x1c94211852906de 0xf241eb888e855b 0x14a41b784bf0746) (w 0x1c940f780750846 0x42a03ac9c1055a 0x10dc2948425005a 0xb603a836f085e)) (q (w 0x10ec0358a190019 0x14a4211872106be 0x7bc2178a910652 0x217a016c02d06de) (w 0x10ba006c00d0802 0xb421981ef06be 0x10340be42ad86de 0x14a43e1400d801a)))) (q (q (q (w 0x34156417d9216 0x36016817d06de 0xb634282b30e01 0x361b7870d0019) (w 0x5f62128423111d 0x23ba156c54d0edd 0x3d432342b380d6 0x96218ec8d90d72)) (q (w 0xcf21afc15b0406 0x9640ab433d87f6 0x1c243bb8121040a 0xfc020899d059e) (w 0x1d9428f852d0196 0x10bc21b85751522 0x1e041b780f30d4e 0x1d4336804d001a))) (q (q (w 0x8e419e880682af 0x55c33d80d9009a 0x1d4336800d0f02 0xb7c090886c8473) (w 0x9f44ce88750e12 0x1ac03b81f9063a 0x343c086dd100e 0x96602680750cda)) (q (w 0x1b0c056818b15e1 0x17b42cf858f0c56 0xfec13c85e90bd6 0x6243718af08317) (w 0x2b20c4c3fb031a 0xb442d0818f0b1e 0x62c2eb818902c2 0x3a20c4c27907f6)))))) (q (q (q (q (q (w 0x18c40b0804f07e6 0x17a42f6859f0c56 0x2ec40582df11e2 0x195403880650c8e) (w 0x10ac38c82590312 0x19ec026877d0e62 0x1e0403a866d02ae 0x992027c239001a)) (q (w 0x3d42054071801a 0xacc03b81f90c8e 0x8e40278071065e 0x1d92027c36f03de) (w 0x13e02780718d4e 0x7bc011810b0739 0xffc0ab807506de 0x13c3b6800d0f4e))) (q (q (w 0x10ba011c36f086e 0x8e1b78023084a 0x227c46b80f50c0d 0x2204384404f801a) (w 0x10dc21780cb1056 0x1d941b780490096 0xdf403a866d0d4e 0x12447384368093)) (q (w 0xdbc1d1836f03de 0xffc1d340498046 0x8c006876d0f4e 0x14dc02440bb86de) (w 0x3743d740e98f0a 0xe841f4883282af 0x2ec011815706fa 0x55e03a866d0092)))) (q (q (q (w 0x2074283856b129d 0x48408d87090d2e 0x340f78157021e 0x2ec25180750cda) (w 0x5407480f30c8e 0x62626a86dc82af 0x1ddc006878102ae 0xfa430783a082af)) (q (w 0x16943ce862f0956 0x62e05d80230b36 0x1c6414a8333110d 0x17420c6c2df05d2) (w 0x19540c682ab114a 0x1a5c384801900a6 0x62c55a83a902c2 0x55c33d818901ba))) (q (q (w 0x1e04024866d0eee 0xaaa00cc075001a 0x16bc2e98191003e 0x2ec23f8018803f) (w 0x4ac05d401980e2 0x1d433686a70eca 0x29742384053821e 0x188c2be8a630c9e)) (q (w 0x13f4417843d1062 0x364038c38508fe 0x1cc4215810f00a6 0x1e0405d85450efa) (w 0x3a40248777001a 0x1a9c3b280750cda 0x8bc0dc865480a7 0x29cc4a788670e12))))) (q (q (q (q (w 0x128c0f7856b08fe 0x1ddc00687810176 0x1d433686a70eca 0x3a438c862300a6) (w 0x1a5c08d826e8257 0x2ec3be87310256 0x1d943bb800d0f02 0x1d433687190d4e)) (q (w 0x175c08f861e8257 0xba40ad816111e2 0x1c64095867b01b2 0x6402487310726) (w 0x1a9c3b280750cda 0x166c2f2800d0f02 0x94c545815a8257 0x1df439880d908fe))) (q (q (w 0x1d433680190092 0x1e0405d86a70eca 0x66311859b001a 0x46c051847d0d2d) (w 0x19dc04480710c0e 0xf0457081d708a2 0x219c255865507da 0x3cc184847f0952)) (q (w 0x188c09580190cf6 0x8c3be87310856 0x343c080bb0a8a 0x1d433680e90eee) (w 0x6602986a70eca 0x343c08a090175 0x1eec35387650eee 0x19da00cc01900a7)))) (q (q (w 0x61c570847108a2 0x1c62a2800d0856 0x1c40be810b11c1 0x26541ef80090006) (w 0xfb41d983a100ea 0x219c255865507d2 0x14c31184a914c6 0x3a4353801908ea)) (w 0x8c02480bb0946 0x343c087310efa 0x7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683830175380585627652),(1,14295834744),(3,119860593524869),(6,16174981321),(8,119860593524883),(9,76472860093845647872565441),(11,25388475337673277540737030),(14,84634842762101855451463685),(15,126032730542820661523546117),(19,1013427025019642009),(22,963870386418819095),(25,59243416400319521383055493),(28,1261048030455603207),(34,13423403151),(36,117111478222900),(39,968391031362994228),(47,178283314408939000453610389508),(52,72542965488658743544701060),(58,14295834777),(67,47193029724323313617874886896212115460),(71,8707800064226833440901),(73,8322211925),(74,918838238302544004),(75,389300641935207681905832873525591345864708),(76,139102516093015),(84,1139543209829343394),(87,139103321989303),(88,61964864567030738534408327),(89,62870636581021727692275848),(94,207993875794555024665588318212),(96,954846144130785364),(97,626464763342024317485643481222),(98,1153060607929049303),(100,968358592548855860),(106,139101174259764),(109,4169401060404111065105),(111,14942245541958624911366),(114,36271353648642479012372521),(115,76470978287233507569860753),(118,84122639949876),(120,1080950232232017972),(122,117107988783156),(123,846763051877277829),(124,86321931657268),(126,84122639835188),(128,117108257234996),(129,86321663090740),(131,117108525670452),(132,117107988668468),(133,5756068780064155664437),(139,14647012049144898576388),(148,4169428083101386858537),(150,212945636025492529259076435972),(151,8855153311843909509172),(154,716156463324733575),(156,117658012532788),(160,1002816059322052934992117514246),(161,968361341193584760),(163,981899631423717575),(164,8191322758107928494200),(167,1720437186572705854),(170,16107765928),(174,2150098845719558013830939430526982),(178,7932820611758059225223),(183,1139503624994627636),(184,1153027619224346784),(188,12214509622),(189,109959216767017),(190,117112150016204),(191,1139534415212847257),(192,8302003220902126739618),(193,9224241334397867106356),(194,1004404982089474194),(201,29319587378408007435190284),(203,131948912115776),(204,7933059304187845820469),(205,14228062261),(207,4138077076589425978151056727736452),(208,8080394567646874599564),(209,1126020317795803295),(211,539800194736035733280776142988),(212,103366039601204),(216,1139535514053419196),(217,77380144848943670346965168),(219,37222724788103240020365959704943403144),(241,9445872514449899380905),(243,10847144907794660253702),(245,12953395363),(246,1335320),(247,14295834787),(249,95119098552372),(251,14295834788),(252,11342749748),(254,11611185204),(255,11074052148),(256,774711505958502453),(260,1157564208629350464),(261,77379554427030319830114424),(265,869260704484868148),(266,7932969247039846023220),(267,100067236438153),(270,188570405363750),(277,14906410425567597305909),(278,7748187509764683358677723158773788),(281,102266259734690),(282,9445872508947844579380),(283,11807303351597028188180),(285,1153060604707446836),(288,16107765881),(291,4169428084751660933151),(295,25635987503),(299,53171412006152339592386521244270780445),(301,105016045478050),(302,423386195674996755),(309,175926222905385),(314,106115556941876),(319,277330607474187983474303238160),(322,1153045214095073481),(325,9335065917327406284959),(327,869296994543485073),(328,626470506366834265832541364386),(334,10201243672),(335,12282388532),(336,12550823988),(337,12013690932),(340,702645114753835061),(342,123159664599136),(343,77380587570804188356575284),(344,103366039732276),(346,97867541938228),(347,846774597487591476),(348,103365100077108),(350,2398355982998929981462),(354,64381166666242057993084980),(356,104465886920854),(360,34155733486817281222803473),(361,131949448994857),(362,16980295765),(364,138552693170260),(365,8228207237958192406661),(366,1139543211977023664),(370,2535563670948496279326200072478766),(374,1441220604597739537),(376,1261054627659587589),(377,106115557187636),(378,1736757),(380,842263300809064500),(381,139100906020916),(382,1139514621251829917),(383,106115557072948),(384,963886879093719095),(385,76472380415402599543922713),(386,6936800013468721676340),(387,9335137974920974434463),(389,6420205617060791918644),(390,1139508573870653492),(391,139100905775156),(392,117109934825524),(393,16107765880),(396,14905446628856175190060),(403,210014103363639),(404,14295474323),(406,869299743725207604),(408,9335137979321101549730),(411,860288145685758111),(423,2398355982998460219409),(424,9335137974920974426269),(426,77380587593311188155629620),(427,32039854985043498058162180),(428,1589821251701121029),(429,887298196832829572),(430,896305396087570564),(431,752131376018538516),(432,124804368744580),(435,77378373745318368619258009),(436,109964048670784),(438,1139543209829318818),(440,14631420108),(443,117111746928773),(445,8707881132868349755533),(447,436896997912944662),(449,423386198627786759),(451,14295392308),(455,9445863492955718475981),(458,1441187617906696221),(461,557140423225784329681402740870),(469,12839492374438441811996),(470,15053020595190753755202),(472,7932987261437885997188),(474,7859245309593845407878),(475,138003139313814),(476,36391186522030295863961056291794813060),(477,119860593524899),(483,15168315597),(485,119861197578446),(486,14499438108649850052614),(488,15089733919008555704326),(489,210030344020047),(490,68010121084113462272213138),(496,9445872506201817268374),(497,117661972242518),(503,1585320401457242129),(505,1585329197751574557),(510,2271892346101135253292025345753104),(515,35738154885142),(521,9335133494965008072892),(522,9335137981520325779596),(524,1013428127148531857),(531,106114818875444),(532,122060220588179),(534,12617996332615759814681),(543,3800421132488285806614),(544,103364361871412),(547,122060220711062),(550,9334921798841399500947),(553,20771337607270500553677534112361201693),(556,980554900497293899664101752861),(558,563003285842878486),(559,56995194106428214335538793258871586845),(563,1585335794821341257),(566,77380144799411770892738717),(567,1108009217821417622),(568,2515281262251981731506388558430236),(569,1736829),(571,120410818682932),(573,1585320401255964703),(578,1585320400517718047),(582,64080484575676366804410393),(584,109961364316184),(588,117659019452456),(590,8052413747579061154962553893527577),(592,14295277620),(594,1585320401323024457),(595,712789),(601,1153045214564720797),(602,122113314206249757130080309),(603,9445746397715132317841),(605,1491011),(606,74357129229031411410845828),(615,1085469776657268881),(624,436884901539864605),(626,139098758209588),(627,2398355975300804952081),(628,16040706222),(629,8301994206003068993669),(635,31133049917337438513209366),(639,4169401061504629465150),(640,210014304714799),(645,9445602263833949544608),(648,16107110473),(669,10331077467176272338964),(676,1157564209300668468),(677,2398355982999265452054),(679,96725429056282854917644313),(683,8121049161),(685,51681207705622),(686,58336906543590480477749300),(694,980554900497293909559706402845),(695,876630),(696,7859218285247033557112),(697,138548733771828),(699,1153045214363574432),(700,1823994134176776196),(701,959350842464444468),(703,1842030525603495980),(704,9445872482560505036960),(705,3547445),(706,463906499774046249),(707,479136350120297424051801881389138249302020),(708,3318029),(711,3481873),(712,3547409),(713,1080982120351064196),(714,118211795460148),(715,292766964819157014),(716,138551887888505),(719,3449113),(721,3514649),(722,3547417),(724,3318043),(725,3350811),(727,3416349),(729,3547421),(730,3468267139272943026198),(731,3547423),(732,262474118076930293647676858374),(734,17614096571487847502513097820594167829),(735,1769972931565568044),(736,103366375145524),(737,1783483730447679532),(738,14499618272979467206722),(739,262472608284849956900842233900),(740,14430150804),(741,14228004948),(742,152458630924802334858062705820768063848457),(743,18610368442077862137924355328336510980),(745,3416373),(746,3449141),(748,7859159740101816459411),(749,8301940162807540523060),(751,3547447),(752,193520556793885),(753,131955623403604),(759,3547457),(760,1080973873946501174),(761,391848904460853265),(762,846758102799622196),(764,3449161),(766,3318109),(767,14942340130748496445506),(768,14610298737421724516418),(770,1134987379439861884),(771,131951194325124),(772,176479200403518),(773,80273342496893),(774,2793793),(776,86869472436311),(777,292764214026747924),(779,103364630306868),(781,109963377582134),(784,9076811512392852275335),(789,3514721),(790,1013428127148482695),(793,119860593524856),(795,30238650343444),(796,1085491218744549509),(797,824242854582845560),(798,16912416853),(799,2629913),(800,1013428127954034847),(801,47833453879327),(802,3416445),(803,80273342496888),(804,9335137992517187002513),(805,14295441541),(806,138548666638360),(811,1022439175633936537),(813,1108005919286091926),(814,138554572243065),(815,761192459464155256),(816,135800693096500),(820,1004420928699408543),(821,116558434082840),(823,138546787024920),(824,109961632751644),(825,954848891298914397),(826,7895909108658213396501),(827,131956026753228),(831,968374536339898420),(832,117111142981785),(833,8043748802220925706402),(835,118211795427380),(836,14295867540),(837,4169356009564094586897),(844,20871757886),(845,119861063303365),(846,14362320982),(847,1153054010858741905),(848,176477925023799),(849,596759338747312894847092924556),(851,14430150857),(852,117108995416116),(853,1017930077441392789),(854,3579082721599223398417),(855,1585320401322975249),(856,76473450376142458177880116),(858,117111478444084),(859,117109330960436),(861,65974388989991),(862,1966243),(863,7859042642661536202804),(865,1261030437329993745),(866,116009483796532),(867,53331683106847),(868,14295908373),(869,14647043593583743614985),(870,9445602256685983105184),(871,1153054010859307215),(872,123160269267102),(873,14228455464),(875,16913170556),(876,53332488413215),(877,1139534413736198301),(879,968384431541919879),(880,118211795386501),(882,8892344073304956797065),(883,8301994186211859808392),(884,292764215100620817),(885,139104395730996),(886,1139508572796952628),(887,104465886683271),(888,16107044949),(889,9335052420825128099997),(890,1139543212849635536),(891,131955623403632),(892,1139543211977195725),(893,116561118437440),(894,9445818456958035304601),(897,1008906378532282399),(901,1139528367697231896),(906,1062973771504853198),(907,1139516820543406132),(909,16040706225),(910,131954818089001),(911,16912416821),(913,139102583947384),(915,954849988260298807),(916,92919001407540),(917,9335065917326936498228),(918,10330505473189151449105),(919,7932955736241568268447),(921,1139511321576022068),(922,3579082729298824781846),(923,3579051193653321211926),(928,1107989974219931700),(929,15089914069593136472110),(930,14228070502),(932,117112082473012),(936,46525130010744942251767835077227503641),(937,1585320400853246025),(943,846766900167876660),(944,60477502095415),(945,963880279540940841),(952,139096341921879),(953,51681409073183),(957,633901773896662832674883518516),(959,1139543211976663092),(961,1013402835159777425),(964,633898146196763212205050273912),(965,1441214007528054801),(966,139105000063037),(967,29319919527911915526496276),(968,1153060609606262836),(969,210013029589023),(970,3394583752915957219336),(971,3468379737509561810952),(972,3579060201952221798408),(973,12618009843414641926169),(974,3383639),(975,3383607),(976,9335065917328681353376),(977,279253415144636436),(978,53330005188633),(979,14698586313),(980,540494082053955625),(981,140754468946161),(982,140754468872411),(983,3468379737509561810964),(984,423386195406536724),(985,53332488495135),(986,16846069908),(987,1153060608667197588),(988,3579060199205053472785),(989,3383679),(990,9445872482559699689625),(991,8053661737),(992,5838921759),(994,495449291633688638),(995,16107864148),(996,1067469668241768532),(997,140754468921580),(998,1013397337601654920),(999,869299742987010207),(1000,58337607564905675761115289),(1001,103366375276596),(1002,725145517147291678),(1003,3468379745757778141209),(1004,869298643609600052),(1005,72845455256526777952116878),(1006,60479649857628),(1007,508963389251969097),(1008,7416460405278927691828),(1009,3416405),(1010,139104396001476),(1011,980554900497293909560847351874),(1012,80273342496821),(1013,53331683164191),(1014,123159530381408),(1015,1720428389808480311),(1017,1139546505948110900),(1018,869296994543542434),(1019,175926222970928),(1020,1153054010859135136),(1021,46525130010744942251767831227258888217),(1022,7379386762146062336052),(1023,689132664657707060),(1024,140754468872380),(1025,8855126288044705611828),(1026,1585320401457242185),(1027,905298849701363728),(1028,194068164886588),(1030,7933005284632488460420),(1031,1153060609606557748),(1032,3579051193653321211912),(1033,100616321007668),(1034,1139543211977121952),(1035,247718871904206868),(1036,1080929885629112361),(1037,14647012062339038109700),(1039,3468379728164115685401),(1040,106115422822452),(1041,139101174472756),(1042,1153060609002537147),(1043,9298113844446847803421),(1044,103363288014900),(1046,72543482182159084234678324),(1048,436900847076171798),(1050,8855405535413878857780),(1051,35738154885158),(1052,175926223011895),(1053,7416311777694326096017),(1054,1139542655241158743),(1055,170428664832038),(1057,900799098364567561),(1058,77380587489739394795110453),(1060,188022998622278),(1061,711634717661208631),(1062,175926222913567),(1063,227055460081734),(1064,77380144857966263838302384),(1065,51681207705638),(1066,139102583201894),(1067,1139514621251829812),(1068,1153060607123554492),(1069,959382182505422900),(1070,8855157815443536887940),(1072,1107986125392363572),(1073,53331683188767),(1074,3579091739246523301948),(1076,1261030437330010129),(1077,117658348167263),(1079,124807187562548),(1080,29319845655349634911117332),(1081,71333560125763489279221905),(1082,959370085729984564),(1083,959372834509135924),(1084,176478998765623),(1085,3579082725447514095624),(1086,67102504287595721525436558),(1087,210013231210558),(1089,1589827299619561545),(1090,1261038134985170951),(1092,11437274089914821238809),(1093,1265568126448885833),(1094,3579091736498750930966),(1096,5839167541),(1097,53330676514847),(1098,1153060609002741966),(1099,959367336615452819),(1100,14295400595),(1101,8080520668986331078804),(1102,1108007568553975958),(1104,227054990139423),(1105,72845455265533977341075592),(1107,436899747228737561),(1108,91819959591047),(1109,210012559826975),(1110,1013410532143866004),(1111,14462598659850004193286),(1113,9445818456958974943392),(1114,124805576818740),(1115,123314603042287727034376258),(1116,968361341596360756),(1117,7896012694752540540980),(1118,13422764073),(1119,16913170553),(1120,1153060609606951100),(1121,835669),(1123,1139516820879081524),(1124,9445872479810115239988),(1125,76473413541210451764281504),(1126,14228103288),(1127,905311496300437556),(1128,86869472370743),(1129,97867072053300),(1130,515043811359123902082040602744),(1133,117109331009588),(1134,391848905736060959),(1135,968361891083739188),(1137,77379554359460933129224351),(1138,1139516821281816738),(1139,7859209280796557885492),(1140,135802303840308),(1141,139104060145843),(1142,100615582687284),(1145,1139531116677685405),(1146,68008313068976266350755892),(1147,103366375317556),(1148,76472859994742263861379124),(1149,53332421550142),(1150,1396149973036507155),(1151,1112505669616173108),(1152,193520556793941),(1153,119996218156275477900419097),(1154,954873084783173684),(1155,1004420928095117432),(1156,74356870952119471957000312),(1158,62871559003799854209179781),(1159,1585329197751640141),(1160,1153060605781155892),(1161,5756068781163868618805),(1162,117659959279736),(1163,1153045213558087833),(1165,168797668150216573936684183442075429158916),(1170,175930249584699),(1171,108312969494662),(1173,193520556802079),(1174,118211795386437),(1180,14905446628855839596585),(1181,9445602263833748308143),(1183,968389382095954055),(1185,51681409089596),(1187,2398355985746165399560),(1188,9335115446478148223133),(1189,7933018794881413316728),(1190,292768064666525718),(1192,279253415144636424),(1193,1085487370991116408),(1195,2398355975300804935697),(1197,170428664832022),(1199,14942340134597927993410),(1200,14610298741271156064322),(1201,1153045214564835529),(1202,1585335794821480477),(1204,3579091732646768836616),(1209,1085478024403624071),(1211,495449289687171103),(1214,53198639737299335484866695),(1215,122602929266780),(1218,3468280650071825137689),(1219,421967749342159459622661945971799740268548),(1222,131405062922374),(1223,1585320401457192977),(1225,47830836387860),(1231,139104395993276),(1237,13423149177),(1238,87971199090823),(1239,122113314174702019078856733),(1240,5903665252851260727429),(1241,1108003720128938134),(1242,14295834772),(1243,12618036868861838041110),(1246,14430150852),(1248,14295908553),(1249,1585320400316342301),(1251,14295908485),(1253,1441187618577842207),(1254,12544222866020157857817),(1255,436896996973273110),(1256,139104395993252),(1257,436899747228737567),(1260,999917329071923353),(1263,139105000104161),(1264,9445818456959444590737),(1266,9445872508947844579485),(1270,1153060609606557853),(1274,1108003719927685270),(1275,3579091739246523244575),(1276,11843246591219194896409),(1278,1720437186975244343),(1279,1108007568553951367),(1280,14295908557),(1281,139104396001444),(1282,1261048029516054545),(1283,959354691828908165),(1285,16107118665),(1286,118211795853513),(1287,139104060399804),(1288,118211795460249),(1289,1139543211977056432),(1290,31133418915280303409061913),(1291,12987016787981905879113),(1293,140754468626620),(1295,1153060609002578077),(1296,138003609215111),(1300,1153060607123661005),(1302,210014103412791),(1303,495449291633590334),(1304,72845344589573134576918664),(1309,140752589545632),(1312,175926223011871),(1315,1261048029516038161),(1318,1153060606586691772),(1320,1013416029299310728),(1321,15033409632),(1324,122060220457095),(1325,122060220211335),(1329,193520556818509),(1331,13503521126143398363185),(1333,87971199082632),(1334,1396172513494884393),(1335,227056735281214),(1336,954875284611965077),(1337,3800466176181140906009),(1338,14430150789),(1339,1860043277261791305),(1340,3468379737509964488712),(1342,93096733982835395772456980),(1344,1002816059063748984961352482820),(1345,34154847921514998585786385),(1346,1261038133911388179),(1348,210013633912911),(1351,1819512527936544812),(1352,14295474309),(1355,9076667379610442629270),(1357,210013029621815),(1359,139104395755684),(1360,9961593115210722435078),(1362,87971199090711),(1365,824246153117728888),(1366,14905446628856040955950),(1376,633893309312749000191349375135),(1377,34155733495824480477544465),(1380,702645112807268373),(1381,716156463525953656),(1382,1013432525396369528),(1383,711634717661126679),(1389,436896996973273113),(1391,752181411314696312),(1392,1139523419156750481),(1397,132504910110884),(1399,100067437764742),(1400,1585329197751697425),(1401,8892344073304957091960),(1403,1153054010859167904),(1405,549700692145365843807275499662),(1411,433311053604868139712348897324),(1416,139104060465340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612671,get4 s2612671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2624c86a71355 0x152a00cc9870b71 0x1b72011c31f024a 0x592004c6d30012) (w 0xe3c0a3405380c2 0x1c62928445095e 0x20e2044c9270981 0x15040c140bb93f2)) (q (w 0x3ce268875681d3 0xcec3fc85cb032d 0xb540ef83930ac6 0x264336412b80ea) (w 0x4ae09586650e16 0x1a9c0abc29d0cc5 0x4a095c12b02fe 0x4e2b184f9050a))) (q (q (w 0x158c2aa82f51045 0xf8a009c0130d4e 0x1c8c009812b0606 0xdbc42c40138026) (w 0x59600985631046 0x42a0c1c7a71089 0xf544b189ed05b6 0x26d40c18525084a)) (q (w 0x5940f789c10f4e 0x158c09581530026 0x14cc3d887648027 0x42e0e782bb005a) (w 0xa0400485330d75 0x1e7c161820304ce 0x56c3d1859b062e 0x124c085412b8466)))) (q (q (q (w 0x42e2b18a3b08ea 0x154427d85410255 0x4ae35e85630aaa 0xd24472835f04cd) (w 0xaec016812b068e 0x111a095c6bd039e 0x4ac53a81659226 0x10141ee83db07ae)) (q (w 0x76448b810b095e 0x42e06585631476 0x14cc3b289930fa9 0x19d404c867a8257) (w 0x1084095818381b2 0x28ec0ec810b0862 0x158c48b833b0946 0x4ae24b84b68217))) (q (q (w 0x6263a389b70ec9 0x12bc21883d702c9 0x124c53a84210966 0x42c33680990cca) (w 0x14cc0cd8563122e 0x59606288448217 0x1a5c0c1848b0f5d 0x1b04391828b0db6)) (q (w 0x158c44a87228307 0x123c319418b8216 0x145c4c683e0831b 0xaa44898a2909ea) (w 0x10c418482870c66 0x10844cf836d018a 0x158c360819b14ea 0x62c0bf810b0026))))) (q (q (q (q (w 0x60c004418b8a66 0x1ddc09084db0702 0x1d9400987470cda 0x42c2b181650a66) (w 0x1e820b2c5330336 0x5940c581df0d7a 0x5fc29987228307 0x3bc1dc418f82ca)) (q (w 0x19dc0be828f0862 0x192c514841f012a 0xc24472818f0972 0x5940ef818305ee) (w 0x158c085818b0d7a 0x40418040958026 0xb5406a872b11f2 0x42e04a817f03be))) (q (q (w 0x1ce427189050011 0x254411875702cb 0x208c465417d8026 0x73c2b1880f0a7e) (w 0x208c2b18801012a 0x208c4cf4183812a 0x254488418b812a 0xcac4a8418f8ac6)) (q (w 0x1994347805d005a 0x42c00982bb0e76 0x264468402d8306 0x60c0c78009005a) (w 0x18841ad402d82fa 0x26f453a8a4d070e 0x14940c586bd005a 0x158c0be880f0a36)))) (q (q (q (w 0x1c2016c0951046 0x19da038c51b0926 0x208c2b1855509f2 0xe6c1db417d812a) (w 0x441dd835d097a 0x5f427a8621000e 0x155428d852500e2 0x208c00982bb101e)) (q (w 0x158c06280950216 0x461518716800f 0x1e00382d50059 0x145a009c1c91029) (w 0x135c42a402d89ea 0x256090843e80e3 0x9f400487830ca9 0x414370417d84f2))) (q (q (w 0x193404c870a820b 0x14bc33641838872 0x63e47b80088317 0x64633988270cf9) (w 0x4b20dcc5310dfd 0x206c22c403b8076 0x5840ad89c300ae 0x22520e7c5a30c56)) (q (w 0xb020ebc7ab03c6 0x21e20ecc4fd0d32 0x343b141e389fa 0x75e2af81d70012) (w 0x1d920f7c3e30ec9 0x75e3b283e303ae 0x2211cc6870271 0x294c2b942538452)))))) (q (q (q (q (q (w 0x3f40ff82b91046 0x208c29a857284b3 0x99e298876c84cb 0x15ca137c52f0ead) (w 0x77c47c827d88e6 0x8e400280fd04b2 0x237c305857281fb 0xae212cc1df02fe)) (q (w 0x9643f6428584ea 0x1db409c823901fa 0x3f609c80fd04b2 0x8e611c82670e99) (w 0x208c12cc52f0ae5 0xa2e294844a850f 0x12e2154c1f90011 0x123c0aa85650dca))) (q (q (w 0x4f40b5806714b6 0x3f411c81df0dbe 0x3e414240fd8272 0x3b415182b48473) (w 0xace2b08354850b 0xb0638386d90d29 0x42029c0530be9 0x7fc3af401181da)) (q (w 0x208c34381648587 0xb3e09c852f0ae6 0x1a1c06a83310f8d 0x15cc09c82cf1046) (w 0x92206ac5310a5e 0x7cc27d886f06f6 0x92641186bd0fa2 0x181a167c6bd0fc1)))) (q (q (q (w 0x5c43ec42d580ce 0x1b6434b81c706ce 0x85432f87090aba 0x151439481f90ace) (w 0x3f406a86bd0946 0x91c34b41718272 0x20843bb87f50492 0x1d1c1fb88db0d7a)) (q (w 0x15cc10a87090f02 0x3f406a82cf02e2 0x5bc33d41718272 0x5be46d875708ca) (w 0x5c40b788350321 0x3f446d80d50272 0x119436c821282df 0x7e432f822882e3))) (q (q (w 0x3540b782970e52 0x19ec0b8869682df 0x2a415987bd038e 0x646360833b0412) (w 0x113c3688185033d 0x7f429682a10086 0x1fcc376805302c6 0x5c433d80f90472)) (q (w 0x44323813d0946 0x1d5c0c887810586 0x19ea008c6970d0e 0x1a5c00881d302e2) (w 0x552008c6870eae 0x3f40c88011105a 0x4e4343875702de 0x1a1c466401181aa))))) (q (q (q (q (w 0x237c32340538ae6 0x4402940fd8dbe 0x14a008c0d50272 0x35409c80111046) (w 0x14e09f88608023 0x356099813d0c8d 0x11ac23f8aa51061 0x440e387ff0cf6)) (q (w 0x14d4411878504ea 0x6a2099c8230f0a 0x118c4e941558a4e 0x24c3b687090d2e) (w 0x25e2db809682df 0x5c600880990f8d 0x1d1a0c2c7df0eed 0x1db40c2819180ea))) (q (q (w 0x4404981710eae 0x24c0b887810ae6 0xb020b8c0110ae6 0x67e3b5867908d6) (w 0x7e638288ab0d25 0x18ac50b846b0cf5 0x443ef81f90c9e 0x5bc0c8875683f3)) (q (w 0x67c3b6801103f2 0x5c429785c102e2 0x1104161885c82df 0x1bfa0b7c16f03a6) (w 0x22ec0d441718e4e 0x4421c89ad02ce 0x181a0b7c16f03be 0xa8c4d6816d004a)))) (q (q (q (w 0xae40b781c70352 0x67e381869082df 0x15cc4d684410c15 0x940b781e90566) (w 0x1b62012c16d0572 0x1c2434b867b08d6 0x74c0cf852f03f3 0xa7c0088025038e)) (q (w 0x67e2988914804b 0x942b985611181 0x960d4816f02aa 0x6a20aac1f90ed9) (w 0x77c2b2850b0542 0x9615c816f004a 0x9f20b7c5650df9 0x5bc30386b51046))) (q (q (w 0x77c4d685db004a 0x67c0b8801082df 0x10e40a880c70862 0x77c0b389ad0022) (w 0xa6c0da8352818f 0x59c063812f13c2 0x10e40cf40c783be 0x15ec4d68082833f)) (q (w 0x9ba041c1df14a2 0x31c041c083094e 0x5bc01288230ae6 0x20c00840c78022) (w 0x5bc01288230ae6 0x4be2b2812e8107 0x294403680610d7d 0x20c097819f02e2))))))) (q (q (q (q (q (q (w 0x4406385650d7a 0x1adc2bd82d480c3 0x67c137406d94a2 0x14c428888f48107) (w 0x1594036808304de 0x9441185730022 0x1b04560406d80c2 0x14c417982ff033e)) (q (w 0x1adc13740838022 0x7a410f88e302a2 0x1f62063c2ff0872 0x59c06381eb0d9a) (w 0x15cc00889ad02da 0x1b404181df1046 0x92030c02500c2 0x4cc3b6406d84ca))) (q (q (w 0x31e25380108107 0x208c2b9852f0105 0x1cf2097c061004a 0xa1c0124133801a) (w 0x15cc13a815502a3 0x4bc03080251046 0x1a6467806880c3 0x1b60a8806d0ead)) (q (w 0x2122097c1510322 0x10e4041886b08be 0x1ddc1c082750cf6 0x4bc0a8802500da) (w 0x1b60a8876d0022 0x77c476863b02cd 0x15cc297806100da 0x962012c0251046)))) (q (q (q (w 0x42c12c4061815e 0x40429880610dfe 0x14d43ff4061804a 0x40403087230ae6) (w 0x1860088439004a 0x962036c4d50011 0x65c06387ff0d62 0x94080833b00da)) (q (w 0x54c0f687e10726 0x194c441898e80db 0x14bc2b982b303b6 0x1ffc3ef847f1006) (w 0x1b43fe815303da 0x18401281010e9a 0x4600884a70022 0x1d3a030c0670011))) (q (q (w 0x9408080c70022 0x9610487ac8023 0x1a0a033c2250011 0xe342108a0d0186) (w 0xc6c138857e80db 0x9ac3a1833f068a 0x134c26e87768107 0x31e20b86f48187)) (q (w 0x26c2085c1790dfd 0x2243f2412f83a2 0x2261b0860709de 0x226044860b0c09) (w 0x68a0a8c2a70899 0x6fc05841558a86 0x4ae0e6812a8163 0x2200fc0e3003d))))) (q (q (q (q (w 0x7cc004416d851a 0x5c6140800882df 0x220bcc2950011 0xa640044191852e) (w 0x67e1418008832f 0x2203cc0790011 0x1fc004407d80fa 0x1ce039800880ff)) (q (w 0x22037c06f0011 0x1ac004406380c6 0x68e106800880d7 0x220d4c20f0011) (w 0x7ec00441b583ea 0x1de03b800883a7 0x220edc2110011 0x88400441e98446))) (q (q (w 0x26113800883d7 0x130a0f6c2190401 0x1d438841f38552 0x93c13f41f58e1e) (w 0x1c621c807083f7 0x13041b5851d1211 0x131c1b98143098e 0x83624389f68403)) (q (w 0x83e0b6819f0465 0xe92108c2091001 0xe04216421380fe 0x63210ac7470eca) (w 0x24fc2b8418d8926 0x131a10cc4210862 0x2d210fc4f106ea 0x7b201ec0b9007a)))) (q (q (q (w 0x13141e782430052 0x59a014c41109e2 0x1cc27540b581de 0x5ac09d80888173) (w 0x4c405a413b94d6 0x4ec0308088816b 0x88604c873883db 0x6ea111c26903d5)) (q (w 0x27fa022c447008a 0x2142112c4210f96 0x2a4112849f07ca 0x281c09d422589de) (w 0xfc02189b28277 0x94c5778066807f 0x89e3cf8a6c8087 0xab2114c2a91025))) (q (q (w 0xafa11cc76d0872 0x25f2121c2710632 0x96c0f4424780c6 0x14142ac42498596) (w 0x4cc3b542598646 0x4ce3b484d109ae 0x94a0d9c3d70365 0x6a4020823302de)) (q (w 0x5be00685988083 0x1dec0d4803f03d5 0x42429382a10112 0x21d447482b90562) (w 0x113a01fc1911046 0x124c367410987b2 0x1c05786fe84cb 0x5b428c427d8e22)))))) (q (q (q (q (q (w 0xaa4263416d89e6 0x18e431680888503 0x244014816c8507 0x10bc1e781010a52) (w 0x1a7c34d868909e2 0x2bdc0ea841106ee 0x2460d480808053 0xdc20b6c04103d1)) (q (w 0x2e40f6428795ee 0xa1a05ac1df016a 0x130205cc8b30aee 0x1fa20dac4fb036a) (w 0x94a0efc06100e6 0x19fa0f6c23f048a 0x1d6a11fc1db029a 0x1d0c1d642458472))) (q (q (w 0x94c0398088850f 0xc2c17c819f02da 0xa36154828501f2 0x2dc04680a30ced) (w 0x29c1b8403d807a 0x1400580888147 0xfb42424005801e 0x3e10182228017)) (q (w 0x1f32111c19f04a5 0x7aa034c1c900d2 0x10a14ac2c704b6 0x94a025c0670096) (w 0xac203ec17900fa 0x11ec3fd41798542 0x181a005c90f0016 0x21bc355429793fe)))) (q (q (q (w 0xa6e07885f48533 0xc3c0fe84fb10e5 0xab613a829a854f 0x2a1209fc13f0e81) (w 0xaec25d857901be 0xace02d85cc81bf 0xdc4044808d048d 0xaa40f54105820a)) (q (w 0x4160df8104848f 0x1de03b81d304a5 0x2da07fc0ff0111 0x28e0df8a310146) (w 0x71e00281c7060d 0x28c4051840906e1 0x1418340a3832e 0xb060d188e483a7))) (q (q (w 0x13bc161cb111405 0x126c57d42c78b32 0x52c20480a70fb6 0xeb2167c005037e) (w 0x20e23c83f10106 0x8da16ac48309fd 0x28a11bc5ef0b06 0x195402682db837e)) (q (w 0x28ba179ca4702c2 0xbd624183eb0a06 0x154c4a485230369 0xbde00282fd09de) (w 0x148c28483c706e1 0x173a17ec5190a26 0xb9c170824d01ba 0xcfc1a182f3131e))))) (q (q (q (q (w 0x17bc2d2862b0d2e 0x193c4c28113023a 0x11542ad88530ca2 0x1434228847910fe) (w 0x9fa17fc3210e8e 0xd0c4c782e705c2 0x193c2f7862b067e 0x9fe23c887f0ca2)) (q (w 0x225c0cb82cf0209 0x188c3dd8a88820b 0xc061f584830956 0x1cc43be84710eee) (w 0x17a42fc83988607 0xc8441b833f099a 0x12fc01881428617 0x146c291844f1406))) (q (q (w 0x51c421830b0f1a 0x67c28485150812 0x10843bb82f709de 0xc3a38a110cda) (w 0x1a5c4798633120e 0x1452018c3210fd6 0x18cc227850907ae 0x1a5c479814b120e)) (q (w 0xbdc277819f10c6 0x1c240a3c53d0842 0xef41e283f10062 0x14e43ab80030e8e) (w 0x1c541d781468063 0x1cbc32a852b07f2 0xc5c1928697020a 0x13bc12581a304fe)))) (q (q (q (w 0x1d1c286877d05ee 0xbfc38484510006 0xc3a380310606 0x284433681870a8a) (w 0x1d1a018c5390eae 0x1e0400181478186 0x14e43ab803104ff 0x20e40e785ec8063)) (q (w 0xc0e1ba890685ff 0x174c15581f11405 0x147438488390bce 0x22418189ff0292) (w 0x1a5c21082e901de 0x1a6a185c0cb09c2 0x1c2429e865b13ea 0x32c185866d05fe))) (q (q (w 0x271c218842f0286 0xba4398877d0e8e 0x19ec27086970842 0x241c036894a8617) (w 0x1a5c1858a0d138e 0x14210867b09c2 0xba408c859680db 0x162405f80868617)) (q (w 0x8dc115815b0282 0x15c2f785a50b66 0x12ac4b4862f00a2 0xfdc17480d91506) (w 0x21e0f1883880a3 0xc0c17489d90e12 0x78e27086970eee 0xbfc23a81490e11)))))))) (q (q (q (q (q (q (q (w 0x1cc43be874700a2 0x78c336800305d2 0x271c218842f0196 0x108433d806d0f02) (w 0x19ec23284690eae 0xba43b040318062 0x1b6350883880a3 0xc438f414985d2)) (q (w 0x78e26d87468063 0x66c00187770062 0x6940bb80888063 0x13d404680b1011e) (w 0x106c47981bf0c66 0x2c60e8883a811f 0x2e20bbc32114dd 0x17244cf855f033a))) (q (q (w 0x14f42c9846e833b 0x179425a41a594ea 0x69438481770642 0xeac3c085fd0eee) (w 0x61c3be8545033a 0x1c7c018876d0eae 0xd0c31f853a82ef 0x5de29c8176833b)) (q (w 0x1a5a0d2ca110335 0xba423a84950ee6 0x9941b8422b8cf6 0x3162af86f9018a) (w 0x1db40bb822b0e3e 0x6640cd42378062 0x1a5c18587090852 0x1ddc27e80508333)))) (q (q (q (w 0x66c33d86410e12 0x8ac33d866d0332 0x1e04018876d02ee 0xa43ab4051846e) (w 0x63424784930abe 0x66a014c539018a 0x66624784930796 0x1c24043c0870eed)) (q (w 0x1e04174875713b2 0xa633d80290332 0x1db402881770a72 0xbf2018c71f0062) (w 0x2a028c7ab09de 0x194432785a50c56 0x864108871c8017 0x5de01887190612))) (q (q (w 0xec40d981090521 0x29f429f83790d36 0x84427780a90f56 0x1429e84210062) (w 0x5842ce85d305a6 0x1c64001874700ba 0x5dc33d80d90062 0x1e9434b41098cda)) (q (w 0x1418485810382 0x50c0d9844e82ef 0x14fc1bc869b0cd2 0x2a43d58a7d0f96) (w 0xb4c002842109de 0x58434b859d0ba6 0xc3a3805d0c6e 0x1c240bb867b01b2))))) (q (q (q (q (w 0xc438c876d0212 0xc0bd40a98cda 0xc405482090f02 0x4260b8893a8153) (w 0x1420bbc6c70d2d 0xdb40c887ab0a7e 0x9fc028c0050412 0x66c05480310e32)) (q (w 0x206c0af40a98e3e 0x2bc38441998d96 0x124c1e540af800e 0x2bc38f41b3891e) (w 0x8ae01887190433 0x9fc3ab40a98152 0x3544fa42378a72 0x1d5c4e3842f0d36))) (q (q (w 0x149429f867b08ca 0x13bc3d583090f96 0x99610487190422 0x27d422484570c65) (w 0x1e14132823684ff 0xc63b680310152 0x11ac3ab8a110cf5 0x2a43b6803108c6)) (q (w 0x2a60bf871e8063 0x1a5a018c22b0061 0x544044417f8cd2 0x14619d805082a3) (w 0x8ae1b280571021 0xd32132c0510e3d 0xa4600282c90582 0x74a132c265046d)))) (q (q (q (w 0xfe443d41d38382 0xb063a386551086 0xbfa17ec0030335 0x1c6417487310efa) (w 0xc0e336867b01b2 0xcfc25489c30b8d 0x174c2f6862f0a9e 0xba42ce85a30b4a)) (q (w 0xd1418d81fa8617 0x17542f3854f067e 0x16b42d885af0f76 0x15c09680bf032a) (w 0xc2c0ad8161006e 0x36435682e909c2 0x1cc43be80310872 0x1c6433d83030a1a))) (q (q (w 0x8dc3b6866d04ca 0xfc414340378e8e 0x1fdc25684a5049a 0x18bc41f887f067e) (w 0x16943cf87bb0bda 0x4b6190859b0b46 0x258431583f10959 0xcfc432881b0bda)) (q (w 0x39a0cac321129a 0x195423c83f1160e 0x1abc25484ad094a 0x7ee00287310efa) (w 0x20fc127811d0031 0x177c3dd87f712b6 0x7ec31786230bde 0x33c0ca82e705c2)))))) (q (q (q (q (q (w 0x23cc17980cb01ba 0x1a5c09685370f0a 0x1cc43be8031041a 0x663a3876d0e32) (w 0xaca082c8f30209 0x56c0b082510222 0x18bc2f785a50686 0x121c49582e70f8a)) (q (w 0x1c7a088c893064a 0xb040888697020a 0x1d1c28687310062 0x281401d8398825b) (w 0x18bc31385a50bf2 0x195442186af07f2 0x1cc421c81ab020a 0x57a01dc7090e8e))) (q (q (w 0x94415985c3022e 0x18bc2f785a5109a 0x24ac17382e10f8a 0x4164498325090e) (w 0x1a5c38f892d0075 0x32c06e80cf020a 0x1cc43be8031025a 0x1d1c286876d0e32)) (q (w 0x105201dc0190e12 0x134046879506c6 0x6fc16780a30c66 0x44434b814b0cb6) (w 0x38429a82c10f0a 0x1cc4018803b0eae 0x1d1c286876d0e32 0xdc00c87090a7a)))) (q (q (q (w 0x663368265046e 0x6401bc00d0335 0x1e040bd8019846e 0xc1a01dc19b0006) (w 0xc2c34b87190396 0x14dc31787851256 0xb0402e81610b4a 0x1cc43be80310e8e)) (q (w 0x3643b6803b0032 0x19ec00180050cda 0xd444388696811b 0x2343a3871f000a) (w 0x19b43b680190076 0xee38c80030062 0x18bc25683eb0105 0x5842d185a50bda))) (q (q (w 0xc43a3805d0f1e 0xec00187310efa 0x1b2400c876d0cda 0x8ca00cc19b0842) (w 0x143e74031800a 0x20e00287d88077 0xa3a046c00510ad 0x1434140a3800a)) (q (w 0x386002894881bb 0xcda082c00511cd 0x144f24111800a 0x39e00280e6822f) (w 0x602096c0050469 0x141d8417b800a 0x7ee002832c8303 0x96a119c0050769))))) (q (q (q (q (w 0x142674235800a 0x9e0028026849b 0xa32128c0051019 0x1414a425b800a) (w 0x83e002820e850f 0xfa0b6c00502d9 0x14112403f800a 0x9260028248844b)) (q (w 0x312002c0050081 0x640cd80418366 0x66a00cc71f0626 0x77a00cc0190d4e) (w 0x1d40cd40c581de 0x620d9c0190626 0x1eda0e3c1b3038e 0x71c11284ef0466))) (q (q (w 0x8240128a010c66 0x1d5c21087190366 0x2a429c871f0032 0x280a012c7190032) (w 0xaac23a81f10cae 0x20e42f385d30292 0x38c00040a985d2 0x81c3cf80a901a6)) (q (w 0xc8441c88370bca 0x54c398843909c2 0x19ec17481b30032 0x940cd85370f0a) (w 0x10ac01480188003 0x940cd80298e3e 0x63bb80010eda 0x9421784e102fd)))) (q (q (q (w 0x644ec84210cf6 0x66c3b680010e12 0x401480248003 0x600c81a50336) (w 0x5ac0b380eb03bd 0x4d409786468033 0xa62778a0e804b 0x2a620083890425)) (q (w 0x34e0f4821704a5 0x1d5a071c2190ed9 0xf443d840eb894e 0x4be1c1837f075a) (w 0x11fc00087af0ec9 0x74c3b6867b01b2 0x19b40008765015e 0xe0438f8719046e))) (q (q (w 0x1d1c00087650eee 0xebc202820a826b 0x644104829082cf 0xccc08782370e3e) (w 0x19b409a81210e12 0x136c00087650e32 0x1d92090c7470eee 0x3411b413581d6)) (q (w 0x2232090c19b0242 0x3640ac8381072e 0x1a5c240866d0236 0x56600087650242) (w 0xe0409086430d2d 0x45a0b5c0010eca 0x1c7c10483090212 0x56433d816b0e12))))))) (q (q (q (q (q (q (w 0x169450a8719046e 0x19b43bb82150c32 0x1d9409086970902 0x1d5a084c0010e8e) (w 0x19b411b87d7001a 0x1d9409086970902 0x1c6407181090002 0x1b2c441856c8213)) (q (w 0x36423f888b02c2 0x1df439884f7022a 0x43b2866d0e8e 0xce40d182c88243) (w 0x1c8c54882f71556 0x1e143b28a730e12 0x8dc090867b0a6e 0x1ddc33681090eda))) (q (q (w 0x95404d41218002 0x11c422a81ad035e 0x1cc41bf873514c6 0x4ba04dc4810efa) (w 0x162c04d845d14c6 0x16c1e685b70c46 0x1f5c3d786190f3a 0x207c3cd87990706)) (q (w 0x48434b811b0902 0x1df439887770702 0x1db400087470eca 0x1efc3a3405b8cda) (w 0x7a02dc05b0137 0xc6c2d4857902ea 0x17b42a78a8f0912 0x4542ce85a30ba6)))) (q (q (q (w 0x13dc3968947023e 0x1df439882e901b2 0x6ac3b287770e8e 0x11d432486551086) (w 0x19b411b805b0002 0x11b43c4401f8212 0x1c8c00f867b0de6 0x8dc02d855f0002)) (q (w 0x1d943c2861108ea 0x213c2cd401f8002 0x13a40168acc822b 0x4ac0cb86491146) (w 0x195402681cd083a 0x36408a872d02c2 0x16c2af866d0cf6 0x1e143bb8381046e))) (q (q (w 0x7c3a380010eca 0x2b343798632805b 0x59c0cf8a13009b 0x157c391802d022e) (w 0x43c2823700b6 0x92c5568a40805b 0x33c08b85ef0af2 0x1ebc33d861900ae)) (q (w 0x207c10a83830f2e 0x1cc401686970236 0x157c33681090efa 0x1ddc1c0823700b6) (w 0x1d1c00087650f0a 0x4540b0402d803e 0x43b2867b01b2 0x2bdc02640578cda))))) (q (q (q (q (w 0x1362af81c302ce 0x15c0268a790d2d 0xe0400f802d00ba 0x1d943c287230eee) (w 0x19b40008747046e 0x1c8a00fc53700b6 0x7c11b802d801a 0xb200fc71f0002)) (q (w 0x6143b2402d8002 0x1363a387810002 0x1e407b863b02c5 0x1c8c001804c80af) (w 0x1c62026c0010f0a 0xb404d405180a2 0x14dc3c2804d00a2 0x1460ef8162805b))) (q (q (w 0x39a02dc1850f01 0x11fc0a440cf836e 0x3de404898e81b3 0x17dc15580170731) (w 0x1ddc1c08a770ba2 0x10d41b181eb03e2 0xb6c13083e90846 0x39c03c80cf1146)) (q (w 0x54c07b8655032e 0x134049832108fe 0x273c0938123021e 0x6f43c2872301f6) (w 0x1a5c3a380d90cf6 0x43b284a30f82 0x16e200bc01f005a 0x29dc1a1883f04da)))) (q (q (q (w 0x18bc31185ef0bbe 0x77c16d8655131e 0xb9c17085d91136 0xc8423f801705be) (w 0x3ec4e78127009a 0x19ec0de87850e46 0x1a5c3be874701b2 0xb400087650f82)) (q (w 0x1d943a380e5003e 0x1c8c0018001005a 0xe29b80010f0a 0x27c00bc0ef01fd) (w 0x71403c80b702c6 0x12ac134865507d2 0x17943118341131e 0x1363a3847f14ee))) (q (q (w 0x71403c801702c5 0x29dc311898f0caa 0x13418b82c903b6 0x1a5c3ab81370eee) (w 0xb417484e1094e 0x43b2874708fe 0x13600f80030e12 0x4dc0de889700a1)) (q (w 0x74402b405181f6 0xb7c311898f0caa 0x14434b88931142 0xb4253875701f6) (w 0x43b2874708fe 0x19ec00f80030e12 0xbf43a387bf009a 0xb638c80e30007)))))) (q (q (q (q (q (w 0x1c7a026c8910ead 0xc3b682370026 0x8c34b4013803e 0xb400087650026) (w 0x2bcc25840138e12 0xddc0158acd0342 0x8e07d868103aa 0x2b2c373832903bd)) (q (w 0x7c001876d0046 0x1d94009867b1096 0x8dc01687090002 0x4e0008765009a) (w 0x72445680c50275 0x77434586548047 0x43c087650276 0x8c34b867b05d2))) (q (q (w 0x7c3ab80b50e32 0xae001876d0026 0x77c077817d11b9 0x1d9433d82e90056) (w 0x2d438c87810002 0x4c3ab80230d2e 0xae00f80030eda 0x6409d813103bd)) (q (w 0x1db43ab802b03aa 0x224400f80130006 0x2200cc0010eca 0x260b4801703b6) (w 0x62400a80970c31 0x9cc004810f0c76 0x29dc2f2834104d2 0x1cc4192848b0eee)))) (q (q (q (w 0x1a5c00087650efa 0xba40ee86550046 0x4c09d81d50cf6 0x1c6400f80030eda) (w 0x2262004c74704ca 0x7c00481df01de 0xdc0008765009a 0x205438f40098032)) (q (w 0x4e3b288910eae 0x1db400f80010392 0xb200ac2370006 0x2400a86970be6) (w 0x2632a80010eca 0x240ee8013046d 0xc3b6801f0002 0xe20183708003))) (q (q (w 0x13cc04586a30a25 0x2004c22f0526 0x206c2d340018a66 0x5642a87788027) (w 0x17fa00bc27d0eb1 0x270c2f0895f100a 0x5141528a968033 0x5c3a6401f8a7a)) (q (w 0xe2078002802f 0x16413d83fb0159 0xae110873a8047 0xf2016c16f0cb9) (w 0x28c486808900ca 0x5ec38d40038006 0x9140eb8766806f 0x1362658a2c807b))))) (q (q (q (q (w 0x154a028c0010d0d 0x4e202bc001061e 0x402885730132 0xaa4362874880f3) (w 0x26a045c0010202 0x1e603c808b00ea 0x13c1c6806b0745 0xfa027c00106de)) (q (w 0x13c248403f8ac2 0x1e401680990cca 0x1eec02682be8117 0xb7c41c85e50f3e) (w 0x25e19082c7009b 0x1cfc04b803f0e1d 0x4027802d0552 0x25c0278240812f))) (q (q (w 0x16ec01c81e6812f 0x167c3158019057e 0x4cc26b85570f3e 0x17942f485ed0ce2) (w 0xaec25d8321067e 0x15c020804f06d2 0x208c046824b05be 0x13bc50185230aa6)) (q (w 0xb450580010552 0xc200cc08b012e 0x604430403982e2 0x18c123408b8002) (w 0x18e000819f0352 0x154c046808b0c35 0xa0428e852306f2 0x13c15484ef1406)))) (q (q (q (w 0x3d4044408b8002 0xa7c11f82290622 0x22c2f880978002 0x66016804f0032) (w 0xaa421581f70055 0xae000802d0032 0xac00c84d70029 0x3600688bc802b)) (q (w 0x3426f84d90ee9 0x4375400d802a 0x663da8056802b 0x1e12015c001007d) (w 0x1e4336402d801a 0x664300403f801a 0x167c315887f1386 0x17b406680d70f76))) (q (q (w 0xcfc17f85e50bd2 0x15c2a9867b05be 0x280c3bb852305ea 0x1c643c0832109de) (w 0x25c25d82a90efa 0x1c24000804f0e8e 0x13c3a380c3012e 0xfe006802d007e)) (q (w 0x13c3a3802b0a21 0x3401f80010552 0x104288402b805a 0x13c3a3802b0eda) (w 0x26a015c02d001a 0x4015800d0092 0xb6024871c8057 0x4411833b0421))))))))) (q (q (q (q (q (q (q (q (w 0x67c0b68646807f 0xc4404682fb01ea 0x1e0414f818f0452 0x1d1c53987df0e12) (w 0x1ddc00082a90092 0x415489d08083 0x1e04024814680af 0x1043b6800100ae)) (q (w 0xac3b280790cda 0x3438c800d0f0a 0x408380188083 0x57454789428033) (w 0xe5413581610282 0x15b431785ef0b4a 0x11fc1c1849d04ba 0x19ec02e87310efa))) (q (q (w 0x1243a384ef0032 0x1243a382d30002 0xac3b280790cda 0x10400687190f0a) (w 0x142437a40198002 0x14fc157869b080a 0x157c4ef812d0a4a 0x1e1400c876d09de)) (q (w 0x1040168001001a 0x16a00cc001001a 0x64057876d007e 0x1e1402487470eca) (w 0x36000802b001a 0x6600082fb1049 0xae00081390cc9 0x34c12981e10121)))) (q (q (q (w 0x159405c84a103d2 0x14402782a90322 0x1440c5402d8002 0x1b201fc00d0056) (w 0x14bc38c404188fe 0xae416f8041009f 0x4154800d0202 0x10601f800d0316)) (q (w 0x1840f5804702d1 0xc541bc823d0112 0x9c142885b0542 0x40415c86c5056a) (w 0x4154800d0a8a 0x3402082450316 0x1302013c03f0872 0x440c5403f90de))) (q (q (w 0x400680270083 0x11e1778584804f 0x19ea028c52f0019 0x1ddc2ca8047808e) (w 0x1a74000800d0a5e 0x340278027001a 0x9400082c480b7 0x259433d80010202)) (q (w 0x1a5c32a810f0c56 0x14bc3dc855b0c9e 0x1f0423f83210fde 0x96006804f001a) (w 0x11d45668acf0885 0x87402381d50962 0xc843bb8381040a 0x11dc1b884050e8e))))) (q (q (q (q (w 0x1d4028800d0002 0x9411c81010d12 0x1443a382d30002 0x14438c402580ea) (w 0x62c013805b004a 0x40068041001a 0x7ac0b88082804b 0x27fc52d8a5911d2)) (q (w 0x1bc01940278002 0xc4031808906f2 0x22e417c81bf0012 0x2600082a9020e) (w 0x1982019c00110ed 0x444e8447020a 0xcfc23382e48083 0x16fc457404790fe))) (q (q (w 0x2494176801d04da 0x762f785910fee 0x19441cc84c91459 0x2f4010801d0bf6) (w 0x195442183f9148e 0x46408e86970012 0x1df415d84bb0856 0x343a387770602)) (q (w 0x14433d8049004a 0x240bb401d8002 0x943a38843072e 0x2600080510092) (w 0x24012801d02bd 0x11a004c0510cf6 0x1eec2f6862f04b2 0xc042cd85a30b4a)))) (q (q (q (w 0xbfc06b8194803b 0x74004846b05de 0x151419d83210ad2 0x1d1c3be82bb0976) (w 0x343bb8049004a 0x2600080510eda 0x50c483887d0101 0x8c419a800504c6)) (q (w 0x7a4250825303f2 0x1c64019819101a6 0x54c15d800d0012 0x14402480250eda) (w 0x1e0400082a9043e 0x1243a380c300a2 0x151a002c00100a2 0x147426084ed08a6))) (q (q (w 0x340878119113a 0x101c25182bb0976 0x250c28185e70c8a 0x1df41908761067e) (w 0x94154821f031a 0xaec016871905de 0x142ca867b001a 0x1443b287810eee)) (q (w 0xbbc04340098002 0x42ca867b001a 0x3600480510eca 0x1a5c24a80270081) (w 0x76210810f0232 0x1f5424a81430089 0x128c18b832b0d2e 0x1c643bb801d03b2)))))) (q (q (q (q (q (w 0x1453a8009001a 0x12415480250eca 0x1aa2002c00100a2 0x2b7c0f440098002) (w 0x240c884a104a6 0x92006c0010552 0x1243a38005012a 0x1600080510eee)) (q (w 0x1438c800d0625 0x78c00080510092 0x1ddc00080510092 0x8d4377400580a2) (w 0x191c0ed81e900ce 0xaa40c780090622 0x1440028709053e 0x1ddc3a384db0002))) (q (q (w 0x1600080510092 0x5b404480ed02ad 0x23417d802f033e 0x280c140886f116a) (w 0x4154800509de 0x22a40aa81e48013 0x10c1b88973041e 0x2bac025825300ce)) (q (w 0x96c15480a900fe 0xa2c355400d8002 0x12c10782a1056a 0x23fc030813d04a6) (w 0x128c19d800d0552 0x10a006c001000a 0x3400ec08900e6 0x62c00082a9050a)))) (q (q (q (w 0x401580090cde 0x2340bc80308013 0x94c033823b0352 0xa1400e800100c2) (w 0xaa4337800d8002 0x128c19d80090ad6 0x1423940098002 0x140ab80090043)) (q (w 0x9600288be8013 0x14c4013c4d90e9d 0x324128402b800a 0xdcc06a827f0896) (w 0x2bac54f851d0a52 0x1952016c0011406 0x7fc06a80b10dd2 0x2332017c001005a))) (q (q (w 0x3e40174033800a 0xbe0008777040a 0xb7c1d2844104a1 0x79441b807b0836) (w 0x419d84a30356 0x7141a786548083 0x81401780410d2e 0x7fc190877701fa)) (q (w 0x4019866f005a 0x2401587090136 0x140ab800503de 0xae0158008805b) (w 0xac38488190011 0x4437d4009805a 0x19ac000802b800a 0x24015402d800a))))) (q (q (q (q (w 0x6a4033402b8002 0x14015866a805f 0x19b400887188057 0x4004802b0083) (w 0x184111808c8013 0xa14501801d10de 0x22fc015c0010552 0x1dc2022c0050087)) (q (w 0x1429786d709b2 0x1b5a022c009008a 0x41548005001a 0x4a43b8400d8a5e) (w 0x1429786d7107a 0x15ac00681b908fe 0xcec00484a3008a 0x360048183000a))) (q (q (w 0x94c11e81ed007d 0x3aa01fc0010552 0x260048005001a 0x40048041005a) (w 0x154c190804c8013 0x1f24501874f0a46 0x1434002852f0eb2 0x6e429880010552)) (q (w 0x194059400d800a 0x340028026805b 0x8141e98a66801b 0x1fdc49c8243064e) (w 0x32020c6350ade 0x126c14b400d8a62 0x146c27c810306e2 0x1e442098a1b1192)))) (q (q (q (w 0x445c88f3061e 0x11e00285e2808b 0x1063fb82790081 0x360068531008d) (w 0x400286eb05b1 0xfba023c0050e22 0x1b0c40d891b12c2 0x11a024c88510d2)) (q (w 0x222023c00d0a62 0x413a86171052 0x43403b81648097 0xc40b8834b0382) (w 0xae40a980050076 0xaa415882a10546 0x208c43781b50002 0x1e9434682a905b2))) (q (q (w 0x3a2026c001000a 0x137c026404f8002 0x3400287550e22 0x362988009008e) (w 0x118422d82f10091 0x1264808750808f 0xa84129803f0071 0x9d415682b100d6)) (q (w 0xa01cc0010552 0x70445c88f3009e 0x340dc40038002 0xc3c161400d800a) (w 0x1d5c231878509de 0xfe00082a9000a 0x94c025806b0d55 0x9d40c882b910de))))))) (q (q (q (q (q (q (w 0x12e00082a9000a 0xadc34b820114e1 0x14ac29481b1041a 0x13bc1878a030502) (w 0xcc04987850eca 0xaa401f804b0e32 0x43c080050eae 0xb64a9802c807f)) (q (w 0x251c23a87bb0459 0x174510859b04e2 0xb43a3853b033a 0x195412582890142) (w 0x7f4044895701c2 0x152415888d30196 0x15542a988eb0642 0x13bc18784e5141e))) (q (q (w 0x118c04987850eca 0x61c3be80050eae 0x34019402d8002 0x139c2de89568097) (w 0x143c412404d87ea 0x37405383e7049a 0x1954570808f11aa 0x12b423a8483009a)) (q (w 0xc8447d877d0952 0x283c4a980050eae 0x136000830f09de 0x1fdc44280df0485) (w 0xd642f785df0b4a 0x1ddc102804d0c5e 0x83434b877d0eae 0x17b4020404d800a)))) (q (q (q (w 0x166c2d1879f0f76 0x12943a9804912be 0x86c12140418952 0x16943fb888501be) (w 0x18bc1ac85ef0bbe 0x139402687470082 0x12c04987850eca 0x1df40028757005a)) (q (w 0x12ec384803f0f02 0xb6000800d0012 0x34002863d0ead 0xfc2b08a1e807f) (w 0x343c0802d0e32 0x280c2948200805b 0x14d43c2803f89de 0x1d9400287570552))) (q (q (w 0x1060008781114e 0x2fc0ba80550025 0x204439b80bb05ae 0xff41e183bf0326) (w 0x83425484ad0906 0xc844ab88fb08ca 0x26bc47e8a808027 0xd642f785df0b4a)) (q (w 0xe4c02080130c5e 0x83434b83210efa 0x4e002875708ca 0x93c2e1881b12b5) (w 0x193c17582e30fee 0x73c17f85ed0bba 0x1df400987470456 0x18f2009c0050eae))))) (q (q (q (q (w 0x4c38c8781002a 0x54c00287571592 0x24384802d0cf6 0x184a009c00d0976) (w 0x232434b80cb0232 0x118c3c2830f008a 0x2b6c3b284a30ad6 0x400287570e32)) (q (w 0x41548044802b 0x5410686970c7a 0x128c286856b0552 0x143ab8adb0eca) (w 0x95a00ac0010e32 0x6c48789cd0c1a 0x44c08e805f06b2 0x6e232815b02c2))) (q (q (w 0x17b4317890f04ad 0x6e00d85a30b4a 0x36c00d83ed05a9 0x5433d8ac908ca) (w 0x54c38c832111f6 0xe4c3be80050eae 0x208c2a38784802b 0x131c43784ed05be)) (q (w 0x19144e6836303e6 0x195457886250fc6 0xe433d807d08ca 0xaa428680050eae) (w 0x2425d80150002 0x56009800d0e12 0x23f40a782f10b0d 0x1e7c3dd859f0c56)))) (q (q (q (w 0x17942f485ed006a 0xc843fb88fb0536 0x143ab84bb04f2 0x24009850d0efa) (w 0x6e000800d0e12 0xb6243800b0f25 0xd404e8aa10a01 0x2ac04281a701e2)) (q (w 0x1eec2c7858b015a 0x166c2d084830b8a 0x1b0c561845b08c2 0x16413d83fb05a2) (w 0x22e402780030caa 0x1d5c016869711e6 0xc3c286877d000a 0x5cc2da40358002))) (q (q (w 0x23ec45b8a9b0b56 0xcac36384870016 0x18a4023400b8232 0x8c2c6858f0b3e) (w 0x69a011c1a7010a 0x18bc2c880ad010a 0x9ec1fd802315e2 0x13c001865500b2)) (q (w 0x2c34b88f31172 0x1c6401a80cb01a2 0x1e143b2830f0036 0x143ab84bb0126) (w 0x4c28687090efa 0x61c0068009002a 0xe00680330002 0x1df4002802d0ead)))))) (q (q (q (q (q (w 0xbc41f983568017 0x167c315814f139a 0x17a42f687bb0fc6 0x1fdc47d85e50bce) (w 0x1df438c82790642 0x54001867b0726 0x1d5c00487090026 0x112200dc00d000a)) (q (w 0x81440b810f12fe 0x1484296877709fa 0x11943b288230562 0x143ab8ac90cf6) (w 0xc2011c00102a6 0x6ec052809f02a2 0x1ddc27e87dd08ea 0x7f40ff803b0286))) (q (q (w 0x1d9400d81cb0046 0xb4432a80930f0a 0x19ec232800b0d2e 0x143ab80031592) (w 0x1c24009801502a6 0x400684bb0012 0x3400287570a6a 0xe0068013028e)) (q (w 0x400282990571 0x1402186628013 0x1d543ab874f09b2 0x15c333400b800a) (w 0x3b2006c0030056 0x415140138002 0x6e000829e802b 0x7fa011c00103f9)))) (q (q (q (w 0x4411402b8002 0xd6000830e805b 0x8ea01cc0010fa5 0x4046403b8002) (w 0x10e00083048083 0x1d02022c00110c1 0x446340478002 0x12e000877e8093)) (q (w 0x7ea026c0010e65 0x4186404f8002 0x156000866e80a3 0xaa202cc001084d) (w 0x4008405b8002 0x14e00080528023 0x63a02ec0010509 0x4114405f8002))) (q (q (w 0x196000806880c7 0x4fa034c001054d 0x18b400e40018002 0xba035c05b00ba) (w 0x2400e804100c2 0x1bc2004c05b00ba 0x360058055001a 0x5400980510061)) (q (w 0x31c141801904be 0x4e133855f05ba 0xf4009853103c5 0x154001800b0126) (w 0x1bc4005829d001a 0x3600585350016 0x2e00688c30015 0x1db400180050fd9))))) (q (q (q (q (w 0x943c2400d8006 0x4e010800d00ae 0xb7401d825f0061 0x562af8019018e) (w 0x5429d82270b35 0x1d5c3c2804b1592 0xc840a9800509b2 0x14c4002874e802b)) (q (w 0x5600a8777002a 0x2c00680130a5e 0x4c00a8005119a 0x5a005c00b001a) (w 0x14bc00180050a62 0x1c31e40038016 0xc3ab800b0e32 0x4d2001c00d000a))) (q (q (w 0xc37b400b800a 0xe0018781000a 0xc009c0050215 0x143403582408007) (w 0x143ab8003001a 0x5629880050cc6 0x19b4004806b0cd9 0x260068055002a)) (q (w 0x2600480150065 0x1400184d10e89 0x1e2c20c8654802b 0x1c6200bc0070e32) (w 0x663c2800713fa 0x272c4448807001d 0x19442f785df0f16 0x1e1400387190032)))) (q (q (q (w 0x1a5c3048016801f 0x1c38c8321001e 0x1d5c3bb85350f0a 0x16c0018005002a) (w 0x51a004c009001a 0x260018009002a 0x3e00484df0005 0x3c00487a90005)) (q (w 0x1e1400387188013 0x1e006800f0012 0x14331801103e9 0x1d5c29a80068013) (w 0xaf2003c005001e 0x1a341348203024a 0xc84032825300ce 0x16c335800900fe))) (q (q (w 0x123400287390e96 0x14c4002874b0e72 0x1c00680030a1a 0x2600287568007) (w 0x14d4006c7230dad 0xc0048005000e 0x2c2988005004e 0x1c1f14003800e)) (q (w 0x1c445f4009800a 0x4d400180050012 0x7ba001c007000a 0xc0094007800a) (w 0x260d182488007 0x1d6450180410a3a 0x16c00d80050eaa 0x102005c00300be)))))))) (q (q (q (q (w 0x16c00d87850012 0x14f4298800300be 0x3e00580098006 0x3c006c5310019) (w 0x9ba005c0050016 0x2c29a800b000a 0x2629a80088017 0x11416580c1050d)) (q (w 0x16c00d80050346 0x3e001806300be 0x1d5c007804105b1 0xc29e805f000a) (w 0x3cc00540098012 0x32005c0050e9e 0x14d40058009000a 0x1d3c26c80098016))) (q (q (w 0x2e0028757000a 0x1ecc34b400d8a62 0x119401c80230222 0x4029867b0082) (w 0xc005853d009a 0x142407040018eda 0x1954570806906e2 0x2413482770a2a)) (q (w 0xd4014895309de 0x18ac48187e6801f 0x17a42f685030b3e 0x23ec243884d12ee) (w 0x11943d94011864a 0x24008800f0cf6 0x1cc400584390ade 0x444166400f8eee)))) (q (q (q (w 0x1a5c0a5803f0046 0xc29e801b001e 0x78c000866d0eda 0x1e043c287770012) (w 0xdc16e4001801a 0x1e140f18003018e 0x400687810eee 0x135400440018012)) (q (w 0x84000800d0eee 0x129c0054001800e 0x12445f40018002 0x11c0a680890056) (w 0x13c02c801f0a7a 0x14388874b0eae 0x1e00080030036 0x534021802d0c79))) (q (w 0x1d94027853d008e 0x400185310e32 0x343ab84a7000e 0xa) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h63 h64 h92 h108 h110 h114 h115 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612671 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z930,Z2043,Z3665⟩,⟨Z189,Z1213,Z2389,Z3963⟩,⟨Z501,Z1538,(R u63 Z2815 63),Z4055⟩,⟨Z660,Z1773,Z3337,(R Z4162 u124 124)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1036 u92 92),(R u121 Z2093 121),Z3756⟩,⟨Z332,(R u121 Z1268 121),(R Z2434 u127 127),Z3986⟩,⟨Z522,(R u63 Z1560 63),(R u121 Z2938 121),Z4083⟩,⟨(R Z719 u110 110),(R Z1867 u116 116),Z3436,(R Z719 u110 110)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3866⟩,⟨(R u65 Z434 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R u114 Z2589 114) u116 116) u122 122),(R Z4012 u124 124)⟩,⟨Z550,(R (R Z1630 u16 16) u64 64),(R u121 Z3138 121),Z4108⟩,⟨Z806,(R u37 Z1907 37),Z3519,Z806⟩⟩,⟨⟨Z172,(R u85 Z1166 85),Z2340,Z3928⟩,⟨Z475,Z1501,(R u52 Z2666 52),Z4034⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z3305,Z4128⟩,⟨Z823,(R u101 Z1996 101),Z3602,Z823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z959,Z2047,Z3689⟩,⟨Z284,Z1218,(R u63 Z2394 63),Z3968⟩,⟨Z505,Z1542,Z2842,(R Z4062 u124 124)⟩,⟨Z688,Z1796,Z3378,Z688⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1041 u92 92) u116 116),(R u121 Z2106 121),Z3761⟩,⟨(R Z375 u16 16),Z1288,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3992⟩,⟨Z533,(R u63 Z1569 63),(R u121 Z2942 121),(R Z4090 u115 115)⟩,⟨(R Z723 u110 110),(R u37 Z1873 37),Z3447,(R Z723 u110 110)⟩⟩,⟨⟨(R u65 Z129 65),Z1128,(R Z2219 u108 108),Z3880⟩,⟨Z455,(R Z1388 u92 92),(R u52 Z2600 52),Z4018⟩,⟨Z556,Z1646,Z3188,Z4112⟩,⟨Z810,(R u101 Z1934 101),Z3525,Z810⟩⟩,⟨⟨Z176,Z1182,Z2344,(R Z3933 u115 115)⟩,⟨Z484,Z1512,(R u101 (R u85 Z2742 85) 101),Z4038⟩,⟨(R (R Z615 u92 92) u108 108),Z1749,(R (R Z3313 u124 124) u127 127),(R Z4134 u115 115)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,Z3616,(R u85 (R u65 Z862 65) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z970,Z2051,Z3715⟩,⟨(R Z294 u69 69),Z1223,Z2412,Z3972⟩,⟨Z513,Z1546,(R Z2906 u116 116),Z4068⟩,⟨(R Z692 u16 16),(R Z1817 u115 115),Z3399,(R Z692 u16 16)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1066 85),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3821⟩,⟨Z401,(R (R Z1336 u92 92) u122 122),(R (R Z2483 u108 108) u110 110),Z3996⟩,⟨Z541,Z1584,(R u58 (R u57 Z2949 57) 58),(R Z4097 u124 124)⟩,⟨(R Z749 u16 16),(R u101 Z1890 101),Z3454,(R Z749 u16 16)⟩⟩,⟨⟨Z150,(R u21 Z1133 21),Z2276,Z3886⟩,⟨Z463,(R Z1392 u92 92),(R u52 Z2652 52),Z4022⟩,⟨Z564,Z1656,(R (R Z3207 u110 110) u122 122),Z4118⟩,⟨Z814,(R u37 Z1959 37),Z3563,Z814⟩⟩,⟨⟨Z180,Z1193,Z2354,Z3949⟩,⟨Z491,Z1525,(R u114 Z2791 114),(R Z4043 u115 115)⟩,⟨Z621,Z1753,Z3319,(R Z4148 u115 115)⟩,⟨Z883,Z2022,Z3620,Z883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z989,Z2055,Z3724⟩,⟨Z308,Z1227,Z2421,Z3981⟩,⟨Z518,Z1554,(R Z2911 u116 116),(R Z4076 u124 124)⟩,⟨Z700,(R Z1840 u44 44),Z3427,Z700⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1081 21),Z2170,Z3830⟩,⟨Z405,(R (R Z1340 u92 92) u122 122),(R (R Z2487 u108 108) u110 110),Z4008⟩,⟨Z545,Z1596,(R u58 (R u57 Z2956 57) 58),Z4103⟩,⟨Z773,(R u101 Z1898 101),Z3500,Z773⟩⟩,⟨⟨Z158,(R u85 Z1156 85),(R Z2325 u110 110),Z3922⟩,⟨Z471,(R u85 Z1475 85),(R u52 Z2656 52),(R Z4027 u115 115)⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 (R u1 Z1672 1) 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4122⟩,⟨Z819,(R u101 Z1986 101),Z3572,Z819⟩⟩,⟨⟨Z184,Z1200,(R u63 Z2385 63),Z3957⟩,⟨Z497,Z1532,(R u114 Z2796 114),Z4050⟩,⟨Z647,(R u114 Z1758 114),Z3325,(R Z4152 u115 115)⟩,⟨(R u114 Z924 114),Z2029,Z3654,(R u114 Z924 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z936,Z2044,Z3666⟩,⟨Z190,Z1215,(R u63 Z2390 63),Z3964⟩,⟨Z502,Z1539,(R u63 Z2823 63),Z4056⟩,⟨(R Z665 u69 69),Z1774,Z3339,Z4163⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1037 u92 92) u116 116),(R u121 Z2096 121),Z3758⟩,⟨Z333,(R u121 Z1271 121),Z2435,Z3988⟩,⟨Z528,(R u63 Z1562 63),(R u121 Z2939 121),Z4084⟩,⟨(R Z720 u110 110),(R (R Z1868 u108 108) u116 116),Z3437,(R Z720 u110 110)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1108 85),(R (R Z2196 u41 41) u59 59),Z3868⟩,⟨(R u65 Z437 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4013⟩,⟨Z551,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u121 Z3150 121),Z4109⟩,⟨Z807,(R u37 Z1909 37),Z3521,Z807⟩⟩,⟨⟨Z173,(R u85 Z1167 85),Z2341,Z3929⟩,⟨Z476,Z1503,(R u52 Z2667 52),Z4035⟩,⟨(R Z612 u92 92),Z1712,Z3306,Z4129⟩,⟨Z824,(R u101 Z1997 101),Z3613,Z824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z962,Z2048,Z3707⟩,⟨Z287,Z1219,(R u63 Z2401 63),Z3969⟩,⟨Z506,Z1543,(R (R Z2858 u115 115) u127 127),Z4063⟩,⟨Z689,Z1798,Z3384,Z689⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1044 21),Z2117,Z3762⟩,⟨(R Z378 u16 16),(R (R Z1309 u25 25) u28 28),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3993⟩,⟨Z534,(R u63 Z1572 63),(R u121 Z2943 121),Z4091⟩,⟨Z724,(R u37 Z1875 37),Z3449,Z724⟩⟩,⟨⟨(R u65 Z130 65),Z1129,(R Z2220 u108 108),Z3881⟩,⟨Z459,(R Z1389 u92 92),(R u52 Z2601 52),Z4019⟩,⟨Z557,(R Z1653 u92 92),Z3199,Z4114⟩,⟨Z811,(R u101 Z1937 101),Z3545,Z811⟩⟩,⟨⟨Z177,Z1187,Z2345,Z3936⟩,⟨Z486,Z1514,(R u101 (R u85 Z2745 85) 101),Z4039⟩,⟨(R (R Z616 u92 92) u108 108),(R u114 Z1750 114),(R (R Z3315 u124 124) u127 127),Z4137⟩,⟨(R u85 (R u65 Z868 65) 85),Z2016,Z3617,(R u85 (R u65 Z868 65) 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z979,Z2052,Z3716⟩,⟨(R Z296 u69 69),Z1224,Z2413,(R Z3974 u115 115)⟩,⟨Z515,Z1547,(R Z2907 u116 116),Z4069⟩,⟨(R Z693 u16 16),Z1818,Z3412,(R Z693 u16 16)⟩⟩,⟨⟨Z87,(R u85 (R Z1075 u69 69) 85),(R (R Z2167 u108 108) u122 122),Z3823⟩,⟨Z402,(R (R Z1337 u92 92) u122 122),(R (R Z2484 u108 108) u110 110),Z3998⟩,⟨Z542,Z1585,(R u58 (R u57 Z2950 57) 58),(R Z4098 u124 124)⟩,⟨Z751,(R u101 Z1891 101),Z3458,Z751⟩⟩,⟨⟨Z152,(R u21 Z1142 21),(R u37 Z2278 37),Z3907⟩,⟨Z465,Z1393,(R u52 Z2653 52),Z4023⟩,⟨Z565,(R Z1657 u92 92),(R (R Z3209 u110 110) u122 122),Z4119⟩,⟨Z815,(R u37 Z1961 37),Z3564,Z815⟩⟩,⟨⟨Z181,Z1196,Z2355,Z3950⟩,⟨Z492,Z1527,(R u114 Z2792 114),Z4046⟩,⟨(R Z643 u5 5),(R u114 Z1754 114),Z3321,(R Z4149 u115 115)⟩,⟨Z920,Z2025,Z3635,Z920⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u52 Z996 52),Z2056,Z3746⟩,⟨(R Z323 u5 5),Z1228,Z2426,Z3982⟩,⟨Z519,(R u63 Z1557 63),(R u121 Z2935 121),Z4079⟩,⟨Z708,Z1851,Z3432,Z708⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1103 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3848⟩,⟨Z406,Z1341,(R u114 Z2573 114),Z4009⟩,⟨Z546,Z1606,(R u58 (R Z2972 u50 50) 58),Z4104⟩,⟨Z775,(R u101 (R Z1904 u69 69) 101),Z3505,Z775⟩⟩,⟨⟨Z159,(R u85 Z1157 85),Z2330,Z3923⟩,⟨Z472,(R u85 Z1481 85),(R u52 Z2657 52),Z4030⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4124⟩,⟨Z820,(R u101 Z1987 101),Z3575,Z820⟩⟩,⟨⟨Z185,Z1201,Z2386,(R Z3958 u124 124)⟩,⟨Z498,Z1533,(R u114 Z2797 114),Z4051⟩,⟨Z648,Z1760,Z3327,Z4155⟩,⟨(R u114 Z925 114),Z2031,Z3660,(R u114 Z925 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z945,Z2045,Z3668⟩,⟨Z247,Z1216,Z2391,Z3965⟩,⟨Z503,Z1540,(R u63 Z2824 63),(R Z4058 u115 115)⟩,⟨(R Z670 u69 69),Z1782,Z3341,(R Z4165 u124 124)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1039 u92 92) u116 116),(R u121 Z2100 121),Z3759⟩,⟨Z334,(R u121 Z1277 121),(R (R Z2456 u44 44) u64 64),Z3989⟩,⟨Z531,(R u63 Z1563 63),(R u121 Z2940 121),Z4085⟩,⟨(R Z721 u110 110),(R (R Z1869 u108 108) u116 116),Z3439,(R Z721 u110 110)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1109 85),(R Z2217 u108 108),Z3874⟩,⟨(R u65 Z443 65),(R (R Z1366 u28 28) u59 59),(R (R u114 Z2592 114) u122 122),Z4014⟩,⟨Z554,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3158,Z4110⟩,⟨Z808,(R u37 Z1910 37),Z3522,Z808⟩⟩,⟨⟨Z174,(R u85 Z1168 85),Z2342,Z3930⟩,⟨Z477,Z1504,(R u37 (R u21 Z2716 21) 37),Z4036⟩,⟨(R Z613 u108 108),Z1727,Z3310,(R Z4130 u124 124)⟩,⟨Z827,(R u101 Z1998 101),Z3614,Z827⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z967,Z2049,Z3708⟩,⟨Z288,Z1221,Z2404,Z3970⟩,⟨Z507,Z1544,Z2859,Z4065⟩,⟨Z690,Z1800,Z3394,Z690⟩⟩,⟨⟨(R u65 Z69 65),(R u21 (R Z1059 u5 5) 21),(R (R Z2139 u41 41) u44 44),Z3763⟩,⟨(R Z379 u16 16),Z1319,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3994⟩,⟨Z538,Z1580,(R u121 Z2944 121),Z4095⟩,⟨(R Z746 u16 16),(R u37 (R Z1888 u5 5) 37),Z3451,(R Z746 u16 16)⟩⟩,⟨⟨Z141,(R u21 Z1130 21),(R Z2221 u108 108),Z3883⟩,⟨Z460,(R Z1390 u92 92),(R u52 Z2604 52),Z4020⟩,⟨Z558,(R Z1654 u92 92),(R (R Z3205 u110 110) u122 122),Z4115⟩,⟨Z812,(R u101 Z1938 101),Z3546,Z812⟩⟩,⟨⟨Z178,Z1190,Z2349,(R Z3937 u124 124)⟩,⟨Z488,Z1515,Z2753,Z4040⟩,⟨(R (R Z617 u92 92) u108 108),Z1751,Z3317,(R Z4138 u124 124)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2019,Z3618,(R u85 (R u65 Z873 65) 85)⟩⟩⟩,⟨⟨⟨Z35,(R Z985 u115 115),Z2053,Z3719⟩,⟨(R Z298 u69 69),Z1225,Z2415,Z3977⟩,⟨Z516,Z1550,(R Z2908 u116 116),(R Z4072 u115 115)⟩,⟨(R Z694 u16 16),Z1825,Z3417,(R Z694 u16 16)⟩⟩,⟨⟨Z88,Z1076,(R (R Z2168 u110 110) u122 122),Z3824⟩,⟨Z403,(R (R Z1338 u92 92) u122 122),(R Z2485 u110 110),(R Z4003 u115 115)⟩,⟨Z543,Z1587,(R u58 (R u57 Z2952 57) 58),Z4099⟩,⟨Z769,(R u101 Z1894 101),Z3465,Z769⟩⟩,⟨⟨Z155,(R u21 Z1143 21),(R u37 Z2285 37),(R Z3915 u124 124)⟩,⟨Z466,(R u21 Z1449 21),(R u52 Z2654 52),Z4024⟩,⟨Z567,(R Z1658 u92 92),(R (R Z3210 u110 110) u122 122),Z4120⟩,⟨Z816,(R u37 Z1970 37),Z3566,Z816⟩⟩,⟨⟨Z182,Z1197,Z2382,Z3951⟩,⟨Z495,Z1529,Z2793,(R Z4047 u124 124)⟩,⟨(R Z644 u5 5),(R u114 Z1755 114),Z3322,(R Z4150 u115 115)⟩,⟨(R u114 Z922 114),Z2026,Z3645,(R u114 Z922 114)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1010 u28 28),Z2057,Z3747⟩,⟨(R Z326 u5 5),Z1231,(R Z2429 u127 127),Z3983⟩,⟨Z520,Z1558,(R u121 Z2936 121),Z4081⟩,⟨Z709,(R (R Z1865 u108 108) u116 116),Z3433,Z709⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1104 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3854⟩,⟨(R u1 Z408 1),(R (R Z1362 u25 25) u28 28),(R u114 Z2586 114),Z4010⟩,⟨Z547,(R (R Z1627 u16 16) u28 28),(R u121 Z3041 121),Z4105⟩,⟨Z804,Z1905,Z3514,Z804⟩⟩,⟨⟨Z161,(R u85 Z1158 85),Z2332,Z3925⟩,⟨Z473,Z1496,(R u52 Z2664 52),(R Z4031 u124 124)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4126 u115 115)⟩,⟨Z821,(R u101 Z1988 101),Z3578,Z821⟩⟩,⟨⟨Z186,Z1202,Z2387,Z3959⟩,⟨Z499,Z1536,(R u63 Z2811 63),Z4053⟩,⟨Z656,Z1765,Z3328,(R Z4156 u124 124)⟩,⟨(R u114 Z927 114),Z2034,Z3661,(R u114 Z927 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z956,Z2046,Z3670⟩,⟨(R Z270 u5 5),Z1217,(R u63 Z2392 63),Z3967⟩,⟨Z504,Z1541,Z2829,Z4061⟩,⟨Z671,Z1788,Z3351,Z671⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1040 u92 92) u116 116),(R u121 Z2102 121),Z3760⟩,⟨Z335,(R u121 Z1280 121),(R (R Z2457 u16 16) u44 44),Z3991⟩,⟨Z532,(R u63 Z1566 63),(R u121 Z2941 121),(R Z4089 u115 115)⟩,⟨(R Z722 u110 110),(R (R Z1870 u108 108) u116 116),Z3445,(R Z722 u110 110)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1110 85),(R Z2218 u108 108),Z3875⟩,⟨(R u65 Z447 65),Z1384,(R (R (R u114 Z2593 114) u116 116) u122 122),Z4017⟩,⟨Z555,Z1635,(R (R Z3182 u61 61) u64 64),(R Z4111 u124 124)⟩,⟨Z809,(R u101 Z1932 101),Z3524,Z809⟩⟩,⟨⟨Z175,Z1180,Z2343,Z3931⟩,⟨Z481,Z1511,(R u101 (R u85 Z2736 85) 101),Z4037⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1735 u50 50),(R (R Z3311 u124 124) u127 127),Z4131⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,Z3615,(R u21 (R u1 Z842 1) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z968,Z2050,Z3710⟩,⟨Z291,Z1222,Z2409,Z3971⟩,⟨Z512,Z1545,Z2894,Z4067⟩,⟨Z691,(R Z1814 u115 115),Z3395,Z691⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1060 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3764⟩,⟨Z400,Z1331,(R (R Z2482 u108 108) u110 110),Z3995⟩,⟨Z539,Z1582,(R u58 (R u57 Z2947 57) 58),Z4096⟩,⟨(R Z747 u16 16),(R u101 Z1889 101),Z3452,(R Z747 u16 16)⟩⟩,⟨⟨Z149,(R u21 Z1131 21),Z2222,Z3885⟩,⟨Z462,(R Z1391 u92 92),Z2613,Z4021⟩,⟨Z559,(R Z1655 u92 92),(R Z3206 u122 122),(R Z4117 u115 115)⟩,⟨Z813,(R Z1957 u110 110),Z3547,Z813⟩⟩,⟨⟨Z179,Z1191,Z2352,Z3938⟩,⟨Z489,Z1516,(R u114 Z2790 114),Z4041⟩,⟨Z619,(R u114 Z1752 114),Z3318,Z4139⟩,⟨(R u85 (R u65 Z875 65) 85),Z2020,Z3619,(R u85 (R u65 Z875 65) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z988 u115 115),Z2054,Z3722⟩,⟨Z305,Z1226,Z2417,(R Z3978 u124 124)⟩,⟨Z517,Z1553,Z2909,Z4075⟩,⟨Z698,(R u52 Z1837 52),Z3424,Z698⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1077 21),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3825⟩,⟨Z404,(R Z1339 u122 122),(R Z2486 u108 108),(R Z4004 u115 115)⟩,⟨Z544,Z1591,(R u58 (R u57 Z2953 57) 58),Z4100⟩,⟨Z771,(R u101 Z1895 101),Z3467,Z771⟩⟩,⟨⟨Z156,(R u21 Z1144 21),(R u101 Z2317 101),Z3921⟩,⟨Z470,(R u21 Z1455 21),(R u52 Z2655 52),Z4025⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 (R u1 Z1666 1) 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4121 u124 124)⟩,⟨Z817,(R u101 Z1985 101),Z3570,Z817⟩⟩,⟨⟨Z183,Z1199,Z2383,(R Z3954 u115 115)⟩,⟨Z496,Z1530,Z2794,Z4048⟩,⟨Z645,Z1756,Z3323,(R (R Z4151 u115 115) u124 124)⟩,⟨Z923,Z2028,Z3652,Z923⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1027,Z2060,Z3752⟩,⟨Z331,(R u121 Z1265 121),(R Z2432 u127 127),Z3984⟩,⟨Z521,Z1559,(R u121 Z2937 121),Z4082⟩,⟨Z718,(R Z1866 u108 108),Z3434,Z718⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1106 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3861⟩,⟨(R u1 Z417 1),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R u114 Z2588 114) u116 116) u122 122),(R Z4011 u124 124)⟩,⟨Z548,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u121 Z3137 121),(R Z4107 u115 115)⟩,⟨Z805,(R u37 Z1906 37),Z3517,Z805⟩⟩,⟨⟨Z164,(R u85 Z1159 85),Z2333,Z3926⟩,⟨Z474,Z1500,(R u52 Z2665 52),Z4032⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z3304,Z4127⟩,⟨Z822,(R u101 Z1995 101),Z3579,Z822⟩⟩,⟨⟨Z187,Z1205,(R u63 Z2388 63),Z3962⟩,⟨Z500,Z1537,(R u63 Z2814 63),Z4054⟩,⟨Z657,Z1770,Z3333,(R Z4157 u124 124)⟩,⟨(R u114 Z929 114),Z2042,Z3663,(R u114 Z929 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
