import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2752136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 7315365933) (lf 745559) (lf 3195139)) (node (lf 9887797121270329483268) (lf 170428463505430) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 5838659603) (lf 8523341879) (lf 1062977070778040484) (lf 3359079)) (node (lf 125905424130181) (lf 1477224663142154248) (lf 17114783927) (lf 136349911810076))) (node (node (lf 13221568645) (lf 7449485359) (lf 15101255893) (lf 3293455)) (node (lf 1543675923) (lf 101717107974297) (lf 1826911) (lf 3547567)) (node (lf 153933305774088) (lf 175926021685296) (lf 9076870068535266394278) (lf 3482023)) (node (lf 56628540137479) (lf 7315529805) (lf 17114816699) (lf 123157382692916))) (node (node (lf 11208302727) (lf 3288703017) (lf 16711950537) (lf 3490079)) (node (lf 29138736029701) (lf 16845889723) (lf 140202833862875) (lf 3162443)) (node (lf 103914654638235) (lf 125907571875973) (lf 68726792429613) (lf 3359103)) (node (lf 26940786663433) (lf 6376005711) (lf 1153060609606910172) (lf 125357748158536))) (node (node (lf 40133852209157) (lf 169328817643556) (lf 16846119067) (lf 3506473)) (node (lf 117110136316053) (lf 95509714816837451367415836) (lf 123709890896033) (lf 3539287)) (node (lf 29140078370853) (lf 12027664488512367419398) (lf 131407143362735) (lf 116558433779736)) (node (lf 8560118005452542083208) (lf 14966972559) (lf 9445881521099734106334) (lf 126458199326806)))) (node (node (node (node (lf 1204359) (lf 2080894) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 1531274456545656852) (lf 3293443)) (node (lf 918828892453707908) (lf 105015777091751) (lf 139103053766813) (lf 3424567)) (node (lf 47832446984199) (lf 69823216705591) (lf 61029808136231) (lf 3539303)) (node (lf 125906229436549) (lf 13490495625) (lf 2039929) (lf 100066832859176))) (node (node (lf 13221666949) (lf 11879702695) (lf 15101255881) (lf 3227925)) (node (lf 10134659219) (lf 136901614297241) (lf 53332690001999) (lf 3293509)) (node (lf 6789122479188201341064) (lf 46734412161093) (lf 9076870067985174806694) (lf 3424633)) (node (lf 100617059377319) (lf 7315496973) (lf 68726792364093) (lf 109963377180726))) (node (node (lf 11208417415) (lf 97318390276241) (lf 1117015867253227720) (lf 3227941)) (node (lf 46731190509573) (lf 1548349) (lf 140202699612375) (lf 3293515)) (node (lf 6375563287) (lf 125908377182341) (lf 139104127590573) (lf 3506559)) (node (lf 1333088032240467976) (lf 7449731143) (lf 1153060608667254972) (lf 138551887888456))) (node (node (lf 40134926016521) (lf 101716973740197) (lf 68725987057755) (lf 3244331)) (node (lf 117110136283269) (lf 103915996946589) (lf 15436906723) (lf 3293533)) (node (lf 55528894308389) (lf 127008023060679) (lf 2023651) (lf 1245208)) (node (lf 483373) (lf 53331750412305) (lf 9445881518900173848766) (lf 139652339056726)))) (node (node (node (lf 2483101701) (lf 12684992653) (lf 1761367) (lf 3449251)) (node (lf 97317584773257) (lf 105015642742935) (lf 139103322218701) (lf 3178813)) (node (lf 118209782161559) (lf 140200551833775) (lf 1612349146650951718) (lf 3260781)) (node (lf 1026919682631049348) (lf 181425459019852) (lf 3080313) (lf 123156577386536))) (node (node (lf 1543577607) (lf 12819226791) (lf 14430052505) (lf 3375385)) (node (lf 1220629) (lf 1116994424628641944) (lf 6510338127) (lf 3293511)) (node (lf 102814874558611) (lf 55530236715013) (lf 136904835915977) (lf 3539321)) (node (lf 127004935774343) (lf 14832738501) (lf 1711436585126035516) (lf 125356540198966))) (node (node (lf 1122313) (lf 12550840499) (lf 1117015867118911640) (lf 3211559)) (node (lf 83418980732527781374738436) (lf 68723570860085) (lf 53332690051153) (lf 3244369)) (node (lf 1288081174635429910) (lf 1630279) (lf 138554371571884) (lf 109960827043856)) (node (lf 128104447402149) (lf 14027448519) (lf 210015244501054) (lf 125358553464916))) (node (node (lf 110512261111943) (lf 846777897163571364) (lf 68725987057749) (lf 3178801)) (node (lf 47830433718291) (lf 851282596235411612) (lf 195719848296484) (lf 3440993)) (node (lf 10773132750418941878276) (lf 127008023044231) (lf 1859763) (lf 98966515908636)) (node (lf 1532079) (lf 12396576851988690042896) (lf 141304358969569) (lf 136354475212896)))) (node (node (node (lf 4630683653) (lf 1433647) (lf 16577650887) (lf 3383707)) (node (lf 7674638256168252850316) (lf 9076626847213796245654) (lf 139103053717661) (lf 3408193)) (node (lf 1253401) (lf 139650796011694) (lf 131407143526567) (lf 3244399)) (node (lf 30239321546759) (lf 14631420108) (lf 17114833147) (lf 139649252048936))) (node (node (lf 2617434119) (lf 16040452239) (lf 15101239449) (lf 3490073)) (node (lf 46731190509587) (lf 12819341499) (lf 69825364418639) (lf 3424585)) (node (lf 1286173) (lf 11953940565911115702276) (lf 1117020816129425608) (lf 3391869)) (node (lf 1035927981531652230) (lf 15906480269) (lf 139105067180253) (lf 139650191573046))) (node (node (lf 40133852209159) (lf 12550824083) (lf 778331) (lf 3375401)) (node (lf 117110136283283) (lf 4094009373) (lf 193520556802128) (lf 3359063)) (node (lf 123705863938193) (lf 47833655336967) (lf 1648378493358686254) (lf 85772107743256)) (node (lf 97318121808009) (lf 14966972615) (lf 141304358887615) (lf 138552693194836))) (node (node (lf 92919001391241) (lf 846777897163456660) (lf 68725987057693) (lf 3375413)) (node (lf 30238247673863) (lf 516155) (lf 130307766132901) (lf 3391845)) (node (lf 95119098552453) (lf 44535120453701) (lf 16712130775) (lf 117658213859356)) (node (lf 4094042157) (lf 1008921229322191048) (lf 141304291852512) (lf 136354743648356))))) (node (node (node (node (node (lf 141838207991812) (lf 139653412798566) (lf 141838207991812) (lf 141838207991812)) (lf 7315234829) (lf 712723) (lf 3227907)) (node (lf 86321394720901) (lf 170427993604118) (lf 105181121517887267174711324) (lf 3522869)) (node (lf 3691175943) (lf 516143) (lf 1044961022799544484) (lf 3408231)) (node (lf 99517413499013) (lf 1477224663142137864) (lf 16577781975) (lf 138548935098396))) (node (node (lf 11074117765) (lf 4228243495) (lf 14430150857) (lf 3326223)) (node (lf 1812111379) (lf 136901614297269) (lf 53332690034775) (lf 3178821)) (node (lf 10805780631) (lf 21475344432) (lf 8781695141208057757862) (lf 3252619)) (node (lf 10846928735012546469894) (lf 6241755205) (lf 16846119099) (lf 1474612))) (node (node (lf 13355786375) (lf 3288702993) (lf 15101141145) (lf 3522847)) (node (lf 46730922074117) (lf 12550824091) (lf 123710025162959) (lf 3195211)) (node (lf 121508719730829) (lf 125908377247941) (lf 68726792233005) (lf 3383707)) (node (lf 26940786647049) (lf 7449747535) (lf 1153060609606910140) (lf 126457259802696))) (node (node (lf 40134925950981) (lf 169328817643540) (lf 1126021967399051418) (lf 3522857)) (node (lf 99516339626117) (lf 103916399665309) (lf 17248821409) (lf 3178845)) (node (lf 24741763391493) (lf 12027736546106405347334) (lf 131407076245678) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 16040714383) (lf 9445881521099734106302) (lf 1753174)))) (node (node (node (node (lf 9798992004) (lf 139654620758136) (lf 9798992004) (lf 9798992004)) (lf 12684992677) (lf 14832803989) (lf 3326211)) (node (lf 9961593105863934074886) (lf 105015777091735) (lf 123709890928845) (lf 3473719)) (node (lf 100615582834835) (lf 8523341879) (lf 196819964190790) (lf 3178861)) (node (lf 810742502202318980) (lf 8560226109437932765320) (lf 3080313) (lf 109962437656616))) (node (node (lf 13221798021) (lf 12819243183) (lf 16711950551) (lf 3277077)) (node (lf 10403094675) (lf 101716973658265) (lf 69825498701911) (lf 3342661)) (node (lf 1946378259) (lf 55530505183301) (lf 136904835916005) (lf 3449251)) (node (lf 127005338443943) (lf 14027432133) (lf 208915598770268) (lf 116560447045686))) (node (node (lf 13355901063) (lf 97318457409704) (lf 1008923978503880856) (lf 3309861)) (node (lf 46732801187861) (lf 4094124085) (lf 140202699579599) (lf 3342667)) (node (lf 6375858199) (lf 954875284611965060) (lf 130307497500845) (lf 3539327)) (node (lf 1333091880732508168) (lf 7449862223) (lf 2089087) (lf 139651399532616))) (node (node (lf 40134926082057) (lf 103916265447589) (lf 53332555816989) (lf 3260715)) (node (lf 1237015) (lf 139100905971885) (lf 1876069) (lf 3318163)) (node (lf 55528088969221) (lf 127007083520135) (lf 2023603) (lf 136349643374616)) (node (lf 163831125229612) (lf 53331750395977) (lf 9408965512754617893054) (lf 125359358771296)))) (node (node (node (lf 4630585349) (lf 15906349229) (lf 1540282755446259734) (lf 3482023)) (node (lf 6493974569610265067656) (lf 7010591510958326464662) (lf 139103322218653) (lf 3277117)) (node (lf 118209782145171) (lf 105015844192430) (lf 131407277777063) (lf 3309933)) (node (lf 1368103) (lf 1695949) (lf 3080313) (lf 1376296))) (node (node (lf 2617319431) (lf 11745419407) (lf 16711868569) (lf 3408153)) (node (lf 15944596496403) (lf 1531963) (lf 8523620447) (lf 3342663)) (node (lf 102265051635858) (lf 55531042086981) (lf 136904835915945) (lf 3187075)) (node (lf 127005875364007) (lf 15906480325) (lf 1711436585126035516) (lf 1490998))) (node (node (lf 13745036271623) (lf 12148170899) (lf 1794139) (lf 3227943)) (node (lf 83418980840616371454885892) (lf 4094074925) (lf 1585320401457348688) (lf 3375445)) (node (lf 1288081174635429902) (lf 47834058006599) (lf 1957999) (lf 125353990062096)) (node (lf 101716705222823) (lf 14966989007) (lf 1720444884026638398) (lf 126458065109076))) (node (node (lf 84122371432581) (lf 846777897163571348) (lf 53332555767837) (lf 3211569)) (node (lf 1677910023) (lf 1135011022429847708) (lf 1603340847750348836) (lf 3490145)) (node (lf 10773348923201055662084) (lf 963883583378350214) (lf 137455464104114) (lf 100066027552796)) (node (lf 12483674284) (lf 12396644407632502292496) (lf 141304224751841) (lf 138553498501216)))) (node (node (node (lf 9463472261) (lf 3288719399) (lf 14430036119) (lf 3178761)) (node (lf 7674638256168252850312) (lf 9076653869361651826838) (lf 139103053652125) (lf 3440961)) (node (lf 153933305790484) (lf 4228358193) (lf 127008828350631) (lf 3285391)) (node (lf 56628540153895) (lf 1679437) (lf 16980599003) (lf 109963242962996))) (node (node (lf 4764917767) (lf 1450033) (lf 16711852233) (lf 3522841)) (node (lf 15944596496389) (lf 16845873339) (lf 6376054863) (lf 3457353)) (node (lf 51131384569877) (lf 117111747322053) (lf 1117020815994978472) (lf 3416479)) (node (lf 1384489) (lf 8707854109071898083468) (lf 139105067180221) (lf 116561655005256))) (node (node (lf 40134925950983) (lf 837769598330101906) (lf 6376087579) (lf 3408169)) (node (lf 99516339658901) (lf 8389107757) (lf 17248821471) (lf 3424599)) (node (lf 123156108116120) (lf 56629748359175) (lf 1648386740299874350) (lf 98966247473176)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 141304358756543) (lf 139652204838996))) (node (node (lf 110512261177481) (lf 1499191) (lf 68725718556749) (lf 3391797)) (node (lf 47830433718279) (lf 8523341883) (lf 128108474179749) (lf 3424613)) (node (lf 125905692598437) (lf 44535120453641) (lf 16712130743) (lf 123155772080156)) (node (lf 7315267629) (lf 712789) (lf 141304157634784) (lf 138553766936676))))) (node (node (node (node (node (lf 1106053) (lf 2031736) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 1744981) (lf 3252619)) (node (lf 95118293082253) (lf 1396149973036613654) (lf 139103322218715) (lf 3359031)) (node (lf 5838659591) (lf 8523341871) (lf 1062975421309026468) (lf 3424615)) (node (lf 125906229502117) (lf 13490512069) (lf 16577781943) (lf 139648446742556))) (node (node (lf 13221601413) (lf 7449468967) (lf 16711868629) (lf 3178773)) (node (lf 172051) (lf 101717107875993) (lf 69825498701915) (lf 3195205)) (node (lf 10268893321) (lf 21475328048) (lf 9076843046387410583718) (lf 3375481)) (node (lf 10847144907794660253702) (lf 7315497029) (lf 1144052860663316666) (lf 136351522422836))) (node (node (lf 11208351879) (lf 3288670225) (lf 16711950489) (lf 3178789)) (node (lf 46732801155093) (lf 16845856923) (lf 140202833862871) (lf 3244363)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 1639378441399271468) (lf 3408255)) (node (lf 10920688686960707141640) (lf 5436465167) (lf 1153060609606779068) (lf 1638472))) (node (node (lf 22541666230281) (lf 169328347742228) (lf 1810525) (lf 3162411)) (node (lf 117108525670533) (lf 139100906021045) (lf 9445746397716005126304) (lf 3244381)) (node (lf 55528357437477) (lf 12027736550504854511622) (lf 139654017433774) (lf 123155503644696)) (node (lf 8560118009301034107016) (lf 1712209) (lf 9445881521099733975230) (lf 136353804124246)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 14295802005) (lf 3350935)) (node (lf 113261375774854) (lf 101717107859607) (lf 139103322218709) (lf 3506487)) (node (lf 118207768879251) (lf 8523341871) (lf 196819964190758) (lf 3195245)) (node (lf 1026919682631073957) (lf 647245) (lf 3080313) (lf 116559507521576))) (node (node (lf 7231862348606289805445) (lf 11879702671) (lf 15101255833) (lf 3293461)) (node (lf 10403111059) (lf 136901614280873) (lf 6510338135) (lf 3211591)) (node (lf 6107144219) (lf 55531042054213) (lf 128108608659657) (lf 3473785)) (node (lf 100616656707719) (lf 14832771277) (lf 208915598770236) (lf 117659958689846))) (node (node (lf 13356032135) (lf 97318457409680) (lf 1117010369560772760) (lf 3326245)) (node (lf 46732801122309) (lf 4094124061) (lf 1008928926708973774) (lf 3359055)) (node (lf 1288063580033433614) (lf 1026932878649892996) (lf 139104127393965) (lf 83572547584016)) (node (lf 1333091880732491784) (lf 7449731087) (lf 210015244632158) (lf 117661971955796))) (node (node (lf 79791760605864921497911300) (lf 103916265447573) (lf 68725718605909) (lf 3309867)) (node (lf 1677910035) (lf 139100905971869) (lf 195720318328900) (lf 3375457)) (node (lf 55528894341157) (lf 127008023109831) (lf 2056419) (lf 138548666662936)) (node (lf 1433773) (lf 53331750395921) (lf 141304359002361) (lf 126458870415456)))) (node (node (node (lf 2483134469) (lf 15906218125) (lf 14967038151) (lf 3514795)) (node (lf 7674566190327676371080) (lf 9076653869361651925158) (lf 139103053717709) (lf 3350935)) (node (lf 118209782145159) (lf 139650796044470) (lf 128108608413863) (lf 3342701)) (node (lf 30239724216359) (lf 1794253) (lf 17249018041) (lf 136350717116456))) (node (node (lf 4764803079) (lf 16040452263) (lf 15101239497) (lf 3424537)) (node (lf 29138736029715) (lf 4228358203) (lf 69825364451415) (lf 3375433)) (node (lf 119857237680274) (lf 11953868503918762827780) (lf 128108608430249) (lf 3219847)) (node (lf 127005875298439) (lf 13758931085) (lf 141304224768237) (lf 136351656640566))) (node (node (lf 40133315338247) (lf 12550856883) (lf 6376104027) (lf 3309863)) (node (lf 99516071190675) (lf 4094074909) (lf 193520556818524) (lf 3391829)) (node (lf 1288081174635397134) (lf 56630151028807) (lf 69826438291535) (lf 1179664)) (node (lf 101716168335497) (lf 16040730831) (lf 141304358985919) (lf 1736788))) (node (node (lf 110510650499205) (lf 828761849185206420) (lf 68725987057741) (lf 3244337)) (node (lf 3691192343) (lf 1564735) (lf 1603340847750348836) (lf 3514795)) (node (lf 10773348927599370608644) (lf 1035941177416278150) (lf 17114800375) (lf 109961632350236)) (node (lf 1417261) (lf 114912858284177) (lf 141304291885304) (lf 139653010145376)))) (node (node (node (lf 10000343173) (lf 4228259887) (lf 122609976533143) (lf 3211529)) (node (lf 7674638256168252833928) (lf 9076653868811560468630) (lf 8265136760400524181660) (lf 3506497)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 131407143297191) (lf 3309935)) (node (lf 56627600613383) (lf 5436448837) (lf 16980598971) (lf 116560312827956))) (node (node (lf 4765048839) (lf 3288719401) (lf 14295834777) (lf 3326235)) (node (lf 29139004497941) (lf 12819325107) (lf 8523604055) (lf 3490121)) (node (lf 10478164998020038606868) (lf 125907840344261) (lf 1941613) (lf 3441021)) (node (lf 26940786663461) (lf 1695823) (lf 141304224653501) (lf 117661166649416))) (node (node (lf 13745036271621) (lf 1482805) (lf 16846135515) (lf 3424553)) (node (lf 117108525703317) (lf 8389107741) (lf 15101305041) (lf 3473751)) (node (lf 123156108116112) (lf 56630687948871) (lf 140203773452495) (lf 100065759117336)) (node (lf 8560118009301034123428) (lf 13893165199) (lf 140204578824415) (lf 123159664394326))) (node (node (lf 7379382255801213173892) (lf 34638307581975) (lf 68725718556701) (lf 3424565)) (node (lf 47832447000599) (lf 4228309039) (lf 130307497435301) (lf 3457381)) (node (lf 99517145063557) (lf 1477224663142154308) (lf 17114783975) (lf 125354795368476)) (node (lf 4094009381) (lf 745557) (lf 3162371) (lf 139653278580836))))) (node (node (node (node (node (lf 1204357) (lf 2064508) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 51132995510293) (lf 3260675)) (node (lf 112710479126669) (lf 101717107957927) (lf 139103053766869) (lf 3408183)) (node (lf 5838921751) (lf 1040447) (lf 1892455) (lf 3457383)) (node (lf 125905692565637) (lf 13490512009) (lf 16577650871) (lf 98967321215016))) (node (node (lf 11074183301) (lf 7449600047) (lf 14430150809) (lf 3195157)) (node (lf 1812127763) (lf 136901614297257) (lf 6510338139) (lf 3227973)) (node (lf 10805780617) (lf 1613893) (lf 9076870068535266164902) (lf 3408249)) (node (lf 10847144912193109417990) (lf 7315628109) (lf 2072701) (lf 138550545711156))) (node (node (lf 13355835527) (lf 11215841098488869093392) (lf 16711753881) (lf 3195173)) (node (lf 29139004465157) (lf 9224227824150620029082) (lf 140202833862863) (lf 3260747)) (node (lf 8117414157133615890572) (lf 125907840311429) (lf 139104127590605) (lf 3441023)) (node (lf 1333091880732508196) (lf 6375989319) (lf 1139548160517701820) (lf 136352864600136))) (node (node (lf 40133852274697) (lf 1387141674136010772) (lf 53332555817045) (lf 3195179)) (node (lf 117110136348821) (lf 139100906021021) (lf 15504023779) (lf 3277149)) (node (lf 29139809902597) (lf 127007486189767) (lf 2056439) (lf 125354526933016)) (node (lf 385069) (lf 53331750412361) (lf 9445881521099197104318) (lf 138552827412566)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 120960574849172) (lf 3416479)) (node (lf 97316510998665) (lf 100617327796375) (lf 123709890928797) (lf 3522871)) (node (lf 100615582834823) (lf 140200551866551) (lf 196819494158374) (lf 3244397)) (node (lf 1026915284316102788) (lf 745551) (lf 3080313) (lf 117659019165736))) (node (node (lf 1006706695) (lf 16040468655) (lf 16711868617) (lf 3326229)) (node (lf 801725406134829203) (lf 833265998702641304) (lf 69825498701903) (lf 3227975)) (node (lf 10404369013426366930962) (lf 46734143692805) (lf 128108608659625) (lf 3506553)) (node (lf 127005875314855) (lf 15906513101) (lf 208915598639164) (lf 123157516910646))) (node (node (lf 7305658333200028598407) (lf 12282405043) (lf 1117015867253129368) (lf 3162407)) (node (lf 83417800140907063963435012) (lf 8389107771) (lf 1843297) (lf 3211601)) (node (lf 1288081172219478030) (lf 1026937276964839556) (lf 130307430383788) (lf 92368640737296)) (node (lf 101716168335525) (lf 100949364644900102929432590) (lf 210015244632126) (lf 123159530176596))) (node (node (lf 92919001325703) (lf 101716973625493) (lf 53332555767885) (lf 3326251)) (node (lf 30238247673875) (lf 139100905906333) (lf 195720318328868) (lf 3408225)) (node (lf 55528894275589) (lf 127007486173319) (lf 2056371) (lf 139648178307096)) (node (lf 1532077) (lf 53331750363153) (lf 141304359002337) (lf 1835104)))) (node (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 14967038103) (lf 3547567)) (node (lf 7674638247921714299016) (lf 9076653869361651925142) (lf 121510330736797) (lf 3375425)) (node (lf 963853893275631750) (lf 139650796044462) (lf 131407143526599) (lf 3211631)) (node (lf 56628003282983) (lf 1794255) (lf 1153058410315186360) (lf 138549740404776))) (node (node (lf 2617368583) (lf 16040583343) (lf 16711950549) (lf 3473689)) (node (lf 46730922074131) (lf 4094124059) (lf 8523604059) (lf 3408201)) (node (lf 119859250954395) (lf 11953940561512800755716) (lf 136904835899561) (lf 3375485)) (node (lf 819750800968704134) (lf 15906611405) (lf 141304224768189) (lf 138550679928886))) (node (node (lf 22541666164743) (lf 12282388627) (lf 761947) (lf 3326247)) (node (lf 99516339626131) (lf 8389107765) (lf 193520556818512) (lf 3473749)) (node (lf 88521223381137) (lf 56630687899719) (lf 69826438291503) (lf 138548129792016)) (node (lf 128104447402121) (lf 14027448463) (lf 141304358887647) (lf 136353669906516))) (node (node (lf 92919001325701) (lf 846776247694688404) (lf 53332555702301) (lf 3326257)) (node (lf 5838675991) (lf 4228341815) (lf 130307497681093) (lf 3539297)) (node (lf 99517413531813) (lf 1646665) (lf 16712130791) (lf 116558702215196)) (node (lf 3288703013) (lf 114912724066449) (lf 141304291885280) (lf 1867876)))) (node (node (node (lf 11074084997) (lf 3288719375) (lf 1108007568553853078) (lf 3178765)) (node (lf 1204243) (lf 101717107974313) (lf 9298167940976811278492) (lf 3522881)) (node (lf 153933305790472) (lf 21475344444) (lf 9076870068535266394310) (lf 3342703)) (node (lf 56628540203047) (lf 6241787981) (lf 17114816731) (lf 117659824472116))) (node (node (lf 10134560903) (lf 3288719377) (lf 16711852185) (lf 3522845)) (node (lf 46731190542357) (lf 12819325083) (lf 8523604047) (lf 3539273)) (node (lf 10478164998020038557708) (lf 125908377215173) (lf 68726792429645) (lf 3539325)) (node (lf 22542605918217) (lf 5436465223) (lf 141304224522429) (lf 123158724870216))) (node (node (lf 22541666164741) (lf 33538661720085) (lf 16846151899) (lf 3457321)) (node (lf 99516071190661) (lf 68723570810925) (lf 15101304993) (lf 3490135)) (node (lf 1351717) (lf 56630687883271) (lf 140203773452463) (lf 109961363914776)) (node (lf 8560081976655523119240) (lf 16040845519) (lf 140204578824383) (lf 125358687682646))) (node (node (lf 7379454317793297612932) (lf 170428463505446) (lf 105180088500219139439820828) (lf 3473717)) (node (lf 3691175955) (lf 516151) (lf 1062977070778040516) (lf 3506533)) (node (lf 125906229469349) (lf 1477220814650114056) (lf 17114783959) (lf 1277980)) (node (lf 7315234853) (lf 696339) (lf 3187075) (lf 1884262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa6a407c2ff063d 0x1bc2149c2930ad6 0x204631a829b8e56 0xba413c481389aa) (w 0xa5a0c1c0e30306 0x5f413c4815849e 0xc2c2e8481781c6 0xe2e29a838a9033)) (q (w 0x104a40dc73b0df1 0x47c31886190db2 0x104a40fc4ad103b 0x3141314821895a) (w 0x20963a186d89047 0x1b7430987070a1d 0x209e1ab819b0826 0x18c4414c7430d09))) (q (q (w 0x20b608d82811057 0x1cec39c482f818a 0x16ac419c6ef1063 0x20d629f847509aa) (w 0x20de2b585710a41 0x17842f385810625 0x18443a385d09073 0xa0236dc6db1077)) (q (w 0x16642e0483d820e 0x21063a18740907f 0xb54421c0bd04c5 0x208607b8820908b) (w 0x1eea423c5ed107d 0x1f5a424c43f088e 0x212642487c7087a 0x1dac3af843b0ec1)))) (q (q (q (w 0x1d0c39248499092 0x1a62425c58f0e82 0x1cd4361484d8e76 0x1b9c38d8710909f) (w 0x21462cc85c48e23 0x1d04429c7430dd9 0x1eea42bc4d710ab 0x1b72221c4430872)) (q (w 0x19e236ec7070e42 0x1cec36a48599052 0x1b6242ec6ef10b7 0x1bd4379485390a6) (w 0x19ea430c69d10bf 0x16642e14863909a 0x1ea421e87aa90cb 0x21a63a1869690cf))) (q (q (w 0xb1a435c5ef10a1 0x20a434b486d8b3a 0x21c60bb81f290df 0x21ce3b880e10eed) (w 0x1f5a43ac68504fd 0x1f5243bc7a501c2 0x1cba43cc7a301c2 0x1bce379858f0c2a)) (q (w 0xe4433686eb0d91 0x94c139487b83d6 0x2a43fc0d910fb 0xf342e6488181b2) (w 0x7ac306866e879b 0x19ec39d87268cdf 0x2216132858f1107 0x1712443c581052d))))) (q (q (q (q (w 0xbd4191488985da 0x36c06e879c9117 0x8140f940dd90e6 0x21ce39d867a8f3b) (w 0x2a42ec85d09b1 0x1614293488d84ae 0xbb4139488f835e 0xc3e18781f29123)) (q (w 0xc923a0c8690e81 0x2174204486390c6 0x15d42f6859690bb 0x224e156859690d3) (w 0x1ca244ac53d0b91 0x163444bc69b0e56 0x1c0244dc3231133 0x160414c47018e86))) (q (q (w 0x227e2448398913b 0x78a336c66d03d5 0x2222450c5350362 0x223414c48a38926) (w 0x229e3078686914b 0x2242454c5870531 0x42c0054891849e 0x7c412d48ab821e)) (q (w 0x22b6437831e84b7 0x2202457c72b0e79 0xedc1cc488181d2 0x22ce2f585f69163) (w 0x9fa45ac23b0649 0x22b413f48b78602 0x213439c48b98602 0x196a45dc31f109b)))) (q (q (q (w 0x1cac34d48bd8e76 0xecc2a848bf8cba 0x168e2d185729183 0x1c5a461c287055d) (w 0x213e2ac8391109e 0x20ec34448c5860a 0xc04255883b84fe 0x232616e8324918f)) (q (w 0x1ae2465c3070645 0x233637886b98e56 0x234626b88cf8702 0x1d32469c5990bc1) (w 0x1c8c301474d80d2 0x235e001866911ab 0x13fc281820f0aa1 0x82410781e491b3))) (q (q (w 0x103413c48db8aa2 0x5fc28085030b7a 0x237e17581f291bb 0x237a470c72b0cb9) (w 0x238e13988df85ca 0xe4400188d50d89 0xa5c16085a491ab 0x16ba472c2570ae6)) (q (w 0x21c413a48e79066 0x23ae1a488d891d3 0x1ada476c24f04e9 0x21d2477c6d50e76) (w 0x9440f948758c32 0x23ce2a384fe91e3 0x140247ac3010645 0x16742b948f78a8e)))))) (q (q (q (q (q (w 0xb9c17781f291f3 0x227e24d889e91f7 0x13c247ec2330119 0x21542e848ff82d2) (w 0x182e306860a9203 0x1b02306c253015d 0x187e1c8861f0e66 0x2302481c2c904f1)) (q (w 0x14040f285030412 0x13b2482c2ad02fe 0x2a37cc60f0df2 0x9542b9490781ae) (w 0x1b7e37a86de9213 0x1bb426a490b8d1a 0x230e13488c2921b 0x7ca43ec0d710f9))) (q (q (w 0x38c448490f84aa 0x1b6430c890c9223 0x24562cd85729227 0x218626a8861063d) (w 0x1f8a48bc2d71045 0x246e20a891987f6 0x1e8c16b88bb0b5d 0x165c0db82ad08e2)) (q (w 0x246c2f482f50462 0x147428a804d0aee 0x239e47384d49177 0x17a425087a305ae) (w 0x246e23882890546 0x165a48ec8210fc5 0x14542bb88bb1236 0xa2418948bb8a3a)))) (q (q (q (w 0x17842f485a10462 0x165c21d837307b2 0x17a248dc04d0f9a 0x10542f0491f882a) (w 0xa2418982c11243 0x246c2cb891f0462 0x247e04280969237 0x178c1ec859f0999)) (q (w 0xaf42b949238bd2 0x8c414483130582 0x246c20885971246 0x147428a84cf0aee) (w 0x10ec3ea42898a36 0x8a40e981b6857b 0xa2645d828883a7 0x16b245dc5a103e5))) (q (q (w 0xb5c45c491b909a 0x104c48582829247 0x2496255890b81fa 0x207a493c8c70f65) (w 0xd9c3e2481f81ee 0x24a415e83729253 0x1ac40f4929809a 0x24723c3c7871257)) (q (w 0x1a5c48ec6190db2 0x24be4958792925b 0x24a63f183511252 0x2022498c6f50d79) (w 0x1f8c49481af124e 0x185c31d49278326 0x24a621287d48c77 0x249e1448769124e))))) (q (q (q (q (w 0x47a499c06b0701 0x2fc3b8493581d6 0x24de15687a28ee3 0x24e628a85770b2e) (w 0x19f4308873d0b5d 0x11c433ec2d71046 0xa49cc9391277 0x1da2301c6050c06)) (q (w 0x24f649386059276 0x10240e488bd0da9 0x19ec13248bd865a 0x204e4098120927f) (w 0x2c2d28461015d 0x9a413781890ae6 0x169c0db82af03e2 0xa8c3d149418b2e))) (q (q (w 0x251603581209287 0xa8c3d988b71011 0x1ad430c86850f46 0xcb43c9806b06fe) (w 0x16924a3c1930fee 0x15cc0c5839503de 0xac14382a30696 0x14f428084ff1282)) (q (w 0x101439c85a70b56 0x2304281494188e2 0x12cc26a48c18a02 0x183c37784711012) (w 0x1014225841b1282 0xddc1a88947099e 0x249c3b48939127a 0x13428a851b0512)))) (q (q (q (w 0x14542bb85970aee 0xda41fd879e9273 0x231c3f149418f36 0x251e1b487c4918f) (w 0xa8c0c987b3118e 0x24f449c85971282 0x202428a89270aee 0x19408f42898512)) (q (w 0x24e6015818a924f 0x1c7a49ec06b06fd 0xcb43d449418cde 0xe942d549498f62) (w 0x6cc48782969297 0xd2c1ca88e4929b 0x13fc280802b0016 0x205416081f291cb))) (q (q (w 0x253e0c6824f0ae6 0x19724a8c24f04e1 0x15ca14dc4d90536 0x7cc4a682550582) (w 0x185c331465d8366 0x1a3e30b868e8cc7 0x205c4a9c2530015 0x6ac0f9481784e6)) (q (w 0x169c26785f692ab 0x23924abc5cb0512 0x31413248e58836 0x185e30b868292b3) (w 0xd2a341c8d703d5 0x140c01088d78766 0x256e0bf89050a02 0x7c40db82a311c9))))))) (q (q (q (q (q (q (w 0x94c1ca85730b4a 0x1404015800b0696 0x23b2472c04d09fe 0x233426c495d8546) (w 0xfbc14d81c492bf 0x7160358755048a 0x25c3c9829b8f8a 0x258e119822912c3)) (q (w 0x15cc47285a103e6 0x1fc12983ab076a 0x5fc0c2800b0696 0x13fc280802b02be) (w 0x258a472c04d0326 0x15440f983b9075e 0x15cc40481930b42 0x624005807f04a6))) (q (q (w 0x169c026815f030a 0x6dc0f68550875f 0xecc1a5802912ba 0x23944ad83af0a06) (w 0x1e8a1d7c5a7009a 0x15dc4ab83af1276 0x10143b4851b0a2a 0x7aa1d7c47106d2)) (q (w 0x3d43d946698cd2 0x46c0358793035e 0x1b5430786330242 0x11c43fb832d0812) (w 0xe4236ac3690f8a 0x1b543b446c58d8a 0xb8c0f946d5875e 0xab440b82e385d2)))) (q (q (q (w 0x9cc0be8952902f 0xb8c3bf48e584f2 0x15bc15d88e892a7 0xab44a988e491d3) (w 0x253a4a9c04d0356 0xa8c4ae820b0836 0x25824a7c04d036e 0x183c37784d907ca)) (q (w 0x7c01185af0e72 0x11c40c9815f031e 0x8a411981ed0592 0x16ba4adc0b1129e) (w 0x1adc4b0c60f0e72 0x1e64196806b06fe 0x17aa4b1c7cb0ffa 0x1ac3c94965882a))) (q (q (w 0x25a608f87c512cf 0x15bc4ad859504e9 0x253c118896312ca 0x2c423883510592) (w 0x57c2ca8278929f 0x1af430a86610392 0x64c3fb832d127a 0x23341be461580d6)) (q (w 0x18543c9466189b2 0xd444a9894f0f8a 0xda428d851d0aee 0x255c3d180bf0162) (w 0xa241d786050daa 0x17b440343af8ed2 0x248230ac8090c0b 0x185440488070b32))))) (q (q (q (q (w 0x22242b782768d7b 0x15dc35e46d585da 0x11cc42e46bd8a3a 0x19ec39d86329243) (w 0x9ac105818a8e77 0xac1a583b10b92 0x73c461494f89fe 0xeb404b81c49187)) (q (w 0x1ada0e2c5c908ca 0xcb449e84f51036 0x8c0e2853d0fee 0x7160af818f003e) (w 0x1e4a1d6c547129d 0x7cc1198229038a 0x16740c9854d0b76 0x1ac05f88bc838b))) (q (q (w 0x227c3fb87930efe 0x82c0c646b788ca 0x71435b85c904d6 0x15cc2cd8399075a) (w 0x10140c983511186 0x1f142cb81cf02be 0xda428d85150aee 0x7220c6c76906da)) (q (w 0x71649e86bf0cc6 0x484319860f127d 0x73e03587a3018a 0xeac1da807f012d) (w 0x16540c643ab8056 0x1ade05f877e875b 0x9ca32dc81b0cb5 0x82c13946bf804e)))) (q (q (q (w 0x1fdc19681c4917b 0x96c2b941c580d6 0x62432e85b5036e 0x1c015818709fe) (w 0x57c0e741878aee 0x1dfc239829a839f 0x8cc11480d70756 0x6dc27f82730732)) (q (w 0x19742da85b70b36 0x73c12981850ae6 0x1e4c0e281870016 0x1340c983510f8a) (w 0xdb41b487690a36 0xeb420d818d02be 0x7ca0c3c5150aee 0x6360bb825311f2))) (q (q (w 0x31413f88a7127d 0x1ecc180818d0f46 0x6ac0d7815f0326 0x256442c88b6831b) (w 0x15dc0c6800a839f 0x1e8a0c6c51b009a 0x5f40e7c7b3039e 0x57c0c381af031a)) (q (w 0x1da41d786bd0326 0x6360c981ce830f 0x91c0e7c2210b9d 0xc2fe85ff0ce2) (w 0xc8c00887c500ce 0x18c434b87470242 0x3e407786190c22 0x20bc16986850d12)))))) (q (q (q (q (q (w 0x6ec18088b9116e 0x6340c987b3018a 0xda41d786bd035e 0x22da0c6c7a30ed2) (w 0x96e31886190d0a 0x2fc47282ed0efd 0x9442b9429b8162 0x9240f9859d0757)) (q (w 0x14403381e50eaa 0x1ecc12d829b0242 0x64c0c682ad0f8a 0x1af41b4851b009a) (w 0x6bc0c38769075e 0x6362bb85150356 0xa6e13885b70ae5 0x18dc1d6c7210d75))) (q (q (w 0x184606287708b6b 0x25a344c085042d 0xa8c4a84771811a 0x1ac033874e90b3) (w 0x48440884d88e9f 0x230e1518814914f 0x71247cc5490a01 0x1e4c3d187f702d2)) (q (w 0x15cc2cd839911ee 0x64c1a882a3050e 0x1e8c127829a850f 0x23e43fb81c502d2) (w 0xa1c2cb87930cba 0x14540c9857706a2 0x71620d836d0a36 0x31413f882b0241)))) (q (q (q (w 0x2c448188b8850f 0xa1c3d1825b0242 0x1ecc3c9830100d6 0x227c36a42878326) (w 0xa6e05880bf0efe 0xabc14d825b0241 0x16543c9806b0f66 0x714143836d0326)) (q (w 0x1af40c3818d128e 0x47a0c3c769075e 0x18ca0c6c2851056 0x17f400141c590b6) (w 0x61c403425b8bfe 0x18c408f4187875e 0xa6e17f8284850f 0x46a157c7210cbd))) (q (q (w 0x11cc26a43af81ee 0x17fe40b81b68bfb 0x18d232fc0f9023d 0x1af634d86358e56) (w 0x1eca36ac3230236 0x61c48c48178536 0x227e2cc85e2830f 0xdca45cc3fb0fd1)) (q (w 0x24fe3e689038876 0x25024a3c36d0fc5 0x1744113855905f6 0x24bc3e249418b9a) (w 0x61c1a882bd125f 0x2f43bf494f8ed2 0x234c255880892a7 0x1ecc1b983d91216))))) (q (q (q (q (w 0x6bc2088351057a 0x14740268193129e 0x242e2bb81870ed2 0x1f542128947127d) (w 0x242e0c3804d1216 0xe6249fc1870fa9 0x1f8a4a3c495090e 0x24bc3f1494f884a)) (q (w 0x24fc1a884250876 0x24ba4abc1af0ed2 0xc1c18f492f86a2 0x109446387b292b7) (w 0x185449f819312ae 0x238a463c90b0b4e 0x2a471c1b7049e 0x794129840f0042))) (q (q (w 0x23940bb820704ea 0x23c42b9490b9102 0xe5c2ff849f1216 0x109421d83730726) (w 0x6ac15688e511d2 0x146c28a8577035e 0x1e4c24fc04d1102 0x140a2ffc4cf118e)) (q (w 0x1a1414148e58692 0x23a603587c48d0b 0x1a1430c8631023e 0x1da40c987e301fa) (w 0x1eb2478c43b0bfe 0xd4447887a91256 0x10ec0d985ff0ed2 0xac00545ff884a)))) (q (q (q (w 0xc9435e811e91e3 0xaec15c88b29217 0x10ec1b983d903e6 0x165c139820b084a) (w 0x6dc151824f12ba 0x15dc440849f0bfe 0x147428a804d099e 0xaec179449f918e)) (q (w 0x127c3ea45ff8426 0x1ce42d54187830e 0xb5c2d6449f8c1e 0x22ce06081208e73) (w 0x1eda4abc425127d 0x248c492c7e7124a 0x64c3b488c712ae 0x134481492386a2))) (q (q (w 0x248e49187b292c7 0x1e4a4b2c42512c5 0x70c11d896b83ca 0x984192805102be) (w 0x18c433c8697023e 0xb5c07e86850c32 0x14540c985950fc6 0x24fc4b2836d0ed2)) (q (w 0x248e49186150f66 0x135a4b2c06b1039 0x47a429c41310a6 0x231c40345b58b6a) (w 0x7bc2ea85a492db 0x17562b7865d052e 0x183e307867b04c5 0x3ac32ec11b0c66)))))))) (q (q (q (q (q (q (q (w 0x146c2bb85950baa 0x255c4b1839705ae 0x231c49f892312da 0xdf43e2467b8ed2) (w 0x1aec3f1841309a2 0x18dc30c86130db2 0xc9c07583510c62 0x16bc4b48465081e)) (q (w 0x247439b461381d6 0x184e16b83510c26 0x2c430985950ba9 0x258c1cb83670cf6) (w 0x24fc463851b0aee 0x25b43b48923035e 0x24b418f451b92ae 0x133c2fb85eb05ea))) (q (q (w 0x14741a885770a36 0x1da41b683d9118e 0x15ca28dc96d05ae 0x1e1c3cd45d584ae) (w 0x1da41a8851b0f3e 0x146e1b3836d030e 0x146c0d789230f45 0x247c3ab451b830e)) (q (w 0x211408f878300ce 0x6dc318867903aa 0x1684118874303e6 0x3f42f085e90d0a) (w 0x24943db81d3101a 0x1e5a0dbc7e70326 0x1f240db82a71256 0xa242cb87a70fce)))) (q (q (q (w 0xf741b683670a36 0xd442bb83d907a2 0x1da428e8515009a 0x240a0c3c187118e) (w 0x13449f8187084a 0x2520dbc433030f 0x6dc48c407380e6 0x61e0c3843f0faa)) (q (w 0x9fa0dbc93909fd 0x244c20941d385fe 0xc1c2e841d5895a 0xb1416185728513) (w 0xb1603b800a8587 0x1f5228dc2450649 0x82c179451d887e 0x18661fd87d48c27))) (q (q (w 0x1fbc33cc7e3086e 0xc8c43782848cf7 0x1a160c3867a850b 0x1a1435dc42b0fdd) (w 0xa8c2cb4685830e 0x1d5e16b83248db3 0x632144c4bd0511 0x1ac0e5478781ea)) (q (w 0x7b40f783168f2f 0x14ac27385248f37 0x1408b486f8aee 0x157c0f948c7800e) (w 0x23be47783829207 0xbca489c8af0df5 0x9c07189510572 0x93c35f8858923b))))) (q (q (q (q (w 0x247e089800a8d7f 0x248e03580650ea1 0x1b3c352c7350d49 0x9440c78270924b) (w 0x13414c492b83de 0xf6c2b2492d8096 0x15542ab887a9273 0x255e2738520927f)) (q (w 0x1bfa37dc72b0df5 0x1c8438349638dea 0x154c1a885288e0f 0x16c648985b092d3) (w 0x1c8437e491389ea 0x9cc15c86128dfb 0x36c13c461384ea 0x25b60d982948e43))) (q (q (w 0x16bc394c8af0e51 0x209439248af8b16 0x25be1ab858b0826 0x1f124b8c84b0ba1) (w 0x1e724b9c7e306ae 0x10c292479d8456 0x4ce099846292eb 0x9d24bbc57104e1)) (q (w 0x182c00149798ae2 0x25ee0da82988c17 0xc5a4bec1070f65 0xc44187497f8572) (w 0x26060f882f2861f 0x178a4c1c18904e9 0x8d414a49858aa6 0x166418885e3130f)))) (q (q (q (w 0x8c414c49898b02 0x174a4c5c24f102a 0x262c0f9498d8e82 0x25b24c7c5670b3a) (w 0x161440a496d8b0a 0x20544c5897e9323 0x22f645e82749327 0x26560c982f50525)) (q (w 0x1a7a4cbc2450ea9 0x1d2c190869f8d42 0x266617a82948643 0x143a4cdc30f1029) (w 0x264c139499d86ae 0x16044cd4993849e 0x93c4c488de9337 0x258e4b18638933f))) (q (q (w 0x1c12024c0490529 0x1a8432147058e56 0x1cae183889a8c87 0x26863e482dd0ee9) (w 0x179e2f385670bd1 0x230a022c04511f9 0x15ec36c45e98af6 0x17fe2dd85fe8db3)) (q (w 0x1afa038c0711141 0x41c14d46bf8546 0x230e2c2894c9143 0xa1e6c4b90799) (w 0x180400146098c12 0xe30380028c03 0x7aa303c66503d5 0x19ac0f546658cce)))))) (q (q (q (q (q (w 0x199e360839083d7 0xe42335c6c30721 0x1b241c846c18d8e 0xe4636583908d87) (w 0xf3e3a186cd079d 0x190231cc6f50c71 0x1a8431f46418dea 0x193e399864e8c7f)) (q (w 0x199a303c7330c0d 0x1cd431346678e66 0x191e39a86468c4f 0x1802350c7350e19) (w 0x1cd433246018e6a 0x19ae39a866a8ccb 0x1922314c7230c51 0x1c8c32946498e46))) (q (q (w 0x1a9e39186a68ca7 0xa357c7230d5d 0x1c6c0f540038e36 0x1b0638d86c083d7) (w 0x18b2310c6eb0c41 0x1bac354462d8dd6 0x1ac637586b08d53 0x1822363c6eb0dd1)) (q (w 0x1bac36146098dd6 0x188e34a86228d87 0x18f2326c6950c99 0x1a5432b463d8d2a) (w 0x18be34a862e8caf 0xa4a33bc6950ced 0x14dc48246959186 0x1b2e0b482648d93)))) (q (q (q (w 0x13d2366c8990649 0xbfc41e46e982d2 0x1bd62c285248dd7 0x1a3c140470d835e) (w 0x131c1cc471b8e96 0x84c2e244c78982 0x932399c54f0e47 0xc2c41e47358456)) (q (w 0x22f417982728e87 0x98a41ec56f0b42 0x221a441c58d1106 0x225c18f48c3861e) (w 0xc1c47ec58f112f 0x179411b8312920b 0x180a4a6c59911a6 0x104c20189a386b2))) (q (q (w 0x269e37587b2934b 0x2a44cc899101d 0x1ccc2e049a9821e 0x218e43182608e67) (w 0x103a4d5c46509a9 0x9c13849ad864e 0x24ae4958251004f 0x26be1ff83fd11a9)) (q (w 0x10224d8c0bf0811 0x26ce09081c5838a 0x26de23989b5817e 0x13c24afc95f0705) (w 0x2c413c89b982be 0x83c2a749bb8812 0x216c40d89ba937b 0x65c0ce86829377))))) (q (q (q (q (w 0x27062cc85e4937f 0x24ae128892b04e5 0x17424e1c0ef0c05 0x2ec09049c5894a) (w 0x272625384d4938f 0x272e2a984a10bc1 0x30c05b80f90c15 0x46a4e6c121023e)) (q (w 0x182a4e7c0ef016e 0x27344e8c05f00ae 0x215426a49cf939e 0x274e23384a5138a) (w 0x182c4eac0ef0501 0x7340e5816b0332 0x1cb24e8c9d513a2 0x13524ebc593055e))) (q (q (w 0x276e23389d9894a 0x27224eec57f1381 0x3b408d49df88ce 0x153a4f1c0b713c3) (w 0x21042e849e5876e 0x240648084d493cf 0x13241cc49e988ca 0x27b6414828093d7)) (q (w 0x1a4a416c0f51059 0x18aa0f5c2e103d6 0x11ac4ec46938006 0x13bc0b5833493b3) (w 0x27441c849ef89da 0x27c617f832293a3 0x18224f9c3b70b89 0xb2436649f58166)))) (q (q (q (w 0x1ac196838293ef 0x15c079811e93f3 0x270e07c89c293f7 0x47a4fec06b023d) (w 0x210431849ff8382 0x280e23884d89403 0x73427a805f0669 0x281e2bf85ea940b)) (q (w 0x73a504c115123d 0x8842e941cf843a 0xff43334a0b843a 0xe841e085450e16) (w 0x2352506c4d909aa 0x2c40904a0f81e6 0x284e33586ce9423 0x2856509824507e1))) (q (q (w 0x9e413b824f0561 0x47c01c81c88563 0x285e331863b00ae 0x285250cca1307e1) (w 0x136426a83c113be 0x1c2c2a24a158666 0x7ec1d08a1b8cce 0x28360fd8a0c943b)) (q (w 0x283437c832d1429 0x164c393872f10be 0x285602f81c8941b 0x13d250fc1fb1435) (w 0x7ec2a24a218032 0xcd430586aa9447 0x640904a258032 0x1a8451189ee944f))))))) (q (q (q (q (q (q (w 0x206c1f886cf0d4a 0xe8427649ef8e4e 0x1c9c40d89ef073a 0x9141bb83c10b26) (w 0x217c26a84d9141a 0x23524f7c5930e5e 0x129c50d43318662 0xcc427a4a0d83f6)) (q (w 0xc7c16482b102be 0x129c08c814b01e6 0x47c05880a1141a 0x1f1403583eb0242) (w 0x1cc431d869f0376 0xf042c987271036 0x283607a811e8663 0x136426a89ef0661))) (q (q (w 0xcc62c9872f10be 0x16ca4f7c16b0391 0x28ae2a08a2983f2 0x28b629f83330df1) (w 0x16aa517c2cf0b5d 0x129c43d4a318a7e 0x136451883c11467 0x20c4517872f10be)) (q (w 0xfc2518c5930e4e 0x8f45184925924a 0x164c39388311456 0x1a4e34980d29457) (w 0xac2198ca2b0661 0xcc426a4a2b82be 0xcc62c9872f10be 0x1432518c03b0a1d)))) (q (q (q (w 0x48251ac2210436 0x1cb251bc05f0186 0x16442778a398dfa 0x102419989ae9477) (w 0xf1c1e5850a947b 0x289e02f8a26947f 0x48408f80a10c15 0x28c2520c1c302d6)) (q (w 0x18ec3984a318072 0x29162c8811f1487 0xcd233ac6030ce9 0xe845114a47873a) (w 0x28860b58a209493 0x1c5412d8a411429 0xf9c362470b8e16 0x29064fd8a40942b))) (q (q (w 0x292e1d183a709e9 0x293605b80b30905 0x1b1436086030dce 0x9dc2b785c4949f) (w 0x287e1d38a1e94a3 0x294e511866f0e29 0x2956233846b01a5 0x1a4a52bc2fb0ba1)) (q (w 0x11bc23b8a5981e6 0x28845074a5b8142 0x283e0508455143e 0x182a510c4071449) (w 0x11541c88a4f13c2 0x297e1d384ec94bb 0x120a530ca430b25 0xcd405986a70dca))))) (q (q (q (q (w 0x482203c4071442 0xcc4258811f141e 0x18ec0e187271036 0x19aa372c5930e62) (w 0xfc4367862714aa 0x18ac52a83908c4f 0x9744fd8a410006 0x47c09080a102d6)) (q (w 0x164c398863b0386 0xc7c15b81528007 0x27ec301866905f2 0x135c00183c5056f) (w 0x90411e83310dca 0x1cbc42f86430d3e 0x47c09080a102d6 0x164c398863b0386))) (q (q (w 0x5ac08f812114b6 0x18ec198825d0386 0x2972001c5930e62 0x288c27a462b9496) (w 0x1b3c35286a1066a 0x135c31383f1016e 0x285c397885f0c56 0x46c393881b1496)) (q (w 0x18ec08f805f00d6 0x2932313c5930e62 0x288c389870b0d8e 0x189c1c7840709ea) (w 0x46c035805f0382 0x285c331863b023e 0x1c9c40d8a4b0e62 0x119c335438f8b26)))) (q (q (q (w 0x1a8451184f5148e 0x292c1f886cf0d4a 0x1c545118a3a880f 0x189e09080a10c16) (w 0x101e315840709ad 0xf14315c0ed056d 0x1ac20384b109ae 0x18ec34f82410c4e)) (q (w 0x285c397885f0c86 0x1c9c40d8a4b0e62 0x91411e838f0b26 0x289c278438f84ba) (w 0xcc4001838f080f 0x1c9c40d87310c76 0xf0c2e640038b26 0x18921c7c4af09ae))) (q (q (w 0xbec18f46278cce 0x4840508a588d43 0x9740e1816b023e 0x11e42c987310c76) (w 0x28434941c388e2 0xadc1e284d68d4b 0x3b430583910962 0x18ec34f846908ea)) (q (w 0x285c397885f0c86 0x18ec20385930e62 0x164c39887271036 0xb3c17c831e856f) (w 0x135c1e2814e880f 0x53e203887b0962 0x46c02f86930146 0x11d412e82b7023e)))))) (q (q (q (q (q (w 0x190c31d869f08d2 0x11c423c872f10be 0x9042c98731142e 0xcc400181c3047a) (w 0x70e1f783828007 0x1fda15bc0570cbd 0x5c0e440038006 0x197e0fd8a288663)) (q (w 0xf14502816b0c55 0x1a8c0a584d707ce 0x190c31d887b0c0e 0x1cbc42f87271036) (w 0xc9419182b50cc6 0xc0c2c987310d3e 0x164c398869f0646 0x190c34f814e878b))) (q (q (w 0x164c397885f0e62 0x15c34980a30606 0xf1408f811b00be 0xb6c191863b04ba) (w 0x164c398869f064a 0x11d423484790b52 0x164c398869f064a 0x5ac02f81cc829f)) (q (w 0xb8405989e0878b 0x181c33686910c12 0x5941008a3a85c3 0x18ec4fd82e10c57) (w 0x1a7c1928323056a 0x164c3988663078a 0x1a46181832285c3 0xb842c987310d3e)))) (q (q (q (w 0x7aa0a7c25d029e 0x11cc23882b50c56 0xc94191830304ba 0x53c2c987310d3e) (w 0x24c4397414f8006 0x18ae1f3836485c3 0x4840e680b11455 0x1b3e4eb81cc8d8f)) (q (w 0xc8c08f814b09a9 0x1cbc34f863b10be 0x1b9603585930e62 0x46431d86630d8d) (w 0x180c36846c78376 0x19451e83f1016e 0xe8437c43f180ae 0x27dc36346d1873a))) (q (q (w 0x1b4431d8a3707e2 0x217c26c84d50782 0x1cc4393872f10b6 0xe44d743f18b26) (w 0x18ec331811f0396 0x1cc439386d107ce 0x26cc061859312be 0x1562385c06b065a)) (q (w 0xe7449247138e32 0x26e41584715948e 0x46c03280b10e2a 0xc8c164814b0d8e) (w 0x1a7c0dd81190d9a 0x198c1e287271036 0x164c398863b0782 0x217c26a84d90006))))) (q (q (q (q (w 0x1b940a785930e5e 0xfc2158c003029e 0x1c1c39643c58e16 0xc1e243f18b22) (w 0xe3fb82b1029e 0x23520a7c3a10b55 0x28dc4ef89fb13c6 0xf1638f85588563)) (q (w 0x1b1e2f58291083d 0x28dc4fd89e30d05 0x1a7c31d84070dcb 0x21ea383c241047a) (w 0x277c517814f0782 0x1bdc39f84d909aa 0x11c4120823d0e0e 0xc0c16d86828e0f))) (q (q (w 0x101c51b89fb13c6 0x1a7c31d8323064a 0x1a0e23884d50dee 0x1354385c811023d) (w 0x1a8616786a08e2b 0x1cb611e82410cd9 0x233626b88cd0705 0x1a5a492c69f0d41)) (q (w 0x213420349b993ce 0xb6c181887b145e 0x18d434d83250646 0x22fc0e542b18562) (w 0xc6c2e849d78646 0x1bb434f88411196 0x12cc26a88e70dee 0x19a44f7860293c3)))) (q (q (q (w 0x47c17b80ef04fa 0x18ec331831f056e 0x27be2d7873f0d3e 0x27de0ca82fd13ad) (w 0x1362502c69f063d 0x26e418f48cf919e 0xbec24182cd1373 0x283e333887b0dc6)) (q (w 0xc7a50bca5710f5 0x273a510c6350d36 0xe44507874b0c76 0x283e120823d142e) (w 0x274641488e113a1 0x174a35ec6bd0241 0x26341914a239082 0xe0018804931b))) (q (q (w 0x289e31b83ad0705 0x66c278865b0391 0x1a0e38386828cb7 0x27a42e44a298966) (w 0x254435f818f041e 0x20ac4ea49e98546 0xe4430189cf1057 0x2c44d949cf8d8a)) (q (w 0x27e40af84d112ba 0x18dc15783ad0392 0xa540758193023e 0xcb4151824f102a) (w 0x28ae259880c93ab 0x2444176818f12a1 0x11c450b86149223 0x135411e824108ce))))))))) (q (q (q (q (q (q (q (q (w 0x210415786f10396 0x47c31886370c6a 0x205414a80eb0326 0xfac1f382a3049e) (w 0x63a51ec32d119a 0x1afe15189510d7e 0xfac34e885f0561 0x257c19184a70962)) (q (w 0xac623887070d06 0x27ec4f18a370c05 0xb6c2a089128e0f 0x1a3c384491382ca) (w 0x246e48d831e93f7 0x290625784a50d85 0x1b124fbc23d13ed 0x47a523c4af094a))) (q (q (w 0x20ae4e186031056 0x24f435a88410b9d 0x1c74357855906ca 0x12bc1808a41148e) (w 0x292e2398900927b 0x30c30489130cd9 0xcb423889b3016e 0x29364e1811e9227)) (q (w 0xf9c1f583fd0d85 0xeb40e589f90e5a 0x27ba52ac637055e 0x27dc2388913059e) (w 0x13b452489f893df 0x1a1c345881b075a 0x5ac415870f04fe 0x63407c832d0cb6)))) (q (q (q (w 0x72c43a86588cb7 0x5940e646598cb6 0x1ab435886650e5a 0x27e41bf83e706ca) (w 0x47c31b82af075a 0x66c19682f704fa 0x27ba0cac199032a 0x283a0f4c91303d2)) (q (w 0x11bc49e88cd07ce 0x273a13ec1e9065a 0x26cc1f383eb0186 0x274232dc9d312be) (w 0x233434b869b07ce 0x11bc13e893d0646 0x9f619689d30cb6 0x196e52a8a4d0cd1))) (q (q (w 0x2192345c2ff0f0d 0x24d414c47878bda 0x275c34d81930c6a 0x83c4a8482b8646) (w 0x201c4cf88651222 0x21d615188090c2a 0xac434182f513a9 0xcb44db877f10ea)) (q (w 0xc0dd87f70f66 0x1e6c51e89e88d07 0x201c3bf891105da 0xcb451482a3136e) (w 0x172c0dd87f70f66 0x1f1434183070966 0xc47485791252 0x21d62f689dc8d07))))) (q (q (q (q (w 0x295440382b703d1 0xbd417b819510ea 0x40cc865a832b 0x196e23881e9145e) (w 0x201c3c3853d0df1 0x1a6c18f82c90cb6 0x283431986351062 0x20244fb832d0482)) (q (w 0xdfc359862a8cb7 0x18d435c89cd13f2 0x275c34d819b0332 0x20240ca865b0646) (w 0x19620cac9f7065a 0xc040f4827d0336 0x3e40cc818c83d3 0x6540c6c30103d2))) (q (q (w 0x1fdc21287d513ee 0x1a0c3e288e90006 0x7a64948002832b 0x166437889ab1111) (w 0x47c40386150c6a 0x202417f80f50562 0x6344db877f0942 0x1fdc0f4832d13ee)) (q (w 0xc34187c511d2 0x2fc416418d832a 0x7a623884d4832b 0x107a13ec47909a9) (w 0x18ae07582b186a2 0x1966090881109ad 0x196e4dd82c912c1 0xc92341c9ed0d2d)))) (q (q (q (w 0xc1c52546b9909a 0x9e01382728de3 0x234c37cc2370ac5 0x27cc3c3481193ba) (w 0x21d60718276909b 0x632466c54f0f0d 0x1692001c003085e 0x21542e6418d88ba)) (q (w 0x267c35f491189aa 0xb8c13949138546 0x1f8a4d5c0e7127b 0x83c42c40038006) (w 0x16644cf89130b86 0x2632489c2a30bda 0x15924e7c4b3060e 0x19c0e149d187aa))) (q (q (w 0xdf41e384d68387 0x8fc34849d587ce 0x277616d86cc93af 0xc8a4f4c6f309b1) (w 0x14fc27649ed946a 0xa024f7c32b0a7f 0xd324f9c0f505fe 0x28fc26b49f78766)) (q (w 0x3d417f8154941f 0xbf40cf827e9453 0x28f60d08282946b 0x19b433486091386) (w 0xf0c1df850a9387 0x156a507ca0f147f 0x12c426b4a498e2e 0x29360d482949497)))))) (q (q (q (q (q (w 0x163a0b8c1ff02e1 0x3d414d4a558e4e 0x147c34285208537 0x10741b946858aea) (w 0x2221ecc04b07b2 0x6e04c809b0036 0xc6220ec0eb0525 0x227a18ac31503e2)) (q (w 0x196c52a43198b02 0x16144bd465b865a 0x2956196837e92f7 0xcda4bac04112e9) (w 0x63a19bc25b0d46 0x272351c275117a 0x15dc2cb4085810a 0x147c0c3852094b3))) (q (q (w 0x297625684d694b7 0x13fa313c3e70c4d 0x261a27fc52b09ce 0x6d44374987846e) (w 0x15ec02485e890df 0xcb44d84049849e 0x14ac2738a5a9363 0x14ac2cb4a638aee)) (q (w 0x3ec3054a658aee 0xe444d28a6781e2 0xf341e74a698d8a 0x104c36e850a879b) (w 0x17944c388ba879f 0x142a535c30f0bce 0xcb42044a6d8e02 0x197e32f832494df)))) (q (q (q (w 0x212c2e74a7185b6 0x28e651c858a94e7 0x15ca53ac8290e49 0x71408d4a7789ce) (w 0x2fc2398408838b 0x12ac18086da94f3 0x15741b3851e8db7 0xb5c18f4a7b8afa)) (q (w 0x163c170837e94fb 0x29fe065826285c3 0x103a540c20f0315 0x12642e34a8389fa) (w 0x2a1e2cc88a2950b 0x19fc544c6fd09e1 0x1a0e341831e9517 0xc8a546c2ff05ae))) (q (q (w 0xc042e74a8f848a 0x2a4e1d9854e9523 0x544320c6410d19 0x2a5607a89f305fe) (w 0x179254bc3010501 0x20622f0c5e10df2 0x35430646f99096 0x139c281484b821a)) (q (w 0x2a6e180831c9533 0x1306260859f08c5 0x9e254ec2130aa1 0x23dc1a585bd0052) (w 0x5fc21285030a02 0x215c2e94a9f855a 0x163c16488969543 0x2a8e17a831e912f))))) (q (q (q (q (w 0x782552c4ad09a9 0xb5c3664aa7835e 0x2aae2c3829c9553 0x2ab624685ef107d) (w 0x9d2557c1af0531 0x11942e34ab181c2 0x4ee09d831e9567 0x2ad60bf80d504e9)) (q (w 0x69a1f8c3f10a1d 0xa7c1394ab78ca6 0xa7c0bf88ec9573 0x103620685029577) (w 0x9c255ec22f0ac9 0xa5255fc17f04a2 0x15f428f4ac18b0a 0xe9c22a83909587))) (q (q (w 0x24262c28908958b 0x142c28782250345 0x2b26273870c958f 0x1832565c47112c1) (w 0xc3c18c4acd81b2 0x2b3e07e82808633 0xae40f94ad19052 0x2b4e2e285c10426)) (q (w 0x3143bf84990fa9 0x37c45e4ad5817a 0x2b662a5850495af 0x16ca564c52f1591) (w 0xf8c2b14adb83fe 0x2b6c1304add8472 0x2b6e418887305be 0x2b7e25e830712e1)))) (q (q (q (w 0x104a530ca610235 0x1b761ab899d0dba 0x2b8623c82dd11cd 0x207a510ca210235) (w 0x13c240fc06b06ae 0x290c0904ae3865a 0x740f04a438b1e 0xbd447e401d82fa)) (q (w 0x255e0d9895695cb 0x2982573c2c91209 0x1940904ae98162 0x164453a828295d7) (w 0x2bb60c288f894eb 0x2bbe2b98517083d 0x165a578c3a506f9 0x17322f8c5750be2))) (q (q (w 0xfbc26c4af38956 0x14841ed837295eb 0xcfe19f840e95ef 0x153a57ccaf70e19) (w 0x120a10ac3b9042a 0x16144ab4afb873e 0x104c4b485cc92af 0x126151804892d3)) (q (w 0x29da52dc57714b5 0xaac55a4a778aee 0x20f62cc883c956b 0x2042426c5991099) (w 0x161c36348118afe 0x29ae2c08a6a8d8f 0x2a7a577c58315dd 0x15a42934a9f8a6e))))))) (q (q (q (q (q (q (w 0x94c55a45238a46 0x21362f6884c8a4f 0xe4255ac47b029d 0x27d257ec46708de) (w 0x2a0c52849f58176 0x39c17684990b92 0x83c549840e9507 0x39c1768a510b92)) (q (w 0x1d343af4a518932 0x8540a3474d9246 0x85633783c4828f 0x7221e2c16f04c9) (w 0x234a0cec19d00ae 0xa9c2cb49238bde 0x12244444aff8af6 0x13a42b944898b36))) (q (q (w 0x2c061d985c89113 0x992581c8290505 0xad413f4a8b9516 0x2c1e110850c960b) (w 0xdf2584c3570a15 0x2c2e3978931135a 0x2c362cc85810ae5 0x48408f80a11449)) (q (w 0x1bc0d681e0944b 0x2c461ae88d4961f 0x33a589c57f083d 0x5d258ac25b0c4a) (w 0x157c2914b1783ee 0x15f448185289633 0x2c6e1f787c49207 0x2c762bf84c5083d)))) (q (q (q (w 0x173255cc24f1571 0x1acc1b144b5896a 0x3dc08f43638c16 0x135c1cf84d4963f) (w 0x2c8e1f3887a9643 0x2c963b584270fc9 0x2c94212843f0ec5 0x2c9e3cd8190964b)) (q (w 0x692594c51d0ed1 0x1b9a595c6090caa 0x1b9e57d86c18d82 0x2bee18384b30ba1) (w 0x2cb630486550345 0x54605080a302a1 0x90e50c824310f5 0x1482597c8370531))) (q (q (w 0x2cc627381af0a5e 0x1d2a055c0ab08c5 0x28161838afb140a 0x186e036825b0c35) (w 0x2bfc2cb85750f71 0x19a432981a295f7 0xc9417b872c9667 0xec45804b35863e)) (q (w 0x78c00f81dc8763 0x2c064aa8522803f 0x11fa59bc2a11315 0xbc223fc6670dc6) (w 0x2542333c1ed03e2 0xdc429246e3853e 0x1b1259cc5830362 0x243a59dc4a90946))))) (q (q (q (q (w 0x243e14988c30352 0x2cf606f82a11305 0x1a0a59fc30f0bd5 0xb5453f4b4185fe) (w 0x235619488d494ff 0x2cc2557c585155d 0x10c1b94b318b0a 0x1484026851e8087)) (q (w 0x2d0e0888298809b 0x4724b1c96309d9 0x66c0e54b45818a 0x2d2607e8412968f) (w 0x27a20dbc1b70a01 0xa8413a4b4b88ca 0x1b6c2094b4d849e 0x123c27246db8956))) (q (q (w 0x1cc43478ace89cb 0x2d4612f8408969f 0x19ba5a9c24f0529 0x19a25aac2cb05a6) (w 0xbd420e46498c92 0x2d5e380899c883b 0x9ca456c8ad159d 0x1c6c2e94acf81c2)) (q (w 0x2d6625580fd0602 0x2d6e56386090ca9 0x12ac36d85091075 0x1b6e07e830116b2) (w 0x2bcc3a387051611 0x1d1e062860e8e0b 0x206235ec6bd0649 0xc0407e871b8e36)))) (q (q (q (w 0x20ee0b482609033 0x22fe19288bf0399 0x2d22023c04706e9 0x3bc08d4b498956) (w 0x13c40b884ec96b3 0x12bc2aa85cc82e3 0x2d7e396879696bb 0x5960b282410399)) (q (w 0x13621f9ca1307e5 0x284e1f583830746 0x91c03080590ce9 0x2d8617d85ce8ceb) (w 0xdf25b1c06b0705 0x11bc26c4b658656 0x3f4019828296cf 0x694332865096d3))) (q (q (w 0xc1417d866c96d7 0x1be625e86f896db 0x14325b7c3c310f5 0x241a5b8c223044e) (w 0xb645b6490781c6 0x3dc5304b738d9a 0x2dde2f789c096eb 0x143428783c90ab5)) (q (w 0x2dee02b811e96f3 0x2dec3014b7d81f6 0x2dfe2a085ac96f7 0x7240e6821b034d) (w 0x72458b81ca834f 0x16142c08802962f 0x2dcc44d4b818532 0x5b41334b738e5a)))))) (q (q (q (q (q (w 0xb6c5bf4b8385a6 0x1db42f78a8696ff 0x1d6c3b2876f0eb2 0x2e16150899a950f) (w 0x22425c3c0d50015 0x2272448c0db0542 0x2adc334489d8542 0x2e260da8524956f)) (q (w 0x732198c00f0661 0x22725c5c00f002e 0xb4c133489d849e 0x160414e4b8d82c2) (w 0x1fac249877c971f 0xbe418186688efb 0x160418789c09723 0x16642e087b30a92))) (q (q (w 0x2e562f787ee9727 0x1baa5cbc59b0731 0x2e662c887310d1e 0x16e1ac805b06fd) (w 0x1ebc12782a104e5 0x2e7617e866c9737 0x2e7e24284910731 0x2e861e383c106f9)) (q (w 0x2e8e2b582511299 0xb25d2ca31158d 0x14bc54c402d8106 0xb2c169866c8107) (w 0x1d9406287a09533 0x2e9e5d182748f43 0x18443ac80cb0eb5 0xfd41b3838a8197)))) (q (q (q (w 0x124c47d885086cf 0x3f4530438b8bde 0x184616788fc87eb 0x2932041c17f0105) (w 0x14c08f475b861e 0x2ea61888ad2949b 0x1b8a260c4c10731 0xf7c26646e382fe)) (q (w 0x243a5d5c9c1113e 0x82c2e4490f861e 0x2ebe2af889e975b 0x1da25d8c5ef100d) (w 0x95c5574bb3818a 0x2ede0fb8324976b 0x6925dcc4730f09 0xcbc1bf41a58446))) (q (q (w 0x2ef60d78ac09777 0x23525dfc8df12a1 0x30c305432f865e 0x73c18e48d5816e) (w 0x2f0610781f2863b 0x5ca5e1c6530d89 0x994131817383fa 0x2f161cf837c84cb)) (q (w 0x1d0e398868f0e85 0x2bde2998af70a49 0xa225e3c9390a41 0x182236fc6df0e92) (w 0x8dc49c4bc981f6 0x21462f688509797 0x14cc41b8bcb0e19 0x15ec14c85710526))))) (q (q (q (q (w 0x2f362998a589797 0x1c825e7c17b11f1 0x15240f9472185da 0x25dc47c81f297a3) (w 0x79411488df157e 0x1bc00541e583c2 0x2afe46b85008453 0x23325e9c6031675)) (q (w 0x11143f748cd909a 0x7960bf81e4888b 0x1dfa5eac4730efd 0xa446b4bd788fa) (w 0x224a46bc5030a02 0x17425ecc5750bda 0x9444384bdb860a 0xb8c438c27304f2))) (q (q (w 0x2da65b4811e97bb 0x47a364c3890d91 0xd2c46c4a27944e 0x2f8611b88fa97bf) (w 0x47218ec3050639 0x154c2914be380b2 0x2bde0d78af697cb 0x28125f3caa3052d)) (q (w 0x176441b4be985ae 0x2fae0d78aaf0526 0x2faa5f6c92d0015 0x11b443d4bef8a66) (w 0x180c5c84bf188f6 0x2bde2bd8af697e7 0x2fd63408639075d 0x2f325fbc10b0531)))) (q (q (q (w 0xbfc4174bcd854e 0x1c341c381e2905f 0xd7c5884bf9835e 0x2f961a88be49623) (w 0x17125cec2f71739 0xf7c4e04bfb91f6 0x178e2cc85e31383 0x140a5fec2350525)) (q (w 0x14825ffc3410312 0x2f1c2924c018abe 0x30162a785c69807 0x5ce4ac81731045) (w 0x15f40f989551801 0x23ce19e88f29803 0x13ba597c585165d 0x64c5f24c078dfa))) (q (q (w 0x30262af831897cb 0x92a44fc563113d 0x302e04e8095045a 0x2f421f4c3e909ad) (w 0x126c2e04bd18b3a 0x1b0c5b645c18a8e 0x19660358658981b 0x23ec2e28bd10b91)) (q (w 0x227e2f1889e97a3 0x1722178c2b905e1 0x303e47d81f30a9a 0x23e235ec06b0d79) (w 0x18c25d6c549175a 0x157c4ab4c1195a2 0xfdc04383ba9827 0xfde2a3833d0936)))))))) (q (q (q (q (q (q (q (w 0x2cf260ac4c91625 0xa945874b3d849e 0x1ee03d8366961f 0x2cfa1b3c1fb14a5) (w 0x160c20f4a538b02 0x2fbe1538bee967f 0x2fe25d1c24f1745 0x3d44174bf98a6a)) (q (w 0x2c1e0cf8b06905f 0x21f260bc0bd16e9 0x83c5494c1985da 0x15bc2e3840f09fa) (w 0x39c13c849904e6 0x2a0c52844fd85da 0x2a0e489880894a3 0x19fa60dc0670241))) (q (q (w 0x15bc14e467f980e 0x12c48745678ace 0x243e4fd850e8adf 0x9c4432892b1781) (w 0x93c1508989133e 0x1ade35b876890cb 0x24ae2f685751299 0x139c295855d0d09)) (q (w 0x20a431a8b688d0b 0x21c24c4c6970d36 0xe7419b49fb91be 0x15a42b88296866f) (w 0x2da6062811a8ad3 0x30025e0c56d0b89 0xc3c560857104aa 0xb545024c07835e)))) (q (q (q (w 0x1b2e43986ca983b 0x307e03581210c66 0x17442e6838f1189 0x231637b874b1642) (w 0x308630c843b1009 0x1e4c3fb8c1f0f89 0x1fba60fcc210f46 0x20143ea8c21886e)) (q (w 0x307e60f87689847 0x3032612c3fb0579 0x19642e98b2107ce 0x18c442084ab096a) (w 0x1ac090863b0dee 0xacc11e887a896b 0xb240f9846b0d7a 0x2f442e28bad0efe))) (q (q (w 0x135459083e708ca 0x166460984ad0cb2 0x2e3425a86151012 0x18cc31d88730dee) (w 0x1f143d9806b0242 0x154c29584e70b4e 0xfec6118c2514c6 0x1e8c3c98805183e)) (q (w 0x1ac52144b58ed2 0x1664391883e8d7b 0x2eb6165872c8e47 0xd8a25acb750969) (w 0x6cc0f94bd18792 0x12d625a8768981b 0x182260fc3051135 0xd0c2824c2382ce))))) (q (q (q (q (w 0x2fbc5e54c278a8e 0x2a92614c1af054e 0x3dc08d863b0dee 0x21044b44c2b88ca) (w 0x202c08d8631104a 0x12b42cc80f7179a 0x6bc2c28bc10b8a 0x2bdc025870c92d3)) (q (w 0x83c0c84af78a66 0x1b525e0c1dd003e 0xa5417a8bc10476 0x15b42b884e70b8e) (w 0x30a421d80eb15ee 0x16142088533054e 0x10044624c2d835e 0x30b44024c2f8956))) (q (q (w 0x12d430c8c2b12d2 0x30ae11581f292d3 0x81c2b88ac10572 0x30a421d81dd15ee) (w 0x30b60d78533054e 0x25a4618c2c904c5 0x8ec5e0496997ea 0x1a743bd8323150a)) (q (w 0x46c510863905aa 0x231c3cd8191185a 0x15c4273829505ea 0x2f2c57b80eb0ada) (w 0xa9c5e688690876 0x18644b487f10a66 0x12d40d785850822 0x2f323f8c7b30f46)))) (q (q (q (w 0x161457c45f38be6 0xa244054969835e 0xfec3eb848d10d6 0x202c164865c9017) (w 0x3dc1d786311082 0x18c22f9c5f30f4a 0xc1c25e83af13ce 0x1ed421b87aa8f4b)) (q (w 0x12d41fd87f10be6 0x83c10481de896b 0x139c0c088e48be7 0x12d65ba84b48fe3) (w 0x17bc1c587231811 0x3c45e4438b891a 0x19b2078c3c50236 0x13c2166c2cd05b2))) (q (q (w 0x2104144480b8026 0x12d625a876895f3 0x17325a7cb4f0b1d 0x2f065a48b0317ca) (w 0x18c45e4c8290dd5 0x99a5f2c3af1797 0x12d25dbc2d3176e 0x21045e044b597ca)) (q (w 0x2f0625580fd104a 0x104a5fac2ff1159 0x4260848283007a 0x2fea25ac4b50ed1) (w 0x154c2e64bfb8932 0x2b7c4024b319662 0x30ce1a18398985b 0x17344d283c90e25)))))) (q (q (q (q (q (w 0xd6440e43c98826 0x1004534435980b2 0x2652389c4ab07ce 0xe741bf499581d6) (w 0x1ac02b8bd0986b 0x2f4608f84130b9a 0xf221acc0fb06b1 0x1d2c14443c997b6)) (q (w 0x30de07e8a970d1e 0x30a62998c2915fd 0x2b0455388c7164d 0x47c2b884e700a2) (w 0x6bc614843b15ee 0x14cc2e58411054e 0x1ecc61480eb185a 0x2be66168af90c62))) (q (q (w 0x1f52486c4ab1219 0x30b257cc3fb15f2 0x18ec4624b279842 0x210405a80c117a2) (w 0x1e4c41284ab0802 0x1c4c26b48c58a0e 0x12ac498885f1426 0x231607b88c48e27)) (q (w 0x259c509c43b0f89 0x3dc4628631023e 0x2c9c57c8c2d096a 0xf22462cc370c32) (w 0x2a1e4c8251082 0xf241434af99712 0xf2646287a2850f 0x1dfc3f7838b0f65)))) (q (q (q (w 0x12d405e83c91012 0x1cc434789a68717 0x9ec40288c58b1e 0x30245fd438b8716) (w 0x269e2cc84990e46 0x1f52593ca990d99 0x20221c5c3fb0716 0xddc22743c98792)) (q (w 0x2f461c584cf0822 0x153a604c55d1865 0x2c6447d8a850be6 0x103c19f83850676) (w 0xe2429a84990b32 0x1f1419dc499081e 0x10442274389835e 0xefc50c4535899e))) (q (q (w 0x100441089271642 0x1e4c07b84ad14ba 0x18ec5e880b10712 0x217c39288250e62) (w 0xe2c4a9858f0e5e 0x1fda1c4c3c9096a 0x113c19f879311fe 0x133c208840f064e)) (q (w 0x163c393881b0932 0xcec0c98816867f 0x3dc2c787310d1e 0x2c41c48535067e) (w 0xf2425a838b12a6 0xcee1fd87d5100a 0x17b405e89a70efd 0xe265fa87ae867f))))) (q (q (q (q (w 0xe2e1c983950999 0x17b4531855f17f5 0xe241c587330b32 0x171416482e7129a) (w 0x17b419f877f0932 0x104421b83c90b32 0xcec2bb84b5017a 0xcee3d182e78c32)) (q (w 0xcfe23286f31549 0xe2612d862501a1 0x41630181051349 0x285219dc33b0ed1) (w 0xe2e59084d713b2 0xf26152810b1769 0xcec25ac4390fdd 0x14d63cd8734899b))) (q (q (w 0x1f522f9c0b11359 0x29d2266c3fb099a 0x185c42146f38336 0x1bca39ac5910e62) (w 0x17cc37446f381fa 0x1ba61f58b648be7 0x2a52163c135058d 0x3ac36e48178146)) (q (w 0x210e14a82970326 0xa0a2dac5b50701 0x1ac58f48ff921e 0x103c19384ec921f) (w 0x206c07e8a610162 0x23fa4a9c5910e4e 0x23fe0cd835701fa 0x14f424689530fed)))) (q (q (q (w 0x304408f4953955a 0x1d340e649a781fa 0xe9419a49ad932e 0xfac1f38390942b) (w 0x2a561668b3494eb 0xfac23bc47709b1 0x2d9611e83229633 0x2dca54aca9505fa)) (q (w 0x7325b9c9d90d86 0x18c27a8383143a 0xcac02d860902d6 0x41c38d405b8d86) (w 0x93c2b941078616 0x2a92185c5990b02 0xc145b2432b8dda 0x206c2f986ca860b))) (q (q (w 0x1fdc41d87a28be7 0x1cc430b87930d97 0xf9c02d471b8b26 0x1ecc3e28b350806) (w 0x1fdc2d38865087a 0x2740288b1e80b7 0xee402d876902b6 0x166441f846b0e66)) (q (w 0x1e4c4cb88090efe 0x18ec26a84d707ca 0x24c4393881b0cc6 0xc9411d872f10be) (w 0x29442c987310d3e 0xcfc25682c90e36 0xcfe528877e80b7 0xe3c3c986cb16e6))))))) (q (q (q (q (q (q (w 0x217c39886171642 0x21042558a570e5e 0xb2402d85930e4a 0x17142328aa480b7) (w 0x1cbc42f88090b32 0xcfc3d143b98b26 0x1fdc2f98b73067f 0x164c397885f0e4e)) (q (w 0x11941c785c90a7a 0x1cbc42f84d51642 0xee42558a570f26 0x16c2c987251082) (w 0x424611826080b7 0x1f12084cb9d0806 0x21ec1f385f3887a 0x16045d5845305f2))) (q (q (w 0x2c8417a81090f66 0x209442f831f09ae 0x90434f868f0c2e 0x1cc4392872f047a) (w 0x426208858f0d9a 0x11ac1f382f910f5 0x217c26a84d71642 0x23f42c982410e5e)) (q (w 0x1dfc10c87c50d9a 0x1e8c52888df087a 0x12b43c982c90212 0xefc37341099012) (w 0x16045d584531042 0x135426b8b2105ea 0x217c47e87b30e6a 0x1c9439786f3104a)))) (q (q (q (w 0x1e8c19d858f0ffe 0x1e4c1fd84110b4e 0x27fc19244538ed2 0x1c9434f863b1606) (w 0x1b2e2c780fd0e62 0x9b418584f7081d 0x114c36587b3133e 0x4243b48793107e)) (q (w 0x16e02d82c91012 0x178c2c086cb0f65 0x1254430839905ea 0x1e4c02d8465090e) (w 0xb2440481090ed2 0x1004361405b895a 0x2c845b6838f0213 0x1a7c420885f063e))) (q (q (w 0x1cc4392872f0482 0xb24255858f0d9a 0xee202dc05b0f26 0x16e3f7805b15be) (w 0x412185c0e11735 0x120a080c9a50202 0x17c53341058d82 0x114e02f89c68773)) (q (w 0x1b9a241c05f1165 0x8f444d44878802 0x178e1df882089ef 0xb6616c82410649) (w 0x2d5c28581970ab5 0x2d32360c70106ae 0x57c0b387a310f2 0x403186c1034e))))) (q (q (q (q (w 0x1b1432a871d0202 0x172c3d987930d86 0x17e4256882507f6 0x2a9452e846b07ce) (w 0x198c26785891792 0x217c58c87250e62 0x104a031c5930e5e 0x1b061ab8167974a)) (q (w 0x18e267806300b5 0x1b2e251846b09a9 0x18e21e80630f89 0x135c59083e7090d) (w 0xfec2d386f389aa 0x12b43e2872f10be 0x18e21e80630b26 0x1da41f3845314d1))) (q (q (w 0x1cc431d87c50f26 0x135c3658725104a 0x164c397885f1642 0xd458883628e37) (w 0x208458f80b3077e 0x2094398863b16ea 0x1cbc42f86cb0e4a 0x18ec3c9876908a6)) (q (w 0x217c59084d70e62 0x1c6c1bb85930e5e 0x121a229c4ad00c6 0xfec2d387690bc6) (w 0x2094590845300c6 0x217c26b84d50e4a 0x18e25685930e5e 0x174a063c0c70789)))) (q (q (q (w 0xaac4fd430d861a 0x31c08086c488a7 0x1cac50582cc818f 0x21e4229410192b6) (w 0x1b2c06344538f46 0x121e2008104818f 0x6a440483111581 0x1e8c2298101049e)) (q (w 0x185c34f83fb018e 0x1c9442088250e62 0x2c8436586c3054a 0x1cbc42f84d707ce) (w 0x194c36087ff0b26 0x1ecc24386cb0d8a 0xfec2d383e70fee 0x1c0441280630376))) (q (q (w 0x135426b8b210e4a 0x2e642c9872f10be 0x15bc40440c78be6 0x2cc45648969179e) (w 0x1b043ff84e70a5e 0x1ecc15283910cae 0x135459083e708d6 0x20940dd841109ae)) (q (w 0x217c39288410e02 0x18c1bb85930e5e 0x169c3798b99018e 0x164c397885f07f6) (w 0x89452440c78be6 0x406584899d0cd6 0xe041be80130671 0x31e25680c688a7)))))) (q (q (q (q (q (w 0x114e22986a71675 0x182a243c2d511f9 0x104a2b7c0c1016a 0x2c6459d84d706f6) (w 0xefc2358a4e8bc7 0x135c26a8b210826 0x2cec1f6847688d7 0x18742f1806d08d6)) (q (w 0x3c05986030c02 0xfb6063876880db 0xa7c175875b11bd 0x1b9a235c581049e) (w 0x305c200882106ba 0x169c2c88725104a 0x135459083ed07f6 0x164c397885f09ae))) (q (q (w 0x1b4201869288ef 0x46c209800f006a 0x1cbc42f80f7023e 0x1cc431d8725104a) (w 0xfec0dd806d8b26 0xfb403184770b4e 0x22cc0b7880a88ef 0xcec23b87fe8c3b)) (q (w 0x1b2063c4ad018e 0x18c0dd80c704ba 0x12b41f685a707f6 0x149c11481e480c7) (w 0x3002036c7690556 0x31e2cc857d0756 0x1da20f2c0630fdd 0x18ec48742298872)))) (q (q (q (w 0x1f141d5c5930e62 0x7943c984390ed2 0x11de21a81e487db 0x10f43b4452787da) (w 0x1a9e05883ae8caf 0x1b063b4843903c9 0x2cb2365c01906fd 0x1bce286850b06be)) (q (w 0x1bca078c0b501e1 0x68c32a80f10c3a 0x2dc4286850b06be 0xd5c2018b5a81e3) (w 0x16045ca898486bf 0xbd43d9880901e2 0x6ec03188090b32 0x1cc430b863b0a4e))) (q (q (w 0x1c9438087271036 0x3c617f86c10b26 0x21ac3d9846b0f45 0xbfc0788809091a) (w 0x21aa078c52703ca 0x794404848d112e 0x3c656f87f701e2 0x27ca235cadf0fe9)) (q (w 0x18762c987310d1e 0x17bc5c98547098d 0x1bac2468809155a 0x164c398868f03ca) (w 0x3c63ff80f115be 0x18c02d8b950fe9 0x133232ac58d0e86 0x2d3a266c0f100c6))))) (q (q (q (q (w 0x225c13b46eb8602 0x1c6e4748b1e8de7 0x78a38ec6bd0f89 0x2022399c1df04d6) (w 0x1bac36081e512a6 0x16145a947358d82 0x17bc5d74743853e 0x237c3a187b90afa)) (q (w 0x2b9417582e512aa 0x2ae43dc47438592 0x1cd456f874310d6 0x13340f2848d01e2) (w 0x1cc431d86a70a4e 0xe220f2c6c10b26 0x26a44c543898142 0xa842db88df0baa))) (q (q (w 0x1ebc1858b3d0b0a 0x16c266865509ce 0x16e03180f103ca 0x18ec02d890f0ec9) (w 0x1efc3c885930e62 0x31c235405b80c6 0x16c2978bcf099a 0x3c40f284e700c6)) (q (w 0x6241a4850480b7 0xc2e487876880c7 0x25d441b822f03bd 0x1dba0efc95503e6) (w 0x1bac404446b8df2 0x2a235c7b308d6 0x15ac129825103be 0x10e455d846a83bf)))) (q (q (q (w 0x2f3c266805b018e 0x79427383ed0a5e 0x16142b9448d81e2 0x77c28085bb08d6) (w 0x139c2978bcf02fe 0x14bc1fa806c83bf 0x77c37187b30162 0x2f3c3f880c7091a)) (q (w 0x133421c852f09ce 0x3c40f2805b07da 0x1b6402805b88ee 0x1c041af40c7887e) (w 0x16403086ed01e3 0x77e1ab88d109ae 0x1ffc3c9881f0ed1 0x7963e287ef018e))) (q (q (w 0x7960f2843700d9 0x285a1afc43f0ed1 0xbec43d43ed87ce 0x1e9405d828685f7) (w 0x18ec617428781ee 0x21044a043f5823e 0x2344376835308d7 0x1bb223bc4ab09ae)) (q (w 0xb3418f446b88d6 0x8f41f6448d860a 0x59458c84d713b2 0x2104470885f039a) (w 0x59634b869b0d3a 0x27643618b6d0919 0x11dc1f383eb08d6 0xfb616c81cd8956)))))))))) (q (q (q (q (w 0x594412816b0e25 0x1ac25586970d3a 0x1ec43b983ed02cb 0x47a1f6c06b01fa) (w 0x11ae03580fd1796 0xcec3b48a830f66 0x79403687c50f26 0x10fc19d40c7818e)) (q (w 0xfb41fa447794a2 0xfb63e2876900d6 0x1dfc3b4806b050d 0x12ac28387930f8a) (w 0x31c0f28477087e 0x238a063c7ef00da 0x12414a81b31102 0xcec2bb82a3049e))) (q (q (w 0x11de1f68808850f 0x12363cc83010f11 0x1232266c59509f9 0x141c17a828708ee) (w 0x3f41fa428783ca 0x259c23b87990f12 0xfb43e543f58ed2 0x7321f6c3f50f16)) (q (w 0x9043fb877f02ca 0x18543b4806b1056 0x93c15187c50f26 0xcec266828707da) (w 0x7942bb85070b4e 0x31c3f7843f0bda 0x16c402843700da 0x41e25e8106818f)))) (q (q (w 0x2bea0b2c3db0ac5 0x73629982a717de 0x20dc14985d914b1 0x5a41968a8a83cb) (w 0xfb60748982850f 0x1e1c42684f91379 0xfd636c899f10b2 0x20223bc3070ba5)) (w 0x17bc40840818752 0x753 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(13,515044718053547161499015979150),(14,70124486754712069675851909),(15,8560118009301034123397),(19,846777897163571333),(22,59243416400319521383055493),(33,963883583378350217),(34,13825794191),(35,1035941177416278159),(36,1121500773102297223),(38,9076870068535266394247),(45,139102516093015),(49,8707894651364685815941),(54,139104865656919),(56,8523301086745796616327),(57,62870046267194771252543621),(61,8523328117690751852689),(64,9887945740058032709636),(65,1040457421158785193),(66,62870636653085369849487496),(85,9224371956933029175443),(99,9335079439123485098071),(101,810733705034899477),(110,689132662241525788),(120,1022569605499641445055683674116),(128,886403153092084788631398088777),(130,37480131907821365579317276),(131,8523538487),(132,222656943734860),(153,75566055071195377488330898),(157,1441203012210237461),(163,71637267518359673010102420),(167,1711436584052203597),(168,1288081174635388947),(178,131407076188334),(179,7261949477954017406221773896597544),(184,107605171299141992176746500),(185,762659319474357767117593583620),(193,828761848849604741),(195,1121523314164293729),(198,1144052860663341242),(202,382840056878178329),(206,10920936384940078211079),(210,10847144917140509089798),(211,732949363068065805943653335046),(219,71335183677961894102401192),(225,12101501001654058819601),(226,3394583752915957235732),(230,631424684191034964569100369974),(231,210015244132399),(233,20804198438),(234,436899747228860438),(239,2089328377956710272180614368395289),(242,5172631013196960839656943551561878),(244,1585335794821480533),(245,37478951172067865758367772),(266,4095636594410358423596),(276,15101239320),(289,222853690697250034379311685678),(301,213856219611140),(306,93098061459254595310223364),(318,1585335794821480477),(322,279253416688271382),(323,3726625148993387438100),(324,25636626519),(329,855785096552431766),(333,170427993604121),(343,3481897),(344,1108007568553459783),(347,1261038134985170951),(350,16711753812),(353,135255098351771),(354,761192459464155270),(355,619035913110468662295442718866),(358,222105442828317),(364,175924880678941),(368,544975691784421384),(369,103915996954781),(371,76473081297118850762317849),(376,860291444757594268),(381,38386715538020300621201452),(386,175930383654953),(389,1261091464386519081),(390,1720444884026638383),(391,140200551833772),(394,17047216310),(396,9445881522748464226476),(398,1720550988039290927),(400,210560637960240),(405,226505905635415),(407,27203967239142594794635270),(408,1333088032240345093),(411,30226134187202777844858884),(413,1139537711398584407),(415,1153060607122374684),(428,423386198627786759),(431,16711852056),(433,30830486416546749686530052),(435,4575283464424686755886),(452,25388475337674377253666820),(453,119696643221686665119080477),(455,1720568580225638479),(456,224306412503116),(468,77078356088885531173904590),(469,544983388566921241),(470,3481929),(471,153937466564628),(472,1153060606586691772),(476,15089828488003660734473),(482,1387164214124249093),(484,1040432130579177619),(486,8377580990885607395467129208299590),(487,4058747618660606066710),(492,122608969900183),(500,1585320401457242129),(502,8449568153646822473861),(504,66527366266918),(505,3542180230654153293840),(506,77380661434361466324443317),(507,9335083938325132976273),(515,21475860539),(518,8560320698775009263765),(526,828762947890700311),(545,123705326469192),(546,16711360608),(553,54500376308330998775789920149679185990),(565,391853303446970393),(571,210015244632158),(575,29017651170518961356374044),(577,1261037035473543173),(579,66524614664221),(580,1153060607526084765),(591,229256563884124),(602,14295441504),(608,9408852908468134838426),(611,140202833862860),(626,77379554490085665703985309),(635,66524614615081),(638,1139527816062607517),(639,1121526065091354820),(653,175925887311889),(654,16711360596),(657,1071984270166769830),(666,139650795970704),(671,1603350193599258692),(691,1130507972356915350),(692,1022421581367271574),(695,1842001386330562566),(721,1108009767845454002),(728,1607853793696514108),(730,2951807853050911178760),(736,9445872513899338244253),(746,1126035161940942995),(752,77380661420849021262217422),(753,8032705816200455032851036285091849),(755,1153061708313116862),(756,1121500773102297238),(760,1148554809748234424),(761,14295441480),(766,1585320401457291293),(767,138004615635100),(768,216055242866692),(769,218254266122244),(770,141304358969468),(771,213858904293420),(772,222652312633348),(773,224851335888900),(774,815236205016940691),(775,229252201357332),(776,68727597416507),(777,76169374120719644240347284),(778,141303955308668),(779,3547445),(780,1736791),(781,21762140573662811898560516),(782,8120623129),(783,147890354372684),(784,3318031),(785,3350799),(787,10219933115482406223945),(788,3252501),(789,1108007568552812567),(790,3318037),(791,3350805),(794,3449113),(796,3514649),(797,3547417),(798,3350811),(799,3547421),(800,2547999),(801,3547423),(803,3219749),(804,161082346160172),(806,3350821),(807,3186983),(809,3252519),(811,14295834648),(812,29319919473868719998050324),(813,455616642962588512646844817481),(814,270245116378267668),(815,14020966716625669029933),(816,3579082725450735730756),(817,3547433),(818,216057927548972),(819,103915929854108),(820,217707194990636),(821,216060075294796),(822,222105241501740),(823,224854020571180),(826,1480737233094692327419541605974025),(827,3350833),(828,16711950550),(829,16711860320),(830,563000536660877337),(831,169881795076132),(833,34088887443478),(834,1148554809681158351),(836,71333560125763489279221905),(837,30239120105480),(839,3547447),(840,21475229743),(841,25389360799403214108672004),(842,8523251547150365327510),(847,3547457),(848,175930384293947),(849,68915560935102388437680260),(850,25389360799404313821626372),(852,3318085),(855,3252551),(856,3318087),(859,85772108210197),(860,25568968752),(861,16711868512),(862,544975689837912084),(863,75264044833085625088704680),(865,222657145061452),(866,217709342736460),(867,631424986680919950935784349863),(868,623997043881729379004184961193),(869,12101392913610580230149),(870,8120664112),(871,544961945942654984),(872,229254953050189),(874,279249566853939220),(876,1153058409375260853),(877,4685936918815998140441),(878,3800452665382795526166),(879,23019380823),(881,1031427681043259561),(882,84627943580750642961260569),(883,307037240588872628475169177628),(884,12101519029247312207942),(888,572010485298929693),(889,6678523085586416214078),(890,8560329705973257527462),(893,3449189),(894,3481957),(896,3383655),(898,4685968447312595968073),(899,1788082989398564889),(901,194065480204296),(902,8560329705973257527465),(904,2990429),(906,3579091739243838619656),(909,1261117852665323545),(910,900786448679247892),(912,9334881263145278742681),(913,1153061709319733421),(916,3121529),(917,8523817008),(918,222105241526313),(921,70124671222156655263531144),(924,208915598770229),(925,2531609),(928,3137857),(931,1878047777884643353),(934,900803498021822473),(935,756683907134595081),(939,175930249486384),(952,515045322516465967765447049350),(958,9335079443514820132892),(963,1148557009912430780),(971,10920801280799883444249),(973,17047216301),(974,105015844151461),(976,8264952076524132671509),(1031,21475328055),(1033,3579091739243838603272),(1034,9076653869361651949718),(1035,423368603220484115),(1036,572008835561480217),(1037,3416421),(1038,3468379737509561810952),(1039,3800466176181677662233),(1040,1540284404713701401),(1041,1387155418501259289),(1042,3383639),(1043,31133308234815862091358230),(1044,3383607),(1046,34088551653396),(1047,46732935602201),(1048,3416445),(1049,3121505),(1050,563005485268844621),(1051,1071984270166614182),(1052,77380661420844622678540462),(1054,9408969982265559056532),(1056,3383679),(1057,4989943235330579381096770045665353),(1058,169328347684889),(1059,1148557009912430812),(1060,65976335400984),(1061,968373436022988947),(1062,1148557009912176828),(1063,4095636601008770613294),(1064,1148557009912299708),(1065,3579091736498750930966),(1066,3137889),(1067,210562987049040),(1068,1121499673590669476),(1069,3416405),(1070,3579082728199984545812),(1071,3514721),(1073,32988905996324),(1075,819739250458689590),(1076,1148557009912398008),(1077,1148557008301686972),(1078,9334908288592877338778),(1079,9187519006128649724039),(1080,6936804533563708219540),(1081,3416373),(1082,6936791021114887479429),(1083,9150274193224595308596),(1085,3320765255823988736044),(1086,846777897163399315),(1087,959370087072440467),(1088,117110136283270),(1089,66524480446484),(1090,66524010545172),(1091,9408695262688423854230),(1092,1126035162209747122),(1093,21476401200),(1094,100617327526020),(1095,8781695141206178586793),(1096,1139511323186667673),(1097,9445854497302006636713),(1098,1153060607593250925),(1100,8120664119),(1101,8120680496),(1102,9408663735840623763606),(1103,77380661434359820144066734),(1104,170430141227046),(1105,9445872513899069612189),(1106,74355727132368820700758148),(1107,3579082725447514095624),(1108,7932928714643804045462),(1109,100615582834820),(1110,391847256468676633),(1111,68727597662268),(1112,130306960736462),(1113,1261037034399662085),(1114,21476286524),(1115,170432825581606),(1116,139652339056725),(1117,140204578291884),(1118,828761849185280148),(1119,270242368673054728),(1120,9298203974172413362340),(1121,9408668240540568223894),(1122,12214804567),(1123,117657945956485),(1124,175930249445405),(1125,21475876912),(1126,9408979025202096079020),(1127,3579082725450735730696),(1128,3579091732649990471688),(1129,9445881522749001547998),(1130,1842018978516606982),(1131,70126147164364328548991125),(1132,9298203974172413624516),(1133,76171071437359852419358856),(1134,5213205735924504865738419768565929),(1135,139100905971886),(1138,8560320698775009263749),(1139,563003286044246076),(1141,76170886956420413016080517),(1142,828762948898160788),(1143,1535771458297954312),(1144,108312969494662),(1145,9335097462319832735945),(1146,175930383720496),(1147,9335097462319832735908),(1148,9335097462319832473764),(1149,139100905914525),(1150,8120680508),(1151,3800421132487614603289),(1152,572010485298987070),(1153,77077544414117043620905126),(1154,8523817020),(1155,99516339626118),(1156,1126026915603767479),(1157,270242367599198216),(1158,1855552871975321687),(1159,1261055729318830105),(1160,572017632325910620),(1161,77078356174455570743861416),(1162,1139545960823349426),(1163,1387177410411536409),(1164,1753173),(1165,68726725001276),(1166,623979512796944334466520883333),(1167,968374535333134468),(1168,3579051200253008257044),(1169,9408979023553500029150),(1170,238052791263291),(1171,1261030437330010129),(1172,16711868500),(1173,9408979025201693409462),(1174,9076694401758298259591),(1175,7379593938175154380825),(1176,3514697),(1177,12101424440460527869977),(1178,153941761531912),(1179,136901614182452),(1180,139654017376430),(1181,563003285439946777),(1182,6789217068525882155156),(1183,38387490413869084560539692),(1185,136901614297140),(1186,1261048030589820948),(1187,139103053717710),(1188,8412616117598292582454),(1189,1711436584052170821),(1190,77380661434359819607163062),(1191,16711852118),(1192,846777897297813668),(1195,8781695141208258961583),(1196,1387155418031357977),(1197,21475876924),(1198,1121496924677243028),(1199,3579082725450735714312),(1200,229256563753020),(1201,154488632287300),(1202,28412966823213869524262934),(1203,92363875885065),(1205,8560118009300698333224),(1206,8523251547150365376687),(1207,4464575988282216226838),(1208,69827109306430),(1209,117661166788679),(1211,1022420481855627428),(1212,1022418282630906004),(1213,8523224525002509566087),(1214,12214525975),(1215,139650796069038),(1216,1135011021691650204),(1217,8449437547608159715461),(1219,9076874545743393079471),(1220,11843201538727361036295),(1222,572017632124321840),(1223,76473819184913246393303190),(1224,8523251547150365401238),(1225,76775866172376166591283348),(1226,828762940978290711),(1227,9664077865),(1228,9076626847213796245567),(1229,9408668240540769550486),(1231,77380661434328480975610037),(1232,1135017067729715261),(1233,14647106647829904506884),(1235,391847256132886536),(1236,824242854582960260),(1237,7859141737249454276765),(1238,10921373295134076379172),(1239,382848854380298244),(1240,102762421323924269040902169),(1241,3394583752915957219336),(1242,3394583752916225695752),(1243,3579051193653321211912),(1244,69825297104956),(1245,1032498819066746063026261762116),(1247,31131979875570177766735876),(1248,77380661434359820748185790),(1249,6287802010311564353210281994895364),(1250,1720444883154198590),(1252,193520556802139),(1253,9445881521099733065823),(1254,15090697706923012333576),(1255,69826371133488),(1256,139654017458350),(1257,572010485097603134),(1258,12987985061900918005828),(1259,21475221521),(1260,1585336894333083677),(1261,1585336894333083733),(1262,68727597301805),(1263,193520556793941),(1264,69827377766492),(1265,153937332346899),(1266,130307430523052),(1267,227057674731582),(1268,66526963794000),(1269,1148540514956067020),(1270,1612464595371802671),(1271,1603350193599258697),(1272,21475287088),(1273,20804198425),(1274,1823973793681547270),(1275,1067478469435760772),(1276,99135643833552435346219033),(1277,9334881263145949929620),(1278,1261048030589820950),(1280,3137817),(1281,1585335794821406800),(1282,8523620412),(1283,9408965508355497582782),(1284,118209782145156),(1285,1720444882952527919),(1286,153935319080968),(1287,1612482187558133839),(1288,153941627314184),(1289,16711852104),(1290,11953981098307493601284),(1291,945824576877196547209141010476),(1292,3320778767723590647824),(1293,4575283472122610548780),(1295,4575283473772683313201),(1296,279256163923705876),(1297,1860056472475123774),(1298,693271812246254257468029861894),(1299,2951807851951399550984),(1300,1288081174165659662),(1301,1144052852139499615),(1302,1878069770868924493),(1303,208915598639163),(1304,196819493773319),(1305,29319956358351318570876972),(1306,170431214968879),(1307,1261054627659587589),(1308,2924665),(1309,66527702065188),(1310,1396172513024851975),(1311,196819494248527),(1312,1824027674583752780),(1313,66522131365896),(1314,66522131382280),(1315,1783495277937418316),(1317,193520556703823),(1318,1261021641035620359),(1320,1153060607123431581),(1321,9408965508355497320620),(1322,12101519022649973981192),(1323,210015244501051),(1325,9187550532977523703905),(1326,193520556761168),(1327,1603336998922854468),(1328,66522131382292),(1329,1121527164602982497),(1330,1153058409308528824),(1331,1842020078028251140),(1333,77380661294714143680905388),(1334,227056533954630),(1335,12544240884268099248148),(1336,1711543788650594349),(1337,69827109437502),(1338,1837521980321570889),(1339,1126036811544305842),(1340,12544222866020157857817),(1341,9408884439714182586569),(1342,175930249560117),(1343,169330495365149),(1344,1067452079008948356),(1346,9335178530960543547549),(1347,45943830283361617287807000),(1348,233652999454756),(1350,68723168157718),(1351,175926021529617),(1352,210015244632119),(1353,130307430326444),(1354,1819630175009447965),(1355,170432825581590),(1356,222105442885678),(1357,1441221703773904944),(1358,138554371571901),(1359,5213205741062439599101694346436777),(1360,4685968444013859700798),(1361,21476401212),(1362,193520556802135),(1363,70126220762173494038659208),(1364,68727597342768),(1365,7932955736241568268438),(1367,8523224525002509721750),(1368,7859141737249454194841),(1369,1139548160517439581),(1370,1711436583582441549),(1371,30829748465705265861550086),(1372,846777347407683732),(1374,139654017433777),(1375,574473397570472579475550011524),(1376,8523251547150365376678),(1377,9408911461862038323398),(1378,1837528577726980174),(1379,108209708004933900502892550),(1380,1040457421293019305),(1381,1878069770600489020),(1382,959366236768223379),(1383,7859159753297432559769),(1384,1860034479021023257),(1385,9445872513898734149806),(1386,1139532205316579349),(1387,6789217068525815013509),(1388,8449626711987856973988),(1389,1878069770264682541),(1390,16040902799),(1391,8523817047),(1392,68725987065885),(1393,1603336998385950756),(1395,12684615801),(1396,81921736646678),(1397,1261030437329993745),(1398,9335097462319832539309),(1399,75566682310035130727940246),(1400,12101555048698482335814),(1401,1720444884026662999),(1402,1585320401322975249),(1403,616563963369094323335022846103),(1404,609136625549358428176033923204),(1406,1837521980522930254),(1407,1153058409375260841),(1408,71939646596761015184359593),(1410,1396149423549374502),(1411,1612345295138857007),(1413,113949376025419321778446406),(1414,1148557008368492722),(1415,8560113501852780404871),(1416,31133160660864922755940356),(1417,1148539965200187542),(1418,15717068780756244143063044),(1419,732948758531360015135107252228),(1420,1585320400316342301),(1421,109957673000977),(1422,1148541614467629206),(1423,153937466564616),(1424,193520556818509),(1425,240187571441019956135555612716),(1426,117106042126360),(1427,1819520773468323886),(1428,16710795288),(1429,30829305680793252013326340),(1431,71939646596753318401589398),(1433,17531416839961858464342022),(1435,9076622342514455814294),(1436,8560329705974398263431),(1437,1783478785128718412),(1438,1031424932129742981),(1439,1040453574143295638),(1440,4026982422),(1441,74356870835014338048475289),(1442,10330559516384411435016),(1443,10920936392637465042952),(1444,103367843486942513972305945),(1445,121504155836496),(1448,102762089250996398223433765),(1450,224854221955118),(1451,1860043276791914534),(1452,1261038133911388179),(1454,1720444883556900943),(1455,122112428582363844086906905),(1456,210015244632123),(1457,12101424440460393652249),(1459,1585320400853270605),(1460,1261054628464893974),(1461,30829748429675369062522886),(1462,222109872152620),(1463,33551012273072582468943916),(1464,196819494101039),(1467,9408979023552627589310),(1468,13504629019898135560230),(1469,119996217958094553032572932),(1470,1261055727171215367),(1471,208915598712877),(1472,55617340012335922936791142),(1473,1387164214124453908),(1474,9408663735841026416790),(1475,815235655193903236),(1476,74357498236005667501957255),(1477,1333091880732368901),(1478,1387137825308483604),(1479,9408695262138332397718),(1480,26575626284),(1483,139105066926284),(1484,8120885303),(1487,139103322218702),(1488,1477232909882040388),(1489,9445881522747390468275),(1491,5192928284427612446227116366004372),(1492,77380661434362018496241847),(1494,1819487788119498793),(1496,141304358772860),(1497,83568588398613),(1499,1441321209106374676),(1500,9371648620262064889941),(1501,12101446958458664452101),(1502,8523251547150365376681),(1503,9334881264245931360420),(1504,1022608598670229528097451335705),(1505,162184005533772),(1506,12101482989454908506180),(1507,628947897455209185316324098214),(1508,27716673591),(1510,1153058409308151977),(1513,29319956398883712532529156),(1514,85768417288277),(1515,85770296336469),(1516,9408979025202364457129),(1517,210015244501039),(1518,6789217066326523355284),(1519,623991905946996022877976330372),(1520,1139542110183596189),(1521,10330505457795518857223),(1522,47832447000596),(1523,96723142196017547772608572),(1524,69827377766453),(1525,636378257774015576790543966358),(1526,74356280539203979342659716),(1528,37782363340203724858834988),(1529,283750966988161028),(1531,74355727132375418844422291),(1532,69823804916390844010201257),(1534,8818399452329718177942),(1535,8560320698774204096645),(1537,76775866388575340004229286),(1538,76473782489603825087250604),(1539,77077581330115492394139817),(1540,77077839584557265688633541),(1541,62870489056614781230874760),(1542,1040433780786299047),(1543,77380587498742194661343389),(1545,9408884439714383716527),(1546,1148538315932745878),(1548,1139511872942481555),(1549,1261048029516038161),(1550,69825498357789),(1551,69827108929583),(1552,16711852128),(1554,16711753815),(1555,9335083949870810767524),(1556,1121523313090568342),(1557,105015844151468),(1558,16644038743),(1560,169337474686996),(1561,1031444175731146949),(1562,12101428946259380060168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752136,get4 s2752136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe02246ca3909d9 0x18ec498811f0c56 0x78a25ec7310e5e 0x13b2266c01f00fa) (w 0x303429444f9865a 0x1d343c5452789ce 0x15fc49145638e9e 0x1956035870a8b6f)) (q (w 0x1a9e2ae836d1585 0x1b0608f800f0235 0x1bae12082db117d 0xcc51486411141) (w 0x7a4349802f805e 0x1bb440b86c1023e 0x12b45e48be50c62 0x28bc334464181fa))) (q (q (w 0x13145bb46f994e2 0x16642fc470b8afe 0xe42389c5c90b8e 0xd4287473588d2) (w 0x1d0e518811f0066 0x2ba11fc23f1431 0x1eaa3a6c2570226 0x9ca3adc7ad07f6)) (q (w 0x97416482dd01ba 0x1e26295850281bb 0x6cc34a8237165d 0xbe41b3469583da) (w 0x29b44e5841286cf 0x1164080478b904a 0xf0440d870113de 0x47c2da86330c62)))) (q (q (q (w 0x45a22cc357103a 0x14cc55347918152 0x8446d47a5854e 0x78458782c48fe3) (w 0xb161e482a5035e 0x46c31988731089 0x16c3e7480b817a 0x22f43d1481187f6)) (q (w 0x20ee4d587a29057 0x27aa41fc0030f1d 0x17b444f48618996 0xe8c5e248658aea) (w 0x16de26285b690f3 0x225e51f835506f9 0x51a450c5470a09 0x51e24d85c70a8e))) (q (q (w 0xc7a1e3c3c710f5 0xf7420f48bf85ee 0xd6c28848db8afe 0xf441ba48e18342) (w 0xc2618485ce91c7 0x1c9a143c0c5050d 0x22ba24fc58f093e 0x225427648e988fa)) (q (w 0x248e23685ae912b 0x250605b80c30c11 0x149428f82350ac9 0x11a4254887a92a7) (w 0x2204207495588ea 0x6bc29d496988ca 0xe6228fc5290a3e 0x139c1b6857308c2))))) (q (q (q (q (w 0x9ac2ff85048a77 0x25d61618acc8bff 0x18024c2c59f0ae5 0x2dc44f64601816a) (w 0x87417b89549317 0xc9418f84d909ae 0x267640d8ae292ab 0x3c24d2c98b10f5)) (q (w 0x17da078c06100b2 0xd4c40e49bd93f6 0x11d426c49c78952 0xf5c04949cb87d6) (w 0x1cec08f43d7813a 0x214a39dc0fd04c2 0x12f2429c4a907ce 0x7ec36649ed80d6))) (q (q (w 0x2b40a242018402 0x27d454a41458152 0x3ec526824693ff 0x19b433286090ce6) (w 0x2876192831f043a 0x225219cc39d0671 0xe7640d87470592 0x1a423c4c4e70f11)) (q (w 0xf9c361887b0e5a 0x29c426c89df07d6 0x20c434e86f7145e 0x11c431986390c76) (w 0xf9c1fe86c4912b 0x2e441914a2987d6 0x1bdc34f8a711473 0x28bc3968a2909b2)))) (q (q (q (w 0x29d2514c4711062 0x28a437784d913be 0x27f407986090c16 0x225438389e3146e) (w 0x2ad44f4489588e2 0x29043364a2988e2 0x12ac4734a49860a 0x195632a84d6949b)) (q (w 0x13e211cc2390119 0xcaa37dc73d0df6 0x217c37f432b95a2 0x1cf646a8c1a8dff) (w 0x106c34a8939165d 0x140c1d987f08d2b 0x17320c0c1810a02 0x17420a5ca730296))) (q (q (w 0x96405743218642 0x8e61f18238815f 0x96603080590c05 0x1fc61ad8355065d) (w 0x28f2527c205180d 0x12cc23b4a3d9462 0xa3e147841e88ef 0x134a1d4c4c50751)) (q (w 0x30c4d74a5987ce 0x95c08982988187 0x167c2f04a698b0e 0xd261a4840e8bc3) (w 0x1794569823711a5 0xf9c52545e58b32 0x2cc12c86c49497 0x105420c85ea94eb)))))) (q (q (q (q (q (w 0x2a0e11b85648833 0x2e1406a818511d9 0xed41a54a8b8542 0x30430043b5804a) (w 0xae41038c2a8c03 0x14cc00e895c954f 0x760be81af053e 0x22cc06080111109)) (q (w 0x1d8c05e8778910b 0x4c19a479f8f3e 0x1c0441281668027 0xcd602d880682cf) (w 0x2ab607680f317e5 0x18ec192811f0482 0x164447e87310d3e 0x3b407986029577))) (q (q (w 0xc0c17c86069587 0x16141b58b8895a3 0x9cc146860c95cb 0x8dc14e4afb849e) (w 0x16140d989571607 0x22ec5e386f49613 0x1614273824f0ae6 0x2302587c1ef03e2)) (q (w 0x2bec054899104de 0x167415d82c1161e 0x16140f785730586 0x1692460c24f09ce) (w 0x254a53dc39714f6 0x29ec1cc859f070a 0x9dc06c88d70ae6 0x140c28083b30426)))) (q (q (q (w 0x6cc0f9818515da 0x230412784e70b0a 0x15cc2ef8a8294f7 0xf6c12780a9053a) (w 0x139c53d85210dea 0x84c13b4aed8b0a 0x2e5a57dc1850a02 0xe1446c48f391e6)) (q (w 0x23cc2d28395070b 0x2c2408983730ae6 0x2bb457d81f31826 0x29ec37a852107b6) (w 0x139c2c280091182 0x235c4c148c1849e 0x2be246cc18917fe 0x139c2c288d917da))) (q (q (w 0x159246cc8c1049e 0x1484025836f1612 0x93c2c281b50dea 0xdbe460800b09ce) (w 0x235c58488df04ed 0xdbc0c48bff118e 0x2364150824f09ce 0x23661fd87da86df)) (q (w 0x9dc2a882e503e5 0x140446b834715f6 0x2c0c48bff0a06 0x16142908957036a) (w 0x23ce460824f09ce 0x93c2738b0d06dd 0x161445d857286df 0x2a4abc24f09ce))))) (q (q (q (q (w 0x140c01488d715ca 0x93c273818515f6 0x24e437a4a7b9182 0x2c47984e7036a) (w 0x255e53d89571182 0x140c28083470aa1 0xdbc27389570312 0x2ffc1b9436f94f6)) (q (w 0x2c2437a804b0016 0x139c1b781b30ac2 0xdbe47988c1049e 0x2c0c488e50015) (w 0x139c29081b511cb 0x23ce2c2836f1182 0x15ca4abc1890015 0x2c2414e89390bbe))) (q (q (w 0x23940da86f50096 0xdbc460824f09ce 0x23921b7c8f30b0a 0xb8237ac4e71182) (w 0xdc45c442e180d6 0xb942a848e58b0a 0x23c41a382770a02 0xb96273800b0052)) (q (w 0x7cc17289570a05 0x161429281b314f6 0x239437a88c1049e 0x1542172c4e706de) (w 0xd1c13b85730b76 0x624281850111ae 0x93c2c28a7b0016 0x139c47286f51182)))) (q (q (q (w 0xb961b782e506d2 0x14f44038bd7093d 0x1d34282859b01ae 0xdb429d834b0732) (w 0x14b43ea852b100a 0xb941b8800b0ae6 0xd2e2c284e7049e 0x152c2a3830f0b49)) (q (w 0x4da1b4c3950582 0x26b430683bb010e 0x11440af826f0922 0x166c1cc83690a0a) (w 0x198c16082a10226 0x21e40285910e62 0x11841a5826f0e99 0x15cc28a8a69072a))) (q (q (w 0x93c17283710016 0x14121a5c58509ce 0xda418888bb030a 0x21c1a583990b4a) (w 0xc9c498838107ca 0x1ac2c882e10e5e 0x2aac2b987690582 0x2c53481130542)) (q (w 0xd4412784e70b0a 0x1e4c1b683710a2a 0x1f1429588050a5e 0xa72043c2e50a5a) (w 0x21d43bf434b926a 0x16ac2d6847d0592 0xc9c41885050a7a 0x201c2c782e10e4e))))))) (q (q (q (q (q (q (w 0x1f141a8824f09ce 0x2cf43b481890a5a 0x14bc3c9852b100a 0xd1c450436985ca) (w 0xda448a836f8732 0x16143ea80870312 0x21e1b6824f09ce 0x2fb21b4c18906dd)) (q (w 0x93c59e82a117ee 0xeee295880486df 0x21c2ddc9190fa9 0xdbc1d58768810f) (w 0x14bc3c985850a2a 0x14b43e2852b100a 0x302a1b7c7e305ca 0x117445845158112))) (q (q (w 0x4da22ec34900c6 0x11841a1840f092e 0x2b344ba853b092f 0x15cc22e800b0226) (w 0xdbc1b8836d1102 0x93c2738585010e 0x152424c8712810f 0x149c2d2813705de)) (q (w 0x125c1cc83df0996 0x25d420f84610842 0xb942958113159a 0x139c1278573010e) (w 0xedc54e436f8b0a 0x62403182770b72 0x177454143b78692 0x107c2948aab07be)))) (q (q (q (w 0xf7e2c28115036a 0xdba1dbc0e9076d 0xf7c1db800b01b2 0x93c27385850ae6) (w 0xbac13b436f810e 0x6cc58143b7830a 0x93c2c281f30a4e 0x146c3aa43df810e)) (q (w 0xba409b445d8f26 0x11841ef818504ee 0x3641278acd12ea 0x4de27385850baa) (w 0x1172230c74f023d 0x164c402445d8d3e 0x149a22ec45d0e62 0x125e15d81f3130e))) (q (q (w 0x21c127887f117a 0x139c2c285d501b2 0xf945b187c48a77 0xc9c227815909ca) (w 0x6342fa845f081e 0xaec06c82f30b4a 0xe622dcc72f1262 0x1e62306c59b184e)) (q (w 0x16e437ac78f0512 0x289a2dcc7251082 0x164c3ca87c700d6 0x56427283e50b72) (w 0x117c2078327089e 0xbcc2d2818d0bea 0x240c2b087690c1a 0x21c146852903e6))))) (q (q (q (q (w 0x3ac08580d908ba 0x14ac297836f026e 0x175415d82e50a5a 0x14ec13584e70b0a) (w 0x56c27084c082b3 0x24c1a189d107aa 0x81c10885ff012e 0x17540ac81ed05d2)) (q (w 0x8e4003807f015a 0x161429d828d0a52 0x1174004808709ce 0x14ac29781370216) (w 0x1452056c2e50a5a 0x137c245848f09ba 0x13ec0c2840f089e 0x93c22e80ad04ee))) (q (q (w 0x42c03f836f0a56 0x14b4004852f026e 0x2b606c800705ca 0x302c3b48563023d) (w 0x137439880890c76 0x164c26f848b091e 0x6141dd840f089e 0x2b4164827709f6)) (q (w 0x3ac1b7852b049e 0x14bc09b810b00fe 0x1c172852d0012 0x1684481400781b2) (w 0x16941cb85648013 0x1fc2cf8c0880ff 0x18c00581b50a52 0x9dc17482130bfe)))) (q (q (q (w 0x16140f681ef030a 0x1c043824f09ce 0x1ef414487ca80c7 0x22403586f48113) (w 0x1da431d8841023e 0x3ac2c987310e4a 0xdbc297852d07be 0x11844d0408985ca)) (q (w 0x1cc422e82290c76 0x137c24785930036 0x13ec075840f089e 0x9dc14e839307c6) (w 0xb04125856513a2 0x2404481f10576 0x14bc295852d0a52 0x15cc1b7808705ca))) (q (q (w 0x262c284e7049e 0x149c15d895704ed 0x18c0048513036a 0x15cc003808705ca) (w 0xa842c284e7049e 0xe6424a840e8013 0x149c0f985611866 0x242cd859d076e)) (q (w 0x139c1278573010e 0xeec17240098b0a 0x9ca004c00900c7 0x15cc00488bd092e) (w 0x21c12784e70b0a 0x1f8c38d87928013 0x1da42c987310c76 0xdbc172852f0a5a)))))) (q (q (q (q (q (w 0x2b62044c2e50776 0x2cf404440ad830a 0x9b416340898016 0x15942d0830f052a) (w 0x6d4127858503e2 0x309c2d28572826f 0x240c0f9898704de 0x2c0da8529026e)) (q (w 0x161400480e901ce 0xe4c0038087049e 0x139c1a180ad072a 0x4de53988088013) (w 0x4da0acc05b0fc5 0x154c4028809060e 0x14ac04384e70a52 0x4de2c281b505ca))) (q (q (w 0x4dc2ae89850731 0x2404381b50a52 0x262c284e7049e 0x22209bc10f12f5) (w 0x1da2003c0070012 0x2260888009928a 0xa401382130a09 0x2644005891d0312)) (q (w 0x139c058808912f6 0x1f142978793049e 0x25ea044c2e50a5a 0x2244c1800b022a) (w 0x6143794089849e 0xbd45398809061e 0x16142948aab0aa6 0x1f8c043824f09ce)))) (q (q (q (w 0x63600387d507f6 0x1dfc303847d145d 0x9dc58b82e30c8a 0x57c0fb823d001a) (w 0x6d40e487970016 0x93c12e81930366 0xa2c0c641c980d6 0x161427581c90696)) (q (w 0x1cc4331863b049e 0x1f542c887271062 0xa843b4806b000e 0x14b43e2852f0f26) (w 0x1da40358a1105ca 0x1f8c40380890542 0x1644398863b07f6 0x14b43e2852f0f26))) (q (q (w 0x22617280070faa 0x2605880d50011 0x169454584c508a1 0x117c004874d0586) (w 0x2240898573083e 0x1f8c2c887310c76 0x1f543c987c507f6 0x14b412784e70b0a)) (q (w 0x21c172852f0a56 0x4dc0054009800e 0x2261278b3d0542 0x93c45e88c31325) (w 0x264c06a8088831b 0x72615080891516 0xb9429580091009 0x6cc1468bbe8013))))) (q (q (q (q (w 0x152443681f28423 0xa414581350a0a 0x237c13b8271120e 0xda410885290ac2) (w 0x245408a800b0312 0x21c12784e70b0a 0xfec3b140298012 0x243c3e641358ec2)) (q (w 0x1cc431d89190f76 0x1e3a09ac1350b26 0x4d609a878d07f6 0x14bc29680890052) (w 0xa6031800705ca 0xa4089810b0269 0x1c172852f0a5a 0x16140e4402980c6))) (q (q (w 0xec405640898052 0x130c1ef839905d6 0x107c228859d09b6 0x22409a89150ae6) (w 0x21c00380630052 0xb94296852b0a5e 0x1614273824f0012 0x15cc2ef829c800f)) (q (w 0xfec21687e28013 0x1e2454084fe8053 0x79449640639866 0x6d42c282a90a56) (w 0xcec3f140878096 0x24e40f885a48113 0x4d612a879c815b 0x16cc10e83a110f5)))) (q (q (q (w 0x29c45178325063e 0x135c2348b22836b 0xa0a0e4cb2109aa 0x17920d2c281034a) (w 0x84624981e58bde 0x1442061c0c30811 0xe8457841a38346 0x1c9c41888790b56)) (q (w 0x84e2c5872f1262 0x236a040c2030101 0x126c607420387c2 0x92e2f683f48473) (w 0x214a0a3c599028d 0xe7c373426b86a6 0x9be2c2851e84db 0x90a078c06b01e1))) (q (q (w 0x1ac55d423f847e 0x254116808c8487 0x3143d3408d813a 0x5fc55f409d8eda) (w 0x2602116c4e70106 0x11542d7428d83da 0x79626281e4853b 0x256a15dc3fb0fa1)) (q (w 0x2732144c2890e82 0x12bc523839104b2 0xb0e1f58b668583 0x16430588d516b1) (w 0x13ba163c9cd00c2 0xad414042e583ee 0xfec02d87d2856b 0xf0c1e085cc85e7)))))))) (q (q (q (q (q (q (q (w 0xda608a8aaa8697 0x88e11182270a21 0x89e1c0833906fd 0x23f219cc32f06fd) (w 0x1c1a1b7c32303f2 0x265420943a18c76 0x12ac41289e716ae 0xffc19743b186ae)) (q (w 0x22a21ddc40907fa 0xe9c4d743c3849e 0xf7e27c832d0812 0xf86236847b07e5) (w 0x4821f9c06b1025 0x2f6a1dcc11b0772 0x30d41c043f58956 0x1c5c38c866b04b2))) (q (q (w 0xc9c17043818ab6 0x117e3838a3888bb 0x1a0a230c4ab1031 0x3f44c4446d859e) (w 0x122e4a0866c88f7 0x123e18384b31201 0x1d2a24bc4750d85 0x126e50b887b124a)) (q (w 0xb6c12086b916fd 0x130e3a083048983 0x136e182874107e9 0xb0a0b1c1630dd5) (w 0xb1c1c844dd8dde 0x73420d8ac889bf 0x23420e6c5cb04f6 0x126c270c3e706a6)))) (q (q (q (w 0x137651684dc8937 0x13961f383550cc1 0x9641ac84d10b69 0x180a27dca670c16) (w 0x159c2f5405380a6 0x145623c84d88a27 0x147e0f988bb1211 0x2352293c5990bf5)) (q (w 0x964090811f01e6 0x14a64f183910d8a 0x2692296c3e709ad 0x14a229dc40714e2) (w 0x14a64ef82c31496 0xb740dac1b509b1 0x1a7c29d456388f2 0x1c0439388310e62))) (q (q (w 0x144229dc5930e4a 0x88c44d821b0442 0x8862c987250e02 0x143c2a981930a25) (w 0x2c42288c5810a16 0x53c26945138d82 0x100c289414f88ea 0x104a269c82101ee)) (q (w 0x18ac287451381ee 0x1040dc45678506 0x161607c8be28373 0x11a2cdc3970bc1) (w 0x7e45b7404787ba 0x271452b8b2109ae 0x217c4ad84771416 0x1c94397869f1082))))) (q (q (q (q (w 0x1676183889b0e62 0x270a2d0c3a31295 0xdc448145b581de 0x178619886928b73) (w 0x10364bb840d04f1 0xaea2fac4730fb1 0x10ec1a642bb80b6 0x20f43d145ff881e)) (q (w 0x93c1508ab08c1b 0x19865c386a28c57 0x18622cdc4c90b35 0x134c1b1468380b6) (w 0x135c59083bf006a 0x209425684011042 0x47c397885f0e4a 0xd8e398863b0d82))) (q (q (w 0xfa61c88b3b07d1 0x106020803f0525 0xb7c2d681ff04cd 0x11c423c877683ff) (w 0x16b63688a1885bf 0x1f72179c2f30fc1 0xaec3ef46a39022 0x13c41d280128577)) (q (w 0xd0c2a840139476 0x14ac27387890a02 0x1b24116418b8316 0x20e29584e70106) (w 0x292443d83e70cb1 0xb2c411422d860a 0xb0c4ed822d0cb3 0x21cc34e86f7171a)))) (q (q (q (w 0x48431986390c76 0x1dba116c06b018a 0x1ae63d1843f17d2 0x14ac27388e50fc5) (w 0x1b9e49d87d48d93 0xaa404385f714c9 0x133c437835f0896 0xa5c2ec85f6810f)) (q (w 0x15dc154810b14ca 0x14ac2738a5b099e 0x1a1403142a984ae 0x175435c80638b3e) (w 0x21c00582a90896 0x139c26780070aee 0xaa657b8c28810f 0x139c1548087100d))) (q (q (w 0x1754031807e810f 0x7bc0f684e70aee 0x1b22031c0070316 0x18c005886f125e) (w 0xaa404381190896 0x14ac2738a5b099e 0x1fe2cf8a7680c7 0xcf427f854b0a3d)) (q (w 0x1a14609807f0732 0x1fe12b852b09ce 0x254c1c98551036d 0x15cc2d280ad03de) (w 0x139c52d80070aee 0x17dc5e682570a56 0xe144a94087899e 0x1fc0438397072a)))))) (q (q (q (q (q (w 0x15dc0318ae50016 0x107a031c52b09ce 0x159400485dd030e 0x2c242b98bdf0726) (w 0x2394504800b04ae 0x15dc031842f084a 0x2629584e714b6 0x14ac2738c130a3d)) (q (w 0x1da4373880680c7 0x1e8c219842500ff 0x147c4a94087800e 0x6cc1a384ff0a96) (w 0x141c983730a4a 0x21c273852b0aee 0x23ac03f40878012 0x2429584e7010e))) (q (q (w 0x16ea056c0070f46 0x23ac05681878866 0x2429584e7010e 0x111c21d807e8013) (w 0x2600387a30012 0x2b2415481cd0d29 0x14ac27382a7035e 0x15241058786810f)) (q (w 0x14ac273806311f2 0x1f14116879280c7 0x10bc00387a3010e 0x1da43ea80631012) (w 0x24003833b0fc6 0x22031c1870f66 0x10fc21280070112 0xe62004c7b300c6)))) (q (q (q (w 0x2435d4063868e 0x2b616b8288810f 0x2600480870cf5 0xe1c55e8a4f0f49) (w 0x1c342908bf907b6 0x6bc15385330aee 0x15c43cd8bbc810f 0x231c1a7807a8317)) (q (w 0x15941c9818b049a 0x15c44c38bbd0bb2 0x62e4de819080f7 0x1c400580a90f36) (w 0x176403d801f03ba 0x15dc21d81af130e 0x30a457f8441088e 0x21c2b88bbd085e))) (q (q (w 0x62a038c2a70a66 0x2a4102822b180e 0x231c00587a503c6 0x1c4447836b070e) (w 0x30a40438571177a 0x2bfc2238441085e 0x1c60d782a70a66 0x15c4386841b0551)) (q (w 0x2fac2ec829500f7 0x2bfc0d782a70aee 0x1ec14940878a66 0x6bc1538577052a) (w 0xcb40e2407b8a66 0x1d943e787bf0f42 0x1b520c5c4650efa 0x1f6a0d9c0eb018a))))) (q (q (q (q (w 0x62c3b481b3139e 0x153c2e3849d0272 0x8ec553879b0bee 0x282400e801f0f46) (w 0x6bc21984250856 0xe4c2a982f515fe 0x3ac2b68a83072e 0x24e43868571155e)) (q (w 0x1c4043807b046e 0x7615385330012 0x3012044c0890bed 0x27ec138840b040a) (w 0x19e422585f70112 0x15b42b8801d154e 0x2a0c1c989390e1a 0xa9c03d8087046e))) (q (q (w 0x14cc004807115fe 0x64415c8870803b 0x2c054879b03e6 0x7c0ee81e3007e) (w 0x15c455781af003a 0x1ec11b89390e1a 0x14cc0048071010e 0x8c039401d854e)) (q (w 0x43c0f1800b0a6a 0xb141e48123024a 0x1c342b88aaf003a 0x2a0c49c89d107c6) (w 0x6bc1538087046e 0x24038807b0a66 0x8c04a8534803b 0x48c0928bed03c6)))) (q (q (q (w 0x1ce0d782c50792 0xcec3b1879f0da9 0x1ec17a86790bee 0x14cc0388aff0476) (w 0x1e94048808f028a 0x1e6c0548ab90322 0x3ac46381170a6a 0x1cc038807b154e)) (q (w 0x106c1b983d107ba 0xa9c038807b0096 0x16ea043c5770a66 0x6c04c81430bfe) (w 0x56c60c85f68037 0x644139801b09c6 0x133400580a90f36 0x1cc043801f03ba))) (q (q (w 0x2bfc0d782a70aee 0xf741e8839300f6 0x1c4299841b06e6 0x92403e401b8096) (w 0xa9c29987a503ba 0x25843194073835e 0x201c16b811f00f7 0x7543f1407d8eca)) (q (w 0x8140f1805100fa 0x112c207846500e6 0xa9c005834d0792 0xe4c1a88533035e) (w 0xb12039c07106e6 0x1e8a03ec8c702f2 0x2c05488bd00e6 0x294c43485f100fa))))))) (q (q (q (q (q (q (w 0x106c2b680eb0036 0x2cbc41b83d90096 0x1c400e888f0a42 0x242bb82a7035e) (w 0x268c27d401b8a66 0x1eca00ec0c1016a 0xb6c337401b8036 0x1c616b895a8097)) (q (w 0x2462039c47d1369 0x1f621b87d50856 0x2ca2043c99b1325 0x444044c7e307f6) (w 0x198406f8ad7010e 0x15dc151824f026e 0x2b8434940878ed2 0x18ec360811b07f6))) (q (q (w 0x15c26a84030dee 0x25b2047c8070e2a 0x26ac3bf40918622 0xfec51087d505ba) (w 0xbd418788bd0162 0x158a04ac24f01ee 0x18ec418869d0dee 0x1f144fe86330c72)) (q (w 0x23c3ea84a90876 0x201c200847907f6 0x241c49e408f8fde 0x254024808f0efe) (w 0x3dc048880704ba 0x244c00182a3049e 0x23e04387930fde 0x21c3c980030fdd)))) (q (q (q (w 0x14c44d5844a8123 0x17dc57086d90efe 0x93c15187ef0b4e 0x1f5421d80c6812b) (w 0xb24144409987f6 0x201c04a81ed0d7e 0x24420884ab0132 0x21c08c808f1012)) (q (w 0x11a424d40878fde 0x12ac52684db106a 0x90411e81c8811f 0x2462568407064a) (w 0x1b141c8801d0771 0x135c590846907ce 0x1a64048401d89aa 0x984340887310be))) (q (q (w 0x1f14403879305ae 0x1e4c3fb81690876 0x1e8c3f786190132 0x6c3d9807d010e) (w 0x10cc3b440958012 0x10bc3e282870133 0x1e8c3c987f71252 0x6c3d9807d010e)) (q (w 0x2604a87e30012 0x1f1400dc42f0fc5 0x21e00187a280fb 0x287204ac82f0011) (w 0x2a7420640a983ee 0x139c28087890686 0x9840548324818f 0x20a443986390d2e))))) (q (q (q (q (w 0x30405a86870d1a 0x2b142d740a985ae 0x12a4418866f0e72 0x242c40e863303ee) (w 0xcc01e811f0e76 0xbdc05482831656 0x3f416b88ad05fa 0x6ec40380c1016a)) (q (w 0x97417385070012 0x2f9400440a98232 0x91a054c0a9021f 0x181c4aa86711636) (w 0xbdc17e863b0dee 0x10ec31c869d063e 0x197a08bc1bb0012 0x18cc31c88310d3a))) (q (q (w 0x20cc58c412385b6 0x96436285430b66 0x11e40598123023e 0x1f14135864105b6) (w 0x2407e84010876 0xbdc23641238c32 0xc9408b8a1c826f 0x2407e81370376)) (q (w 0x180c2f1811e822f 0x11ec412863510be 0x45c34b869b0d3a 0x3f416e80bb0166) (w 0x112c3e286410012 0x133c0878123184a 0x201c00481190822 0x14cc05487a317b2)))) (q (q (q (w 0x60404140a99012 0x22041c53309ce 0x11c44f040b385fe 0x9ec4be8a8c821f) (w 0x26ec1648aca822f 0x264044412388e2 0x5162f685e48287 0x1e4a0adcbc11219)) (q (w 0xdc429141818006 0x60620881808317 0xb041c883e71541 0x29220c8c9d3058e) (w 0xc242e983230482 0x18c431c88410d3a 0x3bc0c841b38602 0x64618081b313fa))) (q (q (w 0x24620d9c6bb0b75 0x30840d941b78d76 0x73627388dc8367 0x201a0eacb1b0ea9) (w 0x2409c82058c82 0x464208844b14a2 0xddc0d984cf0286 0x4e4320420b8f46)) (q (w 0x201c0d981430012 0x1e8c105859509fa 0x50c08c84110896 0x82e1bb81b3099e) (w 0x8b627e859514a1 0x64416188551521 0x298c21285530faa 0x243d180030fc6)))))) (q (q (q (q (q (w 0x82c3c981430366 0x21342448398849b 0x225440342878bda 0x1f8c21287d5050e) (w 0x298c342855f05c6 0x6cc3d187930006 0x93440481430416 0x2c0d8818a849b)) (q (w 0x1284511418b8a66 0xfc0908b3f0c62 0x6c41b881e300a2 0x241c59c844a8363) (w 0xbb42fb428781ce 0xdc460c800a8513 0x14940f180430bee 0x8bc2b0855f003e))) (q (q (w 0x7e1438bdd0356 0x2f74139855f0511 0x8ec17f86d48087 0x2bbc075803f03c6) (w 0x8be26785f70bae 0x1b541f180eb009d 0x6c411d81d9157a 0xbb440482710602)) (q (w 0x241c225822f0bda 0x145c02180b101ce 0x7c2b685710a32 0x133c08c80090aa6) (w 0x1e8c44982ad06ee 0x6cc12685330aee 0x62c225401f8286 0x46407380e301ae)))) (q (q (q (w 0x6cc26787a30286 0x17dc20c87e28087 0x9cc0f88b0105da 0x15c40218bdd117a) (w 0x133c00f8a5b0ada 0xab410583770366 0x14cc2bb87a31126 0x176418a401f849a)) (q (w 0x1a6c31a8a0c809f 0xb24399831f00a2 0x2f7413981ab0456 0x13c52d80430ae2) (w 0x15dc29982ad1126 0x1e8c0a1800904f6 0x7c17a83770366 0x4640c0844a8087))) (q (q (w 0xddc0d984cf0f46 0x269a027c1430086 0x13c212883f12ce 0xbd40d987a314c6) (w 0x240a18043003e 0x8b4102883e81af 0x4e40d9804f084a 0x1e8c00481430086)) (q (w 0xc4c1288a768087 0x1e8c11b800904f6 0x35c00f85df0086 0x2413d801f062a) (w 0x2a5458c8108803f 0x18ec34e86f70efe 0x1ac4fe89c70c72 0x50c07e81b3003e))))) (q (q (q (q (w 0x10e3f187930012 0x11c416e807b0241 0x1f543bf88070d6e 0x50c035801f0232) (w 0x9a42d1404f8366 0x1a14434892b0732 0x13fc0c885471012 0xc9c19484a10f12)) (q (w 0x1adc23989b707e6 0x15dc02787d50efe 0x109400f811904f6 0x154c29584e700d6) (w 0x10c208800314c6 0x6cc00487a30286 0x291c26a40038f26 0x3bc1f586ef04b2))) (q (q (w 0x7144d9885d10b6 0x46a021c32d14de 0x56c34b86310276 0x1f8c18080fd1782) (w 0x11cc021404f8efe 0x1dfc3fb87d50d6e 0x202402784250232 0x6cc00f80030a66)) (q (w 0x112a021c0090286 0x10c27381cd153e 0x133c0a181190bee 0x224c15683770366) (w 0xc29985770f46 0x5fc06380828087 0x13e29987a3055a 0x3e403083e7135d)))) (q (q (q (w 0x13740e289b31242 0x181435b8473065a 0x46400487f70faa 0x1f8c21285771126) (w 0x50c2e580a9009e 0xc299804317b2 0x1dfc0d9801f0f46 0xaf43e24003803e)) (q (w 0xfec03e401f8006 0xe00f80030087 0x7e21d84250f79 0x1f8a027c4650739) (w 0x464001825d05ce 0x216c1dd407b8286 0x20e04a814280fb 0xa04ac2cb16d5))) (q (q (w 0x1ec21287d50106 0x2dac10c8c0280f7 0x201a041c5070326 0x2d412c407b80f6) (w 0x27cc0a140a9823e 0x29f434b88290012 0xe03d80b30006 0x1b12004c259023d)) (q (w 0x278c2588a1900a6 0x7a4501852913be 0x3d408f8a290d82 0x1c9c41887310c76) (w 0x14e2c7872f10be 0xd8a03dc9690f45 0x2ce201858f01ee 0x19b2013c0270f45))))))))) (q (q (q (q (q (q (q (q (w 0x68424540c793ea 0x12cc2ce40d7833e 0x4261ab816681c7 0x22ca073c0e70f45) (w 0x12a4296414384b2 0x36e06d87a282b7 0x1e8a0b3c5e90f45 0x11a4473418184a6)) (q (w 0x64610087388317 0x1e8a0cfc73f0b5d 0x5dc3d141ab85d2 0x6c613887a282ef) (w 0x1e8a0d9c2750f45 0x20543d141838306 0x76613987a2839b 0x1e8a070c0e10f45))) (q (q (w 0x9e43d141f184ee 0x35606a87a28403 0x1e8a06cc0d90f45 0x3a43d140df81be) (w 0x81615587a281d3 0x1e8a0bec17d0f45 0xa843d1420b853e 0x8b612787a28457)) (q (w 0x1e8a117c2510f45 0x6143d1417f82fe 0x6260c487a2830b 0x1e8a126c2ed0f45) (w 0x25443d1424f85d6 0x94e42c87a284a3 0x1e8a134c2e30f45 0x1b643d1427192ba)))) (q (q (q (w 0x9d630987a284e7 0x1e8a13bc8df0f45 0x267c3d142799326 0xa264cd87a2850f) (w 0x1e8a14fc9830f45 0x25e43d142a192ee 0xaa64dd87a28547 0x1e8a155c8810f45)) (q (w 0x1243d142ad9146 0xae642587a28093 0x1e8a15ec8ed0f45 0x2cdc3d142c18cb6) (w 0xb8e59e87a2858b 0x1e8a173c25d0ccd 0x22443d142e9931e 0xbb644e87a285d7))) (q (q (w 0x1e8a17bc9910f45 0x97406542fd9746 0xc2637187a28197 0x1e8a189cba70f45) (w 0x21f43d143158e42 0xca627e87a2864b 0xbc219ecc190f45 0x3743d142f184ba)) (q (w 0x92e12587a281bb 0x1e8a19dc25d0675 0x21fc3d14347959e 0x27612e809c869b) (w 0x1e8a0c6c18d0f45 0x241c3d1425d876e 0xd8e1f687a2869f 0x1e8a003c0070f45))))) (q (q (q (q (w 0x18ac3d1436b8786 0xe1620687a286e7 0x2562091c1230f45 0xc3e943878022) (w 0x149c2f343938fae 0x1f821cac57d0bd6 0x7921c9c39307f6 0x16dc2bf855d173e)) (q (w 0xede151850283cb 0x13b2025c2cf0095 0x8ac0e643b98b62 0xf2616b89048787) (w 0xf460f682090ee1 0x21a172c1fb05c9 0x40c14143d9800e 0xe3c43d41038332))) (q (q (w 0xfac25386c28333 0x2b8a1edc4d909aa 0xb6417d43dd82be 0x76217dc31f060a) (w 0x163a1f1c24d01b6 0x6040ec43ed81c6 0x103620084d28817 0x10662cc85db1751)) (q (w 0x7c2125c9430495 0x1a840cc441b830a 0x1b3423a846903f6 0xb5c2d78739063a) (w 0x1c9442087310d3e 0x6662c7872f10be 0x7ee252846909a9 0x51218ec4b314ad)))) (q (q (q (w 0xf459941458aea 0x112e1658262807b 0x982236c2d70e8d 0x11b439341f783ee) (w 0x7c2244c58f08f7 0xe4140448b8312 0x12c429d403984fe 0xb5c5654281894e)) (q (w 0x129605881f08937 0x16dc3858be10b91 0xf12266c4930bde 0x2e8452c40cd819a) (w 0x216c5a8899c878b 0x441b28a5489a7 0x193435681710002 0x2b8c1fe83910cd6))) (q (q (w 0xe0c1df8a5489b7 0xeec1de8398877f 0x12162328491090a 0x5bc2698a5f135d) (w 0x225c393881b065a 0x1c9c196874712b2 0x28f439789310c2e 0x1c9438087310d1e)) (q (w 0x227c17385c482df 0xf5441c42e78b32 0xf4e0f781ed07a6 0xc642c0830f1381) (w 0xcb454486d68633 0x27942e243d594de 0x1d5c40344918b86 0x155425c83cc89a7)))))) (q (q (q (q (q (w 0x1e4a1e6c8410696 0x292c1ed43098612 0x7245258a3287b7 0x3c01a8b148393) (w 0x96a007c38306fa 0x692077c0ef01f2 0x3bc1418b450066 0x3be0b986450c9e)) (q (w 0x3e616f85f50f05 0x3ba0b9c8b90fb5 0x1cc4347863b0c2e 0x1e440b340ef8b1e) (w 0x1a7c0da41678092 0x217c39388310e62 0x15c40ec41a58e5e 0x5fe0bf8792836b))) (q (q (w 0x96e06a81810365 0xb12141c0d50815 0xfbc42e42df8222 0xd2c585437d865a) (w 0x1e4a1a5c7251082 0x7843c9406f80de 0x2f416a888283c3 0xe2600b83888707)) (q (w 0x90a1a5c3530695 0x2aaa05dc6bd0176 0x1d6a1a9c0eb0326 0xe42205c7ad00b6) (w 0x30c1fe83e10e7a 0xf8614e818a8187 0x7ee1c781fb142d 0xe3e0588947081d)))) (q (q (q (w 0x18ca25cc32d0739 0x3145b481c5009e 0xbcc1c9404f865a 0xe4e0018864838b) (w 0x166a147c56b051d 0xb5c06e44e38afe 0x9be001826e81bb 0xe52270c4a909c1)) (q (w 0xd741e643958006 0x926124879286bb 0x1e4a0bcc1790f25 0x14dc3c9417782ee) (w 0x13ee2978792879b 0x1e4a153c2a70f25 0x1dc3c9407980f2 0x5f60be879280ef))) (q (q (w 0x1e4a152c2a50f25 0x75c3c9420b8416 0x6a60d4879283af 0x1e4a0d7c1af0f25) (w 0x7443c9417b82f6 0x6b60d6879283a3 0x1e4a102c2050f25 0x7743c944fd926e)) (q (w 0x76e0ed879283bb 0x63a0f1c1e30f25 0x11a44e4418f8376 0x13fe14084d48377) (w 0xd1a281c5811011 0x3a1a3c22d0456 0x29416e80cf0c4e 0xff45378acb02d6))))) (q (q (q (q (w 0x216c238832d133a 0x1ca40cc400f945a 0x11d41f440a58b1e 0x182c33986f9048e) (w 0x30405a86010c06 0x87416b83e104c6 0xa740d240cf94fa 0x13641e087271062)) (q (w 0x1f9a0b5c72f10be 0x29a4005419995be 0x2d1214ec2a500ee 0x2d0a1f4ca310066) (w 0x2cca28bc587054a 0x142c11283e90896 0x1c94380863b0a1e 0x164439886171706))) (q (q (w 0x148632382648a33 0x14642908651158d 0x274521806100b2 0x1cc430b827b0232) (w 0x1edc2c887250e02 0x185c1c38bba8a33 0x148639789310e62 0xb4c51a864904c9)) (q (w 0x196428c882302de 0x185c3478119013a 0x5be2c885210e62 0x229228cc1ad0015) (w 0xa9403b806f03ae 0x11f419683b883af 0xde01b808a8773 0x104419d805b0389)))) (q (q (q (w 0xcee02d87ba838b 0xd601a803b0239 0x802057c131015d 0x108c3e741318592) (w 0x802291c0c50a43 0xa72292c0df02fa 0x8ac13c429d835e 0xa6409a81e28a4f)) (q (w 0x6a40f941358526 0x230c18782550526 0xaf60bf82bc8a57 0x122297c2d104c5) (w 0x5f40bb800b061e 0x14c609a81e08093 0x14ce14a8aa703b9 0xf1a29ac40304b1))) (q (q (w 0x173c28585cd16e2 0x5b427743c7927e 0x43460a45378a82 0x76a086c37508a2) (w 0x434099437582be 0x4361cb84c90b3e 0x9dc1dd82fd0949 0x119453f88e102fe)) (q (w 0x25241ce41338bca 0x2d1a1cbc7b10eba 0x202034c069048a 0x4fc09680150c3e) (w 0x14f427c4015827a 0x30c42e340818ece 0x1cc430b89e908ca 0x4fe0ea812d8b16))))))) (q (q (q (q (q (q (w 0x2b7402384cb0d8d 0x11e124809b008a 0x76c02383e50259 0x14ac2cc813f0492) (w 0x15240bd80b10fde 0x44429581d70252 0x14e42bf87b3054a 0x9da023c5890bf6)) (q (w 0x1ecc0888309058a 0x17ec2bf8539008e 0xd441f840478b12 0x145c2ed8193083e) (w 0xa942bf85710ad2 0x5ec280409b8222 0x95c586412d8a92 0x1bc03b800a83af))) (q (q (w 0x824107896a80ef 0x4a4058813f0413 0x14ac2cc81d700ee 0x24a094c2a50222) (w 0x78c10683d7008a 0x11603c824912d6 0x14ac02281290fdd 0x26c02382a50222)) (q (w 0x1ffc3d985890bf6 0x27a41778ab2808b 0x11e2a481d502ba 0x80c14788e3012d) (w 0xbd403188870996 0x16fc00588fd021a 0x76c10b81ad0592 0x1664023824902ae)))) (q (q (q (w 0x17ec2a4812703de 0x444295817b0b12 0x14143f783b5054a 0x14e42a4817b03ae) (w 0x44429585890bf6 0x1462031c09b054a 0x2d2a04bc13502f2 0x81c12485c703aa)) (q (w 0x16640eb809712d6 0x44429582090afe 0x16242fd809b054a 0x1ffc09380630fde) (w 0x162422487b3008a 0x18e0bb8250808b 0x444162828904ee 0x63204bc2050afe))) (q (q (w 0x146204dc10b01aa 0x26c0c682ed01be 0x6ca06fc2050b02 0x25c224410b82fa) (w 0x16242fd80450f66 0x25e29487c4808b 0x217c398863b0ed2 0x1fbc3ea85930e5e)) (q (w 0xdaa022c045021b 0x49e10581ad022a 0x18e105824f00c5 0x1d541e980790109) (w 0x21ec11c89d70732 0x16644ef8a4b0efe 0xb0c0fa81ef03da 0x275c023875280f3))))) (q (q (q (q (w 0x286c43d815709f2 0x277c52580790efe 0x138c2cc85a70586 0x1cbc42f881b03ea) (w 0xb2c393861714fe 0x1a7c191823b11fa 0x227c17a85930e62 0x1f543e2857f03da)) (q (w 0x1ecc15281110a56 0x162422487ef008a 0x11c452581a4808b 0x20c440382d71246) (w 0x164c397885f0e4e 0x1fbc02287d50f8a 0x18c1848490808b 0x44406f4047850e))) (q (q (w 0x4342dd80450f66 0x82c2cc8046808b 0x292c5aa8390808f 0x1a3c51a889913be) (w 0x1cbc42f82c30e62 0x1f543e287ff0b1a 0x14e203cc7ef008a 0x2160ed81e302fe)) (q (w 0x1bc042819304fd 0xb2429282830016 0x27c444c82ff0476 0x1a3c34f82050b12) (w 0x1ffa037c5930e62 0x217c0f482c30502 0x21623885930e5e 0x1ba06fca0f10f5)))) (q (q (q (w 0x1da2037c04500f2 0x217c398863b0a52 0x1e603785930e5e 0x1bc03c861d0ebd) (w 0x1d9203cc7d5008a 0x11403780790c3a 0x19cc507866a808b 0x6441f0821d048e)) (q (w 0x1a7c16b8a7d1552 0x1c0439388310e62 0x164c397885f0e4a 0x1e617286cc80df) (w 0x17bc10885c1098d 0xa4022410d8b32 0x124c08683968053 0x1c2c17a84870ee6))) (q (q (w 0x4a62bf87b70bde 0xd4453080eb1639 0x1db40b7809d026b 0xf7a086c57f021a) (w 0x1fec1ad8355019a 0x185c3b6816f013a 0x1c9c40d885b0e62 0x13e43fb409d8b26)) (q (w 0x43404e84cd0a7a 0xa42c987271036 0xe0c3c1409d808a 0x4d4285410d8eda) (w 0x154c18f82d50eb2 0x43438585b705ea 0x1cc434f809d0196 0xa42c987250e02)))))) (q (q (q (q (q (w 0x162422687ff008a 0x11b43b4409d8052 0xa404e85930e4e 0x2a8c38540298f8a) (w 0x164c398869f100e 0x1d740998080813b 0xef42a982370b86 0xea438585b7008e)) (q (w 0x1db454385ef0b32 0x15fc26284cf0b96 0x5fc17e81f08103 0x13e405880bf0efa) (w 0x170c470853d090a 0x16642db886b0aa6 0x1ecc26284cf0bde 0x2045d88807008e))) (q (q (w 0x1cc430b809d0592 0x1c04393881b10b6 0x1ffc21685930e4a 0xa402283fb0fc6) (w 0x1162168044808f 0xb04172889717e1 0xaf417c87f7065a 0x1b341a788fd043a)) (q (w 0x1ffc3d981270416 0x24c439287011036 0x18742c987270e5e 0x206474877f0ed2) (w 0xd3c3fb83dd0401 0x1dfc093820b0612 0x164c393881b0f66 0x20430e82dd0592)))) (q (q (q (w 0x11c01480450ed2 0x1f543e283fb0fc6 0x143401e850a8053 0xbd42f38553007b) (w 0x101c55488fd043a 0x12ec1c0404585ae 0x144c2008a6d0442 0x100c397893106ae)) (q (w 0x11e2c58725104a 0x19b2040c4310051 0xe1c304861b13ae 0x278c5218bb701e6) (w 0x1da45d9865916d2 0x1cc430b863b0d3e 0xa404ec3770b26 0x275c33440818102))) (q (q (w 0x278c0798ac30c36 0x2edc32c83870197 0x2043ea410d818a 0xd0401640819232) (w 0x20604087d4805b 0x2974552839f0819 0x1c9441287310c76 0x4ce2c6872f10be)) (q (w 0xa5401381a904ed 0x18c461830f1412 0x4d62bf822d0416 0x1eca09fc2dd11d1) (w 0x2040aec807026a 0x2ad4253853a8103 0x11c44f484d50782 0x1c9c41887ef02df))))) (q (q (q (q (w 0x2042c5872f10be 0x18743b440818ffe 0x204014843102f7 0xa2040c3fb0fc6) (w 0x10b43b440298852 0xa6014808083ab 0x1f8a040c5990559 0xa63ea83fb0052)) (q (w 0x76a0ebc4750349 0x2520f1c291154e 0x226410d803906de 0x1a7c0e982ff13e2) (w 0x141c2c787310d1e 0x25601480398f66 0x444152829d0a61 0x13ec27388e5035e))) (q (q (w 0x13d20e9c57d0ed2 0x226c50d823b06ea 0xcb41fe8a4b0586 0x7d43e287f70936) (w 0xa4c295807705ea 0x206c08882a514d2 0x164c397885f0e4e 0xa40d781d30ed2)) (q (w 0x147a04ac0950fde 0x13ec60984e7025a 0x162408c8450825b 0x75404ac919012a) (w 0x46423d812883eb 0x221407741298e4e 0x164c398863b0252 0x1eca077c50709d6)))) (q (q (q (w 0x124c1ce4129905e 0xcb45d888070efe 0x1f143fb891714fe 0x164c39887270c2e) (w 0x25401481f501de 0x201a077c3fb0fc6 0xa409681d30912 0x12e440340ef81de)) (q (w 0x102416b84651762 0x216c3fb832d0e8e 0x75406285930e4e 0x29820e9c09501de) (w 0x3345c18a430196 0x31432c81d30f82 0x1a7c31d861703aa 0x25407785930e62))) (q (q (w 0x27204ac3fb0fc6 0x25648c80950862 0x5dc0e885b90015 0xc5429281b5045e) (w 0x93406d83e3067a 0x16f4100409d840a 0x139c0bf850111ae 0x7cc2af804c8197)) (q (w 0x6d411781770016 0xf8c19e83150a4a 0x8142be824d01b6 0x33604a815c809b) (w 0x60c077c13f0efd 0x49c560800b061e 0x8b410581af14d2 0x33404a80290f66)))))))) (q (q (q (q (q (q (w 0x140429e849e819b 0xc4a0aec4e702fe 0x1a9c46b88f713d6 0x139c27d817f0196) (w 0x2c644ea84da8197 0x1fdc3e2877f065a 0x217c49884110a0e 0x162c393881b0e5e)) (q (w 0x9ec10284310196 0x201c04e80cd0197 0x2763f78029012a 0xa404a804d0195) (w 0x334403809d0fde 0x1340bd80cc809b 0x27627d815c809b 0x27bc19683c509b5))) (q (q (w 0x206c20887c50fee 0x1c9c397885f1262 0x1da2065c4710b1e 0x274065843100a6) (w 0x11c404a80290a0e 0x24643f7804d019a 0x334216817a809b 0x1f541fd87e3009a)) (q (w 0xc445fe8a52809b 0x2eb447e405383da 0x1cb459340959136 0x1b0c04a82f90606) (w 0x1f144ef82c31496 0x2762c9872f10be 0x221c5038165051d 0x2743f740cb8526)))) (q (q (q (w 0x2e4427b409d809a 0x19643838b8d0cd2 0x185c21887691766 0x1342c887310c76) (w 0x14e02980ca819b 0xfec3f180cd0139 0x32e214871c813b 0x1342168bb30ed2)) (q (w 0x2761fd87e3013a 0x18245db8b910129 0x17c34f86170c06 0x290c39880ed01e6) (w 0x221a04ac59314c2 0x8b411581111116 0x5760d5841a819b 0x2020b2c2a111ad))) (q (q (w 0xb343bf40818bde 0xb0c40386c307c6 0x8ac11680851496 0x10c43e2418393be) (w 0xbd418f81830357 0x44406681cd047a 0x1ecc3f7857f0456 0x217c398869f013a)) (q (w 0x33602685910e5e 0x1cc431d80970fdd 0x25e2c8872f10be 0x19422f81fd0d9d) (w 0x1da43aa89970a36 0x28241a7848a80cb 0x71c0c98b8f06d2 0x117c19181fd05ea))))) (q (q (q (q (w 0x1044043822d0d9a 0x7cc11a8aaa8307 0x1a220dac30f14a6 0x73612681850a92) (w 0x7a440383f700c9 0x7463f784a110c2 0xd3c0c480750059 0xacc0da81151412)) (q (w 0x8f412081cd0cd2 0x1c1c03281830476 0x10443b48087045a 0x9342cc804d0fde) (w 0x25c0e88663013a 0x1fbc2088769010e 0x1a7c31d872f10be 0x13404e85910e62))) (q (q (w 0x1fbc0b78806805b 0xc419b84d880cb 0x290c2398a7907fe 0xb435b877f14c2) (w 0x13ac04b837700ca 0x3343b48087146e 0x18ec42d883110be 0x164439887270e5e)) (q (w 0x1343f784110ffe 0x1f12016c09d0f66 0xbac2188807001e 0xf6c2d6400f8ed2) (w 0x17f416684d90782 0x8f4007877f08e6 0xc8c547831f13be 0xbd434f893110be)))) (q (q (q (w 0xbdc39887270e5e 0x1fdc11581110b26 0xb41ec80070ed2 0x1fbc208809d0f66) (w 0x21842b3400f809a 0x1a43aa8157028e 0x1cc4331868f0afe 0x66c2c787250e02)) (q (w 0xb60d5824d01b6 0x201c3f780850f89 0xb621887ff005a 0x1dfc2fe84a10acd) (w 0x15fc3ff819b005a 0x1c04398868f0fde 0x163c397885f0e4a 0x3fc1b28338805b))) (q (q (w 0x2c1415a81030382 0xb0c362887b0d5e 0x2264525823d0482 0x1a3c34f89f113be) (w 0x1cbc42f89310e62 0x1fbc20887c50b1e 0x134007802d0a0e 0x3c0bd8431013a)) (q (w 0x26fc4a08b5e801f 0x90c20380f305b6 0x47c51b86630d3e 0x1644398863b00d6) (w 0x1f12016c6bd016e 0x201c01680658852 0x10b43b487ff0102 0xb435b80ca805b)))))) (q (q (q (q (q (w 0x30a016c42d0ed2 0x47c52a83bf0076 0x194035832d13f2 0x18ec42d8a2d1262) (w 0x164c39887270e5e 0x79400388070fee 0x1da402684cf005a 0xb604e800f085a)) (q (w 0x1ecc0bd842d001d 0x180a007c919005a 0x272c0e4402d80ae 0x3e00787d48077) (w 0x1f2026c1110785 0xb442d7405787ce 0x2e440168a4480d3 0x17c556402d955a))) (q (q (w 0xda203ac12114c2 0x27c0e3800b0326 0x7c406981750312 0x198c36682c91716) (w 0x13ac11685930e62 0xe340eb407d8162 0x1d403e831b01be 0x18ec56886250c8a)) (q (w 0x21c39287010e62 0x217c0dd82f90822 0x1f618185930e5e 0x2b0a040c24113b9) (w 0x2160908a6100be 0x28c0a684b10115 0x22e0698ac302a2 0x22c19883530d81)))) (q (q (q (w 0x2c40f8815f033a 0x190c331863b010a 0x21611685930e62 0x1d424180b50059) (w 0x1cc431d82f500fa 0xea016c0810b26 0xbe40e44075847a 0x101c040807480fb)) (q (w 0x2e2c556407593e2 0x9145478aeb124e 0x25e213800e8117 0xd441bd89351625) (w 0x19e0338674813b 0x25c04fc17b0f65 0x282415888788147 0x101409c80e5020a))) (q (q (w 0x32e21387688187 0xd2450440cd801e 0xd44246841f0fee 0x30c1d18879074e) (w 0x135c4f48455020a 0x1cbc42f8931080a 0x98a061c77f0b26 0x3b403086091532)) (q (w 0x185c5308a4301e6 0x68a030c5930e62 0x180438c86510ab6 0xc9c1bf805904b2) (w 0x18405880b5081e 0x292c061809d0442 0x18ec2bf800f0b96 0x24c439287010e62))))) (q (q (q (q (w 0xe0c2c9872f10be 0xe0c3bf849904f6 0x169c09a87ff0f8a 0x16606680a3001e) (w 0x1cc434f81910089 0x1c9438087271062 0x20ac53540458b26 0x114116820b01ce)) (q (w 0x6ec52585630efe 0x17ec3ff87c5100e 0x9ec007858900b2 0x1c9c41887310d3e) (w 0x28c2c9872f10be 0xe0c22b826c808b 0x169c09a87c507ce 0x135c26a800f080a))) (q (q (w 0x164c397885f0942 0x39c20b818c80b3 0x9f4037877f0416 0x2c6c02c87ff100e) (w 0x1142508b2109ae 0x1cbc42f800f0afe 0x1fbc06680a30b26 0x166211800e808b)) (q (w 0x11600784230089 0x5aa037c9cb00f9 0x217c16e827d08f2 0x27436540c38e5e) (w 0x47c52184bd0d4a 0x18ec007857f080a 0x36e39789310e62 0x2824116820b0215)))) (q (q (w 0x3c210804481ff 0x41630e87a88207 0x223201cc0390205 0x282420f8b8f06e2) (w 0xe62085c1af0afe 0x27dc2a6840f0156 0x23f400582c90e26 0x107c17a830f06e2)) (w 0x15fc2c48a090216 0x40c09685990846 0x55c00f128e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(3,127008962437172),(4,14647975842554900037650),(7,17114497145),(9,881511235427146516275724058633),(10,47189804860815855606329152265093546000),(13,16711753814),(14,58491711198739650616336678525671383065),(15,136903492550728),(19,846777896961876020),(20,1148544363044741160),(22,292673244178011471608479603761763542335513),(23,3468379729263224496135),(26,1261046930004410375),(27,9961593105865477586959),(28,9408807851575434715176),(29,106390084248995094684090412),(30,886398317388662196782533804072),(32,855785096552194183),(33,16710803528),(34,9408875428665898246184),(35,4649124498760406736921),(36,77078208303230768560635944),(37,224858516987950),(38,9076766462650870865972),(39,633901768398830475037039075350),(41,5172633488472244598832289065394326),(43,1032471312609716564089360252934),(44,140202162593913),(45,139102516093015),(48,4464440857750654885908),(49,1139511322648936488),(50,15101255752),(51,180754056774254434499455762441),(52,1711436584052023349),(54,139104865656919),(55,106390084248995095019634732),(56,175930384293941),(57,4612068861781056102408),(58,871606506334707891176473026601),(59,84122438541352),(60,1603347994575863853),(61,959374481762787380),(62,871547570167781334698428842028),(63,1135023664531251253),(64,68727597277225),(65,42207978913407579308308911862795526150),(66,1338000906731663499819688395342212400999148770694172721128369023033360),(67,8412152194057900466201),(68,16711860248),(69,96724987302694057702268945),(70,62871743399174749788635270),(71,21104029984379203537985665362032926728),(72,871606506334599799287858036777),(74,544964694721634324),(75,140202162200697),(76,16711868440),(77,9076626847212118368308),(78,693323499212136073735443111961),(79,12215058553),(81,140202162438265),(82,572025880273756213),(84,119996218102225134472577045),(85,42374274369938158237292877607534010408),(86,69827377684533),(87,842259452048605331),(89,544988887064838169),(93,4464440861598610071577),(97,207266331238429),(99,17531121683041232512786438),(101,14430150680),(102,140202161938456),(103,34714589253376493169190764677826320870245839085574),(106,84122639949876),(107,255041339906525182220868722709),(108,117107988783156),(109,513188182962368129896480766671518901010438),(110,6789203543979815764029),(111,7261974179028373848279397643436076),(112,117108257234996),(113,207266465652833),(115,117108525670452),(116,117107988668468),(119,85770296565845),(120,124825391296342949835776009),(124,1135023664799686749),(127,7932924193449976430632),(128,886403153092084788631398088777),(129,1148544363246067752),(130,900819989152989209),(131,8523538487),(132,1022627332297918447693813170216),(134,53175367506826673960692482364418482185),(135,69827377766485),(139,68725315657781),(145,1032497607963850357529677168692),(147,968374534258720808),(148,100061262815257),(150,9408979015306558496808),(152,828752501322260532),(153,544992186270933017),(155,68723436609558),(157,1441203012210237461),(159,68727597604893),(161,119996218102225134472544261),(162,1148557009912316124),(165,1720444884764966935),(167,14021110831814080708685),(172,139102583955577),(173,1585320400987480137),(174,8449410521610939695156),(177,562974695184465925),(178,4706086068665628226504392199807028),(179,75263528333258758529654836),(184,107605171299141992176746500),(185,139652339761278),(187,95118829191208),(188,95118829854760),(190,90718635196456),(191,125905154768936),(192,12013690932),(194,125905692565556),(195,16711843993),(197,563003286044237884),(198,9076626847211917049908),(199,1026915284114505769),(200,1711436585998131245),(202,382840056878178329),(204,1135024762365378681),(207,237502900961340),(210,113945870621596974534213692),(211,732949363068065805943653335046),(212,100617059360808),(214,100616522227752),(215,127005875298344),(216,846777896962129972),(217,828760198978109492),(219,16710893653),(220,1035927981531652233),(221,193522435891291),(225,12101501001654058819601),(226,9334737114967692730421),(228,871547570167781334698093297708),(231,210015244132399),(234,15101255704),(236,846777896961998900),(237,6789194543930004275240),(238,8560118009300832780328),(239,2089328377956710272180614368395289),(240,8560118003803140194344),(241,472950223541218124266982146088),(244,1585335794821480533),(245,37478951172067865758367772),(248,846774597487591476),(251,1387141674136117293),(253,7748752016770601905345128661631020),(255,14020912673427523215380),(256,846777896022474804),(261,101717106917416),(265,563016479042773062),(266,4095636594410358423596),(273,1612345296145604655),(275,812186592452325402544458235908),(276,15101239320),(277,101717107744820),(278,12282388532),(287,27203819665191654587318321),(289,4464440861598610038788),(293,1148557009911996468),(294,139100905775156),(296,846777897297674292),(297,1121499673590530100),(300,1787969185918369801),(301,828752501658509364),(302,9335083923479846879284),(306,93098061459254595310223364),(308,103915527053364),(309,436896997912944662),(310,37480131907821365780660252),(311,71939609689777462985670839),(312,1121496923536261172),(313,1153058409375260724),(314,76169374120717993496444980),(315,139100905914420),(316,76775866172376164510892084),(322,279253416688271382),(326,138551150108828),(329,855785096552431766),(333,170427993604121),(335,8449437545956878884916),(337,1022418281489924148),(338,101717107744808),(339,136901614297128),(340,1032498819066385770107799896116),(341,117107988676660),(343,3481897),(347,1261038134985170951),(348,968358592548855860),(349,1139536064412590180),(350,8449437548705657290792),(353,1585320400853246025),(355,15090697706924220538905),(358,222105442828317),(364,175924880678941),(367,9076766458802043297844),(368,4464440867097980248089),(369,1031424930250530868),(371,5192928284428498097129128608366645),(372,76473819184913245789143092),(376,860291444220592181),(377,1139537163924217958),(381,792320011858181396235859337245),(386,175930383654953),(388,1031427681042202664),(389,1261091464386519081),(390,1720444884026638383),(391,140200551833772),(396,9445881522746383851692),(398,210015244525627),(400,572008833883799600),(402,846777895552704564),(404,1139527816062410804),(405,3579082729298288107545),(407,27203967239142594794635270),(408,1333088032240345093),(410,117106310848599),(413,9334953287748799856712),(415,1153060607122374684),(419,959370087005102132),(421,933473288400235109848495808585),(422,959370087072161844),(423,86321663098932),(428,423386198627786759),(430,1860056472005304399),(431,16711852056),(433,8449568153646620778548),(435,4575283464425022300206),(437,7932928714642998607924),(439,175929981124653),(441,959367336950964276),(442,6789194543928124440613),(446,30528956027997586175721489),(449,66524010487833),(450,70126147105804338179899444),(452,25388807397082652425232390),(453,119696643221686665119080477),(455,1139527817539125269),(456,224306412503116),(457,1148557009912053934),(458,9408911461311812714686),(464,1950276897414127641),(469,544983388566921241),(470,3481929),(471,153937466564628),(472,1022594089789506724770444140617),(475,70126147029240944149037108),(476,37782916814587379480756253),(483,945894393560822954301036380204),(484,69827377963061),(486,136904835899432),(487,4058747618660606066710),(488,586846450364727971847129333894),(490,3726656680789190934548),(492,69822218027972258880102425),(496,1711436584387829820),(500,886449696736117415162172088327),(502,8523817057),(505,29319919527911915526496276),(506,1720444883154165807),(515,21475860539),(517,1139528365683712054),(524,9408979010907908071607),(526,828762947890700311),(545,123705326469192),(546,16711360608),(549,169328750534676),(553,54500376308330998775789920149679185990),(556,2555893126203498307718970454753288),(558,7268562140733347536921),(560,572010484828921881),(565,391853303446970393),(571,210015244632161),(575,29017651170518961356374044),(577,1261037035473543173),(583,8523620444),(587,14942425702990713929806),(602,14295441504),(608,68726255099945),(609,210564999929897),(617,175938772312112),(622,4612140935321771155529),(623,693273625967052098187840380953),(624,436896997912944648),(625,1153061707776221399),(626,3800466178930859647044),(636,1603340847750488137),(637,128108608659496),(638,136901613223976),(639,106390084357097981033021516),(641,16577388670),(648,886442145340542862709282889798),(650,1585335794821365789),(651,7932924208294592192552),(654,16711360596),(656,1008924527520645204),(657,67707778903647234107318293),(658,6936804518167793008680),(659,76775866167856072209104948),(660,12987768889119206875161),(661,9408668240540165390376),(662,1585320401457242185),(663,1387177408666705940),(665,4990047223805073543605530114949160),(666,1787976885721047049),(667,1603350193599062061),(671,1603350193599258692),(695,1842001386330562566),(706,10330505474288394600455),(720,208915598516293),(730,6287802010311564353210281994936324),(733,1753300),(736,9445872513899338244253),(746,1126035161940942995),(752,6003801232325042848530973300244486),(761,14295441480),(769,218254266122244),(770,141304358969468),(771,213858904293420),(772,222652312633348),(773,224851335888900),(774,9408969982263881269300),(775,229252201357332),(776,68727597416507),(778,141303955308668),(779,3547445),(780,1736791),(782,8120623129),(784,3318031),(785,3350799),(788,3252501),(790,3318037),(791,3350805),(794,3449113),(796,3514649),(797,3547417),(798,3350811),(799,3547421),(801,3547423),(809,3252519),(810,29319919473868719998050326),(811,14295834648),(812,1387155418434150425),(814,270245116378267668),(817,3547433),(818,216057927548972),(820,217707194990636),(822,222105241501740),(823,224854020571180),(827,3350833),(830,563000536660877337),(831,169881795076132),(833,16979533911),(837,30239120105480),(839,3547447),(840,21475229743),(841,25389360799403214108672004),(847,3547457),(848,175930384293947),(849,1139533865389334624),(852,3318085),(856,3318087),(861,16711868512),(862,544975689837912084),(864,153933305790469),(865,222657145061452),(866,217709342736460),(870,8120664112),(872,229254953050189),(877,4685936918815998140441),(878,3800452665382795526166),(879,23019380823),(882,84627943580750642961260569),(884,12101519029247312207942),(888,572010485298929693),(893,1715930838434750537),(894,3481957),(895,2924897),(896,3383655),(898,4685968447312595968073),(899,1788082989398564889),(904,2990429),(905,9335169523762027266236),(913,1153061709319733421),(917,8523817008),(918,222105241526313),(922,15053106167432971141196),(929,1612442605138944007),(963,1148557009912430780),(965,8377269068686499480202566817071126),(1016,31133160651856074234175506),(1029,29139004497942),(1031,21475328055),(1032,1139533859148005463),(1035,423368603220484115),(1037,3416421),(1038,3468379737509561810952),(1039,3800466176181677662233),(1042,3383639),(1043,31133308234815862091358230),(1045,828760199582089268),(1046,34088551653396),(1047,46732935602201),(1048,3416445),(1050,563005485268844621),(1053,7859141735599918260276),(1056,3383679),(1057,4989943235330579381096770045665353),(1058,169328347684889),(1059,1148557009912430812),(1060,65976335400984),(1062,1148557009912176828),(1063,4095636601008770613294),(1064,1148557009912299708),(1067,210562987049040),(1069,3416405),(1071,3514721),(1072,140202699579596),(1073,32988905996324),(1075,819739250458689590),(1076,1148557009912398008),(1083,9150274193224595308596),(1084,1477231810236194886),(1085,3320765255823988736044),(1089,66524480446484),(1090,1261074419674193925),(1092,1126035162209747122),(1098,4612122914325386305561),(1107,3579082725447514095624),(1109,100615582834820),(1111,68727597662268),(1114,21476286524),(1115,170432825581606),(1119,175925887459383),(1121,9408668240540568223894),(1122,12214804567),(1123,117657945956485),(1124,175930249445405),(1125,21475876912),(1126,9408979025202096079020),(1127,3579082725450735730696),(1128,3579091732649990471688),(1129,9445881522749001547998),(1130,1842018978516606982),(1132,139652204838999),(1136,13208364209364797939719),(1139,563003286044246076),(1143,1535771458297954312),(1146,175930383720496),(1149,139100905914525),(1150,8120680508),(1151,3800421132487614603289),(1152,572010485298987070),(1153,77077544414117043620905126),(1159,1261055729318830105),(1160,572017632325910620),(1164,1753173),(1165,68726725001276),(1167,968374535333134468),(1172,16711868500),(1176,3514697),(1177,12101424440460527869977),(1181,563003285439946777),(1183,38387490413869084560539692),(1185,136901614297140),(1187,139103053717710),(1190,77380661434359819607163062),(1191,16711852118),(1197,21475876924),(1199,3579082725450735714312),(1200,229256563753020),(1201,154488632287300),(1202,28412966823213869524262934),(1205,8560118009300698333224),(1207,4464575988282216226838),(1208,69827109306430),(1209,117661166788679),(1214,12214525975),(1215,139650796069038),(1221,196834057052207),(1222,572017632124321840),(1228,9076626847213796245567),(1234,886461785994336093198434648108),(1236,824242854582960260),(1240,102762421323924269040902169),(1241,3394583752915957219336),(1244,69825297104956),(1253,1585335794821341257),(1255,69826371133488),(1257,572010485097603134),(1260,1585336894333083677),(1261,1585336894333083733),(1263,193520556793941),(1264,69827377766492),(1265,153937332346899),(1267,227057674731582),(1270,933481146750405713600474062873),(1271,1603350193599258697),(1272,21475287088),(1276,99135643833552435346219033),(1278,1261048030589820950),(1279,96716094895681971345858566),(1280,3137817),(1281,1585335794821406800),(1282,8523620412),(1284,118209782145156),(1286,153935319080968),(1287,1612482187558133839),(1289,16711852104),(1290,11953981098307493601284),(1294,53174799121505360246841867837464788996),(1295,4575283473772683313201),(1296,279256163923705876),(1298,693271812246254257468029861894),(1301,1144052852139499615),(1302,1878069770868924493),(1304,196819493773319),(1306,170431214968879),(1307,1261054627659587589),(1309,66527702065188),(1311,196819494248527),(1312,1824027674583752780),(1313,66522131365896),(1314,66522131382280),(1317,193520556695625),(1318,4686035998008136097852),(1323,210015244501051),(1326,193520556761168),(1328,66522131382292),(1331,1842020078028251140),(1332,968375087236694163),(1334,227056533954630),(1335,12544240884268099248148),(1337,69827109437502),(1338,222852783929084812671995518985),(1342,175930249560117),(1346,9335178530960543547549),(1353,130307430326444),(1355,170432825581590),(1356,222105442885678),(1357,1441221703773904944),(1358,138554371571901),(1360,4685968444013859700798),(1361,21476401212),(1363,12819341489),(1364,68727597342768),(1365,7932955736241568268438),(1366,283750967458062340),(1371,30829748465705265861550086),(1376,8523251547150365376678),(1377,218254736023556),(1379,108209708004933900502892550),(1381,1878069770600489020),(1385,9445872513898734149806),(1386,1139532205316579349),(1389,1878069770264682541),(1391,8523817047),(1392,68725987065885),(1395,12684615801),(1396,81921736646678),(1401,1720444884026662999),(1402,1585320401322975249),(1406,1837521980522930254),(1411,1612345295138857007),(1419,732948758531360015135107252228),(1420,1585320400316342301),(1421,109957673000977),(1423,153937466564616),(1424,193520556818509),(1426,117106042126360),(1428,16710795288),(1437,1783478785128718412),(1440,4026982422),(1444,103367843486942513972305945),(1454,1720444883556900943),(1456,210015244632123),(1460,1261054628464893974),(1462,222109872152620),(1468,13504629019898135560230),(1469,119996217958094553032572932),(1470,1261055727171215367),(1471,208915598712877),(1472,55617340012335922936791142),(1473,1387164214124453908),(1478,1387137825308483604),(1479,9408695262138332397718),(1480,26575626284),(1484,8120885303),(1499,1441321209106374676),(1500,9371648620262064889941),(1505,162184005533772),(1508,27716673591),(1513,29319956398883712532529156),(1514,85768417288277),(1517,210015244501039),(1522,47832447000596),(1523,96723142196017547772608572),(1537,76775866388575340004229286),(1550,69825498357789),(1551,69827108929583),(1552,16711852128),(1558,16644038743),(1561,1031444175731146949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50438983d11525 0xfe43aa8463011a 0x9401081c30732 0x3942078327068a) (w 0x4b44a3877f000a 0x201c42280ab0b32 0x108c2c487ef0f8a 0x24c439886170206)) (q (w 0xe406685930e5e 0x64401d4021801e 0x29f410e8407004b 0x1a7c21187c509a6) (w 0x217c39388310e62 0x169c00785930e5e 0x1440ed403b8fde 0x1a7c191811f0476))) (q (q (w 0x5e42c987310c76 0xc3c14580eb1412 0xdb41ca841f05ea 0x33401d80210aba) (w 0xe408181af0afe 0x1dd2010c00f0842 0x3a407f40398186 0x49c534836b0016)) (q (w 0x28c01dc1af0416 0x8600781030042 0xc0c418885f0049 0x23f4393872f05f2) (w 0x19c52240258b26 0x64406080b5155a 0x1c9c10e883100c2 0xb5c2c78aa911fa)))) (q (q (q (w 0x27422e840e80a3 0x1af44f680b115aa 0x15fc40387c50ed2 0x109c2c987310c76) (w 0x16602c8021001e 0x64453e823d00dd 0x217c3e285a709a6 0x1c9c397869f1062)) (q (w 0x16401085930e62 0x1663f7800f0846 0x10143e1802d11f9 0x2dea033c4270ebe) (w 0x30405a863b1586 0x25439882411722 0x1be2c986cd11fa 0x1af415b89ff01b5))) (q (q (w 0x1644398863b0d3e 0x3343d9802100d6 0x1442046c7c500b2 0x274075825d061e) (w 0x1af44f6811f0162 0x18ec38088070ffe 0xf642c887310e4a 0x10443b4808700d6)) (q (w 0x8b400784270afe 0x16404687c50042 0x1d72046c00f0846 0x1a7c42f8075084e) (w 0x3c2c987310e5e 0x1aaa03ac021011a 0x89c06980ab8c5e 0x36c050809d0002))))) (q (q (q (q (w 0x30c35e89ed13fa 0x1ac00784050afe 0x18ec208808709d6 0x164c39789310e62) (w 0x23402c80750042 0x25c082875e80eb 0xc0c025407580ea 0x1b0c39686cd0646)) (q (w 0x6ec2038a4b0722 0x217c4e587310d3e 0x8404ec5910e5e 0x18b404240cd811a) (w 0x8f439686690c42 0x19c01682c90646 0x1a7c20284070116 0x30c39886630c76))) (q (q (w 0xf643e180810b26 0xc3c20884270ebe 0x30c3ba80e702ba 0x10442c98087045a) (w 0x3c21380210ebe 0x2342118075019a 0x863f78059001e 0x82016c2dd0175)) (q (w 0x1c8a010c00f0842 0x95413789030bae 0x105420b8aab0ae2 0x13241cc84950832) (w 0x1140d7812d0996 0xddc01084c5001e 0x19e619840e80b3 0x1660518059100d)))) (q (q (q (w 0x20c442f81910391 0x1c9c397830305f2 0xe6c16b859311fa 0x16426584c90732) (w 0x8426287ef0042 0x11401d809e80b3 0x8402c8427098a 0xecc542403b801e)) (q (w 0x1dfc2cc838f0592 0x120c05e88070486 0x1cc431d800f0d7a 0x25c3b4809d0b26) (w 0x8426584c90732 0x125403340458076 0x1af404e80b1100e 0x1142138769010e))) (q (q (w 0x13241cc800f0822 0x1fbc01d80210996 0x108c3e28021098a 0x38c4044021801e) (w 0x116010803b8b26 0x5540a980a7025d 0x19e5dc87da80b3 0x21ea03acc1d0eed)) (q (w 0x2182042c93f061a 0xe4c38980530a9a 0x7b42cc8293035e 0x217c29440538a56) (w 0x22e34d869d0c6a 0x105c29582ef00a5 0x20140a282a70832 0x1ecc4048465099e)))))) (q (q (q (q (q (w 0x262029c471100e 0x1d2431d885f0a52 0xb2c49f84770e96 0xc3ff8a0505a6) (w 0x14c2378467100a 0x10bc402405384f6 0x262029c0530f8a 0x14c3d98805105e)) (q (w 0x1a7c30b8bb680a7 0x87c3218058811b 0x155c042898d0e96 0x2a8202cc4b303ce) (w 0x21625783e70aaa 0x25e37b8709141d 0x201421280530fa9 0xb9c2a682f080a7))) (q (q (w 0x51442885ed10c2 0x27e2bc8003108e 0x119404f807500cd 0x1094029880517aa) (w 0x3d45a04053900a 0x1d60548a2080cf 0x1d407681431585 0x18d442f8a4b0d8a)) (q (w 0xb5c53e869b0d3a 0x27e23887d480eb 0x165a051c805084a 0x28c40340a7879a) (w 0x18f402c405380a6 0xb2c0428afd10f6 0x119c502830705a6 0x120c556405988de)))) (q (q (q (w 0xf9c258863b0caa 0xc0c03e887b0dee 0x218a03ac07505f2 0xb5c03a824102c2) (w 0x108c2088b250f8e 0x11d423489290fae 0x19a203ac05308e2 0x11dc11e874b0742)) (q (w 0xb4c165893f139e 0x170443040a3940a 0x2a62cc81450bda 0x2ee40280030ffd) (w 0x262066c9291009 0x19fc13340db818a 0x14f416487f702d2 0x202442388510152))) (q (q (w 0x2a606d8465100e 0x28e23784670145 0x11cc22380590f89 0x1dfc05480a30ed2) (w 0x1d402980cd08e6 0x1fba029c0bb100a 0x14c35d40598852 0x1d6094876880a7)) (q (w 0x201a029c0531009 0x215c5ae409f813e 0xff43f840a387ce 0x14c24740a987fe) (w 0x2024402842b0fde 0x33633e87f28177 0x36e0cb81cf0395 0x18c2072c8ef0811))))) (q (q (q (q (w 0x26cc090837914da 0xeb4054893281db 0x2a603580e50c6e 0x127203ac27b00e9) (w 0x2b4c3c3839b11f6 0x7b429e85450726 0x1bf4295870f09f2 0x440b680eb1586)) (q (w 0xf5402789b30dae 0x29c3fb832d14de 0x15e403a87b3054e 0x138c2cc85a70faa) (w 0x109402980030bda 0x1fc05d88050856 0x1f52008c805084a 0x20142128011018a))) (q (q (w 0x201435d87c50ed2 0x154c07680a88023 0xb24426886111a6 0x15e409086330c1e) (w 0x13e062806b0bda 0x1da400187d50ffe 0x1f14212807f084a 0x1fb402780cc80eb)) (q (w 0x1d43b287bf0f9e 0x109421580bb0022 0x10cc402800300a6 0x18fc00a4011900a) (w 0x20142178010802b 0x7740dc896a8023 0x14e0048b3a809f 0x9ac1c8856f0cb9)))) (q (q (q (w 0x15bc1f9407586b2 0x10041f5826d0722 0xfec255835911a2 0x1fe03584e106ae) (w 0x202a054c2151221 0x443f1876901ee 0x1f8c1fd851d0efe 0x2b8205dc8050022)) (q (w 0xb2403340cd895a 0x1ffc36d880910a2 0x104a033c8070006 0x1972072c4ab0dbe) (w 0xb2418c8a93071e 0x21444238723014e 0x15ec07288090c2a 0x126403387b3054e))) (q (q (w 0x3dc1fd87d5100e 0xc3ff843b12e6 0x1fbc05d83fb0faa 0x19e40280110fc6) (w 0x1ffc09c807f1425 0x1fe1fd87d50006 0x10ec4b989650f89 0x1fc40481450942)) (q (w 0x201c24c80030ffe 0x1f8c05d83fb0faa 0x19c3f78011100a 0x2ca400887e301ee) (w 0x4440287e307f6 0x19c21b880480cf 0x443f183fb0faa 0x4425687e280cf))))))) (q (q (q (q (q (q (w 0x11d407b807480ff 0xb5c200807f11ce 0x443f180670f8a 0x19e402843b0fde) (w 0x1d623a83eb119d 0x101440280671651 0x14aa033c805086e 0x442dd407f9156)) (q (w 0x12bc051401180ce 0x2ee268845280cf 0x39625184a90201 0x2024076c3ed0021) (w 0x11400840f78fde 0x3ec029835881ff 0x64413180cf016a 0x1a7c4e584d305ae))) (q (q (w 0x20c439886170c76 0x163c397885f0e4e 0x201c07b80210fc6 0x843f181c50022) (w 0x2002029c01101ee 0x2d45e940cf85e6 0x1af44e58b7d003a 0x217c398863b0906)) (q (w 0x201c00885910e5e 0x8402987e3038a 0x1f8a00ec01101ee 0x840078053866a) (w 0x40207dc01101ee 0x1c044e5815b0802 0x162c397885f0e4a 0x172c07d87e30022)))) (q (q (q (w 0x4400e80f70042 0xa5200ec7690fde 0x1af400840f78352 0x4061c1801081f7) (w 0x161416982cb0105 0x18ec34788b704c6 0x442c787310c2e 0x182041c4fb09ce)) (q (w 0x1ecc0d78c030432 0x160c27384fb0106 0x20e00880211012 0xe9c24087110a89) (w 0xcb41fe840909da 0x1fdc5c184210faa 0x185c3ff84cf0106 0x1c9c40d885b0e62))) (q (q (w 0x4400e81010b1e 0x40621087d48107 0x740418103818a 0x163c398869f00e2) (w 0x1c600880211012 0x74038810301f5 0x1a0c028880680e3 0x243c00880710fc6)) (q (w 0x1f8c2c787310c76 0x182028c01100e2 0x1a7c08188cb039e 0x162c39288410e62) (w 0x743f180211012 0x88c53940618022 0x84c0ff893f10f6 0xd5c380835d0802))))) (q (q (q (q (w 0xf1a038c0110a5e 0x2f423f806915b6 0xd74200821300e2 0x1c9c41887310c2e) (w 0x1c941ab88410e02 0x201c02380110b16 0x133c030868307f6 0x1da40088051003a)) (q (w 0x1eb401087b8803b 0x203401087e6808f 0x1f7401087f480a3 0x1a612c838a80c3) (w 0x16d2038c1cf183d 0x20443f94083946a 0x3ee20587b6817b 0x2764520852d0d85))) (q (q (w 0x7dc54d41039632 0x21e405d410585a6 0xfec1ab896f115e 0x442c8872f1262) (w 0x42e44180108177 0x1f7a08ac4230fb5 0x1f8a094c7fd0042 0x7407687c500b2)) (q (w 0x4b6010880880b3 0x4402c812f8fc6 0x1640e2880680b3 0x187400840598022) (w 0x50618286e4826b 0x20a0a1c659171a 0x2a5c082831f0596 0x43409040838602)))) (q (q (q (w 0x108c3ed80c516d2 0x7401080ed0f96 0x1cc430b863b0d3e 0x20a082c0110b1e) (w 0x18ec347869f110a 0x442c787310c2e 0x4360ac80108107 0x4340a2c00f02e5)) (q (w 0x416008810501da 0x108c3ed80c50129 0x25600880210f96 0x4404a81590289) (w 0x25600e810501da 0x31401a83e90a1d 0x17412388ca820b 0x15541b0405d8242))) (q (q (w 0x17201ec03d158e 0x1994339863b0d3e 0x163439886170896 0x181c32282650022) (w 0x163439886170896 0x1634398808d0022 0x1ac401e405d8022 0xf633286510cda)) (q (w 0x17408085230f7d 0x474019850e811b 0x1c04398863b006a 0x2e0c01e8a310e4a) (w 0x1c0439886170896 0x442c687250822 0x13c450a84ee8067 0x256c54c825f0d52)))))) (q (q (q (q (q (w 0x1a7c04680330182 0x1634393881b0e62 0x16404a80830022 0x21040384033803a) (w 0xd6008858d0e4a 0x41401ecb830079 0x31432c813500ba 0x7420880350066)) (q (w 0x1c0439886170c76 0x4402c858d0e4a 0x185c225803c8067 0x163439287010e62) (w 0x10d43e6403d8022 0x2b7c00886a30f7a 0x41401e40718022 0x31409a803500ba))) (q (q (w 0x1c04019807107f6 0x163439887250c76 0x7402c80950022 0xd629087be8067) (w 0x10a401ec4210f75 0x185c0a14035806a 0xd4062863b0d3e 0xd6008858d0e62)) (q (w 0x1f8a02ec33b0f79 0xcc008803515be 0x1fd2019c01d012a 0xd601087cb0852) (w 0x514351843500b9 0x202202ec011006a 0xcc02e8405001e 0xce008801d012a)))) (q (q (q (w 0x1fcc3e484290331 0xcc076801d0022 0x174099805080bb 0x16600880590066) (w 0x1f2402c84350fe5 0x174406800f003a 0x294019c0110066 0x843e540598022)) (q (w 0x843bc405d8f7a 0x8408a40718f0a 0x7402e893b0fc6 0x16602c80110066) (w 0x162041c00f0fb5 0x166008801d0166 0x135a046c4750e69 0x14fa04ac4a9147e))) (q (q (w 0x64450e40a58b42 0x18ec34f82d7080e 0x163c39388310e62 0xebc05a80c10022) (w 0x442c787310c76 0xf2400840b58066 0xd43f140c18066 0x164008801d0182)) (q (w 0xb5c037401d816a 0x1da400e80330022 0x1fbc3f1842d003b 0x16c05688068067) (w 0xfec3ea80110066 0x1dc1ba40358066 0x185c14a825704c2 0x23f4398823b05ea))))) (q (q (q (q (w 0xa940d7858d0d9a 0x201c3d9857d05ae 0x45c008801d1012 0xd4041805b100e) (w 0x1ffc008803307f6 0x1660978010806b 0x1be283803501da 0xc7c10e807d0f89)) (q (w 0x4416b8aa90322 0x1a7c2568b21100e 0x20c4397885f0e62 0x141c01a858f0e4e) (w 0x1be008806f00b6 0x1be037843d0039 0x464130838904c5 0x1bc0a24077803a))) (q (q (w 0x141c01a83ed0022 0x141c01a80450022 0x2e6400840458022 0x943e1405980b2) (w 0xb5c0088045006a 0x62c04a89a4804b 0x14dc25684071642 0x206c398869f05ae)) (q (w 0x217c39287010e4e 0xd6008858f0e5e 0xc411380ab01a1 0x42c03b80a10002) (w 0x7408c83570176 0x1cbc49887310c2e 0x8fa018c0110b1e 0x2c840c58aa9012a)))) (q (q (q (w 0xc42568a5d080e 0x30c16b8405006a 0x1c9438087310d3e 0x442c7872f10be) (w 0x10e400e4025804a 0x2f0a012c0250fde 0x424590840102b6 0x1cbc42f8725095a)) (q (w 0x1f2425a80110b22 0x11400e8025019e 0x10f4008805b00b2 0xcd40084025803a) (w 0x44012812e8063 0x963f18031015a 0x114012802911b1 0x1f8c0088adf0022))) (q (q (w 0x3b4008812d004b 0x9601284110066 0x2bc14b81a9062d 0xa62c3825714d2) (w 0x1fd2018c0ed0fdd 0xc4008802101fe 0xc63f1801d085a 0xc2019c43d0f95)) (q (w 0x7201ac011066a 0x1cc434f80910be6 0xd416b872f10be 0x94018858d0fde) (w 0x1f5400e84390022 0xbea008c03107f6 0x149a00ec103059a 0x109c02940258222)))))))) (q (q (q (q (q (q (q (w 0xd621f88048063 0x6b420e40318062 0x2c4155831f14c2 0x82c18482bd0592) (w 0x1162c987310d3e 0xaf202cc0310ed1 0x1be10581270556 0x16203bc5f9067d)) (q (w 0x44037407d8c3a 0x2982037c07d0f66 0x2c40d488fd083a 0xc2415e82c904ee) (w 0x1bc03e80fb0416 0x1be008880700b2 0x1efc02d80e300b9 0x108c202803d0b26))) (q (q (w 0x2db447e403d900e 0x217c08182d9059a 0x1cc434f83050e5e 0x842c480770b26) (w 0x16c0978011099e 0xf6037803d100e 0x14c01e84210fdd 0xf42128804807b)) (q (w 0x276458c801c80a7 0x1a7437b809701b6 0x18e431d8841055e 0x201200ec6310c6e) (w 0x8c4299403d807a 0xc2415e816704ee 0x13f40bf857b045a 0x1ea2037c011079a)))) (q (q (q (w 0xc3e187bf0db6 0x2074376806880ef 0x1ecc5a480fd104a 0x1ffc255840306ae) (w 0x1bc03b87ef0efe 0xc427e83290876 0x14c3f180590006 0x44403803d086e)) (q (w 0x1de40f87fe80d3 0x284c3f7807d8006 0x14c3f1805900d2 0x2022034c03d086e) (w 0x23fc27e83cd10d2 0x1bc3dc40918022 0x4427e83cd10d2 0x284c0188091103e))) (q (q (w 0x1f8c403805900d2 0x29a018c03d00a6 0x1ebc47f806f89fa 0x1fd42ba85ed0496) (w 0x1a450984370062 0x14c3f1880700b2 0x1ba018c011007a 0xc43ff40538022)) (q (w 0x1f8a018c03d0006 0x166083803d8196 0x4ba034c34b109d 0x201402cc0591732) (w 0x60406c81b280df 0x1be30e806e8123 0x2012048c0110121 0x442f0406f80de))))) (q (q (q (q (w 0x5fc1b987b2812f 0x1eba053c7690022 0x92055c04707da 0x1da4008858701c2) (w 0x10843f180210156 0x1eca012c06f0fc6 0x125c0d240ab80de 0xf8447e803316da)) (q (w 0x230c1648081012a 0xd1c11587c3030a 0x10f41b982e31156 0x1c9c418822d000e) (w 0x1cbc42f87250e02 0x1da400880310b1e 0x11a40344033814e 0xec4457814f08ca))) (q (q (w 0x20c457983f50956 0x217c39288410e4e 0x8ac070858f0e5e 0x1a600883470592) (w 0x1604461809b1351 0x8ac0c280691012 0x8b4018837305c6 0xcc1bb844f0022)) (q (w 0x1bc05584110fde 0x102012c229004a 0x82c0ee81e1154e 0x112019c011035a) (w 0x108c3f140418022 0x14240a540458f8a 0x5c19882e1034e 0x194c06980010032)))) (q (q (q (w 0x291433480a10c52 0x1af404083050d42 0x210439886630d3e 0x4403585930e4a) (w 0x4e401884050003 0x18200bc0450082 0x11400b8031013a 0x9403780ab0082)) (q (w 0x3cc0c980968033 0x10843f4830f171e 0x291407580a10032 0x4e420280170d7a) (w 0x198c073822d02ba 0x11403585930e62 0x9403780ab0082 0x403840178022))) (q (q (w 0x101400b8045005a 0x9405580410062 0x94059800180de 0x1f1421a87ee802f) (w 0x101c0634017802e 0x66464823d075e 0x10400083ab002d 0x640280250156)) (q (w 0x5e035819b0d15 0x2a72012c4250001 0x1f8a016c5010686 0xa8c0164025804a) (w 0x4401885a7076e 0x1061af8000805b 0x18e4027869d1169 0x2c4073811b051a)))))) (q (q (q (q (q (w 0xc42d380fd005a 0x10416480250006 0x13f41e6817f070a 0xb63d980110002) (w 0x1f144be84ad104d 0xc6012802d0cae 0xc43b484450001 0xc600080030ffe)) (q (w 0xb400088ff1425 0xc3ff80250062 0x58c5b6402d8002 0xe44533804b1372) (w 0x1d440e85570d86 0x12ac38280670802 0x1eca018c35700d6 0x10ec000402d805a))) (q (q (w 0x244019800a8083 0x8b41b1817f0612 0xf3400880011286 0x1dc3b440338002) (w 0x9401980030f8a 0xb4000843f0082 0x2012000c0011842 0x3c01d4025801e)) (q (w 0x1862016c8050002 0x276c26f40338002 0x23540d082848077 0x4dc4168391047e) (w 0xf0407a82ff13be 0x1da2020c4d51406 0x1f52022c001030e 0x114016404f8002)))) (q (q (q (w 0x19e21987e2808b 0x1a616481650401 0x20b440780b10261 0x1be008808b05fe) (w 0x43ea83fb0035 0xee161803a8037 0x1a6c34e863510be 0x1d4034831e80eb)) (q (w 0x14c30a8301010a 0x40bf84fd079a 0x441fd87e30af2 0x1f1400187ff002e) (w 0x5e00087d50036 0x48445380570c65 0x5fc27e806e80a7 0x43ea801b0f8a))) (q (q (w 0x4401680450f66 0x5c00d87c5112a 0x1f5401680450f66 0x440d840178002) (w 0xb600881b28037 0x7c2022c01103b1 0x4410040578022 0x1be00880e680d3)) (q (w 0x36203bc01101a9 0x4407440918022 0x26e008822c812b 0x21da050c0110499) (w 0x4412840a78022 0x2b600882528157 0x9c2057c01104d1 0x4413940b58022))))) (q (q (q (q (w 0x306008882a8177 0x9da061c01104e9 0x4414f40c58022 0x32e00882a8818f) (w 0x7aa067c0110c19 0x4434940d18022 0x21e008808681a7 0x9a06ac0111075)) (q (w 0x4415c40278022 0x36e00882e281b3 0x2c5a071c01105d1 0x4413c40e78022) (w 0x3b6008832481d3 0x1ea07dc0110495 0x441a6407b8022 0x406008818c81ff))) (q (q (w 0xaaa081c01102e1 0x4400341058022 0x4260088372800f 0x48a085c0110651) (w 0x44115410d8022 0x45e0088942822b 0xd3a070c01101c1 0x4427e411d8022)) (q (w 0x4c6008817e8247 0x82a099c01102f9 0x440bb41358022 0x51600882de8287) (w 0xc220a3c01104b5 0x4415e414b8022 0x5460088346829b 0x18a0a9c0110a49)))) (q (q (q (w 0x4402440638022 0x49e00881268093 0x1fba008c0110099 0xfec00b87e303aa) (w 0x10ac402404d809e 0x5e00b87ee82b3 0x5c0ac861d0099 0xce01987e2802f)) (q (w 0x1f5a00bc7b3002e 0x3c3f4404d8106 0x145c3b440838fca 0x6a402783fb0fc6) (w 0x52c04d8807018a 0x1a7c5f3415b802e 0x163c530873101d6 0x2c40a582c90136))) (q (q (w 0x57600b8135029a 0x1fcc3c18a2b0de1 0x18540d480c5015e 0xf3405d85330c0a) (w 0x161c0ae88050856 0x52c09a81310136 0x1f8c027815b002e 0x2a05dc04f07f6)) (q (w 0x4d409880db028e 0x5c0938769002e 0x3ba06dc04f1232 0xbd414981a9015e) (w 0x3ac398869f063e 0x52c1648a610b1e 0x5c09a814d0162 0x3be05d804f01b6))))))) (q (q (q (q (q (q (w 0x52409580090d89 0x272c1f3813d08b6 0x1f1431f851503d2 0x1dfc0cf86330dde) (w 0x47404f8acb085e 0xb2400087ef100a 0x4d40a680b10296 0x2ec02780db0b4e)) (q (w 0x56400b812701de 0x402000c03301de 0x161c04d80c71412 0xfb43f74009802e) (w 0x1044097809f900a 0xcbc17040bb900a 0x39c2aa84b70a12 0x5043258b6114ae))) (q (q (w 0xc1c079836f0c12 0x2104331869f09d6 0x1cc431d8a370e4a 0x2dc0358a450b1e) (w 0x19402780010d7a 0x1c3ff842d0ed2 0x4b440280bb002e 0x26604c8065900a)) (q (w 0x904420831d01a1 0x256c4658631003a 0x22c4048121060a 0x1f1407d80b100d6) (w 0x1ffc40387ef0012 0x5c08b842f000e 0x404c804f00ca 0x1fbc44a87c4800f)))) (q (q (q (w 0x10bc0278001000e 0x194215809900ca 0xfec02640018066 0x254099802c800f) (w 0x2c04881008013 0x4d409380091412 0x40a00bc5870136 0xb24065401d8c96)) (q (w 0x206c304801c8067 0x1bbc06480b900aa 0xfbc57a837d12be 0x73a00ec32d08e6) (w 0xe4443d82c71402 0xc8c0fc84dd0d42 0x13e1808075063e 0x1a415f814303e5))) (q (q (w 0x54c005807701b2 0xc1c1b7814080ab 0x163c398863b0d3e 0x143a03bca5700cb) (w 0x182c0de86b306c2 0x1b443a184f113f2 0x1b145b085590666 0x19425f84b70e32)) (q (w 0x206c46589e30e0e 0x1c9442087010e4e 0x18ec51b872f1262 0x163c398869f060a) (w 0x1564bf805480cb 0x2c04a813300d1 0x1bfc4e5408b81fe 0x4cc48f409193de))))) (q (q (q (q (w 0x49c08e80b501d2 0xea04ac5790246 0xee06586330dde 0x41204cc0f913c1) (w 0x43fb40b5835a 0x12bc02787c4816f 0x1f5423889d31202 0x201c3b48301016e)) (q (w 0x1094219842f0f66 0x13e3f185cb012a 0x13c2128099100d 0x2582027c09f0fc6) (w 0x13c3f740338066 0x2664a7809e809f 0x2bf450f8963058d 0x1d447a803b065a))) (q (q (w 0x1f54196808513a6 0x1da42d383010f8a 0x26405b80a10866 0x48c02787e3085e) (w 0x172c04a87b3013e 0xc3ff809f0fc6 0x11cc247403b813e 0x152027c7d50efe)) (q (w 0x13a02ac011028a 0xee3f7803b0132 0x27a027c0870ed1 0x13c01d40758866) (w 0x1f8c3f7800100ea 0x201c34188048077 0x6b4062808a80eb 0x27a045c1350352)))) (q (q (q (w 0x22601d84110112 0xec04486db0ffd 0x552044c09f0006 0xe443218623006e) (w 0x2c6c1f582250dc2 0x1b741e784130802 0xbd407581df010a 0x1f144b982950532)) (q (w 0x26c2bd843b0116 0x12ac3ff88070f66 0x22459481230006 0xec04f84111232) (w 0xec20889190faa 0xc845bf8246806f 0x279c33b804b0e6e 0xbd42ab8b1b0722))) (q (q (w 0x77c04880a30802 0x1f143b488430e0a 0x26c2bd843b0a3a 0x10143fb87ff0f66) (w 0x48c001803b0956 0x40448037013e 0x201a01bc03b0c32 0x1f5a036c03b00da)) (q (w 0xec1fd806d07da 0xfd404081fa80db 0x217c0a787251082 0x163c39388310e5e) (w 0x1ea042c03b0956 0x63c52680050056 0x45408480c101ba 0x29c08387b50136)))))) (q (q (q (q (q (w 0x101401d80850ed6 0x1603680370002 0x180c02f8a2509e5 0x19a45be840302be) (w 0x16a431d881b00ae 0x1d2c3a282c9059e 0x10142e889011372 0xc1c26084ab106a)) (q (w 0x1bc23087b50136 0x12ac3fc8ae10f02 0x2f6a015c00106ee 0x23405440578986) (w 0x23c27082cf0096 0xac3e3806b0062 0x2143fc84c100ae 0x14000803b0956))) (q (q (w 0x1f5a002c06d006e 0x1b40028085021e 0x3040c74005806e 0xc61af80048057) (w 0xc421d807d0f89 0x186400280370076 0xaec3fd40058076 0x1fba018c0010ff2)) (q (w 0x1da42168005800a 0x29443d40378fc6 0x25c40e783cb096e 0x206c183872b14e6) (w 0x1a7c35087251082 0x1c9c4188b7f0e62 0x1201dc0b70b1a 0x1bec2d5404b82b2)))) (q (q (q (w 0x12e02587e280af 0x2222032c06500ed 0x44c53480e3035e 0x49c03180270016) (w 0x404d8587026a 0x1ae30e8036804f 0x1ac3d98ae7004d 0x1f52035c8070fc6)) (q (w 0x14035842100ca 0x1c9442080370fc6 0xde01d80b70b1a 0x12a014c0290015) (w 0x161c02a4037806e 0x17c521403b824e 0x2adc2018603012e 0x18ec5be86630cd2))) (q (q (w 0xb2025c58d0e62 0xda015c0010056 0x18640028437185a 0x2e640944005806e) (w 0x43fc80050002 0x1dba01bc0010f62 0x2de202ac7630042 0x4bc402405f800a)) (q (w 0x1dba032c075000a 0x1ae00287e9084e 0x1ac010843d0ec5 0x156002805480d7) (w 0x2f245f286970275 0x34a036c2ff0656 0x2f9431888170d82 0x3f4256806d1792))))) (q (q (q (q (w 0x11c451684fe80db 0x1c9c032806b009a 0xdc2c6872f10be 0x2c1c06f406b800a) (w 0x27c40dd861106de 0x1ac02e89ef05fe 0x206c398869f00ca 0x217c39287010e4e)) (q (w 0xdc023858d0e5e 0x10b40414037800a 0x15401b80610872 0x11c30e8805000a) (w 0x217c0204037800a 0x11c4343868d145a 0x150416d891a8083 0x4dc020829b01ae))) (q (q (w 0x10607a82ff105a 0x2012023c2cf117d 0x20143d98b99006e 0x30403f87e8806f) (w 0x26c00b80e10012 0x20a02ec005026a 0x15402e800f0076 0x175201dc005026a)) (q (w 0x2e082800b019e 0x38445585030201 0x4d404d80090ed2 0xdc01d8007000a) (w 0xc3c14a4007800a 0x1fa4031808b0b02 0x1409a809b00a2 0xa6405a81008077)))) (q (q (q (w 0x20342c081350136 0xe941b34051800a 0x28ec27888fd0d9a 0xb4022815f0592) (w 0x1440758a610162 0x1c044c5803b00b6 0x1c9c392869f1036 0x1c018858d0e62)) (q (w 0xdc04d8135002e 0x26c18880f6802f 0x2022018c581026a 0x1604005403b800a) (w 0x3ac57480c28017 0x2c0d68299052a 0xec2c0803101aa 0x13a400480170b4e))) (q (q (w 0xdc09a809b0a0e 0x266200bc001000e 0xb24062831f0352 0x161c09a809b004e) (w 0x4d45048028804f 0x1e2014c127023a 0x180c03486690592 0x101c014800d0266)) (q (w 0x4fc038811d13c6 0x1d0c4c58027101a 0x18ec40d8701024e 0x1c9c39287e90d3e) (w 0x1ff42c783fb0e62 0x1c00b804d001e 0x40028037026a 0x50c0f180aa800f))))))))) (q (q (q (q (q (q (w 0xa6414a803f061e 0x2406a800b035a 0xc42c081350136 0x1e00388048013) (w 0x2e4628005025d 0x2832006c2ff0329 0x1b45e48631005e 0x2c4024017895a)) (q (w 0x200c004800e8017 0x9e000800509d2 0xb40f1803f0209 0x3c18781430036) (w 0x6bc5c08ac10076 0x4d404d8007004e 0x1e40280050016 0x540cf400b8a3a))) (q (q (w 0x19c003400f8772 0x2e3b4800b07f6 0x10dc3df8017003d 0x1c21d800b0f52) (w 0x47c3748a74802b 0x100431886b50236 0x25cc07e878b04d6 0x10943f7877f0fc6)) (q (w 0x181421b85990216 0x1fdc3d987ff100e 0x5400085750006 0x48c01d800b0876) (w 0x21844a6401b800e 0x284466884d03de 0x6e00d87d4803f 0x10bc3e780170f99)))) (q (q (q (w 0x543d587bb0882 0x1b1200ac0070016 0x100413584590a6a 0x24421287e301fa) (w 0x1400187f70ffe 0x1c005801b0002 0x1c61087b3002a 0x15e400f40158faa)) (q (w 0x6e00080070bda 0x201c00d800d0efd 0x2c01d80151232 0x35c029400d8f66) (w 0x143402b837b0a82 0x1c7c2ad88e10a16 0x11c1638a031316 0x1a6431986ef0e06))) (q (q (w 0x1043ff401b821a 0x5400680030fee 0x1ecc000800b000e 0x1ffc272801a803f) (w 0x1423880b7065a 0xc006801f0f66 0x5400580070246 0x2e0038015036e)) (q (w 0x1c3ed843b0f95 0x243ea400d800a 0xc274800d0013 0x10c000800b000e) (w 0x3b4024400d800e 0x1c09180af015a 0xea00ac00b0062 0x1c00184e90012))))) (q (q (q (q (w 0x42004c0010016 0xb742bd87691546 0x3943f186990efe 0x1bbc38184dd09aa) (w 0x201c07c832d0066 0x2c07d8405002a 0xec05b80030ffe 0x3400480070246)) (q (w 0x3c1ea4011800a 0x742728011017e 0x1dfc19684dd05ba 0x3e400180b70ffe) (w 0x10140068015100e 0x2c01d80fb0012 0x3c4039400f800e 0x11f44d887e30da6))) (q (q (w 0x1dfc196842b0ed2 0x2dc3f787ff088a 0x201c00a827b0006 0x1c005803b01f6) (w 0x1e0068009001e 0x1f1a004c5891091 0x1f8a005c0210846 0x1f5400588051732)) (q (w 0x3602a876a8017 0x1d72005c00b0075 0x2e004800b10ce 0x45408081110fc5) (w 0x36006858101c2 0x10f43a881570125 0xe2007c0d50466 0x8ec122800f087a)))) (q (q (q (w 0x544164858f0d9a 0x38408a802b0046 0x201c00381090136 0x49400687ef00b6) (w 0x30418782950202 0xec2c087d501c2 0x201400581150136 0x1da422180090ed2)) (q (w 0x1c00080868013 0x2c00b87b28017 0x17a005c7ef0012 0x6fc009400d9316) (w 0x206c398869f001a 0x163c39287010e4e 0x2cc043400d800e 0x3e00080070012))) (q (q (w 0x19bc38b86ab0019 0x1cc434f898b0cca 0x362c687250e02 0x34025823d0d21) (w 0x1a7c0408b1f080e 0x242c687310c76 0x2f413d8139000e 0x3c030800b0fd6)) (q (w 0x1dea006c001000a 0x18ec5be800d0032 0x163439880810d3e 0x240078061017a) (w 0x201a006c007000a 0x402007c80501f6 0x26c037802b118e 0x1dfa008c0070b02)))))) (q (q (q (w 0x201408b8011019a 0x2408c80870822 0xec005800d001e 0x10d43f78001000e) (w 0x1f52004c7d50f8a 0x1f543b4803500b2 0x2c23580868017 0x400387ef0012)) (q (w 0x3604e80748017 0x210c3ff8003100a 0x45406084ad061e 0x26c3b4803d01c2) (w 0x1c40487b30b02 0x16240064003800a 0x1f540058003010e 0x400380090fde))) (q (q (w 0x3403e8804801b 0x1f540058003010e 0x400380090fde 0x18ec21c830a8007) (w 0x201409785910e62 0xc00487d5086e 0x1014001c005000e 0x10cc002c03b004a)) (w 0x1c208804e8013 0x10ac00487ef0002 0x18919000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h41 h44 h52 h56 h58 h59 h64 h79 h108 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2752136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1085 21),(R u57 (R u41 Z2076 41) 57),Z3319⟩,⟨(R Z270 u5 5),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2353,Z3569⟩,⟨(R u15 Z525 15),(R u32 Z1560 32),(R Z2589 u122 122),Z3784⟩,⟨Z925,(R (R Z1843 u44 44) u52 52),(R u121 Z3038 121),Z3958⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),(R u108 Z2250 108),Z3388⟩,⟨(R u1 Z408 1),Z1423,Z2382,Z3620⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2642,Z3830⟩,⟨Z956,(R u37 Z1908 37),(R u121 Z3144 121),Z4041⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1193 32),(R u108 Z2266 108),Z3465⟩,⟨Z473,(R u85 Z1488 85),Z2411,Z3661⟩,⟨Z700,Z1754,Z2771,Z3880⟩,⟨Z995,(R u37 Z1960 37),(R Z3205 u122 122),Z4106⟩⟩,⟨⟨Z156,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 Z2322 101),Z3514⟩,⟨Z501,Z1525,Z2476,Z3724⟩,⟨Z894,(R Z1787 u33 33),Z2851,Z3929⟩,⟨Z1039,(R u101 Z1999 101),Z3258,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4164 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),Z3325⟩,⟨(R Z298 u69 69),Z1372,Z2365,Z3575⟩,⟨Z532,Z1566,Z2613,Z3792⟩,⟨Z929,(R u108 Z1859 108),Z3052,Z4018⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),(R u108 Z2254 108),Z3415⟩,⟨(R u65 Z434 65),Z1430,Z2387,Z3639⟩,⟨Z612,Z1723,Z2646,Z3860⟩,⟨Z967,(R u37 Z1915 37),Z3178,Z4053⟩⟩,⟨⟨(R u65 Z128 65),Z1220,(R u108 Z2270 108),Z3491⟩,⟨Z477,Z1500,Z2420,Z3668⟩,⟨(R u15 Z737 15),Z1758,Z2797,Z3885⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1970 37),(R Z3210 u122 122),Z4112⟩⟩,⟨⟨Z160,Z1316,Z2332,Z3521⟩,⟨Z505,Z1543,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3747⟩,⟨Z898,Z1799,(R u121 Z2936 121),(R (R Z3936 u56 56) u120 120)⟩,⟨(R u21 Z1046 21),Z2020,Z3262,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1110 85),Z2170,Z3333⟩,⟨Z396,Z1384,Z2369,Z3598⟩,⟨Z548,Z1597,(R (R Z2619 u52 52) u59 59),Z3814⟩,⟨(R Z934 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4025⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),(R u108 Z2258 108),Z3432⟩,⟨Z459,(R Z1445 u96 96),(R u15 Z2391 15),Z3649⟩,⟨Z650,Z1728,Z2681,Z3864⟩,⟨Z972,(R u101 Z1936 101),(R (R Z3183 u58 58) u61 61),Z4057⟩⟩,⟨⟨Z141,(R u121 Z1268 121),(R u108 Z2275 108),Z3500⟩,⟨Z481,Z1507,Z2437,Z3691⟩,⟨(R (R u15 Z747 15) u16 16),Z1765,(R (R Z2803 u117 117) u120 120),Z3906⟩,⟨Z1019,(R u101 Z1985 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4116⟩⟩,⟨⟨Z177,(R Z1336 u122 122),Z2341,Z3545⟩,⟨Z516,(R Z1547 u96 96),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3760⟩,⟨(R Z904 u17 17),Z1811,(R u121 Z2943 121),Z3944⟩,⟨(R u85 Z1066 85),(R Z2034 u56 56),Z3296,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1129,(R u108 Z2204 108),Z3341⟩,⟨Z403,Z1391,Z2374,Z3615⟩,⟨Z565,(R (R Z1604 u79 79) u96 96),Z2633,Z3821⟩,⟨Z944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3132 121),Z4033⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R u108 Z2262 108),Z3437⟩,⟨Z466,(R u85 Z1475 85),Z2399,Z3654⟩,⟨Z671,(R Z1737 u33 33),(R Z2694 u120 120),Z3874⟩,⟨(R Z988 u81 81),(R u101 Z1941 101),Z3192,Z4064⟩⟩,⟨⟨Z150,(R u121 Z1280 121),(R u41 (R u37 Z2287 37) 41),Z3508⟩,⟨Z495,(R u32 Z1514 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3716⟩,⟨Z818,Z1774,(R (R Z2829 u53 53) u56 56),Z3918⟩,⟨Z1027,(R u101 Z1995 101),Z3246,Z4122⟩⟩,⟨⟨Z184,(R Z1340 u122 122),Z2345,Z3563⟩,⟨Z520,(R u32 (R u15 Z1556 15) 32),Z2580,Z3776⟩,⟨Z921,Z1819,(R u121 Z3028 121),Z3951⟩,⟨(R u21 Z1078 21),(R Z2058 u120 120),(R (R Z3315 u96 96) u120 120),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4153,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1086 21),(R u57 (R u41 Z2080 41) 57),Z3321⟩,⟨Z284,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2354,Z3570⟩,⟨(R u15 Z529 15),(R u32 (R u15 Z1561 15) 32),(R Z2591 u122 122),Z3786⟩,⟨Z926,(R (R Z1844 u44 44) u52 52),(R u121 Z3039 121),Z3959⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),(R u108 Z2251 108),Z3390⟩,⟨(R u1 Z411 1),Z1424,Z2383,Z3632⟩,⟨(R u108 Z598 108),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2643,Z3854⟩,⟨(R Z957 u17 17),(R u37 Z1910 37),(R u121 Z3150 121),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1196 32),(R u108 Z2267 108),Z3467⟩,⟨Z474,(R u85 Z1490 85),Z2413,Z3663⟩,⟨Z717,Z1755,Z2773,Z3881⟩,⟨Z1001,(R u37 Z1961 37),(R Z3206 u122 122),Z4107⟩⟩,⟨⟨Z157,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2325 u105 105),Z3515⟩,⟨Z502,Z1532,(R u108 Z2480 108),Z3742⟩,⟨Z895,(R Z1788 u33 33),(R (R Z2855 u117 117) u120 120),Z3930⟩,⟨Z1040,(R u101 Z2000 101),Z3259,(R (R Z4129 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4166,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1107 85),(R u108 Z2156 108),Z3327⟩,⟨(R Z323 u5 5),Z1373,Z2366,Z3577⟩,⟨Z541,(R u15 Z1572 15),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3810⟩,⟨(R Z930 u81 81),Z1867,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4022⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),(R u108 Z2255 108),Z3417⟩,⟨(R u65 Z437 65),Z1434,Z2388,Z3641⟩,⟨(R u15 Z619 15),Z1724,Z2675,Z3861⟩,⟨Z969,(R u101 Z1932 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1230 u96 96) u120 120),(R u108 Z2271 108),Z3495⟩,⟨Z478,(R u32 Z1501 32),Z2425,Z3670⟩,⟨(R u15 Z743 15),(R Z1760 u97 97),Z2798,Z3886⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1972 37),Z3211,Z4113⟩⟩,⟨⟨Z161,Z1325,Z2333,Z3522⟩,⟨Z512,Z1544,Z2541,Z3756⟩,⟨Z899,Z1801,(R u121 Z2938 121),Z3937⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2022,Z3263,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3335⟩,⟨Z400,Z1388,Z2371,Z3602⟩,⟨Z554,(R (R Z1600 u79 79) u96 96),Z2627,Z3816⟩,⟨Z936,(R u101 Z1889 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),(R u108 Z2259 108),Z3433⟩,⟨Z460,Z1447,(R u15 Z2392 15),Z3651⟩,⟨(R (R Z665 u69 69) u79 79),Z1729,Z2682,Z3866⟩,⟨Z980,(R u101 Z1937 101),(R (R Z3184 u58 58) u64 64),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨Z146,(R u121 Z1271 121),Z2276,Z3501⟩,⟨Z484,(R u32 Z1511 32),(R (R Z2456 u44 44) u64 64),Z3707⟩,⟨(R (R u15 Z748 15) u16 16),Z1770,Z2806,Z3910⟩,⟨Z1020,(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64),Z4117⟩⟩,⟨⟨Z178,(R Z1337 u122 122),Z2342,Z3546⟩,⟨(R u15 Z517 15),(R Z1550 u96 96),(R (R Z2566 u49 49) u58 58),Z3762⟩,⟨(R Z906 u17 17),(R Z1813 u97 97),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z3945⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2035 u56 56),Z3302,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1130 21),(R u108 Z2205 108),Z3351⟩,⟨Z404,Z1392,Z2375,Z3616⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1608 32),Z2636,Z3823⟩,⟨Z945,Z1905,(R u121 Z3137 121),Z4038⟩⟩,⟨⟨(R u1 Z103 1),Z1182,(R u108 Z2263 108),Z3439⟩,⟨Z470,(R u85 Z1482 85),(R u15 Z2400 15),Z3656⟩,⟨Z690,Z1749,(R Z2699 u120 120),Z3875⟩,⟨Z989,Z1957,Z3193,Z4103⟩⟩,⟨⟨Z151,(R Z1282 u81 81),(R u37 Z2291 37),Z3509⟩,⟨Z497,(R u32 Z1515 32),(R u108 Z2467 108),Z3719⟩,⟨(R (R Z826 u79 79) u96 96),Z1775,(R (R Z2830 u53 53) u56 56),Z3923⟩,⟨Z1036,(R u101 Z1996 101),Z3247,Z4123⟩⟩,⟨⟨Z186,Z1341,Z2346,Z3564⟩,⟨Z521,(R u32 Z1557 32),Z2583,Z3778⟩,⟨Z922,Z1825,(R u121 Z3029 121),Z3952⟩,⟨(R u21 Z1080 21),(R u57 (R u41 Z2067 41) 57),(R (R Z3316 u96 96) u120 120),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4162 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),Z2117,Z3322⟩,⟨Z287,(R (R Z1366 u28 28) u59 59),Z2358,Z3572⟩,⟨(R u15 Z530 15),(R u32 Z1562 32),(R Z2592 u122 122),Z3787⟩,⟨Z927,(R u108 Z1846 108),(R u121 Z3040 121),Z3960⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1142 21),(R u108 Z2252 108),Z3412⟩,⟨(R u41 (R u1 Z415 1) 41),Z1428,Z2385,Z3633⟩,⟨(R u108 Z600 108),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2644,Z3858⟩,⟨(R Z959 u17 17),(R u37 Z1911 37),(R Z3155 u117 117),Z4047⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1199 32),(R u108 Z2268 108),Z3488⟩,⟨Z475,(R u85 Z1493 85),Z2414,Z3665⟩,⟨Z718,Z1756,(R (R Z2777 u53 53) u56 56),Z3882⟩,⟨(R Z1010 u28 28),(R u37 Z1962 37),(R Z3207 u122 122),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z158,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2329,Z3517⟩,⟨Z503,Z1533,Z2485,Z3745⟩,⟨Z896,(R Z1791 u33 33),(R (R Z2856 u117 117) u120 120),Z3931⟩,⟨Z1041,Z2011,Z3260,Z4130⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,(R u85 Z1108 85),(R u108 Z2158 108),Z3328⟩,⟨(R (R Z352 u69 69) u79 79),Z1375,Z2367,Z3578⟩,⟨Z542,(R u15 Z1573 15),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3811⟩,⟨(R Z931 u81 81),(R u37 Z1873 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4023⟩⟩,⟨⟨Z87,(R u85 Z1158 85),(R u108 Z2256 108),Z3418⟩,⟨(R u65 Z443 65),Z1435,(R u15 Z2389 15),Z3644⟩,⟨(R u15 Z622 15),Z1726,Z2676,Z3862⟩,⟨Z970,(R u101 Z1933 101),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1232 u96 96) u120 120),(R u108 Z2273 108),Z3496⟩,⟨Z479,(R u32 Z1503 32),(R Z2430 u79 79),Z3680⟩,⟨(R (R u15 Z745 15) u16 16),(R Z1761 u97 97),Z2799,Z3895⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1974 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4114⟩⟩,⟨⟨Z164,Z1326,Z2335,Z3524⟩,⟨(R u15 Z513 15),Z1545,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3758⟩,⟨Z901,Z1808,(R u121 Z2939 121),Z3938⟩,⟨(R u85 Z1060 85),Z2026,Z3291,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1112 85),(R u108 Z2201 108),Z3337⟩,⟨Z401,Z1389,Z2372,Z3613⟩,⟨Z558,(R (R Z1602 u79 79) u96 96),Z2630,Z3817⟩,⟨Z941,(R u101 Z1891 101),(R u108 Z3097 108),Z4031⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),(R u108 Z2260 108),Z3434⟩,⟨Z462,(R u21 Z1449 21),Z2394,Z3652⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1734 u33 33),Z2683,Z3868⟩,⟨Z982,(R u101 Z1938 101),Z3186,Z4062⟩⟩,⟨⟨Z148,(R u121 Z1274 121),(R u37 Z2278 37),Z3505⟩,⟨Z488,(R u32 Z1512 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3708⟩,⟨(R (R u15 Z749 15) u16 16),Z1771,Z2823,(R (R Z3914 u56 56) u120 120)⟩,⟨Z1023,(R u101 Z1987 101),Z3241,(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z180,(R Z1338 u122 122),Z2343,Z3547⟩,⟨(R u15 Z518 15),Z1553,(R (R Z2567 u52 52) u58 58),Z3763⟩,⟨(R Z908 u17 17),(R Z1814 u97 97),(R u121 Z3026 121),Z3949⟩,⟨Z1076,Z2044,(R (R Z3312 u96 96) u120 120),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1131 21),Z2214,Z3352⟩,⟨Z405,Z1393,Z2377,Z3618⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2639,Z3824⟩,⟨Z946,(R u37 Z1906 37),(R u121 Z3138 121),Z4039⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1187 32),(R u108 Z2264 108),Z3449⟩,⟨Z471,(R u85 Z1484 85),(R u15 Z2401 15),Z3658⟩,⟨(R Z694 u16 16),Z1750,Z2753,Z3876⟩,⟨Z990,Z1958,Z3199,Z4104⟩⟩,⟨⟨Z152,Z1288,(R u101 Z2310 101),Z3510⟩,⟨Z498,(R u32 Z1516 32),(R u108 Z2472 108),Z3721⟩,⟨(R (R Z827 u79 79) u96 96),Z1782,Z2849,Z3924⟩,⟨Z1037,(R u101 Z1997 101),Z3251,Z4124⟩⟩,⟨⟨Z189,Z1358,Z2348,Z3566⟩,⟨Z522,(R u32 Z1558 32),Z2586,Z3780⟩,⟨Z923,(R (R Z1839 u44 44) u52 52),(R u121 Z3036 121),Z3953⟩,⟨(R u21 Z1081 21),(R u57 (R u41 Z2070 41) 57),Z3317,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4163 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),Z2135,Z3323⟩,⟨Z288,Z1369,Z2361,Z3574⟩,⟨(R u15 Z531 15),(R u32 (R u15 Z1563 15) 32),Z2594,Z3789⟩,⟨Z928,(R u108 Z1853 108),(R u121 Z3041 121),Z4017⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R u108 Z2253 108),Z3413⟩,⟨(R u1 Z417 1),Z1429,(R u15 Z2386 15),Z3635⟩,⟨(R u108 Z609 108),Z1712,Z2645,Z3859⟩,⟨(R Z962 u17 17),(R u37 Z1913 37),Z3158,Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R Z1205 u56 56),(R u108 Z2269 108),Z3489⟩,⟨Z476,Z1496,Z2416,Z3666⟩,⟨Z723,Z1757,Z2796,Z3883⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1969 37),(R Z3209 u122 122),Z4111⟩⟩,⟨⟨Z159,(R (R Z1314 u28 28) u58 58),Z2330,Z3519⟩,⟨Z504,Z1536,(R u121 Z2516 121),Z3746⟩,⟨Z897,Z1797,(R u121 Z2935 121),Z3932⟩,⟨(R u21 Z1044 21),Z2016,Z3261,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),(R (R Z2168 u105 105) u122 122),Z3331⟩,⟨Z391,Z1381,Z2368,Z3579⟩,⟨Z546,Z1592,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3813⟩,⟨(R Z932 u81 81),(R u37 Z1879 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4024⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1159 85),(R u108 Z2257 108),Z3420⟩,⟨(R Z455 u105 105),(R Z1441 u96 96),Z2390,Z3645⟩,⟨(R Z643 u5 5),Z1727,Z2677,Z3863⟩,⟨Z971,(R u101 Z1934 101),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4056⟩⟩,⟨⟨Z139,(R u121 Z1265 121),(R u108 Z2274 108),Z3498⟩,⟨Z480,(R u32 Z1504 32),Z2435,Z3690⟩,⟨(R (R u15 Z746 15) u16 16),(R Z1763 u97 97),(R (R Z2802 u117 117) u120 120),Z3900⟩,⟨Z1017,Z1983,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4115⟩⟩,⟨⟨Z175,Z1328,Z2340,Z3525⟩,⟨Z515,Z1546,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3759⟩,⟨Z903,Z1810,(R u121 Z2941 121),Z3939⟩,⟨(R u85 Z1062 85),Z2029,Z3293,(R (R Z4137 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1128,(R u108 Z2203 108),Z3339⟩,⟨Z402,Z1390,Z2373,Z3614⟩,⟨(R Z560 u79 79),(R (R Z1603 u79 79) u96 96),Z2632,Z3820⟩,⟨Z943,(R u101 Z1895 101),(R Z3100 u122 122),Z4032⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1170 85),(R u108 Z2261 108),Z3436⟩,⟨Z463,(R u21 Z1455 21),(R u15 Z2398 15),Z3653⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1735 u33 33),Z2688,Z3873⟩,⟨(R Z983 u81 81),(R u101 Z1939 101),Z3188,Z4063⟩⟩,⟨⟨Z149,(R u121 Z1277 121),(R u41 (R u37 Z2281 37) 41),Z3506⟩,⟨Z491,(R u32 Z1513 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3712⟩,⟨Z814,Z1773,Z2824,Z3916⟩,⟨Z1025,(R u101 Z1988 101),Z3245,Z4121⟩⟩,⟨⟨Z181,(R Z1339 u122 122),Z2344,Z3551⟩,⟨(R u15 Z519 15),(R u32 Z1554 32),Z2573,Z3764⟩,⟨Z920,Z1818,(R u121 Z3027 121),Z3950⟩,⟨(R u21 Z1077 21),Z2050,(R (R Z3314 u96 96) u120 120),(R (R Z4144 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1132 21),(R Z2222 u105 105),Z3372⟩,⟨Z406,Z1422,Z2379,Z3619⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2641,Z3825⟩,⟨Z954,(R u37 Z1907 37),(R u121 Z3143 121),Z4040⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1190 32),(R u108 Z2265 108),Z3458⟩,⟨Z472,(R u85 Z1487 85),(R u15 Z2402 15),Z3660⟩,⟨(R Z697 u16 16),Z1752,Z2770,Z3879⟩,⟨Z992,(R u37 Z1959 37),Z3200,Z4105⟩⟩,⟨⟨Z155,Z1305,(R u101 Z2316 101),Z3512⟩,⟨Z499,Z1518,(R u108 Z2474 108),Z3722⟩,⟨Z883,Z1785,Z2850,Z3928⟩,⟨Z1038,(R u101 Z1998 101),Z3252,Z4125⟩⟩,⟨⟨Z191,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2351,Z3568⟩,⟨(R u15 Z524 15),(R u32 (R u15 Z1559 15) 32),(R Z2588 u122 122),Z3782⟩,⟨Z924,(R (R Z1842 u44 44) u52 52),(R u121 Z3037 121),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u21 Z1083 21),(R u57 (R u41 Z2074 41) 57),Z3318,(R (R Z4150 u56 56) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
