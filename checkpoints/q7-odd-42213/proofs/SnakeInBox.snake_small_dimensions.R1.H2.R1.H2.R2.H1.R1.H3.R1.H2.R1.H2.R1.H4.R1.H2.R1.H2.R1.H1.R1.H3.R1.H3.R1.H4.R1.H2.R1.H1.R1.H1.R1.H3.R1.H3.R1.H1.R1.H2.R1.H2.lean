import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (lf 53328528793617) (lf 565315) (lf 13208337187768711561254)) (node (node (lf 110510650499205) (lf 92369177608216) (lf 110510650499205) (lf 110510650499205)) (lf 100617059360903) (lf 1044949476249747652) (lf 1648378493627121710)) (node (node (lf 29138736029701) (lf 11275165736) (lf 29138736029701) (lf 29138736029701)) (lf 7449485359) (lf 14027448465) (lf 8389615725)) (node (node (lf 10330573015638421438472) (lf 15772450916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 100617260679318) (lf 16980353243) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (lf 15100813465) (lf 15369576645) (lf 57731273269289)) (node (node (lf 112709673787525) (lf 92369446043676) (lf 112709673787525) (lf 112709673787525)) (lf 10920940892388331913224) (lf 1695939) (lf 15906513073)) (node (node (lf 10537312389) (lf 109963377180726) (lf 10537312389) (lf 10537312389)) (lf 11879702673) (lf 1761491) (lf 3162371)) (node (lf 50029859676187) (lf 12416524441) (lf 1843415) (lf 3211583))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (lf 88255274378863047984037892) (lf 56630687883271) (lf 15638241481)) (node (node (lf 96217938911367) (lf 100066161770526) (lf 96217938911367) (lf 96217938911367)) (lf 385059) (lf 14027432077) (lf 13651140117477859147826)) (node (node (lf 30238650327047) (lf 15302418532) (lf 30238650327047) (lf 30238650327047)) (lf 3959873587) (lf 1540279456911376406) (lf 3244301)) (node (lf 85837127663781805736280076) (lf 33538661785629) (lf 6510288977) (lf 3408201))) (node (node (node (lf 22541666164743) (lf 9663963152) (lf 22541666164743) (lf 22541666164743)) (lf 30239724216359) (lf 8486466157489704943750) (lf 2056427)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 7315234829) (lf 1695943) (lf 1693419988130267224)) (node (node (lf 118209782145171) (lf 138551887888456) (lf 118209782145171) (lf 118209782145171)) (lf 103915996995749) (lf 12765696388745191374874) (lf 3522847)) (node (lf 34636696870935) (lf 139100905971869) (lf 107598678076771388835266596) (lf 3473751)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528744465) (lf 1614019) (lf 131407143297191)) (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487942) (lf 1044949476249747592) (lf 1958095)) (node (node (lf 86321931657363) (lf 12080144436) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 15101206733) (lf 8389500989)) (node (node (lf 88520954912905) (lf 136354877866086) (lf 88520954912905) (lf 88520954912905)) (lf 136901614297269) (lf 15101304989) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 319523) (lf 13758931077) (lf 66527500509225)) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (lf 97318121808009) (lf 1053962173398220994) (lf 130857723101360)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 14698569875) (lf 3252619)) (node (lf 87421711769747) (lf 9150418326558640242840) (lf 1843359) (lf 3547567))) (node (node (node (lf 79187223900077411688054791) (lf 3391869) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 99517145063557) (lf 118211393167559) (lf 128108474212521)) (node (node (lf 927837191354310790) (lf 117658348077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 15906611405) (lf 1859795)) (node (node (lf 84023517546408279781031942) (lf 1925187) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550840499) (lf 118211594469526) (lf 3375385)) (node (lf 121506840682651) (lf 12685107381) (lf 15101304993) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 9664225296) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 40136939708425) (lf 13429720636300764741676)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 1712209) (lf 16712007864)) (node (node (lf 118209782145159) (lf 14362173526) (lf 118209782145159) (lf 118209782145159)) (lf 846776247694688404) (lf 14832853147) (lf 3211559)) (node (lf 10551816850933027094542) (lf 34638307647519) (lf 128108474179749) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 7379382255801213173892) (lf 125354526933016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663461) (lf 745549) (lf 16040911023)) (node (node (lf 10537312403) (lf 123157382692916) (lf 10537312403) (lf 10537312403)) (lf 16040452239) (lf 123709085524113) (lf 139105000063196)) (node (node (lf 720660063086346376) (lf 16912449643) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107875993) (lf 14832738461) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3506547) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 47834058006599) (lf 128108608659625)) (node (node (lf 918828892453732493) (lf 125354795368476) (lf 918828892453732493) (lf 918828892453732493)) (lf 6789194545579406164104) (lf 5436448781) (lf 958547)) (node (node (lf 17044108140551) (lf 138550679928886) (lf 17044108140551) (lf 17044108140551)) (lf 11879653521) (lf 120960373522580) (lf 3350935)) (node (lf 837756402579759250) (lf 12685107379) (lf 1761487) (lf 3260741))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 118210990497927) (lf 136904835670185)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 128655344124076) (lf 1695823) (lf 8389599349)) (node (node (lf 87421443301511) (lf 16912449603) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 66526426882121) (lf 3490073)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 1859683) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 123154966773776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811084653856798556166) (lf 99135754527523827993837576) (lf 15906676909)) (node (node (lf 14161240211) (lf 100066832859176) (lf 14161240211) (lf 14161240211)) (lf 12684992653) (lf 53331750395921) (lf 8255135803)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 1396149973036711974) (lf 14698569883) (lf 3457321)) (node (lf 10671546511) (lf 12685025441) (lf 1062975421309026468) (lf 3375457)))) (node (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (lf 10805813393) (lf 11953940561512599404548) (lf 57731273498697)) (node (node (lf 15944059559941) (lf 136349643374616) (lf 15944059559941) (lf 15944059559941)) (lf 26940786647049) (lf 12175328519692063703106) (lf 16040960209)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 1728595) (lf 2056431)) (node (lf 828750302635262088) (lf 16711622837) (lf 15101288663) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 47833655336967) (lf 136904835915977)) (node (node (lf 96216999387271) (lf 138548935098396) (lf 96216999387271) (lf 96216999387271)) (lf 8560118009301034123400) (lf 7315496973) (lf 1007667)) (node (node (lf 47830433718279) (lf 14362894422) (lf 47830433718279) (lf 47830433718279)) (lf 1466419) (lf 47834326425623) (lf 3383707)) (node (lf 981886983952621714) (lf 1126003273486450842) (lf 1008926177661403294) (lf 3211591))) (node (node (node (lf 13355901063) (lf 3342721) (lf 13355901063) (lf 13355901063)) (lf 1026915284316102788) (lf 127007486173319) (lf 876643)) (node (node (lf 1543675923) (lf 12214255651) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 7449731143) (lf 8389566517)) (node (node (lf 118207768879239) (lf 125357748158536) (lf 118207768879239) (lf 118207768879239)) (lf 11363716799950764785684) (lf 53332287234073) (lf 3440925)) (node (lf 8117414155484147122316) (lf 12684992669) (lf 1876069) (lf 3244369))) (node (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 127005338443943) (lf 114912455614601) (lf 139104127590605)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 123709085573321) (lf 2056411)) (node (node (lf 84628054144109948558278664) (lf 136354475212896) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101167352135846) (lf 68725718605853) (lf 3195179)) (node (lf 18144022470673) (lf 12617908384) (lf 56631493189671) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (lf 18143888220177) (lf 581699) (lf 13208364209916567142438)) (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 936859236700815496) (lf 1958119)) (node (node (lf 29139004465157) (lf 136350717116456) (lf 29139004465157) (lf 29139004465157)) (lf 4228243495) (lf 123709085556937) (lf 8389615677)) (node (node (lf 88520954929301) (lf 136354743648356) (lf 88520954929301) (lf 88520954929301)) (lf 12416639157) (lf 14832853149) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3260783) (lf 2483200005) (lf 2483200005)) (lf 15100813457) (lf 13490495621) (lf 66527500738633)) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824421) (lf 1794255) (lf 130857723298000)) (node (node (lf 12147990677) (lf 117659958689846) (lf 12147990677) (lf 12147990677)) (lf 1450159) (lf 1794259) (lf 3187075)) (node (lf 50029859659795) (lf 16711622825) (lf 15101255839) (lf 3277119))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 99517413531813) (lf 98530627489893313900199942) (lf 15638241449)) (node (node (lf 113811198828687) (lf 10603749406) (lf 113811198828687) (lf 113811198828687)) (lf 876591) (lf 14832738501) (lf 2056419)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 1540278906820018198) (lf 3457297)) (node (lf 85837127663781805736230924) (lf 68723570810925) (lf 6510223393) (lf 3424585))) (node (node (node (lf 40133852209159) (lf 92368640737296) (lf 40133852209159) (lf 40133852209159)) (lf 56628003282983) (lf 1646665) (lf 1941613)) (node (node (lf 10403094675) (lf 15033172003) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307602444) (lf 16040714439) (lf 2040040)) (node (node (lf 100615985488007) (lf 123159664394326) (lf 100615985488007) (lf 100615985488007)) (lf 846777897163571364) (lf 1810651) (lf 3178789)) (node (lf 10551681742394114621454) (lf 139100905906333) (lf 107598678076773038304034852) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 88521357631633) (lf 1630403) (lf 1071984270166999238)) (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981128999046) (lf 1044949476249731208) (lf 1958063)) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 123709085556881) (lf 8389369917)) (node (node (lf 101715631349909) (lf 138553901154406) (lf 101715631349909) (lf 101715631349909)) (lf 12416639145) (lf 123709890863261) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 417827) (lf 15369543813) (lf 15638257893)) (node (node (lf 112711552835717) (lf 109961632350236) (lf 112711552835717) (lf 112711552835717)) (lf 101716168319113) (lf 1679437) (lf 130857454665904)) (node (node (lf 17044108140563) (lf 12214689846) (lf 17044108140563) (lf 17044108140563)) (lf 11879686313) (lf 14765670596) (lf 3260675)) (node (lf 102815008792731) (lf 1531963) (lf 1794263) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (lf 125906229469349) (lf 127007486189767) (lf 16712016073)) (node (node (lf 82209907429036952849072136) (lf 123155906297886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1532077) (lf 14832738445) (lf 1859763)) (node (node (lf 87421443301523) (lf 1597547) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 53332287348809) (lf 3408153)) (node (lf 121508719730843) (lf 12685107357) (lf 15101206689) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 13087408144) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 44535120437257) (lf 13429788191944845393964)) (node (node (lf 12013723795) (lf 16643981347) (lf 12013723795) (lf 12013723795)) (lf 12684992677) (lf 53331750412361) (lf 16712007864)) (node (node (lf 6715326495144419672198) (lf 15772336214) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 1794259) (lf 3309863)) (node (lf 10805829783) (lf 1432179320012783646) (lf 1062977070778040516) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (lf 10805829777) (lf 55530505183301) (lf 1071983720075411622)) (node (node (lf 7379454313395251101828) (lf 126454038577176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 647235) (lf 131407143362735)) (node (node (lf 12147925139) (lf 125356405981236) (lf 12147925139) (lf 12147925139)) (lf 1071953480082833550) (lf 14027399313) (lf 139105000063164)) (node (node (lf 828750302635278484) (lf 16913358972) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614297241) (lf 16980353181) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 56630151028807) (lf 16712016103)) (node (node (lf 918828892453707908) (lf 126454307012636) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118009301034123428) (lf 6241755205) (lf 958515)) (node (node (lf 30238650343447) (lf 13422362691) (lf 30238650343447) (lf 30238650343447)) (lf 1450153) (lf 14765555860) (lf 3482023)) (node (lf 981871590655615122) (lf 12685107355) (lf 14430101663) (lf 3293509))) (node (node (node (lf 10134610055) (lf 3178881) (lf 10134610055) (lf 10134610055)) (lf 125905692565637) (lf 127007083520135) (lf 9150634525732254580904)) (node (node (lf 7674638256168252850316) (lf 138549069316126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1417261) (lf 5436465223) (lf 8121131109)) (node (node (lf 100615985504407) (lf 16913031292) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 48934106505241) (lf 3522841)) (node (lf 8117288054694580748428) (lf 12685058221) (lf 6913040483) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 88859811120685952352403462) (lf 99135754527527676485877768) (lf 16980484301)) (node (node (lf 7748434236364146507923) (lf 11274838056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 53331750363153) (lf 2072827)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036711958) (lf 16846119067) (lf 3506473)) (node (lf 720663361889681550) (lf 103366442483872) (lf 1062977070777794724) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 15100813469) (lf 13758963909) (lf 57731273498665)) (node (node (lf 24740957921293) (lf 138548666662936) (lf 24740957921293) (lf 24740957921293)) (lf 10920940892388331929636) (lf 1695949) (lf 16040960177)) (node (node (lf 10268876933) (lf 138550545711156) (lf 10268876933) (lf 10268876933)) (lf 1369121227842879504) (lf 6107619411) (lf 2048238)) (node (lf 1269787) (lf 101716973658265) (lf 1843419) (lf 3473719))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 55528894341157) (lf 56629748359175) (lf 136904835915945)) (node (node (lf 113809185431687) (lf 10603487262) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034107016) (lf 14027432133) (lf 811091)) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 1540279456911474758) (lf 3490055)) (node (lf 1286173) (lf 1548349) (lf 1843297) (lf 3260743))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (lf 1026919682362613892) (lf 127008023044231) (lf 1941739)) (node (node (lf 1812111379) (lf 548899) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 14027448519) (lf 7852564533)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 11363716796102272647188) (lf 66526963769369) (lf 3490077)) (node (lf 8117414157133615890572) (lf 16980091053) (lf 107598678076773038304280644) (lf 3293521))) (node (node (node (lf 110511187370119) (lf 85772107743256) (lf 110511187370119) (lf 110511187370119)) (lf 100616656707719) (lf 128106595147913) (lf 139104127590573)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 14027448521) (lf 2056379)) (node (node (lf 10330573015638421454868) (lf 138553498501216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 101167352135830) (lf 68725987057741) (lf 3244331)) (node (lf 53328528793629) (lf 12349472928) (lf 13208364209916567371846) (lf 3539297))))) (node (node (node (node (node (lf 286727) (lf 3506533) (lf 286727) (lf 286727)) (lf 53328528777241) (lf 680003) (lf 13208364209366475784230)) (node (node (lf 110511187370117) (lf 100065759117336) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298439) (lf 8560226109437932765320) (lf 16040911055)) (node (node (lf 10182728842672787832836) (lf 138549740404776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468967) (lf 14027432137) (lf 68727732019261)) (node (node (lf 88520954929289) (lf 138553766936676) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974313) (lf 15101305037) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 8264866511433774596240) (lf 125907571875973) (lf 66527500738601)) (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 92919941079177) (lf 1794243) (lf 130857723297968)) (node (node (lf 12147925125) (lf 123157516910646) (lf 12147925125) (lf 12147925125)) (lf 11879702673) (lf 1728659) (lf 3195139)) (node (lf 50031738740763) (lf 16711622809) (lf 1843407) (lf 3326271))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 95119098552453) (lf 98531217785703672605851654) (lf 136904835899593)) (node (node (lf 927828394321764486) (lf 13087522846) (lf 927828394321764486) (lf 927828394321764486)) (lf 483363) (lf 15906480325) (lf 2056403)) (node (node (lf 47832446984199) (lf 15436636262) (lf 47832446984199) (lf 47832446984199)) (lf 3959840787) (lf 14430134423) (lf 3277077)) (node (lf 88521223397525) (lf 68723570810909) (lf 12986944727638820388896) (lf 3457353))) (node (node (node (lf 22541666164741) (lf 98965710602256) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546759) (lf 44535120453701) (lf 68726792429645)) (node (node (lf 12013707411) (lf 15301640227) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 1958095) (lf 16712007864)) (node (node (lf 118208171532423) (lf 125358687682646) (lf 118208171532423) (lf 118208171532423)) (lf 846777897163571348) (lf 14832853203) (lf 3227941)) (node (lf 10551816850933027127318) (lf 9298010295745849426076) (lf 130307497681093) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 10805829789) (lf 1728707) (lf 1071984270166999206)) (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 1035927981531652230) (lf 647245) (lf 16040714415)) (node (node (lf 10268876947) (lf 109963242962996) (lf 10268876947) (lf 10268876947)) (lf 11745419407) (lf 14027432081) (lf 114852565098911132447113276)) (node (node (lf 101715094446217) (lf 16643981419) (lf 101715094446217) (lf 101715094446217)) (lf 12416639129) (lf 139103322218653) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (lf 811043) (lf 8412634141899923931268) (lf 136904835916005)) (node (node (lf 774704907479523460) (lf 117658213859356) (lf 774704907479523460) (lf 774704907479523460)) (lf 128104447385737) (lf 5436448837) (lf 129757943038128)) (node (node (lf 30238247673875) (lf 15772074038) (lf 30238247673875) (lf 30238247673875)) (lf 11879686289) (lf 14765670548) (lf 3293443)) (node (lf 102814874558611) (lf 4228358203) (lf 14698602655) (lf 3195205))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (lf 125905424130181) (lf 113812943986823) (lf 16712016041)) (node (node (lf 97317584773257) (lf 125354929586206) (lf 97317584773257) (lf 97317584773257)) (lf 1925293) (lf 15906480269) (lf 1728691)) (node (node (lf 100615582834835) (lf 16643981379) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 66526963769431) (lf 3424537)) (node (lf 121506840682645) (lf 16980091067) (lf 123709890896033) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 109960827043856) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137479) (lf 99135754527527676485877828) (lf 16980484325)) (node (node (lf 14161207443) (lf 16912449571) (lf 14161207443) (lf 14161207443)) (lf 11611185293) (lf 53331750412305) (lf 2056315)) (node (node (lf 7895918115861830975622) (lf 136353804124246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 2056411) (lf 3375401)) (node (lf 10805829775) (lf 12685090993) (lf 1062977070778040484) (lf 3490139)))) (node (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (lf 15100813471) (lf 55530236715013) (lf 1908841)) (node (node (lf 7379454317793297612932) (lf 10201423896) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786663433) (lf 745551) (lf 16040714415)) (node (node (lf 99516339658901) (lf 126455917625396) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 15101206673) (lf 139104999932092)) (node (node (lf 828746454143238280) (lf 138555109113976) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416622761) (lf 139103053652125) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 43435608825863) (lf 15638257865)) (node (node (lf 43432789794823) (lf 10469859356) (lf 43432789794823) (lf 43432789794823)) (lf 8560081976655523119240) (lf 7315497029) (lf 1007715)) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 1761367) (lf 3514795)) (node (lf 981886983952629915) (lf 12550824091) (lf 1761439) (lf 3342661))) (node (node (node (lf 11208351879) (lf 3211649) (lf 11208351879) (lf 11208351879)) (lf 125906229436549) (lf 127008023109831) (lf 893035)) (node (node (lf 7674638256168252850312) (lf 11274616867) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288703013) (lf 7449747535) (lf 8121131061)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 11363464594523139899412) (lf 66526426882073) (lf 3244315)) (node (lf 8117414157133615939732) (lf 12685058205) (lf 15504023779) (lf 3178833))) (node (node (node (lf 92918464454791) (lf 15771762704) (lf 92918464454791) (lf 92918464454791)) (lf 100617059377319) (lf 99135754527527676485861384) (lf 16980484269)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 15906218125) (lf 12396576851988690042896) (lf 16980599003)) (node (node (lf 13745439023113) (lf 15033262176) (lf 13745439023113) (lf 13745439023113)) (lf 1396146124410372118) (lf 1810525) (lf 3522857)) (node (lf 1318945) (lf 12617973936) (lf 1892455) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (lf 10805780625) (lf 125907840344261) (lf 66527500755017)) (node (node (lf 9887797121270329483268) (lf 86871887822876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940888539839889416) (lf 1679555) (lf 16040927409)) (node (node (lf 12147957909) (lf 12214362166) (lf 12147957909) (lf 12147957909)) (lf 11879702697) (lf 5839151123) (lf 8389599329)) (node (lf 17044376608787) (lf 136901614280873) (lf 15101288607) (lf 3506487))) (node (node (node (lf 1543577607) (lf 3473785) (lf 1543577607) (lf 1543577607)) (lf 55528894275589) (lf 56630687948871) (lf 128108608430249)) (node (node (lf 96217938927759) (lf 92369580261406) (lf 96217938927759) (lf 96217938927759)) (lf 368675) (lf 14832771277) (lf 811059)) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (lf 3959857203) (lf 1540279456911474710) (lf 3178761)) (node (lf 85837127537679366701088780) (lf 33539064504349) (lf 6510321745) (lf 3342663))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (lf 1026919682631049348) (lf 7896134315035445444742) (lf 1958123)) (node (node (lf 5570207763) (lf 1597475) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 1712335) (lf 2039929)) (node (node (lf 100615985488019) (lf 13422649416) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025196665124454420) (lf 66526426767385) (lf 3522845)) (node (lf 1302559) (lf 16980091037) (lf 107598678076773038304280612) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 86871619387416) (lf 110512261111943) (lf 110512261111943)) (lf 127005875314855) (lf 114912455598217) (lf 9298226494919463764140)) (node (node (lf 15944596496389) (lf 125355600674856) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 15101206735) (lf 16846119099)) (node (node (lf 10330573011789929414664) (lf 126459138850916) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 828762948696850582) (lf 68725987057693) (lf 3260715)) (node (lf 18144022437905) (lf 103366442483872) (lf 13208364209916567371814) (lf 3375461))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (lf 53328528777233) (lf 811075) (lf 131407277777063)) (node (node (lf 110512261111941) (lf 10201096216) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704134) (lf 1044945627757707400) (lf 16040911023)) (node (node (lf 10182836931262867980292) (lf 100067638165556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7449600047) (lf 114912724066449) (lf 8389501021)) (node (node (lf 101715631349911) (lf 15435915366) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 16980386013) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 303139) (lf 15369609413) (lf 57731139051561)) (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402149) (lf 1925339) (lf 1071986469257216176)) (node (node (lf 6641530511650192507012) (lf 125356540198966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686313) (lf 14430134419) (lf 3227907)) (node (lf 10404369013426501148690) (lf 136901614182553) (lf 15101190303) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (lf 125905692598437) (lf 98531217821735768159698950) (lf 136904835899561)) (node (node (lf 927837190414786694) (lf 109961766567966) (lf 927837190414786694) (lf 927837190414786694)) (lf 10994736881380318609442) (lf 13758931085) (lf 2056371)) (node (node (lf 84023517438318590189256710) (lf 876611) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282405043) (lf 14430036119) (lf 3277079)) (node (lf 103914654638235) (lf 68723570745373) (lf 15101305041) (lf 3490121))) (node (node (node (lf 40133852209157) (lf 100065222246416) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 48933166964805) (lf 68726792429613)) (node (node (lf 14161191059) (lf 15435874339) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 1695887) (lf 2039992)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 828761849185206420) (lf 16846135515) (lf 3309861)) (node (lf 10551816850933027127310) (lf 34638576148511) (lf 130307766132901) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 10805829785) (lf 1859779) (lf 1044962122311188646)) (node (node (lf 6198790635083801870468) (lf 123155503644696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 630851) (lf 16040911055)) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 15101206729) (lf 139104127525053)) (node (node (lf 6789122479188201341064) (lf 16644923512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622839) (lf 16980353229) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 1630279) (lf 128108608659657)) (node (node (lf 918828891648401540) (lf 123155772080156) (lf 918828891648401540) (lf 918828891648401540)) (lf 128105521160329) (lf 7315529805) (lf 958563)) (node (node (lf 47830433718291) (lf 136351656640566) (lf 47830433718291) (lf 47830433718291)) (lf 1450157) (lf 14094467220) (lf 3326211)) (node (lf 102815008776339) (lf 4228341787) (lf 1794207) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 127008023060679) (lf 15638012073)) (node (node (lf 6493974569610265067656) (lf 126454441230366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532079) (lf 8707854109071898083468) (lf 137454121795762)) (node (node (lf 118207768879251) (lf 16644595832) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 53332287348761) (lf 3473689)) (node (lf 121508719730837) (lf 139100906021045) (lf 123709823778976) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 117657408552976) (lf 40134926082057) (lf 40134926082057)) (lf 88858040197222780681601030) (lf 99135164195684672269221896) (lf 15906676941)) (node (node (lf 12013756563) (lf 98967321215016) (lf 12013756563) (lf 12013756563)) (lf 15906218149) (lf 53331750395977) (lf 8389615707)) (node (node (lf 7896026205551422750854) (lf 138552827412566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 1794203) (lf 3408169)) (node (lf 10671579287) (lf 12685090977) (lf 1044961022799544484) (lf 3318163)))) (node (node (node (node (lf 106662426886276) (lf 3244397) (lf 106662426886276) (lf 106662426886276)) (lf 10805813401) (lf 11953832472922519257092) (lf 66527500755045)) (node (node (lf 1155085) (lf 15771828248) (lf 1155085) (lf 1155085)) (lf 57727112241161) (lf 745539) (lf 16040960233)) (node (node (lf 10537345173) (lf 12080472116) (lf 10537345173) (lf 10537345173)) (lf 26941189333009) (lf 8265082710607389065360) (lf 139104060407996)) (node (lf 828750302635278472) (lf 12416622745) (lf 9298167940976811278492) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 56630687899719) (lf 15638257833)) (node (node (lf 87420906365063) (lf 136349911810076) (lf 87420906365063) (lf 87420906365063)) (lf 8560118005452542083208) (lf 7315628109) (lf 1007699)) (node (node (lf 30238247673863) (lf 14362001475) (lf 30238247673863) (lf 30238247673863)) (lf 1450129) (lf 48934106488855) (lf 3547567)) (node (lf 981886983818403986) (lf 16845856923) (lf 1695903) (lf 3162439))) (node (node (node (lf 11208417415) (lf 3309953) (lf 11208417415) (lf 11208417415)) (lf 810742502202318980) (lf 118211393151111) (lf 909419)) (node (node (lf 7674638256168252833928) (lf 12080021539) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094042157) (lf 5436465167) (lf 8389566565)) (node (node (lf 100615582834823) (lf 123158724870216) (lf 100615582834823) (lf 100615582834823)) (lf 11363716799950764785700) (lf 66526963769417) (lf 3391773)) (node (lf 8117414157133615939724) (lf 16980091061) (lf 1053968771944571074) (lf 3211601))) (node (node (node (lf 110510650499207) (lf 136349106503696) (lf 110510650499207) (lf 110510650499207)) (lf 96218610196615) (lf 110514274869385) (lf 15906480301)) (node (node (lf 15944596496403) (lf 109962437656616) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 16980598971)) (node (node (lf 10330320810210796666888) (lf 15772418144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036613654) (lf 68725987057755) (lf 3162411)) (node (lf 18144022470681) (lf 12617973920) (lf 57731273252903) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 112713432342661) (lf 66527500754985)) (node (node (lf 86321394720901) (lf 10469269532) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331929608) (lf 1794253) (lf 15906709681)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 11879702697) (lf 6107586579) (lf 25770819704)) (node (lf 32437673631771) (lf 136901614280857) (lf 15101255887) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (lf 88253503491431971867082756) (lf 56630151012359) (lf 16712016101)) (node (node (lf 113810124972175) (lf 98966650126366) (lf 113810124972175) (lf 113810124972175)) (lf 483373) (lf 15906513101) (lf 679987)) (node (node (lf 47832446984211) (lf 15301640259) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 12617969311018801217558) (lf 3178765)) (node (lf 85837127663781805736280084) (lf 68723570860085) (lf 6510321697) (lf 3375433))) (node (node (node (lf 22541129293831) (lf 86871082516496) (lf 22541129293831) (lf 22541129293831)) (lf 1368103) (lf 8486430125394151096454) (lf 1925347)) (node (node (lf 1812127763) (lf 13422362659) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 16040730831) (lf 8121032793)) (node (node (lf 118208171532435) (lf 136352864600136) (lf 118208171532435) (lf 118208171532435)) (lf 11363716799950764670996) (lf 12691792317210438467608) (lf 3359007)) (node (lf 17044242358287) (lf 139100905971885) (lf 107598678058756990325784612) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774343) (lf 128106595131529) (lf 1957999)) (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (lf 3288719375) (lf 123709085573265) (lf 2072701)) (node (node (lf 10330573015638421454856) (lf 15301697636) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 101167352037526) (lf 15101305051) (lf 3309867)) (node (lf 53328528793625) (lf 1597507) (lf 108202919607636519910162470) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265e21b854b0a75 0xdaa4ccc34706f5 0x1ffa08fc11f0492 0x1f742a047ff9096) (w 0x26763a4899b8e72 0x26862a7899f82fe 0xd924d1c54f0a81 0x269e1ea89a5872e)) (q (w 0xdd23eec8510fb9 0x1e744d4c6010d7a 0x1f8c3998735101a 0x188413385410fc2) (w 0x21443cb4733886e 0xdcc4d6c7491357 0x21224d7c33b02f6 0x130c0ec48499096))) (q (q (w 0x1b2c30649b1898e 0x2cc05d80d09367 0xd421640bb8952 0x1c44295852d0cda) (w 0x6e24dac5230dea 0x26de0e981db0766 0x14f44dcc7dd0e91 0x26f635f853c9377)) (q (w 0x1c444dfc6c50a59 0x270e19d83729383 0x1bcc38849c58286 0x27260a1853e938f) (w 0x272e09284230a5d 0x3fc1ac49cd8d8a 0x268e09a89a2939f 0x274648d866d1225)))) (q (q (q (w 0x274e4bd821511a5 0x17ea4eac20f032d 0x212c3ab49d78ba6 0x276637987148eaf) (w 0x23424edc11d0a59 0x1d624eec979042a 0xc4a3acc78f1076 0xe94375478f8d16)) (q (w 0x27861d186ea93bf 0x240a4f1c66d138d 0x232a4f2c3a50742 0x27624f3c221041e) (w 0x20b436049e987ae 0x18e4371482d8e72 0x243c2da88be93d7 0x203441587e093db))) (q (q (w 0x27c64d5878a93df 0x1a0c38d49f386e2 0x234c4fbc6f313eb 0x194437549f9919e) (w 0x27f633685ea93f7 0x1fda4ffc6490bd5 0x113c2a447f78ff2 0x22041d188989403)) (q (w 0x83c0f94a0393ca 0x281e20d852a940b 0x25c2504c6f30e25 0xc9c1684a0b8c2e) (w 0x283e20d8532941b 0xdc2508c33307f9 0x143c2e74a138f2e 0x285e19d835a942b))))) (q (q (q (q (w 0xd561af86b306a9 0x6521afc66d0e2d 0x1cd43ad4a19823a 0x1dfc3f787d08e6b) (w 0xd923adc2c70932 0x5a50dc1130696 0xccc1fa4a1d8226 0x28862288016943f)) (q (w 0x1a92511c24306d5 0x83c1fd4a258d16 0xb1c3988780944f 0x27ce4f98a168f03) (w 0x20e2514c4510a91 0x14b2515c78d1096 0xcec4f94a2d8a42 0x28be35e85de93e7))) (q (q (w 0x14b21f0c3e10e29 0x12ec2444a318b26 0x212c3c64a33890e 0x253e4a78016946b) (w 0x28de2ca86730e2d 0xdfa51cc7f90f25 0x8844884a3b84ea 0x28862058a20947b)) (q (w 0x1c5a51fc22112c5 0x21444044a418cc6 0xdf2522c7fd1487 0x29143004a478d9a) (w 0x1dfe3bf82c69493 0x292e31e827f0571 0x1a8a1f0c58d07c1 0x130c2544a4d898a)))) (q (q (q (w 0x293e2e784e10ac6 0x294610b81150331 0x70a462c8c5002d 0xbbc3524a538afa) (w 0x295e2a6854094ab 0x296632783330571 0x2872426c83b1099 0x159c3674a1d824a)) (q (w 0x29762c88a0e94b7 0x17ba52fc42b0a5d 0x20ec3e14a618842 0x1b442d47c38fea) (w 0x1dec41a872694c7 0xf7c1684a658012 0x93c1b34a67879e 0x29a619d8356849f))) (q (q (w 0xdc2535c34706cd 0xf8c1684a6d8676 0x8dc2ef43d187a2 0x1cbe398872e87c7) (w 0x1f8a398c34d0d9d 0x29be3ce87e38ff2 0x177a538c2370535 0xfe2539c2370c4e)) (q (w 0x19dc2544a758776 0x102c35586a509b6 0x1aac17486a294ef 0xb4253cc6a30cfa) (w 0x29bc1ba4a7b8df6 0x4ec19d854114df 0x268609a89a094fb 0x1d4a3e3c7f90f8d)))))) (q (q (q (q (q (w 0x198c35247538e6e 0x2a0610683fa94ff 0x1c9e39487270011 0x602394c7391425) (w 0xc241fa4a138e96 0x2a1618483f89507 0x1a9435584bf0cf9 0x2a263138470950f)) (q (w 0x2a22545c06902fd 0x1e044144a8980de 0x2a3e1a38362951b 0x1e7a3bac7370ee9) (w 0x9e4168479f8e6e 0x75e0d581d69523 0xb1a39bc7370f29 0x1dec163479594ca))) (q (q (w 0x299603784708ef7 0xb423e7c7cf0931 0x212c3a54a938792 0x2a560c0878d8f1a) (w 0x1dba54bc7ff0f81 0xbac1b24a998ffe 0x1f1641587c49537 0xce41b44a9d8e9e)) (q (w 0x2a8633d85ec953f 0x1c8639187210011 0x1d3c391c82b0ee1 0x2a8e537853e8ee3) (w 0x1502552c13b0676 0x198453d4aa78252 0x2aa609b817e94f7 0x2682555c21307e5)))) (q (q (q (w 0x20ec3a649a183fe 0x20ee379871a8e9b 0x2302556c38f1245 0x1e341ad4aaf826a) (w 0x2ace19d83749563 0x2ad629f86bf06e9 0x1b9255bc42b0bdd 0x4040c04ab98712)) (q (w 0x8dc313829c9577 0x1ce43cb8374957b 0x1d4451c83588e73 0x28e654e817e8f2f) (w 0x14ca54ec33906f5 0x3d42984abf8856 0x2b0e0378abc9583 0x2b1608881a901e5))) (q (q (w 0x1b3a563c8510ed9 0x31a1dac3b7076a 0x2340cc4ac9861a 0x2b363df846c9597) (w 0xd94567c3d31525 0x14ca569c28315a3 0x1dd414d4ad58822 0x2b66290852e95af)) (q (w 0xd6c56dc6bd0bb9 0x1aac25f86a495bb 0x2b8618680c895bf 0x93e1b2824f1525) (w 0xa7a549c7710301 0xc845674ae380de 0x1baa572c3fb07ee 0x3d40bc4ae78c7e))))) (q (q (q (q (w 0xd9c01b852e95d3 0x2bb605e80d495d7 0x2bbe0cf81a10eb5 0x5b2578c34706f1) (w 0xb42579c00d0016 0x21344004af58d22 0x6e41ec81d89003 0x1522055c2cb0156)) (q (w 0x2bde0b0884d8a4e 0x253a57cc5210a91 0x2bf602b8afb82c2 0x21b6037806910d9) (w 0x2bfe1eb8993159d 0x2c061e583d905a1 0xd8a3d6c8450f59 0x2c0e165834904b2))) (q (q (w 0x2a3c0708033129d 0x1802582c34706ca 0x102c50e4b078d76 0x2c262ea860c943b) (w 0x4640cc802b06cd 0x2c3608e81929617 0xfec1918b0107ed 0x2c4608e8366961f)) (q (w 0x1772589c5030b9d 0x199c119870d1002 0x1fe440248018dae 0x2036415880c900b) (w 0x173a1e3c3c71001 0x2b1c404458b8b16 0xc240ab82889003 0x184a404c37906f6)))) (q (q (q (w 0x181c1bc4ac7885e 0x20ac40146078e36 0x65c01481929007 0x2c5e016852e962b) (w 0x15d42994b198332 0x2c7608e83649637 0xdea58fc30907f5 0x88c5724b218252)) (q (w 0x2c9614183789647 0x20da593cb070a7d 0xee2594c5410fba 0x161c38b4b2b8356) (w 0x2cbe0d581d4965b 0x2cc6314861f12b5 0x1c4a599c2210325 0x4742974b358cda))) (q (q (w 0x2ce601685ee966f 0x184c59dc6c30e35 0x2cfe3658366967b 0x1c6a5a0c521166d) (w 0xd2c1b34b438616 0x190428786aa968b 0x1cbe3978008968f 0x2d262ea862b0c1d)) (q (w 0x2b3a5a5c06d08e9 0x2c7c1bc4b4d8646 0x2d4621b8602969f 0xa225a9c0b701a9) (w 0x1c6c1bc868b0d06 0x2d5e12a836696ab 0xde25acc67f0e35 0x2d7638d8b5b861e))))))) (q (q (q (q (q (q (w 0xf3c1688b5f8de6 0x174c2fe43cf87be 0x2a6e54d836696c3 0x18025b1c30906fd) (w 0x2d9e21b8b658ba6 0x1c6a1e7c347079d 0x108412c4b6994f6 0x2db61b3852f16d7)) (q (w 0x2baa5b7ca450bbd 0x18d42444aeb8a42 0x20143a84b718a1e 0x2dce2a9895e900b) (w 0x14b25bac21507f5 0xf341684b778b0e 0xb3c1f24b7987b6 0xc2c41d4b7b8592))) (q (q (w 0x1b1c38d430b96f2 0x2dfe2ea860a96fb 0x14ea5b1cb6307f5 0x1ea43b04b81886e) (w 0x2dc62298b708ec3 0x2e0e46981431261 0x2d361fd8b4d07ed 0x1c445c2c6c30be1)) (q (w 0x233c0a18928970f 0xd1c1a5816e9713 0xbc17682589717 0x2b8602a8ae0971b) (w 0x1182564c0551591 0x102c22f44618816 0x175e20785d688bf 0x10b222ec40b08b9)))) (q (q (q (w 0x196c33e442d8812 0x2e3e1c189988cfb 0x19aa08ac115134d 0x1954334466b8caa) (w 0x9be114826e8cd3 0x9c2139c22904e5 0x100420c42718452 0x110e20184428833)) (q (w 0x1112223c403088d 0x89c11f44458806 0x1a0632b8680847f 0x90220bc401082d) (w 0x1b5450b4241844e 0x285e1cb8a50934f 0x2d9a525c07d1495 0x1b544f94a518c32))) (q (q (w 0x29ce36d8a7293e7 0x29da527c409149d 0x12944da42cd859a 0x2ae24f80aa936b) (w 0x2205dc0130175 0x1c94004472d8e5a 0x2639580088e4b 0xb1a024c73b0091)) (q (w 0x1de4163472b8eee 0xb1e3be82c68e77 0x1262171c78305c5 0x1f3424c47778f96) (w 0x1df63e884988ef3 0x158224cc7d30931 0x1fac2b047838fd2 0x15863f685608f97))))) (q (q (q (q (w 0x1b023e6c82f0d81 0x20c436047d19066 0x1d7e428875e8d83 0xb8a3c1c8510f05) (w 0x212c3e542e39096 0x1f3642587cc8f97 0x1d423a1c82b0e85 0x1fe402447518ff2)) (q (w 0x15863fc85608093 0x1eda3aec7a90eb9 0x210c40e47a99086 0x1cae421872a8f6f) (w 0x20523bbc8430eed 0x211439247d3908a 0x1cee422873a8e4b 0x1d923bcc8450ef1))) (q (q (w 0x20d43d74765906a 0x1fa641288228f5f 0x1eea3d8c8250f61 0x209400447bb904a) (w 0xb1e41282c68013 0x1f6a3d9c7ef0f65 0x1fbc39647db8fde 0x1df63f7877c8e5b)) (q (w 0x5a3d2c7a70f49 0x103400b44a18942 0x10262048016881b 0x5a3d3c8dd002d) (w 0xffc00b47eb9296 0x102e205801687ff 0x5a207c40f002d 0x129400b449d893a)))) (q (q (q (w 0x1fb647a8016894b 0x5a3f7c941002d 0x254c00b47f9926a 0x207649c8016902b) (w 0x5a411c91f002d 0x222400b4825928a 0x20be49e80169057 0x5a418c90b002d)) (q (w 0x22a400b483390d6 0x5600a84a8802f 0x12a2007c00f0951 0x127c4da40138026) (w 0x2ae00680aa8953 0x2b7205dc00b0175 0x28bc1ab4835846e 0x1ec5b84843846e))) (q (q (w 0x1494211840c908b 0x212e2c3852d0a66 0x2146314862512b1 0x8d419f833d0f29) (w 0x122a435c35506b2 0x143c444c6410842 0x2a6c01582589153 0x1ffc42148dd86ce)) (q (w 0x253a421c6db146a 0x263c0078013002a 0x55c0a6840891eb 0x55c0a6894e9217) (w 0x24d613e860e923f 0x24e633785090d45 0x24f62cd85a50025 0x9724a0c2f30e29)))))) (q (q (q (q (q (w 0x18f452582b705ca 0x28ac1ac494584fe 0x254e1258b449297 0x12224dac4110a5d) (w 0x2452517c50f0c9e 0x1a9253bc90d086e 0x1c9a56ec6370d06 0x14f42a0851d0872)) (q (w 0x242c2058486968b 0xd9a5b3c14d02ae 0x1b4c4c24b918492 0x14942044b938da2) (w 0x244a5cac53313b6 0x25825cbc90d0c46 0x29ea5ccc9850c46 0x1c6c306867104f2))) (q (q (w 0x190c2ea868315ba 0x2e7618583fa9737 0xfdc5bc832107f5 0x2e765ce83f6973f) (w 0xd245d0c03306c5 0x2e340ed4b039606 0x9a43ca4ba386d6 0xbbc12c426384c6)) (q (w 0x1b1c1b183650066 0xa6a5d2c7170e2a 0x2a3c1bc822f04be 0x2c0c1b24ba7868e) (w 0xc841684b038692 0x17406b432d865a 0xa3c1178b8d0542 0x2ea60968726971b)))) (q (q (q (w 0x2d825d5c0fd0301 0xdbc14f4bad84ce 0x89c14d436f82fe 0x57c0794baf8452) (w 0x43c0d4834b0a4e 0x1dd43a9836e82bf 0x524004874686df 0x2ece1c18ba69763)) (q (w 0x2ed6096834306e5 0xd1c1c1816706f5 0x2ee6391883c976f 0x176c5ddc6631411) (w 0x2ef62008407127e 0x23d25dfc383151d 0x20ec2728bc18b56 0x2f1605b84089787))) (q (q (w 0x2ca5e3c0090e89 0x4cc0bf40b3898e 0x177411c84169793 0x14b25e5c6d30bb6) (w 0x3dc0bd4bcd8246 0x99c3004bcf825a 0x44c09283fe97a3 0x2f56264871497a7)) (q (w 0x2f5e3798a091786 0x1cb25ecc58f140d 0x9941ba4bdb81ee 0x27c04080d697bb) (w 0x2f8603b8b5297bf 0x2f8e1028bb71149 0x2f96030813102fd 0x89c11685dd11c9))))) (q (q (q (q (w 0x2ea609b8ba897cf 0x2f5a5f4c06f02fd 0x2f8c44e4bd787ae 0x1e8a5f1c20503fe) (w 0xb1e1d683eb058e 0x14c426380310859 0x28a2263c12303b6 0x2f844a7416582ca)) (q (w 0x160c47a47a397be 0x2fae07a852e97c3 0x2bea5f6c5630b2d 0x19d45044afb82d2) (w 0x2fc633f86a897df 0x1840bf80430539 0xfe25f9c7750ea6 0x1f4c3c34bf5841a))) (q (q (w 0xb64257831b0cd6 0x2fe6032829c97ef 0x1e1618d872b0f09 0x1f525fdc0250bc5) (w 0x101c5e54bfd8eee 0x13d43eb87ad0ef2 0x1af4148837097ff 0x21043cf85db0bc6)) (q (w 0x19aa600c8390ffe 0x1cbc3da4c0385b2 0x10040128c05882e 0xd1c1c18364980f) (w 0x302e1eb8bba9813 0x300c5ff86591795 0x13d43eb87ad0fa6 0x5fc14a8374981b)))) (q (q (q (w 0x602607c7530f3e 0x1942f18c11804a 0x4b409b87250472 0x2f9c5e586bd181e) (w 0x125c3d687d31806 0x1b4c27a8c0d0fae 0x20e43ff88410ea6 0x100c2008a88981b)) (q (w 0x30561178a9e9827 0x180260bc6590bb9 0x58440a4c198d7a 0x30764e58c1b82d2) (w 0xdda60fc3d507f1 0xdc2610c2fd05f6 0x89c14e4c2385fa 0x84c1fc4c258452))) (q (q (w 0x4c411c8726984f 0x1bc0bf829d0256 0x1ddc3e787d509ea 0x198c34186a88eef) (w 0x101c2ff85db1286 0x20e43ff84030802 0x41a2ffc8371486 0x2edc4fc4107978e)) (q (w 0x2f1e02286008fab 0x30a618082fb16c1 0x1b842ee88031079 0xdaa615c6d30ba6) (w 0x3042616c38315fe 0x3643974c1180ca 0xa6411c818102fe 0xf5c1ea88b8985f)))))))) (q (q (q (q (q (q (q (w 0x30ce1eb8c089863 0x176a021c043178d 0x100420389511816 0x5fc3a98840978f) (w 0x30de0998c358dc2 0x2f8e0fa8c1f17c5 0x2ec24fcc5b513f1 0x5fc0c0804301b2)) (q (w 0x17742008c110532 0x17145fb8be70bb6 0x1ffc52187f71852 0x20e441b883f0ea6) (w 0x27e42e986e11082 0xc545f186d30ab6 0x1a0422185fa9763 0x5243a387e90f76))) (q (q (w 0x10c06c84f309da 0x1fdc0bf81810b8a 0x20dc41f87531486 0x27e42e986e11082) (w 0x2f8c5d88069062e 0x52636983150ab6 0x8140fa8c3107f1 0x2fdc2ee47bb862a)) (q (w 0x303c61082990d7a 0x1fa63a9879f02fe 0x234a4fcc9f7119d 0x12b420b4bb18b6a) (w 0x30462578c0297c7 0x205c3da8be30bc6 0x303240bc7270e5e 0xa6440b8493091e)))) (q (q (q (w 0x20e43ff806f00ca 0xdc260fc6d30dc2 0x1e2418d82fd153e 0xb5414882390e4e) (w 0x16d44fc4291845e 0xf5c148829d04ce 0x4dc3ba879f1762 0x20e43ff87e9025a)) (q (w 0x1d4c0c080f50e3a 0x1b4c2ad86e11082 0x123c6098c0c8523 0x1f1c60f82910926) (w 0x1fa40968137107e 0x210441c87ff0f76 0x156c369871d0dc2 0xb045fb8be68523))) (q (q (w 0x1ffc38e829113f3 0x1b4c2ad86e11072 0x2a7e34186aa8523 0xebc3e54be78c6a) (w 0x196439384990ef6 0x8e461786b50d76 0x302c2f18c010bb6 0x4b46038bb1178e)) (q (w 0x5fc0c08c25026e 0xc5c27984ed09e2 0x171414880690632 0x1dd43ff87f70f76) (w 0x210441c883f0ea6 0x1b4c2ad81490dc2 0x101c2ee412d8e3a 0x1bc0328299102e))))) (q (q (q (q (w 0x2f940bd81810256 0xa46037829c8293 0xb54615881704e6 0x1c943c487690636) (w 0x13b65fb86d30e4e 0x1dda3c4c23917f5 0x1ad432c84ad0f06 0xa5426b85dd0bc6)) (q (w 0x4ac0bf81e30532 0x2f9427680dd01b6 0x1b4c5fb81490f12 0x125c6098bfe81b7) (w 0x36c2498947091e 0x30bc5fc40db97ee 0x78e409881b0e42 0xa564948be71241))) (q (q (w 0xa5427784eb0f9d 0xa740d0822f185a 0x1e240ba81070e4e 0x78c608814901ea) (w 0x17fc0f481e70256 0xc0417d82ff1852 0x36c17c82c305fa 0x2f942e284e913f2)) (q (w 0x1ffc52187c70fee 0x20fc3a987750ec2 0x1b844208839106e 0x1b4c18a855b06a2) (w 0xf5c5de40db83fe 0x27dc494414992a2 0x4a45c741e39262 0xa563c3831a83cf)))) (q (q (q (w 0xb0e24a849109e9 0x239a248c9f71285 0x2e3c0f1449793ee 0x4c00a882283c7) (w 0x158c26485b1001e 0x24b41eb89d91412 0x79c0bf44d79262 0x20fc37044ed89ae)) (q (w 0x156c27685ff8ea2 0x1a40ff84ed8da6 0x1a43f440db81b6 0x1ffc3fb817f0b8a) (w 0x210441c883f0ea6 0x7fc06d81330dc2 0x1b4c2ad871d025a 0x12cc25b85e281b7))) (q (q (w 0x12ce1c18378825b 0x1b1c38a44b7868e 0x1d861eb865986d2 0x195460187811035) (w 0x1e0e3ea84d68eef 0x7a23c4cb8f09ad 0x2ec20f4c2fd05fe 0x60409980f50ec2)) (q (w 0x1b84420875302fe 0x156c117829909da 0x17fa14cc5750da6 0x3d451642ff8da6) (w 0x156c17f817b09db 0x4a43c442ff8aea 0x301c2ef42ff85fe 0x5ec35e834300de)))))) (q (q (q (q (q (w 0x2fcc3a98c0f02fe 0x27a45d84761825a 0x1ffc3b081330aea 0x156c37088411072) (w 0x1eec14c82ff0da6 0x27a4476429981b6 0x36c2ba829905ff 0xa66290853081b7)) (q (w 0x11ca3b0c5130909 0x195460b47bb80de 0x1fa62908bcc8fab 0x102240bc4eb08e5) (w 0x1fa444e49f9806e 0x2f362798474978f 0x2aa206dc71d01b5 0x8c14e4aa980c2))) (q (q (w 0x5400987ee8047 0x20ec2728be5801e 0x28244ec86730b02 0x260438e898507ae) (w 0xa8206dc0db17cf 0x22925f9c23900ca 0x1d440bd4bf78fd2 0x2e3c3b980f50252)) (q (w 0x30c41c18ba71812 0x1bd405d4ba797ee 0x1c5c38a88230cea 0xf5c092811317b2) (w 0x28b419b85130a42 0x24b443389311242 0x49440a40bb971e 0x1c8c1eb8bb2925b)))) (q (q (q (w 0x1d3c26b8169125a 0x28b407a80e102f6 0x1bc03480bb0252 0xa7a05dc55b00ba) (w 0x5fc12f874f0e46 0xe0c0948bb386f2 0x2fde2ad8347171e 0xa825d3c55b174d)) (q (w 0x20fa5fcc1810ee2 0x2ec5fb4bfb8f8e 0x6ec26b871d0aea 0x15d406d871d174e) (w 0x2fde3418610974f 0x2d4a5ffc9d912c1 0x234c28983370426 0x27645a9c879125a))) (q (q (w 0x3006516811317fe 0x2d4e1eb8b5312c1 0x44c0bd81331802 0x21043a98a2d01ea) (w 0x1a4369855b0dc2 0x602600c05d00de 0x1d4c38e8c0109da 0x156c5d386e11082)) (q (w 0x1b82276c5750da6 0xa845d3c723107a 0xb4405c88149803 0x2e64c983490696) (w 0x205409980b711a5 0xda407a810f02f6 0x35406b80a30172 0x144c19b8bdf171a))))) (q (q (q (q (w 0x30c445c88790432 0x6e205cc06900ba 0x44c5e2410f841a 0x272c296852b01aa) (w 0x217428983370a42 0x5a5c6c7e91156 0x1dc290852d0226 0x1fa4455885d0102)) (q (w 0x14c25c6cbc7171a 0x13b25e2c5210246 0x1b4c60044ed8b7e 0x27643f488b88b7f) (w 0x20525e3c71d1862 0x2ea514c9d91452 0x28a45ff40bb8e3a 0x4a40998b530a42))) (q (q (w 0x1b84420875302f6 0x156c02e80690176 0x28b4089812501ea 0x17fc0c040bb8e3a) (w 0x28b407a80bb1453 0x2ee0dd86d30ab6 0x4cc11786591761 0x3d460484d70b7e)) (q (w 0x1b4c2ff818102fe 0x4a409981e28b7f 0x2ec432985f5186a 0x264c191868b150e) (w 0x16fc1eb83d315fe 0x1b4c2ad828f0e3a 0x2f1c05d806f08c6 0x4cc3c440bb81b6)))) (q (q (q (w 0x148426341e38252 0x1c7461889d91172 0x8140fa8b8d08c6 0x2ee05d820903fe) (w 0x25822dfc13306e9 0xcdc1fa46598172 0x2edc5d8885f07ae 0x22723c4c4d70706)) (q (w 0x1e2432c85b50b26 0xebc0d3465980d2 0xdd41b88175037a 0x19ac5e581758d7a) (w 0x19414d8233013a 0x69e24a848d00d2 0x69c1498bbb0bc5 0x1d743cf8bb107ae))) (q (q (w 0x204c39f88390ffe 0x1eac5f187270eaa 0x1843a98bcf0e42 0x1b844208775175e) (w 0x5d20d3c0650da6 0x12c42f185db0526 0x69c27a82c3095e 0x1f5c3d5875517c6)) (q (w 0x2f3c39287210e4e 0x2ebc0a485c50cb2 0x1dd43ae87ff0fee 0x20e441f879f0ea6) (w 0x1a43c486e11082 0x1b4c2ad806500c2 0x3c00988c482eb 0x196c26485b50b62))))))) (q (q (q (q (q (q (w 0xda4363834b0e26 0x8bc2b18bb107ae 0x1dd40c082a101ea 0x5d437088410ea6) (w 0x5d638e86d30ab6 0x25844cc85211839 0xfd20d3c38307ae 0x3024019825905ca)) (q (w 0x135c1c181a7177e 0xa6c60a85be834f 0x14bc2618596837b 0x2e429081bb0587) (w 0x18d45fb40b992c2 0x1fe4412840b075f 0x13240078013002a 0x158c50485b10cb6))) (q (q (w 0xf5c0de825f04ce 0x5ec07a85630172 0x1e7c3a9877502fe 0x69c09986e11082) (w 0x156c14785bb02ea 0xa2205cc71d0da6 0x12dc469816916be 0xd1c1c18bb7171e)) (q (w 0x5d63c184d70bea 0x13ac22389b51511 0xf5c1b486cd0b8a 0x99c39287b91762) (w 0x2ed40a480f5045e 0x2ebc5f982a1053e 0x1f1c3fb8aa90302 0x1d4c3ba836f0ffe)))) (q (q (q (w 0x210441c883f0f3e 0x156c14781750dc2 0x2eca0a4c06f0da6 0x5d61c1834703c6) (w 0x5240ba8c3709ad 0x156c38e80b900de 0x2ec27686d301b6 0x36e406883c8173)) (q (w 0xf7c5f741498dc2 0x4c00a88c482eb 0x16d432d84c9001e 0xf5c50485630b62) (w 0x6f658182d0834f 0x2ec20f1c4090a5d 0x7fc05d871d034e 0x16cc00940b98172))) (q (q (w 0x69e00a840a8177 0xdbe3be88190cd1 0x2f9a05cc0b917cd 0x183205cc0b90c4a) (w 0x20721efc6870506 0x25ac00a800f0026 0x1236344871a888f 0x28242648563088e)) (q (w 0x25bc1eb89e90de6 0x1e8a05cc0b90e3a 0x2a6c5b6420b8416 0x12564e5834b0226) (w 0x12be22881690a91 0x135e282841b0905 0x15242d5804d11ea 0x13b622885210b62))))) (q (q (q (q (w 0x2b7a0deca670379 0x2b3c1f882830ca6 0x2d5447a8719160a 0xde40b485ab0b62) (w 0xd1c1c18b8f169a 0x4cc51c45e3931e 0x200414f465988ea 0x26241338bad0cb7)) (q (w 0x11d23aac67f0d06 0x5fc279874f0f8a 0x234410c813310ee 0x2f145fa84c70822) (w 0x15f445b852107aa 0x11d64af85590aea 0xf5410c8591098d 0x177435a870c8efb))) (q (q (w 0x1b5c16c82d505ae 0x1de235ac8490ffe 0xf9c3c381e5034a 0x13bc35a87850636) (w 0x7a42e284f309d6 0x1d243a6875f0fea 0x1564099817f0e96 0x7962da88d0834b)) (q (w 0x23ac18a8475034a 0x260c313894d131a 0x178c497895f00de 0xc8c5b441a5851e) (w 0x1b1429541e9865e 0x23d426284c90e36 0x13a435485ab0b62 0x7a43a687f50b8a)))) (q (q (q (w 0x79218dc6270eaa 0xc6c0bf81e58266 0x6943aa81e908ea 0x1bc4c186270ab2) (w 0xa3c2f1892f12be 0x6945eb8994834b 0x11c20d2c0b912da 0x2a6414e431b882a)) (q (w 0x11d62e982670bbe 0x178e1ea81231811 0xa723a6c58f11e9 0x198c5f8475584ce) (w 0x1e0e19b8c268ebf 0x1414241802911b9 0x151c57e88f5083e 0x2e3c1bc85ab0b62))) (q (q (w 0x180220fc3470706 0x174c30d8bad09b2 0xfa43ca478784ce 0x16fc1bb83410686) (w 0x1a0c56f47898266 0xb642ee47d78c6a 0x1e2435982330536 0x1e7c3ba87ff0b7e)) (q (w 0x1b023c4c8111016 0x15dc0d186d70ac2 0x26541a1851f0dde 0x1ee433987250ef2) (w 0x1e1c33f84430d52 0x23ac3c48bad0c02 0x174c255894d131a 0x26240d1c61b04ce)))))) (q (q (q (q (q (w 0x1a443b83370fae 0x1414231806500c2 0x1a0c0f487d68ac3 0x2d421f80488d83) (w 0xa7418a82390346 0x20444078775053e 0x12613381330f0e 0xfa434082331519)) (q (w 0xddc5d6829d0682 0x26ac52187230b7e 0x99c09987490e9e 0x148420d852e816b) (w 0x2d20d1c17701ea 0x26240d1861b0092 0x4cc28285610d82 0x16d42d888d111ea))) (q (q (w 0xa3c20f892f0b56 0x25b44c1898d11d6 0x1260d284630172 0x2d631a844f0911) (w 0x68e27d850511e9 0x1484263877d17c1 0x27c06941a587aa 0x2ec05f85010942)) (q (w 0x131c0d2877d0b06 0x57c1ea898f0a42 0x144c3d140bb866e 0x21dc0af83370176) (w 0x7fc10488b711a2 0x25b402481f5040a 0xe2437340498172 0x14bc261842c8173)))) (q (q (q (w 0x3408980bb8a5a 0x57e37b8712817f 0x27e20d2c8050301 0x3c216441f8026) (w 0x14b429784c3087f 0x1586361860c898f 0xdda3bec79f1021 0x1db23c4c17f135a)) (q (w 0x2a642ef47298e52 0x1e8e113822d184a 0x1b8a3dcc5b5118d 0x16d446147f58c66) (w 0x99c32d8600900b 0x5da32dc61b0ba6 0x1dc40bf496b8ea2 0xb424dac29f0ee3))) (q (q (w 0xd9a546c32f0646 0x2a341fa4a998d8e 0x2c161cc86e695fb 0x69a5a9c7f30b89) (w 0x176a0d3c44908a2 0x14844e54b69895a 0x182c187828696db 0xc5432d42878c1e)) (q (w 0x197e32f85d68cb7 0x2e36244802d0901 0xd925d9c1130a5d 0x2f545044ba19742) (w 0x1265828048976b 0x271a5dbc68b0e35 0x34a5e2c6730b1e 0x1c6a5e3c325017a))))) (q (q (q (q (w 0xe643724bcb8d2e 0x2f3e09988c88dcb 0x2f3257ecb0315f9 0x19942ed4bcd80d6) (w 0x2f5e36b841317ab 0x2f7e2ad855912bd 0xad25f0c4c50859 0x9b41ba4be7845e)) (q (w 0x1dfc3bd872d1752 0x135426985fa97df 0x2fc640f868089ab 0x24ca5ffc27506f1) (w 0x3006201840108da 0x1172605c2dd047d 0x303602c84e10a8e 0xdfa607c7f7107d))) (q (q (w 0x64a608c25f0252 0x14c0644c15821a 0x13842304c1789ce 0x307e2278af6983b) (w 0x308604281190331 0x1c42613c5870a65 0x1b3459b4c2d8cda 0x2c2e585802d185f)) (q (w 0x7a261bc15b0325 0x14422f4c398d06 0x30f633786ac9877 0x65261fc73706b9) (w 0x2822620c37d009e 0x1a2c5bc83f50d36 0x291c2a4469b9076 0x1ec2064a4782b6)))) (q (q (q (w 0x1524270845e9887 0x311e0a88196988b 0x312647b861d11fd 0x312e01b85e904b1) (w 0x31360c9804d0331 0x17ba5b5c42316d5 0x2a6c12c4c4f967e 0x148c2984c5186ce)) (q (w 0x2c1e583899698a7 0x14ca62ac7dd0a79 0x3441124c5796d6 0x198c27486a898b3) (w 0x211c3f8870d0b8a 0x317621b854098b7 0x1a445becb7d06f1 0x15c1444c5f8506))) (q (q (w 0xf742c989d898c3 0x4bc09c872e98c7 0x31963e78499168a 0x319e2a089ef0bf5) (w 0x14aa634c9ef0c01 0xbc0674c6b8a42 0x31be210852a98db 0xa2262bcc5706cd)) (q (w 0x1efc2394c718612 0x31d628786ac98e7 0x4a5cfc223173d 0x31de2bf85850b3e) (w 0xdc6114822b06e1 0x21a263cc13b0a7d 0x13a428a846f00d6 0x2f2263dc4010806))))))))) (q (q (q (q (q (q (q (q (w 0x21a4461806903fa 0x252454683370356 0x31f64d588369793 0x14b263fc5d50d9d) (w 0x21a201ac52b006a 0x17403582b90662 0x320e3a9817a9903 0xdac1b2834b13f1)) (q (w 0x321e07f817a990b 0xe740bf806f11e5 0x322607183fe873b 0x15a42b880350a5a) (w 0x250c5e888f28ae3 0x100c30a86330c9a 0x3222645c80d080e 0x20dc3704c898236))) (q (q (w 0x31e449b4c8d8fba 0x4842118532991f 0xd6407f88a69923 0x254438a83bb07ba) (w 0x325621089329927 0x24fc36986230bb5 0x101c20086630cda 0x32662878932992f)) (q (w 0x272620284031391 0x326e347844b0c15 0x6da64ec6250bbd 0x26da64fc3490696) (w 0xffc0d9800f0152 0xffa054c0151292 0x18a447949b7802a 0x100c02e808308e2)))) (q (q (q (w 0x14240544ca18802 0x25242e785a50b52 0x6cc2d280148153 0x32962c389509947) (w 0x329e00a800f07fd 0x16246514ca989fa 0x328e4a485a90b0a 0x6da652c6d11949)) (q (w 0x30ba655c3b307aa 0x32246558365190a 0x1c7449d4c2f872e 0x32be1078192995b) (w 0x4541d98cb1836a 0x30bc07480ef06ca 0x2542617cc89072e 0x32ce4a4871d0d36))) (q (q (w 0x32d60c982211276 0x187c49f823708e9 0x11ec26489430be6 0x152400a844f08ee) (w 0x1b5420089490b62 0x3a465a4cb780ba 0x24ec38e8950996b 0x32ee3368a089973)) (q (w 0x1f140428ca11265 0x14fc10787e10332 0x1014201812902de 0x6ca65ec53507fe) (w 0x24ca65fc217041e 0x32f40cc8551010a 0x32d465f83ff0326 0x2c6265ec5711912))))) (q (q (q (q (w 0x32fc65e89370a42 0x15c46448cb507fe 0x32845fd86e09633 0x64404289330c52) (w 0x11c2650c3ff197e 0x32d620084030c52 0x25242c885b10029 0xb2c12b8cb6997b)) (q (w 0x3429088f3036a 0x24cc2da8909197a 0x1f1c479805d196a 0x8dc64e4cb7907e) (w 0x327636a84070802 0x1084499806d1969 0x21a464e893f0a5e 0x1f1c65b8191043a))) (q (q (w 0x242441c883f0ffe 0xa1a65bc52111e6 0x250c49f844f0baa 0x18a430f86251266) (w 0x1b8265ec8f30c2a 0x3a448486d5196e 0x32fe2d0893a996f 0xffc4998cb70aae)) (q (w 0x3224297842b0842 0x26da65bc521185e 0x155c49984230b62 0x161c2c7893b0a5e) (w 0xd5c370870312a2 0x1ffc39b882d1072 0x8dc64e88070ffa 0x148465e8cb7127e)))) (q (q (q (w 0x322420384051292 0x30bc48486d50676 0xe84479891d0ae2 0xbbc12b49b79632) (w 0x29842f58085196f 0x24fc2ea84211152 0x185430f86251286 0x328c49d4cbd91e6)) (q (w 0x32d464a4ca38a9a 0x644078805d0a5e 0x230c094820f1942 0x32744e4853f127e) (w 0x20fc3ff87dd0f8e 0x10142018839106e 0x30bc48486d51912 0x1c743368950992b))) (q (q (w 0x10842ea893b0bd6 0x24cc4a1893f197a 0x1854314861f0c4a 0x24dc6518c950dc2) (w 0x30bc48486d5136e 0xe84479891d0ae2 0xf7438b49b79632 0x1a3e34786129633)) (q (w 0x30be203840317a1 0x329a64ac3dd0e29 0x173c29984bb09ba 0x52650c9490442) (w 0xecc0db81b50b6e 0x271c4ec8c630ce6 0x328449d871d12a2 0x32a2644cc891292)))))) (q (q (q (q (q (w 0x15c46444ca18a12 0xc745ba49b7936e 0xecc1ea8acf036a 0xffa644c94907ee) (w 0xd941b5834b0492 0x92c1ca836a9947 0x32f61eb8cba9953 0x1b4c49f86d112a2)) (q (w 0x18946468c789983 0x156c65d893f0092 0x23cc0db83e11276 0xe5436383490696) (w 0x1014201836b06d2 0x15c44db88871982 0x24ea1f0c3d7123a 0x20e4370855b184e))) (q (q (w 0x23cc31285df0ffe 0x10041ff89f90492 0x24ea661c22f080e 0x20e4370855b165a) (w 0x189417785df0ffe 0xd941ca88f304b2 0x24fc661800d01de 0x8bc1eb84070802)) (q (w 0x3316210852e9987 0x330a663c55d1266 0x33041eb83e11976 0x2a7a1f0c9b7110e) (w 0x250c2878cc39872 0x1854314861f1266 0x31e43ee88370dc2 0x1c7449d85a1126e)))) (q (q (q (w 0xffc47980f1198e 0x101420182550496 0x24744db88871982 0x6d2664c3e112a2) (w 0xd9410a821b0766 0x24da644c3951912 0x15742aa89331402 0x20e461786e11286)) (q (w 0x177c3fe87ff1486 0x332e20384010c4a 0x332c4798c891959 0x24fc07880e901de) (w 0x24cc5b689369913 0x20e4370855d0aaa 0x23cc31285df0ffe 0x24fc64483ff0492))) (q (q (w 0x101c200822f1992 0x15c44db88871982 0x32261f08951123a 0x15546638521126d) (w 0xf542d481b4995b 0x2fd2660c3690766 0x6dc0dc8a8d1956 0x24ec66083490696)) (q (w 0xf844a88c890e3a 0xf865e985711292 0xfe41fb83330751 0x1b7438e893b042a) (w 0x163c2db800e9913 0x32244a88cab8e2a 0x6dc0d983b3076e 0xffc07189490242))))) (q (q (q (q (w 0xf844db857101c6 0x3a40f7816a9913 0x185c49989431402 0x7be29089b70c46) (w 0x254438e80a91275 0x71e1ee81cb038e 0x2a610d85890151 0x1c52660c71d1276)) (q (w 0x33044a88593137e 0x1cdc64941c7838e 0x24cc64b86c5100e 0x161c42589c10a5a) (w 0x212e37f86d50676 0x1ffc1ac83bb1779 0x1b8442088390e6e 0x185c2484bbd8daa))) (q (q (w 0x212c49d855b177a 0x323a248c93f0676 0x1c042ed86df03de 0x1e443ee882d1006) (w 0x25441e283590f16 0x71c45380ff0922 0x101c20084050806 0xcec4db88870ae2)) (q (w 0xf8448486d5123a 0x2de20e3cc89127e 0x1bcc65d81ef976e 0x12464a4871d12a2) (w 0x32fa1edc3db0e25 0x229a248c1c70922 0xd6407a80ff0152 0x1b5438e87031276)))) (q (q (q (w 0x3fc63188a68153 0x32ea425c33b06b2 0x2a44a8884b0776 0x1f943ef87370f9a) (w 0x124449b855518f2 0x15c420384050806 0x247419d89b7110e 0x71c1f089090daa)) (q (w 0x71e1d98bb48153 0xf86071812107fd 0x32aa248cc7b1931 0x25240db81b30766) (w 0xe9c4fd484b8de6 0x101c20083e2936f 0x2b5e56b880687c7 0xf840ed80310a61))) (q (q (w 0x1b1437b81b9041a 0x164c1ee83ff0e2a 0xe8c50f4bb58ae2 0x31ee39b8806977b) (w 0x26e40bd4c8986b6 0x212a647cc791373 0x212e2b883ff176a 0x14bc066847f0125)) (q (w 0xfdc3758195177a 0x1522066c3a507ea 0x156449b89330892 0x13842a4447f8a9e) (w 0x268c5dec937176b 0x11fc0bd87490fba 0x1b9c1cc890901fe 0x7ec06688870266))))))) (q (q (q (q (q (q (w 0x229c20185871276 0x340d781ad1186 0x5407480f101c6 0x6d2066c9490992) (w 0xe941fb8217041e 0x1014201853e835b 0x11fc4dc853e835f 0x26e62028403040a)) (q (w 0x3fc4dc85871275 0x164c45349b98276 0x2ef407480f11372 0x221c37383991212) (w 0x132400a80cd035a 0x3c44a487150e26 0x192c37140cd81d2 0xd643ac81be835b))) (q (q (w 0x26e61cc83648eb3 0x28b25decb771275 0x324e2d980150b1e 0x325e19d813306e5) (w 0x33264cc3a50dcd 0xe9465840cd8de6 0x3a407183b307ba 0x153c6474cab819a)) (q (w 0x4ec2028403040a 0x24da5dec0ff177a 0x6d44848bbd1926 0x221c1ee83d7114e) (w 0x3c406683b31956 0x24744a4884b01c6 0x336054894d0ae2 0x1b641e280ff0eb1)))) (q (q (q (w 0x130c29740e38676 0x14841618a2c8eb3 0x1d663ac852c9097 0xe740378c8111e5) (w 0x14b21cec17f1916 0x1b5c2ef42c38586 0x954479893f052e 0x108c01c822f0492)) (q (w 0x24cc16180f1081a 0x101c200825f073a 0x1743ef87ff0fc2 0x25c09d875302fe) (w 0x31e43f2875d0382 0x24dc20184050a9e 0x38c4848bd31096 0x8144a8857d0336))) (q (q (w 0x316a0e0c8a71276 0x26e4567868b0646 0x2a8c19c86b30d72 0x1f7409d89490382) (w 0x100c202854f18f2 0x24245e9884b126e 0x24ec2be820501c6 0x7060cd8951114e)) (q (w 0x7041dd8c9f1371 0x66c071890917a6 0x24ec10289510afa 0x326444340e3914e) (w 0x32644a640e381c6 0x1234007419b8152 0x14bc29986c50b22 0xe8c47941c19292))))) (q (q (q (q (w 0x1f146458c130dd2 0x148449b8c790fc2 0xa5e2ac84050806 0xadc484825f1549) (w 0x304c47983a31946 0x31e43f087c51916 0xe762ac84050806 0xf8a374c3a30dcd)) (q (w 0x2a2448487c10ffe 0x1ba447980490c4e 0x1b5c2008403073a 0x14b40e58559127e) (w 0x27e449f8933052e 0x7042158423005a 0x221c1ff83e112a2 0x253406680e30336))) (q (q (w 0x24ec48e85710152 0x1f34376848c8383 0x2ed449b8c790fbe 0x101c202840308fe) (w 0x64a14bc6d90676 0x3a414b8887074a 0x26e448440e981e2 0x72c0e4801501d2)) (q (w 0x3c4077852d0eb2 0x252407183e10382 0x2a44a68571123a 0x38e49d80cd12a2) (w 0x2b9a074c621185d 0x1864479893f074e 0x252465040ef81d2 0x70631686e281e3)))) (q (q (q (w 0x14ca0e4c44f126d 0x1b8c4a641cb8b0a 0x250a1cec0a9052f 0x1c6c33f85fb0d06) (w 0x1f843e6880d0dda 0x101c20284030fbe 0x192c49943e18c2a 0x100c1f08c790aa6)) (q (w 0x162451643e1880a 0x11fe07a80ff114e 0xf8e1f182371911 0x24fc1f1864d11e5) (w 0xf8449b847f0c7e 0xcec36c839d0c2a 0x3344a8891d1212 0x2534071819b110e))) (q (q (w 0x2a44a68b050152 0x175c1da81b88153 0x44322863902ca 0x18cc4a140cd8ade) (w 0x11c43df8a43185e 0x24cc2ac806f01c7 0x168449d8521019a 0x247420089490806)) (q (w 0x6e2066c6150152 0x14841da856f0b6a 0x191c31d85d70022 0x2a44a480cd11e6) (w 0x6cc0ee8804819b 0x115c0098759022e 0x56429085490ade 0x444a480cd110e)))))) (q (q (q (q (q (w 0x17b2066c6e30152 0x15c2a441658cda 0x137428480128337 0x5fa1cec5cf0ade) (w 0x169c0d943b580d6 0x15a42c285890026 0xf8649d80111292 0xf8e4a482150739)) (q (w 0xe742b7821b0365 0x444a483e107c6 0x2a921cec0a91276 0x221c479854f04ce) (w 0xe641d283a31212 0x31e21f0c4050806 0xf8e20284030a9e 0x1ec0a883e113a9))) (q (q (w 0x203c3f183e3110e 0x185432888f3185e 0x33449b80a90dc6 0xe743fa8943123a) (w 0x18541f086ea88af 0x150c3f0880d185e 0x11fe0a18403080a 0x11fc47983a313f5)) (q (w 0x33449b84571186 0xe743fa8943123a 0x203c3f1899688af 0x1b9a23fc40501d2) (w 0xf8e1f18887074e 0x19fc43483350d55 0x11b42fd84e909e6 0x123620384010806)))) (q (q (q (w 0x181412f83e10571 0xcd403a86ab0cfe 0x100c27484f310d2 0x1f844068c8b080e) (w 0x3bc44343e187c6 0x15c619a886900d6 0x97c1258aa51211 0x100c1d18c810576)) (q (w 0x3bc443805d080a 0x24fc1f0846f0ae2 0x2034645848d0c32 0x23cc1f187e10f8a) (w 0x115c499854b08fe 0x24dc05484010806 0x1fd44a1891d019a 0xe8415c40cd873a))) (q (q (w 0x14845ec40ef80f2 0x1bdc2b981b6873b 0xf8e27d848a87c3 0x4a22bc33301dd) (w 0x15bc2db81b7038e 0x1b820e3c6f30022 0x15a44ec447f8c52 0x318c0d881b30766)) (q (w 0x71a246c71d12a2 0x1c74246895118c6 0x253405480111292 0x15bc0db41c7819a) (w 0x24ec2c387150766 0x2a400883e1038e 0xf863628714836f 0x6dc2c683dd13b1))))) (q (q (q (q (w 0x6ca0dbc1c71276 0xd62246c56f0b46 0x162429645718676 0x1236290848d022e) (w 0x18a43708bfb1969 0x154424689368b1b 0x17403c88f30b1a 0x168449b448d8022)) (q (w 0x229a302c5510baf 0xcec1ac8117078a 0x3d41cb862d9212 0x24da31cc191032e) (w 0x6be0948159035e 0x20dc39b87dd0c72 0x1b4431486e11082 0x47431646398442))) (q (q (w 0x6bc07a87e50e6e 0x23cc1d081970332 0x1b4424686050c72 0xecc1fb41af8442) (w 0x440cb81510362 0x3274454893e8363 0x200c0d883a111e6 0xcec1e283590f22)) (q (w 0x47408b8909114e 0x1ec11086d101ea 0x24f20d8c1af1266 0x6cc2c485cf0a06) (w 0x6c40c881510ade 0x1ec11080111292 0x23ca0d7c1af1266 0x1f9419987531792)))) (q (q (q (w 0x100c2aa8c7907f2 0x6ca0d8c3b3080a 0x6c42eb41b38ade 0x6cc10d856f0372) (w 0x6bc44380110b52 0x71c49d81b712a2 0x2474066894d0152 0x60407a89c08153)) (q (w 0x1f244a887530cda 0x1bc2c684710da2 0x1004201855d0c52 0x1494028840c819b) (w 0x31bc530802b0902 0x24cc28788a90842 0x242066c1f5019a 0xe5415d82b3009e))) (q (q (w 0x298455b83330446 0x221c06688f30496 0x148463740cd8442 0x15544998937035f) (w 0x4c07841b18aba 0x1f7463c85d681e3 0x6c42e784910f7e 0x276a0d9c4050806)) (q (w 0x142427e80f10ad6 0x6cc44389490b9e 0x71e29089da836f 0x14ca246c551126e) (w 0x6da248c11d0842 0x276a066c91d019a 0x320a0dbc0cd0d92 0x1b8446188410266)))))))) (q (q (q (q (q (q (q (w 0x1c444a886d1042a 0x24cc07a85e50c3a 0x7d4637852d0a56 0x6dc44381b10366) (w 0x1b0c36485d51286 0x173a066c91d019a 0x13a44438869043e 0x32d4600806f00da)) (q (w 0x123444341b19266 0x203c3e381b10aba 0x250c49988f301d2 0x185431586410c86) (w 0x173a066c91d019a 0x6de28781b38442 0x42c1a5852701e5 0x6dc499421f829e))) (q (q (w 0x15542eb41b7891a 0x30ba0dbc1b7110e 0x844461448d8292 0x100c63c89c9110e) (w 0x24dc6468211880a 0x12344798a2f08a2 0x1b4c5b889430c2e 0x18245f385e08b1b)) (q (w 0x100463a86ab0cc6 0x3074327850f080e 0x14d42c68a2f0666 0x173c10887df0ffe) (w 0x1b822c6c6d30a1e 0x163447985e18c4a 0x1b4c10887dd106e 0xb422c6c50f0b9e)))) (q (q (q (w 0xcac18f872b0756 0xc1411f86a70ec6 0x180433182dd0cfe 0x290c2ef85db0bf6) (w 0x1b8441c88370ffe 0x185c24688f30c9e 0x163449b80b51286 0x251c46d89490806)) (q (w 0xd4420384010006 0x14b22c6c50f0da6 0xffc5e985e58a4a 0x1634016807d0c0b) (w 0x2474066893f036e 0x18b62908a008c13 0x5fc63c8129126e 0x20dc44387530fba))) (q (q (w 0x1b840d989431082 0x18244798625091a 0x1014201858d00ba 0x7d4066893f0da6) (w 0x24740db850f0b9e 0x221c63c81c88367 0x18d411087dd0902 0x12343708943106e)) (q (w 0x101420188f30c4a 0x18120e4c50f0da6 0x193c245807d010e 0x143c2e781b30392) (w 0x6dc066893f123a 0x72611088868367 0x1d9c3ed84f700d6 0x123e2dd848f0926))))) (q (q (q (q (w 0x173c24781b1047d 0x300423882dd09d2 0x1ffc3e385df0bb6 0x188c3708839107e) (w 0x1b4c0db81b31266 0xc20180cd127e 0xe1a884070802 0x29ec1dc40cd8b92)) (q (w 0xcbc5468acf0692 0x2a605489490646 0x13940d8c013194d 0x252435686ab0992) (w 0x123447941b38ac6 0x185431586431286 0x171c05481b2836f 0x24740018ca5036e))) (q (q (w 0x6ce18f83fa8153 0x3c20afc66d02bd 0x12f4078c4fd1292 0xccc1ca83fa836f) (w 0x24dc2cf81b0847f 0x1f742bf85850a76 0x8fc47985e1106e 0x100c06680a9127e)) (q (w 0xc65284051292 0x230c0a185428153 0x100c2cf85a7126e 0x25240d840cd880a) (w 0x1a8a066c0cd0363 0x198c4a189330c6a 0x24dc2ed8c2f0aa2 0x167c27287ff101a)))) (q (q (q (w 0x3340d887df0fc2 0x189465284070802 0xc2c2857f036e 0x6c2066c91d0152) (w 0x24dc2bf85850b62 0x24fc06688f2836f 0x4741cd8198819b 0x24dc2aa8887011a)) (q (w 0x20c216423f8b42 0xe6c5a085850332 0x15444438937023a 0x8fe11f89330aba) (w 0x161453c86890361 0x193c4a485870afe 0x2a4066823f0b9a 0x15740e442dd8006))) (q (q (w 0x33411f82dd1266 0x6da066c0a90006 0x21420641b78aa2 0x32b466288870a4a) (w 0x1084240805117a6 0x24cc320850f1152 0xc05480cd036e 0x2a62928cc48007)) (q (w 0x3362908c770a55 0x3c20dbc5090b15 0x86c0db85cf0b36 0x3fc64140f18b12) (w 0x8440a188870fca 0x16a449b88c30442 0x14242e781f50b42 0x24242cd85a50362)))))) (q (q (q (q (q (w 0x3c4453891d0006 0x16142d281b08007 0xe00180f18afe 0x2c4a0dbc44b0901) (w 0x221c2cd81b10442 0x3c42a885551266 0xe2eb80030b4a 0x14ac078c6c50e21)) (q (w 0x1b9a0e4c4bb097e 0x3a44a14211873e 0x8fe32586331266 0x86c16ec5890b9d) (w 0xa5e0018296873f 0x23cc0748a4514e5 0x18fc3268933127e 0xe6448482970c96))) (q (q (w 0x1fd44a184070802 0x1b9c48e8003129a 0x2802001c003129a 0x84448440e98a4e) (w 0x8fc40587ff14e6 0x101c0d68933123a 0x18fc49f864d11e6 0x45c516423f8802)) (q (w 0x8fe11f86e2852f 0x1434203c0a501ad 0x1b8c30a80e288e3 0x2474200840300de) (w 0x24cc11f88870ab2 0x38e001893b035a 0x38e07186e911e5 0x6c411fc6891075)))) (q (q (q (w 0x12364ec858f0b02 0x1a92247c4fb0d55 0x1202249c6ad09be 0x112427d86410842) (w 0x162e34686a48893 0x2fb22c6c28f0ca5 0xc65c45cd8eb2 0x1234001c0e3129a)) (q (w 0xc4a486f303de 0x2de43798bb68007 0x7be08d819481c7 0xdf2246c6c90bd5) (w 0x32dc2f545d7869e 0x122a302c6c90bde 0x13e424546098a1e 0x18ee13e82b68c73))) (q (q (w 0x2a34199834d1011 0xc4a483fb1872 0x2a608680a88c8f 0x1b82328c1571881) (w 0xe3432347639072 0x1a02323c0030442 0x1b9c4a647c1860a 0x1f26001838d1966)) (q (w 0x24ea1c9c3930dcd 0x14aa323c7c90c8e 0x161c4e347c98b0e 0x201613e837c8fb7) (w 0x212e0278051148d 0x42e125810b06cd 0x29aa3b1c7ff0ec5 0xada434c3850496))))) (q (q (q (q (w 0x1a92453c63d010e 0xc2e3368b350616 0xd8a461c9bd06e9 0x236e12583638692) (w 0xae248ec31d1419 0x1182499c279063e 0x120424584e300a2 0x1804182826e926f)) (q (w 0x175449a426f8bf6 0x4c00a882a927f 0x4a44bc897001e 0x1b824a1c4f90a06) (w 0x26f41b949478daa 0x1f744d5813b1293 0x26e60fb8c86932f 0x281a49fc631127d))) (q (q (w 0x2f7412049c18b0a 0x1dec3968765028a 0x134c22242418efe 0xd1c5698378888b) (w 0x5ea3b2c8e90706 0x27bc2a045ff8bfe 0x2d5a4e4c43714a2 0x55c0a687a70232)) (q (w 0x44c3d349ef868e 0x281e09287a693f7 0x283603784371341 0x1e9a523c15b0a91) (w 0x8a41484a6b80f6 0x4945c84291844e 0xd9c153837894e7 0xde2552c385068e)))) (q (q (q (w 0x2a9408987a704f6 0x2e3a569c347070a 0xd1c5b8c37900ae 0x2a6c625852e9723) (w 0x1e9c089852506ce 0xe0c56983471722 0x4945ae824e95a7 0xe0c4e688e9068e)) (q (w 0x1c74471424f95a6 0x2d5c3b28652939b 0x49455280b9068e 0x93e1c1824f15a6) (w 0x2d7c0ba8b350379 0x1bcc1a388e9079e 0x55c0a687a682eb 0x1d9653987a6837b))) (q (q (w 0xd1c1be827b0226 0x15c3b24aa5870a 0xd1c55280e106f2 0xd1c5394765870a) (w 0x23a45684aa5870a 0x2ffc3b28385068e 0x237a3b2c347070a 0x6f411489c91396)) (q (w 0x23941bc828311ce 0x4a40ad88e113de 0x27be43f83471332 0x27bc568c6c50e35) (w 0x30824f7c34716b6 0x154447188df0442 0x56c47089ef0a9a 0x2e4475887f037a))))))) (q (q (q (q (q (q (w 0x2db43d341bd9332 0x237c470816902c2 0x2e4475855d0aaa 0x2b4e5af88ec93df) (w 0x2c225aec41115b1 0x1b445694b098506 0x2b4e05c88eb068e 0x23b44748b231399)) (q (w 0xa7403488611866 0x1b8411388410eea 0x27bc3b288d515a6 0x23ac1148999037a) (w 0x2c2447241bd8172 0x6f430f862511ce 0x2e4475834716b6 0x6f63b288d5049e))) (q (q (w 0xd1c1bc8281140d 0x6f60de899901c2 0x6f24f7c12513f5 0x108447241bd8706) (w 0x17b412882d0940f 0x23a4533866d02be 0x23942ea81bd049e 0x23ac30f88e70c4a)) (q (w 0x299e3b288d50172 0x238c61c8683168d 0x299c476871d15a7 0x187c473862911be) (w 0x1d9446a862511ca 0xfda533c0b911d6 0x19b44724b238442 0x2ef62ef88e49723)))) (q (q (q (w 0x1b443698b9111d9 0x2f262cc81a69723 0x10bc2278b6511cd 0x10445b78bd38452) (w 0x8b4113848b0912 0x56c50c4b6f8da6 0x2f6643f8a19870e 0x2dbc28888e30ab6)) (q (w 0x299c12780b911d6 0x2f4c4008c2497cf 0x1dc04087a715ee 0x1d9446a8be700ba) (w 0x12bc0474bd394ce 0x2f9e3b28b6d0a42 0xdf43d38c1f0511 0xe1c0ad808500f6))) (q (q (w 0x6f43b2834717ce 0x2db45e4848697cf 0x1e8c47184110a06 0x286443f855b00d2) (w 0x2f4c4308be716de 0x23ac47488e50da6 0x1d9446a824f0172 0x171c2454a1994ce)) (q (w 0x238c290842118de 0x93c05c88eb0ab6 0x2eca2e3cbd91432 0x1e9c2938af708ee) (w 0x171c5f380770102 0x276c2e481928a4f 0xe1c0ad8521023a 0x155c2ae88e310fe))))) (q (q (q (q (w 0x2e4475852711be 0x21431c800e8a4f 0x2cdc29286510f4e 0x315c5b5857f0b0a) (w 0xe1c08e8b111536 0x154443f88e311be 0x149c47085550a9a 0x2e4475834711d2)) (q (w 0x2b3a127c765049e 0x238a0dec1bd11d2 0x2c72293c71d1646 0x171e0de8347070e) (w 0xa720bac76502e9 0x88c3ba886100d2 0x1b84471884107ee 0x5d447686d10e3a))) (q (q (w 0x93c53382270452 0x23542e3887f037a 0x2e605c88eb0eca 0x24f400a800f0f4d) (w 0xe0c05c41758b4a 0x6f642581968173 0x93e3cd880d0bf9 0xdd22e3c6cd06cd)) (q (w 0x8a4370863998fa 0x543d346518456 0xbfa3b2c00f0026 0x23aa17fc6ff0b0e) (w 0x4ec1ba4a198dc6 0x2c8e10783f694cf 0xbfc4718cbd0091 0xe5446a4b6f90fe)))) (q (q (q (w 0x14846624b6f96de 0x2e442f088e49793 0xe545048b3511aa 0x238c2ad86f307ae) (w 0xdd44d5883705fe 0x23ac43f8b6f0276 0x8a405c88d9160a 0x2bf217fc3970456)) (q (w 0xf5c1fa8b350666 0xbfe37982ff11d2 0x2bf60ac814f0f4d 0x239a5b7c13b0ca1) (w 0x16cc3b24b918c3e 0xfea2d9c8e90b5a 0x8744304bd38442 0x4a402e806d031e))) (q (q (w 0x1e7c3ba8375184a 0x23641cb822b0452 0x63e420811d0172 0x1c745ecc5a111c5) (w 0x2c1447582ff11da 0x2b3c46d82d097cf 0x17b413c867117f7 0x17541ca824b0566)) (q (w 0x18a447288d50666 0x23ac47486150c46 0x9e45fd4c01960a 0x23a419986710566) (w 0x175412585ed072a 0x15545b74bfb8c62 0x1b4405c88d916df 0xbfc4768b0511d6)))))) (q (q (w 0x88408e8aca9827 0x1f5c2878a78983f 0x23a438e88e30d06 0x2c1447582ff11da) (w 0x1f5e5fd86370666 0x21fc0a18a271175 0x15446008c130ca2 0xe5419987d711be)) (w 0x23ac36880b911b2 0x238417f88ed160a 0x7d797ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(4,14794586003383372529668),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,89464347758918367367462917),(26,14765670533),(33,13208337187768711176199),(36,8412530502476195242009),(84,125907571515539),(85,66498484023084433015996549),(89,887303695062114436),(90,1040449725382860936),(92,12282404899),(93,1026936177184374916),(95,1026936177184645267),(102,1053966022292832391),(109,3088743),(113,16980459709),(116,1040449724912681107),(119,8560081976655523029127),(120,139104060408019),(131,163423802475829895813851561988),(133,69217792390006045798506643),(135,8043618174189278814354),(138,99517748977817),(143,6936804533563372576901),(150,107598678058756989990314020),(164,1616858794464968792),(175,139103590383803),(178,1139538264443338916),(186,1053966022494224419),(199,113947936909141405065355299),(205,968389381894496391),(209,1117012568382709880),(210,13171371602989692387336),(211,70730204196258027646017668),(214,2040009),(215,125908847091913),(216,119860593524803),(217,101166815191200),(219,8560329696078257004740),(222,64986552030352146263359623),(224,16711999717),(227,120960708944025),(228,139102986576077),(229,123708817047700),(235,66497856896837421320347788),(241,945837295407251588),(242,9150553400454211117079),(243,12282404887),(244,1949873),(247,828746454143139973),(261,5030552625516973389041000359534712),(264,16711590041),(271,968373436022988947),(287,2072783),(288,231979223440663917566649080893901694027242964015792132),(295,11474370266987869519910),(305,17614360195764927671581866039235985412),(311,7261830578286269596025549368918022),(312,10847144907794660253702),(313,10847144912193109417990),(323,70126220951332925597876358),(328,10920940906132227252249),(330,1765437995051483152),(331,120960708747417),(332,120960709066900),(353,9298167939327006572692),(355,32038858784285829523324958),(358,8781695134059420057773),(366,123709018079389),(369,126034501461787381667758092),(383,16980025379),(389,9335178532061464821989),(397,812120101569158100485777981445),(406,128655344148625),(426,1387141674136010772),(431,139103590645948),(433,846779546632364196),(439,269902968788186869195566759980),(440,170428463505443),(457,16711606425),(462,139102650998985),(463,15101198493),(471,127007083511974),(474,84628054328761381772509201),(483,2535603289261842429467073706270749),(487,9335106447526036168885),(488,1139539361270186141),(493,139105000063149),(495,1044962122311065775),(496,139102986592444),(497,1044948926493917320),(511,80273342496835),(515,62871706577752443885592712),(516,108311694327940),(517,109411205955716),(518,116008275722372),(519,124804368744580),(523,1459208065542299652),(524,1459221259950268420),(527,70730204155725630730969234),(534,1026932878649892996),(543,70730573144651400432124101),(545,12027664488512367419398),(546,12027736547755672788998),(547,981902380337037398),(548,125908511482057),(555,1044928033423827079),(558,963883583378350214),(559,1035941177416278150),(560,1035945575865442438),(568,7563957791726800871560),(570,2353017036685331531929664727842824),(575,13872496542762075234345),(582,1062977070777917636),(583,1071984268556181680),(584,1031445274437263513),(585,129757943029936),(586,7748537835650330984595),(587,16979378211),(588,15053020595190753755202),(590,112709740839044),(592,113809252466820),(594,120406322233476),(596,139102986657992),(599,968389382095954055),(601,100617462104230),(603,12282405030),(611,70730573144653599589597332),(618,13208337187768711651407),(619,112713432350856),(630,1117010918577856632),(659,6936804518167256703011),(688,1130534363924848806),(696,11363716799950899027988),(709,1062977069301235887),(710,9150634525732254580777),(729,118211191496739),(735,11437229051169768464409),(739,950360688592978068),(742,9298167940976274014356),(747,828762947891413139),(752,13872496542762947772457),(753,12282405021),(754,14765162643),(767,299616552193149952464313827348),(770,70126147096801536703266948),(771,9224421502573895671986),(772,1044958822098567304),(790,127008023060630),(796,1697887299444195350),(797,70126220762173494038659208),(803,1253443),(808,36574286156390376600264726),(812,17281748995341499385620519706326933512),(813,53498768002128574111096840),(815,15436906723),(820,1639370194458083372),(821,1639378441399271468),(830,1135037413527748780),(832,201218077605934),(839,1040455772629680294),(845,16980459704),(858,126035128849273411609174061),(864,15503827145),(882,16712007861),(884,2039977),(912,14351864145614343290884),(913,3481897),(914,14499438098204019703812),(915,14647012050793696116740),(916,1337603177880895526),(917,14352044302795457003554),(918,14942159955973048942596),(919,15089733908562725355524),(920,1126024165750956215),(921,31133086873886977576738838),(922,3514653),(923,3547445),(924,1860016886029533206),(925,14499618255385133416482),(929,3481873),(934,9335169515515287289976),(936,3514649),(937,3547417),(938,89464348038150891455676424),(939,3416349),(940,14094540948),(941,2150158270771006118241827568320546),(942,3547421),(943,114361021358189),(944,8560194582591139094664),(945,1607851595210227800),(946,1053962173398220835),(952,10957762314144546209800),(954,3547433),(955,307042075775525141743355133986),(956,14499618272979467206722),(957,14610298719827390726178),(958,2941239),(959,14905446625006743552034),(960,15089914065743839068194),(961,12617769105),(962,32038674262801896899362832),(963,13208332683068297371689),(964,217896187293743957622208512008),(966,2531609),(967,96768768655502),(970,2150098843603384418178676142686212),(971,10367592619970448998420),(975,3547447),(977,35062686146492526164729864),(978,3350847),(979,80273342496803),(980,3187015),(982,3219781),(983,3252549),(984,3285317),(985,3318085),(987,3187055),(988,118210922348574),(989,812120101089506725772310945817),(992,201218077605927),(993,2892105),(994,3481929),(995,3514697),(996,139103322128580),(997,15385134047211947704346),(998,15385134060406556999730),(999,14610298737421724516418),(1000,15938536382617843548210),(1001,3219821),(1002,13134604256868827963428),(1003,127005741096995),(1005,16980476129),(1006,3383639),(1009,3514711),(1012,120960708944029),(1013,80273342496875),(1014,756685010740740136),(1015,1026900988382969956),(1018,2040039),(1019,3514721),(1020,900800198816596040),(1023,3416421),(1024,2941225),(1025,3481957),(1026,8523224525002509721750),(1028,69520023853916902883917977),(1030,3481959),(1034,1134987379439861884),(1035,812120101421584151194838286344),(1038,963850593599782998),(1041,819735405523927094),(1042,1035908187637710950),(1045,684627416702812184),(1046,15237560107816880586802),(1047,1008886589873487968),(1048,810728206269186100),(1049,657604719426961424),(1050,7221300425027028199148616788811796),(1053,2072814),(1057,126034354072493372836585513),(1058,1040455222470844551),(1060,3416445),(1061,7932928714642126086279),(1062,118210788769939),(1064,1026930674324283433),(1076,1031424932129874068),(1077,3434472669205577010996348624683282611283591174),(1078,900799093062967305),(1092,125908041670792),(1099,981897982155882520),(1107,69822882502617717389164677),(1108,125909182521480),(1121,103374594954741094015090710),(1122,711649014467035166),(1133,8449455565305607004329),(1134,68915560935102388437680265),(1146,1117012568181407864),(1157,887309742174822532),(1166,128655344148649),(1167,9150409303414520447096),(1174,9297974246605583335548),(1177,8560329682881969725576),(1178,8560329705973257527465),(1179,72241878047169870420320452),(1180,1071984270032773325),(1182,128657961615495),(1183,1040457421293019305),(1184,1139548160584810669),(1185,8634089656273023344775),(1186,4685801179856761649532260978843780),(1187,1693419987324829749),(1188,103374594954741094484992022),(1189,13909367482122682908692),(1191,1116972980930379896),(1193,8449437547607555735699),(1205,15827450544176243048456),(1227,15237406969484215246873),(1228,101167352160406),(1229,1860035030454681622),(1230,1265559879641776150),(1231,26599578080260235085398024),(1232,3579060201952221798408),(1233,12618009843414641926169),(1234,846776247694598292),(1235,11363739315200122454036),(1236,886458763716739087168616841238),(1237,3383607),(1238,2547993),(1239,217896187293811511616619069460),(1240,7564052382712138514580),(1241,1071984270166614182),(1242,2109588490735310590562870363340808),(1243,136902687924377),(1244,84628054238688839737745430),(1245,1265559879641874454),(1246,1540279456911220758),(1247,16846127252),(1248,123709152665801),(1249,1396149973036736534),(1250,11437373172956055117855),(1251,16980476124),(1252,31133566493744191441780758),(1253,115462211281029),(1254,123153691910179),(1255,93091568025196665124397081),(1256,1067452076055625780),(1257,1134995625105686558),(1258,828749752879464584),(1259,13208364209916567396422),(1260,16980345020),(1261,120960373399705),(1262,1116981226327769118),(1263,16712007833),(1264,16712007849),(1265,16980418780),(1266,101715094208552),(1267,88520954478622),(1268,16980345013),(1269,16711999689),(1270,98961818288158),(1271,99515802632227),(1272,2548021),(1273,36572293687334791633207316),(1274,2048231),(1275,2072807),(1276,108312969494662),(1277,815233455163998243),(1278,1139538264443338948),(1279,8707894651363880632489),(1280,1040449725517078678),(1281,101712878960664),(1282,716157013416132750),(1283,110514139856931),(1284,16980476092),(1285,8412724170455587283040),(1286,31133418915280303409061913),(1287,120960038019220),(1288,103366442426528),(1289,15348087403687419478024),(1290,123709823721632),(1291,99516339658888),(1292,15570239523),(1293,103366442524819),(1294,109413554888838),(1295,12617973929),(1296,968384434159108228),(1297,6936804533563641110676),(1298,129757942775983),(1299,101166882218137),(1300,299616552193149952464313810952),(1301,3088693),(1302,14765711508),(1303,1013420430365892744),(1304,139102315061396),(1305,1044947826982305928),(1306,3416373),(1307,139101979771037),(1308,12138353934861957513224),(1309,828762948495548566),(1310,810736453881167924),(1311,963858841211764822),(1312,139102986403949),(1313,3383655),(1314,2941285),(1315,968389381894627481),(1316,13171443699621292458022),(1317,8523301086745796616327),(1318,1071984268623323333),(1319,8634089650774794084512),(1320,13208332683068834390054),(1321,703187724824897537175839735820),(1322,1071984266475577509),(1323,12618117935304398127126),(1324,905324691513983112),(1325,1017935026519163058),(1326,112713432014996),(1327,125908175454341),(1328,1044961022799585444),(1329,5608458756888971116553),(1330,812120101089475198925517692953),(1331,11437373169107428753433),(1332,11363716799950899028004),(1333,7416280248647771258915),(1334,1396149973036736550),(1335,1544764912113598486),(1336,89464348029142593159110694),(1337,828761849185247365),(1338,11812470845),(1339,8486403092793753395252),(1340,76171108339870595209101516),(1341,16845750444),(1342,26599578080272881348296729),(1343,130857454403693),(1344,101166882218141),(1345,103366442475687),(1346,103365838430368),(1347,76171108339870595208839340),(1348,812119194395110487953636663321),(1349,84628054184646193696653329),(1350,15704998065),(1351,846777897297813668),(1352,8634116660276118233255),(1353,10957762314144546193416),(1354,11400484171913575432200),(1355,2924873),(1356,1130504673687797908),(1357,828761849185280148),(1358,101167351906355),(1359,127558852673712),(1360,9335097462319832473764),(1361,217903744076384856869003640854),(1362,100617462030469),(1363,1540314091594899526),(1364,84628054247701536751951879),(1365,846777896827871377),(1366,1121513967375269942),(1367,6715326459403781218327),(1368,10367592616121956859924),(1369,1396146124611698710),(1370,846844681869239050419101286422),(1371,1044961022799282309),(1372,136904768413877),(1373,84628054238689389224984581),(1374,89464237222577360865640456),(1375,125908846542981),(1376,120960373522453),(1377,89464237222577360865640473),(1378,7748434239113395355795),(1379,1071983720075149383),(1380,113260906021007),(1381,7416419872882147139732),(1382,124523196739434889154707524),(1383,128655545508014),(1384,1949907),(1385,1040457421493633059),(1386,14765162565),(1387,13171443669380897226788),(1388,14430011540),(1389,107598678076773038303895588),(1390,129757875667113),(1391,130857454641328),(1392,113260906135695),(1393,89464347903039054343880729),(1394,1053943480022466705),(1395,16711983288),(1396,84630304899092368748363784),(1397,7932928713544292270213),(1398,62870636662092569238446216),(1399,17613853160286055090968586459025743899),(1400,101167352160422),(1401,963857191877664901),(1402,1076488969305669804),(1403,118210789040275),(1404,14430027926),(1405,9150553435095270719608),(1406,968358042658701347),(1407,103915996954748),(1408,128655545450653),(1409,8412562077158187901096),(1410,2039989),(1411,7261949420530040988037687181623334),(1412,8781695141208258961583),(1413,6789217058628868055173),(1414,828761847977156758),(1415,128655209791645),(1416,828761849185206425),(1417,1013430876196380832),(1418,828750302635278469),(1419,115458654150789),(1420,139104060407965),(1421,13154549853),(1422,846777897163571353),(1423,101166815174816),(1424,101167352135703),(1425,103366442344601),(1426,1040432681274720431),(1427,7261949420530040947505290333700118),(1428,1697905443869343766),(1429,9224218816401005338781),(1430,139104060448956),(1431,66497856896837421320347796),(1432,1035937873579024425),(1433,1013411081497002132),(1434,139105000005820),(1435,115461875736729),(1436,8560320698771720708229),(1437,1949923),(1438,130857387475110),(1439,1022418282630906004),(1440,118210654806169),(1441,16778666159),(1442,8052963390236162452204816030679044),(1443,1071982620496699568),(1444,127008962560166),(1445,812120101089506725772176728081),(1446,128655209963680),(1447,828762948696924320),(1448,108202919607636519171989542),(1449,15348127969073642995744),(1450,9224200799803472674950),(1451,8449437547608159715461),(1452,2048111),(1453,1076461478293684399),(1454,14429618245),(1455,1139511873076871343),(1456,13208364209916567396390),(1457,828762948495474838),(1458,13208337187768912887846),(1459,70125113953008977955586180),(1460,881448370804924729788667142221),(1461,905331838540906661),(1462,118210990350469),(1463,36574286156389826844450841),(1464,828762948898275463),(1465,9150485846462082768921),(1466,123707407597727),(1467,139103322128532),(1468,139103925936302),(1469,1135011022027219100),(1470,130854233235622),(1471,1071984270167023814),(1472,12618036865563303231561),(1473,9297978755151536250903),(1474,1130533264211607716),(1475,9335115476717939490980),(1476,8486322015906839584791),(1477,7896021713497137275014),(1478,1044949476249747589),(1479,12282405014),(1480,1035894441795461155),(1481,138553766912117),(1482,8117382628087329505412),(1483,8412616116501197168692),(1484,9298185943824139755625),(1485,127008962379945),(1486,139103925895328),(1487,1139539363686187153),(1488,846777897163571333),(1489,4624934140076169162931527503552660),(1490,76472970796818191319736488),(1491,1337635617567998040),(1492,119988322814686348131360772),(1493,84628054144112147782762501),(1494,108202919607636520111366185),(1495,1333122667527872547),(1496,138552894521374),(1497,115461875736723),(1498,118211594543254),(1499,2048175),(1500,3088681),(1501,16980082797),(1502,881482221023021842933630664739),(1503,103366375415972),(1504,1117010918913966200),(1505,1139547059596656760),(1506,2072781),(1507,7674633752569565028492),(1508,125908511432852),(1509,16779157737),(1510,812120101421584147895967490065),(1511,7895918079571503816727),(1512,108202698242201285109932073),(1513,123707407597721),(1514,881451091183166767883663024196),(1515,107599010100150317097787465),(1516,14429192227),(1517,1002751380351690879196421210116),(1518,11437229051169969717255),(1519,1117002665260949529),(1520,1067478469435760772),(1521,1459210814321369092),(1522,8634103167071704154212),(1523,14429888547),(1524,84628054328766330044620822),(1525,14094467093),(1526,1135030266232406172),(1527,28317776302989068642130713059196548773031746617348),(1528,215511728767022),(1529,89464348029139843910148101),(1530,103365905473693),(1531,127558852591782),(1532,2109588490735310581555671108583432),(1534,12433582936723997425730),(1535,828762948696924329),(1536,1040431026771927075),(1537,1639378441399271473),(1538,188188649182078803550041849860),(1539,22972247214591635890520070),(1540,103366375415956),(1541,10773389459995748507652),(1542,13423403159),(1543,3088737),(1544,101167350997015),(1545,815208712997462041),(1546,828750302635278483),(1547,95668116054159),(1548,13208337187766832357414),(1549,9298127387684947132540),(1550,126458200121478),(1551,8301940157861617541273),(1552,7416419879479216906373),(1553,11437229051170506792998),(1554,1333122667058061320),(1555,139103322013844),(1556,13208337187768912715823),(1557,36573991008493446672089124),(1558,139105000005852),(1560,103915996545052),(1562,299616552193149952464313827336),(1563,7932928714642595979412),(1564,1892529),(1565,1035941177416278153),(1566,1044961021591658672),(1567,130870499888153826834022420),(1569,7785431306752970793092),(1570,8486470663288422318214),(1571,6789122482486937452679),(1572,8486403086198965608488),(1574,828750302635262087),(1575,70126147029240945290018964),(1576,68915560935102388437680260),(1577,120960977502356),(1578,1860035030454779926),(1580,37222603058978762911321896711393214600),(1582,12618036865563303157782),(1583,127005942538415),(1584,1035923583082487959),(1585,2072733),(1586,3813571723627911055161684905994109037681254404),(1587,272378244514564321168350298134),(1588,12654934865557425012774),(1589,14765711556),(1590,53198824209243672341971077),(1591,125908847050953),(1592,1035925232349929606),(1593,124523196739434889154707464),(1594,1062977070509400240),(1596,103366404595866019574505497),(1597,2924853),(1598,3088695),(1599,1126026915805282482),(1602,7268863942938726662278),(1608,120959769223301),(1610,139104999932061),(1611,11437260579116945760281),(1612,2039961),(1613,1044962122311262409),(1620,1031427680908943508),(1623,828749752879464596),(1629,16980418748),(1633,15571149008),(1634,125908175888532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304c370818f10fd 0x23ac36885511802 0x238417f88ed160a 0xe5c586418f97ce) (w 0x4ec45d887f041e 0x1e7c1ba81290286 0x236411582291082 0x2c365f388e10172)) (q (w 0x1c74569cad311c9 0x2c1447586d10bc2 0x63c46f82ff11da 0x2c3658687d711aa) (w 0x1e9c24ac5250929 0x21141cb82211842 0x15342aa88e310fe 0x23540c788df161a))) (q (q (w 0x238458288eb0fae 0x1a0c543418f97ce 0xe541e488da8faf 0x236e1018180908b) (w 0x254c59f8b390f4d 0x190c15982bb009e 0xe544748845123a 0xa44fd47a78496)) (q (w 0xaec159804f0f4e 0x92c422891d0c86 0x21823d3c8e9072a 0xc5403483f30426) (w 0x22ec3ba8baf184a 0x194437081331082 0x236417f88ed0da2 0x63c473861f0172)))) (q (q (q (w 0x3324fdcb0511d6 0x157447188df0842 0x16ca066c8e90ab6 0x108443084830a0e) (w 0x237c02e8069085e 0x290c1488c250c02 0x210441b88bb0eea 0x33432886e10266)) (q (w 0x1b44116822913de 0x304c47082ff11da 0x235430f80b911b2 0x23ac0c788e70f4e) (w 0x13042d940cd960a 0x84c05e80cf01aa 0xc5402e806910c2 0x22ec3ba8baf184a))) (q (q (w 0x27ec0998841159e 0x1b4447486510dc2 0x304c47082ff11da 0x239c30f80b911b2) (w 0x33e58288eb031e 0x33c2ae8bc911bd 0x187c60988e1019a 0x63c47387a711aa)) (q (w 0x64a066cb0511d6 0x155c471822115fa 0x2d04662842b11be 0x47458288eb0a42) (w 0x6646108a6a819f 0x238c24a811d0442 0x23842a8854d11be 0x1e9c58288eb019e))))) (q (q (q (q (w 0x309402e8194819f 0x63c473861f0eea 0x210408e8b0511d6 0x33c32886e10252) (w 0x236417f88ed0da2 0x1e9c46a861f0172 0x2c14475818f11ce 0x33c066887e819f)) (q (w 0x1b842ad8bd8819b 0xbfc47686d1019f 0xe5c43f8c1311c2 0x1e9c46a861f019a) (w 0x2c14475818f11ce 0x1ef43d283ea8a0f 0x17f430084d90886 0x1e7c52185bf06e2))) (q (q (w 0x8a42838841106e 0xb0411680050456 0xe5c43f8c13058a 0x187c05c88d9019a) (w 0x63c47387a711aa 0xa42002cb0511d6 0x21fc002855d174e 0x235430f80cd072e)) (q (w 0x2c1447586d10f4e 0x63c47382ff11da 0x16fc2da88ba800b 0x8ac11488410f3e) (w 0x239430b8c1311c2 0x2c14475818f11ce 0x33c00280b911b2 0x23b43688c1311c2)))) (q (q (q (w 0x14472861705fe 0x2c14475818f11ce 0x238c1108b4c800b 0xbfc47688e90e3a) (w 0x21fc1cb8b0511d6 0xf1444f4005800a 0x8ac07a811706ba 0x1446b86d9044e)) (q (w 0x177433284168173 0x8b411380010bbe 0x33600288d70db2 0x185431289df11d5) (w 0x23541d08aca819f 0x1d143d880cd019e 0x227c10b835b020a 0x1c000822b078a))) (q (q (w 0x1446b86d9044e 0x28d405c81710ffe 0x1b641ab400191be 0x28d4113800511ae) (w 0x331447280010456 0x651a80b911be 0x1e30684e308b9 0x19443148a1111a9)) (q (w 0x4140948192820b 0x1b6437388eb0aa2 0x41610b800511ae 0x1dd45d7831507f1) (w 0x154431486e11082 0xe941d088eb11aa 0x1446b86d9020a 0xe342934105842e)))))) (q (q (q (q (q (w 0x63c37388ea831f 0x227c08288d9071a 0x41ab83bb078a 0x146451a82270172) (w 0x1446b86d90f9a 0x2392000c22b045a 0x1eb406680b9998a 0x8b43e685190ffe)) (q (w 0x8ac51a835b01ea 0x235c36c88df044e 0x16244e640cd800a 0x8b43e685190a5a) (w 0xd6c07f889f01ea 0x89c1158a350db2 0x1b9c475800511ae 0x14c2082c00110fe))) (q (q (w 0x2e446f418f8842 0xa5205cc6290c4a 0xa4416082bd019a 0x1dd414e8069175e) (w 0x2e42aa86e11082 0xe3c475835b01ea 0x235c36c87cd0a32 0x8a4115822d000a)) (q (w 0x4141c588d5044e 0x33651a800110fe 0x14bc66284111779 0x2352082c22d044e) (w 0x41446f82910dd2 0x1c8c36c8b6f11d6 0x235c09d83750f36 0x4161158229000a)))) (q (q (q (w 0x2e6a148c61513c1 0x188c47388e50666 0xa4614888eb0c3a 0xa4446a86291431) (w 0x2e450c42918c2a 0x143c1cf40b98c2a 0x23ac38e88e3052b 0x237c05c88d513c2)) (q (w 0x227c08286150522 0x23641ad80f501fe 0x1464000887f019a 0x8b4113822b0f9a) (w 0x28d400288d70db2 0x1a2424740018ffe 0x8ac38183568173 0x1446b86d9044e))) (q (q (w 0x239a000ca350002 0x189438e88df15a6 0x15544a386290c3e 0xe2c1c788d511d6) (w 0x441c800511ae 0x33453388d8819b 0x43cc822b0452 0x4162d488e2819b)) (q (w 0x22ec1d288eb0e3a 0x8a446c83750286 0x21fc00087990456 0x33443f838d019a) (w 0x13f413f845c819b 0x30e4355860b0c1a 0x235447285d50d06 0x1874314862311ce))))) (q (q (q (q (w 0x238c30a853511be 0x185c50342918e3a 0x185434188e7126e 0x30e45c888d4857b) (w 0x14d415e86ab0666 0x1c74471850f0c2a 0x15fc0ba42918522 0x88428785cf0b0a)) (q (w 0x15542a8887f11be 0xa4438e86e111c6 0x1446b86d911d2 0x1b9a000c0011072) (w 0x600088eb019a 0x336115822914cd 0xd5a0bac34d06f1 0x2902148c8410e6e))) (q (q (w 0x164c44f42bd8776 0xeec07f87150583 0x14c2162c35706b6 0x3d456a42ff8d8a) (w 0xdc639b881086bb 0x3fc1dd82c10e2d 0x17741ad83570cc6 0xe7e1c786e68583)) (q (w 0x1e6451a87ff0581 0x1b6c64c887f019a 0x235c11682270456 0x23b41cf88d9000a) (w 0x33637186150002 0x2392160c21d07f5 0x33637180cd0c7e 0x238c46f8421184d)))) (q (q (q (w 0x1b8407a854d0aa2 0x1c8c51a883d134e 0x447682270ede 0x235c06688eb0daa) (w 0x1534082448f800a 0x41651a88390dc2 0x83c1fc83bb06ae 0x23ac36a82270456)) (q (w 0xc5400288d7019a 0x23ac36a81048a0f 0x41600288d7019a 0xeec293c3a11645) (w 0x2ebc46a810506ae 0x1b54113848f0a0e 0x1446b80cd11d6 0x8a41ba81431176))) (q (q (w 0x16743b241058456 0x161c2e781c90b4e 0x1a2c5bc41c991d2 0x23a4379830b166a) (w 0x23b408286150617 0x33c5d741058002 0x149c1fc88d5062a 0x1dd439b83570776)) (q (w 0x1446b82270456 0x185c24b40cf841e 0x33c42086e1091f 0x238c2a6810511ca) (w 0x4476820f0392 0x235c06688eb0daa 0xdd40a188bb000a 0x33e43f822b0452))))))) (q (q (q (q (q (q (w 0x4162c383e116ed 0x1854185848f11c9 0x238c2a681c98dc2 0xd5c07a83bb020a) (w 0x26ac51a8837134e 0x89c11580cf0f32 0x23ac36a800111da 0x33e00288d7019a)) (q (w 0x23b4474838d0d35 0x33c46c887f0002 0x41626e85ce819f 0x20e40e4430b8442) (w 0x1b5400088ed146a 0x33c2aa800511ae 0x1bcc16280cd11d6 0x23b4113822b019e))) (q (q (w 0x33447586d50002 0x1802000c00511ae 0x200c14e85df08d2 0x1e2c3c88a430e46) (w 0x1b6c11682270452 0x2faa066c00511ae 0x3343d1835b0822 0x237c473806f0db6)) (q (w 0x192c319887f11ca 0x1b8c64c86150c7e 0x8ac37488d50a42 0x238400288d7044e) (w 0x23a43b240058002 0x33e0a780e8819b 0x2de406686731411 0x20ec34586890b56)))) (q (q (q (w 0x33600088e111d2 0x23b2074c3dd146d 0x46c16140cd819a 0x42d088e08393) (w 0x1447580cd139a 0x1632388868003 0x2d92066c1f1182d 0x185c5b041f18c2e)) (q (w 0x8a636985e0844f 0x24ca115c5211769 0xe6c085422d8c6e 0xb162c084a88217) (w 0x2f321f0c6171855 0xe0c5a6448f8ab2 0x12a60058944892f 0x20d2283c11d1729))) (q (q (w 0x186c23a45278db6 0x42e1a5810a88eb 0x2fa2d9c61b1759 0x1f425440bf8a4a) (w 0x187c312897c8953 0x191e070884c8bc3 0x174c11b86db0bbd 0x407e8bda8ca3)) (q (w 0x107e00a841e8e07 0x222a3a2cb311891 0x19423b2c86d14c6 0x251a3b1c6170ec6) (w 0x1e523d1c6d51296 0xbf41d680d90086 0xdd414d835b06ae 0x1e7c3ba873714da))))) (q (q (q (q (w 0xbf600082670676 0xbf414d82d706ad 0x99c19d87750e6e 0xc1c394829a85fb) (w 0x16cc133861b1852 0x10c06c872c8e53 0xd6c2ef8375004a 0x1db451a87ff1356)) (q (w 0xc19d86db0ede 0x186c11b85d306da 0xd6a021c00104ce 0xcec39b82fd0036) (w 0x105a17ec36d0006 0x177400f8469096a 0xa7417e88070bbe 0x1b6c3bf87b30086))) (q (q (w 0x174c133861b0c02 0x195c11b833b0e52 0x1f42021c0010b66 0x105a28fc6f10a3e) (w 0x1bc625a87cf0f5e 0x10c378851f1809 0x177423484b505b2 0x1b6c17e88070bbe)) (q (w 0x195c3c3836d0006 0xa74020829b0b66 0x174c133861b0c02 0x8f41ad44698002) (w 0x9a4030829c8a3f 0x26ac3ee88c28de3 0x1474097853e8f2b 0x1e9e21b85530f4b)))) (q (q (q (w 0x1b6c1ad8c7b0bbd 0xdc2f4842c8f5b 0x47459b87590bd3 0x237403c840c8f63) (w 0x17ea3d9c6cd0056 0x1f462e985fb886e 0x2f9241ac13b02f9 0x1bcc367484d9302)) (q (w 0x5fc06c8c0690c3 0x14f206cc0010302 0x9ec15b486d825e 0x10dc29f487f80f2) (w 0x29443be8374910f 0x22ee50e852c913f 0x230e09f834306e9 0x8a446ac795106d))) (q (q (w 0x23662aa813b11af 0xd246fc2210331 0xdac1ea83d70b9a 0x29cc366811d0492) (w 0x165c29848e1872e 0x1274252840911c7 0x239e216853091cb 0x239a474c9931699)) (q (w 0x239e2dc849f0ac6 0x1ece08e87b311c9 0x21da471c42d11c5 0x128c47148eb840e) (w 0x1a542dc48e38936 0x1a56367871b0a46 0x1a52471c8e311cd 0xf5c47186c50d92)))))) (q (q (q (q (q (w 0xac2471cacf07aa 0x53441748e784ee 0x20bc08580be91db 0x42e08e8c4d1596) (w 0x141c1b283d70b99 0x474008834b0a4a 0xe5c470810b042e 0x2b3c1f8878e8a0f)) (q (w 0x24741fa493392ee 0x24cc1b28349128b 0x15c029810b12ee 0xe5c08e8079032a) (w 0x14e4708507105e 0x10b44db898f1289 0x1b341a487590a5e 0xe5c08e8ca906ca))) (q (q (w 0x1b2429086948217 0xb4432787b10d8a 0x6641078211131e 0xf4c1cb811d055a) (w 0x238408583610792 0xae407787b28a0f 0xf541eb88e1072e 0xaa40cc40ef8496)) (q (w 0x23405f469587e2 0x1a5412582b901de 0x2a1a077c11d072e 0x263c3d8c2d1061e) (w 0x141c34a80ef13be 0xf4c1cb811d0496 0x238408583c907ae 0x247447382d08a0f)))) (q (q (q (w 0xb0c47284a700f2 0xd9c34ac6cd0696 0xf5c1e483d50a0e 0xe5c08e810b07a6) (w 0xf5434a410b91c2 0xd9c1e983d70792 0x23841cb811d06d6 0x1a5620688e48a0f)) (q (w 0x149416184a70f61 0x23841eb83c90d2a 0xa9c15182430496 0xa940ca8057142e) (w 0x129e1cb811d0a0e 0xd946428b411715 0x6541078057094e 0xe5c08e82a50332))) (q (q (w 0x1e452c42a58a0e 0x1d642978409085a 0x4741b286cd0696 0x141c12588e1072e) (w 0x264c47144a7854a 0x23840ac8a590e3a 0x42c1eb836100a6 0x6540cc820f0496)) (q (w 0xa9425380ef055a 0x14e1cb811d0a0e 0x14c34a8a59017d 0xf5c1ea80ef055a) (w 0x141c12582a5094e 0x14e1cb811d11c2 0x3be42f82071139 0x3bc0fd820110b9))))) (q (q (q (q (w 0x184c32e8af481df 0x15342ab89548217 0x3c00a88328403 0xde2152c8750026) (w 0x254c05f42ad84fa 0x4d429e44a78226 0x1a560008aee8a0f 0x98a3d8c00110d5)) (q (w 0x439042638002 0x2600080088e43 0x1cba392c0010e49 0x4393472f8002) (w 0x1cb6000872c8e4f 0x1e023bfc0010efd 0x43bd47818002 0x1cae000872a8ef7))) (q (q (w 0x2d1239dc0010e75 0x43ad47b38002 0x1e1600087848eb7 0x41a435c001180d) (w 0x43bb41078002 0xb1e00082c68eef 0x2fba43ac0011751 0x463248e18002)) (q (w 0x6000824091c7 0x1ab2120c5630b71 0x1dac13848e589d2 0x1cb43bf48e78e5a) (w 0x259411b88f89267 0x25842798878928b 0x19ae25a866a9297 0x1b6c2e986510bba)))) (q (q (q (w 0x6e40ec4981846e 0x263e0068033005e 0x1a9e17782e50d4d 0x1c603887210e79) (w 0x540078013105d 0x1cbc24c473d92ee 0x158c272889692ef 0x28244f484c91076)) (q (w 0x8641fc499387ae 0xdd435e85fc936f 0x20dc3cf89cd9486 0x31f437049df9082) (w 0x27a611b835a93c3 0xe3c50188850676 0x12f424149ef9132 0xae401582b293f7))) (q (q (w 0xbd417981da940f 0x28661c6837a9423 0x17ca51bc6cd02b6 0xe14547425384a6) (w 0x4641c38b569483 0x299e08d853294c7 0xa42414a6b8846 0x2b1a539c4230a66)) (q (w 0x4ec1b94a8f84be 0x97c3094ac78676 0x2b56028845c95a7 0xa82577c62b0c19) (w 0x16c3054af5846e 0x56c1be4afd8c1a 0x1b845dc829e961b 0x65c07081989647)))))))) (q (q (q (q (q (q (q (w 0x2d161338a6c9673 0x2d96133813306ed 0x1c6a5b7c1fd02fd 0x236232ec65d0cc2) (w 0x99c14f466184ce 0x2e4607c886a91b3 0x2e561bc8c6106f5 0xde256bcad70bb9)) (q (w 0x2e6e1a38b8f18c2 0xd725d3cc1f00a5 0x88c2e74ba98aea 0x2ebe09d8794975b) (w 0x184c1c0842f154d 0x2ee628e87cc954f 0x14f25dec42b0be1 0xe3461b4bcd827e))) (q (q (w 0x53c086819497b3 0xd1c1c38b1097b7 0x2f9629087c89623 0x2f9e2c385210069) (w 0xb6e16d82df0bb9 0xb7e19e833f04c5 0x2c9a583c437160d 0xdfa593c441028a)) (q (w 0x1bc1504bef82b6 0x152461d819097f7 0x66e02d819a8323 0x2c1e3ee8a43160d) (w 0x117a3c0c7811051 0x290c2d94c0180b6 0x221e3ee8886980b 0x9be137872d0ed5)))) (q (q (q (w 0x64a3b5c22f06a9 0x1cc0cb4c07822e 0x2c6e2088b1a80e7 0x304e11b86db06ad) (w 0x238260bc5890a65 0xcc12b4c1f81f2 0x30961c18b9a9843 0x302e2ef8c0b0bb5)) (q (w 0xd5a613c0f912ed 0x1ed420c4c2b867a 0x30ce1318600985f 0x2b1227bcbfd09ed) (w 0x2b16292834f02ba 0x9a6134844103e1 0x2ff63bd82650e4d 0x30de09781390e5d))) (q (q (w 0x1da2620c38b07f5 0x2afa624c2710e76 0x11dc2f94abf8242 0x1b42394c4b88f6) (w 0x316e0a2872698af 0x17f2593c26d164d 0x184a630c303060e 0xbf414e4c658a8e)) (q (w 0x301a17ec2370ba6 0x110429f4c07842e 0x9ca29fcc370e5e 0x9ce14e82a105f6) (w 0xfaa63bc0690541 0xf5c5d24c818f42 0x83410d88ca974b 0x321e28784809907))))) (q (q (q (q (w 0xdfa644c07b1029 0x264c44d4c8b871a 0x2e3c49849939106 0x8e00d8022991b) (w 0x1dea139c76904e5 0x1a0c5bf4317862e 0xe340c94c8f8c56 0xc5e18c83169927)) (q (w 0x2e1a615c3bf1855 0x19b41af83bb0ed6 0xcf413185fc8ed7 0xf041aa4b87867e) (w 0x1a0c5774c9d8462 0x99c3014aef8baa 0x327e1c683788c07 0x2052650c157105d))) (q (q (w 0x1b0c2f54ca382ae 0x329e31585ea994b 0x1cbc013801f0539 0x2bbc48a4ca99186) (w 0x19ec12b4cab9226 0x329e2ea8ca68cf7 0x293a168c65d05a1 0x19745434a4f8cba)) (q (w 0xf4632e83d0950f 0x2c02567c65d159d 0x197453c4b018cba 0x125e32e849694f3) (w 0xf3a5bcc65d16f1 0x197457243cf8cba 0x3e32e800e95cb 0x4a196c65d0659)))) (q (q (q (w 0x197400a40138cba 0x24f632e893c802b 0x10fa263c65d098d 0x197434d443f8cba) (w 0x2a3632e8a8c8d37 0x2e725a6c65d1699 0x19745874b9d8cba 0x69e32e81a6961f)) (q (w 0x24725cfc65d173d 0x19744a1491d8cba 0x107e32e841e9287 0x2a423ebc65d0fad) (w 0x19740714a918cba 0x197638e899081c7 0x2052650c14d1941 0xc5414d4cad8296))) (q (q (w 0x85443e4cb1845e 0x2e524f3c9e7111e 0x22ba5a7c347169e 0x20c2659c2170442) (w 0x544114cb5801e 0x5440a4cb7801e 0x13e44a1800f1973 0x4c41244f98a06)) (q (w 0x3102281c00f002a 0x193c30449438666 0x85444e4609811a 0x32d265ecc83115e) (w 0x17b265fc0150026 0x330632182470ce2 0x2472663c91d07e5 0x543f64cc9879a)))))) (q (q (q (q (q (w 0x24741fd47ed801e 0x33361fb83cd1997 0x177250fc3d7143d 0x19246274ccf8ba6) (w 0x3c0098cb8989f 0x28be0468a2e9973 0x31d2668c5d30bbd 0xf2c6654cd38c9e)) (q (w 0x4d44dc4ccb87ee 0x335e1d08ccc99ab 0x17fa66cc2151181 0x310266dc13503ee) (w 0x323448d4c419992 0x20ec27285b89993 0x337e327848699bb 0x3c00a8013002d))) (q (q (w 0x313e1258c4e99c3 0x1cf2671c6ef0f95 0x1aaa672c5af0b6e 0x24c2673c50f0c9e) (w 0xd3c4024ca39946 0x1fb600987ec99d3 0x24d265bc013196d 0x9c2675c8050d96)) (q (w 0x6ac66342718606 0x2ba0eac1d5198f 0x7441f984cb0662 0x24920e8ccc703aa) (w 0x24dc67341d599b2 0xfda663c3330c9e 0xaea620c2151882 0x92c4228649123a)))) (q (q (q (w 0xae4321825c99b3 0x18dc6754ced8562 0x32963368ca499d7 0xaca677cc2d0c86) (w 0xfe2678ca0704ba 0x5744a74cf3951a 0x1c3074cf582c6 0x33de48f8998800f)) (q (w 0x2b3a665c21b1995 0xae25ffc34717fe 0x91c5504ad595aa 0x52c0a8894e9543) (w 0x47c51181d08297 0x1a1c306411f87aa 0x288e6348c7883a3 0x23d2634c13b02f5))) (q (q (w 0x1a343544cf98b4e 0x33ee2d788f48d1b 0x253a67ec20910ed 0x1e440a4cff809e) (w 0x16c1464d018106 0xd2412182d09a07 0x1022682c36506d6 0x11ca627cc4f12a6)) (q (w 0xc7c5a34d078f8a 0x10742f9431f8d16 0x169447a4d098cde 0x16dc67d4d0b8b36) (w 0x34363458a8699f7 0x2b52687cb0107b2 0xd344d984e3123a 0x201613e880519d6))))) (q (q (q (q (w 0x11820a8c1511959 0x26ce243848b09b6 0x205256ac78d02f5 0x18ea0aec15d02c6) (w 0xc0c163463b8c62 0xdfa656c375058f 0x29ec5ac4ceb8716 0x28bc52786089a23)) (q (w 0x14242e746098a1e 0x293e28286ac945f 0xff2665c38b1995 0x198c4724d139602) (w 0x110421e897691cb 0x345e13689329a2b 0x184a68cc20f1999 0x50c4974d1b88ba))) (q (q (w 0x1d240bd4d1d91a2 0x16bc2db8cb69a3f 0x348e52184689a43 0x25f2537ca6f0a79) (w 0x348a692c6330c7e 0x177440387fd0eea 0x348e19d85d3046e 0x2a2a34ec69d03d1)) (q (w 0x2a0c5ca4a8b8412 0x32743d84a8386f2 0xe641c789069a4f 0xd5415e85269a53) (w 0x191632286e2857b 0x22f2695c78d02f9 0x1a143554d2d842a 0x34c62b188f49a5f)))) (q (q (q (w 0x2de450489d90992 0x34ce41d823f0d22 0x19ee2f5867b0bdd 0x109621282550bdd) (w 0x171269ac0570c1d 0x13ec3564d3789e6 0x1bd4546841d083e 0x25c220fc5ed0bd6)) (q (w 0xae269cc8fb0c4a 0x1b0c20f4d3b923a 0x107e3368b3502be 0x33764ec856319b9) (w 0xf345bc8a8d1449 0x18542f0866d166a 0x34f647f8a258de6 0x34fe463841f1199))) (q (q (w 0x2d8e107815316c5 0x2342057c32d015d 0x190420f4d41826a 0x1abc1278374883f) (w 0x2d7c5cd424f8d66 0x31025afc383068e 0x1340484b9b8716 0xfe2503ca071883)) (q (w 0x4c3fc4d4383ea 0x7526a2c015001e 0x33c20eac13b026a 0xd52678c38b04ea) (w 0x57c5464d478f1a 0xb4454881d082bf 0x2a4627d8d2e83a3 0x257a697c67505a1))))))) (q (q (q (q (q (q (w 0x2bb26a4c6330c6a 0x186c6674325864a 0x2432667c80315db 0x1a246984d4b835a) (w 0x282438a86731076 0x1a5c41d4d318de6 0xcfc19e8c328d2f 0x16543884c338d7a)) (q (w 0x16dc6a245958cf2 0x1840bf4d4d8b5e 0x35462d785029a9f 0x17c26a9c2830701) (w 0x1a445844d5585d6 0x355e05284ce9613 0x6e26acc23106ad 0xc4468d41b98ade))) (q (q (w 0x2ca060c0c30182 0xd1c53140b38062 0x15be3208d088187 0x194243fc39110fd) (w 0xe5c5d346518c36 0x287e1ca8a1e94c7 0x326a2b8c6d50ae1 0xb643bb4ba78c6a)) (q (w 0x1d8e36987628eef 0x147a283c51b0a0d 0x155441a451f8db6 0x236630f88d89a13) (w 0x2ffa68dc6d508fd 0xe5466c4bff872a 0x356e10d8b0e99b3 0x333268cc3a11a31)))) (q (q (q (w 0xe0c5a74d5d8716 0x47e1ca811e969f 0x30268ac4031a29 0x1b6c4f740c1861a) (w 0x260630d898093df 0x348a6afc0ff19b5 0x18dc4024d238c36 0x11a611b8468900b)) (q (w 0x1f42471c55311c5 0xe345ce47d18c32 0x47e106811e9ac3 0x348a6afc5551abd) (w 0xf746874d238db6 0x20d603788349a1f 0x358e2db85af112d 0x34ba6b2c25f160d))) (q (q (w 0x1c5e38a87170dee 0x333c3c843d187a2 0x290c3918468999f 0xdd429b86029a5f) (w 0x359e13387991016 0x33e26b4c6c70701 0x19044fe4cf98b3a 0x35b63be86009ad7)) (q (w 0xd6a6b7c7390e91 0x1af45514d71846a 0x33da511c13b1446 0x32d21c3c3870186) (w 0x16942cd893d002a 0x32d642888f6927b 0x178447e861711fd 0x32d431188fc99ef))))) (q (q (q (q (w 0x1b2c1bd485190a2 0x244c30b8914996b 0x282e50589729ae7 0x35d644886171125) (w 0x35de311861712b5 0x35dc4ac861d12f9 0x54007840e9aef 0xd340e84d798026)) (q (w 0x74613e83790d96 0x8dc51a87ff0579 0x35ee4dd817a857b 0xcfc0978ad506b5) (w 0x14740978d7a9afb 0x26764ce817a825f 0x35fe2c0858f0fd9 0x28c608885251461))) (q (q (w 0x14ca509c2bd1425 0x10ac55b8d818066 0x1bcc4a089c69b07 0x361619c83809283) (w 0x361e04f812103b5 0x36262ea862f14c1 0x1d326c5c2831ad1 0x341c3a7474d8b02)) (q (w 0x16042c78ce09a0f 0x103c20589349b1b 0x363e262852a926b 0x36461de83c10efd) (w 0x253a6c9c4bb0859 0x1b6c4f44d958222 0xdd40238a5693d3 0x1a4c3094d97828a)))) (q (q (q (w 0x2dce2aa8b728d27 0x109c00980150811 0x10342984d998856 0x4c007843f002a) (w 0x366e2088842887f 0x36760318439133d 0x9ca6cfc21b07ed 0x4e46a742738e4a)) (q (w 0x367609c8d9c9a9f 0x367a000c2310001 0x4ec5574d9f87ba 0x126c24f85b8955f) (w 0x2f3628e8bcc9b43 0x33a61c8814d19d1 0x368e086811b105d 0x1f225eec14517b9))) (q (q (w 0x546d2c40d0812 0xb142848013001e 0x161c50a85cf020a 0x210c1ae83549b4f) (w 0x1c5437b8cf286bb 0x3ec081872c9b53 0x36b621687c89b57 0x304a6c8cdab1b21)) (q (w 0x15346994dab8676 0x1b9c1d2888a9a67 0x153c69989eb1b5f 0x148c2964d338a96) (w 0x19cc15d88f50316 0x29ac4a089c704ba 0x193c05c874d13c6 0x333c6094db1811a)))))) (q (q (q (q (q (w 0x260c33186db046e 0x2b5a667c9e3138e 0x1b6c30d85d3046e 0xc54331866d1306) (w 0x36ce34480b90d46 0x240c1998db11999 0x1a02666c8991406 0x28d45218d670e52)) (q (w 0x260c11b8c130f16 0x13446d986150c82 0x333c2c0874d0346 0x1ca649782670676) (w 0x260c4c08a450085 0xeec1e083bd083e 0x22dc37f892f0e52 0xe3434d441f98c6))) (q (q (w 0x1edc666841f0e53 0x1c7c42a88530fa6 0x153c44c83510dfe 0x15344c4854b12be) (w 0x280c373441f9a66 0x1f4e52180428f6f 0x107c6d781ad083d 0x34c220fc54b0a9e)) (q (w 0x1234662485387ae 0x123633684210c82 0x1534429c8531231 0x32644c94981883e) (w 0x6b44454a458dfe 0x107c5228980999b 0x40c28f441f8a9e 0xd5419f886a9303)))) (q (q (q (w 0x28241dd8357148b 0xf841348663096a 0x210439b8763046e 0x187c37088371486) (w 0x148c2954ccf8daa 0x99c3ca4d338b02 0xdd41e082c69acf 0x28d44d58571158e)) (q (w 0xcec0bd874b0e92 0x11a2163c0ff0276 0x1c8c40689e90206 0xcec3cc879b146a) (w 0x1e443918ca89b5f 0x1c94081851f0f5a 0x174c6d78bdd1186 0x99c19d82370c36))) (q (q (w 0x34c60718d309187 0xeec2fb89a31a7d 0x26ac3ee857106ea 0x185430b861d146a) (w 0x5ec2ff874b0e92 0xcec36a80ff040a 0x17fa69fc36d155e 0x198c30b83e106a6)) (q (w 0xeec59a8a091162 0x15c26d8c6d50de6 0x36326d9c17b0f1a 0x278c33686430926) (w 0xf9c11d88e08927 0x290c4cb835718c2 0x210441b879f0e6e 0x22c430b85d3128e))))) (q (q (q (q (w 0x36cc08080f90926 0x22d444e81ff1b62 0xc19d86d51a7e 0xccc1b68aaf18c6) (w 0x365c1f48c48916b 0x265c3ca83c1077a 0x1d246d989ab0fba 0x22cc0fd8cd501fe)) (q (w 0x2abc19d8987119e 0x22d44504c4986da 0x22d66318c491a7e 0x22744a38c7d0b7d) (w 0xcec69f861f04ce 0x233c6af88b29893 0x1b5445a8c49144a 0x119444548b598c6))) (q (q (w 0x193c2ed85410b8a 0x1aac3ff87dd0fee 0x137441c8837107e 0x225c37085d30d12) (w 0x16046ba88910cc6 0x276459a8a090aea 0xccc4498bc50de6 0x15042fb894688cb)) (q (w 0x28d43ee87951072 0x38c2324a258f16 0x235437044658daa 0x220446ac61f04ce) (w 0x21f40fd814308ca 0x1b5445a889310f6 0x185c4bf446598c6 0xb1c1dd8987166a)))) (q (q (q (w 0x3fc10285ff1b66 0x1a02163c13b0daa 0x22ac67087d109a2 0xad4413864f058a) (w 0x3e402e822f0e5a 0x17fc0bf83570202 0xc36a8bc51b62 0x2c9c39b875306da)) (q (w 0x20dc5218c610fba 0xdd412f85d3158e 0x185c4a388410f3e 0x318c19984931162) (w 0x1e3a413c33b0276 0xfe442e8b79017a 0x97c41381f50412 0x251c420879f06ea))) (q (q (w 0xccc24988b10c2e 0x124e09d8c630676 0x187c1338639128d 0x124c45046398676) (w 0x4ec16388b30c72 0x358c0ee8c630de6 0x1a6a163cbc508ca 0x2da43ad44658742)) (q (w 0x17e428d890111fa 0x99c13585c5087a 0x1e543fb85410a7a 0x20dc41f87ff0fba) (w 0x33dc33186e11072 0x276459a8a090aea 0x1bcc1dd83c1077a 0x124e1b680030daa))))))))) (q (q (q (q (q (q (q (q (w 0x23dc11d848d11f9 0x1cb421b89010efe 0x1504133826b07ce 0x290c3ca89c5164e) (w 0x210441b879f0fba 0xdb400186d50dc2 0x123467b45f98286 0x3ec08185f90e8a)) (q (w 0x124c2b8835701ea 0x7ec0a18a2508ca 0x2332249c33b0daa 0xf041de8b350086) (w 0x2c1c46345f98776 0x15c446680f5091a 0x1cdc52185f91826 0x99c3708841106e))) (q (q (w 0x124c23288bd0c3e 0x124e19d86d50de6 0x364459a89e912f9 0x22fcc9870776) (w 0x304c2b883570206 0x2f3413083e70bf2 0x1f743ca89c517ba 0x210441b879f0e6e)) (q (w 0x119447f8d3d0dc2 0x124c4c38b89119e 0xc19d86d50de6 0x2354450400186da) (w 0x22cc44e814308ca 0x663186d50002 0x16dc5e285af0fd9 0x2cd42c0884c8207)))) (q (q (q (w 0x11965e286f313b2 0x16bc6a6848d1099 0x11941dd857101ea 0x1cdc2db8bc5199e) (w 0x1b5430f86e11082 0x99c3708837160e 0x40c6a886d50c3e 0x42db8bc51a32)) (q (w 0x38c66e4001858e 0xf82163c5bb0a6a 0x17e63318493846e 0x1ca4206812703c5) (w 0x32dc009800f002a 0x2f1407189d90b02 0xd4416385b718c6 0x138422e40018002))) (q (q (w 0x34c44fb800083c7 0xe841fa4001883e 0x1ac41ac47298666 0x28d43ee853d137a) (w 0x1e3e0bd874b0e92 0x209e2c9820d1b51 0x359a426c6cd06f1 0xe34608489d8286)) (q (w 0x22d61338b069163 0x50c46acb29128d 0x2da609d8638944b 0xfd25c4c89d106d) (w 0x2522624c333072a 0x210441b879f0fba 0x16bc65f49498dc2 0x1712667c5b707ae))))) (q (q (q (q (w 0x294465487b517c6 0x290c3fb85db164e 0x1e7c3ba87ff0fba 0x20e441b883f0472) (w 0x99c11483e11082 0x185c369836d0006 0x2d7c41145db8ba6 0x81c50f81030bb6)) (q (w 0x140c65f8015001e 0x363433182a50026 0x1e0c23285750b02 0x16dc66789d91412) (w 0x40e6318bc513ee 0x81e12789df0dc1 0x40a127c13b1515 0x40e1638001083e))) (q (q (w 0xa9643b806b12bd 0x6081800110a5 0x2f82081c34d10c1 0x4ec43e441f801a) (w 0x1ba447745db8286 0x35fc4618d2090a7 0x276423283a3071e 0x140c65f80e30d36)) (q (w 0x21642d78ce10362 0x318c38f85b710aa 0x2f1436e86ff13ee 0x14c20d8c2c70002) (w 0x3c009840d024e 0xb1e33c8d99002a 0x1c4401a8be10a55 0x1cdc01189e888cb)))) (q (q (q (w 0x348c57688070eea 0xcec36d861b046e 0x4a44e4485584ce 0x21661bc837b04be) (w 0x21863a487dd1379 0x27a2461c63f0dc5 0x272607f820515aa 0x22124efcd070301)) (q (w 0x200455e4ad5873e 0x351c0c0480194a2 0x3252654c0ff16bf 0x1e5468f4c958b26) (w 0x28e651c8472999f 0x30b467786f51b31 0xdd435d8d6c99bb 0x288c35f8cef9546))) (q (q (w 0x341e26285329447 0x60d88b050001 0x1cf20d8c0e313b1 0x6c42c38581047e) (w 0x540934d19978a 0x34861108da69a3f 0x255a000c0011a31 0x3c68f4d198aa2)) (q (w 0x4141628509087e 0xf741f78a150b9e 0xd52162cd210b0e 0x308429843ef98f6) (w 0x2a343464c218be2 0x26921e6c3cd16f2 0x155466d468d823a 0x8e420a85de934b)))))) (q (q (q (q (q (w 0x2de438b4c7b8c4e 0x16042c7873c8e2f 0x24742c582d099b7 0x19b436186f71542) (w 0x3fc2b8458b8c86 0x2bcc6208cec8def 0x33c413a8a3b0c9e 0xccc1c58b9b173e)) (q (w 0x15444454aa18592 0xd46d64b9b8aaa 0x162c66e4c418b0e 0x8fc66d458b985a) (w 0x2e0435d85fa99bb 0x288e09d8a2299e3 0x288a68fcda30a59 0x2da2690c267086e))) (q (q (w 0x3840934b698aaa 0x43e08781d89a47 0x6c2558cab11069 0x326456a4cdd99ba) (w 0x19cc3628c409a7b 0x161c1628b2d0e2a 0xb1c07887c8858b 0x1032078c5871b32)) (q (w 0x2afc36285950026 0x366407887c91462 0xe2c1fa40f18b0e 0x165619980e3058f) (w 0x1f2631085531a41 0xbf2518c13b1651 0x182217ec77504ce 0x153468c46098442)))) (q (q (q (w 0x31062db8d509653 0x1f5611b87d505f9 0x224a413c3dd104d 0x2a4268cc8b3040a) (w 0x106c39e4a918c6a 0x34fe1028c689a43 0x14ea6a3c20f07f1 0x2d8a201c403080a)) (q (w 0xe341fd4405871a 0x29144214b63843a 0x30da421c2371826 0x1945d54a4580ca) (w 0x30de0328aba9757 0x261a6a6c86b13d1 0x242c0ca4d5193ee 0x4fc62d4d638a66))) (q (q (w 0x195c3e8898698b7 0x1de41828bf08caf 0x195e32b87d114a2 0x11cc236801f0831) (w 0x1f4621b8a308ef3 0x35b608080f90e5d 0x121208fc123023d 0x17ea6bac6490842)) (q (w 0x17dc2a04d8d8cfe 0x10322fbc7dd0f2a 0x18744864d97801e 0x5d469d4da7922a) (w 0x299621b8a649b53 0x349a610cd551841 0x46c3024d2781fe 0x122c02884809aab))))) (q (q (q (q (w 0x36c60b183809b5b 0x31a26d9ca771461 0x3fc2ff4c698aaa 0x13ec282800e9b6b) (w 0xc6e033831a9b6f 0x36e609c84410a81 0x9ba28ec51d10d9 0x162a137c4370f4e)) (q (w 0x1494079458b8b0e 0x21b60fb817e81e7 0xcc45554dbb826a 0x2aae1428db08663) (w 0x9f46d8c38515e1 0x2ef612a8bbc9b7b 0x36fe4bc854b12bd 0x37064f48d911825))) (q (q (w 0x9be3ee8a4304dd 0xf7c30582cd05a1 0x1c6c36186f90df6 0x25d2166c6831872) (w 0x35444c885a10e3a 0xe7c4954d5192d2 0x2d5e0928b569b87 0x35466e18d511319)) (q (w 0x370e2ad839f1319 0x1fac6e2c08503dd 0x24aa6e3c37b069e 0x14842578dc7071a) (w 0xe4c4c6855712ba 0x25a46e1889502b6 0x16844ba43939256 0xe4e4b483931b87)))) (q (q (q (w 0x16844ba869b0cb9 0x1a5c5044dc792d2 0x26321e7cab9079e 0x263234bcdc70dce) (w 0x24ac34b838f0cba 0x2cd4249897e8cbb 0xe2c07189171202 0x263432e86f30706)) (q (w 0x35444958655071e 0x25a46e186970726 0x124e3428b7e8727 0x2ff2151c2a307e9) (w 0x3554295465d84c2 0x12e404e46858a66 0x135435d853a813b 0x197443a83748d2f))) (q (q (w 0x21d619d80f90202 0xfdc5ba83c91519 0x29fe53f870c92ff 0x28ea55cc1330bfd) (w 0x1b546af4a3b8716 0x287c550871696eb 0x57c1fa47178b0e 0x2e92550c38307ae)) (q (w 0x2a861c18aa10b0e 0x2dfe1a7816106f5 0x1dbc0bb8c110539 0x3fc10182bd0e96) (w 0x25b445682bd8c4a 0x161c1cf80691b3e 0x23e44378965128a 0x45bf890f111a))))))) (q (q (q (q (q (q (w 0x2dda5d2cb9f1542 0x2dde2908be7024e 0x22b44a280690579 0x23e4437896512da) (w 0x367c5bb890f111a 0x2e7c5d28587073e 0x102215ecaa10002 0xe7425781a715ee)) (q (w 0x14845f28be7058a 0x19cc22341a78b36 0x161c2cd823f138e 0xbec15041a7834e) (w 0xbee11b806f157a 0x455081a70579 0x3c62cf80f0834f 0x2cb436186c51841))) (q (q (w 0x366422386790e22 0x69c2c380f1047e 0x3c6000859b1542 0x1c5c07841a78b16) (w 0x2dfc5bb41a7834e 0xe2c0d38a1f1996 0x1ac51440f181e2 0xaf63368964834f)) (q (w 0x35822c5c06916dd 0x29b2078c0f10442 0x27841bb467998fa 0x5ae005816a8e23) (w 0x1c5e0b481610811 0x5ea37bc3c50ded 0x288a4f0c17f0036 0x352220c26d0882)))) (q (q (q (w 0x15942cb4a238446 0x24622b2c5330a5e 0x16c5774aa1874a 0xf0c6ac4af7991e) (w 0x2dde3668758965b 0x2cfe12a8b3f156d 0xb4453d83b10c0d 0x317c1fd83f705ce)) (q (w 0x181e1a68a8c85cf 0x1fc25bfc32f07f5 0x154c4cf4b9f960e 0x4a44cc4ba5886e) (w 0x250e10a894297cf 0xadc43f80831269 0x21fe674839104fa 0x24d61ca8acf1a09))) (q (q (w 0x2ff62d885ab197d 0x3112608c001121d 0x11b2610c52102b6 0x317e26a846d8866) (w 0x1b8263ec0f50175 0x16145894ce98c3e 0x34163da84169627 0x28d43ff8adb0a3d)) (q (w 0x1e4256dc23d0db6 0x34be19d878b1a5e 0x29023f4c5890fd1 0xd1c5ff83790546) (w 0x162429542a3872a 0x26642d4816c9483 0x354600089949333 0xe161c2827b0561))))) (q (q (q (q (w 0x11fa5d6c5151759 0x226a23fc88b1736 0x11fe000847f0da2 0x2dc26aac11b0a5d) (w 0x1c925b8c3470706 0x17a42974d5981f2 0x18c13745e98eb2 0x1dc4150426f80ce)) (q (w 0x367e218899e9abf 0x2b5a22ac4550925 0x2aca249c2670ba6 0xcec5584ad784ce) (w 0x360601b8d809563 0x2b9a6e1c4210c09 0x19bc2f54ae7871e 0xc845804dc78c7e))) (q (q (w 0x370e6e18cc49b93 0x372e133843719dd 0x18c1368d6f02fd 0x34fe2a78d3e9adf) (w 0xb426e6c3e911cd 0x36626e7c37b069a 0x14842a4856309c2 0x1d5603787549ba3)) (q (w 0x2af269acd35050d 0x3a3b8c06f0ee2 0x28a26e9c5910b06 0x251a6eac06f0aba) (w 0x174c3d64dd78aba 0x376e2c28a2e9bb3 0x377607f83c506a9 0x19725d9c5251765)))) (q (q (q (w 0x1dc2424ddf877e 0x10845d9448588a6 0x121628984849bc3 0x1c826f1c5250a5d) (w 0x105c3d5872b068a 0x1cae3148bfa868b 0xdd25fdccad06e5 0x32b619d82671b5e)) (q (w 0x37620dec38d0379 0x15645f44dd9846e 0xe5419982b297d3 0x35562118d549bcb) (w 0x29226f3c5830a59 0x186c2e9865104ce 0x292420a8d2e9493 0x305a6f4c33b1826))) (q (q (w 0x3942054c17822e 0x19dc5274deb8066 0x19bc32186ac949f 0x29962a98a649bdb) (w 0x220c102855b1451 0x128c2cb4def9232 0x109c0e544a38936 0x37c62c28cbe8397)) (q (w 0x14aa4fdc46113f5 0x16ac6cc8cbf0b1e 0x37ce290891b047e 0x32fc1ce858f08c9) (w 0x14846f9823f0b56 0x3044232c91b0de6 0x30143a44df39236 0x30161d1817b11de)))))) (q (q (q (q (q (w 0x32fa6fac00b024d 0x20c26fbc4fd0a12 0x37da6fcc16902c2 0x37c26fdc5cf0b32) (w 0x37ec2bf8dfb0b3e 0x17143e18b4a9be3 0x37ee37389188f87 0x19726fecb0107f1)) (q (w 0x1f246a54dff8682 0x34a448787f5122a 0xe8c47783a51106 0x16ca700c9191bf6) (w 0x2ff22d9ca4316b2 0x1a0c61c863315be 0x352e2ac8d4a8c67 0x123c21d80270e59))) (q (q (w 0xb543c286010efe 0x1d5414f86bd0686 0x290c39187c506ea 0x1d3c1f383e91356) (w 0x2fa431087890e92 0x99c0d6890d00de 0x245448b89090266 0x16d445f81ff0c66)) (q (w 0x38042d089111a96 0x181c1fa40279232 0x9c69486e6891f 0x9e48c88531232) (w 0x85c375869d07f5 0x246401388831542 0x214e10b83fa804f 0x2ff24f6c13313d9)))) (q (q (q (w 0x1e02550c5210eb2 0x1bb41a08681078e 0x290c2d983750f0e 0x174c60283071356) (w 0x2fa448987890e92 0x185431f80f500de 0x1b8c55089ed121a 0x15f429a8917035a)) (q (w 0x9c45182051be6 0x24441d288831a96 0xe8c47782670b42 0x37ec6948633122a) (w 0x177a013ce011232 0x3d45ae43c78526 0xf643438a868b67 0xc8c58046339602))) (q (q (w 0x1e06540820d07ee 0x27b61fd8dc907ed 0x1b82540c5051879 0x2a86608891b0da2) (w 0x57e1918b7902bd 0x2d764888a3d1be1 0x2ff6072856d0d9d 0x159c6e880eb0d9d)) (q (w 0x14845fe852d0a5e 0x19bc65340eb8baa 0x117261ecd99180b 0x2e5c694cc8f15ee) (w 0x1c744884b979b4e 0x37263388ca69a97 0x26da621c0851885 0x18ac22a49b7866e))))) (q (q (q (q (w 0x374622d854888ab 0xdf61a7816106f9 0x35d603e844d1ae9 0x28f258bc11b162d) (w 0x1c742324df18e3a 0x37d25aec02716ba 0x8241da4df58022 0x37ee05b80d2876b)) (q (w 0xc841968b0103ad 0xc860378c3483af 0x220c2ad85a11221 0x6b448c4e0196ba) (w 0x15740134e019c02 0x2d744418e01121a 0x35660808d5896bb 0x1a5a700c15513a9))) (q (q (w 0x11ec61d469789a6 0x288a23dcbb50a92 0x2b240f94c3b865a 0x2b261a681ab0702) (w 0x243c44680ff1159 0x195e2fa86569c07 0x1c9a00fc01f082d 0x296a095c12b0262)) (q (w 0x29ec36744178a52 0xb3c2ea83470a4a 0x44c1b445298596 0xb4412885ed05e6) (w 0x14a41a385d50506 0xd1c070838094b7 0xbcc1b44a5b94b6 0xb422f6c2510bda)))) (q (q (q (w 0x14a452d85ed1612 0x1022294c3470baa 0x102c12a85ef156e 0x1754306860b050a) (w 0x182a294c6830a52 0x25522f6c40b0d06 0x2dcc4b68b9b0aba 0x14a631585288c17)) (q (w 0x1a3a52dcd990bd5 0x37d2142c28508b2 0x148c297852b0b06 0x15fc2c287ec88b3) (w 0x2ade2108dc88d1f 0x2c2620d85050915 0x1e7c020803f1569 0xfe41b87dd1082))) (q (q (w 0x1c9a46dc0ff11b5 0x14b255acbab1a9e 0x1f044eb4bab8b22 0x9c41ba47c183e2) (w 0x117c2a44dc986e6 0x15fc2c288f49c0b 0x336e2c38cda9c0f 0x33926dfcb291b7d)) (q (w 0xb8404e4ce58b52 0xb860b8860a813b 0x2a02305c125167d 0x18d42424a818c82) (w 0x2cb636c8b2c890b 0x6f2532c62114c9 0x15641da41bd82ae 0x93e2a7824e876b)))))))) (q (q (q (q (q (q (q (w 0x1d52234c33b08d1 0x186c6ec47558c42 0x75e10c81d6967f 0x35f2201c4030f65) (w 0x1b546da47b381f2 0x333e09d8cce9afb 0x124a6cfc5591b3d 0x18846e544938c36)) (q (w 0x6465da81909b6b 0xbf23eac61b0fa9 0x10041a242fd8c36 0x4de09b8d6e868b) (w 0x210a137c06f04dd 0x18744c54401946a 0x185c4c2484392c2 0x10746024d6f9316))) (q (q (w 0x19c41958c74980b 0x261431289048657 0x29365268a789b97 0x37664b086291209) (w 0x102c2068a471045 0x25c43288972948f 0x382e16a85dc9c13 0x383619d86d906b1)) (q (w 0x273a14dcc230535 0x20ba4e7c6d9078a 0x1792611c14f02b2 0x4ec29e45e58222) (w 0x330666082d09c1f 0x3302708c1690701 0xf1a660c6cb069a 0x1aec06e837510d6)))) (q (q (q (w 0x18409d8e0f0d7e 0x448240dd80de 0x1be46028cb8878f 0x384e64c889a9c1f) (w 0x26124b5c96b0f25 0x37ca70ac2371186 0x1ba44824df3960a 0x2bd63138af49c2f)) (q (w 0x234a70cc5a112dd 0x38760998e1b8b46 0x1e6c3918e150ea9 0x246c19d8e1d06ea) (w 0x226c3e4896f160a 0x385670b82671932 0x28d44f4810108d1 0x1e6c40687230f32))) (q (q (w 0xcec70ec3750f37 0x226c32289851be6 0x258470b82671932 0x386c4b746459c2a) (w 0x226c322813b0266 0x27ac4c546459932 0x148c21f49eb8c8a 0x41429685330976)) (q (w 0x22e410d85890b9e 0x2ac221fc0f501fe 0x10fc70c8ab18aa6 0x37cc4c282370db6) (w 0x2584322898b0382 0x326444d8e1713d6 0xb7628a82dc8383 0x7060e0839f1261))))) (q (q (q (q (w 0x26a221fc42b15b1 0x210441b879f1486 0x15744e589608c8b 0x99c3228ce89353) (w 0x15fc63749eb8c3e 0x14460e4df38a46 0x1b8270ac5f51152 0x2e4c6b78e179462)) (q (w 0x15542fa842f1c2a 0x38564b781c1132a 0x32e270fc59b09f1 0x120420d8a4d09ca) (w 0x166c33089050c9e 0x7044ca89851c3e 0x13e4320848089cb 0x385427284211be6))) (q (q (w 0x1acc53744e592de 0x247415944f98d62 0x92c3248de494df 0x97c13389051bcb) (w 0x1b545c9891b09f2 0x92c4228a6e9c2b 0x82443c4a6f872a 0x174045817f1c3f)) (q (w 0x246c6ac89a69c43 0x278410288b9023e 0xfac3d089510e4a 0x4ec4a443eb91a6) (w 0x2e4c125891a8f43 0x63c4c249498daa 0x13c42e28575025a 0x278407a80711a2a)))) (q (q (q (w 0x7fc4b085ff186a 0xfac28c851b086e 0x26445e6853d14ae 0x2414220813b12a2) (w 0x1ffc420873704d6 0x1fdc41b87dd1072 0x29ba096c6e1107e 0x1b545c9891b0c86)) (q (w 0x17743358cd087d7 0xac412589850ba6 0x30d4381805d1032 0x47c45c82051a7e) (w 0x234c534891b072a 0xeb439b87ff123a 0x20e41d582bf07ce 0xfac370812d1082))) (q (q (w 0x110409d895104be 0x2ebc41b412d920a 0x13e41d6c6e1057f 0x1c42096c13b025a) (w 0x1e8227cc13b09f2 0x4b427c825f07d6 0x1ac429e412d920a 0x16a446944f98276)) (q (w 0x1c461028d7c8cd7 0x129e04684a71a01 0x1e86094813b1991 0x21e2126c24d0575) (w 0x8cc2494819849e 0x32260428c888927 0x237a664c6b118a9 0xe6e1cd8053094e)))))) (q (q (q (q (q (w 0x2e0c39986871315 0xdfc4b083131262 0x1534027807b0096 0x20540548092894f) (w 0x2d5c57f83f1094e 0x25ec48288dd06ca 0x83c10e81951666 0x252c3e144a78326)) (q (w 0x15d403d89611bb2 0x2cdc4ed88150822 0x129c366834b162e 0x6540fa821d10f2) (w 0x25ec2a689050326 0x2652253c39b1666 0x129e25387338422 0x1b34599c5cd13b5))) (q (q (w 0x118258ec221163a 0x120c24580590c6a 0x1594299849b097a 0x2ccc366836716d6) (w 0x61429a8b1d07a6 0x2c76110839b094e 0x1fc45a58b1b0b89 0x2c6e3f087dd0f8a)) (q (w 0x276c20885750f85 0x2c6c29e8519166e 0x2c744b08dd91296 0x25ec43c87330a9a) (w 0x24140fa8221043a 0x23a425381290736 0xf601e803e8e67 0x1b545348d91134d)))) (q (q (q (w 0x20546f08256807f 0x121455b8d890102 0x262c6ec8dcb0842 0x31fa242c9050c3e) (w 0x314c40a85670696 0x10842ea8425143a 0x121424547c38a46 0x144c6e586150842)) (q (w 0xcc66244859bb2 0x114c65c88150a46 0x3224245848709f6 0x30142108d890152) (w 0x1a64707871a9637 0x262c2108ca709f6 0x372c6ec89050c3e 0x26842d788d28d33))) (q (q (w 0x326c6478cb9085e 0x21e40348c050baa 0x262c58d889b090a 0x372c6ec89050c3e) (w 0x148c63f44858c2a 0xb4465c834d0dfa 0x2adc2ea83df174e 0x6dc65c43df980a)) (q (w 0x1a64242897b1be6 0x372c30a8421180a 0x241430f898b1bb2 0x18b41ef8d34836f) (w 0x6dc4b7844f0baa 0x372c6ec861f1316 0x63a0dbc9050c2a 0x1c4401988b90b06))))) (q (q (q (q (w 0x25ec3e1891b04ae 0x155409d8df30a46 0x301444d89311972 0x362455b8b1b07be) (w 0x113c225845312de 0x2efa0c7c1b7191e 0x53c40a43df95fe 0x15fc4ed448582b2)) (q (w 0xe6c62846998a46 0x72c2998429072e 0x72e08e858516ee 0x1a640e585a51971) (w 0x45439941cb92f6 0x12140a8896f1716 0x64c62681991616 0x173208ac397023a))) (q (q (w 0x5464b781c70a42 0x72c2dd8217094e 0xe6e1cb811d022a 0x47450b873302a1) (w 0x6140c381cb0b76 0x171a08ac1150736 0x54608e8b170056 0x28ec40a804d0709)) (q (w 0x99c577898a830f 0x252453041cb84be 0xe6e13e8da8870b 0x129e0bd8a450301) (w 0xbd617a84cd0cf9 0x1196232871d004d 0x3042266cddb1279 0x7a232c91b08ca)))) (q (q (q (w 0x21ac06c84a70f6a 0x10c440b40d99a9e 0x1744569829c8b9b 0x8e63138c7b0472) (w 0x22fc27585a91221 0x150428d81350f9e 0x154c48489170a76 0x1bc23988370fba)) (q (w 0x20fc3e38a890826 0x154c29a86271542 0x1c9c09c85408827 0x1f1c3d2831b0826) (w 0x2a8441b883f0fba 0x154c29a86271212 0x104e21485328273 0x29e234ccb5b1729))) (q (q (w 0x162a37ec49b0d12 0xac53047338ea6 0x9a3d2c6c90c0a 0x91445340278dba) (w 0x205e31487ba8f87 0x21fa453c2151429 0x33aa43fc631048e 0xb4129493d84fa)) (q (w 0xca41748c4b0122 0x91c43f82b30c76 0x24fc318805903a2 0x18dc159402d84fa) (w 0xde2129c27d064e 0xb1a194c831069e 0x94e12982eb05ca 0xd3431dcc0d0215))))))) (q (q (q (q (q (q (w 0x9f412982ad0d96 0x1f0c1944253927a 0x94c31e84a903a2 0xe2c13e893d005a) (w 0xe346f882e6805b 0x9c48c8c111236 0x2c046a1818083a3 0x41e48488a3020e)) (q (w 0x244416180f51bdd 0x6ec6dd88bf0b52 0xa0c11c851d020e 0x1d4c3ba87ff0fba) (w 0x210441c88370c26 0x4e4550842f0872 0x15440e8888300de 0x1b0c36286f9121a))) (q (q (w 0xb340f4871b0c6a 0xb447786250d06 0x304448d86d1121e 0xb32016c0271232) (w 0xb448981078c56 0xb4453d8730805b 0x24642d08d4a8273 0xb44fb891b004e)) (q (w 0x6ee2798c56805b 0x7462aa8b5d121d 0x4d428e89e11a29 0xdea11cc1ff1346) (w 0x932129ca3b1982 0x3b4662424d810e 0x37e4691805702da 0x250c304825306f2)))) (q (q (q (w 0xfd45bd8cc1049a 0xccc1c586151b4e 0x23bc6b980f11996 0x246401689150c3e) (w 0x4d42a040ed804e 0xab62e484cc84a7 0x29dc20d864f126d 0x243c48a867f18ce)) (q (w 0x1c6c33b8a7a8653 0x244c2e983290d52 0x4d42d28cbf1bda 0x2dec2d0890f0aaa) (w 0xb448a8333058e 0x3c42cd8df701da 0x220c10d80271232 0xb610a88bf0442))) (q (q (w 0x243c2aa81351869 0xb447780690b42 0x88c44188bf10ca 0x1b440fa8221042a) (w 0x2464078891b01da 0x37dc15685cf004e 0x1c74232402d8b36 0x246401680ed9222)) (q (w 0x3d4263402d804e 0x9c07689188653 0xccc31b8a9e81db 0x119626680ec8873) (w 0x241c2d08997121d 0x241a254c0ed005a 0x1f6a266c02d1b66 0x1b44369891b13a2))))) (q (q (q (q (w 0x182607680271232 0x74601381d11231 0x3b2309c5a101d9 0x169407642ad855a) (w 0x9c406e8caa8e63 0x146c25587691a2a 0x14f465f872504be 0x12a45e687950a82)) (q (w 0x30d44f0803d0b36 0x3b448489170bfe 0x184c487813b0e62 0x1ffc42087530f3e) (w 0x1b8441b87dd1072 0xb4483860903a2 0xfea01ec0271232 0x166c6fb84390752))) (q (q (w 0x7d450a84cd1872 0x5c407686e1007a 0x9c48c82ad03a2 0xb43048613121e) (w 0x9c5cb8918805b 0x35cc49b8938807b 0x166c65f86c10836 0xb430a803d0a1e)) (q (w 0x246430980ed0e62 0x28f42324027804e 0x3b42dd80271106 0x1ac0fe8c34804f) (w 0x57c5818a8c805b 0x1a6a01ec33307ae 0x1dd414d40dd872e 0x111a076c2610f3e)))) (q (q (q (w 0x57e2e7830b0a12 0x16140e8c5a5088d 0x258c0afc59b02be 0x3d459f42018402) (w 0x278c296841112ca 0x9c62c085231a66 0x259214dc3cd0e25 0xa6c331866d10aa)) (q (w 0xcec138844709f6 0x27dc49188f912ce 0x358466b8bc5004e 0x1c744b786f301ba) (w 0x57e100815f12c6 0x742100c3971699 0x376c50a81d18afe 0x156c4b186dd05c2))) (q (q (w 0x9a0afc15f111a 0xf9c60f42018402 0x4142cd844684e3 0x16140e8429b945e) (w 0xab61e2857083a3 0x2a020e8c1d10535 0x78a14dc56f1962 0x30e46478af7168e)) (q (w 0x181c40441e38d06 0x9a185c38d07f6 0x19e44a34465959e 0x223459a80488953) (w 0x2cd206ec0dd07ae 0x290c3ea896501c6 0x210441c88370ffe 0x37401386d5128e)))))) (q (q (q (q (w 0x27dc4b3861f0de6 0x21bc3ba8c7681bb 0x251418a83371082 0x9c59a83f9128e) (w 0x35841c1888d01c6 0x187c06e8923173a 0x27dc4b386f311f2 0x185c15e86a481bb)) (q (w 0x1a2c70187a30c2a 0xcec1dd8b7907ba 0xccc013892307f2 0x37466b8a1f1aba) (w 0x1c744b789f712ce 0x3760af81d112c6 0x8fc2b1858f088d 0x18d4661415f8362))) (q (q (w 0x106c22341b18a1e 0x166c2e485a50a66 0xb215ec2e103a3 0x7444aa84cd8c3a) (w 0x1b4436e80f5057a 0x2324099822310de 0x28fc4468963042a 0x3740af896f0e3a)) (q (w 0x255417084cc83a3 0x9a266c1330dba 0xc7c37b82d1108a 0x23e44b28a350656) (w 0x185430f86170e96 0x22b40fa85ff02f6 0x13340e881330436 0x854464822310de)))) (q (q (w 0x1c7451f888d12c6 0x57c4b786d101ba 0xcae2878cc6863f 0x1cec2fe878717e1) (w 0xfa435e82d512ca 0x236414e829b07ce 0x290c3918b650b7e 0x5dc3a4874f1356)) (q (w 0xcac47c806904ce 0x166c2d284470836 0x744266831f0dbe 0x1b440fa89690266) (w 0x8544648a3f111a 0x1c744b1822310de 0x17d406e815f12de 0x3a3))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,548888),(3,70126220951341722898841734),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,1459208065542299657),(17,10920940888539839766533),(19,1474612),(22,2454458795566284595238542332051473),(26,14765670533),(30,139100570427569),(31,51177732271744540592822693277680771078),(33,886396201694690895436865437737),(36,8412530502476195242009),(41,123157450399897),(56,178283314408939000453610389508),(57,6789122479188201316487),(78,1207024624592855044),(84,125907571515539),(85,66498484023084433015996549),(87,7527109348922510909572),(89,108313439338637),(90,1040449725382860936),(92,127557242003632),(93,1026936177184374916),(95,125357748822163),(96,69823804974946434722029711),(97,1031424932129742981),(102,11678179471),(103,1040449724912705683),(108,381130874224162537320458907892053614731282),(109,3088743),(110,117658482581590),(113,2072765),(116,16980222109),(117,1040457422702567571),(118,130870057143776410199203876),(119,711654512695975969),(120,16980385975),(121,801725406134829203),(129,1139534964633067703),(130,123709823770784),(131,15504023735),(133,8523413684433733386406),(135,4462669911486872354917104068214924),(138,138550613057660),(143,99517145014429),(149,14647012049144898576388),(150,25579088715985976602927686551013438787752902819865),(151,3247018787734326247443),(155,255042247154292218702101422087),(156,1017928976788996268),(164,1616858794464968792),(165,9150301217023463555192),(168,828761847507263621),(174,9297983259302731743356),(175,16980295766),(178,1139538264443338916),(181,6715326495144419672197),(186,102816686727334),(195,41874393996369811666649832248107368572),(199,623991906020796503921966153849),(200,569517405582612531626422485140),(205,118211594215559),(209,1117012568382709880),(210,13171371602989692387336),(211,2454458795566284595239092087848977),(214,2040009),(215,125908847091913),(216,15503990985),(217,101166815191200),(219,1134999473396588649),(220,102265185853586),(221,812120101421584147896101838865),(222,968374535937269895),(224,138555177050236),(227,120960708944025),(228,76170591758966837843533957),(229,9298190405637694103591),(232,963836847623684151),(234,6715339975152680247319),(235,8117364616987958976652),(241,127008962781398),(242,9150553400454211117079),(243,12282404887),(244,1949873),(247,828746454143139973),(248,13208413748962578186278),(256,10738671668),(259,299614738804488115303301300246),(261,5030552625516973389041000359534712),(264,16711590041),(271,968373436022988947),(275,13208413752811003355174),(276,1693419987123503145),(277,14430101654),(278,1040432680737775752),(284,465552803077886753028389885441432852095001),(287,2072783),(288,1008927826928844958),(294,70126147051758943091368069),(295,84628386433217748785111057),(297,12617969311017995591705),(305,2150190453584585897409895756611588),(308,108203325431501441642864647),(311,68623504908040331697814292930874253321),(312,231979223474086451147102306175359783477467349650677764),(313,402911604467305548626650698080924291088388),(322,1040455772629557383),(323,70126220951332925597876358),(328,13909367482122682908708),(330,15101141149),(331,120960708747417),(332,120960709066900),(337,12282405033),(338,9150485859658302169097),(342,93091900341310668878880788),(350,614086269458833563698571427865),(351,13909241396176657629209),(352,101166882168977),(353,9298167939327006572692),(354,9335079445720555004084),(355,103366375375017),(358,15571148983),(360,12483674284),(365,107598678058756990325727277),(366,123705796829329),(367,2150190453584401461496005454520324),(368,1117010368754556953),(369,126034501461787381667758092),(371,1049465719119863968),(378,138554371768461),(381,732891939054826197901163962393),(382,8783169758512061568340150718996521),(383,138003474841748),(389,1035928530884755609),(395,14610298719827592028177),(397,812120101569158100485778120709),(400,2454458795566284595244040359976982),(402,7674633752569565028488),(404,8412697197792869285909),(405,8486515701483786764457),(406,12483698833),(408,846777896358109329),(418,2150123606636259076194563082207236),(426,1387141674136010772),(430,8458527442281703817503829112725540),(431,139103590645948),(433,846779546632364196),(439,269902968788186869195566759980),(440,2941237),(446,968375087236694163),(450,5111741693517791369857539643482229),(451,9150616485492067344504),(457,7181353014),(461,8560329682882506596488),(462,139102650998985),(463,2039991),(470,299616552193149982702896988185),(471,127007083511974),(474,10330613570575056158737),(483,92367298945064),(486,1139540462057152701),(487,1139547607271923893),(488,139102986289309),(493,139105000063149),(495,824258249289400444),(496,4464598511229095051300),(497,1044948926493917320),(501,9297920212754427224181),(503,1607818055877165076),(511,80273342496835),(512,8458022326779099100543935393898502),(513,119998505566062963786432516),(514,100617059295385),(515,62871706577752443885592712),(516,108311694327940),(517,109411205955716),(518,116008275722372),(519,124804368744580),(521,120960037585029),(523,1017935026518900883),(524,1459221259950268420),(527,1067478469435760787),(530,8560320698774204096645),(534,1026932878649892996),(540,15503851689),(543,125908510998661),(544,31435871735624142365597703),(545,12027664488512367419398),(546,12027736547755672788998),(547,981902380337037398),(548,125908511482057),(554,127008962699471),(555,1044928033423827079),(556,986396082614501511),(558,963883583378350214),(559,1035941177416278150),(560,1035945575865442438),(562,12685000756),(564,886454532439467932373360123908),(566,812120101642945080629511397444),(568,7563957791726800871560),(570,287233222680611878381157646344),(573,8597218684474540343433),(575,113646406426018295895629848),(578,9298127371192272715900),(582,139103590490260),(583,103366442541235),(584,1031445274437263513),(585,287234733911821991750637297705),(586,905324692319305875),(587,12282405024),(588,15053020595190753755202),(590,112709740839044),(592,113809252466820),(593,1135030266232430748),(594,120406322233476),(595,8296198800915111078599154133573652),(596,36573843362460719882084390),(599,968389382095954055),(601,100617462104230),(603,12282405030),(611,8412697197792869286036),(618,13208337187768711651407),(619,112713432350856),(626,623989789773296736689658978329),(630,1117010918577856632),(635,262472305868950137102397882384),(636,12618099915958086197273),(641,1035947774888738918),(643,12617982822367774367769),(654,1540279456911007763),(655,11363649242107861958661),(659,881506399244266231986032812052),(660,127008962437301),(671,67963718123630520544414784668303507460),(688,1130534363924848806),(690,9298167931629485654164),(695,125907840344228),(696,11363739317949035880468),(709,84628054184645643940839441),(710,9150634525732254580777),(714,16980041897),(729,14428971029),(735,11437229051169768464409),(739,950360688592978068),(742,812120101421584155593287475208),(747,828762947891413139),(749,711652309847171095),(752,1035953266741813289),(753,12282405021),(754,14765236371),(756,1049454175321366676),(758,8560329705969767465092),(763,124825465155385087263957014),(764,71633319388158909175210025),(765,108202919607636519910301769),(767,299616552193149952464313827348),(769,108202919607636518030991401),(770,70126147096801536703266948),(773,1044961019980849285),(790,127008023060630),(793,76170886965428710171607197),(796,36573806468968724037967894),(797,69823804911888343156179095),(802,113945095885355379520225302),(803,118210788761747),(808,13134545706772720951337),(811,7261357684284088551168453196193858),(812,17281748995341499385620519706326933512),(813,53498768002128574111096840),(814,2150098843603716459575852614696964),(815,15436906723),(816,36573806527533111514046489),(820,1639370194458083372),(821,138553565610014),(829,626467786025566774630070681732),(830,1135037413527748780),(832,201218077605934),(834,70126147137333933349601433),(838,103366241173657),(839,1013431426019033128),(841,8523413689382341042342),(842,2150128559605231334346751075393563),(843,886468435123296014099766976591),(844,8818579596314813022376),(845,2072760),(846,1908913),(851,1071984268623061157),(858,126035128849273411609174061),(864,15503827145),(882,16712007861),(884,2039977),(888,89464348038143194538647559),(891,93091900341310668878880793),(894,1135034664748712143),(897,14942159953224739758086),(904,299612925157436703089996537878),(907,968382234062151812),(912,1751936540138848260),(913,3481897),(914,1769950938648330244),(915,1787965337157812228),(916,12617851033),(917,89464975092337560468619289),(918,1823994134176776196),(919,1842008532686258180),(921,130869466784905209873350673),(922,3514653),(923,3547445),(924,1860016886029533206),(925,1769972931565568044),(926,1008926177124515936),(929,3481873),(930,1035937876733272169),(934,1139547059999326328),(936,3514649),(937,3547417),(938,89464311009554755215458329),(939,3416349),(940,14094540948),(941,262470492037476332793191841836),(942,3547421),(943,114361021358189),(944,8560194582591139094664),(945,36573806527533662142373929),(946,900803498021822473),(949,93096623194273017586163732),(952,2048741269480584687254327867416598),(954,3547433),(955,4575283464424686755886),(956,6653432566578965880628686281580614),(957,1783483730447679532),(958,2941239),(959,1819512527466643500),(960,12349333661),(961,12617769105),(962,3910970979345934680080),(963,13208332683068297371689),(964,217896187293743957622208512008),(966,2531609),(967,217903743264651543786056499220),(970,15237406969483745345558),(971,10367592619970448998420),(973,770029838001851637697752670233),(975,3547447),(976,9297717507335653629975),(977,36573843362459620236214292),(978,574473397017020715468198314121),(979,12618036865012607426579),(980,3187015),(982,257522057164172478927826354196),(983,3252549),(984,419247152002633912475140212974033521770502),(985,287228688692211925017509961747),(987,136897251049496),(988,118210922348574),(989,812120101089506725772310945817),(992,906280312082334367367880622150),(994,3481929),(995,3514697),(996,3800421132487614603289),(997,15385134047211947704346),(998,15385134060406556999730),(999,14610298737421724516418),(1000,113945058924322584747499545),(1001,1022569606016082725675769102377),(1003,9298203975272059240620),(1006,3383639),(1009,3514711),(1012,123709488013469),(1013,80273342496875),(1014,981897982156013608),(1015,1026900988382969956),(1018,2040039),(1019,3514721),(1020,900800198816596040),(1023,3416421),(1024,255046176679795866753950859272),(1025,3481957),(1026,69823362190029475353534614),(1030,3481959),(1034,1134987379439861884),(1035,812125239024240087946303447065),(1036,5679698654328172285917706078986265),(1038,963850593599782998),(1041,819735405523927094),(1042,1035908187637710950),(1043,16979845277),(1045,684627416702812184),(1046,15237560107816880586802),(1047,1008886589873487968),(1049,657604719426961424),(1050,693273021577906737622934560788),(1053,2072814),(1057,9298194951023394496617),(1058,125906632220841),(1060,3416445),(1061,7932928714642126086279),(1062,116010826260646),(1064,1026930677478531177),(1065,101166882201753),(1066,3984960646211910934569),(1068,455617249380772126981083553865),(1072,1265559879641620502),(1076,1031424932129874068),(1077,2804229396311583113222),(1078,84628054139608548155506696),(1082,540419908405385789073630399235132445892629),(1091,124825391300854247923982358),(1092,125908041670792),(1099,981897982155882520),(1102,124825391300854246111780895),(1103,255046176679795867854066466838),(1107,123709823721631),(1108,125909182521480),(1112,100615581917207),(1114,1022569908321500263606896746537),(1117,990907380098572422),(1121,2040037),(1122,711649014467035166),(1130,36573843362474464784064534),(1131,299612018131026096292033249302),(1133,84628054238687739957616648),(1134,68915560935102388437680265),(1135,1013411081496985736),(1136,3456759802610970293228846808983953707041439748),(1137,56826646978078644729682147108987281412),(1138,127555160875089),(1139,252559716987521837668862312452),(1140,1135008273315135612),(1141,9150233644883486449693),(1142,67706598095883976588689504),(1146,1117012568181407864),(1157,887309742174822532),(1166,12483698857),(1167,9150409303414520447096),(1174,9297974246605583335548),(1177,262463237744553761983627837444),(1178,99517480640660),(1179,72241878047169870420320452),(1180,1071984270032773325),(1184,16980345005),(1186,8412679160296561352741),(1187,1693419987324829749),(1189,9298059812248247607377),(1191,1116972980930379896),(1193,8449437547607555735699),(1205,11400231966485950660616),(1211,262470492037476332790507159556),(1215,1013411083376132255),(1216,11363649242107862032389),(1223,544759510679549850211432243333),(1225,83571205636120),(1228,557137701998996583738380533894),(1229,1860035030454681622),(1230,26599578080260235085398036),(1231,26599578080260235085398024),(1232,3579060201952221798408),(1233,12618009843414641926169),(1234,299616552193145448315199102996),(1235,11363739315200122454036),(1236,623985255083681828191970467865),(1237,3383607),(1238,2547993),(1239,217896187293811511616619069460),(1240,7564052382712138514580),(1241,70126184003803232857030790),(1242,2109588490735310590562870363340808),(1243,12617752721),(1244,84628054238688839737745430),(1245,1265559879641874454),(1246,1540279456911220758),(1247,16846127252),(1248,123709152665801),(1249,1396149973036736534),(1250,11437373172956055117855),(1251,16980476124),(1252,2048763556934763688188181169250326),(1253,115462211281029),(1254,1022632168259496368033604354070),(1255,11363757328498918924313),(1257,1134995625105686558),(1258,828749752879464584),(1259,13208364209916567396422),(1260,16980345020),(1261,120960373399705),(1262,1116981226327769118),(1263,2109588500407897883215809248133128),(1264,10330573015638421454853),(1266,101715094208552),(1267,88517128732696),(1268,11363649242107862130708),(1269,299616552156256485209629073430),(1270,101165808459921),(1271,762626982627302111829073002516),(1272,2548021),(1273,36572293687334791633207316),(1274,2048231),(1275,2072807),(1276,108312969494662),(1277,4665501443022380666878840074731654),(1278,1139538264443338948),(1279,8707894651363880632489),(1280,1040449725517078678),(1281,101712878960664),(1282,716157013416132750),(1283,38551668815298424077125357069942259849),(1284,16980476092),(1285,8486529217774857560160),(1286,31133418915280303409061913),(1287,120960038019220),(1288,8744747577974843482260),(1289,344402311203494499477472899379984538435592),(1291,99516339658888),(1292,100617260572822),(1293,103366442524819),(1294,109413554888838),(1296,968384434159108228),(1297,8301971678658546483336),(1298,299612924825390815511191134239),(1299,101166882218137),(1300,299616552193149952464313810952),(1301,3088693),(1302,14765711508),(1304,13909241396177664401433),(1305,1044947826982305928),(1306,3416373),(1307,118211661455513),(1308,2109588500407897883215809248149512),(1311,963858841211764822),(1312,123709152592029),(1313,3383655),(1315,7932789082711437377590),(1316,31133566412668951580811305),(1317,8523301086745796616327),(1318,9298230997419579539653),(1319,1044947826982125741),(1320,13208332683068834390054),(1321,703187724824897537175839735820),(1322,1071984266475577509),(1323,12618117935304398127126),(1324,905324691513983112),(1325,8707908163813708087502),(1326,112713432014996),(1327,125908175454341),(1328,1044961022799585444),(1329,110513066680473),(1330,99135717629532080812924953),(1331,120959433646213),(1332,11363716799950899028004),(1333,120959769190533),(1334,1396149973036736550),(1335,1044961019779424422),(1336,89464348029142593159110694),(1337,990906280721301637),(1338,11812470845),(1340,9298230997419579539660),(1341,16845750444),(1342,26599578080272881348296729),(1343,7707904978970525956690276782932028),(1344,125907840344240),(1345,8486349051803691532456),(1346,103365838430368),(1347,9298230997419579277484),(1348,812119194395110487953636663321),(1349,84628386437713650757320721),(1350,1523889),(1351,1071983720074371111),(1352,127007486189744),(1353,10957762314144546193416),(1354,11400484171913575432200),(1355,2924873),(1356,1130504673687797908),(1357,828761849185280148),(1358,101167351906355),(1359,127558852673712),(1361,217903744076384856869003640854),(1362,100617462030469),(1363,6937173413731375961323562964025431),(1364,84628054247701536751951879),(1365,1040432131183206535),(1366,1121513967375269942),(1367,819741999438700567),(1368,2352974937655355013874126740987924),(1369,1396146124611698710),(1370,65968618583419216146528560072083316754),(1372,2454458795566284514174299197874196),(1373,84628054238689389224984581),(1374,89464237222577360865640456),(1375,125908846616709),(1376,120960373522453),(1377,89464237222577360865640473),(1378,100615985537171),(1379,11437373172956055117849),(1380,510087820219872651512143593616),(1381,7416419872882147139732),(1382,124523196739434889154707524),(1383,12685058222),(1384,1949907),(1386,136899398647832),(1387,11437445226701668032534),(1388,14430011540),(1389,126034501659974902866935813),(1390,129757875667113),(1391,130857454641328),(1392,113260906135695),(1393,89464347903039054343880729),(1394,101167217770641),(1395,16711983287),(1396,84630304899092368748363784),(1397,7932928713544292270213),(1398,107598678076772488547999780),(1399,15504023718),(1400,101167352160422),(1401,963857191877664901),(1402,89464237222577361335427080),(1403,15504023687),(1404,14430027926),(1405,9150553435095270719608),(1406,1071984270166999175),(1407,103915996954748),(1408,12685000861),(1410,2039989),(1411,124825428261901887647326246),(1412,127557107785864),(1414,7932928714643804045465),(1415,12349341853),(1416,100617461989529),(1417,123708817088672),(1418,828750302635278469),(1419,115458989695109),(1420,139104060407965),(1423,101166815174816),(1424,101167352135703),(1425,299616552193149961261480722440),(1426,1040432681274720431),(1427,886468435123296014099766763527),(1428,1008916275814670423),(1429,9224218816401005338781),(1430,11363757328498919055401),(1431,66497856896837421320347796),(1432,1035937873579024425),(1434,139105000005820),(1435,115461875736729),(1436,828750302635253896),(1437,1949923),(1438,130857387475110),(1439,31133566403653505653219348),(1440,118210654806169),(1441,16778666159),(1442,11437445230550093045801),(1443,1071982620496699568),(1444,127008962560166),(1446,12349513888),(1447,1035928531757236384),(1448,108202919607636519171989542),(1449,15348127969073642995744),(1450,9224200799803472674950),(1451,1031425481885761669),(1452,2048111),(1455,217895582757038166813528195080),(1456,13208364209916567396390),(1457,100617126355089),(1459,70125113953008977955586180),(1460,36573806464465124410597401),(1461,905331838540906661),(1462,118210990350469),(1463,84628054139606348930883592),(1464,12282404999),(1465,1117002664724062233),(1466,36573843357952170841579545),(1467,13758783636),(1468,16980091054),(1469,1135011022027219100),(1470,130854233235622),(1471,12349448352),(1472,12618036865563303231561),(1473,9297978755151536250903),(1474,1130533264211607716),(1475,3991983132392807325053001755908692344842821636),(1476,113945058924322583539425311),(1478,1044949476249747589),(1479,12282405014),(1480,22972247214602081519443974),(1481,138553766912117),(1484,9298185943824139755625),(1485,900803496478711895),(1486,16980050080),(1487,106691540967682450026733606),(1488,846777897163571333),(1489,4624934140076169162931527503552660),(1490,31133049917325893372657672),(1491,127008761307337),(1492,6241689621),(1493,115462479519892),(1494,15101296785),(1495,15237406969483745345561),(1496,138552894521374),(1497,13154820243),(1498,118211594543254),(1499,2048175),(1500,126035018222850515277332499),(1501,16980082797),(1502,1062975421308903557),(1504,1117010918913966200),(1505,1139547059596656760),(1506,2072781),(1507,7674633752569565028492),(1508,125908511432852),(1509,16779157737),(1510,1540279456911253523),(1511,7895918079571503816727),(1512,108202698242201285109932073),(1513,123707407597721),(1514,881451091183166767883663024196),(1515,107599010100150317097787465),(1516,968374535937269908),(1517,968375085223272584),(1518,11437373169107428777991),(1519,1117002665260949529),(1520,1067478469435760772),(1521,1459210814321369092),(1522,139103322169540),(1523,101167352160279),(1524,84628386370159656816549910),(1525,14094467093),(1526,1135030266232406172),(1527,968375087236694169),(1528,215511728767022),(1529,89464348029139843910148101),(1530,103365905473693),(1531,127558852591782),(1532,2109588490735310581555671108583432),(1533,767554863141906060573401137174),(1534,1017933926403055763),(1535,103916131229865),(1536,1035941177416278183),(1537,1639378441399271473),(1538,127008962617545),(1539,101165607100566),(1540,103366375415956),(1541,59156568563266547544185103954687098884),(1543,3088737),(1545,11363649245956354228265),(1546,828750302635278483),(1547,123708212748441),(1548,13208337187766832357414),(1549,9298127387684947132540),(1550,126458200121478),(1552,8486470657789723353222),(1553,8265109703064537825376),(1554,1035928531757285544),(1555,17614096554156082120614521895129235460),(1556,13208337187768912715823),(1557,11363757363134139375652),(1558,139105000005852),(1559,1837523628649390084),(1560,103915996545052),(1561,487301963811353665401371977905545115148292),(1562,299616552193149952464313827336),(1563,84628054238694337497210885),(1564,1892529),(1565,8301971684156104622216),(1566,1040457422635385037),(1567,130870499888153826834022420),(1568,126457528705126),(1569,950370032562618505),(1570,8486470663288422318214),(1571,6789122482486937452679),(1572,12617949353),(1574,828750302635262087),(1575,567037293304356864596162691204),(1576,68915560935102388437680260),(1578,1860035030454779926),(1580,37222603058978762911321896711393214600),(1581,14647106643980540108804),(1582,12618036865563303157782),(1583,7261914758208941001894139792007236),(1584,13208337187768711503919),(1585,2072733),(1586,8781690634858912858263),(1587,272378244514564321168350298134),(1588,84629271876933286239608852),(1589,14765711556),(1590,53198824209243672341971077),(1591,125908847050953),(1592,1035925232349929606),(1593,124523196739434889154707464),(1594,1062977070509400240),(1596,103366404595866019574505497),(1597,107598678045244540498288645),(1598,1026936177184243733),(1599,1126026915805282482),(1600,1765445692438200350),(1601,88521222914078),(1602,7268863942938726662278),(1603,1044958822098583748),(1605,100616455266454),(1606,1135006621967024182),(1607,15504023750),(1608,120959769223301),(1609,824246703007907988),(1610,16980590749),(1611,11437260579116945760281),(1612,2039961),(1613,1044962122311262409),(1614,11363433064927097757716),(1615,100617260679321),(1616,8264965587876461969504),(1617,76167972019532010070442038),(1618,1139548710005153988),(1620,217895582757038166813796671496),(1622,31133566345106709893324822),(1623,828749752879464596),(1625,88520954478620),(1626,124806919282838),(1627,981897982156128310),(1628,1135026966690889852),(1629,16980418748),(1630,88517128732700),(1634,125908175888532),(1636,1860050973440532502),(1638,136899398795288),(1639,26599578012709539679510548),(1640,107598678058758090038738980),(1641,1062973220607885481),(1642,84628054391823321830498329),(1644,1031434827734524040),(1645,139103053660256),(1646,16980377696),(1647,905332389907341448),(1648,981897982155915292),(1649,15385147558010829815834),(1650,13691510880),(1651,1071980419862626473),(1652,13872496542763081990185),(1654,455616342612931225477283119236),(1655,2109625641027444592700024500305942),(1656,886468435344661454830313332809),(1657,12617990304),(1658,9150409306713055330424),(1659,1035953269896061033),(1660,1117016416337518712),(1661,136353133355128),(1662,9150233644883486449689),(1663,9150337241971252297848),(1665,1035937327917416615),(1666,1837510434241421316),(1667,130306893521044),(1668,84629271876933285769805832),(1669,136354543009912),(1670,9298203973619302129836),(1671,1044960470560538781),(1672,11678351471),(1673,828759100137668765),(1674,262474421489161483201370275844),(1675,17614360195764928077432756408097587204),(1676,8486204919017993150497),(1677,13872496527367905648681),(1678,9150404802561591402519),(1679,8265132252398890303584),(1680,8265123243003834048608),(1681,6641530511650326749316),(1682,136904834859108),(1683,419247152002633912475140212972383449063430),(1684,1040457422366949576),(1685,11400484168065083408392),(1686,1013402285939949598),(1687,93393320049403090404974596),(1688,16980574328),(1689,16980336836),(1691,106389051208817216156074001),(1692,8412724196295184293984),(1693,8560127020898335375496),(1694,16710549528),(1696,9150296695277598482455),(1698,981897982156275784),(1699,103365905473689),(1700,128108607766600),(1702,51177326549277879107529656045695811590),(1703,84628054391816724827807751),(1704,136347764326487),(1705,1040432131183337622),(1706,115462211051653),(1707,71334740861516989099909265),(1708,14499438108649850052614),(1709,15101001885),(1711,2109588490735310581555671108599816),(1713,66497709304866584105386116),(1714,124827752556162073884287049),(1715,124825391300854246111780886),(1716,138000991568022),(1717,1139536614974365892),(1718,15089733919008555704326),(1719,9298194966416557285481),(1720,93091567993669817861308421),(1722,8449545648294411444359),(1723,1035953272043544681),(1724,124809201172684),(1725,26599578134303430613843988),(1726,299612924825237672231394549782),(1727,1139532215585407016),(1728,14765301893),(1729,1044961022799741061),(1730,100616455241779),(1731,8117414157133615865989),(1732,127008962584740),(1733,1130530512345358486),(1734,108207678867607536974618697),(1735,130306893562061),(1737,1026935627428962436),(1738,9150292207624044707960),(1739,8043730788922128744582),(1740,125908712800453),(1741,126037785180420023637155881),(1742,3247018810274784419847),(1743,240186664672854735527751106568),(1744,123159665287326),(1745,1008890439170834528),(1746,1139534410581852292),(1749,11363649245956488470569),(1750,1044949476249731207),(1751,93997782959210404992327709),(1752,100617462030502),(1754,255042247670882120309248696342),(1755,119860794826885),(1756,12618036865563302764551),(1757,84628054391811227068342280),(1758,127005875413161),(1759,1117015866312695895),(1760,51177428023221085351112044226535464966),(1761,70126147051756743531069572),(1762,905324690440110213),(1763,1121522216464916676),(1764,767611684168060962188527058950),(1766,16948995741288587545664319651470950404),(1767,828762948428464278),(1768,1040449725516660871),(1769,121509860581509),(1770,299616552193082403418175381524),(1771,13872496536163998670873),(1773,15101173920),(1774,11363757328497979400217),(1775,170158797070203461017491916287379673071620),(1777,13154549907),(1778,1031434827734524070),(1779,120410617389204),(1780,255046176163273525740431646761),(1781,896314743211597958),(1782,1031438677635891369),(1785,125909182669001),(1786,810733705035423879),(1789,62870636594538024132509831),(1790,96768701497501),(1791,2150098842696874520912291057254404),(1792,968375085625974920),(1793,7896017197252722999317),(1794,69521167673662057521266822),(1795,1117016417478754424),(1796,881482829618542753614930550825),(1797,881448370804924729788666880045),(1798,11363757332347545362452),(1800,968374537145335943),(1801,138555176222744),(1802,41874758938600888048044818897861795862),(1803,299616552193149982703903760409),(1804,138553565610070),(1805,1135030815584911390),(1806,2089338269688743300257584777469974),(1807,9297807599672186118169),(1808,46528091517395153736148046291646226454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc18c809b05c5 0xa6e3ff866705b6 0xe0c5b881131331 0x120c539808e85c7) (w 0xcac1718df508c2 0x17242d284470836 0x88c10d86dd057a 0x17d406e8a3f111a)) (q (w 0x143c0e889230b36 0x57c4b7871d12c6 0x4a45c78e02857b 0x1a430f8c351452) (w 0xcaa171c88d11f2 0x193c05c8447098a 0xaf4171833319a6 0x86c51f86d103ea))) (q (q (w 0x17d406e822310de 0x258c0e889230b36 0xaf60af896f0e3a 0xb1c5ff8e031451) (w 0x187403582e30666 0x248c15e895505c2 0x1b440fa86dd03a2 0x21bc51f888d0436)) (q (w 0x25bc38e89630446 0x111a0e8c0dd02be 0x169436286a91b1e 0x30e438d85cb0b92) (w 0x7444b3859b0d06 0x57c4b7871d12c6 0xf5c01340dd81ba 0xf7c089818683a3)))) (q (q (q (w 0x211448e8869154a 0x20dc12f8bae830f 0x25843e8898a857b 0xaf453786490c62) (w 0x1b8408a889b0aaa 0x408a889b0aaa 0x20540898952857b 0x182c53782bb009e)) (q (w 0x211448e82bd0c2a 0xaf61ca80010496 0x2b3c49a8a1b1259 0x11dc6f142c7872a) (w 0x21c3088815143a 0xb1c11682790d0e 0x35bc5cc83331496 0x21e2116c3950c2a))) (q (q (w 0x1740458c350406 0xd8a171c63d1a76 0xac418e891d159e 0x1d4c0968e21045e) (w 0x8b44bd86e11082 0x14d409d82bd09ca 0x45444d8555051e 0x24c2096c3950002)) (q (w 0x262c1ca812d15e2 0x37945c9412d8002 0xfaa096c001025a 0x61c49843198002) (w 0x61e000824b057a 0xc646d88e171261 0x4b44b08843086e 0x45444d85551316))))) (q (q (q (q (w 0x18c4537412d8002 0x2e4c11686e0857b 0xc6427c81868633 0x1d243a887dd107e) (w 0x3d443c820318d2 0x155456789350662 0x22e408a889b072a 0x4b208fc001023e)) (q (w 0x9e416342bd857a 0x10dc4c5827984fe 0x1ac415e825f1546 0x4ec2aa81870d66) (w 0xc7e00081151136 0x47e4d2811f11a5 0x8b45c981151136 0x24d409188b901ea))) (q (q (w 0x47c45c43318002 0x2e4c49a80f50246 0x24c413c82bd045a 0x408a889b1b7a) (w 0x25840338d08823f 0xfcc61882e301fa 0x11c47389e103ea 0x25442a08baf179a)) (q (w 0x17d41ca828f0aaa 0x1f7408a889b0276 0x47c16782f9063a 0xc6442088370ea6) (w 0x2e4c1168dbd1262 0x226c2aa8279057a 0xc6207ec001022a 0x226c12f8555057e)))) (q (q (q (w 0x3f40968001022a 0x313c089840e823f 0x25843248385049a 0x9dc08f8187063e) (w 0x4b41ca8001063a 0x33644b0411f81fa 0xb1c198804f063e 0x3f40968001023e)) (q (w 0x9d413d82c6823f 0x3f4096811f1262 0x2dc440a40fd8002 0xe0c5678a1b1742) (w 0x24c208fc931068e 0x10f4340412d896e 0x2ad430085fd1042 0x1f943f08753101a))) (q (q (w 0x57446981f70a7a 0x2e4c5ab87a1191a 0x25441a886af0d62 0x3dc096825f0aaa) (w 0x178c45c81151136 0x61e4988383068e 0x574116c21318d9 0x57424a816c82bb)) (q (w 0x1741868535191a 0x1a443c806f12c2 0x1b844208775053a 0xbe41408309030e) (w 0x262c096825f0aaa 0x8bc0db811f164a 0xe0c1a380f506ce 0x241408a889b1262)))))) (q (q (q (q (q (w 0x1bc24a896082bb 0x61e08a889b120a 0x1d440c081f5163d 0x93612f829d0ee6) (w 0x61e1c181871029 0x1a40c3822d10f1 0x2414117824d00ba 0x6dc1c181151136)) (q (w 0x61e184830d0502 0xd9a116c1131259 0xd1c140822d030e 0x125440a41878706) (w 0x61c6468af30706 0x8bc126806f12c2 0xa040ae822d06ce 0x6dc2aa811f025a))) (q (q (w 0xe0c08a889b120a 0x47e29a8931068e 0x24c408f839f1329 0x306c1168aea823f) (w 0x2e3c4b7834702d2 0x47e4988383023e 0x8140fb8e1b12f5 0x26a444d412d82f6)) (q (w 0x297c5c9415d822a 0x3a0c3c15d0dc2 0x2ddc296857f0b3e 0x226c29a804912f6) (w 0x1a4a126c6cd022a 0x25845448aff085e 0x14bc4e58411190a 0x3c11681151136)))) (q (q (q (w 0x14c213cc0350afe 0x8b413c85850852 0xaf619683f484f3 0x14bc5f4842312c1) (w 0xd2415e8c31040a 0x5744bd8a8b10f2 0x1b340c388410ea6 0x45444d896f0276)) (q (w 0x97c133898b04f2 0x9344b7813b06ea 0x1e7c0ae8339130a 0x61c41f87c71082) (w 0x1b2c366834b102a 0x57608a889b045a 0x5743058bcb1779 0x1b1c365834b102a))) (q (q (w 0x8a462a883682bb 0x14844b7813b0aaa 0x3620c3c89b0a32 0x3662ef85dd096a) (w 0xdc4c281870a5d 0x5741b3811516ae 0x18bc0c74187845a 0x9362df8bb0831f)) (q (w 0x26ac41e86e10d66 0x1f243b6872312de 0x9e62ae82670eaa 0xaf608a824d1135) (w 0x175412f85e90c19 0xb1e35986e0857f 0x1c8c4d5883d057a 0x1a4415f829d0eda))))) (q (q (q (q (w 0xd9c117836515fe 0x226c4b0806f0aba 0xb1c1ba42bd822a 0x1db439189ab107a) (w 0x2b9443c42bf853a 0x226c163c1f50406 0x42a167cc31022a 0x1d243ee8c79085e)) (q (w 0xb3c61a817f0d62 0x25bc09d82bf04be 0x9e44c585d5057a 0x12544b0855d00de) (w 0x61c40a8c510a4a 0xf2454d81151136 0x5741b28367045e 0x8b4482811f036e))) (q (q (w 0x21e41118ae482bb 0x38644bd418780d2 0x45444d855b0aaa 0x26ac0e58374857b) (w 0x17fc167c7490d66 0x2ec2096c205025a 0x22e409682e38266 0x25ec02480f50246)) (q (w 0x4b608a889b0a6a 0xc2608a82e31135 0x262c12f845b0215 0x8bc1288279057e) (w 0xd941b586cb0692 0x1bc29a897b0092 0x30d2085c1151136 0x30c41028be9059e)))) (q (q (q (w 0x258403783090216 0x25ec024812d1792 0x226c48285350b42 0x57408f81b7022a) (w 0x97c577410b857a 0x1acc5c989ab06ea 0x2fa461a898b0e92 0x4b609d806f0f92)) (q (w 0x4ec1338e150759 0x25ec102812d12c2 0xdd414980d884a3 0x314429e83390d76) (w 0x1e7c3a987ff0fba 0x20e441b80f501ee 0x8a461a85ff1082 0x262c0c789851726))) (q (q (w 0x814096896104a2 0x6dc482895112f6 0x36608a889b0276 0x61e08a81871135) (w 0x144403b83491875 0x234c43c8c51016e 0x34246dd820301ea 0x21043a9818702fe)) (q (w 0x262c0c789850452 0x226c09d890509ca 0x42c4b780d9022a 0x47c0ae800b057a) (w 0x4ec1638c3480ef 0x2de08a889b00de 0x1ac433589bb1b75 0x1dc4b0806f016e))))))) (q (q (q (q (q (q (w 0x2c0db890501b2 0x25bc09d82bd02ba 0x45444d811f0216 0x109c17680ae80ef) (w 0x14c40ed8ba307e6 0x1b341b585890436 0x2be09183650692 0x99c5c9818f1315)) (q (w 0x258403482bf186a 0x7d410c812d10f2 0x8bc057897b11d2 0x30c445c812306d6) (w 0x42c4b7813b00ee 0x24140ae800b057a 0x47c0db81151136 0x30d4664874880ef))) (q (q (w 0x2552057c55502fe 0x16c45e040b78002 0x42e0ac8dd081b3 0x9a08fc3431bfd) (w 0x1ec623412d8422 0x61e1cc8b4c82bb 0x38720c7cb05004d 0x13c42e241b784ce)) (q (w 0x9461f686328423 0x9e64e7878d11b5 0x99c3cd85bf0f71 0x256c47b89590676) (w 0x1fd4326863f1242 0x63c4aa86e3073e 0x23dc09d81b68527 0x1ba4149895b12b2)))) (q (q (q (w 0xcec66687f51186 0xa4e0d68c99031e 0xa4c0d6839f1241 0xaf60fe81768527) (w 0x226a15fc2371bb9 0xcec0db42c78002 0xdd41818d16836f 0x283a167c33b1386)) (q (w 0x3d46bd43098b0a 0xc662c2841b0a66 0x120218fc0691869 0x321456c432d889a) (w 0x7160e283b88663 0x9a0f9c4e703e5 0x9a1b1c17f17ce 0xcfc5dc43858706))) (q (q (w 0xee62478a82875b 0x293a1efc4c90cf9 0x1b0423043eb865e 0x143c24d858514e6) (w 0x3a1f6c5a10016 0x173a1f9c59b0b4a 0xfb41f9444d8ac6 0x1d4c66a802687db)) (q (w 0x16a44208b4f118a 0x15540478ce90446 0xc2a1f9c82502e2 0x1fb41f988970442) (w 0x1024205832b0906 0x5467081b10da2 0x166c2d280131972 0x9a185c50f01e2))))) (q (q (q (q (w 0x1341bf432b892e 0xa5418543f3809e 0xc2e2d083ed01ba 0x5b2247c1610939) (w 0x8840708d2316e2 0x16145898309114e 0xcdc5114497852a 0x49c29289c0896f)) (q (w 0x2c4c1848221171e 0xc2c2d08497052a 0x1d9461a430b87da 0xfb644588f70e8a) (w 0x35dc5ba82a3004d 0x4d41f683331bda 0x88c4458b9b1156 0x1b440fa82210436))) (q (q (w 0x376c28480f112c2 0xb32151c8c712aa 0x23dc3b28c350c2a 0x222c07889610da2) (w 0xe6c13e8a0681e3 0xe2c1998637100a 0x222c5cd813501e2 0x376c0fa82210446)) (q (w 0x16a44aa88c70546 0x16946a240f18616 0x168418580f10b36 0xa8e17382cc81e3) (w 0x27dc173c71d12c1 0xd3c0a68a188617 0x3c418589568737 0x30840cd8c8a8617)))) (q (q (q (w 0x125e29083ed82b6 0x255c24b80b705cd 0x13363298a86816f 0x2de078830b016d) (w 0xf82185c5e3004d 0x256401382371776 0xee447b8b350706 0x38c2ca86f312b6)) (q (w 0x222c4ab855b13ee 0x14c420f810e89cb 0x7643628573076e 0x2a345808b2e821f) (w 0xb9a0ecc20d0646 0x3c44ab80b709ca 0x25bc07e8076816f 0x3f608a889a80ef))) (q (q (w 0xfd46248c3918e1 0xede0c182c285cf 0x3446d08081091d 0x1aa432082f50cfa) (w 0xedc11285130d56 0x2d540f586c50ada 0xd1c1c18b4d171e 0xf2454683d307aa)) (q (w 0xc3c186828104ea 0xd1c1c18379159e 0x2dc417383788103 0xe0c05b80f10102) (w 0xfd2040c027068e 0xe0c04083d7007a 0x40af403d804e 0x2de54686a88103)))))) (q (q (q (q (q (w 0x2e420afc00112c5 0x12d400f430d896a 0x309a1c1c3e119a2 0x7044bd43d78202) (w 0x8dc51a835c8383 0x107e54a89e886bb 0x258446981ff17d1 0x139652a8a86891f)) (q (w 0x19f227ccdd30069 0x8dc3d6451185e6 0x154c41a456d8676 0x160639b89ce8ae7) (w 0x104a27cc4f90175 0xdda209c00f1ba6 0xdb40018373023e 0x3b45ee8dc0823f))) (q (q (w 0xdb4001879f0e6e 0x9a1b9c2370676 0xf0c6ef43318662 0x379a2cac36d0006) (w 0x8bc53445df8a46 0x47608e80268bc7 0x2cf2303c13b179d 0x48c0134609885e)) (q (w 0x1836099848e8247 0x147a309c0131b2d 0x147e0338abb0f1a 0x147a20fc06f083d) (w 0x5cc1ba451f8202 0x1db451a89ab13d2 0x1bc19d8abd0ede 0x18be69589e882e7)))) (q (q (q (w 0x18ba318c10100ca 0x3e42ca462f80de 0x4cc0ff862f0ee2 0x28d46d545958676) (w 0x18c45f4874b0b2a 0x165619d813303fe 0x18c60bd878d1c19 0x21d455882350805)) (q (w 0x154c1b680030ef6 0x26ac1ba82610fba 0x273a130c33b0276 0x18c2201c0ff1a56) (w 0x2cb4130463383ee 0x26ca31ec33b0db2 0x35fc38a466b8846 0x1c2c69b88628cf3))) (q (q (w 0x1fec1fc88a10432 0x18c43a983bb078a 0x2f1407a890502f6 0x131c013855903fe) (w 0xe6445e88fb0fda 0x16d42d085ab0b62 0x192c31f85210dce 0x14aa349c69d0526)) (q (w 0x317c3f684110b22 0x146c397849909a2 0x1bb437c87cd075a 0x273c450871b0d8a) (w 0x1b9c1cc80270676 0x154c220890111e6 0x2f5c18d87f511fe 0x1cdc3ff87c5101a))))) (q (q (q (q (w 0x19fc3f287df0fc2 0x241463385410dae 0x23e40008553086e 0x174c14986150d26) (w 0x1fd447f863f11fa 0x11041cf88f08883 0x1c6c36388588883 0x160445044d1871e)) (q (w 0xd1c5808811004e 0x1a6434585fb0672 0xa4c2a984d10cfe 0x1fd41dc88ff0ba6) (w 0x13461c7869b120a 0x11022c0c3d5004d 0x1b8c1cf88f10266 0x16d445e8c991102))) (q (q (w 0x4ec22086e28bf7 0x1864268444191f2 0x11044788ae711fa 0x23e414987f511fe) (w 0x11062fd86dd0f6e 0xf321ccc399004d 0x169c3f644d18a02 0x22f4696859d1bb6)) (q (w 0x1a4e11e87ac8bf7 0x19e62d880e30cf1 0x1a66379800111f2 0x1abe36286f90585) (w 0x19e20aac155195d 0x240c38e89050de6 0x1c741e346798882 0x1104481867911f2)))) (q (q (q (w 0x86419b8406878f 0x16c46e98a6a880f 0x1c4e5468bf48cf3 0x1c56033810102f9) (w 0xfe41fd83d50751 0x1cc62d2868e87ab 0x4d4016478d8b9e 0x1d140f188508f43)) (q (w 0x23ec3988bac83c7 0x166c3f64731878e 0x1eb66ed878d09fa 0x1e823dbc1330059) (w 0x1b442fd88f903c6 0x1cc44318699120a 0x1eb411088810aba 0x240c47b83c711f6))) (q (q (w 0xf1c47d85a10882 0x23ec11087ac83c7 0x143c3c645fb878e 0x26946378cf68e63) (w 0xc2418c80f50a32 0x1694347859b0fda 0x1b442d088f90aaa 0x4cc4508699120a)) (q (w 0x1cc40fa8d2d0436 0x3c447885fb1102 0x23ec0f184630362 0x78e2208903078e) (w 0x9a18cc4210d09 0xd2c01343c78fd2 0xe5e1cb80268697 0x18b2220c1291379)))))))) (q (q (q (q (q (q (q (w 0x90c01345fb82b2 0xd9e1b380268487 0x9a1b2c365004d 0xf2401343898712) (w 0xf4e1e980268793 0x9a1b4c369004d 0xd44093436b86d6 0x44e0898026824f)) (q (w 0x9a08cc119004d 0xe540134125824a 0x9261248026872b 0xf921a3c347004d) (w 0xd8401343e586a2 0xd261a4802686c3 0x9a125c24b004d 0xd441d4425584aa))) (q (q (w 0x95e1a882568753 0x97212dc35104b5 0x276c013425d86a2 0x1a3e50b80268d0b) (w 0x9a34ccb8f004d 0x2d040134731966e 0x1e8654d80268f1b 0x2dea3d6cae5004d)) (q (w 0x237401347b986a2 0x1f3660480268f87 0x9a05fc0bf004d 0x272c0134495892a) (w 0x12602480268fab 0x9a3edcb4d004d 0x321401344918922 0x87e10f80268fd3)))) (q (q (q (w 0x1812372c6e5004d 0x2db4013460586a2 0x71e0e380268fdb 0x9a402c8bb004d) (w 0x2874013405380a6 0x20c653180269013 0x9a41acc25004d 0x79c01340c38186)) (q (w 0x21161a88cec83cf 0x9a33dc3510cf5 0x10940134387870e 0x1a363468026884b) (w 0x9a162c3510589 0x25fc013460b8c16 0xf3e1e7802690a3 0x9a431c3511a45))) (q (q (w 0x286c01348659766 0x21be5b8802690d3 0x1162294c529004d 0xd446fa445986a2) (w 0x22065ab802690ff 0x9a259c4b3004d 0x2a640134115822a 0x1e961a887a49107)) (q (w 0x9a2e3c5c7004d 0x2c44013415182a2 0x3f607e80269143 0x9a03bc077004d) (w 0xb9c013422d845a 0x228e1a88dc285cf 0xc62013c187004d 0x8bc1b4418786a2))))) (q (q (q (q (w 0xf9c1f4877e8633 0x243968747028e 0x18fc6528b348013 0x16bc5e28446828f) (w 0xcec2df88c9047e 0x23e455682670732 0xd463fa89670746 0x1e6c4b280e31975)) (q (w 0x2ab41cc833b06a2 0x1fd44b383a311f2 0x1c8c3aa829286a3 0x259c1d188f90f22) (w 0x17ca1b4caad0fea 0x19bc18a86ad0976 0x18840378447053e 0x16bc149863f0b6e))) (q (q (w 0x23241b4822f128a 0x1e444d587230b7e 0x99c1cc833b0f16 0x259c1d188f9155a) (w 0x1f4c3b6429f8fea 0x25944a28ac31856 0xcec59686d904ce 0x259c14988c311f2)) (q (w 0x25bc556829f0fea 0xa7e1cc83a306a2 0x1b9a1a8c1011ae1 0xd243674369853e) (w 0x15a40da44478df6 0xfc61f883128ad3 0x2be211cc54f0471 0x12f447a472d809a)))) (q (q (q (w 0x32446ca47478ac6 0x110e2218bd08eff 0x80216cc2d91c15 0x26b45f447d3843a) (w 0x22b629480489157 0x29b23cbc79702f5 0x5041ba41e183c2 0x7841ba426584ca)) (q (w 0x19042f541e18676 0x223220ec41d0cde 0xfd214fc29f074a 0x2d0c1fa43a58646) (w 0x36dc245488d85a2 0xa7c37348bb8c82 0x94234429f92da 0x9619d89e90ca2))) (q (q (w 0x12a2234c0dd053d 0xee2182c305060e 0x33421dcc38d0e52 0x1b4c2ee89a7061a) (w 0x2142186c5d30c2e 0x45c66244a9842a 0x22f6000896c90a3 0x22fe1c68e0d125d)) (q (w 0x22260548c431111 0x61a464c4bd0b2d 0x13ec30941878c82 0x22240548523097a) (w 0x136c3094187830e 0x19244ff8487097e 0x310c29186c90842 0x61e0c388890152)))))) (q (q (q (q (q (w 0x124425e84dd0c25 0x2a42918889030e 0x120403d840a830f 0x158c00944918916) (w 0x124427d8c6f097a 0x61c0548d550c82 0x23433d46498842 0x129420784870b2e)) (q (w 0x12f428786490816 0x31bc6aa86410922 0x2a40c3873110a2 0x19b452d40a98842) (w 0x158c0c3c5971af2 0x120425e850f09f6 0x31fa248c6410842 0x148c2b38cc51bd6))) (q (q (w 0x362460285970acf 0x4324c4a308c2 0x1cc62dd84910a6a 0x10841ce8d33030d) (w 0x95a224c4490c82 0x2a041f580330666 0x11245f686410ade 0x3742dd83eb9792)) (q (w 0x161c0af47318e62 0x2144324849090a3 0x5420546498e62 0x17546c48ba70056) (w 0x22a46f98585183a 0x33122eac4910c92 0x108404380290f4a 0xb9415482568c93)))) (q (q (q (w 0x158c2cb856f1502 0x168422486410c92 0x158c46442e58baa 0x168422482e50916) (w 0xb9632084210baa 0x11821f5c5a107d5 0x339a224c49b180a 0x138c35382570552)) (q (w 0x118423c86490946 0x124432084211366 0x159c0c342a987d6 0x1904154844b1c0e) (w 0xfac17284910892 0xfac172896d0002 0xaa46c48c1c8553 0xaa60d683eb0922))) (q (q (w 0x1f420e88a90b2d 0x331424688a30d92 0xaa4005887f08b2 0xaa632080a90842) (w 0x1b242928d83024d 0x1084154852b0a66 0x4a154c6410152 0x103420e807d07c6)) (q (w 0x179436485230c0a 0x1904210852b157e 0x13ec6ba42e58552 0x14943098605081a) (w 0xcb21f1c6410842 0xff2196c01309f6 0x144c350808f0556 0x121c2408a610bd6))))) (q (q (q (q (w 0x73c0e6840b081e 0x2a41f18cc50222 0xb942c88583065a 0x73621086410552) (w 0x160c0e686491175 0x190421082a905ca 0xcb421284a0839b 0x33142ef86c90c26)) (q (w 0x2194320812314ba 0x61a0e7c421039a 0x1034240852b0a1e 0x1904205849d0942) (w 0x73c21081cd10ca 0xcb42828dac830f 0x109436487d4839f 0x10840e781868553))) (q (q (w 0x61e32081cd0552 0x73655786071245 0x61c29185630a55 0x387c44d41878842) (w 0x149429186128553 0xb960fe88ca8557 0x1cf2196c13b0c61 0xf8e36186f9083a)) (q (w 0xd1c41a82810965 0xf1407f832c87d7 0x353c6b643fd840a 0x141c11c441d894e) (w 0xe241e742398a9e 0x33dc0c387448713 0x10863a0809c879f 0x10964a38a2b134d)))) (q (q (q (w 0x5aa224c5a10101 0x31744b6416b801a 0xe840f1444b92be 0x2c0b58e048743) (w 0x12363978d0488b3 0x1de2248c3e71389 0x129e3e784f70f5e 0x138e080806516bd)) (q (w 0x13de0378a930ea9 0x2be2292c6e903c5 0x16842048c2308a2 0xe5c41884950faa) (w 0x2fb22b3c5210f1a 0x1fa446f868f03a2 0xe5c05d800b162e 0x1e342618521023a))) (q (q (w 0x130e2348567038e 0x16041e48569043d 0x1e340e387e90812 0x55608e839702aa) (w 0x6540e3c05115f1 0x159e08e839702b2 0x159c0aa842b0985 0x78a215c4690f1a)) (q (w 0x16041b542bb8576 0x15a6441871a8987 0x1a62125c24b03c5 0x1c74215456f82b6) (w 0x4742b383308bab 0x4540e88331872e 0x2f422eac4690baa 0x159c0aa45e58efa))))))) (q (q (q (q (q (q (w 0x53c0ac894e82ab 0x2142e38e04829f 0x46400581950056 0x8060c282008057) (w 0xfc22b3c883176d 0xa2c32f86cf0e32 0x159c124825506c2 0x8040cc821d018a)) (q (w 0x2c08c802b0a8a 0xe5c2da85b102aa 0x1c6a015c4650ade 0x7442c085bb0d5e) (w 0x464232802b0d22 0x12745688dd0818b 0x6d410f80c5029e 0x16042da85ab01b2))) (q (q (w 0x119401586910792 0x1754234842b025a 0x1ce10e80728057 0xae234802b0661) (w 0xe5c1a48a8d07e9 0x12540b740c58d1a 0x12a40158535072e 0x2b2c6268193072e)) (q (w 0x1eb208cc3970442 0x24a0aac221072e 0xe5c46f8151189a 0x24e08c81550442) (w 0x8841cb81b308c9 0x145a049c0c50126 0x2b7c35584dd030e 0x11943e9868b150e)))) (q (q (q (w 0x24c06281d107a6 0x46606283c9151a 0x9042dc856b0d09 0x179c2b4415189ba) (w 0x36840a886a90cfa 0xac29a84650d16 0x24c06281d107a6 0x2a341cb8a270232)) (q (w 0x171a049c0c50792 0x466299852d16d6 0x21c20a8c267040d 0x3bc46588af03f2) (w 0x5560c3895681df 0x1a620b7c1871305 0x327a0c9c86f11da 0x2a1a0d9c093068e))) (q (q (w 0xf4c32981b3061e 0x2a3402981d10dba 0x119459284630792 0xf41a38397018a) (w 0x30c0c941b38126 0x45438e80930366 0x27ea061c0c503a2 0x15943e183eb0946)) (q (w 0x257c054811916d6 0x16040e8802b0a6a 0x2c941e988a100a6 0xd1c1cb80c508ca) (w 0x45609680c30126 0x2a3434583870999 0x14c1e483d303a2 0x3142328b25025a))))) (q (q (q (q (w 0x30c0498347072e 0xcaa029c11508c6 0x14e02980930442 0x78a049c20f02b9) (w 0x474029407980f2 0x1cd40f081be80a7 0x24946f489708187 0x1c745e28930818b)) (q (w 0x4c645892f124a 0x32642d5819b176a 0x65c1108a4702b2 0x4565ed8a4702b2) (w 0x8dc0f183330561 0x26142ab8425045e 0x466029871d12c2 0x1e2c5218b5913ad))) (q (q (w 0x25cc6598971055a 0x14c6bb811912f6 0xbac394411d8442 0x78c19988450562) (w 0x262402989831bd2 0x37b2096cc9912be 0x26ac06141938666 0x3834061c78b0f26)) (q (w 0x1d1c0c981e304ce 0x3640968d990a56 0x14c1e2857d0b56 0x22dc0ca80f503ea) (w 0x262470088d1180e 0x8844bc81150216 0x10bc0ac8c99032e 0x271a02dc05b09c2)))) (q (q (q (w 0x14ac2d58013098a 0x138402d89950e9a 0x16e0ac8af91932 0xf3a096c2b703c5) (w 0x4620c9c61508ae 0x4c6cc84c5138e 0x4540c985ab0b62 0x5640ca80f50216)) (q (w 0x4660cd852b00b6 0x1c640f1891d0d51 0x131408e8e090df6 0x1cf42088d990976) (w 0x32cc15687911006 0x476110897b00a6 0x26404d826b1265 0x70c0cf819d03c2))) (q (q (w 0x4742958575037e 0x2be44d58735085e 0x16c43c587930336 0x25ec1e282ad0b56) (w 0x3d40fa803b000a 0x5c44f38053032a 0x25d403988711966 0x5640cb822112e6)) (q (w 0x363c4e3411d8216 0x16ac2d8873d19b6 0x65c110811d0367 0x303c2e2411d82b2) (w 0x252c4b085570dc2 0x4c0c9858f0e3a 0x15d42b185b10336 0x1cc085811d0232)))))) (q (q (q (q (q (w 0x1b540ac819703ea 0x16e029811500b6 0x2be2039ca5903c5 0x2f6c0ac805b1442) (w 0x4663bb8a7080b7 0x1e441f383e90e46 0x27a44f986ff096a 0x3d408b8597167e)) (q (w 0x185c19d8ad90a56 0x4761338855046e 0x64e204840b19bd 0x10bc21b8c8f12e5) (w 0x14ec0dac23712e2 0x154468d88370fba 0x36d40118c5a83c3 0x7e61b6800304ce))) (q (q (w 0x34a461c84db0d55 0x8063158c8f0d06 0x25cc10fcc3907f1 0x22bc447821703f2) (w 0xfc1dd82610ef6 0x269c0768a691856 0x1b544ba836d0006 0x2f7441b87750c52)) (q (w 0x210439b8b2d0f3e 0x7e619d85511a36 0x6d45e8820112e5 0x8dc0f089710d76) (w 0x346c41b8a4303f2 0x18a423185350aa2 0x18ac56f873c836b 0x32cc1fc41e188aa)))) (q (q (q (w 0xf143bd8875111e 0x8dc49d89751856 0x36ac1dd833b13d2 0x1e7c39b80ed165a) (w 0x1b5419d8d1b1082 0x8dc3fa89790c52 0x42c6d184c683f3 0x15742d8888f0a42)) (q (w 0x7843fa897908c6 0x9563418c390b56 0x12fc130c5b10e79 0x16ac61c8add0872) (w 0x7dc1ea88ae856f 0x1bc0998c3503ea 0x24940fc802b111e 0x1fd44bc86d103c6))) (q (q (w 0xfd459284648057 0x56c11241f9870a 0x223a187c3fb06f6 0x3bc187838d1952) (w 0x3be1dd83d9115e 0xe3412d898f0449 0x3bc1fc83f505ee 0x1304286887100da)) (q (w 0x8dc33b86a9097a 0xe02077c97103c6 0x3bc09c828318ca 0x1b1436386fb03f2) (w 0x14d438d802b0d86 0x34e44b889f712f6 0x1fd44bc8c3903c2 0x1cf4360895704aa))))) (q (q (q (q (w 0x1a0c2d582b70b62 0xf8a015c5b51196 0xac31582011936 0x3be341871b0d86) (w 0x2b7c54f84dd0e79 0x1a0c38d86f91872 0x9560a1879483c3 0x7e41c68ac3111d)) (q (w 0x20dc3ba8255124a 0x14441fa86e11082 0x232c59e86a904be 0x126c2db84e109ba) (w 0x57c4bd86d11872 0x25c4341871b0d8e 0x78431a8b2912ae 0x34e40f1802b12c6))) (q (q (w 0x96e3fa897901de 0x2b0c447838d144d 0x2cf4420825f0eea 0x2aac0fc845d1a36) (w 0x2ca44ab871b0d8e 0x78c3fa897912c6 0x1d4c194857283f3 0x8a40298841111e)) (q (w 0x16e40fc8925036a 0x25ec61c81e304b6 0x1c6c37c86c502be 0x255c07789710d06) (w 0x258c0f086351652 0x18dc3fa89790056 0x5544b8402b83c2 0x7861c68bee81df)))) (q (q (q (w 0x7e62e987870885 0xb4212dc67507b5 0x1a2c32f82ab0206 0x2be2081c9f70ce6) (w 0x190c4fe42b78252 0x64e04681928653 0x2312143c635050d 0xa1c281811d0b6a)) (q (w 0x3d421285571a8a 0x291c297882f06da 0x2074207823717ca 0x1284206840b0002) (w 0x189424e84a50812 0x20ba08ec1e30fde 0x107c0f142878e3a 0xe8c19c87ef01fe))) (q (q (w 0x1a6c36781470732 0x103c149855901c6 0x814379840d0812 0x51e40a8da5105e) (w 0x185c41180ff1571 0x1fbc08184470da6 0x20ec65d8a0905a2 0x16d446280e3176e)) (q (w 0x253c000855b103a 0x96c00b8205028e 0x27dc3798c63104a 0x20bc250840d081e) (w 0x1ca2081c8151b4a 0x210439b83590776 0x1fe42ab8623128e 0x20bc3f7811d0326))))))))) (q (q (q (q (q (q (q (q (w 0x253c36a88151b4a 0x3d4029833b1932 0x18542ab8424823b 0x17c433d87f9045e) (w 0x4741948d6b0cda 0x20745238ad901ea 0x14c64c894f0002 0x36944178103112e)) (q (w 0x12942508409081e 0x78a081c815093a 0x14c4c9411d8c9e 0x64e0908412828f) (w 0x30aa12dc515096d 0x126c61e43298db2 0xd8628684068663 0xbea1cbc5531b39))) (q (q (w 0x8644f642fb8c4e 0xf3e2a585cc8747 0x205a1eac3470965 0x39c5fe43db8aba) (w 0xf8e2ad871081cf 0xdba1f5c6211169 0x185c3e0436f8caa 0xa6e36b829a880f)) (q (w 0x22fa209c55d0f6d 0x1574016442b9932 0x10e62ac8594805b 0x76a002c0050011) (w 0xe9c0f14009821e 0x19340f1410f8dd6 0xc9e19381e283b7 0x78a122c24503c5)))) (q (q (q (w 0xc740f142438486 0xcce19981e2863b 0x78a1d3c64303c5 0xe2c0f144438c6e) (w 0xe561ca81e28717 0x78a19ac33503c5 0x22c0f140898112 0x23604681e28117)) (q (w 0x78a041c08303c5 0x1d40f1407f80fe 0x1f603e81e280eb 0x78a124c24903c5) (w 0xabc0f143918722 0x9d613a81e2855f 0x78a13bc27703c5 0x9f40f1427f84fe))) (q (q (w 0x91e12381e284fb 0x78a043c08703c5 0x9ec0f142a7854e 0xace15981e284f7) (w 0x78a158c2b103c5 0xad40f142b98572 0xa2e147828a83c7 0x962144c28f0511)) (q (w 0xa3c12b4259851e 0x23e147808e84af 0xea204ac28f0129 0x2904093428f851e) (w 0x1c7408142b595b2 0x115e2d0882e8753 0x12564a7845d8752 0x102c64744a58c7e))))) (q (q (q (q (w 0x12de0c387f88967 0x20ba25fc24b0bdd 0x130646283a90b46 0x1304266c6e3129d) (w 0xf5441144c1894a 0x97c5a488250eaa 0x17bc117840b053a 0x1bc2528409081e)) (q (w 0x33a226dc0531056 0x253c36885038aba 0x20f464786e5104a 0x14c41584db0e46) (w 0x136e252840b0206 0x17ac2f782ef04ad 0x102420784db0a77 0xccc15c44db894a))) (q (q (w 0x253c5f585fe8a8b 0x10342a481290dc6 0x129425f86d90816 0x1564081840f0812) (w 0x1306260882b03fe 0x43e252810f0929 0x209224ac4db0981 0x102c24a861d191e)) (q (w 0x1332205c4b708ae 0x9f43074495894a 0x1254029840a8983 0x1294204840f0a76) (w 0x1254087840a894b 0x22c3b0410f894a 0x1e0c064440b823a 0x1444345822301a6)))) (q (q (q (w 0x1bfc35686ab05ea 0x1454250849d0206 0x6240c582ba892b 0x210439b8a688313) (w 0xd5c38283ac8317 0x207452882df04c6 0xca441186671842 0x8dc63d802507c2)) (q (w 0x40c36887eb07fe 0x174c3ff85f50ff2 0x12861d08852875b 0xea441744a58666) (w 0xccc5e98286899b 0x207226dc1030742 0x159608182870b42 0x189431484b70fdd))) (q (q (w 0x327411a8c32896f 0xf1407a835506b2 0x20bc60b80170a5e 0x10dc39b8a430752) (w 0x20944208837081a 0x14ec2a8862b0dc2 0x1fac1ff81870ff2 0x40c368840f0812)) (q (w 0x159e2b284db096e 0x208c412838d0545 0x1dd439b8373075a 0x154437088411072) (w 0x12dc36887eb08c6 0x159c3f7856509b6 0x102460b80170442 0x50c56b43ad8206)))))) (q (q (q (q (q (w 0x16a40d888c5104a 0xeb43fc80f11046 0x290c4d584db0aca 0x29a21d6c103050e) (w 0x305c4118017078a 0x1c742a8882f01e2 0xeb43c588370dc2 0x15942b387ef046e)) (q (w 0x1b4420484db096e 0x12fa1d6c0530206 0x32644a744bf874e 0x18fc29d43ad875a) (w 0x159620785ec89b7 0x14841d684090569 0x253c0d687f8856b 0xad4417855b0ab2))) (q (q (w 0x13da2b3c3ad1056 0xe7c411826702e6 0x8dc371864b0ff2 0x3d429284db0fde) (w 0x10243fa8ad9104a 0x159c1d6882b081e 0x9f41c5837e89ef 0x159622185648acf)) (q (w 0xea627b83a9129d 0xad61d482b5105d 0x376c08282ab0a55 0xaae20485890436) (w 0x231409a81f70f1d 0xad440e85550b52 0xf141d6882b01fe 0x1f240ed43a98206)))) (q (q (q (w 0xe7c41288230dc6 0xeb441587f50526 0x76c1d4894e83b7 0xad440e82ab002e) (w 0xaae1c583fa802f 0x1a7c2f843a98666 0xccc197853b04ae 0x133600b84cc89ef)) (q (w 0x1e0443185970a59 0x97c1bf884d093a 0x208c400838f0b5e 0x1bc3e488c50fde) (w 0x20942928a0d09b6 0x13344a787f50526 0x40c37f840f0812 0xad440e83ad1056))) (q (q (w 0x5b200bc017105e 0x76c4a742b583d6 0xe3e292894e83b7 0x43e0ed810f1039) (w 0x43c1c7804908ad 0x76c40e83ad1056 0x76e22e810f802e 0x12dc30b85651049)) (q (w 0x4ec2a0438f821e 0x20a222bc4370fba 0x195c203851b0a7e 0x1e9c21b8a430aaa) (w 0x11cc26a84078fba 0x2f5c18d845704de 0x20e43ff83ff086e 0x174c41f87c71486))))) (q (q (q (q (w 0x1b8441b8565104a 0xeb44158555071e 0x76c40e81030da2 0x321c14343ff821e) (w 0x1fe408e8409085e 0x28c4087810307fe 0x20ac2aa838f0dc2 0x207408186d1075a)) (q (w 0x208a143c10f03b6 0x5c1ff8287007a 0x12a40b64287821e 0x1c7441783850d32) (w 0x5c1d681031046 0x20ca0b6c1db021e 0x12a411188c50b16 0x20742aa80170fb6))) (q (q (w 0x20bc1d6882b03b6 0xffe08781030e3a 0x35c34182f50d51 0xeb437f80950b1a) (w 0x20bc11185150dba 0x115e08781030e3a 0x115c0d886611049 0x2a3438e882f092a)) (q (w 0x5c207840d088e 0x20ac3f7828702da 0x76c40e8103075a 0x16a4462440d821e) (w 0x1d4c20688330b16 0x15541c786e11082 0x4ec3f782870da2 0x20ac0ed881d02da)))) (q (q (q (w 0x40c38e882f075a 0x79c1ff416d821e 0x1b844208753070a 0x40c3688555096e) (w 0x103c00b816d097e 0x20741d6882b0812 0xcaa081c10f03b6 0xa1e1c2836303ea)) (q (w 0x208c3e484b31049 0x61c25f87f90206 0x5c0ed881d02da 0x102420783ad1056) (w 0x1b840408b9282db 0x76e1ca80768103 0x261437080db044d 0x47415d43639726))) (q (q (w 0x1dc11b8333071f 0xeb61178187130a 0x24c41ffc25f04a9 0xccc08e838b03c6) (w 0x8dc1c289308813 0x8bc1d684090cc2 0x147439787b50706 0x17fc02e801b1b72)) (q (w 0x4d44a881ff186a 0x1f7441c87ff130a 0x35bc2aa86e1106e 0x25840c38b930bea) (w 0x139c65c43838a6a 0x88c12d8ddb089a 0x143c02e806910f2 0x16746ed8cb8875b))))))) (q (q (q (q (q (q (w 0x36ec46989d30b4e 0x8a44208753075a 0x61c14a89851172 0x25ec0e089950aaa) (w 0x2e4c0fa8c34875b 0x25ea204c3311bb6 0x102465c440d8b4a 0x26544b7855512f6)) (q (w 0x4ec206859b0382 0x262c037862912f6 0x24c41d689610f92 0x3f44b78077070a) (w 0x7060e0899503b6 0x4040be801d06b5 0xeb61c58544803b 0x40a204c3911619))) (q (q (w 0x1fd44c3410384f6 0xe541fa440d931a 0x1fd464c8892881f 0xc9c18e82d0889b) (w 0x1176005866a88af 0xb8424ac43704a5 0x14c224ec95f12da 0x12ce29084290242)) (q (w 0x12de13e838b06f1 0x12fe33784270be5 0x133619983a70d59 0x133224ac7dd0929) (w 0x37ea266c5090cde 0x1ee414441d783ae 0x16a46a0899e89ab 0xbb4017825689b7)))) (q (q (q (w 0x2482017c5f1099e 0xbb6491892918ba 0xba261c1230985 0x324a017c5090cde) (w 0x55c0b64515821a 0x14520cbcb39032e 0xfcc0b64515829a 0x4240b64197832e)) (q (w 0x85c5ec8b15037a 0x7ba084c15b071a 0x225a0dec15b0106 0x16a0f7c57f0b0a) (w 0x30840de853f80f2 0x5a41bf41bd8a42 0x4340b6456584f6 0x15ae2d88cda8ad3))) (q (q (w 0x15be0af85210a56 0x18943958bf30919 0x3e419f835a891b 0x104022817c86b7) (w 0x158c07085328083 0x1f4043873d105e 0x1204243850509f6 0x21e2d5873c808b)) (q (w 0x15fe20d80e18b62 0x1cf401485630a65 0x13ec289804d011e 0x120424380450a0a) (w 0x18d4316844f0afe 0x191c026816c8053 0x1cf425e848315f2 0x1484295852f0ac6))))) (q (q (q (q (w 0x2da047c95712c6 0x232426486fb0e32 0x39408886cf0b2e 0x13ec24140b78ac6) (w 0x5b457c808f009a 0x258c29080b71442 0x4cc0db408f92ae 0x23c29540b79196)) (q (w 0x258c014865f0a42 0x255c0c381710aaa 0x258a014c55b0aba 0x23e2ad855518d6) (w 0x3963f68865105d 0x1cf2088cdd31921 0x2972243ca5d0bbe 0x16c4088841b0052))) (q (q (w 0x15744ab855512c6 0xe744bd40298dfe 0x16c42d5873d0052 0x15542ae896312ae) (w 0x44608b84868053 0x23410b83a10331 0xe345874487822e 0x2acc4f88daa89f7)) (q (w 0x215413381430e12 0x16dc46584fb124a 0x121c10b802b12e6 0x25ec4b180a912e2) (w 0x45c52e80e102be 0x223c02981118222 0x16c44b144878052 0x6422c7c963010e)))) (q (q (q (w 0x64c611802b042e 0x45c290849f0936 0x2ca444789630b1e 0x25e2014c029090e) (w 0x6b44bc41919932 0x249224fc029090f 0x2cfc52483391c22 0x10446cc89710a4a)) (q (w 0x164407a81230a56 0x300422f873d0eb2 0x25cc57c822b085e 0x163e29087f50b56) (w 0x18642e9856d0a49 0x366438b8971124a 0x164407a852b0822 0x16c439e81930eb2))) (q (q (w 0x255c29087f512e6 0x25e40c7858f0b56 0x127e014849f0b1f 0x16562a9848712ad) (w 0xa424f8963111e 0xdd429b8bd0893f 0x14de13389ab1486 0xa44bc8c99093d)) (q (w 0x164421385328053 0x6ce29081b2893f 0x36645e885d10a75 0x308c3c58bb51486) (w 0xb0c07a811b055a 0x14842d581b312f6 0x1b8c4bc8dbf12c6 0x118c0628029115e)))))) (q (q (q (q (q (w 0xb0a062c36d0c42 0x2be40ac8da30366 0x16ac29080c5085e 0xa43718dbf12c6) (w 0xfb449240c588c6 0x36fc4b18521018a 0x31623185f50dc6 0xf144bd856b13b1)) (q (w 0xac4b941b38776 0x36fc4b181b3018a 0xa445784630dc6 0x73c2308480818b) (w 0xab639e841b0a0a 0x11d4492890b1915 0x1044345805d0512 0x12045268b8d0912))) (q (q (w 0x28621b6c97312e2 0x304c492833916ce 0x3824403873706e6 0x25d4208842308fa) (w 0x2a44b889730c36 0x368c230836d0a5e 0x148c1e286db046e 0x25c44bd8963055a)) (q (w 0x14dc3c543ed8152 0x186c2e9833b1b56 0x19fc405822688fb 0x158c38d825f06ba) (w 0x2c03d8b671916 0x186c15686f907da 0x25c44bd8973078a 0x137437e42ad8152)))) (q (q (q (w 0x25c423e8925055a 0xac4b989630152 0x25ec1e280c512ae 0x25e40af8029115e) (w 0x196c35642ad8dc6 0x14cc50c84c9124a 0x10bc02e854716ee 0x73c1b6848b1b46)) (q (w 0x1cf41ce841b0a0a 0x25cc15685b10b56 0x25c411b86db0056 0x31606289570152) (w 0x9943c58a4303f1 0x73e19d8dab1b5e 0xe3423d8dc50229 0x1ea40e7892502b6))) (q (q (w 0x1634231855f0fce 0x1b7430a81710bb2 0x4564b985210a6a 0x19fc70683710c05) (w 0x1a7464586a9124a 0x3664337852b097a 0x2be45da842f0e7a 0x46c6d18c230336)) (q (w 0x25c42d582c301ea 0x31430a8973022a 0xa445781b30a42 0xac4bd85b51196) (w 0x42c66d8d1e822b 0x16320e7c5210b62 0x16ac57c8d9908a2 0x14ac01a8da31846))))) (q (q (q (q (w 0x73c2d88cdb0a5a 0x1b740628521022a 0x1b1c5ac8226822b 0x73e6458a1904be) (w 0x29ac1ae880b1942 0x28620fcc0a912e2 0x1b1436386f9076e 0x7e42518240855b)) (q (w 0x24941c6869d144e 0x25c4015897308fa 0x2ca44bd80a9078a 0x22bc08a896302be) (w 0x64406286150052 0x4561448378818b 0x255a062c0c500a5 0x9fc30841f98152))) (q (q (w 0x9ec645435d88a6 0xbac1fa436d82ae 0x117415d837184ba 0x2340158333023a) (w 0x14c4b18dbf0152 0xede64c80c50742 0xc3c51984510519 0xf942d583b10e7a)) (q (w 0x38c175821d0f72 0xae415d83f507f6 0x14c046811d0172 0xe841998a270056) (w 0xfb60cd828c861f 0x119c1758d1113ad 0x1e44521880319a2 0xe9c53489710f16)))) (q (q (q (w 0xfb415882b9045e 0x1b541fa80e30f72 0x6cc4b9861d0666 0x6f44928521115e) (w 0xe84014830f12ae 0x14c01583b7018a 0x31120decc9912f2 0x6f404180791846)) (q (w 0xa4015830f0a42 0x120a062c3b7018a 0xe7420d852b1192 0x16c429085ab0e7a) (w 0x113c32f8416837b 0x61c66d834b0586 0x11444028a211012 0x16c429087d5037a))) (q (q (w 0x4745848086837b 0x382043c9570b62 0x11e4356808f0992 0x15744ab811d08ee) (w 0x112047c0c5111e 0x16c42d58af91a42 0x255c199808f023a 0x223c29289790aba)) (q (w 0x25e42ae8087018a 0x116062888f0a4a 0x840cf80df04c5 0x7dc0e181bf02ee) (w 0x16d44bd88cb0e0e 0x2bb466882d90ade 0x1d4439a82a1053a 0x1e443c987231006)))))))) (q (q (q (q (q (q (w 0x25c411b85d306aa 0xac0c389730bc2 0x24ec07f81b30daa 0x1740d6897912ea) (w 0x114439640878afe 0x21e2bf808701ca 0x200c4eb875f15d9 0xd543c587911486)) (q (w 0x14144b8869d046e 0x10bc30f81871612 0x384500854912e6 0x6cc07f80870a42) (w 0x151c0d689790daa 0x16ac26b873c811f 0x16c404381bd011e 0x218c3ac4087915e))) (q (q (w 0x16c42da873d08b2 0x1fd42d5852115f2 0x1d6443f845e811f 0xe6404782610936) (w 0x1fd437385ab073e 0x21c4ab855d12f2 0x3144478029008a 0x15542ca40298a42)) (q (w 0x314447802912c6 0x11633b86a88053 0xe34005884b00b5 0xe8429f40878a42) (w 0x2d12047c00b0a42 0xc9c12e40c58bca 0x14c22e82b9025a 0xd3422b40e18152)))) (q (q (q (w 0x3961c884090572 0x3112096c63f097d 0x1340e341b38a42 0xdfc13a82d0809b) (w 0x6420dec37b069a 0x110c15c41918dba 0x7e44b841c784fa 0x6444bc822716a2)) (q (w 0x47422e8b6683f3 0x368c1d0808d032a 0x1cec640419586da 0x97c5ac81f8844f) (w 0x187c50c8c8b0d8e 0xa467488371486 0x25ec368802b12e6 0x6444bc853502be))) (q (q (w 0x2a40da895684c3 0x984492802512e2 0x210439b87750252 0x20dc52188390ffe) (w 0x25cc014805319d2 0x57c4bd86d10056 0x960c889790a6a 0x1c6c1fd88530559)) (q (w 0x7e433f81e9036b 0xe3441b8a430c3e 0x1e7c0128ad7124a 0x1b440148ce91082) (w 0x25cc29a815f12f6 0x6444bc80530056 0x355462e895683f3 0x20bc0fc825f109a))))) (q (q (q (q (w 0xe341308157029a 0x1f740128ad7124a 0x33a442088370f3e 0x57c4bd86d10052) (w 0x14c0c889790a6a 0xac2012c02b12e6 0x20c19983ad0bd2 0x6546d1814d105e)) (q (w 0x14d41b68c8b109a 0x53601283a10056 0xe84046811d01c1 0x64446a897881c3) (w 0x25cc21b80530052 0xccc51341578056 0x232c130c3a103f3 0x3844ab81570286))) (q (q (w 0xac29a814d124a 0x1512070c25f004a 0x185430e8957011a 0x6444bc825f01c2) (w 0x941d0802b12e6 0x25e40548a0a81c3 0xa42054c02b0322 0xcec4a383c5045e)) (q (w 0x47449288af0576 0x2a40ca81110666 0x1b440148957011a 0x25e429a815f12f6) (w 0xe8401580530322 0x30641ab40a9804a 0x210441b87371486 0xa415d822f0dc2)))) (q (q (q (w 0x187421b80e10da2 0xf1401589730152 0x941d08853115e 0x25e40af897b00a6) (w 0x2942088c5350322 0xa41d389710292 0x2a430e80e10da2 0x25ec012802b12e6)) (q (w 0x14d40c8897902be 0x24940a1815681c3 0x1e4041816d0736 0x98446580e10222) (w 0x25cc054861d004a 0xccc0c889790056 0x34ac1aa4025804a 0x199c11d85dc8153))) (q (q (w 0xd4c38640e18db2 0x1ac43ff88490bba 0x552088c6bb0d6e 0xac4b98a0b0c3a) (w 0x5360948d848293 0x29c414e805f0f09 0xef401f80fb0cba 0x8dc4f480ed0782)) (q (w 0x1cdc4c087751b56 0xe84158403f8676 0x2b5c041825f0666 0xcec0948c2306ea) (w 0x23c0d9405f80a6 0x1d6439e40ed861e 0x14842d58bb501f7 0xd5c07a822f00be)))))) (q (q (q (q (w 0x21043cf87370ae2 0x1b44014833b128e 0x14c1dd802b12e6 0x25c46cc85f080bf) (w 0x1b8441b8a43039e 0xbcc1c68cb50052 0xb442d585b105d6 0x2864363834d176e)) (q (w 0x1b4402f892502b6 0x2b8a02fc02b12e6 0x61c3d889570602 0x18042fe89710082) (w 0xe2c12f82370462 0xce435e837b0702 0x25d449d835906aa 0x10601589730052))) (q (q (w 0x2edc37c85b101f5 0x3d407f88af1602 0x3ee1dd85210082 0x2edc37c85b10325) (w 0x232c4dc88af1602 0x5840b48167105e 0x1cdc52180fb0252 0x210441b87530eea)) (q (w 0x223c3688029128e 0xc8413a40fb80be 0x11941ea81f50252 0x3ec01e832b0d32) (w 0x17c44786d10052 0x55607a82c281f7 0x16ac0fb86c51572 0x16d44578bb71196)))) (q (q (w 0x1b44014858108ca 0x17c44780fb124a 0x8ec4b8415792f6 0x18e41f383a711c2) (w 0x1cf40998c9715be 0x16d437c85b11196 0xbe41918bb70d16 0x3e408088af1602)) (q (w 0x383419d86f714d2 0x21043cf873702ae 0x223c07d89250dc2 0x25d449d83bb00be) (w 0x25cc4bd86d10052 0x5f8056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,17614015387373118663031096323856187396),(3,70126220951341722898841734),(4,5091471663012079732910647523049612),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496821),(14,6247675439408809938029185572454405),(15,1459208065542299657),(17,10920940888539839766533),(18,123155570753623),(19,16711417908),(20,15033172057),(21,15503982688),(22,299616552193082397920147456017),(23,567044850603538130252585148457),(26,14765670533),(30,100613434703924),(31,71946919705895337599390024097098702877),(32,267915541323615244031817646409146053463495906739560468),(33,886396201694690895436865437737),(34,1071971074282225837),(36,8412152194057900466201),(38,14429528199),(41,1253428),(45,64987511265543729355743364),(47,76170591745444491740119136),(56,178283314408939000453610389508),(57,905324691312410664),(58,79723788034088),(59,9298122884633263546420),(60,84121834545192),(62,110510113611816),(63,79723788017704),(64,13872978481800488484952),(65,84121834528808),(67,118209782161543),(68,84122371432488),(69,110510650499112),(70,110511187370024),(71,118207768748072),(73,905324690842787975),(74,7379382251952721133609),(78,1207024624592855044),(84,217895582757038162965036171272),(85,66498484023084433015996549),(87,36573843357940625566777352),(89,108313439338637),(90,1040449725382860936),(91,4543650971403954884886447343869977),(92,127557242003632),(93,1026936177184374916),(95,125357748543540),(96,69823804974946434722029711),(97,51343297467445340944379911182812946452),(98,257522661627091298389806456873),(102,11678179471),(103,1040449724912705683),(108,136353871921272),(109,3088743),(110,14362288214),(112,107599010100150317097590829),(113,2072765),(114,70125630461850188782829608),(115,124259512000659),(116,16980222109),(117,1040457422702567571),(118,569520125849975943047064322088),(119,123152013983816),(120,123707340038216),(121,801725406134829203),(126,138546787024920),(129,824250550828695592),(130,123709823770784),(131,15504023735),(132,118209782194329),(133,1040449725516685447),(135,80273342496888),(136,8458074322377402419131193340895253),(137,10000425012),(138,69520023853916902682312745),(140,402914927679365975791050091122586361864230),(142,15638011944),(143,767554863178799545422083964932),(145,10537312308),(146,10000310324),(147,5756068780064155664437),(149,14647012049144898576388),(150,136904567267492),(151,3247018787734326247443),(155,255042247154292218702101422087),(156,1017928976788996268),(163,8321925144),(164,123153423343712),(165,9150301217023463555192),(166,100616454430743),(167,9150553418602596302968),(168,299614738804488115303301324822),(170,9298167939327006572565),(174,7416419867934277705863),(178,1139538264443338916),(181,819742003801809029),(182,9798992004),(183,136352931709028),(185,250085952861235343942901571609),(186,102816686727334),(195,1876169),(196,70124191530241297738801192),(197,13909367482122817151012),(199,2039860),(201,119860593139845),(203,6789226065828122869892),(205,118211594215559),(209,1117012568382709880),(210,13171371602989692387336),(211,2454458795566284595239092087848977),(214,2040009),(215,125908847091913),(216,15503990985),(217,1035946125218201734),(218,76171108294808207636168857),(219,31133566345106709893292054),(220,102265185853586),(221,812120101421584147896101838865),(222,828762948294066216),(224,1135024762163822644),(226,75564800543957035869511829),(227,8523224525002375233576),(228,76170591758966837843533957),(229,9298190405637694103591),(230,963870386418819095),(231,108205613052973503312879717),(232,16980090932),(234,6715339975152680247319),(235,544756487331861543921902518407),(236,990889235472162964),(237,9298122851647712821288),(240,118209782268057),(241,8560081975006121230376),(242,9150553400454211117079),(243,12281348119),(244,1949873),(247,1013431426018902040),(248,13208413748962578186278),(249,932333094467485846),(252,101165741318184),(256,127008962691272),(259,299614738804488115303301300246),(261,5030552625516973389041000359534712),(264,106389051208817216424509457),(271,15503687840),(275,3910993502291873857566),(276,1693419987123503145),(277,14430101654),(278,1134989028707237940),(284,6937277362911205783907758458003481),(287,2072783),(288,1008927826928844958),(289,95118829191208),(290,95118829854760),(291,125905692565544),(292,90718635196456),(293,125905154768936),(294,767598994616229920364290162713),(295,84628386433217748785111057),(296,76170886965428710171680925),(297,12617969311017995591705),(298,15237406969483745345567),(299,774709854475821097),(300,1026915284114505769),(301,123704790073480),(302,1026915284114505781),(305,2150190453584585897409895756611588),(306,11437229051169969790983),(308,108203325431501441642864647),(311,68623504908040331697814292930874253321),(312,231979223474086451147102306175359783477467349650677764),(313,402911604467305548626650698080924291088388),(314,100617059360808),(315,96218475716648),(316,309511608144956658305802051592),(317,100616522227752),(318,127005875298344),(319,127004801294376),(322,1040455772629557383),(323,10331000888391159193608),(324,1035923583015108649),(325,1035927981061619753),(327,9150418326556760252457),(329,2039880),(330,15101141149),(331,120960708747417),(332,120960709066900),(333,8458074321168365905515481684746257),(335,14362280022),(337,127005942538400),(338,9150485859658302169097),(339,128104313167912),(340,9297843639466133823521),(341,100617126412328),(342,76171587910153572852138137),(343,128105520898088),(344,6789194543930004275240),(345,8560118009300832780328),(346,7895931626660713087110),(347,14430027799),(348,8560118009300832550952),(349,8560118009300698333224),(350,84625951183758698876117000),(351,93091900251237576014536729),(352,101166882168977),(353,9298167939327006572692),(354,9335079445720555003957),(355,83571205922840),(358,15571148983),(359,421967749342159459622661977496996930535428),(360,12483674284),(364,107598678058756990325628973),(365,107598678058756990325727277),(366,123705796829329),(367,2150190453584401461496005454520324),(368,1117010368754556953),(369,9298127355242910785559),(370,8264852966541776592913),(371,846777896223686708),(374,846820508001935232743172915222),(378,138554371768461),(381,89464237222577361268318233),(382,8783169758512061568340150718996521),(383,138003474841748),(386,36574101688949639504896047),(388,123708817088660),(389,12282208308),(390,484613268227680699450930671332025167978502),(395,14610298719827592028177),(396,846774596413063205),(397,812120101569158100485778120709),(398,11879702568),(399,2454458795566284451123904012009489),(402,7674633752569565028488),(403,11879686184),(404,1387177408666705956),(405,12282232884),(406,2535519104199723463555937063870484),(408,127008962724045),(409,1450024),(410,11879456808),(418,2150123606636259076194563082207236),(419,12282388532),(420,12550823988),(421,12013690932),(424,93091567993669817861349381),(429,11363716796101333032979),(430,8781695141206379520040),(431,139103590645948),(432,112710479126664),(433,5111731758259300095812543980437542),(434,846777896961998900),(435,828760198978109492),(436,136903559659545),(437,846777896022474804),(439,32946918338680239438708780),(440,8412544056711088996405),(441,8782545833105299738314094001070109),(446,968375087236694163),(449,5111474265823770230661596452216857),(450,12416639028),(451,9150616485490188025908),(452,139104932519988),(453,12416639016),(455,7416419876730706133032),(457,7181353014),(458,12415565864),(459,391853301903335431),(460,16711622708),(461,12282175635),(462,139102650998985),(463,2039991),(464,12416393256),(465,12349317265),(466,12617973935),(467,15638241320),(468,12282232872),(470,1044935730005082152),(471,127007083511974),(474,10330613570575056158737),(476,126456455159961),(483,123709487816756),(484,12685107252),(486,1139540462057152701),(487,99135754568063921825587208),(488,139102986289309),(489,12684992564),(490,12282282036),(491,2150158270771006118239077379776518),(493,99136381680793537099407385),(495,1135037413527888044),(496,4464598511229095051300),(497,36573843402988166981034006),(498,9298010295745312423989),(501,124825391341386643966189609),(502,8486470663287214555303),(503,1607818055877165076),(504,8781501455633728413838),(505,101167351799943),(510,309514329519489523862856769561),(511,15237762754406211051551),(512,8458022326779099100543935393898502),(513,309511608144956658305802092552),(514,100617059295385),(515,562166576816164867855144833048555854962692),(517,905332389907144744),(518,8053940326),(519,103365904597032),(521,299616552193082411114689667089),(524,1459221259950268420),(526,8296198800915111078605751807377433),(527,2048741269480584727788373781192724),(528,1783485376896278532),(530,36573843362456871457030164),(533,762626982664218128420459421716),(534,1026932878649892996),(540,20771337619650504671431755893536186393),(543,125908510998661),(544,1540314091594899507),(545,15638257704),(546,12027736547755672788998),(547,124258908332084),(548,2072801),(549,846825948168123464490605543446),(550,16710942744),(554,127008962699471),(555,12483698728),(558,8560325195776761331845),(560,1035945575865442438),(562,12685000756),(564,1753174),(566,812120101642945080629511397444),(568,7563957791726800871560),(570,287233222680611878381157646344),(574,255046176753645897292802596905),(575,113646406426018295895629848),(578,9298127371192272715900),(579,123158792175712),(582,3300675002831167039933717468502956377024643078),(583,5679698671254388260722213331869718),(584,11437373171306787676191),(585,287234733911821991750637297705),(586,124825391300854247319658521),(587,1035946125218472089),(588,15053020595190753755202),(590,846825948168123464490605076505),(591,125907839983764),(592,96767560589352),(594,10537345064),(595,29961965646353113882593930469805181605442566504464),(596,123707407458356),(599,968389382095954055),(601,990910129280098437),(603,127005875388456),(607,127558718431396),(608,8560329705973257527336),(609,101166076895284),(611,8412697197792869286036),(614,125909182554152),(616,1139540461989896337),(618,623991300008080946497585586217),(621,5030594690994314293510123682996232),(625,217895582757060687011158106117),(626,9298230997419579277477),(630,1117010918577856632),(635,8449626707038779244597),(636,8412661166796424061076),(637,100616052646041),(641,113643491678315166656962585),(643,12617982822367774367769),(648,1135037413527748797),(650,100616052613267),(654,1540279456911007763),(655,250090486997141690403250184197),(658,2039848),(659,881506399244266231986032812052),(660,127008962437172),(688,1130534363924848806),(690,968375087236440104),(691,127005875159080),(692,84122639843460),(694,257522057164172480027539349524),(697,84628017435285879810891796),(704,12684861492),(709,84628054184645643940839441),(710,9150634525732254580777),(711,8265109728903463632992),(729,14428971029),(735,11437229051169768464409),(747,828762947891413139),(749,711652309847171095),(752,1035953266741813289),(753,11363937507119301320757),(763,124825465155385087263957014),(764,71633319388158909175210025),(765,1040449724912705671),(767,299616552193149952464313827348),(769,108202919607636518030991401),(772,130857387212871),(773,1044961019980455988),(774,46528091514915948631836379312331939865),(790,127008023060630),(791,2048741269480584727788373311406100),(792,2535519096039289704697708442468372),(793,20770972434753861260879126160298131476),(796,36573806468968724037967894),(797,69823804911888343156179095),(798,562197647966791730944219014152751562432537),(802,113945095885355379520225302),(808,13134545706772720951337),(811,7261357684284088551168453196193858),(812,17281748995341499385620519706326933512),(814,2150098843603716459575852614696964),(815,15436906723),(816,36573806527533111514046489),(820,1639370194458083372),(828,968384431340593285),(830,1135037413527748780),(832,201218077605934),(841,257522057164172478927826223109),(842,2150128559605231334346751075393563),(843,886468435123296014099766976591),(844,12282150964),(845,2072760),(846,1908913),(858,126035128849273411609174061),(864,15503827145),(882,16712007732),(888,89464348038143194538647559),(891,93091900341310668878880793),(897,14942159953224739758086),(905,103366576562333),(906,84628054328772926644600837),(912,1751936540138848260),(913,3481897),(914,1769950938648330244),(915,1787965337157812228),(919,1842008532686258180),(921,130869466784905209873350673),(922,3514653),(923,3547445),(924,1860016886029533206),(925,1769972931565568044),(926,1008926177124515936),(929,3481873),(934,1139547059999326328),(936,3514649),(937,3547417),(938,89464311009554755215458329),(939,3416349),(940,14094540948),(941,262470492037476332793191841836),(942,3547421),(945,36573806527533662142373929),(946,900803498021822473),(949,93096623194273017586163732),(952,2048741269480584687254327867416598),(954,3547433),(955,4575283464424686755886),(957,1783483730447679532),(958,2941239),(959,74961518288809287799062648),(960,12349333661),(961,12617769105),(962,3910970979345934680080),(964,217896187293743957622208512008),(970,15237406969483745345558),(971,2352977409606350870395089460576276),(973,770029838001851637697752670233),(975,3547447),(976,828760199582089268),(977,36573843362459620236214292),(982,101165808361524),(985,287228688692211925017509961747),(988,1135011021691519029),(989,812120101089506725772310945817),(994,3481929),(995,3514697),(996,3800421132487614603289),(997,15385134047211947704346),(998,103366375145524),(999,14610298737421724516418),(1000,113945058924322584747499545),(1003,9298203975272059240620),(1005,12349341748),(1006,3383639),(1009,3514711),(1014,118210989957172),(1018,2040039),(1019,3514721),(1023,3416421),(1025,3481957),(1030,3481959),(1036,5679698654328172285917706078986265),(1043,16979845277),(1046,15237560107816880586802),(1057,9298194951023394496617),(1060,3416445),(1065,101166882201753),(1066,3984960646211910934569),(1068,455617249380772126981083553865),(1072,1265559879641620502),(1073,5756068781163868618805),(1076,103366442246196),(1077,2804229396311583113222),(1078,84628054139608548155506696),(1079,12282028084),(1087,702645114753835061),(1088,1031425481684066356),(1091,124825391300854247923982358),(1094,1126003273419391148),(1099,981897982155882520),(1102,124825391300854246111780895),(1103,255046176679795867854066466838),(1107,123709823721631),(1109,93997561472173032920522774),(1110,69822218027972258880102425),(1112,100615581917207),(1118,139104865665144),(1121,2040037),(1124,9298167940976811319452),(1131,299612018131026096292033249302),(1133,84628054238687739957616648),(1136,3456759802610970293228846808983953707041439748),(1137,56826646978078644729682147108987281412),(1138,127555160875089),(1141,9150233644883486449693),(1146,1117012568181407864),(1167,9150409303414520447096),(1179,72241878047169870420320452),(1180,1071984270032773325),(1184,16980345005),(1187,1693419987324829749),(1189,9298059812248247607377),(1191,1116972980930379896),(1205,11400231966485950660616),(1211,262470492037476332790507159556),(1216,11363649242107862032389),(1229,1860035030454681622),(1230,26599578080260235085398036),(1231,26599578080260235085398024),(1232,3579060201952221798408),(1233,12618009843414641926169),(1237,3383607),(1238,2547993),(1239,217896187293811511616619069460),(1240,7564052382712138514580),(1242,2109588490735310590562870363340808),(1243,12617752721),(1246,1540279456911220758),(1247,16846127252),(1248,123709152665801),(1249,1396149973036736534),(1252,2048763556934763688188181169250326),(1254,1022632168259496368033604354070),(1255,11363757328498918924313),(1258,828749752879464584),(1260,16980345020),(1262,1116981226327769118),(1263,2109588500407897883215809248133128),(1264,10330573015638421454853),(1266,101715094208552),(1267,88517128732696),(1268,11363649242107862130708),(1269,299616552156256485209629073430),(1271,762626982627302111829073002516),(1274,2048231),(1275,2072807),(1276,108312969494662),(1281,101712878960664),(1282,716157013416132750),(1286,31133418915280303409061913),(1288,8744747577974843482260),(1289,344402311203494499477472899379984538435592),(1292,100617260572822),(1296,968384434159108228),(1298,299612924825390815511191134239),(1299,101166882218137),(1300,299616552193149952464313810952),(1302,14765711508),(1304,13909241396177664401433),(1306,3416373),(1307,118211661455513),(1308,2109588500407897883215809248149512),(1313,3383655),(1321,703187724824897537175839735820),(1323,12618117935304398127126),(1325,8707908163813708087502),(1326,112713432014996),(1330,99135717629532080812924953),(1331,120959433646213),(1332,11363716799950899028004),(1333,120959769190533),(1338,11812470845),(1340,9298230997419579539660),(1341,16845750444),(1342,26599578080272881348296729),(1343,7707904978970525956690276782932028),(1344,125907840344240),(1346,103365838430368),(1347,9298230997419579277484),(1350,1523889),(1351,1071983720074371111),(1352,127007486189744),(1355,2924873),(1358,101167351906355),(1359,127558852673712),(1363,6937173413731375961323562964025431),(1364,84628054247701536751951879),(1365,1040432131183206535),(1367,819741999438700567),(1369,1396146124611698710),(1370,65968618583419216146528560072083316754),(1372,2454458795566284514174299197874196),(1374,89464237222577360865640456),(1376,120960373522453),(1377,89464237222577360865640473),(1378,100615985537171),(1379,11437373172956055117849),(1380,510087820219872651512143593616),(1382,124523196739434889154707524),(1384,1949907),(1386,136899398647832),(1387,11437445226701668032534),(1389,126034501659974902866935813),(1391,130857454641328),(1392,113260906135695),(1396,84630304899092368748363784),(1398,107598678076772488547999780),(1401,963857191877664901),(1402,89464237222577361335427080),(1403,15504023687),(1404,14430027926),(1405,9150553435095270719608),(1406,1071984270166999175),(1408,12685000861),(1411,124825428261901887647326246),(1412,127557107785864),(1415,12349341853),(1417,123708817088672),(1420,139104060407965),(1424,101167352135703),(1425,299616552193149961261480722440),(1427,886468435123296014099766763527),(1429,9224218816401005338781),(1430,11363757328498919055401),(1432,1035937873579024425),(1437,1949923),(1438,130857387475110),(1442,11437445230550093045801),(1443,1071982620496699568),(1449,15348127969073642995744),(1455,217895582757038166813528195080),(1456,13208364209916567396390),(1457,100617126355089),(1460,36573806464465124410597401),(1463,84628054139606348930883592),(1465,1117002664724062233),(1466,36573843357952170841579545),(1467,13758783636),(1468,16980091054),(1470,130854233235622),(1471,12349448352),(1472,12618036865563303231561),(1473,9297978755151536250903),(1474,1130533264211607716),(1475,3991983132392807325053001755908692344842821636),(1476,113945058924322583539425311),(1481,138553766912117),(1485,900803496478711895),(1486,16980050080),(1487,106691540967682450026733606),(1490,31133049917325893372657672),(1492,6241689621),(1493,115462479519892),(1494,15101296785),(1495,15237406969483745345561),(1496,138552894521374),(1498,118211594543254),(1499,2048175),(1505,1139547059596656760),(1506,2072781),(1507,7674633752569565028492),(1510,1540279456911253523),(1512,108202698242201285109932073),(1514,881451091183166767883663024196),(1515,107599010100150317097787465),(1517,968375085223272584),(1519,1117002665260949529),(1520,1067478469435760772),(1521,1459210814321369092),(1524,84628386370159656816549910),(1526,1135030266232406172),(1528,215511728767022),(1530,103365905473693),(1531,127558852591782),(1532,2109588490735310581555671108583432),(1533,767554863141906060573401137174),(1537,1639378441399271473),(1541,59156568563266547544185103954687098884),(1545,11363649245956354228265),(1546,828750302635278483),(1552,8486470657789723353222),(1556,13208337187768912715823),(1558,139105000005852),(1559,1837523628649390084),(1562,299616552193149952464313827336),(1563,84628054238694337497210885),(1564,1892529),(1567,130870499888153826834022420),(1568,126457528705126),(1580,37222603058978762911321896711393214600),(1581,14647106643980540108804),(1582,12618036865563303157782),(1584,13208337187768711503919),(1585,2072733),(1589,14765711556),(1593,124523196739434889154707464),(1594,1062977070509400240),(1597,107598678045244540498288645),(1598,1026936177184243733),(1601,88521222914078),(1605,100616455266454),(1610,16980590749),(1611,11437260579116945760281),(1612,2039961),(1614,11363433064927097757716),(1617,76167972019532010070442038),(1622,31133566345106709893324822),(1627,981897982156128310),(1628,1135026966690889852),(1630,88517128732700),(1639,26599578012709539679510548),(1642,84628054391823321830498329),(1646,16980377696),(1649,15385147558010829815834),(1650,13691510880),(1652,13872496542763081990185),(1655,2109625641027444592700024500305942),(1656,886468435344661454830313332809),(1657,12617990304),(1658,9150409306713055330424),(1660,1117016416337518712),(1661,136353133355128),(1662,9150233644883486449689),(1663,9150337241971252297848),(1665,1035937327917416615),(1667,130306893521044),(1669,136354543009912),(1670,9298203973619302129836),(1671,1044960470560538781),(1673,828759100137668765),(1674,262474421489161483201370275844),(1676,8486204919017993150497),(1677,13872496527367905648681),(1678,9150404802561591402519),(1682,136904834859108),(1683,419247152002633912475140212972383449063430),(1687,93393320049403090404974596),(1688,16980574328),(1691,106389051208817216156074001),(1694,16710549528),(1698,981897982156275784),(1699,103365905473689),(1700,128108607766600),(1702,51177326549277879107529656045695811590),(1703,84628054391816724827807751),(1704,136347764326487),(1705,1040432131183337622),(1706,115462211051653),(1707,71334740861516989099909265),(1708,14499438108649850052614),(1709,15101001885),(1711,2109588490735310581555671108599816),(1713,66497709304866584105386116),(1714,124827752556162073884287049),(1715,124825391300854246111780886),(1716,138000991568022),(1718,15089733919008555704326),(1719,9298194966416557285481),(1723,1035953272043544681),(1726,299612924825237672231394549782),(1728,14765301893),(1731,8117414157133615865989),(1733,1130530512345358486),(1734,108207678867607536974618697),(1735,130306893562061),(1737,1026935627428962436),(1740,125908712800453),(1741,126037785180420023637155881),(1743,240186664672854735527751106568),(1749,11363649245956488470569),(1750,1044949476249731207),(1751,93997782959210404992327709),(1754,255042247670882120309248696342),(1756,12618036865563302764551),(1757,84628054391811227068342280),(1759,1117015866312695895),(1763,1121522216464916676),(1764,767611684168060962188527058950),(1766,16948995741288587545664319651470950404),(1767,828762948428464278),(1769,121509860581509),(1770,299616552193082403418175381524),(1771,13872496536163998670873),(1773,15101173920),(1774,11363757328497979400217),(1780,255046176163273525740431646761),(1790,96768701497501),(1795,1117016417478754424),(1798,11363757332347545362452),(1800,968374537145335943),(1801,138555176222744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4741e185e303c5 0x255c07c805d11c2 0xb455c8c3507ce 0xfe443881f51906) (w 0xccc12f8303136e 0x270c31c8ab3003a 0x1e7c36889751276 0x1cdc4e788af0ea6)) (q (w 0xcec01489471082 0x4cc2da88ca805b 0xac4b9802d01f7 0x8d4011842482af) (w 0x99c5a28b2d000a 0x1cdc3ba879f0676 0x4f40a089471082 0x16d446584a5000b))) (q (q (w 0xac4b9802912ea 0x3b209ec88f0a6a 0x4f42da88cb000a 0xac4b989750252) (w 0x1644780290a6a 0xccc076c3a107e9 0x55c447800515ae 0xa44a388410f3e)) (q (w 0x103a002c02b12e6 0x2aa4392413d8666 0xfe440f81f513c2 0xc1c1a181e90d02) (w 0xdd41bb867f09b2 0x1d4c3cf89eb02a2 0x3ec13386e11082 0x14029888f027a)))) (q (q (q (w 0x25cc36880291276 0xb9c1bc40058056 0x3ee1c2834710de 0x5d46e780570511) (w 0xe941998a8d065e 0x26dc438414187ea 0x35f42c588af02a3 0xa44a388410ea6)) (q (w 0x57e6cc829882af 0x8dc4b881618b22 0x1a4514829d01ea 0x21043ba89b710e2) (w 0x1cf44478029128e 0x22bc1e28d268323 0x232c0ab81310322 0x16d437c85b103ea))) (q (q (w 0xa2417c8bb7150a 0x1b444ba893b04be 0xac4a388410e6e 0x273a0c8c88f0052) (w 0x210439b8d7d029a 0x374c055414d928e 0x16ac2d8816d0e7a 0x2edc1a7834d05a2)) (q (w 0x2ae2da8d690702 0x2ac46581290b15 0x21c40348a2901ea 0x53445785b5136e) (w 0x251c42087530da2 0xe2c0c8888f0052 0xac1dc80fb0282 0x21c42da82e48157))))) (q (q (q (q (w 0x5360fa83f9066e 0x2c8c16883ab062d 0xb420c8c25f0502 0x38446b4834d176e) (w 0xa620c8c1690322 0x6e439e89b10b22 0xb2c00885ab0b62 0x28a445780f50322)) (q (w 0x4ac4ba806911b6 0x53461b88cb02ae 0x21043a981410716 0x24ec01480fb128e) (w 0x55e01583b9111e 0x1b441e280ff0081 0x20dc52187370eea 0xa44a388410ea6))) (q (q (w 0x26dc0ab88708323 0x5a40c888af0b6a 0x223c07d814d0156 0x17c00289250772) (w 0x16015897b0da2 0x32f42db8ac90e25 0x1a461a81351196 0x64445789b710e2)) (q (w 0x223c07d86d10052 0xac0a0838b004a 0x232c59588ae80bf 0x29ec1a681fd0406) (w 0xc8c546832f10e2 0x2ae0fa83f9066e 0x30d4457806902a1 0x2ac02f81291afa)))) (q (q (q (w 0xa407d81410716 0x94447802b0da2 0x4f46b3883680bf 0x249409d802d0dc2) (w 0x25cc368802900be 0xb6012888f0056 0x1bdc1e98d0d08c9 0xccc08e8d0f115e)) (q (w 0x255c0c389710cc2 0x21045188737086e 0x25cc36880290dc2 0xb4012888f0056) (w 0x9d41ea405f92f6 0xe3c4ab40ab88ca 0x1741ab8437045e 0x4a405789bd0a82))) (q (q (w 0x1cdc1c58333037a 0x251c41b87dd1082 0x223c014802b12e6 0x4a402040af804a) (w 0xf6445780ff1afa 0x1dd439b8a43015e 0x251c42088370ea6 0xa41d481f50156)) (q (w 0xeec012888f0da2 0x258c02f8925005a 0x33740a4897b000a 0x304c21b80ee815f) (w 0x3be01489bd0a82 0x2c045db86c50eb1 0x3d407f8ce5115e 0x4a409a80411196)))))) (q (q (q (q (q (w 0x1d4c01683bb01de 0x1f7442087370eea 0x25cc67488371486 0x9444780290056) (w 0x3172016c6d112c6 0x1f74016803d03ce 0x24940578ce9106e 0x25cc002896300be)) (q (w 0x33744bd86d10056 0x502002c1490052 0x16ac00a402b8716 0xb62d8816d178a) (w 0x16c42d58bc5001d 0xb600080dd005a 0x210441b8a4305f9 0x17e2d580128083))) (q (q (w 0x37401685b1178a 0x1b0402f402d8002 0x26142fc86a880bf 0x2a04282811d1316) (w 0x16ac0098adf00be 0x2be1c5856480bf 0x8bc1d0830d1135 0x2082077c1e30572)) (q (w 0x17c340846918b6 0x7c433f830509b2 0x3bc12f83631566 0x1cdc3ff8a431302) (w 0x210441c88370f3e 0xec4a8833b128e 0x47405c807d08c6 0x17e4c286170666)))) (q (q (q (w 0x1f408e827b0759 0x226c04780dc827b 0x52638e855b0a9a 0x3bc469825f0b7d) (w 0x1cdc3ff889b17ea 0x20e42508d0f0f3e 0x17c4a388b91082 0x118c199803b0c2e)) (q (w 0xcec4c2807d023a 0xd7202fc13d1262 0x2be2077c11d0d06 0x76c15c8a2100ae) (w 0x3bc4c5805f072a 0x440c3811d00fa 0xaea02bc3330016 0x9dc02782d10486))) (q (q (w 0x174171817e80bf 0x21043a9805f0572 0x2e4c32f86e1088e 0xaca077c0fd0a42) (w 0x3bc12582bb009e 0x76c49887db03ea 0x13e199886f072a 0x3be290827707d9)) (q (w 0x53643c84131761 0xae403c80751136 0x17d4057893101de 0x234a0a8c6d50c3a) (w 0x1e451382b907fe 0x251c41b8a31058e 0x9ec1f982b882af 0x11a421b81571262))))) (q (q (q (q (w 0x21e20a8c61d02a2 0x2fd44698413136e 0x29a407f83bb1172 0x1b844208737084a) (w 0x5320abc6d50c3a 0x55c11781e300ea 0x24c43e880dd01de 0xe841c586e11136)) (q (w 0xccc02786d502a2 0x15c4b0861d0bea 0x9c2027c71d0292 0x7fc55c8c9707d2) (w 0x37411e823b1762 0xcec3e881570f3e 0x1b8444d89311082 0x25441ca83a10716))) (q (q (w 0x258430e83331322 0x3be38e814900ae 0x3e41f3823b059d 0x26444a88c9702ae) (w 0x15d42e2414d8266 0x302c208846b0a62 0x86445c87030ece 0x1ffc3fb814d0fb6)) (q (w 0x210441c883f0f3e 0x30d407a801b10f2 0x4cc55c84130dc2 0x1874199895103fe) (w 0x23c44d401b8ba6 0x148405789310036 0xbac12e401b8076 0xac13d83f30562)))) (q (q (q (w 0x76c21b8a251262 0xccc005801b08d2 0x15c4b0861d0bea 0x21e200dcb93130a) (w 0x7d410980ff034e 0x76c1fd889b1172 0x234c5d88a270f02 0x26145c980ef0036)) (q (w 0xccc30e804f074e 0x1c740a4805712c2 0xbbc02881e28037 0x9fc3eb86a517ee) (w 0x262c3418af70886 0x6e38e83330036 0x13e3418b3b15f9 0x24c45c1825f11ad))) (q (q (w 0x16e42708285167a 0x11a438d86c30df2 0x155c57b89850d06 0x774027863512c2) (w 0x2cf4290819a80a3 0x146341805108b6 0x51c6a383bb1b55 0x31f42b94057858e)) (q (w 0x21043a9873700ae 0x1b1c55589310452 0x2ec4234871b0d8a 0x25842ab805111a6) (w 0x30e44c2804f0c6a 0x13e005868315ee 0x8a4020866101f9 0xd42028c6d31322))))))) (q (q (q (q (q (q (w 0x204c3bb8721067a 0xd6c2468c031852 0x1cdc52181cf1136 0x12ac42088370eea) (w 0x1d8c0098ce907c2 0x21bc2d78163046e 0x254436980511262 0x30ba02bc61f0076)) (q (w 0x29942e1841d186e 0x373a077c4370f76 0x83c202838d16fe 0x1d4c3e380ef058e) (w 0x4c420883f0956 0x21bc2d781631a36 0x15342db861f0e3a 0x5261f5883681fb))) (q (q (w 0x24c43e48147128e 0x26140c3896101fa 0x16dc234854d00ae 0x1c744a888d31762) (w 0x322a02bc01b0c3e 0x24c465188371aca 0xb1c0a38a251a36 0x283421b85570c3e)) (q (w 0x58400940fd88d2 0x3fc45c85ab0b62 0x261436a8dd501ea 0x1d24359873882a3) (w 0x99c099848f186a 0x1bc0a8886f1262 0x155c0ee861f03fe 0x13dc354415192c2)))) (q (q (q (w 0x174433f81171192 0x180c33787590a56 0x4c6cc842f17a2 0x2ed42a48a431262) (w 0x56441b80870b56 0x5440a3889b1a36 0x25842ab80fd0a42 0x2c0088985030e)) (q (w 0x546027898b0c3e 0x1044b0855719d1 0x21c2a489311442 0x26440a3889b02b2) (w 0x1484369800b0022 0x123440d8c0282b3 0x12d461b835b0e5e 0xf843a987750e6e))) (q (q (w 0x1d8c67482371082 0x5642ad804903fe 0x176401d89510a6a 0x36c040403b8da6) (w 0xb1c4988ca3039e 0x3f42a6838300a2 0x5442ec803b08d2 0x13c4c5861f00ae)) (q (w 0x1c74008800b0036 0x304a008c005005a 0x210439b81cf0882 0x33a441b8a430fba) (w 0x22c452b401b8daa 0x61c4b08437160e 0xee41dd801b130a 0x187c2fa889d1262))))) (q (q (q (q (w 0x153467488370fba 0xa24645401b8daa 0x261201dc153080a 0x5240288961030e) (w 0x6c469803b1262 0x1b542a685f519d2 0x32e437c871a8037 0x1a0c54886c10077)) (q (w 0x85c1fc404f9872 0xdcc60988b90776 0x51c16389910676 0xe340da40578e6e) (w 0x261442080571262 0x258410086291a36 0x262c3418c39009e 0x153416381470036))) (q (q (w 0x119411687cc8037 0x2a9c12f82831586 0x16dc27c82c2809f 0x4ec2b9848f01ea) (w 0x1b1c37c804f1262 0x118c38d86c30d8a 0x1dd43ee89850d06 0x20442088370ea6)) (q (w 0x118c314854d0402 0x31ec1e78406809f 0x20dc41f87ff0f8e 0x2e4c04085d31072) (w 0x18a42a68951130a 0x3bc143405780de 0x210441f87530f8e 0xe1403b40db80de)))) (q (q (q (w 0x15c2ec80db1a36 0x16dc2d78cb90956 0x1f24506893111a6 0x2544314804f1316) (w 0x44234801b0a9a 0x13e002871d005a 0x30a43bb833d13d1 0xf841ad848d10d6)) (q (w 0x32e411b87630956 0x24c42db85af007a 0xe0c028826911a6 0x210439b877512a2) (w 0x2e4c37088371486 0x61c4c286250a9a 0x2064498403d92c2 0x18d453c82cd0a26))) (q (q (w 0xf44c586830d82 0x189437088410ea6 0x25840c389851726 0x11a42a6801b009e) (w 0x1438e802d0022 0x1b042d58cb88037 0x27a46148344807b 0x21ac2468c3705b6)) (q (w 0x1bc41ad81ff0802 0x1cdc3ff8a4311a6 0x12d42da87530eea 0xf844208839106e) (w 0x12411b8ce90ec6 0x2e4c29a899112a2 0x13e4c285d30c4a 0x290c498815b039d)))))) (q (q (q (q (q (w 0x226c67488370082 0xf44c5804f028e 0x61c2d889851726 0x2b5a020c99112c2) (w 0x24c40d9879f0252 0x226c68d8c211082 0x13e4c58463028e 0x2ec4028c1dd0c19)) (q (w 0x13c23188410ea6 0x16fc4d6805080af 0x33a435985b511a6 0x262c231826700ae) (w 0x16ac1614057809e 0x346c116830b00ef 0x1d8c4c240db8a42 0x164414c8411084e))) (q (q (w 0x16c42d588b91972 0x4a407a869901fe 0x234c0ff848f0302 0x7745d840ef9316) (w 0x36c420875301de 0x13c03780571262 0x12ec560404f88c6 0x1d443548181097a)) (q (w 0xa7453d87730cee 0x97c141806f03fe 0x28646b482371136 0x261461c86290d32) (w 0x1a0c38d86c7020e 0x36e12f877080af 0x226c59e88ad03fe 0x15c094815b0a8e)))) (q (q (q (w 0x26142d88bb11972 0x16ac2908535020e 0x72c2df40578d06 0x30d44d586b31726) (w 0x1bc02881ff0e92 0x2612028c62908c6 0x64c19888b9007e 0x121442085b1001e)) (q (w 0x1440a3889b128e 0x18a44c889510252 0x3d45d540ef9762 0x261401f89e91172) (w 0x2ed439b8cb90662 0x51c4a3833b1082 0xfe290899112a2 0x3bc01f813300a1))) (q (q (w 0x16ac02b89311762 0xfe0208629009e 0xf9c1f487750231 0x12ac5e880c51022) (w 0x16ac2a48cb9085e 0x10642a82670ba6 0x2acc33c8daf1171 0x99c0208129090a)) (q (w 0x16d446985b10a42 0x78408484d48083 0x262c02089310772 0x61c2d88985007a) (w 0x1b7c0a3889b12c2 0x6c01f855b0aae 0x44002802d0e3a 0x1c6c34182888037))))) (q (q (q (q (w 0x56c50c86c7176e 0x53455c403d83c2 0x21043cf86d503fe 0x156c0ab823d1bae) (w 0x156c3e880dd1762 0xfe38e89611bae 0x3fc0948a9d0f45 0x2df2020c55b07c6)) (q (w 0x22e2027c68b04ea 0xac58083bb0082 0xfc498838b009e 0x110c08e89851316) (w 0xccc38e8615074e 0x35bc0c38842807f 0x2c0445c804100a3 0xb340a0804f0776))) (q (q (w 0x2ec406e40418716 0x15e38e813b0266 0x25840c3830d1309 0x78c43c822f00d6) (w 0x1cdc3ff8b01136e 0x20e445c805d04da 0xf8c61a82071082 0x262c1468051128e)) (q (w 0xccc33f868b0d06 0x10449886d50ab6 0x2b7c26e803a818b 0xee19980c50d56) (w 0x32e4580868b15bd 0x234c2db85af0f06 0x81415481ff1172 0x10449880570076)))) (q (q (q (w 0x6c0b88333007e 0x1438e802d0022 0x103c2c080768077 0xec11681db0a42) (w 0x6c19980110e3a 0xe9201dc005005a 0x3b444d403f8f72 0x1c7400d83330076)) (q (w 0x6ca020c02d000a 0x11cc21b80dd090a 0x252c4a3883f0f8e 0x262c02e80830112) (w 0x15e38e89610aae 0x10dc2088b071599 0x252c234811b0072 0xe6c5b18c2102da))) (q (q (w 0x15c158825f051a 0x4744c589610aae 0xe8401f86150886 0xe638e83330942) (w 0x234341805100ad 0xbc401c82bb0d4a 0xe84199871d05e6 0x614079816c818b)) (q (w 0x3b615d81890106 0x2cc2658a670159 0x87407680390162 0xb441fd83b30762) (w 0x12841d0803f018a 0x62c4a340398666 0x25840ba85571262 0x1b5430a811d054e)))))))) (q (q (q (q (q (q (q (w 0x90429940ad845e 0x6f44fc86890306 0xe6c1668c210e36 0x2c619983a1144e) (w 0x2c402b828d0571 0xeec16880ad07f6 0xfc53d89f500a2 0xbac19984a10742)) (q (w 0xec0a3889b0072 0xb402080110036 0x2fb2028c0050e3a 0x23412e8d811612) (w 0xb440568051030e 0x1041dd803905d6 0x12841d0803f0022 0x51c00d83331136))) (q (q (w 0xb4002871d0076 0x260188008800b 0x1a8c354858d08ad 0x6e01b82568023) (w 0xe9c33883270d59 0x11cc34b84068063 0x9bc3e38bd70636 0x20fc3ff87dd1486)) (q (w 0x187421b8839106e 0x18ac49c40398ba6 0x10663d88e28077 0x12028c2230f59) (w 0x1f2449840578b42 0x4c00b40ad9316 0x22ca058c00f002a 0x2ce4c588930dee)))) (q (q (q (w 0x3162cd85a50161 0x3b602982211bb6 0x1334058c59b0161 0x24a401c892701df) (w 0xc49888851242 0x3745cd86e10b4a 0x1b54002802d01da 0x86c6fe40f380ae)) (q (w 0x316062800481fb 0x2574445801d1a29 0x150429e84370a36 0x210439b8753179a) (w 0x2e6c37088370fba 0x76255833b0daa 0x21cc68782af08e1 0x86c20983fb07f2))) (q (q (w 0x256c44980b3119e 0x13342d485db003a 0x210439b80f3018a 0x3745cd83330dc2) (w 0xb407686d500ae 0x3bc6bb401d800a 0x7600285a5003a 0x233c439806b16dd)) (q (w 0x14ca059c95b1126 0x1f94262875315d2 0x172c1768cb70d52 0x1ac345859b0b92) (w 0x24844338aaf08ca 0x8540fa85a5110a 0x1b145db40c58446 0x225c35484c50a56))))) (q (q (q (q (w 0x1194345859b0b96 0x1d62077c5a503de 0x166c29e8d450a32 0x1d4c3ee80b30fa2) (w 0x17fc420883701ea 0x7d42d28b9b0dc2 0x1410a85db0446 0xaec13b809081e7)) (q (w 0x92c30584650566 0x3bc07986151aee 0x103c1fd8223018a 0x140768b9b0666) (w 0x76c368839501ba 0x760168057003a 0x2c202fc05f0565 0x266a048c2211bb6))) (q (q (w 0x24a421b85a9155e 0x1b8441b88851242 0x1b5406e80911736 0x15c002801d1662) (w 0x316248863c8163 0x261c4ad8893119e 0x16a42ed8ad71316 0x20dc3cf87370162)) (q (w 0x2445cd86e11082 0x15c06e802d0b4a 0x1b5400e8b31000a 0x162c28384a68163) (w 0x1a5c2d488c1155e 0x1f1c53283db095a 0xe43a987dd1486 0x10dc4208837107e)))) (q (q (q (w 0x248449486d10a06 0x16ec4958931110a 0x2cc40028003005a 0x2c40298b9b003a) (w 0x176a01cc05701ba 0x99c21b86450b52 0x14449888b08fe 0x2e2437040ed9662)) (q (w 0x1f244b088c70da2 0x16041fc40ef805a 0x7d40fb83371166 0x1bc2098c3510e6) (w 0x262c4ad88cf0da2 0x3b409d85a901de 0x2cc4002802d0072 0x2c40298b9b003a))) (q (q (w 0x5b200ec05701ba 0x3e00a8013001e 0xccc54f8adf09fa 0x4e341859b0886) (w 0x1aa200ac5090089 0x2a342c285091b1e 0x169436286fb001e 0xe6341859b13ea)) (q (w 0x163200ec005003a 0x1a2c56f86a90cde 0xf240558465151a 0x2164448404581f6) (w 0x1ac42e40579126 0x15e02b8d7d186a 0x6f41f28129069a 0xe2c06e86d5005a)))))) (q (q (q (q (q (w 0x1ae002822303ea 0x2c61a7812716ed 0x2c41bd812900ad 0x19dc17884cf0852) (w 0x142436a80f100d6 0x88c0fa8d5b01ba 0x1614048838b099a 0x142cd85a5001e)) (q (w 0x13341fa83fb1aee 0x3740488b9b0716 0x3c28480450b42 0x7436e859b0b4a) (w 0x109c0174057800a 0x233a017c6c30b0a 0x3f444988b316ea 0x1433f868b19e2))) (q (q (w 0x2b7c017858c80d7 0x290c035871b005f 0x2cc468d88370fba 0x2e6c2d480f100ae) (w 0x1142d080dd0122 0x166c2d2800f0a12 0x15e002801d0dba 0x33c41c081290165)) (q (w 0x1d4c3ee8a4304be 0x19fc42088371646 0x2cc468d8765069a 0xccc19b8a8d03d2) (w 0x3745cd8057062a 0x1b542d080910b52 0x142407886dd008a 0x742cd85a5001e)))) (q (q (q (w 0x1f745534045800a 0x1b8409c88370506 0x37461c8551002a 0x1b0c36286c71726) (w 0x27d401d86290b42 0x3c02286830026 0x74078859b0b4a 0x3a00ac02d000a)) (q (w 0xd3408a401d9bb6 0x65c1998a8d0016 0xee28a838d07f6 0x762cf85990039) (w 0x1afc28d835111c5 0x169c00740459702 0x166c00740578b3a 0x24658985a500d7))) (q (q (w 0x1aa058c015000a 0x2e435589370836 0x143c0d8811d0666 0x1ae00a80050b42) (w 0x22144608b751149 0x224c656889081db 0x35f445940ef90f6 0x176c077855516d2)) (q (w 0x61c07885e101da 0x1ac2d080dd0362 0x86c0fa801508c6 0x140588221042a) (w 0x15540ea831e8163 0x14c2dd888510ce 0x1ac2d080dd0162 0x14078822303ea))))) (q (q (q (q (w 0x540c38b9308c6 0x95441b40ed805a 0x168406e81870102 0x5404880ed04ce) (w 0x1f2a040c06b000a 0x10f43ad86950af2 0x1ae435f84ab0a86 0xdd400783e907ce)) (q (w 0xa6c3f1859b06ee 0x2044405880f0f3e 0x225433f86890bfa 0x61c44885d304ce) (w 0x3c56889c081df 0x3bc079c5a50b36 0x224c4f3887b10b6 0x16ec0e082230436))) (q (q (w 0x118c0788003005a 0x1ac2f080ed0bb6 0x14c2d080dd030e 0x5404882150162) (w 0x20442f40ef800a 0x155461a806910e6 0x178407685db01de 0x168406e80b100a6)) (q (w 0x88c10a81f500d6 0x1404881871726 0x140d8802d002a 0x20c00b4005802a) (w 0xbbc15d401580f2 0x914081402d85d2 0x944b1406b86fe 0xac0278b00804b)))) (q (q (q (w 0x144c2d78224809f 0x2b7c3558b47001e 0x1f6c232868b150e 0x16040e880530172) (w 0x94447407987a6 0x12dc36584c0804b 0x20402c80068103 0x1b2c1c5827d06fe)) (q (w 0x16c40074007896e 0x110c56f80598b56 0x1dea040c3330d06 0x20e08f83e707d2) (w 0xddc1ba8341044d 0x37637787ce8163 0x2cb2076c25f0c11 0xf3c02240ef8676))) (q (q (w 0x28dc257404580de 0x6a400b40f1807a 0x29403a807f03a6 0x5e19a84710b22) (w 0x21b207dc07f01a1 0x45c3ac41038266 0x3941be80148213 0x26da072c44304fa)) (q (w 0x9d45bc411587ba 0x3c0d581f28233 0xf742d680e919e6 0xe9c4c1411f841a) (w 0x51e5e280d88273 0x1484086810b021d 0x3c32f80e68293 0x1dfc52e88f481cf))))))) (q (q (q (q (q (q (w 0x53627685b10b56 0x54622a833111e9 0x55e11b83ef0ca1 0x1b0c0b2801b0bd5) (w 0x6e31f866d185a 0x56627f850b001d 0x2ed40d7841b01cd 0x21fc43181270366)) (q (w 0x14846358a2d006a 0x1bc0d240e78fea 0x174c2b641278ca2 0x23342de865882b7) (w 0xce40fa841f124e 0x1c6458086cf07f2 0x16d434e86a90d16 0x1bc30a8be11b26))) (q (q (w 0x197c37181ad0ab2 0x10443fa88c30526 0x39c01a839f18d6 0x14842ba8a2d01ea) (w 0x10cc21d83d682c7 0x58e0b1852482cb 0x221430a815b1121 0x3d41cf86e31b32)) (q (w 0x14942d585b10822 0x58c4498c6b145a 0x163a0adc7f50aea 0x15d40ad80e7035a) (w 0x1bc3138a1282b7 0xfd20b1c95f17be 0x5d618e81698716 0x75a0c1c15b028d)))) (q (q (q (w 0x616106850d014a 0x27c1e581b903a5 0x48400682191b0e 0x137c0518516801b) (w 0xc435282f7097e 0xccc1ec8671048e 0x1c2c5af4031874e 0xb440e283f8813f)) (q (w 0x1a2c38c86cb1602 0x19bc56f815f14b6 0xc406c85ab0b62 0xc6199814d074e) (w 0x15f445b84b301b1 0x15d44bc8183132a 0xfa43ad40a382b6 0x35b431889af077e))) (q (q (w 0xa92090c1330932 0x13ac2198a39136e 0xcec09981370242 0xb4c1ec802b125e) (w 0x2f7c4af894d131a 0x23440ff80811312 0xf0c318402b8b6a 0x4cc24c81211ada)) (q (w 0x1741b082a48243 0x10cc2758a388313 0xcec09981370242 0x2bec0de413783fe) (w 0x62409b892f0716 0x2634051802b01b2 0x2f7c2bb857b129a 0x18642da88d11132))))) (q (q (q (q (w 0x5344af80311306 0x60c4ca857d116e 0x2044c4857512f2 0x19fc5c3402b82b6) (w 0x290c38d85d106b2 0x1d242f88b85146a 0x8c411a870b0e96 0x3d404f8181045e)) (q (w 0x19bc0a8815f1312 0x1b644a6898d084e 0x5344af806f17be 0x16d446881ff0aea) (w 0x9ca018c57d116e 0x1d3c02381650e46 0x1bc5f487711472 0x28e07c8101046e))) (q (q (w 0x27d43b78d9b05fd 0x8dc4a6898904e6 0x2bb454b87ba826f 0x28c098813702ca) (w 0x40407c87070e16 0x8dc21c809f01ea 0x25344c680311306 0x2f7c2bb857b0db2)) (q (w 0x15d40a6895f00de 0x22dc2da88d103fe 0x12c04a40318afa 0x341b080a501a6) (w 0x13cc43b8219066e 0x16ac2d8803109d2 0x5344af85b501b2 0x15f445b88990056)))) (q (q (q (w 0x15d44bc8183132a 0x30e456f400d82b6 0x2624018c68300b2 0x257c00686150c42) (w 0x15f445b802b029a 0x56c4bc8183132a 0x21da006c5a10aea 0xe2c6ad402b9aae)) (q (w 0xd404785688097 0x1662ba85210a5a 0x14ac6cc814f1769 0x30b436286f5006a) (w 0x15b449740958aea 0x262404385d30c36 0x4340a4810f0822 0x14b401a852b01ea))) (q (q (w 0x260c00685750a42 0x344ca8059012a 0x15f414b88b6806b 0x342ba8979006a) (w 0x360068c990b42 0x1b641e281e50f2d 0x3fc1028147132a 0x2f0a01ac33b116e)) (q (w 0x26c0384059873a 0x6740bb801911c2 0x4cc135826d07ce 0x16fc64b81bf0386) (w 0x26ac3a8873511a2 0x273c3c587930b6a 0x156402c8995078a 0x3419d803517be)))))) (q (q (q (q (q (w 0x3fc102894d131a 0x4641fa4019916e 0x59c02cc37f006b 0xe2c02c40958716) (w 0x1c3c26840598666 0xcc01b82990e9a 0xccc5bc82750562 0x16457d807f0716)) (q (w 0x8941c5833307ea 0xe2c5ce8333012a 0x22c01a83ac8067 0xd61c58333023a) (w 0x43c28680c901f5 0xd3c17880d90b62 0x34201bc37b037a 0x364066850d0142))) (q (q (w 0x89401b8afb00fe 0xaac0a080af007e 0xcc1c583330b6a 0x25e44c48019125e) (w 0x3a00cc0811132 0x2b7a019c5910b06 0x257a01bc361055e 0x1fe43b81ff1a6e)) (q (w 0x16c42d58591001d 0x1fec03f408b829a 0x4cc43b83b50ea6 0xdc06c407f92be) (w 0x26dc1fd8b010d16 0x22c03f82190666 0x2f7a01bc8d1001a 0x22642da80370116)))) (q (q (q (w 0x13a01bc01912f2 0xdc497838b0102 0x2421640198032 0xd7c58c8299192a) (w 0x26074859307ba 0x2e741478167023d 0x10d43904037841a 0xb7c409836f0c02)) (q (w 0x262433481a10c42 0x16d408384b911a2 0x8d4497870d1306 0x1ae435e833f046e) (w 0x377470681bf0386 0x265436c83c5139e 0x21245218c9d028e 0x1d2c3a48757146a))) (q (q (w 0x344af806f0302 0x3fc102894d131a 0x1944255801e809f 0x1cbc4c480d90f6a) (w 0x6fc28980df016a 0x1d4439a887702f6 0x17403480611006 0x2d7c27187910f26)) (q (w 0x61c4c182371bba 0x118c07f894d001a 0x13c0a38995078a 0x22dc4bc82050032) (w 0xc5c065401f9132 0x2640bb812b03be 0x98a027c19f00d2 0x55c070829d0042))))) (q (q (q (q (w 0x18b44c485d30c36 0x25344c681770252 0x860c38983046e 0x262439f809d15d9) (w 0x19403080b50e42 0x21dc289802100ba 0x23440cf819d009e 0x1cd40df81c30b6a)) (q (w 0x1d0c39188030ea2 0xf146ee87910f26 0x26340068147132a 0x22dc07f8205129a) (w 0x260c11b86db0b82 0x25e400f8bdf030e 0x58a00fc0191132 0x234407a898303fe))) (q (q (w 0xdc004859306be 0x644bc889907ba 0x13cc0154009803e 0x1644337842709d2) (w 0x257c00680d90b8a 0x16d446881ff17be 0x1fec4bc8899003e 0x1c2429340218ea6)) (q (w 0x260c11b862716be 0x1d2c51a87ff0042 0x257c0378bdf0302 0x16d446881ff0032) (w 0x582010c9791132 0x7c2d880d90b56 0x1c9c02384728057 0x1ad43c2877b09e6)))) (q (q (q (w 0xca417d8af51586 0x1d3c51a87230f8a 0x189c11b806f0e96 0x11e3fb85c4806f) (w 0x13e2798af50ee6 0xc5c19480470f25 0x7fc03784f3009e 0x11e080812b046e)) (q (w 0x343c5db8d8b0b19 0x21dc19b89b71602 0xdc5f48129008e 0xac4c18439125e) (w 0x8407a810101f2 0x26542da88d103fe 0x25344c6800d0012 0x2f7c4af801f0032))) (q (q (w 0x7a004c89912f2 0x3832004c0090116 0x661e280ff12d6 0x6200fc0690579) (w 0x88c1fd40198266 0x262d080088043 0x53a015c0eb021d 0x14840d985ab0392)) (q (w 0x11e08d843e806f 0x23c5ed8d5502d9 0xda027c08d0a42 0x1860048147011e) (w 0x16c07a80c30855 0x11c01b82c3009a 0xf142d58521001a 0x23440fd8147132a))))))))) (q (q (q (q (q (q (q (w 0x22dc4bc80090b6a 0x10bc15b8ad6806f 0xdc4c18de91b5e 0x26541e2806104ce) (w 0x26244af88b7028e 0x11c0154037925e 0xae290810b02a2 0x11e04d80990cb9)) (q (w 0x1aa40c684c91a0d 0x13610e850d01ae 0x11e03680471579 0x21dc10e804d07f5) (w 0x25c0ce819f008e 0x25344c68a53037e 0x1e4c39a87910e46 0x5540fd83c51b56))) (q (q (w 0x16c42d588d1001e 0x260c3418c390b6a 0x2400685210056 0x51c4ca8979116e) (w 0x257c49780370102 0xae24b8008801b 0xac07280870079 0x360068009071a)) (q (w 0x2400682210039 0xae275846c801b 0x280c004804f0019 0x10a01bc00902e2) (w 0x99420083e71016 0xf143328667168a 0x265442a8daf0c36 0x16d40a3898311a2)))) (q (q (q (w 0x3423188b7030e 0xdc078892f0676 0xde4c48009001a 0x17ec2908d55129d) (w 0x240068037019e 0x148408480d8801b 0x16fa004c00d0012 0x22006c1331156)) (q (w 0x1e6c12640378a4a 0x262c4c2833b04ce 0x1a4a01ec7f51262 0x16cc20f4047882a) (w 0x1564037817308ea 0x13611b82670676 0x1d3c16f87231585 0x60420f841505ae))) (q (q (w 0x8dc0938b5f17f2 0x1724073404f80de 0x3a00ec01d0436 0x233a02dc5b1178a) (w 0x261c4be89290872 0x23340ff800c80c3 0x3619d8267009a 0x2ec263816b0455)) (q (w 0x13a026c5ab0a42 0xe4c49388c103fe 0xf436c8061001a 0xc3fa85350ab2) (w 0xcec0238d2e801b 0x224444289ef0ba6 0x13407a800d1126 0x16d41cf861500b6))))) (q (q (q (q (w 0x1b9c37188c30b56 0x2414980370fea 0x25cc05b8970801b 0x16d41cf801d124a) (w 0x168444788c30fea 0x6b401b8009001a 0x260048c990012 0x21dc152820302f1)) (q (w 0x246a8896c801b 0xde07f8632803b 0xf63a486bf110d 0x3832023c0091179) (w 0x5f43a58a3514ea 0x3401e8402809b 0xb844af896d054a 0x5f202dc0ff0012))) (q (q (w 0xe2c0378403007a 0x3fc02d83370042 0x24170895f12da 0x16a44bc403d9132) (w 0xf14196820500b7 0x24170896d01fe 0x5c67e40619132 0x16a407a8979133e)) (q (w 0x16bc47a8189009a 0xccc03088b7041a 0x10dc44c82e10f92 0x16dc4af800912da) (w 0x1d243ee844a802f 0x8144ce400d801a 0x244b6843705c2 0x13644c80ff12be)))) (q (q (q (w 0x253c4cf818519f9 0x2b1401981890326 0x16a44bc804d116e 0x5c49785af11ea) (w 0x10dc02389950b6e 0xb844af896d1312 0x110a00bc8990012 0x1e045fa8d0f051e)) (q (w 0xff445b82011872 0x265444c82e1125e 0x11e004896d0002 0x3d4317886102f9) (w 0x110c362806f098e 0xb342d7871b1306 0x11c10085b70d06 0x24170895f12da))) (q (q (w 0x5e02d80171132 0x9e2023c20d1a25 0x84c19c8877054a 0x11c45b82ab1642) (w 0xdfc13a8059132a 0x4a417083330716 0x226400b813b125e 0x1daa023c00912da)) (q (w 0x1e0c20883cd0e9a 0x1f14336887714ca 0x260c27484f3146a 0x13c4ef874b0e9e) (w 0x22dc07f82050302 0xb844c6894d104e 0x1bc004896d086e 0x262402386211132)))))) (q (q (q (q (q (w 0x1f14022404d92be 0x1d243a78a350fba 0x277c0c084ef0e96 0x18840378437040a) (w 0x8244ef40598db2 0x253c0c2887709e6 0x16bc019819311ea 0x16445b8ac50b6e)) (q (w 0x10dc170898d129a 0x2264037800912da 0x343a02cc95f0c42 0x76424f83f90b1a) (w 0x16dc2d7803311ea 0x3d407f88b7041a 0x26544c4889900b2 0x4ec4978047009a))) (q (q (w 0x244b68899002e 0x8dc1008982808f 0xf141028b5f009b 0x44ca82e101fe) (w 0x257c037800912da 0x1b2c06040599132 0x1a1c1418d530626 0x16e10683f91602)) (q (w 0x2a340d581f31591 0x16c030c20d066e 0x11c2b38059116e 0x5c09d892f0252) (w 0x5e004896d1132 0x25e44ee8ddb19f1 0x354200bc1dd002e 0x25b42a7892f07fa)))) (q (q (q (w 0x343c1fc40478012 0x61c02388b7041a 0xccc00b811d1132 0x11c0db8982808f) (w 0x24bc09d8017030e 0x2624004896d1132 0x25e44ee8090808f 0x5c0ee804700b3)) (q (w 0x1e0412883f8808f 0x118c6a48333041a 0x24bc1fe88b7030e 0x22642a78001132a) (w 0x1e0202dc00912da 0xff445b805b051e 0x265444c892f0a9e 0x164004896d0002))) (q (q (w 0x11e00b81dd008e 0x68c47a841b0901 0x242db85af08c2 0x11c00b813d023a) (w 0x2ad42108a5280b3 0x1d4439a806915da 0x1e4c5af84e31006 0x3fc6ee83c50f22)) (q (w 0x153c11b82050f66 0x253400e805b8db6 0x262444c800912da 0x4a46af406580b2) (w 0x21dc104806900c2 0x2d7a030c315066e 0x21dc07a820900d2 0x68c20d820b05fe))))) (q (q (q (q (w 0x16bc67d871b0066 0xeec580868b0b6e 0x22642a7806107f2 0x8dc30d800912da) (w 0x2b1410681871306 0x61c4c18065116e 0x1644c48047002e 0x118c6a482cc80b3)) (q (w 0x11e00b804700b2 0x25e445385a71c0d 0x25da00bc017008e 0x6840ce84b109d6) (w 0x15f40df81c30b8a 0x19c0008995078a 0x253407f817900c6 0x7fc2a78135131a))) (q (q (w 0x25b400b88d11132 0x4e40f140478012 0x1b64534822f0476 0x318c47089950786) (w 0x97c135805d01f2 0x29f44d0817b0e2a 0x26344a6833b0922 0x22640ff854f026a)) (q (w 0x25b421b801711a2 0xf4202cc3330012 0x1861ee859302ea 0x5e42e28ba908dd) (w 0x257c43b82a509e6 0x24bc1c583a280c7 0x283402388b700b2 0x1d743e287f100c6)))) (q (q (q (w 0x1f743cf87530e6e 0x10dc24e87e50fc2 0x7fc2a781351312 0x25b400b88d11132) (w 0x3732023c00912be 0x4d44d78ccf025e 0x48202cc1ff0a9e 0x141c2e284310af6)) (q (w 0x1e743f187f71346 0x1646ac87691b92 0x2a7c4c184e90a3e 0x24bc19d83970402) (w 0x153c09a898d129a 0x5c468889903fe 0x44ca85f512be 0x110c199800912da))) (q (q (w 0x11c2218007008e 0x26ac06240078012 0x2cf406d898280b3 0x268421782010d06) (w 0x257c023800700de 0x22640ff854f026a 0x244b6801711a2 0x19940808ada800f)) (q (w 0x38421e812111c2 0x2c9c283851d04d6 0x9542fb84911346 0x1ffc4d587dd1486) (w 0x153c09a874b0e92 0x11e2e9833b03fe 0x1c408884f116a5 0x2c9c29e857b0cca))))))) (q (q (q (q (q (q (w 0x1f7452185f70472 0x5ec07c89e102fe 0x7fc09a854f008e 0x15ec108807080c7) (w 0x27840bf82391b72 0x1960ff854f026a 0x23841e1823b14d1 0x1e7c2488ac707d2)) (q (w 0x1e2c3f880650fca 0x5ec4f080f900c6 0x260c36d801d008e 0x26344a6833b030e) (w 0x22640ff854f026a 0x1c231801711a2 0x11e004896d1312 0x1845ce80350449))) (q (q (w 0x171201ac38b132a 0xf142be870d11ca 0x343c1fa40618db2 0x1adc03088b700c7) (w 0x21243ee87fb0a7a 0x4d43a587490ea6 0x234444c81ff0a9e 0xe2c4b68333023a)) (q (w 0x1c023892f006a 0x18600480170b76 0xbac205842304b9 0x17415582bb044a) (w 0x22dc07f817907ea 0x22640ff854f026a 0xccc08e896d11a2 0x2400b85bb0716)))) (q (q (q (w 0x10bc0318007030e 0x47446888991346 0x24bc1c5896d0666 0x1840048017008e) (w 0x3162032c007030e 0x25c27483ad15c2 0x171402e80b90556 0xf142be81790386)) (q (w 0x153c09a88b701fe 0x25b4468889903fe 0x1c01a8333023a 0x18c00480170b76) (w 0x1f943ee875d0fe2 0x4740c3806100ca 0x11c497838b0666 0x1be44fa4035800e))) (q (q (w 0x11e36080b911ea 0xd41998007023a 0x27244308cd4806b 0x21da030c54f026a) (w 0x2bb408a88070e66 0x1962c98b190cc6 0x36e44de86651a99 0x1ffc3ee865115da)) (q (w 0x1b6c3a58749146a 0xc445804067846e 0xbd419b89b70d52 0xcdc10c80d701aa) (w 0x162c02e88770a26 0x1944ca806702fe 0x8dc3d98061116e 0x26240c389830db6))))) (q (q (q (q (w 0x22640ff854f026a 0x244b6801711a2 0x18601a800708c6 0x22dc0c38c3900c5) (w 0x153c497828f07fa 0x118c6a480351132 0x1840008995000e 0x3524166800912da)) (q (w 0x1e003846300c2 0x136a01ac3c5006d 0x257c21b8d0b0312 0x25b409a8035116e) (w 0x265400b88d10012 0x226400389790892 0x22dc2c48bac806f 0x244b68135006a))) (q (q (w 0x7f443b8449132a 0x5c4688899006e 0x3201bc00712f2 0x12c01088b701fe) (w 0x262401b892f0716 0x25b400b88d1026a 0x1c4bc88990012 0x1c4bc80130666)) (q (w 0x1f2401c8988801b 0x2264004896d125e 0x344af800712f2 0x1a2c0178bb68043) (w 0x166c08280fd11ea 0xf445b821b0b12 0x11244ca80211312 0x5c4688135001a)))) (q (q (q (w 0x25e444c800912da 0x1d242c5402f800e 0xbc19b8877092a 0x5c46881351312) (w 0x257c44c800912da 0x134054402f801a 0x234409a80ff078a 0x2654004896d002e)) (q (w 0x1bc00389790892 0xbc44c895f001a 0xa0c31d8380801b 0x1b0c36386fb07b2) (w 0x1a0c38d83f901fa 0x22dc10d8021005e 0x30e40038979001a 0xa5445b400d805e))) (q (q (w 0x234409a80350043 0x2264004896d002e 0x1c4bc8449132a 0x1314240402f801a) (w 0x166c05c846111ea 0x474199813d18ea 0x25e4006850f0012 0xbe017892f000e)) (q (w 0x61c51a82bf1305 0x244b68cd50e96 0x265400b88d11132 0x3400389790892) (w 0x1c4bc8021005e 0x25e400681b1001a 0x340c244400d800e 0x24bc00c805d03c6)))))) (q (q (q (q (q (w 0xb24177816903ee 0x24dc20d867d0a22 0x11244ca801711a2 0x31d414a88b7030e) (w 0x25e428783330d56 0x345b9811d000e 0x6c444c800912da 0x244b6800d16e6)) (q (w 0x6600389791132 0x96c5d684e71c0d 0x5dc00f805d10ee 0x8dc6ee87930ea2) (w 0x22dc07f81f70032 0x2dcc0c382951306 0x25e42248995001a 0x5c4688135000e))) (q (q (w 0x1e44c800912da 0x27540cc811b0295 0x99c677400d841e 0x38c1dc40178676) (w 0x860fc80068033 0x1a0c10084e50575 0x21da017c3330886 0x1fc42e284f30582)) (q (w 0xbc4c4844b0fba 0x25b46df895f0666 0x1a0c53f402f8b76 0x14f44c486b70886) (w 0x1fc442487dd0896 0x21dc27985c50fe6 0x15f40fd802f0112 0xccc36c86ff000e)))) (q (q (q (w 0x23442dd8dbf12be 0x86004896d0042 0x1c01084a5116d 0x1f5c01686a48043) (w 0xdc2016c3330d06 0x240c3802d08ba 0x474199808d0576 0x1c4f28021000e)) (q (w 0x1aa2010c01d0dfe 0xbfc21484c51b26 0x45c2d7803311ea 0x3b42a0402d8e36) (w 0x304c3c587dd0f2a 0x262410086831306 0x24bc017c33b1b6a 0x36fc4af8007071a))) (q (q (w 0xd62dd800912da 0x257c004802f12d9 0xde19b8b62805f 0x1f1401b81bb10ed) (w 0x112c00b87e1125e 0x257c00384370c42 0x16ec004896d1b7e 0xa8c15689f4802f)) (q (w 0x30e4429802f125e 0x1bfc00380171312 0x16ec004896d1b7e 0x2c1c639402f806a) (w 0x5ba01ac4370c42 0x1e6451a803d9b56 0x1c1c6892f15ae 0x1b0467d404b805e))))) (q (q (q (q (w 0x22743c5803c809b 0x2c3a01ec00912da 0x36bc0b74061842e 0x54c1bd406395ae) (w 0x2a341d88063125e 0x1e041fb8a27116e 0x83c02689890096 0x11a025c02f000e)) (q (w 0x2624023cd491872 0x1c1c6892f007a 0x30fc408406388c6 0x97c6b18b6101ea) (w 0x2864645807b0672 0x904535891f129e 0x186c38d867f0d12 0xec4c182ad046e))) (q (q (w 0xe6c0048989030e 0x16ec01dc03f000e 0x24bc03186d90dfe 0x12c4688989007a) (w 0x18c0038061005e 0x11c017804b11a2 0x27d201ec02f08c6 0xdd412f86830ac2)) (q (w 0x1e2c4c489ab1a92 0x24bc19d8dab08fa 0x260c2318007071a 0x244b6803d030e) (w 0x30544a7403f805e 0x3404980850296 0x18401d4047841e 0x25b44c4847d125e)))) (w 0x11c0c389830012 0x4b800e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,1491011),(2,121),(3,136349643374645),(4,14429388853),(6,9150413810312816951416),(7,14631420108),(8,614090199279714842849350058170),(9,15503990824),(10,689131016530862120),(11,614078710204211849590483525654),(12,139103657451673),(13,76473745600619275146928169),(14,136347764326453),(15,84626320145663420233056273),(16,74957828471566851885039638),(17,10920940888539839766533),(18,123159664394264),(19,16711417908),(20,15033172057),(21,812120101642985617424204243012),(22,41210895647380986130912827510944374904),(23,5030532795504687935665882731454486),(24,15571149015),(25,14832746653),(26,2089328376143321542758669733904392),(27,12282175633),(28,1892577),(29,188591443095251671345913021708059506032476022511149097),(30,5030347102986789263346574108729366),(31,5030495657303509374257635757727766),(32,266422067330663802778540611490966624846995159131693081),(33,886396201694690895436865437737),(34,17176161212651133885522671750941250883452875393474737884962841),(35,9150490385250780389496),(36,8412152194057900466201),(37,2810231493342692723064316298289870662013460521),(38,1117019714671075448),(39,1182081070102621323902466760280215765614010388),(40,123707407343668),(41,1253428),(43,15101165727),(44,562197647966791730944219000640852363304985),(45,20771276772421694232978857711550832665),(47,574460400068223070638363279400),(53,55617339989817375044288552),(57,905324691312410664),(58,79723788034088),(59,9298167937677739131028),(60,8560194577642531717172),(62,110510113611816),(64,15503908904),(65,8032601757908981983470255819898884),(70,110511187370024),(72,15101141152),(85,103916130172968),(86,623991299749632836744430034969),(88,767554862920504595993302646806),(89,5679644201892659830116749954187286),(92,127557242003632),(93,1026936177184374916),(95,125357748543540),(108,136353871921272),(110,119688268381867749201772610),(113,2072765),(119,11363757329598632009769),(121,15973753033),(129,84628054247696038992486408),(137,10000425012),(142,15638011944),(145,10537312308),(146,10000310324),(150,136904567267492),(163,139104865673336),(172,123709689569425),(174,7416419867934277705863),(182,9798992004),(183,136352931709028),(195,1876169),(199,2039860),(214,2040009),(216,15503990985),(222,828762948294066216),(227,8523224525002375233576),(230,963870386418819095),(234,6715339975152680247319),(236,990889235472162964),(252,101165741318184),(256,127008962691272),(271,15503687840),(287,2072783),(288,1008927826928844958),(289,95118829191208),(292,90718635196456),(293,125905154768936),(295,84628386433217748785111057),(297,12617969311017995591705),(298,15237406969483745345567),(300,1026915284114505769),(315,96218475716648),(318,127005875298344),(325,1035927981061619753),(329,2039880),(335,14362280022),(338,9150485859658302169097),(341,100617126412328),(344,6789194543930004275240),(345,8560118009300832780328),(346,7895931626660713087110),(349,8560118009300698333224),(353,9298167939327006572692),(354,9335079445720555003957),(360,12483674284),(364,107598678058756990325628973),(366,123705796829329),(388,123708817088660),(389,12282208308),(396,846774596413063205),(402,7674633752569565028488),(403,11879686184),(404,1387177408666705956),(405,12282232884),(409,1450024),(419,12282388532),(420,12550823988),(421,12013690932),(434,846777896961998900),(435,828760198978109492),(436,136903559659545),(437,846777896022474804),(450,12416639028),(451,9150616485490188025908),(452,139104932519988),(453,12416639016),(458,12415565864),(460,16711622708),(461,12282175635),(463,2039991),(466,12617973935),(467,15638241320),(471,127007083511974),(476,126456455159961),(483,123709487816756),(489,12684992564),(495,1135037413527888044),(501,124825391341386643966189609),(504,8781501455633728413838),(510,309514329519489523862856769561),(513,309511608144956658305802092552),(518,8053940326),(519,103365904597032),(524,1459221259950268420),(533,762626982664218128420459421716),(545,15638257704),(546,12027736547755672788998),(547,124258908332084),(548,2072801),(550,16710942744),(560,1035945575865442438),(562,12685000756),(564,1753174),(579,123158792175712),(585,287234733911821991750637297705),(586,124825391300854247319658521),(591,125907839983764),(594,10537345064),(596,123707407458356),(607,127558718431396),(609,101166076895284),(637,100616052646041),(658,2039848),(660,127008962437172),(704,12684861492),(710,9150634525732254580777),(747,828762947891413139),(749,711652309847171095),(773,1044961019980455988),(798,562197647966791730944219014152751562432537),(811,7261357684284088551168453196193858),(815,15436906723),(820,1639370194458083372),(844,12282150964),(845,2072760),(846,1908913),(882,16712007732),(897,14942159953224739758086),(912,1751936540138848260),(913,3481897),(915,1787965337157812228),(919,1842008532686258180),(923,3547445),(925,1769972931565568044),(937,3547417),(938,89464311009554755215458329),(958,2941239),(961,12617769105),(964,217896187293743957622208512008),(976,828760199582089268),(989,812120101089506725772310945817),(995,3514697),(996,3800421132487614603289),(1003,9298203975272059240620),(1005,12349341748),(1006,3383639),(1009,3514711),(1014,118210989957172),(1018,2040039),(1019,3514721),(1023,3416421),(1030,3481959),(1046,15237560107816880586802),(1065,101166882201753),(1066,3984960646211910934569),(1076,103366442246196),(1079,12282028084),(1088,1031425481684066356),(1094,1126003273419391148),(1102,124825391300854246111780895),(1103,255046176679795867854066466838),(1121,2040037),(1141,9150233644883486449693),(1146,1117012568181407864),(1184,16980345005),(1231,26599578080260235085398024),(1232,3579060201952221798408),(1233,12618009843414641926169),(1237,3383607),(1242,2109588490735310590562870363340808),(1243,12617752721),(1247,16846127252),(1254,1022632168259496368033604354070),(1260,16980345020),(1262,1116981226327769118),(1264,10330573015638421454853),(1266,101715094208552),(1267,88517128732696),(1274,2048231),(1275,2072807),(1282,716157013416132750),(1286,31133418915280303409061913),(1288,8744747577974843482260),(1292,100617260572822),(1299,101166882218137),(1306,3416373),(1313,3383655),(1332,11363716799950899028004),(1350,1523889),(1351,1071983720074371111),(1370,65968618583419216146528560072083316754),(1386,136899398647832),(1387,11437445226701668032534),(1391,130857454641328),(1398,107598678076772488547999780),(1401,963857191877664901),(1405,9150553435095270719608),(1408,12685000861),(1411,124825428261901887647326246),(1438,130857387475110),(1457,100617126355089),(1465,1117002664724062233),(1487,106691540967682450026733606),(1490,31133049917325893372657672),(1495,15237406969483745345561),(1499,2048175),(1506,2072781),(1507,7674633752569565028492),(1512,108202698242201285109932073),(1514,881451091183166767883663024196),(1515,107599010100150317097787465),(1519,1117002665260949529),(1520,1067478469435760772),(1521,1459210814321369092),(1524,84628386370159656816549910),(1528,215511728767022),(1530,103365905473693),(1533,767554863141906060573401137174),(1564,1892529),(1568,126457528705126),(1584,13208337187768711503919),(1593,124523196739434889154707464),(1605,100616455266454),(1612,2039961),(1639,26599578012709539679510548),(1649,15385147558010829815834),(1658,9150409306713055330424),(1661,136353133355128),(1663,9150337241971252297848),(1669,136354543009912),(1676,8486204919017993150497),(1678,9150404802561591402519),(1682,136904834859108),(1688,16980574328),(1694,16710549528),(1700,128108607766600),(1703,84628054391816724827807751),(1734,108207678867607536974618697),(1740,125908712800453),(1743,240186664672854735527751106568),(1749,11363649245956488470569),(1750,1044949476249731207),(1754,255042247670882120309248696342),(1757,84628054391811227068342280),(1759,1117015866312695895),(1763,1121522216464916676),(1773,15101173920),(1780,255046176163273525740431646761),(1801,138555176222744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733475 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f5c35282f307e9 0x12c6a486831872 0x118c01e8187007e 0x1bfc36c8021005e) (w 0x7e2010c5bb003a 0x2e7a017c00713ca 0x13cc15d85c50c2a 0x97c43b82eb0afa)) (q (w 0xee445b81f5002a 0xe6c64581bd16c6 0x1c4c484a50556 0x25b40a1892f0252) (w 0x5201ec3330012 0xf40e3827d0bae 0x23440a1892f0666 0x257c6df801d005e))) (q (q (w 0x4a42dd800912da 0x5600389e50042 0x6f2006c00d000d 0x50c497839b00d6) (w 0x47415d800d11a2 0x279400a808d0666 0x4a4003800912da 0xfac639400d8042)) (q (w 0x13cc03684370c42 0x16dc100802c802b 0x83c1fc8b010d16 0xb424f858c805b) (w 0xfe4580868b15be 0x45c2d781d911ea 0x83c2ba857d116e 0x23ac2e2402f8b6e)))) (q (q (q (w 0x22dc35484e90a1a 0x213c386802d0cc6 0x36ac3c987370fee 0x27d44c186ed19f6) (w 0x1c3418c390402 0x244b68dbf0db2 0x374386402d8b76 0xae20c86690056)) (q (w 0x253401584ab19f5 0x1c9c3d58813131a 0x10ac07780230e42 0x211c3b6878b0f7e) (w 0x188413383eb1bd2 0xbc0168989086e 0x16ec4a6895f1b7e 0x23440a2813f001a))) (q (q (w 0x841c6892f0286 0x1b64003800912da 0x14e45e84023803a 0x1e2c3808a43105a) (w 0x36ac42a85d30c36 0x26240b786d90676 0x234400e8023009a 0x25b41c6892f0286)) (q (w 0x3401080070012 0x21dc00a89888047 0x289c19b802b9872 0x257c003814311a2) (w 0x16ec004896d1b7e 0xbe2798034805b 0xba01ac621160d 0x27d443b898900da))))) (q (q (q (q (w 0x322c01b86c704be 0x36fc016892f1432 0x1c004896d12be 0x3401081290b76) (w 0x11c68e402d8046 0x25b44ca89f70032 0x28140ae80c68033 0xcdc54683230766)) (q (w 0x83c51385b707ee 0x2a34429803a805f 0x2864363834d13ea 0xbc4688143125e) (w 0xb400c86ff0db2 0x84094800d0046 0x16ec003800912da 0xfe43c1802a801b))) (q (q (w 0x5c10f89888033 0x24bc00c88d10286 0x22dc10b84a509f6 0x257c6df801d078a) (w 0x16ec003800912da 0x2b5a00bc00d0776 0x76200cc0430efa 0x861fc85b70066)) (q (w 0x1a9405c80331421 0x35243418c390fae 0x23440a180191312 0x61c08b89830042) (w 0x24bc252846312da 0x24003821709f6 0xf141df83c3116e 0xeec00b801d0dfe)))) (q (q (q (w 0x684671400d801a 0x8846ed8d0a802f 0x173c2cd81588033 0x25e400c8006803b) (w 0x4ec4944007801a 0x262a006c7f5089a 0x224200cc89307fa 0x1efc3dd40239932)) (q (w 0xb629280068057 0xbe003800906d1 0xcec6da8c990bb5 0xee64c887c806f) (w 0x6a014c54f0051 0x11244b9401b9282 0xb1201ec0070fea 0x249437385870036))) (q (q (w 0xbc003803d0f92 0x15a00dc463005a 0x7540e6803d9bb6 0x229416e8866807f) (w 0xf446081f703fa 0x9044ec404383ea 0x2f14071823f1882 0x12fc00740478fea)) (q (w 0x16bc1178d2512fa 0x233c1948dab0b6e 0x3bc02c863d17f6 0x1d2c3a48a351356) (w 0xbc0068987005a 0x1c3fa89290676 0x29428680d28097 0x16bc580800f017a)))))) (q (q (q (q (q (w 0xcdc4678bf50b6e 0x2fa443981f503fe 0x64459804b049e 0x24a40068047015a) (w 0x5c400387f50012 0x16ec0178553005a 0x1fd45e280ac8033 0x2c044df8bb6808f)) (q (w 0x229410680330042 0x249c027805b01ea 0x24ac31085530006 0x16dc2d7800f008e) (w 0xb43e48a0d1182 0x112019c007005e 0x203c39b87c70fc6 0x11631085531022))) (q (q (w 0x1b0c2e88d8d0e35 0x3c6cc8dc6809f 0xc022804f0066 0x1b64255892b0c42) (w 0x16dc2d7800f008e 0xb43e48a0d1182 0x2c02019c007005e 0x1e0c052850d178e)) (q (w 0x8241028867114a 0x16bc007803303ea 0x1f2450688c10b6e 0x66016802f0032) (w 0x86c2d4801d0165 0x100c459804b0b12 0x24a400689730676 0x1bc2a9846302e2)))) (q (q (q (w 0xbc00c801b015a 0x3601680070fea 0x2494021803f1749 0x2400c800d0f92) (w 0xa4c016806f005e 0x36003839f000e 0x4b200cc50d001d 0x37a45348023045e)) (q (w 0x216c3c587830776 0x384c36c801507d6 0x16dc2d7800f178a 0x1c2268437006e) (w 0x2b540068009053e 0x1c64c800d000e 0xa4c0034015805a 0x85401e4015802a))) (q (q (w 0x3414f844d006e 0x3401280070012 0x5469e802d0012 0x1c1498007001a) (w 0xec4f3803c802b 0x227c46188908037 0xcec133801b0286 0x14942a580251a7a)) (q (w 0x54004829f0526 0x32640068007089a 0x36b42304007800e 0x1400340098902) (w 0x2262006c053000f 0xce418c4015800a 0x146c2bc80168037 0x560068014802f))))) (q (q (q (q (w 0x761a5811306cd 0x8e00383950985 0xaca00ec0070039 0xccc30582bb19fe) (w 0x92c1ca801d074e 0x1d5200ec005000e 0x26ac39183750036 0x1c13387490e9e)) (q (w 0x234409981ff02fe 0x25e4091806f0b6a 0x1c45b8581078e 0x262431580308037) (w 0x257c00e801b004b 0x22dc1e3897917be 0x1c0028187002a 0x1cec2198bf08037))) (q (q (w 0x1af416a8bd10bfa 0x290c39183750eaa 0x1d3c1f483e71356 0x40c3c489b50e92) (w 0x26342da88d10266 0x6c1028bdf00de 0x257c3108267002a 0x9400e8005030e)) (q (w 0x25e200dc00512da 0x144b6801b0b42 0x1f2410089888037 0x6c29a895f003a) (w 0x6e0028187002a 0x2262012c00700a1 0x1400d892f070e 0x220457d402d800e)))) (q (q (q (w 0xd1c4b6838506f6 0x1c00d8005125e 0x36ec24a8748805f 0x220434c8cf511a2) (w 0x2dcc1858385116e 0x257c00e806f005e 0x14a44c48347030e 0xb4002801b125e)) (q (w 0x1c0c7401b800e 0x273200dc01b003b 0x1c372402d9356 0xc60038366805f) (w 0xe62019c00706c9 0x1c1c24037800e 0xf600383d28077 0x48a01fc00706d5))) (q (q (w 0x1c0894043800e 0x11e0038124808b 0xd22025c007068d 0x1c232404f800e) (w 0x14e003869880a3 0x1e8202bc0070655 0x1c05f4059800e 0x126003804880b7)) (q (w 0x1fb2030c0070fb5 0x1c1c44063800e 0x19e003886880cb 0xc2a034c00710dd) (w 0x1c013406b800e 0x1b60038580804f 0x111a038c0070951 0x1c1ca407b800e))))))) (q (q (q (q (q (q (w 0x216003824880ff 0x103a043c0070485 0x1c03c4089800e 0x17e003805e80f3) (w 0x257a003c0070155 0xca045c96d0f92 0x140400c403380da 0x11c0b6401981a2)) (q (w 0x2140184045808a 0x1fc039408d808e 0xc9c04382b080e7 0xccc044408f80fe) (w 0x21401f409381c6 0x1ca04ac16d007f 0xfa039c07d04ee 0x25201fc16d008e))) (q (q (w 0x10c019404780ce 0xfe033803e8067 0x21c027807305a1 0x8c0368033008e) (w 0x962023c07f0086 0x1b3405d404f80b2 0x8c0218033010a 0x226202cc01b00fe)) (q (w 0xec038400d801a 0x6c027803080cf 0x2620d80088063 0x3a003c007007d) (w 0x3e5e285b70b5e 0x162027c42f075d 0x1e40444047808e 0x257c03f8333023a)))) (q (q (q (w 0x21c4464059800a 0xcc03680230d8e 0x29c06c402380fe 0x23c02a85ab0032) (w 0xfc1d2807505a2 0x197c03d833300fe 0x6600d85210102 0x445f083df0a55)) (q (w 0x1b1c06c808d0a1a 0x14401e868b176e 0x8c2da82250032 0x51c040865f00f6) (w 0x18400681710a42 0x2e92008c01b00fe 0x6609d8463054a 0x2f5c2e284eb0cad))) (q (q (w 0x1ffc00b880d0fe2 0x268c3ef87e10fba 0x10dc00c821311a2 0x15644c185d30c32) (w 0x6600d857d03ea 0xf4043805f007d 0x262422187d70596 0x22dc04989950032)) (q (w 0xccc008896d008e 0x34497807f00c2 0x118c2dd8003000a 0x22008c0590036) (w 0x4742878d0b0b4a 0x2e944b640098b42 0x244af82a50b42 0x7d44ee89890266))))) (q (q (q (q (w 0x1fc03080250026 0x14006892f12f2 0x1a400340098022 0x1e29280090716) (w 0x99c1bb8c610161 0x8340104009800e 0x52008c06d0086 0x19fc07940138526)) (q (w 0x84c1928050802b 0x6c02440198f06 0x26dc43b4021800e 0x8e003806d049e) (w 0x9612f804f1311 0x1f745d7889d04a6 0x4446880230e92 0x1f5a011c007035a))) (q (q (w 0x1ff2019c01b0c6a 0xcc4c48aed113a 0x1bfc16986670466 0x6c00389830dae) (w 0x13d430d8bd48067 0x1aec2228be309a6 0x1fdc129853d0b8a 0x1e643ce87ff0fc6)) (q (w 0x4ec4c680330106 0x1f6443b83370026 0x6c00389830dae 0xcc00c88d08067) (w 0x1ed43de871f0afa 0x144c55a872f10ae 0x21dc07b870300ba 0x353c4f0817b02fe)))) (q (q (q (w 0x22dc102813b049e 0x1c00981ad0046 0x227401289a28033 0x8e00387dd04aa) (w 0x2416c86670925 0x1344c4861b0ba6 0x265436b802311a2 0x1ffc4d58a430002)) (q (w 0x4ec00c874b0e92 0x263400980210006 0x6c00381ad1306 0x8401481ad125e) (w 0x1424380050026 0xc40318af28003 0x1a4030804503d6 0x1c025803b00a6))) (q (q (w 0x4c0b880010013 0x14149895e8003 0x342a000c0010033 0xb2011c1ad0612) (w 0x3d400f8749002a 0x21dc30d82670046 0x4ec0d882231312 0x14497898313ba)) (q (w 0x4c23481ad0122 0x1c00085a10b76 0x4c0b880090036 0x19469840018032) (w 0x1400e800c8013 0x95412f8b3c801b 0x1a0c0bf842f0e92 0x23444c481ff1342)))))) (q (q (q (q (w 0x14d40e6892f0116 0x1b41fa4013800e 0x56017869d006e 0x664608a0d1251) (w 0x171435d84ef0081 0x5c3ee87fb0a7a 0x1d2c3a487530ffe 0x1b5c081857d1b3e)) (q (w 0x25f446788b31a32 0x1bc0b887c9081a 0x6400d80070ab2 0x1c29a81cd0006) (w 0x156400980150fea 0xe003846300de 0xc05680370d35 0x1bc23180130fea))) (q (q (w 0x333a001c0070ab2 0x81407a899f151e 0x22dc36186c50586 0x4434189f50b5e) (w 0x24bc045813b1312 0x1c00780210a6a 0xd4279802a801f 0x333c4948867086e)) (q (w 0xa2c005803101ea 0x1b1c0f683f104be 0xfd4028868b176e 0x7d410986150d3a) (w 0x1fd4013802f006e 0x15640108003001e 0x1c002806f08c6 0xc00e89788007)))) (q (q (w 0xe000800d000a 0x1ac034804500ed 0xad2004c0090a42 0x14c034805700b6) (w 0x5c4002801b0012 0x42318003001a 0x24bc04589888007 0xe40038463003a)) (q (w 0xc00085a1000a 0x2bcc0184001801a 0x1a403380450b42 0x12c0b8803b00a6) (w 0xc0068001000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h59 h64 h81 h95 h96 h106 h108 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,Z786,(R u37 (R u1 Z1666 1) 37),(R Z2618 u59 59)⟩,⟨⟨Z180,Z3922,Z180,Z180⟩,Z979,(R Z1865 u108 108),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z473,Z4028,Z473,Z473⟩,(R u21 Z1133 21),(R u120 Z2047 120),(R u64 Z3160 64)⟩,⟨⟨(R Z591 u28 28),Z4143,(R Z591 u28 28),(R Z591 u28 28)⟩,(R (R Z1393 u95 95) u123 123),(R u106 Z2361 106),Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z822 96),(R u106 Z1752 106),Z2657⟩,⟨⟨Z286,Z3943,Z286,Z286⟩,(R Z1015 u28 28),(R u101 Z1894 101),(R u120 Z2901 120)⟩,⟨⟨(R u106 Z503 106),Z4053,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u96 Z1216 96),(R u121 (R u106 Z2093 106) 121),Z3317⟩,⟨Z622,(R u96 Z1437 96),(R u127 (R u111 Z2414 111) 127),Z3608⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,Z906,Z1785,(R u120 Z2685 120)⟩,⟨⟨Z343,Z3965,Z343,Z343⟩,(R u21 Z1049 21),(R u101 Z1935 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z529,Z4088,Z529,Z529⟩,(R u57 Z1248 57),(R (R Z2195 u47 47) u59 59),Z3375⟩,⟨Z695,Z1517,(R u64 Z2452 64),Z3653⟩⟩,⟨⟨⟨Z149,Z3898,Z149,Z149⟩,Z941,Z1817,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1086 21),(R u111 (R u101 Z1995 101) 111),(R (R Z3076 u28 28) u59 59)⟩,⟨⟨Z554,Z4112,Z554,Z554⟩,Z1319,(R Z2299 u47 47),Z3467⟩,⟨Z736,Z1545,Z2566,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z795,(R u101 (R u65 Z1692 65) 101),Z2639⟩,⟨⟨Z184,Z3927,Z184,Z184⟩,(R Z985 u81 81),(R Z1869 u108 108),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z486,Z4036,Z486,Z486⟩,(R u85 Z1156 85),(R u120 Z2051 120),(R u64 Z3173 64)⟩,⟨⟨Z602,Z4151,Z602,Z602⟩,Z1424,(R u106 Z2368 106),Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z842 1) 21),(R u106 Z1756 106),Z2667⟩,⟨⟨Z291,Z3948,Z291,Z291⟩,Z1027,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,Z1220,(R u121 Z2109 121),Z3322⟩,⟨Z645,Z1444,(R u127 (R u111 Z2418 111) 127),Z3620⟩⟩,⟨⟨⟨Z113,Z3874,Z113,Z113⟩,Z923,Z1796,Z2689⟩,⟨⟨(R Z352 u69 69),Z3971,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨⟨Z538,Z4092,Z538,Z538⟩,(R u121 Z1268 121),(R (R Z2220 u108 108) u123 123),Z3432⟩,⟨Z701,(R u96 Z1527 96),(R u111 Z2465 111),Z3660⟩⟩,⟨⟨⟨Z158,Z3904,Z158,Z158⟩,Z946,Z1822,(R Z2776 u56 56)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1106 85),Z2011,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,(R Z1339 u122 122),(R u101 Z2311 101),Z3500⟩,⟨(R Z749 u47 47),Z1570,Z2583,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,Z1712,(R Z2645 u123 123)⟩,⟨⟨Z189,Z3932,Z189,Z189⟩,Z990,(R u37 Z1875 37),(R u127 Z2850 127)⟩,⟨⟨(R u106 Z492 106),Z4041,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1171 85),Z2055,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z613 u108 108),Z4158,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1428,(R u106 Z2373 106),Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,Z1770,Z2677⟩,⟨⟨(R Z297 u69 69),Z3953,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1036,(R u37 Z1909 37),(R u57 Z2917 57)⟩,⟨⟨Z517,Z4063,Z517,Z517⟩,(R u96 Z1225 96),(R (R u106 Z2168 106) u122 122),Z3328⟩,⟨(R Z665 u69 69),(R u85 Z1478 85),(R u127 (R u111 Z2425 111) 127),Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,Z1800,Z2693⟩,⟨⟨Z402,Z3978,Z402,Z402⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1958,(R u57 Z2947 57)⟩,⟨⟨Z543,Z4099,Z543,Z543⟩,Z1288,Z2231,Z3437⟩,⟨Z718,Z1536,Z2488,Z3668⟩⟩,⟨⟨⟨Z164,Z3909,Z164,Z164⟩,Z959,Z1842,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z450 65),Z4018,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1110 85),Z2026,(R u57 Z3124 57)⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3512⟩,⟨(R u111 Z768 111),(R u96 Z1646 96),(R Z2592 u122 122),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z817 96),(R Z1737 u42 42),Z2650⟩,⟨⟨Z258,Z3937,Z258,Z258⟩,Z1001,(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120)⟩,⟨⟨Z499,Z4047,Z499,Z499⟩,Z1194,Z2064,(R u127 (R u111 Z3251 111) 127)⟩,⟨(R Z617 u108 108),(R u96 Z1433 96),(R u111 Z2409 111),Z3574⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,Z899,Z1774,Z2681⟩,⟨⟨Z332,Z3959,Z332,Z332⟩,Z1040,(R u37 Z1915 37),(R u57 Z2925 57)⟩,⟨⟨Z521,Z4084,Z521,Z521⟩,Z1235,Z2185,Z3341⟩,⟨(R Z670 u69 69),(R Z1496 u95 95),(R u111 Z2430 111),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3892,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z932 u81 81),Z1810,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3985,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R u57 Z2953 57)⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,(R Z1311 u28 28),Z2241,Z3454⟩,⟨Z722,(R u96 Z1540 96),Z2541,Z3691⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,Z969,Z1851,Z2796⟩,⟨⟨Z462,Z4024,Z462,Z462⟩,Z1129,Z2042,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z587,Z4138,Z587,Z587⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3519⟩,⟨Z779,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2610,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,Z788,(R u37 (R u1 Z1672 1) 37),(R Z2619 u59 59)⟩,⟨⟨Z181,Z3923,Z181,Z181⟩,Z980,(R Z1866 u108 108),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z476,Z4031,Z476,Z476⟩,(R u21 Z1140 21),Z2048,(R u64 Z3162 64)⟩,⟨⟨Z592,Z4145,Z592,Z592⟩,(R u96 Z1421 96),(R u106 Z2362 106),Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z823 96),(R u106 Z1753 106),Z2661⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,Z1016,(R u101 Z1895 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u106 Z504 106),Z4055,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 (R u96 Z1217 96) 120),(R u121 (R u106 Z2096 106) 121),Z3318⟩,⟨Z631,(R u96 Z1438 96),(R u111 Z2415 111),Z3610⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,Z920,Z1787,(R u120 Z2686 120)⟩,⟨⟨Z346,Z3967,Z346,Z346⟩,(R u21 Z1052 21),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨Z531,Z4089,Z531,Z531⟩,(R u57 Z1251 57),(R (R Z2196 u47 47) u59 59),Z3395⟩,⟨Z697,Z1518,(R u64 Z2455 64),Z3654⟩⟩,⟨⟨⟨Z150,Z3900,Z150,Z150⟩,Z943,Z1818,Z2753⟩,⟨⟨(R u65 Z437 65),Z3999,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1102,(R u101 Z1996 101),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z555,Z4124,Z555,Z555⟩,(R Z1336 u122 122),(R u111 (R u101 Z2304 101) 111),Z3488⟩,⟨(R Z746 u47 47),Z1546,Z2567,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z805,(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123)⟩,⟨⟨Z186,Z3928,Z186,Z186⟩,(R Z986 u81 81),(R Z1870 u108 108),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z488,Z4037,Z488,Z488⟩,(R u85 Z1159 85),Z2052,(R u64 Z3174 64)⟩,⟨⟨Z603,Z4152,Z603,Z603⟩,(R u96 Z1425 96),Z2370,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z847 1) 21),(R u106 Z1758 106),(R u120 Z2674 120)⟩,⟨⟨Z292,Z3949,Z292,Z292⟩,Z1029,Z1905,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z513,Z4059,Z513,Z513⟩,(R u120 Z1221 120),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3323⟩,⟨Z647,Z1447,(R u127 (R u111 Z2420 111) 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,Z1797,(R u120 Z2690 120)⟩,⟨⟨Z378,Z3972,Z378,Z378⟩,(R u85 Z1062 85),(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨⟨Z539,Z4093,Z539,Z539⟩,(R u121 Z1271 121),Z2228,Z3433⟩,⟨Z707,(R u96 Z1529 96),(R u111 Z2470 111),Z3661⟩⟩,⟨⟨⟨Z159,Z3905,Z159,Z159⟩,Z954,Z1831,(R Z2777 u56 56)⟩,⟨⟨(R u65 Z446 65),Z4011,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1107 85),Z2016,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z559,Z4128,Z559,Z559⟩,(R Z1340 u122 122),(R u111 (R u101 Z2313 101) 111),Z3505⟩,⟨(R u111 Z757 111),(R (R Z1577 u32 32) u63 63),(R Z2588 u122 122),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z811 96),Z1724,(R Z2646 u123 123)⟩,⟨⟨Z190,Z3933,Z190,Z190⟩,Z992,(R u37 Z1878 37),Z2851⟩,⟨⟨(R u106 Z495 106),Z4042,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1180 u95 95),(R u120 Z2056 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z614 u108 108),Z4159,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1430,(R u106 Z2374 106),Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,Z896,Z1771,(R u120 Z2678 120)⟩,⟨⟨(R Z298 u69 69),Z3954,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1037,(R u37 Z1910 37),(R u57 Z2918 57)⟩,⟨⟨Z518,Z4079,Z518,Z518⟩,(R u120 (R u96 Z1226 96) 120),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3335⟩,⟨(R Z666 u69 69),(R u85 Z1481 85),(R u111 Z2426 111),Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3887,(R u65 Z125 65),(R u65 Z125 65)⟩,Z928,Z1801,Z2697⟩,⟨⟨Z403,Z3979,Z403,Z403⟩,Z1076,(R u37 Z1959 37),(R u57 Z2948 57)⟩,⟨⟨Z544,Z4100,Z544,Z544⟩,Z1305,Z2232,Z3439⟩,⟨Z719,(R u96 Z1537 96),(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨Z172,Z3911,Z172,Z172⟩,Z962,Z1843,(R u120 Z2793 120)⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,(R u85 Z1111 85),Z2029,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z566,Z4134,Z566,Z566⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2322 101),Z3514⟩,⟨(R Z771 u95 95),(R u96 (R Z1653 u95 95) 96),(R Z2593 u122 122),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z819 96),(R u106 Z1749 106),Z2651⟩,⟨⟨Z261,Z3938,Z261,Z261⟩,(R Z1011 u28 28),(R u101 Z1889 101),(R u120 Z2889 120)⟩,⟨⟨(R u106 Z500 106),Z4048,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1206 u32 32) u56 56),(R u57 Z2076 57),(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128)⟩,⟨Z618,Z1434,(R u127 (R u111 Z2411 111) 127),Z3577⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z901,Z1775,Z2682⟩,⟨⟨Z333,Z3961,Z333,Z333⟩,Z1041,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z522,Z4085,Z522,Z522⟩,(R u57 Z1239 57),(R (R Z2191 u47 47) u59 59),Z3347⟩,⟨Z671,Z1500,Z2435,Z3647⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3895,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z933 u81 81),Z1811,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3989,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u57 Z2955 57)⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,(R Z1312 u28 28),Z2242,Z3456⟩,⟨Z723,(R u96 Z1541 96),Z2562,Z3694⟩⟩,⟨⟨⟨Z176,Z3918,Z176,Z176⟩,Z970,Z1854,Z2797⟩,⟨⟨Z465,Z4025,Z465,Z465⟩,(R u21 Z1130 21),(R u120 Z2043 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z588 u28 28),Z4139,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R Z1390 u95 95) u123 123),Z2343,Z3521⟩,⟨Z781,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z2615 u59 59),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3782,(R u1 Z10 1),(R u1 Z10 1)⟩,Z790,(R u37 (R u1 Z1677 1) 37),(R Z2620 u59 59)⟩,⟨⟨Z182,Z3924,Z182,Z182⟩,Z982,Z1867,(R u120 Z2838 120)⟩,⟨⟨(R Z481 u42 42),Z4032,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1142 21),(R u120 Z2049 120),Z3167⟩,⟨⟨Z596,Z4146,Z596,Z596⟩,Z1422,(R u106 Z2366 106),Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z825,Z1754,Z2662⟩,⟨⟨Z288,Z3945,Z288,Z288⟩,Z1018,(R u101 Z1898 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u106 Z505 106),Z4056,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u120 Z1218 120),(R u121 (R u106 Z2100 106) 121),Z3319⟩,⟨Z634,(R u96 Z1439 96),(R u127 (R u111 Z2416 111) 127),Z3612⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,Z921,Z1788,Z2687⟩,⟨⟨(R Z348 u69 69),Z3968,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1053 21),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨Z532,Z4090,Z532,Z532⟩,(R u57 Z1254 57),(R u111 Z2209 111),Z3417⟩,⟨Z698,Z1519,(R Z2457 u47 47),Z3656⟩⟩,⟨⟨⟨Z155,Z3901,Z155,Z155⟩,Z944,Z1819,Z2770⟩,⟨⟨(R u65 Z440 65),Z4001,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1103 85),(R u111 (R u101 Z1998 101) 111),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z556,Z4125,Z556,Z556⟩,(R Z1337 u122 122),(R u101 Z2307 101),Z3491⟩,⟨(R Z747 u47 47),Z1551,Z2573,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z806 96),(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123)⟩,⟨⟨Z187,Z3930,Z187,Z187⟩,(R Z988 u81 81),(R u37 Z1873 37),(R u120 Z2842 120)⟩,⟨⟨(R u106 Z489 106),Z4038,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1167 85),(R u120 Z2053 120),Z3183⟩,⟨⟨Z605,Z4156,Z605,Z605⟩,(R u96 Z1426 96),Z2371,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z849 1) 21),Z1761,Z2675⟩,⟨⟨(R Z294 u69 69),Z3951,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1031,(R u37 Z1906 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,(R u96 Z1222 96),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3325⟩,⟨Z650,(R u21 Z1449 21),(R u111 Z2421 111),Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,Z925,Z1798,(R u120 Z2691 120)⟩,⟨⟨Z396,Z3973,Z396,Z396⟩,(R u85 Z1064 85),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨Z541,Z4097,Z541,Z541⟩,(R u121 Z1274 121),Z2229,Z3434⟩,⟨Z710,(R u96 Z1530 96),Z2476,Z3663⟩⟩,⟨⟨⟨Z160,Z3906,Z160,Z160⟩,Z956,Z1839,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z447 65),Z4013,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1108 85),Z2020,Z3105⟩,⟨⟨Z560,Z4130,Z560,Z560⟩,Z1341,(R u111 (R u101 Z2316 101) 111),Z3508⟩,⟨(R u111 Z759 111),(R u96 Z1643 96),(R Z2589 u122 122),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z813 96),Z1728,Z2647⟩,⟨⟨Z191,Z3934,Z191,Z191⟩,Z995,(R u37 Z1879 37),(R u127 Z2852 127)⟩,⟨⟨Z497,Z4043,Z497,Z497⟩,Z1182,(R u120 Z2057 120),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z615 u108 108),Z4165,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u96 Z1431 96),Z2375,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1772,(R u120 Z2679 120)⟩,⟨⟨Z318,Z3955,Z318,Z318⟩,Z1038,(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨Z519,Z4080,Z519,Z519⟩,(R u120 Z1227 120),Z2170,Z3337⟩,⟨(R Z668 u69 69),(R u85 Z1490 85),(R u127 (R u111 Z2427 111) 127),Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3888,(R u65 Z126 65),(R u65 Z126 65)⟩,Z929,Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z404,Z3981,Z404,Z404⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R u57 Z2950 57)⟩,⟨⟨Z545,Z4104,Z545,Z545⟩,(R Z1309 u28 28),Z2233,Z3445⟩,⟨Z720,(R u96 Z1538 96),(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨Z173,Z3913,Z173,Z173⟩,Z967,Z1844,(R u120 Z2794 120)⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,(R u85 Z1112 85),(R Z2034 u56 56),(R u121 Z3137 121)⟩,⟨⟨Z567,Z4135,Z567,Z567⟩,(R (R Z1365 u28 28) u59 59),Z2329,Z3515⟩,⟨Z777,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2594,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z820 96),Z1750,Z2655⟩,⟨⟨(R Z270 u5 5),Z3940,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1013 u28 28),(R u101 Z1890 101),(R u120 Z2892 120)⟩,⟨⟨(R u106 Z501 106),Z4051,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u96 Z1213 96),(R u57 Z2080 57),(R u64 Z3276 64)⟩,⟨Z619,Z1435,(R u111 Z2412 111),Z3578⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3862,(R u1 Z90 1),(R u1 Z90 1)⟩,Z903,Z1782,Z2683⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,(R u21 Z1045 21),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z524,Z4086,Z524,Z524⟩,(R u57 Z1242 57),(R (R Z2193 u47 47) u59 59),Z3351⟩,⟨Z693,Z1506,(R u64 Z2449 64),Z3651⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,(R Z934 u81 81),Z1813,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z415 1),Z3990,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1083 21),(R u111 (R u101 Z1986 101) 111),Z3052⟩,⟨⟨Z550,Z4108,Z550,Z550⟩,Z1313,Z2243,Z3458⟩,⟨Z724,(R u96 Z1542 96),Z2563,Z3716⟩⟩,⟨⟨⟨Z177,Z3919,Z177,Z177⟩,Z971,Z1857,Z2804⟩,⟨⟨Z470,Z4026,Z470,Z470⟩,(R u21 Z1131 21),(R u120 Z2045 120),(R u121 Z3150 121)⟩,⟨⟨(R Z589 u28 28),Z4141,(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z1391 u123 123),Z2345,Z3522⟩,⟨Z782,(R (R u96 Z1658 96) u128 128),(R Z2616 u59 59),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,Z792,(R u37 (R u1 Z1678 1) 37),Z2627⟩,⟨⟨Z183,Z3926,Z183,Z183⟩,(R Z983 u81 81),(R Z1868 u108 108),(R u120 Z2839 120)⟩,⟨⟨(R Z484 u42 42),Z4034,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1144 21),Z2050,(R u64 Z3172 64)⟩,⟨⟨Z597,Z4148,Z597,Z597⟩,Z1423,(R u106 Z2367 106),Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z836 1) 21),(R u106 Z1755 106),Z2663⟩,⟨⟨Z289,Z3947,Z289,Z289⟩,Z1019,(R u101 Z1901 101),(R u120 Z2908 120)⟩,⟨⟨Z506,Z4057,Z506,Z506⟩,(R u96 Z1219 96),(R u121 Z2106 121),Z3321⟩,⟨(R Z644 u5 5),Z1440,(R u111 Z2417 111),Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,Z922,Z1791,Z2688⟩,⟨⟨(R Z349 u69 69),Z3969,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨Z534,Z4091,Z534,Z534⟩,(R u121 Z1265 121),(R u111 Z2214 111),Z3427⟩,⟨Z700,Z1520,(R u111 Z2463 111),Z3658⟩⟩,⟨⟨⟨Z156,Z3902,Z156,Z156⟩,Z945,Z1820,Z2771⟩,⟨⟨(R u65 Z441 65),Z4003,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1104 85),(R u111 (R u101 Z1999 101) 111),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z557,Z4126,Z557,Z557⟩,(R Z1338 u122 122),(R u101 Z2310 101),Z3495⟩,⟨(R Z748 u47 47),Z1565,Z2580,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z809 96),(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123)⟩,⟨⟨Z188,Z3931,Z188,Z188⟩,Z989,(R u37 Z1874 37),(R u127 Z2849 127)⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,(R u85 Z1168 85),(R u120 Z2054 120),Z3204⟩,⟨⟨Z612,Z4157,Z612,Z612⟩,(R u96 Z1427 96),(R u106 Z2372 106),Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,Z1765,Z2676⟩,⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1035,(R u37 Z1908 37),(R u57 Z2916 57)⟩,⟨⟨Z516,Z4062,Z516,Z516⟩,(R u120 (R u96 Z1223 96) 120),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3327⟩,⟨Z656,(R u21 Z1461 21),(R u127 (R u111 Z2424 111) 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,Z1799,(R u120 Z2692 120)⟩,⟨⟨Z400,Z3974,Z400,Z400⟩,(R u85 Z1066 85),Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z542,Z4098,Z542,Z542⟩,(R u121 Z1277 121),Z2230,Z3436⟩,⟨Z716,Z1533,(R (R Z2487 u108 108) u128 128),Z3665⟩⟩,⟨⟨⟨Z161,Z3908,Z161,Z161⟩,Z957,Z1840,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z449 65),Z4017,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1109 85),Z2022,(R u57 Z3111 57)⟩,⟨⟨Z564,Z4131,Z564,Z564⟩,Z1358,(R u111 (R u101 Z2317 101) 111),Z3509⟩,⟨(R u111 Z763 111),(R u96 Z1644 96),(R Z2591 u122 122),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3813,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z815 96),(R Z1734 u42 42),Z2649⟩,⟨⟨Z247,Z3935,Z247,Z247⟩,Z999,(R u37 Z1882 37),(R u120 Z2886 120)⟩,⟨⟨(R u106 Z498 106),Z4044,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1188,Z2059,(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z616 u108 108),(R u96 Z1432 96),Z2379,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,Z898,Z1773,(R u120 Z2680 120)⟩,⟨⟨Z331,Z3958,Z331,Z331⟩,Z1039,(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨Z520,Z4083,Z520,Z520⟩,(R u120 (R u96 Z1228 96) 120),Z2179,Z3339⟩,⟨(R Z669 u69 69),(R u85 Z1493 85),(R u127 (R u111 Z2428 111) 127),Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3891,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z930 u81 81),Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z405,Z3983,Z405,Z405⟩,(R u21 Z1078 21),(R u37 Z1962 37),(R u57 Z2951 57)⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,(R Z1310 u28 28),Z2240,Z3452⟩,⟨Z721,(R u96 Z1539 96),(R Z2537 u81 81),Z3690⟩⟩,⟨⟨⟨Z174,Z3915,Z174,Z174⟩,Z968,Z1848,(R u120 Z2795 120)⟩,⟨⟨Z460,Z4022,Z460,Z460⟩,Z1128,(R Z2035 u56 56),(R u121 Z3138 121)⟩,⟨⟨(R Z586 u28 28),Z4136,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3517⟩,⟨Z778,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2604,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,Z821,Z1751,Z2656⟩,⟨⟨Z284,Z3941,Z284,Z284⟩,(R Z1014 u28 28),(R u101 Z1891 101),(R u120 Z2898 120)⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,(R u120 Z1215 120),(R u57 Z2083 57),(R u64 (R (R (R Z3286 u32 32) u56 56) u63 63) 64)⟩,⟨Z621,Z1436,(R u111 Z2413 111),Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,Z904,Z1784,(R u120 Z2684 120)⟩,⟨⟨Z335,Z3964,Z335,Z335⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z528,Z4087,Z528,Z528⟩,(R u57 Z1245 57),(R Z2194 u59 59),Z3372⟩,⟨Z694,Z1507,(R u64 Z2451 64),Z3652⟩⟩,⟨⟨⟨Z147,Z3897,Z147,Z147⟩,Z936,Z1814,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z417 1),Z3993,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R u64 Z3069 64)⟩,⟨⟨Z551,Z4111,Z551,Z551⟩,(R Z1314 u28 28),(R Z2245 u42 42),Z3460⟩,⟨Z735,Z1544,Z2565,Z3718⟩⟩,⟨⟨⟨Z179,Z3920,Z179,Z179⟩,Z972,Z1860,Z2806⟩,⟨⟨Z471,Z4027,Z471,Z471⟩,(R u21 Z1132 21),Z2046,Z3158⟩,⟨⟨(R Z590 u28 28),Z4142,(R Z590 u28 28),(R Z590 u28 28)⟩,(R (R Z1392 u95 95) u123 123),(R u106 Z2356 106),Z3524⟩,⟨Z784,Z1659,Z2617,Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
