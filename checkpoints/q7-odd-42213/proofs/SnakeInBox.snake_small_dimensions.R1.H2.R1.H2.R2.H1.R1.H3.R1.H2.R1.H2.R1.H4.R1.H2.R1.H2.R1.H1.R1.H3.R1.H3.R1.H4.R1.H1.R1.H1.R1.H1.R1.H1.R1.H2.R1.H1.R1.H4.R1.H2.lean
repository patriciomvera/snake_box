import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2742937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 1646665) (lf 1941613)) (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 16040714383) (lf 132507057660081)) (node (node (lf 12147925139) (lf 100066832859176) (lf 12147925139) (lf 12147925139)) (lf 34638307680295) (lf 15101141145) (lf 1153060609606910172)) (node (node (lf 14966841499) (lf 15033262176) (lf 14966841499) (lf 14966841499)) (lf 16980091061) (lf 106993846205060452603936802) (lf 3293461))) (node (node (node (lf 2483200005) (lf 3440975) (lf 2483200005) (lf 2483200005)) (lf 101716705222821) (lf 8560226109437932765320) (lf 132507057627309)) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 132505178595473) (lf 2023635)) (node (node (lf 47830433718279) (lf 126455917625396) (lf 47830433718279) (lf 47830433718279)) (lf 7010591510958326464662) (lf 1810525) (lf 140204578824383)) (node (node (lf 811043) (lf 16107044971) (lf 811043) (lf 811043)) (lf 12819292335) (lf 1062975421309026468) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 6241755205) (lf 69826438291503)) (node (node (lf 97316511015053) (lf 10200834072) (lf 97316511015053) (lf 97316511015053)) (lf 1466419) (lf 1794259) (lf 17249018089)) (node (node (lf 1253401) (lf 13422362688) (lf 1253401) (lf 1253401)) (lf 833265998702641304) (lf 1810637) (lf 141304224686305)) (node (lf 125905692598437) (lf 1728707) (lf 8781695141208057757862) (lf 3457327))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 7449747535) (lf 1974385)) (node (node (lf 10134659219) (lf 16644243480) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 17114816699)) (node (node (lf 14698373275) (lf 2031811) (lf 14698373275) (lf 14698373275)) (lf 9224227824150620029082) (lf 17114603743) (lf 3350935)) (node (lf 56628540153895) (lf 1630279) (lf 136904835899561) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 12101424440460528091144) (lf 68727060930637)) (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 12819226767) (lf 62127843434569) (lf 9445818464107209818288)) (node (node (lf 12147957909) (lf 123156577386536) (lf 12147957909) (lf 12147957909)) (lf 1396146124410372118) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 104463940632718) (lf 138553498501216) (lf 104463940632718) (lf 104463940632718)) (lf 35738356244535) (lf 59930162274341) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (lf 6789194545579406164104) (lf 1695949) (lf 139104127393965)) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (lf 91882494582086001678942224) (lf 123709085524113) (lf 2056371)) (node (node (lf 10256632912558071889926) (lf 12214337590) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 9076653869361651826838) (lf 1567305453124927564) (lf 9445881521099733975230)) (node (node (lf 1859747) (lf 16912449643) (lf 1859747) (lf 1859747)) (lf 1144019321196298414) (lf 61029808136231) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 14027432133) (lf 140203907735783)) (node (node (lf 936828446616682632) (lf 100065759117336) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959873587) (lf 1728661) (lf 1153058410315186360)) (node (node (lf 10268893321) (lf 15435874368) (lf 10268893321) (lf 10268893321)) (lf 1116994424494424216) (lf 53332690034775) (lf 1157564759124345056)) (node (lf 99517413499013) (lf 42336097181701) (lf 132506789404901) (lf 3391797))) (node (node (node (lf 22541666164741) (lf 3539303) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 7449862223) (lf 62129722499121)) (node (node (lf 12013723795) (lf 524323) (lf 12013723795) (lf 12013723795)) (lf 103916265447603) (lf 122609976533143) (lf 68726792364093)) (node (node (lf 14832328845) (lf 125357748158536) (lf 14832328845) (lf 14832328845)) (lf 68723570860085) (lf 17114587343) (lf 3514795)) (node (lf 88858040197222780681601030) (lf 47833655336967) (lf 9150666052579048063176) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 13490512069) (lf 68726792429613)) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1450033) (lf 62128917192781) (lf 1007699)) (node (node (lf 12147925125) (lf 16644374568) (lf 12147925125) (lf 12147925125)) (lf 101717107957911) (lf 6376087579) (lf 1720444884831944766)) (node (node (lf 122058542596238) (lf 131956697071716) (lf 122058542596238) (lf 122058542596238)) (lf 69823350956079) (lf 1603340847750348836) (lf 3195163))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123400) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 8855378520966094717072) (lf 1126035161941164210)) (node (node (lf 12282175639) (lf 125356540198966) (lf 12282175639) (lf 12282175639)) (lf 136901614297269) (lf 1810651) (lf 141304359002361)) (node (node (lf 29139809902597) (lf 139654083887216) (lf 29139809902597) (lf 29139809902597)) (lf 4362575921) (lf 1612349146650951718) (lf 3506473))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 14832738501) (lf 140203907735727)) (node (node (lf 936845489248239752) (lf 109961363914776) (lf 936845489248239752) (lf 936845489248239752)) (lf 12148170899) (lf 1613973) (lf 8389615675)) (node (node (lf 1269787) (lf 2031680) (lf 1269787) (lf 1269787)) (lf 12685107379) (lf 69825498701903) (lf 3187075)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 136905372803303) (lf 3522869))) (node (node (node (lf 40133852274697) (lf 3211631) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 14966989007) (lf 1657386792661942320)) (node (node (lf 1220629) (lf 15033172003) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 1761433) (lf 14020088513050138345532)) (node (node (lf 120958896783508) (lf 16644636744) (lf 120958896783508) (lf 120958896783508)) (lf 68723570810925) (lf 6510321745) (lf 3211529)) (node (lf 96218610196615) (lf 127007486189767) (lf 893035) (lf 3408193)))) (node (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (lf 1333091880732491784) (lf 128106595147913) (lf 132507057823949)) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (lf 35737416605737) (lf 62128917192721) (lf 679987)) (node (node (lf 1237015) (lf 12080119860) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 16846135515) (lf 141304358953199)) (node (node (lf 6510092305) (lf 131956831289446) (lf 6510092305) (lf 6510092305)) (lf 11732696719620923932718) (lf 130307497435301) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 1679437) (lf 62129856897071)) (node (node (lf 11745222791) (lf 125353990062096) (lf 11745222791) (lf 11745222791)) (lf 132503030800529) (lf 6107619411) (lf 17114783975)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 101716973658265) (lf 1843421) (lf 141304358969569)) (node (lf 55528894275589) (lf 680003) (lf 127008828350631) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3457381) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 15906480269) (lf 131407143362735)) (node (node (lf 3422724115) (lf 126454038577176) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 52232641470487) (lf 17114833147)) (node (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (lf 12819325083) (lf 140202833862875) (lf 3252619)) (node (lf 1368103) (lf 13758931077) (lf 136904835915945) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 84122371432583) (lf 84122371432583)) (lf 91277957943850287122137102) (lf 16040714439) (lf 132507192107217)) (node (node (lf 1243022086067363858) (lf 16107462768) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 828761849185206420) (lf 2040009) (lf 139105067180221)) (node (node (lf 12819062935) (lf 131955757547606) (lf 12819062935) (lf 12819062935)) (lf 139100906021045) (lf 17248821457) (lf 3391763)) (node (lf 127004935774343) (lf 127008023044231) (lf 1941739) (lf 3522881))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (lf 6715398561535624495238) (lf 40136939708425) (lf 68727060930661)) (node (node (lf 110510650499205) (lf 3506545) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 8781650092566125265038) (lf 9445818464107210014928)) (node (node (lf 1220755) (lf 11274813480) (lf 1220755) (lf 1220755)) (lf 34638307581975) (lf 16711950489) (lf 1153060609606910140)) (node (node (lf 12819030159) (lf 15772418144) (lf 12819030159) (lf 12819030159)) (lf 16980091053) (lf 15504023779) (lf 3326229))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (lf 128105521160357) (lf 876621) (lf 139104127590605)) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (lf 62125695639569) (lf 132506252353741) (lf 2023603)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 9076653869361651925158) (lf 68725987057755) (lf 140203773386943)) (node (node (lf 1351843) (lf 16108052592) (lf 1351843) (lf 1351843)) (lf 140200551833775) (lf 1062977070777794724) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 114908697059469) (lf 10939990040) (lf 114908697059469) (lf 114908697059469)) (lf 3691421747) (lf 1728659) (lf 141303956185273)) (node (node (lf 1677910037) (lf 14362001472) (lf 1677910037) (lf 1677910037)) (lf 1116994424628740264) (lf 2072797) (lf 141303956250849)) (node (lf 99517145063557) (lf 1859779) (lf 9076843046387410583718) (lf 3178801))) (node (node (node (lf 22541666164743) (lf 3424615) (lf 22541666164743) (lf 22541666164743)) (lf 12684992653) (lf 6375989319) (lf 62129856946257)) (node (node (lf 12013707411) (lf 138548666662936) (lf 12013707411) (lf 12013707411)) (lf 1387141674136125460) (lf 1540282755446259734) (lf 16846119099)) (node (node (lf 10403094669) (lf 16912449603) (lf 10403094669) (lf 10403094669)) (lf 1548349) (lf 17114587355) (lf 3416479)) (node (lf 56627600613383) (lf 47834058006599) (lf 136905372803273) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1477220814650114056) (lf 68727060930605)) (node (node (lf 7379382255801213173892) (lf 3506547) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 62128917192783) (lf 9445818464106941382832)) (node (node (lf 1253525) (lf 126455112319016) (lf 1253525) (lf 1253525)) (lf 1396149973036613654) (lf 6376104027) (lf 2089087)) (node (node (lf 122056126677134) (lf 139653010145376) (lf 122056126677134) (lf 122056126677134)) (lf 69823350956091) (lf 1603340847750594628) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123428) (lf 1679555) (lf 9298240007368016167084)) (node (node (lf 43433863536647) (lf 3441023) (lf 43433863536647) (lf 43433863536647)) (lf 91882494649641645491191824) (lf 132505178546321) (lf 1859795)) (node (node (lf 10268893331) (lf 13087719478) (lf 10268893331) (lf 10268893331)) (lf 9076653868811560468630) (lf 1567320846489067596) (lf 9445881521099197104318)) (node (node (lf 1351717) (lf 17047576702) (lf 1351717) (lf 1351717)) (lf 35738356260913) (lf 1612349146651181126) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 14832771277) (lf 132507192058063)) (node (node (lf 7674638247921714299016) (lf 10201071640) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 14161584277) (lf 2056315)) (node (node (lf 12416393367) (lf 876608) (lf 12416393367) (lf 12416393367)) (lf 4228358203) (lf 69825498701915) (lf 1157564758855909600)) (node (lf 125906229502117) (lf 55530236715013) (lf 136904835916005) (lf 3424565))) (node (node (node (lf 40133852209157) (lf 3178861) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 7449731087) (lf 1657386792662171728)) (node (node (lf 14161207443) (lf 1335360) (lf 14161207443) (lf 14161207443)) (lf 101716973740197) (lf 9076798001593970114710) (lf 1711436586065690716)) (node (node (lf 14832607387) (lf 126457259802696) (lf 14832607387) (lf 14832607387)) (lf 35738221977645) (lf 9371954918371161194702) (lf 3522821)) (node (lf 88859811084653856798556166) (lf 56629748359175) (lf 8855486620552901755048) (lf 3277119)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (lf 1333091880732508196) (lf 110514274869385) (lf 110016382146554406048989228)) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 62128917192777) (lf 1007667)) (node (node (lf 1220741) (lf 138549740404776) (lf 1220741) (lf 1220741)) (lf 105015777091751) (lf 104576584825608357357961242) (lf 1720444884026638398)) (node (node (lf 4362280977) (lf 16644866148) (lf 4362280977) (lf 4362280977)) (lf 69823216705591) (lf 130307766132933) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 1925327) (lf 1957999)) (node (node (lf 11745239183) (lf 83572547584016) (lf 11745239183) (lf 11745239183)) (lf 97318390276241) (lf 8855446076609906933904) (lf 17114800375)) (node (node (lf 14429659287) (lf 15772074038) (lf 14429659287) (lf 14429659287)) (lf 101717107875993) (lf 16980353243) (lf 141304359002353)) (node (node (lf 55528894308389) (lf 16913465468) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047702576) (lf 131407277777063) (lf 3522857))) (node (node (node (lf 13355786375) (lf 3375461) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 15906480325) (lf 132507191861423)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 120960373522580) (lf 8523833435)) (node (node (lf 155035032051730) (lf 16912449600) (lf 155035032051730) (lf 155035032051730)) (lf 12685107355) (lf 69825364451415) (lf 3195139)) (node (lf 8412526040113757855906) (lf 15369576645) (lf 132506789404873) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 16040730831) (lf 1657386792527724592)) (node (node (lf 29138736029715) (lf 15033720928) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 1843401) (lf 1711436585126035516)) (node (node (lf 120958896783500) (lf 139651399532616) (lf 120958896783500) (lf 120958896783500)) (lf 11658630518499585720364) (lf 1585320401457348688) (lf 3293453)) (node (lf 127005338443943) (lf 127007083520135) (lf 909419) (lf 3440961)))) (node (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (lf 101716168335525) (lf 14027399365) (lf 132507057823917)) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (lf 62125695672361) (lf 101553901350691461298487312) (lf 1666398938913718322)) (node (node (lf 30238247673875) (lf 109963242962996) (lf 30238247673875) (lf 30238247673875)) (lf 100617327796375) (lf 14967070875) (lf 141304358887647)) (node (node (lf 158336117374992) (lf 16644882534) (lf 158336117374992) (lf 158336117374992)) (lf 12819325111) (lf 1062977070778040516) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 5436448837) (lf 69826572574799)) (node (node (lf 13892706439) (lf 131951059927056) (lf 13892706439) (lf 13892706439)) (lf 1080961229026328744) (lf 5839151123) (lf 17114783927)) (node (node (lf 12282159239) (lf 139650191573046) (lf 12282159239) (lf 12282159239)) (lf 136901614280873) (lf 15101305037) (lf 141304358904033)) (node (lf 88255274378863047984037892) (lf 811075) (lf 131407143297191) (lf 3260715))) (node (node (node (lf 13355901063) (lf 3506533) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 8707854109071898083468) (lf 140203773255855)) (node (node (lf 1812127763) (lf 10201423896) (lf 1812127763) (lf 1812127763)) (lf 33538661834789) (lf 52232641372183) (lf 16980599003)) (node (node (lf 1532059) (lf 15033983072) (lf 1532059) (lf 1532059)) (lf 16845889723) (lf 15101321435) (lf 3260675)) (node (lf 30239724216359) (lf 125907840311429) (lf 128108608430249) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3408241) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 13893165199) (lf 141303419363505)) (node (node (lf 1243022085866012676) (lf 2031651) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 846776247694688404) (lf 1646745) (lf 141304224653533)) (node (node (lf 14966546583) (lf 16644751446) (lf 14966546583) (lf 14966546583)) (lf 16980091067) (lf 1153045214564942032) (lf 3178773)) (node (lf 100617059360903) (lf 8486466157489772093634) (lf 1958123) (lf 3547567))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375433) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322024707362447522) (lf 44535120437257) (lf 62129722662989)) (node (node (lf 92919001325701) (lf 3539313) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 12147925139) (lf 109962437656616) (lf 12147925139) (lf 12147925139)) (lf 1396149973036711974) (lf 16711753881) (lf 1153060609606779068)) (node (node (lf 14966513807) (lf 131956428636256) (lf 14966513807) (lf 14966513807)) (lf 1135011022429913260) (lf 8634112179769926238370) (lf 3211543))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (lf 128105521225897) (lf 876635) (lf 139104127590573)) (node (node (lf 13758472325) (lf 3359103) (lf 13758472325) (lf 13758472325)) (lf 62126769446929) (lf 123709085556881) (lf 2056419)) (node (node (lf 47832446984211) (lf 16644472884) (lf 47832446984211) (lf 47832446984211)) (lf 9076653869361651925142) (lf 68725987057741) (lf 9445881521099734106334)) (node (node (lf 1368227) (lf 2031723) (lf 1368227) (lf 1368227)) (lf 17114325175) (lf 1892455) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430754) (lf 7315628109) (lf 110621361578709332567638062)) (node (node (lf 114910844559503) (lf 92369177608216) (lf 114910844559503) (lf 114910844559503)) (lf 3959857203) (lf 1810643) (lf 17249018041)) (node (node (lf 1677893641) (lf 15033172032) (lf 1677893641) (lf 1677893641)) (lf 1116994424628740248) (lf 16980353229) (lf 1157564759124410608)) (node (lf 125906229469349) (lf 1613893) (lf 9076870068535266164902) (lf 3211569))) (node (node (node (lf 40133852209159) (lf 3457383) (lf 40133852209159) (lf 40133852209159)) (lf 15906349229) (lf 7449731143) (lf 62129856946225)) (node (node (lf 14161191059) (lf 139648178307096) (lf 14161191059) (lf 14161191059)) (lf 1387137825643986964) (lf 14967038151) (lf 9372081034554964132026)) (node (node (lf 12684845205) (lf 117661166649416) (lf 12684845205) (lf 12684845205)) (lf 35738222026805) (lf 14967038159) (lf 3449251)) (node (lf 56628540203047) (lf 56630151028807) (lf 136905372803241) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 1477224663142154248) (lf 62129722466349)) (node (node (lf 7379454317793297612932) (lf 3539315) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040452239) (lf 53331750395977) (lf 9445818463007429755056)) (node (node (lf 99516071190661) (lf 11275165736) (lf 99516071190661) (lf 99516071190661)) (lf 11437260579116744491030) (lf 6241869907) (lf 1720444884832075870)) (node (node (lf 122058542629014) (lf 126459138850916) (lf 122058542629014) (lf 122058542629014)) (lf 35738356211759) (lf 1603340847750594596) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 1216014781417381894) (lf 3473791) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 97318524493969) (lf 132506252353681) (lf 1859763)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974313) (lf 15101305051) (lf 9445881518900173848766)) (node (node (lf 29140078370853) (lf 16644964464) (lf 29140078370853) (lf 29140078370853)) (lf 4362592317) (lf 1612349146651181094) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 15906513101) (lf 132507192058031)) (node (node (lf 936845489248256140) (lf 10201096216) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282405043) (lf 1810629) (lf 8523849851)) (node (node (lf 12416393353) (lf 1925184) (lf 12416393353) (lf 12416393353)) (lf 94905178124558541550665754) (lf 53332690001999) (lf 1157563659344281824)) (node (lf 125905692565637) (lf 11953832472922519257092) (lf 128108608659657) (lf 3473717))) (node (node (node (lf 40134925950981) (lf 3309933) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 100949364644900102929432590) (lf 1657386792662171696)) (node (node (lf 12013756563) (lf 1597603) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 1843415) (lf 1711436586065690684)) (node (node (lf 103364428988556) (lf 15772221512) (lf 103364428988556) (lf 103364428988556)) (lf 68723839311925) (lf 1843297) (lf 3547567)) (node (lf 88859811120685952352403462) (lf 56630687948871) (lf 9150666052579047833768) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (lf 1333088032240467976) (lf 14027399367) (lf 110016824868412175078228012)) (node (node (lf 1207006484530069517) (lf 3219847) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 62125695688745) (lf 53331750363153) (lf 811091)) (node (node (lf 1482901) (lf 139649252048936) (lf 1482901) (lf 1482901)) (lf 105015777091735) (lf 14967087323) (lf 141304358985967)) (node (node (lf 6509764625) (lf 139653278580836) (lf 6509764625) (lf 6509764625)) (lf 69823216672815) (lf 130307766132901) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 1794243) (lf 69826572574823)) (node (node (lf 13892722831) (lf 9664200720) (lf 13892722831) (lf 13892722831)) (lf 132503030833321) (lf 8855446076609772716176) (lf 16712130791)) (node (node (lf 100615582834823) (lf 131953610063926) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297257) (lf 15101305037) (lf 141304359002337)) (node (node (lf 55528088969221) (lf 17047683198) (lf 55528088969221) (lf 55528088969221)) (lf 565315) (lf 128108608413863) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 13758931085) (lf 140203773452495)) (node (node (lf 1543675923) (lf 123155503644696) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 1761367) (lf 8523833403)) (node (node (lf 155037179535378) (lf 17046683712) (lf 155037179535378) (lf 155037179535378)) (lf 16845873339) (lf 69825364418639) (lf 3219847)) (node (lf 8412490009117514285188) (lf 125907571875973) (lf 132506789404841) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 14027448463) (lf 132507192107241)) (node (node (lf 29138736029701) (lf 15436374118) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163571364) (lf 2040033) (lf 141304224768237)) (node (node (lf 120958896734348) (lf 123159664394326) (lf 120958896734348) (lf 120958896734348)) (lf 11658900736126696767532) (lf 17248821471) (lf 3244303)) (node (lf 100616656707719) (lf 127008023109831) (lf 876643) (lf 3473729)))) (node (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 15638012101) (lf 139104396091597)) (node (node (lf 11611021453) (lf 3441021) (lf 11611021453) (lf 11611021453)) (lf 62126769446957) (lf 132506252353743) (lf 2056439)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 105015642742935) (lf 16846119067) (lf 141304358887615)) (node (node (lf 303139) (lf 138553901154406) (lf 303139) (lf 303139)) (lf 140200551866551) (lf 1062977070778040484) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3293533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 6241787981) (lf 69826572574767)) (node (node (lf 13892968591) (lf 16644177936) (lf 13892968591) (lf 13892968591)) (lf 1080961229026295952) (lf 6107586579) (lf 16577781943)) (node (node (lf 118209782145159) (lf 548928) (lf 118209782145159) (lf 118209782145159)) (lf 136901614280857) (lf 16980386013) (lf 141304224751857)) (node (lf 99517413531813) (lf 1614019) (lf 9076870068535266394310) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3539301) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 1695823) (lf 8855513644349823500462)) (node (node (lf 5570224147) (lf 15771828248) (lf 5570224147) (lf 5570224147)) (lf 33538661720085) (lf 1540282755446358086) (lf 16980598971)) (node (node (lf 1794203) (lf 15301640259) (lf 1794203) (lf 1794203)) (lf 12550824091) (lf 140202833862863) (lf 3293443)) (node (lf 56628003282983) (lf 15369543813) (lf 136905372803301) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3441009) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 16040845519) (lf 141303419347177)) (node (node (lf 10268876947) (lf 2031779) (lf 10268876947) (lf 10268876947)) (lf 846777897163456660) (lf 2039961) (lf 141304224653501)) (node (node (lf 12819062927) (lf 125359358771296) (lf 12819062927) (lf 12819062927)) (lf 12685058221) (lf 1859683) (lf 3227925)) (node (lf 127005875364007) (lf 7896134315035445444742) (lf 1925347) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 1477224663142154308) (lf 62129722662957)) (node (node (lf 92919001391241) (lf 3359091) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 53331750412361) (lf 8892402629997261095088)) (node (node (lf 10268876933) (lf 117659019165736) (lf 10268876933) (lf 10268876933)) (lf 1396149973036711958) (lf 1117015867253129368) (lf 1139548160517701820)) (node (node (lf 14966841487) (lf 16644833376) (lf 14966841487) (lf 14966841487)) (lf 1564735) (lf 1876069) (lf 3375385))) (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128105521160329) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 13758734477) (lf 3383707) (lf 13758734477) (lf 13758734477)) (lf 91880723694654925561987088) (lf 132505178579089) (lf 2056403)) (node (node (lf 47832446984199) (lf 139650057355316) (lf 47832446984199) (lf 47832446984199)) (lf 9076626847213796245654) (lf 12839492374438441861196) (lf 9445881521099734106302)) (node (node (lf 1466531) (lf 2031851) (lf 1466531) (lf 1466531)) (lf 17114325167) (lf 61029808365607) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 100344827939109294114897932) (lf 110621361574202983892762670)) (node (node (lf 792713258540826760) (lf 98966247473176) (lf 792713258540826760) (lf 792713258540826760)) (lf 3557187603) (lf 1728709) (lf 16712016057)) (node (node (lf 1261021641035644936) (lf 15301640256) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1116994424628641944) (lf 1826911) (lf 1157564759124410592)) (node (lf 125905424130181) (lf 55530505183301) (lf 9076870067985174806694) (lf 3375413))) (node (node (node (lf 40134925950983) (lf 3506535) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 5302181903) (lf 62129856716849)) (node (node (lf 10403111059) (lf 12215148598) (lf 10403111059) (lf 10403111059)) (lf 1387141674136010772) (lf 14430036119) (lf 2072701)) (node (node (lf 12684845197) (lf 123158724870216) (lf 12684845197) (lf 12684845197)) (lf 68723839311931) (lf 17114587351) (lf 3482023)) (node (lf 56628540137479) (lf 56630687899719) (lf 132506789159081) (lf 3277117)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 1477224663142137864) (lf 68726792429645)) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8781505959783715618958) (lf 62127843418185) (lf 1007715)) (node (node (lf 12147957909) (lf 131952670539816) (lf 12147957909) (lf 12147957909)) (lf 101717107957927) (lf 6241869851) (lf 1720444884832075838)) (node (node (lf 122058542629006) (lf 15301697636) (lf 122058542629006) (lf 122058542629006)) (lf 69823350956087) (lf 1603336999258325028) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 1695939) (lf 9298240007368015970476)) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (lf 132503030849705) (lf 8855446076609906966728) (lf 1728691)) (node (node (lf 10268893319) (lf 123157516910646) (lf 10268893319) (lf 10268893319)) (lf 101717107974297) (lf 16980353243) (lf 9408965512754617893054)) (node (node (lf 55528357437477) (lf 138554572243056) (lf 55528357437477) (lf 55528357437477)) (lf 4362592305) (lf 1612345298024710182) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 14027432077) (lf 140203907735759)) (node (node (lf 936845489248256136) (lf 13087473688) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550840499) (lf 1810581) (lf 8389615707)) (node (node (lf 828746454143238280) (lf 16107044928) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819341499) (lf 69825498701911) (lf 3162371)) (node (lf 125906229436549) (lf 11953940561512599404548) (lf 128108608659625) (lf 3506485))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 14027448519) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 2040023) (lf 1711436586065559612)) (node (node (lf 120956615032972) (lf 131954818023496) (lf 120956615032972) (lf 120956615032972)) (lf 68723839311917) (lf 6510338141) (lf 3383707)) (node (lf 100617059377319) (lf 56630687883271) (lf 9150666052578913616040) (lf 3375425)))) (node (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732508168) (lf 13490512009) (lf 139104396091621)) (node (node (lf 9731940485) (lf 3375485) (lf 9731940485) (lf 9731940485)) (lf 62126769446959) (lf 62127843385361) (lf 811059)) (node (node (lf 12147925125) (lf 100067638165556) (lf 12147925125) (lf 12147925125)) (lf 101717107859607) (lf 14832853203) (lf 141304358985919)) (node (node (lf 6510092313) (lf 15435915366) (lf 6510092313) (lf 6510092313)) (lf 11732417495893935570990) (lf 128108474179749) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 1053962173398220994) (lf 62129856897103)) (node (node (lf 113811198713999) (lf 123154966773776) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 1728595) (lf 16712130743)) (node (node (lf 12282159251) (lf 16644489270) (lf 12282159251) (lf 12282159251)) (lf 136901614297241) (lf 16980386013) (lf 141304358969585)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (lf 581699) (lf 131407143526567) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3424613) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 15906611405) (lf 140203773452463)) (node (node (lf 1812111379) (lf 125354526933016) (lf 1812111379) (lf 1812111379)) (lf 6863008549520194945170) (lf 52232641470535) (lf 8255135803)) (node (node (lf 155037179789339) (lf 13422362691) (lf 155037179789339) (lf 155037179789339)) (lf 12819325107) (lf 12913288357932669026382) (lf 3227907)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 136904835915977) (lf 3424567))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 14966972615) (lf 141303419363565)) (node (node (lf 1243006692703223812) (lf 1925283) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 846777897163571348) (lf 1843353) (lf 139105067180253)) (node (node (lf 10403111055) (lf 15772336214) (lf 10403111055) (lf 10403111055)) (lf 12685107381) (lf 141302345490641) (lf 3358995)) (node (lf 127005875314855) (lf 127007486173319) (lf 1007723) (lf 3506497)))) (node (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (lf 101716168335497) (lf 13490495625) (lf 139104396091565)) (node (node (lf 13758505101) (lf 3473789) (lf 13758505101) (lf 13758505101)) (lf 35737416572945) (lf 123709085573265) (lf 2023651)) (node (node (lf 30238247673863) (lf 125356405981236) (lf 30238247673863) (lf 30238247673863)) (lf 135802505322663) (lf 9224371956933029675162) (lf 140204578824415)) (node (node (lf 319523) (lf 139653412798566) (lf 319523) (lf 319523)) (lf 17114325179) (lf 1044961022799544484) (lf 3326245))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 7315529805) (lf 69826438291535)) (node (node (lf 1140973577) (lf 138548129792016) (lf 1140973577) (lf 1140973577)) (lf 1080961228892078224) (lf 1761491) (lf 16577650871)) (node (node (lf 7896026202252887867526) (lf 1597504) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614182553) (lf 16980353229) (lf 141304224751841)) (node (lf 95119098552453) (lf 1630403) (lf 9076870068535266394278) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3359079) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 6376005711) (lf 9372026984762365821102)) (node (node (lf 82814444134824463330082835) (lf 131951596797976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 17114816731)) (node (node (lf 14698373275) (lf 2031683) (lf 14698373275) (lf 14698373275)) (lf 16845856923) (lf 15101321423) (lf 3326211)) (node (lf 30239321546759) (lf 8412634141899923931268) (lf 132506789388457) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 3457393) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 14966972559) (lf 132507057856721)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 16711950537) (lf 141304224522429)) (node (node (lf 14966546575) (lf 126458870415456) (lf 14966546575) (lf 14966546575)) (lf 139100905971885) (lf 6913040483) (lf 3277077)) (node (lf 127005338427527) (lf 8486466154191170060422) (lf 2056427) (lf 3227973))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124dcc3e709b9 0x1c1a4ddc125024e 0x26fe1b189bd8a86 0xc8619086a30651) (w 0x4440e4837d05f9 0x270616683248653 0x270e08881c305f9 0x1c424e2c6cd0e21)) (q (w 0x16c24149c78d22 0x9f4140855f0322 0x272e44d88549393 0x229c41349cd90f6) (w 0x138c4e8c805139f 0x27561f3840b13a7 0x1f6c2d786970611 0x20bc3b3876910ca))) (q (q (w 0xf9c0f084e3105a 0x275e45387d28ecf 0x21144ecc89b1131 0xc124eec6eb13b7) (w 0x6ec11d839503b6 0x1d443ac87990f72 0x277e002874f0eae 0x278635186ad0b7d)) (q (w 0xc1a4f1c6350e1d 0x22ac3ed87110d26 0x20ac41787650ed2 0x157c2ad843693cb) (w 0x27a634c84de93cf 0x1c024f5c2c3060d 0x229c45249ed8db2 0x5b24f8c89713df)))) (q (q (q (w 0x21ea4f9c1590202 0x19ac37589f593b2 0x254419f890293ef 0x27ee39889ec93f3) (w 0x1c024fec73f1289 0x15fc2d549ff8d3a 0x280e27c89409403 0x13ec4b84a0592a2)) (q (w 0x2342504c4fd140f 0x28364708a0b89f2 0x140c4b34a0f9412 0x14044b84a118a0a) (w 0x2352280ca11130e 0x140447088d109fe 0x284644d87f08a03 0x2554509c73112a5))) (q (q (w 0x285e44a8812942b 0x210a50cc6d90e09 0x221c34d4a1b914e 0xcf448848878ede) (w 0x22443e54a1d8672 0x287e50a89508f97 0x288643288811059 0xc82511c9d70f8d)) (q (w 0xe941924a25874a 0x28a64728a278d76 0x1f1a50dca1b104d 0x21344254a2b8ede) (w 0x284650887c89097 0x232a514ca291191 0x1a4438649f993f2 0x22ba517c4dd145b))))) (q (q (q (q (w 0xcfc4924a318ed2 0x1c0a50eca1d11fe 0xe3c3884a338db2 0x28de45387ee946b) (w 0x4a23c8c8950f21 0x1a8c17b4a398f0a 0x28f63e983049477 0x253c51fc73d12a5)) (q (w 0x1c4c38886350d9a 0xb7e16182de9483 0x217c521c8a710f1 0x291e0878924948b) (w 0x19ca524c6170e11 0x210440c4a4b939a 0x293611d84270f7a 0x293e08282d105ed))) (q (q (w 0x28ba528c105002d 0x1efa233c46708d6 0xc92235c23b0ec2 0x271c26e47bf8d76) (w 0x294e34b858e945f 0x91252ac3810e09 0x226c3e44a5784aa 0x23f44b0801694b3)) (q (w 0xccc19f893692c3 0x151430e870894b7 0x297e0ac801694bb 0x29860fb86bd0b89) (w 0xc82531c38105ed 0xb345314a6583de 0xe761ce824494c7 0x134a51bca371149)))) (q (q (q (w 0x1cc43644a678d5e 0xcec3644a698d66 0x29b6300870894d7 0x214c537c8a710bd) (w 0x29ce369871094e3 0x8ea53aca710b5d 0x290c45247bd8f7a 0x1c4c53bc6711487)) (q (w 0x29ee0fc823094f3 0x62a53ec53d14a9 0x271c26f4a7f82ba 0xfd41f889649503) (w 0x1f2e3e5889c9507 0x224444e4a8585c6 0x2a263e586ee950f 0x1bb2545c11714a1))) (q (q (w 0x275c44b4a8d93e2 0x1b341c786ef060a 0x231c19888c8951f 0xcdc19e89169523) (w 0xe3c182433d9522 0x180c2ce88d6922f 0x226c3d54a918c02 0xb841098a938f92)) (q (w 0x15aa54ac1b30542 0x62423b8a978a36 0xf4c2cf4a998322 0x2a763b688a29537) (w 0x239254fca8905c1 0x13741c3854f0e5e 0x2a863e98827060a 0x190c2138a1710e1)))))) (q (q (q (q (q (w 0x20141e28406942f 0x22ac4178a2e9547 0x1f5c3ed87650ed2 0x28be1c7854f060a) (w 0x22ac552c8911055 0x1a6451a8aa789ba 0x28be2a78a2f0d26 0x22ca554c8911011)) (q (w 0xc4c0c84aab8332 0x76451788c9062e 0x1f7454e86ec955b 0x237c1828a91153b) (w 0x231c345836d0586 0x80c19d821d0436 0xc4c14188e31192 0x1cb436586d9070e))) (q (q (w 0x1ad455688e50e4a 0x1c92556c1d9034a 0x22443eb4aaf8db2 0xc14558c8ab0faf) (w 0x2ab44654ab38e22 0x223c3ab4aad8d8a 0x2ade00287b9156b 0x166c2cf82610c5d)) (q (w 0x96c13082329573 0x1b943584abb8c5e 0x2afe1bf8244957b 0xbf435786ff09a5) (w 0x28bc46446ff85f2 0x7641f08ac183ee 0x137434c82e49587 0x1dbc3b188270f92)))) (q (q (q (w 0x6cc10987a90f56 0x189401b81d0958b 0x2b1446b859b0b3e 0xefc0788a8b118e) (w 0x1eb2562c8c507c2 0x2b2643e8ac79122 0x18040d586730426 0x134a565c59b0b3e)) (q (w 0x15cc25b8acd8a42 0x1d94413884709ba 0x153c3d487ad0ede 0x6cc37f88c6908f) (w 0x2b2c10988d70356 0x2afe1bc8abe8dff 0x211c37f4acb85ee 0x7640d283e1158a))) (q (q (w 0x153c2dc85b500ba 0x15b4330870b0e92 0x2a6237fc8c50542 0x271c423c119070e) (w 0x209c45284dd09c6 0xf1420388050ede 0x124c4658ac30dfe 0x11dc55686c90ada)) (q (w 0xefc1fe847b08de 0x16ec2dc84f911a2 0x16d435a83e100ba 0x13bc469854f0e16) (w 0x138c42389c48dff 0x20143b78827114a 0x1c2c2b683e1080e 0x63a423c8d30a9e))))) (q (q (q (q (w 0x148c25c851302a2 0x21c43aa8813084e 0x1c341c383910c86 0x236c41a88ab138a) (w 0x2b0e366854f119a 0x1455acab51029 0x1b425c80dd084e 0x102c26e84e300ce)) (q (w 0x2b0c3b288091056 0x23041f08847091a 0x234c2a788cd11b6 0x1c341c8864281bb) (w 0x2af2423c6cd138a 0x23240c883190736 0x233446088dd1376 0x18043764abd8232))) (q (q (w 0x2af40128214958b 0x109c40a87590eae 0x137427184b70972 0x2b0c3b287ad1056) (w 0x236c0ec848d080a 0x238c2a7870b119a 0x10345548ac2880b 0x1baa1e4c01f0792)) (q (w 0x1104221876f112e 0x20544238427114a 0x1d5c3aa875910e2 0x12dc25c8abd0ea6) (w 0x1b3438588cd11b6 0x11042b9448d91c6 0x1dbc3b288431586 0x20ae2a788271056)))) (q (q (q (w 0x20ac26e848d09c5 0xf8406e84050792 0x231447188d30a9e 0x11ec22e843111a2) (w 0x1741df83fd08ee 0x237c39e88cb1582 0x1b240ec85a50dfe 0x11ec2378477155a)) (q (w 0x13bc46983bf07fa 0x1742dd85b909f2 0x3762da86b507c2 0x14941e4c9dd0ae5) (w 0x12363488609080b 0x28a41d286a90e5d 0x233446089bb1192 0xc9237fc11911ca))) (q (q (w 0x20ae16a86b10e2e 0x211e3b188990ddd 0x1c5c35880ed0315 0x6400b89dd8322) (w 0x20543ac87570dfe 0x46426c848d084e 0x12dc47288cd11b6 0x276c377448d8972)) (q (w 0x28a638b819089b3 0x1bb24eec4b713b9 0x1f4c1b1876f112e 0xc345458a9105fa) (w 0x80c46482d70386 0xe1c141831906ae 0x5c514872f0d62 0x12dc0ec81a513ba))))))) (q (q (q (q (q (q (w 0x63a186c6990d22 0x3a407386b10e2e 0x2ae2074c2ff027e 0xbd4463431987ba) (w 0x1bb40d581b306c6 0x1d8c42a88990b1a 0x1c5e301867310f6 0x235c18c8137002d)) (q (w 0xc6c46282a10e2e 0xc3407488c903ee 0x12dc3488695091a 0x16d402e81a5077e) (w 0x234c46e85b90b76 0x124c46588e311ca 0x4dc41540e991be 0xc6e16182e0861b))) (q (q (w 0x123646e8aa31571 0x91416186e11541 0x23740e281c1118e 0x1b2c44c86ec8e2f) (w 0xb0c4038aa10ec6 0x184463840906da 0x18bc1328abb05fa 0x7cc38b8a910b3a)) (q (w 0xf1447181d9034a 0x12343b788dd1572 0x84a246c8df0926 0x16743b481ab0f62) (w 0x8f4203862f101a 0x123446282030542 0x131c00b830d1192 0x2ae418c83c509a2)))) (q (q (q (w 0x7640d283e1077e 0x16e42dd85b500ba 0xc3646f849311ba 0x109a246c88f1029) (w 0x13842a486ff156a 0x1bfe46688db09ba 0x26ec11d83890615 0x21c43aa87530f6e)) (q (w 0x19ac14e82970c8e 0x1da443c87db0ce6 0x1bfc413882f0ede 0x236c46083c70796) (w 0xc1237fc493119a 0x1a3c34b86ed0756 0x226443e858b0ce6 0x1d8c3b287d310aa))) (q (q (w 0x201440388090ede 0x180c24986ff080e 0x1c5e347858c8dff 0x1bfe0ec86ff1191) (w 0x2a2c3aac2cd05f1 0x84c0d581b3118e 0x19cc43e87650f5a 0x1bfc0fb88c50542)) (q (w 0x3a418688d70c06 0x238c46588df0926 0x37447287310e6e 0x11bc23b8aad0d92) (w 0xff4214845d08f6 0x13e446884ef11a6 0x1ad42d283e1077e 0x16d402e81d9034a))))) (q (q (q (q (w 0x137206ec5b90b76 0x188c2cd40e98a9e 0x1bfe311859c861b 0x9123b2c2c30609) (w 0x163a3b4c37b0706 0xd641d447ad8366 0x1d7a415c1910316 0xb44077475f8ec2)) (q (w 0xe6c12e82448ec3 0xb344e082f905ee 0x26ee16986b090ab 0x20ba4eec9cf112d) (w 0x2a463ed8a29909a 0x84a550c0e7027d 0xb4c1224aa38366 0x2ad61c78764955b))) (q (q (w 0xb9255dc6cd0ddd 0x33c45a4abd8356 0x188421b4ac1832a 0xefc345868508de) (w 0x247c1b689469587 0x1bbc30086030b36 0x96c341491f8dd6 0x13943964acf8d16)) (q (w 0x2b460cb894289cb 0x65c5604ad389de 0xc4c101821d043e 0x11bc23b872d0506) (w 0x6941df83fd08f6 0x1b2456984d500ba 0x1ad42da85bb09f2 0x1a0c56786309583)))) (q (q (q (w 0x2b5e0cb894e95ab 0x80a56cc4f907f9 0x37256dc27b043a 0x1b841224ac19582) (w 0x138c08c8a9895bb 0x1034402876f104e 0x15b41f0849300ea 0x2b86548830895bf)) (q (w 0x2b8e09182c309c6 0x2b7c572c4f91259 0x153c56f49019202 0x2ba62a78ae295cf) (w 0x2bae49a8a2f129d 0x13e41fe846f0d16 0x240a576c3e1077e 0x240256fca0515be))) (q (q (w 0x9ec5768adf145e 0xf8410182850506 0x153c02e81d9034a 0x2b7e30586ec9203) (w 0x13e41fe847b1531 0x2a62577c56d077e 0xc5c5774af18ada 0x2b4402e89010626)) (q (w 0x2032579c5b50b76 0x2bde3d88af5909a 0x124c57cc217081a 0x65c4aa4afb8542) (w 0x26c2579caf315fb 0x19943764aed95da 0x24a4571891895ff 0x2c0657e854f032e)))))) (q (q (q (q (q (w 0x2b4457981f70676 0x1e3a579c1d907c2 0x13bc579478f8eda 0x1ad43648ac101ba) (w 0x1d5c0024ac18b6a 0x1dbc51e47578eb2 0x1a2c22686308eb3 0x1d457d4a3d8d0a)) (q (w 0x2c0e0ad818c95e7 0x21da582c0750815 0x110c3754b0788d6 0x7f455683249613) (w 0xb3417a4aad834a 0x1ece3b687b29617 0x5a3eec76d0fb9 0x2c3617b89c305a2))) (q (q (w 0x1032587c1f30489 0x2c4e03a8b118926 0x8ea3e8c76d0fa1 0x18043754ab7956e) (w 0x2c5e0e58b0a962b 0x101a58cc3310ea9 0x1ee411d4b1b8926 0x2c76347858a8f73)) (q (w 0x91240ac815084d 0x2c3458fc37d06ee 0x253458f4b218676 0x21fe440887e9647) (w 0x2c963988737135d 0x2c944db873d1361 0x2c960ae851e936f 0x1e22593c6df0ac6)))) (q (q (q (w 0x201a594c7c91136 0xa845514b2b9396 0x203c3d98214965b 0x240c4a780751622) (w 0x1db44424b119282 0xbda3b6c7f90ce6 0x97417b4b2f806e 0x202e440880a9663)) (q (w 0x3b416b4b338f16 0x2cd60bf80c681db 0x270259bc3311615 0x18942ce4b398662) (w 0x2cf634987109677 0x1d3e3a8874f0009 0x2cdc17b803714a1 0x1d461668331163e))) (q (q (w 0x1eba528c9cf0f8d 0x2d063c58b3f9102 0xb0c570cae109c1 0x4642714b438246) (w 0x2b762ff8adc968b 0x1d460d281fd0ea1 0x2c860d28b210405 0x6ac0d9859f128d)) (q (w 0x2d260ae8436968f 0x2b6a5a5c6d90e4d 0x24044a14adb834a 0x2b625a6c95509de) (w 0x2bcc4bc4ad9877e 0xfd4541868b120e 0x2b62541c3e108de 0x7645418b4f89de))))) (q (q (q (q (w 0x3742da85bb00ba 0x2d4657989729507 0x7641f08901122a 0x11bc3458aed09aa) (w 0x2a0c26a84f907fa 0x7cc0fe8b4b169a 0x7641df828304f6 0x1ad406e85bb00ba)) (q (w 0xe2c58349018b6a 0x1c3438882770c86 0x2bb60cb80dc9507 0x2d42583cb2905c9) (w 0x2bba5a6c91509f2 0xc4c5a5831709aa 0x1740d289010406 0x1ad42dd85b50d92))) (q (q (w 0x2bbe0d98b109203 0x240c48c894709f2 0x11dc5578b0096a3 0x13541f083bf07fa) (w 0x24040fb833b09f2 0x3742dd805d03b2 0x24062da86b50d92 0x24064808ad301b9)) (q (w 0x25e44838af312c9 0x1bd44dd4ad39286 0x2cec2ce84c7048a 0x2d4458881ab168e) (w 0x13e439e89031232 0x13e41fe8433032e 0x1ad41f083bf09de 0x16d402e81d9034a)))) (q (q (q (w 0x7dc06e89010b72 0x2bbc48c4b0183fa 0x28bc4bb4aef9206 0x250a499c933129a) (w 0x65c494891915d2 0xf84580897789de 0x2852574c0dd03b2 0x24043738ae9032e)) (q (w 0x2afc5864ae981ba 0x2c060d281f30676 0x28544db89ab169a 0x1cc437381d907c2) (w 0xefc0d2805d1516 0xefc27783fc9357 0x7f45738aea961b 0x2b9e0ec83e10506))) (q (q (w 0x69410182cd1595 0x2814517892c9597 0x1b1456581fd15ce 0x2c3423d83f515a6) (w 0x1cc40ec83e109f2 0x69402e8a8b0e7a 0x240457489ab077e 0x25b2565c20b01ba)) (q (w 0x25344d18af309f2 0x3740ec83e11596 0x240a4b6c9010e7a 0x13bc49949a3832e) (w 0x25b44d181f71602 0x24045748a8b1356 0x7640d283e1077e 0x2c82480c0dd00ba)))))))) (q (q (q (q (q (q (q (w 0x13bc27c83fd0866 0x17454581f703e6 0xc22499c3bf034a 0x1cb24b6c4e10d32) (w 0x16ec35a86e50d8a 0xff423b84311202 0x167a4d5c05d077e 0x1d245604acb87ba)) (q (w 0x5c56586310d0e 0x26ac358872f0986 0x16d435a82e905de 0x24040d285b90b76) (w 0xa0c120823d0ada 0x11dc237842904f6 0x90c27c83bf07fa 0x1a1c3a449ab80ba))) (q (q (w 0x5c5658ad38c62 0xbe435482d10e5e 0x11bc2148a8b0ada 0x1b241df83fd08ee) (w 0x5c0e78ad295cf 0x1ac439784c315a7 0xff423b846f0852 0x2b9c17686c9077e)) (q (w 0xa0c13d84f91356 0x24042b6823d0486 0x1742da85bb0b72 0x1382574c6b5034a) (w 0x209c4b64aeb8d32 0x65c588496d8fa6 0x6ac57486e50e6e 0xf844d586c915ce)))) (q (q (q (w 0x16d40ec81a50d6a 0x24cc06e85b90b76 0xa0c120823d1202 0xefc1fe843104f6) (w 0x26ae02e824309f2 0x26aa573c1971251 0x1b1456049ab89de 0xb443978ad295d3)) (q (w 0x1b2417b82fd0d52 0x16ec2da86b515d2 0x15b448081a51516 0x26ac13d8283047a) (w 0xff423b846f0852 0x90c27c83bf09de 0x10cc3a8424380ba 0x80c27784f907fa))) (q (q (w 0x6941df89330486 0x48c4b6424380ba 0x26ae1d2872e8867 0x2b62569c1b30429) (w 0x5640b84ae980ba 0x7641f0897695e7 0x3324bbc24301ba 0x1a4c3774b01813a)) (q (w 0x1f2444c82e3161b 0x13bc57447638ec6 0x226657380dc8f93 0x5d40b8809714bd) (w 0x167252fc4d1099a 0x10244a38145157a 0x1bac1e286010c06 0x2504249856f123e))))) (q (q (q (q (w 0x201444b87c907e2 0x1a444b6876f0f8e 0xf845a18ae30246 0x3742dc85b503b2) (w 0x24044a982c30486 0x247e27789428edf 0x255439b894f0ede 0x1dbe44c897715da)) (q (w 0x28c44cc2b70199 0xe6c0ac8245002e 0x6941df8af10316 0x65445a894d00ba) (w 0x25c44c824492ef 0x4dc0c7801702b6 0x11bc23b8977063a 0x65445a87c908f6))) (q (q (w 0x6942b683bf0e92 0x7f448080dd00ba 0x5a18ec94d0ede 0x39c4a38b4707ba) (w 0x63c0c88aef1622 0xe9423d83f108ee 0x6941f083bf0f92 0x16e42da805d03b2)) (q (w 0x7dc481824301ba 0x13bc3b7831d0e6e 0x241c2a7891481bb 0x130c16a86b081cf) (w 0x1dbe0ac80ee863b 0x130c16a89018206 0x2bb406e891892ef 0x2a840c840dd8486)))) (q (q (q (w 0x2a861cf872e8487 0x2af649481f71205 0x2b02574c19712a5 0x12ba06ec4fd01ba) (w 0x2b0606380cf013e 0x1ea2576c07f0191 0x1f4e3e98aef914e 0x5c2578c73d0d15)) (q (w 0x5640c44b1182ba 0x2d3630186ea9643 0x1ac2282c50507f9 0x14121afc35f06ba) (w 0xdc4376450588ee 0x286c2b94b518c16 0x2bb604b8aec9437 0x2a821a9c3530709))) (q (q (w 0x220444f4aa18dc2 0x2cb434987af0dda 0x1ebe301836d152a 0x1d4602e83bf0ea1) (w 0x2d4e3868a430cd9 0xefc27285050e59 0x2d56281898a8a0b 0x1b2419b833f0405)) (q (w 0x6945aa85050506 0x11dc5a7450580ba 0x80c141872d16ab 0x25f25abc05d034a) (w 0x1bb430086030b3a 0xdb44b688a7112e 0x25d448e89450246 0x13d45acc8d5125e)))))) (q (q (q (q (q (w 0x13d44c24b5b87c2 0x2d7e27a898896bb 0x2b745618b5d16b6 0x17fc36586df0db2) (w 0xb8a561c1a503b2 0x2d543924b5b9446 0x29ac02e8adb1586 0x3745ab821b03e6)) (q (w 0x1ad42da85b90b76 0x189c2cd421b89de 0x26244c287af12fa 0x2b3c484891d128a) (w 0xff420a841109fe 0x1b7c56e8477086e 0x1394393872d0bfe 0x7f418983311696))) (q (q (w 0x6940ec821b03ee 0x16d402e83bf0d6a 0x1b2406e85bb0b72 0x262a10dc5b50d6a) (w 0x141410d831389ea 0x1ad42da85bb01ba 0x105619886c88437 0x6440c6847b1691)) (q (w 0x1672272c3bf13ce 0x374189450588a6 0x2b0e564821693cf 0x25f25a4c7b30425) (w 0x1d4448e87af1572 0x26244c185b90b6a 0x102c1e284290e62 0x24bc3d8884d101a)))) (q (q (q (w 0x85c3d488a70866 0x26144a282a100ea 0x25d41f889670e6e 0xf8427e88d507ea) (w 0x279c39c80dd03b2 0x2d621f8c7c90436 0x2d0c17086910356 0x251448e836d0586)) (q (w 0x48c4b688a70f8e 0x24cc497897511aa 0x16d41f081d909fa 0x262439b89850b72) (w 0xfc448481f70e62 0x37410d89e70e72 0x229c429421b89de 0x10ce34b858c87e3))) (q (q (w 0x113434245b985ca 0x1d410b47398d16 0x1ebe34a85aa8ea3 0x125c20647c989c2) (w 0x24ce05e818e901b 0x1c324b6c0b3019d 0x29dc38649e78c6a 0x2244455870c94ef)) (q (w 0x22444554b4390c6 0x28c651889c496ab 0x1ad42e585830b85 0x2d6604e817496af) (w 0x215a5b0c6570489 0x2d8e3768a87950e 0x2cbe1668b2f166d 0x16825b2c5610e51))))) (q (q (q (q (w 0x1741934b67878a 0x11e432f4b6980b6 0x2db6595840a96d7 0x29325b7c25f02e9) (w 0x16ba5b8c63f0c82 0xefc5454b738d2a 0x19b452285aa9517 0x2dde2c185be96eb)) (q (w 0x19b45bcc89110f9 0x21e43384b7b90c6 0x2dee5bd85ac96fb 0x16aa5bfc9cd0cd9) (w 0x43c17c4b818d1e 0x215e44888569707 0x1c0a452ca2b1149 0x2d544314a2b8c02))) (q (q (w 0x29de3668a7696ab 0x217a432c88110c9 0x180c376485f95de 0x2e161f085c695df) (w 0xbda42cc88110b1 0x42417e4b87821e 0x20265bc88089713 0x170a5bcc0b3051d)) (q (w 0xc8a5c5c1d907c2 0x2dcc2704b8d83fa 0xd860ad8360971f 0x163a5c8c5370e11) (w 0x56c0b84b93878a 0x2e5e30b8702972b 0x295a1f8c3f1104d 0x14c2e1482784fa)))) (q (q (q (w 0x1bac4fa867294af 0x2e6e35287269733 0xbd25cec6b90b8e 0xf142074b9f8d5a) (w 0x2e8e24b840e9743 0x125d2c6ad05f1 0x1b345cc475f8ebe 0x2ea61008326974f)) (q (w 0x6425d5c3e70b61 0xe8c1ce4bad8166 0x2ebe0e782f8873b 0xc8a5d8c6330e4d) (w 0xe8c3938bb3850e 0xc9a5dac6bb0db2 0x2ede16689c10506 0x18d433888090819))) (q (q (w 0x15fc2d64bb9892e 0x2ef635e8b8c9777 0xbe25dfc6bd1381 0x18d43364b319662) (w 0x1fe63fd87f89783 0x6425e1c3870645 0x2f161d08321050a 0x27025e3c4970ce5)) (q (w 0x12b40684bc9873a 0x2f3601981749797 0x2f3e1f3857f0b5d 0xaea5e8c6cb0e0d) (w 0x2edc42a4bd384aa 0x2f2635d8bc890ab 0x2afa5eac0b50905 0x20ba5dac2cd176a))))))) (q (q (q (q (q (q (w 0x154063482f9462 0x1641914a3180a2 0x218e448886297af 0x224630c83d10b35) (w 0x16f25ecc6a90e4d 0x2a344e24bdb8b06 0x2f76366870e951b 0x1236213848d0ffd)) (q (w 0x2f7e1668131144d 0x2b74122839f0e51 0x1cac34e872c97c3 0xcc12f81d48e57) (w 0x694102472d8346 0xb5e0d382d6840b 0x1972372c5ff0dc9 0xefc1fd465d8bf6))) (q (q (w 0x16161e1858487f7 0xf7a1fec3bf07f9 0x69410143df877a 0x8260d282088407) (w 0xffa103c1a5040d 0x17ec32f43ff877e 0x18b62fc862c8cbf 0x18aa317c5f90c5d)) (q (w 0x17e4318462b8bf2 0x7560d181d48bf3 0x75a0e8c1a303a1 0x68c0e941d78346) (w 0x18c635b8b3883a7 0x1052076c35d01d9 0xcbc5ef435d8d6e 0x209e0d18826882b)))) (q (q (q (w 0x185259cc5fb16d5 0x17c430946158be2 0x7a60cf81e88c27 0x7aa0f6c19f03d9) (w 0xed41e7419f833e 0xf3e2f9864483d7 0x191a1e6c3b50799 0x17cc32146458be6)) (q (w 0x16062fa85808c87 0x2c8a0ddc19d0375 0xcc4597464791d6 0x2ab635e8aac9647) (w 0x2dc2233c55508cd 0x9fc4e44b2f8be6 0x297e1de8a5e9393 0x120cec19d13bd))) (q (q (w 0x1d4c002475d8eba 0x163ad80048ea7 0x37a013c76b004d 0x1de406f475b8eee) (w 0x1dae3da823a81bf 0x8ea3bbc7b70475 0x1f0413c423b8f76 0x1de63ef834c84f3)) (q (w 0xd323dac7e10699 0x2044213434d8fc6 0x1eee40984268f6f 0x109a3e0c817084d) (w 0x206c21347df9032 0x111e40e8446884f 0x11b23f0c81f08d9 0x208423647e39046))))) (q (q (q (q (w 0x2046419851288db 0x1602289c8350a25 0x222434d458190a2 0x205e446869a9027) (w 0x1d6a34dc88b0d35 0x229c3bc475b914e 0x1f8645387e08ef3 0x37a408c8a71021)) (q (w 0x226c3da40df9136 0x204e44d88128f6b 0x1f8a13cc88104f1 0x21343c647e39102) (w 0x111e42684468f1b 0x1daa013c7fb004d 0x224c3db476b9126 0x1d4e44a87528f6f))) (q (q (w 0x1eea3bbc8950eed 0x223c3be47bb912a 0x1e6e447879a8efb 0x1ffa3d1c88f0f45) (w 0x21d400247fb911e 0x8ee43a823a800b 0x1dca3e0c8750f81 0x21043c047739082)) (q (w 0x1e4e42087928f03 0x20f23ffc8411001 0x21043ae48019082 0x1f7e42087de8ebb) (w 0x1e523cfc7ed0f3d 0x1fb43d347958fda 0x1e0e3f687828f4f 0x5a217c42f002d)))) (q (q (q (w 0xef400b43c18782 0xefe1df8016877b 0x5a1e1c3c3002d 0x10d400b442b8856) (w 0x1fb649f8016886b 0x5a40cc92b002d 0x256c00b481b919e 0x5600a8436802f)) (q (w 0x10da40ec8ed086d 0x4421b400b8016 0x10de47b881c8023 0x3b22c2c1a90b09) (w 0x6a41e140ed834e 0x6860d085808787 0x20622c0c8eb0fd9 0x230c40d47ed91ce))) (q (q (w 0x5e47980169033 0x16e240dcaad0641 0x6cc2c845b98366 0x6cc52982e08b23) (w 0xb1c1628ab6903b 0xb9c17181b1103f 0x2cc401681d49043 0x272c40e482385f2)) (q (w 0x544b0481d94b2 0x20ce4d3800b0022 0x20d609a812d12c1 0x215c41ec43305c1) (w 0x1bb4451889d0fa2 0x170a420c1b30c06 0x21460fb884d8d7a 0x21d645887dd060d)))))) (q (q (q (q (q (w 0x1a0e30c84a30d05 0x18b4440c2650e09 0x1efe1ce87be9113 0x222e1528603178d) (w 0x138c25d83e90ead 0x70c17c488d89be 0x22264448700911f 0x126410c8ac90ce5)) (q (w 0x1632037c2a300de 0x1a3c24cc7cd10b2 0x180c0d9884105c2 0x22562a187089127) (w 0x134a44dc5430e09 0x1a4c44948a7878a 0xa2406348419082 0xdc17a489384fa))) (q (q (w 0x239e3968174919f 0x1a3c37548ed85fa 0x23de4e589d90b1a 0x2ada495c493081d) (w 0x1ca249fc1dd03c6 0x18cc336495b8db2 0x46e08d875693bf 0x109a2a5c54b14e5)) (q (w 0x552245c48b0922 0x7845dd40db81b6 0x29ce16783608923 0x2ab631985470e49) (w 0x18563ef886d0c29 0xc1a5b5c2cb060d 0x1b743824b718d32 0x2f7e05a80cc978f)))) (q (q (q (w 0x752002c0050efd 0x7842d74be384aa 0x2f9e22b870497cb 0x16aa5f4c52f1065) (w 0x16025f5c57f0c6a 0x2fb60058011002a 0x31a5f7c1df0611 0x2fce0578bf1813a)) (q (w 0x2b3208dc11f0235 0x180c2c5411f81e2 0xed41dd895d12c6 0x17dc37689a892bb) (w 0x1b3457749638be2 0xdce3f283729353 0xd2c1cc823b0fd5 0x115401a83de8733))) (q (q (w 0x1f9608a817509a6 0x1bba3f5c5f70dd5 0x65c4a84acd8da2 0x9bc138870e97eb) (w 0xbec166834697ef 0x1dac3e14bf985fa 0x1edc41242ab8556 0xf343af8802904b)) (q (w 0x2de61d08b7897f7 0x16325fec3a512b5 0x17c43f545f58bea 0x2ffe1b38acc8fd7) (w 0x16ba002c00501f5 0x9b45dd404b8096 0x12402540fb84e2 0x3006324868a8097))))) (q (q (q (q (w 0x300e17d86a90e09 0x30162fb85f30e19 0x301e1c586d50e21 0x134a604c57f0095) (w 0x18043804c0b897e 0x303e03a840c981b 0x1bb22fac5f10be9 0x1bb2608c6110496)) (q (w 0x121c2064c13963a 0x305e01d83bc982b 0x306630887171821 0x85260dc1fd0655) (w 0x19243a64c1d8042 0x86260fc7290e5e 0x239c5fc4b419682 0x305e0d18c1691cf))) (q (q (w 0x190a5f6c94d17d9 0x1b54387487390e6 0x2d425080cc9843 0x30963998a189847) (w 0x309e3ef886d0c25 0x1ef2614c8770c85 0x16fa615c2930532 0x1c42616c64d03fa)) (q (w 0x1cba617c7ef13de 0x76410a4c318d4a 0x2932619c7b30656 0x15145f44c07980e) (w 0x30d636e870697d3 0x16ba61bc3cb0815 0x7842bf849108ca 0x30ee319870c9873)))) (q (q (q (w 0x170c2de82870489 0x1c1430f86a50dba 0x25c0664c3d8e12 0x2d425080c8987f) (w 0x310e2778bf49883 0x102a622c64d0b89 0x4460b4c47878a 0x312e00583de9893)) (q (w 0x192439286a50b7d 0x16f2626c5d10e6e 0x192406e87250d4a 0x313639b85d1189a) (w 0x2aca627c7dd10d1 0x1ea2628c6d50592 0x22c438947598eb2 0x31563988a3298a7))) (q (q (w 0x12ba62bc6030ce5 0x68c17a4c5988de 0x1aa417c4c5b834e 0x317e365872698bb) (w 0x318617d872d02d9 0xc1a631c2b10199 0x1baa632c7ef13ae 0xa1c1014c678d9e)) (q (w 0x1612634c5c30b7a 0x233c17b45858bfa 0x233e145865c8bfb 0x28aa5f3cbe718a9) (w 0x14643724a2b86c6 0x31b6366870c98d7 0x2b74122839f0e4d 0x5d2637c2b70562))))))))) (q (q (q (q (q (q (q (q (w 0x14fc4f64c71813e 0x2cc0664c738c3a 0x1c9a63bc2b118eb 0x31ee3288c79874e) (w 0xbda5c6c3a11719 0x2b4263ec115163e 0x2bc0634c439886 0x31be637868a98ff)) (q (w 0x320639686af05f5 0x162a641c4730cbd 0xc12642c3c70c1e 0xc22643c38d03ca) (w 0x1ee43ae811b03ce 0x2042c04c898f7a 0xf842034c8b80f6 0x323e43883ce991b))) (q (q (w 0xedc1da840712ad 0x86e10d85be9923 0x324e359870b0b7a 0xff264ac36d0dd9) (w 0x13a602d847709d2 0xc8264bc59909a5 0x1b345a94c998232 0x1aec5a54b538c6a)) (q (w 0x32763a087009937 0x75264fc6170e01 0x328659882f90076 0xff25d4c6bd1751) (w 0xf9c5dc4ca388de 0x295e0288a569773 0x81a652c69109bd 0x329e02e82870b76)))) (q (q (q (w 0xf9631b83e50b55 0x1bca654c6350e25 0x13a45ce4a87950e 0x32ae04e80d0973b) (w 0x16c2656c4c109a5 0x2dcc4dc45b1948a 0x186c0e5859c96e7 0x32c635a86c8995f)) (q (w 0x1ad4659c5d10d91 0x16f406e85be996b 0x32e62c1859c996f 0x1cdc65dc5dd0d91) (w 0x41c03f814e997b 0x172c2c1859a997f 0x31a661c6011983 0x2eca662c0b304f6))) (q (q (w 0x8045ab4bb38516 0x1adc5eb8630998f 0x1cf465d4bd7859a 0x1cc45da87049993) (w 0x12143444ccb8db2 0x333e1f384e2999b 0x32da668c059040d 0x334e35a85cb0b06)) (q (w 0x335635a85cb0d91 0x1d7a66bc63b0e19 0x109c446811d0242 0x119c3f04cd9902a) (w 0x27bc4e7863b07c6 0x1f8651085aa88cf 0x27fc6644cdb89c6 0x28842d74cdd8c2e))))) (q (q (q (q (w 0x33363198ccc99bf 0x256a521ca430cd5 0x6ac47b4ce18d66 0x33960388bb899c7) (w 0x1f264e78a6f0f91 0x1032673c27b040d 0x2d543874ce9900a 0x2c5e1be8b1696ab)) (q (w 0x1632675c111175d 0x5ec0b74ced8afe 0x33be09184e082f7 0x2102678c5830d61) (w 0xb4460b4cf386da 0x24f267ac2fd05ee 0x33d42694cf7832e 0x33e627a895899eb))) (q (q (w 0x33ee2a7838f13c9 0x225c1d98aff0e1d 0x204c44387f11152 0xeec1dc82c306da) (w 0x1caa57fc38f0d9a 0xa340c84cfd8ca2 0x15ea680c72b19ff 0x34163a08d03895a)) (q (w 0x1c92683c0bd0321 0x1caa684c6b90c92 0x1eb2685c64f0aba 0x742686c3bb076a) (w 0x19542e34d0f84c2 0x341e2af8d069a23 0x1caa689c5610e55 0x217268ac64f0ad2)))) (q (q (q (w 0x1b6463d4b499692 0x34663e8885c9a2f 0x338268dc087029d 0x1eac10c4ce18e62) (w 0x347e32686869a3b 0x163a690c4fd12bd 0x16aa691c7cd10b2 0x1b3451a4d258c66)) (q (w 0x34a6514869a9a4f 0x742695c6170b39 0x27446774d2d8c4e 0x1a946494d2f8816) (w 0x101c595895c9a63 0x16721dac3b5076e 0x233c394495d85de 0x153c69348cf8e4a))) (q (q (w 0x34d616182e29a67 0xb8269bc5390af5 0x99c3174d398f8e 0x34f62c1859e9a77) (w 0x34fe2ac86df0a3d 0x2b7a6a0c09f02e5 0xe3c1834adf86de 0x48c6a2c2c31a87)) (q (w 0x3526132862e9a8f 0x257a3f9caa90fe5 0xa843384d4b89ea 0x26e44e88c909a9b) (w 0x255e1dc89570926 0x314a648caa9080d 0x7845174c538fba 0x353e26882f8945f)))))) (q (q (q (q (q (w 0x3546253809f01a1 0x256427e8cf71199 0x1ccc68b4cf79a96 0x33de67b895e9a2f) (w 0x352e2cf8d0f0b35 0xcaa6a9c1f7045d 0x12142bd4d55874a 0x35663a08a489aaf)) (q (w 0x1c0235fc6bf0655 0x356e36c86170e66 0x27b26aec73d0d91 0x7dc1934d5f8e6a) (w 0x358e2e88d5c9ac3 0x7426b2c7a303d9 0x1aec4d54d6784be 0x355635d8d549357))) (q (q (w 0x1d5619681c50ea9 0xc226b4c4d10b3d 0xe7c5394d6b93d2 0x91456e8b1f14e7) (w 0x5ba6b6c2b70562 0x2aca6b7c53b013e 0xe3c3668a8f0ade 0x35c6140865e951f)) (q (w 0x1da432682af0d09 0xabc1184d738e12 0x1af41914d7583e6 0x35e635c85bc9aef) (w 0x35ee222850b084d 0x29324ddc6bd1375 0x7426bec393072a 0x166c12e8d7f8076)))) (q (q (q (w 0x1c04352859d1b03 0x360e39e86171492 0x16ac2d7827503d1 0x361e2c188509b0b) (w 0xbe26c4c4011409 0x362e1668331022a 0x30d612287691869 0x2c00880151031)) (q (w 0x4143b04d8d91ba 0xe7464d4d8f8986 0x48c4f483069937 0x9126c8c9cf13ae) (w 0x1c041328d93869e 0x207c1714d958e0a 0x365e1b886ee903f 0x2040df82b30459))) (q (q (w 0x366e31385a09b33 0x6ea6c3c5cf1b0d 0x1d743cd812717de 0x1bca6cec7bd0f72) (w 0x120432e4d9f84a2 0x367c1704da1851a 0x367e4ec8a5906e2 0x368e1c7854f1501)) (q (w 0xf9c5e78a2109c5 0x223e08b888e9b4b 0xc825c6c6bd1719 0x36a60f78da78742) (w 0x223a6d5cb9309a5 0x2dda447c32d059a 0x18042c64b7783fa 0x28b651684de9b5b))))) (q (q (q (q (w 0x2cea6d7c6af05f1 0x1ae45a54db18396 0x1c1ef4db38c92 0x36de558870e9b6b) (w 0x1cdc3644db9871e 0x1b342a7870c9b77 0x13f40cb88c09b7b 0x230627a88f111d2)) (q (w 0x23ea19cc3391a35 0x7cc62248c19182 0x23c623c83fc91d3 0x18cc33548fb8b7e) (w 0x36fe1e984d2988b 0x324a6e0c8fb10a1 0xd8c5364dc38c92 0x1164133862c94db))) (q (q (w 0x153c1f38ae29b8b 0x37262668cc09b8f 0x25b26e5c6a709a5 0x1af45bb4dcd855a) (w 0x373e169836096ef 0x3302659c7371965 0x17446e14dd1878a 0x1874251868c9b87)) (q (w 0x233669088cc9ba7 0x34ea0d0c3bb0341 0xcc45eb43bb88b2 0x34863998db297af) (w 0x3132659c6b91965 0x1ad465b4c4d8d72 0x34ee35a8cf0996f 0x35d266ec73d19b9)))) (q (q (q (w 0x17c46bd4d758baa 0x23a62ea88e89af7 0x18525f3c6d917cd 0xcc466546158be2) (w 0x30661248c189997 0x307a233c55508cd 0x17546b94c1f8d72 0x23c00380909ae7)) (q (w 0xaf411e82be811f 0x12d421484b28123 0x170434f85c4857b 0x12ce3598cbc857f) (w 0x360a25ac73117cd 0x122423345c18bba 0x17162bf87ac88cf 0x1c2460186a7192d))) (q (q (w 0x4541c085430e0a 0x194c00a8c4897cf 0x88c110841b0d16 0x114c0ea862d07be) (w 0x134c17b82450076 0x1b7436d81a304c2 0x1c242ff86a70d52 0x4541c08a551806)) (q (w 0x37140ba42238a86 0x2ada2ffc7090837 0x9bc1a580d50096 0xc2410982e505c2) (w 0x1f743d987d10eca 0x9be46081e10586 0x9bc109824b05c1 0x78416187b30fa2))))))) (q (q (q (q (q (q (w 0x9dc3ac82128497 0x3ee24881e101f6 0x8c02580d50eb9 0x275c172858f0612) (w 0x1eac3d48a591396 0x6cc2bf8cf70586 0xb92137c8c103c2 0xb0c3e8824b0036)) (q (w 0x110c1e6424b99ee 0x163c2c6801f0806 0x9bc10a824b10ba 0x7842d787bd0ffe) (w 0x6cc16180fb0afe 0x3ee46084910be6 0x9be36b84bd102d 0x110c40a87fb0799))) (q (q (w 0xf341378bfa879b 0x100c221824d01f6 0x92c42e858f0b1a 0x12442f98c3919ee) (w 0x16bc10a80450426 0x92e460857f03c2 0x2aba137c1b905c9 0xcd436443cd8e6a)) (q (w 0x17946ae44038d6e 0x1cf452482228923 0x1c2225ec5430702 0x273c6b546d788a6) (w 0x474270475993ae 0x100a3ffc3e70976 0x348c1724ab78bca 0x2ff635d8bfc97f7)))) (q (q (q (w 0x15fc601c3e70b55 0x312609181469873 0x137a64bc04303d1 0x7d41174cbd823a) (w 0x20fc2ab4d2380fa 0xf9c2704d838f76 0xf1c302858a9b67 0x313c1844dc58d2a)) (q (w 0x10442694dd5979e 0xb2c1844dd79516 0x9d43224dd9824a 0x377608c8da49bb7) (w 0x377e2b485631065 0xa3432983fb00bd 0x378e32b82be9bc3 0x1c6638c87150d61))) (q (q (w 0x2bba6f2c6570e5d 0x13f44c34de78e2e 0x2a1e5438cec9bd3 0x2d826f5c633051d) (w 0x17ee35c85c70bf6 0x2a3e161836d151d 0x1c1a5b0c731155d 0x14ec2bd4ded8a7a)) (q (w 0x9d43384def8946 0x1a4466b4df184da 0x37ce4e585b899af 0xeca499c3a71265) (w 0xe3c1618c6598ca 0xa241318d929beb 0x6340c5816f02e2 0x110c3038a4c8513))))) (q (q (q (q (w 0x364e460858f0b1a 0x37de36985530e19 0x23042a985551499 0x228c3fc83b29bf3) (w 0x129424f800a9bf7 0x37fe39a8bfc9bfb 0x2a0a700c6ab09a5 0x23045974a839182)) (q (w 0x20864608820965f 0x1d3a49fc8c1127d 0x23043a9474f9182 0x1d7e460875e8ea7) (w 0x1d723abc8c10ead 0x23043de475d9182 0x11ae460846a8f7b 0x1daa3dcc8c10f71))) (q (q (w 0x23043bb476b9182 0x8ee460823a8eef 0x301a446c8c11119 0x23045264c079182) (w 0x30ae4608c2a949b 0x12155c8c10555 0x23041cc40059182 0x46e460811a8733)) (q (w 0x3362644c8c11911 0x23046be4cd99182 0x207e460881e9afb 0x25ea460c8c11b39) (w 0x234a6cec8e109e2 0x3674701c4ef09fa 0x381e27e88de9c0b 0x2582704c73d156d)))) (q (q (q (w 0x67a083c0fd020e 0x20ea705c75d0f4a 0xfac2d7483b8f82 0x238c35b8d5c87d7) (w 0x27841934e0d9192 0x7dc2e785be9c1f 0x1d743ce4e118b06 0x1acc49d4e138376)) (q (w 0x7a270ac4030d92 0x2d820f4c7b90f46 0x124c53c4e178d66 0x386e24986709c33) (w 0x387635986b5133d 0x540058011002d 0x1d7c2134e1f9306 0x15142998d8c9c43))) (q (q (w 0xe546db87648a67 0x1b5a6dbc1e50c82 0x6cc172445188a2 0x8c4016822a8daf) (w 0x389635487009c47 0x389e133826502e9 0xafc587c1a5161d 0x2db65b6858a9c53)) (q (w 0x38ae3db88370a51 0xb8417180211c25 0x7360e685a29c27 0x28e2716c3e309b9) (w 0xcb45854a398ea6 0x15342a488149c5f 0x4341978bae9c63 0x38d61ce872e9c67)))))) (q (q (q (q (q (w 0x134a6b0c6bd1ac1 0x48c1834e37822e 0x7642e34e398586 0x38f635e8e109c77) (w 0x16fa71fc05307f9 0x6cc10c4e418b92 0x16fc02e85bc9c87 0x391e0f087649c8b)) (q (w 0x2d9a724c6cd13c5 0x182c5264b678356 0x393634b8c029c97 0xb841c9825301f5) (w 0x275c52c82c31c8e 0x272c2c687a914de 0x3ee2bf81b30f56 0x94e1918cd10649))) (q (q (w 0x53a5a4cb490b19 0xf9c2034cd18216 0x86454982e09c9f 0x1c9a728c1b30586) (w 0x48c3ac4e538d72 0x395e09184e29cab 0x2d1272cc0751741 0x19b25a2c32b07c2)) (q (w 0x35fc2cd4e5b8c06 0x12ec4094d7f8b3a 0x25c1ee803c9027 0x397e1ee85a09cbb) (w 0x138a730c12509bd 0x2e0a731c54f19f6 0x260a5c1c2cd065e 0xe444f14983832e)))) (q (q (q (w 0x399e16683229ccb 0x273c4f789c71371 0x284650883b29cd3 0x39ae16282c7127d) (w 0x2e3a5b9c3e716e5 0x8625c7c3ef024e 0xe1c64c4e6d80ea 0x273c5378b729933)) (q (w 0x39be0d582e096e7 0x300a738c6391499 0x21d43894e7394de 0x48c1c78cfb13d2) (w 0x3547094e758a9e 0xb0c72382e3060e 0x2ad456f8aef03ce 0x1f443ee86cd06da))) (q (q (w 0x392445489d91162 0x1d743d24e77871e 0x253427a89829cf3 0x2aca46ec4fd11ba) (w 0x33ec73189e90b52 0x48c1c78e750a9e 0x260e2918b2e929b 0x218c676820d0b59)) (q (w 0x1a546014e639396 0x2a944318e7b9372 0x39f62a78dbd1156 0x39fe249854f0ae5) (w 0x2bbc33683ab13c5 0x21944ec8879115a 0x18d4301886114de 0x2cac2034e818d9a))))) (q (q (q (q (w 0x18145264e838b16 0x27a443a4e858c0e 0x48c693887593ca 0x2a9c4f34e87871e) (w 0x1a544318c02954f 0x18d44f38aa71156 0x288c1704aa787ce 0x3a2e0d982e09d13)) (q (w 0x38e26fdcdfb15dd 0xdc0e84e8d870e 0x3a461b182e29d1f 0xb8272bc54f1cad) (w 0xb241824e93858a 0x154431f870c9d2b 0x12e42a984dc8aa3 0x1dac4354e9787ce))) (q (q (w 0x6bc14c821890d7 0x126e412849a9d33 0x130c16a81371201 0x24061c58c20904b) (w 0x1d5a74dc075081d 0xeca74ec7b903be 0x12ec3ab4e9f8542 0x474090875e9d43)) (q (w 0x1b441b486ec9d47 0x1ee2753ca4d1d4b 0x1b344f34ea98c7a 0x19c4126866a9d57) (w 0x3abe3bb87a09d5b 0xe2c3de4eb1833e 0x23744d34eb38722 0x18d45c089e291bb)))) (q (q (q (w 0x106420985a2934f 0x279c34785ac8827 0x7845b944198c6a 0x3ad6093875693cf) (w 0x3da75bc3890f71 0x2e3a75cc74f0ef6 0x8341704b8f83ce 0x1f743e883b30eca)) (q (w 0x124c2b9420d8ff2 0x3af616a876e9d77 0x18e0318121028d 0x117e234845f0ce1) (w 0x81a6ffc5611bfd 0xe940c88055050a 0x1caa75fc5611aaa 0x1bb2760c3a50e76))) (q (q (w 0x9b40f64ec38c22 0x852762c2150432 0x1b443764ec7809a 0x3b2e33589a09d93) (w 0x1f9a766c15b0311 0xb9a11dc3750476 0x3b0a1bac36b036e 0xcbc53147e786de)) (q (w 0xd9c7644a638212 0x35966b287b89d87 0x170a49ac4151269 0x6c60e4ec98402) (w 0x6c0108218983b 0x2bc03c805e9d9f 0x3b4e3d08ec49da3 0x3b560d6836b05cd)))))))) (q (q (q (q (q (q (q (w 0x86276bc6d3084d 0x18f43894ed9849a 0xb0c0d6819c9db7 0x2bc02f419d8366) (w 0x19242c18d789dbb 0xa543dc4d798b92 0x14f44be4edf8536 0x3a4e1b48e929dc3)) (q (w 0xf9c21387a703d9 0x1a4c3754ee387c6 0x644240872e9dcb 0x1160228ec69dcf) (w 0x138402480410429 0xcc6b34045808a 0x69c0d283229acf 0x3ba65fe89289d8f))) (q (q (w 0x3902775c12509c1 0x390635c85830c92 0x3bb61f480670815 0xf3635c86570799) (w 0x2daa777c5c90b35 0x18940e84b6b824a 0x3bbe2c18eee9de3 0xc62122c8dd0489)) (q (w 0x237440d431991ba 0x215646e88549037 0x1da251ec8dd1479 0x237458f476991ba) (w 0x2ae646e8ab8963f 0x2b52272c8dd09c9 0x23744134ad591ba 0xe7646e839c904f)))) (q (q (q (w 0x2f8255fc8dd157d 0x23745da4be191ba 0x2f2646e8bc8976b 0x2a3dfc8dd0f7d) (w 0x2374008400b91ba 0x5646e80148023 0x312a61ec8dd1879 0x237463e4c4b91ba)) (q (w 0x31be46e8c6e98fb 0x3652665c8dd1995 0x237464d4d9591ba 0x35ce46e8d729937) (w 0x30d26b6c8dd1ad9 0x23746fe4c3591ba 0xa2646e82889bfb 0x38a271ac8dd1c69))) (q (q (w 0x23745874e2991ba 0x2c3e164888691bb 0x3bce46680d51471 0x19ac32282950ce5) (w 0x2c3e3688b0e9deb 0x19ca77bc13b0641 0xe343de4ef98542 0xdce3b583729df7)) (q (w 0x18b277ecd7d1b05 0x3bfe38384591c4e 0x1fb2780c175184a 0x2de23f6c00b002a) (w 0x3c0e0fe82b10c9a 0x3c0277fceff02e9 0x424780c3810db2 0x70430d859c9e0b))))) (q (q (q (q (w 0x1042064f078bbe 0x3c26221866a8083 0x912785c3a719f9 0x12c6c24f0d874e) (w 0x361604b803c8097 0xb82787c36d0de5 0x173c69e4f118d26 0x384c12483b29a7b)) (q (w 0xdac3de4f1385c2 0x3c443774f1586ca 0x3c661f484e09e2f 0x3c6e0d381a305f1) (w 0x340278ecda10321 0xe9c3954d01874e 0x27404f862c9e3f 0x3792790c1750e0e))) (q (q (w 0x1caa6f2c6b9074e 0x49c78c4f238c66 0x3c960e28d3c9e33 0x5dc3b482ad018d) (w 0x3c9e04b816f02ea 0x912794c0b3018d 0x912795c2af056a 0x5c404e8f2d82b6)) (q (w 0x6ea797c76902ea 0x7147174f318f32 0xe841cd82449e67 0x3cde3198a009e6b) (w 0x3ce62b1856917d9 0x3cee0f880b900bd 0x1c2279ece270e0d 0x1aa45b24f3f84ba)))) (q (q (q (w 0xa260ac82889e83 0x20627a1cabf0e09 0x387a7a2c1010222 0xb827a3c5630ad2) (w 0x35827a4c36b036e 0xe343b24f4b85aa 0x1fb26edc6451bb6 0x18e433847ed8022)) (q (w 0x1da45ca82449e9b 0x35843568850972b 0x9cc0cf4f4f8bb6 0x3d4e6ec8b6b1ea3) (w 0x8c277bc1f51ded 0x4ac1444f559e56 0x3d5e3008b6c8513 0x3d6609b813b002d))) (q (q (w 0xa227adc63d0e1d 0x1a3c4f142898026 0x361c59c8e1093c7 0x19e415f4e118d7a) (w 0x105c1698f549ebb 0x179c0fb8f4f1ac2 0x3d3e12882e08bcf 0x1d047aac49d0af5)) (q (w 0x3cd458182449ebf 0x2fde5fb83b29ec3 0x3cf27b1c63d0cd9 0xcac1d08f350ed2) (w 0x33fa79ec6a50d5a 0x21442df8b390742 0x69c6b088f499ff 0x3d961d682e691eb)))))) (q (q (q (q (q (w 0x25827b3c43d080d 0x170a7b4c13b026e 0x3dae2ec88fb91f6 0x36ca7b6cb390b7d) (w 0x8c4954a219442 0x20d45e44f6f8036 0x3dc63a18ab69793 0x28627b9cda1031d)) (q (w 0x22bc20c4a198e62 0x3dd64168a2910ca 0x179c7bbce3f0461 0x2ce423c8245056a) (w 0x17644f088510516 0xc9c16986ad0642 0x176465845e78d6e 0x3dee0e08b3a9ef3))) (q (q (w 0x3df6095812f12c1 0x20ca7bfc64d0b7d 0x12944194f818a5a 0x2b745394f83893e) (w 0x337c6774a73848a 0xabc0f882309f0b 0x3e262af88329f0f 0x15ea7c5c55f1ebd)) (q (w 0x3e364448701089a 0x3e3e36c87350ac2 0x33a25f9c07b17e5 0x16727c8c46707c6) (w 0x2e227c9c6170bbe 0x18941224b898702 0x3e5e13e81909f2b 0x324a58ecb1d1699)))) (q (q (q (w 0x18ba7ccc5d90cae 0xbf27cdc59d08a6 0x16fa084c109163e 0x3e7e3878f9d8c66) (w 0x3e860f982ad0455 0x3a0e24986031d05 0x9127d1c26b0489 0xbdc17e82cf037a)) (q (w 0x1d727d3cb1f1f4b 0x2fca7d4c017007e 0x18247254bf38566 0x3eae00381d69c97) (w 0x3eb6296853b0029 0x19b26f8cdf11c15 0x33a7d7c67308c2 0x1cba113c227044a))) (q (q (w 0x12146464fb18cb6 0x3e0629d8f80991b 0x3ece2ac855d1065 0x3dfa7dac2cf0489) (w 0x1b747dbc24511ba 0x39341834fb98d4a 0x20c441687dd10ca 0xe1c3198e4d9b66)) (q (w 0x2d863598ce116c2 0x2fda7ddcf2b1c45 0xa5c7b14bf78722 0x3ef603081469ec7) (w 0x179a7dfc633057d 0xf9c5f54fc183ee 0x15541f68cda97d7 0x3f1675184269f87))))) (q (q (q (q (w 0x25827e3c1931179 0xfa47104fc982b2 0x1fe43e88f129f97 0x3f360fb8f6a9e27) (w 0x3584190871d13c1 0x2d545dd4fcf83ee 0x2eee5b483be96ab 0x8227e8c5d91f9d)) (q (w 0x3c4c458420984f6 0x3f562e78d529fa7 0x18d41f387c919d1 0x3f5e1dd817499d3) (w 0x184a139c2730731 0x286c4dc439990d6 0xf14661486b8926 0x1a3c3f04cc38cd6))) (q (q (w 0x1f8655383e71372 0x20ca581c39f1605 0x27c46994fd9893a 0xe841954fdb9576) (w 0x3f3635b8fcc9fbb 0x100a7efc26302dd 0x4b41934fe18bc2 0x3f960ae816e9fc7)) (q (w 0x8aa139c37104e5 0x3daa7f3c1a3034a 0x105c1184f6b8d6a 0x3efa7f4c1f710a2) (w 0x742054fbf87c2 0x1c1c31188329fd7 0x1db63b683b29fdb 0x6ea404c8090cd5)))) (q (q (q (w 0x3fbe17182e506d6 0x3fc615982ad0489 0x171a7f9c75d1d65 0xe2477d4ff587fa) (w 0x195c1d38b4a9df7 0x3f4c51a4ff78d72 0x327c52486cb06c6 0x9127fcc38f0586)) (q (w 0xcac35682d31efe 0x26d27fdc6bd1e6a 0x3ff62a3854f17fa 0x8ee1a5824f0475) (w 0x30f2127c3351f81 0x2ee21a5c8e90ed2 0x18d43f04c3d854a 0x3f063b487048fc3))) (q (q (w 0x14cc312856917c1 0x1b643b487050e06 0x3e4c47c45339186 0x30ec65b41a38346) (w 0x30ee537824a91f3 0x25f20cec1b10339 0x2b827ffc97f19aa 0x2b82800c1df07d2)) (q (w 0x16fc2de81d907c2 0x91432c8d8ca007 0x401e02b83fca00b 0x196423e84811055) (w 0xa3454c8b56a013 0x197c143828b2017 0x2e8e0398ba2a01b 0x217442987b31875))))))) (q (q (q (q (q (q (w 0xb0c2bf81b30b1a 0x1c9c23e895a9877 0xd5c358500f8db2 0x91428a85170e52) (w 0x12d4382862517da 0x1acc36c88eb1466 0x1456804900c86af 0x2d5a519c8f118d1)) (q (w 0x403632f83fd050e 0x40461f081d916ad 0x3b1410c87a31dbd 0x2d065a08146a027) (w 0x195432b876906ad 0xd5e475858319a6 0x16e61738a6d0b71 0x3d82536c3610489))) (q (q (w 0x7f4805501588fa 0x402c80a865ea017 0x2f0c59e500b9e6a 0x2ca40a34bc38582) (w 0x405612e81d09653 0x2a6205cc0b90489 0x1f4c1835017851a 0x166c778859ea033)) (q (w 0xf540e7859e9de3 0x16602c85c2a037 0x34f280ec6570b7d 0x29b21eac3d5038e) (w 0x29b635e832b03fa 0x278412290170b85 0x29b480bc2d3061e 0x160c35e8d7f0dea)))) (q (q (q (w 0x407e316870694db 0x1ae412288dd2039 0xc361e8830ca03b 0x9121e8c61d0d19) (w 0x32dc326864b086e 0x187c35286db0dba 0x187c12250218c3a 0x1b7461687092047)) (q (w 0x912812c7050d4a 0x174c4b85027873e 0xac44b645d38ba2 0x3fec09d83fca053) (w 0x1da40fe8f8b057e 0x383e35e8e0ea057 0x5d40ae80a71065 0xb92816cbe902e2))) (q (q (w 0x373c122502f967a 0x40c66ef8bfc9b9f 0x167233ac6751935 0x3efa819cd7f04aa) (w 0x187c33a503583b2 0x1c341c58b2e8ceb 0x7645694b2f8e22 0x3c361cf8f0ca06f)) (q (w 0x91281cc3e7145d 0x40ee35286dd185a 0x1da41c1864d2055 0x32e62e48cb8a057) (w 0x23e281ecf351835 0xb8247cc6a50d96 0x12661b186010932 0x33b232ec65d1695))))) (q (q (q (q (w 0x9fc15d4b7f96fe 0x206a13fc0d10192 0x1ab480b503f9e6a 0x3c5280bd03f1e6a) (w 0x410e0ed90418eba 0x41163d588290089 0x22ac3d98aa50089 0x1b747ca50479162)) (q (w 0x2ff67a38bfc9f2b 0x1c1c3128f351b9d 0x188c2a287009b9f 0x18d466988d8a093) (w 0xe44410504b8c66 0x391c5588ca8a09b 0x145628a8cd29953 0x9e410880bf0159))) (q (q (w 0x76c55a87d9167e 0x1d5c78a87750c7a 0x2b61c782a10eba 0x2fe3828ff70ed1) (w 0x1c2213cc44d1111 0x1dd63b487051f2a 0x1c0232ed00f0cb9 0x18a4384427984f2)) (q (w 0x3f727cac769048a 0x4ec8064fdd83fa 0xe845bb832b0cb2 0x413e2e586b503fa) (w 0x16fc2de820107f9 0x3cfc59d50518cbe 0x37f461f4f3f8c4a 0x41563658700a0a7)))) (q (q (q (w 0x3be2288c51102ad 0x18ec5be5057939a 0x3bc25bec48908ce 0x2bdc4954ef1878a) (w 0x1dd257bc01b1d9e 0x195c5bb50598a7a 0x39c631b8e70a0b7 0xe940988f1d1355)) (q (w 0x18043198b7e9e3b 0x417635d89ed1696 0x40f282fc1ad05c1 0x160c79f8775202e) (w 0x306c61a50178d7a 0xb9a60dc6bd1e6a 0x1af47ee503d9422 0x418643f8ef89fbb))) (q (q (w 0x27bc52c8b3d05c5 0x2cf61d987ef0fe2 0xb0c1c78a1105c5 0x419603c8960a0c7) (w 0x38ca800c1272001 0xccc6914e33859a 0x24ce2b489329a47 0x68a6e9c7411ba5)) (q (w 0x1af461641a38352 0x38d635d8e34985b 0x29ca51cc8cd1471 0xcd47e84a73963e) (w 0x3e9e78d8fa69fa3 0x40827d2cc5b1f49 0x19f433a50218ba2 0x19f66ff8bfc8ceb)))))) (q (q (q (q (q (w 0x402242acf1b10a9 0x176c7f44bfd8caa 0x392e2f88e4a8bb7 0x39c2742c5f11d09) (w 0x19346f04e718be6 0xe0018f529bc3 0x92a78dc4891f21 0xfa4771424b8366)) (q (w 0x2a0e6028a829dc7 0x3c9a79ec69f1e79 0x17541a54f278012 0x364e2fa8d928697) (w 0x107c20e8f870c59 0xb3c122845307be 0x1c13081d518b6 0x1abc269859919ea))) (q (q (w 0x150c17b86a90e0e 0x10761c0811505fa 0xa22111cbe70445 0xa1c6f040fd81fa) (w 0x107e1db8ee28513 0x3cf25f3c7691b9d 0x1ad46b14c5b8352 0x256c1e68d9499eb)) (q (w 0x256e03a8c48879b 0x2012624c46f0b79 0x40e44cc4d639ce6 0x1b748114dcf930a) (w 0x37863b487050e12 0x3b8e19f83351191 0x92a511ca231c8d 0x20ca79eca6f167e)))) (q (q (q (w 0x25c7b44f538cb6 0x7dc35e8cfe9f0f 0x1a74354832a99ff 0x3e262ad8f889f23) (w 0x3d827f4cf0b1bc1 0x16ba5d6cf35175a 0x5740c645af989e 0x408e52c902ea013)) (q (w 0x408a817c1b105c9 0x408e3d587a913de 0x1a5c57050678366 0x2d5a7c2c1231f0a) (w 0x2f82834c3f303fe 0x2abc3278651086e 0x3c7a328c7310d66 0x3c7e47e8a731bbe))) (q (q (w 0x3ec62b483a71f61 0xb347198b311791 0x324a5e4c8fd065e 0x41ae2c185cb0caa) (w 0x20aa836c49f0af5 0x3e242bd4f979f2e 0x19046298c86a0df 0x106c61a4c53871e)) (q (w 0x23f43b48be9205a 0xa7414b846aa05b 0x41ce55f8fa4a0e3 0xc9283ac65907f9) (w 0x32e283bc69f0d5a 0x1c4a6c0c5831b02 0x1ab4319832b070e 0xf8408c85c3057e))))) (q (q (q (q (w 0x273c4f780e909be 0x35ca83cc54f0d7a 0x19840d186170a7a 0x2f1c12241a38e82) (w 0x38fc7144bc7957e 0x35d6120864d1aea 0x4400a800b0785 0x41ee35287049c53)) (q (w 0x35dc35682d32039 0x384283ec1f7073a 0xd947094e118516 0x13e44da507f846e) (w 0x420e27c8986a103 0x1004842c197141d 0x42262799082a10f 0x13d44da5087a10e))) (q (q (w 0x25c427a8966a117 0x249427a891ca11b 0x40ae8159024a11f 0x42462a18f031bc1) (w 0x14dc8155093916e 0x40ae35e81932126 0x1d044c3509389aa 0x65c849873d212b)) (q (w 0x29644e585b8a127 0x8f46f045b98366 0x1e240a38119207e 0x261c3a085370b72) (w 0x24444c98075032e 0x17442e98349124a 0x23ca2e9d0872126 0x174c47e84f5032e)))) (q (q (q (w 0x66484888b28ba7 0x230c39e84f511aa 0x33d22e9c5d311c2 0x174e2e989370682) (w 0x207a843c4c30edd 0x424e1ba82e70372 0x3d926f9ca591be5 0x8643d5906714b2)) (q (w 0x425e27989869ecb 0x26b284ccdff130d 0x3d6c189509b96ba 0x163c1e5875d1e2a) (w 0x1a4c34b82c7075a 0xb9c68685f500c6 0x272c4f7878d05ca 0x1eac3d487b114b2))) (q (q (w 0x6cc84680750432 0x3d6c6fc4d0d8542 0xb141d68711213b 0xb9417386050d26) (w 0x29646f989ef1daa 0x1d410c87ab0f52 0x26944af8971136a 0x343615081b31a1a)) (q (w 0x264c84fc4f512f9 0x1eac2a185b8a143 0x423439880750432 0xa8468690990366) (w 0x3436850909b2112 0x2444844c4f51211 0x428c686908ea147 0x12d2686c5d3032e)))))))))) (q (q (q (q (q (q (w 0x23cc7fb867d0ed2 0x10c0f6508f8e62 0x7b63bb87a10087 0x1a5425c8cd71b25) (w 0x216459681d920f2 0xe2c1c889ef167e 0xb9c81e87c70f9a 0x42962a782a10366)) (q (w 0x18f459681ed0431 0xdac1d68e1920ce 0x16942a790a506ca 0x2fa0f6c2a10366) (w 0x2394852c6d90e62 0x23442a181ed214f 0x236c46188cd09f2 0x42a627a88d483db))) (q (q (w 0x359459641ed83da 0xeb470c90670c7a 0x3866150836506d6 0x3be402186071d5d) (w 0xe4459f887f165a 0xb9c81e87cd0716 0xa840d980671c32 0x6cc2a78f650926)) (q (w 0x150c85380438542 0x42a446d88c30b4a 0x237c0f685d711a2 0x238446388c511ae) (w 0x24ba0f6c5d31a1a 0x174e27a8391832e 0x7b60f689371192 0x27bc30088f90e0d)))) (q (q (q (w 0x34363d587a91be6 0x386630b8dc90b81 0x413a623c3e1188d 0x32c43ba90170622) (w 0x2cec80543118b96 0x4640ec81ab0b7e 0x1eac0a387510432 0x172c35a85830f12)) (q (w 0x18946e8477580ea 0x151c26d8bad0816 0x2bd40a381192046 0x1d410c87b10f1a) (w 0x3d64536881a9ba3 0x2cec5658a6d9e6a 0xd8c1d68dd10356 0x23cc2e5858309aa))) (q (q (w 0x37464c58193116e 0x2cec56586fd14d9 0x374417381ab0b3a 0x150c188877514b2) (w 0x172c2c1892f11e6 0x24bc84784d50542 0x423470c909b09ea 0x1dd60f6819709f2)) (q (w 0x172430b8d811ab1 0x123c365909c94db 0x136c11e840d17ce 0xeb408c9023207e) (w 0x3b54173814706ca 0x29644f7878d15ea 0x8643d587a90f62 0x2e3259dc2a100ea))))) (q (q (q (q (w 0x44c2698b950d5e 0x23f481f8f6907ba 0x168426881749ab3 0x35643128383013a) (w 0x37fc4da8b3b0356 0x29b44d68193117a 0x261c29b84f312e2 0x257c4d28583032e)) (q (w 0x1dd41a4893711fa 0x65c851477583da 0x65c48e47758eea 0x1dd449284f51677) (w 0x2f9c11e900a8eeb 0x153c51688f90232 0x18cc46184d511ca 0x172c27a88d519a6))) (q (q (w 0x1cc42994dd18a86 0x273c4f78dd120b6 0x124c319867110f2 0x235446f8cd30542) (w 0x13e427a88d11c32 0x231446486b50b96 0x7b60f6877511c2 0x24a445a873d2121)) (q (w 0x14ce0ca894f11d6 0x3b1408e83cb1cf1 0x201c03181471256 0x1dd603a87890f56) (w 0x3434809904711f1 0x1a6416289bd0a9e 0xb943008a1506c6 0x29646f985b905ce)))) (q (q (q (w 0x1d40d985430eea 0x24f44a0894b128e 0x246429985a50dce 0x1dd436085b891f3) (w 0x25044a381b30a86 0x174448c894f127a 0x7b42d284f911f2 0x23e627a89448eeb)) (q (w 0x23e2686c4f5125d 0xc423bac1ed0eea 0x13d426a854306ae 0xd5e47c892911d6) (w 0x4144641903317bd 0x160c11e8625013a 0x2f9c32c900c97bf 0x35fc80586f50276))) (q (q (w 0x65445a854317be 0x23ac49483571426 0x13e427a86e709aa 0x23e466986b50b06) (w 0x240c3ba8e190b96 0xd5e0f688cb03da 0x25c23bac64d0d15 0xd5c4a84bdf89e6)) (q (w 0x22044f641ed83da 0x69419343578db2 0x7f41224881834e 0x1af4440903e9ba3) (w 0x25c08981749cf3 0x5dc6fe80c89ecb 0x2d40c8417782ba 0x33a806c55f2017)))))) (q (q (q (q (q (w 0x2d40c8901788e2 0x188c1eb85a0a067 0x9441248672a07b 0x413e2ec8402a08f) (w 0xcd47e888f50bcd 0x2fd247ac1f70b4a 0x16c428508fa09e 0x75a7e6c5d91f9a)) (q (w 0x75e1158e2304c2 0xc8c0eb825b1e69 0x1ab40d485830e0e 0x23d427c8fcd0d4a) (w 0x1af426a85d9066a 0x150c8478bf503ee 0x35c4116509d83da 0x429e13e82449ae3))) (q (q (w 0x1ab40d48d77069e 0x13e41158fcd04ae 0x7dc2ec833511ea 0x6ac8478bf52157) (w 0x135484e836305ce 0x271c83c509d83da 0xc8c50f83870a9e 0x13e47e686ad032e)) (q (w 0x13542ec833511ea 0x2fd44f781f70d7a 0x1b9c84e87c7211e 0x366479a508f83da) (w 0x64c45b88f31eb2 0x179c7e686ad0646 0x176419a8a6909f2 0x423c4c388f3128a)))) (q (q (q (w 0x7b40fb86bd09aa 0x423e59d89188bcf 0x36642c045e78bce 0x22d409d81371e6a) (w 0x3f343568323032a 0x176482784f911ea 0x1af426a895111d6 0x2b9c497509d83ee)) (q (w 0x1cfc82745e78bce 0x21447ee8b38a15b 0x1c1483d86a90b7e 0x2222857c1f70d7a) (w 0x15ec3528583094a 0x31d2858cdff19fe 0x12943b4809f055a 0x64c45e90b11f12))) (q (q (w 0x11bc2e350afa15e 0x18a4419857b1906 0x1b6c7c88fdd1e6a 0x1c1483d87090d52) (w 0x18a66ff88fd0d7a 0x1b747c48fdd1f29 0x23f438286290d52 0x89c2528f888c53)) (q (w 0x13cc8154c83975a 0x254447e856d09aa 0x23f48574f95a15a 0x40ae8568dff0a6e) (w 0x37060fb86bd1b81 0x22241ec811309a5 0x370435286ab0b06 0x13cc815813b1ed2))))) (q (q (w 0x14dc4a884d51f2a 0x44c2ff4f95a15a 0x14dc3148f690a6e 0x40ae247866a8c53) (w 0xe8447e8c8314c9 0x2040634a658166 0x2cc5328f69012e 0x22f43b48383055a)) (w 0x17542e786290326 0x254447e81f71f2a 0x629a15a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,2435204416456364179460),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1008886589873487968),(19,130868728892618215167950853),(32,12101424440460527722503),(33,11601929382714432173636967946888428800647453024276),(34,103374078441400680801665031),(37,886453927976544622506294968343),(44,74357498236005667501695111),(49,10330568516986596392967),(55,34156139337704901708029969),(71,900812294652559497),(72,131953274978448),(86,95043005503163955443188048283771075556414247040761860),(92,837764099563708551),(95,77380661434362019234676898),(109,155037179535383),(110,1121523314164293729),(111,126033542186047456325828627),(115,9371909852130196578344),(116,12618144956902162448454),(118,100067639189659),(125,89767428043307229095829545),(126,122060555886739),(131,136349710721158),(132,6789217066326187851929),(141,14647012062339038109700),(143,115461875015701),(187,68007796524109008760537221),(189,1004423673317326988),(206,421971238626495623837783361260723659489286),(207,10847144907794660253702),(208,222108194734179),(209,9335137995816192188585),(221,10773348923201055662084),(230,8707908163811694452869),(232,810742502202318980),(233,1026919682631073957),(234,1026915284316102788),(235,586853704731351957705168593062),(244,262460819745340580137078677510),(245,1459221259950268420),(246,626467481986069718775355588628),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(260,1035927981732978822),(262,1072075721353374567144484126761),(269,616568497283720817802066059390),(273,17181941941),(275,8597119588787312271502),(285,37480611406062145702838309),(289,549710061984640713080221843590),(290,102266259734690),(293,7261835529744121302002566739337220),(295,628948804112603823305607364758),(297,609136019573626447386241253544),(311,11363649242107861958661),(313,311998672742776795077575876647),(316,77380587633869427754893521),(319,72543223797123918272233608),(324,596759340149382546285063635079),(341,277330607695589446404865884176),(350,1080987069898621072),(351,1071984270166769830),(363,837769598330101906),(367,11363464595622852853780),(390,9335097462319832735945),(392,23386858736341792494106765284979440998571859959970),(393,139654687866976),(396,76171182117838041390874757),(397,1387141674270367780),(398,1126035161940942995),(400,855785096552431766),(404,101167217877125),(412,6678482547142590365841),(414,1121498015665127448),(421,5192923330552536308345291024965794),(422,128150638163960843855085594),(425,1135011022027194523),(427,1153061709319733421),(430,1153058409375260853),(431,1108009767241474203),(432,1126004373065261234),(441,32038895677780574549164076),(442,11363649248705133256724),(456,1008906376451637273),(460,277331515939669825596911108140),(462,1148522920622260386),(474,9298185895992430764099),(477,138554573168781),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(484,37783433354953239219109968),(486,42540468506039465927846805389405028514),(487,13503584177088541343790),(488,77380587593332631719747760),(490,1040457421494231173),(495,1026932878649892996),(498,13208377720165357969481),(501,13208332681418627137543),(504,2924887),(509,1035945575865450695),(510,963883583378350214),(511,1035945575462789254),(513,1153058409375260841),(514,37783433354953239219011661),(521,8707894637619850805385),(522,140200014946457),(524,115465624213973144219402278),(525,8855504633851362640020),(526,16980050101),(527,2150158273491089243907087965470759),(531,15053020595190753755202),(533,923326993851793540),(535,932334193106534532),(537,1603340847750209572),(538,986377388634980484),(539,119860593524899),(547,129661279064764051601522700),(552,1153060606586691772),(559,1657386791655301168),(563,15237582624165011775561),(565,1842030525603495980),(566,126941269766614630185615374),(581,123314603042287727034376258),(582,11990861078954968186946),(584,9335174032860353331369),(588,71635828136344082803212324),(589,2271892347914856037619194541916176),(601,1148554810352246968),(602,1148557009912176828),(606,139104932995253),(620,1589839396126556220),(626,1013422079700615318),(628,122608969900183),(640,6443040792),(642,8560320698774472663204),(648,155037515333659),(649,126941712488478997090025498),(650,42208039780443431003314423551354912865),(665,626472924033573648307770015769),(677,1720444883154198590),(680,14093884496543895789647),(704,80273342496832),(706,15436906723),(712,13134568224770857803817),(727,1400676115538296870),(728,1661888742552027174),(732,1032519373351505834276999733268),(736,76473745654667421699965096),(738,13134545706772720951337),(745,1121496367135899673),(749,69823804916390844010201257),(755,5132021625728509873826402933088276),(762,195720251220004),(764,1135037413527748780),(765,631419243840446821342454792354),(766,846777897163571333),(767,77380587588826833874288788),(777,13429734148748914294828),(778,307042076661112988414421516332),(788,633901773195614498630279028761),(789,1135039063399366828),(790,1080994217999302828),(791,1135039063399170220),(792,1121500773102297238),(801,13503521126143398363182),(802,13503584176538181550126),(803,103915996954688),(808,631425893781198603771828601004),(814,633902378470275652120437309614),(815,1144046262788145326),(826,77078356138431724882682018),(830,9445881522746182525024),(833,77380144857964065217847501),(845,1927607717301207090),(863,7932955736241568268438),(875,11363649242107862130708),(882,1144052860663316666),(895,9335097462319832735908),(907,1603349094557589540),(908,9482775003198496850098),(917,1153061708313116862),(918,125355601207437),(924,9445818464106941358256),(935,1751936540138848260),(936,10920801280799883444249),(937,1769950938648330244),(938,1031424932129874068),(939,1787965337157812228),(940,15237433991081509568534),(941,124824616366432827151122451),(942,1823994134176776196),(943,1842008532686258180),(944,7748447747163028619411),(945,15385147558008749203476),(946,1396149973036736550),(947,31133308234815862091358230),(948,139100905914530),(949,1751958533056086060),(950,34156139261156903927382064),(951,945853788350218387),(953,3318029),(954,77380144830941916288123055),(955,1769972931565568044),(956,124826092160020613624643610),(958,3252501),(960,3318037),(961,3350805),(966,3514649),(967,3547417),(968,3219739),(969,3318043),(970,3350811),(973,3252517),(975,3350821),(977,3252519),(979,3350823),(982,13134536697924198768681),(983,1612349146651058246),(985,3547433),(986,126035017979635242799349786),(987,14352044320389790793794),(988,1783483730447679532),(989,14499618272979467206722),(990,1819512527466643500),(991,77075810226508334890238102),(992,14794766178158820032578),(996,15237506057473788264470),(997,3121461),(1000,3547445),(1001,2548009),(1003,3449143),(1006,3547447),(1007,14942340130748496445506),(1008,38387564200847579160395849),(1009,128452427041132916653998094),(1010,8412706204991721275573),(1011,14020088513049668362285),(1013,208915598762076),(1014,981897982156128310),(1017,2695489),(1020,3547457),(1021,3252549),(1023,12618036865012607426579),(1024,3318109),(1028,1481746407194722384),(1029,3481929),(1030,12101573059248230899720),(1032,124826092304153396034289690),(1033,15385134050510213890067),(1034,14610298737421724516418),(1035,1945622115810689074),(1036,684627416702812184),(1037,8523251547150365327510),(1038,15385039458423552778281),(1039,51177427936563469212387987540404125700),(1040,51177427936563469212387987541813526534),(1041,68915560935102388437680265),(1042,1499283),(1043,105015844151461),(1045,9371945888628964769934),(1047,1544804499565822014),(1049,136354073264332),(1050,1116993323170717828),(1053,12876304794493026664514),(1054,107605761626495690752827428),(1056,4612194980714644938793),(1059,1878069772278267964),(1061,3514721),(1062,8560329705973257527462),(1064,8560329705973257527465),(1066,9076626847213997441172),(1067,3449189),(1068,3481957),(1071,2941225),(1073,3449191),(1074,3481959),(1077,279805582297442758076450619465),(1081,14610325770565971460142),(1082,115759333124481663594061846),(1087,3481969),(1088,1107986675685154966),(1091,1860053722890649650),(1092,77380587633869427754893516),(1093,111225787599526599590420497),(1094,983027757818548728225922727940),(1095,100617462030469),(1096,8892375604550803497161),(1097,860283745827127432),(1098,140754468831420),(1100,8892267487367984693388),(1101,140754468946108),(1106,3137845),(1107,120960373129285),(1120,28317776298909169624835092882556359134184931999748),(1126,548888),(1127,633902378359595187678180262094),(1134,1040433780048076967),(1139,614087176374680818892150079636),(1140,9076883578782177681577),(1142,68916889132204192324452500),(1144,1076477972109123718),(1146,77682671429237805780639894),(1147,15385147566807594008612),(1148,16710893632),(1149,609136625549358436973267959942),(1152,1720444884026400827),(1163,11437553318590417354790),(1167,16710811712),(1173,12101573072442572177416),(1177,140201625510042),(1178,9408920441018511130678),(1183,2150190453584585897409895756611588),(1190,314473646016451012195346997273),(1195,60450460408816211336028227),(1197,84628017435285879810891796),(1198,71335183677961894706487477),(1200,136349240836228),(1201,208924121587772),(1206,936845491261546632),(1211,12282151059),(1217,21104030009139818081447655068085469228),(1233,92365486620697),(1235,115465624213973144219205694),(1236,14020097521898996146236),(1237,1148555359906676919),(1243,1157562001888608368),(1244,12618036868861838114889),(1245,9224412492627606724791),(1246,139105000063164),(1247,139105000063037),(1248,9076653869361651949718),(1249,846777897163497605),(1250,1720444885033271358),(1251,1720444882952806462),(1252,8301971695703124467847),(1253,3416421),(1254,3023205),(1255,3383639),(1256,2810185),(1257,1481735960290443286),(1258,31133308234815862963617800),(1259,3383607),(1260,3416445),(1261,3121505),(1262,3121495),(1263,1657456062096048176),(1264,1071984270166614182),(1265,14093884491596093481022),(1266,12655038443398636167190),(1267,124825391327875845084078121),(1268,1540282755446104086),(1269,1396149973036736534),(1270,1153061709319864540),(1271,3383679),(1272,3137917),(1273,103366240919692),(1274,3121521),(1275,37783433377478385121067088),(1276,101709120864280),(1277,1148557009912430812),(1278,1157564209166024768),(1279,1153060609405583580),(1280,1612349146651205702),(1281,16710697024),(1282,589888),(1283,16644251720),(1284,1253448),(1285,136899398795288),(1286,10201137176),(1287,589848),(1288,1391648023146627120),(1289,1157565308677881920),(1290,1157562001888608320),(1291,2271904730338006202848682145497134),(1292,1148557009912299708),(1293,1544788004811014224),(1294,101715093651496),(1295,141295700901952),(1296,13245226163519336554518),(1297,11400551742402673942569),(1298,1148519072331514006),(1299,1148519072331612310),(1300,3514711),(1301,1153060609605869629),(1302,115465033918161135642271766),(1303,314467903397401868480129982505),(1304,792725353370058887),(1305,40878608940755437874414784485063458950),(1306,14093884496543291547703),(1307,3137857),(1308,1992356458997280194564),(1309,1112492474403037332),(1310,633901471333153050184327233708),(1311,1157562009606127680),(1312,945863872684991332438596124734),(1313,1724940787072729168),(1314,3023207),(1315,136349710721076),(1316,9445872508951536042172),(1317,1607847196626649136),(1318,262470492037476332793191841836),(1319,103366442524819),(1320,2810165),(1321,1603336997244919844),(1322,1153060609606779061),(1323,9076843046387410083975),(1324,3416373),(1325,101716168220726),(1326,1153060609002676412),(1327,887312491557822598),(1328,8781695141206178586793),(1329,139100503318681),(1330,5030614529772750902225394216386705),(1331,120959433859220),(1332,1148557009912398008),(1333,9445854497302006636713),(1334,626470506182461410585037144232),(1335,3383655),(1336,2941285),(1337,1148517422460141730),(1338,1607841698397339686),(1339,38388006967750141026107440),(1340,38387564232372776082063408),(1341,70126220762169645747732615),(1342,1153060609606820021),(1343,122060488753294),(1344,115465033918152339079282710),(1345,7748194942241286616875219410231340),(1346,1715904446934171668),(1347,37782916823603376103587876),(1348,1391681012522254396),(1349,896315842521899142),(1350,38388007008281438160666684),(1351,38388006895667805359087654),(1352,2810167),(1353,2531625),(1354,279804976653788186214161260582),(1355,9371954918370892693659),(1356,76775054650753708889129102),(1357,1044961022799585444),(1358,1400688211777126460),(1359,37783433282875301464260644),(1360,1148553160883421371),(1361,10920927384338698674214),(1362,3449175),(1363,38387896287281850478157897),(1364,3449161),(1365,684626314707607576),(1366,9445881521099733065823),(1367,9445881522749001547998),(1368,3137847),(1369,38387896201690914952200230),(1370,11437553318590417379366),(1371,1153058409979240617),(1372,76171182117838041390874820),(1373,1711437685778513980),(1374,1040423327438913576),(1375,1139514621721690274),(1376,594278926303840326245927731336),(1377,1661854653530554376),(1378,1711498158918287420),(1379,3449129),(1380,3023145),(1381,1044961022799282309),(1382,1711436584052031547),(1383,9445818464106941382829),(1384,117654254436377),(1385,10920927384338228887560),(1386,633901471333153050184327495884),(1387,131948912320537),(1388,1121513968785481862),(1389,833265998501306502),(1390,1148555905367113890),(1391,14020088513050473668653),(1392,26297162157928486757777430),(1393,28412966809694825110355993),(1394,136901412061238),(1395,100062068129817),(1396,138546787393561),(1397,1540278906014556182),(1398,936832844864536709),(1399,14020088513050473963580),(1400,76473745654672370307825840),(1401,120958896734355),(1402,3514697),(1403,279803768023152502811975131141),(1404,24181209932205710035435528),(1405,279803768023161519357078847496),(1406,139646433239065),(1407,38388006967726499579748405),(1408,936845491127328910),(1409,140202632241302),(1410,12101392913613734617113),(1411,1265540635704983572),(1412,14020088513049064480837),(1413,846777897297813668),(1414,1711436584052031539),(1415,15237573608719084118071),(1416,120960977436820),(1417,99136086609449551411879961),(1418,1711498158918287452),(1419,1031425482020004013),(1420,1121496924677243028),(1421,12101573072442572193860),(1422,940942028867029695485570678852),(1423,103915996954786),(1424,104463672172686),(1425,1121499673590669445),(1426,1126021967399051474),(1427,140202498285778),(1428,1391626030229389320),(1429,2924873),(1430,89464680070542517336350758),(1431,63473212966837899587181743815665393708),(1432,828761849185280148),(1433,2695449),(1434,8228040575630760312968),(1435,1121499673590669476),(1436,1144046262788087982),(1437,1008905276939993113),(1438,314465182133603519358027825172),(1439,3481897),(1440,14508622630532926236950536),(1441,1616862093402554462),(1442,6937193211099269804917620864696407),(1443,70126036348710523744100389),(1444,32644723813277031559643172),(1445,9445881522749001547966),(1446,14020088513050473963612),(1447,136903023714438),(1448,14020088513050473570349),(1449,38388006967749042118574128),(1450,38387896273771052065603622),(1451,1121523316177813670),(1452,990895283725566097),(1453,1400652473018236948),(1454,136905304703072),(1455,138555176222816),(1456,42374274431835156068955234956596404246),(1457,1607853794636169276),(1458,9445881521099733999806),(1459,1062975421307985957),(1460,9076694401758298259591),(1461,1396163717401862163),(1462,32644723813290777401393160),(1463,990895283725705364),(1464,1396161518378606614),(1465,15237474527328594370598),(1466,34156213174254881468891184),(1467,8781695141208258961583),(1468,8781474434586324025489),(1469,34156213174254881468710950),(1470,4685981949314176983088),(1471,34156213174254881670037540),(1472,1612356293946564678),(1473,100617461989529),(1474,9076870067985174544455),(1475,846777897163571353),(1476,1139511872942538905),(1477,9076843046387409543207),(1478,1040432681274720431),(1479,13209409044479287418887),(1480,1153060608667295932),(1481,1603389776018030628),(1482,9335043388884110295188),(1483,9445872513900143747260),(1484,37783433377477284535599152),(1485,9445881518900173889726),(1486,5192928279894472839715865408880791),(1487,1022420481855627428),(1488,1477288985042165768),(1489,12101573059248096878609),(1490,1022418282630906004),(1491,38388006967749041380261936),(1492,8523224525002509566087),(1493,13208364209365737611302),(1494,8191178622027722571921),(1495,8449437547608159715461),(1496,9445881521099733713007),(1497,9076874545743393079471),(1498,633902378470018916152197423266),(1499,9076626847213997645974),(1500,314470925933311835585707646984),(1501,609126650177158998776142250116),(1502,8523251547150365376687),(1503,8523251547150365401238),(1504,13577375657532561612848),(1505,945860545741162898842087833651),(1506,999900284628361366),(1507,77380587498728999716487330),(1508,77078171616918101954863252),(1509,8892344050210917417096),(1510,990895283188695173),(1511,13208332683068834390054),(1512,1139540462862303355),(1513,1080961229026295973),(1514,8781650092566125265041),(1515,1121500773102297223),(1516,9445881518900173586611),(1517,9076870068535266418886),(1518,1720444885033402430),(1519,16644841544),(1520,77380661402821424854696098),(1521,1026918033095172228),(1522,13208332681418425950249),(1523,76473782494107423305220258),(1524,139104865722574),(1525,108203546837467422882717769),(1526,119860593524800),(1527,11437229051169969717255),(1528,792728651904958600),(1529,95119098388615),(1530,16643792921),(1531,115464222261428487545389103),(1532,74960337607122626161082516),(1533,30528992813381748808515604),(1534,1076487318427582614),(1535,1711436584052072507),(1536,77380661380308928101482672),(1537,13208364209366475923529),(1538,210015244607582),(1539,519972560299795235629690440237428496515116),(1540,1612345298225651719),(1541,120960709066900),(1542,1153060609606778989),(1543,12101424440460527869977),(1544,14020088513049668231213),(1545,114861087508179586625601596),(1546,12101501004952929615880),(1547,108312969494662),(1548,14021128846212858257453),(1549,5132034007245998791142273891713174),(1550,1333088032240345093),(1551,631425591586668718407550746814),(1552,1720444884026376251),(1553,1085481321462112396),(1554,1148557009375428796),(1555,2271899778577775274351287710793772),(1556,15053047628335000698926),(1557,14905446628855839596585),(1558,8892375605650314944687),(1559,1445725307562344510),(1560,9408947493957323702462),(1561,8782892482311230442413473466187784),(1562,9335115471767049961634),(1563,12101519016052702380037),(1564,13208364209366677250121),(1565,32644797613767974375989252),(1566,314470925933311835586848497672),(1567,936845489248256133),(1568,1085481319381696648),(1569,6510264345),(1570,1657456062096048208),(1571,1477290092405530632),(1572,74357719601440902302277839),(1573,8412697195593711812805),(1574,9408961006405741690977),(1575,2941239),(1576,4685896367176019271718),(1577,38387195225417763256680495),(1578,1148557009912430780),(1579,13577366650332836921392),(1580,8855446076609772716231),(1581,76472933903327293913350292),(1582,1130504673687797908),(1583,9445881518900173586555),(1584,68915708509054978114142356),(1585,8892267488467496321164),(1586,19647332235249081641205782),(1587,1711436585126035547),(1588,609136625549358428175966994566),(1589,1144052860663341242),(1590,1720444885033402462),(1591,5192928282312693481398185753854097),(1592,990904630581035153),(1593,1153061709319905485),(1594,936845491261546636),(1595,1085481871150817420),(1596,9445881521099734106287),(1597,9445881521099734130863),(1598,828761849185288354),(1599,792713258406576263),(1600,68916557090809215412502669),(1602,13134644785966536564809),(1603,11437445232199360462895),(1604,3456759802610970293228846808983953707041439748),(1605,761188611106349120),(1606,1477295590097887300),(1607,14462814868921438027822),(1608,1896059428487610436),(1609,9408961004756541432034),(1610,14020088513050138124341),(1611,10846928735012546469897),(1612,828762947890700311),(1613,77380661434355418943291554),(1614,9335178533710866424028),(1615,9445872513900143747292),(1616,68916040563960753706827924),(1617,963885232645791878),(1618,1540298698834763798),(1619,131404995559591),(1620,314470925933343354736255344681),(1621,936845491127328904),(1622,120960977502356),(1623,8892375604550803300525),(1624,1153058409375654072),(1625,1148554810352263352),(1626,1153058409979633848),(1627,9187550532977523703905),(1628,1085497268072390820),(1629,9445854497302611009720),(1630,12617996332616565071891),(1631,828746454143213701),(1632,1121526065091354820),(1633,911199133069738041490151178309),(1634,788221753742688392),(1635,9187519006128649724039),(1636,9335174032860353700024),(1637,77078356174451172697350306),(1638,9445818463003670863953),(1639,12618036868861838041110),(1640,101165338640520),(1641,1121527164602982497),(1642,1153058409308528824),(1643,14093884491595489370191),(1644,465523892125557326400555437718122614956036),(1645,33249260510085932839911446),(1646,9335174030110769250488),(1647,1544791303614152742),(1648,1148557009912316094),(1649,15385327720139007500380),(1650,314470925933311835585707712529),(1651,1035925232349929606),(1652,314470925933311839435676106760),(1653,1031425481885761669),(1654,1603340847884836900),(1655,12617964804669589348377),(1656,9224480049372071608498),(1657,4612194980714980483113),(1658,1139547611097522360),(1659,67),(1660,16710893635),(1661,103670074941846170930438166),(1662,9445881516150320775343),(1663,5152326320672602221560673210802326),(1664,1153061707238989974),(1665,9445818456959444811921),(1666,9335137992517187502225),(1667,1013423728363954326),(1668,9445881521099398504670),(1669,9445881516150522241214),(1670,136901412257846),(1671,1067452079008948356),(1672,77078097838972647616594086),(1673,1153061708313141438),(1674,1153061708514320574),(1675,1148557009711145135),(1676,2924853),(1677,6789163011584847675537),(1678,1873523836016951304),(1679,72846488539946319787458735),(1680,1148557009375518910),(1681,8560113501852780404871),(1682,1612420065151172678),(1683,14093884498192558989367),(1684,1544801748974714930),(1685,9335137996365948010660),(1686,71637304344289428509073540),(1687,215426352508498191853126098952),(1688,9408970018003512787175),(1689,115457101809195093984813111),(1690,1387141674270367764),(1691,140752589668560),(1692,1855516035382657060),(1693,9224493560170953719986),(1694,1040457421158686884),(1695,9408852908469007302810),(1696,990904630581084305),(1697,11437553318590417354774),(1698,11437553318590417379350),(1699,93696436884977388666396697),(1700,1135039063399170237),(1701,70126147164355531113824388),(1702,13577312605486631624745),(1703,887310293809905828),(1704,1085480221950484616),(1705,70126220762173494038659208),(1706,1148518522240155798),(1707,1153045214564941905),(1708,626472621802645733434897916076),(1709,1148557009375502556),(1710,9335174032860353724600),(1711,1148557009039925468),(1712,8523224525002509721750),(1713,12138453053091321929801),(1714,262474118076966323544475885574),(1715,98967322140813),(1716,1044961022799282325),(1717,103374594981762691779313686),(1718,9408924944619749523601),(1719,1013422626436186257),(1720,5152326322788259209273290939203720),(1721,633901773564598946092073427106),(1722,40047699464041621140919992578110488745),(1723,8523251547150365376678),(1724,1148550411634647238),(1725,15053034108739421585474),(1726,2576128490155799620174094440783916),(1727,71335183677961894102401192),(1728,596758434119240263244606505128),(1729,311992929976338370547801489474),(1730,7231862348606625349765),(1731,1040457421293019305),(1732,1646656),(1733,136901480063140),(1734,981897982155882520),(1735,99516138307731),(1736,15237433991081979469849),(1737,59152937974807478921969944492704645156),(1738,77380587633858430155210914),(1739,14020088513049064284205),(1740,8560068465856640852101),(1741,8449626711987856973988),(1742,16643702808),(1743,15385147558008279416877),(1744,131957436235919),(1745,945889557857517472536567668758),(1746,31133566520765789206003734),(1747,828762948495523990),(1748,828762948495548566),(1749,107602515458931721138618404),(1750,1603411766250586148),(1751,950360688592978068),(1752,9335097462319832539309),(1753,12618036865013211799574),(1754,1026932878649892999),(1755,4686022490505305563183),(1756,11474446838077608960055),(1757,9408961009155191931064),(1758,14093884498193632993367),(1759,1031445275041407124),(1760,574474002033391393988452622470),(1761,1148554810352263394),(1762,13134590742770001485897),(1763,2576121064631516120094526006411289),(1764,1121526065091354845),(1765,138003474841748),(1766,936844941103079560),(1767,39881505382391841198397373122368430121),(1768,8523233532201361793186),(1769,9335137996365679403184),(1770,255046176679795867854066466838),(1771,66498668616648501276983430),(1772,1396163716931960851),(1773,7424129475846127265390361259204661),(1774,45640750174646680762785830),(1775,140204377366732),(1776,9445872508950931685538),(1777,9408884439712303276198),(1778,1148555359436914863),(1779,940942028867029695485570416676),(1780,15033639008),(1781,7010555477762455486575),(1782,1139548160517742780),(1783,1153054010859307213),(1784,61146779970955291758093282631647019012),(1785,15385071001762416369684),(1786,38385793119740276307787798),(1787,1720444884026613847),(1788,2576128491667288936085707345477676),(1789,309521886228262374873621823536),(1790,1013429776952729733),(1791,140204712927415),(1792,124809335308436),(1793,16710811672),(1794,704536),(1795,136905304703000),(1796,1139547611097129129),(1797,252559716987521837668862312452),(1798,616566985904869154411413684248),(1799,71939646596753318401589398),(1800,628946084324734182053226406057),(1801,51177306242105847302383458256748167174),(1802,77380439978821254500040758),(1803,1148557009912447198),(1804,76473745654668521815572648),(1805,13577312605487772540976),(1806,136905774579814),(1807,1008926177124515936),(1808,262470492037476332790507159556),(1809,8560118009301034123397),(1810,1153060608667254963),(1811,130306893258900),(1812,124809201172684),(1813,32040076413534073967444034),(1814,12617996332616565514313),(1815,846777347407683748),(1816,119687567288493311217205314),(1817,1031424932129742981),(1818,77078245444448234050519202),(1819,990907379897245829),(1820,11437373172956055117849),(1821,9076870067985174806567),(1822,1071983720276615337),(1823,963883583378350217),(1824,1148550411634647206),(1825,10920927384338698674184),(1826,9076870068535266394247),(1827,11437445230550093045801),(1828,14093884498193834369086),(1829,309519165997544756919495245870),(1830,272377941692741541310297989142),(1831,12101528030949210136644),(1832,30527590802285351592599560),(1833,9445881521099197178046),(1834,15237433991081509568537),(1835,103367843486942513972305945),(1836,12101951365465422241817),(1837,13577366650333441073200),(1838,8449347457471455756421),(1839,1062975421308764293),(1840,12617996332616565317651),(1841,8539926918379562255679575762018345),(1842,115457101795693092269465647),(1843,9076653869361651949734),(1844,124826276812127629019258942),(1845,2150190453584401461496005454520324),(1846,10920801280799883427865),(1847,1387199398966370354),(1848,279808000370424893023302664236),(1849,15237506057474526601289),(1850,38387453493357689371549721),(1851,314474553079777614694311190581),(1852,1040432681274671254),(1853,108211478923908318638039113),(1854,38388006954235494054682697),(1855,106390158108042179981795401),(1856,108505778346419773397311553),(1857,309519165702432890982991708228),(1858,279807395833728110513388732462),(1859,38388006882169101775986713),(1860,1400652473018236964),(1861,11363649245956354228265),(1862,11437841561061196996633),(1863,810742502202318997),(1864,1387212592636117012),(1865,1387177408666705956),(1866,1396149973305188390),(1867,12618144960200965808201),(1868,10920927390935567114248),(1869,12101424440460393652249),(1870,17613609726801645310645872814238875652),(1871,11806425149670295044137),(1872,14647106653327127003140),(1873,15089828501747556081668),(1874,1711436585125765173),(1875,517249969098023311461261407400700556984364),(1876,119688342123810798424244268),(1877,14093884498193834369118),(1878,1657386792661942317),(1879,1328620168083259436),(1880,262474118076930293647676858374),(1881,14905541226988472623148),(1882,119989097627488584571437060),(1883,119687567144360528807575596),(1884,2435078315666797805572),(1885,12987016787982040137801),(1886,945856537129287827),(1887,77077507516117049700319382),(1888,9408924975959052632247),(1889,1711436585125814331),(1890,732949363068065805943653335046),(1891,1107989974287311011),(1892,74357498236005667501957255),(1893,13577884562641187070032),(1894,104466155225230),(1895,1333091880732368901),(1896,7305658334849832984711),(1897,970634455073768626038872539142),(1898,11363487112520941248532),(1899,123315119627687931564097602),(1900,10920963408737201324040),(1901,14093884491595489198127),(1902,7305658333200229924999),(1903,14610330271413866733609),(1904,1139536064882180192),(1905,1121498023382663192),(1906,1711436585126035507),(1907,77078245480477032680243350),(1908,9445881522747389509686),(1909,12617964804669589348371),(1910,12101455965657785245703),(1911,1085497268072390852),(1912,626467786025566765833172058181),(1913,1992356458997481521156),(1914,7464832944337904382840132212473897),(1915,855785096552456327),(1916,13577312604387119996969),(1917,14905446628856175190060),(1918,17614218290707897049534109230584750124),(1919,76473782543651419735949460),(1920,9408979013656687059092),(1921,1085494516071653521),(1922,9408979013656687059097),(1923,1085493419445690537),(1924,13577312605486631723077),(1925,1153061708514443439),(1926,140200551743650),(1927,14020088505352482988085),(1928,1387176309222187044),(1929,589385676195812714953657517110199597547526),(1930,14905446628856040955950),(1931,114859316620739711664037924),(1932,12617964804669790674951),(1933,4685981949314176983048),(1934,77078245453459833969107097),(1935,77380661411837422215798956),(1936,626473226597592430476897976465),(1937,1153061707239112815),(1938,1040457421158785193),(1939,626464157034160845534719443077),(1940,792729751416569992),(1941,1085469776657326242),(1942,95669055668379),(1943,9335043388883439091857),(1944,14315123785353289572356),(1945,1031427681043259561),(1946,105015642783906),(1947,1612420065151197254),(1948,140202699489344),(1949,7305698876042572267655),(1950,8621046651157975999391358970568708),(1951,77380587552798587014054061),(1952,9445881518899301171379),(1953,77380587633858429484122274),(1954,815235105438089240),(1955,1148541065248735328),(1956,11363649248705133297709),(1957,8523224525001905586323),(1958,13577312601638340788271),(1959,11363685274753373192237),(1960,10847144917140509089798),(1961,9408956501705730130095),(1962,9445818456959444811983),(1963,71632581495862568285667336),(1964,1008906931979452512),(1965,14093884496544566591535),(1966,72846525433434467273851046),(1967,9335137992517187502287),(1968,8191178623127905386646),(1969,13577375657532561301551),(1970,120958896709765),(1971,12101482989454908506180),(1972,136351724003460),(1973,616563963369094323334083297414),(1974,5152341178370962201361576002699430),(1975,12101573072442571792389),(1976,1121528813467394217),(1977,8855513642150263242906),(1978,12655038453846748413990),(1979,4706048928651060985213798170566822),(1980,1153058409308160169),(1981,9335097462319832473769),(1982,136349710737540),(1983,74357830281905344559308966),(1984,136354543149262),(1985,1117016417277452433),(1986,31133049957879182753316889),(1987,1116993323036450957),(1988,136354543165644),(1989,1139543211977179343),(1990,633901773896658352168423375068),(1991,9408979020254294057180),(1992,1130507972356915350),(1993,9335137994716478775460),(1995,9371945888629166096526),(1996,9408961000907847622825),(1997,623994323909329235073576566948),(1998,9076843046387410321519),(1999,7748489605220487460358430080843838),(2000,70126220762169095992148113),(2001,102266125434927),(2002,6936804533563708219540),(2003,828761848916811924),(2004,1002799137054100239357063610372),(2005,1026919682631049351),(2006,123709890871443),(2007,1657386792527716400),(2008,1148555360443424943),(2009,1148554259522642124),(2010,815249950523097250),(2011,4990069519723467428909853051265186),(2012,5132071149981424160061994871103650),(2013,596757223496108491664774152325),(2014,1261083213888143380),(2015,1044962118283944007),(2016,9445872513898734010530),(2017,38387453520385335926317078),(2018,2150158273491163044391430960373764),(2019,136349106053145),(2020,136349844816004),(2021,17614096576439607659686152916426702852),(2022,616563963369094323335022846103),(2023,636378257774015576790543966358),(2024,77682892871240829436764310),(2025,521329202811625022260982595623845955256326),(2026,69823915520293541906776200),(2027,9298240007367076315284),(2028,9150670551779823460556),(2029,314474552489432276284576596023),(2030,1040432131183337622),(2031,990895833481429140),(2032,1153058409173934249),(2033,74355727132375418844422291),(2034,120960977109132),(2035,1044936280432255139),(2036,77380661434357070828372130),(2037,12101392913613734584325),(2038,626473226892744839257891913916),(2039,6247705145133200958469876819853316),(2040,837766848812695697),(2041,2576128482901765028581510140182532),(2042,4990062091780815740251610734182534),(2043,1153061709319823535),(2044,1569464772939185633890903163445762402473098694480827138054),(2045,596757225156310956348273868950),(2046,77380587624830883626475607),(2047,77380439942792452984569952),(2048,26297162171439285639913479),(2049,40878588658345834222172338505426288662),(2050,4848067889464883355353859535077400),(2051,963883583378350223),(2052,122060489080982),(2053,999912929481638033),(2054,1013423728363749521),(2055,9445881522749001294014),(2056,1121523316176773159),(2057,49183728018801218013165088064927760390),(2058,851279296895164548),(2059,8228180198764080906376),(2060,1337603177880895510),(2061,8560320698774204096645),(2062,631419546256495266526410383522),(2063,626473226597592430477972045996),(2064,76473819477679111768170593),(2065,89767428002753391838396436),(2066,42540427923886377474907663915743109282),(2067,1148522920018280610),(2068,1085481871150817416),(2069,13577312605488510771273),(2070,76473708756675123958104212),(2071,11363433067675876753413),(2072,9445881522749135487159),(2073,7637807827212045525128),(2074,1044962114592628775),(2075,10921224648302719737864),(2076,314467903397401870129397424169),(2077,5132071149981424160061995609325730),(2078,1139536614974398628),(2079,8523224525002107011222),(2080,2150098845719558045365482201071620),(2081,144290691023950803611259243151416832868356),(2082,15348082927576656674823),(2083,1657386790648389669),(2084,1153060609606852813),(2085,616563356175674532110252384280),(2086,3434487641629721544671164237118217041263886342),(2087,1153058409308151977),(2088,345767763420896643920314686362408560550062),(2089,8302016714654820188293),(2090,1153060608667254907),(2091,13171484234765509861417),(2092,9445872502354197463202),(2093,9408884439714383716527),(2094,348491518001401011551831040429040289054756),(2095,11363464594523139973161),(2096,15680241428790008881193),(2097,38385793119740276307787796),(2098,9150274191577006022788),(2099,735374770456954323109096529940),(2100,9187519006128850985095),(2101,1148554809681158351),(2102,9445746397716005118097),(2103,9445849982156702089420),(2104,15089945617330784911409),(2105,76471347307691621823561876),(2106,72241841081616431777702022),(2107,1022421581367271574),(2108,8377209640308586640280944152076370),(2109,1153060608063275196),(2110,631419546256306113692793381026),(2111,51177306242107358681032419525148164102),(2112,17047298174),(2113,15034032224),(2114,6510149697),(2115,97866602414227),(2116,136900472733736),(2117,17047494782),(2118,13422559304),(2119,123157382332441),(2120,77380587593332080285859985),(2121,51177428023221085793878941840464576518),(2122,1157564209100103776),(2123,16644644960),(2124,1148557009844887648),(2125,16107044960),(2126,571983915489817452592306323481),(2127,136904499298400),(2128,15301640288),(2129,11275075624),(2130,9408979025202297667746),(2131,860289795288826018),(2132,136899398991896),(2133,636376444348316108254476574884),(2134,9335174024612942373033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742937,get4 s2742937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0898c5b1b81 0x37348284c8383ee 0xcac80685770d5a 0x2fcc03d8f35175a) (w 0x1af44bb8c8312c2 0x1cd429b88fd03ee 0x64c45e84d50e82 0xff415f4c83a15a)) (q (w 0x10a46e6865f1f2b 0x160c383862d0af2 0x37046cc80810d4a 0x22f4641813b1ed2) (w 0x7dc26a84f30326 0x42b43a087350a6e 0x25442798c82a0a3 0x37343b44c83a15a))) (q (q (w 0x320c7b480810af2 0x23f48288193117a 0x3e8a641d0ad12a2 0x5d478a815b0146) (w 0x64089875d02e2 0x2eb42bb82269f47 0x89e5f980af207e 0x1c1c0518f351f21)) (q (w 0x15de089841b02ea 0x25dc2bb822712c1 0x14dc85688fd03ee 0x64c45e85cf0e82) (w 0xd46e54227a15a 0x44c20d81750e0e 0x89c7b485778a6e 0x89e85685cf0e82)))) (q (q (q (w 0x23f43b4838314c9 0x25441138193117a 0x44c7934227a15a 0x22f41138f690102) (w 0x254429b8c830326 0x24da113c629215a 0x7b42f3822709ea 0x160c0e38aca844f)) (q (w 0xafc4f08b448bcf 0x271c38683870c66 0x1af42a790790d22 0x2142314c9ef139e) (w 0x354a1e1c3c3077e 0xf0c18a8f35037e 0x38f24bbc13b026e 0x5942694a659c22))) (q (q (w 0xa34272818908a6 0x1abc4f08e2510a2 0x1da479a8fdd0d5a 0x59629b81f70706) (w 0x378415c84ad0ee9 0x25c0bb44e58e82 0xf1c247844682ef 0x1b4c28944478c0a)) (q (w 0x181481545138972 0x294a302cdf7084e 0x1b4e0dc826f0796 0x223425c8dc51029) (w 0x11241ef477589be 0xb1c7ad904094a7 0xb9c17283ad0d26 0x1cd42b083cc968b))))) (q (q (q (q (w 0xd821e6c6d90d72 0x1da41d986f5070e 0xb6c14e9059048a 0x6ec2ce8fa10582) (w 0x2d143cc81ab1fde 0x3dec2c3820b0e9e 0x54c28942db8b06 0x20043ef8df90a56)) (q (w 0x19cc78a848f0f26 0xec438386011ec6 0x1b9c1b1836b06ca 0xe74169832a82a7) (w 0x144e16282e28763 0xe1c2e386ad1aed 0x28b44e383e10c66 0x273c4f784df09c6))) (q (q (w 0x2e1426e452b8d7a 0x1bd638989c70c66 0x4dc45980811031 0xc8c0cc89770276) (w 0x23547e688cb0d5a 0x413c85684f911ea 0x7dc47085d91dc6 0x89c46488c30d7a)) (q (w 0x382a0f6c4d503da 0x40d451642278976 0x18b23ccce570eb2 0x91461a815b1a82) (w 0x2bca400c2b3055a 0x2d164b08af38206 0x15dc400822903f2 0xb8c17283630356)))) (q (q (q (w 0x173c47e8345117a 0x8a629b85d90baa 0x20044b080d305b5 0x3d94117823303f2) (w 0xb8c17283630356 0x14dc27289ad134a 0xd1445e84f511fa 0x1fbc458822909ea)) (q (w 0x1f544eb87dd14b2 0xb0c17f8cf71a8a 0x7b4091814700c2 0xb6e27a89508453) (w 0x19403580710452 0x8a60f68123028e 0x1e1c4eb8d4505b5 0x8a60f681230452))) (q (q (w 0x20042c18f6d16ad 0x176435a822d055a 0x13960fc822d0572 0x6ac7b28af3002e) (w 0x23cc17182e506c6 0x22dc52c85430bb2 0x35140cb87d5130e 0x51c030870b0586)) (q (w 0x13942c048018246 0xd8c0d58f6515e6 0x176447582e305ca 0xe5411344e58a86) (w 0x273c6c8875909be 0x1392113c12319ee 0x22d42a782270f8e 0x16944008951128a)))))) (q (q (q (q (q (w 0x18438582c30416 0x1ac0388123028e 0x1396091814700ca 0x153c72b8fbf1459) (w 0x7644a889450bb2 0x273c4f783091a8a 0x8a4272878713ae 0x8a60f682c30246)) (q (w 0xf3647e83cd1369 0x4292272c53709ea 0x261c479898b0a86 0x65c4c34b85832e) (w 0x2e162728b849907 0x3a4425a4d418452 0x338480785631c3e 0x65c6a9c98b0e62))) (q (q (w 0x150c05f4d918d6a 0x255436c88eb017f 0x1b9c1148d41143e 0x2f7c27f908c8453) (w 0x64c0cb82291002 0x320a27fcb8503da 0x1e1c4eb8d4509ca 0x20060f6812309fe)) (q (w 0x20025c2d08112e5 0x35141c384e51b22 0x1e1c52c89d71c72 0xb0c09184ff0f12) (w 0x27bc3cc44e583da 0x13fe2a78123139e 0x8a611484e51409 0x423a272c8791889)))) (q (q (q (w 0x2006492879989ea 0x256c5ef42298452 0x311648887db0f1a 0x311429b8d450799) (w 0x31164a88c830246 0x38e46a283871aa5 0x1e243c38a5913ae 0x259a6a0c2c30246)) (q (w 0x35044ad8d5389f2 0x13d40cb86b51212 0x350611481ed188a 0xf845ab86d7128d) (w 0x202c1848b1303b2 0x1e1c3c58a5913ae 0xb0c091895b0f12 0x240c4a2894f140a))) (q (q (w 0x311467a84f51a82 0x8a40f682ff0682 0x102c0038ef08453 0x16fc1f0847907fa) (w 0x25f42c185cb16ae 0x2002622c4010d6a 0x153c51a42298452 0x200636586d911ca)) (q (w 0x35061b5829d20c5 0x3a26c8c22911c1 0x382c1f0826f14a2 0x49c0ec8275057e) (w 0x16946a28ab516d6 0x18cc1c782c319ee 0x226e1b1889a94a3 0x29443ea8a5905c6))))) (q (q (q (q (w 0x1c4c3198cd311ae 0x153c1618801138e 0x20062ec820b071e 0x408465b8bfd0cbd) (w 0x9ac382870920f6 0x9bc1718e0b06c6 0x35c26e2ccf70b4a 0x295c1728ff90356)) (q (w 0x334c5ab8f6b08f2 0x13546e288d70b06 0x1c2c35a82ff19ee 0x176410584f90a9e) (w 0xb0c1c78b6b0fa2 0x7646a281270232 0x200445887dd156a 0x2b2400c5431196))) (q (q (w 0x77c03689d716d6 0x418c59682190f8e 0x2df483381b30dae 0x237c2e582a111ae) (w 0x23141a08cf50d92 0x33dc27c88d11002 0x1ad416188db05fe 0x364427a88d50a9e)) (q (w 0x8a4465838f118e 0x4943ae480183da 0x28a41378da3024e 0x29443ea87db14b2) (w 0x412c6a087bd11ae 0x271c38986d50c7a 0xb0c46d8cf7146a 0x1764105838f0a9e)))) (q (q (q (w 0x235c1378df094a3 0x33dc2d284930a2a 0x49c50788df11aa 0x351455a8b6b0232) (w 0x22b43ee87d110fe 0xbfc26a8a511162 0xe3c46a870b0586 0x294610588df1196)) (q (w 0x1b5c74290610f99 0x350423588d70916 0x1b5431e904b0c76 0x33dc51a854b0e26) (w 0x122e1c782c311b6 0x1b5c08c851511ad 0x22c43ee87d11a8a 0x237c52888c50916))) (q (q (w 0x135446588010e7a 0x1c2c46382c305fe 0x364427a88d50a9e 0x3f020f6c22903da) (w 0x230c05f448b8a86 0x239428ac7310db2 0x7b61148d9103da 0x11bc2588dfd07bd)) (q (w 0x19642e342298892 0x6940f98de08a97 0x1a943658f9e9003 0x38fc15f4a518d3a) (w 0x1a0433c822d1a83 0x1a062ea857b1ebe 0x312c0078f2b1ba5 0x170c269864b07fa))))))) (q (q (q (q (q (q (w 0x1a9c36e86db0b7e 0x175429b869d0d4a 0x312c23985c69ae3 0xe0c224822911ba) (w 0xff2114c5ff0af6 0x3d747af86811f56 0x134a340c5d50af6 0x1a9435386db0452)) (q (w 0x15ec2ff827906f6 0x24b435e82298a6e 0x441fe4d9189e6 0x179c7b481649b8b) (w 0x37c649b88fd0b9e 0x361c6e0805b19fd 0x371267fc5cf0b06 0xf5c2e185bf08f2))) (q (q (w 0x1b7436d84d311ba 0x173c2c1869d0d4e 0x13cc67f892c9b83 0x10446514d919b22) (w 0x3fec700868b0276 0xe0c61682af0c9a 0x1754812834b1bc2 0x10462a181f70d7a)) (q (w 0x3e34279869d0451 0xf647b442298a6e 0x14dc47e8f891836 0x1be426989370d52) (w 0x306e1c185370d4e 0x1abc0c0832b126d 0x134c0bd816f0d42 0x1c04444845308b2)))) (q (q (q (w 0xe0c1bd88dd1836 0x3c429b82290bfe 0x37046f887048453 0x14dc2c18f3f0802) (w 0x7b407882290b9e 0x13cc6e0437b89aa 0x13a40b248dd8a6e 0x173c49688ef1b0e)) (q (w 0x1c14385837b1b22 0x173c2c18f3f11ba 0x14dc11484f309aa 0x35c20b2c1ed01e2) (w 0x10443f6422989e6 0x3e2c340855b086e 0x1c0430e87050706 0x13cc26a85370452))) (q (q (w 0x14dc0b288010346 0x5964c381ed01e2 0x1da413c86a91719 0x24dc47e85ff0af6) (w 0x8f46ac42298a6e 0x8a449b88fd20b2 0x9e62a3853701e2 0x27821bdc1b31079)) (q (w 0x2e342bd8e250cfe 0x23f46f081fd0c9a 0x7b42a38279126e 0xb8213cc5370692) (w 0x40b41b181fd1786 0x27bc114855f0bfe 0x8643d587a914b2 0x1af403a82a10366))))) (q (q (q (q (w 0x25c44d689111326 0x3c4279893712a2 0x541de42298a6e 0xf741eb84370022) (w 0x8f429b8d588823 0x8a449b88fd20b2 0x541e084d28453 0x10dc008800b1896)) (q (w 0x19fe0fe8de089d3 0x3e2c356813b1fe9 0x8f435e8b8d1cf2 0x3784279864d03fa) (w 0x14dc26a893711fa 0x7b41a482790452 0x18a20b2c165130e 0xabc0eb422983ee))) (q (q (w 0x5965fa816483af 0x380213cc1a50cfd 0xf1c7e5467f878a 0x372a340c40f081a) (w 0x29c6f687ed87be 0x2e542bb841b02ea 0x4dc1e145778ed2 0xedc1dc84dc9003)) (q (w 0x223423288728773 0xc8241ec4e3145a 0x1dd44a3487380b6 0x3da40ae905291bb) (w 0x2cc1568bad031e 0x15d41d0823d11fa 0x14dc07885771f8e 0x15d467f48ef91fa)))) (q (q (q (w 0x13cc38584d511de 0x1d2c0f6893712a2 0x170a477c1650e16 0x1ab44f0813b20ea) (w 0x1af40fe8b8d178a 0x80409d805e9787 0xef404783f70176 0x134c051809d0822)) (q (w 0x1a9c36d817515e6 0x17e5f38769172a 0x4ec26983dd0779 0x2e345e286af05aa) (w 0x2f0c2bb405f80be 0x13542ba805f0bde 0x13cc47e853701e2 0x1d2c4778349126e))) (q (q (w 0x17e0f681650e16 0x17a05dc1b31d89 0x141a02fc165212a 0x2fd402f416589aa) (w 0x134c2478e5880bf 0x223425b84b9102a 0x355c340457589be 0x23be2a385530aaa)) (q (w 0x7aa5f3c7531da5 0x10042834c1b8ffa 0x328e0a181ec9897 0x28b426f8277138d) (w 0x17c492483d907a 0x1b6c2608b2480bf 0x1e540aa4cff8a86 0x109c1b286d50f6a)))))) (q (q (q (q (q (w 0x3d24135848f1bf2 0x26944c985770d02 0x29642a189ad11fa 0x15de2aa855312e2) (w 0x2e540a98e6f1f41 0x160c2e78f7b14a2 0x26941618cf70aee 0x29643eb854311fa)) (q (w 0x1f6443f880b0faa 0x35143ee88b10aaa 0x25c40918193117a 0x1844c3838f135a) (w 0x151c67f8f831b9a 0x22f44c38f2f03e6 0x2a0447e85430326 0x28a41c7898709e6))) (q (q (w 0x35143ee88b10fb6 0x28a44588da30246 0x25446a287db0fba 0x77c82141538246) (w 0x2cfc16e81450422 0x351415087d91bea 0x26944a889ad1222 0x33dc09180f102a6)) (q (w 0x75a0a9c0f301ea 0x68c6f08d7303e6 0x368a0d1c5d50e82 0x3f6483741d78246) (w 0xd8c3828a5d0db6 0x29b44c981b305c2 0x261c3a081a31222 0x296451488b103ae)))) (q (q (q (w 0x35143ea87db0fba 0x54c47e89510a86 0xd1449281230586 0x17e02f82ff03da) (w 0x54e0d981ad1181 0x1d64113804d1cad 0x68e2a78123139e 0x38046bb802f12ed)) (q (w 0x4ec27c8f6b0d5a 0x23d419a81f71eb2 0x135449788f30806 0x2b9a108c5d909ea) (w 0x8462ec82110452 0x89e2ec88f50805 0x26f2108c0f10421 0x163c30081ab2156))) (q (q (w 0x380485083c50b16 0x3f34352857d0b06 0x24bc201822709f2 0x42721a2c5d909ea) (w 0x2b9c02f8335032e 0x13541088853068a 0x84602f81ed01e2 0x11bc1ef8007169d)) (q (w 0x187430b8af11c02 0x8421a2c2af1efe 0x2bac17042118a86 0x9ac3af8f1507d2) (w 0x123c79784270fbe 0x154c0c98681116e 0x29644e58af50eea 0x3c6c10c87ab0f62))))) (q (q (q (q (w 0x25f44b381b300ea 0x26044ac85cb0bae 0x364a2bbc2a111e6 0x272c1708697058a) (w 0x9ac10c87ab14b2 0x17fc79781b306c6 0x64c18888b72142 0x1d415088f312b2)) (q (w 0x2f0a188c98512ce 0xc4445b8f2f0d8a 0x150c47984d50326 0x155427c80f109ea) (w 0x15dc38585470aa6 0x3cc27a89850a86 0x2a52188c0f101ea 0x160c0ec90a1075a))) (q (q (w 0x18cc1f085bd057e 0x137c51684e3138e 0x1ad42bb831113d2 0x26142a180f301ea) (w 0x27bc4e780f109ea 0x7640d98c448623 0x15de48487510432 0x15dc2ebc4f92119)) (q (w 0xc443d48805028a 0x251448482a11946 0x135427a892f130a 0xc46108805f03da) (w 0x1c041f083c51ead 0x40ec15f857d1c02 0x9e411e864d185a 0x1d42a18de12142)))) (q (q (q (w 0x354c85188f31c32 0x1cf42e884f50682 0x1ad4078831119ea 0xc4610881ed00be) (w 0x150c2ba8b2b0ee9 0x65c4a78941128e 0x301407a80f11346 0x27bc5168465076e)) (q (w 0x13e44e7854f09c6 0x153c516863319a6 0x50c1dbc9ef139e 0x1e8405d81ea88cb) (w 0x11043a787530ffa 0x2c4c4958e7f07d2 0x210c40287a900ea 0x24f44a78903140a))) (q (q (w 0x3cc07a85a5032e 0x84402f81ed08ca 0x65c29940bb8622 0x17c18880bb0cc2) (w 0x25f41f08b568177 0x8464c08681081a 0x123c3338c211499 0x154c4c0829d0422)) (q (w 0x2bcc7d442118aaa 0x26041b18f151eca 0x37d40a282108623 0x3cbc13581f30622) (w 0x3d40788193116e 0x150c4798cf701e6 0x22c454087d91016 0x35143ed8a290fba)))))))) (q (q (q (q (q (q (q (w 0x354c0918945071e 0x2cfc40585768423 0x1d46a282a10fb2 0x48c26a89451212) (w 0x7b402f80bb0422 0x17c27a89851aa6 0xf8c5ab88dc8423 0x33dc0918e5707c2)) (q (w 0x1022188c94b0a9e 0xfc1f48f6b0cfe 0x20c43ee83091c16 0x3cbc13581f30622) (w 0x5140cb88eb116a 0x13542498e7f0a42 0x201467b812301e2 0x210c0ca840110a6))) (q (q (w 0x2b5c2d2820b0346 0x68e16180f301ea 0x351467d8ab11501 0x2812188c54f071e) (w 0x68e09183110346 0xe4c0ce8edf0431 0x1d5c41889e50fba 0x2c4c78d83e90aea)) (q (w 0x150c3d4880500ea 0x252c4a783b71206 0x33dc07980f501e2 0x68c09183110a9e) (w 0x273c4f7883c833b 0xc440ce8a048347 0x48c0f6805f0422 0x7cc1a2419d8176)))) (q (q (q (w 0x174435a8d730696 0x150c6f0864d09f2 0xd161a082118e7a 0xd2e27a8cf511e6) (w 0xc441a088eb0421 0x3c40ce8cf50696 0x48c17f81ed00be 0xf1458240bb8176)) (q (w 0x2ec3cc805e833b 0x2ee2a183cc80bf 0x3d94790809f0fd9 0x54a108c54302ea) (w 0x261a0a9ccf70586 0x2fa05dc05f0176 0x2e3479740bf8db2 0x2ee5fa80ba8697))) (q (q (w 0xede27a8afd1315 0x262a02fc05f0176 0xd1467a43cd832e 0x11960cb88ea868b) (w 0x385a299c8f3017d 0x119405f45758ad2 0x17c27a87310a66 0xbc064405f8176)) (q (w 0x12e426f4035806a 0x233475c40bb8aa6 0x19c43068ea888cb 0x205476f848f0ce6) (w 0x15de00d84648a67 0x2382306c4bb1cc1 0x14841a5466780be 0x1ab40cc8e7f1166))))) (q (q (q (q (w 0x8a44658fcd1086 0x13542ec8ee3044e 0x13d446a84011186 0x12457d422985fe) (w 0xd2e1f4806709c6 0x119477984bb09bd 0x1f5e0118af68f33 0x153c4e7834b0f31)) (q (w 0x1d723f6c2a10fae 0xb847598067058e 0x6cc30383b30432 0x412c10888d706c6) (w 0x6646a68ef91166 0x1fbc3d487c710f2 0x3c415087d70fda 0x124c20088db119a))) (q (q (w 0x8a446288cb11be 0x237c07884f511aa 0x199c47288c705fe 0x3a2108c05f03da) (w 0x271c38981d91f7e 0x275c4e789ef122e 0x103a114c38f0a9e 0x201423280230036)) (q (w 0xc4409380d50452 0x124c47285d91196 0xb0c46f84f511aa 0x354232401b9192) (w 0xc443eb812701ab 0x2314465840f8542 0x13d446a88e50036 0x7b410888c911be)))) (q (q (q (w 0x283c333805f118e 0x214c5c9401b80be 0x30b4314857d1c02 0x6cc2a18de104f2) (w 0x38244628e1911ae 0x13d446a88c3118e 0x1cf447281ed01e2 0x199c00d805f0ba2)) (q (w 0x199c461801b068a 0x6e02f81ed01e2 0x6a0f6c41111ad 0x6e02f86670a2a) (w 0x84676a904d1679 0x3d2a13cc4f7130d 0x3221a2c333025a 0x49c5f74515815e))) (q (q (w 0x1c4e2198e8a8ccf 0x207441ec0f1114d 0x11ac61448a78b72 0x237630b8cb89183) (w 0x3a2a47aca9305cd 0x17246c049179422 0x1a8435783229423 0x12dc34a8daa94a3)) (q (w 0x62454b819094db 0x25c2540c0b32066 0x1ac2038c8bd00e2 0x6a421b8a978982) (w 0xd4435841a7834e 0x2c00882450782 0x158c2c28437002a 0x1b646708d211a2a)))))) (q (q (q (q (q (w 0x1942558c6b31a2e 0x36540d384310ad2 0x356c1ab87051562 0x1acc68b8c730db2) (w 0x15d63278574834f 0xb5a0d3c543034d 0x38e35884d301c6 0xb5e36c83a71b29)) (q (w 0x1ecc3e88c1d0dad 0x6cc61d8ced10ba 0x3a2328c1e10586 0x1f444e78e8b0d32) (w 0x3772558c85d10a6 0x2b9e191832503b2 0xb0c3288a2b1d15 0x389424c87049457))) (q (q (w 0x12661958f910582 0x2bc65e7885f15a5 0x25cc16181231ba9 0x235a57bc93b11ca) (w 0x24c44b489951b8e 0x2bf6266859a9263 0x327a595c61719ba 0x192c26684110db6)) (q (w 0x2cf630b8cd31982 0x2b8418486950b5d 0x151c34c8b608b5f 0xf9c0f087670b5e) (w 0x3e1434c85ae8ecf 0x2cae34f8b2a95c3 0xf142c84b619992 0x2e4e353860109a6)))) (q (q (q (w 0x1a9c34b8dad1939 0x272c29b88a71d16 0x2e4c3824bc38366 0x3c45e183631722) (w 0x2e464e585370b72 0xb9a5c9c1191f21 0x31cc33e4bc39a32 0x25fc16b8d2097df)) (q (w 0x18045f7892f0ca2 0x194648e88f313da 0x2e422acc5591a11 0x7845e74b9194b2) (w 0x30162b48f0a97df 0x30860da83cb0b1d 0x120a614c7dd1d19 0x18cc73d4c3b87fe))) (q (q (w 0x2b860918ae0988b 0xf9c5704ca383c2 0xfdc2e34cb983c2 0x3882664c65903fe) (w 0xe1c7914ce18972 0x32e44b84d198f92 0x2d6e5ad8e389a43 0x24244798ccb0ca1)) (q (w 0xa446664651956e 0x218410c8c0f1872 0x1be445387ab100e 0xf9c0d9807506c6) (w 0x3fdc5e346f98d4e 0x1d9c4bf8e51123a 0x13f446a80750246 0xd8c1ab897d11e6))))) (q (q (q (q (w 0x261448482a1096a 0x29644e587128ecf 0x1d40d982190f56 0x13f466588d5123a) (w 0x24241508767125e 0x18044c2897d11e6 0x1d9e25a836313da 0x257255bcb0712b5)) (q (w 0x337452485c10d4a 0x17062ee8617193e 0xf024aec4fd1195 0x1a646d94437886e) (w 0x2c1e15c82309493 0x409a511ca231455 0x1c4a5e3cd15180a 0x1c144f683630c02))) (q (q (w 0x33b2382c6d90366 0x3c46e547138c02 0x912665c5b90e02 0x18342324ccd8562) (w 0xaee12b82ba99bb 0x1f8655386910fc1 0x134a553c2830b7d 0x1a9c6064d57821e)) (q (w 0xdee4e588a706f6 0x3c02453c1fb1db9 0x5d2606c543022a 0x53a640c7e51902) (w 0xf2c4954d5980f2 0x150c77f4d7180da 0x18dc1f68a009ae7 0x248e49a89229b03)))) (q (q (q (w 0x239a49ac2b11a3d 0x239e2a181150702 0x190e38682770c85 0x17ea68fc74f0ff9) (w 0xac45404d9183fa 0x368e00883c09b27 0x11926d5c6351bed 0xf8c3ba4dad8042)) (q (w 0x37067b784648eeb 0x265a6e2c1251d69 0x3b2a6e3c5f31872 0x323a6eec5f10be6) (w 0x30e45e787bb04ea 0x7c0f542759b8e 0x38c2647c40d080e 0x3baa6f6cc8f0ff6))) (q (q (w 0x1dc3b887530976 0x2e3c203840d003e 0x1d7a03bc8cd07ce 0x3fa23b8c0f501e6) (w 0x135c2d54b8f8e66 0x11242cd44d78d2a 0x38262578df1889a 0x28e2708c3e71609)) (q (w 0xf9c0ce4e178976 0x2fac3828954833b 0x1c164a789471232 0xcaa593c4c1164d) (w 0x3d247f94e198276 0x27a626f89e90976 0x32f271fc06b186d 0xfbc3e44cbd8976))))))) (q (q (q (q (q (q (w 0x278c6014e518242 0x278e31a8a6f13de 0xff272cc2c520fd 0x39862de85bf00ba) (w 0x9a3bac77509c5 0x80470c4027836a 0xcb435e8e669c33 0x73c72f4e6783ee)) (q (w 0x39be39e89509cbf 0x254273dc7e1129d 0x39ec4a04e8589fa 0x27f473dc54f1292) (w 0x39bc3738a1f12a2 0x249e81c892693fb 0x26d43e886d91455 0x24945f7903910d2))) (q (q (w 0x25c44c989111336 0xe3c5114a2b930e 0x25a4482891b12e6 0x13f45154a2392d6) (w 0x2cb44d64e8d9d0a 0x26d443487330f66 0x249481c8bef03c2 0x25c44c989111336)) (q (w 0x1f8448a4e91930e 0x242448580e7121e 0x217c596490b89aa 0x7844ca89b717de) (w 0x25f407d8b2c922b 0x78448a90391b9e 0x86403680ac81f7 0x49c0928b7d20c6)))) (q (q (q (w 0xc4420782a12046 0x26642a781b3071e 0x25fc4cb898d133e 0x2472056c8cd01f6) (w 0x242c0568921124e 0x153c1c78ca8815b 0x241448d897312de 0x2b407dc96b12ce)) (q (w 0x3a3474887310e7a 0x2b674281410dce 0x4172207cc732061 0x26b4150854305ae) (w 0x266c0d988fd081e 0xe1c5c942d79222 0x39a444d84e303b2 0x214c55889cf16e6))) (q (q (w 0x385a482cffd07ce 0x21844dc84e31812 0x150c1f38ccb1052 0x308467683c50c02) (w 0x26d448289158b1e 0x24dc0a08ffd05ae 0x24444cd81b30afe 0x241682b8cec85af)) (q (w 0x229e0988079114d 0x25841ec807f0079 0x6241fd8167114e 0x2cc1d38fb103a6) (w 0xc7447e87690706 0x42c35d85850db2 0x3c746ef8d730262 0x1ccc0cc88bd0216))))) (q (q (q (q (w 0x385a0e9c4d50db2 0x26e42718c0900da 0x29bc73483ab0432 0x214c55887b3139e) (w 0x153c1f381b310ba 0xb1c0f184648b0b 0x219474582e7179e 0x20c441689bf0fa2)) (q (w 0x29b426980e90d4e 0xf1430085430216 0x16142c78c2119da 0xf9c16b81d3136a) (w 0x249449b857f0366 0x25c44c989111336 0x2b427e8141130e 0x1c5c51a40ad9d0a))) (q (q (w 0x1f1c3e689ef10b2 0x252465c88ca83a7 0xb5e05689031282 0x231c48d8cb911fd) (w 0x14fc38248a79242 0x3ce43e889cb14de 0x3ba44078807100a 0x69c465894f1626)) (q (w 0x240c4fe80ad12a2 0x25144a483e705ae 0x272c3898cca8e0b 0x138c4ea8829078a) (w 0x37841d084990232 0x153c57881d90a86 0x15fc0d986b700ea 0x23ac49488cb12aa)))) (q (q (q (w 0x1f82389c3e7128e 0x25544a788ff8a9e 0x27f405681650e26 0x251438282d71206) (w 0xb5e48c89411292 0x17aa382ccb912cd 0xbfc1a08a69034e 0x17ae16b80ad1456)) (q (w 0x24c2389c1971189 0xbfc0f0903915ee 0x247609183109237 0x1c4c48d899f11b2) (w 0x242465c88d49237 0x253248dc91b12fe 0x23444b98a230d96 0x17ac48d896b12ce))) (q (q (w 0x3ea2f5c0ad05ae 0x3a44398873d1236 0x229c05682d70bd6 0x103c49b40fb815a) (w 0x65c470440f834e 0x18042a189ec8bd7 0x237c0d98493120a 0x229e389819711ae)) (q (w 0x229c48dc19711b1 0x3ec05682d7081e 0x19443b38888881f 0x25f44c3892f0a86) (w 0x3ec16b86d9081e 0x19463b587c2881f 0x6cc2a785851229 0x65c46b88e50afe)))))) (q (q (q (q (q (w 0x237a2c2c7131236 0x1c02389c8e511fe 0xa3c61f86f90cf2 0x22dc05982b11eca) (w 0xe8424c8f590326 0x6cc2bf88f31bc2 0x2bc40ec89870d6e 0x86224cc0750a86)) (q (w 0xa8433ccbeb10be 0x1d424c86f9a136 0x262c49788d50366 0x16144bf897d1212) (w 0x3ec05682d7081e 0x1cc439e871281f7 0xb5c0cb840f91c2 0xb5c48d80fb015a))) (q (q (w 0x1be44c54499815a 0x6cc03a87310e7a 0x25f4484898711aa 0xb5c07d849912fe) (w 0x65c46840fb815a 0xb5c07d89670933 0x2cec46340fb815a 0x2b416b80fb0b0b)) (q (w 0xa7c0398d1c815b 0x264c45e81b31722 0x13d447040fb8e82 0x1be605684f705af) (w 0x2de2380c4f51221 0x30e46f082910c66 0x1eac43081d90432 0x6cc5c88af101f6)))) (q (q (q (w 0x23f44c9893712a2 0x1c0403a8cb909ea 0x1be405685370e82 0x308407988ee81f7) (w 0x219c4e585b915ea 0x26d45f587e110c2 0x257c03a85371bfe 0x15fc65c8937134a)) (q (w 0x1c0427a8993135a 0x6cc03a86788e27 0x24444d689b50542 0x1cfc39a89fd1326) (w 0x2b437c80fb0e26 0x3ec27a899a81f7 0x13d44b840fb815a 0x3ee05680fb0cf3))) (q (q (w 0x2b407d84f51249 0x3ee27e88c4815b 0x1a6426b8c4f060d 0x1be611180ac89af) (w 0x28bc49b8a630a0d 0x1ccc4c38911136a 0xf9c05684d50e7a 0x3be2389c6f913fa)) (q (w 0x21e410984070b12 0x219c53787b315ea 0xf9c0f08bef10d2 0x17aa2c4c9370542) (w 0x1d2c2498589082a 0x261c4c98911135a 0x1c4c37c89fd015a 0x103e20788d48b13))))) (q (q (q (q (w 0x65c49783310839 0x242c27e840f1946 0x27f438985890e62 0x2b605683e70df2) (w 0x27f4207c4fd1235 0x2b44cd897f0df2 0x253467d8ca4815b 0x25022c4c54f0246)) (q (w 0x13f424c45eb832e 0x25c44b386f913fa 0x13dc47040ad815a 0x1c3c1b18bd08933) (w 0x181c3ef8eb30766 0x37dc24784890c02 0x21e44568d4d0cda 0x21a453788650ff2))) (q (q (w 0x26d4150863517d6 0x24444cd8951135a 0x257c4d289711326 0x1be439f87410e6a) (w 0x377a056c0ad0a6e 0x1be636c8d0918e6 0x3e8c2748cc912c1 0x42c6f08a5d15e6)) (q (w 0x1a7435286db0a86 0x26944af83631136 0x150c82a44e991fa 0x74c4f78601146a) (w 0x49427482e10f8e 0x264c1618311024e 0x1f441bd41d38a9e 0x22f21bdc8311052)))) (q (q (q (w 0x74c49b81992122 0x23f44a886f9136a 0x24940d980ad0036 0x74e11189111326) (w 0x8a2021c7ed0085 0x10e2d280430586 0x35c41c78ef313d1 0x1f1c40283b30422)) (q (w 0xdec1a580430fde 0x42c49285ff06c6 0x257c2a785430446 0x26b41508993134a) (w 0x23f405f40438282 0x846111801a817f 0x254405f89b50086 0x2b40e985ef1222))) (q (q (w 0x26d2021c971130e 0x1c2c3a540bf981a 0x137a05fc0bf03a7 0x151c4e7885914da) (w 0x37943e387cd0606 0x1da448b82e1152a 0xa840d98d7306c6 0xb0c08585430db2)) (q (w 0x26b44c988fd126e 0x7f44f08fdc8453 0x4c46b987690cae 0x26d4114810b0db2) (w 0x6c49281d3143e 0x2b437385ef017e 0x2fe021891111fa 0x150c0858f031e5d))))))))) (q (q (q (q (q (q (q (q (w 0x22f416c801b11fa 0x27c1ef41d38332 0x130c0ac84d302de 0x53c03f807912c2) (w 0xc4408c85430216 0x22f40e989370686 0x2b416c801b0332 0x4541c08c8083a7)) (q (w 0x26d40e989250a86 0x10c05f87331cde 0x13f41084043930e 0xe1c6bb40bf815a) (w 0x2fe05f804283a7 0x6c108c6c50839 0x2fc27e80ad0453 0x2fe27a80438086))) (q (q (w 0x2fc05688e70035 0x1c42021c04309ee 0xb82056c6d50726 0x1e840dc877706ca) (w 0x49c7a4819f1c16 0x1f443b28b6b060e 0x377205fc2c30fba 0x3852181c9a10926)) (q (w 0xd2e2ec83351fa2 0x165413086750c59 0x2ed459b8c55096a 0x192c5ed436586ba) (w 0x13a639e8b3c86f7 0x6cc5008a710be9 0xa845ba45ff8be6 0xb2472586ec8c5b)))) (q (q (q (w 0x1be60ed8e9c8ceb 0x192c2738b6907f9 0x1c4e2df85c3064e 0x3d437c811b0611) (w 0x2d5208dc2c301e6 0x80a39fc39503ca 0x1d9e2df85bd00ba 0xd8634e86a306c1)) (q (w 0x25ea1d4c28b0751 0x13b44bd47c389ea 0x2b4c13682188fdb 0x2a242fc1b300ea) (w 0xc60b981710062 0x160c2e381a51ba1 0x22262988b268153 0x384a44dc4e707fd))) (q (q (w 0x2b82453c60b0c06 0xcaa1f7c1e707de 0x37e2463c2cd1ed2 0x3192473c36f06ce) (w 0x172c2de48ef9df6 0x22aa485c6b50b06 0x18d45a988a91cc6 0x2456301857f1d56)) (q (w 0x246e6bc805d1c81 0x3ee2490c37120bd 0x33743cc49278baa 0x73c5d28aca8f33) (w 0x253629184269263 0x26361c786cd1bf5 0x167a4cac363170d 0xa2c70749978b96))))) (q (q (q (q (w 0x206e11e81fd1036 0x268636886cf1c95 0x19aa2d8c5b11c35 0x2ab427149b79ce2) (w 0x3cd24f4c9cf0f92 0x38fa4f6ce23056a 0x2d6a4fec86715ea 0x2141e14a1f8586)) (q (w 0xccc0fb822f1a46 0x1c2c1a54345868a 0x17e434343c3849e 0x28ae2ee8d4a9447) (w 0x28be7238c4f17dd 0xeca51ac4fd11f9 0x1cc432e4a5d86da 0x28d4461465d8d66))) (q (q (w 0x69400788fa94db 0x11047b348fb8352 0x2a562228e2a94e3 0x1682556c53902e9) (w 0x1ccc5cb4ab18c46 0x188c20d4af78db2 0x106e2a28c250e0e 0x18d47248c990f91)) (q (w 0x65c536454593de 0x2cb61f184e2964f 0x2582328c651054d 0x2c9c4754b3b89de) (w 0x2cf62918c66964f 0x29644e5843304dd 0x3cf43e641b98372 0x23ca137c2c30f8e)))) (q (q (q (w 0x244b08b2709ea 0x1da2219c00f0026 0x2c9e71287091fba 0x197a5a9c6090dd5) (w 0xa1e2e185bd050e 0x1f7443288b10831 0x2740b644198fb2 0xdc40db8f1096ab)) (q (w 0x13d470f4b5b96a2 0x20640cb8bec96d3 0x10d4215842f09fa 0x10ac2178b690866) (w 0x2dba217c433086a 0x10d671385a104ba 0x25825b4c6351805 0x7dc2f7442f885e))) (q (q (w 0x13825b7c5c70b7a 0x147400a4b758d22 0x2e1e2c183f50d62 0x2fe42cf85c91a91) (w 0x1d541ee81cf1cbe 0x13047f647558b06 0xbbc5f484d30d4e 0xd7a5c8c01b05e6)) (q (w 0x2e425cbcd8f0986 0x91405486590822 0x1af447e86dd0db6 0x195429b874a976b) (w 0x16545c887070e06 0x171c2e185c90b2e 0x2ed418e89610402 0xbbc0e581cf0b06)))))) (q (q (q (q (q (w 0x165e0e283470d7a 0x1c0e47e8f35118d 0x231e0e789610402 0x1b7c54b4b918d7a) (w 0x7440168420952f 0x2ae42cd8261089a 0x3acc76d87bc8843 0x1d4e0798752976b)) (q (w 0x29644ec8b0d1d15 0x29644ec8f16961b 0xede1db88e497a3 0x29ea583c5e5160d) (w 0x13f41db4a7b80f6 0x25ca5edc9b5076f 0x2d224b9c99f1972 0x2ada4cfc1e10afe))) (q (q (w 0x65c4724ab78586 0x1504620800a9693 0x11d40634be98a62 0x18642cd447581a2) (w 0x5d2612c5dd181b 0xa841094c4f84ba 0x7841f385ae98ab 0x32661508a5c98cb)) (q (w 0x2bba651c4fd1369 0x1f4444f82e10d26 0x180c676885d10b2 0x16602c8c689953) (w 0x33262a085310015 0x1be2665c5831099 0xd4c0ba4cdd86d2 0x10ec0f5435382de)))) (q (q (q (w 0x265e2c1899699f7 0x15fc2e281e114e9 0x29d41e5826e94eb 0x3382137c2c31d16) (w 0x9ec76e4a758976 0x33860578a991502 0x160c70e821b1215 0x300639d8c008437)) (q (w 0x273c72a8b8b09c5 0x13f42c24b8b8246 0x10646b5458589ea 0xf4220cc1e11eea) (w 0x2ce470743d1894e 0x339240dc4e71036 0x13642b942a5854a 0x1acc5cd8cb689b3))) (q (q (w 0x347616486f89737 0xdce1c9839506e5 0x63a43ac8751389 0xa6c3394d2382ba) (w 0x35ae1f18e569a97 0x373e2a7812310e9 0xc844f0813b11e1 0x37635b80dd0646)) (q (w 0x16f42df805d15b5 0x23c60ad816c80bb 0x2b6e20886191ddd 0x374603580650ead) (w 0x37ee6bc891b07f9 0xdca705cf730e5d 0xe3c3874373871e 0x385e052845a9c2b))))) (q (q (q (q (w 0x1452321c6430e21 0x1ccc639471180f2 0x26e4750881498e7 0x2c9270ec54f0c7e) (w 0x14c47f24b258a62 0x392605780cc9c8f 0x116a605c3dd1815 0x2aba72ac4110c32)) (q (w 0x1b643948d950516 0x272c4ec8c12955f 0x180c335887b1827 0x398e145865e9b2b) (w 0x244e489833f11c5 0x155475984450fbd 0x31b438786ed0dde 0x1f444f788a31bee))) (q (q (w 0x1d4a737c6cd0f8e 0x95c853475381ea 0x7647ce4e8d869e 0x9d2748c2170cda) (w 0x11bc51142758b4a 0xabc4748d750852 0x13bc65b86ad18fa 0x1ad419d84f90bca)) (q (w 0x12e46048e1c9447 0x163c4dc84e30796 0x272c5528863190a 0x15fc2a788a91156) (w 0x3faa2c7ce7d07ce 0x12425c8e1d0796 0x26e461c84e3190a 0x153c1f3858f179e)))) (q (q (q (w 0x2aa455288a91396 0x371c2bf88ab10c6 0x218c46685a5141e 0x1a54025458f9156) (w 0x29bc4e784e309ba 0xf6404d845a8097 0x1af41f98ec88137 0xbdc18b876090c7)) (q (w 0xa2c1954761859a 0x1af40fe8b771813 0x5444883fc96ef 0xcac23c8b390272) (w 0x1b8c006884d0b7e 0x130c3588add06b6 0x4c35e8583059a 0x1d82448c23f0482))) (q (q (w 0xd7c1aa8891020a 0x160c35e84c30d62 0x41417d4761859a 0x72c2ce82651123) (w 0xb342c181fd048a 0x398a6e3c7610026 0xbcc390859d0c36 0xcac19386b1048a)) (q (w 0xb3407080e516ee 0x213423c87610026 0x1af42c18dc70b7e 0x167413282fa81c3) (w 0x1b6c00a40e58396 0x31ac6eb42f3861a 0x3ac1fe86b105e6 0x91482d8b770272))))))) (q (q (q (q (q (q (w 0x16fc23c80e101ca 0x4c3b08dc7109a 0xb342c186bd001a 0x1044606801081c3) (w 0xcac1ad86b10982 0xb342dd83fd00b6 0x160c6168caf048a 0x3ae32586bd0866)) (q (w 0xbce10081cf12c1 0xc362cf8acb0779 0xc3433b835d05e5 0x38407585c30402) (w 0x166c35e84330b06 0x170c100830d182e 0x10cc070858301d6 0x73c18640eb8d7a))) (q (q (w 0x16fc2de8201077e 0x1af421980e10b06 0xc340e7842e85e7 0x394265859e861b) (w 0x1c841ce86b10396 0x16c5bb832b1672 0x160c1868201109a 0x1af421980e1059a)) (q (w 0xd744b040e585e6 0x406c1e9859b0cee 0xbcc07280eb10c6 0xc32072c0e10b06) (w 0x386219858301c2 0x38435e83f91d91 0x1b92070c58301ca 0xd6c3138623073a)))) (q (q (q (w 0xf6c55840e5885a 0x1682075c1cf0016 0x3f8c5dd42f39a92 0xd6e1668e33065e) (w 0xbce177838105e5 0xf4e0ae855b0315 0x16c265c137077d 0x73c0e58f350656)) (q (w 0x172c4d645bb859a 0xbca390c0e10b92 0x10a409b83bf07ba 0xc8c195805b07fa) (w 0x173416685830742 0x172421985b50d7a 0x1d5426542f381c2 0xbc402d83fd0852))) (q (q (w 0x173416683230656 0x16d435e835b0b96 0x38421982f3157e 0xecc3f9840a85e3) (w 0x2384488897100ea 0x1d8415089108ec3 0x72c13285a1078a 0xbc41c3834f048a)) (q (w 0x17342c1836305e6 0xd6c1f085cf0b96 0x38421985b50d7a 0x1af42dd42f18e42) (w 0xbce07084330b6a 0xbcc1adc11505f5 0x1682178c2cd05e2 0xbc44a842f38b76))))) (q (q (q (q (w 0x2a178c0e10b96 0x302c72f851908ae 0xf5c07282f28a33 0x4e46c786bf170e) (w 0x2a2c3588519077e 0xbc41fc83f5097e 0xb342c186bd0b6a 0x1b92072c0e10866)) (q (w 0xf5c269853f0ace 0x52178c51d097e 0x13ac28e82f10aca 0x39409c8d8f172e) (w 0x160c16684bf0d62 0x115c6a441398d7a 0x73c72f82fb0dee 0x1c7c73142f19816))) (q (q (w 0x13ac2e386bf08fa 0x4f635e813d0402 0x4e2178c11705e1 0x4f41788b3b020a) (w 0x160c35e84bf0d62 0x39407085c9059a 0x72c1bf82fa8273 0x2a40fe8c08827b)) (q (w 0x10cc16686bd048a 0xdf417d42f181ca 0x2e5c17882f38396 0x160c35e8105059a) (w 0x9145d980a8877f 0x4dc1df43f586aa 0x1b94218865e877f 0xbce16682f288af)))) (q (q (q (w 0x91481e86591065 0x1b7409e85970152 0xb342c186bd0db6 0x25ec19780e50866) (w 0x146607085cb0272 0x1b9421687550e05 0x2a412285b30cae 0x172c07284330d7a)) (q (w 0x231c17d451d81c2 0x1464179851d06aa 0xefc07085cb065e 0x1af42c182cd0d62) (w 0x2cc41fa82f685e7 0x160c35e86b105e6 0xbce0728433059a 0x1134283817b1a6d))) (q (q (w 0x1d146a483bb0a82 0x3ac81e8da286ab 0x10cc17785a106aa 0x1c1a075c4c10822) (w 0x4ec1e043558a7e 0xcbc07582fb039e 0x91432b8bb30cb2 0x160c35e80a905e2)) (q (w 0x10cc2e585cd059a 0x4e407280e10b92 0xbea054c2f3077e 0x172c1668b9106ee) (w 0x3ae05483bf01c2 0x366a179c6bd1c31 0xe7417943f58396 0xfd407545198cbe)))))) (q (q (q (q (q (w 0x1462075c58307ae 0x146621982cd0482 0x171c28c813b05e1 0x3ac08b842b0402) (w 0x3842e484330d7a 0xfd421483bf01ca 0x398a075c58307ae 0xd6a178c011152e)) (q (w 0xb3420e8597157e 0x4e44bd843301ca 0x261a09cc0e10b96 0x4e43a281971a6e) (w 0xbc423e865508e6 0x1724166828b12a2 0x1af410085c701d6 0x3842e580e50b06))) (q (q (w 0x172c47082cd05e6 0x4d45d440e581c2 0x39616680e5065e 0xbec31283790151) (w 0x38cc0e78e5f0eaa 0x3ac072842f022e 0x3842e582cd0b06 0x44421740a9877e)) (q (w 0x127c06540e18202 0xe947a040cb816a 0x14d422d85791aaa 0x1c8c1a4832081cb) (w 0x39428384bf09d6 0x171c2e185cd16ae 0x16846b382010d7a 0x3966c380a90b06)))) (q (q (q (w 0xaf2075c5410021 0x13dc075845b1da2 0x10442d08d6701ca 0x17346c380110152) (w 0x8042c186bd0b86 0xbca072c42f0276 0x189c122839d05a6 0x1af42e3865701ca)) (q (w 0x10bc00882010b06 0x10442cd40e58866 0x91209cc62701d7 0x34f482d81c10762) (w 0x289215ec6bd0b9e 0x2a420882bd0692 0x10cc27a820100b6 0x330215ec42f01ca))) (q (q (w 0x89c20889971a1e 0xfe405482bd0a0e 0x10bc072805b07e6 0x1af41fb8d1081cb) (w 0x34b44cb42bd8402 0x172c2c1841101d6 0x116422a8cc085e3 0xde6169882686b7)) (q (w 0xec6214842d0ad5 0xefe35286e12039 0x356210dc5cb0435 0x3d4418443f3825e) (w 0x349439743f5860e 0x1bb21fcc6cb0d1e 0x9361b783b3049a 0x118430983cb080d))))) (q (q (q (q (w 0x11562f987df08ce 0x115423080410ead 0x137425c84bb149a 0x37e44378c6d09c6) (w 0x273c3de846b0f72 0x9dc636404193de 0x56c0c74277938a 0x11862e785e688ab)) (q (w 0x226a25fc5611e8d 0x169410d44eb80b6 0x146608b89308437 0x2c921bdc5c906f5) (w 0x2bfc73b451d8982 0xd9639883648acb 0x249a1e1c2ff0785 0x44c72e45678d3a))) (q (q (w 0x165e2f988c08af3 0x3f0a125c2c30495 0x1b6420d45b38c7e 0x16d61dc888c8837) (w 0x2dba2ddc23d1ae9 0x45464045cd8d7a 0x1afe35e87128bcf 0xd4a1dcc3b90ee9)) (q (w 0xd4a37bcd67189e 0x10ba381c3bb1c4e 0x15621eac2d507aa 0x15ea2acc73b0dbe) (w 0x16fa389c52d0ab6 0x1ae43528add04f6 0x4402b8a7e8e43 0x2c217475587fa)))) (q (q (q (w 0x1dd60ae81590ec3 0x21dc21385530c85 0x142c37747f39dae 0x188422d486f8d9e) (w 0x97401e4621814e 0x112c224835302ea 0x19cc124858c84bb 0x227c43f889d10ae)) (q (w 0xe040ba42498d2a 0x1b345a6488d8a7a 0x25d4382897e9137 0xf74277899709f2) (w 0xfdc1bd4705839e 0x1ad42c18c250022 0x137c2318efc86f7 0x275c4e78cef1c72))) (q (q (w 0x93437c44638246 0xb2c16486930602 0x231e2568c629183 0xc2a493c44116a5) (w 0x33dc1c783071182 0x24c6700859e9183 0x1ab41698f070489 0x103467d840a94ff)) (q (w 0x2a5e2b190089517 0x3932558cb33028d 0xc2a26bc38f09ae 0x92a3e9c7510fa6) (w 0x1f5452c86d701ea 0xc243ec8865167e 0x2bfe09d8ba88497 0xa1a592cd1f1515)))))))) (q (q (q (q (q (q (w 0x14b428f4b3387fa 0x1aa43924b3b82ba 0x2dbe2a0816e96a7 0x176e0fb85db0d7d) (w 0x106235fc3fd18d1 0x382a20cc1230a9e 0x2e6a5bbc6df02ba 0x1ca25c3c7370c92)) (q (w 0xa3a5c8c6df0ac6 0x17240ff82bf00ae 0x36fc6eb8e8e972f 0x302e27e89b29813) (w 0x88c10884f30e95 0xd8c0d58a86981b 0x2a1e30182f705f2 0x17e2013c095004d))) (q (q (w 0x9da04ac26708b2 0x161449242678a9e 0x7742d645859232 0x32f471045ad8c72) (w 0x1cac3658547124e 0x292c64249198e4e 0x3052492c603091e 0x38ec10a492787c6)) (q (w 0x6d661081b50afa 0xc1a525c54f1d0d 0x2bae4eb89cf15d6 0x6ac5ab8c47132d) (w 0x2b1c10b8e6d03b2 0x94a60ac0751552 0x22c470a4bb39766 0x313e15b8ccc988f)))) (q (q (q (w 0x1a5c34c8a2117c9 0x1a444234a2198ca 0x305443e4847908a 0x124c66986331a9a) (w 0x139c6c34be58542 0xd2e38582ff0696 0xd1244cc09d1131 0x7321a2c5cf0382)) (q (w 0x96c209808b005e 0xd141158fd50566 0x173c02d907d0382 0x30da045c1f71b0e) (w 0xf840da41cd80da 0x26ea0dac1cd00da 0x1d3212dc24515ba 0x18cc70d43458db2))) (q (q (w 0x15cc21f86ea8827 0x71c2f6443f8a4a 0x1daa4ddc59b0b42 0x182c6a54c37871a) (w 0x318e29287ba8c17 0x2c22634c55d1ea9 0xf2c2c54b098882 0x160c2e48cae98d7)) (q (w 0x1ae436f87289903 0xb241c987b4997b 0x273c1dc46d58daa 0x35a417e4ccd9396) (w 0x59c63b4b9f973e 0x3b020b3c0b3031e 0xe3475b4cfb8c92 0x1e6c3c080f716d6))))) (q (q (q (q (w 0x1e0601081bb0f3a 0x1e6e24f89c9019d 0x235a3cec5311621 0x15a40c749c989fa) (w 0xa5c6134b119e1a 0x335c6be4d0f949a 0x2b6c5f64cd7938e 0x35840458a649a23)) (q (w 0x3472045c1f71aee 0x163c4e24a658596 0x347e2d48e569a3b 0x34960898103085d) (w 0x2a32696c3c50b89 0x7841254a8d8d9a 0x34f6324821a8497 0x2cea125c2c30495))) (q (q (w 0xda469a4b3b8ab6 0x35a601087989ab3 0x16125b8c7dd16e1 0xb1c409488f911e) (w 0x14402783209027 0x35de3f483969aeb 0x5a6c7cc0b11c5 0x14944c14105820a)) (q (w 0x35de3bb8d769307 0x172c2c18f9b132d 0x23226d1c1d11b37 0x24a46dfc4fd032e) (w 0x1a2a6ebcd0d1b8f 0x16c0c84df980ba 0x124c661892a9c17 0x172c2c18cb70c66)))) (q (q (q (w 0x38660cb88e29987 0x38622edca7f0bb5 0x3f9c2ed4a7f89fa 0x30b419a8fe10cf6) (w 0x331a2edc5830b96 0x1bda33dc20110e6 0x14842cd859d09a2 0x276464a86ef0c02)) (q (w 0x23943668dbd1152 0x21ce2c2836d09fa 0x176c0cb8e199c06 0x370c2e58cb70c66) (w 0x38760548a7f0b06 0x384a483cbe5120d 0x32425f2c2e301e6 0x353455c887d078a))) (q (q (w 0x23140728493085a 0x13f47038a0f1c32 0x160c65b86330152 0xfdc0068e1d0b96) (w 0x1d22006ccc707c2 0x4b466a83250e3a 0x32dc2b686b5066e 0x324616a85cb0b06)) (q (w 0x41ac709c2f11b19 0x234c18e88730dbe 0x1ad4006842f1922 0x160c65b86330152) (w 0x238a006ce1d0b96 0x3f34113487389fa 0x89c0068872844f 0xbc400a400d8b06)))))) (q (q (q (q (q (w 0xc7422b86df20d6 0x8fc11e85830d6a 0x32f2178c0a91b46 0xe9451285630d8a) (w 0x16c59c80e51923 0x10bc1008cc707ee 0x5046d1823d05e2 0x32dc0548227001a)) (q (w 0x3670e85cb0b06 0x32317c62f1afd 0x2aaa006c4ef09f2 0x2f4c06884fd032e) (w 0x13bc1fe85c303fa 0x38244cb81c7005a 0x1ad4214835b07b6 0x38742b685cb0b06))) (q (q (w 0x12ba1edc00d000e 0xf6c18c4aab88e6 0x3470e85cb0b06 0xd2c40d400d89f2) (w 0xcd40fb8d87044e 0x25921a5c5cb0b06 0x234c4bc834b120e 0x13bc054800d0036)) (q (w 0x13a46eb84fd09f2 0x912006cdd7001a 0x5d40b8809d06be 0xf6e7b28a2b09a2) (w 0xf6c1b18ac51421 0x27640ca8531116a 0x13bc4a18dbd1152 0x130447586330d6a)))) (q (q (q (w 0x172c65b864b1a22 0x255427489530d9a 0x13f446585831b86 0x32dc2ed80a9185a) (w 0x375c00685cb0b06 0x854564866a87b7 0x7646608b470c02 0xff42c085c307ba)) (q (w 0x1c54362831d0cf6 0x172c2c186b50e3a 0x41ac31980a90b0a 0x34403788b489d3) (w 0x2d1c1ad8bd30c02 0xc64565802d01d6 0x34ec2c084c1098e 0xc3c704905b063a))) (q (q (w 0x1ad483583fd0b86 0x161403a84e919aa 0x124c1a589030152 0x253c2b684f91282) (w 0x1be2e58583196e 0x2b7436f813917d9 0x39402d8c908273 0x1bc0038201198e)) (q (w 0x41ac82d8139063a 0x6c26a84330d6a 0x172c2c180a90282 0x2aa443f8cc280df) (w 0x2552072c8ab115a 0x1d40728dbd00de 0x13e44a0834b1206 0x172c2c18cb70c66))))) (q (q (q (w 0x50400d8953129e 0x375c48f895d0152 0x2cca006c3db001a 0x9840e88429000e) (w 0x1ad466089971572 0x1d22037c5cb0b06 0x3252072c9750036 0x8fc372431d8d26)) (q (w 0x10c4263862f1a76 0x13e45a7806f0852 0x3ffc18785cb0b06 0x161c2d284f50e92) (w 0x16fc10085bd0152 0xf6e2c186b50b96 0x64c20b827f116d 0xeec229844d00de))) (w 0x2ce411e8d7f0c5e 0x1be4a285cb0b06 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,2435204416456364179460),(5,119860593524869),(6,1121523316176986166),(8,119860593524871),(10,119860593524883),(11,1008886589873487968),(13,1139537711398584407),(19,589413590693635770808459619814562303377413),(24,8117486230121823289488),(26,936857034120347781),(32,309073252423276170384538187657179788771233073170071596),(33,1139536063473451095),(34,103374078441400680801665031),(37,1022627332297918447693611843624),(44,609136625549358428175966994583),(46,609138438975003871658649239729),(47,9335092931777203462169),(49,10330568516986596392967),(55,190088386359166712432193372944375193740161520625254425),(56,1117002668414541833),(59,487341180580489076776048147448436835418128),(69,594281042772502825494090424482),(71,900812294652559497),(72,131953274978448),(74,138554371768461),(77,8707854109071897665669),(84,127008962437301),(86,1720444882952609847),(92,837764099563708551),(93,1540300897656692758),(95,4828255632155160073100154185134072239816556584),(101,8301967175058919096456),(106,108099036849946628),(109,155037179535383),(110,41376927459826536792458370453387796577),(111,126033542186047456325828627),(112,12147925126),(113,5071211535724672334564730135298228),(114,5213208214222508853697872986832992),(115,9371909852130196578344),(116,12618144956902162448454),(117,8707908163813708087502),(118,100067639189659),(125,136900472274968),(126,122060555886739),(130,8264956578477043122272),(131,136349710721158),(132,6789217066326187851929),(141,540419908405385789073630399235132445892629),(143,115461875015701),(156,5172635964957044383365576707555392),(158,9335083925129450070164),(169,421967749017621098016838501415330152333316),(178,1117015866313211991),(179,72845971923003323599675537),(187,8301732974134400450693),(189,1004423673317326988),(206,99139185689483229163495449),(207,10847144907794660253702),(208,222108194734179),(209,68623971425745345577507974570825662468),(211,1153061709319971057),(218,59157299175713615068660457445328756741),(220,15385071001762416197637),(221,10773348923201055662084),(230,12101519016052702650373),(232,810742502202318980),(233,8523224525002509697087),(234,1026915284316102788),(235,945889557857517472536567668761),(244,262460819745340580137078677510),(245,1459221259950268420),(246,8043708265972699529240),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(260,1035927981732978822),(262,1072075721353374567144484126761),(264,141304224751797),(269,1121527164602982526),(273,17181941941),(275,75264155684703896891482281),(276,9482766001497135317079),(285,37480611406062145702838309),(289,549710061984640713080221843590),(290,102266259734690),(292,115154353768898377913335853),(293,31133566345106709893292054),(294,114859759342613973703311405),(295,628948804112603823305607364758),(297,609136019573626447386241253544),(301,631419243840500862888850063522),(302,623984953737882322450636669061),(307,14093884498192760496175),(311,255046176163273525740431646761),(313,311998672742776795077575876647),(314,487305287043602413890328299680920874065986),(315,1720444885033271343),(316,16644251744),(323,628947897750361596845895565510),(324,596759340149382546285063635079),(338,314470925933311835586848563217),(341,277330607695589446404865884176),(349,1080967826297438376),(350,9408879933364500881543),(351,1071984270166769830),(363,15100739608),(365,1843264),(367,11363464595622852853780),(376,41875732781499619960537178294239518852),(377,1040435979809603719),(385,1657456611449118793),(390,70126147164347283568476294),(392,38386973832963681350492182),(393,139654687866976),(396,76171182117838041390874757),(397,1387141674270367780),(398,14020088505350670950451),(400,855785096552431766),(404,101167217877125),(412,6678482547142590365841),(414,1121498015665127448),(418,9482775009797043257568),(421,75264487748623468137472169),(422,128150638163960843855085594),(425,9298149904035225960588),(426,1139548160517578940),(427,1153061709319733421),(429,1121523316177870989),(430,1153058409375260853),(431,1108009767241474203),(432,135802438254779),(434,77078356174431381488050338),(441,38387305766268418042265644),(442,11363649248705133256724),(444,860288146155643045),(445,75264524642111616764641415),(456,1008906376451637273),(460,277331515939669825596911108140),(462,1148522920622260386),(468,1144045709810942134),(472,1144037465621446861),(474,9298185895992430764099),(475,17047691390),(476,59157582676319694354885823030704128004),(477,138554573168781),(478,887298196832829572),(479,77078282310919730769502370),(480,950348591616016516),(481,75264155630643656852258966),(484,37783433354953239219109968),(486,1144037459110666265),(487,13503584177088541343790),(488,77380587593332631518183569),(489,123709756194958),(490,69823915596854736243204230),(493,345768760524454978196517683442356885717088),(495,1026932878649892996),(498,13208377720165357969481),(501,13208332681418627137543),(503,463918594066161671),(504,2924887),(505,828746454008995975),(506,767611684168060962188527058950),(508,886442146226130697281895981126),(509,1035945575865450695),(510,963883583378350214),(511,1035945575462789254),(513,1153058409375260841),(514,37783433354953239219011661),(519,1121522757898346561),(520,125908712800453),(521,13577880060690088665136),(522,140200014946457),(524,314470925933356879279032705049),(525,1148557006959247508),(526,16980050101),(527,2150158273491089243907087965470759),(528,343044507402265591544174252189366915236005),(531,15053020595190753755202),(533,923326993851793540),(535,9798992004),(537,163),(538,8449626720234194182292),(539,65894242622850078675615876),(543,114860939934234693262360653),(547,129661463572743782413180940),(552,1153060606586691772),(554,122058542899342),(555,76776087835077566113726638),(559,1657386791655301168),(560,127008962322565),(561,4605248179172709738345306038479912446600773657),(562,108097937136992260),(563,15237582624165011775561),(565,1842030525603495980),(566,126941269766614630185615374),(570,932341889620869256),(581,1153060609606402210),(582,11990861078954968186946),(584,9335174032860353331369),(588,16644841496),(589,2271892347914856037619194541916176),(601,1148554810352246968),(602,1148557009912176828),(606,139104932995253),(607,140202699489376),(613,7342628389138786730116),(619,2576138397605750055805788902318102),(620,37783433305411993916276796),(626,1855614445700350032),(629,126457260597399),(639,1022608598670229528097451335705),(640,6443040792),(642,8560320698774472663204),(648,155037515333659),(649,1387141674538803220),(650,936828446482432135),(652,1044961019980849285),(654,16779034843),(661,8377207150223629689048501349703702),(665,539068416266718458408634578121970246172713),(674,68625127698899583332016240310006505542),(677,74357461319989076585472166),(680,14093884496543895789647),(684,1148550411634614491),(690,38388006967746290789048373),(691,76473819441644812828483746),(698,1148557009912471759),(699,108097937137016838),(700,1031414484353220741),(704,80273342496832),(706,1474612),(708,38387195238940657437827097),(711,948300458099523999769880616984),(712,13134568224770857803817),(715,33854018585804027250196524),(726,13208377720165357707305),(727,31133049903827740552118294),(728,279807698139001512914401493030),(729,4685936919365754150934),(730,119998505593084561550655492),(732,1032519373351505834276999733268),(733,4888635188481643205678710031507625),(736,77380587629366377950445736),(738,13134545706772720951337),(742,5030631864864080937448332884230327),(745,1121496367135899673),(747,16710893640),(749,75264524678141514033324201),(755,8412706199493357772968),(757,109957672927257),(762,195720251220004),(764,1135037413527748780),(765,631419243840446821342454792354),(766,846777897163571333),(767,3948067158065498464297),(770,4549872033103966266778950729439387015143039042),(773,13577366650331427348521),(774,1540282755446136851),(777,13429734148748914294828),(778,307042076661112988414421516332),(784,8892321549808993599661),(788,1022608598670481767612419940439),(789,1135039063399366828),(790,279807698323495988993156718633),(791,5111761501465225093726588064071848),(792,1121500773102297238),(801,945896811412547764048678862926),(802,13503584176538181550126),(803,103915996954688),(808,262462633281657466569179332624),(814,77078356174462170967818414),(815,1144046262788145326),(819,11437373169107428777991),(826,517249969381994377072934743620515988398126),(828,15101132872),(830,9445881522746182525024),(831,124809334915141),(832,3657466509065925752195006043365936717879115780),(833,77380144857964065217847501),(845,1927607717301207090),(863,40878466961410820634118651451989622918),(873,107605761594955099728412677),(874,15385156547615750807578),(875,11363649242107862130708),(890,63477573991950504935607605853692813374),(891,9298149904034957664404),(892,2150098843603716459575852614696964),(895,9335097462319832735908),(896,15100870696),(897,9298240007367076249748),(898,5050887035553782858534216700076057),(904,936832844864520327),(905,140752589643984),(907,1603349094557589540),(908,9482775003198496850098),(912,631425288912419899384035377314),(917,1153061708313116862),(918,125355601207437),(924,9445818464106941358256),(927,38387896273771052065546287),(935,1751936540138848260),(936,10920801280799883444249),(937,14499438108649850052614),(938,67103279122929153732042902),(939,1787965337157812228),(940,15237433991081509568534),(941,124824616366432827151122451),(942,1823994134176776196),(943,1842008532686258180),(944,981897982155833478),(945,15385147558008749203476),(946,1396149973036736550),(947,609138438975003871658447847592),(948,139100905914530),(949,1751958533056086060),(950,34156139261156903927382064),(951,945853788350218387),(952,15089733919008555704326),(953,3318029),(954,113263389139078),(955,1769972931565568044),(956,124826092160020613624643610),(958,3252501),(960,421967749281364226408977095987707332722709),(961,3350805),(966,3514649),(967,3547417),(968,3219739),(969,3318043),(970,3350811),(972,103366625956763014963183620),(973,68009715093579065745014919),(974,14698381460),(975,3350821),(977,3252519),(979,3350823),(982,13134536697924198768681),(983,1612349146651058246),(985,3547433),(986,126035017979635242799349786),(987,14352044320389790793794),(988,1783483730447679532),(989,14499618272979467206722),(990,1819512527466643500),(991,77075810226508334890238102),(992,14794766178158820032578),(993,15101247574),(996,15237506057473788264470),(997,3121461),(1000,3547445),(1001,180757986115227590320183255062),(1003,34155733401252737667211269),(1006,3547447),(1007,14942340130748496445506),(1008,4685981958111276752969),(1009,128452427041132916653998094),(1010,8412706204991721275573),(1011,14020088513049668362285),(1013,208915598762076),(1014,16644841558),(1017,67798375979969928268801065987965812802),(1020,3547457),(1021,3252549),(1023,12618036865012607426579),(1024,574474000446768720773330813060),(1028,1481746407194722384),(1029,3481929),(1030,12101573059248230899720),(1032,124826092304153396034289690),(1033,15385134050510213914643),(1034,14610298737421724516418),(1035,1945622115810689074),(1036,684627416702812184),(1038,15385039458423552778281),(1039,51177427936563469212387987540404125700),(1040,51177427936563469212387987541813526534),(1041,68915560935102388437680265),(1042,1499283),(1043,105015844151461),(1045,9371945888628964769934),(1047,1544804499565822014),(1049,136354073264332),(1050,1116993323170717828),(1053,12876304794493026664514),(1054,120960372482069),(1056,4612194980714644938793),(1059,1589839394113216572),(1061,3514721),(1062,8560329705973257527462),(1064,8560329705973257527465),(1066,9076626847213997441172),(1067,3449189),(1068,3481957),(1071,89464237222577361268318233),(1073,8560329705973458854023),(1074,3481959),(1077,279805582297442758076450619465),(1079,1711436584253612092),(1081,138555176222744),(1082,38388006882169101574660118),(1087,3481969),(1088,1107986675685154966),(1091,1860053722890649650),(1092,2089179),(1093,111225787599526599590420497),(1094,1139534412930777228),(1095,100616656429108),(1096,846776247694688403),(1097,860283745827127432),(1098,140754468831420),(1100,1085481871016599694),(1101,14020097521898996146268),(1106,3137845),(1107,419248647526212502388084480795719975976966),(1120,517282373127519312784084739057174406414340),(1123,8892344049661161619596),(1126,548888),(1127,633902378359595187678180262094),(1134,1139543212379906212),(1139,21104029996757999467943174895263260718),(1140,9076883578782177681577),(1142,68916889132204192324452500),(1143,8194355942810861777645007886712854),(1144,103366643581068),(1146,1337602078234935316),(1147,15385147566807594008612),(1148,16710893632),(1149,9076843046386605293731),(1151,4685981958111478079561),(1152,1720444884026400827),(1154,279807093676109723846278717476),(1157,1121527164602982598),(1161,9298280511169976664088),(1162,38388006967746293205286953),(1163,250083535267882063511752671273),(1164,1280738170186374036987689058167898719026992794752828514170292601405444),(1165,1148550411634647175),(1166,38386973832963681350492185),(1167,16710811712),(1168,11363757328498919055401),(1169,9408920425622596403252),(1170,37783101282035263670394928),(1171,12101501009351378804744),(1173,12101573072442572177416),(1176,8560320695475333529748),(1177,140201625510042),(1178,72846488539946319787450513),(1183,2150190453584585897409895756611588),(1190,1010196854899879905402200621122),(1195,60450460408816211336028227),(1197,84628017435285879810891796),(1198,16710631448),(1200,136349240836228),(1201,208924121587772),(1206,936845491261546632),(1209,628943060570866151695617171481),(1211,574474000741979680196495859848),(1217,2576175538225075449395465035399212),(1222,314474553079768606944965091376),(1226,828761849185116221),(1227,1121523316177797284),(1231,32644797613767974040444964),(1232,37783470270965980770877486),(1233,92365486620697),(1235,115465624213973144219205694),(1236,14020097521898996146236),(1237,1148555359906676919),(1243,61146779985817524438604509915531132972),(1244,12618036868861838114889),(1245,5030631864259581138656470505128069),(1246,139105000063164),(1247,139105000063037),(1248,9076653869361651949718),(1249,846777897163497605),(1250,1720444885033271358),(1251,1720444882952806462),(1252,136904499298328),(1253,3416421),(1254,3023205),(1255,3383639),(1256,2810185),(1257,1481735960290443286),(1258,31133308234815862963617800),(1259,3383607),(1260,3416445),(1261,3121505),(1262,3121495),(1263,1657456062096048176),(1264,1071984270166614182),(1265,124826276857168573095288894),(1266,12655038443398636167190),(1267,124825391327875845084078121),(1268,8377269068686499480202566817071126),(1269,1396149973036736534),(1270,4888635176391278101288160643530885),(1271,3383679),(1272,3137917),(1273,103366240919692),(1274,3121521),(1275,37783433377478385121067088),(1276,101709120864280),(1277,1148557009912430812),(1278,13245217148622694719493),(1279,1153060609405583580),(1280,1612349146651205702),(1281,16710697024),(1282,589888),(1283,16644251720),(1284,1253448),(1285,136899398795288),(1286,10201137176),(1287,589848),(1289,1157565308677881920),(1290,1157562001888608320),(1291,2271904730338006202848682145497134),(1292,1148557009912299708),(1293,1544788004811014224),(1294,101715093651496),(1295,26296424243129542303227924),(1296,31133049917346786107006998),(1297,343046002966324820440256761756661417525345),(1298,1148519072331514006),(1299,1148519072331612310),(1300,3514711),(1301,616566985794377865346520776836),(1302,115465033918161135642271766),(1303,255046176679795871702692831273),(1304,792725353370058887),(1305,40878608940755437874414784485063458950),(1306,1335449),(1307,3137857),(1308,1992356458997280194564),(1309,1112492474403037332),(1310,633901471333153050184327233708),(1311,1157562009606127680),(1312,945863872684991332438596124734),(1313,1724940787072729168),(1314,3023207),(1315,136349710721076),(1316,12618036865012607639574),(1317,38388006895679900658098201),(1318,262470492037476332793191841836),(1319,103366442524819),(1320,950363987329343654),(1321,1026935627428962436),(1322,1153060609606779061),(1323,9076843046387410083975),(1324,3416373),(1325,101716168220726),(1326,11806479192865823432752),(1327,887312491557822598),(1328,8781695141206178586793),(1329,139100503318681),(1330,262463237633895815541051154436),(1331,120959433859220),(1332,1148557009912398008),(1333,9445854497302006636713),(1334,1335320),(1335,3383655),(1336,1477231810236194886),(1337,1148517422460141730),(1338,262469585527588075255755751428),(1339,38388006967750141026107440),(1340,38387564232372776082063408),(1341,70126220762169645747806343),(1342,1153060609606820021),(1343,1135044003617316929),(1344,5152286701149666042906178862850184),(1345,7748194942241286616875219410231340),(1346,1715904446934171668),(1347,3732411555168788437774706762621020),(1348,1391681012522254396),(1349,99143871148959455724503044),(1350,4686036004055584063548),(1351,38388006895667805359087654),(1352,2810167),(1353,2531625),(1354,32947139726638968994381890),(1355,140202430939286),(1356,76775054650753708889129102),(1357,1044961022799585444),(1358,1400688211777126460),(1359,37783433282875301464260644),(1360,1148553160883421371),(1361,10920927384338698674214),(1362,3449175),(1363,74357719601440902302130351),(1364,3449161),(1365,8855513638850856059080),(1366,123707675803788),(1367,77380661434359819607441570),(1368,1481698022776799240),(1369,38387896201690914952200230),(1370,11437553318590417379366),(1371,215423631761244696245591810068),(1372,76171182117838041390874820),(1373,1711437685778513980),(1374,1040423327438913576),(1375,1139514621721690274),(1376,594278926303840326245927731336),(1377,1661854653530554376),(1379,3449129),(1380,3023145),(1381,1044961022799282309),(1382,1711436584052031547),(1383,9445818464106941382829),(1384,117654254436377),(1385,10920927384338228887560),(1386,633901471333153050184327495884),(1387,131948912320537),(1388,1121513968785481862),(1389,8892371100950639263949),(1390,1148555905367113890),(1391,14020088513050473668653),(1392,3800421130838347137049),(1393,28412966809694825110355993),(1394,136901412061238),(1395,40877614983828106289944744062851145801),(1396,138546787393561),(1397,15237402456538739040278),(1398,936832844864536709),(1399,14020088513050473963580),(1400,255046176679795866753950859272),(1401,14765490323),(1402,3514697),(1403,1148557009375502524),(1404,24181209932205710035435528),(1405,279803768023161519357078847496),(1406,1062977070778040541),(1407,1040432681274720391),(1408,936845491127328910),(1409,140202632241302),(1410,12101392913613734617113),(1411,75264524430409445439316104),(1412,1711436586065436741),(1413,846777897297813668),(1414,126035128835757662777286697),(1415,15237573608719084118071),(1416,9408771817283609903246),(1417,99136086609449551411879961),(1418,1711498158918287452),(1419,1031425482020004013),(1420,1121496924677243028),(1421,12101573072442572193860),(1422,940942028867029695485570678852),(1423,103915996954786),(1424,104463672172686),(1425,1121499673590669445),(1426,6652877960071084024494451570294788),(1427,633901773380108981307044020374),(1428,1391626030229389320),(1429,76473745681695617339662520),(1430,12617996332616364138518),(1431,63473212966837899587181743815665393708),(1432,828761849185280148),(1434,8228040575630760312968),(1435,1121499673590669476),(1436,1144046262788087982),(1437,137454054760658),(1438,1711436585126076507),(1439,3481897),(1440,14508622630532926236950536),(1441,1616862093402554462),(1442,1117013666484502660),(1444,1143997876692328513),(1445,9445881522749001547966),(1446,14020088513050473963612),(1447,136903023714438),(1448,14020088513050473570349),(1449,9445881518900173848755),(1450,846771848037433489),(1451,1121523316177813670),(1452,990895283725566097),(1453,114859316620751259287593005),(1454,136905304703072),(1455,138555176222816),(1456,9335174030110970650808),(1457,1607853794636169276),(1458,9445881521099733999806),(1459,1062975421307985957),(1460,108203546837467422681391177),(1461,1396163717401862163),(1462,32644723813290777401393160),(1463,112710277824652),(1464,1950104272545177622),(1465,15237474527328594370598),(1466,1540298698364862486),(1467,77078097879507244292989118),(1468,8781474434586324025489),(1469,34156213174254881468710950),(1470,4685981949314176983088),(1471,34156213174254881670037540),(1472,1612356293946564678),(1473,100617461989529),(1474,17046683720),(1475,77078208564476386293039201),(1476,1139511872942538905),(1477,8377244302933689243461209767206937),(1478,1040432681274720431),(1479,9408979020803647176866),(1480,1153061708849963198),(1481,1130507972356915223),(1482,9335043388884110295188),(1483,596759038545247553771170816135),(1484,37783433377477284535599152),(1485,633902378322665666335762530401),(1486,5192928279894472839715865408880791),(1487,8560320677882342318244),(1488,1477288985042165768),(1489,12101573059248096878609),(1490,1022418282630906004),(1491,38388006967749041380261936),(1492,8523224525002509566087),(1493,13208364209365737611302),(1494,8191178622027722571921),(1495,8449437547608159715461),(1496,9445881521099733713007),(1497,609138741132487128346504085672),(1498,8195039304452853096163089016373292),(1499,9076626847213997645974),(1500,314470925933311835585707646984),(1501,609126650177158998776142250116),(1502,8523251547150365376687),(1503,8523251547150365401238),(1504,13577375657532561612848),(1505,1607818055877165076),(1506,999900284628361366),(1507,9445881516149313994914),(1508,77078171616918101954863252),(1509,8892344050210917417096),(1510,990895283188695173),(1511,13208332683068834390054),(1512,15385147558008749203492),(1513,1080961229026295973),(1514,8781650092566125265041),(1515,1121500773102297223),(1516,9445881518900173586611),(1517,2080894),(1518,1720444885033402430),(1519,16644841544),(1520,77380661402821424854696098),(1521,1026918033095172228),(1522,51177306242105847302383458256748224518),(1523,49183504813245866964854251157456994308),(1524,8892326018769642127493),(1525,108203546837467422882717769),(1526,119860593524800),(1527,108202661339699891323461673),(1528,792728651904958600),(1529,95119098388615),(1530,16643792921),(1531,115464222261428487545389103),(1532,74960337607122626161082516),(1533,30528992813381748808515604),(1534,1076487318427582614),(1535,1711436584052072507),(1536,77077913376038260135559344),(1537,13208364209366475923529),(1538,1153061708514320559),(1539,519972560299795235629690440237428496515116),(1540,38053614029451592594238948911829237894),(1541,16912687228),(1542,1144053409680793781),(1543,12101424440460527869977),(1544,14020088513049668231213),(1545,15385147566807593812028),(1546,1042420777233988328635064721433),(1547,108312969494662),(1548,14021128846212858257453),(1549,1747451636101980164),(1550,1333088032240345093),(1551,631425591586668718407550746814),(1552,13134536697924534214661),(1553,1085481321462112396),(1554,9187564042126802657476),(1555,2271899778577775274351287710793772),(1556,15975740603193746694169),(1557,14905446628855839596585),(1558,8892375605650314944687),(1559,1445725307562344510),(1560,9408947493957323702462),(1561,8782892482311230442413473466187784),(1562,9335115471767049961634),(1563,117571946960034927953240108),(1564,13208364209366677250121),(1565,4827783005190447967763901656973446),(1566,314470925933311835586848497672),(1567,936845489248256133),(1568,1085481319381696648),(1569,6510264345),(1570,108211479504872670568833097),(1571,15938558903915320451127),(1572,74357719601440902302277839),(1573,1117015867252736073),(1574,9408961006405741690977),(1575,1085469776657268881),(1576,4685896367176019271718),(1577,38387195225417763256680495),(1578,10920981434130827100196),(1579,13577366650332836921392),(1580,8855446076609772716231),(1581,76472933903327293913350292),(1582,1130504673687797908),(1583,9445881518900173586555),(1584,68915708509054978114142356),(1585,973058653721318497156032217154),(1586,31133049917338539434254358),(1587,1711436585126035547),(1588,9445881516150522347727),(1589,13134568224772871233541),(1590,1720444885033402462),(1591,5192928282312693481398185753854097),(1592,990904630581035153),(1593,140204713058509),(1594,936845491261546636),(1595,1085481871150817420),(1596,9445881521099734106287),(1597,9445881521099734130863),(1598,828761849185288354),(1599,792713258406576263),(1600,1085494519158710445),(1601,136354474762265),(1602,13134644785966536564809),(1603,11437445232199360462895),(1604,3456759802610970293228846808983953707041439748),(1605,761188611106349120),(1606,1477295590097887300),(1607,99143871148963304418385990),(1608,77078208519433239972331670),(1609,9408961004756541432034),(1610,14020088513050138124341),(1611,10846928735012546469897),(1612,96718677764131257546350633),(1613,77380661434355418943291554),(1614,9335178533710866424028),(1615,9445872513900143747292),(1616,68916040563960753706827924),(1617,17046904958),(1618,1540298698834763798),(1619,131404995559591),(1620,37783101291044111051563044),(1621,936845491127328904),(1622,120960977502356),(1623,8892375604550803300525),(1624,1153058409375654072),(1625,1148554810352263352),(1626,1153058409979633848),(1627,9187550532977523703905),(1628,3800421132487614603289),(1629,9445854497302611009720),(1631,828746454143213701),(1632,1121526065091354820),(1634,788221753742688392),(1635,9187519006128649724039),(1636,14832746629),(1637,8560329707622524969126),(1638,69294386195261537154377452120183062532),(1639,12618036868861838041110),(1640,101165338640520),(1641,1121527164602982497),(1642,1153058409308528824),(1643,519972560441801814625563555334750055358508),(1644,465523892125557326400555437718122614956036),(1645,33249260510085932839911446),(1646,170158797070203461017491916287379673071620),(1647,1544791303614152742),(1648,5152286701149666038388835004514439),(1649,15385327720139007500380),(1650,314470925933311835585707712529),(1651,1035925232349929606),(1652,314470925933311839435676106760),(1653,1031425481885761669),(1654,1603340847884836900),(1655,12617964804669589348377),(1656,9224480049372071608498),(1657,4612194980714980483113),(1658,1139547611097522360),(1659,67),(1660,16710893635),(1661,9408924972110761935031),(1662,9445881516150320775343),(1663,16980361435),(1664,1153061707238989974),(1665,9445818456959444811921),(1666,9335137992517187502225),(1667,1013423728363954326),(1668,9445881521099398504670),(1669,9445881516150522241214),(1670,136901412257846),(1671,148380726276937133354443399985792811409452),(1673,1153061708313141438),(1674,1153061708514320574),(1675,1148557009711145135),(1676,8377269068685465818510895134269462),(1677,6789163011584847675537),(1678,2576175535807150023190463012913176),(1679,6936898554770341732061924385153049),(1680,74960779977655086718722073),(1681,122060489080974),(1682,1220742),(1683,14093884498192558989367),(1684,1544801748974714930),(1685,9335137996365948010660),(1686,13134969046239419998249),(1687,215426352508498191853126098952),(1688,9408970018003512787175),(1689,115457101809195093984813111),(1690,1387141674270367764),(1691,140752589668560),(1692,1855516035382657060),(1693,9224493560170953719986),(1694,9408961006405741748350),(1695,9408852908469007302810),(1696,589329584920738304981307015305),(1697,11437553318590417354774),(1698,11437553318590417379350),(1699,93696436884977388666396697),(1700,1135039063399170237),(1701,13577312604387119833129),(1702,13577312605486631624745),(1703,887310293809905828),(1704,1085480221950484616),(1705,136904230830152),(1706,1148518522240155798),(1707,990907379897245849),(1708,11363757331797789548564),(1709,1148557009375502556),(1710,9335174032860353724600),(1711,1148557009039925468),(1712,8523224525002509721750),(1713,12138453053091321929801),(1714,262474118076966323544475885574),(1715,98967322140813),(1716,103366625956770161990213638),(1717,846789373845033079410140831769),(1718,9408924944619749523601),(1719,1013422626436186257),(1720,99136086627477144262221829),(1721,9335178533160573436052),(1722,855785096552194183),(1723,32038895686787773938122796),(1724,1148550411634647238),(1725,15053034108739421585474),(1726,2576128490155799620174094440783916),(1728,13208377720165559361615),(1729,311992929976338370547801489474),(1730,7231862348606625349765),(1732,1646656),(1733,136901480063140),(1734,981897982155882520),(1735,16912449560),(1736,5172586445540940360443437576978594),(1737,5152328794134201801638031211503752),(1738,37783101322569309785456700),(1739,14020088513049064284205),(1740,8560068465856640852101),(1741,76171514195261264894460068),(1742,16643702808),(1743,15385147558008279416877),(1744,131957436235919),(1746,31133566520765789206003734),(1747,828762948495523990),(1748,828762948495548566),(1749,14093884491596093415511),(1750,166646381761675270),(1751,950360688592978068),(1752,9335097462319832539309),(1753,12618036865013211799574),(1754,1026932878649892999),(1755,4686022490505305563183),(1756,11474446838077608960055),(1757,9408961009155191931064),(1758,14093884498193632993367),(1759,1121496369283473462),(1760,812122821504610699876010967046),(1761,1148554810352263394),(1762,14647106643980540108804),(1763,136901412266038),(1764,1121526065091354845),(1765,138003474841748),(1766,936844941103079560),(1767,38388006895679900456771609),(1768,14647043593583743614985),(1769,9335137996365679403184),(1770,255046176679795867854066466838),(1771,16711598134),(1772,1396163716931960851),(1773,7424129475846127265390361259204661),(1774,202326246514768),(1775,140204377366732),(1776,9445872508950931685538),(1777,9408884439712303276198),(1778,1148555359436914863),(1779,940942028867029695485570416676),(1780,15033639008),(1781,7010555477762455486575),(1782,446468079699696563647250176208109058965570),(1783,1153054010859307213),(1784,1044961022799651021),(1785,15385071001762416369684),(1786,38385793119740276307787798),(1787,1720444884026613847),(1788,42540285934638844825996185863988912310),(1789,77077913371533560258347208),(1790,1013429776952729733),(1791,140204712927415),(1792,124809335308436),(1793,16710811672),(1794,704536),(1795,136905304703000),(1796,594281345004146902877802709192),(1797,999908531435061383),(1798,616566985904869154411413684248),(1799,71939646596753318401589398),(1800,99135717629532080812924953),(1801,41376907172466382130741388430533492760),(1802,14093884496544365289527),(1803,8707854109071898083461),(1805,13577312605487772540976),(1807,1008926177124515936),(1809,8560118009301034123397),(1810,1153060608667254963),(1811,130306893258900),(1812,124809201172684),(1813,32040076413534073967444034),(1814,12617996332616565514313),(1815,846777347407683748),(1816,119687567288493311217205314),(1818,77078245444448234050519202),(1819,990907379897245829),(1820,11437373172956055117849),(1822,1071983720276615337),(1823,12101519016052702519301),(1824,1148550411634647206),(1825,10920927384338698674184),(1826,9076870068535266394247),(1827,14698053772),(1828,936845489248239751),(1829,309519165997544756919495245870),(1831,12101528030949210136644),(1832,15237506057473787895815),(1833,9445881521099197178046),(1834,596756318056275521535634677900),(1835,103367843486942513972305945),(1836,6247229765882245932743214602797062),(1837,13577366650333441073200),(1840,609138438975003871660595593416),(1841,1144046262788145343),(1842,115457101795693092269465647),(1843,1040435979809628329),(1844,124826276812127629019258942),(1845,2150190453584401461496005454520324),(1846,10920801280799883427865),(1847,51344007512730298545539453113579569196),(1848,279808000370424893023302664236),(1849,15237506057474526601289),(1850,38387453493357689371549721),(1852,1040432681274671254),(1853,72544035579941407848849472),(1854,38388006954235494054682697),(1855,106390158108042179981795401),(1856,108505778346419773397311553),(1857,309519165702432890982991708228),(1858,1253440),(1859,38388006882169101775986713),(1860,1400652473018236964),(1861,11363649245956354228265),(1862,105016045478050),(1864,500944830533512696605728723771656488951816),(1865,1387177408666705956),(1866,1396149973305188390),(1867,12618144960200965808201),(1868,10920927390935567114248),(1869,12101424440460393652249),(1871,11806425149670295044137),(1873,15089828501747556081668),(1874,1711436585125765173),(1875,517249969098023311461261407400700556984364),(1877,14093884498193834369118),(1878,1657386792661942317),(1879,1328620168083259436),(1880,262474118076930293647676858374),(1881,14905541226988472623148),(1885,12987016787982040137801),(1886,945856537129287827),(1887,77077507516117049700319382),(1889,1711436585125814331),(1890,732949363068065805943653335046),(1891,1107989974287311011),(1894,104466155225230),(1895,1333091880732368901),(1898,11363487112520941248532),(1900,10920963408737201324040),(1902,7305658333200229924999),(1903,14610330271413866733609),(1904,1139536064882180192),(1906,1711436585126035507),(1907,77078245480477032680243350),(1910,12101455965657785245703),(1911,1085497268072390852),(1914,7464832944337904382840132212473897),(1915,855785096552456327),(1916,13577312604387119996969),(1917,14905446628856175190060),(1922,9408979013656687059097),(1924,13577312605486631723077),(1925,1153061708514443439),(1926,140200551743650),(1927,14020088505352482988085),(1929,589385676195812714953657517110199597547526),(1930,14905446628856040955950),(1932,12617964804669790674951),(1933,4685981949314176983048),(1935,77380661411837422215798956),(1938,1040457421158785193),(1940,792729751416569992),(1941,1085469776657326242),(1942,95669055668379),(1943,9335043388883439091857),(1944,14315123785353289572356),(1945,1031427681043259561),(1946,105015642783906),(1947,1612420065151197254),(1948,140202699489344),(1949,7305698876042572267655),(1953,77380587633858429484122274),(1954,815235105438089240),(1958,13577312601638340788271),(1959,11363685274753373192237),(1961,9408956501705730130095),(1964,1008906931979452512),(1965,14093884496544566591535),(1968,8191178623127905386646),(1970,120958896709765),(1972,136351724003460),(1973,616563963369094323334083297414),(1976,1121528813467394217),(1979,4706048928651060985213798170566822),(1980,1153058409308160169),(1982,136349710737540),(1983,74357830281905344559308966),(1984,136354543149262),(1985,1117016417277452433),(1987,1116993323036450957),(1988,136354543165644),(1991,9408979020254294057180),(1992,1130507972356915350),(1993,9335137994716478775460),(1994,589329584920738304981307015302),(1995,9371945888629166096526),(1996,9408961000907847622825),(2002,6936804533563708219540),(2003,828761848916811924),(2006,123709890871443),(2007,1657386792527716400),(2008,1148555360443424943),(2009,1148554259522642124),(2010,815249950523097250),(2011,4990069519723467428909853051265186),(2013,596757223496108491664774152325),(2014,1261083213888143380),(2018,2150158273491163044391430960373764),(2019,136349106053145),(2020,136349844816004),(2023,636378257774015576790543966358),(2025,521329202811625022260982595623845955256326),(2027,9298240007367076315284),(2029,314474552489432276284576596023),(2030,1040432131183337622),(2031,990895833481429140),(2040,837766848812695697),(2045,596757225156310956348273868950),(2047,77380439942792452984569952),(2048,26297162171439285639913479),(2049,40878588658345834222172338505426288662),(2050,4848067889464883355353859535077400),(2051,963883583378350223),(2053,999912929481638033),(2054,1013423728363749521),(2055,9445881522749001294014),(2056,1121523316176773159),(2057,49183728018801218013165088064927760390),(2058,851279296895164548),(2059,8228180198764080906376),(2060,1337603177880895510),(2063,626473226597592430477972045996),(2068,1085481871150817416),(2071,11363433067675876753413),(2074,1044962114592628775),(2075,10921224648302719737864),(2076,314467903397401870129397424169),(2082,15348082927576656674823),(2083,1657386790648389669),(2084,1153060609606852813),(2087,1153058409308151977),(2092,9445872502354197463202),(2098,9150274191577006022788),(2100,9187519006128850985095),(2101,1148554809681158351),(2102,9445746397716005118097),(2103,9445849982156702089420),(2104,15089945617330784911409),(2105,76471347307691621823561876),(2107,1022421581367271574),(2113,15034032224),(2114,6510149697),(2115,97866602414227),(2116,136900472733736),(2117,17047494782),(2121,51177428023221085793878941840464576518),(2123,16644644960),(2124,1148557009844887648),(2127,136904499298400),(2132,136899398991896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742937 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc22b84c70d61 0xc3c2148ab90c5e 0x1bc2e1828703fa 0x13d446a87491ffe) (w 0x161c35a85a507b6 0x1be05485cb0b06 0xf5c18c82f1085d 0x19b213fc5cb0b06)) (q (w 0x18044b38c1510fa 0x9fc66089970842 0x2a42e58583198e 0x261448482a10c66) (w 0x1c56c42f1928a 0x33044cb826103a2 0x1042187d06b0152 0xc3c13f805b1922))) (q (q (w 0x41ac46a82f1194e 0x172c2c1806f1926 0x375c00684ef09ea 0x9fe27a897480df) (w 0x9fa037c4fd00dd 0x13bc03784fd0036 0x1be6eb800d0152 0x1cf430b8afd0b81)) (q (w 0x1672178c5cb0b06 0xef2187c5830dee 0xb4c1af820101de 0xc6661682451ff6) (w 0x3d6418c861b061d 0x134426684c707ba 0xbc42c188f30d6a 0xc3e27a80a90b96)))) (q (q (q (w 0x64c45b8be906a5 0x186c6b38037005a 0xc3c66089971456 0x13f427a894511aa) (w 0xbc617885830152 0x34ea187c7cb1929 0x1ba18cc6e30a2e 0x360068dd705e2)) (q (w 0xd2c045886307a9 0xcd471e85db0866 0x160c2e58dd7001a 0x21442738226801b) (w 0x1c74191806f8d5a 0x7dc19a86b51f9e 0xc82045c5d90806 0xcd435a832300de))) (q (q (w 0x234a037c5d903ee 0x6c4a18227832e 0x3963a480e505e3 0xbd42678255203d) (w 0x10cc3a480e520e6 0xcd42198e8d09ea 0x1a9473184290806 0xa2c59c88510d5a)) (q (w 0x3427c808b00de 0x2002072c4ef0bb2 0x3947118231009e 0x1ab46b081f70866) (w 0x1bc1458b3910a2 0xcd42ec84f90116 0x21443568d610262 0xcd4045828b1672))))) (q (q (q (q (w 0x13e27c806f0bb2 0x2eec015802902d9 0x3a3409b817912ee 0xcd427c806f0866) (w 0x132a014c6b50bb2 0xcd421980291c46 0x278402d85d903ee 0x7dc0278a611c1e)) (q (w 0x378a014c5d9066a 0x2bcc217404f83e6 0x201c495408b9eca 0x1ac1e580f50372) (w 0xa46e3892e81cb 0x5b627e88c88053 0x2c4a014c4f50051 0x201c5699013009a))) (q (q (w 0x1360d980750f56 0x36f20bcc44f1555 0xcdc46541b99486 0x1a4418782e284ab) (w 0xb8a187c36d0d32 0x2bfc217431d863a 0x2e3458f8b23149e 0xd2e16683310866)) (q (w 0x26121afc3a31779 0xf5627a83bd95ae 0x249c34043db9c0e 0x105e4d188c48807) (w 0x1c92210c4d51c09 0x65c4a3444f8caa 0x2cf42014457801a 0x272c4ec8af50bea)))) (q (q (q (w 0x1e9476287ab0f62 0x1d408e81210eba 0xed427785a51286 0x394249800d0dce) (w 0x131e1ed81b30c06 0x3cc20189d10771 0x23dc6f9856f167a 0x6cc02689cb13b2)) (q (w 0x180c07280750926 0x17d2026c84106d2 0x247c0268ddd139a 0x169437383b5098e) (w 0xf6c24981b3001a 0xb6402f8952809b 0x115c02689430282 0x65c4a084ef032e))) (q (q (w 0xed627e88d0809b 0x21ca22bc0431c05 0xa422b895d19e6 0x272402683db001a) (w 0x13627c800d009a 0x13420bc4fd082d 0xd2c2c2404d8052 0x379a026cdd7009a)) (q (w 0xd2e30189cb13b2 0xb345c682cd18f9 0x131e27e88d488af 0x2512265c43308ad) (w 0x132c2c2890919e6 0x25f41ed80291bae 0x133e27a800d009a 0x6c273c4ef12e9)))))) (q (q (q (q (q (w 0x13f426784e99312 0x13d40268dd70996 0x161467984e88997 0x132c19b8331128a) (w 0xf6c026897d1212 0x340148dd709ea 0x13f40c988d48053 0x15f43a98bfa809b)) (q (w 0x359442687a1058a 0x2c1477683e11d8a 0x8540ec885f0b4a 0x2f9a1edc1b300ea) (w 0x18e0a38063023a 0xff46648e011099 0xfc00b80971846 0x18c07880f317ce))) (q (q (w 0x20941ed83c50796 0x85474c829103b2 0x1e243d588071cda 0x26044ac892f0b4a) (w 0x1d44ba84010366 0xadc05a8b0080c7 0x25c04d83531c3e 0x3fec12c80ce87b7)) (q (w 0x8040578a570a2a 0x18041ed80171eb2 0x134c64a84c30982 0xf1434980f11c02) (w 0x207474582e70a42 0x18c52c89d917a2 0x6cc16c88f30d6a 0x13f446a804d116e)))) (q (q (q (w 0x10c5af836d0ba2 0x25d4014892f12fa 0x354c200800d09de 0x3c465642598416) (w 0xb9c29083c51c3e 0x2f4440e84a1094e 0xdb4031825914b2 0x13f402188d516be)) (q (w 0x354c200804d116e 0xa42e884ef12ea 0x344be81b30416 0x27b47ac404d928a) (w 0xf0c6a9840100de 0x7dc47985d109de 0x24bc0268909066a 0x3d64497404d8052))) (q (q (w 0x2c8c5c68b1e80c7 0xcc416688f300c6 0x18e497804d0b0a 0x21545d481170209) (w 0x18c16683310d6a 0x136497804d0b0a 0x18e29d852d0015 0x1924082c6a51ca5)) (q (w 0x2c7c0ba41179b86 0x13627a804c84b3 0x8f41e1c64d1445 0x1321edc1151f4e) (w 0x1ce2265c9291b7e 0x132a10ec2bf043a 0xbc402644cfa09e 0x32d419b85d106ba))))) (q (q (q (q (w 0x28f2178c4cb0052 0x254a274c23d0562 0x13427782f114fe 0x145e1d28b8685e3) (w 0x380c2778ad10099 0x215c61084648bb7 0x2f443779045113a 0x1a5c34981b305ce)) (q (w 0xdb474582c70d32 0x18cc554846c8c5f 0x32dc24389270156 0x38043db876b1c62) (w 0x19c1f4877b0efa 0x119407b83c50c22 0x233461087ad0b1a 0x6cc17380f11d26))) (q (q (w 0xdb474582c70d2e 0x18bc29185250a42 0x3446b88db04aa 0x176c2678337118a) (w 0x132c1ae8585196a 0x13417880290ba2 0x734149841e8157 0x41142328ecf183a)) (q (w 0x216c4e587b315ea 0x149429180ab10ba 0x3a2c34c82c70c5e 0xdb40d988db05ce) (w 0x17441ae858504aa 0x231400688d705e2 0xcdc2ed804d099e 0x2ae01484cb196a)))) (q (q (q (w 0x13401485d10a2d 0xf8c02041cd8996 0xe2c5fb87e71506 0x153c4e286ed087e) (w 0x228c0e688e50d9a 0x27bc405884b0fe2 0x1f343e78a590fa2 0x19842d280ab0f8e)) (q (w 0x3446b88cd0bb6 0xdb4026833711b6 0xd742c28cb504aa 0xbc401485d10996) (w 0x13e44b44041941e 0x1040cb8a048157 0x40dc31441cd809a 0x95640788050f66))) (q (q (w 0x160400c8ea30345 0x18a4321820110ee 0x24f42a785a513de 0x107e60882aa866f) (w 0x217c7368e93032a 0xcdc44b87a90f8e 0x6cc4128255124e 0x1d40cb89471296)) (q (w 0x1b34330800d039a 0x161417885db0082 0x174402684cb06ba 0x133c4d141cd8052) (w 0x7360e6804d0082 0xa42e8851712a9 0x7340cb84cb009a 0x3aba020c04d0082))))))) (q (q (q (q (q (q (w 0x39b47628e931822 0x225c3d487c710be 0xf8c1f48825066e 0x1d4366894b0b4a) (w 0x1b1402041cd8366 0x39b4749841e85e3 0x225c3d487c710be 0x303c24a8825066e)) (q (w 0x6cc12a81cd124e 0x13bc4a184570b0a 0x23ac26585d10cc2 0x1cf44a986cd1296) (w 0x1044a38075009a 0x736178800d0052 0x22d458381371915 0x1cdc277824f032a))) (q (q (w 0xcd455e804d11d6 0xa402081cd1206 0x7364ae8a030996 0x73402684ef044d) (w 0x65c0e6425589fa 0xa4020873d10e6 0x65c02642f1809a 0x3eec40c4337839a)) (q (w 0x13f409b813b0736 0xcd40fb824f00de 0x23ec02087370996 0xa42e886b509aa) (w 0x1e62037c33704aa 0xb9c1e58699008a 0x1f4440e8aa51d16 0x22c445488ab0f66)))) (q (q (q (w 0xebc55140458366 0x206400c81a30f52 0x41dc0ec82010232 0x19842d280dd057e) (w 0xe1c41288cd09aa 0x36f43198cb7138a 0x132c27e88d7008a 0xcdc03780fb001a)) (q (w 0xbc42a781cd06da 0xa42e8804d04aa 0x65c1da80410d8a 0x115a006c1cd009a) (w 0x1ad4265833111f6 0x342c280290ba2 0x3627c825509aa 0x2d22022ca371389))) (q (q (w 0x1cdc006895509fa 0x3602680290082 0x3dfa014c2a11cb5 0x9942fc404183e6) (w 0x1be1688890809b 0x180c4e589d91639 0x3ee33b859c81bb 0x4547d38ba51f31)) (q (w 0x3ec41568f76839b 0x3e9c1df81f3009e 0x1ad40e68115037a 0x1cba127c5d90866) (w 0x151c31982559a62 0x38e42b9866b070e 0x1ad43ea884510f6 0x2ac42014265801a))))) (q (q (q (q (w 0x1e540ab80df1ba2 0x37e2a68e31084e 0x1a4406f8a1b09bd 0x2d3437982dd078e) (w 0x23dc06e8ea5167a 0x37e072826513b2 0x180c12785850586 0x33dc659894f0926)) (q (w 0x3409184d50bb2 0x65445a89411296 0x124c30180de82af 0x34161812319ee) (w 0xae439c8f3881bf 0x253c132c649189a 0x1b1419d858501be 0x25044a585d902ae))) (q (q (w 0x5ca0abc195116a 0x13240ad86b106a2 0x15041308703048a 0x3ac4cb8f2506b6) (w 0x3e6409c841117da 0x1ad42c18d3d20d6 0xedc44485d90866 0x32dc5c584e48273)) (q (w 0x21e2130c00d0d6a 0x3362178c87b199a 0x3a943284337965a 0x20a44e589d91832) (w 0x19cc3358271066e 0x39630180e505e2 0x9962ec873704c9 0x392127c33b049d)))) (q (q (q (w 0x55c29285230ade 0x6c4a98139128e 0x253c12784930b0a 0x33dc0ca88b504ca) (w 0xedc00681230416 0x50426a89411296 0x9cc17140e59b12 0x1f6c3e78e390612)) (q (w 0x95209cc2c30246 0x55e35a86550ad2 0x9562a080a702e9 0x34d2132c0b517e1) (w 0x1ab47cc427386da 0xcec08a8fa705ee 0x3960cb80e485e3 0xe7c6c68f2b0e71))) (q (q (w 0x2e1c19f85630ad2 0x1cdc3248cb3189a 0xcde2ec84331c0e 0x3fc4063821f1a81) (w 0x61c0cc88b30142 0x3634391839f1e1a 0x38020c3c5690ac6 0x2047b5842f0206)) (q (w 0x1124225821f00f6 0x3de427c80cd018e 0x40c07740a18142 0x3dac21786ad0d56) (w 0x87e2ec84f91b32 0x235c57781191949 0x33c44e788a30312 0xd443e387d1015e)))))) (q (q (q (q (q (w 0x40c0b982e31032 0x56c07884c90226 0xdb4373824506a6 0x38a1adc8cb0b0a) (w 0x87c26884c90b6e 0x2fcc0c2817f02de 0xd6c11f82b30142 0xb0c26a82ff013e)) (q (w 0x176435a8a6b0b0a 0x22cc2a08547001a 0x2e6c32b871f0332 0x158c2b48d8d030e) (w 0xcdc27c84d50866 0x2862ec8f791196 0xebc14b80bf0f01 0x38e3ee8cf7053a))) (q (q (w 0x134c3c083c51b29 0x1a9c1df8541048e 0x2e6c3948d8d0c66 0x38c52e838702ae) (w 0x1f4417182e101e2 0x169421987f90fba 0xdb416188db0416 0x28435a8a6b0b0a)) (q (w 0x13e446884931112 0x342ec88cb066e 0x49c1f484e2830f 0x180407588d6843f) (w 0x1a94365866f15de 0x55c5cd87290c66 0xdb435a8a5d070e 0x8fe27c88d10926)))) (q (q (q (w 0x1ddc0aa86d10ef1 0x1d940cf87a10f22 0x8fc14e83af052e 0x1f1c52c89d70fe2) (w 0x148c10f8dc105c6 0x2214451860d0ae6 0x61c4078831109e 0x236c10585a51112)) (q (w 0x29ac2c2836d0586 0x13e446884930d6a 0x342ec88cb066e 0x1824687419f8142) (w 0xa743798bff0c06 0x15341b68cf70ade 0xc07b435b8a92 0x19ba001c7a70f06))) (q (q (w 0x21dc2138ddb0c12 0xb8c17080210006 0x1fbc3f889d714b2 0x33dc2d28889047e) (w 0x124c1b682c30416 0x153405084f911a2 0x228c1ad88850a92 0x1ad45358585033e)) (q (w 0xcdc46d88cb0bb2 0x61c00683b701ca 0x1362001c0e5076e 0x26a050c5230d9e) (w 0x56440c808104ba 0x1c0c1a9816f17e6 0x36320c3c541013e 0x29741c3818702ae))))) (q (q (q (q (w 0x66445980e31112 0x1b9c2ec820b0b4a 0x1fe417088db0cc2 0xb8c07882d9066e) (w 0x232c1b682c30fa2 0x38e00683b701ca 0x34ec07685310a3d 0x1c6c38a81c50982)) (q (w 0x86c835859d01d6 0x180430188d70b06 0xcdc2ec800d05fe 0x3b600180e5076e) (w 0x18cc32a8d9503d9 0x162c46b4187878a 0x61e1e2818719a6 0xa5c1ad8e2d1499))) (q (q (w 0x19bc2918691053a 0x3b43798ea5192a 0x124c67b80e3110a 0x10cc58f82f0833f) (w 0x67e1b6819e83db 0x22cc40c829114f5 0x222c08981030ce6 0x334c64988d71c02)) (q (w 0x67c36281870c66 0x222429085250d1e 0x228c07686f30dda 0x38c418885d110a) (w 0xc46d85d906da 0xe24988cb0e16 0x1bcc74185210cfd 0xbc4027836307c2)))) (q (q (q (w 0x15f43018c7d022a 0x334c64988d70d5a 0x38e19d85d90866 0x38e071865703d9) (w 0x93c46b888b1165 0x227c43f81cd038a 0xc2c2833b01c6 0x13e446584d511a2)) (q (w 0x1f444538a8c8007 0xb0c1b68127024a 0x34cc2c288751162 0x1d244658a6b071e) (w 0x15b40068cf70d6a 0x176410586e70cc2 0x2e7a071c3b70a9e 0xc07140ed838a))) (q (q (w 0x2354001c4ef11a6 0x8446c740e389ea 0xf6a0c3cf7901c6 0x161c0c388df1aba) (w 0x23542ec88c30d6a 0x1bf46a4418789ea 0x3b41eb859d0cee 0x160c6698f25038a)) (q (w 0x3de42ec818711ae 0x2fa0c3c4f511aa 0x1fe478983b304da 0xc444588049024a) (w 0x232c1c78d33151e 0x238c0718337076e 0x61c2c2801b0586 0x13bc46984f511aa)))))))) (q (q (q (q (q (q (q (w 0x82c0068cf70b4a 0x49c6b4404991b6 0x2a946a282e105c6 0x22c445587dd0fa2) (w 0xedc2a780bf9a66 0xdb400682c3066e 0x82c4fc833b0b0a 0x67e2a08d8c830f)) (q (w 0x61e33081871c05 0x61c489801b1c09 0x380a0c3c33b0416 0xc48941ed8036) (w 0x82c0c388df03da 0xcfc854833f0676 0xdb427e80488007 0x1ab47bf41878006))) (q (q (w 0x4547d382f703e6 0x124071836311be 0x1ad40c3858509fa 0x234a024c0030bb2) (w 0x13bc7bc88e30452 0xe024800309fa 0x335a024cb511d4d 0x225c4f788870492)) (q (w 0x18ec65b857d0092 0x14940dc86330c7a 0x33dc24983c90a46 0x153c366800d0586) (w 0xc4ae40498c06 0x38e27a84c68007 0x33dc1838a650615 0x836161820c830f)))) (q (q (q (w 0x8d414989170c25 0x11a43ef8a1710da 0x349c387850b088a 0x22c455d89630dda) (w 0x33dc366820d1146 0x28f2108c36d0586 0x17602e8767047a 0x86e67b837119b9)) (q (w 0x3b7c5be422985c2 0x183405687570a66 0x22144588d71043e 0x153c67b880f1062) (w 0x1c4448e12846b 0x1d2432a84f90d7e 0x1ad416c834119aa 0x3417f86e70ada))) (q (q (w 0x172c2c180030cc2 0x363211fc0e319a6 0x72c2ce86271112 0xedc32a865714e6) (w 0x386c43c89ef1a66 0x234c0068a6d11a2 0xc462895d0542 0x334c31985cb0b06)) (q (w 0x13e411f858501c6 0x23dc29085e6847f 0x92608a82fd0356 0x14841e28e01196d) (w 0x2c7c3798c130cae 0x4540718a6d06c6 0x151c227424f93b2 0x2e642b98d8d0d96))))) (q (q (q (q (w 0x179c136c5210a82 0x1ad412782490d8a 0x21ec67985850542 0x124c77c88831096) (w 0x23444ae88890c06 0x38c00188c511ae 0x179c361826c849f 0x161415086b50492)) (q (w 0x220c425887b19e6 0x222430184931df2 0x231446b88d112ba 0x92612780e30006) (w 0x195c36586c11ca5 0xdf458f8aef1e1a 0xedc127824906c6 0x21e44ec89ef1a66))) (q (q (w 0x23442498ef910f6 0x33cc301858509f2 0x38c536823f11ae 0xc006895d118a) (w 0x1b1417b423f91a6 0x128465b8ad50d5a 0x1e742a08d8d0c96 0x174400181150bce)) (q (w 0x257407181991166 0x13a41a08b1f0493 0xbfc39b8cb30c92 0x17445368003001a) (w 0x257407181991166 0xd8c1248584849f 0xe3c2a78a8d0422 0x1694200824f076e)))) (q (q (q (w 0x23144ae80e30dce 0x161c46f800d0006 0x604630424f9416 0x8fc12788d284db) (w 0x92627c8248849f 0xf7c6c680971c8d 0x380425084ab094e 0xac42908cb70d0e)) (q (w 0xd8c58f8fdb0c9a 0x174453681150492 0x16140cc88b311be 0x1b9c462838f0422) (w 0x38c4ae86010b4a 0x9b2124c00d0006 0x1ab43428e8d022a 0x19246268b870682))) (q (q (w 0xedc39b8cb31b86 0x161c12786010492 0x3417f8a6d01c6 0x237c2e888d30006) (w 0x2b6c6c64249847e 0x2c7c32581150f3a 0x38c669864d14da 0xedc1c782110b0a)) (q (w 0x92446b85831b86 0x1694462823f11be 0x25743738003001a 0x8461c78210847f) (w 0x1c6211fc4fd047d 0x265a124c6571f6a 0x28cc649424f8a0a 0xa5e00682ff0d6a)))))) (q (q (q (q (q (w 0x3252087c10f0b09 0x3bec18343378e2e 0x8fe277823e867f 0x84206ec3c501b9) (w 0xc646c642118dce 0x3d0c12284b5059e 0x195c1a08db1157e 0x41ac36c873114d2)) (q (w 0x238c2c185cb19a6 0x3417f84fd11ae 0x8fc53680e30006 0xbac26689968633) (w 0xbfc1a084c51a76 0x2954006800319aa 0x33541a0823f11c6 0xbae001800d05fe))) (q (q (w 0xbac36d86dd2009 0x36c40718cd314da 0x3417f8cd50682 0x172c11f88e30006) (w 0xbbc22842eb8b06 0xbac31186ff1982 0x3417f8cd50682 0x160c11f88e30006)) (q (w 0x188c07542eb8b96 0x172c2c18429085a 0x1c1a1adc23f11c6 0x14bc2608cf105da) (w 0x150c61a42ed8db6 0x36c41768d8d0cb2 0x29b435a859903da 0x172c2c1823f11c6)))) (q (q (q (w 0x2ff20f6c0e319a6 0x1ad4176c47900b2 0x160c001800d05fe 0xd760718cd30b96) (w 0x124c53c85471a45 0x2a6c468439f8542 0x197c731828d073e 0xe3c0f6835d1b1a)) (q (w 0x1cf446f85cb0b06 0x231411f88e305d6 0x34001895d076e 0xd6c0718cd30c66) (w 0x41a42608c0883db 0x398c146839f11a2 0x1ad4218865f050e 0x172c2c1838f14da))) (q (q (w 0xedc462873d11be 0x18cc006800312ba 0x1bec4cb80e319a6 0x7b4660862505d6) (w 0x36320f6c23f11c6 0x334c1ad81ed05da 0x1ad446b85830b96 0xc6400180e305fe)) (q (w 0x17ea0f6c4fd001a 0x1cc455742eb83fe 0x238c0218e0485db 0x161c11f800309fa) (w 0x63a001c4f903da 0x2d520f6c0b3074e 0x7b411fca73163e 0x8fa0f6c10102b2))))) (q (q (q (q (w 0x8fe36f815d1bca 0x19d218cc1db11cd 0x27bc4ec83071eb6 0xecc3f787f113ae) (w 0xd6e1c786cd19ee 0x26321aec00b086d 0x2d7c3e98e870632 0xe3c02181230542)) (q (w 0x259c4ba897d130a 0x33dc4a289811212 0x172c2e88003001a 0xdf41bb82ea8633) (w 0x1452007c00f163e 0x10441bd42eb94ae 0xa841ad437b8c96 0xe7e008876086b7))) (q (q (w 0x2e9a1dfcc4312e9 0xc641508603091e 0x26144be894516be 0x226a18cc90912ce) (w 0x254c4a38e7f13b6 0xc640cb8941129e 0xe7a18cc003077e 0xefe29d8fad0a5a)) (q (w 0x12c200ac015073d 0x1c3ba816f012e 0xc2c8088cee87b7 0x22c445587dd154a) (w 0xc091838f1c2a 0x2dc44584403801a 0x48c1c78e150806 0x93a201c00d0006)))) (q (q (q (w 0x100a127c5cb0b06 0x45c1db44038d9a 0x107e0068387071e 0x1f741db8633188d) (w 0x15f41838dc300ba 0xbfc35a86970d1e 0x17620f85d1001a 0x9b220fc57d2005)) (q (w 0x13a46848115163e 0x192408b86a50d5a 0x16143858d3d1b86 0x64c45b85d111e6) (w 0x9b627a8003128a 0x56c70f8c4f1845 0xbec63085410e5a 0x14742748b1f0bce))) (q (q (w 0x23cc35286ad0b06 0x12845a74431822a 0x10c46fc8e450b7a 0x13e42e882ff0d6a) (w 0x64c45b8585196a 0x13d40068003128a 0x276461088c08863 0x22a43fc87dd1396)) (q (w 0x38544be805d1162 0x151c21886330806 0x9b41db86cd1d0e 0x13e44b38981196a) (w 0x13bc4ba8123128a 0x2424373800d0006 0x1a5c610405d89ea 0x276418388c104db))))))) (q (q (q (q (q (q (w 0x22a43fc87dd1396 0x100c70a897d1162 0x1b3400181231302 0x165a201c00d071e) (w 0xc2c74c82c903b6 0x10c63ee87b3060e 0x61e183826d030d 0x1a641658f190009)) (q (w 0x107c40b400599ee 0x321424d868084db 0x1413686950976 0x2cfc3c681b512b6) (w 0x1f9c0c387d90fb6 0x203c418885d1146 0x64c67b85a50862 0x1603a86330246))) (q (q (w 0x1afc046846f2051 0x1c144858e450ece 0x18cc002897d0b06 0x154c0c988b70806) (w 0x1b34743838f0aaa 0x242402e8737076e 0x16140a082ff0d6a 0x251427c89671302)) (q (w 0x3400184ef12ea 0x1627a89850ba2 0x7147db83511a9d 0x160c64080ed1e4a) (w 0x3b658f858480bb 0x3e920dac4f511e6 0xcec02081b5022a 0x10635a85850ba2)))) (q (q (q (w 0x10a4237804d0d0d 0x23a4157864d0b76 0x1ab408a82f7036a 0x1419d805d0082) (w 0x13e42c286b50dce 0x26142e884ef11e6 0x37242e0400589ea 0x1cf419d80430c2e)) (q (w 0x26140028b5f19ea 0x13bc4ba84f90b0a 0x1b14111400589ea 0x161420e85850083) (w 0x6d61b182f0809b 0x21645ba889f15dd 0x180c1a5858d1052 0x13c4be857d07c2))) (q (q (w 0x3e9c0d581c51f32 0x13bc4ba8123039a 0x1d240da800d0006 0x19842ec86b514d6) (w 0x13d40268b5f000a 0x13e2c281150b0a 0x36bc1be82491925 0x6d665882fd174a)) (q (w 0xa5c52b83bb0a29 0x160c8358e0901d6 0x39b43d5834b12fa 0xc35a81b50356) (w 0x24245af866111e6 0x6d6444811512ce 0x736736834b0f55 0x317458f865718f1))))) (q (q (q (q (w 0x25f40e681ab05fa 0x1ad40da85cb0d82 0x161408a82a111e6 0x24240028193116e) (w 0x13bc27c8967009e 0x2514001804d16be 0x26347ff41b589ea 0x16940da83b70e92)) (q (w 0x1345af8661001a 0x251402789090542 0x40620dac00509ea 0xb0473681cd875a) (w 0xd8c17e82f70356 0x24241508115036a 0x13e44b38585009e 0x13bc4ba8123128a))) (q (q (w 0x14006800309ea 0x2d5c0c3897c809f 0x272c4eb83e103b2 0x1eac3d48aeb0fa6) (w 0x48c4c08e6d075a 0x6d61508003001a 0x195c70f825514e5 0x18cc20183b71112)) (q (w 0x7642e185bf08f2 0xb0435681cd0ea2 0xdbc0da81ab05f6 0x1b1c47986b506c6) (w 0xcec48481150542 0x13e44b38945009e 0x13bc4ba8123000a 0x1345af800d0006)))) (q (q (q (w 0x1f920dac58509ea 0x11e470f8541049e 0xba44f085c30f3a 0x45435a86ad0d5e) (w 0x4160828c92839b 0x26341db8657074e 0x2c7c1be8d9b12fa 0x6ac0ec81cd05f6)) (q (w 0x344798e6d0ea2 0x259c5af86610006 0x45419d89090542 0x2c7c32b8104839b) (w 0x387c2a0809f02ea 0xe3c1db888902ae 0x2cfc3fa83b3070e 0x6d40c988b7039a))) (q (q (w 0x1b1c48482a1022a 0x134027833b0d8a 0x13e44798945000a 0x1614001800d09ea) (w 0x13e0d78e6c800b 0x13fc42941058536 0x18cc65b857d0b1a 0xc24986030372)) (q (w 0xeda0dac005001a 0x137c2a3854f0e52 0x1435a86a7096e 0x73600680030246) (w 0x1ab470086c51941 0x195c6698cb71736 0x150404f81750c8e 0x140ab888917da)))))) (q (q (q (q (q (w 0x35f2124c585022a 0x39fc30585250a46 0x3c6c43a884310f2 0x9241db854f09fe) (w 0x252c006812319ee 0x124c03a8195116a 0xc00281971206 0x8d43d981048493)) (q (w 0x149429188751afa 0x33dc18c854f1e36 0x135420080050ada 0xc03a800d0246) (w 0x352a11ac5cb0dce 0x3ce2082c1051592 0x18cc3dd872b0872 0x252c77a866b10e2))) (q (q (w 0x19542a0839e849f 0xf1448c80d309a6 0x3a6c6b8868107d2 0x273c55481cd1626) (w 0x21ec43c887d13b2 0x33dc35a85a5049e 0x1d44a58585022a 0x22244a786030926)) (q (w 0x34e0028003076e 0x152429186cf0791 0xf8c4e98926839b 0x734069424f8a9a) (w 0x1b044a38603046a 0x124c4a582490b96 0x240c03a894f049e 0x340018123032e)))) (q (q (q (w 0x10420e40d3800a 0x13e608804e8083 0xdcc6be85230ddd 0x33dc127843f009e) (w 0x153c43a86cd00ea 0x2c7c3ce404f8246 0x334c519864d06f6 0x210c02789470b06)) (q (w 0xedc27f88970f52 0x1ad406985d1170e 0x23ac08a800d05fe 0x1044a989031296) (w 0x65c2c2840109aa 0xf0a027c003000a 0x1c2c11e874900ba 0x29ac0728fa711f6))) (q (q (w 0x45435a85d90676 0x15b400184d50082 0x13c2c28401000a 0x17608a8fa6809f) (w 0x160c0e280fb19a5 0x1ad42c28a6b000a 0x4542c240d38bb2 0x8d60cb800281f7)) (q (w 0x13c48f8249800a 0x6a45988a22809f 0x1465b80fb0d5a 0xcec35a84910bb2) (w 0x172069c0d30b0a 0x161419d80d30c9a 0x176145805c81a7 0xe040d4c3a70e91))))) (q (q (q (q (w 0x3ec3568fa705ee 0x29ac069805d196e 0x161435a85d90676 0x17602780050ada) (w 0xbdc1c081a9163d 0x1ab4219804f0ada 0x16146588005196e 0x6d439283b681a7)) (q (w 0xbec63081ab0302 0x17402785850d6a 0x32dc35686a519a6 0x153c43a4181800a) (w 0x60458f83a7076e 0x65c4a7894712a6 0x310c06981230d8a 0x161466981150082))) (q (q (w 0xc0278387000a 0x61a069c433001a 0x221443d87dd1396 0x124c30181050cd6) (w 0x240c4a7894712a6 0x95400a41059296 0x6062198f0d1112 0x41473a83b70caa)) (q (w 0x4540208c430246 0xc02e8387000a 0xa2c58f8633001a 0x4162198585009e) (w 0xa2c58f81150301 0x13c32a84330b0a 0x1640c5418181a6 0x2ce41ac848108fa)))) (q (q (q (w 0x160c0c083a91cc6 0x1ad4069828b020a 0x3417f805d009e 0x153c43a8ae880b3) (w 0x3ce45a9405d8246 0x3c341be82551662 0x1741db8115032e 0x1b1c08280411886)) (q (w 0x10cc02c85cb0d82 0xe1c00285850d6a 0x1060068003009e 0x3ce445a8d6d0e71) (w 0x31343248197032a 0x142c284330e6e 0x16602085d10006 0x12f44a98dcf1885))) (q (q (w 0xe1c0028585032e 0x161db800d0006 0x1202ec01106b9 0x16027804100b2) (w 0x1600282491409 0x25d2020c63b1c95 0x250c027c4f5032e 0x1416c805f00b3)) (q (w 0x34e27780030282 0x275c36b81430611 0x2b4c3d587a914b2 0x1b5a082c0750586) (w 0x36e46a241819652 0x1a40c041878d9a 0x8a4184406981ea 0x6a616187dd0fa2))))))))) (q (q (q (q (q (q (q (q (w 0x1f4442c88a3066d 0x6d61b682e10f9a 0x25d20c0c0750301 0x250c27784f5046a) (w 0x1f2c69a422989de 0x9c43de42358dda 0x2d6c752866b0ce6 0x1f6452c89d910fe)) (q (w 0x392124c6030faa 0xc2f9890d0372 0x1b3c23141b98452 0x12ec288875a84ab) (w 0x2adc0d881530b6a 0x1ee43de811b0f26 0xc240ed89cf19ee 0x9b6161812313ae))) (q (q (w 0x38aa14bc4f51301 0x2a2c25c892b07c6 0x6843fe8b0f03d6 0x1824079875d0e9e) (w 0x3a9469a81b10dde 0x9b41b48e930da2 0x275c40589210cce 0x1e1c3c58a5913b2)) (q (w 0x1d41618cf70f12 0x19cc22181ea8597 0x125c405887f1746 0x182429442e98546) (w 0xba444f8ea50dde 0x66e36883690336 0x2054292860913ed 0x66c249824f0c8a)))) (q (q (q (w 0x6843fe8b0f0972 0x1d3c3cb88711072 0xe243a987570eba 0x275c71c86670726) (w 0x48c03a82c319ee 0xb2c4ad80f501e6 0x306a0cdc6d10472 0x93c291892b0f6e)) (q (w 0x137c0d08d288473 0xfa425c886f0eba 0x1ff441b8a8b0a52 0x19a410b41a18dde) (w 0x1d3c1f481df181e 0x1bbc30482390342 0x225c3d488051d4a 0x33dc1b486d10336))) (q (q (w 0x3cc09180750586 0x66e165895b01ea 0x1fec3ab83e91515 0x1ea440282171dbe) (w 0x1d467b826d0df2 0x24845498e6c8343 0x68211cc29b035a 0x66c4ad80f501e6)) (q (w 0x66e16182390596 0x124c130856f13ed 0x172c14b82290006 0x17dc2f9898f0b06) (w 0x342d2819b0be2 0x66e00282290006 0x13d44c081971295 0x2a946b541a18006))))) (q (q (q (q (w 0x22ac5a88523149a 0x210c2b9843f0726 0x373c1ca8dbd112e 0x33dc36684ff0a9e) (w 0x394481429b8926 0x172c66986330536 0x34002819b0342 0x251c00181970452)) (q (w 0x2a720d0c003032e 0x37d46a381870cca 0xa6e366812306da 0x5a165c1a1213d) (w 0x15041a9810305d6 0x3ac00a83bb0c4e 0x382445b84611112 0xedc835908909ea))) (q (q (w 0x172c47c81930536 0x66c0d082cb0b06 0x1416c800d0d6a 0x8a433084f901a6) (w 0x9543e3419b8006 0x33dc1878d35046a 0xf64040803c8343 0x5bc5f98159002e)) (q (w 0x27c0d080f106a6 0x195400a84390a82 0x22dc1db88891926 0x64c14d81ab036e) (w 0x1416182d9036a 0xc11480d3001a 0x25144c0819b0c06 0x9541b6894484ab)))) (q (q (q (w 0x1240724255800a 0x1400184930372 0x952024c6030452 0x6e60cd804909ea) (w 0x9842b780df01cd 0x243427a89090926 0x135400180050372 0x37e0cd86030452)) (q (w 0x39e84489a30005 0x38a44518c2902ad 0x3429085411e1e 0x222411480050006) (w 0x68441e8b6c82af 0x3ac449283e900ca 0xc241d78389071a 0x6dc1b681231c72))) (q (q (w 0x6e61618603036a 0x34d41e280f11c01 0x6e43ea8a591826 0xdb414d83b702ae) (w 0x12427a8981128a 0x37c355857d01ce 0x8a4001800d0b4a 0x1260cd8603000a)) (q (w 0x176400181972111 0x1242ec89030092 0xc0c29487ea8093 0x272c42c887b113e) (w 0x20e421184250bea 0x77c07987570df2 0x8e4034818106d2 0x1240d98841020a)))))) (q (q (q (q (q (w 0x48c1618cf70336 0x198400680030452 0x17ac4b34049800a 0x12427c800309ea) (w 0x1bc410d81048093 0x1d5c1f188150a16 0x1a3c34a900109c2 0xee42c8858d078e)) (q (w 0x6a4418885d1146 0x60403481b301e6 0x48c1618cf70c06 0x39e188895281bf) (w 0x124082cae916bd 0xd02024c00301a6 0xbfc3858cb301ca 0x3400282d90282))) (q (q (w 0x26bc0018b5f0452 0xeda0abc0d30092 0x145af815701ce 0xc114812301a6) (w 0x2a442da40d3801a 0x48c67b87b90236 0x25044a5895b01ea 0xb0c3c387c71242)) (q (w 0x8a400684f9000a 0x68a073c0d30006 0x172c4b7899100d2 0x169407384ff0ba2) (w 0x48c27c82c319ee 0xe4c2a78a4b0092 0x141148dcf072a 0x1a6006800301a6)))) (q (q (q (w 0x1242e885d9121d 0x16d454883f481cf 0x46e091806b00ca 0x764319845d1f29) (w 0x22bc5718dbd0fe6 0x1d5c514803f07d2 0x169423587b90b6a 0xe4c09184d519ee)) (q (w 0x225c21f8dcf072a 0x13fc421854f0d9a 0x1bb20abc0f501e6 0x51a0c0c3711e9e) (w 0x48c2d281570236 0x1e843dc87870a9e 0x225c3e381810eee 0xe5416186cd09fe))) (q (q (w 0x252c4a08dcf0726 0x1403480e71496 0x8a427c8003001a 0x9b2034c0d30092) (w 0x2aea073c2c31242 0x276450b8c95088a 0x1f542a9855504e2 0x37d46a38e87030e)) (q (w 0x48c67b894506da 0x142d284f50d9a 0xa5c0018049001a 0x8a406983b700d2) (w 0x1242e883d480d3 0x2b5c00140d38006 0xd04659411b8092 0x50417f80e50236))))) (q (q (q (q (w 0x1c2c006800505b2 0x396001822900d2 0x32cc072821d097d 0x28a427183e10c92) (w 0x45c1c38e390fb6 0x1a946848547000a 0x3409187371b86 0x1a406980030452)) (q (w 0x50417f8cb30682 0x1a4006800505b2 0x1240728b5d0006 0x1619d85848007) (w 0x3675589f11351 0x19b4339843d1ce1 0x181c0db8b7e8093 0x78462a4069853a))) (q (q (w 0x3961c48c3681a7 0x2d415d83bf02e9 0xbc01a80d10166 0x30fa01ac0970072) (w 0x21a44d34039989e 0x321413a41179162 0x180c3048c8e8237 0x19cc31c82a682af)) (q (w 0x17f42c2419b8cd6 0x6a62b48ee68347 0x51a0dcc5692015 0x16120efc06b01ea) (w 0x18c42c2421b950e 0x8a61688584843b 0x161211cc7371a29 0x45412c42559646)))) (q (q (q (w 0x9661d28b90822b 0x1612130c37d0b09 0x6f42c241c98392 0x9b617a8584837b) (w 0x161214dc2f90b09 0x27042c242a78652 0xb2e17b85848577 0x1612168c3310b09)) (q (w 0xbf42c242e985f6 0xbc64f9858485d7 0x161217ac9c30b09 0x4042c241118222) (w 0x3fe07f85848203 0x1612086c10d0b09 0xcb42c241c38386 0xbe6197858485ef))) (q (q (w 0x1612166c2cd0b09 0xddc2c242cf859e 0x7160e2858485f7 0x16120e5c1cb0b09) (w 0xb641a441cf839e 0xc3e16c834085fb 0x74218cc2d90685 0xb641c241d185b2)) (q (w 0xbbe17785848653 0x1612196c3810b09 0x2c2c2c2432f86fe 0xcde59b85848663) (w 0x161219dc8550b09 0x10542c243419632 0xd2659885848687 0x16121a8cabf0b09))))))) (q (q (q (q (q (q (w 0x2ebc2c24359976e 0xdce5d2858486bb 0x16121bbc8230b09 0x1f942c2437b97f2) (w 0xdfe63e858486fb 0x16121c0ca7d0b09 0x23b42c2438597ae 0xe5663085848727)) (q (w 0x16121cfcb170b09 0x362c2c243b799d6 0xf0e6b685848773 0x161219cc3390b09) (w 0x38dc2c242238446 0xf5671785848793 0x16121f4ca630b09 0x3d142c243f5977e))) (q (q (w 0x105653985848807 0x161220fca4f0b09 0x3c142c244239e66 0x10c651d8584884b) (w 0x1612084c1090b09 0x10742c244379712 0x110e6d88584883b 0x1612227cbc90b09)) (q (w 0xb6402f44519e3e 0x115e733858480bf 0x1612230c9950b09 0xd942c244638a32) (w 0x6e16c801a86cb 0x16121a9c2d906a5 0xb6480a44699aae 0x2a6054858488db)))) (q (q (q (w 0x1612186c30d0b09 0x4f42c24479995e 0x97616c825c827b 0x1c0a070c0e10b09) (w 0x22342c242d985b2 0x120662e858488fb 0x1612243cdaf0b09 0x2e0c2c24491981a)) (q (w 0x12ae5cf8584892f 0x1612037c06f0b09 0x7b42c244b19902 0x8fe11f858483db) (w 0x1612007c00f0b09 0x129c0684115822a 0x12f60d682e6896b 0x12fe29885410029))) (q (q (w 0x1caa262c0f5205d 0xd1635c872f068a 0xe4c175852119c5 0x131e1b1834a8727) (w 0x10521c9c6030726 0x10aa264c0ed16b2 0x63441980af02b2 0x3da45bb81b90322)) (q (w 0x10ae21986bb074a 0x132e16782fb05d1 0x3b413d8285019d 0x133e1b9859e899b) (w 0x1d9c3a684f30bdd 0xe4c43d44d98e4a 0x379426c86331cb6 0xb3449b899f1336))))) (q (q (q (q (w 0xb2c21886a90d5a 0xdec0d586e70542 0x180c488836306da 0x35521c9c9ad1326) (w 0x84c0e481d91ed2 0x266c3d9865704b6 0x18cc72d8b7f110a 0xb344c9860311fa)) (q (w 0x23dc3d5425b8356 0x25c40ba8e6d0a42 0x96c395874d09e6 0x1a9c1bd81ab0e5a) (w 0xd8c37382a10d4a 0x180c48888e106da 0x96e1d289ad1326 0x1ecc73681ab06f5))) (q (q (w 0x396c279888512e2 0x26ac39486330e9a 0xa8435d83a504b6 0x23841b683630dce) (w 0x96e4d689111326 0x96e12d83470725 0xe4e1b881b71951 0xc72236c46d0b41)) (q (w 0x10ba18eca5913b2 0x1a8c14d44d982b2 0x13860d68ed889bf 0x12446b986a706f9) (w 0x124619680fb0a86 0x3964789836b1d61 0x50470144e58fa2 0x50470244e992f6)))) (q (q (q (w 0x3960728f3089ff 0x421a282ce0312f5 0xa0439745118452 0x1a5c2d6881e8503) (w 0xb9c17181ad0362 0x145e14a8f4c835b 0x17626184c100b9 0x261a28cc69f1861)) (q (w 0x13cc507851f97ea 0x14b6200852989f2 0x23844a88197212d 0x2e02299c4fb0a63) (w 0x158e37986ef0cc6 0x273c53787af09b9 0xfb62a6863707da 0x27bc4e7854f1459))) (q (q (w 0xd9616883648b0b 0xba22c5c73b1a15 0x72c17445918392 0x16b604f8c768b2f) (w 0x16d61e180971845 0x97604f807f04b9 0x2d422dbc54118e1 0x1b343e88e6f1146)) (q (w 0x1c0420b89088b77 0x1acc17644179222 0xb84128866c85db 0xcda170c36b053a) (w 0xd641a882450396 0x4440ba41cb85a2 0x1224335436b812e 0x1d0419687088b7b)))))) (q (q (q (q (q (w 0x157e2af906c8b83 0x172e4b88ccf12f5 0x12422e8c4731891 0x176611187410e6a) (w 0x45a2edc4f51359 0x45e1c78d470fba 0x26b408b8f8f1369 0x3ecc78541178a6e)) (q (w 0x340a2f3c74118e6 0x64c27188bd0a8e 0x26d46a387db1452 0x45c3a08de10bce) (w 0x23844cd812307ce 0x13d447e84f70036 0xb6c2ec87c30a6e 0x18d426b87e0822f))) (q (q (w 0x11bc79d42db8246 0x134c26183c100ba 0x25c04f8a531efa 0x21c1568dcd018e) (w 0x23f479780b30086 0x3c4c41844d78a86 0x4947e989c709ba 0x26d44df83870622)) (q (w 0x185c2b38b970a8e 0xfec3aa8d5b0512 0xf84237809f1582 0x3cec52d80c70586) (w 0x82c1568dcd0672 0x2cc11e898712be 0x13542a188fd1e5e 0x1e401f84d70b0e)))) (q (q (q (w 0x1e74419428987e6 0x27c067832d08de 0xe84449827d0632 0x150c47e8f2f0166) (w 0x160c236832c84fb 0xfec208841b0c46 0x6440dc815d1bbe 0x2cc13e818919c2)) (q (w 0x1c2a188fd1e5e 0x6e46ad8ac084fb 0x3b74141827b19c2 0xfcc03c828904fa) (w 0x150c47e8f2f0166 0xc6213ec4d709aa 0xcb44dd8cbf1b22 0x22c4b086231c02))) (q (q (w 0x6e40ac8ddf0822 0xe9c6ad81890322 0x2cc120823d1112 0xa262a188fd1e5e) (w 0x15ac4b0847115d9 0x6240c8815d02b2 0x25c1968b4487f7 0x150c0a688930632)) (q (w 0x1dbc4b0414d8742 0x171c65f86a10d46 0x40e44cd814d0b06 0xa0c1d0828b126e) (w 0x2cc14489b507f6 0x13542a188fd1e5e 0x66445e827d09ae 0x100408584f7130e))))) (q (q (q (q (w 0x3f44b0414d882e 0x11bc23b8aed0513 0x39a469c428b87fa 0x171c7c9899b0356) (w 0x1a8c35683870506 0x6244da83a9095e 0x151c6ef847101de 0x2bcc07e815906c6)) (q (w 0x25c04f89610986 0xccc52d80c70586 0xab46e68d1b0672 0x9f4145814d010e) (w 0x23f479780b30482 0x22f426b84d50a86 0x42c27b89870332 0x1a9c140414d8802))) (q (q (w 0x31c44989b50d42 0x25c18884d302f6 0x52420e893707ba 0x4640a581311efa) (w 0x3cbc05984d7029a 0x261c0cc88bd0a86 0x42c47e840109ee 0x21c04480428297)) (q (w 0x107c0d189608087 0xb3447e8da901da 0x3da2044c2f71dee 0x2582044c089111e) (w 0x53620b808100f6 0x281c099814b12f5 0x2cbc2a78e2a8267 0x1b3461c87e70c7e)))) (q (q (q (w 0x9f621184168297 0x6c40d6893f07d5 0xb9c34b82c5058e 0xd3c19441ad85c6) (w 0x250c27482268503 0x5213fc27f044f 0x1b648078b912092 0x105a145c7310d66)) (q (w 0x71420b42338466 0x3fc114829a838b 0xce6250883281ff 0x40a41e18cab0829) (w 0xfae7be8190869f 0xb2a211c41f12c1 0xa8c5dc446d8d52 0x262c4bf8967116e))) (q (q (w 0x1f420b44d7930a 0x159e0f08af880fb 0x171e0d988f51c85 0x261a117c22f082d) (w 0x6f41ea45d98006 0x6340578fc887ab 0x8406a45e78322 0xc8c0f780ec8043)) (q (w 0x35617b82cd1d8e 0x105404b802d1989 0x4dc1a083491032 0xe1410e83230806) (w 0xe9435d82cd05a2 0x17d61bb80c68be7 0x33240bd45f784f6 0x17cc47045f98ad2)))))))) (q (q (q (q (q (w 0x29b40cc83431166 0x17cc16b88d48be7 0xb3475f45f38686 0x17ec17b8a268bf7) (w 0x8744c345fb859a 0x17cc0cb85fb074a 0xedc05985f48bf7 0xb3418b8ce7040e)) (q (w 0x3d6404b81110276 0x105407685908beb 0xc8c16889868bfb 0xe9435d82cd0bea) (w 0xbdc06a82f48beb 0x22dc7ac83a50bea 0xf5420a42f58d76 0x354763832303de))) (q (q (w 0xe9435d82cd05ee 0x37bc5c8800a81ab 0xf562b0873b0b16 0x18c2bd84490791) (w 0x196c2fe45f58016 0x2d9468986a70bea 0x17d608880090ac2 0x2f414781770121)) (q (w 0xb40e78415072a 0x44400482e90392 0x120c04184ea805b 0x24cc0488dfd02ee) (w 0xb407680bd051e 0xb600485610e2a 0x105407680a31559 0x444004802d1f62)))) (q (q (q (w 0x15841ea8b770bea 0x116c186862a805b 0x44400483d91c02 0x23c01e4083814a) (w 0x17b404184a50892 0xbbc27980a50222 0x18c052817504c2 0xb4418b802d0016)) (q (w 0x44406a8dff059a 0x4dc21783d516ee 0xbd42b086bb0276 0x5040c981970bf6) (w 0xf22005c3a50be6 0x11b40c78c1702d6 0x26ac14286a70902 0x2c1918bb304a6))) (q (q (w 0x4dc06a842f0222 0xb342b083a50276 0x65c2fd82f50d76 0x1322005c5f30326) (w 0x1bcc36585211bca 0x1462016c60315de 0x21fc0148e910c66 0xb4451889f0f66)) (q (w 0x180c4b885ef00ea 0x22f412d899309e6 0x10cc05486bb0542 0x38422b84170006) (w 0xe94179856119f6 0x372c6f24029859a 0x37f401a8539022a 0x22ec016c23f012e))))) (q (q (w 0x38401484330ac2 0xe9422b82cd05e6 0x22fa014c56119f6 0xa42198561005a) (w 0x115c16682f301c2 0x37fc2b08cfb074a 0x4dc21788e10326 0xb3409883a505e6)) (w 0x320a014c00b0006 0x238400580290006 0x14c00b0006 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,136901614182452),(5,1148544361098125364),(6,38388006967746293205286972),(7,77077544414117043821928500),(8,119860593524871),(10,14631420108),(11,1008886589873487968),(13,1139537709519003701),(16,166646381895917574),(19,589413590693635770808459619814562303377413),(20,9408663719896697806900),(24,8117486230121823289488),(28,72845455315074671814230149),(32,2576175538829833561149505236582446),(33,9335079406134445023319),(34,1445725307763671102),(36,61146779985817524549330004855967055916),(37,1022627332297918447693611843624),(38,16980582452),(39,1121513960731320345),(44,136903559659545),(46,14161658060),(47,9335092916379678318617),(52,34156213151735781605679149),(55,103365100068916),(56,1117002668414541833),(59,487341180580489076776048147448436835418128),(62,84121834545192),(68,1116997173474828340),(69,120958896709766),(74,138554371768461),(77,8707854109071897665669),(80,4612122919274396909628),(84,127008962437172),(85,136904499298376),(86,1720444882952609847),(92,837764099563708551),(93,1540300897656692758),(95,172884213550897369328041028769204102643736),(101,8301967175058919096456),(105,89464680079549716725309476),(109,155037179535383),(110,15385471835327418900572),(111,20771479608898340068388040859938267161),(112,10000318516),(113,16710893592),(114,2150183025642303247206571399487492),(115,562197647966791730944219014152751562432537),(116,12618144956902162448454),(117,8707908163813708087502),(118,103915527094324),(125,1220660),(126,122060555886739),(127,828752501658509364),(128,10000425012),(130,138555176222745),(131,136349710721158),(132,6789185535631103828020),(134,84122639835188),(135,10268876852),(136,10000310324),(138,990887586405908532),(139,9335079445721493610551),(141,32705068839447375633198688172007076402433165434946),(143,115461875015701),(153,1139547055435472961),(156,71116253667620108876413680918311673876),(158,9335083923479846879284),(165,2341937568904152678801177276535324404637974842568505573441),(166,1116972981668618280),(169,421967749017621098016838501415330152333316),(171,812186593374793230411010482246),(178,1117015866313211991),(179,72845971923003323599675537),(182,136901411913752),(188,8855513638850856026253),(189,1004423673317326988),(192,114859316620756203868667949),(195,38388006954214600514904086),(205,61150653938432733937399144193888419856),(206,99139185689483229163495449),(207,995415378241978392),(208,11419185926184075777301080234253493777260662169620),(209,846777896961876020),(211,1153061709319971057),(212,9408965512752537256086),(214,3992252637190523769439517654388392242075475988),(218,37782916814576383022219300),(220,1148531717184864401),(221,10773348923201055662084),(222,95119098552372),(225,92919806599220),(226,125905154768936),(229,5132066198220824089491154436014132),(230,4612172460519565484112),(231,125905155432500),(232,774711505958502453),(233,8523224525002509697087),(234,1026915284316102788),(235,945889557857517472536567668761),(239,10330505473188882989061),(244,262460819745340580137078677510),(245,1459221259950268420),(246,9408839365779455615028),(257,819750800968704134),(258,1035927981531660455),(259,1035923583082487942),(260,1035927981732978822),(262,130868618329269356340879401),(264,314474553042879622396837797929),(269,3732404118460760474107254697328692),(270,1121500773102043188),(271,12617996332615961337863),(273,17181941812),(275,14362091606),(276,12013690932),(279,8560118003803140194344),(281,8560118009300698333224),(282,37783433354932895636430868),(284,1148554810352066750),(285,37480611406062145702838309),(289,549710061984640713080221843590),(290,102266259734690),(292,1000349550337257283003001471029),(293,31133566345106709893292054),(294,114859759342613973703311405),(295,3579060206902842671112),(298,1121499673590276148),(300,1153061708849963191),(302,623984953737760725261033185333),(304,12684992564),(306,932341891499958408),(307,14093884498192760496175),(310,846777896962129972),(311,255046176163273525740431646761),(313,11363757335096324431892),(314,487305287043602413890328299680920874065986),(315,1720444885033271343),(316,16644251744),(318,1031427681042202664),(319,16711860310),(320,1135012122142801973),(323,628947897750361596845895565510),(324,9150584980633761661060),(325,1148557009912373438),(331,16710983776),(333,828760198978109492),(338,314470925933311835586848563217),(339,101166680678452),(341,277330607695589446404865884176),(349,9076653869361651695668),(350,9408879933364500881543),(351,1071984270166769830),(357,846777896961998900),(358,12282388532),(359,12550823988),(360,136901614297140),(363,15100739608),(364,9298240007367075987509),(365,314470925933311835586848808985),(367,11363464595622852853780),(368,911216960371609801127262306349),(372,846774597487591476),(373,846777896022474804),(374,9408979025201693687970),(375,103916265316404),(376,103363959160884),(377,1040435979809603719),(379,101717107875892),(380,101717107744820),(381,12685107252),(382,1116994423688986677),(385,1657456611449118793),(391,833265997897203765),(392,38386973832963681350492182),(393,139654687866976),(396,1116994424628641845),(397,1387141674270367780),(398,126035128867268016761905172),(400,855785096552431766),(404,1135011022429847605),(406,16980090932),(407,139100905906228),(408,846777897297674292),(411,1121499673590530100),(412,9150670547930928742545),(413,9076626847211917049908),(414,1121498015665127448),(415,1000349247404609903721661693974),(416,1121496923536261172),(417,140200014716980),(418,631424382291869186307911303358),(420,828760199582089268),(421,15385147569556372815908),(422,128150638163960843855085594),(423,77077913267913930558210100),(424,1139514621251829812),(425,9298149899635568771125),(426,1139548160517578940),(427,1153061709319733421),(428,9076626847213594787892),(429,21104030014087648528573044235503476758),(430,8449437545956878884916),(431,9408879910273146044591),(432,135802438254779),(434,9408979025199075967028),(437,990895281846394932),(441,1022418281489924148),(442,11363649248705133256724),(443,68915560921586090655162420),(444,860288146155643045),(445,74960337548573631176671284),(446,8412706204991721275444),(447,828760199649312820),(448,1153060609606819892),(450,1121500773101920308),(456,1008906376451637273),(457,4612194981816908029997),(460,277331515939669825596911108140),(462,1148522920622260386),(463,1031425482019938356),(468,1144045709810942134),(472,1144037465621446861),(474,136902620020760),(475,1031425481684066356),(476,136901479923764),(477,138554573168781),(478,131956428636185),(479,15101305038),(480,950348591616016516),(481,9408924942419719495732),(486,1144037459110666265),(487,13503584177088541343790),(488,77380587593332631518183569),(489,123709756194958),(493,594277717488728213053628383365),(495,1026932878649892996),(498,13208377720165357969481),(500,139100503089204),(501,9150584964141087309956),(502,15237519568273341603919),(503,463918594066161671),(504,2924887),(505,828746454008995975),(506,8523251547150365147188),(508,886442146226130697281895981126),(509,42208019458414606720612640123595636870),(510,963883583378350214),(511,1035945575462789254),(513,684629065969598488),(514,37783433354953239219011661),(519,1121522757898346561),(520,125908712800453),(521,13577880060690088665136),(522,1148513574035144756),(523,1376296),(524,314470925933356879279032705049),(525,1148557006959247508),(526,16980049972),(527,103366442246196),(528,1761304),(529,9150431838453946679348),(530,9408979013656686829620),(531,15053020595190753755202),(533,631424382291833152560337920132),(535,9798992004),(536,1112492474402766900),(537,163),(538,8449626720234194182292),(539,1139511871801598004),(543,114860939934234693262360653),(545,9335097462319832473652),(547,129661463572743782413180940),(551,77078171616918100075774004),(552,77380661411837422215725108),(554,122058542899342),(559,1657386791655301168),(560,828760198239199284),(561,1044961019980455988),(562,108097937136992260),(563,15237582624165011775561),(564,990907379897016372),(565,1842030525603495980),(566,1130506872912248884),(570,932341889620869256),(572,8892375604550803234868),(574,1139534410716119092),(576,1130504672546816052),(579,950360687451996212),(581,1153060609606402210),(582,11990861078954968186946),(584,1144053409681014836),(587,100616321048628),(588,16644841496),(589,2271892347914856037619194541916176),(597,8560320677882342178868),(600,1085494519158644788),(601,1148554810352246968),(602,8892253978218370007176),(606,11363464594522804396052),(607,1810638),(610,11363433067675876794373),(611,15385435806530399936548),(612,77077138351540447627845684),(613,102815344263220),(614,62871116241410787239854132),(615,70126147029240944149037108),(619,42207857213996080662117167804149211144),(620,10402971780),(623,1112490274037334068),(624,10920963413135516311560),(626,324018750575533299625196843059971100861293675057135622),(627,136904230830166),(628,14362550358),(639,1253462),(640,6443040792),(642,14362001432),(648,82473305399348),(649,1387141674538803220),(650,936828446482432135),(651,13577312601638340780073),(652,1148548762098712766),(654,16779034843),(655,16644833305),(660,1646664),(661,8377207150223629689048501349703702),(662,201),(664,16644645016),(665,2031817),(674,68625127698899583332016240310006505542),(677,74357461319989076585472166),(680,14093884496543895789647),(684,1148550411634614491),(687,1153045214430617745),(689,7708202052238864384415947920293948),(690,38388006967746290789048373),(691,255039829302720546188015509512),(698,1148557009912471759),(699,108097937137016838),(700,1031414484353220741),(704,80273342496832),(706,15237582622516415488022),(708,38387195238940657437827097),(709,1148550411231813822),(711,948300458099523999769880616984),(712,6936777507566152359988),(715,8449455560357066211380),(726,1085481873164329105),(727,31133049903827740552118294),(728,279807698139001512914401493030),(729,4685936919365754150934),(730,77077913263410330930815028),(731,112712559526033),(732,1032519373351505834276999733268),(733,420610109544294034534921802653665629536309),(734,13577312605488510787657),(736,9335137998564702781492),(738,13134545706772720951337),(739,30527590793275403088855048),(741,103372308125991632708026390),(742,5030631864864080937448332884230327),(744,9076843046387410673871),(745,1121496367135899673),(747,16710893640),(748,15503982688),(749,16107970672),(755,9150584964140886007940),(757,109957672927257),(763,310368094486501170988467951046497781514292),(764,9408843863331836100741),(767,3948067158065498464297),(770,4549872033103966266778950729439387015143039042),(773,13577366650331427348521),(774,1540282755446136851),(778,307042076661112988414421516332),(784,8892321549808993599661),(789,1135039063399366828),(790,279807698323495988993156718633),(814,77078356174462170967818414),(815,1144046262788145326),(819,11437373169107428777991),(828,15101132872),(830,9445881522746182525024),(833,77380144857964065217847501),(845,1927607717301207090),(873,107605761594955099728412677),(874,15385156547615750807578),(890,63477573991950504935607605853692813374),(892,2150098843603716459575852614696964),(904,936832844864520327),(905,140752589643984),(912,631425288912419899384035377314),(917,1153061708313116862),(918,125355601207437),(927,38387896273771052065546287),(936,10920801280799883444249),(937,14499438108649850052614),(939,1787965337157812228),(940,15237433991081509568534),(942,1823994134176776196),(943,1842008532686258180),(945,15385147558008749203476),(948,139100905914530),(949,1751958533056086060),(950,34156139261156903927382064),(952,15089733919008555704326),(953,3318029),(955,1769972931565568044),(958,3252501),(966,3514649),(967,3547417),(968,3219739),(970,3350811),(972,103366625956763014963183620),(973,68009715093579065745014919),(974,14698381460),(975,3350821),(977,3252519),(985,3547433),(986,126035017979635242799349786),(987,14352044320389790793794),(988,1783483730447679532),(989,14499618272979467206722),(990,1819512527466643500),(991,77075810226508334890238102),(992,14794766178158820032578),(993,15101247574),(996,15237506057473788264470),(1000,3547445),(1003,34155733401252737667211269),(1006,3547447),(1007,14942340130748496445506),(1008,4685981958111276752969),(1009,128452427041132916653998094),(1014,16644841558),(1020,3547457),(1021,3252549),(1023,12618036865012607426579),(1028,1481746407194722384),(1029,3481929),(1030,12101573059248230899720),(1032,124826092304153396034289690),(1033,15385134050510213914643),(1034,14610298737421724516418),(1036,684627416702812184),(1038,15385039458423552778281),(1039,51177427936563469212387987540404125700),(1040,51177427936563469212387987541813526534),(1042,1499283),(1043,105015844151461),(1045,9371945888628964769934),(1047,1544804499565822014),(1049,136354073264332),(1050,1116993323170717828),(1053,12876304794493026664514),(1059,1589839394113216572),(1061,3514721),(1068,3481957),(1074,3481959),(1077,279805582297442758076450619465),(1079,1711436584253612092),(1081,138555176222744),(1082,38388006882169101574660118),(1087,3481969),(1088,1107986675685154966),(1092,2089179),(1093,111225787599526599590420497),(1095,100616656429108),(1098,140754468831420),(1100,1085481871016599694),(1101,14020097521898996146268),(1106,3137845),(1123,8892344049661161619596),(1126,548888),(1127,633902378359595187678180262094),(1134,1139543212379906212),(1139,21104029996757999467943174895263260718),(1143,8194355942810861777645007886712854),(1144,103366643581068),(1148,16710893632),(1151,4685981958111478079561),(1152,1720444884026400827),(1154,279807093676109723846278717476),(1162,38388006967746293205286953),(1165,1148550411634647175),(1166,38386973832963681350492185),(1168,11363757328498919055401),(1169,9408920425622596403252),(1170,37783101282035263670394928),(1171,12101501009351378804744),(1176,8560320695475333529748),(1178,72846488539946319787450513),(1183,2150190453584585897409895756611588),(1190,1010196854899879905402200621122),(1195,60450460408816211336028227),(1197,84628017435285879810891796),(1198,16710631448),(1200,136349240836228),(1206,936845491261546632),(1209,628943060570866151695617171481),(1217,2576175538225075449395465035399212),(1232,37783470270965980770877486),(1236,14020097521898996146236),(1237,1148555359906676919),(1243,61146779985817524438604509915531132972),(1244,12618036868861838114889),(1246,139105000063164),(1250,1720444885033271358),(1253,3416421),(1255,3383639),(1258,31133308234815862963617800),(1259,3383607),(1260,3416445),(1262,3121495),(1263,1657456062096048176),(1265,124826276857168573095288894),(1266,12655038443398636167190),(1267,124825391327875845084078121),(1268,8377269068686499480202566817071126),(1269,1396149973036736534),(1271,3383679),(1274,3121521),(1276,101709120864280),(1277,1148557009912430812),(1278,13245217148622694719493),(1279,1153060609405583580),(1280,1612349146651205702),(1281,16710697024),(1282,589888),(1284,1253448),(1285,136899398795288),(1286,10201137176),(1287,589848),(1289,1157565308677881920),(1290,1157562001888608320),(1292,1148557009912299708),(1294,101715093651496),(1295,26296424243129542303227924),(1296,31133049917346786107006998),(1298,1148519072331514006),(1299,1148519072331612310),(1300,3514711),(1303,255046176679795871702692831273),(1304,792725353370058887),(1306,1335449),(1308,1992356458997280194564),(1311,1157562009606127680),(1312,945863872684991332438596124734),(1314,3023207),(1315,136349710721076),(1316,12618036865012607639574),(1317,38388006895679900658098201),(1318,262470492037476332793191841836),(1320,950363987329343654),(1323,9076843046387410083975),(1324,3416373),(1327,887312491557822598),(1331,120959433859220),(1332,1148557009912398008),(1334,1335320),(1335,3383655),(1336,1477231810236194886),(1338,262469585527588075255755751428),(1339,38388006967750141026107440),(1340,38387564232372776082063408),(1344,5152286701149666042906178862850184),(1346,1715904446934171668),(1348,1391681012522254396),(1349,99143871148959455724503044),(1350,4686036004055584063548),(1354,32947139726638968994381890),(1355,140202430939286),(1356,76775054650753708889129102),(1359,37783433282875301464260644),(1360,1148553160883421371),(1361,10920927384338698674214),(1362,3449175),(1363,74357719601440902302130351),(1364,3449161),(1369,38387896201690914952200230),(1370,11437553318590417379366),(1373,1711437685778513980),(1376,594278926303840326245927731336),(1377,1661854653530554376),(1379,3449129),(1381,1044961022799282309),(1382,1711436584052031547),(1383,9445818464106941382829),(1389,8892371100950639263949),(1390,1148555905367113890),(1391,14020088513050473668653),(1392,3800421130838347137049),(1393,28412966809694825110355993),(1394,136901412061238),(1395,40877614983828106289944744062851145801),(1396,138546787393561),(1397,15237402456538739040278),(1399,14020088513050473963580),(1400,255046176679795866753950859272),(1401,14765490323),(1402,3514697),(1403,1148557009375502524),(1405,279803768023161519357078847496),(1408,936845491127328910),(1409,140202632241302),(1412,1711436586065436741),(1414,126035128835757662777286697),(1416,9408771817283609903246),(1417,99136086609449551411879961),(1418,1711498158918287452),(1421,12101573072442572193860),(1424,104463672172686),(1426,6652877960071084024494451570294788),(1427,633901773380108981307044020374),(1428,1391626030229389320),(1429,76473745681695617339662520),(1434,8228040575630760312968),(1437,137454054760658),(1439,3481897),(1440,14508622630532926236950536),(1441,1616862093402554462),(1445,9445881522749001547966),(1448,14020088513050473570349),(1455,138555176222816),(1456,9335174030110970650808),(1457,1607853794636169276),(1459,1062975421307985957),(1460,108203546837467422681391177),(1461,1396163717401862163),(1463,112710277824652),(1465,15237474527328594370598),(1466,1540298698364862486),(1468,8781474434586324025489),(1469,34156213174254881468710950),(1470,4685981949314176983088),(1474,17046683720),(1479,9408979020803647176866),(1480,1153061708849963198),(1481,1130507972356915223),(1482,9335043388884110295188),(1486,5192928279894472839715865408880791),(1488,1477288985042165768),(1491,38388006967749041380261936),(1493,13208364209365737611302),(1494,8191178622027722571921),(1496,9445881521099733713007),(1498,8195039304452853096163089016373292),(1504,13577375657532561612848),(1505,1607818055877165076),(1506,999900284628361366),(1507,9445881516149313994914),(1509,8892344050210917417096),(1510,990895283188695173),(1511,13208332683068834390054),(1512,15385147558008749203492),(1513,1080961229026295973),(1514,8781650092566125265041),(1516,9445881518900173586611),(1517,2080894),(1518,1720444885033402430),(1519,16644841544),(1520,77380661402821424854696098),(1521,1026918033095172228),(1522,51177306242105847302383458256748224518),(1525,108203546837467422882717769),(1527,108202661339699891323461673),(1529,95119098388615),(1530,16643792921),(1531,115464222261428487545389103),(1534,1076487318427582614),(1535,1711436584052072507),(1536,77077913376038260135559344),(1537,13208364209366475923529),(1538,1153061708514320559),(1539,519972560299795235629690440237428496515116),(1541,16912687228),(1543,12101424440460527869977),(1547,108312969494662),(1551,631425591586668718407550746814),(1553,1085481321462112396),(1554,9187564042126802657476),(1555,2271899778577775274351287710793772),(1557,14905446628855839596585),(1559,1445725307562344510),(1561,8782892482311230442413473466187784),(1562,9335115471767049961634),(1564,13208364209366677250121),(1565,4827783005190447967763901656973446),(1566,314470925933311835586848497672),(1567,936845489248256133),(1568,1085481319381696648),(1569,6510264345),(1570,108211479504872670568833097),(1573,1117015867252736073),(1575,1085469776657268881),(1576,4685896367176019271718),(1577,38387195225417763256680495),(1579,13577366650332836921392),(1580,8855446076609772716231),(1581,76472933903327293913350292),(1583,9445881518900173586555),(1585,973058653721318497156032217154),(1586,31133049917338539434254358),(1587,1711436585126035547),(1588,9445881516150522347727),(1589,13134568224772871233541),(1590,1720444885033402462),(1591,5192928282312693481398185753854097),(1592,990904630581035153),(1593,140204713058509),(1594,936845491261546636),(1595,1085481871150817420),(1597,9445881521099734130863),(1599,792713258406576263),(1601,136354474762265),(1602,13134644785966536564809),(1603,11437445232199360462895),(1604,3456759802610970293228846808983953707041439748),(1606,1477295590097887300),(1607,99143871148963304418385990),(1610,14020088513050138124341),(1611,10846928735012546469897),(1612,96718677764131257546350633),(1613,77380661434355418943291554),(1614,9335178533710866424028),(1615,9445872513900143747292),(1617,17046904958),(1622,120960977502356),(1628,3800421132487614603289),(1629,9445854497302611009720),(1631,828746454143213701),(1637,8560329707622524969126),(1640,101165338640520),(1644,465523892125557326400555437718122614956036),(1645,33249260510085932839911446),(1647,1544791303614152742),(1650,314470925933311835585707712529),(1651,1035925232349929606),(1652,314470925933311839435676106760),(1654,1603340847884836900),(1655,12617964804669589348377),(1657,4612194980714980483113),(1659,67),(1660,16710893635),(1662,9445881516150320775343),(1663,16980361435),(1664,1153061707238989974),(1665,9445818456959444811921),(1666,9335137992517187502225),(1667,1013423728363954326),(1668,9445881521099398504670),(1670,136901412257846),(1673,1153061708313141438),(1675,1148557009711145135),(1676,8377269068685465818510895134269462),(1678,2576175535807150023190463012913176),(1679,6936898554770341732061924385153049),(1680,74960779977655086718722073),(1681,122060489080974),(1682,1220742),(1683,14093884498192558989367),(1685,9335137996365948010660),(1686,13134969046239419998249),(1687,215426352508498191853126098952),(1689,115457101809195093984813111),(1690,1387141674270367764),(1691,140752589668560),(1695,9408852908469007302810),(1697,11437553318590417354774),(1699,93696436884977388666396697),(1700,1135039063399170237),(1702,13577312605486631624745),(1704,1085480221950484616),(1705,136904230830152),(1706,1148518522240155798),(1708,11363757331797789548564),(1709,1148557009375502556),(1710,9335174032860353724600),(1711,1148557009039925468),(1713,12138453053091321929801),(1719,1013422626436186257),(1720,99136086627477144262221829),(1722,855785096552194183),(1723,32038895686787773938122796),(1724,1148550411634647238),(1725,15053034108739421585474),(1728,13208377720165559361615),(1729,311992929976338370547801489474),(1730,7231862348606625349765),(1732,1646656),(1735,16912449560),(1737,5152328794134201801638031211503752),(1738,37783101322569309785456700),(1739,14020088513049064284205),(1742,16643702808),(1743,15385147558008279416877),(1744,131957436235919),(1746,31133566520765789206003734),(1747,828762948495523990),(1749,14093884491596093415511),(1750,166646381761675270),(1753,12618036865013211799574),(1754,1026932878649892999),(1755,4686022490505305563183),(1757,9408961009155191931064),(1762,14647106643980540108804),(1765,138003474841748),(1767,38388006895679900456771609),(1768,14647043593583743614985),(1769,9335137996365679403184),(1770,255046176679795867854066466838),(1772,1396163716931960851),(1775,140204377366732),(1776,9445872508950931685538),(1778,1148555359436914863),(1780,15033639008),(1781,7010555477762455486575),(1782,446468079699696563647250176208109058965570),(1783,1153054010859307213),(1784,1044961022799651021),(1786,38385793119740276307787798),(1787,1720444884026613847),(1788,42540285934638844825996185863988912310),(1789,77077913371533560258347208),(1792,124809335308436),(1793,16710811672),(1794,704536),(1795,136905304703000),(1797,999908531435061383),(1798,616566985904869154411413684248),(1800,99135717629532080812924953),(1802,14093884496544365289527),(1803,8707854109071898083461),(1805,13577312605487772540976),(1807,1008926177124515936),(1810,1153060608667254963),(1811,130306893258900),(1813,32040076413534073967444034),(1816,119687567288493311217205314),(1818,77078245444448234050519202),(1820,11437373172956055117849),(1823,12101519016052702519301),(1824,1148550411634647206),(1825,10920927384338698674184),(1826,9076870068535266394247),(1827,14698053772),(1828,936845489248239751),(1829,309519165997544756919495245870),(1831,12101528030949210136644),(1832,15237506057473787895815),(1833,9445881521099197178046),(1834,596756318056275521535634677900),(1835,103367843486942513972305945),(1840,609138438975003871660595593416),(1841,1144046262788145343),(1842,115457101795693092269465647),(1844,124826276812127629019258942),(1845,2150190453584401461496005454520324),(1846,10920801280799883427865),(1848,279808000370424893023302664236),(1849,15237506057474526601289),(1852,1040432681274671254),(1853,72544035579941407848849472),(1854,38388006954235494054682697),(1855,106390158108042179981795401),(1856,108505778346419773397311553),(1857,309519165702432890982991708228),(1858,1253440),(1859,38388006882169101775986713),(1860,1400652473018236964),(1861,11363649245956354228265),(1865,1387177408666705956),(1866,1396149973305188390),(1867,12618144960200965808201),(1868,10920927390935567114248),(1869,12101424440460393652249),(1871,11806425149670295044137),(1873,15089828501747556081668),(1874,1711436585125765173),(1878,1657386792661942317),(1881,14905541226988472623148),(1885,12987016787982040137801),(1886,945856537129287827),(1889,1711436585125814331),(1894,104466155225230),(1895,1333091880732368901),(1898,11363487112520941248532),(1902,7305658333200229924999),(1904,1139536064882180192),(1906,1711436585126035507),(1911,1085497268072390852),(1916,13577312604387119996969),(1917,14905446628856175190060),(1924,13577312605486631723077),(1925,1153061708514443439),(1926,140200551743650),(1927,14020088505352482988085),(1930,14905446628856040955950),(1933,4685981949314176983048),(1940,792729751416569992),(1942,95669055668379),(1943,9335043388883439091857),(1946,105015642783906),(1947,1612420065151197254),(1948,140202699489344),(1961,9408956501705730130095),(1964,1008906931979452512),(1968,8191178623127905386646),(1972,136351724003460),(1976,1121528813467394217),(1982,136349710737540),(1984,136354543149262),(1985,1117016417277452433),(1987,1116993323036450957),(1988,136354543165644),(1992,1130507972356915350),(1995,9371945888629166096526),(2007,1657386792527716400),(2008,1148555360443424943),(2009,1148554259522642124),(2014,1261083213888143380),(2018,2150158273491163044391430960373764),(2019,136349106053145),(2027,9298240007367076315284),(2030,1040432131183337622),(2031,990895833481429140),(2051,963883583378350223),(2054,1013423728363749521),(2059,8228180198764080906376),(2068,1085481871150817416),(2074,1044962114592628775),(2076,314467903397401870129397424169),(2083,1657386790648389669),(2092,9445872502354197463202),(2098,9150274191577006022788),(2103,9445849982156702089420),(2104,15089945617330784911409),(2113,15034032224),(2114,6510149697),(2117,17047494782),(2121,51177428023221085793878941840464576518),(2124,1148557009844887648),(2127,136904499298400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742937 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe451a835f06fd 0xa600582cd0052 0x3840ac8591085d 0x6940c68f6101da) (w 0xbcc7ee8d550ac2 0x2c01482cd074a 0x6e40cf84c8805b 0x235420181991166)) (q (w 0x4442db4035952e 0x27470f82f1002e 0x64c0cb88b70372 0x69420a80ed006a) (w 0xbcc7ee8d55152e 0xa4166802d074a 0x3cd2005c3430016 0xa61668d750692))) (q (q (w 0x261c016c6b70675 0x43c27b813105f2 0xe8405983fa806b 0x13c41bf88bd0052) (w 0x13dc0a08a6d059a 0x43c016814f0332 0x2c17c8131006a 0x58c25285148053)) (q (w 0x14480681890022 0x1a8434e8b3b063e 0x14428a4011815e 0x22cc0cb88b6806b) (w 0x64c0cc88d480c7 0x223c05985f68107 0x25c79a832306fe 0x444047c35d054e)))) (q (q (q (w 0xcdc4138a308123 0x404076809d002e 0xd6479a839b0222 0x1adc10e802d064e) (w 0x5e16688f3130e 0x2fcc5188be3066d 0x100c076839f013a 0xc9c1ac8f350222)) (q (w 0x238435b821d005a 0xb3400b819714da 0x5e014808300c6 0x100c40c86b7011d) (w 0x23e1668a6d11c2 0x261c7ac86b70121 0x4dc047819711e6 0x20c03180170276))) (q (q (w 0xf6a00bc029059a 0x127c25284a9077e 0x44404b8c3f118e 0x9ec217808f8166) (w 0x322048c1370276 0x4441ae809706ee 0x2cec7b48f830112 0xc8c528869d0d6e)) (q (w 0xb341d080b30122 0x10cc166837e8123 0xb5a048c0170122 0x22f2051c0170052) (w 0x244051819309ea 0x3ec0164091802e 0x2440c988bd0147 0x29405188e0814b))))) (q (q (q (q (w 0x3cd2051c0910052 0x7d45e980c7013a 0x444217805100aa 0x15607683370202) (w 0x32ec103872d0069 0x15425687431ee2 0xc9c1ac80ed066e 0x1adc10e802d1102)) (q (w 0x24400b82cd0006 0x27c28a402d8146 0x3cd45d68d751f12 0x12b447e80af1132) (w 0x3b4153842280ab 0x29647e83a11e6a 0x339c75e808f12c1 0xc8404486a1040e))) (q (q (w 0x38405282bb07ea 0x4426684308113 0x4615d83211aea 0x2fcc5808be304d9) (w 0xe8479a80ed073e 0x2bc1e98f830022 0xb447e8089000e 0xb3400b80910146)) (q (w 0x14f430f85c08023 0xb4401488e0802f 0x4f4248402d8022 0x2c166801701f6) (w 0x3e443118354802f 0x2e5468381fb002a 0x14f419680fb0f3a 0x2262488f350276)))) (q (q (q (w 0xdec0b8803309b1 0x14f419680e108fa 0x1d0411140898112 0xa400580170112) (w 0x23f400882d105ee 0xdaa00bc01105a2 0xa62f38bad04c2 0x3b41b5803512c1)) (q (w 0xa47c4809f18ee 0xb34195900d1f02 0x3e040b94029895a 0xadc44c8c2302fa) (w 0xe8479a80ed013a 0x31dc1224089895a 0x3e2444c8361013e 0x3da42f380af0052))) (q (q (w 0x224256836b12c2 0x231c04f8f888053 0x12b407681670166 0x3da422a8038811f) (w 0x3e047c4900d016a 0x5c2048c4ad0a76 0xa4051c1590202 0x22f4044808f0122)) (q (w 0x22607d81748053 0x23e0c783150315 0xe8479a80a70229 0x4416880288123) (w 0xb4447e802d0326 0x24544c940298022 0x26d44d689b31336 0xcac35084d30822)))))) (q (q (q (q (q (w 0x5fc7ee80cd04f6 0x35bc048811502f6 0x1c4c2a38015013e 0x10cc20b82cd0af6) (w 0x1d1429c855f01f6 0xbdc168800b002e 0x23a048c0290022 0x10bc0ae855b015e)) (q (w 0x24425283db002a 0x3ec41284f30abe 0xb4401487450a72 0x22f400580170022) (w 0xb40c9801105a2 0x65c00882d1130e 0x15f45b3400b805a 0x5e21e8e2a8023))) (q (q (w 0x962014c14100bd 0x20c031402d8d76 0x18e001865c80bf 0x2b6a041c73b18d1) (w 0x2401c408f8852 0x2462f883988073 0x1182052c003183d 0x190439f40a786da)) (q (w 0x33600185cc817b 0x1e6a06ac5f1184d 0x4c0f640b7816e 0x38600183448027) (w 0xc72020c63d0081 0x44c2fc413d86da 0x59e3668bf682c7 0x54a004c0090b69)))) (q (q (q (w 0xb0c47741538362 0x5de2f2841682d7 0x105a0bdc2b3082d 0x6fc20b417d856a) (w 0x67e0de841682ff 0x105a0d2c5e1082d 0x173c20b41bd8bbe 0x7262ea8416837f)) (q (w 0x105a0f6c335082d 0xabc20b41fb8572 0x94e1568416847f 0x105a112c225082d) (w 0x21420b4087810e 0x2060408416810b 0x105a03dc07b082d 0xccc20b41c38386))) (q (q (w 0x96e17b841684b3 0x105a0f7c1ef082d 0x7cc20b41f183e2 0x7e60fc841683e7) (w 0x105a0fbc1f7082d 0x71c20b41c18382 0x8861108416838f 0x105a0fac1f5082d)) (q (w 0x8ac20b4005800a 0x8c611884168457 0x812116c22d082d 0x82c10142058416) (w 0x81e10582068407 0x7420eac20b03a9 0x82c1a341d18416 0xa1610585ec84db))))) (q (q (q (q (w 0xbf2046c20b0119 0x82c18742a78416 0x82e1058318855b 0x170a157c1c50b3d) (w 0x7d42c042b383ee 0x6f42cf42b59252 0x1aec5ec83228573 0x2f4408f82e685af)) (q (w 0xbc61418202823f 0x36ea159c6bd0565 0x2e846e542f38d66 0x2f2a17ac0f1028a) (w 0xbf604b82f783f6 0x3d40a3801d05c9 0x10bc08983da803b 0x32c06880af094a))) (q (q (w 0x342065c539018e 0xc3604c817b0102 0x12d2187c1f5085d 0x195c070431583f6) (w 0x13f446c40e1874e 0x168a18cc003062f 0x22f218ec61907ae 0x254418fc193013e)) (q (w 0x1c4406433391c2 0x1f2219ac971117a 0x27c22d43458232 0xd1e252853507ae) (w 0x8640f180251649 0x2a9456387ff0ea2 0xd56708807507ce 0x26ac21581131b95)))) (q (q (q (w 0x2f0431989b50ac2 0xd764d6899b0cda 0xd721aacaa906a9 0x26b4150835510fa) (w 0x161c1a386010c32 0x32e449b895112be 0x13cc4b884f711c2 0xf5c276897b1336)) (q (w 0x23847e384f50a6a 0xd1e27a895109ee 0x128c30c833308b5 0x13d429a83d709ee) (w 0x13dc18f88e08667 0x3f1a18fc4f512a2 0xc7c22d435d9f06 0x23844a8835d063f))) (q (q (w 0x13d429a83d709ee 0x18dc2de435f885a 0x151c08c8bac86d7 0x12246474377926e) (w 0x37443af88151006 0x222032c06b00ca 0x38ac3798f0f06c6 0x194206848900d7)) (q (w 0x25c44af89a50ada 0x15b41b5806a8113 0x222035c95f134a 0x21f44e78aa90ffe) (w 0x25c41f3806b10f2 0x12c2a38bac80d7 0x51c08c8123126e 0x1e943fd8a8b0046))))))) (q (q (q (q (q (q (w 0xdac20587df102a 0x2aa443f87ff00ca 0x227444f878f139e 0x269403588a3112e) (w 0x25c41f3895f11fa 0x26e41bb8db28047 0x12e1f388fd19de 0x454032c25318e9)) (q (w 0x12c41489d9192a 0x22f401186cf0972 0xeec31389b30326 0xd741af86010c46) (w 0x23f42c3842d0872 0x25ec4cd84f711c2 0xd1c4a884f312e2 0x13b427a8333135a))) (q (q (w 0x7ac69740238a6a 0x1d7c2e1880307c2 0x130c1e0803f03f2 0x3cc26986a1096e) (w 0xfe078814501ea 0x1b3c7878faf1c55 0x8d443f88a3053a 0x1f343e8836d0342)) (q (w 0xb0c01f82e512a2 0x257c4bd88fd134a 0x3f1a01fc9ad12e2 0x14c02b89510192) (w 0xfc49b82b307fa 0xeec0d581c71366 0xabc2cf86010c46 0x10a40df80eb1be2)))) (q (q (q (w 0x23c1eb85870872 0x3da201fc583085a 0x189c16c8e790226 0x22f4252809f08b6) (w 0x23c4a882a70326 0x15b4279803f085a 0x25ec27b88e10052 0x13d429a83d709da)) (q (w 0x3a4c073404b8046 0x8643d587a914b2 0x22f42d082a30356 0x26942168f83089a) (w 0xcc0e8405380ea 0x15e2d0845b04be 0x1e1c52c8d5901cd 0xb64078895b0f12))) (q (q (w 0x12c49b805300ae 0x25ec4d280291366 0x10b404789ad0b06 0xf5c2768023007e) (w 0x13cc4b8856d0a6a 0xa627a84f711c2 0x12e269826d090d 0x1454029cfc712a1)) (q (w 0x73c2ca842f14ae 0x134c02586a10986 0x23c31183bb01f6 0x13dc470803f085a) (w 0x2a42c1856d09e6 0x13b427a80230052 0x14d418f853507ae 0x3e0c029402387ae))))) (q (q (q (q (w 0x13dc21688e10046 0x121c269402389ea 0xae015808c8053 0xc9c1c386ad0de9) (w 0x7dc29581190642 0xfe4f789cf0d7a 0x12e097812b085d 0x5aa029c1ab098d)) (q (w 0x182440a87df1b8a 0xdb437786f30d9e 0x34c1c4815280af 0x2cfc1828dd9190e) (w 0xb0c3e387cd13ae 0x70c24b406b83c2 0x160c0e38aca8113 0x48c125408f837e))) (q (q (w 0x4340e182ea8153 0x8cc104822e81a7 0xc9c1bc823081cf 0x7bc12240eb8642) (w 0xe741698321021b 0x5f411941158f7e 0x289416a830e8257 0x2e42174153944e)) (q (w 0x6340c8815902b6 0x21a43d98aa28173 0x28bc5f7826f0756 0x10ba0d0c3e703c2) (w 0x1bba096c135025a 0x10ec24d413587f2 0x19c4247861483f3 0x37e2104c6351782)))) (q (q (q (w 0x8d62c185c90942 0x3a52125c3690a25 0x9be14c8c2b1df6 0x67c7ac8f350575) (w 0xd4214ec8f30386 0xa747ac833706b2 0x3572151c6b711e6 0x4441a042b382ee)) (q (w 0xa7635b829d0546 0xf640f78a5109a5 0xe9433e80630a7e 0x18e35b82b30e62) (w 0x3a8c2358b751cc9 0x21e445686051202 0x219c53788651452 0x18d41f38beb00d2))) (q (q (w 0x3802034c7e10aaa 0xf7436485a30df6 0x18a151c1a51596 0x71c15140638226) (w 0x18c4c5806912fa 0x26044ac80190226 0xc4bf8de911aa 0x13e44b382b3130a)) (q (w 0x54a031c29d0d6e 0x31fa14ec0631eb2 0x5ec04e82a380f6 0x20945d6842f0577) (w 0x64c7ac88b705ab 0xa744c587e10a8e 0x13e44c2896700c6 0x37a446a88f30566)))))) (q (q (q (q (q (w 0x18e001897f0d6e 0x18a14ec17705e5 0x2ca4173406383da 0x18440db858c8567) (w 0x6de1b8861116c6 0x144122819f0465 0xec0e8431f83e2 0x186c0be868c8077)) (q (w 0x17243414333837a 0x30045678720866f 0xc7c11543418c92 0x12e42628cd88457) (w 0x9a218fc9b90d32 0xd1e0e0809d02f6 0x1f603e8085085d 0x3ae075817f061d))) (q (q (w 0x96c197819f0661 0xcbe8388426861f 0x52198c19f0211 0x2c46443599aa2) (w 0x2c400a435d832e 0x2c672480cf013e 0xd7e252849f0029 0x7645d543778162)) (q (w 0x162c5c8801486f3 0x2d400a437b8e76 0x1b4416487b4872b 0x1f143c8877702aa) (w 0xcc420a41558552 0x1ba44db42a9943a 0x4f2198c5230a4a 0x521ccc24b0122)))) (q (q (q (w 0xd1a1ceca970372 0x1b3c02443478c4a 0x3943018aef1e1e 0x4aa024c38906da) (w 0x1b641c040e5833e 0x276453781348257 0x9a422684ae826b 0x9a604e80d108ea)) (q (w 0x3421c0cde911a9 0x8c21d5c09d02f6 0xeee0e4823f03e6 0xa3a132c17b04c9) (w 0x7cc1d380b304a6 0x114c6a443bf8cae 0xf263118d5e8783 0x91410981ab0995))) (q (q (w 0xba21e9c1d90506 0x165a1eac111179a 0x1cd4095426184c2 0x1c9435482608257) (w 0x4767882087eb 0xfe664c800a8003 0xbc6720891b05e1 0x2b321fdc2c31241)) (q (w 0x3b94182440386d2 0x105e1b68a9e860b 0xd621cec1310739 0x832004c00900fe) (w 0xcdc00a420d86da 0xcde324873b0ab2 0xd6603a8927063d 0xe1c1d784130e55))))) (q (q (q (q (w 0x3c340bd8b008827 0x1ca439280b508e6 0x10ba211c433119e 0x207a216c07b0102) (w 0x14bc00a44319e2a 0x20426c816e8877 0x35442a0809f00f6 0x6f4116445383f6)) (q (w 0x71c2bc4457838a 0xc5604f831488c3 0x8de11b80d51d49 0x6b2239c10b18e1) (w 0x92c249860b0662 0x35441ca80ce835b 0xe5625080148663 0x11f60fd8d510662))) (q (q (w 0x2c9a248c5090f75 0x3a2c048449b8866 0x8ec172449f9242 0xb4c086423b85c6) (w 0x4361928321048e 0x25c04e8f0d0171 0x18423e40b98866 0x194c6f8801485cb)) (q (w 0x12a634686850d4a 0x264a25ac825085d 0x1672263c3c51b2a 0x43475944cb837e) (w 0xc92086c433070e 0x10cc79a824505a6 0x6cc5e185c4864b 0x136613d8204899b)))) (q (q (q (w 0x1a94695803b0b35 0x1cf42ee8617193e 0xd1e1c183468077 0x10b4217803704d1) (w 0x3cbc0b982a302b2 0x2740bd8383047a 0x25c21740378866 0x5ce216847506ee)) (q (w 0x5cc068809f0029 0x52068c42d1f06 0x20e041873b1bde 0xcaa0b9c0870629) (w 0x185c254431583ee 0x94c7944377993e 0x8ee3e8823a8953 0xdda25ec3710979))) (q (q (w 0x11fc80b43778db6 0x10860a0842088ff 0xc2275ca891a69 0x1ee2018c4331e5a) (w 0x20ca289c36906e2 0x147c470452b9846 0x14be5fa88e08a3f 0x91228fc4ed0a3d)) (q (w 0x10cc56e42458866 0x14ee21987688a6b 0x297a076c43301d9 0x10cc1a8453d8866) (w 0x15662198be086a3 0x31ba1bfc43306fd 0x10cc64d45818866 0xf0e21983c28b1b)))))))) (q (q (q (q (q (q (q (w 0x38d22c8c4331869 0x10cc79a45958866 0x105621984148b2f 0x3d82084c4330211) (w 0x10cc82c459b8866 0x16f62198de08b6b 0x2eb22e0c4331729 0x10cc24545c38866)) (q (w 0x17162198f2e8917 0x3c321b2c43306c9 0x10cc62745cd8866 0x17562198b108b9f) (w 0xbb2264c4330991 0x10cc0e542ed8866 0x177e2198b8e8397 0x2f1a1a7c433069d))) (q (q (w 0x10cc16a45e18866 0xaa621982a885ab 0xd02115c4330455 0x10cc08a43418866) (w 0xf4e21983d2822b 0x2582210c4210a3d 0x912219c3f3197e 0x147e254853b11e2)) (q (w 0x14ec0bd817f04d1 0x9a604b84a90a3e 0x12bc12e844b0511 0x5ec05c83ab08ea) (w 0x7745614107820e 0x108212ec517052a 0x2684787428989de 0x21844518c8707ca)))) (q (q (q (w 0x1d8c3e8868f0faa 0xdb4161827309d6 0xf962b68506852b 0x197c1468e0b07f9) (w 0x174473082871cc6 0x40c0ac8d6e850f 0x1512146c0d11066 0xf9c31a8a6f06f2)) (q (w 0x10f44048a7086f3 0x257c71543fd888a 0x1f8428583fd134a 0x266c47f863507ce) (w 0x155441d85268843 0xf9c3f083fd0a16 0x26944af897111fe 0x266c299863512f6))) (q (q (w 0xa244bd89b30036 0x10844bd43fd936a 0x332210c28912e2 0x19ac203863307c2) (w 0x2cec3528287037e 0x157c7c186bd00ba 0x351c74d88bd126e 0x1f74554887f0326)) (q (w 0x228c44e889f20de 0x1114220843d192a 0x153c4c38e2b0872 0x26944af85470a16) (w 0x1d1436689ad0a42 0x25c44bd89b50dce 0x65c715444b8512 0x31406180ca89d7))))) (q (q (q (q (w 0xe1c7c1842d1a46 0x64c4e28e9b117a 0x209483789ef1552 0x261c44b889d1f12) (w 0x1104292843d192a 0x1b342908439088a 0x25ec743893712e2 0x8c41940c38512)) (q (w 0x6fc665896107ee 0xafa047c1f7011e 0x18cc2af828d044a 0x137463688bd07c2) (w 0x273c4f7803f0326 0x23c4c989a9112e 0x1b9c3a289ad03ee 0x26d47438937104a))) (q (q (w 0x10d40198352807f 0x10bc16c83dd0b42 0x11464c408f9a4a 0x80409d8321070e) (w 0x33cc4c98583011e 0x261c412803f054e 0x13ac28485230a1a 0x112c74389370186)) (q (w 0xdb429089a512be 0x1084470828912f6 0x25441fe86e70e8a 0xfe29989ad136a) (w 0x11c34c8c0f17c9 0x12243f184e309ba 0x25ec4af897107c6 0x2b7c57785330512)))) (q (q (q (w 0x22b44ec8aa51552 0x16ec63688a91156 0x1b3401f863b0aaa 0x257c4a883fd06da) (w 0x26d44d688e1134a 0x361201fc28912f6 0x3da469283dd038e 0x116412842d0276)) (q (w 0x11602283470b85 0x24041978ce5117a 0xb6c49b85470c6a 0x25c43f0855512a2) (w 0x6c4cd89ad11c2 0x26d4144897b1366 0xcd2023c95f134a 0x11c4558aa9008a))) (q (q (w 0xb6c49b854707ce 0x23844b887e112a2 0x26cc00d899b135a 0x11e4da828912f6) (w 0x13842e183450f51 0x21f41048bc1048e 0xa8461e8355117a 0xf9c31a895f00ea)) (q (w 0xb6c49b85550a8e 0x266c47089710fc2 0xa244bd89b30036 0x26d44d68951008e) (w 0x3c2472740479326 0x219c5378af510f2 0x151c02240c3891e 0x22f43f082db126e)))))) (q (q (q (q (q (w 0x6c4cd8971054a 0xa244bd88e1135a 0x35341aa887c808b 0x123c02280c58542) (w 0x18d44af8993008e 0x6c4cd895112e2 0x23844d689b51366 0x1a2022c28912f6)) (q (w 0xf9c0228c3913fa 0x23844d2895f12e2 0x26cc00d899b0c6a 0x26d44d6828912f6) (w 0x25c2022c53312a2 0x1142a987e10a66 0x26b44d9801b1336 0x116144897b136a))) (q (q (w 0x92c1978e4b174d 0x12141af851d05ea 0x26944af85391a6e 0x2aa43e886e70e8a) (w 0x119c4f78167113a 0x25c40cb8987112e 0x228c3fc8193117a 0x25ec1b689ad1576)) (q (w 0x32a023c9b50512 0x264c14884470126 0x1a9414381bf174e 0x34dc216835f0a3a) (w 0x1af43738745104a 0x261c3ee8d47126e 0x64c45e88a1032e 0x25ec1b68abb1146)))) (q (q (q (w 0x123c30489b50512 0x123c77c8971135a 0x21fc4d680470c12 0xdb44da8abb113e) (w 0xdd44c9404792e2 0x1f7c5da802301ea 0x271421c838b19b2 0x257c02385471f12)) (q (w 0x27bc4e787d1134a 0x65c4c3889708ce 0x26b455d88a312e2 0x26d4144897b06da) (w 0x33cc3568314808f 0x3e240118993019a 0x4641c383e1031a 0x271426e863302a2))) (q (q (w 0x12e46fb88110176 0x65c4c380470aa6 0x225c4f789cf0d9a 0x351c49b86bd135a) (w 0xdb455d88a30fba 0x11e144897b136a 0x1a5c15382e103d1 0xde44808e511756)) (q (w 0x11c4cd863516d2 0x1f444d689a512e2 0x59c44f887f14de 0x24dc3fc889713de) (w 0x2aec45187dd1a8e 0x2384022836d007e 0xa244bd8951136a 0xb74736403f8a66))))) (q (q (q (q (w 0x1d43c787b3028e 0x11e1448506808b 0x124c20681450271 0x160c265406987ce) (w 0x18ac268845a8127 0x37c146817b06a6 0x20cc04f80231326 0x26b4144897b134a)) (q (w 0x2ee1af85391366 0x22c19482571601 0x2d4550848307ee 0x22f41af80bb0caa) (w 0x15844cd86b90326 0x24dc44489870a72 0x14bc4c3803f17be 0x2544470899b0036))) (q (q (w 0x3d4a065c28912f6 0x45c2da83c91112 0xd5c2e68d130512 0x3365ef87350a6e) (w 0x12e443789dd1b65 0x4f44038a7081bf 0x20fc3048753052a 0x48c06f85571b06)) (q (w 0x5461f383ef06da 0x102c4018a7103d5 0x5143b88d9f0726 0x34d418d83af0092) (w 0x202c43f8e3903be 0x1f743c787d113b2 0x172c4188829105a 0x22f405d845d02a2)))) (q (q (q (w 0x25c465c83e70326 0x48c16189a512be 0x26cc1b689ad07de 0x261c144897b126e) (w 0x334385888909e6 0x254449b88e10196 0x2ee2978987007e 0xfc05d852f2131)) (q (w 0x23c15e88328197 0x32c29c85830046 0x2ec412852f130e 0x20ca066c03f1112) (w 0x170c32a8f690136 0x5ec31585350b2a 0x264c67983bf01a2 0x222445e835f019a))) (q (q (w 0x23840c98539104a 0x26cc05d8951135a 0x261c01f85610196 0x23a066c99b0a5e) (w 0x1c08983dd1c02 0x20940c988bd0856 0x261c2b085a50a72 0x32c066803f0176)) (q (w 0x1e29788e112a2 0x44c04b830d06a5 0x14e4444842b06be 0x1c4c98cf30ac2) (w 0x32c4d988e11f8e 0x26b406685a512a2 0x14bc4c3803f0176 0x169c4098c88800f))))))) (q (q (q (q (q (q (w 0xc240568181003a 0x31b44ec86cd0586 0x11f424887e8803b 0x92c0308075072e) (w 0x1274837403f828e 0x10fc1ac408f8852 0x27644e7880b109e 0x1e1c3c5878f14b2)) (q (w 0x3a4c49f40ad8f12 0x31cc6ef85de8177 0x3360a6847c8197 0x14dc2a38d051f8d) (w 0x25444708007008e 0x33fc41940d19366 0x2d0c4da418d9f12 0x18cc4c98c731872))) (q (q (w 0x327434481bd0d96 0x63430e8dd30946 0x25c42de808f047e 0x1c02387410a6e) (w 0x25ec4d9801b1336 0x264a0e3c0d10512 0x27fc712802315ce 0x23c1d0818d0c3a)) (q (w 0x24dc2de87410a6e 0x3440e382a71972 0x6c29b87411336 0x25c4003897b1366) (w 0x6e02388e10512 0x20e29c88890105 0x1e7437182630651 0x166a047c51d1c8e)))) (q (q (q (w 0x3461d590291ed2 0x2764079818102a9 0x1f5450f827114b2 0x351c1c78df5030e) (w 0x1b341b682c30246 0x273c52482e282ab 0x51c3c4878714b2 0x209404780cc830f)) (q (w 0x11aa0c6c00701e2 0x92c6bd825102ce 0x1d8c09e89ef0fee 0x1e243c3878d14b2) (w 0x71e1b681470566 0x7a62e1830d05a9 0x24dc0c681c70232 0x257c2a9855502aa))) (q (q (w 0xa24330897b134a 0x12b42a3801b0dce 0x23840c988bd008e 0x34da0c6c00712a2) (w 0x342100c4ad0e76 0x554030893705fa 0x8044da8553031a 0x26940c988bd095a)) (q (w 0x1984470828912f6 0x6c0238951000e 0x32e410840d18a8e 0x2aec54a86ec831b) (w 0x3e1c2e142118d9a 0x26c046422586a6 0xcc405a80af1066 0x89415b8b011c4e))))) (q (q (q (q (w 0x1b9c0788539011e 0x64c45e84ad0a8e 0x3440c68937008e 0x19844a889710036) (w 0xa244bd88e1000e 0x57470b8832811f 0x234713816f005e 0x2d45e58f810056)) (q (w 0xae15b8b01013a 0x71c08c85c300aa 0x12b40c68937011e 0x257c2aa8193117a) (w 0x1c330897b134a 0x151c00d80470512 0xa9c470897100ea 0x3f1a017c95101a2))) (q (q (w 0xbc4da808f8402 0x11c4a8800711c2 0x53417e402f8a8e 0x53204dc1371ed2) (w 0x7a47c48d51104a 0x22f425681fb0136 0x25ec74389370326 0x6c4708289000e)) (q (w 0x346023802f12a2 0x26d4047c561011d 0x254400388e101a2 0x6cc1cc40d1808e) (w 0x12f4173844504ee 0x29643b1813d13de 0x6361b687890f0e 0x81a015c4ad0055)))) (q (q (q (w 0x39e41908f890b5a 0x15401585970b86 0x6340a34055895a 0x3c429c816e831b) (w 0x31dc122815b031a 0x4ec7b4802b012e 0x22f425680550232 0x25ec74389370326)) (q (w 0x238414480070cc2 0xa9c017801b008e 0x2382015c95101a2 0x11c4a88007011e) (w 0x170a015c02b136a 0x11f41d5809b0ab6 0xa244bd8e87126e 0x18401789510036))) (q (q (w 0x1c4256897100ea 0x1c02388e10056 0x35447d98d368037 0x7ec00d89b50e76) (w 0x1840388075095a 0x23844b880470056 0x32a003c531000e 0x11ec803401b8a86)) (q (w 0x13ec003402b9532 0x55c31b848c805f 0x2822023c6730ce2 0x27d430540558802) (w 0x4c4668408f96a2 0x1bb421f849e8137 0x32e44b87c71086 0x124c2b9884710d5)))))) (q (q (q (q (q (w 0x55e54085c481a3 0x323c0d88bd1100d 0x136c71887fb1b8a 0x71e25f847282b7) (w 0x11c476e80fd085d 0x7cc0678ac108de 0x2cc043826904a6 0x164c55340cf8b8a)) (q (w 0x62435186ad1c4a 0x564077804309a6 0x10cc0a786330986 0x33c150820b14f2) (w 0x150c08585c50166 0x6644cd8119117a 0x25c447f84930622 0xe3c17f854f000e))) (q (q (w 0xa244bd89b3136a 0x15b44a8874b135a 0x1022067c00709f6 0x1f1c40282df0aee) (w 0x3be1c783e71cd2 0x7a61618e891569 0x7a420384e5101d 0x3bc4cd82bf07c2)) (q (w 0x161c0de822d0356 0x130426983c507be 0xea41418097090a 0x9ac254902908fa) (w 0x5cc04381570482 0x66445e81fb0b8a 0xb0c17f854f0282 0x49408c80cf071e)))) (q (q (q (w 0x42c2a18311024e 0x257c4d289711366 0x2544144897b0ada 0x22f2077c007136a) (w 0x1f423e81578332 0x3bc1b18af30f3a 0x26cc0858543019e 0x2372077c00712a2)) (q (w 0x32fc021823d03a2 0x42c0a785430b8a 0x40e4105899b02ae 0x25c4188811901de) (w 0x254417f897b000e 0x33c14489b3136a 0x2fa021c00709f6 0x504161804306da))) (q (q (w 0x26d42a78951000e 0x26a021c28912f6 0x9640cc88bd010e 0x146c2a5856a8137) (w 0x2cc2e18c5b0312 0x170445e802b03fa 0x126c71381990b2e 0x266c35e874b0a86)) (q (w 0x26b44da813111fe 0x42c4b8856d12f6 0x1b3461783f88057 0x29340208404817f) (w 0x28431e80bf0716 0xdb4366808f14ee 0x26ca020c2a10926 0xa845be80410056))))) (q (q (q (q (w 0x26944af89ad0136 0x26d42a78951000e 0x25ec4b88043126e 0x1fc832402b8512) (w 0x23e62084be8083 0xd4c15b8d510a55 0x26e003810b1c8e 0x171205fc3a11b25)) (q (w 0x23c04d40cf8a86 0x9140578ecc811f 0x25c04e89610b2e 0x10405f80cf011e) (w 0x22f4098810b104a 0x10c49b80070332 0x2544015856d0512 0x12ba015c00700aa))) (q (q (w 0x5fc23a803d07b2 0xf60bd830d0132 0x20cc26983d7098d 0x1a9c444810b097e) (w 0x42c05c851e8087 0x21c2a18133006e 0x25c254824480ab 0x11540c88f7d007a)) (q (w 0x10ba04cc10b010e 0x29407e8dcb07b2 0x2d46d084bf1066 0x22240858099015e) (w 0x26602a874d0e56 0xa8c0638183020d 0x26e2e6809d02f6 0x42c6ef809f0a3d)))) (q (q (q (w 0x21c2a18055006e 0x66404c88bc806f 0x1c2b689510056 0x22f401b80870136) (w 0x15b44a8802b0332 0x95c59a4055800e 0x15040e3816f06a6 0x15a404cc09f0216)) (q (w 0x21c01b80551bbe 0xac0038199117a 0x2c8201bc56d12a2 0x33c21983a70166) (w 0x82c0cc88bd0266 0x42c4a880370056 0x11245334055800e 0x27c13d80c91aaa))) (q (q (w 0x2cc020839d1582 0x33c41283a50352 0x1aec0cc88bd0266 0x150c36c810b00aa) (w 0x25442b6802b000e 0xe34000805680ab 0x1f4410689d91b3e 0xa84442887b0f66)) (q (w 0x5aa000c2c306da 0x182c30487df02b6 0x15342b780011df2 0xdb415084930a92) (w 0x1f5c3ae400199e6 0xfec1398efb0c1a 0x1f4410689cf0cce 0xa8444288790fba))))))))) (q (q (q (q (q (q (q (q (w 0x8418d40578586 0x275c52c830704e6 0x20c43f787f1043e 0xb0c1b6820d1932) (w 0x15046e58e528043 0x39c46ef899b07ae 0x841c383890826 0x386c30586090c66)) (q (w 0x405080571df2 0x5044d2895f0216 0xa84249802b000e 0x264c1b6856d0e9a) (w 0x24dc02a89b319e6 0x26b44a88971006e 0x10a000c28912f6 0x6e439587290c66))) (q (q (w 0x209402080988043 0xe740dc8021000e 0x66445e83a50262 0x1d341b680010d76) (w 0x26b424980551366 0x25c44a8802b000e 0x21c23e40018ada 0x183410f8dac8043)) (q (w 0x864448020806f 0x22f4000802b000e 0x12fa021c9510332 0x2c0c07e85cf1846) (w 0x15608580b90866 0x1c03f8097011d 0x254400d8199117a 0x2dba00dc02b0002)))) (q (q (q (w 0x1540ac8ddf013e 0xfcc00d8f7d12c2 0x401580070216 0x10c1058199117a) (w 0x6c25a404392a2 0xe74253809f0e22 0x4021802b074a 0x1c4a88199117a)) (q (w 0x9e40034001805e 0xf9c2b340018002 0x6e16d892e800f 0x1da015ce7b12a9) (w 0xbe4e78a6f1552 0x2021c4fd11c9 0x140c46c405589ea 0x36ac10840578006))) (q (q (w 0xc4a4407f96fa 0xc0158944811f 0x17345d8409984fe 0x1acc4f488790cd6) (w 0x26e36c83e70926 0x48c49481ed0229 0x18044ae809b0232 0x254c2a189fb06ae)) (q (w 0x26450989451282 0xa24000827f011e 0x311204cc00109f2 0x20142c689cf14de) (w 0xf9c65c8c0f1252 0xbb41ab854712ba 0xac2498a150a86 0x250473d894912a6))))) (q (q (q (q (w 0x413f8003128a 0x427c80990512 0x13e44b54099929e 0xc207897e8137) (w 0x259c031801a814b 0x26200dc0a5032e 0x3cdc4be40c7832e 0x173414588651696)) (q (w 0x151c09184e3105a 0x1cc41768357125e 0x262c03183e70d66 0x150c00d80c712ce) (w 0x413f8099014a 0x5e4058401b8512 0x22c12984a90e56 0x222419485590b9a))) (q (q (w 0x349422484d280c7 0x5ec23a82a3002a 0x1b84031809d0756 0x18e44484230d4e) (w 0x12a40588179051d 0x173422a824504a6 0x1152058c2bb015e 0xf41a940c18182)) (q (w 0x3f608980ef812e 0x400d819716bd 0x6e00084f90132 0x41e2a182ed0085) (w 0x116403284fd00bd 0x22242b48015089a 0x1cc4245854313f6 0x23fc08380430db2)))) (q (q (q (w 0x413f80a5141e 0x264144801b0702 0x6e000801b10e6 0x77c72187fb1515) (w 0x1e1c3d48805102a 0x33a43e48553091e 0xf9c31a87e116fa 0x21e44ef406580ea)) (q (w 0xd5c4f486010b1a 0x262c36c873113f6 0x32e449786b700ca 0x25fc4c0895907ce) (w 0x9fc1508d530006 0x45af85430512 0x21e4721820880cb 0x6441c389e30f52))) (q (q (w 0x91c1c1808b015e 0x135c2a385530b86 0xa8438587e116fa 0x10042a1897f12b2) (w 0x15fc31640a580ea 0x2d2c145863312fa 0x1cc44fd83a50c02 0x25fc1f380a51316)) (q (w 0x1adc5af85430006 0x464091892f1aa6 0xa2413f80c700ca 0x19604c801b0002) (w 0x2052c3190001 0x19450740c78086 0x1d7476a8430820f 0x16c4036863908ca)))))) (q (q (q (q (q (w 0x49c003812500d6 0xf9c46682a103c2 0x31145a5406b8926 0x21e41c389cf14de) (w 0x151c30086730eda 0x286417689fb06c6 0x124c06386b30e62 0x150c052810711fe)) (q (w 0x6c150800104fe 0x26414480650702 0x6e000806510e6 0x6c04c81971309) (w 0x13d4000801b1c0e 0xa244a1401b8002 0x266047800080cb 0x251438580030055))) (q (q (w 0x427c80650002 0x5647ef8328814b 0x1ec2168d250116 0x18e21180630dc2) (w 0xa0412280c106a5 0x94c0bd8d250116 0x30644482310162 0x1f446cf80dd17c9)) (q (w 0x203c403836309a6 0x1034692808b0986 0x304030807b085a 0xc03186c50d82) (w 0x1acc67b801b0dce 0x90c2ea408b8002 0x2d405882650b9a 0x63c1c38aea8163)))) (q (q (q (w 0x10b42068159100a 0xbfc05a80b100c2 0x15bc25f808a8163 0x6540ec88b50162) (w 0xfbc1f384930b5e 0x48c01589411112 0x50400182890586 0x1942a38001011e)) (q (w 0xad469280ee8117 0x2c6216892903ea 0x18c05886c10181 0x10b40f686b30006) (w 0x12a2031c929104a 0x63c22a824502d2 0x18c25f80b504ca 0x20940ca88b5085a))) (q (q (w 0xc0158929074a 0x151c000801b0dce 0x1a2045c08b00ca 0x28a4405887f0606) (w 0xf9c09184e3105a 0xa440c28ac080d3 0x18c02383210ad2 0x148429285230162)) (q (w 0x202c43f88431d76 0x252c373882d139e 0x10b41d281ed1282 0xf2031c929104a) (w 0x46408a81530226 0x2094216806309c6 0x24a40ca81ed116a 0xac4a083e700d2))))) (q (q (q (q (w 0x23c04589570006 0x400d8065014a 0x18c249894080c7 0x18e4a2800109f2) (w 0x54c032c13b085d 0x1a421680fc80d3 0x7b400d86e7104a 0x65c031408b8002)) (q (w 0xde444b8210811f 0xdaa052c5530aaa 0x1032058cd81148a 0x1f1c4028273028a) (w 0x54424486370f92 0x3061f385650246 0x2d425484550489 0x44c01e8097018f))) (q (q (w 0xe940458069097e 0x2094052842d1316 0x17c060892f03da 0x18c1b681410a8e) (w 0x4001897f0036 0xa244ba898112b2 0x7aa052c08f12ce 0x102c4018393091e)) (q (w 0x5143b88049081a 0x77c139831b075e 0x2764405887f13d6 0x20b43ee878f0fa2) (w 0xfbc27188311052 0x1261f3836d0246 0xf404b8569018d 0x1a421684bf0226)))) (q (q (q (w 0x7b441283a50116 0x262c02f8049125e 0x5044b380a50fc2 0xc4bf801b00c6) (w 0x25d44c089590002 0x427c8289011e 0x65c04c403d877a 0x131409087568093)) (q (w 0x392c3758ee516ea 0x15242b784030f72 0x149418f406399ee 0x182c03189571d76) (w 0x220c42487ff0606 0x1f444ec89cf07da 0x201c4028af51016 0x1d4589825d101e))) (q (q (w 0x1242f583e70926 0x13e401e8c430036 0x182477c40638002 0x117c03f8d83091e) (w 0x227443e88ab10de 0xdb41508cf306aa 0x25fc4c08959128a 0xc7a03fc9670006)) (q (w 0x18dc30487d1139e 0x31477c880f100a 0xd5443e83e7181e 0x300a047ccf30542) (w 0x219410c8e110022 0x20c441687b31016 0x32544dc86010cc6 0xa8403a86cf0972))))))) (q (q (q (q (q (q (w 0x219c51489b88023 0x38ac37785630d22 0x23c244848f0022 0x33cc1aa897d113a) (w 0x1fc4a2836d0542 0x26044ac896707ce 0x25d427c800312fe 0x400d828900c6)) (q (w 0x2008c3bd007a 0x100c526403d92ba 0x1f744ec8d9f190e 0x1fec647880f100e) (w 0xf9c2a685491c62 0xbc44e40638586 0x18c3048f0f112e 0x1182017c493119a))) (q (q (w 0x7b44128069085a 0x17c2b7802f1192 0xf418c801b0332 0x153c47288db141e) (w 0x235c14485050702 0xbe008800109fa 0x1dc2068639192d 0x29bc5548c39179e)) (q (w 0x3c3c44b889d139e 0x124c1f381990ade 0xf1c71887a30c06 0xf9c017857f1d06) (w 0x233427e8a0f11b6 0xe0401e80010632 0x6c00882890a0a 0xc6c01b82e2805f)))) (q (q (q (w 0x203c40287d1139e 0x6ec18d40378586 0x18dc3e388791d5a 0x200c3db879f07da) (w 0x1034647801f0ffa 0x22c46480371636 0x23941f388db119a 0x148424980a111fe)) (q (w 0x22cc46c80d10a4a 0xc465836d0332 0xe04282802f141e 0x427e801b0512) (w 0x92419f401f8022 0xb0c40a87df1b8a 0xe4c46480b10796 0x22c2bf86031d06))) (q (q (w 0x23340cc88b3003e 0x23fc47283e711b6 0x149429084930142 0x2364465836d01a2) (w 0x14140178a0f0006 0x13f400d82890702 0x427c80110002 0xb0c0358c64803f)) (q (w 0x201c09a8804805f 0x3be44fa8f0e80c7 0x15bc0318ded0c12 0xdb41f384930a8e) (w 0xfb43db406399e6 0x323c02387fd10f2 0x1e62023c3e70926 0x220c0d681e30fae))))) (q (q (q (q (w 0x1f444e78a6f16e6 0x11c407880515ea 0x18c05080d10a4a 0x239424988cd074a) (w 0x33cc150836d11fe 0x232c46d802f1192 0x236447f88e50d66 0x400184fd141e)) (q (w 0x441c0801b0a0a 0x44703801f0512 0x64c0aa40118002 0x4200dce870aa6) (w 0x11f2008c00109ea 0x7e04080971c8e 0x542088e011849 0x1cdc01683a50472))) (q (q (w 0xa2402c8000805f 0x1adc0f686c8808f 0x25140ca88b480b3 0x1b2c64f894680c7) (w 0xa3c319870d1872 0x76443288af070e 0x20b451489e50166 0x395c067854315c6)) (q (w 0xf9c4a289530a9e 0x440fd80470246 0x2792031c0f100c6 0x138c0f288310476) (w 0xb0c091806315c6 0x252c494854f07ce 0x11c00189451292 0x440bb8a3f00b2)))) (q (q (q (w 0x345c24540638002 0x4359801100d3 0x28fc4a989550db2 0x18e000801100c6) (w 0x273c2c28d1f0eb1 0x18c502406b8a9e 0x72031c00109ea 0x1e1c3e387dd115e)) (q (w 0x1ac41888291452 0x766db81231cae 0x252c494854f07ce 0x1b3400189451292) (w 0x5dc02c8cf7008e 0x18c50280010022 0x51c17288b480d7 0x222409c878d032a))) (q (q (w 0x1fe09189551296 0xffc32784a117a9 0x114c03d8f39002a 0xa240ca88b508fa) (w 0x222400880010006 0x1fc07889550802 0x25144948011008e 0x4008817700b2)) (q (w 0x1ae502806b00c6 0x76366854f0039 0x8cc05f80eb0649 0xfa03fc42d03f6) (w 0x10fc1338a410aa2 0x1f444ec8843115e 0x273c51488b50f1e 0x138c0ca88311052)))))) (q (q (q (q (q (w 0xf9c00e854f0d9a 0x25244a5873712aa 0x4008893d0006 0x7c217403f808e) (w 0x209445a807f0276 0x44c032807e8103 0x65441288b50102 0x7449486b703da)) (q (w 0x440bb828907ce 0xc4a4894b127a 0x251402389550002 0x403587371406) (w 0x427a80630022 0x194c2508c3a803b 0x11f400a80b300f6 0x7ec1e88cff0b7a))) (q (q (w 0x22dc2a38b5f0a86 0xf9c0c984e30036 0x5dc33082890802 0xc4bf81230022) (w 0x1f7445881d71302 0x11c6a387db1452 0x75c6a98001003a 0x1f6c3ee8a291162)) (q (w 0x11c00e80011a8e 0x1ae0cb897e80c7 0x1a2040c3cd0039 0x2040cb8b5f0db2) (w 0x1a6000801d0022 0x22e64f86a51a55 0x202034c06300d1 0x403180690d66)))) (q (q (q (w 0x2060cb896680d3 0x3ef423e408f89f2 0x1f3c02f878d1112 0x25e091814104e6) (w 0x5432784a10d15 0x17c44481fb08a6 0x5041e6809701e2 0x4023801102ee)) (q (w 0x18e0318069003a 0xe42034c377193d 0x16402a801d00c6 0x18e000801102ee) (w 0x25e49c891d16bd 0x65c4c0801b125d 0x1cf400e8661012e 0x11c00880630e86))) (q (q (w 0x1cdc00e83cd0002 0x4400080630e86 0x25e001809a8037 0x7a00cc019085d) (w 0x209403f8f590226 0x504144819700be 0x1d0c39b801d02ee 0x7b435b801100c6)) (q (w 0x24a200dc0010036 0x7e4a4801d9972 0x12142b88b150d11 0x20b44ec880b181e) (w 0x15c437740639052 0x202c4518c0f0143 0x29617187cd0fa2 0x1d5c73487c70989))))) (q (q (q (q (w 0xda41b885131aee 0x7404c40a5814a 0x7650280470036 0x25fa060ccb91a19) (w 0x31e0cb80c589ea 0x33e0008003003a 0x6c00e81970182 0x2060c001008e)) (q (w 0x16245724097812e 0x30404b8001008e 0x406085d7003a 0x2bd45148358803b) (w 0x25e43488670fa2 0x34600a84111849 0x2ae5c284b30155 0x24ec49685e305e5))) (q (q (w 0x7402380ab0152 0x400880c1055a 0x7606781410036 0x400180490189) (w 0x22541c1803a8093 0x185c000873d0a86 0x2a600d803b8022 0x336c43081430b71)) (q (w 0xac45bc86331402 0x16f40ca88b50157 0x15fc578854303b2 0x4439e80a9128e) (w 0xf9c03a8001003a 0x124023801b0a9e 0x303c02280a08183 0x18c4ec880b0522)))) (q (q (q (w 0x138c4188829105a 0x3a40ec8cde808b 0xb0434b86990656 0x47432080a4818b) (w 0x1b3473e81430242 0x18a052c54f07ce 0x314074839b0b9e 0x11408c80a50d32)) (q (w 0x1b3473e863305fe 0x1daa022c54f07ce 0x15c43fe84031b2e 0x27644058c0f1516) (w 0x138c0ef8829105a 0x22bc520406380ea 0x31407483871452 0xbfc08c80a50d32))) (q (q (w 0x24f42a783e70d6e 0x1f4405d40a59296 0x6cc2bf8af1036e 0x18c05dc0f31062) (w 0x29401f84e303be 0x19040ca88b5008a 0x254c3668e7d015a 0x153c060893d1296)) (q (w 0x400e86b70022 0x11c1f3801b00ea 0xfe00088f90092 0x22e44be8ee11a09) (w 0x30fc2538014808b 0x170c5bc8f590ca6 0x16f411e82b10166 0x13d402f8cff0a86)))))))) (q (q (q (q (q (w 0x5040228af103b2 0x6c03a801d008e 0x64c00880010e7a 0x2ac2de40458152) (w 0x15fc0a0805f0a86 0x427c57881d909ea 0x1cf405480450a8e 0xf9c000801d0022)) (q (w 0x12401f819700ea 0x303a022c0470036 0x22745548e1103f2 0xf9c2a985550422) (w 0x13841c5809080c7 0x32545848167138a 0x1fe43d989d9115e 0x138c41888291452))) (q (q (w 0x1b341b683e713aa 0x84434c8a848123 0x2961b68e971372 0x22bc27081671041) (w 0x1fe43d987d1027a 0xdb441888291452 0xb8c4528c6c8153 0x26e405286990c7e)) (q (w 0x1d409081430152 0x2ea052c36d032e 0x634271809101ea 0x1b340c98063014a) (w 0x40228b5f06da 0xf9c03a80110cc2 0x6c024803f032e 0x33e40004045808e)))) (q (q (q (w 0x18c14b804480c7 0xfe000803f032e 0x2022c197140a 0xfe022803f0bae) (w 0x28fc4aa81a712a5 0x1160008011007e 0x912052ce550029 0xf14195862105a6)) (q (w 0x251c57884cd03b2 0x129c04f8c77014a 0xe9411c8015097e 0x255445a8737005a) (w 0x440ca81870232 0xfc000801d0d6e 0x296023801b00ea 0xe9411c84bf005d))) (q (q (w 0x93a017c955128e 0x18cc1e787271726 0x10e471880971872 0xb41d28239002a) (w 0x1d5c43889550e6e 0x7640ee81e30ea6 0x3d4079802f15e2 0x1adc33080a501e2)) (q (w 0x4400e8075007e 0x11c00d80990002 0x129c44c81d0812f 0x10bc00a80af063a) (w 0xb41d282390bba 0x22d408981030e6e 0x40178955128e 0xfc00e801b0022))))) (q (q (q (w 0x272c369893e814b 0x2d043d5811d14b2 0x2bc40ee82ab1c86 0x19840ca80a50366) (w 0x6c04c80750022 0x24fc57840a5808e 0x3c407a80f3005e 0x25c1b48371014a)) (q (w 0x7403a803f008a 0x6c04c80010022 0x24f447c894b008e 0x3a2a017ca050002) (w 0x1ecc3e88e991cd6 0x25e0cb802e808b 0x16ac08c8c3310d1 0x6ac2a3863319b6))) (q (w 0x15f418e87290e4e 0x34400a86a50d5a 0x17741d2802d0472 0xc4c84f87370d6e) (w 0x1d402483e7007e 0x44023801b003a 0x4cc001012e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,2040039),(2,136901613223976),(3,255041945181172799619887079432),(4,631422265859748855400482512948),(5,12281454644),(6,38388006967746293205286972),(7,77077544414117043821928500),(8,1966133),(9,1148539960636350516),(10,14631420108),(11,32040076413534074168787010),(12,9798991877),(13,3557097497),(14,12214247449),(15,69519949634537311873343513),(16,1148550406399467560),(17,15369773261),(19,589413590693635770808459619814562303377413),(20,8117450199125244149812),(21,76775645018622205146882112),(22,140754602909879),(23,4295401497),(24,8117486230121957654672),(26,936840541445914759),(27,814592958816603429256529616920),(28,8892267494514810273925),(29,139103589277737),(30,4295401496),(31,8523259929),(32,1116976830026489993),(33,139654687866904),(34,4828255632321313520579484603298192088031625220),(35,5771796505),(36,6845538329),(37,10268893316),(38,16980582452),(39,1121513960731320345),(41,15385435828521437896805),(42,1843253),(43,136904297988120),(44,1153058409375260712),(46,14161658060),(47,123155504037953),(49,6442999861),(50,100615448576132),(52,633901773564580930594052374703),(53,1035951066443161625),(55,103365100068916),(56,1117002668414541833),(59,487341180580489076776048147448436835418128),(61,79723788034088),(62,84122438541352),(63,2832529518110138789133543960431404370172715048),(64,1008916272526139417),(65,140203907621086),(66,84121834528808),(67,84122371432488),(68,824242853374230568),(69,77380587593332633129156772),(70,7379382251952721133609),(71,1121519457349935129),(72,11602063195352566296687976154915785538914253717512),(73,1062976521021718568),(74,138554371768461),(75,6509994009),(76,54980480770073),(77,136904633532488),(80,14020088513049400057916),(81,120958896726068),(83,6789203543979815608381),(88,34156139364759488244080713),(91,8301967174509163249799),(92,1148539960837677197),(94,4686022490508392587311),(95,5152328794134201770112833819910280),(97,108505261770026216487231561),(98,40877614981342250691794265104494149683),(99,1121522757898084377),(101,4594123672353767642172445292335061995740315689),(102,9150670547926700400680),(104,9187564042126802763982),(105,6936804518167793008680),(106,277331515718263861816842534956),(109,155037179535383),(111,309516143166491394830590509078),(112,9408920468511067455663),(113,16710893592),(114,72846340749789057327202344),(115,574473698252265853157117050920),(116,12618144956902162448454),(118,12685000756),(125,1220660),(127,828752501658509364),(128,10000425012),(130,138555176222745),(132,828757999954894900),(134,67131003715517998240429095559614685224),(135,10268876852),(136,10000310324),(139,9335079445721493610551),(141,32705068839447375633198688172007076402433165434946),(143,1032535087800632760920801976356),(149,140204712927284),(150,100615582834820),(153,1139547055435472961),(165,2341937568904152678801177276535324404637974842568505573441),(166,1116972981668618280),(171,136349106315329),(177,1148540510660558981),(178,1117015866313211991),(179,115464222261430136812830767),(182,136901411913752),(187,136905372803112),(190,132503030833192),(192,114859316620756203868667949),(205,61150653938432733937399144193888419856),(206,99139185689483229163495449),(207,95118829191208),(208,255046176679795873351960272937),(209,846777896961876020),(210,136904835899432),(211,1153061709319971057),(218,37782916814576383022219300),(219,4612235513113841410093),(222,132506789388328),(223,128108608659496),(224,125905692565544),(225,90718635196456),(226,125905154768936),(227,927854235797889169),(228,132506789404712),(229,626472924587502940611713089588),(230,4612172460519565484112),(231,125905155432500),(233,8523224525002509697087),(234,1026915284114505769),(246,136901614297128),(247,100617059360808),(248,96218475716648),(249,127005338427432),(250,100616522227752),(251,127005875298344),(253,132503030603816),(257,819750800901324841),(258,1035927981531652137),(259,1035923583015108649),(264,7707630123940456252785615486599228),(269,3732404118460760474107254697328692),(270,1121500773102043188),(272,101716705189928),(273,17181941812),(275,14362091606),(276,12013690932),(277,574460400068223070638363279400),(279,8560118003803140194344),(280,8560118009300832550952),(281,8560118009300698333224),(282,42540285934638844789093680070411075729),(283,63140865378312755687914631901024313397),(284,1148554810352066750),(287,132503030849576),(290,12483674284),(294,114859759342613973703311405),(297,97318524297256),(298,1121499673590276148),(301,101717106917416),(304,1031422182813761588),(310,1116994424628510761),(311,1000349247404609903721594560550),(314,487305287043602413890328299680920874065986),(316,16644251744),(318,1031427681042202664),(319,16711860310),(322,9150666052579047833641),(324,215),(333,828760198978109492),(334,1148554810351878184),(340,1148513572759175208),(342,833265996822650921),(343,8560320698773867495464),(348,8892362092100640342056),(351,1071984270166769830),(357,846777896961998900),(358,12282388532),(359,12550823988),(360,136901614297140),(363,77380661366775036320866470),(365,314470925933311835586848808985),(372,846774597487591476),(373,846777896022474804),(375,103916265316404),(376,77077913371533558714646569),(379,8892344033168151609384),(380,101717107744820),(381,12685107252),(386,940928126220081600453214134310),(391,1139511322648936488),(392,38386973832963681350492182),(393,139654687866976),(395,136904633532440),(396,16710942744),(397,1387141674270367780),(398,1085495068914720932),(400,855785096552431766),(406,16980090932),(409,9445818459157528158248),(411,9408924972111030395086),(412,9150670547930928742545),(413,9076626847211917049908),(414,1121498015665127448),(416,633902378396466153429483135184),(417,140200014716980),(420,828760199582089268),(421,15385147569556372815908),(422,128150638163960843855085594),(423,9408924959461008801844),(424,139100905914420),(425,9298149899635568771125),(429,21104030014087648528573044235503476758),(430,684600474036781108),(431,123709689569425),(432,135802438254779),(434,1148557009911996468),(441,1022418281489924148),(445,9408947495606456778942),(446,8412706204991721275444),(447,101167016558644),(448,15033171992),(450,1121500773101920308),(456,1008906376451637273),(458,1085487370991141009),(463,1031425482019938356),(472,1144037465621446861),(474,136902620020760),(475,1031425481684066356),(476,136901479923764),(477,8892371076208741384232),(480,1135039063399112893),(481,1148550408010080308),(489,732918235811263865144580898857),(490,990895284060987444),(493,594277717488728213053628383365),(495,1026932878649892996),(498,1117010368755073121),(500,139100503089204),(501,9150584964141087309956),(504,2924887),(506,5192928282312582760395846943146036),(520,125908712800453),(522,140199410892852),(523,37783433282878050243330084),(524,314470925933356879279032705049),(525,1148557006959247508),(526,16980049972),(527,103366442246196),(530,9408979013656686829620),(531,15053020595190753755202),(534,80274080735272),(535,9798992004),(537,74960189907059350239854737),(539,1139511871801598004),(541,139103053660364),(543,114860939934234693262360653),(545,9335097462319832473652),(551,77078171616918100075774004),(552,77380661411837422215725108),(555,72846230033291969760231464),(561,1044961019980455988),(564,990907379897016372),(565,1842030525603495980),(566,1130506872912248884),(569,990904630581076113),(570,932341889620869256),(572,8892375604550803234868),(575,1004416528169443464),(576,1130504672546816052),(579,950360687451996212),(587,100616321048628),(588,16644841496),(597,8560320677882342178868),(600,1085494519158644788),(601,1148554810352246968),(607,1810638),(612,9408830365177337749556),(614,31133566403657354145243156),(615,70126147029240944149037108),(620,1035927981732978729),(623,1112490274037334068),(627,136904230830166),(628,14362550358),(639,1253462),(640,6443040792),(642,14362001432),(648,82473305399348),(650,936828446482432135),(652,1148548762098712766),(660,1646664),(662,201),(665,2031817),(669,16980091054),(670,108314512990342),(680,14093884496543895789647),(684,9445881518899099713708),(687,1153045214430617745),(698,1148557009912471759),(700,1031414484353220741),(704,633902378211998715990989471889),(708,38387195238940657437827097),(709,1148550411231813822),(711,948300458099523999769880616984),(712,1139540462862188716),(715,12819292332),(728,279807698139001512914401493030),(729,4685936919365754150934),(731,112712559526033),(734,1153060609002799278),(736,1139531663682142356),(737,999899734134145169),(739,30527590793275403088855048),(743,132503634845841),(745,1121496367135899673),(748,15503982688),(749,16107970672),(752,1153061708514320556),(757,109957672927257),(767,3948067158065498464297),(784,8892321549808993599661),(828,15101132872),(845,1927607717301207090),(874,15385156547615750807578),(892,2150098843603716459575852614696964),(939,1787965337157812228),(942,1823994134176776196),(943,1842008532686258180),(950,34156139261156903927382064),(953,3318029),(958,3252501),(970,3350811),(974,14698381460),(985,3547433),(986,126035017979635242799349786),(988,1783483730447679532),(989,14499618272979467206722),(990,1819512527466643500),(992,14794766178158820032578),(993,15101247574),(1000,3547445),(1006,3547447),(1007,14942340130748496445506),(1008,4685981958111276752969),(1014,16644841558),(1020,3547457),(1029,3481929),(1033,15385134050510213914643),(1034,14610298737421724516418),(1038,15385039458423552778281),(1042,1499283),(1045,9371945888628964769934),(1047,1544804499565822014),(1049,136354073264332),(1050,1116993323170717828),(1061,3514721),(1068,3481957),(1074,3481959),(1081,138555176222744),(1082,38388006882169101574660118),(1087,3481969),(1092,2089179),(1093,111225787599526599590420497),(1098,140754468831420),(1101,14020097521898996146268),(1126,548888),(1134,1139543212379906212),(1139,21104029996757999467943174895263260718),(1148,16710893632),(1151,4685981958111478079561),(1154,279807093676109723846278717476),(1169,9408920425622596403252),(1170,37783101282035263670394928),(1171,12101501009351378804744),(1176,8560320695475333529748),(1178,72846488539946319787450513),(1190,1010196854899879905402200621122),(1198,16710631448),(1206,936845491261546632),(1209,628943060570866151695617171481),(1217,2576175538225075449395465035399212),(1244,12618036868861838114889),(1246,139105000063164),(1250,1720444885033271358),(1253,3416421),(1255,3383639),(1259,3383607),(1260,3416445),(1267,124825391327875845084078121),(1268,8377269068686499480202566817071126),(1271,3383679),(1276,101709120864280),(1284,1253448),(1285,136899398795288),(1286,10201137176),(1287,589848),(1294,101715093651496),(1296,31133049917346786107006998),(1299,1148519072331612310),(1300,3514711),(1308,1992356458997280194564),(1315,136349710721076),(1317,38388006895679900658098201),(1318,262470492037476332793191841836),(1332,1148557009912398008),(1335,3383655),(1338,262469585527588075255755751428),(1350,4686036004055584063548),(1362,3449175),(1364,3449161),(1369,38387896201690914952200230),(1373,1711437685778513980),(1381,1044961022799282309),(1392,3800421130838347137049),(1394,136901412061238),(1395,40877614983828106289944744062851145801),(1396,138546787393561),(1397,15237402456538739040278),(1399,14020088513050473963580),(1400,255046176679795866753950859272),(1401,14765490323),(1403,1148557009375502524),(1405,279803768023161519357078847496),(1414,126035128835757662777286697),(1417,99136086609449551411879961),(1429,76473745681695617339662520),(1455,138555176222816),(1456,9335174030110970650808),(1461,1396163717401862163),(1465,15237474527328594370598),(1468,8781474434586324025489),(1469,34156213174254881468710950),(1486,5192928279894472839715865408880791),(1506,999900284628361366),(1517,2080894),(1518,1720444885033402430),(1519,16644841544),(1525,108203546837467422882717769),(1527,108202661339699891323461673),(1530,16643792921),(1534,1076487318427582614),(1535,1711436584052072507),(1537,13208364209366475923529),(1538,1153061708514320559),(1539,519972560299795235629690440237428496515116),(1541,16912687228),(1547,108312969494662),(1569,6510264345),(1573,1117015867252736073),(1576,4685896367176019271718),(1577,38387195225417763256680495),(1579,13577366650332836921392),(1580,8855446076609772716231),(1583,9445881518900173586555),(1585,973058653721318497156032217154),(1587,1711436585126035547),(1589,13134568224772871233541),(1593,140204713058509),(1595,1085481871150817420),(1597,9445881521099734130863),(1601,136354474762265),(1602,13134644785966536564809),(1606,1477295590097887300),(1617,17046904958),(1622,120960977502356),(1628,3800421132487614603289),(1629,9445854497302611009720),(1645,33249260510085932839911446),(1654,1603340847884836900),(1659,67),(1662,9445881516150320775343),(1664,1153061707238989974),(1665,9445818456959444811921),(1668,9445881521099398504670),(1676,8377269068685465818510895134269462),(1678,2576175535807150023190463012913176),(1680,74960779977655086718722073),(1683,14093884498192558989367),(1686,13134969046239419998249),(1689,115457101809195093984813111),(1695,9408852908469007302810),(1697,11437553318590417354774),(1700,1135039063399170237),(1704,1085480221950484616),(1705,136904230830152),(1706,1148518522240155798),(1709,1148557009375502556),(1713,12138453053091321929801),(1720,99136086627477144262221829),(1724,1148550411634647238),(1729,311992929976338370547801489474),(1732,1646656),(1735,16912449560),(1742,16643702808),(1746,31133566520765789206003734),(1747,828762948495523990),(1750,166646381761675270),(1753,12618036865013211799574),(1754,1026932878649892999),(1762,14647106643980540108804),(1765,138003474841748),(1767,38388006895679900456771609),(1770,255046176679795867854066466838),(1775,140204377366732),(1778,1148555359436914863),(1780,15033639008),(1781,7010555477762455486575),(1789,77077913371533560258347208),(1793,16710811672),(1794,704536),(1795,136905304703000),(1798,616566985904869154411413684248),(1802,14093884496544365289527),(1816,119687567288493311217205314),(1823,12101519016052702519301),(1826,9076870068535266394247),(1833,9445881521099197178046),(1835,103367843486942513972305945),(1840,609138438975003871660595593416),(1844,124826276812127629019258942),(1845,2150190453584401461496005454520324),(1849,15237506057474526601289),(1853,72544035579941407848849472),(1854,38388006954235494054682697),(1855,106390158108042179981795401),(1856,108505778346419773397311553),(1857,309519165702432890982991708228),(1858,1253440),(1859,38388006882169101775986713),(1861,11363649245956354228265),(1867,12618144960200965808201),(1871,11806425149670295044137),(1885,12987016787982040137801),(1889,1711436585125814331),(1898,11363487112520941248532),(1902,7305658333200229924999),(1911,1085497268072390852),(1916,13577312604387119996969),(1917,14905446628856175190060),(1925,1153061708514443439),(1930,14905446628856040955950),(1933,4685981949314176983048),(1964,1008906931979452512),(1972,136351724003460),(1982,136349710737540),(1984,136354543149262),(1985,1117016417277452433),(1995,9371945888629166096526),(2008,1148555360443424943),(2009,1148554259522642124),(2018,2150158273491163044391430960373764),(2019,136349106053145),(2027,9298240007367076315284),(2068,1085481871150817416),(2074,1044962114592628775),(2076,314467903397401870129397424169),(2083,1657386790648389669),(2103,9445849982156702089420),(2113,15034032224),(2114,6510149697),(2117,17047494782),(2121,51177428023221085793878941840464576518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742937 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x114310880f0339 0x2bc407880f506a6 0x1161f385ff00ea 0x116c73586010369) (w 0x171c1e283cb0532 0x27c25f8045099a 0x64c27a88b7094e 0x546398b5f06da)) (q (w 0x6cc1d2802d0472 0xc4c39b85ff15e2 0x1241f38099003a 0xfc0178075012e) (w 0x400880470036 0x259a00dc09700c6 0x400d84f900aa 0x418c801b812e))) (q (q (w 0xbe5958cba803b 0xc6a01ec01b0079 0xfe16182e31b5a 0x22543ae860118d5) (w 0x15fc01f83631e2a 0x16f411f806911ae 0x13f446d88cd0a86 0x6c000801102ee)) (q (w 0x238c1b6803e808b 0x49c3e38853008a 0xc446298e69024a 0x23242a782c3071e) (w 0x5dc27e88e500b2 0xf400e80010022 0x116144801b0a0a 0x439e801b10e5)))) (q (q (q (w 0x1f1c01f40478022 0xc447348125024e 0x14142a7836d071e 0x40b682890036) (w 0x11c00080430036 0x6c00e803d008a 0x3dc09d80188093 0x1dfc08682e7058e)) (q (w 0x1f043ef82510302 0x27142918237149a 0x1bb421f855102ce 0x276442188af1576) (w 0x273c51487f90fa2 0x4433088311052 0x7b435b836d119a 0x6c282854f0002))) (q (q (w 0x17a00cc6cd0512 0x15b4271811900fe 0x52a02ac54f07ce 0x22bc55d843f0a46) (w 0x644ec88651086 0x20a441689cf1452 0x153c366882500aa 0x13f40f688db11ca)) (q (w 0x11c1b680490d6e 0x440bb88cd008a 0x141401e801d0002 0x232200cc2890036) (w 0x37aa022c4fd00b2 0xf9c6d28cdb03b2 0x7645bc40478afe 0x57400a8af10ca6))))) (q (q (q (q (w 0x2fc0c483b100c2 0x2cc02381190b86 0x16f411e83a10562 0x1cf401d88d70a86) (w 0x40e4464856d0022 0xc46c81991166 0xa24282854f0002 0x27bc603403b8036)) (q (w 0x105c30787c70a46 0x153c46681b51d16 0xdb4144801b0a0a 0x20a2024c1b30d9a) (w 0xb140748983161a 0x15fc0db80490d32 0xa2400d8505119a 0x18fc32086cd06da))) (q (q (w 0x32c06c8ed48093 0x205411b80d50eae 0x1bbc376843f0a46 0x273c3e889d91086) (w 0x19c03688311052 0x44330809109c6 0x1b341b6854f119a 0x39f4024863f0c82)) (q (w 0xa2400d850507ce 0x1e14631841680ab 0x233451c81290362 0x32c21f823680b3) (w 0x78c5b988971086 0x3a5c07484bb00b2 0x153c46680110cc2 0x1904366836d2072)))) (q (q (q (w 0xf9c73e80490c7e 0x154144801b0a0a 0x22bc1c589c48093 0x1244e78a290196) (w 0xdb42a780110cc2 0x141473e86410d9a 0x20ba024c2890036 0x1a6406280e9070e)) (q (w 0x238c02a81190092 0x40e446486b70076 0xc46c88db07ce 0x153c01e80190002) (w 0x13f4144801b0a0a 0x6c00080430002 0xee4fc829c8033 0x40088737034d))) (q (q (w 0x18cc6b184068087 0x167434283c50afa 0x70430d84850b46 0x1260be83e70666) (w 0xd3202acd1915d5 0x9d477d86d110ca 0x321406b87df149a 0x1f1c429803f2126)) (q (w 0x37540f281e700aa 0x236c38588cd0cc2 0x10c471836d0586 0xa2428283e7008a) (w 0xec39b817709fa 0x6c00c83190afe 0x46a02ac0010022 0x1f1c3e68a6f10b2)))))) (q (q (q (q (q (w 0x1540928127007e 0x198402488d70afe 0x238c1b6870b119a 0x141418c80450086) (w 0x1cdc0bb84fd0512 0x4400d80190076 0x3c2c2ac82470002 0x1acc2a385490a9a)) (q (w 0x6439b82890a0a 0x15600080110036 0xc6c3198e730f8d 0x15f40d582210d0a) (w 0x54068831d0c32 0x6c28280490bc2 0xa740bb87370512 0x204a024c0110002))) (q (q (w 0xc1c01f838718be 0x79c31987dd0fa2 0x369466d88311052 0x1acc008873709c6) (w 0x6c28283e70002 0x1662bf82c30512 0x66434880a100ed 0x273c53788a31372)) (q (w 0x49c01f87c70fa2 0x12446b8059024a 0x154444836d006e 0xec022804311c6) (w 0x13f414485050632 0x4008873702ee 0x235a01bc0190036 0xbfc0d082ad0966)))) (q (q (q (w 0x6c28280110002 0x150c6ad403b8512 0x21843e8811e807f 0x1c9c3198c0310d2) (w 0x1a94355857d0356 0x104400a80d1063a 0x14141d2802d0472 0x1acc39b82890036)) (q (w 0xdb400880010bba 0x2324008803f11c6 0x5201fc01b0076 0x31cc39b802d0aea) (w 0x401d88c90022 0xf1408f40438036 0x21a443087d1103a 0x153439482750d4e))) (q (q (w 0x233433085470a92 0x1c2c144801b0a0a 0x435980110e6e 0x1b1c16b40458366) (w 0x336c0ec86330b02 0x14141f386b31b4a 0x129c2bf82890036 0xb41d28239002a)) (q (w 0x12600080110e6e 0x180442c8d2d08b5 0x6cc74581b50f9a 0xd4103405586da) (w 0x46402a82c11aaa 0x12fc04f8c770092 0x1140cc88b3094e 0xb411c80150872))))) (q (q (q (q (w 0x4439b8003074a 0x235c01d88c90002 0x10c471836d007e 0x400c84fd0036) (w 0x283c00e8037007a 0x400d80e30036 0x460f783228003 0x25b200cc53f0875)) (q (w 0x14944a6401b84a6 0xb62b08082803b 0x11ac526801d18cd 0x15741a08d08806b) (w 0xde39d8337093a 0x5201dc5a91c29 0x6201ec79d0b6e 0x2bdc6ad8351180a))) (q (q (w 0xcb44de40198e66 0x71421b403f8002 0x305a021c001143a 0x28c34e864d1c8a) (w 0xfc2a1832d0b22 0x12c446e8eef0002 0x185c4cd85c90b06 0x40218a092072)) (q (w 0x1141f48936808b 0x88a022c00109fa 0x114385856d0e96 0x26d2022c4fd0002) (w 0x402284fd0032 0x4cc6ef80b88033 0x150c19685b702ea 0x22f4024c001021e)))) (q (q (q (w 0x124c150800700e6 0x26b427d89710086 0x26d422789370032 0x66000810f008a) (w 0x20cc3128fb10061 0x150c196841b0092 0x1b640878889007e 0x644cd86b90002)) (q (w 0x13f42748045136a 0xc627b8de88033 0x302c2788e850032 0x7c403d84568033) (w 0x22a021c001047e 0x40e28741037a 0xd447b48bc4808b 0xb3412d827d076e))) (q (q (w 0x1f8416d8547126e 0x26b429989711336 0x1160008537008a 0xf42e0842d016d) (w 0x14dc1968af30a7a 0x64c45e80fb0002 0x160c0df82af0886 0x23840cb8987008a)) (q (w 0x26cc144897b0032 0x14cc1f240458002 0x261a024c2890032 0x1144da80490256) (w 0x11600089511366 0x1072024c0010015 0x644d9804904da 0x1160008951008a))))))) (q (q (q (q (q (q (w 0x11400c810511c5 0x6940028b6080ab 0x23fc50740598002 0x164033c8df00c7) (w 0x13d4534838111ca 0xc46c8005034a 0x40e446540598002 0x13d40178381067a)) (q (w 0x2364506873d0bba 0x19c00080590006 0x6413f800311b2 0x15402284f50702) (w 0x1cc4111402f8512 0x6401788e500b3 0x660008055008a 0x15402280050839))) (q (q (w 0x1624496402f8002 0x88a033c96b12ce 0x253a034c0010e7a 0x107203dc5890832) (w 0x403d8ae505a2 0x13d46a980030136 0x10040cb802a80f7 0x72a03fc70b0006)) (q (w 0xedc7ac821d0736 0x24bc35b82cd05a2 0x1ec03f897f1972 0x64001802f00d2) (w 0x11427a828904fe 0x2f6a00cc00100aa 0x11402a801900b2 0x39ec4a240198002)))) (q (q (q (w 0x53c0a688bc805f 0xe3c43a81190332 0x25440008a1d0a9e 0x640878a1d01fe) (w 0x36744708001038a 0x15624c8380808b 0x42884045808a 0x40a46a8833880b3)) (q (w 0x62c4158f9702ba 0xafc1e9836080d3 0x11fc1fb82910b9e 0x12c401e8bfd046a) (w 0xafa03dc0010b92 0x7fc81483c5191a 0xbbc076859f0c9a 0x25c4057806900f6))) (q (q (w 0x104219858309f6 0x42e4810f00b2 0x40e7857880d3 0x1d1c17f806880f7) (w 0x64373870b0ada 0x164020807b085e 0x3be2020c001021e 0x124c73f8e9f0dd2)) (q (w 0x40e44cd8041135a 0x1ecc554887f1096 0x25c445e81190ff2 0x22c445588ad115e) (w 0xe3c699819910ea 0x254400c84fb0a9e 0x238402284ff0062 0x24c1e0859e8063))))) (q (q (q (q (w 0x71400c86e7037e 0x12fc23440418002 0x22240848fb10822 0x43c240848709be) (w 0x71450e89b50002 0xe52022c0010062 0x1e41a780699aa2 0x240258059085e)) (q (w 0x4444810f0786 0x195c1d38e528013 0x104425f80ed1b96 0x12e0008889007a) (w 0x1254039829f000d 0x1cc00488bc80e7 0x2b2a03cc951136a 0xfac03fc001039e))) (q (q (w 0x37ec2e4847708f6 0x266c2c18d7905e2 0x26d44b882ff00f2 0x1e627d84d51bd2) (w 0x16dc041cc591db9 0x2e407682050a2a 0x24c2045c0011a02 0x71c1eb854105de)) (q (w 0x10bc0458ddf0ad2 0x1ec7be8059029e 0x1c14288bd00c2 0x43c17f85a500e6) (w 0x25c424986e70e9a 0xa8400c8de909f6 0x1e0008951135a 0x15a432a83f508a1)))) (q (q (q (w 0x66445e804b0852 0x1d34003899b0d72 0x643738de900f2 0x44da8951021e) (w 0xc40228e0509ee 0x1324216801a800f 0x158407d85390026 0x16c007401b8002)) (q (w 0x37940c8846d027e 0x4c26483a70166 0x42b080fb0a72 0x1e00388e0801f) (w 0x4e11481010535 0x6a018c6ad08f1 0x1047eb404586be 0x6437385830126))) (q (q (w 0x10600080fb038a 0x12e4c38197000d 0x18403881fb08ad 0x12c4a8405b8002) (w 0x1c64bd84ed0097 0x4a03cc14102c9 0x11e412240138002 0x20cc34f8d3f02c2)) (q (w 0xdec7858f8100ba 0x26d439d8fb30b16 0x1760008387071e 0x3ec037879d0199) (w 0xd8c108406f8002 0x21d42aa855300de 0x269467b802d136a 0x64c45e88970ada)))))) (q (q (q (q (q (w 0x48c4b883e715d6 0x1c29980710032 0x6f40e2831d00ba 0x1022045c0010096) (w 0x225c40286f3002e 0x16c15f83e115d6 0x19dc1b180ed03e6 0x22f429c8d0300de)) (q (w 0x151c2aa85530326 0x18044da83c510ea 0x160c04980370572 0xc7402e808b1336) (w 0x71467b8019037a 0x1c40918971134a 0x12c2b680070a66 0x3e0c00d40178002))) (q (q (w 0x266c16d89b51112 0x64c45e85390082 0x1c44b88017135a 0x254402580070a66) (w 0x1441fb82be802f 0x5041f2401b811a 0x14cc003807109aa 0xdfc2cc8934806f)) (q (w 0x1a8435184df09a6 0x10600085c901f6 0x6c2df90290405 0xf200dce611c8a) (w 0x6c326864b01da 0x64c45e84ad0082 0x3ec0a082ff04da 0x160c2e4807f0a72)))) (q (q (q (w 0x266c01b898709aa 0x5c00380711972 0x2544000853312e2 0x3e0c1b1879c8037) (w 0x154c83788bd06b6 0x3a1c78d87450326 0x3ec09186e70e16 0x44d680750a72)) (q (w 0x26d40078fc68083 0x50417f826d0082 0x254465c899b09aa 0xdc4c380230036) (w 0x32e44cd85830032 0x25c400b800700e2 0x2c49b40078a66 0x982003c001000e))) (q (q (w 0x2542005c00101f6 0x5e7018007800e 0x167200dc4ef000d 0x133c1b983d71a92) (w 0x8e00080190dce 0x1c2ee80310015 0x1a94068400b8002 0x2c20a85e118f6)) (q (w 0x400387371112 0x1c00d804e8017 0x6c4a14017802e 0x10c0114017802e) (w 0x13f402f80fb01da 0x118c0e28013085e 0x40038005034a 0xbec11f822a8037))))) (q (q (q (q (w 0x6a018c00101da 0x6940e284ab09ea 0x6e0008007000a 0x283c46c90390701) (w 0x19c65c897e806f 0x13f427a80368083 0x6c00b80070006 0x13d427c8040806f)) (q (w 0x641c780371b9e 0x6c00b80070006 0x32426c8082806f 0x15a400180b908ea) (w 0xf9c5104041816a 0x2394359800a8087 0x2e00384fd006e 0x12e75d89e71085))) (q (q (w 0x38c421c80410029 0x164217801d0096 0x37143af80fb1112 0x184036863700f6) (w 0x381c1508afb0b62 0x46409381250016 0x78403980431166 0x2364472838107ce)) (q (w 0x13d427c8a0f11b6 0x5c67b801909fa 0xdc00d80070006 0x13d4047400b8002) (w 0x2c00d80071972 0xc00580c7002e 0x1c0b6800b800e 0x1c00585d28033)))) (q (q (q (w 0x2574003400b8032 0x854012840a8033 0x6e40287a900da 0x12aa00cc00b0031) (w 0x4c231842f0062 0x1c2ee81c5000a 0x32e44a440138002 0xc29680131282)) (q (w 0x5c00c800b000e 0x12ac07d80228027 0x1c0e28005034a 0x1a009c0010026) (w 0x2c65c894109f2 0x252400980170032 0x24a400580070006 0x165c1c2400b8016))) (q (q (w 0xedc412839f085e 0x1c00582d1059a 0xe1421740078002 0xb341d28a27026e) (w 0xc015800105a2 0x4e000834e8017 0xb2a00bc0010535 0x417440198002)) (q (w 0x8e00082ea803b 0x442012c00101f5 0x4114402b8002 0xde00080f88063) (w 0xb3a020c0010599 0x4196404b8002 0x1460008a46809f 0x3b202dc0010675)))))))) (q (q (q (q (q (q (q (w 0x412a405d8002 0x19e000834280bf 0xdf2037c0010691 0x41bf40718002) (w 0x1ee00081a280eb 0xf0a03fc0010771 0x411140838002 0x23600089228117)) (q (w 0xd92047c0010849 0x402640918002 0x24e0008468809b 0x86a04bc001083d) (w 0x424040998002 0x28600084968137 0x43a051c0010839 0x417c40a58002))) (q (q (w 0x2ae00082d08153 0x2872002c0010009 0x423640ad8002 0x2d600081c2815f) (w 0x67a05bc00104b5 0x406940b98002 0x2fe00082a88177 0x392060c001061d)) (q (w 0x401440c58002 0x22600080888053 0xf52063c00106b9 0x6ac00e40018002) (w 0x32e690897a8193 0x1b543ca80db1a85 0x293421382c906ce 0x33e0258244819b)))) (q (q (q (w 0x3812068cb5f1365 0x150c03840d3832e 0x34e069895081ab 0x356003804f01a9) (w 0x10ba069c0d3130d 0x5a03dc09700f6 0x1ea06bc02b016a 0xc840f781f50a76)) (q (w 0x2dc02080c10b2e 0x1f603e814e80f7 0x10bc01580b50045 0x13bc069402b812e) (w 0x25e06984e7044e 0x2382060c0071325 0x363c05180d3815a 0x25c2c78d3281b3))) (q (q (w 0x36606080d912a2 0x25c06c858912a1 0x314067807481b3 0x55a062c1c90776) (w 0x25444cd80c5010e 0x36406988e1135a 0x4b403d408797ea 0x363c47089370112)) (q (w 0xe1c68e40cf810e 0x153c0f7832101b3 0x2240968075015a 0x264c4708041015a) (w 0x8ba044c007126e 0xc9c41a80b5010a 0x266c0fb86bd0392 0x24dc05680410112))))) (q (q (q (q (w 0x25c06789ad11c2 0x7bc6d34085810e 0x3da403d4087816e 0x21203dc04101ae) (w 0x14051408597ea 0x2b60428d8f0113 0x28c4a985891339 0x140018097015a)) (q (w 0x13f470640ad810a 0x33e703800502ee 0x2ba206dc3a100e9 0x2b406780050146) (w 0x163c46c40ad810a 0x153c69384fd11ae 0x25740038003012e 0x1a6a067c0ad010a))) (q (q (w 0x38fc4e2830114ea 0x272c40588af190a 0x79c414882d1452 0xf9c6d285b31cae) (w 0x25242bf84f91282 0x48c52589471296 0xc04b854f019e 0x33dc05686cd010a)) (q (w 0x36457340cf800e 0x232450580410d6e 0xc2a788d711b2 0x36627e8007000a) (w 0x3a5c7e240dd832e 0x2a9421f8e3f09c6 0x22ac44b88051086 0xe1c31f89c51cd2)))) (q (q (q (w 0x25041f38ae71cfa 0x252402086b709f2 0x251c49e894b1252 0x25c2a780d901ba) (w 0x1c36680050006 0x21606780ad010a 0x74000861f03a9 0x35435386af007e)) (q (w 0x13ec003804f0a86 0x24da01fc051135a 0xfc470404f8092 0xfe5fa80851b1e) (w 0xdc03683cb004d 0x1ef43be8dc50ee6 0x9e09288cd0f72 0x143c10789270199))) (q (q (w 0xb243da8bff0766 0x2334013836718a2 0x22ac55487dd0332 0x276445887f9049a) (w 0x1b342a78d271152 0xb040644027871e 0x76c02e8ab30426 0x283c013826b0526)) (q (w 0x1ecc4ec884b087e 0x22c445488af10ea 0x1444d28d27071e 0x1b342a7899311c2) (w 0x25c0278027800e 0x2fd401f808512a2 0xfe03781d4806f 0x13f446c9039018d)))))) (q (q (q (q (q (w 0x21404b84f9076a 0x1460cb80370006 0x1adc05580db15cd 0x250465c89290082) (w 0x252427e88cb09f2 0x25c2a78051128e 0x1c01b8003010a 0x65c0458d8e806f)) (q (w 0xdc330874b12a2 0x1244a840518e16 0xf7a037c93700db 0x22f4049847309f6) (w 0x66405d86af0a42 0x27641b180a71136 0x349c1c788a9151a 0x304069860312a2))) (q (q (w 0x216003854f11c2 0x214045ca4b12a1 0x2160288037012e 0x3454681d31335) (w 0x940f7801906c6 0x24dc02080b700ea 0x153c04280c10c06 0x360288037012e)) (q (w 0x25c045802712a1 0x36037800d00a2 0xc5c01b8063012d 0xba013c00d0006) (w 0x25c013819709f2 0x3400180370cc2 0x9e1298230801b 0x344c3804d1311)))) (q (q (q (w 0x2bac01d830a805f 0xe0409189d713de 0xde1c78097001a 0x259c64280bd11cd) (w 0x26044ac84f90422 0x154c2aa897d0afe 0x225c04b83811d0e 0xc4bf803710a6)) (q (w 0xbc366800d128a 0x124497402f800e 0x344a28987005e 0x302017c4ed001b) (w 0x3201bc00d09ea 0x194043403b89ee 0x10406b8075104a 0x18e27a800c80a3))) (q (q (w 0x91400a815f02e1 0x1a1c326864b00ba 0xbdc6a88095013a 0x1c0fd84ad0392) (w 0x3401787c2802b 0xee01d88e0805f 0x19649b811717bd 0x239a037c007016e)) (q (w 0x225c4298211190a 0x16cc1f3855315d6 0x2f427989711d0e 0x2694006856d0afe) (w 0xe3c017812312be 0x52042c0370d9a 0xd8c45e8af3029a 0x15b444b82110326))))) (q (q (q (q (w 0x14e44d9895f134a 0x2f7200ac00d004a 0x27bc575830b206a 0x15542a9801513ae) (w 0x2144cd81c91d0e 0x26cc00ac38f0246 0x3401784d500de 0xec05b893712a2)) (q (w 0x45c03d893680df 0x15b406884f312e2 0x1ee00384d5001a 0x1bc03d86e70029) (w 0x2544027802f0076 0x13e3578070802b 0x400e825f03a9 0x6003802502ea))) (q (q (w 0x1c02e804f00e9 0xf7c0ea8028803b 0x2cc63b8039013e 0x12b400e823d0482) (w 0x14e40128193117a 0x34136800709e6 0x5601d8141002a 0x603886af0001)) (q (w 0x5a00ac01512a1 0x5200bc007007e 0x26b400684f500da 0x34a00ac00d09ea) (w 0x13d40324039800a 0x1c01784d5001a 0x3a045f58500807f 0x34401b802f002a)))) (q (q (q (w 0xde006856d007e 0xec01b80570019 0x32b41ed83de806f 0x157c2bd835f094a) (w 0x64c74388bd0a8e 0x3429c802509e6 0x1c01780150cc2 0x198438589370e8a)) (q (w 0x342b6803f01a2 0x25440318037002a 0x36036800d09ea 0x3200ac0b700a1) (w 0x2d4073400d80c6 0x238401c812f1efa 0x42c02c807c805f 0x26d40108156806f))) (q (q (w 0x52401785e9001a 0x1c01c88e1006e 0xbe27d88e08043 0x9e401785a50041) (w 0x2224022402191c2 0x344da8197130e 0x8401dc193117a 0x1041d180108043)) (q (w 0x1d2008c6bb016e 0x4600880b70082 0x860068021136a 0xfe0628149006d) (w 0x195c0f98b9d01c1 0x1d3405f8037074e 0x238401c803e806f 0xda01fc0211336))))))) (q (q (q (q (q (q (w 0x844cd89b50146 0xbc2b688e10072 0x1540cb800d007e 0xbe27e80218076) (w 0x8201bc00d11ca 0x3ec425f40398112 0x12c12284d30077 0x8c00c80b90d5e)) (q (w 0x663598005015e 0xee04d803b0051 0x218443d888b00ed 0x6ac1a588071052) (w 0x641b1805d0076 0x380c1f38e83078a 0x235c00188d90afe 0x124c46480391b1e))) (q (q (w 0x1acc27c88d111aa 0xdc14e802f11be 0x940038021000a 0x9a017c02109ea) (w 0x2d4122842f03e2 0x9e02580310172 0x8cc0f882570489 0x9c01180e7045e)) (q (w 0x1400180990096 0x9e0068bda8047 0x13e401784f50101 0x65c01740378042) (w 0xe40268b5e8073 0x36d400c403b8042 0x1427c802b0b6e 0x360a00cc007004a)))) (q (q (q (w 0x18cc06f8c030186 0x2cc129828f008e 0x641b1805d074e 0x180c058857f1302) (w 0xc4bf829d130a 0x3400284f512fa 0x2b8445b81d9000e 0x25d409183e70326)) (q (w 0x13d4497897f09de 0xbc67b80030072 0xdc01d8021004e 0x344da4015802a) (w 0x8600a89508033 0x28c4a9402789f2 0xae00a8021000a 0x82017c4ef0041))) (q (q (w 0xfc4676403789fa 0xa425b81ab1b66 0xc4a4894709a6 0x1c00a8021000a) (w 0x33b4823819a8053 0x1b044f4885310f2 0x65445a842d0046 0x148404c86a90062)) (q (w 0x371401b88cb0052 0xf2c3dd88150f8a 0x73474183c5078e 0xbc4a183e70162) (w 0x1acc4a5893d004a 0x124c00189490afe 0xac4a386031282 0x253c4a28929004e))))) (q (q (q (q (w 0x840028955053a 0x44003800d002a 0x13d4006801512aa 0x42146c440058042) (w 0x1a40094011a106 0x283a009c8890106 0x4600889670bd6 0xe8c67e803302c5)) (q (w 0x9403a801700b6 0x10439b86b300fe 0x4200ac0050156 0xf2008c5290cf2) (w 0x328c472401780ba 0xc4da4021801a 0x10040108c4312e6 0x14006893b1316))) (q (q (w 0x8402489548043 0x2010c00d0022 0x261a000c005000e 0x2427e88bd0332) (w 0x18413782168013 0x1f743d9801b0eba 0x29bc09381250026 0xf9c02188b310d2)) (q (w 0x784702807317de 0x2324470800311b2 0x2446b88db11aa 0x440038005119a) (w 0x5447040098042 0x26010800900ce 0xc4bf8cb909cd 0x240cb892f130e)))) (q (q (q (w 0x312a009c0050022 0x5462184d50282 0x6c00a89868037 0x8400880090026) (w 0x244ae89508013 0x6e03c8c428027 0xc00fc01f0009 0x6e2008c430036)) (q (w 0x25fc2778cb91285 0x6c49789870bb2 0x1400480110026 0x4c00a89508027) (w 0x310a004c0210012 0x5a009c0051972 0x26b200ac6550cae 0x5e00488df09fa))) (q (q (w 0x4c4cc80031359 0x244c28011002e 0x26c404688de8027 0x5040634017801a) (w 0x244c28013002e 0x422c004c009129e 0x4e004802d001a 0x176a00bc3a70a31)) (q (w 0x420a004c0090026 0x4e5078081210a 0x4e00984f30cf1 0x23840038543011d) (w 0x363c0268d8f0032 0x9b405189b28037 0x139a010c0050282 0x32e403540239886)))))) (q (q (q (q (w 0xc0118391000a 0x4c00d80210047 0x1be4182401b8092 0xeb40008b6b0a42) (w 0x6002836306de 0x1db4577838718bd 0x66445e80150002 0x2fbc6b8899b0d72)) (q (w 0x27645378aa91d86 0x21ec43c887d0fba 0x2943018c57110a 0x23844d28993126e) (w 0x10041508d9d0032 0x1b9c330874d119a 0x244c384930036 0x600380050026))) (q (q (w 0x6ac053834b10f5 0x264c05080a918ae 0x124c000804111c2 0x6c00982a1130e) (w 0x600280070012 0x18dc31c8ec30069 0x24945bd81af13b2 0x15fc0f0890510f6)) (q (w 0x232446c860318ae 0x233415088d711b6 0x8600380050926 0x124c48281ab00fd) (w 0x235446c80210c06 0x400184fd11ae 0x14004801b0026 0x6e6418001800e)))) (q (q (q (w 0x400d80490045 0x5c00e40018026 0x3e2b08539001e 0x3a00bc4990001) (w 0x64c45e8025002a 0x6449b80cb1336 0x50413687ed09aa 0x40098401002e)) (q (w 0x2007c049000a 0x2544000c00f09ea 0x462188f8801f 0x3a009ce05001e) (w 0x7c008401589fa 0x400180151196 0x1fa00ac013001e 0x2c4c02f880700a6))) (q (q (w 0x4420083e70016 0x2444a980671196 0x243308945002a 0x25244a389550026) (w 0x14000800f0006 0x3a000c00d000e 0x109ea 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h64 h78 h79 h96 h106 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,Z1818,Z2753⟩,⟨⟨Z179,Z3830,Z179,Z179⟩,(R u85 Z1159 85),(R u101 Z2000 101),Z2901⟩,⟨⟨(R u78 Z491 78),Z4018,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1352,(R u108 Z2267 108),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z766 79),Z4135,(R u79 Z766 79),(R u79 Z766 79)⟩,(R u78 Z1545 78),Z2511,Z3418⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1026,Z1867,Z2795⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,Z1200,Z2047,(R u121 Z2937 121)⟩,⟨⟨Z521,Z4043,Z521,Z521⟩,Z1388,Z2329,Z3252⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4154,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u79 Z1596 79),(R Z2592 u122 122),Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u37 Z1910 37),Z2824⟩,⟨⟨Z382,Z3920,Z382,Z382⟩,Z1235,(R u121 (R u106 Z2096 106) 121),(R u108 Z3095 108)⟩,⟨⟨Z565,(R Z4067 u96 96),Z565,Z565⟩,(R Z1441 u96 96),(R u106 (R u78 Z2373 78) 106),Z3304⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),Z2643,Z3540⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z2859⟩,⟨⟨(R u65 Z434 65),(R Z3937 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z660 79),(R Z4098 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1496,(R u79 Z2418 79),Z3328⟩,⟨Z945,Z1765,Z2688,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,Z988,(R Z1840 u44 44),Z2767⟩,⟨⟨Z185,Z3835,Z185,Z185⟩,(R u85 Z1169 85),Z2017,Z2909⟩,⟨⟨(R u78 Z497 78),Z4025,(R u78 Z497 78),(R u78 Z497 78)⟩,(R (R Z1365 u28 28) u59 59),Z2276,(R Z3210 u122 122)⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4139,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1554,Z2560,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1036,(R u101 Z1889 101),Z2799⟩,⟨⟨(R Z296 u69 69),Z3882,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1205,Z2055,(R u121 Z2941 121)⟩,⟨⟨(R Z533 u15 15),(R Z4050 u96 96),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1392,(R (R Z2351 u14 14) u42 42),Z3260⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4158,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1601 u96 96),Z2613,Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u101 Z1932 101),Z2837⟩,⟨⟨(R Z401 u80 80),Z3924,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1248 57),(R u108 (R u106 Z2147 106) 108),(R Z3100 u122 122)⟩,⟨⟨(R u108 Z600 108),(R Z4072 u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1446 u96 96),Z2383,(R Z3314 u96 96)⟩,⟨Z926,Z1725,Z2674,Z3564⟩⟩,⟨⟨⟨Z155,Z3792,Z155,Z155⟩,Z1128,(R u37 Z1972 37),Z2875⟩,⟨⟨(R u65 Z446 65),(R Z3987 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1315,Z2214,Z3178⟩,⟨⟨(R u78 Z706 78),Z4106,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1507,(R u79 Z2428 79),Z3337⟩,⟨Z957,Z1774,Z2694,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1010 u28 28),(R u108 Z1846 108),Z2771⟩,⟨⟨Z193,Z3861,Z193,Z193⟩,Z1182,Z2025,(R u57 Z2924 57)⟩,⟨⟨(R u78 Z502 78),(R Z4031 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,Z1370,(R u37 Z2291 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4144,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1562,(R (R Z2567 u52 52) u58 58),Z3443⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1040,(R u101 Z1895 101),Z2804⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,Z1218,Z2060,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z544 79),Z4057,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1424,(R u106 (R u78 Z2362 78) 106),Z3291⟩,⟨⟨Z897,Z4164,Z897,Z897⟩,(R u16 Z1620 16),(R (R Z2619 u52 52) u59 59),Z3514⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u101 Z1936 101),Z2841⟩,⟨⟨(R Z405 u80 80),Z3928,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1271 121),(R u108 (R u106 Z2158 106) 108),(R u57 Z3112 57)⟩,⟨⟨Z618,(R (R Z4076 u60 60) u96 96),Z618,Z618⟩,(R u85 Z1478 85),Z2390,Z3318⟩,⟨Z930,Z1750,Z2678,Z3570⟩⟩,⟨⟨⟨Z159,Z3820,Z159,Z159⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,Z1326,(R u108 (R u106 Z2253 106) 108),(R Z3183 u58 58)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4111 u60 60),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,Z1518,(R u16 Z2450 16),Z3352⟩,⟨Z968,Z1797,(R u37 (R u21 Z2710 21) 37),Z3615⟩⟩⟩,⟨⟨⟨⟨Z35,Z3668,Z35,Z35⟩,(R (R Z1015 u28 28) u52 52),Z1854,Z2791⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,Z1193,Z2031,(R u57 Z2928 57)⟩,⟨⟨Z512,(R Z4035 u96 96),Z512,Z512⟩,Z1378,(R u101 Z2310 101),Z3242⟩,⟨⟨(R u16 Z797 16),Z4150,(R u16 Z797 16),(R u16 Z797 16)⟩,(R Z1577 u15 15),Z2586,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),Z1905,Z2813⟩,⟨⟨(R u79 Z343 79),Z3910,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1227,(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,Z1434,(R u106 (R u78 Z2368 78) 106),Z3296⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),Z2636,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3780,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1105 85),(R u101 Z1941 101),Z2851⟩,⟨⟨(R u1 Z414 1),Z3933,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1288,Z2183,(R u121 Z3132 121)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4085,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u85 Z1487 85),Z2411,Z3322⟩,⟨Z936,(R u106 Z1756 106),Z2682,Z3577⟩⟩,⟨⟨⟨Z172,Z3826,Z172,Z172⟩,Z1154,(R u101 Z1996 101),Z2888⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4010,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,(R Z1338 u122 122),(R u108 (R u106 Z2263 106) 108),Z3193⟩,⟨⟨(R u79 Z762 79),Z4129,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1533,(R u108 Z2478 108),Z3403⟩,⟨Z972,Z1811,(R u101 (R u85 Z2736 85) 101),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,Z983,Z1822,Z2764⟩,⟨⟨Z180,Z3831,Z180,Z180⟩,(R u85 Z1166 85),Z2009,Z2906⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4019 u96 96),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,Z1358,(R u108 Z2268 108),(R Z3206 u122 122)⟩,⟨⟨(R u79 Z767 79),Z4136,(R u79 Z767 79),(R u79 Z767 79)⟩,(R u78 Z1546 78),(R u121 Z2516 121),Z3420⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1030,(R u37 Z1876 37),Z2796⟩,⟨⟨(R u78 Z290 78),Z3879,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1201,Z2051,(R u121 Z2938 121)⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,Z1389,Z2332,Z3257⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4155,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1597,(R Z2593 u122 122),Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),(R u37 Z1911 37),Z2829⟩,⟨⟨Z383,Z3921,Z383,Z383⟩,(R u57 Z1239 57),(R u121 (R u106 Z2100 106) 121),Z3096⟩,⟨⟨(R u16 Z566 16),(R Z4069 u96 96),(R u16 Z566 16),(R u16 Z566 16)⟩,(R Z1442 u96 96),(R u106 (R u78 Z2374 78) 106),Z3307⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),Z2644,Z3545⟩⟩,⟨⟨⟨Z149,Z3787,Z149,Z149⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z2862⟩,⟨⟨(R u65 Z440 65),Z3938,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u78 Z702 78),Z4099,(R u78 Z702 78),(R u78 Z702 78)⟩,Z1500,(R u79 Z2424 79),Z3331⟩,⟨Z946,Z1770,Z2690,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,(R (R Z1842 u44 44) u52 52),Z2768⟩,⟨⟨Z189,Z3840,Z189,Z189⟩,(R u85 Z1170 85),Z2019,Z2910⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4027,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2278 37),Z3211⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4140,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1557,(R (R Z2562 u52 52) u58 58),Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1037,(R u101 Z1890 101),Z2801⟩,⟨⟨Z319,Z3883,Z319,Z319⟩,Z1206,Z2056,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z539 79),Z4052,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1393,(R (R Z2355 u14 14) u42 42),Z3261⟩,⟨⟨Z883,Z4161,Z883,Z883⟩,Z1608,(R (R Z2615 u52 52) u59 59),Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u101 Z1933 101),Z2838⟩,⟨⟨Z402,(R Z3925 u96 96),Z402,Z402⟩,(R u57 Z1251 57),(R u106 Z2152 106),Z3105⟩,⟨⟨(R u108 Z601 108),(R Z4073 u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u21 Z1449 21),Z2385,(R Z3315 u96 96)⟩,⟨Z927,Z1728,Z2675,Z3566⟩⟩,⟨⟨⟨Z156,Z3810,Z156,Z156⟩,Z1129,(R u37 Z1974 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z3988 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1316,Z2222,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u78 Z707 78),Z4107,(R u78 Z707 78),(R u78 Z707 78)⟩,Z1511,Z2429,Z3338⟩,⟨Z959,Z1775,Z2696,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1011 u28 28) u52 52),Z1848,Z2776⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,Z1187,Z2028,(R u57 Z2925 57)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4032,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,Z1372,Z2299,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u16 Z794 16),(R Z4145 u60 60),(R u16 Z794 16),(R u16 Z794 16)⟩,Z1566,Z2579,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1041,(R u101 Z1896 101),Z2806⟩,⟨⟨(R u79 Z334 79),Z3895,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1220,Z2062,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z545 79),Z4060,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1428,(R u78 Z2365 78),Z3292⟩,⟨⟨Z898,(R Z4165 u60 60),Z898,Z898⟩,(R (R Z1628 u28 28) u64 64),Z2627,Z3515⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3775,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z2842⟩,⟨⟨Z406,Z3930,Z406,Z406⟩,(R u121 Z1274 121),(R (R u106 Z2168 106) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z4077 u96 96),(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u85 Z1481 85),Z2394,Z3319⟩,⟨Z931,(R u106 Z1752 106),Z2679,Z3572⟩⟩,⟨⟨⟨Z160,Z3821,Z160,Z160⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z462,Z4000,Z462,Z462⟩,Z1328,(R u108 (R u106 Z2260 106) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4113,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,(R Z1521 u14 14),(R (R Z2456 u44 44) u64 64),Z3378⟩,⟨Z969,Z1801,(R u37 (R u21 Z2716 21) 37),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1017,(R u108 Z1855 108),Z2792⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,Z1195,Z2035,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z515,Z4038,Z515,Z515⟩,Z1381,(R u101 Z2317 101),Z3245⟩,⟨⟨(R u16 (R (R Z801 u14 14) u15 15) 16),(R Z4151 u60 60),(R u16 (R (R Z801 u14 14) u15 15) 16),(R u16 (R (R Z801 u14 14) u15 15) 16)⟩,(R u79 Z1591 79),(R Z2588 u122 122),Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),Z2814⟩,⟨⟨(R u79 Z344 79),Z3914,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1230 u96 96),(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨⟨(R u79 Z555 79),Z4064,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1435,(R u78 Z2370 78),Z3298⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),Z2639,Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3782,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),Z1957,Z2852⟩,⟨⟨(R u1 Z417 1),Z3934,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1293,Z2188,(R u121 Z3137 121)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4086,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R u85 Z1488 85),(R u79 Z2412 79),Z3323⟩,⟨Z941,Z1757,Z2683,Z3578⟩⟩,⟨⟨⟨Z173,Z3827,Z173,Z173⟩,(R u85 Z1156 85),(R u101 Z1997 101),Z2894⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4011 u60 60),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,(R Z1339 u122 122),(R u108 (R u106 Z2264 106) 108),Z3198⟩,⟨⟨(R u79 Z763 79),(R Z4130 u60 60),(R u79 Z763 79),(R u79 Z763 79)⟩,(R u78 Z1536 78),(R Z2485 u80 80),Z3412⟩,⟨Z979,Z1812,(R u101 (R u85 Z2742 85) 101),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3652,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z984,Z1831,Z2765⟩,⟨⟨Z181,Z3832,Z181,Z181⟩,(R u85 Z1167 85),Z2011,Z2907⟩,⟨⟨(R u106 Z495 106),Z4022,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1363 u28 28) u59 59),(R u108 Z2269 108),(R Z3207 u122 122)⟩,⟨⟨(R u79 Z768 79),Z4137,(R u79 Z768 79),(R u79 Z768 79)⟩,(R Z1548 u96 96),Z2537,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1033,(R u37 Z1885 37),Z2797⟩,⟨⟨(R u78 Z291 78),Z3880,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1202,Z2052,(R u121 Z2939 121)⟩,⟨⟨Z528,(R Z4047 u60 60),Z528,Z528⟩,Z1390,Z2343,Z3258⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4156 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u79 Z1598 79),Z2594,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),Z2830⟩,⟨⟨Z389,Z3922,Z389,Z389⟩,(R u57 Z1242 57),(R u108 (R u106 Z2144 106) 108),(R u108 Z3097 108)⟩,⟨⟨(R u16 Z576 16),(R Z4070 u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1443 u96 96),(R u78 Z2375 78),(R Z3312 u96 96)⟩,⟨Z924,Z1712,Z2645,Z3546⟩⟩,⟨⟨⟨Z150,Z3789,Z150,Z150⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2863⟩,⟨⟨(R u65 Z441 65),Z3939,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2201 108),Z3155⟩,⟨⟨(R u78 Z703 78),Z4104,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1501,(R u79 Z2426 79),Z3333⟩,⟨Z954,Z1771,Z2691,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,(R (R Z1843 u44 44) u52 52),Z2769⟩,⟨⟨Z191,Z3841,Z191,Z191⟩,(R u85 Z1171 85),Z2022,Z2911⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,(R Z1367 u59 59),(R u37 Z2281 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4141,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1558,(R (R Z2563 u52 52) u58 58),Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,(R u101 Z1891 101),Z2802⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3884,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1214,Z2057,(R u121 Z2943 121)⟩,⟨⟨Z541,Z4053,Z541,Z541⟩,Z1422,(R u78 Z2359 78),Z3262⟩,⟨⟨Z894,(R Z4162 u60 60),Z894,Z894⟩,(R u16 Z1609 16),(R (R Z2616 u52 52) u59 59),Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2839⟩,⟨⟨(R Z403 u80 80),Z3926,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1265 121),(R u108 (R u106 Z2154 106) 108),(R u57 Z3106 57)⟩,⟨⟨(R u108 Z611 108),(R Z4074 u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1470,Z2387,(R Z3316 u96 96)⟩,⟨Z928,(R Z1734 u42 42),Z2676,Z3568⟩⟩,⟨⟨⟨Z157,Z3816,Z157,Z157⟩,(R u21 Z1130 21),Z1983,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z449 65),Z3992,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1319,(R u108 (R u106 Z2250 106) 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4109,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,Z1513,Z2435,Z3339⟩,⟨Z962,Z1782,Z2698,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1013 u28 28) u52 52),(R u108 Z1849 108),Z2778⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z3868,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1189,Z2029,(R u57 Z2926 57)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4033,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,Z1373,(R u101 Z2304 101),Z3239⟩,⟨⟨(R u16 Z795 16),Z4147,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1571,Z2580,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z2811⟩,⟨⟨(R u79 Z335 79),(R Z3903 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1221,Z2063,(R u121 Z3027 121)⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,Z1429,(R u106 Z2366 106),Z3293⟩,⟨⟨Z899,(R Z4166 u60 60),Z899,Z899⟩,(R u37 (R u1 Z1666 1) 37),Z2630,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z2849⟩,⟨⟨(R u1 Z408 1),Z3931,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1277 121),Z2170,(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z4078 u96 96),(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R u85 Z1482 85),Z2399,Z3320⟩,⟨Z932,Z1754,Z2680,Z3574⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,(R u21 Z1142 21),(R u101 Z1988 101),Z2886⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,(R Z1336 u122 122),(R u108 (R u106 Z2261 106) 108),Z3186⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4124,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,(R Z1524 u14 14),(R u108 Z2467 108),Z3385⟩,⟨Z970,Z1808,(R u37 (R u21 Z2719 21) 37),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R u108 Z1858 108),Z2793⟩,⟨⟨(R u78 Z287 78),Z3876,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1197,Z2045,(R u121 Z2935 121)⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,Z1384,(R u101 Z2322 101),Z3246⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1592,(R Z2589 u122 122),Z3495⟩⟩,⟨⟨⟨Z87,Z3747,Z87,Z87⟩,(R u85 Z1060 85),(R u37 Z1907 37),Z2815⟩,⟨⟨(R u79 Z346 79),(R Z3915 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1233 u96 96),(R u57 Z2083 57),(R u121 Z3040 121)⟩,⟨⟨Z558,(R Z4065 u96 96),Z558,Z558⟩,Z1436,(R u78 Z2371 78),Z3301⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),Z2641,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3783,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),Z1958,Z2855⟩,⟨⟨(R u1 Z421 1),Z3935,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1305,(R (R Z2191 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4087,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R u85 Z1490 85),Z2416,Z3325⟩,⟨Z943,(R u106 Z1758 106),Z2684,Z3579⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,(R u85 Z1157 85),(R u101 Z1998 101),Z2896⟩,⟨⟨(R u78 Z486 78),(R Z4012 u60 60),(R u78 Z486 78),(R u78 Z486 78)⟩,(R Z1340 u122 122),(R u108 (R u106 Z2265 106) 108),Z3199⟩,⟨⟨(R u79 Z764 79),Z4133,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u78 Z1543 78),Z2488,Z3415⟩,⟨Z980,Z1813,(R u101 (R u85 Z2745 85) 101),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,(R (R Z1839 u44 44) u52 52),Z2766⟩,⟨⟨Z184,Z3833,Z184,Z184⟩,(R u85 Z1168 85),Z2016,Z2908⟩,⟨⟨(R u78 Z496 78),Z4024,(R u78 Z496 78),(R u78 Z496 78)⟩,(R (R Z1364 u28 28) u59 59),(R u108 Z2274 108),(R Z3209 u122 122)⟩,⟨⟨(R u79 Z770 79),(R Z4138 u60 60),(R u79 Z770 79),(R u79 Z770 79)⟩,Z1553,Z2541,Z3432⟩⟩,⟨⟨⟨Z61,Z3716,Z61,Z61⟩,Z1035,(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨(R u78 Z293 78),Z3881,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1203,Z2053,(R u121 Z2940 121)⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,Z1391,(R Z2350 u42 42),Z3259⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4157 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u79 Z1599 79),Z2607,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,Z1931,Z2832⟩,⟨⟨(R Z400 u80 80),Z3923,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1245 57),(R u108 (R u106 Z2145 106) 108),(R u108 Z3098 108)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4071 u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1445 u96 96),Z2382,(R Z3313 u96 96)⟩,⟨Z925,Z1724,Z2646,Z3563⟩⟩,⟨⟨⟨Z151,Z3791,Z151,Z151⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z2869⟩,⟨⟨(R u65 Z443 65),Z3986,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2205 108),Z3158⟩,⟨⟨(R u78 Z705 78),Z4105,(R u78 Z705 78),(R u78 Z705 78)⟩,Z1504,(R u79 Z2427 79),Z3335⟩,⟨Z956,Z1773,Z2692,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,(R (R Z1844 u44 44) u52 52),Z2770⟩,⟨⟨Z192,Z3854,Z192,Z192⟩,Z1180,Z2023,(R u57 Z2923 57)⟩,⟨⟨(R u106 Z501 106),Z4030,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1369,(R u37 Z2285 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4142,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,Z1560,(R (R Z2565 u52 52) u58 58),Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1039,(R u101 Z1894 101),Z2803⟩,⟨⟨(R u79 Z331 79),Z3885,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1215,Z2058,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z543 79),Z4056,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1423,(R u106 Z2361 106),Z3263⟩,⟨⟨Z896,Z4163,Z896,Z896⟩,(R u16 Z1614 16),(R (R Z2618 u52 52) u59 59),Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u101 Z1935 101),Z2840⟩,⟨⟨(R Z404 u80 80),Z3927,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1268 121),(R u108 (R u106 Z2156 106) 108),(R u57 Z3111 57)⟩,⟨⟨(R Z612 u80 80),(R Z4075 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u85 Z1475 85),Z2388,Z3317⟩,⟨Z929,(R Z1737 u42 42),Z2677,Z3569⟩⟩,⟨⟨⟨Z158,Z3817,Z158,Z158⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R Z2883 u64 64)⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,Z1325,(R u108 (R u106 Z2252 106) 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4110,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,Z1515,(R u16 Z2439 16),Z3341⟩,⟨Z967,Z1785,Z2699,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1014 u28 28) u52 52),(R u108 Z1853 108),Z2790⟩,⟨⟨(R u78 Z284 78),Z3873,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1191,Z2030,(R u57 Z2927 57)⟩,⟨⟨(R u106 Z505 106),Z4034,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1375,(R u101 Z2307 101),Z3241⟩,⟨⟨(R u16 Z796 16),Z4148,(R u16 Z796 16),(R u16 Z796 16)⟩,(R Z1574 u15 15),Z2583,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),Z2812⟩,⟨⟨Z336,Z3909,Z336,Z336⟩,Z1224,Z2064,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z550 79),(R Z4062 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1430,(R u106 Z2367 106),Z3295⟩,⟨⟨Z901,Z4167,Z901,Z901⟩,(R u37 (R u1 Z1672 1) 37),Z2633,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3778,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z2850⟩,⟨⟨(R u1 Z411 1),Z3932,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1282,Z2181,(R u57 Z3124 57)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4079,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R u85 Z1484 85),(R Z2406 u15 15),Z3321⟩,⟨Z934,(R u106 Z1755 106),Z2681,Z3575⟩⟩,⟨⟨⟨Z162,Z3825,Z162,Z162⟩,(R u21 Z1144 21),(R u101 Z1995 101),Z2887⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4008,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R Z1337 u122 122),(R u108 (R u106 Z2262 106) 108),Z3192⟩,⟨⟨(R u79 Z761 79),Z4128,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u78 Z1532 78),Z2469,Z3401⟩,⟨Z971,Z1810,(R u37 (R u21 Z2720 21) 37),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,(R u108 Z1859 108),Z2794⟩,⟨⟨(R u78 Z288 78),Z3877,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1199,Z2046,(R u121 Z2936 121)⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,Z1385,Z2325,Z3251⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u79 Z1595 79),(R Z2591 u122 122),Z3496⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,(R u85 Z1062 85),(R u37 Z1908 37),Z2823⟩,⟨⟨(R u16 Z358 16),Z3916,(R u16 Z358 16),(R u16 Z358 16)⟩,(R Z1234 u96 96),(R u121 (R u106 Z2093 106) 121),(R u121 Z3041 121)⟩,⟨⟨Z562,(R Z4066 u96 96),Z562,Z562⟩,Z1440,(R u106 Z2372 106),Z3302⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),Z2642,Z3525⟩⟩,⟨⟨⟨Z139,Z3784,Z139,Z139⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z2856⟩,⟨⟨Z429,Z3936,Z429,Z429⟩,(R Z1309 u28 28),(R (R Z2193 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨(R u78 Z654 78),(R Z4097 u60 60),(R u78 Z654 78),(R u78 Z654 78)⟩,(R u85 Z1493 85),(R u79 Z2417 79),Z3327⟩,⟨Z944,Z1761,Z2686,Z3589⟩⟩,⟨⟨⟨Z178,Z3829,Z178,Z178⟩,(R u85 Z1158 85),(R u101 Z1999 101),Z2897⟩,⟨⟨Z488,Z4017,Z488,Z488⟩,Z1341,(R u108 Z2266 108),Z3200⟩,⟨⟨(R u79 Z765 79),Z4134,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1544,(R u57 Z2490 57),Z3417⟩,⟨Z981,Z1815,(R u101 (R u85 Z2746 85) 101),Z3635⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
