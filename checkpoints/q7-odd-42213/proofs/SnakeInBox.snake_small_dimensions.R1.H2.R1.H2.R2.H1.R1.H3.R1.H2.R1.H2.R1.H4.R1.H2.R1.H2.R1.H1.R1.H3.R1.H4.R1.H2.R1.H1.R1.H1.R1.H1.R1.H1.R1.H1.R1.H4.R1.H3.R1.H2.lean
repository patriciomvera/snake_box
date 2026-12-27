import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2687686 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783057) (lf 12839492372788973043788) (lf 3408153)) (node (lf 7674638247921714299016) (lf 68723570810925) (lf 1603340847750348836) (lf 3260747)) (node (lf 14698111123) (lf 1695949) (lf 1974385) (lf 3219847)) (node (lf 15503515783) (lf 1744981) (lf 16712016089) (lf 1753174))) (node (node (lf 11074084997) (lf 1482805) (lf 16980353229) (lf 3326247)) (node (lf 46730922074117) (lf 1564735) (lf 9076870068535266394310) (lf 3490135)) (node (lf 4228046863) (lf 15906611405) (lf 9445818464107209818288) (lf 105562780467216)) (node (lf 1433773) (lf 1761367) (lf 1711436586065690684) (lf 126458199326806))) (node (node (lf 4764917767) (lf 1482921) (lf 778319) (lf 3375413)) (node (lf 14295670933) (lf 1441187619047604256) (lf 68727060930661) (lf 3391845)) (node (lf 10805780625) (lf 14966972615) (lf 2023603) (lf 125354526933016)) (node (lf 15906218149) (lf 119311441764505) (lf 141304224751857) (lf 138555109113976))) (node (node (lf 92918464454791) (lf 8254906427) (lf 141302345441441) (lf 3522881)) (node (lf 1253401) (lf 125358554259588) (lf 139104127590605) (lf 3375473)) (node (lf 10773348923201055662084) (lf 132506252353681) (lf 16443416757) (lf 117659824472116)) (node (lf 16040452239) (lf 14967087323) (lf 3252619) (lf 16040452239)))) (node (node (node (lf 1204357) (lf 132504104607917) (lf 139103053766869) (lf 3522841)) (node (lf 5570207763) (lf 139101174472891) (lf 9003074085041039229092) (lf 3178833)) (node (lf 12684894357) (lf 5436448837) (lf 1657386792662171728) (lf 3441021)) (node (lf 26940786663433) (lf 1531274456545771540) (lf 8389615707) (lf 1966192))) (node (node (lf 13221601413) (lf 1387141674136125460) (lf 6510338139) (lf 3457321)) (node (lf 10182981044251920580612) (lf 4362592303) (lf 9076870067985174806694) (lf 3244381)) (node (lf 10551960966120767406094) (lf 5436465223) (lf 1007699) (lf 123154966773776)) (node (lf 1417261) (lf 1540278906820018198) (lf 139105067180221) (lf 125359358771296))) (node (node (lf 11208302727) (lf 1581209) (lf 122610177982670) (lf 3506485)) (node (lf 1677910035) (lf 17248559265) (lf 68727060930605) (lf 3359079)) (node (lf 15100813457) (lf 16040714383) (lf 1859795) (lf 138548666662936)) (node (lf 3288719399) (lf 136904298930389) (lf 141304224686273) (lf 3288719399))) (node (node (lf 1207006484530044932) (lf 12819325083) (lf 9445746397716005126304) (lf 3227973)) (node (lf 10330320810210796666888) (lf 1468220762757849094) (lf 1957999) (lf 3539313)) (node (lf 810742502202318980) (lf 6107603027) (lf 16577781975) (lf 136351522422836)) (node (lf 35737416622097) (lf 14967070875) (lf 3350935) (lf 35737416622097)))) (node (node (node (lf 1409359877) (lf 1466419) (lf 139103322218709) (lf 3359007)) (node (lf 10403111059) (lf 12953559221) (lf 61029808365639) (lf 3375445)) (node (lf 990895282853200020) (lf 7315497029) (lf 141303419363565) (lf 3383707)) (node (lf 1333091880732508168) (lf 119311307530437) (lf 16980599003) (lf 123159530176596))) (node (node (lf 1105927) (lf 12148056213) (lf 6510338127) (lf 3244331)) (node (lf 12147925139) (lf 12953575611) (lf 136905372803303) (lf 3375457)) (node (lf 2214797329) (lf 7449731143) (lf 679987) (lf 138548129792016)) (node (lf 4094009381) (lf 9076798002144061571270) (lf 9445872513900345000124) (lf 126459138850916))) (node (node (lf 13355901063) (lf 2039961) (lf 53332555735073) (lf 3277117)) (node (lf 47830433718279) (lf 55531042021381) (lf 13429788193594314162220) (lf 3195245)) (node (lf 1351717) (lf 62128917192781) (lf 16980582645) (lf 116559507521576)) (node (lf 7449468967) (lf 1008925627905638552) (lf 141303419248833) (lf 7449468967))) (node (node (lf 13758472325) (lf 9224227824150620029082) (lf 194620404039779) (lf 3162439)) (node (lf 1261025489527668744) (lf 127007486173319) (lf 7449927759) (lf 3375481)) (node (lf 56628003282983) (lf 12470404365078758055954) (lf 3080313) (lf 117660629778496)) (node (lf 35737416605713) (lf 53332555817045) (lf 3547567) (lf 35737416605713)))) (node (node (node (lf 4630683653) (lf 1482931) (lf 16980386013) (lf 3326245)) (node (lf 29138736029715) (lf 12685058221) (lf 1612345298024710182) (lf 3490133)) (node (lf 6375612443) (lf 15906513101) (lf 132507057856689) (lf 3539327)) (node (lf 385069) (lf 9003002018649834406036) (lf 2072701) (lf 136353669906516))) (node (node (lf 4764803079) (lf 1564839) (lf 6376087639) (lf 3178801)) (node (lf 14295441557) (lf 35738356260897) (lf 1080992019110461608) (lf 3514795)) (node (lf 6510092321) (lf 100949364644900102929432590) (lf 2007267) (lf 1245208)) (node (lf 12685025453) (lf 9076798002144061472918) (lf 210014909087838) (lf 131956831289446))) (node (node (lf 22541666164741) (lf 1116998272785121432) (lf 1585320401323032608) (lf 3408193)) (node (lf 14429659287) (lf 125907840311429) (lf 132507057823917) (lf 3211631)) (node (lf 55528894308389) (lf 132506252353743) (lf 16980549845) (lf 131952670539816)) (node (lf 11879702671) (lf 6241869907) (lf 3162371) (lf 11879702671))) (node (node (lf 44532435656713) (lf 68723570860085) (lf 55531981545509) (lf 3342663)) (node (lf 14563877013) (lf 647245) (lf 132507192058063) (lf 3473785)) (node (lf 96218610196615) (lf 14698602707) (lf 3080313) (lf 131954281152576)) (node (lf 62125695639569) (lf 68725987057749) (lf 3522833) (lf 62125695639569))))) (node (node (node (node (lf 155653) (lf 132504104607919) (lf 123709890978005) (lf 3424537)) (node (lf 7674638256168252850316) (lf 11658630518499585720364) (lf 130307766132933) (lf 3293515)) (node (lf 14698373275) (lf 1794253) (lf 62129856946257) (lf 3375485)) (node (lf 1384489) (lf 51132995624981) (lf 9445854497302812360920) (lf 1835104))) (node (node (lf 13221568645) (lf 33538661834789) (lf 1826911) (lf 3375401)) (node (lf 46732801155093) (lf 4362592315) (lf 9076870068535266394278) (lf 3539287)) (node (lf 6375530511) (lf 15906480269) (lf 9445818464106941382832) (lf 1179664)) (node (lf 1532077) (lf 52232641372183) (lf 1711436586065559612) (lf 131955757547606))) (node (node (lf 4765048839) (lf 1482905) (lf 123710025195735) (lf 3391797)) (node (lf 117110136283269) (lf 1441187618913386528) (lf 62129722662989) (lf 3424613)) (node (lf 12953329817) (lf 16040714439) (lf 2056419) (lf 126454038577176)) (node (lf 15906349229) (lf 136904298930391) (lf 141304224751841) (lf 15906349229))) (node (node (lf 84122371432581) (lf 94905178124558541550665754) (lf 9445746397716005191888) (lf 3547567)) (node (lf 18143619768341) (lf 1630279) (lf 139104127590573) (lf 3408241)) (node (lf 10773348927599370608644) (lf 1080978823360118928) (lf 16712130791) (lf 123157382692916)) (node (lf 1450033) (lf 14832853203) (lf 3260675) (lf 1450033)))) (node (node (node (lf 1204359) (lf 132503030833297) (lf 14832853205) (lf 3277083)) (node (lf 3422740499) (lf 12685107381) (lf 9003056068993060733092) (lf 3211601)) (node (lf 12684894349) (lf 6241787981) (lf 1657386792662171696) (lf 3506557)) (node (lf 26940786647049) (lf 1531270608053633044) (lf 8389615675) (lf 2031736))) (node (node (lf 11074183301) (lf 1387137825643986964) (lf 53332690001999) (lf 3522857)) (node (lf 10182981059645083369476) (lf 532543) (lf 132506789404901) (lf 3277149)) (node (lf 10551960982613844508694) (lf 6376005711) (lf 1007667) (lf 125353990062096)) (node (lf 3288703013) (lf 1540282755446259734) (lf 141304224719037) (lf 126458870415456))) (node (node (lf 13355786375) (lf 2040001) (lf 1843297) (lf 3522869)) (node (lf 47830433718291) (lf 9445602264933595480224) (lf 68726792429645) (lf 3424615)) (node (lf 15101075617) (lf 1712209) (lf 1859763) (lf 98967321215016)) (node (lf 4228259887) (lf 123709622493337) (lf 141304224555201) (lf 4228259887))) (node (node (lf 9731940485) (lf 16845889723) (lf 9445746397715736690848) (lf 3260741)) (node (lf 1261025489527685140) (lf 1468229558850871302) (lf 7584211047) (lf 3359091)) (node (lf 1026919682631073957) (lf 5704933395) (lf 2023655) (lf 138550545711156)) (node (lf 62126769446959) (lf 14698569883) (lf 3416479) (lf 62126769446959)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 15101305045) (lf 3522847)) (node (lf 14161240211) (lf 139101174472885) (lf 61029808136231) (lf 3391829)) (node (lf 990895282853200012) (lf 7315628109) (lf 132507192107217) (lf 3408255)) (node (lf 1333091880732491784) (lf 121510599237829) (lf 16980598971) (lf 125358553464916))) (node (node (lf 1006706695) (lf 9002857884217955877012) (lf 6510338127) (lf 3260715)) (node (lf 14295408787) (lf 12953575599) (lf 136905372803301) (lf 3408225)) (node (lf 4362346521) (lf 5302181903) (lf 1666398938913718322) (lf 92369177608216)) (node (lf 7315234853) (lf 8191327264458147414166) (lf 9445872513899808129212) (lf 131956697071716))) (node (node (lf 13356032135) (lf 12953493657) (lf 1585320401457348688) (lf 3326269)) (node (lf 5838659603) (lf 1459212463857246212) (lf 13429788191944442740780) (lf 3309933)) (node (lf 29140078370853) (lf 62128917192721) (lf 16712114405) (lf 117659019165736)) (node (lf 7449600047) (lf 1117012018962530456) (lf 1157563659344281792) (lf 7449600047))) (node (node (lf 918828891648401540) (lf 1548349) (lf 15504023779) (lf 3211591)) (node (lf 10805780631) (lf 127008023044231) (lf 7449927727) (lf 3408249)) (node (lf 56627600613383) (lf 14430150867) (lf 3080313) (lf 123158187999296)) (node (lf 62126769446957) (lf 68725987057755) (lf 3383707) (lf 62126769446957)))) (node (node (node (lf 4630814725) (lf 12148170899) (lf 139103053717709) (lf 3211559)) (node (lf 46730922074131) (lf 16980091061) (lf 128108608413863) (lf 3539285)) (node (lf 4228128791) (lf 14832738501) (lf 9445818464107210014928) (lf 83572547584016)) (node (lf 483373) (lf 9002984002601856041108) (lf 68727731888189) (lf 138552693194836))) (node (node (lf 1543626759) (lf 1368215) (lf 778331) (lf 3211569)) (node (lf 117108257235077) (lf 35738356162593) (lf 1117024664621465768) (lf 3539297)) (node (lf 35736342700049) (lf 14027448519) (lf 2007251) (lf 116558433779736)) (node (lf 15906250925) (lf 9076798001593970114710) (lf 210014909087806) (lf 136354877866086))) (node (node (lf 22541666230281) (lf 4228358203) (lf 123710025212065) (lf 3440961)) (node (lf 14429642899) (lf 125908377182341) (lf 139104396091597) (lf 3244399)) (node (lf 55528088969221) (lf 123709085573265) (lf 16980549813) (lf 105565196386356)) (node (lf 11745419407) (lf 8255152219) (lf 3187075) (lf 11745419407))) (node (node (lf 82209907356971112272592904) (lf 35738221977645) (lf 1603340847750594628) (lf 3162443)) (node (lf 7969714099905612644488) (lf 745549) (lf 132507192058031) (lf 3506553)) (node (lf 15503532199) (lf 14430134419) (lf 3080313) (lf 136352327729216)) (node (lf 91882494582086001678942224) (lf 68725987057741) (lf 3178773) (lf 91882494582086001678942224))))) (node (node (node (node (lf 141838207991812) (lf 132503030849681) (lf 139103322218715) (lf 3473689)) (node (lf 7674638256168252833928) (lf 11658900736126696767532) (lf 130307497435301) (lf 3342667)) (node (lf 119859250946194) (lf 1794255) (lf 62129856716849) (lf 3391869)) (node (lf 26940786663461) (lf 51132995510293) (lf 2056315) (lf 1867876))) (node (node (lf 10000375941) (lf 33538661720085) (lf 53332690034775) (lf 3408169)) (node (lf 46732801122309) (lf 4362592315) (lf 9076843046387410583718) (lf 3391835)) (node (lf 6375858199) (lf 8707854109071898083468) (lf 9445818463007429755056) (lf 116557896908816)) (node (lf 1532079) (lf 1540282755446358086) (lf 1711436585126035516) (lf 136353804124246))) (node (node (lf 9597689991) (lf 2039989) (lf 123710025162959) (lf 3424565)) (node (lf 7822230218758660702340) (lf 12953559217) (lf 62129722662957) (lf 3457381)) (node (lf 15100813465) (lf 16040845519) (lf 2056403) (lf 131951596797976)) (node (lf 15906218125) (lf 123709622509721) (lf 141304224751809) (lf 15906218125))) (node (node (lf 92918464454789) (lf 12685107355) (lf 8302034753247350751392) (lf 3178821)) (node (lf 13745439023113) (lf 56630687948871) (lf 1080994217999302828) (lf 3457393)) (node (lf 125906229502117) (lf 1728595) (lf 16712130775) (lf 126455917625396)) (node (lf 35737416622121) (lf 14967070931) (lf 3293443) (lf 35737416622121)))) (node (node (node (lf 9798992004) (lf 132504104607889) (lf 16980353243) (lf 3293467)) (node (lf 5570224147) (lf 139100906021045) (lf 9003074083391570215076) (lf 3293521)) (node (lf 846764701211852940) (lf 7315529805) (lf 1657386792661942320) (lf 3539325)) (node (lf 1333091880732508196) (lf 1531274456545656852) (lf 1007707) (lf 2064508))) (node (node (lf 13221666949) (lf 1387141674136010772) (lf 6510338135) (lf 3162411)) (node (lf 10268876947) (lf 516155) (lf 136904835916005) (lf 3293533)) (node (lf 10551960982613844508686) (lf 7449747535) (lf 811091) (lf 126453501706256)) (node (lf 4094042157) (lf 119311441748167) (lf 9445872513900345131228) (lf 131956428636256))) (node (node (lf 11208351879) (lf 1384601) (lf 53332690051153) (lf 3522875)) (node (lf 1677910023) (lf 1613893) (lf 68726792429613) (lf 3539303)) (node (lf 106113677861009) (lf 62128917192783) (lf 1728691) (lf 105564391079976)) (node (lf 7449485359) (lf 136903762026649) (lf 141303956250849) (lf 7449485359))) (node (node (lf 11611021453) (lf 12550824091) (lf 9445746396616225063072) (lf 3293509)) (node (lf 1261021641035644936) (lf 127008023109831) (lf 7584211023) (lf 3391859)) (node (lf 1026915284316102788) (lf 6107619411) (lf 2023639) (lf 1572928)) (node (lf 35737416605737) (lf 9224371956933029675162) (lf 3449251) (lf 35737416605737)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 139103322218701) (lf 3178789)) (node (lf 7748434236364146507923) (lf 139101174472877) (lf 1612349146651181126) (lf 3424597)) (node (lf 990895282450497676) (lf 14027432133) (lf 132507192107185) (lf 3441023)) (node (lf 11342766245) (lf 9003002018649834406084) (lf 16846119099) (lf 126458065109076))) (node (node (lf 1543577607) (lf 1466535) (lf 794719) (lf 3309867)) (node (lf 117110136283283) (lf 1581121) (lf 136904835899561) (lf 3440993)) (node (lf 6509830169) (lf 7449862223) (lf 2023669) (lf 98966247473176)) (node (lf 7315365933) (lf 9076798002144061571222) (lf 9335178535360133824700) (lf 136354743648356))) (node (node (lf 22541666164743) (lf 16711688345) (lf 1585320401457348640) (lf 3350935)) (node (lf 5838659591) (lf 1459221259950268420) (lf 139104396091621) (lf 3342701)) (node (lf 55528357437477) (lf 12396644407632502292496) (lf 16712114389) (lf 123156577386536)) (node (lf 11879702695) (lf 1117015867454570648) (lf 1157563658807279808) (lf 11879702695))) (node (node (lf 96216999387271) (lf 35738222026805) (lf 1876069) (lf 3227975)) (node (lf 10805780629) (lf 117661570228358) (lf 7449731119) (lf 3424633)) (node (lf 1324083581899038726) (lf 14698586323) (lf 3080313) (lf 125357211287616)) (node (lf 35737416572945) (lf 68725718605909) (lf 3178761) (lf 35737416572945)))) (node (node (node (lf 9463472261) (lf 1532083) (lf 14832804045) (lf 3227943)) (node (lf 46732801122323) (lf 16980091053) (lf 127008828350631) (lf 3359063)) (node (lf 6375612439) (lf 15906480325) (lf 9445818464107210014896) (lf 92368640737296)) (node (lf 483375) (lf 9003002017000365523092) (lf 68726792364093) (lf 123159664394326))) (node (node (lf 4764852231) (lf 1107989973884518550) (lf 6376054863) (lf 3260721)) (node (lf 117110136316053) (lf 1441187619047702576) (lf 1117024664621449384) (lf 3342691)) (node (lf 53328528744465) (lf 14966989007) (lf 2056439) (lf 117657945423896)) (node (lf 12684992677) (lf 123709622509781) (lf 210014908956734) (lf 138553901154406))) (node (node (lf 9740061023700435124228) (lf 8254890043) (lf 141302345490593) (lf 3473729)) (node (lf 14429642887) (lf 116561924366468) (lf 139104396091565) (lf 3285391)) (node (lf 55528894341157) (lf 132506252353741) (lf 16443547861) (lf 1474612)) (node (lf 16040452263) (lf 6376087579) (lf 3195139) (lf 16040452263))) (node (node (lf 6493974569610265067656) (lf 68723839311925) (lf 1603340847750594596) (lf 3195211)) (node (lf 1270064576834265106) (lf 745551) (lf 131407143362735) (lf 3539321)) (node (lf 15503581351) (lf 14698569875) (lf 16712130777) (lf 138551351017536)) (node (lf 91882494649641645491191824) (lf 68725718556749) (lf 3277077) (lf 91882494649641645491191824))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 15101305051) (lf 3490073)) (node (lf 1543675923) (lf 11658900734477227950124) (lf 9003074085041039229124) (lf 3359055)) (node (lf 12684894363) (lf 14631420108) (lf 62129722499121) (lf 3416479)) (node (lf 22542605918217) (lf 1531274456545771588) (lf 1024123) (lf 1884262))) (node (node (lf 11074117765) (lf 1387141674136125476) (lf 6510338139) (lf 3424553)) (node (lf 10182836929063844724740) (lf 4362592303) (lf 9076870068535266164902) (lf 3178845)) (node (lf 10551816850932691550222) (lf 1695823) (lf 1007715) (lf 117657408552976)) (node (lf 12483674284) (lf 1540282755446358038) (lf 141304224768237) (lf 138552827412566))) (node (node (lf 10134560903) (lf 1581225) (lf 123160269373646) (lf 3473717)) (node (lf 1237015) (lf 12953559201) (lf 68727060930637) (lf 3539301)) (node (lf 12953329809) (lf 14966972559) (lf 2056371) (lf 136349643374616)) (node (lf 1433647) (lf 136903762043033) (lf 141304224686305) (lf 1433647))) (node (node (lf 756683911430455428) (lf 16845873339) (lf 9445746397716005191840) (lf 3195205)) (node (lf 18143619751945) (lf 56630687883271) (lf 1135039063399170220) (lf 3482023)) (node (lf 125906229436549) (lf 5839167571) (lf 2040055) (lf 131953475846196)) (node (lf 62125695688745) (lf 16846151899) (lf 3326211) (lf 62125695688745)))) (node (node (node (lf 1089541) (lf 8855301943827497320616) (lf 123709890928845) (lf 3326235)) (node (lf 10134659219) (lf 16980091067) (lf 1892455) (lf 3162451)) (node (lf 990879889287708812) (lf 6241755205) (lf 1657386792527724592) (lf 3359103)) (node (lf 1333088032240467976) (lf 121510599237843) (lf 1007675) (lf 117661971955796))) (node (node (lf 13221798021) (lf 12685058213) (lf 6510338135) (lf 3195179)) (node (lf 117108257235091) (lf 516143) (lf 128108608659625) (lf 3318163)) (node (lf 1318945) (lf 6375989319) (lf 811059) (lf 131951059927056)) (node (lf 7315267629) (lf 122609976533143) (lf 9445872513900345131196) (lf 136354475212896))) (node (node (lf 11208417415) (lf 2039977) (lf 53332690051105) (lf 3178813)) (node (lf 5838675991) (lf 55531042086981) (lf 13429734148748914294828) (lf 3178861)) (node (lf 123708011454617) (lf 53331750412305) (lf 9224480056518695862450) (lf 1376296)) (node (lf 4228243495) (lf 136904298930329) (lf 141303956250817) (lf 4228243495))) (node (node (lf 13758505101) (lf 16845856923) (lf 6913040483) (lf 3342661)) (node (lf 1261025489527685128) (lf 118211393151111) (lf 7584210991) (lf 3252619)) (node (lf 1368103) (lf 5839151123) (lf 2039929) (lf 116561118134336)) (node (lf 62125695672361) (lf 1810525) (lf 3514795) (lf 62125695672361)))) (node (node (node (lf 2483200005) (lf 1378133375302656018) (lf 15101305037) (lf 3227941)) (node (lf 1220629) (lf 16980123837) (lf 1612349146651181094) (lf 3473749)) (node (lf 990895282853150860) (lf 14832771277) (lf 132507057856721) (lf 3506559)) (node (lf 8560081976655523119240) (lf 8117540287063797563540) (lf 138555311210682) (lf 131955623329876))) (node (node (lf 2617319431) (lf 1466519) (lf 6376087639) (lf 3326251)) (node (lf 10268876933) (lf 35738356260913) (lf 136905372803241) (lf 3490145)) (node (lf 4362346513) (lf 7449731087) (lf 2056437) (lf 105563317338136)) (node (lf 11879686309) (lf 9076770979996205891734) (lf 9445872510601273245884) (lf 138553766936676))) (node (node (lf 13745036271621) (lf 16711491737) (lf 1585320401457250336) (lf 3375425)) (node (lf 118207768879239) (lf 125908377247941) (lf 132507057823949) (lf 3162479)) (node (lf 29139809902597) (lf 12396716465226540220432) (lf 16980549861) (lf 126455112319016)) (node (lf 12819243183) (lf 6376104027) (lf 1157561459784024256) (lf 12819243183))) (node (node (lf 113261375774854) (lf 68723839311931) (lf 59930162520101) (lf 3293511)) (node (lf 10268876937) (lf 126457663250566) (lf 13503521126143398363182) (lf 3449251)) (node (lf 1324114368627269638) (lf 14295916691) (lf 3080313) (lf 126456722931776)) (node (lf 62126769446953) (lf 53332555767885) (lf 3260685) (lf 62126769446953)))) (node (node (node (lf 10000343173) (lf 1466515) (lf 16980353237) (lf 3309863)) (node (lf 29138736029701) (lf 9298023808194401697964) (lf 131407143297191) (lf 3424599)) (node (lf 4228079639) (lf 13758931085) (lf 8892402629997261095088) (lf 98965710602256)) (node (lf 163831125229612) (lf 9003002018649834291348) (lf 1711436586065690716) (lf 125358687682646))) (node (node (lf 2617434119) (lf 1581237) (lf 778327) (lf 3227955)) (node (lf 14295408773) (lf 1441187619047702560) (lf 1941613) (lf 3375461)) (node (lf 53330676293657) (lf 16040730831) (lf 2023635) (lf 123155503644696)) (node (lf 11611185293) (lf 136903762043093) (lf 210014103650366) (lf 136355548954736))) (node (node (lf 84122371432583) (lf 4228341811) (lf 123709890961569) (lf 3506497)) (node (lf 963853893275631750) (lf 125358017388676) (lf 132507057627309) (lf 3342703)) (node (lf 55528894275589) (lf 123709085556881) (lf 16443547829) (lf 116560312827956)) (node (lf 16040583343) (lf 104576584825608357357961242) (lf 3227907) (lf 16040583343))) (node (node (lf 7674566190327676371080) (lf 68723839311917) (lf 1603336999258325028) (lf 3244363)) (node (lf 12550627475) (lf 181425459019852) (lf 131957436039342) (lf 3187075)) (node (lf 127005338427527) (lf 981902380739747986) (lf 17249018073) (lf 1736788)) (node (lf 97318524493969) (lf 12839492374438441861196) (lf 3375385) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0e172842b0749 0x16f23e2c41f0b69 0xd9c1d347c78b0e 0x1f2e29485bc8f93) (w 0x1b8c360c7070d81 0x17cc34e83aa8dc7 0x10bc3e6c0ef0bfe 0x1f4618f80728f9f)) (q (w 0x16ce2db85370b65 0x8a22dbc42f0755 0x1c4434e47d38146 0x1f5e38387048fab) (w 0x11542cf87d98d66 0x1f7626583fb0fb7 0x1f7e02a80590009 0x15062a0854b0945))) (q (q (w 0xb7a3f0c4eb0b75 0xe541cc84d5005a 0xdd42ac85910b5a 0x45c13281048fc7) (w 0x1f542ff47e5821e 0xe9a3f4c3a70fcf 0x2cc00647eb8a62 0xe541cc802d0fdb)) (q (w 0xe7c29d83968fdf 0x16b42a28398872f 0x15a417b439f8ab2 0x1c3a3f8c3b3076a) (w 0x1fd638187f38e22 0xece1d9853f0771 0x1e4a1dcc0cf0b6d 0x16de3cb879b09aa)))) (q (q (q (w 0x16b23fbc7130b7d 0x11bc24a47f98a7a 0x1c3c38886f08ff7 0x2f41cc47fd8aea) (w 0x17b437a85768fff 0x1962401c6b51003 0x1c0433e48058e0e 0x202638886b0900f)) (q (w 0x1bac299480b8e1e 0x15442c146eb8be6 0x203e2aa8582901b 0x195c2f9870f0b79) (w 0x1e0c1e5877e9023 0x205637b86449027 0x205e3c183c50f01 0x1acc40cc7070d25))) (q (q (w 0x924126874c9037 0x2026404869c903b 0x197c40fc6b90d6d 0x2014321482188ae) (w 0x20962c385b89047 0x1a642f786490455 0x20a629485b8904f 0x1bfc327482b874a)) (q (w 0x20be2f78716905b 0xb0a418c6f30aed 0x15843ff48338cb2 0x20d638886568fff) (w 0xb04400c8010cb5 0x17cc32b82c0906f 0x20ee2dd88398e1e 0x20f632d88150459))))) (q (q (q (q (w 0x16ca370c7110dc1 0x15643cc483f89aa 0x1abc34148418aa2 0x210e0cf82ff0c6a) (w 0xcce19983371055 0x156c19bc2930b61 0x211613985b09057 0x18de0cf85e90c6d)) (q (w 0x11fa423c3730731 0x156c2d848498a5e 0x164c0d3484b8536 0x213e2168456909b) (w 0x48c09088210581 0x48e27585be8243 0x208620f85590731 0x2146205841d060d))) (q (q (w 0x16ca429c7070c85 0x192242ac42109b6 0xe2a42bc6990d72 0x1b9c34b4827904e) (w 0x216623f838b0d8a 0x1c3a253c56b094d 0x20e42df4835906a 0x217641182c290b7)) (q (w 0x16c242fc6b90d31 0x12fc2d9445d88ba 0x196c37b86f490c3 0x21960a280fa90c7) (w 0x16f2433c7110d91 0x14ac2de48698b1a 0x21b62c883ec90d7 0xe2a206c40d060d)))) (q (q (q (w 0x18d40cf486f8a62 0x1b86370870e8c6b 0x4041f648718a1a 0x14ac115410186fa) (w 0x1c3c32185bd06fb 0x195c32c85f30bd6 0x205640a870887db 0x1c223f7c8510fdd)) (q (w 0x20542d148518dee 0x21741164873845a 0x168a43ac15903ee 0x161c2d048778b0e) (w 0x1fba43dc4bf10f3 0x91439a47ef86e6 0x2014382487d84a2 0x153a43fc2bf100b))) (q (q (w 0x10b41d248818b2a 0x22162f9869d1107 0x1b62443c08f0019 0x13dc403c2ff100e) (w 0x1fbc17a48898552 0x1bdc34f47ef80a6 0xaac160488b8e2a 0x177a447c139111b)) (q (w 0x1431888918dde 0x122c0e084e69127 0x1bdc3134895890e 0x14448867e912f) (w 0x1f642d1489185fe 0x226616d88948fb3 0x1a4244dc6ef0cfd 0x10d422b4885910a)))))) (q (q (q (q (q (w 0x227e0be81a6913b 0xa3e147829d034d 0x1da206c4210819 0x56423f41db83b6) (w 0x179e2f485e69143 0x21f204ac21b0129 0x8742a7421b84fa 0x21f635c86a08bd3)) (q (w 0x632451c5850b79 0xae43e348a582b2 0x1c0c38a84550b46 0x1a7c2f985ed0d62) (w 0x161c1b383a50d3a 0x16442a742b987f2 0x22a61e88582914f 0x160a455c1590901))) (q (q (w 0x208c15f48ad8aa6 0xc1a457c2291047 0x148c28e833b09be 0x14763ec845489bf) (w 0x1f6629181bb0a35 0x22c62aa83bf0b05 0x22ce16188050b41 0x1a741dc48b584fa)) (q (w 0x140c22b48b78be6 0x1c1435b85b90b42 0x17cc2f585ef0e1e 0x161c32b86590cbe) (w 0xb0c0fb874e8d6f 0x4fc3ae827d0d6e 0x1f3a35bc76d085a 0x22ca3e7c135019e)))) (q (q (q (w 0x148c28d81e3097e 0x127c24d833b0f12 0x14c3ae827d05ea 0x91435b876d027e) (w 0x5ec3c0824b0b0e 0x18262f886088d6f 0x158c35b88b10efd 0x115a35bc7390936)) (q (w 0x14a41c448b386a6 0x17bc38486990b46 0x17be32286490bda 0x19162f085df0009) (w 0x14c42f686950711 0x17bc2d182290e12 0x1a662a984868d2b 0xe2245cc60101e1))) (q (q (w 0xe22442c367110a 0x22f611588bb8a62 0x1db245fc6430d26 0x1a5413e88c18496) (w 0x1ce405183f90b0e 0x10d422a46b78d6e 0x2316122875c9187 0xde444046b78d6e)) (q (w 0x5a2463c3071103 0x9f434a48c9805e 0xfe43ae88cb8146 0x1b7e31b86de919b) (w 0x1ce42c382451199 0x233e188859e919b 0x18aa468c17b0e9d 0x17c4325462b8be2))))) (q (q (q (q (w 0x192e449819e8be3 0x22fa449c8cd1181 0xb3424548cd8146 0x1a4c466838d02a2) (w 0x17bc11448cd8146 0x9f405185ef8a56 0x18c40cf48cb9196 0x2356294859e91a7)) (q (w 0x173c3b648d78712 0x236633f82fe8b9f 0xa2e14c828b034d 0x1b9214cc8050b49) (w 0x164c2f446e58dce 0x148c3ec81d5034e 0x1f662a3823283ab 0x1c1c30048db9096))) (q (q (w 0x6f40b448dd8c86 0xb7418d85b3045e 0x5aa46fc699005e 0x227a470c22f037a) (w 0x70411a854f0b26 0x16ca44fc5510ac6 0x227c46f88e1081a 0x158c2c183ad032a)) (q (w 0xbb41c0849d0936 0x7dc452489f8aa2 0x1e243ae878511bf 0x111c3f848e38e9e) (w 0xbb4029844b0476 0x12742b1854f0b22 0x227c11a857f0aa2 0x238420685b491cb)))) (q (q (q (w 0xdec006802f0d32 0x126c02988e50a8a 0x6542a882ed093a 0x1384122816a881b) (w 0x7042a78379060e 0x65411a840d0b4e 0x1544176849d0ac6 0x28c115416b913e)) (q (w 0xd4e1a98722832b 0x1222206c1351139 0xb341c545a789c6 0x1d7447180a30916) (w 0x1a4c31387cb048a 0x17cc2f585ed0e1e 0xb0432b86590cb6 0x4fc0fb82ab086a))) (q (q (w 0x14043a7824b0eda 0x1ce424e849b02de 0x5ae0bd816b0aa2 0xc5c26f81b90b65) (w 0x164c18381a709b6 0x5f411a854f0b22 0x17042c183ad03aa 0x127c24d85630f12)) (q (w 0x5ac2a882ed093a 0x176c2ec800482d7 0x224c0b5878c875b 0x137e373862882d7) (w 0xb8c44146278c0a 0x1a4e06780ea8c53 0x18a434e85f30bfe 0xd9c125877d027e))))))) (q (q (q (q (q (q (w 0x1e9c122876b0146 0x16e2314c73902d6 0x220c19686a1105e 0x10ac0ca84570a56) (w 0x19fc16a82ff02b2 0x177c2ed85e10cca 0x16406580050bb2 0x3c4075838b00aa)) (q (w 0x17fc32086910d62 0xfdc09f80a306ce 0x28c44246a187e2 0xae2417c3f90ed7) (w 0x31c1d542b9885a 0xa0c41686d69127 0x74c196850309ee 0x1f1c2dc81b504b6))) (q (q (w 0x1c5422985a30b3e 0x17cc2f686b10e06 0xae4441869d0d3e 0x123c1718587085a) (w 0xb8c417836707f2 0x232c1258770905b 0x1ce40b5882d07f2 0x20bc1228760905f)) (q (w 0x1ce40b58629105a 0x20b609a80ee8c53 0x5440ac848b0ee9 0x177c3ef87ce905f) (w 0x13b417f867f0bc2 0x65429582150b72 0x28c1c582cd105e 0xfdc1f882450eb6)))) (q (q (q (w 0x1904216849d0936 0x1c5434e85f30d22 0xd9c441869f0bda 0x1a7e0bd874d05c6) (w 0x1a7c122876b0eb5 0x154417187710ef2 0x17042e2873902d6 0x5643cf469f8c52)) (q (w 0x1dae05188cd117e 0x3ac160812508a9 0x17ac30086590d66 0x5ec3a981f70ed6) (w 0x4fc2a8849d0936 0x22142e087a30146 0xbfa092c0a305c6 0x19fc350805d069e))) (q (q (w 0x177c2ed85e10bea 0x34400a80050bb2 0x3c41c584570196 0x17fc34886b101d6) (w 0x10b4441869d0be6 0x28c09f82e306ce 0x176609283f107ee 0x176e0fb86571119)) (q (w 0x196c348c6f70c05 0xaac06482c101d6 0x180c09080ea8d43 0xce422b86b50bda) (w 0xbfc21884ed069a 0x1f7c2ef85e10cfe 0x176c2f986870d42 0xb8c0fb813f0146))))) (q (q (q (q (w 0x17b432d888c8243 0x7dc09080f10c06 0x17643d1817b0ea6 0x28c09283f707e2) (w 0x2232090c13f0b82 0x176c3a5412583ee 0x220c34e817b0be6 0xb8c3b0876706ce)) (q (w 0x1a7c0908245027e 0x1ce40b586290b82 0x176609786928243 0x18a42a881211151) (w 0x112c2b1838102d6 0xa3c2d841218936 0x1b7a1c7c38f02d7 0x16f40e984f7054a))) (q (q (w 0x148c3c445db8b72 0x14c1d082f50676 0x1d3a2f6c49f0936 0x8aa092c657024a) (w 0x27c0ab80f111ba 0x17842ef80050fbe 0x4fc3ae819f0c62 0x164c0d381a90e9e)) (q (w 0x3442a782a50552 0xd94298836f0f96 0x1a7438783a50756 0xb8c21681250be6) (w 0x158c11a8245093a 0x17b439c813f0aa2 0x16ca2efc76d02fa 0x6e40dd85e1883e)))) (q (q (q (w 0x15141c745ed841e 0xbd419d85ed03aa 0x14c1d0844b07a2 0x126c0be8583093a) (w 0x177c2b1849f0aa2 0xefc3c041d582f6 0x160c09081d50efe 0x92c2a8849b0ac6)) (q (w 0x486090877e83ab 0x1e0417683730fe1 0x7521c7c0530476 0x22dc092449d8afe) (w 0x1e243b6813f05c6 0xe3c1a087ee824b 0x4842e085c5024a 0x12740bd873903aa))) (q (q (w 0xb6c24541258aa2 0x756216845482f7 0xbd21c7c09f01e1 0x1b4041449d80a6) (w 0x177e29585a28b8b 0x17ac32187050452 0x12741df87ee8bd7 0x202422b449d8aaa)) (q (w 0xb6c1cb45ed8756 0x18a6092878c8c07 0x48609082ed0939 0x1f1a24ec2ab057d) (w 0x18c638782ab086a 0xb0c0f1887b0a3d 0x18c42f986570e06 0x9f409f849f0936)))))) (q (q (q (q (q (w 0xad42ea87390676 0x78e314844b024a 0x153a24dc42d0ea5 0x1d722f9c377043e) (w 0x78e460824503c6 0x4940f186b70f19 0x49409082f4824b 0x188a090c25100a6)) (q (w 0x208c11341258e22 0x1c04317819e83c7 0x18be36f84f68c53 0x153a318c3730769) (w 0x1682136c26f04da 0xa7a137c4c90502 0x7d4161426584ca 0x16e4370850a8c87))) (q (q (w 0x1a4e27781e70cff 0x16f234ec2cd072d 0x11f234fc43f0556 0x1ad611586a18a5e) (w 0x16e235bc4eb0b71 0x1bdc38a46df90e2 0x12b423984a48dc3 0xacc0d347058ac6)) (q (w 0x1c06f42b18562 0x110c1d840df8012 0x36c006470f86f2 0x1d2e293859e8e2b) (w 0x199a3b5c05b0e45 0xd0c27f46678e02 0x13c427988428f9f 0x1f7e23984a289e7)))) (q (q (q (w 0x1252371c6e30a15 0x13ac28547ef89d6 0x202629384948fe3 0x1b2a361c6f70d85) (w 0x161c36f46cb8dc2 0xd64222846a8dbf 0x110c203846688d7 0x49609286c88dc3)) (q (w 0x1b12364c4c10b41 0x214437a46c58dce 0x161c373c5710b46 0x1bde3ea86f08deb) (w 0x208e1b38571074e 0x1f1a417c4190b61 0x13a425048518ffa 0x16be26a85ae90e3))) (q (q (w 0x21ee3cb84eb0f29 0x15c2442c04b0949 0x10fc41146f78dee 0x227e18c846c911b) (w 0x125a2f3c5e70009 0x7d439748a988de 0x99c2a748b783ee 0x19863318660917f)) (q (w 0x16d2466c46f0931 0xe9a470c4bf0b0a 0x161c21f869f1116 0x238e0db820e9117) (w 0x119a472c4110731 0xa240d348e78846 0xb8c4384289852a 0x23a623984a090e3))))) (q (q (q (q (w 0x16b2309c6630c25 0x161c34f48eb8906 0x23be155883691db 0xb5417f889b0cd1) (w 0x23b415588389137 0x23c62a1848c9073 0x23ce01381bf02d9 0x76a3e8c0290fa1)) (q (w 0x1594458404d809a 0x169e2ab85a683b7 0xcca0bdc55d02f5 0x157444c4333887a) (w 0x17962f280049133 0x122eec5dd0009 0x18b40cf40058bc6 0x67e319819e8bc7))) (q (q (w 0x98a10bc63f042d 0x19ec17f42638c9a 0x18ce33e82fe8c5b 0xbfa31fc68105fd) (w 0x1a1417f464d8d06 0xce6343833885ff 0xf7a1b8c68f06e1 0x1af423843df8d4a)) (q (w 0x14ce376853288e3 0xce2308c7110c21 0x1c1c1ef43398e22 0x14ce383853287bf) (w 0x17e2303c6b90c0d 0x198c13145f98cc6 0x198e37f867084c7 0x178a338c6ff0dad)))) (q (q (q (w 0x1bfc31645e38dfe 0xdc637f83708c5b 0x177233dc7010da1 0x1c0431945dd8e02) (w 0x185e37786168c67 0x19a230ec6ef0c39 0x1bbc33a46698dde 0x85e37782168ceb)) (q (w 0x17da335c6dd0cd5 0x1b7431e45f78dba 0x1636e80048c7b 0x18fa0cfc6dd033d) (w 0x1abc306463f8dba 0x19b6357866c8c1b 0x1a3233bc6af0ced 0x1abc356467d8d5e))) (q (q (w 0x179635785e48d03 0x1862326c6af0c99 0x195430746198caa 0x188632a86208c1f) (w 0x1f8a329c6550ca5 0x56435a46558606 0x1a1640082c28d07 0x1a1e0ac8849044d)) (q (w 0x55c10a82130c95 0x1a1a346c22d0452 0x89a343c8530d82 0x17c4361868f8d42) (w 0x13042d0870d0e12 0x15ac25246a582b2 0x13940e185b08d5b 0xe5c18e85450d5f)))))))) (q (q (q (q (q (q (q (w 0x10441cf85590732 0x15d443182be8d6b 0x210a35ec2ab0d73 0x11f423f81af0622) (w 0x1d9c27587648d87 0x1abe35785ac8da3 0x1b5e32386c508f9 0x56435282270a4e)) (q (w 0xfbc22a46dd8982 0x1bbe166839c8ddb 0x1a96352852b0db9 0x18b40ad866505a5) (w 0x45a36ec47d08f6 0x1d2c23e46ff91e6 0x2242380c6c10fae 0x1392383c36b06d2))) (q (q (w 0x21bc11447098382 0x2132388c8531032 0x1d2e2d985b10376 0x192a2f7c5ef0d29) (w 0x23ba34ac17102e6 0x8040d347e383ee 0x109c4344207840e 0xd341a882fe9093)) (q (w 0x16e2431c5e7109b 0x151c2da486f8b1a 0x1b4037823309ca 0x156c458c11711e6) (w 0x23de2a283b691eb 0x1414426842710dd 0x16ec2c7863690df 0x23e64248505109a)))) (q (q (q (w 0xa1a214c42908a9 0x23ba143c5e30c9e 0x7dc16148fb827e 0x193436984d291fb) (w 0x23fe1b4838889a7 0x115c1fb843105fd 0x179a480c84d08b2 0x28404d8903819a)) (q (w 0x241630480f101de 0x241e04d80c901d5 0x10a2484c4df0df1 0x5dc0c6442987e2) (w 0x13ac23cc4791217 0x161428586930a66 0xb542d985b1097e 0xe2c04583ef089a))) (q (q (w 0x191404d80eb0712 0x19a402c80550e0e 0x240446c8621120a 0xd3440c862b0c12) (w 0x2182383c42906a2 0x243622c850f07de 0x16402a89070c89 0x10a446c884d120a)) (q (w 0x24161a8834d0c12 0x243437987070df9 0x1bec40f86f90dca 0x112c2eb81350af6) (w 0x8fc3bf855b0a02 0x1c1e2c985b08af7 0x16c2480c4291201 0x4fc2ad86ed1146))))) (q (q (q (q (w 0x197c3f9881f086a 0x175c15582c10cae 0x1dec09f85010896 0x1f422bdc23f0af6) (w 0x45c1ce88f5038a 0x156c20f80c10b6a 0x23cc11946ed8a8e 0x156c20f80c1022e)) (q (w 0x107c06088f49147 0x1bb445148f58e4e 0x1600285fc8ddb 0x11ec23e815b05a5) (w 0x1bb61b986ec9147 0x243631686a70801 0xc74119802f05bd 0x16c42d9839d0a8e))) (q (q (w 0xdcc2ad841f0182 0x161421185bc921f 0x175c4874911876a 0x8fc2bd85010896) (w 0x3041cc457b8f02 0x1fba487c55b083e 0xa6c2bd47ef88de 0x238647085b88af7)) (q (w 0x16f2489c35108b1 0x163c21a8915855a 0x79c4808637122f 0x207c37887f303de) (w 0x3ba480c5790df6 0x15ea48cc055019a 0x240609a877f1202 0x60c09786ed11e9)))) (q (q (q (w 0x24042bd81f90a02 0x16e413086368ddb 0x115c282886f11f2 0x1fcc0f781e7086a) (w 0x15e437d881f0de2 0x98614d857b0dda 0x15ec0fb823f0ef5 0x161c364426184c2)) (q (w 0x1bb632782828af7 0x2132437c25d0bc6 0x11642c4825d0c6e 0x1c0247ac5a50b3e) (w 0x1bb247cc4c107f2 0xd442c4825d0c5a 0x143c2d2859f069a 0x1f5c47c84c102aa))) (q (q (w 0x241444e425d87f2 0x143419a84568ddb 0x1bb244ec84d05fe 0x15e437e86fb103e) (w 0x162436e46ed826a 0x96c42846dd8a4e 0x1bb6376877e9203 0x142c16081d311e9)) (q (w 0x23e4260825d02aa 0x167a47ac3f90fae 0x8ca2d2c5a510de 0x1b24139886f8432) (w 0x11ec240852702a2 0x1584060839d059a 0xb7a47cc4c106e6 0xe74482c31f0052)))))) (q (q (q (q (q (w 0x158406081171237 0x16941f788f8923b 0x79c0fb87d70442 0x1b043c684c103de) (w 0x9843c285790de6 0x16416948f98dda 0x18da48fc1930902 0xb0414149019202)) (q (w 0x554480819d03a6 0x18b43298665123e 0xfcc228844d113a 0xd4436e86c90b3e) (w 0x1304287850b069a 0x1bcc3eb86c10cc2 0x1bf431586fb103e 0x6762bc86f90dca))) (q (q (w 0x1e12141c2a70581 0xe0447c878d033a 0x114613082210dda 0x23cc119854d1239) (w 0x3041488147022e 0xfbc1fc878f0ac2 0x7bc39387710b4a 0x8840fc81f703ce)) (q (w 0x7e63cf84c10306 0x67447a813f04b9 0x11443cf87a703f2 0x19843eb881f0dca) (w 0x1bf437986fb0df2 0x67613082210af2 0x1c520fcc81f1185 0x6743c5425d81ba)))) (q (q (q (w 0x72c0e685ba833b 0x72c0e685be84c3 0x3bc01f818e8523 0x1146315860900aa) (w 0x207c287c1351185 0x18ea2d2c5790df6 0xc340fe84d10cf6 0x1b3c2684653835e)) (q (w 0x6bc186867b8c5a 0x15e40fc86fa8d93 0x1b3e0d7867a83f3 0x11bc36ec4f70b71) (w 0x66c0d586c30a4e 0x18cc31d86d903fa 0x7f42f186388ddb 0x227600c84808e4f))) (q (q (w 0x1a261ab862d0d11 0x19ba268c1af09a1 0x230e00c82d30bce 0x234a47ac01901e1) (w 0x16ea47cc25f042e 0x14055490189ee 0x24760208498800b 0x248602c80a101e1)) (q (w 0x11f4491c6c50df1 0x1252492c46f0aee 0x23d2493c32f066a 0xfc48e48f580b2) (w 0x247630486fc807f 0xb4a494c57701de 0x11bc23d492b8612 0x22760ad889c925b))))) (q (q (q (q (w 0xbee17e82fb06ad 0x11f40cd83130cf5 0xc4c240419b8d86 0x2241b8467b861e) (w 0x13da044c38307b2 0x23e419686eb08de 0x19c404485bd0b72 0x3c431c858f010e)) (q (w 0x62c0fe872701de 0x1fcc14882210356 0xfc4333892a8707 0xcb427b86ed0db2) (w 0x120429388f50b72 0x194c1c1892508fa 0x1bcc36086fd0c12 0xc2c37887f30522))) (q (q (w 0x15e437d881f08ae 0x156c14d886e8707 0x3c404b823f0efa 0x149c0cd448180b6) (w 0x8f415088490b7a 0x12040a8818f02de 0x16c1a780ef018e 0xa4409a84570706)) (q (w 0x16942b68219086a 0x1b0437e862b0c12 0x207c37887f30de6 0x5be0ce85790df6) (w 0x66e451838508f5 0x24021c1c3130d9d 0x210c31982a50db2 0x19ec23e89250a4e)))) (q (q (q (w 0x1bc43f986f30d82 0x18dc36a43858af2 0x2aa268c4d10903 0x149c2dc465387e2) (w 0x194c421832d0336 0x67c31b85fd0cde 0x9cc15f82a509a2 0x3c404b808710de)) (q (w 0x5440c5815b01de 0x1bf430486610442 0x7b40f286f30d82 0x1bec40f84570616) (w 0x15e437887f3027e 0xe0c15288488337 0x149c2ed438389a2 0x1b041c1847d124a))) (q (q (w 0x15e437887f30de6 0x149c268847c8707 0xcb42df85b9054a 0x1fcc37986c10706) (w 0x66c18585790de2 0x6742ad843508ae 0x15e437d881f0b4a 0x5bc0f681e5027e)) (q (w 0xa942c785bc82df 0x5be0b7878c8337 0x236a1c1c91d0af1 0x11bc01f46538ab6) (w 0x1b0e1b9839c8ccf 0x3b2367c4bf0b59 0x14cc1b88089011a 0x97c12d85a108ee))))))) (q (q (q (q (q (q (w 0x7f442886390e4e 0xfcc1fc813d089e 0x1bcc3eb86fd0c12 0x1bc43f9858704c2) (w 0x1b72044c1ab0af2 0x7f403d844d069e 0x19c42fb863d00d2 0xec33385fb0bfa)) (q (w 0x3c404380050156 0x62c0ad808901de 0x18241fd83f90356 0x98443386fd0bf2) (w 0x15e437887f30b0e 0x10c4156885080d3 0x5dc30d86330c52 0x227423f81af08de))) (q (q (w 0x3c4043800511ea 0x18ac304818f01de 0x161c13086f30d82 0x1bf422886f10fe6) (w 0xcb42dc40058af2 0x168203dc43108ae 0x12044c4cd035a 0x18b431c81fd00b6)) (q (w 0x884034813500f6 0x207c1f983fb07f2 0x1bc43f982610df6 0x1bcc3eb85870112) (w 0x18b42fd40058af2 0x3bc07880870156 0xafa034c18b02b6 0x210c2ce80ab854a)))) (q (q (q (w 0x4fc03d8069070a 0xfec1fc8221000a 0x1bf4304866107e6 0x1fcc13086fb103e) (w 0x1f5c2c380890de2 0x32002c5790de6 0x11bc3754069805e 0x2ae13b80aa8113)) (q (w 0x6742d2800502dd 0x2341c440058f0a 0x1ec421408d8136 0x1bec40f86f10fe6) (w 0x198416182c104b6 0xb0415485790dfa 0x9fc2bc86fd0cc2 0x15e437e86610586))) (q (q (w 0xb0c1fd83f30b36 0x5be2bc86fd0cc2 0x247c0bb86210cdd 0x56c02c81928317) (w 0x19ec492818a833b 0xa1c0aa81b5031a 0x1bcc36086091232 0x198416182c104b6)) (q (w 0x62e2bc86fd0c56 0x15e437e86610505 0x5be110816f0316 0x5dc30d807b0c65) (w 0x249423e852708a2 0xa1c0aa81b5031a 0x1bc43f986f30d82 0x18ac12d86fb103e))))) (q (q (q (q (w 0xfdc1fc85790dfa 0xb04154822107e2 0x15e437e86610586 0x1db20b7c00502de) (w 0x181c075418b847e 0x97e1c180ea83fb 0xd3e2bc89090325 0xdc607886270325)) (q (w 0x1ea0b7c16f0315 0x24082418b8a4e 0x4d40b74383822a 0xe1637f886e82df) (w 0x7e2226c2a10b79 0x16ea0b7c13502de 0x23ec3ba41f98b1e 0x2242002c16f000a))) (q (q (w 0x24842148919120e 0x193436984ce82df 0x1611f8004889f 0x248448c89070c95) (w 0x16002878088a3 0x11de0f281ed0c69 0x166e27d817d0945 0x17de2b6825d0769)) (q (w 0xafa2fcc661057d 0x66c42145fd9022 0x16002878a8c4f 0x18e6348865b057d) (w 0x216a31ec5930b69 0x13a42dc464b8556 0x1a4618084468ce3 0x12369c87f10ed)))) (q (q (q (w 0x24843224005848a 0x147236ac919120e 0x109c32646d98b0e 0x109c46c46dd8862) (w 0xefc1cc46ed8862 0x80c0d346ff86e6 0x16242cf42098412 0xa6614c82c29023)) (q (w 0x8ca437c8050585 0x10d442d487f8536 0x206c1c448a38556 0x614285481b88aa) (w 0x3246dc47d1152 0x202c2dc48f586f6 0x1bc08b480b88aa 0x11bc27588da91f7))) (q (q (w 0xcfe19f84fe91b7 0xb7a141c1e90505 0x249c22b4901863a 0x246602182e89213) (w 0x242419683290929 0x10ce21984569213 0xc1a48fc27d0b41 0xebc17a44038806)) (q (w 0x4121d7c0510682 0x161c33f40918122 0x15541cd467f89d6 0x116e22d845c8737) (w 0xe5a22ec5c70b59 0x13542d649278822 0x24c602582f6925f 0xe9a024c0491109)))))) (q (q (q (q (q (w 0xe9a442c6b10faa 0x221422a49338a52 0xed41a082f6910b 0xeb433282d4926b) (w 0x13640b28488926f 0x128409084a29273 0x213e09c884e8243 0x1a6249dc4730911)) (q (w 0xeda49ec4ad08e6 0x604382493f86e6 0x12b423981209283 0x13b42dc49438ac6) (w 0xcce1998338928b 0x223219cc3bd108d 0x10442d94847819e 0x251e06e893e911b))) (q (q (w 0x22124a4c46f08f9 0x252e1f9842506da 0x25362c387fd0b75 0x253e2a984730a9d) (w 0x1a920fec1fd0c91 0xb41cc46a584fa 0x254e2aa8951872a 0x11ea3ffc3cb0ffd)) (q (w 0x11a2491c5731246 0x1f924aac5c706c2 0x4dc477407180e2 0x255e37b83a88fcb) (w 0x16ca4acc569076d 0x12141ce495b852e 0x1f162ac87c492bb 0x3ea4afc55911c9)))) (q (q (q (w 0x7605b8117003a 0xeda4b0c5f10d8d 0xed24b1c3b50682 0x111a4b2c565077e) (w 0xd0422349678b86 0x158c2c14969876e 0x15441e488e492d7 0x25be0fa82c092db)) (q (w 0x25c62b184b10b05 0xb024b5c4ad12d5 0x52c23449738266 0x25de2f8822a92eb) (w 0x25e61d880510769 0x25e2177c2ef0765 0x25ee2b28373077e 0x15941e185cd0b05))) (q (q (w 0x25fe26a848892fb 0x1222027c04f076d 0x120c2c14981845e 0x260e1cf89270a7e) (w 0x261626a84db05bd 0x25e2497c557125d 0x16ca4c3c53d0a8a 0x4cc15f489f913e)) (q (w 0x262e0a2846c9313 0xbba4c6c3770731 0x21b2177c44501ae 0x172c19b486d8886) (w 0x16be2ab85ae866f 0xc641ca85450b59 0x14324c7c559062a 0x2e437f499183ee))))) (q (q (q (q (w 0xa6c41f49938aaa 0x265e17b83b0932b 0x8f2348c3030d21 0xde41da49998542) (w 0x26762e3883e9337 0x111a4cfc56d0479 0x1fcc47643e187c2 0x10442ac83949343)) (q (w 0x26963f9869e9347 0x1bc2318c56d0c61 0x5da4d3c571134a 0x6fc0b449a98c3a) (w 0x26ae13e82be837f 0xecc1da82f311e9 0xd9c4ab48f58ad2 0x17a62b585e892af))) (q (q (w 0x2322407c3c9101d 0x150c2448699037a 0x170426a883f0b5a 0x12640e88174935b) (w 0x130449149af892a 0xfe42c3880a9247 0xa5c2e485b29017 0x69c147863c9363)) (q (w 0x27405285e68c7b 0x10141bc886c9367 0x3641e283b290db 0x6840d2829e936b) (w 0x26de19482ea853f 0x1f2a4d0c9a10c81 0xaac37b83a70ffa 0xd9c44546f7887e)))) (q (q (q (w 0x18e631c80ea9373 0x24762ba891d01e1 0x1f7a37bc0cf0ded 0x12fc23e47df82fa) (w 0x20a641483a69377 0x169a4dec05b01e1 0x9cc2da49bf82ca 0x270e2b785d69383)) (q (w 0xbd24e2c31d05b9 0x4d40ea49c78686 0x2186139886083ab 0x272619181c509c9) (w 0x19424e5c3f71225 0x194614282d50cd6 0x24f2335c41f0b61 0x15141ce49cd8726))) (q (q (w 0x1a7604b869c939f 0x100219ec33d08d9 0x4fc22a49d18616 0x14a444149d3885a) (w 0x1f7a4eac07b0652 0xbc16e47df8ad6 0x105620a889e93af 0xdcc2ac83bd11c9)) (q (w 0x23962ae8904913f 0xe62365c6cb0d6d 0x1bfa482c4130aba 0xdcc4b246ff8aaa) (w 0x4862b1812092cb 0x253a18bc317131d 0x15b44a3494f8ac6 0xcde2ad8336928f))))))))) (q (q (q (q (q (q (q (q (w 0x1b2232ac4090ca9 0x4dc14145078a0e 0x1b2609c88a28507 0x228e25985531359) (w 0x263e1f883f705fd 0x2652450c46f1141 0x15144ae49958832 0x25762d885b30ca6)) (q (w 0x26b6060829b083e 0x15141ce802f1201 0xa6c42586530b66 0x194e2ac841f0182) (w 0x45a425c76b0e71 0x27662d989c99392 0x63a4edc15f0455 0x8b24eec17300aa))) (q (q (w 0xc742d9485790ae 0x278618d89d693bf 0x278e115896108fd 0x1f224f2c3d308cd) (w 0xe9a3e4c0eb0fce 0xb9444847e78196 0xff446783869123 0x29a4f3c7d71032)) (q (w 0xe9a053c3ad0bf6 0xcf423349e98a5a 0x27ae20c85b4867b 0x27b61ae841708d1) (w 0x268a4a2c5291289 0x1b0434149ef877a 0x1bf437985f113e3 0xeca4fac57713e7)))) (q (q (q (w 0x210a4fbc0470096 0x11fc23e8311098a 0x163421b85b893f3 0x33c21f882893f7) (w 0x33c21c83a693fb 0x27fe33c82ea8873 0x280638686610579 0xc1a3e9c2130fa5)) (q (w 0x28161af8a0386b6 0x281e22b830b08a9 0x20362b285c11019 0x1e924c4c2ab1311) (w 0x1cf2504c7470782 0x282650483bf079a 0x282e3c783c70e75 0x283627684f10f71))) (q (q (w 0x10d44358139115d 0x18fc3554a0f8556 0xec0964a1193a2 0x2744d980fd0256) (w 0x18b430786a713a2 0x115c503832d05fe 0x207c32b861108aa 0x16fc09c82bf0cbe)) (q (w 0x16f42c788490f8e 0xee50782ab086a 0x4ae34481f11085 0x4b62b78a091415) (w 0xaac01d85f90e31 0xeb42fa403b8272 0x18740ba405d80ba 0x10f42df417591a6))))) (q (q (q (q (w 0x17d618d89de83e3 0x22822fcc1590455 0x70c08b460f8d8a 0x27dc07d41c5838a) (w 0x364318461181ae 0x70c0dd82ca8c63 0x16e419585088377 0x1b9437887f309da)) (q (w 0x33c3e449d18df2 0x21c05347c98266 0x29e0e684f6810f 0x10fc4efc0cf074d) (w 0x17c440c88bc93ef 0xbaa45ec6fd0de6 0x3c2504c8d90cea 0x1f82505c84b0262))) (q (q (w 0x284e3f98a0f8b0e 0x3b250ac13101dd 0x10d42dc4a178146 0x13244214a198b0e) (w 0x27fe2f389fe9437 0x224e11e82e31125 0xb7250ec56b0952 0x13042854a1f805a)) (q (w 0x122446484869443 0x146e1b0851a9193 0xbd2511c13311dd 0xdcc4f74a258786) (w 0x15641b9895093df 0xaac4b94a278822 0x6c40da847c92e7 0x28ae0e988429453)))) (q (q (q (w 0x28b613a827b0c6d 0x1a52517c4eb0d91 0x232a518c213042a 0xaac4a648cb87f2) (w 0x28d609f82c09467 0x24c61db893101f5 0xb0a027c053009d 0x4944544053844a)) (q (w 0x9f401d4125914a 0x28e62f2861e946f 0x16fa51dc0a30e21 0x130c4214a3d8556) (w 0x5641134a3f898a 0x283c41a82bc9483 0x290e0158168941f 0x291621884f10b71))) (q (q (w 0x1bf4330827d1311 0x124c0c74a478aea 0x5540f681929493 0x293613989889497) (w 0xe92527c2a503f1 0x14324a2c329128a 0xaf2528c32b09da 0xfcc4264a5383ee)) (q (w 0x179a52ac45508ae 0x191252bc0cb01a2 0x14417a4a5980b2 0x29762c386b694b7) (w 0x27f252fc84d08ad 0x4fc4d54a6189d6 0x18fc35583fe9357 0xaa415286348c7f)))))) (q (q (q (q (q (w 0x202640487e08d57 0xbfa531c023072d 0x10644ad4a658662 0x2fc3014a678b96) (w 0x29a61b085208c07 0x210a535c527092d 0xcc42864a6d865a 0x15406880ec94df)) (q (w 0xe4021819094e3 0x13bc23c4a7385d6 0x22c2c689fb0dd6 0x19e42ee86330c42) (w 0x1043f98a730ce6 0x11e44a28a6e88f3 0x11e63ea83a50fe6 0x4cc310c0cf04bd))) (q (q (w 0x19b435581f094df 0x20ba539c2d51136 0x1baa53ac5c70536 0xcc44124a7787b6) (w 0x13342d0432f865e 0x64c0e4817694f3 0x105c1834a7b831e 0x63a53fc40714fb)) (q (w 0x10644f24a818086 0x16e24f2c14b0b96 0x2652541c5b50b0a 0x162c2d049958b8e) (w 0x2a1600a89368b17 0x210a543c4930b7d 0x210a544c8250662 0x5741164a8b85ca)))) (q (q (q (w 0xf6c532415d84f6 0x179435585bd0b7e 0x21440e98a8894cb 0xfd41408a89904a) (w 0xf6c4d2876c951b 0x29d24d2c5770de2 0x11e42dc87450b0a 0x18b423b833105ca)) (q (w 0x1fcc1ff86a70d02 0x1cfc3ea83a5061e 0x1bf431587490ab6 0x208c1c486f90dca) (w 0x1bcc40c838b05a2 0x1bc43f9819b06ce 0x9fc53c44798aee 0x11e42c38a890d03))) (q (q (w 0x1f5c39a87370336 0x1bc43ea83a50fe6 0x20641c4838b061e 0x11e61b385770de6) (w 0x18fc19882ab03e1 0x22c04482ea94eb 0xbfc46c85e70cea 0x1fcc41285870662)) (q (w 0x29d43ad40898082 0x269423c80890486 0xe2418787f3108e 0x208c37887d5074a) (w 0x1bcc40c838b05a2 0x1cd2044c3670aee 0x94c3ae4479847e 0x11e6423847904a7))))) (q (q (q (q (w 0x124437540898112 0xbf41ed89fb05d6 0x1aa41ff86eb8fe6 0x22c33286690cc6) (w 0x104187893705aa 0x1a7a045c7d5074a 0x22c37843ff87b6 0x22e41183670aee)) (q (w 0x5400d8a491411 0xfd441283311136 0x1aa6121875a8cc7 0x85c0bb86eb1515) (w 0x19dc314861b11a6 0x1aa40cd81ed08ee 0x6c0c9818f0392 0x18ac0458003002a))) (q (q (w 0x10418787f30dfa 0x15dc37887d5074a 0x18ac331882306ce 0x10418787f30dfa) (w 0x15dc37887d5074a 0x632045c82306ce 0x22c1c5421782c6 0x15dc37988190712)) (q (w 0x211c044873906ce 0x226423873904a6 0x7c2045c5e714c9 0xca419884570576) (w 0x7c60cd81e51086 0x94e17281711085 0x7c644781ed03e1 0x198439b83f1061e)))) (q (q (q (w 0xe9437d881f0fe6 0x1bc437e83670faa 0x19840f842bb8aee 0xc3c1f886fb103e) (w 0x1fcc1b387d5074a 0x1aa42bb86fd0de2 0x22423c88470576 0x1bcc40c83890716)) (q (w 0x1cda044c3670aee 0x60425241f18486 0x4400b81928577 0x198e121874888f3) (w 0x2a1a354c84703e1 0x234c30e8a7b0556 0x11e40c781e503da 0x21c0208011002e))) (q (q (w 0x211c354819b010f 0x1fcc37e862b0112 0x1bc43ea83a50082 0x8fc41183670aee) (w 0x9ec11646a98442 0xadc43546eb82a6 0x6c115822d0326 0x744469401b802a)) (q (w 0x16fc112827b031a 0x179423b82ab057a 0x746052809d0c8a 0x1bac187801b0115) (w 0x104043401b8716 0x211c044875b0336 0x1fcc37e862b0d52 0x15dc37887d5074a))))))) (q (q (q (q (q (q (w 0x8b2043c82306ce 0x2452044c153035a 0xa44469408b8b1e 0x163417f49158112) (w 0x24de2df85bd0662 0x64c2978a291509 0x234c0a9822b045a 0x22c48a8937055e)) (q (w 0x1b0437e85f10c56 0xe241c5830f0fe6 0x179c32286f31032 0x1bc43ea83a50082) (w 0x245641183670aee 0x16fc2c683310c7d 0x19b416a463f8b7a 0x245231fc63f0d56))) (q (q (w 0x29ea4d2c82301a6 0x234c3bc861d0d6e 0x9cc0d681c9133a 0x1dcc3ba852b0426) (w 0x8ac1168193031e 0x55c16880150036 0xe2c1f789a50006 0x1bf42f8862b0712)) (q (w 0xe9402086f31032 0x1fcc41183670faa 0x742001c5770de2 0x18ac330876d0336) (w 0xe9402087f30dfa 0xd9c2bb86f10faa 0xe04380031046 0xc12488470e71)))) (q (q (q (w 0x8ac10a89148007 0x1bf42f8815905a2 0x1bcc40c83670716 0x1aa43ae40878aee) (w 0xe9431f877c83a3 0xe241c5830f0faa 0x1fcc379881906ce 0x2a22168c5770de2)) (q (w 0x8a416883f504f2 0x5640a98915042a 0xe9437e85f102ae 0xe241c5830f0faa) (w 0x1fcc379881906ce 0x1df2168c5770de2 0x854109801b151a 0x18ac168822b045a))) (q (q (w 0x1043f986fd0be2 0x208c37887d5074a 0xd9c1c4838b061e 0xb462bb86f31032) (w 0x29ec24988250509 0x234c2f1861d0c9e 0x64c10981c90112 0x54115822d031e)) (q (w 0x1bf42f8862b02ae 0x1f541d280410fe6 0xd9c1c588230de2 0x2262bb86f31032) (w 0xb4616882b5134a 0xcc446c83f507bd 0x214441289e7023e 0x274322878d0b0e))))) (q (q (q (q (w 0x10437982d1014a 0x208c1b387d5074a 0x7442bb86f10fe6 0x7c43ad40038006) (w 0xca408d8456813b 0x1f0c44d40a5926e 0x163c12d85bc823f 0xfdc1f88a0883e3)) (q (w 0xcc4539865084b7 0x8a408f81f104b6 0x55c0a98915042a 0xe9402086fd0be2) (w 0xfc41c588230faa 0xe241fc808707ee 0x1fcc379881906ce 0x2452043c5710de2))) (q (q (w 0x8ac10a801b0112 0x17c43158389010e 0x1fcc37988190dfa 0x1bc43ea83a50082) (w 0x6e41183670ae2 0x21e1fb80a5131d 0x114c08d8309126d 0x26cc043838708aa)) (q (w 0x207c37988190036 0xe9402087f30df6 0xd9c2b886f10faa 0xe00181d11046) (w 0x234a00dc4190f05 0x2a02043c2a3054e 0x22606a83a90072 0x6fa001c43f0005)))) (q (q (q (w 0x27041144027804e 0x11cc2558486814b 0x6c60d8890a823f 0x18d20dfc52b044d) (w 0x1d8a0e8c27504f6 0x168a12dc73f0146 0x11bc23f41bf837e 0x1d14051876685a3)) (q (w 0xe1e0de85b28613 0xf7e41180cf0e71 0x16ea145c28b0465 0x1bdc39c43f989de) (w 0x16ec05382bc8c3b 0x171c1ac8468814f 0x194613082bc8c7f 0x1db2285c4ef0a15))) (q (q (w 0x163434f46a98b96 0x10fc12683de9047 0x128a001c0030e9e 0xc3c543df8f9e) (w 0x226e067888a908f 0x128a485c5c3105d 0x101c183491589f6 0x171c1b0846c926f)) (q (w 0x221609a8884931f 0x69a4d2c5c7125d 0xc6c16e49b389c6 0x122c4e284888637) (w 0xc6422484629383 0x1abc2d683010606 0x122401689c48893 0x131c50d49c58916)))))) (q (q (q (q (q (w 0x2216217888493cf 0x1d6a4fcc52713f1 0xb7444a4a09852e 0x194615486509437) (w 0x226a285c1eb0a15 0xfd4421489b86ce 0x12042674a4987fa 0x29ce1ae82dc94cb)) (q (w 0x3aa53ac35d08d9 0xb9c4484a798266 0x8ac13d81609123 0x14042eb41618452) (w 0x2a06155812294f7 0x1f26051843f0f91 0x29e2542c057071d 0x19c40904a79819e))) (q (q (w 0x1db412a8738950f 0x2a2611f875c84ab 0x21624dec13d1379 0x154448548598a5e) (w 0x1b14341490b852e 0x1a5e34d86970be2 0x1a0a362c5f10459 0x20ba430c22d10c2)) (q (w 0x2304423482f852e 0x13bc27689f89517 0x27e604585bf0b7a 0x8b24bfc55712fd) (w 0x13740d348dd91ba 0x164c2cd85b3151b 0x1e2a547c5b10a86 0x1f2439c4a918962)))) (q (q (q (w 0x1e2c545875d04a2 0x2a2e2e0878a8f93 0x1ce2549c2730075 0x20d44354a9584a2) (w 0x14960db8524952f 0x122254cc0a30e71 0x1222292c8c90a4a 0x69a0dbc8c9036e)) (q (w 0x2a6e2a185930b36 0x1a6424485f513ad 0x17042a885af0a86 0x1a7a2d7c4b309aa) (w 0x12ac49d49d78b0a 0x28be0fb8a2e9277 0x16145434a9d8f12 0x9cc3624a878a86))) (q (q (w 0x1b8e37189488d8b 0x21403f81d9041d 0x16c09d837083b3 0x26ce2c989b2953f) (w 0x108627084210b59 0x2a862d685431191 0x3ba52fc63714bd 0xc643574aa380aa)) (q (w 0x262e1e7898a954b 0xa3c2d889b30b65 0x2a9655285ac9367 0x169a553c1f70d91) (w 0x7421c3c4e3070e 0x10644d945a783d6 0xa9c4d480869553 0x237c0c9827b006e))))) (q (q (q (q (w 0x89a043c2c30582 0x1fcc43548df82a6 0x2a5e54b88ae9353 0xdfa555c3e90209) (w 0x8a2049c09307d6 0x19643f9885310d6 0x9c21f5c2bd0cae 0x9c610e85e90126)) (q (w 0x289a318c3c10c61 0x154c4b54a27877a 0x26b62af89ac92d7 0x10822cdc56b0b35) (w 0x6bc26844218aae 0x10e61b6843889a3 0x2aa24d9c5571365 0xcac4a24aa98aae))) (q (q (w 0x194e4d68652928b 0x1f22442c0cf1109 0x164c54647c9848a 0x26b614785b10b66) (w 0x211a546c43f1501 0x13ac4ff47c98f92 0x2a5c15f484789da 0x21c643885be952f)) (q (w 0x3ea458c29b1161 0x13bc42d406380c6 0x1f8653587e0955b 0x18da557c5c112e1) (w 0x1f22558c1f303d6 0x6f44644ab38006 0xe920dec4731276 0x21c6155843f10e2)))) (q (q (q (w 0x13a411e82a10b7d 0x31c25284a70a96 0x1fcc44183a705c6 0x152e216856b0faa) (w 0x156c14d8707034d 0x150c29c85b08ab7 0x2ad621e89fe8e0f 0x25de35d815912ed)) (q (w 0x26f4503868908ad 0x1fcc303881f00f6 0x2ade11586410c92 0x190255cc2ab152d) (w 0x9cc0be822d0a96 0x15ac20f8a8f135a 0x2aee559877f151f 0x14c4294836d156d))) (q (q (w 0x1d3c3c281591576 0x10b409f85010eba 0x16e403d8888956f 0x1aec38c8a070f96) (w 0x210455b48898a52 0x1e0a545ca8b1566 0x2ade3c5877f101e 0x1eba55dc56b1566)) (q (w 0x2a2c55d85c10b8e 0x2aee10984d09517 0x56442986c110c1 0x21843008a7890c3) (w 0x2a445454abd8822 0x2acc547873a9517 0x17c44444a8f82b2 0x2a3c298836d0456)))))))) (q (q (q (q (q (q (q (w 0x10b40ac8501091e 0x1704407873f0272 0x1ccc3a0873b0962 0x15ac54587470e6a) (w 0x3aa545cab31082 0xfb451a47e98fd2 0x32c0fe822a87db 0x1ec2ed41fd842a)) (q (w 0x1aec375822b0a56 0x17fc30488530fe6 0xfb22edc1590c02 0x9d413d84770d56) (w 0x11dc4194a8f82b2 0x2a5c11682a510a6 0x29c402c85e5151e 0x7f421685db01e2))) (q (q (w 0x17922edc13f02b2 0xdc4547805500b2 0x7f42ed81f710ea 0x176e216813f02b2) (w 0x1aac0e8885d0dd5 0x7f41f685e50552 0x16402a842d027e 0x1aac556863487db)) (q (w 0xdbc06587e89067 0x20cc13a83ea8fd3 0xfb40a985e50d56 0x1fa40fb805500b2) (w 0x20ca1f5c13f085a 0xe923f4c27504f6 0x19dc32689b707b2 0x1fa62d387e89067)))) (q (q (q (w 0x27c242ec6ab152d 0x176c3c249b790a6 0x176e3ae848f0e9e 0x2ada4f8c5c3101d) (w 0x2acc547c7830b86 0x2a462ed856b0f16 0x1ecc3d685c31579 0x1fa254bcab30f2e)) (q (w 0x5241e485c311ce 0x212c00d87830bca 0x7f41b8805500b2 0x56454b81f710ea) (w 0x1abc2c8830691cf 0x1044236833d062e 0x4bc3c183c90b86 0x2acc420877f11ce))) (q (q (w 0x1d3c2ed84bd0f0a 0x176e5458a910eba 0x1ce20bbc03702ed 0x16442d645db8bb6) (w 0x1bac4fd8a5e91cf 0x182442987f30d76 0xa9415486010bfe 0x10b41f5885b01e2)) (q (w 0x228c4e683d087d7 0xfaa1e8caaf09aa 0x1e241f5c1f7027e 0x112c4a184e907a2) (w 0x2acc4208a8f0742 0x1e2c2ed84ad0ac6 0x102420d830687a3 0x1d741e8874e8837))))) (q (q (q (q (w 0xddc41043d18e72 0xf4446045db8166 0x22e643088b887a3 0x256a4e6c24b0eb5) (w 0xf443c5495b883e 0x5ec015839687a3 0x8043a54a5f85b6 0xdb443142018596)) (q (w 0x115c1a689ff1106 0x18841e8474b885a 0x26b410182ca8c43 0x4d43104203852e) (w 0x1d9c34187b28c43 0x2a2e4ea845690c7 0x28aa548c33113fd 0x20a41b687cb0662))) (q (q (w 0x66c50383a70756 0x140c5414a2b885a 0x74c2f14503897e 0xa144358a830c9e) (w 0x8ac25f84c503e2 0x16640ac89b7045a 0x18863108738850b 0x169e15f85a70581)) (q (w 0x2ad41d4464f8d56 0xea629882150fd6 0x1ae03580bf022d 0x1bf43048a790ed9) (w 0x1dfa53cc3d10aea 0x18843c14a979566 0x10442ac8200955b 0x138c1584ab58b96)))) (q (q (q (w 0x22344258ab50f0a 0x8ac114815904e6 0x33c07680590752 0x1d7453885cb091e) (w 0x1f2c15082008753 0x10fc38e83a7052e 0xea406780eb0262 0x1f5437e85f10c12)) (q (w 0x15642ba86f10fe6 0x2ab42ec85cb0822 0x15d437e8609152e 0x9621d4ca7907a2) (w 0x16c212cc3d10ade 0x10fc49945d993ae 0x10fc50e49338d3e 0x69c183817d09fa))) (q (q (w 0x1d0427184e10562 0x151c2c985910d06 0x223438385b1097e 0x15642e587330e6a) (w 0x2acc39d873f0822 0x1b043ea8259052e 0x1bf437986f10be2 0xf4431083a90aea)) (q (w 0x75e0eb81a684b3 0xea612c824f0f15 0x11f20f9c1f30d55 0x29bc1d443d189a2) (w 0x129c2a088928753 0x1f2c2dc82a109d2 0x15ac216854b0a52 0xb0a253c7f30faa)))))) (q (q (q (q (q (w 0xb7a0f9c2bf03e6 0xea43b64529862a 0x74212cc259048e 0xea632781f30332) (w 0xd3441945418bca 0x24ca2a5c42d0752 0x1ce2310c7f30faa 0x84c114425984b2)) (q (w 0xf7e1ef87048c9f 0x9ec11681ab0585 0xe1e1c38aa08d07 0x5ae2ac841f02d5) (w 0x151c2c286711439 0x1f543f9844d0a86 0x1bdc3b6444d8b0a 0x280c03946718f16))) (q (q (w 0x22342718469022e 0x56434747358822 0x1f2e0a489548d1f 0x26b216bc2d7060d) (w 0x1542a0489382fa 0x39e04c809f01ce 0x27c06880e30a81 0xe44ff45418132)) (q (w 0x3941d588290662 0x25562168099013e 0x1cd41a083450941 0x276416b82db0906) (w 0x20842fa83d50296 0x1c1c2a28591073a 0xa5c20f895b0b62 0x25c2b585590742)))) (q (q (q (w 0x113239ac67104b2 0x107c44985b1087e 0x1bc439a8559052e 0x1d2a39ac6710aea) (w 0x26404f80d101c6 0x1bec40f86f10faa 0xf4c19e474b8aea 0x45c1f48323060e)) (q (w 0x52c53389e50222 0x20b24f2c2970832 0x1824416c9550e96 0x1bc43f987d50dfa) (w 0x22454849558aea 0x149c29685b91106 0x12fc2db815908fa 0x1b0437e862b0b32))) (q (q (w 0x1bc43f987d50de6 0x16de2168ab30aea 0x16dc4d883ef03a9 0x91c3a889550f2e) (w 0x207c39a89e50f22 0x2acc1d085750df6 0x26404f8097091e 0x8020eac67104b2)) (q (w 0x45c0e287d10562 0x52c1ea41c5852e 0x15141ce8821038a 0xa5c20f895b0b62) (w 0xe840ea88410f32 0x19c412c80971566 0x7542e5878283ab 0xd944ef45b78ce2))))) (q (q (q (q (w 0x10b41d083d51042 0x1bc43ea85cb012e 0x20b43cb47358aea 0x1f543f985b70e6a) (w 0x15d437e86f10c12 0x172412c848f1566 0x7563c5867103aa 0xeac41480551521)) (q (w 0x34455145b781de 0x16c40e289ce8ce3 0xa5c2e5814b14ce 0x5f422641c5883e) (w 0x7560ea875c8e6b 0x7520e2c0970389 0x25ac35a47d1849e 0x64a410c5c30792))) (q (q (w 0x181c26f865f00a6 0x1ea2029c0ef0c0a 0x2a3c256819302b2 0x150432d88970c0b) (w 0x15bc12c8ab301ca 0x1d540fb81d50ac6 0x188c073860481cb 0x7dc07286210cae)) (q (w 0x20843d687730eaa 0x15bc12c80971566 0x3963e881d50ac6 0x39455783c90f05) (w 0x14a072c1d50aa2 0x197c44480e703ee 0x4fc2db86070c12 0xdb43f98099013e)))) (q (q (q (w 0x1db43ea842d074e 0x14e067848f0e9e 0x3bc3c480e70e9d 0x1db42ff8657027e) (w 0x1f4412c80cf00a6 0x5f40b5405381ca 0x10b43f984a7150e 0x13ec102852281cf)) (q (w 0xd2c3a7876b135a 0x115422b80ef07de 0x1ac409a80cf085a 0x170425880e70bfe) (w 0x7542a880e500a6 0x2a5c0ea824b0fa2 0xf24557882080a7 0x14c3ae40e58aa2))) (q (q (w 0xafc152847680a7 0xdb41d340e78586 0x17ec054416b886e 0x5c11340a9875a) (w 0x14c39c40178152 0xa3a0eac0b900a7 0x27ac0c084a909fa 0x12c25e848305ae)) (q (w 0x342b585590092 0x1514493814501f6 0x257c1ba83770a92 0x12401188648093) (w 0x31c3104049924e 0x15d4378824d0092 0x7540298ab31026 0x1db2024c7830f16))))))) (q (q (q (q (q (q (w 0x81602981d58492 0x2ec00640498092 0x161405240af815e 0x1af2052c5bd10d6) (w 0x9cc2ec428f84e6 0x129e1ae8306875b 0x1044236833d0caa 0x51427dc5c70796)) (q (w 0x150602980490a47 0x16b43d484bf0d1d 0x25c3774549925e 0x156443086870b6f) (w 0x1ea40ac847c8bb3 0x5a2fdc4bf09aa 0x17ec2da80a504e6 0x34c06a85850a4e))) (q (q (w 0x10fc499869f10d6 0x17c42ac80e10556 0x2acc37986c10dfa 0x1f543f9824d0eaa) (w 0x107c02985750de2 0x1a1c34e822c802f 0x5c1248772814b 0x1242a087af00a6)) (q (w 0x1d8c2918052802f 0x268a00bc049002e 0xc5c2a2804985be 0x3d4256846d0892) (w 0x27c420885c30176 0xf34557856301ca 0xe8400b87830ab2 0x39654b801780a6)))) (q (q (q (w 0x276207ac5571275 0xe521e6c0b9083e 0x11262ac840906ea 0x214c3ea87eb0451) (w 0x150607586010bfe 0x6f626a84ab0379 0xe522dbc5b71155 0x15642d689531202)) (q (w 0x156414b866a8bf7 0x188646e80f08c0b 0x17ea311c3930d31 0x15f629e853f0afa) (w 0xe4c16b8591125d 0x13544a1893d09f2 0x15221c9c559155e 0x17c42ac85d90a8a))) (q (q (w 0x152637986c10dfa 0xe742fdc2cd1155 0x16cc32dc545097e 0x25c2a482730b62) (w 0x156437986c110c2 0x26b415982028a93 0x80e20885590296 0x151429789bb08b9)) (q (w 0x10442ac85d91482 0x16c2335c1590d82 0x19ac139888d0cb6 0x10442ac8861012e) (w 0x15141ca465b8d82 0x1bcc2f8865a8cd7 0x2584116469d8dfa 0x18fc1a285208d3f))))) (q (q (q (q (w 0x290c1ce452186b2 0x214c32d448d891a 0xe7c26d83068cb7 0x33c2a046b18caa) (w 0x15644a880488a83 0x194c3b340498822 0xf2c0a7833c8ddf 0x5fc17884a88ed7)) (q (w 0x150c4c047d189fa 0x1354497883f1146 0x151402448138966 0x22342d884db1043) (w 0x20b62088559052e 0x2a94163c2c708d9 0xb1c2fa48658b62 0x15140248395062e))) (q (q (w 0x10442ac882d10ca 0x20b62a289a2858f 0xe5432382cd0c1d 0x292c518818e8c1f) (w 0x2042f8884b044e 0xa413983470d8e 0x118c4a4800f0046 0x12fc28c89010b62)) (q (w 0xe7c493854506b2 0x15f42c1896d0d62 0x5641e485590822 0x116a007c65b0c4a) (w 0x11b436385450d8a 0x145c4a4804908c6 0x10442ac84bf09b6 0x183c116404982b2)))) (q (q (q (w 0x223422e82730a8a 0x56400780970092 0x10442be85830e9e 0x1e1c2ac83c901c2) (w 0x3e2ac83c9155e 0x12645b884b0325 0x156455283171041 0x14f44f8418f8822)) (q (w 0x15644c1896c868f 0x11221cfc3c90822 0x11262ac859111d6 0x22342d884831059) (w 0xc1a22dc4110ab2 0xb5c4d185450842 0x16c422d834688bb 0xd1e1e484110ab2))) (q (q (w 0x179222dc31105a5 0x85400c84770112 0x1a1c11685310426 0x1db200cc1591482) (w 0x249425f808992b6 0x2a2241c74f02b2 0x8143c340a9913a 0x8163c284830442)) (q (w 0x223c42489090a0d 0x24941558139109e 0x1bf4330874f02b2 0x1bec40f87f310ce) (w 0x16642ba86f108de 0xec22688448907 0x1bc42ac841f1126 0x11363ab842d0aea)))))) (q (q (q (q (q (w 0x281c14884d10151 0x34c447886101aa 0x107c37b89330272 0x1bf43308ab30b32) (w 0x1bec40f86f30d82 0x1f543f9842d0336 0x113428085750de2 0x1522054c2050906)) (q (w 0x15d40548755083e 0x194c3ae40a98f0a 0x3560f282c081a7 0x1d6a054c0a901a5) (w 0x16452542058ca6 0x27544118a10889b 0x120e22a8457140e 0x1d3206ac2a901a9))) (q (q (w 0x1354044450792b6 0x16144d340898152 0x22420f892f0a33 0xa5c3a640898152) (w 0x152614b87748153 0x1bf42f882730d1e 0x183e2bc86f30d82 0x28220bbc1770319)) (q (w 0x2a625f80a90c1e 0x128c250817f05e9 0xa243ab817f897a 0xe843ac874d0d6e) (w 0x9cc2ec8548897b 0x1b440bf82888a93 0x13a425e85490eb6 0x15142c2842d0b72)))) (q (q (q (w 0x2a42d6853d0a86 0x1bcc2b785590742 0x2a62bc86f10fe6 0x219c37986c111b5) (w 0x5fe37c86e50de2 0x2a6044829b0151 0x141c2a4895b0eb5 0x16a42a285790de6)) (q (w 0xa6c2ac83010d5e 0x2a620f80890152 0xf320a6c14d0401 0x53438e88b3025e) (w 0x14a144c7590ab2 0x1d5c14484bd8ca6 0x16142de86b70542 0x1fcc3ac85590b62))) (q (q (w 0x15e437d881f0de2 0x1d3420f83a10936 0x15642db88608513 0x53402945078d82) (w 0x1adc45987b10e56 0x16c42c2842d0f66 0x14c0a6871e8a93 0x141c3b386d11166)) (q (w 0x15142d984bf0a92 0x16e437d881f0de6 0x1bc43f985bd0542 0x16c42c2842d0ae2) (w 0x1adc3d845498ab2 0x964368850710c6 0xe741ca809701f2 0x4bc0dd84e50bea))))) (q (q (q (w 0x16f42dc82a10a92 0x1bc42f886c10fe6 0x10b42b886fd0de6 0x16142a285b3097e) (w 0xa2432985590b62 0x139207cc0890152 0x107c07c41bb8376 0x1514283820481f3)) (q (w 0x15642d985b1097e 0x107c3ba85710de6 0x224054828901f2 0x1ecc00c87668153) (w 0x27ec326401983ee 0x3e616181f30a0a 0x3e43ac86530031 0xb0c22b8a0713aa))) (q (w 0x17c431586610de6 0x1f5437d881f0dfa 0x15e437887f3085a 0x2a413981390033) (w 0xf98112 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,8412530502476195242009),(7,2854839792544353745930251321261241173425954841),(11,9335092949921024442455),(12,2854839791048708542191941726517357370948419616),(13,16980353120),(14,66498889919009148279898245),(19,98967322140813),(29,53330676514869),(31,1612345298024325127),(36,89469365773264252072960036),(38,13825794191),(39,9076770979996205637767),(41,1139537711398584407),(46,1475820599486753849348),(49,65287897906426778783719557),(52,108312969494662),(53,8117526762517664243845),(56,66498963782546636447826053),(61,14094897806459651350560),(67,435610613386810130628845174572152684576800),(68,633901773564544892997450276951),(69,25636356155),(70,12544200348019135275027),(72,119859250946199),(73,117661972979867),(74,7748447747163028619411),(78,105557411659800),(82,69292256807205571728195901653097193508),(83,63478060952963170955203656505872597052),(84,42540427879315397424640555835961565248),(85,1441220604597854240),(87,117108257235078),(105,140754468642868),(106,1441187618040913952),(111,117657945956485),(114,1139537711398125655),(115,14906410399176231034912),(122,9335137998565105508516),(124,42540427879315397424735157268270293079),(128,1126021967399051411),(143,9003096605238333579460),(144,9187550532977523703905),(145,1720437186975481918),(146,33249260523574189116170278),(149,2271852729299684337512623165022254),(150,1121515609998917656),(166,5192923329947298464133601450729617),(174,11363649248705133256724),(176,6247705145133200958469876819853316),(181,188022595969046),(183,7140101456226975225653219201122329),(186,2140029502325107515398),(187,732949363068038787095003955209),(189,8560320698775009263749),(191,13909353997715435724841),(197,14094897793815267631136),(199,633901773527669425848832401617),(202,11363577184513824161817),(205,210013029670971),(206,10920927381589449711621),(207,220455974060076),(216,6004321182253853368238137487466502),(219,604186074354943536044875063464),(221,633897844408075202315341512864),(222,626471413245770012427306827944),(223,114859316620739711664037924),(226,9335151503315465412629),(232,1819489987679658030),(234,1253440),(235,105015844151468),(236,4868293345967529398097962876371080),(237,1153058409375523029),(241,19647332235247982129479712),(248,210013029638203),(252,210014103388219),(254,26296092093637178211598355),(256,5192923329947298464133601450786961),(257,9445872508951267549377),(259,106115355779217),(260,132504104681649),(267,6004316229888901275515296751599620),(269,1121465031054565400),(297,2089311044680134223620899460161575),(298,16710631448),(301,8264952076524132671509),(302,14429642884),(303,544953148775776276),(304,210014908588079),(305,130870721258093759498174490),(306,9298023808193998979227),(310,9076897086833086128283),(311,14020088513050473570349),(312,5071206585475893846513996392792251),(321,175926222905361),(322,312071342362947538830288060073512083608439940717027348),(323,4575067281746565644332),(325,9002826357371028406420),(327,103911969529888),(328,210013029539887),(332,37782916774043986845630496),(335,1135012671898681519),(344,12953575596),(348,4612122915425703477313),(349,9076843046387410583687),(355,77380587534781988810170561),(360,1603338098971279396),(363,1031444175731146949),(375,8302007728900203028615),(381,1513271053555212304),(383,224306412503116),(388,8855247886883912065045),(395,9445872495206566863053),(397,121510263562372),(407,210015110160455),(409,8377581055865370199753447348756550),(411,9335178524913699397813),(412,9003024538847128756372),(414,9445746396616225054880),(415,131957436063918),(419,77380587629359780612186300),(423,544961945942654984),(425,79172421296209),(440,14508622630536774728974344),(446,1387176308752285716),(449,66498963705999736433639557),(450,604183656060397776692957151380),(451,42540427918933106160482620631105831080),(455,10330415389651463372805),(457,633901773859769369270167445601),(459,990910679573102740),(461,9187451443338951557268),(463,77380587629359780612186260),(468,14906410425564845744160),(470,945863570601637366848341680189),(471,14966907031),(473,999917878962077846),(476,1540284404713701401),(486,633901773527669419249883152537),(488,59153161108548706944126578513578147876),(495,5050929130352703849243490825650342),(496,123160269398222),(501,2292184661340942693453215740141588),(502,16118654179475847799566972043938398217),(508,1720442135448633391),(511,1720426191053840449),(513,1013431426489106636),(518,193520556703769),(522,77380587521266241387331744),(525,139103053717710),(528,1153060609606852813),(532,1585320401255964704),(537,1585320400517718048),(540,188022595969049),(548,633901773269419509667948331221),(550,89464237186544165800058885),(551,33853944789827131569438764),(552,693272113813509267138646638617),(557,1459226208289464324),(558,633901773121827541580049457358),(565,77380144799408473029337248),(568,224307217989731),(571,1819489987478298665),(572,1333091880732368901),(576,200664764760108),(577,63477777053698685469845914595275317280),(582,332154806985943009991273135773549839351976),(589,963862685744357416),(590,175926223011872),(595,1085491219885859022),(606,9445872503452903604311),(616,37480832969660160073408558),(617,37480722248671019093557292),(623,3481897),(633,4095641104608263618604),(637,9335137992516583030937),(641,7748506940007408914990620476162129),(643,69291202203611433360479487919431000105),(645,1657386792527601711),(647,193520556802073),(652,137996830171201),(653,77380144857966264442429585),(654,37783433305411993916112928),(656,5192923329041194539364670300881056),(657,1139543211977121945),(658,42540245369819033059736523455644205224),(660,125358352932996),(665,1878068121400131634),(672,28412966764657727915630612),(677,31243165771004394249140866875703422703613795106822),(685,9445872497403442348204),(701,1711436585461653564),(702,77380587629369676418220245),(709,1711436585125773371),(717,1085495069049110703),(722,66526963793945),(723,122113314206227216940310560),(727,9335174030110769184956),(729,1153060608667254972),(738,7674638263316085088398),(743,141303956250688),(748,69291202203611433360479484068388839465),(749,139102718173331),(750,216055242866692),(751,1711436584052031539),(752,1153060608667197628),(753,213858904293420),(754,222652312633348),(755,224851335888900),(756,9224471042172615540923),(757,15385147558008749203476),(758,29319919505397767626555414),(759,4612100396326377136148),(760,3547445),(761,9224480056518695886995),(762,1153060606586691772),(763,999917878962176132),(764,11363649242107862130708),(765,13134969048988199067689),(766,4501428928088392564768),(769,1031445275444158597),(770,1153060609606721729),(771,3514649),(772,3547417),(774,3318043),(776,67103352950413652806238343),(777,3547423),(779,3252517),(780,3350821),(782,83571004596289),(784,18135842811238431282331656),(785,616565474747797338796618096853),(787,945814603091556729632995000364),(788,216057927548972),(789,3547433),(790,213861052039244),(791,33854018585804027250196524),(792,122060220833945),(793,216060075294796),(794,222105241501740),(795,224854020571180),(796,19647332235236435579551764),(798,9335151509363248971948),(799,76473450434700800018735264),(801,11806208974137992675345),(802,218254266122244),(805,495447640419729440),(806,222657145061452),(807,1387141674538803220),(808,14094753691269427855407),(809,140754468642997),(810,9445872508950864920789),(816,3547457),(817,138550612819992),(819,1612345298225651719),(820,3252549),(821,9261364524272049627332),(822,3318085),(824,10330568516987066195975),(826,3252551),(827,3318087),(829,1603336998922854436),(830,3318097),(831,4612194984565821653040),(832,14020088513049668362285),(833,96725429056282854917668884),(834,544971293066657824),(835,15385039458423552778281),(836,4132476041012858945552),(838,762589200042650530363560067078),(839,107605761626495690752827433),(840,15034212557),(841,4501514520122959978537),(842,31131979875570177766735876),(843,12581165902558564524052),(844,9187541525778134745284),(846,7647102322350244299224706315624489),(847,1607818055877165076),(848,1603340847750209572),(850,4612194980714980483113),(852,141304224555072),(853,222105711403052),(854,1044962122311188646),(858,633901773527669425848832401556),(859,1720442135448969310),(860,544971293200973856),(862,66524816048160),(864,3416421),(865,9003002018100078477460),(868,60479649620016),(869,1616859344019447902),(871,9445872513900345000045),(872,1080990366486618164),(873,4612100385331395133472),(874,14647975849153043628057),(875,1391671665264181284),(876,4612122919274463854624),(878,222657614962764),(879,4612194985664729186352),(880,9445746396066469306528),(881,34156213174254881670037540),(882,3481969),(883,563017031751532604),(885,11363487112520941248532),(886,217709812637772),(887,9445872508400705601588),(890,68727597662268),(891,66526292484121),(895,1121517267924459668),(896,15385147566807594008612),(898,1121523316177813670),(899,1153060608063275196),(900,1080994217999302821),(903,9076811514592278274246),(904,15384967400829514850324),(906,118207634522244),(915,33852284393686771224117264),(922,15238141135395897458775),(933,2454451367321918077605394532982805),(949,77379554481078466382405785),(993,12618036870511105556559),(994,1139548160517644476),(995,210015110283326),(996,8053776469),(997,9335137992517187502225),(998,28412966809682178847457288),(999,131957435981998),(1000,9076838540037728886919),(1001,11363577188362718978073),(1002,3383639),(1003,3416445),(1004,9261364506677514371220),(1005,37783433354953239219109920),(1006,37783433323428041827393568),(1007,1071984270167023791),(1008,115465624150921100168511526),(1009,544997681681211424),(1010,66524815949841),(1011,12617996332616565071891),(1012,122105677168612308198793248),(1013,1540282755446104086),(1014,117107988676740),(1015,1612350795918647366),(1016,1657386792527913008),(1017,3383679),(1018,3137917),(1019,228705801322558),(1020,9445872512251077689564),(1021,1612349146651205702),(1022,3137657),(1023,8302025742199402438809),(1024,2629753),(1025,2891897),(1026,3121473),(1027,201766424133708),(1028,115465624150921100168577086),(1029,4612181467719021535264),(1030,9335174030110970544343),(1031,9445854497302006997205),(1032,1711436585126035547),(1033,633901773859782885566607753384),(1034,3121461),(1035,119307280056406),(1036,3416405),(1037,29319919527918515347783700),(1038,10268180520),(1039,3514721),(1040,76473819383094722090934476),(1042,210015110414430),(1043,25692699239112873404039188),(1044,14094852763866106617878),(1045,9445872513898734166197),(1047,9445872513900345041089),(1048,3407993),(1049,67299104123263996139504997664673071110),(1050,3137857),(1051,544971293200875552),(1052,562997786539589664),(1053,4501500985682430394400),(1054,1445688469291827220),(1055,9445872508951536042172),(1056,139104663568468),(1057,3320765255823988736044),(1059,4169464099250867585028),(1060,210013231210558),(1061,83572547723273),(1062,1837530776884428881),(1064,68727597678654),(1065,3416373),(1066,1153060609002676412),(1067,1535760461839237140),(1068,30528513261094473547677716),(1069,4058707070319363227680),(1070,1000283963897695180603993096212),(1071,3514709),(1072,1032519373351505834276999733268),(1075,3383655),(1076,210013029883966),(1077,210013029646387),(1078,1139534415481462938),(1079,1715907196182986784),(1080,7748727293939307538061541044273217),(1081,37783433282875301464145940),(1082,279804976653788186213557207060),(1083,208915598639164),(1084,208915598770236),(1085,1080990368634101844),(1086,3514711),(1087,9335151479123860553876),(1088,74357940935341591244529842),(1089,1540284404713799750),(1090,436899747228958745),(1091,83023128215684),(1093,562997787680579606),(1094,9445872506202488479932),(1096,31133160660864922755940356),(1098,623995533130310267332200071364),(1100,623994323909329235074650570885),(1101,562997787881906201),(1103,1139534415213011092),(1104,13134545706772720951337),(1106,10920927384338698674214),(1107,76473634987712128990462130),(1108,1612349146651205670),(1109,13134568224770857803817),(1110,9445854497302007029976),(1111,19647332235247982129446932),(1112,42041784868921391234249543559689699473),(1113,12987016787982039646225),(1114,37783433354935644281241632),(1115,1080943079768596521),(1116,42540427859471176423591211917620969480),(1117,1531274456545517588),(1118,13909259409475521249300),(1119,74357940935336641697374386),(1120,2039872),(1121,3099395315889445421062),(1122,2039860),(1123,609140252142300296130017583282),(1124,604186074354943536044875022504),(1125,4612122914324849532953),(1126,1612345298226036774),(1127,14020088513049064480837),(1128,15503515688),(1129,217707194990636),(1130,1711436585126035539),(1131,114860497212369227316109332),(1132,217709342736460),(1135,11363464594523139973161),(1136,945862663575123158567989649502),(1137,8855301943827497287845),(1138,134704470204557),(1139,9445872510601273245915),(1140,9076870068535266418886),(1142,210015110225985),(1143,66524815949856),(1144,9261364533069014925476),(1145,125355601207437),(1146,8523395679932774531204),(1147,9261373529272213880982),(1148,2324523968508660645906),(1149,8117490733720645304465),(1150,11806425149670160670752),(1151,1531274456948449300),(1152,130307430326404),(1153,1841985993033531396),(1154,8449622214436684710036),(1155,1261054627055607827),(1156,108211847827261846859669536),(1157,1139548161390158017),(1158,4575211414528975290444),(1159,1139529467276443829),(1160,945862059185982327999849218110),(1161,12987016787981905797152),(1162,74357830281905344559308966),(1163,25636380731),(1164,1468220762757849127),(1165,73752887702699021316554893),(1166,544953148775759880),(1167,14020088513050138124341),(1168,10330559509787811454981),(1169,4612231016111485501508),(1170,544994935452770340),(1171,9335065929974743072916),(1172,544953148775776264),(1173,1459212464192790532),(1174,1603340847884836932),(1175,9445872513900143747292),(1176,40878426359450087458638480498427609236),(1178,609136020532996765652402487430),(1179,123709890871500),(1180,73753367372096930460377261),(1182,1121526065091354820),(1183,9076770979996407218326),(1184,1121523316177813639),(1186,14094852765514904248399),(1187,972895731307823239),(1188,1603340847884836900),(1189,4612122917624860639254),(1190,68727597809726),(1191,9224493560170953719986),(1193,9187469459386929922181),(1195,544983389372465174),(1196,8523368657784919343254),(1197,1153060608667197633),(1198,5192923329947630627136762545610900),(1199,9335065929974743187604),(1201,9076770979996205965462),(1202,1121518367436087446),(1203,9482766001496598986958),(1204,609134207402535274839065378966),(1205,1153058409308528856),(1207,11806208975237504303121),(1208,9445854496203099398360),(1209,175926222913561),(1210,9445746397716005126337),(1211,13023856208741721776148),(1212,9076798002144061571207),(1213,1121518367436087431),(1214,9187577559523157352663),(1215,9335137996365948010660),(1218,1139543212782297220),(1219,1130525566757953671),(1220,175926223011865),(1221,9445854485756329459865),(1222,9003002018649833898131),(1223,76473450434699700238286993),(1224,13577312605486631624745),(1225,1121517267924459673),(1226,1139543212245655733),(1227,609136020754362200886062203014),(1228,1107983376009314367),(1229,9076798003793396162710),(1230,9335137994716412084412),(1231,968378385436033174),(1232,169882935812161),(1234,9335178533710396661980),(1236,227055459876915),(1237,96718677692073663508422681),(1238,9445872510601608790190),(1239,108209708004949294739423238),(1241,1153060608197492910),(1242,1013431976379072665),(1243,15385071001762416369684),(1244,562997787881906198),(1246,10330613552982870097937),(1247,9335097462319832539309),(1248,73753035317191154599231620),(1249,1157557060663509113),(1250,73753035317191154599231637),(1251,131406002446470),(1252,72544293960510362747142292),(1253,12987016787981436035104),(1254,136901277777972),(1255,9261364524271848161428),(1256,1697924137312157775),(1257,12986944727638753157145),(1258,945892588104166460805685567520),(1259,210023565942849),(1260,633901773527669423098173849748),(1261,11363649242107861958661),(1262,10920936384940078211079),(1264,121510263562405),(1265,30528992813381748808515604),(1267,37783101318059662709833774),(1268,1540285504695230486),(1270,9445818456959444689056),(1271,1139534415213011140),(1272,9335174032859749687509),(1273,13909331475865652240404),(1274,4464598510126361813012),(1275,188022327492633),(1276,945893788581395307923289653284),(1277,210014103625815),(1278,1720563081526566937),(1279,3763487110841554223108),(1280,1715907196317302832),(1282,123709689569425),(1283,1585320401457225760),(1285,84630415831763337940729873),(1286,131956831281231),(1287,37783101291024319976538160),(1288,37480131907821365780660300),(1289,1860055373164896318),(1290,1261021641035620360),(1291,10330559516384411435016),(1292,210015110414433),(1293,5111771407403501709985383521550468),(1294,6937173413731375992848760355668055),(1295,116561924366485),(1296,13577366650333441073200),(1297,66524815949849),(1298,9187491977934352736390),(1299,1139534415213011077),(1300,1603336999258267693),(1301,7748752081749331646911377727291414),(1302,1842007985816510510),(1303,508963389251788841),(1304,31131795439656287464644612),(1305,68727597809729),(1306,11806353092076257017881),(1307,68725986828341),(1308,162179173105668),(1309,15384967400829514850329),(1310,210014103650369),(1311,34156176249234388490338350),(1312,11363649245956354228265),(1314,1720442134777831503),(1315,563016478237302809),(1316,37782363340203724858834988),(1318,175934544551961),(1319,210014103412795),(1320,1657386791655301168),(1321,11806425149670295044137),(1322,123323420671532149682978848),(1323,1842020078028251140),(1324,14646899455855209553926),(1325,117661570228375),(1326,1720443784716410974),(1327,70126147164368727669645445),(1328,14094852765515978039321),(1329,8117540287059636330629),(1330,33853944789819433645621292),(1331,139104060448961),(1332,77380144857966263972266129),(1333,1612356293946564646),(1334,33551012273072582468943916),(1337,8892344070006422151300),(1338,77380144799410672119685280),(1339,15237452008780970213426),(1341,1157561458710020209),(1342,123709890969806),(1343,15101305038),(1344,1720437186975481921),(1345,945862663575195233759448121438),(1346,10330415389651463446533),(1348,1581108),(1349,945892588104166464654378917920),(1350,1720437186975424577),(1351,76473745677187062392684628),(1353,103910358917173),(1354,2039832),(1355,1736791),(1356,83568588398613),(1357,76473819464168312550514860),(1358,1080920541927841833),(1359,19646815640836177815306257),(1360,42540427918933106160482617329886527656),(1363,508967237542486057),(1364,1153060608197533870),(1365,122608030015634),(1367,9335174031760842088664),(1368,1842034374364053553),(1369,712789),(1372,3468280652822080651284),(1373,307042983687456028572718080046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687686,get4 s2687686 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687686 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc1b680411105 0x6a451586ab1086 0x1d5c50e817d034e 0x16e435b82a109d2) (w 0x151c2c285930b7a 0x27542d887070a16 0x115c50383ef0a06 0x1bec40f87d508aa)) (q (w 0x1fcc0cd86f90dca 0x1cca0d4c5790de2 0x6a4097813f079a 0x15641d087590936) (w 0x1ecc28386ee8353 0x6c20f9c5790de6 0x152c41982870c3e 0xdb444183a70082))) (q (q (w 0xadc0f986b71422 0x12fc2a285850b7a 0xfbc4ea85b30b62 0x35422a8457140e) (w 0x156455985990032 0x207c37e862b0cc2 0x66c3ea81a90df6 0x15e437887f3085a)) (q (w 0x22405480f90272 0x2a614b876c8033 0x1c8a07cc0890f11 0x1e1a0a6c559029a) (w 0x16f4150814d097a 0xfbc2d885850d6e 0x1fcc40f84551166 0x3e42bc86f10df6)))) (q (q (q (w 0x3e6054842d0ab2 0x9240a6c1350e89 0x156433585b08353 0x4f4100872c8363) (w 0x1adc2de87430542 0x107c09785b10b0a 0x10b43f9855900a6 0x9242bc86f10ca6)) (q (w 0x3e405480890352 0x69c39a877681f3 0x138c2c285930d6e 0x10b42ac85b30b62) (w 0x107c2bc86f10fe6 0x22405480f90ef2 0x19f41ab40198032 0x115c50386ab13aa))) (q (q (w 0x1f543f9881f057e 0x1bec0f681f50cc2 0x15d434286fd0de2 0x1d6413980a9885a) (w 0x3e600c80890272 0x9cc3a781f70d09 0x6409c80f90032 0xfbc28c85b081f3)) (q (w 0x3e4216855908aa 0x642bc86fb103e 0x257200cc0190272 0x12ec55040f98ab2) (w 0x156424787f1097e 0x151436741a98ade 0x1b042ac85d90d1e 0x5c0d487aa83e7))))) (q (q (q (q (w 0x17c437281f30f52 0x15cc37e86f30df2 0x9cc329829d0ec6 0x1eb414b877303ee) (w 0x107c00c87550112 0x1eac21f86b68353 0x15642d88585002e 0x6a404480190f5a)) (q (w 0x194c2b986f10fe6 0x151448d4017883e 0x50c4e481170f8a 0xa5c20f85590172) (w 0x23cc3ec87c48033 0x30416481171392 0x29843ab80530113 0x107c14b80190e66))) (q (q (w 0x15643a685c90eb2 0x1fcc3ea844b002e 0x120a0a1c5750de2 0x1fcc3ea8ab30b32) (w 0x15d437d881f0de2 0x50c09c83a10936 0x179454282fa8287 0xaa409f81d10cfa)) (q (w 0xdb41d380cb1092 0x5c2e4876c8353 0x19ec48641f38896 0x15bc00c85d68403) (w 0x660f9844b002e 0xe3a102c05914ad 0xb943fd425980b2 0xb2606088b08513)))) (q (q (q (w 0x1154229813d0d11 0x1f5454542fb921a 0x207c37883578fe6 0x1564164438f8df6) (w 0x283414442c9883e 0x1cbc16480530f72 0x219c1c7812f027a 0x2492144c7450de2)) (q (w 0x1ee40ac88a10622 0x1cbc16480530ece 0x1b04503812f027a 0x15e437d881f0de6) (w 0x7cc00c87450286 0x14cc55d88a4827b 0x56423789250926 0x8fc02987670f72))) (q (q (w 0x21244fd888303a6 0x4f417d836d0b1a 0x2acc2cc87450512 0x1f5437986fd0c56) (w 0x50c00c86fb103e 0x7cc2bc86f10fe6 0x107c2ac8088827b 0x23840bf4089852e)) (q (w 0x224029874309d6 0x1fcc2ac841f052e 0x27c49542898de2 0x5fc3b282851156) (w 0x14c20f82970a06 0x1bf42f885591566 0x1bc43f986f30d82 0x114c33280890af2)))))) (q (q (q (q (q (w 0x2acc2cc890d0c5a 0x4f414486fb103e 0x50c0f985790032 0x1a9a164c44b002e) (w 0x79c0f7858f0bc6 0x114c28685b90802 0x1664164834d09da 0x1b9437d881f1566)) (q (w 0x1bc43f981430df2 0xa120f3c13d0af2 0x1b4420f82970e96 0x17c4379855900a6) (w 0xdb41d389fb0dfa 0x1fcc2c686b70faa 0xa2404485790de2 0x7cc2bc8019027a))) (q (q (w 0xa1622580170286 0xe9c02080cb108d 0x56c23d852d1106 0x114c2848201061e) (w 0x79c17c83510986 0x166409e8289050a 0x207c37986c11566 0x6437c86e50df6)) (q (w 0x1f5422580170286 0x175c0f985790de2 0x7cc22580170ade 0x14c53087b0827b) (w 0x1ecc3ba87410112 0x1bc43f987d5027a 0x5c0f980190af2 0x15d200cc42d0896)))) (q (q (q (w 0xa6c1c24089871e 0x4f620f85590182 0xe3c22a83ff1219 0x10b400c8ab30b32) (w 0x1bec40f86f10fe6 0x50e00c85790272 0x2a2044c42d0111 0xe9c068813f0352)) (q (w 0x281a0d4c42d06da 0x10b40a181391006 0x8fc02940198032 0x2a0c274851e8287) (w 0x12ac23981bd036e 0x10e450841b789aa 0x16e40e984f683cf 0x9240a187868403))) (q (q (w 0x28442c687890d6e 0x115422b838f0bae 0x1fcc2b78ab30b32 0x15e437d881f0de2) (w 0x10b4225801703e6 0x50c2168a068287 0x50e2bc86fb103e 0x5c3b685c90f11)) (q (w 0x270c00b41f38896 0x7cc28082490896 0x5c2e4814c83e7 0x46c414414d8896) (w 0x14c3a184eb0246 0x7cc0a68135047e 0x15e437887d50fe6 0x1cda091c42d0286))))) (q (q (q (q (w 0x50c0f98123026a 0x63411185328247 0x1e1c15b84930922 0xe943ae81b70152) (w 0xf6c42489fb0486 0x1d3c0448a1106da 0x115c50383ef0696 0x1564559859908aa)) (q (w 0x1bf431586f30032 0x207c37887f30faa 0xad42eb85790df6 0x112c00b856f0246) (w 0x5c2b78a7b085a 0x22609182b50896 0x2a609186f70e65 0x2acc2cc838f1219))) (q (q (w 0x15e437d881f140e 0x243c2a287c48287 0x6a40a6c75d0536 0x15bc1d083d50e72) (w 0x115c37e86090896 0x11540a187f309aa 0x1bc43ea86fb103e 0x15bc05485d70af2)) (q (w 0xad400c844b002e 0x15bc53d81230112 0x48c15a844b002e 0x5e0918139085a) (w 0x16fa00cc4eb13f5 0x93400b4089855e 0x1f540f340178e72 0x281c1c785770de2)))) (q (q (q (w 0x1bec40f845708aa 0x5c55985990aee 0x5e00b8135085a 0x2a63ba869d0eb5) (w 0x171c3a7869d0f09 0x50e2e386528247 0x1d320d4c0170f05 0x2a20dbc5c70406)) (q (w 0x6dc2e382030b8e 0x256a054c1a90af2 0x2a43b684d50b8e 0x2a60d481430352) (w 0x15e437e86611499 0x48e0918578836f 0x1d720f3c2a50d29 0x2692091c1a90246))) (q (q (w 0x1bc43f9812313ae 0x2a40d484110af2 0x2a60d485c70ca6 0x239a091c3ad0939) (w 0x1b942848307097e 0x11b437c834b062e 0x53c3b583cb0ae6 0x15643c4873909d6)) (q (w 0x29843c4414f8822 0x15e437887d50fe6 0x2a43c3876d029e 0x53e0d486a90352) (w 0x125c4fd8a4f04a5 0x1fcc26284c30fde 0x15cc378817f10ce 0x1e243c2846f09d6))))))) (q (q (q (q (q (q (w 0x5fe0a780a90e9e 0xd5416180790325 0x134c34581b50366 0x264418689450c66) (w 0x1fcc37289fb0fe2 0x1be4330862b0faa 0x7dc2bc86fd0de2 0x11d43a7878909d6)) (q (w 0x2a400b859902fe 0x20c203cc787029e 0x91c03c40a990c2 0x48a0bfc76d029f) (w 0x4bc2e384110ab2 0x1fcc37e866109f6 0x1ce42b8817f0de2 0x2a343c441238352))) (q (q (w 0x48c2b886f10fe6 0x48e0bf86f702fe 0x5fe06882e70755 0x1e20f9c36f0fcd) (w 0x1e60918743049a 0x48c0a786f70eed 0x5c072807980f2 0x39615482bc802f)) (q (w 0x48e2da87090465 0x50e00b81430351 0x5c32984610279 0xc742da413d8352) (w 0x15142a6829b0246 0x10442ac895f124e 0x6a40a1813d002e 0x5a09ec0170182)))) (q (q (q (w 0x8ca09ec13d0482 0x156a0a1c5b5090a 0x138c00683070fa2 0x164405a80c309c2) (w 0xcdc07c85b30a7a 0x5c3b685cb0526 0x104403c813d08e6 0xa6c0a140798352)) (q (w 0x1ffc49385450a9a 0x10442ac83cb017a 0x4f403c80170c3a 0x1e63c580178352) (w 0x23043c540bd84a2 0xea07cc0170187 0x27c2f2813d83a2 0x26b445c81c70132))) (q (q (w 0x50e09f8559083e 0x107c4d681c70279 0x1e0c2ac80990bca 0x17940e8885c827b) (w 0xfb40fe81e503da 0x5640a18059027a 0x1e0c2168739027e 0x15417387cc827b)) (q (w 0x4fc216813d01a2 0x79a09ec7830e72 0x49404c809f098a 0x13ac1f586e310b6) (w 0x50e3c481f7085a 0x1d3c3c38159027a 0x2f439c813f0f0a 0x50a09ec0f90f06))))) (q (q (q (q (w 0x56409f813d0b82 0x1e0c3c2874f0e72 0x3e400b878b0f0e 0x1ce207cc75d017a) (w 0x1db425c8523001e 0xf242be82c713e2 0x5c3c587850b86 0x3e3ae80f90822)) (q (w 0x3c00b82450f15 0x3e643489f8801f 0x3c05e824500a5 0xc74091407980f2) (w 0xe5c2a2854d0f8a 0x30414d857f121e 0x23a205ec559083e 0x17444ba412389f2))) (q (q (w 0x1c343308988827b 0x53e48f827d0287 0xe4a0d4c7fd1049 0x28c07541c78b82) (w 0xc1432a836283cf 0x166c0d342038606 0x145c1d8897905ee 0x16c42d9853509ba)) (q (w 0x21b408181070e0e 0x118c233830506f2 0x1e02083c4050b22 0x41e08382239566) (w 0xd8a129c23b0945 0xc0c18281070292 0x41e202846708c6 0x1dc2101c2030efd)))) (q (q (q (w 0x80a142c76f002e 0x101423384630292 0x3244814107820e 0x1dc03e420385fe) (w 0x16c40db828480fb 0x15641de86050e7a 0x10142c8877f002e 0x4c439041b7820e)) (q (w 0xac416542858266 0x1f2104c20909ba 0x31400f82b3000e 0x6ec272806d040e) (w 0x155c10483631392 0xa5c53381030b62 0x20ac18183050202 0xef41e2886d0b22))) (q (q (w 0x10142e58469020e 0x1d8200fc14b0886 0x210203ec75f1566 0x1d4a062c7a50f92) (w 0x1cf412380a313ea 0x1f425f8ab30f3e 0x92448580c51056 0x101414b85b10aae)) (q (w 0x7c53385910c0a 0x25c4f941018b96 0x91c08885750ea2 0x4040db879307d2) (w 0x1f42ab80c50492 0x52c30285b1097e 0x7c485829714ce 0x172c2c884051056)))))) (q (q (q (q (q (w 0x249425f8a66803f 0x1f43ca80c582b2 0xe842e5882b00a6 0x5c3b4407d802e) (w 0x1e62080c75f139a 0x106403e41038496 0x3c3a887930206 0x1f6123823f00a6)) (q (w 0x172c03e8557105d 0xb5c29084ba80fb 0x12341c3824b058a 0x91c00f82950b52) (w 0x172c11f85430a6e 0x1e2a0dbc5450822 0x14c00b81b7068e 0x1f454b85cb047e))) (q (q (w 0x1e54062810280fb 0x14c12387510f26 0xad403e823f0202 0x1f411f8053001e) (w 0xb1a007c14b048e 0x71203ec5cb077a 0x1e7c3d280a90ab2 0x104403e87610ea6)) (q (w 0x18fa03ec24b0b96 0x2a61918307088a 0x299c0a581171392 0x1bcc4308097052e) (w 0x10643c985cb0aee 0x1e3c3a8875f0f32 0x3c11f824b00fa 0x111422e407d803e)))) (q (q (q (w 0xdcc1de8a270bee 0x1dfc2e5801f0f02 0x88c123800f00fa 0x1f636b85f8801f) (w 0x1d72062c24b0f15 0x1d3c3c2883110c2 0x106411f80c50b96 0x2a44ec40c5848e)) (q (w 0x52c0628097022e 0x172c20c829714ce 0xc1a054c00f003e 0x31653384e1003e) (w 0x44c088802500e5 0xd6c19d83bb0122 0x164c062844508d2 0x16c427084e30a8a))) (q (q (w 0x172c14b8a670296 0x155c007856d003e 0xabc1fc400f8152 0x3e20c800e803f) (w 0x3a012c05b1429 0xcec183400f8492 0x24629a87f880e7 0x23da054c443020d)) (q (w 0x4407540c58a7a 0xa0446f401181de 0x14f42a289108203 0xdc01c84988207) (w 0x1a22083c66701de 0xce20dbc1e903d6 0x26220ddc5610182 0x12b424541c58cb2))))) (q (q (q (q (w 0x81e13e82bc83d3 0x190a104c1f7141d 0x13040a7413b8276 0x5c3c842898b0e) (w 0x17344b842939566 0x25240d7818c852b 0x1b0437e862b02aa 0x12b41ef41558de6)) (q (w 0x3d626a80f4831b 0x21e2154c4130729 0xabe2b886f30fae 0x195a158c36b0711) (w 0x246424a42b39426 0xfcc40842c5892e 0x20643eb88d6858f 0x276a164c5750de6))) (q (q (w 0x57c42986c10d42 0x4fc0fb837082bf 0xbe6209839685cf 0xcf20c6c5630319) (w 0x6c217dc45d0212 0x11b4084888d1202 0xc5e20886b5031e 0x6ea19bc1f71445)) (q (w 0xdc07641bb8826 0xc5e1de83168673 0x26e04d80a10bc9 0x129425081dd09fd) (w 0xd461df839a83bb 0xaa61e485550551 0x25e217cc3cb05f1 0x4dc41c43558886)))) (q (q (q (w 0xe16099883886df 0xe1e52884ed1049 0x15021c7c05f0019 0x177c52043938146) (w 0x6fa1cdc8530fae 0xb0a0dfc8530fae 0x1ad21d3c1f5026e 0x11621cfc3c9073e)) (q (w 0xbb409143ad87f6 0xeee26b84868247 0x81a0f1c27d03c5 0xac1a8420783ee) (w 0xec2015c373005e 0xd462b484a1068a 0xd161a183450765 0x29d21e5c46f13c5))) (q (q (w 0x99408b43cd881e 0x5641e5410f821e 0xf2e221899a84cb 0xf6e1ac85cd08c5) (w 0x7a62a9847303d1 0xbe21efc40b0731 0x6ac11642f98172 0x1fcc43841ab835a)) (q (w 0x4dc4b743eb8faa 0xfb621686d8826f 0x118c079833b0765 0x1c2079c445067a) (w 0x1da038c303082e 0x13b452441e183c2 0xdbe0fa836e8677 0x129a1d9c58d0d6d)))))))) (q (q (q (q (q (q (q (w 0x289c18b43ff86b2 0x2841b843178b86 0x524236415b82b6 0x11b42218a048803) (w 0x24dc233440588ce 0xffa205c46b13da 0xffe233846d0886 0x102c1ff844314f9)) (q (w 0x100a205c14b08d6 0xef41ff846b079a 0xffe1de840a879b 0xbcc4a344038ba2) (w 0x24e049826c8817 0x782091c5690245 0x157416f41e18692 0x11663e18842881f))) (q (q (w 0x13ac43387f31011 0xe5c207839888bb 0x16d428885b088c3 0x11ee21a8a3c88d7) (w 0x16f2091c4ab0245 0xbcc4ac42018402 0x8342e88a688907 0x2ee05d8a62891b)) (q (w 0x1fb21eec3dd01f9 0x221c4b24491817e 0x1114183449b92f6 0x15b44bc44bb8886) (w 0xb060d682c0897b 0x1bfa262c0cd1251 0xdcc1df89530936 0x75e13481d68937)))) (q (q (q (w 0x1c2134c1df09fd 0x1c60a28009016e 0xc7e014831f05b9 0x10f435583130c99) (w 0x20942dd85a10b46 0x17c43f9870d13f6 0xd5a269c5870c82 0x3343224357885a)) (q (w 0x8ec04a40c98192 0x1f7c0ef823c812b 0x1ab20efc56b02fa 0xdec0058473138e) (w 0x9c411789c089c7 0x1514004855f08e6 0x128a117c37b06ee 0x15ac117823909c6))) (q (q (w 0x36c17a422f88e6 0x128c11e834301b7 0x153c135800b0d5a 0x15ac2398219045e) (w 0x8c44e242398abe 0x9b411c8095016a 0x157c239856b045e 0x70c0588232812b)) (q (w 0x5f40d381650912 0x2542af821908e6 0x122426c82688163 0x77c11e81a70462) (w 0x2542af8219011e 0x2c425186ad0686 0x8ca047c56b08e6 0x157c0b284890386))))) (q (q (q (q (w 0x1ebc15c87a4816b 0x1e720e1c7990ef6 0x28643b9822f91da 0x70c2bc86f10fe6) (w 0x1e6c4ab87a68463 0x77a118c2310f82 0x23c05a81a701b6 0x2c435684a30686)) (q (w 0x11cc2b5800b012a 0xdfc45f408f8432 0x13641828233034e 0x59c24482f5138a) (w 0x121a04ac55f000e 0x135454d846b0636 0xbc40ef84ff0536 0x60435684a300a2))) (q (q (w 0x26fc2af82190ad6 0x2c6047800d08e6 0x2c40b389c510fd 0x2c62af821908e6) (w 0x70a06dc0cf0cc5 0xa843c080db129a 0x8642b58181047a 0x271414541c3818e)) (q (w 0x77c0e1800d02ce 0x8642398231018e 0x70e058808f0abe 0x1e943d38a330ee1) (w 0x1cfc09c880a8463 0xe8c067873b0e6e 0x2c4121823101b6 0xa1440540db8386)))) (q (q (q (w 0x10fc39b876f0ee6 0x1bdc3be42399116 0xd9411c86630f82 0x144c13380810a9e) (w 0x8c427381a70a2a 0x8c01480b50466 0x122c24489c505b2 0x36c006824302ce)) (q (w 0x12840be818103c2 0x15ac0e182e3094a 0x23c2af821908e6 0x69a011c23f0162) (w 0x2d411984e7051a 0x122c24489c505b2 0x6040068167012a 0x15ac25184a10fbe))) (q (q (w 0x23c2af821908e6 0x5944e280b4812b 0x2d62af821908e6 0x121c288851308c5) (w 0xf941f1830305ba 0x8c135854f06fe 0x914121823d07a6 0x60435680510f9e)) (q (w 0x157c10c84730ad6 0x3404a84e9011e 0x36e05a81a7011e 0xc1c1f283e308c5) (w 0x13e428885130a9e 0x8c1e984e704ce 0x271412282d90466 0x90c0b3848b0912)))))) (q (q (q (q (q (w 0x11cc2b581a701b6 0x254274855f0432 0x1ab2011c0b50162 0x5f427e81df14b6) (w 0x25410c84730046 0x2562af89388047 0xdd416b83bb060d 0x14411e826b0a9e)) (q (w 0x157c10c849f05ea 0x11cc2cd8095034e 0x25627c856b0046 0x604058c1670019) (w 0x5960bd800c81b7 0x129406dc18101b6 0x8c239808f012a 0x59c0b240958ad6))) (q (q (w 0x36c2514165801a 0x15ac011808f08e6 0x1440ef87ce81b7 0x11cc0b281810d5a) (w 0x36c011808f0432 0x592011c0db012a 0xaea04ac473011e 0x139a06dc56b05e6)) (q (w 0x1224183828d09f2 0xb403482d90466 0xb62af8473001a 0x220401680b10915) (w 0x12840be80b5034e 0x157c10c856b094a 0x8c06d8095011e 0x16a4273402d88e6)))) (q (q (q (w 0x69c2a7817d122a 0x8cc183888106f2 0x122c24489c505b2 0x15ac05a800d02ce) (w 0x254047855f0432 0xb4176847301b6 0x12ac3c440238046 0xde4453402d8046)) (q (w 0x1d3c19b876c811f 0x8fc121878b0e72 0xb401184af095a 0xb600187808047) (w 0x2562cb830509fd 0x2c63c688ed0f01 0x1dfa05ac27311f9 0x278407a41658446))) (q (q (w 0x201a07ac4d5023e 0x1bd42d080a70626 0x161c2d183d70b0e 0x1bcc3eb86fd0cc2) (w 0xcd42b986f10fe6 0x1682053c94d10a2 0x47e13f82bd035e 0x59e3e381d31049)) (q (w 0x2aba0bdc8570715 0x10643e541af8aa2 0x77e2e183468387 0xe7a0f0c37906a9) (w 0x155c0de42198b86 0x88e2048448837b 0xd42118c5531025 0xf14079423985da))))) (q (q (q (q (w 0x8f62b78a8e81e7 0x2a7a0c6c4730319 0x2640fe426983ea 0x9ae1858a1083fb) (w 0x56a136c9631261 0x6dc095415b80b2 0x4f6203813c8257 0x26220dbc0230eb9)) (q (w 0x2232138c8ed106a 0x2cc4c642858b8e 0xa2e259897c8167 0xa3655980170f29) (w 0xae61ad844508c9 0x14f41808987132d 0xaac2fe42bb8a8a 0xbce139885485e3))) (q (q (w 0xc0e196832b1049 0x772185c1f712e5 0x2164413431b85ea 0xcb62bc87c08657) (w 0x816075820501e1 0x7b413f84cd0531 0xcde42683ac8533 0x2954215842505fe)) (q (w 0x133451488788687 0x59a1a3c7d70d82 0x7dc1c24351885a 0xa94500858a86ab) (w 0x154c145435b84ee 0xdde06a84508517 0x9fc0f6886f0d01 0x197c40f835686f3)))) (q (q (q (w 0x33c1d543858cae 0x33c21f89e8873f 0xbb422289b48747 0x18e05b8062875b) (w 0x167a1ddc0111121 0xf4e1fd8453061a 0xee406781f30775 0x29b21dcc42f026a)) (q (w 0x22c5038457035a 0x127423d82911092 0x1bec33087f3103e 0x4e441b86fd0de2) (w 0x273c30241ad8556 0xc3c46742918ab2 0x5c00187928777 0xf9609f868487af))) (q (q (w 0xcd442183f9089d 0x321fcc7c70b76 0x1a2420644078906 0x10ae16688a08813) (w 0xfbc2ce85fb072d 0xe41dc89fe8893 0x7cc22b8a070652 0x1f5440f80110756)) (q (w 0x1bf437886fb0c12 0x462ba894b1252 0xabe13984bf055d 0xeac080832f0c5d) (w 0x22c4fe81670fd6 0x1bf42f880cf087e 0x123c37887f30faa 0x1d7439c82470e9e))))))) (q (q (q (q (q (q (w 0x3c3c68781047e 0x234c52c81908653 0x1d3c01281010e4e 0x5fc1d58493048e) (w 0x27f40b381f30fd6 0xad4067843f0116 0x1fcc3c3800f0f1a 0x182431585f10faa)) (q (w 0x15d437e86f10652 0x8fc3ae87810e72 0x1e242e883ff0492 0xeec1b4844e804b) (w 0x1f5c0ac8389071a 0x1bcc45e81b51032 0x161c2ba82c90dce 0xd64222846907de))) (q (q (w 0x1e04007878d064e 0x1d74012877f0006 0x4063c485d1047e 0xd840c8ca0b0e45) (w 0x17444f68307027a 0x6d63a7814b0e72 0xb2a0c8c1910e71 0x644106848d055e)) (q (w 0x6d4211882509d2 0x18243a7814b0ba2 0x15d437887f30dfa 0xd8409e8306836b) (w 0x1f1c211819113da 0x18243f981b50542 0x4042ba86fd0de2 0x8fc3a7875d0146)))) (q (q (q (w 0x1e242e8814b048e 0x1dfc39c800f0f1a 0x1ce2012c249004a 0x27d2080c7830b4a) (w 0x20fc2d98785097e 0x91c2e482970e9e 0x24040148382827b 0xa442c9859109aa)) (q (w 0x1dfc302895b052e 0x1d7409e80970146 0x172408083ef047e 0x84c24041018e72) (w 0x4f643c8229099e 0x9e4421813500f5 0x1bf42f88587027a 0x1bc43f986f30fae))) (q (q (w 0x4f62ba86fb103e 0x64621884f51049 0xa0443c81b30459 0x4f40c884088367) (w 0x91c3a789bd136e 0x1bcc3eb81b30b3a 0x1fcc37d881f0be2 0x18241fd83f30de2)) (q (w 0x4043c685750dfa 0x943c182490e72 0x64422741b58f12 0x6cc37887f3027a) (w 0x1bf42f886f30fae 0x91c3a7413d8aea 0x8b409e81590323 0xfcc1fd81b510f2))))) (q (q (q (q (w 0x1bcc3eb86fd0be2 0x1e24080878d0aea 0x92439c80250f06 0x179c02a84c4827b) (w 0x4d43a7807b05fe 0x4f404f8099048e 0x1bc437d87f3103e 0xfec1f985750b0e)) (q (w 0x1e0c3c481010f1a 0x4061248739004a 0x1ce401285a50f05 0x40654481010492) (w 0x4606781350021 0x1e8209eca071219 0xa4c3ce41b5851a 0x8fe1eb879e841b))) (q (q (w 0x8c20a7c587029d 0xbc53940f581ea 0x71c2a980f4848f 0x71e13a87d281eb) (w 0x39e06a81d101cd 0x1e340118a370eb9 0xa361f385968503 0x226416d83211279)) (q (w 0x34256847314be 0x11cc2a985630be6 0xa4e27388c88523 0x1d3a150c6090da9) (w 0x11cc09084e9154e 0xd12090c24f095a 0x4843c442af8476 0xad602987808243)))) (q (q (q (w 0x4842e0824f01e9 0x6f42d740f58502 0x253a090c023049e 0x36c034821f06f6) (w 0x1db2034c4ad08e6 0xc6a07ac24b01ea 0x7040b48301000e 0x158c49e81e9112a)) (q (w 0x6f625684730aa6 0x1682140c3c30f05 0xb262c3822d102a 0x1de43cb830904fa) (w 0x28c16442cb8eba 0x1db43bf82c984fa 0xc6e3ae878d0613 0x4bc31581d90091))) (q (q (w 0x161c2d088b50e1a 0xc6c39b821b03ee 0x11cc44a8319004e 0xac010878d0596) (w 0x7a40a881c102d2 0x9443ae893d097e 0x7660118553095a 0x1ccc3a682c90ea1)) (q (w 0x92c128878d03b2 0xac0a884bf0eba 0x8c49e81c102d2 0xf0c05441d983d2) (w 0xc1c3c180a98b86 0x764176893d09c2 0x1ca4051826883b3 0x1d543b9873f0f22)))))) (q (q (q (q (q (w 0xd2404082af0786 0x5f447181dd067e 0x840ec84a50942 0x9c0e081690056) (w 0x158c49e81e902a2 0x92c011875d08e6 0xa4a010c4ad04a2 0xc1c04787cf0342)) (q (w 0x8dc11d870505da 0x12b423985530ac6 0x97416c82530046 0x8425684730ac6) (w 0x23c1e585d4804f 0x20616c83068057 0x23240d189670b2d 0x23d41bd831d0a9e))) (q (q (w 0xb5c040800d05ba 0x36c4b582350056 0x84011824b0aa6 0x128417684a3004e) (w 0xa0423984ad0ac6 0x6843e780c48057 0x154c24488c900d2 0x20601184ad08e6)) (q (w 0x108c047c1330c95 0x1cfc0fb83071336 0x36e3aa87ad0ee6 0xa4c0ee81a10f9d) (w 0x20418e80db0b86 0x13a4140896b068a 0x94401080270056 0x12b423985530ac6)))) (q (q (q (w 0x8607a824b0046 0x153c1bf80091435 0x8d418280278522 0x63427f80951282) (w 0xa4c0d081a30f9e 0x11cc2a985630b86 0xae4b58023095a 0x2063ce80530ba9)) (q (w 0x286a015c31d0055 0x2544a083010522 0x6840d187cf09fe 0xac24488c9005e) (w 0x11cc2a980810b86 0x92c256825112d6 0x14ac48f402b8046 0x122411484bf0103))) (q (q (w 0x217c0a885f10e16 0xd9c1c5817b0d36 0x6f206dc27d0146 0x170c3ce417b8046) (w 0x165c013418d80a6 0xc0418282930346 0x12840c0823505ea 0x6340bd802b0946)) (q (w 0x154c2b1825112d6 0x9e01184ad08e6 0xdfc2cb82350a9d 0xb7414980090346) (w 0x28940de8301060a 0x128401185530792 0x158c25684a30302 0xd5439f402b88e6))))) (q (q (q (q (w 0xac3aa87ad0ee6 0x253a015c24b004e 0x2404a837f046a 0xc141498a1b0346) (w 0x12940ee817d0602 0x12b423985530ac6 0xa4a0bdc3c90046 0x1f3c0d088c9063a)) (q (w 0x11cc2a981bd02f6 0x6f20bdc023095a 0x6844648293063a 0x12b423985530f9e) (w 0x1e441c8854e831b 0xb340d180db012a 0x8d418088950526 0x63425281dd02fa))) (q (q (w 0xac0bd87730e7e 0x12b423985530ac6 0x1d74125878d004e 0x1e0407a80210046) (w 0xad2013c2510042 0x8c010802704a2 0x8c431181208043 0x11cc2e084d5035e)) (q (w 0x9f41384027895a 0x1dcc39f879d0057 0x1d7412883c9077e 0x9c3c6824b0046) (w 0x96c1e3822e812b 0x1c0c2f887f3045a 0x9f42c3891f0e1a 0x36e3ae87730f22)))) (q (q (q (w 0x14c448f83eb0e05 0x268413e82270a56 0x4840a7873c8243 0xf3c1e1876d0eba) (w 0x7a425f815101b6 0x92c0118563127a 0x9c3c68473095a 0x91c29240db812a)) (q (w 0x8c08741218912 0x1cec138878e82a3 0x1c4438980b082f7 0xdbc38d40b18146) (w 0x5ec05887330e7a 0x1dc421f83928163 0x52405887370ede 0x454097875d04e6))) (q (q (w 0xf3c166802702a2 0x24c26b8a1f063e 0x173409084d9034e 0xf0c256859b0046) (w 0x2c62b1855308e6 0x5462ca83e3129d 0xdfc2f482670219 0x24c058845f02a2)) (q (w 0x287c16e821d0012 0x48426c84d7034e 0x158c1e185cd063e 0x12b42cd80230aa6) (w 0x25406d878308e6 0x26013878d0496 0x1a412e828d11e9 0x136434c8489005e))))))))) (q (q (q (q (q (q (q (q (w 0x11cc25685530346 0x135c10e88c680d3 0x48c03488c9034e 0x12b42cd80230ac6) (w 0x154c004802708e6 0x1a4138879c80d3 0xa5439f877304fa 0x9c3c6800904a2)) (q (w 0x1d742a9824b0042 0x2612780f50046 0x1122010c89b0f3d 0x1b0438089b7012e) (w 0xd7c236402382b2 0x162421287da804f 0x24e127874e80d3 0x9fc31b40958d4a))) (q (q (w 0x95404a88c48163 0x8a204ac0090f0a 0xa243c240818102 0x231404a80091182) (w 0x524502846c812b 0xf0c05486250092 0x6c3b6878110c2 0x1260ac85c30896)) (q (w 0x12406dc0a30efd 0x944029875d001e 0x2439c874f0f0a 0x2543c68251049e) (w 0xc5c3c04049848a 0x2543c6804900f2 0x292024c24f0012 0xe6a03cc15910a6)))) (q (q (q (w 0x1e2204ac07907de 0x97420340498092 0x107c2ed8953014b 0x1e1207ac3bf06e6) (w 0xad4086c78d0d4a 0x9443c4876d0eba 0x1d3c00482450496 0x8141a14121849e)) (q (w 0x196431280868247 0x1bfa043c1f702b2 0x1bb43f44151883e 0xb9c02a85e50c8a) (w 0x5640fb877f02b6 0x130c10a813f10ea 0x21c42989b70bf2 0x1e24122875d091e))) (q (q (w 0x243c28a95027e 0x1d7406d824f0e9e 0x3d454a88c1048a 0x4343b640878242) (w 0x9143ae87890012 0x93c3a7824b010e 0x16002875c810f 0x12604380490f05)) (q (w 0x4ea043c1330e7d 0x37a07ac0a3107a 0x27b418340df84a2 0xaac31c410d8dc2) (w 0x4bc3bf87390146 0x1ab411c83af021a 0x25f41e185390a76 0x203c3b6827d01be))))) (q (q (q (q (w 0x9143ae80c70ac6 0x94402484b10b9a 0xad206fc23b0496 0x15444be8251048a) (w 0x12425880df0f1a 0x13e438a8a5a81bf 0x14e435684a300a2 0x12425880df0ac6)) (q (w 0xac3c040518476 0x26e439e40df8eda 0x1d7406380df04aa 0x1dfc1258251048a) (w 0x1734407805112fa 0x1e342b180490962 0x944028897d056a 0x1e0c02484b1048a))) (q (q (w 0x92c010876c80a3 0x94415a878d0efe 0x12c42e6880f048a 0x1e0c00485630092) (w 0x1c8c274851a8043 0x3d425f84cd09a6 0x840ac8309045a 0x1e3413e874f0f02)) (q (w 0x1dfc15a876d0146 0x1d742b1880f04a2 0x12c43c185cd048a 0x86127824b0092) (w 0x28c06fc1331571 0x26a40f140f584fa 0x4cc4c482ab0cae 0x3d43a8879302b2)))) (q (q (q (w 0xed43b6842304fa 0xf0c406853b0f1a 0x144004802112fa 0x9143ae8563101e) (w 0x12425887830b9a 0x94439c824f0496 0x14651b876c8043 0x84122875d0496)) (q (w 0x1c1a07ac5510f1a 0x4364d6859b1526 0x206c22a853112ed 0x4fc05183ef086a) (w 0x1dfc3c2874f0e72 0x93c4b883bf0eda 0x1d7407a82510496 0x840048049048a))) (q (q (w 0x843b6878d021a 0x92c25882450eba 0x1e32004c04901ea 0x94412280f5856a) (w 0x1d7412580510012 0x18ba004c021048a 0x173c00440518662 0x17043c6410d8092)) (q (w 0x82004c0490012 0x23140868009146e 0x26ac41a87c68013 0x1260fb8a208043) (w 0xe3a086c4190801 0xe52090c0fb00c6 0x4ee2aa8373077e 0x5442ed80bf0019)))))) (q (q (q (q (q (w 0x10440c7846c817f 0x5ee1ba83de82a3 0x1012013c149004d 0x9d445741498292) (w 0x29743fa857a831b 0x6be20980b2831f 0x6f615582b31311 0x9f40de41c18f66)) (q (w 0x7762b2870e83b3 0xe52013c417004d 0xb5c09d41e385ae 0x10d40d641e98836) (w 0x42102c579035b 0x3043ae4011885e 0x6ee0dd875c8183 0x116210dc44507b5))) (q (q (w 0xb0c29882130396 0x8a434183f31356 0x214c2f587d50cbe 0x9f430085ff0c0e) (w 0x9f42f741cb827e 0x72c1fd85ea844f 0xfcc28e41cb8c02 0x14dc47842298b12)) (q (w 0x8c6119875c845f 0x1d72119c5610eb9 0x90c3ae42358482 0x5a61108168846f) (w 0x1d7211cc29b0eb9 0x88414f423b921e 0x90e4ca875c8483 0x1d72029c22100a5)))) (q (q (q (w 0x88408740bd817a 0x3d611080f4821f 0x4c1c585310329 0x243ca4015802a) (w 0x1fcc1c341958f32 0x88637c86e50de2 0x46e08e811b10a1 0x4760ca8ab30f41)) (q (w 0xef41b9855d03c5 0x2c613b80b083c7 0x20642987d70101 0x27ba122c30f05a5) (w 0x91e1428a27130a 0x38c3228a0711b1 0xf2c16b40e3813e 0xdcc1de89ef12c6))) (q (q (w 0x94e220862e849f 0x16ba12dc055069d 0x235444242679526 0x8aa134c3fb098e) (w 0x11520c3c1871462 0x23ea138c42707e6 0x51c0354281883a 0x5d2035c41f052e)) (q (w 0x9d432740438086 0x7740f082f6850b 0x1ae20eec5650786 0xaec03941e18582) (w 0x1ce2a283b108c6 0xa2621d844105fd 0x18a429386730589 0x29aa146c1f90b76))))) (q (q (q (q (w 0x7720e4c2610392 0x20820eec009060a 0x10440d885b10bea 0x1b2c3f741b18ab2) (w 0x9642f280e68523 0x13c421e83328527 0xa563f987d50606 0x13ac43387f30fc1)) (q (w 0x8d611a874e8537 0x188214fc3610219 0xa4a157c09f00b2 0x1984304862b13ba) (w 0x13cc45482d48567 0x62433683f7104e 0x2341b582a503da 0xb0c0738429042a))) (q (q (w 0x1541578293057e 0x217c32088670c42 0x3ac4298659103e 0x4fc11686490c0e) (w 0x6260048786811b 0x18da15ac43b147d 0xafc16182a503da 0xd3a15dc0d5145a)) (q (w 0x4e4043417782ee 0xafe11b8738810f 0x215425d42c18266 0x70e11c81c30b8e) (w 0x10ca162c6f70f01 0x9ec5168843109a 0x9c431342c98272 0x15b44cc407b80f6)))) (q (q (q (w 0x4760da811c8597 0x34a031c14100c5 0x7340e440bd817a 0x20613e80808393) (w 0x1942034c3f300d1 0x50409041cd8b0e 0xa5617282948243 0x1ca00ac0a10029)) (q (w 0x11bc08340738a7a 0x8e01180948143 0x1d3a04ac2570e9d 0x12d43a74107896e) (w 0xb4e257874e84af 0x1d3a0ffc1ff0e9d 0x1843a7406580ca 0x936126874e80c3))) (q (q (w 0x1d3a0bcc1790e9d 0x60c0b64197832e 0x5a60c1816882db 0x12e2107c183041d) (w 0x60c03342d98306 0x60e13e81ca80cf 0x196430086710525 0x3b4009822a8397)) (q (w 0xdc50b42dd813e 0x8cc11842e78cce 0x26c15885e48463 0x14c4296807c8467) (w 0x1f60ac86970712 0x20a10dc3c30435 0x32022c085008a 0x5f40c081a701fe))))))) (q (q (q (q (q (q (w 0x44416d806d0107 0xe742548723022e 0x15742398131012e 0x15ac0a5812901da) (w 0x1db401e80390f0a 0xfbc3bf87870f06 0x167c322892304e6 0xb7413483bb10f2)) (q (w 0x14b442189e705c6 0x7cc3f580fd06ca 0x33c4fb8439073e 0x17c430986090006) (w 0x297447687d50dfa 0x234c41284ed09d2 0x9bc0b3819f0c16 0x22c37987d70b0e))) (q (q (w 0x15d437887f3087e 0x5c39d403d8e72 0x5c08e40858e92 0x1e34029c3a100a6) (w 0xf404289fd09d6 0xc37887d50fe6 0x23b40ea403d8aea 0x1e342ba86f10fe6)) (q (w 0xf4001877f002e 0x33e00b877e807b 0x8aa011c4c10045 0x3b207ec099042a) (w 0x20c201cc0390082 0xb6404a40238046 0x24fa020c0090b06 0x103c1cb4095926a)))) (q (q (q (w 0x3744b4897a81ff 0x170432a83730aca 0x2561b98094823b 0x11e023804b127d) (w 0x5fa094c2790c9d 0x3c3b74131885a 0x5f601781688297 0x29da0bfcab105fd)) (q (w 0xd34219418187b2 0xb240bf82c2833f 0x19342d382a70546 0x1bf433089cb033e) (w 0x69e37d881f0852 0x32402e828311a5 0x71c00a8907019a 0x20202ec0a30d06))) (q (q (w 0x69a040c12914ca 0x10a410141398272 0x182409a81e7033e 0x5437d881f0dfa) (w 0x5060a088fa802b 0x4d44e5819f02dd 0x179c19b88d882df 0x97c02a80990c8a)) (q (w 0x1bf4304825901de 0x1bec40f8271033e 0xfec48941a78af2 0x9c410181a683cf) (w 0x1bf43048259033e 0x15e437d881f03ce 0x12410b41a7826a 0x2c423c81d3039e))))) (q (q (q (q (w 0xd0c091827f0c32 0x7dc51a813f07ca 0x1bf431586090cc2 0x1be437286fb103e) (w 0xb541c540498af2 0x16841fe8a648163 0xb3c1e841238b46 0x2904343852f0426)) (q (w 0x1a120e7c1590d82 0x320f3c1ed04fe 0x38a030c06100ca 0x3c40778099019a) (w 0x4e440e4065826a 0x1dfc39c85710f12 0x272c00a891c819b 0x17c43bf87890146))) (q (q (w 0x207c37988190dfa 0x5606685790df6 0x814066c1010ed9 0x5600a80e38a02) (w 0x4d409cc24d0e71 0x5bc39c4015802a 0x8143b687890492 0x1bec40f86fd0c12)) (q (w 0x21aa00ac0150af2 0x210a0b7c2110596 0x52044c4f30112 0x84c0c6401581c6) (w 0x636049878a81c7 0x1b3438c818b1211 0x41c406418b8d76 0x56434f88a08407)))) (q (q (q (w 0x1c6415088d28423 0x13cc364847b03ca 0x4fc01d827b04ea 0x5a614e81688077) (w 0x6320c4c1890f15 0x210a10bc189153a 0x61c0b885f10316 0x5640ad8371024a)) (q (w 0x26dc3fb412589e6 0x11dc26882b70dba 0x9d4279812503ca 0x56409f808d04f6) (w 0xfdc1f8803a811b 0x25c37f877e8077 0x5f4243412587de 0x56e497854312fe))) (q (q (w 0x13c35f87f302dd 0x3413288a101ba 0x15540598423059a 0x126c09d83bf12a6) (w 0x13e2b2879b06e6 0x992059c11d017d 0xa4c12c8215048a 0x4fc4ee82bb0cde)) (q (w 0x1894300865902b2 0x49402785c110c2 0x28dc3c58189042e 0x1cea05fc3ef031a) (w 0x2fc1d0812d0166 0x4941f7844b009e 0x63451b878b042e 0x264c3bf404f8312)))))) (q (q (q (q (q (w 0x1e2c1f7804f017f 0x2ce1df80b2809f 0x1e3405982670f25 0x28dc3c582170896) (w 0x13540ad404f809e 0x3762e085510966 0x17044d681a10f0a 0x1d2208ec3ef0aa2)) (q (w 0x1ce201dc11d0076 0xfdc1f88a99011a 0x14c4195411d8a02 0xea092c15904ca) (w 0x85c0278251023a 0x63451b878b0312 0xf3408482468077 0x13e3d48793113e))) (q (q (w 0xb7c04b82f30421 0xefc37f8953059a 0x68406e83730276 0x1dfc2a885c1135a) (w 0x26b40d080dd009e 0x1e42027c5c10aa2 0x13c08381db12fa 0x243c385510b82)) (q (w 0x7a41a08946809f 0x240ed82d90446 0x21c3254107877e 0x170c3d681f709d6) (w 0x1bfc24881070846 0x1dfc00487870936 0xfbc0278093017e 0x37c39f404f8076)))) (q (q (q (w 0x1d02043c42304fa 0x21c145810781be 0x1e1a08ec42304fa 0xb3404b811d0422) (w 0x2424d813b0dfe 0x19744b9411d84fa 0x7d402d819309be 0x77418380270e4a)) (q (w 0x86c2e6879302b2 0x1e4439d828b0786 0x774253411d823a 0x1e4410d85cd1316) (w 0x474049412d9326 0x21c3c6411d825a 0x108c13e8106810f 0x4b606f8744820f))) (q (q (w 0x4b40c780df0e85 0xb5c211827d020e 0x25c04384450886 0x2424d813b0dfe) (w 0x7643cb40878f1a 0x47404381950e76 0xfbc02780bf0f1a 0x28ec300404f8076)) (q (w 0x31c39c80a301d2 0xb8400382f7018a 0x4bc0858325059a 0x9cc4c5846d1096) (w 0x21541ae80270b5a 0x2a4101830709b6 0x1e0c14583c30436 0x242a883810b82))))) (q (q (q (q (w 0x2fe01d8782810f 0x23e275808f0e71 0x1ba42d886610169 0x4bc1a5899100e6) (w 0x23a039c46708c6 0x2427580730846 0x52445b80a90aa2 0x1ce3c485c30786)) (q (w 0xc5420a8169045d 0x10403884e10842 0x5144c580f3060e 0x2a42a8856500e6) (w 0x24c020c3c30b86 0xfbc3c38087017e 0xee02780090076 0x108c13e858705e1))) (q (q (w 0xd74231846d025e 0x86c2e681dd060e 0x1e22038c3c307de 0xaac10440738d4a) (w 0x6f43c440878e8a 0xfe2047c27d010e 0x38c32b84c90fe6 0x4cc1558973029e)) (q (w 0x1d0c3dc80a303ee 0x161c0048475011e 0x21c03981c0811f 0x1a943dc407384fa) (w 0x2404780730f62 0x1e341fe83f500e2 0x94405f804f0076 0x4241e6403b8126)))) (q (q (q (w 0x13e44f82470b8e 0xdcc51385db0149 0xec3c54071877a 0x78a01dc78b1182) (w 0xcea039c443088a 0x22ec2fc408f89de 0x21da052c8531032 0x482054c27d0286)) (q (w 0xbba05ac26d06f6 0x201410340bf878a 0x31613e82ab10ee 0x22b2063c3ad14fd) (w 0x28bc3b640df84ae 0x1e2400487870496 0x102071c78b031a 0x1db400487870036))) (q (q (w 0x63407187830496 0x3143c640418f16 0x1e24125876d0082 0x1063c5818d0076) (w 0xc4435984290119 0x1f603e8125014a 0x1e32043c27d010d 0x2363bf88cb04ce)) (q (w 0x2034052c0a90f19 0x23604684b3077e 0x1ce4046828b0f05 0x1dfc465878c811b) (w 0x112c05980408153 0x27742f240c58f16 0x27c04c86ab0c4a 0x161c43986d3037e)))))))) (q (q (q (q (q (q (w 0x1e340ac829904fa 0x2406287870f0a 0x1e2c0208093011a 0x316061813f0076) (w 0x1e143bf80a300f9 0x140400485990f0e 0x1e2c0208093011a 0x30c062813f0076)) (q (w 0x1f606280c30152 0x13c02080b30f15 0x30c01d80a50082 0xf0c2e0829e8153) (w 0x189400d88608167 0x212c39181f50326 0x1dfc0ac80a30166 0x24c04687830f0a))) (q (q (w 0x1f405480a50b82 0x30c01d878b0082 0x6e3c582510e72 0x161c172843d0521) (w 0x1060c180ea8077 0x11cc46882d30945 0x10609f804080fb 0x4c450388c31141)) (q (w 0xacc35186bb0d8e 0x4fc04c80a302b2 0x17140228076811b 0x43c12081b900da) (w 0x55c1574077822e 0x26cc0ff8196814b 0x28bc3c140a984ae 0x2ce061818d0312)))) (q (q (q (w 0x592062c13d08a9 0x2cc3c440e38036 0x6c408481508167 0x121403080a881d3) (w 0x11b421082a906c6 0x14f429f8091067a 0x2aa406f810902f2 0x170c20c80e903be)) (q (w 0x86424883c90bb6 0x77c11182fa80c3 0xb641e485c30832 0x864004856713e2) (w 0x1e2c059878d00c2 0x6c3c08ab30efe 0x24600d878080c3 0x622054ca950f15))) (q (q (w 0x2ce03080c303b2 0x37e00482510e85 0x37c128808704a9 0x1e2c030818d0166) (w 0x2ce1258778810f 0x2cc01582510e89 0x21c3d1878b00c2 0xac048401b8036)) (q (w 0xb0c522812a8057 0x1a8c43e86610e2e 0x26444885ed0756 0x8a42c38041013e) (w 0xa9413e83ed07f6 0x39a010c42d0042 0x10617f85e5070a 0x107c2f0829d01b9))))) (q (q (q (q (w 0x6c26a878b0b82 0x21e0e6868c80c3 0x1860c680610f09 0x3441fd8a570081) (w 0xfb411480a50196 0x10b409f827d0042 0x7f443081ca8043 0x1840ac808d083e)) (q (w 0x6243c5801b0b82 0x634061842d027e 0x1404010878d0122 0x2440c4818d0036) (w 0x1e40e240218186 0x10443c281b104e6 0x8f43c184b30b02 0x159c0c6801b0b82))) (q (q (w 0x8406183810f16 0x1e3401580c28037 0x94439c80e30036 0x15ac03e401b8f16) (w 0xae0da87bc8043 0x98a020c00f0ee1 0x84c04582ad0232 0x1bc43f986fd04f2)) (q (w 0x52c3cd40618b0e 0x1254021849680f3 0x10602087a68087 0x1f6078811b01d9) (w 0x15b4513825d049d 0x23c47f8842811b 0x18dc14481a909da 0x212047c01b0252)))) (q (q (q (w 0x1bb410040858006 0x1bc03b40918db6 0x9ec4c440a5860e 0xe5c47283988167) (w 0x7e2061c373077a 0xad443540cb855a 0x1bf42f889db02be 0x15e437887f30de6)) (q (w 0xd448e40dd8036 0x15e437e860901d6 0x37e0078782806b 0x324093803301dd) (w 0x106020879c8067 0x6a071c1910ed9 0x843c240e7840a 0xaac06e80c88043))) (q (q (w 0x1e1c30480eb0042 0x15e437e85f1050a 0x37627684e90036 0x372038c0710f05) (w 0x4c1be40dd8266 0x247415580c90b76 0x1bf42f8860901d6 0x6c2bc86f10fe6)) (q (w 0xa1446980dd0266 0x6c2bc86fd0be2 0xce1ee80328027 0x9d411288d301f2) (w 0x179401089890556 0x182433083a90c1a 0x1bcc36086fd0c26 0x1e1c2bc86f10fe6)))))) (q (q (q (q (w 0x6c009809f0132 0xcc2df40218266 0x1bf430986090556 0x1bc43f984e9149e) (w 0x1794099801b0af2 0x293c31a88d30c1a 0x27c04c802109d2 0x15e437887f30026)) (q (w 0x288c00d40138036 0x4e071801303d6 0x4cc075805d1239 0x1e0c027877f0146) (w 0x17c430486610f1a 0x15e437988190dfa 0x39c3c087890036 0x1df2009c0e30026))) (q (q (w 0x14c00d86f70322 0x38a009c01b0026 0x15d437e86610166 0xaa009c0130036) (w 0x543bf402181ea 0x163400f88d28057 0x96412f80c50192 0x4d448b8435033e)) (q (w 0x1bc43f986fd0c12 0x4042ba86fb103e 0xe0400787830036 0x11d423881808067) (w 0x20c16f863702de 0xa0412e801f00da 0x1ac2c681170222 0x67c1a980c5028e)))) (q (q (q (w 0x245c287840d086a 0xa5c20f86c3026a 0xe042ac8033012e 0x207c37887f30026) (w 0x1e0c3c385750df6 0xac00d8101001e 0x3e00d800f0f06 0x6c2ba81ad00e1)) (q (w 0x241c01a82928067 0xcc3bf80a30266 0x1984009800f0eda 0x6c2ba86fd0c12) (w 0x4cc1bb400f8f0e 0x96c02c8a38806b 0x6c0f7819302ee 0x36a027c1530332))) (q (q (w 0x4043b686eb0066 0x17c407e862b009e 0x54c00d85750dfa 0x3e00780130f0e) (w 0x4e0e386eb0069 0x6c010800f0f19 0x67c1d9826a801f 0x4d42878435081a)) (w 0x207c37887f30702 0x6c00785750df6 0x6a010c01b019a 0x8607380210056)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,8412152194057900466201),(4,2040039),(7,684615319926775833),(8,563016480385064985),(9,6491133728860677942192146714140692),(10,954829647966281781),(11,139102516093015),(12,1720437186975457367),(13,983093),(14,66498889919009148279898245),(15,210014909112367),(16,684615319591231513),(17,534854476883409773871459901481),(18,123708011126896),(19,1153045214162165905),(22,14362288213),(26,792366253086255658372862124057),(28,1261046930004410375),(29,4612194981816908308559),(30,66528037494837),(31,1612345298024325127),(32,963838496421363776),(33,886398317388842342966651879464),(34,7674638256168252833927),(35,9076770979996406718599),(36,2535600816101699329332411036409881),(38,13825794191),(40,33854018585800178959499308),(48,1697925782955270177),(49,972861642219069573),(50,7140101456227307321090841818374152),(51,648593671881523241),(52,4612172460519565484064),(57,8449622218285445210325),(59,41875144512382976470661920173086310453),(60,1013426472713093184),(61,520009945222611795616408059296799737085984),(62,10330739697752901582856),(64,567642165837541605569224058171043128639508),(66,684615321202122776),(67,520004632022317031388746804824172711280646),(68,945817323322278859434092871724),(69,25636356155),(70,1139536614907371733),(71,56498437112536014424940353056726679572),(72,980563968031304388031290130508),(73,2039848),(74,74357424381469331945603206),(77,1824004580007124998),(78,105557411659800),(80,108209191496116877589159943),(82,41875144537142382235932288834870583349),(83,37783396479482237142155324),(84,983064),(85,1441220604597854240),(87,117108257235078),(88,841897153395179037689869664260),(90,4990042280206309279019211041177745),(93,8117540287059971874949),(94,9335174029560946270260),(95,1013428127551135879),(96,14295408692),(97,8302025743299115122829),(98,871547267936407505181686218784),(99,1040455223813529753),(101,25636487227),(102,8121090112),(103,139096341798996),(105,140754468642868),(106,1441187618040913952),(111,16980123744),(113,524328),(114,1441187618913386543),(127,74054823991683100345270404),(129,14094442994582252863550),(134,9445872500154570506385),(143,114859759342613973703311405),(145,63140865403075183620047479161483542572),(148,1387177408666705940),(155,1441187619047546897),(156,327704),(160,8117490733720175542417),(166,1139540462594072628),(170,13909308957866978517030),(174,11363649248705133256724),(176,6247705145133200958469876819853316),(179,210015110283311),(181,188022595969046),(182,1026915284114505769),(186,2140029502325107515398),(189,1098998720098902164),(191,34155475169369098644045873),(192,1860040528415645746),(199,4612194981816908365884),(205,210013029670971),(206,10920927381589449711621),(211,37783396483983087184977945),(212,68727597809758),(213,1387137825576951828),(214,207266062803009),(215,1099002018633785491),(217,14020912673427523215380),(219,15504023604),(221,123709488275508),(225,9335137992516717125684),(227,11363577191111498047513),(228,1720571877149515823),(230,14094753692918695297071),(231,567642165817259196268135861526082007449641),(232,1819489987679658030),(234,1253440),(235,105015240130715),(240,11806461178467313885216),(243,4612230989719447871520),(248,210013029638203),(249,1540282755445891091),(258,8120967233),(262,1139533865389334624),(263,8855301943827497320489),(272,1697925786579361840),(275,4612100396326712680468),(280,7859159749997756579892),(281,122416283436329223074136068),(282,426024),(283,1253428),(284,16980090932),(285,1139529467276443700),(287,1139536064412590180),(289,1139543212245655604),(291,9335137992516717682876),(294,1253416),(297,33854018585813373099032620),(301,4464328261162229768199),(304,210014908588079),(322,1387144423317872660),(323,4575067281746565644332),(324,27381194828),(326,7748766866912326890258617304727596),(327,103911969529888),(330,1860055372493676623),(333,1860048775423705126),(348,68010194893611054184792209),(351,426008),(352,4362502177),(354,117655864877081),(355,1711436585126076507),(360,1603338098971279396),(371,7261795915662864304941758050148359),(380,123709353918617),(385,210015110176847),(389,1441214007527940121),(406,206725099487356),(412,10330352335408188260359),(419,1878069770869030957),(424,1720443783642538031),(427,15238595925285077114912),(429,563009331411771440),(444,37783433323410446352719904),(459,990910679573102740),(463,1540282755446259737),(465,188023132839961),(467,1441187618913329169),(470,1040455223410811033),(477,1711436586065436741),(485,9076811514592278274198),(489,114860939934234693262360653),(496,123160269398222),(513,1085491219684565185),(517,1040450275608535175),(518,193520556703769),(522,77380587521266241387331744),(533,13134969046239419998249),(540,188022595969049),(550,89464237186544165800058885),(557,1459226208289464324),(558,1860048775423770686),(560,66498890031626630177390724),(590,175926223011872),(606,999917878962176135),(660,125358352932996),(701,1711436585461653564),(722,66526963793945),(750,216055242866692),(753,213858904293420),(754,222652312633348),(755,224851335888900),(760,3547445),(769,1031445275444158597),(772,3547417),(776,67103352950413652806238343),(779,3252517),(788,216057927548972),(789,3547433),(791,33854018585804027250196524),(792,122060220833945),(794,222105241501740),(795,224854020571180),(798,9335151509363248971948),(802,218254266122244),(816,3547457),(819,1612345298225651719),(820,3252549),(822,3318085),(824,10330568516987066195975),(826,3252551),(827,3318087),(831,4612194984565821653040),(832,14020088513049668362285),(836,4132476041012858945552),(838,762589200042650530363560067078),(840,15034212557),(841,4501514520122959978537),(862,66524816048160),(864,3416421),(874,14647975849153043628057),(879,4612194985664729186352),(882,3481969),(885,11363487112520941248532),(890,68727597662268),(891,66526292484121),(1002,3383639),(1003,3416445),(1006,37783433323428041827393568),(1009,544997681681211424),(1010,66524815949841),(1016,1657386792527913008),(1017,3383679),(1024,2629753),(1035,119307280056406),(1036,3416405),(1039,3514721),(1053,4501500985682430394400),(1057,3320765255823988736044),(1060,210013231210558),(1064,68727597678654),(1069,4058707070319363227680),(1075,3383655),(1085,1080990368634101844),(1103,1139534415213011092),(1115,1080943079768596521),(1122,2039860),(1126,1612345298226036774),(1129,217707194990636),(1132,217709342736460),(1142,210015110225985),(1143,66524815949856),(1148,2324523968508660645906),(1154,8449622214436684710036),(1155,1261054627055607827),(1163,25636380731),(1167,14020088513050138124341),(1168,10330559509787811454981),(1174,1603340847884836932),(1190,68727597809726),(1199,9335065929974743187604),(1201,9076770979996205965462),(1209,175926222913561),(1220,175926223011865),(1223,76473450434699700238286993),(1230,9335137994716412084412),(1231,968378385436033174),(1234,9335178533710396661980),(1239,108209708004949294739423238),(1256,1697924137312157775),(1257,12986944727638753157145),(1262,10920936384940078211079),(1271,1139534415213011140),(1275,188022327492633),(1277,210014103625815),(1278,1720563081526566937),(1282,123709689569425),(1283,1585320401457225760),(1297,66524815949849),(1315,563016478237302809),(1316,37782363340203724858834988),(1321,11806425149670295044137),(1343,15101305038),(1344,1720437186975481921),(1348,1581108),(1354,2039832),(1355,1736791),(1365,122608030015634),(1369,712789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687686 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2332015c0df0ed9 0xce051803905ce 0x104001801700f1 0xa6c0fd4041841a) (w 0x3c402b82ab12e6 0x26bc27882e8809f 0x4cc02740438086 0x1824330800102ea)) (q (w 0x17c414286290c76 0x6c2b986f10dfa 0xfc19c84988003 0x14bc10a85e50072) (w 0x178c30a800102c2 0x1bc443386090c6a 0x15cc37e85f1050a 0x6ac51140018036))) (q (q (w 0x15cc37e85f10002 0x19dc02140018036 0xfe314861b0c6a 0xa32021c0010055) (w 0x21ec540844104f6 0x2624139899d0f2e 0x106444f87930556 0x123c02180970f06)) (q (w 0x1fcc43386fd0cc2 0xe8400d85730de2 0xdc46640438056 0x1bf4304803901da) (w 0xfc33386f110ce 0x1bf42f8828502ba 0x15cc37883a110ce 0xde237801b0056)))) (q (q (q (w 0x19b4168845b08f9 0x262423781d1044a 0x19840218037013e 0x15cc37986c10dfa) (w 0x3c010802b0036 0x219c0e48a22806f 0x6c2b986f10fe6 0xcc0ae803e8073)) (q (w 0x28c0e3800108de 0xac1d08039006e 0x1bf42f886090042 0x3c2b986f110ce) (w 0xb1401540018036 0x601080010036 0xce3bf808d0f09 0x1dfc019842b13dd))) (q (q (w 0x15cc37986c10f06 0x17c400940338036 0xcc05186090cc2 0x6c2b9802b0dfa) (w 0x4c06787808027 0x4009802d0036 0x1e3400d800f0042 0x1bf42f881b28003)) (q (w 0x1dfa007c6f30fae 0x1db2009c76d0806 0x132c4964021804a 0x843c140258776) (w 0x4e00987808043 0x5ac1d280d105d5 0xae17e843706da 0x38c016ca470035))))) (q (q (q (q (w 0x12f400640338002 0x15743018073035e 0x104c3c480230f0a 0xef41b9802d0026) (w 0x6c01983810f02 0x7dc11040138002 0x7340ac80811492 0x17c43f98285045a)) (q (w 0x1bcc378800f0cc2 0x15d411383fd0dfa 0x8e13e801b0146 0x16402a83fd0465) (w 0x7c03e8635011e 0x20643f981290042 0x1bcc37886090be2 0x15d4011800f0dfa))) (q (q (w 0x112c009877f0146 0x42c380330036 0x1a2402d8064801f 0x69c1fd83f30606) (w 0x18242d28435081a 0x207c37887f30dfa 0x1e0c00d85750df6 0xcc000800f0027)) (q (w 0x7e13e8086801f 0x112c37b803d0041 0x4009801b001e 0x934000c7390066) (w 0x4e102876c801f 0xa24030811f0c6d 0x6c2c382ab0d7a 0x1f5c37e866104fa)))) (q (q (q (w 0xc4c15588510de6 0x161c13e891f0dea 0x8637987d70036 0x8e1b980b91209) (w 0xf8405c80ff02f5 0x1c0008691088e 0x3641b98963012a 0x1e00086310ada)) (q (w 0x4bc00d828f0229 0xe5c05d802901f6 0x111c1f083e908c2 0x102c05780010d22) (w 0xdcc4b18631000e 0x1db42b6800101b2 0x54102876e800f 0x1e3c1801b000e))) (q (q (w 0xa600781e501c9 0xf0400a81ad0edd 0x6c00385790002 0x1bac014868c802b) (w 0x5440b402d801e 0x1e1d08001000e 0x2ec294807700cd 0x257c02389630186)) (q (w 0xdcc011841305f2 0x5141e280fb001e 0x50418340158002 0x40a283c50572) (w 0xc8c29d863c8047 0xc1c1db81a3034a 0x2fc308804b1556 0x44401180670016)))))) (q (q (q (q (q (w 0x2e20c801d022e 0x1cc405a80c70045 0xf2c00782ab026e 0x5141e280d90ada) (w 0x2c13e82730002 0x15b41e5800f04e6 0x5141e280d901f6 0x29fc052400b8002)) (q (w 0x1cc450280b5075a 0x15b41e583a70042 0x40a283c501b2 0x1984003800b0052) (w 0x6c00785730dfa 0x73c4d2872a803b 0x1bcc0078725116e 0xce2cc86fd0be2))) (q (q (w 0x153c0e784730f65 0x16ac3cb821f06f6 0x8c4c7810d001a 0x281403180b500be) (w 0x40c15e8a530066 0x3ec1e582ab074e 0x17c43798145078a 0x36400a86f10fe6)) (q (w 0x2c014856d0002 0x3c2b986fd0cc2 0x7420c85990036 0x8744cf400b800e) (w 0x13410581d7020a 0x1fc02281130ba6 0x1cc4502806f004e 0x3c2b782ab026e)))) (q (q (q (w 0xc1c20b81450036 0xf1406b856d0796 0x1c8a00ac001017e 0x10542e388b70fca) (w 0x35c2b683cb060e 0x9cc0a280bf078a 0x340188097005a 0x198400080ad016e)) (q (w 0x3c2b986fd0be2 0x68c107401d8036 0x1140898075020a 0x74502806f00fe) (w 0x105c00a84150b8e 0x15b41e580f7060e 0x1bac00f802d04e6 0x1bc433085f10fe6))) (q (q (w 0x6c00785730dfa 0xc404b8145078a 0x3406b8007017e 0x400580ad016e) (w 0x1e0400082490eda 0x1fcc0e68020800f 0x15cc37e86f10cc2 0x5c3c6400b84fa)) (q (w 0x6a006c01b000e 0x2005c00d0016 0xc3bf800b03aa 0x8dc000c01b000e) (w 0x8ec2a682308007 0x1e00080c10472 0x2a22005c0010469 0x4069400d8002))))) (q (q (q (q (w 0x56000814c801f 0x1e0200dc0011189 0x7600087830376 0x7200fc001057d) (w 0x4e0008a890026 0x1db400986f7003d 0x23143c580011512 0x406040138002)) (q (w 0x860008162803b 0xa1a011c00111f1 0x400240278002 0xa60008242800b) (w 0x2f2016c0010139 0x40db40318002 0xde00081c28067 0x12201cc0010581))) (q (q (w 0x9fc12940018002 0x29c428894d04ee 0xfe009877e807b 0x10e10280030e7d) (w 0x7b43c18917004d 0x1bc43f9849d12e6 0x15d437e866101aa 0x1e2c021800b0072)) (q (w 0x1e24014878c804f 0xe44774027804e 0xba2014c00b03ee 0x143418688d90cea) (w 0x117437281730fe2 0x19742c684410536 0x25cc41d885b0cae 0x1d1c27581f70556)))) (q (q (q (w 0xcc01487bb0006 0x2c01383a10072 0xdac1fe80b0804f 0x11d404d85e50466) (w 0x96c15b803c8067 0x2064315803313ba 0x185c01086690c6a 0x48c304892111a6)) (q (w 0x2ac0f3858708ea 0x198406a86f30fae 0xfc00f85750dfa 0xca021c00b0072) (w 0x8402181f704b6 0x234c31a86170cd2 0x206405580d51242 0x1bcc0f386610c12))) (q (q (w 0x11d400f85750dfa 0x9c005803f0072 0x2a5a00fc01b0f16 0x4e00f87810026) (w 0x1cda00fc0030e8d 0x1db2010c003001a 0x2a009c00d0026 0x8140018747000a)) (q (w 0x1cda013c7830026 0x1dcc001800b000a 0xd2013c013004e 0x182433082ab03c2) (w 0x66c019c5750dfa 0x19e417488cc806b 0x28423f85e7030a 0x32c27b82cf08de))))))) (q (q (q (q (q (w 0x110421d86db11b2 0x25cc48386d50066 0x219c37986c10616 0x182449086f10fe6) (w 0x15d437e866101aa 0xbe017816c8067 0x24c013c00d004d 0xfc0028a94807f)) (q (w 0x163c18013004e 0x1e12013c0030109 0x1374017403f8026 0x107c00a8007072e) (w 0x5c00f40078026 0xbe00280158f1a 0xe9424981550045 0xdb442489fb0302))) (q (q (w 0x1bc43f987d5085a 0x2acc062402388de 0x11343224043827e 0x27ec01180910c5e) (w 0x274c50380430b1a 0x19c40f9819b06ae 0x1f543f9881f01aa 0x1bec33086090c56)) (q (w 0x1edc2ba86fd0de2 0x4c09f842d0f82 0x741ea80068047 0x1407083a10046) (w 0x1dec00b877c800f 0x1c00b87be803b 0x14017801d0046 0x8143cc40078016)))) (q (q (q (w 0x1455980070ede 0xd440f3807a800f 0x207c1e986f10fe6 0x1bcc3eb85870df6) (w 0xe400bc42d0aea 0x2c016801f000a 0x5c0024023800e 0x1dea00bc13f0f16)) (q (w 0x2c01180170022 0x3400d8007000a 0x1ed411f87b6800f 0x6401540118026) (w 0xd5c2ee80430ce6 0x207c338819d03e6 0x182431587d50fe6 0xcb437e86f10df6))) (q (q (w 0x10b40fb83a10022 0xe40058015001e 0x1c28085d7003a 0x1f8c005400f800a) (w 0x1dbc01487988023 0x1c0028ab3001e 0x210c340876c801f 0x15ec16381f107a6)) (q (w 0x1f5c3f9881f03a6 0x1bec4e888510352 0x10b42bc86f30de2 0xd1a00ac4c10b0e) (w 0x7c41e988430746 0x207c0e9857b058e 0x6a43eb87d50fe6 0x1bc437d89d110a2))))) (q (q (q (q (w 0x161c21685790de6 0xc3a040178982 0x5400f40198026 0x43ba40158032) (w 0x1b7a000c0130f6a 0xd6c42184ed069a 0x7dc3ee806906f2 0x5c349877b0072)) (q (w 0x2c00a80010982 0x161c0038005085a 0xc43c64001801e 0x4c00080070a02) (w 0x19fc13b817e801f 0x1304216818f0076 0x4fc3ee80690f0e 0x10b401f84c10eda))) (q (q (w 0x3c54a85870012 0x60008007000a 0x340008a970009 0xdc38d40018f06) (w 0x198400082ab026e 0xc3a285730dfa 0x163c687810272 0x10ec01e80251085)) (q (w 0x25344288261066a 0x1fcc36082ab11de 0x1bf433080ab0de2 0x15cc37987d70d02) (w 0xe4003c03f0b0e 0x1601080a9000a 0x1dfc09980330069 0x2624139878d048e)))) (q (q (q (w 0x1fcc37e86610002 0xfc00285730de2 0x4cc00340098016 0x1e040668009000a) (w 0x1600d878b0f12 0xe8422580410f19 0x10e40458088800f 0x1bc43f987d5087e)) (q (w 0xa541a380050aea 0x1f5c360846f004a 0x15d437885870de6 0x142004c005007e) (w 0x27f41cf808b02ce 0xd1a007c005087e 0x244fb800f0a5a 0x1bc43f987d50de6))) (q (q (w 0x2601f80050aea 0x1437b80270009 0x15cc37887f311da 0x1c000400f800a) (w 0x82000c00f000a 0x1e2c0008009001e 0x443a340018036 0x6c01c80010006)) (w 0x4185800a8007 0x6c3c588010006 0x4006876c8003 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h91 h92 h100
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2687686 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1216,(R Z2354 u14 14),Z3433⟩,⟨Z402,Z1518,(R (R Z2567 u52 52) u58 58),Z3666⟩,⟨(R u78 Z651 78),(R u101 Z1889 101),Z2859,Z3868⟩,⟨(R u91 Z982 91),Z2117,(R u92 Z3098 92),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z64 65),Z1288,(R u78 Z2375 78),Z3506⟩,⟨Z474,Z1553,Z2641,Z3722⟩,⟨(R u15 Z741 15),(R u101 Z1939 101),Z2909,Z3903⟩,⟨(R u85 Z1060 85),Z2170,(R (R Z3180 u58 58) u64 64),Z4126⟩⟩,⟨⟨(R u1 Z103 1),(R u92 (R u91 Z1422 91) 92),(R u63 (R u15 Z2402 15) 63),Z3563⟩,⟨(R u78 Z504 78),(R (R Z1631 u28 28) u64 64),Z2764,Z3776⟩,⟨(R u78 Z814 78),(R u101 Z1995 101),(R u121 Z2938 121),Z3932⟩,⟨(R u85 Z1109 85),Z2253,Z3301,Z4165⟩⟩,⟨⟨Z173,(R u21 Z1462 21),Z2480,Z3619⟩,⟨Z565,(R (R Z1762 u97 97) u100 100),Z2796,Z3826⟩,⟨(R Z906 u17 17),Z2057,(R u121 Z2982 121),Z4040⟩,⟨(R u85 Z1171 85),(R u101 Z2304 101),Z3322,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1223,Z2361,Z3439⟩,⟨(R u1 Z415 1),Z1530,Z2589,Z3689⟩,⟨(R u78 Z709 78),(R u37 Z1906 37),(R (R Z2880 u52 52) u64 64),Z3876⟩,⟨Z995,(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57),(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1311 u28 28) u58 58),(R u15 Z2386 15),Z3512⟩,⟨(R Z481 u14 14),(R u63 Z1562 63),Z2646,Z3745⟩,⟨(R u15 Z746 15),(R u37 Z1959 37),(R u57 Z2924 57),Z3909⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3193,Z4133⟩⟩,⟨⟨(R u65 Z117 65),(R u92 (R u91 Z1426 91) 92),(R (R Z2434 u79 79) u127 127),Z3569⟩,⟨(R u15 Z513 15),(R u92 Z1651 92),Z2768,Z3784⟩,⟨(R u78 Z818 78),(R u101 Z2000 101),(R u121 Z2942 121),Z3938⟩,⟨(R u21 Z1130 21),Z2261,Z3305,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u85 Z1487 85),Z2485,Z3635⟩,⟨(R Z586 u28 28),(R (R Z1787 u33 33) u36 36),Z2806,Z3832⟩,⟨(R Z930 u81 81),(R u57 Z2070 57),(R u121 Z3039 121),Z4047⟩,⟨Z1190,(R u101 Z2317 101),Z3328,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1235,Z2367,Z3460⟩,⟨(R u65 Z443 65),(R u78 Z1538 78),Z2606,Z3707⟩,⟨(R u78 Z720 78),(R u37 Z1911 37),Z2887,Z3881⟩,⟨(R (R Z1014 u28 28) u52 52),Z2145,(R u121 Z3137 121),Z4115⟩⟩,⟨⟨Z88,(R u92 Z1328 92),(R u63 Z2390 63),Z3521⟩,⟨(R u78 Z491 78),(R u91 Z1580 91),Z2678,Z3758⟩,⟨(R u15 Z782 15),(R u37 Z1970 37),(R u57 Z2928 57),Z3916⟩,⟨(R u21 Z1081 21),Z2217,Z3207,Z4141⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u91 Z1430 91) 92),Z2450,Z3602⟩,⟨Z521,Z1732,(R Z2777 u53 53),Z3811⟩,⟨Z883,Z2025,(R u121 Z2973 121),Z4023⟩,⟨(R u21 Z1142 21),(R Z2271 u100 100),Z3310,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z291 78),Z1496,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3642⟩,⟨(R (R Z591 u28 28) u44 44),Z1810,(R u63 Z2823 63),Z3858⟩,⟨Z943,(R Z2086 u33 33),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4069⟩,⟨Z1196,Z2330,Z3339,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1265 91) 121),(R u78 Z2371 78),Z3496⟩,⟨Z462,(R u78 Z1543 78),(R (R Z2618 u52 52) u59 59),Z3713⟩,⟨(R u15 Z728 15),(R u101 Z1934 101),Z2898,Z3886⟩,⟨(R u21 Z1044 21),Z2166,Z3158,Z4121⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u91 Z1372 91) 92),(R u15 Z2395 15),Z3545⟩,⟨(R u78 Z498 78),Z1609,(R Z2696 u100 100),Z3763⟩,⟨(R u15 Z787 15),Z1983,(R u121 Z2932 121),(R (R Z3928 u36 36) u100 100)⟩,⟨(R u85 Z1104 85),Z2221,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4150⟩⟩,⟨⟨Z155,(R u92 Z1446 92),(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨(R u91 Z548 91),Z1757,Z2792,Z3820⟩,⟨Z898,Z2045,(R u121 Z2978 121),Z4030⟩,⟨(R u85 Z1158 85),(R u37 Z2281 37),Z3317,(R u85 Z1158 85)⟩⟩,⟨⟨Z371,Z1507,Z2551,Z3651⟩,⟨(R u92 Z607 92),(R u37 Z1873 37),Z2838,Z3862⟩,⟨Z968,(R u121 Z2102 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4075⟩,⟨Z1201,Z2341,Z3399,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1217,Z2356,Z3434⟩,⟨Z403,(R Z1521 u14 14),Z2579,Z3668⟩,⟨(R u78 Z654 78),(R u101 Z1891 101),Z2862,Z3873⟩,⟨Z989,Z2124,Z3099,(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z65 65),Z1293,Z2382,Z3508⟩,⟨Z475,(R u15 Z1556 15),Z2642,Z3724⟩,⟨(R u15 Z742 15),(R u101 Z1941 101),Z2910,(R (R Z3906 u36 36) u100 100)⟩,⟨(R u85 Z1062 85),Z2188,(R (R Z3181 u58 58) u64 64),Z4129⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u91 Z1423 91) 92),Z2409,Z3564⟩,⟨Z505,(R (R Z1632 u28 28) u64 64),Z2765,Z3778⟩,⟨(R u78 Z815 78),(R u101 Z1996 101),(R u121 Z2939 121),Z3933⟩,⟨(R u85 Z1111 85),Z2255,Z3302,(R u85 Z1111 85)⟩⟩,⟨⟨Z178,Z1470,Z2482,Z3620⟩,⟨Z566,Z1765,Z2797,Z3827⟩,⟨(R Z908 u17 17),(R Z2060 u100 100),(R u121 Z3027 121),Z4041⟩,⟨Z1182,(R u101 Z2307 101),Z3323,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1224,(R u78 Z2362 78),Z3446⟩,⟨(R u1 Z420 1),(R u78 Z1532 78),Z2591,Z3690⟩,⟨(R u78 Z711 78),(R u37 Z1907 37),(R (R Z2881 u52 52) u64 64),Z3878⟩,⟨Z1001,(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1312 u28 28) u58 58),Z2387,Z3515⟩,⟨(R Z484 u14 14),(R u63 (R u15 Z1563 15) 63),Z2674,Z3746⟩,⟨(R u15 Z747 15),(R u37 Z1960 37),(R u57 Z2925 57),Z3910⟩,⟨(R u21 Z1077 21),(R (R Z2195 u44 44) u59 59),Z3197,Z4134⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u91 Z1427 91) 92),Z2435,Z3570⟩,⟨Z516,Z1656,Z2770,Z3787⟩,⟨(R u78 Z819 78),Z2011,(R u121 Z2943 121),Z4017⟩,⟨(R u21 Z1131 21),Z2262,Z3306,(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1488 85),Z2486,Z3637⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1788 u33 33) u36 36),(R u63 Z2811 63),Z3833⟩,⟨(R Z931 u81 81),(R u57 Z2074 57),(R u121 (R u91 Z3040 91) 121),Z4048⟩,⟨Z1191,(R u101 Z2320 101),Z3331,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R u78 Z2368 78),Z3467⟩,⟨(R u65 Z450 65),Z1539,Z2613,Z3708⟩,⟨(R u78 Z721 78),(R u37 Z1913 37),Z2888,Z3882⟩,⟨(R (R Z1015 u28 28) u52 52),Z2154,(R u121 Z3138 121),Z4116⟩⟩,⟨⟨(R u1 Z89 1),Z1339,(R u15 Z2391 15),Z3522⟩,⟨(R u78 Z492 78),(R u91 Z1584 91),Z2684,Z3759⟩,⟨(R u15 Z783 15),(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3922⟩,⟨(R u21 Z1083 21),Z2218,Z3208,Z4144⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1432 92),(R (R Z2456 u44 44) u64 64),Z3604⟩,⟨(R u15 Z525 15),(R (R Z1734 u33 33) u36 36),(R Z2778 u53 53),Z3816⟩,⟨Z894,Z2031,(R u121 Z2974 121),Z4024⟩,⟨(R u21 Z1144 21),(R Z2273 u100 100),(R Z3312 u127 127),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1500,(R u121 Z2516 121),Z3644⟩,⟨(R u92 Z597 92),Z1811,(R u63 Z2824 63),Z3859⟩,⟨Z946,(R u121 Z2093 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4070⟩,⟨Z1197,Z2332,Z3341,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2372,Z3500⟩,⟨Z463,(R u78 Z1545 78),Z2630,Z3715⟩,⟨(R u15 Z730 15),(R u101 Z1936 101),Z2906,Z3895⟩,⟨(R u21 Z1046 21),Z2167,Z3168,Z4122⟩⟩,⟨⟨(R u1 Z99 1),(R u92 (R u91 Z1375 91) 92),(R u63 (R u15 Z2398 15) 63),Z3546⟩,⟨Z500,Z1614,(R Z2698 u100 100),Z3764⟩,⟨Z794,(R u101 Z1985 101),(R u121 Z2933 121),Z3929⟩,⟨(R u85 Z1106 85),Z2222,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4151⟩⟩,⟨⟨Z158,(R u21 Z1449 21),Z2465,Z3616⟩,⟨(R u91 Z554 91),Z1758,Z2793,Z3821⟩,⟨Z899,Z2046,(R u121 Z2979 121),Z4035⟩,⟨(R u85 Z1167 85),(R u37 Z2284 37),Z3318,(R u85 Z1167 85)⟩⟩,⟨⟨Z375,Z1511,(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨Z613,(R u37 Z1875 37),Z2839,Z3863⟩,⟨(R u91 Z971 91),(R u121 Z2106 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4076⟩,⟨Z1205,Z2343,Z3412,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1218,Z2358,Z3436⟩,⟨Z405,(R Z1524 u14 14),Z2586,Z3670⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1895 101),Z2869,Z3874⟩,⟨Z990,Z2135,Z3105,(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z66 65),Z1305,Z2383,Z3509⟩,⟨Z479,(R u63 Z1557 63),Z2644,Z3735⟩,⟨(R u15 Z743 15),Z1957,Z2911,Z3907⟩,⟨(R u85 Z1066 85),(R (R Z2191 u44 44) u59 59),(R (R Z3184 u58 58) u64 64),Z4130⟩⟩,⟨⟨(R u65 Z115 65),(R u92 (R u91 Z1424 91) 92),Z2413,Z3566⟩,⟨Z509,(R u92 Z1643 92),Z2766,Z3780⟩,⟨(R u78 Z816 78),(R u101 Z1998 101),(R u121 Z2940 121),Z3936⟩,⟨(R u85 Z1112 85),Z2256,Z3303,(R u85 Z1112 85)⟩⟩,⟨⟨Z179,(R u85 Z1481 85),Z2483,Z3632⟩,⟨Z567,Z1782,(R Z2802 u117 117),Z3829⟩,⟨Z927,Z2064,(R u121 Z3028 121),Z4043⟩,⟨Z1187,(R u101 Z2313 101),Z3325,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1228,(R u78 Z2365 78),Z3447⟩,⟨(R u1 Z421 1),Z1533,Z2592,Z3694⟩,⟨(R u78 Z718 78),(R u37 Z1908 37),(R (R Z2884 u52 52) u64 64),Z3879⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),(R u63 (R u57 Z3117 57) 63),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1314 u28 28) u58 58),(R u63 Z2388 63),Z3517⟩,⟨(R u78 Z486 78),(R u63 (R u15 Z1569 15) 63),Z2675,Z3747⟩,⟨(R u15 Z748 15),(R u37 Z1961 37),(R u57 Z2926 57),Z3911⟩,⟨(R u21 Z1078 21),Z2198,Z3205,Z4137⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R u91 Z1428 91) 92),Z2437,Z3596⟩,⟨(R u15 Z517 15),Z1712,Z2771,Z3792⟩,⟨Z820,Z2019,(R u121 Z2944 121),Z4019⟩,⟨(R u21 Z1133 21),Z2265,Z3307,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1490 85),Z2487,Z3639⟩,⟨(R (R Z589 u28 28) u44 44),Z1808,(R u63 Z2814 63),Z3835⟩,⟨(R Z932 u81 81),(R u57 Z2076 57),(R u121 (R u91 Z3041 91) 121),(R (R Z4067 u36 36) u100 100)⟩,⟨Z1193,Z2325,Z3333,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2369,Z3488⟩,⟨Z455,Z1541,(R (R Z2615 u52 52) u59 59),Z3710⟩,⟨(R u78 Z722 78),(R u101 Z1932 101),Z2889,Z3883⟩,⟨(R u92 Z1017 92),Z2164,(R u121 Z3150 121),Z4117⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u91 Z1369 91) 92),(R u63 (R u15 Z2392 15) 63),Z3524⟩,⟨Z495,Z1606,Z2688,Z3760⟩,⟨(R u15 Z784 15),(R u37 Z1972 37),(R u121 Z2930 121),Z3923⟩,⟨(R u21 Z1085 21),Z2219,Z3209,Z4145⟩⟩,⟨⟨Z149,(R u92 Z1439 92),(R (R Z2458 u44 44) u64 64),Z3613⟩,⟨(R u15 Z530 15),(R (R Z1735 u33 33) u36 36),Z2790,Z3817⟩,⟨Z896,(R Z2033 u36 36),(R u121 Z2975 121),Z4025⟩,⟨(R u85 Z1156 85),(R Z2274 u100 100),(R Z3314 u127 127),(R u85 Z1156 85)⟩⟩,⟨⟨Z332,Z1501,Z2541,Z3645⟩,⟨(R u92 Z603 92),(R (R Z1813 u97 97) u100 100),(R u63 Z2826 63),Z3860⟩,⟨(R (R Z957 u17 17) u27 27),(R u121 Z2096 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4071⟩,⟨Z1199,Z2335,Z3351,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 (R u91 Z1274 91) 121),(R u78 Z2373 78),Z3501⟩,⟨Z469,(R u78 Z1546 78),Z2636,Z3716⟩,⟨(R u15 Z731 15),(R u101 Z1937 101),Z2907,Z3900⟩,⟨(R u21 Z1050 21),Z2168,Z3178,Z4124⟩⟩,⟨⟨(R u1 Z101 1),(R u91 Z1393 91),(R u63 Z2399 63),Z3548⟩,⟨Z501,(R (R Z1628 u28 28) u64 64),(R Z2699 u100 100),Z3774⟩,⟨Z795,(R u101 Z1986 101),(R u121 Z2935 121),Z3930⟩,⟨(R u85 Z1107 85),Z2250,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4152⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1456 21),Z2471,Z3617⟩,⟨(R u91 Z558 91),(R (R Z1760 u97 97) u100 100),Z2794,Z3823⟩,⟨Z901,Z2051,(R u121 Z2980 121),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u85 Z1168 85),(R u37 Z2291 37),Z3319,(R u85 Z1168 85)⟩⟩,⟨⟨Z400,Z1513,(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨(R (R Z643 u5 5) u14 14),(R u37 Z1879 37),Z2851,Z3864⟩,⟨(R u91 Z980 91),(R u121 Z2109 121),(R u92 Z3088 92),Z4077⟩,⟨Z1206,Z2346,Z3417,Z1206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,(R u78 Z2359 78),Z3437⟩,⟨(R u1 Z408 1),(R Z1525 u14 14),Z2588,Z3680⟩,⟨(R u78 Z700 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2875,Z3875⟩,⟨Z992,(R (R Z2138 u44 44) u58 58),(R u63 (R u57 Z3106 57) 63),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1310 u28 28) u58 58),(R u63 Z2385 63),Z3510⟩,⟨(R Z480 u14 14),(R u15 Z1561 15),Z2645,Z3742⟩,⟨(R u15 Z745 15),Z1958,(R u57 Z2923 57),Z3908⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2193 u44 44) u59 59),Z3186,Z4131⟩⟩,⟨⟨(R u65 Z116 65),(R u92 (R u91 Z1425 91) 92),(R (R Z2432 u79 79) u127 127),Z3568⟩,⟨Z512,(R u92 Z1644 92),Z2767,Z3783⟩,⟨(R u78 Z817 78),(R u101 Z1999 101),(R u121 Z2941 121),Z3937⟩,⟨Z1129,Z2259,Z3304,Z1129⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1482 85),Z2484,Z3633⟩,⟨Z576,Z1785,(R Z2803 u117 117),Z3830⟩,⟨Z929,(R u57 Z2067 57),(R u121 (R u91 Z3029 91) 121),Z4046⟩,⟨Z1189,(R u101 Z2316 101),Z3327,Z1189⟩⟩⟩,⟨⟨⟨Z35,Z1230,Z2366,Z3449⟩,⟨(R u65 Z434 65),(R u78 Z1536 78),Z2594,Z3697⟩,⟨(R u78 Z719 78),(R u37 Z1910 37),(R (R Z2885 u52 52) u64 64),Z3880⟩,⟨(R (R Z1013 u28 28) u52 52),Z2144,(R u63 (R u57 Z3118 57) 63),Z4114⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1325 92),(R u15 Z2389 15),Z3519⟩,⟨Z489,(R u63 (R u15 Z1573 15) 63),Z2677,Z3756⟩,⟨Z777,(R u37 Z1969 37),(R u57 Z2927 57),Z3914⟩,⟨(R u21 Z1080 21),Z2214,Z3206,Z4138⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u91 Z1429 91) 92),Z2439,Z3598⟩,⟨(R u15 Z519 15),Z1729,(R Z2776 u53 53),Z3810⟩,⟨Z822,Z2020,(R u121 Z2945 121),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u21 Z1140 21),Z2268,Z3308,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1493 85),(R u57 Z2490 57),Z3641⟩,⟨(R (R Z590 u28 28) u44 44),Z1809,(R u63 Z2815 63),Z3854⟩,⟨Z936,(R u57 Z2080 57),Z3052,Z4068⟩,⟨Z1195,Z2329,Z3337,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1256 u17 17) u27 27),(R u78 Z2370 78),Z3491⟩,⟨Z459,(R u78 Z1542 78),(R (R Z2616 u52 52) u59 59),Z3712⟩,⟨(R u78 Z723 78),(R u101 Z1933 101),Z2897,Z3885⟩,⟨Z1038,Z2165,(R (R Z3155 u117 117) u127 127),Z4120⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u91 Z1370 91) 92),(R u63 Z2394 63),Z3525⟩,⟨(R u78 Z496 78),Z1608,Z2691,Z3762⟩,⟨(R u15 Z785 15),(R u37 Z1974 37),(R u121 Z2931 121),Z3925⟩,⟨(R u85 Z1103 85),Z2220,Z3210,Z4146⟩⟩,⟨⟨Z152,(R u92 Z1440 92),(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨Z547,Z1755,Z2791,Z3818⟩,⟨Z897,(R Z2034 u36 36),(R u121 Z2977 121),Z4027⟩,⟨(R u85 Z1157 85),(R u37 Z2278 37),(R Z3315 u127 127),(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1504,Z2548,Z3649⟩,⟨(R u92 Z605 92),(R (R Z1814 u97 97) u100 100),(R Z2829 u53 53),Z3861⟩,⟨(R (R Z962 u17 17) u27 27),(R u121 Z2100 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4072⟩,⟨Z1200,Z2340,Z3376,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1277 91) 121),(R u78 Z2374 78),Z3505⟩,⟨Z473,Z1548,Z2639,Z3719⟩,⟨(R u15 Z736 15),(R u101 Z1938 101),Z2908,Z3901⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2169,(R (R Z3179 u58 58) u64 64),Z4125⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u91 Z1421 91) 92),(R u63 (R u15 Z2401 15) 63),Z3557⟩,⟨(R u78 Z503 78),(R (R Z1629 u28 28) u64 64),Z2753,Z3775⟩,⟨Z796,(R u101 Z1987 101),(R u121 Z2937 121),Z3931⟩,⟨(R u85 Z1108 85),Z2252,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4162⟩⟩,⟨⟨Z172,(R u21 Z1458 21),Z2474,Z3618⟩,⟨(R Z560 u79 79),(R (R Z1761 u97 97) u100 100),Z2795,Z3825⟩,⟨Z903,Z2052,(R u121 Z2981 121),Z4039⟩,⟨(R u85 Z1170 85),Z2299,Z3321,(R u85 Z1170 85)⟩⟩,⟨⟨Z401,Z1515,(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨(R u78 Z650 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2856 u117 117) u127 127),Z3866⟩,⟨Z981,(R Z2112 u97 97),(R u92 Z3097 92),(R (R Z4103 u36 36) u100 100)⟩,⟨Z1214,(R Z2353 u14 14),Z3432,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
