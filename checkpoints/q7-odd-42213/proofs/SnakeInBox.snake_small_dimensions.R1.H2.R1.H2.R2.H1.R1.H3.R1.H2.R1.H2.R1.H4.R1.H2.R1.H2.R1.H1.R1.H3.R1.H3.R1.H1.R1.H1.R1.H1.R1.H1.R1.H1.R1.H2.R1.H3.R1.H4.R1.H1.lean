import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066027552796) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 98531217821735768159698950) (lf 9076870068535266394310)) (node (node (lf 92918464454789) (lf 126455917625396) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 13758931085) (lf 1007667)) (node (node (lf 10537312403) (lf 126459138850916) (lf 10537312403) (lf 10537312403)) (lf 134702322458773) (lf 9003002018649834406036) (lf 3326217)) (node (lf 34636831121435) (lf 34638307647519) (lf 69825498701911) (lf 3342661))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (lf 2066251531580122365960) (lf 468414498119122952) (lf 66527500509225)) (node (node (lf 112711552966797) (lf 12214845494) (lf 112711552966797) (lf 112711552966797)) (lf 11745419407) (lf 14027448519) (lf 1859763)) (node (lf 7822230220957683957892) (lf 279253966913847318) (lf 999917878962176198) (lf 3293467)) (node (lf 53328528777233) (lf 1564861) (lf 122609976598687) (lf 3227987))) (node (node (node (lf 1105927) (lf 13422362659) (lf 1105927) (lf 1105927)) (lf 1044931881915957412) (lf 8560226109437932765320) (lf 1941739)) (node (node (lf 2951695233922430500872) (lf 1032259) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686289) (lf 53331750363153) (lf 16846119099)) (node (lf 14496727176) (lf 4228341787) (lf 14832853203) (lf 3260711)) (node (lf 55528894341157) (lf 42336097181701) (lf 1053968771944571074) (lf 3260781))) (node (node (node (lf 891803995215036551) (lf 117659019165736) (lf 891803995215036551) (lf 891803995215036551)) (lf 128655344124076) (lf 1794243) (lf 69826438094895)) (node (node (lf 3422740499) (lf 15772319828) (lf 3422740499) (lf 3422740499)) (lf 12550856883) (lf 102157552558725185994768402) (lf 69827176546366)) (node (lf 1286173) (lf 4094074925) (lf 6241820749) (lf 3178813)) (node (lf 1026919682362613892) (lf 117111747289221) (lf 9003056068993060733092) (lf 100065222246416)))) (node (node (node (node (lf 286727) (lf 117658213859356) (lf 286727) (lf 286727)) (lf 100617059360903) (lf 118210990497927) (lf 9076870068535266164902)) (node (node (lf 13490069641) (lf 12080627764) (lf 13490069641) (lf 13490069641)) (lf 3288719399) (lf 8707854109071898083468) (lf 67076786634802)) (node (node (lf 117108525670547) (lf 15301853284) (lf 117108525670547) (lf 117108525670547)) (lf 1098977826827436180) (lf 1761367) (lf 3178773)) (node (lf 34636696870935) (lf 11732412989545260630046) (lf 69825498701855) (lf 3260743))) (node (node (node (lf 4630683653) (lf 10603986974) (lf 4630683653) (lf 4630683653)) (lf 3837174995301750325256) (lf 128106595147973) (lf 15638257865)) (node (node (lf 87420906365063) (lf 14228676692) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 14966972615) (lf 16443547829)) (node (lf 30238650327047) (lf 135252212596902) (lf 1108007568553951430) (lf 3244321)) (node (lf 303139) (lf 1597507) (lf 53332690051105) (lf 3211615))) (node (node (node (lf 1543626759) (lf 15301640227) (lf 1543626759) (lf 1543626759)) (lf 385069) (lf 647245) (lf 1941613)) (node (node (lf 114908697059465) (lf 13422559304) (lf 114908697059465) (lf 114908697059465)) (lf 1450153) (lf 14027448465) (lf 8255152189)) (node (lf 10404369013426366930962) (lf 12685107355) (lf 14967070875) (lf 3195179)) (node (lf 88255274414894044026257412) (lf 55531042086981) (lf 55531981545509) (lf 3211631))) (node (node (node (lf 40134925950983) (lf 11275165736) (lf 40134925950983) (lf 40134925950983)) (lf 7315267629) (lf 5436448837) (lf 16040911055)) (node (node (lf 12013756563) (lf 125358687682646) (lf 12013756563) (lf 12013756563)) (lf 33538661834789) (lf 14698602707) (lf 3187075)) (node (lf 33537319477269) (lf 12685107381) (lf 105180088500219139439820828) (lf 3326269)) (node (lf 25841275035655) (lf 8412634141899923931268) (lf 61029942616135) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 1035923583082487942) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154436111) (lf 7449747535) (lf 2007251)) (node (node (lf 14295474325) (lf 15436071014) (lf 14295474325) (lf 14295474325)) (lf 31339772796951) (lf 52232641372183) (lf 3326229)) (node (lf 122606218076303) (lf 12819325111) (lf 69825364418639) (lf 3195211))) (node (node (node (lf 11074084997) (lf 15771877406) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 128107668906183) (lf 15638241449)) (node (node (lf 113811198828687) (lf 1597536) (lf 113811198828687) (lf 113811198828687)) (lf 26941055115281) (lf 14966972559) (lf 16577781943)) (node (lf 10256632915856606773254) (lf 66524279136309) (lf 14564368585) (lf 3178789)) (node (lf 1351717) (lf 811075) (lf 436900847076114464) (lf 3342687))) (node (node (node (lf 4764917767) (lf 983075) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 12175328519692063703106) (lf 13429720636300764741676)) (node (node (lf 936845489248256136) (lf 15772221512) (lf 936845489248256136) (lf 936845489248256136)) (lf 3959857203) (lf 941365585509941392) (lf 8188035132)) (node (lf 120407194837147) (lf 12550824091) (lf 6510321755) (lf 3326251)) (node (lf 125906229469349) (lf 97926681115943859833552900) (lf 486445941139456068) (lf 3342703))) (node (node (node (lf 9740061023700435124228) (lf 100067638165556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315365933) (lf 7315497029) (lf 1958121)) (node (node (lf 46731190509587) (lf 14362280022) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 46734814781461) (lf 3260675)) (node (lf 103914386186381) (lf 12685058205) (lf 121510666338460) (lf 3277119)) (node (lf 56627600613383) (lf 56630151028807) (lf 61029808136231) (lf 9664552976)))) (node (node (node (node (lf 1597587) (lf 10603487262) (lf 1597587) (lf 1597587)) (lf 57727112241189) (lf 44535120453701) (lf 57731273269289)) (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 4058562945784431820814) (lf 7449862223) (lf 2023635)) (node (node (lf 99516339626117) (lf 1925246) (lf 99516339626117) (lf 99516339626117)) (lf 34638307581975) (lf 51682885550102) (lf 3293463)) (node (lf 999903581552459918) (lf 12819226783) (lf 105784551419033653416149022) (lf 3178833))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 97318121808009) (lf 119310502109321) (lf 893035)) (node (node (lf 26940249612297) (lf 1597547) (lf 26940249612297) (lf 26940249612297)) (lf 11879702673) (lf 53331750412361) (lf 1007707)) (node (lf 14496727176) (lf 4228358203) (lf 6376087635) (lf 3309861)) (node (lf 29139809902597) (lf 1859779) (lf 1859683) (lf 3309923))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 1925325) (lf 1067481769849749676)) (node (node (lf 1812111379) (lf 14227865684) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 5704933395) (lf 69827243663423)) (node (lf 120407194820755) (lf 33539064504349) (lf 6510321749) (lf 3260721)) (node (lf 125905692565637) (lf 125908377215173) (lf 128108474179749) (lf 85771570872336))) (node (node (node (lf 11342520455) (lf 116560312827956) (lf 11342520455) (lf 11342520455)) (lf 12684992677) (lf 14027432133) (lf 1908913)) (node (node (lf 46732801187861) (lf 876640) (lf 46732801187861) (lf 46732801187861)) (lf 270245118056103956) (lf 46734747664404) (lf 3350935)) (node (lf 990895282651873428) (lf 1564735) (lf 53332690034775) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 495453140528185382) (lf 86871887822876))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (lf 100616656707719) (lf 118211393167559) (lf 9076870068535266394278)) (node (node (lf 11342520453) (lf 12080472116) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 15906611405) (lf 811091)) (node (node (lf 12147925139) (lf 15301697636) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 9002984002601856041108) (lf 3178765)) (node (lf 34636831121431) (lf 69823216672815) (lf 53332690001951) (lf 3162439))) (node (node (node (lf 4630585349) (lf 109961766567966) (lf 4630585349) (lf 4630585349)) (lf 3837174995301750325284) (lf 468418346611163144) (lf 15638257893)) (node (node (lf 918828891648401540) (lf 13422362691) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 14966989007) (lf 1728691)) (node (lf 30238650327059) (lf 104465887019174) (lf 1108007568621101266) (lf 3326235)) (node (lf 1297054836638056464) (lf 1564849) (lf 122610177982670) (lf 3277139))) (node (node (node (lf 1543577607) (lf 14227767331) (lf 1543577607) (lf 1543577607)) (lf 1044928033423917192) (lf 8560262138234951729288) (lf 1958123)) (node (node (lf 2951695242168969052172) (lf 1597566) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1450157) (lf 12396576851988690042896) (lf 138004414546106)) (node (lf 32437673631771) (lf 8254906427) (lf 14832853147) (lf 3309863)) (node (lf 55528894275589) (lf 55531042054213) (lf 1876069) (lf 3309933))) (node (node (node (lf 1122313) (lf 11275075624) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 1925339) (lf 13503584176538450182222)) (node (node (lf 10403094675) (lf 14228062292) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 14430150867) (lf 69827176415294)) (node (lf 33537319477275) (lf 4094074909) (lf 51132995575837) (lf 3195197)) (node (lf 1026919682631049348) (lf 125907840311429) (lf 9003074083391570215076) (lf 13087408144)))) (node (node (node (node (lf 286739) (lf 10469769244) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 127007083520135) (lf 9076870067985174806694)) (node (node (lf 110512261177481) (lf 12214362166) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 1695823) (lf 2023669)) (node (node (lf 117110136283283) (lf 15435915366) (lf 117110136283283) (lf 117110136283283)) (lf 9002857884217955877012) (lf 52232641470535) (lf 3227925)) (node (lf 52231030431767) (lf 11732696719070832541726) (lf 69825364451415) (lf 3293511))) (node (node (node (lf 4630814725) (lf 125354929586206) (lf 4630814725) (lf 4630814725)) (lf 3837174995301750308872) (lf 110514274869385) (lf 15638257833)) (node (node (lf 96217938927759) (lf 14362001475) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 16040714439) (lf 16443416757)) (node (lf 47830836371463) (lf 135252682399910) (lf 119311441764553) (lf 3277089)) (node (lf 319523) (lf 565315) (lf 53332689952801) (lf 3277151))) (node (node (node (lf 2617368583) (lf 15435874339) (lf 2617368583) (lf 2617368583)) (lf 368675) (lf 745549) (lf 7315693645)) (node (node (lf 792713258540826760) (lf 125357748158536) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450129) (lf 14027432137) (lf 7315628093)) (node (lf 10404369013426501148690) (lf 16845873339) (lf 16846119067) (lf 3244331)) (node (lf 99517413531813) (lf 55531042021381) (lf 59930430971973) (lf 3244399))) (node (node (node (lf 40133315338245) (lf 15771959336) (lf 40133315338245) (lf 40133315338245)) (lf 4094009381) (lf 6241787981) (lf 16040911023)) (node (node (lf 945853788618653843) (lf 126458199326806) (lf 945853788618653843) (lf 945853788618653843)) (lf 33538661834773) (lf 14430134419) (lf 3195139)) (node (lf 33537050976269) (lf 12685107357) (lf 121510733455517) (lf 3162431)) (node (lf 56628003282983) (lf 8412670172895966150788) (lf 61029808365639) (lf 9664462864)))) (node (node (node (node (lf 1597573) (lf 15771861020) (lf 1597573) (lf 1597573)) (lf 1035927981531652230) (lf 8486430125394151096454) (lf 57731273498665)) (node (node (lf 9887797121271134789636) (lf 117659958689846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449468967) (lf 6375989319) (lf 2007219)) (node (node (lf 12147925125) (lf 983147) (lf 12147925125) (lf 12147925125)) (lf 34638307680295) (lf 51682885648454) (lf 3162391)) (node (lf 104464276209806) (lf 12819325087) (lf 52232641437727) (lf 3244363))) (node (node (node (lf 13221568645) (lf 10604183582) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 119310502125705) (lf 128108474212521)) (node (node (lf 927837190414786694) (lf 15302418532) (lf 927837190414786694) (lf 927837190414786694)) (lf 1369121227842879504) (lf 16040714383) (lf 16577650871)) (node (lf 10256777031044682629126) (lf 66524279136297) (lf 119311374647496) (lf 3195173)) (node (lf 29140078370853) (lf 1614019) (lf 53332622934048) (lf 3162467))) (node (node (node (lf 4765048839) (lf 1032227) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 1695949) (lf 15906676941)) (node (node (lf 936845489248239752) (lf 13422755912) (lf 936845489248239752) (lf 936845489248239752)) (lf 3557187603) (lf 1728595) (lf 67077457805372)) (node (lf 102814874558611) (lf 16845856923) (lf 6241869909) (lf 3178801)) (node (lf 125905424130181) (lf 117111747322053) (lf 486445941139456036) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 12080144436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686309) (lf 5167947789) (lf 1958065)) (node (node (lf 46732801122323) (lf 14362329174) (lf 46732801122323) (lf 46732801122323)) (lf 270246767524986916) (lf 51132995510293) (lf 3293443)) (node (lf 103914386137229) (lf 12684992669) (lf 121510666272924) (lf 3309887)) (node (lf 56628540203047) (lf 56630687899719) (lf 495453140528414790) (lf 15771762704)))) (node (node (node (node (lf 106662426886276) (lf 92369580261406) (lf 106662426886276) (lf 106662426886276)) (lf 26940786663433) (lf 40136939708425) (lf 66527500738633)) (node (node (lf 112710479126669) (lf 12214689846) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 6375989263) (lf 2023603)) (node (node (lf 117108525670533) (lf 1032312) (lf 117108525670533) (lf 117108525670533)) (lf 279253966913945638) (lf 119311441748167) (lf 3326231)) (node (lf 122058542669966) (lf 105015911309471) (lf 105785658228184424664121374) (lf 3211601))) (node (node (node (lf 11074183301) (lf 12214255651) (lf 11074183301) (lf 11074183301)) (lf 128104984289445) (lf 128107668906121) (lf 909419)) (node (node (lf 44533509529617) (lf 1925315) (lf 44533509529617) (lf 44533509529617)) (lf 1450159) (lf 53331750412305) (lf 1007675)) (node (lf 1769620) (lf 4094124083) (lf 8255168603) (lf 3326245)) (node (lf 55528894308389) (lf 1613893) (lf 6913040483) (lf 3342691))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 1695939) (lf 1957999)) (node (node (lf 3422724115) (lf 125358553464916) (lf 3422724115) (lf 3422724115)) (lf 12282405043) (lf 6107619411) (lf 69827243532351)) (node (lf 981886983952629915) (lf 4094124085) (lf 53332555767837) (lf 3309873)) (node (lf 125906229436549) (lf 117111478853765) (lf 9003074085041039229124) (lf 86871082516496))) (node (node (node (lf 13490004103) (lf 117659824472116) (lf 13490004103) (lf 13490004103)) (lf 11611185293) (lf 14832771277) (lf 1071986469257216176)) (node (node (lf 46732801122309) (lf 1925216) (lf 46732801122309) (lf 46732801122309)) (lf 270246767524872212) (lf 50583239688212) (lf 3178761)) (node (lf 990895282651873420) (lf 34638576148511) (lf 69825498701915) (lf 3195205)) (node (lf 88859811120685952352403462) (lf 56630687883271) (lf 128108608413863) (lf 10469269532))))) (node (node (node (node (node (lf 286725) (lf 109961632350236) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 127007486189767) (lf 8781695141208057757862)) (node (node (lf 13490004101) (lf 15772057652) (lf 13490004101) (lf 13490004101)) (lf 8707709976289488437388) (lf 14832738445) (lf 811059)) (node (node (lf 14295408787) (lf 15772450916) (lf 14295408787) (lf 14295408787)) (lf 1098981675319574692) (lf 9003002017000365523092) (lf 3244301)) (node (lf 52229017165847) (lf 69823216672799) (lf 69825498701903) (lf 3211591))) (node (node (node (lf 1409392645) (lf 116558836432926) (lf 1409392645) (lf 1409392645)) (lf 3837138962656239321096) (lf 468418346611146760) (lf 128108608659657)) (node (node (lf 918828892453707908) (lf 13423370312) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 16040730831) (lf 9224480056518695862450)) (node (lf 47830836371475) (lf 1107989974220161190) (lf 1108004270019068102) (lf 3178785)) (node (lf 1297089471455674396) (lf 1548465) (lf 122610177917086) (lf 3293523))) (node (node (node (lf 2617319431) (lf 14362001443) (lf 2617319431) (lf 2617319431)) (lf 1044931881915957384) (lf 8560262142083443769480) (lf 1925347)) (node (node (lf 114908697059469) (lf 116561655005256) (lf 114908697059469) (lf 114908697059469)) (lf 11879686289) (lf 12396644407632502292496) (lf 8255283293)) (node (lf 10404224882845128286226) (lf 4501284810151336230938) (lf 14967070931) (lf 3326247)) (node (lf 88253503491431971867082756) (lf 46734143692805) (lf 59930162520133) (lf 3342701))) (node (node (node (lf 22541129293831) (lf 125355600674856) (lf 22541129293831) (lf 22541129293831)) (lf 3288703013) (lf 1053962173398220994) (lf 13503516619794991923246)) (node (node (lf 12013707411) (lf 14228111444) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 14698586323) (lf 69826371108926)) (node (lf 33537051025429) (lf 4094009373) (lf 6241820701) (lf 3244349)) (node (lf 1368103) (lf 125908377182341) (lf 9003074085041038983332) (lf 109960827043856)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 127008023109831) (lf 1908841)) (node (node (lf 13490266249) (lf 13087719478) (lf 13490266249) (lf 13490266249)) (lf 7449485359) (lf 5436465223) (lf 2056437)) (node (node (lf 10537312389) (lf 15772467302) (lf 10537312389) (lf 10537312389)) (lf 1098981675319459988) (lf 52232641470487) (lf 3277077)) (node (lf 52231030431759) (lf 11732696719070832476190) (lf 52232909938719) (lf 3342663))) (node (node (node (lf 9463472261) (lf 126454441230366) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 128107132035271) (lf 128108608430249)) (node (node (lf 113810124972175) (lf 14362894422) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 13893165199) (lf 134705476960436)) (node (lf 47832447049751) (lf 1107989974220161190) (lf 14564384981) (lf 3293473)) (node (lf 417827) (lf 581699) (lf 53332555735073) (lf 3293535))) (node (node (node (lf 4764852231) (lf 876579) (lf 4764852231) (lf 4764852231)) (lf 483373) (lf 745551) (lf 7315693613)) (node (node (lf 936828446616682632) (lf 126457259802696) (lf 936828446616682632) (lf 936828446616682632)) (lf 1466419) (lf 14027432081) (lf 8188166236)) (node (lf 87421711769747) (lf 12819325083) (lf 1810525) (lf 3260715)) (node (lf 125905692598437) (lf 97926090784102505085681668) (lf 59930430971941) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 11275272232) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 7315529805) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 14698569875) (lf 3227907)) (node (lf 3394471143134332141580) (lf 103916399665309) (lf 121510330736797) (lf 3211583)) (node (lf 30239321546759) (lf 1630279) (lf 61029808365607) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 10469965852) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 8486466157489704943750) (lf 66527500755017)) (node (node (lf 86321394720901) (lf 12214599734) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 7449731143) (lf 2056439)) (node (node (lf 14295408773) (lf 1925240) (lf 14295408773) (lf 14295408773)) (lf 34638307680279) (lf 51682885648406) (lf 3211543)) (node (lf 122056462254222) (lf 12819292335) (lf 69825364418591) (lf 3293515))) (node (node (node (lf 10000375941) (lf 10604232734) (lf 10000375941) (lf 10000375941)) (lf 128104984289447) (lf 128107132035269) (lf 15638012073)) (node (node (lf 927837191354310790) (lf 15436636262) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702697) (lf 8781650092566125265038) (lf 2056315)) (node (lf 14563844233) (lf 66524279119913) (lf 1794139) (lf 3227941)) (node (lf 24741763391493) (lf 1630403) (lf 53332622835744) (lf 3195235))) (node (node (node (lf 9597689991) (lf 98967321215016) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 1679555) (lf 15906676909)) (node (node (lf 1204243) (lf 13422805064) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 5839167571) (lf 7248511036)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 6241869853) (lf 3211569)) (node (lf 99517413499013) (lf 125907840344261) (lf 468429893160960036) (lf 3187075))) (node (node (node (lf 9731907719) (lf 13087703092) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 7315628109) (lf 1941681)) (node (node (lf 29139004465157) (lf 15301640288) (lf 29139004465157) (lf 29139004465157)) (lf 270246767524986900) (lf 50583239802948) (lf 3318163)) (node (lf 846763051944411276) (lf 103915996946589) (lf 121510263619740) (lf 3326271)) (node (lf 56628540137479) (lf 47833655336967) (lf 495453140528414758) (lf 9664659472)))) (node (node (node (node (lf 1089541) (lf 98966650126366) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 44535120437257) (lf 66527500738601)) (node (node (lf 95118293049477) (lf 15772074038) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 7449731087) (lf 2056371)) (node (lf 117110136348821) (lf 279253966913945622) (lf 122610110881991) (lf 3162395)) (node (lf 53328528793629) (lf 105015642808479) (lf 105785658223678075989245982) (lf 3293521))) (node (node (node (lf 13221666949) (lf 548899) (lf 13221666949) (lf 13221666949)) (lf 128104447385737) (lf 8560262142083443769540) (lf 876643)) (node (node (lf 1771031555610981269512) (lf 983107) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11879702673) (lf 53331750395977) (lf 8523833435)) (node (lf 14496727176) (lf 4094124059) (lf 4501428942933745877018) (lf 3211559)) (node (lf 55528088969221) (lf 46734412161093) (lf 106993846205060452603936802) (lf 3178861))) (node (node (node (lf 13355835527) (lf 109962437656616) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 1794255) (lf 69826438291535)) (node (node (lf 5570207763) (lf 126458065109076) (lf 5570207763) (lf 5570207763)) (lf 12550840499) (lf 5839151123) (lf 69826438225983)) (node (lf 981886983818403986) (lf 4094124061) (lf 6510321741) (lf 3309875)) (node (lf 810742502202318980) (lf 125907571875973) (lf 9003074085041039229092) (lf 92368640737296))) (node (node (node (lf 110512261111943) (lf 12080382004) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 14832738501) (lf 1007715)) (node (node (lf 10182836931262867980292) (lf 983136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996995749) (lf 9003002018649834406084) (lf 3211529)) (node (lf 990895282651824268) (lf 69823216705591) (lf 53332690034719) (lf 3227973)) (node (lf 100617059377319) (lf 98530627489893313900199942) (lf 131407143297191) (lf 92369446043676))))) (node (node (node (node (node (lf 155655) (lf 116558702215196) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 127008023060679) (lf 9076843046387410583718)) (node (node (lf 11342585993) (lf 12080578612) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 15906480269) (lf 679987)) (node (node (lf 99516339626131) (lf 15301804132) (lf 99516339626131) (lf 99516339626131)) (lf 1098981675319574676) (lf 9003002018649834291348) (lf 3326221)) (node (lf 52231030448159) (lf 69823216607263) (lf 53332689936415) (lf 3227975))) (node (node (node (lf 2483200005) (lf 117658348077086) (lf 2483200005) (lf 2483200005)) (lf 3837174991453258285064) (lf 114912455614661) (lf 128108608659625)) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (lf 16040583343) (lf 14027448463) (lf 16443547861)) (node (lf 47832446984211) (lf 135252682399922) (lf 1108007568621101254) (lf 3211553)) (node (lf 1297089471455658000) (lf 12752224432) (lf 53332690051153) (lf 3342685))) (node (node (node (lf 4764803079) (lf 786467) (lf 4764803079) (lf 4764803079)) (lf 1044931881915941000) (lf 8560262142083443753096) (lf 2056427)) (node (node (lf 97316511015049) (lf 117661166649416) (lf 97316511015049) (lf 97316511015049)) (lf 11879653521) (lf 14027448521) (lf 8255283261)) (node (lf 10404368998033204142098) (lf 12819341499) (lf 16846151899) (lf 3162411)) (node (lf 88255274378863047984037892) (lf 55530236715013) (lf 59930162520101) (lf 3162479))) (node (node (node (lf 40133315338247) (lf 126455112319016) (lf 40133315338247) (lf 40133315338247)) (lf 4094042157) (lf 1679437) (lf 13503584176538449985582)) (node (node (lf 14161191059) (lf 14362083414) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 14295916691) (lf 3162371)) (node (lf 51129237069845) (lf 11658617006051033448476) (lf 6241755165) (lf 3309885)) (node (lf 30239724216359) (lf 7822338331541218279556) (lf 1892455) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 819750800968704134) (lf 127008023044231) (lf 66527500755045)) (node (node (lf 7379454313395251101828) (lf 109963377180726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 6376005711) (lf 2007267)) (node (node (lf 12147990677) (lf 15436021862) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 47834326425623) (lf 3293461)) (node (lf 2287540397372235497486) (lf 11732696719070564040734) (lf 69825364451359) (lf 3162443))) (node (node (node (lf 10000343173) (lf 10604077086) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 114912455614601) (lf 15638241481)) (node (node (lf 96217938911367) (lf 786499) (lf 96217938911367) (lf 96217938911367)) (lf 26941189333009) (lf 16040845519) (lf 16577781975)) (node (lf 47832446984199) (lf 31339772813353) (lf 14564384969) (lf 3326241)) (node (lf 811043) (lf 680003) (lf 53332622934096) (lf 3318163))) (node (node (node (lf 2617434119) (lf 1925155) (lf 2617434119) (lf 2617434119)) (lf 385059) (lf 876635) (lf 7315497005)) (node (node (lf 936845489248256140) (lf 13422649416) (lf 936845489248256140) (lf 936845489248256140)) (lf 3691421747) (lf 14027399313) (lf 8188166204)) (node (lf 102815008792731) (lf 16845889723) (lf 53332555817045) (lf 3309867)) (node (lf 99517145063557) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 11275321384) (lf 40134926016521) (lf 40134926016521)) (lf 4094009357) (lf 6241755205) (lf 16040960209)) (node (node (lf 29139004465171) (lf 15772336214) (lf 29139004465171) (lf 29139004465171)) (lf 33538930286613) (lf 1744981) (lf 3252619)) (node (lf 103914386186389) (lf 12685058221) (lf 121510666338508) (lf 3244351)) (node (lf 56628540153895) (lf 47834058006599) (lf 56631493189671) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 10470015004) (lf 1597575) (lf 1597575)) (lf 22542605918217) (lf 1646665) (lf 66527500754985)) (node (node (lf 95117487743109) (lf 125356540198966) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 5302181903) (lf 2023651)) (node (node (lf 14295670933) (lf 1032299) (lf 14295670933) (lf 14295670933)) (lf 30239992635415) (lf 47834259308566) (lf 3277079)) (node (lf 122058542669978) (lf 12819292319) (lf 69825364353055) (lf 3342667))) (node (node (node (lf 11074117765) (lf 11274616867) (lf 11074117765) (lf 11074117765)) (lf 128104447402121) (lf 114912455598217) (lf 1925227)) (node (node (lf 1187857) (lf 1925187) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 1712209) (lf 1040507)) (node (lf 1212552) (lf 1531963) (lf 6376104027) (lf 3260709)) (node (lf 55528357437477) (lf 1728707) (lf 53332488618016) (lf 3228003))) (node (node (node (lf 11208302727) (lf 100066832859176) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 1794253) (lf 15906480301)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 6107603027) (lf 69827243663455)) (node (lf 102815008776339) (lf 1548349) (lf 53332555767885) (lf 3244337)) (node (lf 125906229502117) (lf 112713432342661) (lf 486445941139210276) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 109963242962996) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 7315496973) (lf 1908945)) (node (node (lf 46731190509573) (lf 15435874400) (lf 46731190509573) (lf 46731190509573)) (lf 252230719546621972) (lf 50583239802900) (lf 3326211)) (node (lf 990878240020267148) (lf 851282596235411612) (lf 1826911) (lf 3350935)) (node (lf 88858040197222780681601030) (lf 56629748359175) (lf 468430992672604198) (lf 9664708624)))) (node (node (node (node (lf 1409359877) (lf 100066161770526) (lf 1409359877) (lf 1409359877)) (lf 57727112224777) (lf 468418346611163204) (lf 57731139051561)) (node (node (lf 112710479093893) (lf 12214796342) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 4058707078566841466894) (lf 1859795)) (node (lf 117110136283269) (lf 252231819058266134) (lf 9076798002144061571270) (lf 3277083)) (node (lf 53328528793617) (lf 860289795624386718) (lf 122610245099679) (lf 3342673))) (node (node (node (lf 13221798021) (lf 1597475) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 7969930299079227113608) (lf 1007723)) (node (node (lf 2951623176328392572936) (lf 1597560) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879686313) (lf 53331750395921) (lf 8523833403)) (node (lf 1769608) (lf 4228341811) (lf 14967087323) (lf 3227943)) (node (lf 29140078338053) (lf 55530505183301) (lf 15504023779) (lf 3195245))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 1925327) (lf 69826438291503)) (node (node (lf 1812127763) (lf 14227955796) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 6107586579) (lf 69827176546398)) (node (lf 981886983952621714) (lf 33538661785629) (lf 6510321693) (lf 3326259)) (node (lf 1026915284316102788) (lf 125908377247941) (lf 8707908163813707907236) (lf 98965710602256))) (node (node (node (lf 9731907717) (lf 125356405981236) (lf 9731907717) (lf 9731907717)) (lf 12684992653) (lf 15906480325) (lf 1007699)) (node (node (lf 10182981046450943836164) (lf 1032288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 99517816152213) (lf 8117540287063797563540) (lf 3260681)) (node (lf 1302559) (lf 69823216705567) (lf 53332690001999) (lf 3293509)) (node (lf 96218610196615) (lf 98531217785703672605851654) (lf 135805189808295) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144a48ec3f30a25 0xcaa48fc3f90afe 0xc32191c3230d36 0xc9a181c3030d26) (w 0x73c181430d85b6 0x1adc37141198232 0x1452490c3850657 0x9ec0ba492389aa)) (q (w 0x19fc27a492584f2 0x19fc37149278d9a 0x24ae24080a29253 0x1462496c371060d) (w 0x1624490492f87e6 0x177c34785e49263 0xe0c0f3831a8bbf 0x1cc43a581c704a6))) (q (q (w 0x1b9c37686e90dde 0xaa405945e5801a 0x1a6c35086029267 0x5f41a4815e926b) (w 0x1a1c28a493782ee 0x141c34884fe9273 0x141e167831c89ff 0x135427b493b825a)) (q (w 0x24fe35b86d0927b 0x250626a812d0a2d 0x148629086990a4d 0x140a293c68b060d) (w 0x57208fc11f07b6 0x1d024a1c2e305c2 0xe6413047418f9a 0x16ec2f949458726)))) (q (q (q (w 0x234c29888e2928f 0x21dc29888789293 0x253626a85129297 0x1f024a7c7d70f21) (w 0x14c446c47c18f9a 0x14bc47349519192 0x1a0c2ea49539192 0x255e19882f692ab)) (q (w 0xc9a4acc4070c0d 0x101c292495b8d66 0x257e33f86de92bb 0x241413049618a26) (w 0x14824b1c1cb03a2 0x14c444849658812 0x183c47a4967911e 0x25ae38a813092d3))) (q (q (w 0x25b63ff8117100d 0x9824b7c7150265 0xa4418d4971857e 0xf4c27f4973852a) (w 0x255e167895692eb 0x25de42f811710a9 0x25e6462811710ed 0x239237ac6f50e31)) (q (w 0x1e5238cc889022e 0x94c228874f0f5e 0x25f6101832892f7 0x42c4bfc2df060d) (w 0x125c24e89609303 0x1276204801a892f 0xc9a4b0c1cb0605 0x1be43a8498386f2))))) (q (q (q (q (w 0x138c280475184a6 0x261e1018322930b 0x40409b4989872e 0x263617183269317) (w 0x21e24c7c6850ba9 0x25b64b6810f0222 0x1aac4c8c2db060d 0x110c23c84449327)) (q (w 0x1c6e37c871a932b 0x6a4cbc27304c1 0x14bc47848bf917e 0x7f4191499991a6) (w 0x12761da849c9337 0x1b8a4cec2c9048d 0x1a8c194499f8d7a 0x38c0c949a18d32))) (q (q (w 0x268e34384f881c7 0x9123a7c74f04a5 0x91a4d2c62d040e 0x6a4d3c2bf0396) (w 0x1acc19448219042 0x26ae16482449353 0x157c36849ad8c6a 0x25d62b68974935f)) (q (w 0x5024d8c0890271 0x22409f49b380c6 0xa7c14d83a6936b 0x26de08681408537) (w 0x12a44dcc5490b45 0x1a924ddc19b0326 0xd8c17946c18d82 0x11444a787c8937b)))) (q (q (q (w 0x1bb24e0c665137f 0x343a589c38fa6 0x344e18792938b 0xb3c17949c388a2) (w 0x27263e98792938f 0x144a4e5c67d0ba5 0xb7413049cd8b02 0x27461ab8306939f)) (q (w 0x17524e9c2cf0635 0x1be437b49d58376 0x1be616f80ea8def 0x275e27a86830ba1) (w 0x88a4ecc10712fd 0xb8413049db8376 0x36606c814493bb 0x13da4efc6b70d99))) (q (q (w 0x17524f0c55b01f2 0x13d24f1c1bb0c3e 0x192436649e58786 0x1bbc376800c93cf) (w 0xbdc34384f68ddb 0x27a60a781968ddf 0x1b024f5c3570da1 0xf0c43f46c189d2)) (q (w 0x192433d49ed90ee 0x27c623886cc93df 0x277610589dd064d 0x1a924f9c2db0609) (w 0x9844ee82e1069e 0x80413049f58416 0xf2c1e288ca93ef 0x27164e2825293f3)))))) (q (q (q (q (q (w 0x17824fdc1d713e5 0x1d2c12949fd8776 0x27fe342831a8e97 0x280627b867f0d99) (w 0x9823c9c79308a1 0xdb41304a0386d2 0x19fc368436d86ea 0xc1a503c4f5140b)) (q (w 0x2540be4a0984f2 0x283634086e29417 0x32507c55709e9 0x13da373c6e90dce) (w 0xd5c1d346e98ab6 0x284e2ad85b29423 0x273250ac5770b65 0x156c4004a1789aa))) (q (q (w 0x286e167831e9433 0x287628b8687063d 0x5e250fc3e50bc1 0x2640674a21829a) (w 0x289634086d09447 0x1f5438e4a2785ea 0x28a616080ce8e3b 0x21ba515c0ed0a09)) (q (w 0x28be4308a2d8b02 0x28c627382e30d49 0x424519c14d01d5 0x28de2ad893c946b) (w 0x5e2066c07f0199 0x5340c94a3982a2 0x28f607c82f49477 0x18c2114a3f86c6)))) (q (q (q (w 0x290e0ce85b29483 0x1a92522c4e30a45 0x4da1a8c35306a2 0x253c3d4435380c6) (w 0x291e2ce894f88a2 0x2ca066c0950199 0x2340a04a498542 0x293633f85129497)) (q (w 0x16ca501c36f1405 0x29462af8a4f8342 0x140a529c3bb09fd 0x15943684a5589c6) (w 0xbdc34285d294af 0x296e2b2893c94b3 0x17ca52ec27303bd 0x34252fc5170d06))) (q (q (w 0x159427b4a618156 0x1acc275852494c7 0xf0c4aa84f894cb 0xdac1b9826094cf) (w 0x29a61dd85e286d7 0x295a3bdc7d70ef5 0x77c1824a578d6e 0xca2535c25705ba)) (q (w 0x9ec0be4a6d80be 0x197432f897a94df 0x29ce34185f694e3 0x4fa53ac29f0421) (w 0x29b453a4a7780ae 0x29d62928329064e 0x44c0a080310611 0x29ee2ca892094f3))))) (q (q (q (q (w 0x29f62dd83c313c5 0x17da0a1c1430689 0xfcc28b4a7f8b76 0x2a0e04289b69503) (w 0x248a542c36314ad 0xfb43054a87825a 0xde41954a898cb6 0x4fc017813a9517)) (q (w 0x2a3e1058324951b 0xd52548ca730a2d 0xc41814355829e 0x196c300402f805e) (w 0x2a560a781789527 0x2a5e31086171199 0x227254cc5950655 0x265a54dc9150666))) (q (q (w 0x298c40a4997853a 0x181a54ec0ed021e 0x45c2814a9f80b2 0x2a8e1d28a609543) (w 0x24fa53cca7903bd 0x1a841824aa58a9a 0x3b449e4aa78d1e 0x1aac2718aa09553)) (q (w 0x1bde37b800c9557 0x188c556c6af0c0d 0x1bc2124aaf8b7e 0x2ace10683289563) (w 0x175255ac93f1235 0xf0c27d4ab78b76 0x2aee055819a9573 0x2af635481db0611)))) (q (q (q (w 0xb6c186829f0651 0x2b062dd85f4957f 0xc32547c6b1151d 0x102c2224ac38d62) (w 0x28265048308958b 0xc8c563c2a10335 0xfcc53f4ac9873a 0x140c1ec81de9597)) (q (w 0x16c0654acd8612 0xfb45494acf80ae 0x2b4607c8a629527 0x295a569c5bf0c01) (w 0xcc2814ad586ae 0x1a2c08a814115af 0xe5c1914ad98d32 0x221c199887095b7))) (q (q (w 0xcd4197889e95bb 0x1b8256ecadd15bf 0x27243be4ae18d6e 0x77a4e4c3cf08a2) (w 0x24ca571c03704f6 0xe449544b38966 0x24ce02d8a489257 0x19b2323c6470d85)) (q (w 0xed420a466d8c86 0x104e1da8412882b 0x10422e0c3b90b81 0xecc1f54411876a) (w 0xf9e1d983e687d7 0x19621f4c3b307d1 0x14b455546598c82 0x24b6087892c8d87))))))) (q (q (q (q (q (q (w 0x149a328c6390ca1 0x6ac0fb45278d36 0x7ee0d581fa83ef 0xb620fcc1ab03f1) (w 0xebc27042d9835a 0xf461d583d089c3 0xff21e7c3ab079d 0xeb420043fd875a)) (q (w 0xffe1d683fe8803 0x199a0e2c1a90389 0xeac1e646678c76 0x198e31d8662879b) (w 0x16f2332c63b0cc9 0x6a40e345bd8c7a 0x7260d481c8838f 0x287a4d2c07d1349))) (q (q (w 0x1aac5504a1f8d4e 0x2a863088aca9493 0x125a4eec6b113b9 0x157c52144978b22) (w 0x29c631d8a709557 0x17924fac6b113e9 0x1bcc00645e58352 0x1bae375800c8de7)) (q (w 0x94a006c6f10019 0x1d2412946f18e8e 0x94e3a682528e8f 0xb623a4c75d05b1) (w 0x1e3c22842d98ebe 0x1d763c884508e9b 0x11423afc79508a1 0x1e9427044518f2e)))) (q (q (q (w 0x1e463d084e08f1f 0x16f2270c7a309c1 0x1eec2de47958f6e 0x1e863da85bc8f2f) (w 0x16f23d1c7b90b79 0x1f543b545bd8f66 0x1c4e3ea87128ed7 0x1f1a3c1c7d50f05)) (q (w 0x1f5437847a58faa 0x1d363ea874c8de3 0x1cca2dec7d50b79 0x1f5c3b147338fae) (w 0x1ece3eb87be8ec7 0x1d1a375c7d70dd5 0x1f5c3ae47478fae 0x1e863eb87a08ebb))) (q (q (w 0x1cd2385c7d30e15 0x1f4c39f47358fa6 0x1df63e9877c8e7f 0x1e423c3c7d30f0d) (w 0x1f4c3ca47918fa6 0x1cde3e687368f2b 0x1d6237fc7cd0dfd 0x1f343c447598f9a)) (q (w 0x363e6800c8f13 0x1c3a129c7cd04a5 0x1ebc390470f8f5e 0x1cb63d7872c8e43) (w 0x1e2a3bfc7af0efd 0x1ebc3ce478b8f5e 0x1eb63d787ac8f3b 0x1d7a379c7af0de5))))) (q (q (q (q (w 0x1ebc3c7475f8f5e 0x1dd63bb87748f1f 0x1c8a39dc7770e75 0x1ddc3a247238eee) (w 0x1c063bb87008e8b 0x1da2388c7770e21 0x1ddc38347698eee 0x1cbe3bb872e8e0f)) (q (w 0x6a16cc77705b1 0x116c00d47779176 0xede1db801a88b7 0x6a1d9c3b30035) (w 0x22e400d47af907e 0xea61d4801a8f6b 0x6a1dac3b50035 0x115400d43b98772))) (q (q (w 0x1186230801a88ab 0x6a3dbc85b0035 0x229400d47b99166 0x1efe454801a8f77) (w 0x6a3e3c8c30035 0x223400d47cd915a 0x1f5645a801a8fa7 0x6a3ebc8b10035)) (q (w 0x1f8c00d483f90ea 0x6e401801a8fc7 0x119200cc01908c9 0x5c23240138026) (w 0x11960d78796802f 0x16f23cbc1af0f45 0x6bc3d045bd835e 0x1e560d787948f43)))) (q (q (q (w 0x29d23d1c9dd0645 0x6ec52c48038d66 0x1b5432485e290b7 0x13fc281854d0d3e) (w 0x6ec2eb48758d4e 0x6ec4c782f2911b 0x188430e88ca914b 0xb4c16889c49153)) (q (w 0xbec17a81b9115b 0x282401881de9163 0x6445f48b38612 0x22d648a8013002e) (w 0x181a45cc12d0639 0x230e10288bb8d62 0x263e1c283311275 0xcc44eec2cf05e9))) (q (q (w 0x74416f830894b3 0x41408a87b694eb 0x2b9631a84449597 0x18e4134847112f5) (w 0x1bb2573c5d30baa 0x145428c84dd07ea 0x24241e188d495d3 0x235430d890895d7)) (q (w 0x20ac30d882295db 0x225c30d888e95df 0x236c30d88c495e3 0x21dc30d887e95e7) (w 0x2bde102860295eb 0xc1257cc3bb0a09 0x29ac16e8afb8076 0xc0c571817c94d7)))))) (q (q (q (q (q (w 0x174c33e86cc95c7 0x136426b89c295fb 0x2c060d885d495ff 0x13d407686830606) (w 0x15dc2944b0389f6 0x268e4d182f4960b 0x2c1e0f581f11389 0x29ae16e8a6b060d)) (q (w 0x2c2616082b904c1 0x2092585c379074d 0x15ec4cf4b0d870a 0x37e06f8146961f) (w 0x16ca588c1ef1581 0x13ac0754b138afa 0x53458bc2df162b 0x2c243fa4b19820e))) (q (q (w 0x101c3054b1b922a 0x2c7e23884fa963b 0xc9a590c2d70639 0x1acc16d8b23872e) (w 0x2c9e2a784f4964b 0x2ca62a7857b0b65 0xe3a595c1fb0445 0x20d21c5c38b04a2)) (q (w 0x2c4a1c7c8a1072e 0x1a1c18e4b2d8a9e 0x2cc62e28688965f 0x17da599c0a90335) (w 0x2cde2dd8b3583de 0x2ce61c285890dc9 0x2cee2d0859f1169 0xc6a59ec09501a5)))) (q (q (q (w 0xf0c2124b3f8d02 0x2d0e0f6831e9683 0x246400980170f8d 0x2d1e04c80ca968b) (w 0x1b8a5a4c397074d 0x174c4244b4b86fe 0x203a5a6c1a9035e 0x1b3a5a7c805080e)) (q (w 0xd9a5a8c6390c7e 0x94c3b84b538ec2 0x1b323b8c339071a 0x16842904b558c7e) (w 0x2d6635d86d096af 0x1aac08f4b5b86ba 0x2d762b688b4823f 0x2d7e145828d0dc1))) (q (q (w 0x2d861d783ab09e9 0x2d8e145828d0dc9 0xa2c1448b3f16bd 0xacc3788752967f) (w 0x2d9e01485d696cb 0x130c5b4c74d0f31 0x2db6203851e96d7 0x1bdc3c04b6f8d5e)) (q (w 0x2dc61d58029079a 0x2dce271852b0a45 0xc6a5bac63d0ba5 0x18e45aa4b778516) (w 0x6ac0d4822696ab 0x2dee13386d496f3 0x275e32583c913ad 0x2b025bec0510bed))))) (q (q (q (q (w 0x174a5bfc28d0512 0x12642f94b818b76 0x2df60278b7c9707 0x2ab25c2c0290ba9) (w 0xe32556c629080e 0x16ec2e843438686 0x2d9e0de8b66970f 0x2e26226844b0985)) (q (w 0x2e2e23784750bad 0x2e3631f863b0dbd 0x19ea5c7c4750ba1 0x101c3004b91899e) (w 0x2e5626784409727 0x1b7a5cbc64d0bad 0x2e662c285b50922 0x1b3a5bac63916e9))) (q (q (w 0x1a225cdc64d04ce 0x2e7636285c78b8e 0xeca5cfc4b90845 0x1b2c2eb4ba1807e) (w 0x19344e58b9a9747 0x2e6e01382269397 0x4c00c80170f71 0x2dee1348b7a974b)) (q (w 0x2e9e271852b12b9 0xc325d4c5890655 0xde43714bab8d66 0x2ebe2c286e2975b) (w 0x1b825d8c2cb0fed 0x11f42b94bb38d7e 0x103425a4bb58a06 0x168405684c90cd2)))) (q (q (q (w 0x2ede00c83b4896b 0x2ee6234846d124d 0x2eee3af87c30ca1 0x1b345dc8bbd84e2) (w 0x2ca42ac85b7127e 0x1f443324bbf8d6e 0x19ac10586029783 0x4c00b87cc9787)) (q (w 0x2b325e2c8ef0032 0x1aac16f810b1412 0x1024292411f823e 0x7941134acd8d66) (w 0x5960b2853c978f 0x14825e4c4d709e9 0x4744c84bcb9676 0x89a5e6c6ab06e2))) (q (q (w 0x1f3c3324bcf83de 0x2f4e26984f497a3 0x2dbe29584e316dd 0x11125eac3ed0a41) (w 0x22d25ebc629080e 0x29aa5ecc4c70996 0x11f41f4434b8696 0x4408585010a06)) (q (w 0x13d42e586cc97b7 0x2f7e1dd842097bb 0xfa25f0c5890b65 0x1404281847d0026) (w 0x16142bd875e97c7 0x16142bd879297cb 0x2c9e26b8b2697cf 0x2d1648c80191689)))))))) (q (q (q (q (q (q (q (w 0x9825f4c4bf0b6d 0x14a25f5c2c30576 0xd5c5034bed87da 0x1fca5f8cb0317df) (w 0x10245db4bf38596 0xf5c2234bb78806 0x2fde35c86cc97eb 0x110a5fcc15102e9)) (q (w 0x83a5fdc99507d6 0x2ff630386010546 0x1de03b84cf0889 0x10f22e0c6450b81) (w 0xc1a5ffc4450066 0x7bc1114afb95f6 0x300e27583b69803 0x5f2602c6b70dbd))) (q (q (w 0x2ac0674c078136 0x1bb45f34c09857a 0x71639d81c49817 0x17425c1c3f11705) (w 0xff2606c3bf0c96 0x1dfc3e14c0f80a6 0xa4608c651079e 0x249a609c4f704e2)) (q (w 0xc7a60ac64b0792 0x12342f94c1783ea 0x1f243334c198922 0x30762c385b49837) (w 0x191a60fc6490da9 0x115c2b84c21869e 0x1ef432845718aea 0x157c3fe45758de2)))) (q (q (q (w 0x34401680a49847 0xa94059402d819e 0x502612c197032a 0x1eda613c0850226) (w 0x1645654c2980ae 0x138c09d813f0a4a 0x5343db4c2b8d66 0x2ace3588ab2985b)) (q (w 0x30be436833110ad 0x66c02a80c7011d 0xf0c27c4c318746 0x30d61e184209867) (w 0x30a261bc0590825 0x2a34193832305c6 0x2a7e02b8a9e9853 0xd8c61cc55f127d))) (q (q (w 0x30f6198886c9877 0x6842608a2f0b69 0x1ec03a885d0fba 0x30f442b8c2b027e) (w 0x4443fe8acb10c6 0x30fe2a685b09857 0x2aaa615cc2b0275 0x15642d94c418b12)) (q (w 0x1acc614813e9887 0x3116076813a9853 0x30a443084d509ee 0x30ac42f88630ab2) (w 0x311e03f81409853 0x1eda624c0ab0325 0x2a343ee80750202 0x1ff40cf813f0276))))) (q (q (q (q (w 0x30ac42f8c411886 0x218c1cb881b0b12 0x5f2614cc2910de 0x26842924c2b821a) (w 0x313603d83b69897 0x4ea614cc29185d 0x30a442a8c2f821e 0x31462548412989f)) (q (w 0x1eda629c075027d 0x315609d81130206 0x315e0d087dd18a6 0x307a62cc5831245) (w 0x1a8418185dd06ae 0x316e3548abd03b6 0x317642e861510cd 0x316a62fc1030275))) (q (q (w 0x315c5094c5b8226 0x318602c813e98af 0x315c2bb8a2f0a42 0x313c3fe885f18aa) (w 0x313e4318c2910aa 0x176601f85d903bd 0x313c62ac1170275 0x218a614cc2910aa)) (q (w 0x2f72627c52f145e 0x21409b4bdd8d6e 0x14c42ac885e98af 0x4da631c8631852) (w 0x1de41e74c6580f6 0x293c3ee4c678dce 0x1ff451781370112 0x1edc16f86a9125a)))) (q (q (q (w 0x31a6431852f18ca 0xf2c48f86b91385 0xc4460a8bf10d12 0x183c2dd8923025e) (w 0x10cc5fe431189aa 0xc4443381370876 0x216441b868b0d1e 0x28bc43280d510d2)) (q (w 0x315c3db885718d2 0x21b44308c6318ca 0x30a4297853110be 0x28240ef431190c6) (w 0xc44635c3091387 0x31943db82df18d2 0xc4662b8c2918c6 0x31a64968a4f0ff9))) (q (q (w 0x31a43458a8b0619 0x21bc51780890fba 0x1edc16f8311026e 0x218c614852f18ca) (w 0x1ff2188cc6318ae 0xc44076810f146e 0x2184298885f10c6 0x842188cc290a5e)) (q (w 0x34a631c2a10d62 0x2aa442f4c698132 0x2aa629788610a62 0x206c636c19f0b65) (w 0x1ac41938c6f872e 0xd5c49f886e98e3 0x31d6108829b18e7 0x31c463a8c6f0645)))))) (q (q (q (q (q (w 0x4dc17180890fba 0x315c5548c650f6e 0x215c4318c4f1552 0xc4442a83310ab2) (w 0x218c298885f10da 0x1afc37143119852 0x313e2c185ae9553 0x16ba637c5590b5d)) (q (w 0xc1a638c7fd0abe 0x25dc4c94c758d56 0x13bc1d08c3b10aa 0x27ae4f583a69327) (w 0x21bc35b855f1326 0x264e26087dd0596 0xc9c10482e30f6d 0x21ac1d3836b0646))) (q (q (w 0x44409b807f1516 0x1f7416589930ffa 0x21ba4c9c86f0982 0xdcc1d34c779516) (w 0x21ac3d14c798586 0x290409b4c7998f2 0x31e4433861507e6 0x21b44c9811118ee)) (q (w 0x14cc430899318e2 0x218c614831110ba 0x2906539891c9327 0xcac1bc832303ca) (w 0x31c61f9861514e7 0x264c358886f10ce 0xc4442e886d10c2 0x31de508893e9327)))) (q (q (q (w 0xc9c1708c7997d6 0x1acc43585591516 0x264c437852d10be 0x24fa4c9c8631852) (w 0x156463c4c7b86ae 0xe5c42f832705c2 0x28bc40d852d0d66 0x264c437886b0b12)) (q (w 0x21924c9cc2910c6 0x4dc0eb80631682 0xf146054b418606 0x13dc27d84d9077a) (w 0x1ff43db855b0082 0x3b408781030226 0x302e4348859106e 0xc44a28c31074d))) (q (q (w 0x302c18181371682 0x206c435857710ba 0x146c3004b418b12 0x65c5f5867306a2) (w 0x177228dc6af074e 0x2514339c65503ae 0x219c35485bf0a36 0x183430d861510ca)) (q (w 0xf0c581451b90d6 0x146c5a085ab177e 0x217443488590ab2 0x162440d85850aee) (w 0x146e296885f10da 0xd5c5a0c559127d 0xcc442a851b177f 0x28bc296885f10da))))) (q (q (q (q (w 0xc44614886310de 0x66a28dc99310ae 0x157c6394c0b8a3a 0x30a643183710ffa) (w 0x31ba618c55f18f5 0x30f442a4c738982 0x264c42b8c29187b 0x31e654583a69853)) (q (w 0x13043ee8c7d8596 0x217443788630b5e 0xc46614851b0622 0x24ac28dc075026d) (w 0x1a8c16f85050f6e 0xc0c13d8037060e 0x217c4bb817d0d56 0xb9c2af85590ffa))) (q (q (w 0x30a443183110a9a 0xc464c98857187a 0x4da4bbc5bf0bb9 0x14924c9c10d00fe) (w 0x125c24f4c2989c6 0x127e27184fc892f 0xe9a61ec3c30ba9 0xdd44fd4c7f9612)) (q (w 0x14dc29c84f69903 0x6ac0d6831a9907 0x321e04189b6990b 0x2d86453855916c1) (w 0x2302644c2a90335 0x14bc5b64c8b939a 0x32362c18a4296db 0x323e08d83db09fd)))) (q (q (q (w 0xc0a648c4050c01 0xeb44e64c9383a2 0x1abc5c94c95875e 0x32661168602992f) (w 0x57264dc6a914e9 0x10921a4c34906e2 0x18842104c9d8982 0x149264fc3ab075a)) (q (w 0x16fc5fe4ca18d5e 0x21d2651c6af080e 0x1abc4ae4ca587b2 0x329e1ec850292bb) (w 0x32a629184a90a49 0x140a655c087026d 0x1402656c50108fa 0xb3c3444bb5976a))) (q (q (w 0x32c603c813e995f 0x4fa659c3d90bb5 0x3b443a4cb580f6 0x21d617982f50362) (w 0x322a65bc0790489 0x329a645c3af075a 0x14bc65a4ca78d4e 0xec41d78cae9973)) (q (w 0x32f62968c549977 0x2d8265fc945074d 0x1adc65d8873197a 0xbd265dc8c11156) (w 0x322c65d4cbd86c6 0x45c09b488b9116 0x32ee03c81369917 0x110a660c5311495))))))) (q (q (q (q (q (q (w 0xcc465e4cc38816 0xdc46494cbd859e 0x222e44588ae998b 0x329a58bc103162d) (w 0x3246124cc789ce 0x65409c8055094e 0x3326275895c80ab 0x1334665c09b01a5)) (q (w 0x333e3858764999b 0x131c31783d90879 0x128c21f4cd18806 0xea2669c52100f6) (w 0x13d266ac0790106 0xb2c0694cd78ab2 0x45c296898499b3 0x127e1ec849e930b))) (q (q (w 0xca266dc4e90a45 0x327c4514cdd85c6 0x33541d4885900f6 0x3b427c88a7020a) (w 0xeac1d7813b151a 0x331a64fc13f00c6 0x327c45e4cc7820a 0x22ac2968b60993f)) (q (w 0x2d864608c9f192a 0x22ba64ac0ed026d 0x1acc1964b6196c2 0x335604689ac993f) (w 0xc9a66fc08d027d 0x8141944ce18d46 0x45c355830899c7 0x15c02c8c4a99cb)))) (q (q (q (w 0x115c2d24c4b8d66 0x33a6625813e99cf 0xc22522c6b31489 0xc22675c2db0d52) (w 0x33b635481d10206 0x772677c52f027d 0x5540754cf184f6 0x17ca276c4ed19e7)) (q (w 0x7446754cf58c2a 0x33e649c831e99ef 0x33ee08181130f7d 0x1484291840f1805) (w 0x4343df4c038d5e 0xb741824cfd8202 0xad44b84cff83a2 0x80415b824492e3))) (q (q (w 0x34063588324856f 0x1142681c4d50a2d 0x2e9a682c4750a6e 0xe0c4bd4ba78d5e) (w 0xfc0ee4d0786fa 0x17dc14981f69a13 0x3ec37b41f78be6 0x15645034d0b81e6)) (q (w 0x139c08586f8940f 0x1be61a382608217 0x1b3c01386f71a09 0x343617986d105ea) (w 0xbd2687c9330645 0x1a9c24f48ad915a 0x34460828502893f 0x2f024d7c363135d))))) (q (q (q (q (w 0xe0c1be84910ea2 0x1b42689c6e30dbe 0x14c40a04d1586c2 0x34660cf85b49a2f) (w 0x12c42944d1b8982 0x14ca68ec0b3081a 0x347e09b813b0112 0x11d45ce826d0ae9)) (q (w 0x71a2bac6d10d9e 0x1bcc39a812f1686 0x1b525cec74f0e96 0x34861b082f304da) (w 0x4bc18f80530a2d 0x349624683fe9a47 0x1eba693c2df0f5d 0x34a609d8a8d0202))) (q (q (w 0x1eba695c221106d 0x29d603c808314ea 0x2af2696c7c90cc9 0xfcc2fb4d2f8226) (w 0x210a698c1af0356 0x17541dd83c31492 0x1412699c1af0352 0x45c1838357154a)) (q (w 0x14bc4204d358d56 0x6bc0d48c3c9a6f 0x34ee34880ea9a73 0x34f608181130f5d) (w 0x1fec49f855f108d 0xc1c1ab885306e2 0xc9269fc2db0d16 0x3506358820b072a)))) (q (q (q (w 0x279a6a1c6b710a5 0x28dc4214d458a9a 0x211407681170ff6 0x1a2c3598d3f125a) (w 0x290a51bc84705b6 0x2ea440c4d3f8ab6 0xc346a3c379072e 0x28de4238853146e)) (q (w 0x156c521c5891485 0x257e4af85149a93 0x21044258ca31091 0x20dc31086170c3a) (w 0x6ac18f4ca38c1a 0x14ac6534d4b835a 0x1c040394d4d89c6 0xc1c0e589ce8e03))) (q (q (w 0x2e4a4e7c84f0606 0x11c420f4b938b7e 0x35462a685ae9a9f 0xf9a6a9c1cb0481) (w 0x13543444d5588fe 0x35660d781ad1aaf 0x356e35b85810dbd 0x1eba6aec5591279)) (q (w 0x357e09b808300f2 0x2fc26b0cd3d0275 0x280a6b1c3c30c36 0x74453a82430402) (w 0x212435486271926 0x14b442185591ac6 0x214442788471ac2 0x103c69e84071082)))))) (q (q (q (q (q (w 0xccc1a98b789ac3 0x35964288a371076 0x34f46b088371946 0x328e4288a37081e) (w 0x15dc20e85af108d 0x1fec294856509f6 0x3b408b810f1086 0xccc3108d6516f2)) (q (w 0x358651b883b10a2 0x17742f0865307cd 0x189c2df81d118b6 0x34e42ac88490d52) (w 0x212262dc4171086 0x34cc29f8573198a 0x45c2968985195a 0x358441b8c5b0d56))) (q (q (w 0x328c29486af1946 0x29d262dc8470d5e 0x91c1038a759a7a 0xb2455786a903a2) (w 0x316c306861b1092 0x1abc4288d61106e 0x14bc4ae4c5b9946 0x316e62d88411947)) (q (w 0x14844ca84af002d 0x280c1838d3d00f6 0x213c30086070546 0x1a7c35186910d5e) (w 0x101c2978c5b09d2 0x74441b4cc58c52 0x298c07683091aca 0x1fec2b28d631092)))) (q (q (q (w 0x34f2699c851125a 0x7441208309040e 0x183431088370592 0x21046b188491a66) (w 0x210c3fd8565198a 0x1a8c26984e3125a 0x316e4288c5b0d22 0x33165018cff04c1)) (q (w 0x9042ee82010caa 0xb2435485bf03a2 0x186c3108849106e 0x34ce428884f0c1a) (w 0x195412082011989 0x7442ee884f0592 0x331631385bf0d52 0x280c182802f1a4d))) (q (q (w 0x90412382070402 0x45c6604d27909e 0x23469e81369ac3 0x34d269ec2c9134a) (w 0x357c42982fd09ce 0xe9c35581171a4e 0x17541bc88430776 0x21046998c851a72)) (q (w 0x18ac66288491a7a 0x20ec0d781a90592 0x296c3fd42fd946e 0x3b408b810f1086) (w 0x21146998d651a7b 0x350c6ac4d5f98b6 0x4ec29888431acf 0x210462d88451a7a))))) (q (q (q (q (w 0xbf617e88371abe 0x273a08fc4e7023d 0xccc41b884f1406 0x273e4288a371076) (w 0x1ebc2738d3510a5 0x8043358cb7126a 0x1aac69381cf139e 0x34e42ea88430776)) (q (w 0xb2469981af0352 0x20dc66288490c56 0x28dc41d82fd0666 0x316c4228d3d10a2) (w 0x29ec65f8818939f 0xb2415b8a0310a6 0x269c62d8845109e 0x273c420862d011a))) (q (q (w 0x20ec17e8333106e 0x33fa17ec851146e 0x29d240cc6a906d2 0x16ba4e7c6a900f2) (w 0x273c12344198832 0x74440c89710c62 0x34f409b484f909e 0x212c30b8d64939f)) (q (w 0x210253ac85105fa 0x159427d841b19de 0x45c08788430ff6 0x273c4228a7501da) (w 0x6ac5bc85f700c6 0x28dc41d8333035e 0x212c42788370c2e 0x1a22427c85105fa)))) (q (q (q (w 0x1e143ae86b909ae 0x1b0c42183c307fa 0x20f400481ad0a12 0xeec5a6864b109a) (w 0x17d424a81a90baa 0x212430781af0bee 0x214417e884b109e 0x26fc33343fd8356)) (q (w 0x20f412786b70d72 0x12545a6864b109a 0x183c0d785f70bea 0xbf4425884f1092) (w 0x2922127c1ab10a2 0x356426988430a62 0xfcc420824f0d12 0x17dc1dd83fd108a))) (q (q (w 0x213c424860f0baa 0x6ac42882fd1096 0x93e0d781a9035a 0x44417c83630ff5) (w 0x20e40d481ad01da 0x14c409d42fd849e 0x210442182fd07fb 0x4c40cf80709083)) (q (w 0x1428c84230b6a 0x1942427c00b0012 0x15fc1f7884f0c36 0x1d343e086ff0972) (w 0x3fc384870d0e26 0x1b4423a88470abe 0x214419883350d9e 0x6a4005800505f2))))))))) (q (q (q (q (q (q (q (q (w 0x136c426883d0496 0x93c41c86891082 0x1eba002c1ad035e 0x4dc194808305c6) (w 0x1bfe35882051976 0x1c4e164862b0489 0x212a3e0c6151a61 0x20ec41b87c10dfe)) (q (w 0x20e40d48957066a 0xbbc42882fd049e 0x20e44208843000a 0xb246954005849e) (w 0x32141bc83a7055a 0x6a40d5813700c6 0x20dc310822685df 0x6ac09b86ff00c6))) (q (q (w 0x1f04425883d8352 0xd5c177883b10a2 0xbf4420800505e6 0x93c41c88430352) (w 0xe9a002cd43035a 0x359c00242ef8592 0xd8c07c82f8800b 0x93c41c81a9035a)) (q (w 0x1f061bc8c8485fb 0x14ca420c61b1a71 0x213609d8137011a 0x20e40d481ad05ed) (w 0x3b4529484f849e 0x273e2c085b2937f 0x2e64246867f1399 0x294e4208850946f)))) (q (q (q (w 0x212253ac03f07cd 0x4ca424c63114a6 0x246a58c85070a 0xe9a005c0050016) (w 0x1bfc164883b0f82 0x1854310884b106e 0x17d420046ff90a2 0x2ee42d7841f0dba)) (q (w 0x1ecc3c486510892 0x321400587150e2e 0x1412580090356 0x13c42ac86cd1082) (w 0x6b435b81af0d12 0x19ea004c851109e 0x20dc25b88490592 0x17d411384250cb6))) (q (q (w 0x20f409b884b00c6 0x192437f80091076 0xbcc36684f106ae 0x1adc42780ed0d12) (w 0x6bc0d481ad0356 0x1564127883910a2 0x14b44218853108e 0x211469b8005108a)) (q (w 0x351c1d34009800a 0x20dc49f83570592 0x1564198883b066a 0x21142968843108e) (w 0x20e44288009000a 0x210a004c853049e 0x1ebc3fd810505fa 0x2a3409f8c4b1a52))))) (q (q (q (q (w 0x1442280090276 0x26004813a800b 0x1441d81a912ad 0x16127883910a2) (w 0x1600280ed0011 0x1e52004c3b10f2d 0xec4232400b8762 0x6ae1d885bc8353)) (q (w 0x33ea0d6c3b10f41 0x14ac24f41af822e 0x93e2988cc68497 0x332217ec6ab1309) (w 0x183c53f44658a5e 0x13c63078ac0893f 0x30a22dec6a91901 0x1acc4be46ff8d66))) (q (q (w 0xade31582b68f2b 0x34123cbc52b19a1 0x183c5c047a18c72 0x1ece3558bda8f5f) (w 0x34723e0c5611829 0x9944e547fb8d5e 0x181434b8608906f 0x182616f8cec8c0b)) (q (w 0x1eca41cc6131621 0x15844eb47b389ce 0x20f62b08bb89077 0x2106221803d17f5) (w 0x210e30b861d1201 0x1142422c1bb12ad 0x27522a7c54f0aae 0x2a5c62e48478b76)))) (q (q (q (w 0x35c5be89c49093 0xbdc179828b0672 0xb3c4e9831f0446 0xbca425c00503de) (w 0xb3c425822304ce 0x7c17b484b83de 0xc3c44582cf1096 0x16ec0f78613044e)) (q (w 0x20e641c863b0376 0x1bdc425c1a90d11 0xfd41f98127062a 0x222c28985150656) (w 0xf14427c005061e 0x135427a84d50786 0x3ec07b836690a3 0x25f60e182f690a7))) (q (q (w 0x319a4c2c4d513c9 0x7bc18f49c5800a 0x27563ce87c29397 0x275e19c833b0635) (w 0xa3414589ff0be9 0x22cc03c83b693ff 0x17ca459c6a30062 0x2c462dd8a5387e6)) (q (w 0x144c20f84d315f1 0x2d364828ba495f3 0x90a5bcc68309ed 0x21ba5d2c0790406) (w 0x32ec3e34bb98c3a 0x2f6e16f81cf05fe 0x2de42bb84190bed 0x13ec20b85330a52)))))) (q (q (q (q (q (w 0x235429788f2982b 0x23fc2ad8c15127a 0x17c3068911027e 0x8fc12381e5040e) (w 0x1c6440b87c700f2 0x3b40878113022e 0x1a8c16f8bdb0606 0x4825edc2e70d36)) (q (w 0x166a62dc015001e 0x319e3ae8c5d8f52 0x3206228855309e9 0x321600286f7138a) (w 0x331609382d7063d 0x331e2b089f109e9 0x14373870901f9 0x253424784229993))) (q (q (w 0x9940e44cd187de 0x33ee15884c499db 0x339267fc113188d 0x45c4e1c6ab1386) (w 0x34760d085b69a0b 0x34a62af8d278982 0x34ae40b87f711aa 0x34c608b8083026d)) (q (w 0xecc699c5730a09 0x8fa69bc45508c2 0xfa42824d398592 0x16242c188f29a7b) (w 0x209c2c088349a87 0x32ec69b4d439a86 0x74418486a31a8f 0x34c408b86ab0c12)))) (q (q (q (w 0xb7c6a34d4b86e2 0x45c35583090d46 0x4da6a3c3711a62 0x15cc28284e71166) (w 0x1aac22c846307d2 0x35661b88531022e 0x56c22b85431a79 0x56e35584e70216)) (q (w 0x45c35588b31a6d 0x34ce1f48d329167 0x322633d85a31911 0x34f6229848308f6) (w 0x141423f84791911 0x251469984531a7a 0x139c085815b02b2 0x322c11e80791166))) (q (q (w 0x351c6ac8a0312e2 0xdbc1b483711a96 0x14c469881170d56 0x2eb41d3415b8a5a) (w 0x351e35b85811a7b 0x14b40ad88ef1232 0xcac5ed4d4b8592 0x3566498891a97b7)) (q (w 0x1aac08b8bdb060d 0xe9c1bc852d1a86 0xb246a58cbf0592 0x56c08b83030396) (w 0x2f6e6a185b282b7 0x20a46a5ca7b11fd 0x22540e58971197e 0xc1c4c8830305ba))))) (q (q (q (q (w 0x239c47d81170d56 0x8fa6afc15b0a5a 0x352c44a4d6583fe 0x29fc47a4d4b8646) (w 0x23dc304861507e6 0x7940ff82010fae 0x34c441483a11a96 0x14b447385311192)) (q (w 0x23f46af88fb1406 0x8bc09b4d4b82b6 0x7fc3eb82df19ca 0x19246444d67822e) (w 0x16ec21185d3096e 0x1812644c8e707e6 0x104464488f70cd6 0x8f430d8d3308a6))) (q (q (w 0x339447a81590362 0xb7c27386090216 0x1aac03180790fae 0x14b429888c9022e) (w 0xdbc4a288fd06e2 0x352c6b3836912e2 0x56c47d8d5f1406 0x56e08b81371a62)) (q (w 0x32b42818cc107d1 0x1aac64983070d46 0x8f40a04c89822e 0x22ca699c15b022e) (w 0xdc46988245196e 0x8e40a048b383a2 0x22cc04687b28473 0x56c11c81d1048a)))) (q (q (q (w 0x8bc0a04239822e 0x322408b8d330472 0x98211ccd3102b6 0x118c03c89711aca) (w 0x1a8c16f8bb51a6e 0xda41b882390612 0x45c3558c8906de 0x1fe20adc15b1a62)) (q (w 0x1f6211cc7db0342 0x8e611c819d033e 0x5c00980190fc5 0x4bc66447b38fe6) (w 0x14e427047d9824e 0xa9413f86f889c3 0x65c0ca817702f2 0xc6c02781328a73))) (q (q (w 0x16429046f9863a 0x1af42c586de9167 0x32263c683fe976b 0x142c5859112f5) (w 0x34c630d841e996f 0x34ce347869f0a09 0x34de2da846b0b65 0x22c2538c00514e1)) (q (w 0x1458348b1800a 0x2b9e0028ae6960f 0x32373c0050dcd 0x14375400d800a) (w 0x2bfe0028afe8dd7 0x1bb237bc0050ded 0x1437946ed800a 0x1d3e002874e8de7))))))) (q (q (q (q (q (q (w 0x1d2a3a8c0050ea1 0x14378474b800a 0x1d1e00287468de3 0x2ba2129c00504a5) (w 0x144bd4ae9800a 0x2d960028b6492f7 0x1dc25b8c00516e1 0x146894771800a)) (q (w 0x341e0028d069a27 0x3432456c0051159 0x142ba4d0d800a 0x342e0028d0a8aeb) (w 0x25ea002c0051739 0x14b44784b9d8972 0x1e410182449a97 0x25ec1df85d09abf))) (q (q (w 0x40408688be8ba3 0x1bcc3a181f89acb 0x35a629f85a49acf 0x1d3a5c9c6251725) (w 0x1bb43e54d6b8de6 0x273424a83f50cca 0x24d41944d6d923a 0x35c6336867a9adf)) (q (w 0x35ce13e82730cf5 0x1ce26bac6e70df5 0x1f5a6bbc1c70de6 0x23ec00c8013002e) (w 0x35ee37b84509af3 0xfbc20f4d7d891a 0xe0c4e94d7f8972 0x1acc2914d8183e6)))) (q (q (q (w 0xbda6c2c4eb1b07 0xa040be4d878376 0x27dc3024d898506 0x363645981389b17) (w 0x363e3518699064d 0x364660184130a41 0xbcc17a80271aed 0x364e0ec85de9aef)) (q (w 0x1a0435b82f51111 0xa4c4e94d958da2 0x154c683897b15c2 0x365e1b0835b0ac2) (w 0x186c27c82f10bad 0xfbc2894d998786 0x342c0d44d9b8b22 0x25aa6cec3f307ea))) (q (q (w 0x704179496b8dd6 0x81c20786069b3f 0x14bc4d84da18d5e 0x369606b8cc89b47) (w 0x16dc27b84b915fd 0x1e4a6d3c3bd078a 0x19926d4c57f0af2 0x3e45134dab851a)) (q (w 0xef46bd4dad8aca 0x338e3588ce29b5f 0xf6c08a853109fd 0x36ce0378bf29b63) (w 0x18746dac2c910d5 0x176c53a85dc9b6f 0x29d6322864108b2 0x36d26dcc1e50c05))))) (q (q (q (q (w 0x156427b4dbb8c42 0x1a9c3128cb29b7b 0xcaa659c6450c82 0x16041954dbf9a86) (w 0x370e1bc89191b83 0xcaa5f9c4c117e5 0x1642084dc58aee 0x2bde3588af69b8f)) (q (w 0x372609b80ed12ad 0x18c19a89d3042e 0x37360dd822a9b97 0x32626e7c6270bb9) (w 0x326632286430476 0x3746301805f0c01 0x140c5d08c990bb2 0xc1c34d86a305be))) (q (q (w 0x191432182590606 0x190c6e845d98d56 0x43c4094c998c8a 0x1e1c1ff4dd194b6) (w 0x3b46e84dd38f26 0x375620785289ba3 0x2a826ebc3330445 0x1a6c57d4dd983de)) (q (w 0x37444704afb8d16 0x7bc18d4dd1822e 0x1adc2c088509bb7 0x377e0f782289bbb) (w 0x141a6edc2cf1bb5 0xcbc6ed45078662 0x36d630b8db49bc3 0x19041ec86a70bb5)))) (q (q (q (w 0x163c5384de38c8a 0x29a26f2c6e10656 0x29a611584250362 0x379e3228641066a) (w 0x29a6322864114d1 0x2f34409855f1a39 0x379c4428a691536 0x234448a806f0982)) (q (w 0x2a6c6004a6987b2 0x13ec0768991113a 0x342453488e10ab2 0x176c2ee83bb0362) (w 0xab433c83a51af2 0x21ac322864104b2 0x118c22f82cb0f66 0x29a648a8db508b2))) (q (q (w 0x2272600c06f0455 0x34760f281ef064a 0xbc42ef83bb09f5 0x24fc68e82230362) (w 0x19e46bc89190ab2 0x1a9c44288e1066a 0x29a434586930d52 0x116415689151b6a)) (q (w 0xe8c320846308be 0xc22534c90510d6 0x6ec4428d1d9ba2 0x36d61568dd70362) (w 0x377a6f3c1050eed 0x312c1084ddf8666 0x18c6ef889d0646 0x4fc43585e704ba)))))) (q (q (q (q (q (w 0x29a430983a3055a 0x36cc6ef4de990d6 0x278c4428bab113a 0x14bc47088d10786) (w 0xe8c1568de90a5a 0x29a443586130b76 0x116422f8463178a 0x36ce1ad874e93c7)) (q (w 0x355a4f1c9e31229 0x1d2c47086bf05aa 0xfec46886ed0a62 0x2b042fb8aa10cbe) (w 0x375c0de81b7198a 0x22dc31b833303de 0x3472560c6130b76 0x34d44704d1d85b6))) (q (q (w 0xfc57d835714ae 0x24b44098d1d03be 0xb6c193868b0d32 0x9641568ac1113a) (w 0x21ac53485c30746 0x2b0648a89e31232 0x184c6ef8063027d 0x2b0448a8a69055a)) (q (w 0x347257dc86b113a 0xb6c345825914f2 0xe8c5608afb061a 0x278e4f18a690b86) (w 0xab411181e50645 0x29a40dd86130746 0x278c442886b066a 0xcbc1114a79922a)))) (q (q (q (w 0x6ec53c889d03de 0x184c15689e3110a 0x278e164886b14d2 0xc22534c1150281) (w 0x322253cc69b0d16 0x2fcc4684ac18dee 0x2f063a88bc095f7 0xc0c2f1803d07cd)) (q (w 0x191432084590d52 0x347664b88d097e7 0x23445a6806f1b99 0x116430686290c46) (w 0x17726abc46308be 0x6ec30189050d16 0x8a411581e50362 0xab46dd806f1b9b))) (q (q (w 0xcd416587b30c82 0x243448a82c910d6 0x117c231864513c6 0x37326f4c64308b2) (w 0x373632286410c86 0x34262ee8d090bb5 0x37ae322864104b2 0x35e418c85810a31)) (q (w 0x118c22f84591b96 0x23bc48a82c910d6 0x19146f488d1192e 0xfb44f1890d0c86) (w 0x24646f58b4d1b6a 0x181434586b1113a 0x23bc1738603126a 0x37346f488d1192e))))) (q (q (q (q (w 0x118c3228915066a 0x21ac321845908be 0xab44f1890d0592 0x3264193820e969b) (w 0x17743458693192f 0x88c0d881bb120a 0x9741568b4d03ca 0x21ac19a83a30c82)) (q (w 0x278c48689150592 0x325c3014b4d8c8a 0x24146f5868b0d26 0x9741648b4d1b6e) (w 0x243448a82e70746 0x2d36321864513c6 0x1a2264bc0f311c1 0x355c3d94db589ba))) (q (q (w 0x117c22c82ad0596 0x1ece4f1890d08c6 0x1dda6abc10d026d 0xcd43d9498d931a) (w 0x1ece5a6886b122a 0x1eca5a6c1270a29 0xe8c56147b38592 0x1ecc44289e3121a)) (q (w 0x373653d89189b6f 0x23844a685770335 0x83c1638d611266 0x180464c83ed0822) (w 0x1ecc442825d0c06 0x19146e688310a12 0x36dc44e864308be 0x32661d189e3121a)))) (q (q (q (w 0x37a608181130eed 0x66a6f5c05d0335 0x40c1a44ded80b6 0x24cc53c83050332) (w 0x37b410782c7045a 0xe8c231845f04ba 0x1a2c6db87b3110a 0x56c68241998d36)) (q (w 0x2384659853115b2 0x37ac2088d79142e 0x14240cc860507da 0x117c2318dcd1062) (w 0x246444e864308b2 0x24343d988851b6e 0x326434d83a313c6 0xd2662f83b48333))) (q (q (w 0x168c0cc4a79984e 0x190c30186af11de 0x2434322846308be 0x3264477419993c6) (w 0x24340cc85ff080e 0x302c09f45ff93c6 0x83c16382330166 0x6642ff8411164a)) (q (w 0x6661d1845f04ba 0x4dc087810302b9 0x65c0cd80b3018e 0x118c22f825f04ba) (w 0x2a341a440c78746 0x29e2063c0c70a3a 0x66406384110862 0x41409d40c788be)))))))) (q (q (q (q (q (q (q (w 0x31c3d988848333 0x36dc6e6889c818f 0x31e063883111de 0x76c1da8103026d) (w 0xf0c48286a90bc6 0x108c20f80630776 0x191432088fb15f6 0x36ec3d9888507da)) (q (w 0x31c20388d1122a 0x1762119c9e3121a 0x23840d7852d074a 0x31c3d988850466) (w 0x20c2063c9e3121a 0x25344a085771bd6 0xfb41d18db7113a 0x2434063840f11de))) (q (q (w 0x322c442423393c6 0x238406380590f66 0x15c09b40c78466 0x182c3008235041e) (w 0x2434322825d0c86 0x45c6db80c713c6 0x23ea119c7b3110a 0x204c35b86d10abe)) (q (w 0xc1c496891906ae 0x1aac08b82330d36 0x296a119c7b3110a 0x204c56a830701da) (w 0x1abc496891911de 0x24121a4c68b0d36 0x23445f984318786 0x23bc27d84d31946)))) (q (q (q (w 0x6c46e8856514c6 0x18346db8a9b0446 0x180411a886b055a 0x23841a4860b03ca) (w 0x190c4f1890d0466 0x204c07680c70c8a 0xe943d98885021e 0x8d41078057026e)) (q (w 0x22141a4860b0c02 0x97432187b31b6e 0x31c4f1890d0c8a 0x3412063c23311c2) (w 0x258c2ee423385b6 0x190412f825d120a 0x190c57b42358c8a 0x283418d43498c8a))) (q (q (w 0x147608a8de6874b 0x8d22ecc2db0649 0x174a11ac9050d52 0x23422ffc26b04e2) (w 0x183c30a89051bc6 0x250604484448f67 0x278e16882d3160d 0x29024a0c52f1281)) (q (w 0x35d40394a4187e6 0xfec0978a9094f3 0x2b6608087769523 0x1b3257bc7350e95) (w 0xc1257dc6b90aa6 0x4e2605c68b0d36 0x1f4261bc525186e 0x17c2094c8b8ea2))))) (q (q (q (q (w 0x341635b86ce9933 0x1dda6bac55114e1 0x36de62f8cff18a6 0x29026ddc3711025) (w 0x157c4094dcd83de 0x379e2c085ae9ba3 0xbca6f7c1110275 0x1742094df18376)) (q (w 0x8d611a886a9be7 0x358a6fac3ed0845 0x16046384df78ab2 0xdc46e8893e98e3) (w 0x29c436f4dd186ae 0x37e635b85a70aa2 0x1b7a6fdc2d105e5 0x2f226fec5850cba))) (q (q (w 0x1ef26ffc3c30aa6 0x17c41134e018de2 0x2da65b484c49c07 0x28d627382e31469) (w 0x38160de83cb0ba9 0x381e0f883fb093d 0x1bb2704ccb31209 0xc7c705c74b03da)) (q (w 0x383e35f897a9c1b 0x384635c85370d99 0x384e35d835b0d9d 0x178a70ac2050645) (w 0x385e48289630d52 0x385a70cc5570b6d 0x38244684e178776 0x37a465582109c13)))) (q (q (q (w 0x66c3588ded1266 0x117c12e830d0646 0x4bc01086ec9bdb 0xc8466282230452) (w 0x1f243328dab0526 0x22dc31b87930eba 0x387626a8cc69c37 0x238270fc3570605)) (q (w 0x40408288131b5a 0x388e01984fe9c43 0x4ec53b8e210eed 0x37a2710c323151a) (w 0x389609d813f00f2 0x2454310861b0469 0x374458542358c1a 0x389e47d80c70656))) (q (q (w 0x38a647d89190b02 0x2432715c67d0be9 0xc8c70a81e51482 0x26344c989429c5b) (w 0x16c10886b1064e 0x66c0cb83231a1e 0x118c22f825d072e 0x146598c969287)) (q (w 0x9c0dd81b3120a 0x22dc31b8a5905e6 0x3312659c2cf122a 0x24340028e2f83de) (w 0x32cc01381bb0366 0x22dc31b8a5905e6 0x2ba2659c2cf122a 0x2344002874b024e)))))) (q (q (q (q (q (w 0x32cc01381bb0366 0x22dc31b8a5905e6 0xb3c48a88fb0b02 0x1812659c38306fa) (w 0x133c05989331bd6 0x97432186290cf6 0x37ae063864108be 0x378c4ab885311c1)) (q (w 0x1bcc48281b90c5e 0x7bc5488839198a 0x66a429c915116e 0x168c429890d1bd6) (w 0x1d3c284846308be 0xde41b086f10ec2 0x18dc71488851966 0x1d8648c837d0706))) (q (q (w 0xfbc0d1806f0845 0x18dc68986650b6a 0x23446e688fb0b02 0x1d4439687d10ec2) (w 0x356c61d83610e9e 0xdf41c18cb30d6e 0x23ec48c85810c6e 0x1d860bf8e29110a)) (q (w 0x6e44828b8b0b5d 0x386c6b68623097a 0x1254302862911a2 0x2734486812707da) (w 0x376c18e81e503ce 0x274c49486e5161e 0x250c44e82cf0ec2 0x117c2d188b70c86)))) (q (q (q (w 0x24642c0850908c6 0x21ac714888511f6 0x23842988e208ec3 0xe9c1ab893f0ab2) (w 0x2464429c8fb018e 0x4404a89369967 0x1ac4191820d131a 0x1534470890d0222)) (q (w 0xddc49f855918e2 0x346c3f983a706ae 0x97c12c8cb311a2 0x22742c080c708c6) (w 0x245447d8831131e 0x370c71488851232 0x1d8647d8761126f 0xe5c716885311a1))) (q (q (w 0x3fa429c8fb0b02 0x9b426e874b0e16 0x24fc2ac86cf0aea 0xbcc01386b71876) (w 0xe0c1d3835714b2 0x31c31b837906fa 0xcac167891511f6 0x24642c08853113a)) (q (w 0x1d84714888511f6 0x37b22bac8fb126e 0x1424231845f0b46 0x248c0ad88e08ec3) (w 0x343c31a8b9090a7 0x21ac716819b11a2 0x190c3b08885066a 0x117c2d180c70c82))))) (q (q (q (q (w 0x160448a850908c6 0xe5c2ba88fb1232 0xcc471388848ec3 0x160448a8761113a) (w 0x1d862ba88fb1232 0x234447081111981 0xddc49f8c710ab2 0x97c12c83a706ae)) (q (w 0x243448c88fb018e 0x221419a886b1c2a 0x370c2ba89151c52 0x214c442437791f6) (w 0x2a6c198812d10d6 0x1d844188377113a 0x245448c85810aea 0x20c6ab437791f6))) (q (q (w 0x1d862ae8be88aeb 0x1bb2429c12d18b1 0x1dc46864937825e 0x7d60fa8a90931f) (w 0x2e4614782970be9 0x4e4376852d192d 0x3b445b806300d2 0x1be4006871697d3)) (q (w 0x14bc214852498b3 0x325e01983e68853 0x116409d81370a5a 0x178c2ee84291967) (w 0x3b40d881bb120a 0x191432082f505e6 0xb34349837711de 0x363c5d58327110a)))) (q (q (q (w 0x21ac1bb88ef0d66 0x6846dd83a68853 0x2382689c8fb018e 0x16cc2a682fd0ab2) (w 0x246217ec8fb1a26 0x23ec06383a71ba2 0x20c451d88129a27 0x68405987771477)) (q (w 0x1fcc03d8085033e 0x9742978da30272 0x1d1a6b6c8fb08be 0x2464393837d0706) (w 0x368e31b817f0346 0xdec1c081831c19 0x3e40798da31062 0x368e16788b70c6e))) (q (q (w 0x178c1f6806317bd 0x14b435385250272 0x19046d188e109c6 0x3b46b688d10c8a) (w 0x2f7e1bb88ef06f2 0x1d2c5b28be91bbd 0x2464486837d0706 0x21ac31b8bdf0d5e)) (q (w 0x35b44688885122a 0xddc477837901da 0x178c35388e097bf 0x16bc21283bb09e6) (w 0x23445ef84c100de 0x23ec32286411ada 0x21ac1bc837711de 0xdf46fc4bdf81da))))))) (q (q (q (q (q (q (w 0x19ec311890d1232 0x31c45b86410c86 0x16d469b84b711f6 0x344c47d8bdf0b66) (w 0x6ec0d9890506f2 0x296417981b10372 0x22746898885059e 0x21ac1bc89150852)) (q (w 0x2a6c5d588848853 0x24544358429066a 0x10a61bc837711de 0x23446fb8e17140d) (w 0xbf43f98db70a5e 0x97c12e815b11c2 0x23ec48a86450c82 0x10a41bb88ef06f2))) (q (q (w 0x20c64a82f485fb 0xc9c10182cd131a 0x23bc1bc86b30646 0xbf4442842906ee) (w 0x3e468d8a3a97bf 0x23843f980b30eee 0x14b4041808700f2 0x35b409d813711a2)) (q (w 0x3b447d845f04ba 0x292e2978a4a9477 0x23442608cab0fe5 0x23ec51d85b51496) (w 0x227452c8a3b81da 0xddc477837917be 0x245417e88850852 0x24141f6849e97bf)))) (q (q (q (w 0x245429786330a4a 0x23842ac8c1497d3 0x234464c85250a5a 0xbe40d8824717d2) (w 0x23ec063845f1476 0xc9c16681e51b1e 0x1acc101898d0106 0x23bc1918205121a)) (q (w 0xcc444e837906ee 0x10a417e888517be 0xcac48c42fd922a 0x4ea17ec2fd0853) (w 0x188c482498d8a5e 0x180c1f684210786 0x7bc48686af0c16 0x23bc322864303ca))) (q (q (w 0x15643684a3b86ee 0x156c55c896297bf 0x43c09a8813047e 0x31c12f825d01da) (w 0x10c4212425d91f6 0x1fcc3bb84c10c12 0x18c041808700f2 0x14bc659443191f6)) (q (w 0x14bc66f49638276 0x24343578b1c97d3 0x191432181e503de 0xe9c1bc8428963b) (w 0xbf617e8357018e 0x104a214c3631025 0x243260ac51d1496 0xfb420386850bee))))) (q (q (q (q (w 0x14bc58e85210636 0xbf42bb837711de 0x20c42c48918963b 0x23bc47d8b191967) (w 0x255266fc2fd06ee 0x28ec11349558786 0x35b635185289a27 0x14a256cc10d15b1)) (q (w 0x1a6c351877700b2 0x77c354830719be 0x43c09b8303005e 0xddc477825906e2) (w 0x32ca0efc2fd0aee 0xddc47788fb164a 0x2b541d34cdf85fa 0x1dda6d1c0c71232))) (q (q (w 0x25ba4bfcde912fe 0x369c18e86eb033a 0x13ec34384d9078a 0xddc45b863709ee) (w 0x344a4b7c8fb0ab6 0x25bc076813700c6 0x6c40ed897f0082 0x37dc48286a917e6)) (q (w 0xde458e88d109de 0x337c44e8a9b1b46 0xe8448a88fb1026 0x21ac0ef88131b46) (w 0x23ec4a18cb283bf 0x31c1d349438aee 0x23446e58a3a92df 0xcd41bc8b1d13a6)))) (q (q (q (w 0x2efc48c497f922a 0x23ec435897f12de 0x250c44e81df110a 0x10ac20941df85fa) (w 0x117c6c685030272 0x148429186af0d16 0x77c47084e30a5a 0xbf41bb88ef0aee)) (q (w 0x25be02e81949287 0x444082851d02ba 0x24642c488311286 0x77c470852d0a42) (w 0x23bc47d846304be 0x77e17e857706ee 0x43c218c431026d 0x23bc0ef8be911a2))) (q (q (w 0x2624659494386ee 0x7944e9497f91f6 0xe9c11f83791477 0xbd44ab83570362) (w 0x25fc44e8331059e 0x31c0768ad900f2 0x178a54dc2fd122a 0x24143458a75047a)) (q (w 0x10941f683c30a52 0x1ddc26084eb0846 0x20c04380790fe6 0x2a6c4b1813700c6) (w 0x2fa44688943110a 0xddc47786450c82 0x23ec27782fd0aee 0x65411c477783be)))))) (q (q (q (q (q (w 0x9746d3805b159e 0x18dc5f48e2511a2 0xddc47780c7116e 0x13ec0ef82fd0aee) (w 0x23ec409855b01da 0x44c0528de90082 0x40c0ae825908b2 0x2963bb846304be)) (q (w 0x2944c6843111a1 0x2960ef837711de 0x14a41028be90825 0x20c426983970646) (w 0x1acc48c858913c2 0x15dc1bb88ef08be 0x204c0ef88fb05fa 0x57605288850eee))) (q (q (w 0x221407c8cbd1229 0x2963bb8813014a 0x29444e897f02b9 0x3052052c1df05fa) (w 0x148c3578cb108be 0x2384271852d0a42 0xddc47781df014a 0x2342052c2fd0aee)) (q (w 0x29411a810f1496 0x77e07d86ec82bb 0x12dc48c85591bcd 0x31c32086430cf6) (w 0x96647d80a50c1a 0x227412ec1b112ad 0x2b6403c8d5f048e 0x183448a80c701da)))) (q (q (q (w 0x964477425f814a 0xbf6268867a84b3 0x185c3108d1d1219 0x183448a86450c86) (w 0x21c17e4377814a 0x2fa4442825f026e 0x117c22c864302ba 0x29430680c70c82)) (q (w 0x21aa0aec37710d6 0x289a12fc37717d2 0x10a407c889d0662 0x8d448688850692) (w 0x156c12f88d10c2a 0xddc435815d1026 0x2454052860d04b2 0xcc450d415d91f6))) (q (q (w 0x18743108e08846b 0x57447087b3121a 0x966052860d122a 0x31c4d2851d1981) (w 0x183448a87b3121a 0x238412c886b014a 0x21c6e4425f82ba 0x19ec2ee84d10362)) (q (w 0x234430d89050d4e 0x190c0ad888504be 0x1914320845f08b2 0x21ac1a4889d018e) (w 0x23843d9890d04b2 0x294306891502ba 0x11c0298228814b 0x1446d240c787fe))))) (q (q (q (q (w 0x1354491851302bb 0x6f4115425996c2 0x124c28b425f803e 0xf3c29b8bc885fb) (w 0x340a1a4c78108a2 0x7c41fd82290086 0xf245c784f486ef 0x1e041e78c808853)) (q (w 0x116624a8c048863 0x144a22fc5910a26 0x19f437044639a4a 0x1f442288dab0852) (w 0x1a14214875c8a3b 0x1afc33283450f92 0x1c8c3a881471766 0x1ae436841478a3a))) (q (q (w 0x319a28ec5530853 0x37fc1ff4147828e 0x1b3a31bc78d08a2 0xcfc3a446418c9a) (w 0xc3435889108c87 0x8ac14481fa8c8b 0xdc42934749844e 0x1d323bbc325102e)) (q (w 0x14c11347b38926 0x204e3b6838c8fe7 0x162c68385ff0c81 0x20c635d86ce8c83) (w 0x724114824903f5 0x1d22435c74919da 0x17c424a84510e8a 0x1ce443548858c76)))) (q (q (w 0x227637586f30e7a 0x7bc6ef8ced044d 0x22de3798ac10e72 0x23461138ced0451) (w 0x2386011841b1389 0x30145c6849512f5 0x387422848ef875a 0x23ee2c585910d6e)) (w 0x126439e85f30e91 0x8ac144897b0e8e 0x905844e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,222108194734179),(5,218259904036963),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,62871669684270893469147278),(23,103366240837765),(42,8191327261156189618324),(59,8560262138234951311495),(82,235),(99,6612323053149102333850735174090793),(102,936835043887792261),(108,10404224882845128286229),(111,10404368998033204142103),(113,855771350375227534),(133,117110136324243),(140,846776247090651269),(143,7969952817076222886035),(161,36874525164759746403885085),(163,23975452445174257275961319619347935481818594075458435476502908808585397108754),(173,14295670953),(174,21460868502579972841578500),(178,302085782737004513073710735381),(204,14497259667),(212,224307217989731),(213,213861857525859),(214,216060880781411),(215,99515802632276),(226,15089670863666976956420),(227,10773348923201055662084),(228,10773348927599370608644),(239,119989023840511190087385094),(250,468430991934283783),(251,727940178971584252433408524294),(252,10847144907794660253702),(253,10847144912193109417990),(281,8412674664949647474820),(282,544965795038674966),(284,711654512695975969),(293,1031445275377049801),(295,125908377215123),(297,1806001728584532012),(300,28412966877247168575610884),(302,743160462661034004),(303,31435797804511218035236869),(333,12617900199),(347,127005338443912),(364,15089697890763104739346),(375,12752224425),(382,427889798859579414),(385,103366241058964),(390,135252682399925),(392,11274756136),(401,12752183462),(405,8523595838),(417,11732696752056516853790),(420,67792777968065419576748815993490915332),(421,9261364528668149719208),(424,9076897086833086128283),(425,1212425),(426,75564874335441879278280861),(437,128655545450653),(438,1053946228801650845),(443,257522661221330479463602135047),(453,1432213954964668446),(455,105011816611870),(466,4685896367175817945126),(468,80273342496835),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(486,11953868503918762827780),(487,11953940561512800755716),(488,11953940565911115702276),(499,954875284611965060),(500,1026932878649892996),(501,1026937276964839556),(510,14295834772),(511,12027736546106405347334),(512,12027736550504854511622),(520,963883583378350214),(521,1035941177416278150),(522,1035945575865442438),(524,3579091739247060246597),(532,6174761020),(536,67792777968062397151519314978296840196),(552,15053020595190753755202),(554,112709740839044),(556,69825297244231),(557,113809252466820),(559,69824827506767),(560,120406322233476),(561,807167736690847856388574085126),(562,127008023060627),(587,38387453479846891496267846),(590,968384434159108228),(591,544992186539229222),(601,131401304367238),(602,1040449725315408017),(624,14757823148216879308818),(630,986386185466314899),(632,544996034964398118),(639,990910679573102740),(643,544969643463712790),(653,9933299847),(654,6107603004),(656,122060287959238),(659,135802303979668),(668,70730351792703873494499476),(679,123314344747336099095494722),(696,14832795804),(698,11342684293),(734,1031424932129906845),(736,15436906723),(739,4501496501875354517541),(744,1204384537726240838788763832915610642992709676),(748,1107989974220185766),(751,1062977070777794724),(754,11601851321933478112127283614826985679610540244996),(767,468429893160902701),(770,1071984270166769830),(772,125906229469331),(795,67792777973018993122619759036782362630),(800,11602029736068157868442529385035659052801971445815),(801,14905252968024146075666),(802,855784546662072422),(803,16846110906),(808,1639370194458083372),(812,130307430383788),(817,1648386740300070990),(818,1648378493358686254),(819,1648386740299874350),(822,131407076245678),(825,9003056068993060610221),(864,74357940935341591244529842),(865,118211795779765),(883,1751936540138848260),(884,436895898602283028),(885,1769950938648330244),(886,1787965337157812228),(887,3394583746320766631956),(888,1751958533056086060),(889,1823994134176776196),(890,3318039),(891,1842008532686258180),(892,688320656035441644330211852306),(895,972895731307823287),(896,15089760920264280948740),(899,3350797),(901,3252501),(903,3318037),(904,3350805),(905,127004935766152),(908,81922072674356),(909,3350807),(910,3186971),(912,3318043),(913,3350811),(918,3318049),(919,3350817),(921,3219749),(922,3252517),(923,3285285),(925,3350821),(927,3252519),(928,3285287),(930,3350823),(931,1769972931565568044),(932,5963285945831437142463892603076614),(933,1783483730447679532),(934,14352044320389790793794),(935,1819512527466643500),(936,1842030525603495980),(940,3285297),(942,14499618272979467206722),(943,14942340130748496445506),(944,53331481591825),(945,3219773),(948,3350845),(949,3187007),(952,38085074311364760144543774),(954,3350847),(955,470472529963214960432337895452),(957,3219781),(958,3252549),(959,3318085),(961,3187015),(963,3252551),(964,3285319),(965,3318087),(967,14942268070955837972498),(968,14647120165776485146642),(969,14610298737421724516418),(970,968374537145360519),(971,1031442526463713481),(974,3318097),(976,15053034108739421585474),(977,1053969319149887660),(978,3187055),(982,3318111),(983,544994935452770340),(985,117571947095157761389420610),(986,80273342496875),(987,756685010740740136),(988,1026900988382969956),(989,900800198816596040),(991,954843394345042004),(992,6778691661),(995,80273342496894),(998,963850593599782998),(1001,819735405523927094),(1002,1035908187637710950),(1003,80273342496864),(1004,215421516141055859897210675204),(1009,657604719426961424),(1017,31434690999862946835791879),(1021,69823399128548118870745222),(1025,69521204589670400959856808),(1033,14462814841979846115358),(1036,125906632220841),(1040,711649014467035166),(1048,7248248891),(1051,57181383041069),(1052,3800484173536549052457),(1053,57181383336013),(1054,5704917069),(1055,810728206269186100),(1056,574473094970082794893888102536),(1057,1035953266741813289),(1058,4464566959640202780692),(1059,3837386693623106936873),(1060,1035937876733272169),(1061,15053092659383337893938),(1062,117661972635796),(1063,2576168107259961646738215520362500),(1064,314473645684387100871780540471),(1065,436896998315450399),(1069,32644834507256671550906388),(1077,3278607011270598256519489436786753319976615940),(1082,567041827846159069795573997618),(1090,10140327370247743785153733803335013936508780478470),(1093,1491011),(1094,3984965149812410720297),(1102,1159777602145984871263846645736545161048014852),(1106,31435797858561011640344617),(1108,1026930674324283433),(1110,17613609731753707957505723450309787652),(1112,17613609731753707957505723451719188486),(1113,999917878961578119),(1114,119860593524856),(1115,741805672953529863758034314496840574881887074795552555012),(1116,3210012722792375926815),(1117,8560329705973257527462),(1119,80273342496888),(1121,8560329705973257527465),(1128,5922721126019670882801484392628228),(1136,247610980067397176060280905734),(1143,314465183056003779485938073644),(1149,123315119551120691188899906),(1154,5323619863093890321821854968614072626368249868451012749099014),(1166,463922444504809545),(1167,463924093772251215),(1168,69825297047583),(1169,51682885672982),(1170,779213455781740692),(1171,59379802611780),(1172,69825297276990),(1173,108313439240333),(1174,134152566751389),(1175,463922444504735766),(1176,69825498374175),(1177,113260906021007),(1178,1071984270166614182),(1179,119989097627488584571437060),(1180,51682885394454),(1181,3210012722792375951391),(1182,50583374045204),(1183,8523579452),(1184,8560257638483816398993),(1186,128655679651999),(1187,495453140528439366),(1188,119305065365576),(1189,977380080823631924),(1190,51682885673030),(1191,12950091770787864870978),(1192,119303454752840),(1193,119303454769224),(1194,3837377677628765970468),(1195,544965795038658580),(1196,74357498236005668642955430),(1197,118210252169394),(1198,1040450275608510665),(1199,572017632124526614),(1200,846776247359185044),(1202,999917878962102407),(1203,977381180335259702),(1204,1026887242541228128),(1205,19949268407121976427069444),(1206,81919253839900),(1207,999908529354784903),(1208,128655344148649),(1209,252231819058339855),(1210,7969952819276588228756),(1211,9003074085041173471396),(1212,900801844728102964),(1213,262470492037476332793191841836),(1214,3726494533608875917317),(1216,1098995419684708499),(1217,135252212596799),(1218,454914145738465353),(1219,104465886945415),(1220,100616656642183),(1221,10537296008),(1222,14430052500),(1223,772469053518189961025717502580278072901234825549163151366),(1224,1098981675453816980),(1225,10537279621),(1226,8560262140434176327816),(1227,1053947328648847525),(1228,119305065381960),(1229,104465886994601),(1230,127554691563656),(1231,69825297342526),(1232,14161469606),(1233,3136252770294392332308),(1234,1040442026653720711),(1235,1044934630963486856),(1236,118209782366374),(1237,127554691580040),(1238,110512261349512),(1239,67076719288349),(1240,118760745894033),(1241,14496727049),(1242,14497161361),(1243,118757793005701),(1244,122609909481627),(1245,963879734416236686),(1246,252230719546621981),(1247,990910679572062229),(1248,274854729019115366590001463342),(1249,68916630846258663591673988),(1250,247610980104290664207699984388),(1251,270246767659229220),(1252,2150183033198643116711202311913476),(1253,3800281511003225923606),(1254,572010484829143110),(1255,572010485164728352),(1256,1098977826827305021),(1257,279253966913970214),(1258,2990417),(1259,274752016621166630),(1260,1098981675319402643),(1261,31435797804513967284232230),(1262,270246767659229204),(1263,8523710556),(1264,436895898602479645),(1265,2150190453584401461496005454520324),(1266,454914145604223049),(1267,15905800284),(1268,999903583431549085),(1269,104465416798300),(1270,8412616116498780954676),(1271,1071984268623085677),(1272,67076383940677),(1273,1098981675453816996),(1274,604185469855126720988094759079),(1275,8634116660276118233255),(1276,1026930671908069381),(1277,9003042535651304448173),(1278,9003056068993060470853),(1279,31435871591491361701224486),(1280,59379802611732),(1281,128655545508014),(1282,6174695484),(1283,53332018757692),(1284,1098977826827509908),(1285,8117414155483744444549),(1286,69825297104947),(1287,436895898602676292),(1288,12752126013),(1289,436900846605959197),(1290,122602056810528),(1291,572010484829167686),(1292,6715317457704702353462),(1293,252231819259592726),(1294,3210048751589394792470),(1295,8560320698775009263749),(1296,8117414156583860076691),(1297,7674638263315883761806),(1298,6174507059),(1299,414364154825449492),(1300,936843839980814476),(1301,9003002017000365522965),(1302,756658070088245288),(1303,963862685744357416),(1304,75566940623001156706558099),(1305,7748434239113395339411),(1306,959367336615452819),(1307,4685909891720273322016),(1308,8117553784115361456276),(1309,752135226389880885),(1310,3136216739298148761629),(1311,382836758209249309),(1312,3837386689776091471910),(1313,572010485164269597),(1314,999917878962200759),(1315,2555846082063747991168796903096350),(1316,972894631594852533),(1317,118210990252180),(1318,67626274054214),(1319,436900847075696657),(1320,53332622417937),(1321,4058752127208774099017),(1322,9002984003701568995476),(1323,69824693108765),(1324,544968543952085012),(1325,47834460299284),(1326,1026918033095172228),(1327,4058752127208035762198),(1328,7674638264415529607304),(1329,46734747344916),(1330,972895730301067411),(1331,3837377677628094578708),(1332,118761551102085),(1333,9003038032051945513128),(1334,1107994922022486151),(1335,8117414164280978415764),(1336,314470321470415540720478142508),(1337,453124441610608634865467859014),(1339,14496882823),(1340,21763099804354644795244548),(1341,69824827285535),(1342,3800484189480675614761),(1343,468430992873930790),(1344,463918595878494230),(1345,118760745967749),(1346,69824693051421),(1347,423386199433338911),(1348,9076838540034976899143),(1349,12818833502),(1350,1769605),(1351,1040435979809603759),(1352,3837386685925653004295),(1353,9076843046387409870919),(1354,8117414171977157157012),(1355,1035937873579024425),(1356,69824827342879),(1358,815233454224089170),(1359,9076843046387410083975),(1360,463926292795432998),(1361,7674696811210685423752),(1362,14832099388),(1363,124807187701924),(1364,69825297104955),(1365,53332622434333),(1366,1040455773166575782),(1367,1040457422433992870),(1368,3837283095438514528273),(1369,127005875388551),(1370,8053817404),(1371,468430992873914404),(1372,454914145604149268),(1373,999903582626242705),(1374,1031423832416747653),(1375,135252212621487),(1376,252563344724350999821138575364),(1377,127006345191605),(1378,70126220906302428157116551),(1379,999903582626308255),(1380,122058073039007),(1381,959359089606967336),(1382,7969961829224622252167),(1383,792725353370058887),(1384,46734747541533),(1385,9076870068535266418886),(1386,103912372346909),(1387,73752444949314401467441285),(1389,12282282143),(1390,100067638190121),(1391,100059383767081),(1392,8523726910),(1393,68916889132202542184505492),(1394,7969930299079226892424),(1395,17282012711237326575327518455906025508),(1396,119989355976491107170304004),(1397,1026930674659663941),(1398,1026930674659958889),(1399,8412616104406569263134),(1400,8412616117600708796470),(1401,8412670170691841892436),(1402,8412616116501197168692),(1403,1319612968828518444),(1404,40545916528959928319303275651009159238),(1405,7248502869),(1406,486445941139406884),(1407,262468981064678267941168398340),(1408,743151119899574340),(1409,56826191711672146827321412),(1410,1108003719927611487),(1411,2150190453584585897409895756611588),(1412,128655344148625),(1413,12617908287),(1414,7822131125818600448055),(1415,69825498669118),(1416,4058752127208975425609),(1417,436899747496984607),(1418,968371786755506323),(1419,118209647952019),(1420,968373436358566035),(1421,102266460635152),(1423,490942942623146004),(1424,279253966913716243),(1425,135252212596895),(1426,118209782390943),(1427,53332421550148),(1428,572010485097603104),(1429,48851238468251133071095738901568192518),(1430,436899197338517535),(1431,373832857690759190),(1432,4501496501875354673202),(1433,999903581552386183),(1434,3837386691973973729321),(1435,3837386693623241170985),(1436,572017632325591071),(1437,1004420928095117432),(1438,7674638254518985359493),(1439,571987942693019695),(1440,69825498619964),(1441,2066283061725517496327),(1442,119860593524862),(1443,6494033123002691993736),(1444,103366375375007),(1445,572024229194063903),(1446,423386199232012307),(1447,7932996253789706584092),(1448,876604),(1449,14314948152665208881180),(1450,876636),(1451,972895730905170079),(1452,6174507067),(1453,6174498845),(1454,8154442782410202652792),(1455,69827176046639),(1456,67),(1457,69825296998447),(1458,3910970979345934680080),(1459,3984965149810598518789),(1460,262472305868950137102397882384),(1461,262470492148165809933201719312),(1462,9076838537839242789065),(1463,1040453574143418569),(1464,25390246441303524251942918),(1465,1108007568553976009),(1466,58830852235300),(1467,2066283061726054572070),(1468,54432000286740),(1469,6174416941),(1470,468430992672219143),(1471,468430992873758767),(1472,486445941273698340),(1473,3837386691975651647561),(1474,3837377684772437008389),(1475,486445941273698372),(1476,1513259508011958288),(1477,468429892825489444),(1478,8523702366),(1480,468430992672546863),(1481,9076870067985376272585),(1482,8560194582591139094664),(1483,468429891147505700),(1484,572024229395554336),(1485,31434137529985090864611333),(1486,17614238560735380151456110419145769004),(1487,3837359659931050491912),(1488,108312969494662),(1489,3837377682025805750308),(1490,1044935730206638215),(1491,127008023158985),(1492,69825498431519),(1493,118210252169397),(1494,105011884277854),(1495,572024229395554366),(1496,11879301136),(1498,69826371084375),(1499,70730204196258027646017668),(1500,756674014751826021),(1501,269902968788186869195566759980),(1502,269902968788186869195566759997),(1504,33551602663459632861003820),(1505,9076843046387410460847),(1506,981902380337037398),(1507,6161680925769314107400),(1508,50583642480708),(1509,7969961825925885845624),(1510,117110270763165),(1511,31435871591491361164263432),(1512,1819515279198765102),(1513,116004651442244),(1514,122060287959111),(1515,8523368657784785150088),(1516,119860794826872),(1517,963857188186193952),(1518,4685945928214611927122),(1519,67076719550524),(1520,572010485164277791),(1521,40546200519853740955700543665076764820),(1522,122408425186410819356295234),(1523,119688342092277903713206338),(1524,14430052521),(1525,15704998065),(1526,1108007568553951303),(1527,103910023536708),(1528,6678189784575616131140),(1530,70125667467949770584162437),(1531,7248511067),(1532,8080520668436440973452),(1533,574473094970082794893887996036),(1534,609136625549358428175966994566),(1535,8560262142083443769477),(1536,31434764786843090300469265),(1537,1040453574210543748),(1538,8523726942),(1539,8117490733720443977873),(1540,936844940431990924),(1541,135802303979684),(1542,468429893161033801),(1543,12027664488512367419431),(1544,32946918275626545650696196),(1545,2211030262614319319231187575676989),(1547,3800281511003225767943),(1548,468430992672694351),(1549,1765480330611507246),(1550,436893149621911583),(1551,15905554492),(1552,16846110911),(1553,756690505815531560),(1554,8191282197671789592710),(1555,118760746164357),(1556,1108004270019092678),(1557,990895282651758725),(1558,50780751195580227617062952),(1559,14496997533),(1560,103912372445213),(1561,454910297112125460),(1562,3837377677628094857224),(1563,609136020532996765652872659092),(1564,69825498415133),(1565,69825498357789),(1566,3837377684775725768740),(1567,995348850271715360),(1568,69825498177565),(1569,53332622876704),(1570,1769493),(1571,118757189099653),(1572,855780147139395729),(1573,972895729294057607),(1574,950370032092782724),(1575,436899747228942367),(1576,1035950523265114246),(1577,14496702599),(1578,14497259701),(1579,13490094213),(1580,14290539747243178506192709895837499396),(1581,954862087519248519),(1582,118479379334138030998536222),(1583,14496997523),(1584,14497144967),(1585,9113515823514512384134),(1586,13490094215),(1587,2555846082366163931527589801771038),(1588,7674638263315883761800),(1589,73752887527039391577047172),(1590,436900847075713041),(1591,53332622876752),(1592,55313042265356193239851081),(1593,436900846606295057),(1594,959370086871089300),(1595,104465416839260),(1596,103365905211486),(1597,12684615772),(1598,103363824836702),(1599,1053946779027325073),(1601,52232909922324),(1602,144296340648633082010574631419854062665732),(1603,118758598484101),(1604,15053002574194771812358),(1605,1652879341253935148),(1606,436899747228540957),(1607,8117540287063193264261),(1608,74357719601440902302261449),(1609,1031427680908943508),(1610,1114133),(1611,954875284611965065),(1612,1035941177416278183),(1613,1031423831812767891),(1614,3837359656632179630088),(1615,968378385771675814),(1616,1040450275608510662),(1617,127008023134409),(1618,69218973125754595333799996),(1619,8449581680390569533588),(1620,1108004270019068111),(1621,11342610577),(1622,9002984002601856114836),(1623,549493036112338997),(1626,14497161351),(1627,2576128491667288936085707345477676),(1628,14430052487),(1629,11342610567),(1630,544965795038601236),(1631,1053945678710276255),(1632,117111478624404),(1633,70126220906298579530875015),(1634,391843957598109715),(1635,67075914219597),(1636,19949194611137382822494212),(1637,7674768869354344947848),(1638,923334691171475592),(1639,2597141),(1640,3837314627233714348040),(1641,65289927291497307614773383),(1642,13490266278),(1643,53332018872388),(1644,114358941221000),(1645,1108007568822436055),(1646,135252212498579),(1648,135254091743415),(1649,127005875388585),(1650,117110136520868),(1651,122609372602526),(1652,118761685704839),(1653,1031424932129833108),(1654,10773348927599706152964),(1655,14430052488),(1656,810740302977540228),(1657,8080619758073603588243),(1658,4464607518428148342854),(1659,1031424932129874068),(1660,3468379729814993813526),(1661,831924723608170158329017245737),(1662,954849442665644116),(1663,118759403692165),(1664,1040435979809603750),(1666,8523710524),(1667,2576128490155799620174094440783916),(1668,604186074354943536044875022504),(1669,15089819494550180372486),(1670,166075409255384171247969878629070812626950),(1671,927845989125062799),(1672,9002984002601856041107),(1674,67076383744045),(1675,117111478452360),(1676,436900846270406673),(1677,436900845800644625),(1679,117661972463761),(1680,414361955600842797),(1681,3210102794784923336711),(1682,12027736547755672788998),(1683,436899746289000465),(1684,53331213131793),(1685,900805697045774433),(1686,1765472083670319150),(1687,125906229543045),(1688,4464566973385440542788),(1689,1022438075987951764),(1690,7859258839086304477311),(1691,53332622811168),(1692,92919873962120),(1693,1103479775576621203),(1694,846773495492722782),(1695,436900846605951005),(1696,127005875388591),(1697,117658348167263),(1698,15906611322),(1699,846773495492517975),(1700,572010484694507549),(1701,119311306784854),(1702,1031442526463664276),(1703,4021858626415561875526),(1704,121502545199184),(1705,8560104498502420471974),(1706,1067469673342738564),(1707,10537205893),(1708,65977207676959),(1709,69826371133527),(1710,53332153114644),(1711,1044935730676441223),(1712,117111478722729),(1713,6678266345769281429577),(1714,86321663099000),(1715,252559716987521837668862312452),(1716,122610379243678),(1717,262463237744553761983627837444),(1718,1108007568553853107),(1719,9076870068535266042022),(1720,71335183682455599869984942),(1721,1071984268623061157),(1722,2576140873485902440565880637571116),(1723,16616688734915021052845882554951286790),(1724,119860593524832),(1725,262470492037476332790507159556),(1726,2150158271677700505475193753354244),(1727,3837359664329499680836),(1728,4685936896273862271023),(1729,999917878962176183),(1730,999917878961954963),(1731,3726494533608876089364),(1732,1067474069576982676),(1733,589330189420618157237992784041),(1735,14161526967),(1736,67103352950438944727679108),(1737,8707908163811694452869),(1738,810698514488557588),(1739,21103644598786066418149764104746098741),(1740,299614134230816775455837233205),(1741,572004986935435337),(1742,2028486098790218399601680219283477),(1743,3726512549656854413357),(1744,8560329705974398263431),(1746,19949194611138482535448580),(1748,119687567288493311217205314),(1749,1648378493358686257),(1750,382838957433856029),(1751,17614096571487847391846150224063021060),(1752,120960574890117),(1753,14905446626656480772140),(1754,549493036447842323),(1756,9076870068535266394151),(1758,53332018872340),(1759,963857190199500862),(1760,69825498636350),(1762,14966317118),(1763,963883583378350217),(1766,31435871762645741338026025),(1767,73753182900152593737392292),(1769,2150187984958800258232302042628102),(1770,9076838537839242788999),(1771,36573843213834234657816612),(1772,3800484190580187258921),(1773,3800308533151081603113),(1774,38386973855493776128679991),(1775,36573843430010865532084232),(1776,463904850171043881),(1778,2576168108165991834075945559752735),(1779,572010485164728400),(1783,14497259677),(1784,3726512549656854413353),(1785,1035941177416278159),(1786,896273505820680200),(1787,6678266345769616973897),(1789,270248416993779748),(1790,572024229798355023),(1791,55531444805705),(1792,1643872141999194156),(1793,274854124593013466932936212488),(1794,3837377684775725506565),(1795,4464575992130506661895),(1797,17613609726801645310645872814238875652),(1799,2576170584953281332432423753203756),(1800,7248535643),(1801,7248240693),(1804,436895898468458528),(1806,67076048461901),(1807,99516809379901),(1809,8117540287059636330629),(1813,554003234286264358),(1815,3800421123141765767187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3014195829711dd 0xdd61ba8ae291df 0x2436087837115c5 0x296c48ac87d1016) (w 0x13542e184f70a9a 0xfcc427886a9233 0x1cec35b89c90836 0x22427c4510e8a)) (q (w 0xfbc6bd49438f16 0x380c1ff4963878a 0x213c3c383c50056 0x14460284950f26) (w 0x213e49184d50a26 0xdc435489911141 0x21f440b88f5021e 0x2d8442788fe92ff))) (q (q (w 0x25fa427c55308de 0x27240938495180a 0x213c011841b11c2 0x11bc5b08a5b0aa6) (w 0x144c02884f709f2 0x23e448c892309aa 0xfe40f5897a909f 0x133c31284409233)) (q (w 0x23543fb89110112 0x1564427497f9212 0x202a427c4d509ee 0x15344868a758aca) (w 0x2b662e1893d1537 0xb6c354892d14e9 0x2b6447a893d14eb 0x181a56cc87d112a)))) (q (q (q (w 0x24344064b1d841a 0x1ad45d68326971f 0xe541304bb38d2a 0x2efe05283270722) (w 0x213c199855915b1 0x7c5cd484f927a 0x7c013822a95b3 0x18fc31e86889737)) (q (w 0x154c4428c0497e7 0x89c0288b610ac2 0x213c12c801f004e 0x248c26a851305ce) (w 0x221418c832a910b 0x96400f8027044e 0x15941738923109e 0x225453a8a9a910b))) (q (q (w 0x1d2a442c8850666 0xcac5ad8365052e 0x1d2a53aca57180a 0xc644cf4a9b855e) (w 0xf0c1de88d112c6 0x144c02886f30e72 0x277a60ac92309aa 0x1bb453a8c818c72)) (q (w 0x144c01480511b4a 0x135449180d709ea 0x2214173884f16c2 0x2644345830c910b) (w 0x6cc13382fa94eb 0x2d2e35f8b4a9963 0x32ce6588b630e95 0x125466fc6bd08a1))))) (q (q (q (q (w 0x2382681c6e50dc6 0xbec11586850bfe 0xe1c3a581b305ee 0x32ce5a58cb31a06) (w 0x267a689c2690455 0x27142f2896306fa 0x49c4ab81bb0366 0x248c2898051059e)) (q (w 0x135427b84f908de 0xa41e1889c933f 0x144c20d8c14913b 0x6e44cf4c1589aa) (w 0x11bc659499f92ae 0x1bdc37684f709f2 0x248c26a851300a2 0x144c0288b6112d6))) (q (q (w 0x1d22659c92309aa 0x29e268ec41b07e6 0x368e1158d8d8186 0x9be5b0826704de) (w 0x1792554c37d1551 0x17960dd82cf0366 0x23ba6d3c88510f9 0x3012477c55306b6)) (q (w 0x1d2c39f87490be2 0x8ac16882891962 0x6e401182f7044e 0x13e4491851300a2) (w 0x6cc4774cb189aa 0x32cc16982f705ea 0x13dc27c846f1962 0x23be5c684d50a26)))) (q (q (q (w 0x12543c985530a79 0xcac6028cc70312 0x3cc376896b0d6e 0x1445b088ef01f6) (w 0x2e3449184d50a26 0xd841c1874a8313 0x179417988ef8656 0x267c07d86ed1552)) (q (w 0x6244cfc2cf024e 0x144c0288da7171a 0x6265b084d51246 0x22140c4833510f9) (w 0x3dc0ce896a8313 0x221606b8b611426 0x1b7c32184950ebd 0x190e5c68681141a))) (q (q (w 0x1d743a0891f0e91 0x1d223a0c7150e2e 0x89c3a589190e7e 0x32ce0c185b49963) (w 0x24742f88b6b0dca 0x12346594da7923e 0x1d143ae8cb39a06 0xac46d387490e7a)) (q (w 0x1d040988b4b1962 0x13d45938b630aae 0xa40138b9b044e 0x2d844428259003e) (w 0x13542898051171a 0x130a3a0c92301ae 0x68460a848d08d2 0x284c3cf84f50b5e)))))) (q (q (q (q (q (w 0x2d846d286f70ab6 0x13542898051171a 0x1e7e3a0892301ae 0x12543af87cf1b55) (w 0xc640f785570dca 0x2e6c11384f5164e 0x1e7c00f8029004e 0x248c5b0884f0e82)) (q (w 0x6245c684d50a26 0x1afc19c86e28e83 0x155c659854e8f3f 0x11a46814557971a) (w 0x16cc2d78b638306 0x342c4b5855709ea 0x2d846ae80fb01e6 0x13542898051171a))) (q (q (w 0x99c11145579246 0x1d044cf8556982b 0x144c0288b8d16c2 0x155e0c4892309aa) (w 0x35c664802919ad 0xcd4199884f110a 0x248c28980510aae 0x6265b084d50312)) (q (w 0xfcc2abc75f0011 0xfe40d5474187de 0x1d041e789c90ef2 0x267e23786c90d12) (w 0x32ce2b085530f25 0x89a158c2b11535 0x1d2c158828914f2 0x37ea54dcb610dda)))) (q (q (q (w 0x106c44e4da786b6 0xd74369489d87e6 0x2fc1594db78d76 0x36366c682289b77) (w 0x2d845838a9b0445 0x36326e4c3611b87 0x1d140fd4d8d96c2 0x372e1f783f308a2)) (q (w 0x88a0c4c18911fd 0x6e44ab4dd183ce 0x2d846d14de381f6 0x368c10d8dba9b47) (w 0x1b5210dc25113ae 0x321427a8da388e2 0x1d2a642c6ed1966 0xa643a54dbb8516))) (q (q (w 0x37a616a8315062e 0x275c18d834102d9 0x29e405c82b105aa 0x11cc56088b703de) (w 0xccc27989c50892 0x59205ccb610dda 0x159426a851d0d72 0xd0634086cc82cb)) (q (w 0x106427a4deb8636 0x37b626a85130ab2 0x342c24684690861 0x13d45aa85af01f6) (w 0x1446f6855909ee 0x2d8426a89230a26 0x15640c444318312 0x67423485b09bdb))))) (q (q (q (q (w 0x2d8444e896b138a 0x37e6028802901ae 0x22dc2d881a114f1 0x2d844e2844908d2) (w 0x14412c8df90832 0x35c27a85130052 0x213c0c484d51246 0x57212ccded0862)) (q (w 0x248c27a85130052 0x22120aecb6109aa 0x1354491851300a2 0x37b412c833302ba) (w 0x9660c48431109e 0x370c228835b0a39 0x16bc326848d1a4a 0x15643e08afd13ca))) (q (q (w 0x3ec68580f30f1a 0x2dd428980511b7a 0x135419a81bb1246 0x106612c818916c2) (w 0x16bc1e581651af9 0x1f045aa84f502ba 0x35c28980510ab2 0x6245b084d51246)) (q (w 0x59620c884f04b2 0x6261de83f512c5 0x114428b812b1a15 0x3cc26a83bd0312) (w 0x1fca12cc5930b1a 0x4ac28b8419808e 0x164c2c684511a16 0x10c113443189aa)))) (q (q (q (w 0x106620c8517009e 0xbea3f9c03719e1 0x1bda427c1b306be 0xbdc1e587a105a6) (w 0x6ec27b84f910b6 0x164c4b58516910b 0xf2c1698493116f 0x135427c82f7110a)) (q (w 0x370a442c1bb16c2 0x49c28b4cf185a2 0xc7c0f78ac09a4b 0x4b42c982590a2e) (w 0x35f607982cf09aa 0x376c2fc82970ccd 0x1a246ce800903de 0x1134225853b0692))) (q (q (w 0x1f4426a82cf17e6 0x7bc36d884a9bb7 0x1142425c31f063a 0x1bdc47c8963116e) (w 0x2d8426a82d3138a 0x166c53885f8916f 0x2c3d4812503d6 0x1e4c3ae897b0dee)) (q (w 0x85c211496388a2 0x1e040d483cf0bf2 0x87410b82989bdb 0x6ac0f585f8843b) (w 0x87421183cf0ef2 0x37b43ba87510716 0x126c24c85910b26 0x1a2428b8963091e))))))) (q (q (q (q (q (q (w 0x6cc1ad86c9133e 0x22dc5f982f705ea 0x320c27b85610ab2 0x13545b0833509f2) (w 0x8a415784c48357 0x1a43cd81e90846 0x27243ae897b07ea 0x131632886ce843b)) (q (w 0x108c1e7877f0f86 0x124c24785170086 0xb441748b51043a 0x10640d98b610d02) (w 0x1dfc00442e9866a 0x13c21185f9079e 0x145c24784990086 0x1b244cf821d0d12))) (q (q (w 0xba45f982f506b6 0x15640d584190366 0x13e464184f70ac2 0x6ae26a8b61066a) (w 0xa2447c8cb11209 0x8ac34282d106c2 0x8c17b82fb044e 0x15840d580010372)) (q (w 0x13dc27c8c830ab2 0x6ae26a833516c2 0x27144b58d1d0a2d 0x1b4c31c84710862) (w 0x1cf4175868109e6 0x135417684190dd6 0x8765b080f301f6 0x10c4659896b05f9)))) (q (q (q (w 0x3ec26a84190dda 0xba62b08b6101e6 0x87427a855911f2 0x6ac26a833505da) (w 0x367429d8688843b 0x9644b585170312 0x2fcc07980fb16c2 0xbc436a42eb89aa)) (q (w 0xa440c280c285fb 0xffc11180730a2e 0x1d3c6e18a9b0e92 0xbf4179835b06c2) (w 0x1bec37983350b36 0x2d84375873d0dce 0xd6c6e48ac08187 0x25ac642851705e2))) (q (q (w 0x11c423980c30b06 0xf3c224844b08d2 0x1e343d888fb05d6 0x3ec5b08d0b0f02) (w 0xcd410e8bf301e6 0x30e0d584f309aa 0x27243ae825918b9 0x194436a425981f6)) (q (w 0xf3c3bf87c30523 0x123c28b80430846 0x3ec5b082590926 0xbc40d984f317e6) (w 0x14746d184d50832 0x30c20c82f1127e 0x6ac26a821d09e6 0x2eea12cc165066a))))) (q (q (q (q (w 0x15fc2bc86d508e2 0x10640d982f104b2 0x6ac5b084f30186 0xcd40b2821d17e6) (w 0x4c428b40c389aa 0x114438b84930b26 0x2d8426a8d0b001a 0x63a12cc0f301f6)) (q (w 0x524157828b034e 0x2c34486bb12f6 0x14c1fd804d0452 0x1c8c0958517008e) (w 0x2fcc5b084510e5e 0x166c35b84c48293 0x1d743e187a90292 0x2fcc5b08cb30ebe))) (q (q (w 0x158429b855909aa 0x5242c888fe8293 0xba40d982f104b2 0x13d42ac85370ac2) (w 0x3cc10e8bf30186 0xcd456881650356 0x193467840c389aa 0x2b042dd87af0d12)) (q (w 0x2794226853b0a2e 0x10c4174825912d6 0x106444280fb01e6 0x30c0dd883b16ea) (w 0xcd40b28b6109aa 0x126437b8dec8187 0x145c4b18127091e 0xd6c364899f0d12)))) (q (q (q (w 0xbd42ac85610366 0x13dc27c89571906 0xb3c6918bf31bc6 0x17e20a4c33509aa) (w 0xa2c6c6418f83de 0x24c00281e713a6 0x1b9c38182cf0366 0x1b2417941a796c2)) (q (w 0x6a434486bb034e 0x164c20f81a5031e 0x124c247849b0932 0x156427985611966) (w 0x1bb46858bf315a2 0x52407986e70e4a 0x2d8426a82cf1a46 0x376a0d3c3351bc6))) (q (q (w 0x23ec6f180f30de6 0x2fcc69181491a16 0x6ae19a84d5059e 0xd6c1588dd10e9d) (w 0x348436a81a305e2 0x166c23484710b6e 0xb3c19a8b6108a2 0x6cc148421d8f62)) (q (w 0x1124167833505e6 0x274c145822284b3 0xbc41b0874f03ce 0x6a434486bb04b2) (w 0x8742498499031e 0x69c27a8d7d0356 0x1bb43e288fb0e4a 0x3cc68586e70de6)))))) (q (q (q (q (q (w 0x2b440b28b610292 0xb3c6918bf31bc6 0x526061833509aa 0x79c4ed828b13a5) (w 0xd6c1b086f30e9e 0x6ec4ab82f301e6 0x378c5f98d230292 0x135419a80c3059e)) (q (w 0x106c43540c396c2 0x1ce20a4c5171502 0x108c46883cf0efe 0x123c28b8043009e) (w 0x145a0d3c0010926 0xfd403488d1009e 0x69c3af89c90e72 0x16c63141ab8002))) (q (q (w 0x164c0d58d7a843b 0x1d0c0a442598b1a 0x145a0a4c0d70e72 0x2d8426a896b113a) (w 0x6ac3af81490052 0x2d8426a8029077a 0xa45b089c90293 0xac636d86888523)) (q (w 0x2c82174c6230bb5 0xb5c15882eb824e 0xffc18b85168563 0xac1e28023044e) (w 0x2415886890dee 0x89a17ec59109aa 0x331437b802b0046 0x10c602388d0862f)))) (q (q (q (w 0x10c428b44c583da 0x1ccc375812f03da 0x1e0c0f783fe8863 0x1cec3bc84c5062e) (w 0x112c2278349079e 0xba62df82e88693 0x2512130c0a504c1 0x2943d1444f814a)) (q (w 0x1b2605289f4898b 0x280a1b6c0a506d9 0x2941b54703814a 0x1cbe052899686d7) (w 0x2c22009c0a50025 0x29400b4783814a 0x660528018802f 0x2faa3d1c0a517c5))) (q (q (w 0x2945db486b814a 0x22760528c7e910b 0x14e245bc0a512e1 0x29465f4539814a) (w 0x25160528d8a920b 0x1a22052c0a513ed 0xd0c344496385aa 0x1a1414b831a8687)) (q (w 0x7bc0c785f70cce 0x331456c80fc92e3 0x36c1a182ea932f 0xa418b86f703ce) (w 0x2c0d583438eea 0x15fc2c184511b52 0x145a4cfc5790b02 0x348c3ec83431912))))) (q (q (q (q (w 0x16dc340867d02d2 0xef42388e1d0daa 0x2d8406184d508d2 0x5942c0857f0b06) (w 0x267c01484f3042a 0x2d84061816509aa 0x267e2798b55042a 0x9245bd826b1655)) (q (w 0x1e343b1874506ce 0x369428b83ff0f0a 0x1cdc0e449f596c2 0x106407e826b0e1a) (w 0x1aec0b489f5000e 0x11c470e86d50b6e 0x267c0a4829108d2 0x160c06184d516aa))) (q (q (w 0x8540b285790afe 0x8920a4c02909e6 0x9ac0fd899f86a6 0x1d141b3824916f6) (w 0xffc3c2878d0ec6 0x3b45b08da50a2e 0x12c06047638afe 0x2dec1358065044a)) (q (w 0x1d9c39483670346 0x1c07e870f0e16 0x1b5435d81690ec6 0x11c42398e1d0b6e) (w 0x30c26a8469077a 0x13cc10a81650b06 0x4ea025c3330052 0x272420b80c18a66)))) (q (q (q (w 0xa40a48b550096 0x2d8428484ef09e6 0x5942bc857f01da 0x12e26a8cd7042a) (w 0x1ac40a4ca09177d 0x21f447b82db0d52 0x25aa387c89511ea 0x23423b1cb6101ae)) (q (w 0x31c28b804f0086 0xc0a063c41919da 0x3b4387478d8e06 0x1c3e10a80c30096) (w 0x228416d892d102d 0xd22468c9090d52 0x4bc0d5851707ea 0x2d84061816509aa))) (q (q (w 0x19424b5c333042a 0x14ec366851d04e2 0x1f14228821502ca 0x27d65b0896b0dee) (w 0x69c4e2835319a1 0x30c26a80f113ea 0x3b410a816516c2 0xa4279870f0666)) (q (w 0xe3419c86d0834f 0x14ec34481a90eea 0x9c468349f598ce 0x27d42c5893f13be) (w 0x36c66282eb03ce 0x145c249896b1992 0x59426a81a70fb2 0x12c10a8b610186)))))))) (q (q (q (q (q (q (q (w 0xa4279870f0666 0xd0a0d3c4f316aa 0x1ccc0d68789018e 0x166c3d487ab0f62) (w 0xef423889df0052 0x13540d384490896 0x8545b080c302ca 0x13cc38783330096)) (q (w 0xb3435489d0818f 0x220c5f989030da6 0x23fa0d3c6390c7e 0x31c0b281ad8b2a) (w 0x319a063c2150096 0x1e2629b8b610ac2 0xc4c5cd8dab0dc1 0x1f3c15886891992))) (q (q (w 0x265c3af800b03da 0x15942b08cb30e22 0x30c26a88fb0d6e 0x59429b833316c2) (w 0x8540b28789042a 0x1c3c06384f50096 0x12c47f42b189aa 0x8540b282b10b22)) (q (w 0x1c3e35d89628563 0x59402581ad0561 0x24b4408404b842a 0x6b616686a90aca) (w 0x12c4418bf31206 0x30c26a80c709ea 0xd94328404b842a 0x2df433e86cd0da2)))) (q (q (q (w 0x1d3437b8a810f7a 0x1b52063c4511392 0x11a423885b702d2 0x15fc5b080f1018e) (w 0x156410a81650af2 0x31e26a8cd70052 0x1c4454080d701f9 0xa45b084511392)) (q (w 0x31c46888888563 0x13541998559034e 0x160402580ed0186 0x33b23c4c21502ca) (w 0x1c3420c83770e6e 0x30c26a80fd1992 0x88a1bbc21516c2 0xc0c1d381b1055a))) (q (q (w 0x79416d87768e6f 0x22241c787371142 0x1b541ab83771c5e 0xa406382b108e2) (w 0x13542ac8cd7034e 0x160c02580ed0186 0x5942bc85810afe 0x23fa063c789042a)) (q (w 0xdde40582b194ae 0xb6c4c8892d06ae 0x23d443e88950d52 0x3b410a80c30666) (w 0x31c47f4737818e 0x1adc70e82908eef 0x1ddc2ca858b0b22 0x59426a856509ea))))) (q (q (q (q (w 0x1dde39b82150186 0x205c3c4c3711321 0x1e2440547ab9142 0x1aa43d54789912a) (w 0x1e223d8c87d1212 0x21f43c4cb8f0d52 0x387414884f50a9a 0x16542c585910d6e)) (q (w 0x30c26a87770f62 0x31c076821502ca 0x12644b842918e6e 0xd242cd4777831e) (w 0x31c3bb849307e6 0x23ec21887c90f52 0x159427a81650dee 0x30c5b08ad91992))) (q (q (w 0x7bc6628a91042a 0x135439b82910096 0x63405c8d8c818f 0x145c2348473030e) (w 0x4b412c83211502 0x2b64664816509aa 0x2a4410a80c316c2 0x13d406381ef198a)) (q (w 0x2a4456c8cc90aca 0x135414881ef198a 0x12c10a8b610186 0x6b40d3404b8e6e) (w 0x12c4418bf31206 0x3b410a80c309aa 0x1e1c0f782fc8097 0x357447f40b9862e)))) (q (q (q (w 0x4c41f40c78096 0xc9c10e819a831b 0x69e16d83970646 0x1e220d6c8010ff2) (w 0x8542a681ad021e 0xe9c13b8c2a835b 0x16c1b58261107e 0x66c150814f029a)) (q (w 0x20741cb8323032e 0x15340d688710ffe 0x1d7c0d580b8835b 0x30c26a88fb1966) (w 0x5942c8858b16c2 0xccc2b086b7042a 0x6ae354892c8173 0x240c40882cd1106))) (q (q (w 0x13e40d680b917e6 0x30c26a893d14b6 0x16542c0804b0aee 0x12e10a8165018e) (w 0x1f7a05cc2af16d5 0x6c418180c79a3e 0x10c0d6c225017a 0x1340d6421d8092)) (q (w 0x2e410e8517008e 0x5ac4bd85b703d2 0x14241ab836502d2 0x2282026c0ed16c2) (w 0xabc063838f0c8a 0x1dd41c580490532 0x1d7c3e7866308a2 0xe9a024c1e916c2)))))) (q (q (q (q (q (w 0xab4444838f0e06 0x12428b8047044a 0x19344bd828703d2 0x142402686d50b9e) (w 0x381c5ad80ed16c2 0x15fc2bc8da90dda 0x13bc47f8b610b06 0x3c410a81650186)) (q (w 0x12c4f2883b01ee 0x2cc2024c4d509ea 0x1adc47d89df05b2 0x135427a8b5b0092) (w 0x8545b080c302ca 0xd9a024c0f10096 0x2dfc4cf404d8bfe 0x173c326891912f6))) (q (q (w 0x1a2435d804d0daa 0x36c28b8dd30b76 0x1da407e800701ae 0xf246d484510e16) (w 0x15e466b83cb0786 0x2d8406184d50afe 0x3b4025821502ca 0x1a2205cc8ff0092)) (q (w 0x1c442e280fd01b6 0x2e435b88fb13be 0x59426a84f50796 0x12c10a8b610186) (w 0x2b82024c93d0092 0x2cc205cc293051e 0x1bc45a940c78d8a 0x15642b2891481b7)))) (q (q (q (w 0x85406180490a9a 0x2dd2024c04b0b86 0x43c1b883030362 0x20442b28b54835b) (w 0x30c0248883035a 0x1b4a024c04b042a 0xd0c1c685c50672 0x163429d858b0eea)) (q (w 0x79c0f78dd30c6e 0x2d840038cc505d6 0x279427b883b0666 0x1354025804909ea) (w 0x7a610a81650926 0xc840db8dbb0451 0x7b420c804705aa 0x3f4664870b1a46))) (q (q (w 0xf2c3ec851703d2 0x30c26a84f709ea 0x124199821516c2 0xdec63341e98096) (w 0x2e5a10ecd0712f6 0x374c1e1821d036e 0x145c0f381ef0926 0x1c0938cc505d6)) (q (w 0x20ec1998b6109aa 0x14dc2ac804b0092 0x37a212cc21502ca 0x1934063870f1536) (w 0x9de5b086ed0b8a 0x9bc1b380930435 0x1d943ab87050d9e 0x174c33e8b610dda))))) (q (q (q (q (w 0x164c28b81a504ee 0x124c247849b0932 0x106437687291966 0xccc0b28b6109aa) (w 0x30c2ac80491076 0xf2c0f48259042a 0x1b3a10dc04b0786 0x3634145831b0d02)) (q (w 0x126c2c981e7034a 0x1d2c049804d091e 0x1c1439487651966 0xccc0b28b610dda) (w 0x85406185591076 0xf0c1e581e904b2 0x172438785cf036e 0x1354024804b0436))) (q (q (w 0x8741c08c66809b 0x1a0419084930c82 0x4bc69181ed0a2e 0x86c0db85c9009a) (w 0x20ec1998b6109aa 0x14dc2ac804b0092 0x13610a816503d2 0x135410e88b9028d)) (q (w 0xccc10a8b6102ca 0x24e02580491076 0x1cb405fc1a5017d 0xaca0a3c74f16ca) (w 0x1c743ac8725017e 0x51c1a280df0e3e 0x126c2c985170632 0x79c0498493091e)))) (q (q (q (w 0x7c012825f15b2 0x1b2c34285bb1992 0x175420c86c50c9a 0xccc5b080c30bae) (w 0x8540b285370ab2 0x13427c81e904b2 0x96025804909aa 0x3f428b87b30e11)) (q (w 0x13e401280270fb2 0x7a429b8259009a 0x2d84061816509aa 0x12c024883b042a) (w 0x1d2c0f38dd6804b 0x1934387804d9536 0x2d8437683330b8a 0x1bb4199804c8127))) (q (q (w 0xd94369404d96c2 0x36dc2e9804d0cfa 0x13619984190126 0x20ec2e78e110f25) (w 0x1345b086ed02ca 0x13d453180f101ee 0x854012856513ca 0x24e024804b09aa)) (q (w 0x37aa05fc5650da9 0x5a40b58d8d0516 0x24c247849b017e 0x2d84376874b03ce) (w 0x1c3c0db833302ca 0x3dc02685cf0b92 0x8544f28a6301e2 0x942b284d509ea))))))) (q (q (q (q (q (q (w 0x348a049c04b0092 0x1342e780930682 0x279427a80f101ee 0x1354012856514c6) (w 0x9602580490666 0x298c36980ed1c3d 0x6c40d688110aca 0x18e431f888316ea)) (q (w 0x85406184d5004a 0xcc469140258096 0x12e6858049859e 0x1c0a026c9e511a9) (w 0x5c0c6409383fa 0x19542ee40bf8032 0x177a061c631039a 0x51e31881cd0caa))) (q (q (w 0xe9a0b2c0430845 0x1eda0c6c44f116e 0x91a0d2c0130032 0x12a0d6c905039a) (w 0x2df40fb404b89aa 0x7de34082f283d3 0x7e210dc7510351 0x7dc368421d8bde)) (q (w 0x966426886283ef 0x1f5a12fc5bd06e9 0x25ea137c101021a 0x874344427796fe) (w 0x1aa40e889f2843b 0xe741cd82608523 0xbf607d876285b3 0x24f418bc0ed1099)))) (q (q (q (w 0x14e21a1c50909de 0x1ae429e4349829a 0x202c137884c86eb 0xe761718ce28737) (w 0x9820d2c0170349 0x15641a143c98722 0x10c62ad88168687 0x94437834311fd)) (q (w 0x1a8431588c28687 0xb6c671447399c6 0x310c0d0815c8937 0x160468f87dd0ab2) (w 0x3b4012850909de 0x218a0aec02510c6 0x576012815d1aba 0x3314175828f03f1))) (q (q (w 0x5760ae834283f3 0x5e40c6c14f0319 0x121416380a28a73 0x113c29c8175074e) (w 0xe0c10e418d831a 0x87618e831f0db6 0x31c34485eb0011 0x1b7c3cf8831067e)) (q (w 0x17ac6e940098d6e 0x190c063c1890d12 0xa5c0288389024a 0x12541d5875f0ee6) (w 0x62626a85130dbe 0x6240938315018d 0x14424a875f0012 0x13e428986df0756))))) (q (q (q (q (w 0x24f449185610aa6 0xd0c26a86b70656 0x31e45b82448013 0x9428484ef04b1) (w 0x96652b880a8313 0x6261a185810311 0x43c405433f81da 0xd0c2c08a5b0312)) (q (w 0x22dc1234189867e 0xcfe0e888190c66 0xd0c2c0818910f9 0xf261ca83c88313) (w 0x14e60ff8079047d 0x2132004c0ed0011 0x57429dc50909de 0x91431881e282bb))) (q (q (w 0x240ae458d847e 0x7c21040098312 0x36ba0aec3c509f2 0x20c3dd4189878a) (w 0x16f613682f28b37 0x172616c89e904c1 0x202c426898904dd 0x135428484ef15a2)) (q (w 0x16042ca88290012 0xd0c2c088950686 0xd0c012858110c6 0x3ec3768cb28bd7) (w 0x18de27c84f501e6 0x156444a89870735 0x2b441bc850909de 0x3ec6b5439b89aa)))) (q (q (q (w 0x13dc68a879f01e6 0x14414b839b127e 0x2d844918513180a 0xd0c26a86b70656) (w 0x218a1cdc5eb0012 0x1906012839b0ab2 0x16bc6858b6305f9 0x190427a84f70b66)) (q (w 0x2164004834310c6 0x248c26a851300a2 0xe6e2f580250736 0x1a240d48d991b3d) (w 0x1b6c1be87470f42 0xc7439e8745051e 0x14441f9821d063e 0x222c167833109aa))) (q (q (w 0x107a2f5c591061e 0x624228846b88d6 0x145c0ae81270dee 0x135402480250bd6) (w 0x241cd830f1116 0x5761a185910b16 0x1e2c34485ef07fd 0xc7c18e87430db6)) (q (w 0x8762c88511043a 0xbdc237802b1af5 0xe0c68145eb89f2 0x9ac37b86ed0e96) (w 0x18da320c79f0056 0x17aa31bcc05092a 0x145c093808d192a 0x16440ae88c9043a)))))) (q (q (q (q (q (w 0xcc401285810b16 0x222c26a8049059e 0xe6c0048343061e 0xbd4237864082bb) (w 0x222c16784f905ee 0x49c18b821d861e 0x13bc0ae894d1246 0x135402483310a12)) (q (w 0x5761cd80090686 0x57427b80ed0a75 0xdf4477415d89aa 0x218a18bc32b127e) (w 0x5741a180250b02 0x8742798636804b 0x49c4a684d50092 0xc3c44580251246))) (q (q (w 0xe6c00483430662 0x3ec376831682bb 0x248c093815d09ee 0x222c26a8049004a) (w 0xe6c0048343061e 0x1b7c2c088f88013 0x24012c63b0c7e 0x1082004c009122e)) (q (w 0xb6c0a4415d93fa 0x87613880da8293 0x371c1224317852e 0xe6e00e86f28687) (w 0x63229dc5811245 0x4661b8811912c2 0x21322f5c66b0c05 0x2426a84ef153a)))) (q (q (q (w 0x34ec18346378a12 0x41e16f8107029a 0x107a320c079117d 0x18c4123464388da) (w 0x1b4e2ac8bf08d8b 0x1f1a36dc5591bb9 0xdb4181470580f2 0xf46aa436d821e)) (q (w 0x2612388c5e10bba 0x18dc443471d8ab2 0xa4c37046378012 0x1d0e0a888b48e6f) (w 0x1d5e32983d50bbd 0x1da66498aa70e21 0x1dd613080a50bd5 0x24d425588b70685))) (q (q (w 0x814671847305c2 0x111c25084148687 0x196c30244ab8886 0x1e2601589a28eef) (w 0x25ea3d0ca6d0769 0x2c2a3d4c5610aa6 0xa3c3b847b186ae 0x19423ecc31f0f67)) (q (w 0x118c2d748319c02 0x22e60a8817688c7 0x23461fd83f91af5 0x357a3bbc3ed0eed) (w 0x71a477c9870746 0x1d0c0cb48fb95ee 0x2466208860a8e87 0x361a4b0c0f9102d))))) (q (q (q (q (w 0x17924b1c32f059e 0x12f421245e58372 0x25c6156822a92d7 0x2ac24c3c05d0821) (w 0xeac0c449978982 0x267e33486048313 0x14524d1c0af04c1 0x2146ab49d1825e)) (q (w 0x4ec21c813693eb 0x27de04689a68873 0x17824fecd1f0fe9 0x23d2501c3dd03b6) (w 0xc42504c8630c3a 0xb846804a57866a 0x2a465dc890894db 0x2a6e43f861d10a9))) (q (q (w 0x142441a8d43150d 0x97607c825c953b 0x1da2558c3971051 0x10144cf476983a2) (w 0x2b063348b44933f 0x35ba15ec2bd14c1 0x28445a4a618d62 0x2bde0bc817d02a2)) (q (w 0x2e02584c6691921 0x7943bb4b218c26 0x2cae5e182608eef 0x5d24bbc62312ed) (w 0xb6426242838506 0x2d1625d85b49663 0x282a5a9c1b305e5 0xec2f04a0b821a)))) (q (q (q (w 0x2d8e04283dd0272 0x8a25b5c54902bd 0xaa448c4b7f80d2 0x33f2057c0b1015e) (w 0x1abc5c940b18222 0x24662968a448553 0x1d5a522c2db1a5d 0x18a44cf47578c5e)) (q (w 0x211e3098846933f 0x2f0a501c6a91405 0x18a45844b818d62 0x2bfe1d78afe9613) (w 0x27125c7cb611991 0x185c6ef49c58756 0x29e65b08a789727 0x20e2470c3ad11c1))) (q (q (w 0x18746eb4b97865e 0xeae1d589c8976f 0x1d024e4c3ad1ba5 0xeb446843b18762) (w 0x1da635487688e83 0x2142057c2a1015d 0x7cc4ff48518d6e 0x1a7634e8bb291a3)) (q (w 0xd0a003c00703f1 0xfd46e541f98c56 0xfd619785e48687 0x23822f2c6111621) (w 0xd8c6d64611808e 0xec631e83b091c3 0xd0a1a4c1010691 0xcc46cb4343875a))))))))) (q (q (q (q (q (q (q (q (w 0x2c460f28a4093ff 0x11125d9c4a10c01 0x2aec2e44bb980f6 0x5440cb45c985b2) (w 0x2f0e07c88009577 0x2f8e40280f910ed 0x5d25f5c9611111 0x22a442e4bf1829a)) (q (w 0x219430788669857 0x185c47b4c5d9086 0x186c4324c6390c6 0x2442615c8a91856) (w 0xc9a633c86f0c2e 0x244263fc6970d42 0x2202642c9090c1e 0x23da644c87f0c1e))) (q (q (w 0x17a4289496992d2 0x186c30788cc9923 0x232c30a89009927 0x371c4a24c939926) (w 0x96e12d866b056e 0x16d20fdc04503f5 0x1e0c06742b7946e 0x1d260dc8748928b)) (q (w 0x98251bc0ad0335 0x16fc6e74cb1853a 0x16fc0e98a1e997f 0xee41da88c29993) (w 0x334616982f49187 0x162c26d86bd0a79 0xd641af874e99af 0x338e170832c86bf)))) (q (q (q (w 0x257a676c2d105e9 0x42441f47778eee 0x28860848a2099e3 0x4bc18f80530a31) (w 0x5c00c83b299fb 0x144a1efc3e507be 0x121d6c3ad075e 0x222c16781bb0366)) (q (w 0x136c28a4d01861e 0x1b9c38480fe9a07 0x4ac5744d0b96c2 0x13745a64d1d8dda) (w 0x1d8c26e8514969b 0x79c4e947639a16 0x2a242894d2f8706 0x1f5a544c9290dca))) (q (q (w 0x190269dc105022a 0x129400b46418106 0xa3c3a84d5588f2 0x33141758b4d1096) (w 0x21141fa84dd024e 0x255c52c826b059e 0x2d0e0978b429097 0xbea425c2cf1096)) (q (w 0x13124dfc8a5137e 0x3d43794d5f8792 0x37c21afc35f01de 0x3d44be4d6b859e) (w 0xbec1698b709adf 0x1a64351832496e3 0x35ee0968518864b 0x26e60c989b90335))))) (q (q (q (q (w 0x2d926bec1cb0609 0xeec4464d8b8512 0x6f41e385d49b1b 0xfcc48845d58c3e) (w 0x366634c85049b2f 0x1d3a6cec06f0fd5 0x139c6264d9f86fa 0x14c46d885010272)) (q (w 0x2ee62988bb89b4b 0xb26d6c96d1b49 0x13f2016c0cf04fe 0x2d346854daf8a62) (w 0x36be1ec8dae9b6f 0x5226ddc531194d 0x49468e4dc9822e 0x2dc44524ae995d2))) (q (q (w 0x22725b8c1bb1be2 0x2e3448b489d84ae 0x1b7c14b86649a3b 0x373e33f89291b97) (w 0x144c28a80511391 0x3746088880e9393 0x13126e9c11109fd 0x1de2262c397113a)) (q (w 0x7a428c489d8dce 0x375e48e83f30d06 0x342a372c3870dc9 0x4143e34ddb804e) (w 0x23431984469bbb 0x24da6efc3d90a62 0x17944854937824e 0xa4c60d4de98c76)))) (q (q (q (w 0x37a42f28aa10eba 0x107c01183d09837 0x13746924de98846 0x8c03886fd0dd6) (w 0xfcc0fa841f0846 0x8c2eb407196c2 0x186c40646fd8042 0x244430a88d49a4b)) (q (w 0x220430a88769bd7 0x31c1c88a6c9bdb 0x29b62988dd2818f 0x1c12597cb2f1501) (w 0x1c16546813f020a 0x374e26384cb0025 0x297e52f83190bf1 0x10426fcc67d14a5))) (q (q (w 0x37ee300860300be 0x176610286b10bb1 0x37c2700c0d71a15 0x16d2701cd8706be) (w 0x502704c4c10342 0x150c2b74e0d92da 0x5f40ba847b1c2b 0x6ec5ba4e1781a6)) (q (w 0x2145344b759206 0x386e2968dee94d3 0x15642af88df1022 0x148a640c8f91902) (w 0x12b40cd4ce199c2 0x18ec30b85f49c3f 0x185c2f94e218c7a 0x2b4e3348ad29c4b)))))) (q (q (q (q (q (w 0x245a713c6910a3d 0x33d2640c8ed1902 0x35ca31ec63d0c76 0x95422984cb0cda) (w 0x35ce0f38e0a99eb 0x1e4c65985551a15 0x242705cb610dda 0x11c4328409188ee)) (q (w 0x123c341851288ef 0x17c1074e299832 0xd52716c6030c02 0x28a34ac6950d36) (w 0x38be0bd8179006a 0x2184478861d11d1 0x38ce35985249c63 0x1692713c68b1c4d))) (q (q (w 0x151629085250a8a 0x38d61ec86330bbd 0x7445228ba50f75 0x183424d8c930c12) (w 0x21ec31b896c8937 0x1f7c0448876948b 0x38e61cb895a9c6f 0x32b25a9c36116a5)) (q (w 0x1d8a71dc6930d46 0x154422847639b6e 0xed41db851e9c7b 0x39061b5817c9c7f) (w 0x21aa721cc3b100d 0x162c48e4e4585c2 0x11e46b84e4789b6 0x20c4614e4988a6)))) (q (q (q (w 0xe741028243174a 0x2c8413482229187 0x14dc2894ba5836e 0x11bc235453789b6) (w 0x16664a7859888d7 0x253e27f854d0da9 0x1492725c319125d 0x138c359891918a2)) (q (w 0x173c4a74c518a5a 0xfc420f494f8776 0x3ec62c4e4d9832 0x25ea62cc2cf01e6) (w 0x3cc0ef4e4f8926 0x3cc26c84f683bf 0x394e16583a69ca3 0x16da50dc1ef1435))) (q (q (w 0x104a0c3c5af030e 0x281427b4e558942 0x39662c385ae9caf 0x29b272dc52d0a3d) (w 0x303c2f94e5d8ada 0x15445fb45f38bea 0x120423c80d297ef 0xe5c196447987ce)) (q (w 0xed42944c0f8d66 0x148272fc577076e 0x9e45374e618a5a 0x144a537cd890bc6) (w 0x35e26c4c4db1c22 0x19fc28b4e118aa2 0x399608a85029cc7 0x399e08181130f99))))) (q (q (q (q (w 0x4da63ac11718e9 0x15946b14e69821e 0x1fc03a87cc9cd7 0x1e404187cc9cdb) (w 0xbe651282f89cdf 0x2b42512ca251be1 0x18842114ad189aa 0x13041fe88d49ce3)) (q (w 0x1c1c0a5816d0122 0x16dc23684510e46 0x1ae45ad88c1122e 0x1b540fb826d0da2) (w 0xd8c6ca80ef01ea 0x15fc0bf855f05ce 0xa642f386628123 0x32ac0f280a70422))) (q (q (w 0xe2c1c783230336 0x1bb402080491142 0x36a43b687c9050e 0x230448b875d12f6) (w 0x29e2bf857702fe 0x8a41fd83f314f1 0x21bc6338b070bee 0x52e48888c1122e)) (q (w 0x25dc0a580870d89 0x192c4848bb10d4e 0x19fc33e8b5b014e 0x9b40d886d10d72) (w 0x3d436a864903ee 0xb9c1b18d9501de 0x2440d087f70abe 0x37ac5be8a808123)))) (q (q (q (w 0x170c71a8d7711aa 0x29e48882151182 0x2424642864b04ed 0x245c488891f014e) (w 0x23844728b5b1182 0x1ae433f867d0d02 0x7dc13681b10da2 0x365407786d50c92)) (q (w 0x52e2af82e706c6 0x5b6353864912ed 0xfcc46a85311949 0x24446338b070bee) (w 0x21bc0dd890902da 0x1b4433e88c1122e 0x5b636a826d0362 0x1d0428980911a85))) (q (q (w 0x29c0a589090c96 0x1a0428489171222 0x1b4435c867f0cfa 0x1b54324826d0362) (w 0x3b407a80ef02da 0x23940fb82e71b2a 0x157c1b18b5b11c2 0x1e146bf84628123)) (q (w 0x1bb437587931b52 0x18ac46188a11a46 0x245c2e685cf0c96 0x29e2f381b11182) (w 0x29c48486a7197d 0x3d4077816d0122 0x1ae40d8864901da 0x1b546ca86810cfe))))))) (q (q (q (q (q (q (w 0x2d6c36888e503ee 0xb9c2af88e106c6 0x29e4aa84f48123 0x52e25e855d0b6d) (w 0x32a0b6c40d15a5 0x176a13bc0d3094e 0x167c66d438b8ca6 0x2efc170826087f7)) (q (w 0x14b463086fe87fb 0x118c4ab88a088c7 0xec08287190f8e 0x246c0d888e501da) (w 0x118c296813a88c7 0x12a41ef446391ca 0x138c60185250a7e 0x15ac00945cd8d5e))) (q (q (w 0x1c1409d46638ada 0x1bfe2df88ba8d8b 0x57a382c3c905dd 0x9ec38247078a86) (w 0x75c6af470582fa 0x35ca3a0cc671522 0xf6417448bb86b6 0x1a9c633862111aa)) (q (w 0x230e4378a91042a 0x16dc2d9848f0985 0x25566a18d1a923f 0x12dc3fb808701a5) (w 0x9cc13d85af1a36 0x2c42139c8d503c6 0x357c19189111bd6 0x228413981cd0792)))) (q (q (q (w 0x1fda139c8d50b06 0x346c5d884b701a6 0x9cc01880370b5e 0x266a01bc8d50b06) (w 0x1c14139c36b0742 0x15342af88170222 0x22840ad8531006e 0x377201bc6c511fe)) (q (w 0xc8c11781370076 0xdc41a838f1312 0x56c44483311142 0x118c479891b11ca) (w 0x1b163ec831c806f 0x24944e383570319 0x6c456d814d1142 0x6344aa8834831b))) (q (q (w 0x1e404387c70fee 0x23542ba8137045e 0x24440b81111982 0xdc47f815b1112) (w 0x246c472846311e6 0xd6c0cf8b64806f 0x153414481f70b66 0x230c0be822b044e)) (q (w 0x205c131827d04f2 0xb9c04887f303ba 0x20d443781b1122e 0x24b45558816831b) (w 0x1d43e3810b01d2 0x14c446a8d1b0fee 0x63444486ab0276 0x2f6a074c063106a))))) (q (q (q (q (w 0x1aac3d5855f033a 0x21bc52b83331112 0x1b4685410b906a 0x42c0748136831b) (w 0x246c47280371a86 0x365a074c46311e6 0x13041dd8e7105d2 0x1d446a87f7132e)) (q (w 0x230c0a687c700f6 0x205c353827d124a 0xb9c04881e103ba 0x182a085c06310de) (w 0x2a7c02c81e18ce2 0x149c35089110f8e 0xdc449681ef13b2 0x15d60f288170f56))) (q (q (w 0x2d6c5bd8d2916c9 0x89c14485750abe 0x14c446a86210456 0x42c44486ab0276) (w 0x18c43781b1122e 0x2c42085c8ff026e 0x191419188d50aee 0xe3c29881a70e82)) (q (w 0xccc09d88891142 0x3a40bf810b14ae 0x23fc472803710de 0x3a623188f31236) (w 0x3a60748031026d 0x44419a8091102d 0x239423188f30e32 0xde01b886f1236)))) (q (q (q (w 0x24641a855f1919 0xde47f803701d1 0x3992074c46907a1 0x44440b410b87b6) (w 0x11a62b5850088c7 0x15d62ac883d0b6d 0x20fa322cbe50e9d 0x100c009467180f6)) (q (w 0x11ec05f4705910a 0x78a3a0c53f0946 0x25b428047ab84aa 0x1f66277854d0abe) (w 0x10823f9c5891039 0x1bc5c9488587ee 0x2556498881c9187 0x36a4ecc2d51ae5))) (q (q (w 0x3382555c37d0706 0x15dc2c4881d072e 0x318632d8c0495a7 0xd44352854b0c8d) (w 0x3014549851286a3 0x1acc1c88ce28a97 0x2a4e25d85ae8c8f 0x3aa646ca45026d)) (q (w 0x151c3524ca585ca 0x140a072c0e50a46 0x138c07285010b9a 0x3962df86af0d4e) (w 0xba20b6c6af02d9 0x5b405f83df0ca6 0x3684664883f01ca 0x37b431085bf10aa)))))) (q (q (q (q (q (w 0x151e353860d10ee 0x2dbc20387410879 0x10f43a085208b9b 0x93c08a8460997f) (w 0x10243cb84cb017e 0xf646a6824b197e 0x220430b88551bbe 0x151c1ec824b0b9a)) (q (w 0x257464445478c1a 0x14b4271854715ea 0x39600880e48a8f 0x7742a6803b0a09) (w 0x1784324865513be 0x188c2df86a705d2 0x17360cc883e8077 0xfa265fc6b30a51))) (q (q (w 0x10bc72a43e98d4e 0x540088c030a42 0x5640a685728023 0x1fc03a883f032a) (w 0x32623d87410192 0x3ac34d8df50a51 0x14b42b8856f02aa 0x21ec2758011026a)) (q (w 0x20744438621189e 0x1d40648855107e 0x153425b808700fe 0x21dc031847b0e82) (w 0x138c72d401190fa 0x5562978d828193 0x147a0accde71111 0x35cc18f442f8a5e)))) (q (q (q (w 0x222228fc68709b2 0x4342304c4f9262 0x103c06281750202 0x162440e8529032a) (w 0x1abc49f83570b5e 0x1d0443e85410a86 0x117426884b70a9a 0x22242b8847b0ade)) (q (w 0x1d042b7854116da 0x336a5b6c6af08f6 0x322670c6af0a5a 0x1d0467080bf0942) (w 0x3265b686af08f6 0x21ea5b6c5811111 0x153425b80c902b2 0x335442a40c990fa))) (q (q (w 0x21fc24f81e503de 0x1a5c4ef86490bb6 0x14bc66d88890d16 0x10b42a0815510e2) (w 0x15341f68705084e 0x324440847b0e82 0x5663a0852f0a42 0x109e72a80a90329)) (q (w 0x10b607683bd09f5 0x16141b58e170eba 0x65c44482a5018a 0x20740d18727032a) (w 0x1d042a6888310e6 0x56400880b710ee 0x21e40b085430a6a 0x162444440118ad6))))) (q (q (q (q (w 0x132405f8011018b 0x1482008c2cb08f6 0x674296881d084e 0x3243a087ff0ae2) (w 0x2fc2a1801102b2 0x16dc2d7847b0992 0x15ba008c54d096e 0x134422e84a11cc2)) (q (w 0x56423d87410022 0xfc40c4401190fa 0x22246f3887c8193 0x153425b801110f6) (w 0xfa42804011910e 0x15dc290415989fe 0x16ec5808246884f 0xe92250c87f1102))) (q (q (w 0x12822a0cadd03de 0xe142a088550592 0x151c05f859f103a 0xeec1e98437086a) (w 0x13f4444888710e2 0x15dc251868b0d66 0x257429085251102 0x14ac27180110496)) (q (w 0x10d60468ae50497 0x2fa21bcb7d182d 0xeaa05fc59f0b42 0x2ac01644a18052) (w 0x214626402d8572 0x2b9605f85208e83 0x339a5bec105107d 0x27c2444c1788a6)))) (q (q (q (w 0x79453f43d787ae 0x3136297842694ff 0x10d62a0843510a9 0x7241e2802709f1) (w 0x283e1de8a0e8a83 0x1b8a0b6c62302d9 0x125420f4ce19b96 0x338e2c284b90dbe)) (q (w 0x107c21280470801 0x161425c85ae8803 0x1b3418b8c0499cf 0x1adc195893f0672) (w 0x2060408b3c862f 0xb1c06884b700e1 0x21ec6f68d290fbe 0x13bc29685311296))) (q (q (w 0x5410a81610242 0x81c440805b001e 0x21f4443820310e2 0x1c653b8079026e) (w 0x6b44448a7b1039 0x29143068c890592 0x6b6443852f10f6 0x17dc26c84d70191)) (q (w 0x15645bc84f709f6 0x25b40d688771bda 0xdac53b813701da 0x1e402088830ffe) (w 0x81c44081ff03ca 0x21f4443820310e2 0xad42c6407180e2 0x1c403c800f04aa)))))))) (q (q (q (q (q (q (w 0x3241b582ee8193 0x18c412240c98ffe 0x1c403c80c90746 0x30f44b68cba8193) (w 0x16ec164823f0362 0x21dc6f680c910fe 0x2204443807100f2 0x1c4c0388079135a)) (q (w 0x26aa064c07100f2 0x6b603880790c1a 0x78c13d867701a5 0xb1c122823f0c62) (w 0x1e40078d290fbe 0x4fa038c0c900e2 0x21ec31b80711296 0x482038c1ad00f2))) (q (q (w 0x5409b813f0a5a 0x1c443e41ad801e 0x3240b08079035a 0x3262078ca080e3) (w 0x1c120d6c6b319b9 0x14945b980eb0a92 0x1a4c34584ff07a6 0x7fe271852b0a02)) (q (w 0x2fc40e83850869 0x10fc2bb83d31112 0x328c12588810a42 0x2b34204887100f6) (w 0x92e43b852b09c6 0x388a177c11515ad 0x344441f4435822a 0x1a2c21082ef0776)))) (q (q (q (w 0x2b94459852307da 0x18c29684e3017e 0x55c0c889448b1b 0x20fc0828e3b01d6) (w 0x1f7c03a807f1b22 0x15b424287ff1a52 0x138c20b858d08a6 0x14b440e80110a8e)) (q (w 0x2b943458cac890b 0x16ec2fb83ed0a4a 0x93c08281ef10fe 0x328c42a883f1102) (w 0x21dc125808d010a 0x14b4271881d090a 0x21c462788710a8e 0x163417188028b1b))) (q (q (w 0x328c41f810503fe 0x21dc125808d010a 0x17320ffc52d09c6 0x15dc68d424b8a5a) (w 0x14b403a88b30fbe 0x15dc2da458d83fe 0x1a2c260819f0a46 0x92c03f82ef0fbe)) (q (w 0x14b427181ff0b1a 0xfb4210424b90fa 0x1a2c1dd852505df 0x1636271850109fe) (w 0x1643ef84271c11 0x25b4082883f18a6 0x7fc24284350b1a 0x13bc2a3824b10fa))))) (q (q (q (q (w 0x7fe44380630a5a 0x7fe0ff852d027d 0x33c2125c6af0a45 0x55c58a44278236) (w 0xa5c3cf838882af 0x1dcc35b86e3180a 0x15ac45c44858ebe 0x81470f84128b1b)) (q (w 0x173656d83971312 0x307231bc36b074d 0x12041f348038972 0x43c40240398072) (w 0x1234714448190ee 0xade2c082b69173 0x9d61a382751961 0x322a4a2c5e71835))) (q (q (w 0xcac670879f052e 0x262635b858b176a 0x7a21e6c0230799 0x7a628c85130d06) (w 0x26ae358840b1639 0x75c2ee828113e5 0x2b0c1a38990935b 0x2b0a073c6a901ce)) (q (w 0x1ac407386a5069e 0x39e35482db0b7e 0x16fc10589ad04c1 0xca2073c0e70d52) (w 0x39e35880e705b6 0x75c2ee82810615 0x1c4455e430b8d52 0xd1e35481db1406)))) (q (q (q (w 0x27cc1db81d70d91 0x2e043038703041a 0x39c35486b10f42 0xd1e2df82db068e) (w 0xf438889ab0765 0x16fc0eb830b0bc2 0xf607386a905b6 0x5a185c6a90ce5)) (q (w 0x1a9427283df0716 0x17f4208832d069e 0xc2c13086a905b6 0x1ac41a385bf1702) (w 0x287c1d9430b8cd2 0x2e8469a432d8bc2 0x76c1db84ef006e 0xc2c303820d065a))) (q (q (w 0x16fc35482db01ce 0xcb2185c6b1068e 0x180410683b503b6 0x39c35485bf0c06) (w 0x10f21c5c6b1068e 0xed42ed866f0a62 0xc2c4d58a0307b2 0x1aa42df83470716)) (q (w 0x2e84361430b81ce 0x16fc18580e7065a 0x103c58e432d8d52 0x19a400943478d62) (w 0x1b7a1c5c3b307c6 0x1a9456086b51cbe 0x17840ed8455076e 0xf413086c10716)))))) (q (q (q (q (q (w 0x181c300820b0cb6 0x39c35482db0d62 0x16fc1858347065a 0x4c3608b2a8717) (w 0xed40ed85e107c6 0x1aa416d86b1007a 0x16fc1a3832d01ce 0xf6185838b081a)) (q (w 0xf2073c3e30bc5 0x1c0c4fd403d8c46 0x178a185c6a90792 0xf7c2ed432d8072) (w 0x21ec51f88088717 0x28fc40243e391ae 0x28fc3fe45fd918a 0x2443d466f90be))) (q (q (w 0xe2a339c879110e 0x154c1ba438b8d4e 0xb8439746b589ae 0x1b263558dc88d83) (w 0x110a397c53114d1 0x26b61da83b30c52 0x8724fdc4cb088d 0x11450e421d8672)) (q (w 0x115c2d14a03808e 0x1bf42124a1d88a6 0x15445ce46fd878e 0x28fe69b85b30b6a) (w 0x1bcc4ef83c10c85 0x197c538874f08d6 0x1c3c2f6831a8783 0x162c1e0850d05aa)))) (q (q (q (w 0x18ec19582eb165e 0x7d41f9830f1116 0x247426d83c08c87 0x190c1be86dd169a) (w 0x222c31d83f303ea 0xf1c20f4643861e 0x18ec3af84910ca2 0x29142248bc0948b)) (q (w 0x18ec3a887c50e9e 0x124437e8de894d3 0x29a44ef846b0ebe 0xe0c3a7877f0de6) (w 0x4bc28683c10656 0x24187888b0c76 0x11b46a743c189ba 0x1bb2286c46b13be))) (q (q (w 0x25ec522849102ca 0x146428984db09ba 0x1d2c65b87c5180a 0x30120b2c74f0ea2) (w 0x291619586fd852e 0x2602534c6271991 0x47421349818d56 0x55e1728156823b)) (q (w 0x35f2172c3951335 0x1a9c6d7442786de 0xd2e346834a9337 0x34ba185c3950615) (w 0x186c61a468d865e 0x2af61cb819694ef 0x2f0210ec6390439 0x185c0c74ac18c76))))) (q (q (q (q (w 0x11fe23f8e48959b 0x35aa56bc6131749 0xf0c0534ae5865e 0x96e12a825a814f) (w 0x19ba1d6c3ad15d1 0x32a461b466f8622 0x2c761978d0095d3 0x147a595cb6118b1)) (q (w 0x2e3424243af875e 0x126e24d8876890b 0xe441e488b71aa5 0x32121c8c2050bb2) (w 0x147e30683910616 0x2cbe44786151131 0x13d427b8b550941 0x2bec6098bc88943))) (q (q (w 0x135422585530a3a 0x2cf65f584f68897 0x3412276c2e309d9 0x30125b9c3570c92) (w 0x172c5e44b8d9922 0x242a98afb0896 0x172e5ee84a08897 0x2e764028615101d)) (q (w 0x155e5f985570d11 0x2e86447803d10ed 0x188442b803d10a9 0x162c6704ba19742) (w 0x162e66f87d108a2 0xb3c02589ff05e9 0x3412025c4d508be 0x6d4111826904ce)))) (q (q (q (w 0x341413689c6836b 0x2d04464426786c2 0x38cc3e949ff91aa 0x38625a0c3b5076e) (w 0x195c2444ba5897a 0x2ddc11144898142 0xa5c2488ac08caf 0xcac60285af14e2)) (q (w 0x18941ee85e096ef 0x2f0652b88e0976b 0x2f2619d83390639 0x1abc2df862512b1) (w 0x2fae089830292b3 0x301222cc49308b1 0x99a5f9c491091e 0x45c68b42678662))) (q (q (w 0x16046214c138112 0xae615c83a69837 0x17e614782970bf1 0x3a621180e90841) (w 0x90251ec2cf1479 0x30760e88819116e 0xc8a208c41117f9 0x10c5014b119622)) (w 0x271c1af89569407 0x14bc21e435f8662 0x29ca61ac3d50996 0x539c3f30b02))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(3,88859811269310238687559699),(4,66527433515093),(5,218259904036963),(6,1805979735667294212),(8,121510062096436),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(18,8523702359),(22,62871669742819338093822097),(23,103366240837765),(27,11073994836),(28,116561655931021),(29,571997517012277463609884606591),(30,127008962437301),(36,4464503924088960884743),(37,556723056231522445206479249962560507011125),(38,7379265138568381243474),(42,8191327261156189618324),(56,98967389003828),(59,8560262138234951311495),(64,7674638261116860506245),(72,711638016867360797),(73,851280947035054247),(82,1040433780048076967),(83,3837377681477190885412),(87,609136323133382041685091147919),(88,86321663098964),(92,8523210791),(95,8228216242956611608628),(96,117661972889748),(97,1099004218327802025),(98,810701265616404511),(99,8560329682331811233928),(100,1040450275608510599),(102,936835043887792261),(108,10404224882845128286229),(109,32038784983802034472189980),(111,10404368998033204142103),(113,855771350375227534),(114,69823915677937673894011027),(115,73753182891143743805882501),(116,802216581217963555740656402436),(131,846776246419562643),(133,9002984002601856082053),(140,815244451958202516),(142,959353042293014580),(143,7969952817076222886035),(161,36874525164759746403885085),(163,125907236135081),(164,1108019661034135700),(165,53331481927712),(170,999917328870744247),(171,968376734893375635),(172,544758907139085354416674603140),(173,14295670953),(174,4949482416688577839797037869613064),(178,1416245700833052628831042351110314079472173100),(182,127008962699471),(195,436899746759041055),(196,262470492295739760873408970758),(198,207995991008910979545320988678),(199,4058752127206894788649),(204,14497259667),(210,981897982156013608),(211,999899734738272415),(212,224307217989731),(213,125906229543069),(214,118209782268051),(215,99515802632276),(218,38387231947758128779804677),(226,15089670863666976956420),(227,10773348923201055662084),(228,10773348927599370608644),(239,14647097636781151133702),(240,9076847549987037954214),(244,727940178971566247381821734952),(250,468430991934283783),(251,414364154825449508),(252,1040449175090028713),(253,10847144912193109417993),(255,118211795648564),(269,32040297805993102333558828),(270,4021673968383801278492),(281,8412674664949647474820),(282,544965795038674966),(284,711654512695975969),(293,1040453574210543826),(295,125908377215123),(297,1806001728584532012),(300,702631367301308476),(301,70126220897294129323958441),(302,6087970526611999465501),(303,66497672402382233890168980),(304,12483674284),(307,572023676820955181),(311,86321663098976),(313,103916131131549),(314,12819341489),(315,932341889620869256),(321,8744603462786566275220),(328,1031427681043259561),(333,12617900199),(340,1071983720276877513),(344,52782262878237),(347,572010484829118496),(348,104466222538897),(350,936844940431990920),(364,105015642783903),(370,12282355881),(372,1099008066954502340),(373,391847256200241171),(375,896273505350877192),(380,414364154623983636),(382,25691666153878105062809606),(385,103366241058964),(389,125906900672693),(390,135252682399925),(392,11274756136),(395,4685950427965948330012),(401,12752183462),(402,116011228913830),(405,8523595838),(406,604186074244249553108496318605),(415,1031434827734524040),(416,7248511027),(417,2150158273491089243907087965470759),(419,8560329705974398378119),(420,999920074226901139),(421,1130528863346401448),(424,9076897086833086054555),(425,1212425),(426,75564874335441879278280861),(431,2454434025279486026121456887504902),(437,12685000861),(438,99517480599709),(442,423388948615282714),(443,85768350113852),(453,71335183677961896652873934),(455,105011816611870),(456,1044962119425368233),(461,1824030971037630470),(462,127005875314835),(466,4685896367175817945126),(468,80273342496835),(469,262473514794756239832910438404),(470,14647138180724011819012),(471,17613995154482023720002075248344350724),(472,30226798351064124178899015),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(480,11602018592501205718415983938117358131144284274711),(484,12819292332),(486,11953868503918762827785),(487,11953940561512800755716),(488,11953940565911115702276),(491,71334740861516989435453573),(495,1031444175731146949),(497,64685353579603614302142514),(499,954875284611965060),(500,9039863975001919627396),(501,1026937276964839556),(506,21103644531929143198848045331077283846),(509,1108005919353659551),(510,135252212564140),(511,12027736546106405347334),(512,807168341448901064183173947460),(520,40878466961410820634118651451989622918),(521,1035941177416278150),(522,1035945575865442438),(524,31435281412775142526058503),(531,1098977826827509929),(532,6174761020),(534,671086927717965897),(535,9076798001593970139334),(536,702630817612669013),(538,990910679572619397),(539,31435871780643096209276935),(540,13490495636),(549,544985588530061384),(551,12819202207),(552,15053020595190753755202),(554,112709740839044),(556,8523472967),(557,113809252466820),(559,69824827506767),(560,120406322233476),(561,117107988611100),(562,127008023060627),(564,73752555643291296035217556),(565,468425493705203782),(569,127006882062505),(571,1639370194458026028),(572,64080448024510723427205252),(575,8560325190828690899118),(576,900801843922632732),(578,2576098779594856771047496727576606),(580,8117504253867792375965),(587,38387453479846891496267846),(589,60453043250237300957315124),(590,968384434159108228),(591,544992186539229222),(592,247615816471723975772100722760),(597,574473699433001609407595872390),(601,131401304367238),(602,1040449725315408017),(610,1040434880297820305),(624,14757823148216879308818),(630,986388934245384339),(632,544996034964398118),(639,990910679573102740),(643,544969643463712790),(646,572014332448677958),(653,9933299847),(654,6107603004),(655,57732960210173970531426409),(656,122060287959238),(659,135802303979668),(667,51133398310982),(668,792729753027379335),(669,572010484829167638),(672,722987209224468274106188791845),(674,9076770979995937456286),(675,7933059317379904643124),(677,609136625549358389137397964882),(679,123314344747336099095494722),(683,2474706541639984282934696663859250),(696,14832795804),(698,53332018831392),(709,1010197459362812227416389943362),(710,8080633258427125235852),(716,2150173131189928875084353894891550),(717,7379458818094390100040),(734,4021660454836207239213),(736,15436906723),(739,4501496501875354517541),(740,8191178622027521302673),(741,2576126014880626721619822005289032),(742,8191255198066204287135),(744,1204384537726240838788763832915610642992709676),(746,454917443333464069),(748,1040435979809628329),(751,1062977070777794724),(754,495452590638293065),(757,9076843046387410395302),(761,807170154911494033511581073480),(764,468430990793498671),(766,64080447839805958127001650),(767,468429893160902701),(770,1071984270166769830),(772,125906229469331),(776,3689691127350883926025),(795,104465417224349),(798,544994385696727110),(800,92918531563640),(801,2576140873788355229375174743089196),(802,2576128492272046993798201285656620),(803,118210050842790),(808,1639370194458083372),(811,257508455162200755918157955108),(812,130307430383788),(817,995412629462950021),(818,1648378493358686254),(819,1648386740299874350),(822,131407076245678),(823,7822176177755712274472),(824,7416401845837710262324),(825,963886880570277940),(838,571987392802971689),(842,9113547359708362563741),(846,138000991248478),(858,51683154108442),(864,860288146155643045),(865,118211795779765),(866,2555846071786624006220452909531158),(868,135254225903797),(873,6678189784575951675460),(877,4685909891720541708343),(882,572017632124198943),(883,1751936540138848260),(884,436895898602283028),(885,1769950938648330244),(886,1787965337157812228),(887,3394583746320766631956),(888,1751958533056086060),(889,1823994134176776196),(890,3318039),(891,1842008532686258180),(892,688320656035441644330211852306),(894,69825297113135),(895,8560329707622524969126),(896,15089760920264280948740),(897,12685058222),(898,981902929958609095),(899,995397782834733202),(901,3252501),(903,53881573171255),(904,604184865318429938479321612437),(905,127004935766152),(908,81922072674356),(909,3350807),(910,454916894517534793),(912,3318043),(913,3350811),(918,3318049),(919,14295834757),(921,3219749),(922,3252517),(923,572024227046481959),(925,3350821),(927,3252519),(928,116011966808201),(929,67102983966009075791274104),(930,3350823),(931,1769972931565568044),(932,48851238468251133071118254148711137285),(933,1783483730447679532),(934,14352044320389790793794),(935,1819512527466643500),(936,1842030525603495980),(939,125907840344228),(940,3285297),(942,14499618272979467206722),(943,14942340130748496445506),(944,53331481591825),(945,232759024621416237632183123972),(948,70126147101307335890870441),(949,3187007),(952,38085074311364760144543774),(954,74357498236005666696560809),(955,574473998380395573308752715798),(957,3219781),(958,3252549),(959,3318085),(961,12483698833),(963,3252551),(964,25691887528330433782775813),(965,3318087),(966,99517480599700),(967,14942268070955837972498),(968,14647120165776485146642),(969,14610298737421724516418),(970,968374537145360519),(971,1031442526463713481),(974,3318097),(975,69825297096763),(976,9076694401208206639236),(977,4949472509843348838667799039115412),(978,3187055),(980,262471398990104467996261335084),(981,1026919682832375940),(982,3318111),(983,544994935452770340),(984,11811676221),(985,38085074311364760010285086),(986,80273342496875),(987,756685010740740136),(988,1026900988382969956),(989,900800198816596040),(991,954843394345042004),(992,6778691661),(995,80273342496894),(998,963850593599782998),(1001,819735405523927094),(1002,1035908187637710950),(1003,80273342496864),(1004,73752444949314398044528692),(1009,657604719426961424),(1017,6641539505102061822004),(1021,69823399128548118870745222),(1025,436892599463444511),(1033,14462814841979846115358),(1036,125906632220841),(1040,711649014467035166),(1048,32947139744644019507281964),(1051,57181383041069),(1052,3800484173536549052457),(1053,57181383336013),(1054,5704917069),(1055,810728206269186100),(1056,574473094970082794893888102536),(1057,1035953266741813289),(1058,4464566959640202780692),(1059,463926291520200745),(1060,1035937876733272169),(1061,172883549119423825795300789949117025820692),(1062,117661972635796),(1063,2066274051777483743252),(1064,38386863175029333871370295),(1065,436896998315450399),(1069,32644834507256671550906388),(1077,1523889),(1082,567041827846159069795573997618),(1090,3837386678229943779335),(1093,1491011),(1094,3984965149812410720297),(1102,1463706163987136516),(1106,31435797858561011640344617),(1108,1026930674324283433),(1110,17613609731753707957505723450309787652),(1112,17613609731753707957505723451719188486),(1113,999917878961578119),(1114,119860593524856),(1115,12483698857),(1116,468430991934496847),(1117,17613609734229285804612571495567343620),(1119,80273342496888),(1121,36573806401414729291866129),(1128,3837386668883222863919),(1136,46733002711069),(1143,127555631128711),(1149,262473513614020486333089488900),(1154,103365905580191),(1158,1026941673467609245),(1162,8412706181894996656156),(1164,122060220833975),(1166,463922444504809545),(1167,101553347930352102320373776),(1168,69825297047583),(1169,51682885672982),(1170,779213455781740692),(1171,59379802611780),(1172,69825297276990),(1173,108313439240333),(1174,134152566751389),(1175,463922444504735766),(1176,69825498374175),(1177,113260906021007),(1178,1071984270166614182),(1179,14647106643980540108804),(1180,51682885394454),(1181,3210012722792375951391),(1182,50583374045204),(1183,8523579452),(1184,8560257638483816398993),(1185,179776997064803),(1186,2555838656236901012812690897838146),(1187,495453140528439366),(1188,119305065365576),(1189,977380080823631924),(1190,51682885673030),(1191,65289853238753650522161189),(1192,119303454752840),(1193,119303454769224),(1194,6641539505102061494324),(1195,544965795038658580),(1196,1040457422434017446),(1197,118210252169394),(1198,1040450275608510665),(1199,572017632124526614),(1200,702630816807034901),(1201,454893802491289620),(1202,999917878962102407),(1203,977381180335259702),(1204,1035953266741813344),(1205,3837359658831538847752),(1206,81919253839900),(1207,999908529354784903),(1208,6530615807243505139720),(1209,252231819058339855),(1210,7969952819276588228756),(1211,1099008066954502308),(1212,900801844728102964),(1213,262470492037476332793191841836),(1214,3726494533608875917317),(1215,59849059762110673145364496),(1216,117110606307475),(1217,135252212596799),(1218,454914145738465353),(1219,963883583378350223),(1220,314468810276252043934337310764),(1221,10537296008),(1222,14430052500),(1223,772469053518189961025717502580278072901234825549163151366),(1224,1098981675453816980),(1225,10537279621),(1226,8560262140434176327816),(1227,3837359656632179826705),(1228,119305065381960),(1229,1031445275242807497),(1230,127554691563656),(1231,127007486189734),(1232,14161469606),(1233,837764099362381959),(1234,1040442026653720711),(1235,1044934630963486856),(1236,118209782366374),(1237,8560329705973458854023),(1238,69823435981488475943780484),(1239,67076719288349),(1240,118760745894033),(1241,14496727049),(1242,14497161361),(1243,118757793005701),(1244,963883582706933902),(1245,963879734416236686),(1246,252230719546621981),(1247,36558151411953467799060793886410874916),(1248,274854729019115366590001463342),(1249,68916630846258663591673988),(1250,30225949719762040749342724),(1251,270246767659229220),(1252,2150187986168168849249794175631432),(1253,3800281511003225923606),(1254,572010484829143110),(1255,572010485164728352),(1256,423386199232012295),(1257,279253966913970214),(1258,2990417),(1259,274752016621166630),(1260,2150098842696874520912291057254404),(1261,31435797804513967284232230),(1262,270246767659229204),(1263,8523710556),(1264,436895898602479645),(1265,2150190453584401461496005454520324),(1266,454914145604223049),(1267,15905800284),(1268,999903583431549085),(1269,104465416798300),(1270,8412616116498780954676),(1271,1071984268623085677),(1272,67076383940677),(1273,1098981675453816996),(1274,13490167941),(1275,1044945626616668329),(1276,1026930671908069381),(1277,8560262140434176311432),(1278,963886878422925328),(1279,109956867620924),(1280,59379802611732),(1281,391843957597872135),(1282,6174695484),(1283,53332018757692),(1284,1026913082138239072),(1285,990895282651799685),(1286,69825297104947),(1287,436895898602676297),(1288,12752126013),(1289,436900846605959197),(1290,122602056810528),(1291,572010484829167686),(1292,6715317457704702353462),(1293,3800281511003427250198),(1294,14967029965),(1295,8560320698775009263749),(1296,8117526762517597233299),(1297,7674638263315883761806),(1298,3726656667044154875945),(1299,414364154825449492),(1300,936843839980814476),(1301,9003002017000365522965),(1302,756658070088245288),(1303,963862685744357416),(1304,75566940623001156706558099),(1305,7748434239113395339411),(1306,959367336615452819),(1307,999912929481711761),(1308,8117553784115361456276),(1309,752135226389880885),(1310,3136216739298283003933),(1311,2150175606767148711559750597574688),(1312,3837386689776091471910),(1313,572010485164269597),(1314,8523595823),(1315,2555846082063747991168796903096350),(1316,972894631594852533),(1317,118210990252180),(1318,67626274054214),(1319,436900847075696657),(1320,53332622417937),(1321,4058752127208774099017),(1322,9002984003701568995476),(1323,92367097372725),(1324,544968543952085012),(1325,47834460299284),(1326,1026918033095172228),(1327,33249297426088228964261943),(1328,1071984270166646950),(1329,46734747344916),(1330,972895730301067411),(1331,3837377677628094578708),(1332,1040457422299537541),(1333,9003038032051945513128),(1334,990909029500354717),(1335,604183958513357732669514031252),(1336,314470321470415540720478142508),(1337,55313042188794999574552649),(1338,855787295575810196),(1339,4464566976134219612168),(1340,2656412220204165152772),(1341,69824827285535),(1342,3800484189480675614761),(1343,752158319288557638),(1344,463918595878494230),(1345,118760745967749),(1346,69824693051421),(1347,423386199433338911),(1348,609136323133165828765366542398),(1349,12818833502),(1350,1769605),(1351,1040435979809603759),(1352,1026913082473914473),(1353,436900847076106257),(1354,8117414171977157157012),(1355,1035937873579024425),(1356,69824827342879),(1357,8412526037911579992116),(1358,5829738634177420107831),(1359,9076843046387410083975),(1360,463926292795432998),(1361,7674696811210685423752),(1362,14832099388),(1363,124807187701924),(1364,69825297080375),(1365,314468808837270880602240155676),(1366,1040455773166575782),(1367,1040457422433992870),(1368,105015642161182),(1369,127005875388551),(1370,8053817404),(1371,468430992873914404),(1372,454914145604149268),(1373,999919526551478429),(1374,122058072907930),(1375,135252212621487),(1376,4095636594410358423596),(1377,127006345191605),(1378,70126220906302428157116551),(1379,999903582626308255),(1380,122058073039007),(1381,959359089606967336),(1382,4464607518426269147177),(1383,792725353370058887),(1384,47834460495901),(1385,4990007617581797331904834499764276),(1386,103912372346909),(1387,3800484173535877865510),(1388,3837174991453258162181),(1389,12282282143),(1390,100067638190121),(1391,100059383767081),(1392,8523726910),(1393,68916889132202542184505492),(1394,454896551404675113),(1395,17282012711237326575327518455906025508),(1396,74357424381469331744686228),(1397,1026930674659663941),(1398,1026930674659958889),(1399,8412616104406569263134),(1400,8412616117600708796470),(1401,8412670170691841892436),(1402,8412616116501197168692),(1403,544755883902032456230150242424),(1404,40545916528959928319303275651009159238),(1405,7248502869),(1406,486445941139406884),(1407,32039670540121858879045636),(1408,743151119899574340),(1409,56826191711672146827321412),(1410,1108003719927611487),(1411,2150190453584585897409895756611588),(1412,1108012517094449353),(1413,12617908287),(1414,7822131125818600448055),(1415,69825498669118),(1416,57430728408456855898742857),(1417,436899747496984607),(1418,968371786755506323),(1419,118209647952019),(1420,968373436358566035),(1421,102266460635152),(1422,17614035657403322253988199937570127876),(1423,490942942623146004),(1424,486445391383175204),(1425,135252212596895),(1426,118209782390943),(1427,53332421550148),(1428,572010485097603104),(1429,1744497694461138658196322716393478),(1430,436899197338517535),(1431,8486403093895547002934),(1432,127005875339423),(1433,999903581552386183),(1434,3837386691973973729321),(1435,3837386693623241170985),(1436,572017632325591071),(1437,1004420928095117432),(1438,6641530497352715640914),(1439,571987942693019695),(1440,7969961794035753451574),(1441,3209985700644520271879),(1442,436900846203306001),(1443,6494033123002691993736),(1444,103366375375007),(1445,69825297080351),(1446,51682885427219),(1447,7932996253789706584092),(1448,876604),(1449,252230719546695721),(1450,876636),(1451,972895730905170079),(1452,6174507067),(1453,6174498845),(1454,8154442782410202652792),(1455,69827176046639),(1456,67),(1457,73753035317191154867970181),(1458,3910970979345934680080),(1459,3984965149810598518789),(1460,262472305868950137102397882384),(1461,1004404982089474194),(1462,810701265616691252),(1463,1040453574143418569),(1464,17282012676570774013580267975096999942),(1465,15906349183),(1466,1026879545892315177),(1467,2576106208444534874833731841376300),(1468,54432000286740),(1469,6174416941),(1470,7859123705255805616180),(1471,31434764786843090300485639),(1472,1044962122311065775),(1473,3837386691975651647561),(1474,3837377684772437008389),(1475,486445941273698372),(1476,1513259508011958288),(1477,468429892825489444),(1478,4685945929314257789010),(1479,1918587496001439842308),(1480,468430992672546863),(1481,4464575966839121977352),(1482,8560194582591139094664),(1483,463926290647785513),(1484,572024229395554336),(1485,3837174995301750185989),(1486,8486403079601895841820),(1487,3837359659931050491912),(1488,571997516532472925272366563380),(1489,3837377682025805750308),(1490,436895898267099168),(1491,127008023158985),(1492,69825498431519),(1493,118210252169397),(1494,105011884277854),(1495,572024229395554366),(1496,11879301136),(1497,74357719601440902302277839),(1498,73752998423703006441930885),(1499,36573732533369792400506916),(1500,8560248631284561657991),(1501,269902968788186869195566759980),(1502,269902968788186869195566759997),(1503,135252212596908),(1504,756671263556411421),(1505,6715317451105015078933),(1506,981902380337037398),(1507,6161680925769314107400),(1508,274752016621166614),(1509,7969961825925885845624),(1510,117110270763165),(1511,31435871591491361164263432),(1512,1819515279198765102),(1513,116004651442244),(1514,122060287959111),(1515,8523368657784785150088),(1516,119860794826872),(1517,963857188186193952),(1518,4685945928214611927122),(1519,67076719550524),(1520,572010485164277791),(1521,7379508363184359145493),(1522,122408425186410819356295234),(1523,119688342092277903713206338),(1524,14430052521),(1525,103366241058949),(1526,1108007568553951303),(1527,103910023536708),(1528,6936691930377139413132),(1529,8523489359),(1530,70125667467949770584162437),(1531,7248552027),(1532,8080520668436440973452),(1533,574473094970082794893887996036),(1534,609136625549358428175966994566),(1535,8560262142083443769477),(1536,31434764786843090300469265),(1537,1040453574210543748),(1538,8523726942),(1539,8117490733720443977873),(1540,936844940431990924),(1541,135802303979684),(1542,468429893161033801),(1543,968374537145335967),(1544,32946918275626545650696196),(1545,117111478722705),(1546,31434322064983672003805220),(1547,14966956190),(1548,468430992672694351),(1549,572010484829167648),(1550,1044961019779424422),(1551,15905554492),(1552,16846110911),(1553,756690505815531560),(1554,8191282197671789592710),(1555,118760746164357),(1556,1108004270019092678),(1557,1026930677478531177),(1558,50780751195580227617062952),(1559,14496997533),(1560,103912372445213),(1561,454910297112125460),(1562,8560320692727158743238),(1564,69825498415133),(1565,69825498357789),(1566,3837377684775725768740),(1567,995348850271715360),(1568,69825498177565),(1569,53332622876704),(1570,1769493),(1571,118757189099653),(1572,855780147139395729),(1573,972895729294057607),(1574,118210990489695),(1576,8486470664937690030214),(1577,14496702599),(1578,14497259701),(1579,13490094213),(1581,954862087519248519),(1582,1035953269896061033),(1583,14496997523),(1584,16040058974),(1585,1035920281392980064),(1586,13490094215),(1587,1035920281728655465),(1588,7674638263315883761800),(1589,73752887527039391577047172),(1590,436900847075713041),(1591,53332622876752),(1592,55313042265356193239851081),(1593,436900846606295057),(1594,117110606307506),(1595,104465416839260),(1596,103365905211486),(1597,12684615772),(1598,103363824836702),(1599,15235268791),(1600,876630),(1601,52232909922324),(1602,1035953267077488745),(1603,118758598484101),(1606,64684172938432307081412636),(1607,8117540287063193264261),(1609,1035953272043544681),(1610,1114133),(1611,954875284611965065),(1612,1035941177416278183),(1613,1031423831812767891),(1614,3837359656632179630088),(1615,968378385771675814),(1617,127008023134409),(1618,945858736420978835),(1619,8449581680390569533588),(1620,1108004270019068111),(1621,11342610577),(1622,9002984002601856114836),(1623,549493036112338997),(1625,14610298739071461736514),(1626,14497161351),(1627,2576128491667288936085707345477676),(1628,14430052487),(1630,544965795038601236),(1631,999917328870719671),(1632,117111478624404),(1633,70126220906298579530875015),(1634,391843957598109715),(1635,67075914219597),(1637,7674768869354344947848),(1638,923334691171475592),(1639,2597141),(1640,270246767524741139),(1641,65289927291497307614773383),(1642,13490266278),(1643,572007736318550042),(1644,114358941221000),(1645,1108007568822436055),(1646,135252212498579),(1648,13503588686185123004494),(1649,38387896246746154290192452),(1650,117110136520868),(1651,572010485164662857),(1652,118761685704839),(1653,1031424932129833108),(1654,270248416993779732),(1655,14430052488),(1657,8080619758073603588243),(1658,8560325190828959309989),(1659,1031424932129874068),(1660,3468379729814993813526),(1661,831924723608170158329017245737),(1662,3468379729814993911815),(1663,118759403692165),(1665,51683154124822),(1666,8523710524),(1667,2576128490155799620174094440783916),(1668,604186074354943536044875022504),(1669,3099179116718851145732),(1670,166075409255384171247969878629070812626950),(1671,927845989125062799),(1673,32947065759492297493610504),(1674,67076383744045),(1676,436900846270406673),(1677,436900845800644625),(1678,876638),(1679,117661972463761),(1680,414361955600842797),(1681,3210102794784923336711),(1682,8412417925680925843484),(1683,436899746289000465),(1684,53331213131793),(1685,900805697045774433),(1686,1765472083670319150),(1688,4464566973385440542788),(1689,1022438075987951764),(1690,7859258839086304477311),(1692,92919873962120),(1693,117107988676704),(1694,846773495492722782),(1695,436900846605951005),(1696,127005875388591),(1697,117658348167263),(1698,15906611322),(1699,846773495492517975),(1700,572010484694507549),(1701,119311306784854),(1702,1031442526463664276),(1704,121502545199184),(1706,1076480171736342663),(1707,10537205893),(1708,65977207676959),(1709,69826371133527),(1710,53332153114644),(1711,15503646892),(1712,117111478722729),(1713,6678266345769281429577),(1714,86321663099000),(1715,252559716987521837668862312452),(1716,122610379243678),(1718,1108007568553853107),(1719,3726494533608875991045),(1720,71335183682455599869984942),(1721,2150098843603716459575852614696964),(1722,2576140873485902440565880637571116),(1723,16616688734915021052845882554951286790),(1724,119860593524832),(1725,423386198426705951),(1728,4685936896273862271023),(1730,999917878961954963),(1731,3726494533608876089364),(1732,59379735519302),(1733,3910970979345800421392),(1734,7268503610982702424105),(1735,14161526967),(1737,8707908163811694452869),(1739,1035897189366833223),(1740,9113790571682171748500),(1741,572004986935435337),(1742,648571127798767625),(1743,122106193731488467680346156),(1744,8560329705974398263431),(1745,50582702825532),(1746,1098999269653291156),(1747,32439351549988),(1748,119687567288493311217205314),(1749,1648378493358686257),(1750,73752592523262039045865500),(1752,120960574890117),(1753,14905446626656480772140),(1754,549493036447842323),(1755,232759024621528827622867386372),(1756,9076870068535266394151),(1757,1031441426750709908),(1758,53332018872340),(1759,963857190199500862),(1760,69825498636350),(1761,1182081070102033059742419758270957438919294980),(1762,14966317118),(1763,963883583378350217),(1766,31435871762645741338026025),(1767,13503588675189469765710),(1768,1035945022283628572),(1769,119860794826885),(1770,9076838537839242788999),(1771,727940178971566247382023061544),(1772,3800484190580187258921),(1773,3099219652963989602310),(1776,463904850171043881),(1777,4464494902046164852741),(1778,2576168108165991834075945559752735),(1779,572010485164728400),(1780,802216581217963559589350285382),(1781,1035937873914699881),(1782,8486403092796035375156),(1783,14497259677),(1784,3726512549656854413353),(1785,1035941177416278159),(1787,6678266345769616973897),(1788,4538394495273078022217),(1789,609138438975003871660595593416),(1790,572024229798355023),(1791,55531444805705),(1792,3099179117818564100100),(1793,17614319630945116237413140402324873222),(1794,3837377684775725506565),(1795,4464575992130506661895),(1797,262471398731841019023376564228),(1798,972852291940286492),(1799,2576170584953281332432423753203756),(1800,981897982155399259),(1801,7248240693),(1802,121510263619739),(1805,14430150813),(1806,67076048461901),(1808,544994385696464934),(1810,4464607518428148318249),(1811,1103503968993730758),(1813,554003234286264358),(1814,609138438975003871658447847592),(1815,66498447197157976588894352),(1816,1026938374059794518),(1819,810723254305456144),(1820,118209782366367),(1822,123314344747336098625716290),(1823,74357129233564148096352388),(1824,990887586070429836),(1825,7822122118620218294325),(1826,12282388657),(1827,572013783632502857),(1829,31133308234815862628343847),(1830,3837386691974577856580),(1831,2150170653798176453410861072367660),(1832,50583239565331),(1833,12752224401),(1835,50583239622676),(1836,436899746759172127),(1838,959379434062250141),(1839,9076766438458326548575),(1841,67625804152854),(1843,963869836059918422),(1844,12147990664),(1845,6678266345768811569181),(1846,963850594338021462),(1847,963863238788849750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c08981030f41 0x135c26c81888f43 0x26a261bc4fb09ee 0x183c5c34c4f85b6) (w 0x31667028afe970f 0x154e2a9856116d1 0x187c3418c0d18b1 0x341c38d86f898b3)) (q (w 0x1a1c26b84d908a2 0x31e10280c69913 0x322e2d9819d062d 0x324632685ff1a09) (w 0x16cc49f8163062d 0x32862c0855119ae 0x2e7a658c5811489 0xf8427f4b9f87de))) (q (q (w 0x32ee2c3897a87c3 0x1c1441f84cb17e9 0x336c27587410812 0x15ba291c5230a42) (w 0x16ca229c45308ba 0x194457d47058af2 0x25da5fac7c508a2 0x2645144cc98d4e)) (q (w 0x13143f98ce09453 0x265c3ae87df0f92 0x21dc4f68dff19ce 0x1adc2f388731106) (w 0x24fc1ab887f0f82 0x222443e88790ab2 0x1fce10a88871536 0x2b4c3ef8a4f062d)))) (q (q (q (w 0x15643f9852f136a 0x1ac44418a9b0ce6 0x21e443e8889042a 0x2fc2a247f3910e) (w 0x14bc2038523186a 0x1fcc2df8b090c4a 0x67c60d40bf8d62 0x20741cb89b88a47)) (q (w 0x22243ef80b30a46 0x9fc26240b390f6 0x336406880b51662 0x2cc26782cb0112) (w 0x1ac45848b81017e 0x16fc4d5887910fa 0x1772059c7f30c4a 0x17ec26281d90502))) (q (q (w 0x32fc10687fb1cbe 0xc8c0cd869305c6 0x20741cb8e391b1e 0x222435885770b12) (w 0x2fe6af82550b7e 0x19541618c610cf5 0x2fc63784b70c46 0x2cc5d086731abe)) (q (w 0x85418788790fe6 0x2ce444888710fa 0xf940ec86550bc5 0x28c4191820d107e) (w 0x1ac4195869d06f2 0x222443e887b0b02 0x2cc35385bf03fe 0x24fc3cf8ac0817f))))) (q (q (q (q (w 0xeec671427f99ce 0x15342ae85051382 0x1cbc08a887704fe 0x1a8c171820d107e) (w 0xc8c6ad8cb10d26 0x32841958379064e 0x357c13180bf1536 0x1ac42f388731106)) (q (w 0x21f443d8581042a 0x221c05981ff0d6e 0x1a0c2e940b39112 0x16045458322817f) (w 0x196c3158a6084ff 0x1adc19183790dc2 0x22240598855040a 0x131625c85b48167))) (q (q (w 0x13ec43f83bb028d 0x43462345239572 0x383454186708bf7 0x19c63ff88790a62) (w 0x1c6c02784dd0261 0x16ac2288a41123a 0x22e42284131897a 0x16bc23686cc8d3b)) (q (w 0x38dc706471b8aba 0x16cc0cf819d1296 0x1cbc5be47f38b06 0x14c46f749ab9982) (w 0x28c663888889373 0x21e43ff89b910ee 0x2cc44085590abe 0x28c44404a4f910e)))) (q (q (q (w 0x20fa518c8870166 0xb2403880811316 0x38dc004861710aa 0x1f7c3ff8a310fe6) (w 0x16cc25b819f033a 0x2cc4408a4f0b5e 0x2222040c583110e 0x21e42ac88831916)) (q (w 0x314040887b03fe 0x3162ac88788103 0x293c43d47f383fe 0x363c65f47f38fe6) (w 0x2b405484131317 0x1f7c5b6887b0336 0x16cc2db85770982 0x20741cb80b30fe6))) (q (q (w 0x842518c4170102 0x2b24294805b0b9a 0x66c3598d8f0646 0x31da2e6c0b3072e) (w 0x222426087df0596 0xe5c2e685770b5e 0x173620b8081103a 0x24bc45c84db0261)) (q (w 0x21cc44185af123a 0x220430a8081061e 0x173443d8a310166 0x173443d8b6d110e) (w 0x328424241318fe6 0x2fcc35b871b0da2 0x20418788731106 0x1fcc5b688890b5e)))))) (q (q (q (q (q (w 0x58c26b83748b9b 0x1b4432f8485043a 0x1adc602832b13be 0x16bc41e888917e6) (w 0x220418788730b66 0x21e42ac80810166 0x2ce2e6887b03fe 0x2cc2bb8d8f02a9)) (q (w 0x20741cb85cd10f6 0x21f409888770102 0x2ce2c48d1a8103 0x4c61d189e910d5) (w 0x5565dd8c8913c9 0x11c0368b8f09f5 0xef428684d9084a 0x18840aa8a0f097a))) (q (q (w 0x2ebc587893110e6 0x1b3413888831556 0x1adc43c85590da2 0x221c040887115ba) (w 0xfb459b887e843b 0x18a4626862f1102 0x19ec10e860d10ee 0x1b8c32d85770262)) (q (w 0x15c40b08aab15c2 0x192428488830022 0x1adc36886cd04e2 0x21c4498881d0ab2) (w 0x21f404088791112 0x25941a4883e8023 0x2a0c55586e30aee 0x204438888302c2)))) (q (q (q (w 0x1a0c66341318a5e 0x7bc30b8a710bee 0x31341f684071102 0x21cc5878ae10dc6) (w 0x1adc443808110e2 0x101c56688808b9b 0x21c462686dd07da 0x130a3f9c8870102)) (q (w 0x284c2d781a117e6 0x1d1c3cd87f30e36 0x1ffc5ad85cd0706 0x9c444188770262) (w 0x156435b86d10d9a 0x21c4498881d10f2 0x58c1ba41318102 0x1c6c50981551912))) (q (q (w 0x1b4436682711262 0xdd62ac8ce70d6e 0x15d41de816909f5 0xdd42bd81550ab2) (w 0x440988ce7043a 0x24c428488731106 0x1b44366827110e2 0x20456e88890d6e)) (q (w 0x4643c887d0ab2 0x2152098cbe51809 0x112c4e440118022 0x188435b845f198e) (w 0x19cc26a85810c2e 0x220c444801110f6 0x221c43c885510fa 0x1a0c5f685f68023))))) (q (q (q (q (w 0x136437c415589a6 0xac115421d8d0e 0x2d3444e43758046 0x15fc6f48a0300da) (w 0x2b5a2e6c3ef173e 0x19ce68389c103de 0x25b433886931465 0x379c2af87d90ffe)) (q (w 0x19cc22f849109a6 0x13bc43988831296 0x356c6588931103a 0x21ec2c0871b0656) (w 0x20456e887103fe 0x2202338c4170d6e 0x117c6fe84d30076 0x19ce0ff887b0d6e))) (q (q (w 0x7bc0fa81b50ded 0x19cc68389c108a2 0x2d346ad8cb110e6 0x1adc2c0871b0656) (w 0x3284338887f07b2 0x2b7443881ff10f6 0x6d642a88830102 0x14641e08c910b99)) (q (w 0x366c1f784b90d06 0x6d443b8dcd1382 0x356c6508aa90e36 0x1adc43d85811962) (w 0x21cc441888903fe 0x2b74443887d10e2 0x44277808110aa 0x1a64269854a836b)))) (q (q (q (w 0x21ec444803b0b02 0x220443b83d90b7e 0x185c3108a9b0a8e 0x215400881b50c1a) (w 0x26aa008c88710fa 0xee00882c9134a 0x84c1ed83d90f55 0x1c466a82470956)) (q (w 0x252c31a80810592 0xec04684ef082e 0x250a01dc1ff0022 0xc541ff868917ba) (w 0x145422f832b025e 0x13542c08a17171a 0x105c04088710012 0x21e42ac86b7110e))) (q (q (w 0x4201dc87d0076 0xee01d887b17d2 0x1c600882c918ed 0x10941dd814713d9) (w 0x32ac03187df0982 0x113c29180ed026e 0x440388931103a 0x21e401d887710fa)) (q (w 0x1c6040887103fe 0x51c01c83a10509 0x51e1648655039a 0x21c40a3844f12a9) (w 0x4401d887d0102 0xb240ff86b713d6 0xec0388af50022 0x7fc43e80c5110e))))))) (q (q (q (q (q (q (w 0x3167258a4080e3 0x18c6f3855f1919 0x3144e08011173e 0x356c35b871b1942) (w 0x220c439832b0706 0x204438803b10ee 0x21f4038887b0b02 0x356c06289c10972)) (q (w 0xcac65083830e36 0x160443b88731106 0x21ec04088710d6e 0x51e43e803b00e2) (w 0x270433d855113cd 0x1adc1c18d5b0cb6 0x12dc25e84b90656 0xb242c088731106))) (q (q (w 0x1c443d86150c1a 0x21dc43e808110e2 0xec44381470022 0x1c46e0887a836b) (w 0x15442d741ff90fa 0x241412d836a862b 0x27043ff848b0592 0x1c6c6ad85510abe)) (q (w 0xe141c1881d1bce 0x16fc06181b503fe 0x2bd46f686150d4e 0x1b6c43c81470c1a) (w 0x1c443d85810d6e 0x21cc441803b10ee 0x221c43e808110e2 0x38b2008c8890022)))) (q (q (q (w 0x4ea01dcac1050e 0x12b46f9407192da 0x209c6a18d3e8103 0x347c08187cc8187) (w 0x34c0548097028f 0x25e1d1844f01a2 0x394c0dacaa30e05 0x7fe41384b70112)) (q (w 0x51e67f8c53028d 0x14cc044809703fd 0x12dc3f48827028e 0x16cc2d781a1033a) (w 0x239c404855b09de 0x25c0da83a6828f 0x304c04482cb099e 0x350c0618316812f))) (q (q (w 0x18d44d38c7b120a 0x23b46fb88c7011a 0x23c447982c905ce 0x239c0ad88d70ab2) (w 0x18c473782468187 0x30c474860903a2 0x79c32b40c38592 0x7fe07c8cbc836b)) (q (w 0x4212dc7030021 0x11bc4f843c19032 0xffe736813687b7 0x113c38181d70605) (w 0xdf41a2446f8732 0x201a16ac6bf05aa 0x28e21a2c55f0ab2 0xdc453a44ab8ad6))))) (q (q (q (q (w 0x5c4624836a8a47 0x151e1cc836a82e3 0x33922a5c2d713b1 0x117c4e445cd85b6) (w 0x15642db46578b02 0x19ce23b84fa8ce3 0x1c940d184bf0ca1 0x1eae3a886f10f8a)) (q (w 0x2b023ecc29f0425 0x1c6c68347df94e2 0x1fce35b82670656 0x197c0f988d10531) (w 0xa623ffc38312e6 0x25cc32f81f3167e 0xd6c5ac48198706 0x20fe2388c10903b))) (q (q (w 0x34840fb86d50b9e 0x289c33f80fb09ea 0xb3c198855917be 0x1b2c6c684fe90ab) (w 0x173c60848718a9a 0x255c50084fb0056 0x20646fe897a90e7 0x21de2ba891e9033)) (q (w 0xcfa43cc1031495 0x24c60e487b811a 0x65c25881928127 0x21fe1698db490fb) (w 0x220602f8057087d 0x2ffa241c4830cb1 0x3412441c629080e 0xb6c4e1488786c6)))) (q (q (q (w 0x227602b83229113 0xe5c4118a9911a9 0x1164560494386f2 0xf6c26b8bba9297) (w 0x9c40dd84f709f6 0x1adc50086d10dde 0x30ac5e08ba092ab 0xc3c46381f90012)) (q (w 0x26ae5d48822934b 0x2b0c59289c386f2 0xed24e4cbc10022 0x31c23988ef0106) (w 0x26944e4839d0c56 0x270a239c80511aa 0x269635983271c72 0x2f8c4e1c3631cad))) (q (q (w 0x269440282db0022 0x126a4d2c8050ab6 0x2426a884913c2 0x11cc46a89a5118e) (w 0x4044264473900a 0x21244778c870f76 0x231c29980090c1a 0xe5c4d5449b89de)) (q (w 0x60435a49a586f2 0x1e7c2d9871b16ee 0x9c435b85890656 0xe9a4d5c55913be) (w 0x27261cb8e391c8a 0x27fc1ab89ab1046 0x11cc46a88a30936 0xb0c1d344739192)))))) (q (q (q (q (q (w 0x208c24dcd5f072e 0x228c4ff83571356 0x11ce23988c911aa 0x18ac06388ef0b35) (w 0x250c46340c7873a 0xc8c3508347073b 0x166e3dd820d1566 0x5d40be849b0e0d)) (q (w 0x357c12b809d06e6 0x23544648c3b100a 0x1c1e23988c5022a 0x1b2638386c90021) (w 0x1ac423988c50b36 0xc9c296839c8b37 0xe7617181050276 0x834296827f118d))) (q (q (w 0x235436487bb0276 0x11cc46286b1073a 0xb34559427f9192 0x6ec3dd8805137a) (w 0x25e408a811114ae 0x166c31188cb04fe 0x1ac423988c5073a 0x2012063c0c710ba)) (q (w 0x2f3463a88d51862 0x2314464801105b6 0xe7661d88d484ff 0x89c13281bb1775) (w 0xc8c03181e50452 0x24fc2ae8551026e 0x341442e88cf1146 0x9fc52b86b71bfa)))) (q (q (q (w 0x31c46a88cd1092 0x4442cdc8c908e6 0xd5c1ce88050742 0x2324239827f118a) (w 0x21fc1ba8b06873b 0x232c2dd884713b6 0x1a5c3598d09118e 0xc9c33c86750d16)) (q (w 0xd6c1b082ad0586 0x233c451859b074e 0x44435b885d05ce 0xe7446a8c3b100a) (w 0x2334424827f14ae 0x11cc46288c9018e 0x31e46488d5134a 0x4444d28a110b35))) (q (q (w 0x231446a8c3b100a 0x21ac464847304fe 0x2012063c0c705c2 0x235449f855f04e6) (w 0x9ce16483a706ae 0xe5c41185890dc5 0x235435b827306f2 0x33ca063c8c9018e)) (q (w 0x1984602427385c6 0x9b417d427f8b0a 0x2a521cec3611a0a 0x11ce15d886b06d6) (w 0x1942049c0930521 0xa4623684c313aa 0xc322cdc3711691 0xdc42cd886b0d2a))))) (q (q (q (q (w 0x204418b459b872e 0x2dda2cdc0110b36 0xd941ae8ca10e36 0x19862af86b7127e) (w 0x292c33ac4650421 0x1a5629781af1682 0x25944408c1707d5 0x2afc297830f0d2a)) (q (w 0x1b2616d86b30652 0x15120eac1d517d5 0x1a543648409098e 0xca455f852f061e) (w 0x8e234ac2db0d66 0x259471f46c9985e 0x1b242d985771b0a 0x31d40ea86950ab2))) (q (q (w 0xc341fe87030616 0x14bc59289b5157e 0x1c2383c2db0d66 0x1b242d985590abe) (w 0x443838d43136a 0xdc44268ae280e3 0x157c4b688070356 0x23be008854d0ab2)) (q (w 0x347c11c8bad0a45 0x24fa291cd430d6e 0xb2c4a1c32b0f62 0x148c0878239134b) (w 0x1c429888ef0b66 0x4438382db1a86 0x2fcc0d0829080e3 0x16bc2e1859b04e2)))) (q (q (q (w 0xb244358a6b13be 0x1a2c49f894306ae 0xa460088397061a 0x15642af8dad11dd) (w 0xa442d945238a9a 0xe5c186868b0a46 0x4416d870700e2 0x30c0d34291818e)) (q (w 0x1c414885770b02 0x1c606380110e0e 0x2222148c345127d 0x2446c81170e5e) (w 0x45c65345239412 0x2434c88d912a2 0xf41858c63061a 0x25a400445238a46))) (q (q (w 0x35841c8887b11b2 0x27da291c5230c6a 0x19d45a0459b8c6a 0x131c1f588808ceb) (w 0x10244b28545182e 0x75463a859b0cea 0x2afc1fe830b0e06 0x1acc5928bab189e)) (q (w 0xc3c29188e712a6 0x19244ef452385b6 0x31c03885228e0f 0x193c3a340718022) (w 0x125433387c90eba 0x19f435c85f50bee 0x157c36a86d116b6 0x230463388171222)))))))) (q (q (q (q (q (q (q (w 0xa1c54781fd122e 0xb6c0f287030792 0xdbc1b8835711fe 0x148c1e483228a47) (w 0x147c548452386de 0x2401b451f8616 0xca46278c0b11e6 0x193e191851f05b6)) (q (w 0x15643648a1512c9 0x14bc34a89b50cea 0xe5c16d830f18ea 0x166c0ea830b072a) (w 0x1aac4f9459b8792 0x319a34ac8e5006e 0x1b263068c850126 0x1b242ec803d1521))) (q (q (w 0x166c186451f8a3e 0x147c00488f30d66 0x148c47f864f0d2a 0x1c60088071018e) (w 0xe22063c55d1ae9 0xcac28fc7470eda 0xa0a291c5811962 0xa0649285dd0502)) (q (w 0x2bf442d80ed10e1 0x6ec4df42838376 0x166c2a68a248b37 0x156426a84f48b37) (w 0x193e25b85ae8bb3 0x5d217ec05105f9 0x15e468146959c2a 0x4c33183e08d93)))) (q (q (q (w 0x1c0e00380fe87c3 0xc7418d804f1655 0x152c190472f859e 0x216e187888b063a) (w 0xee2f3865b0075 0x380a2e8c5ff0ba1 0xc3c44581b51686 0x22ea2ffc1bb059e)) (q (w 0x21c6187888b06c2 0x3ec438487b85e6 0x1394234488181e6 0x139654f8ac488d3) (w 0x222642e83c310bd 0x102e2058a9f0885 0x368412185b91601 0x29a420845b9840e))) (q (q (w 0xc7a208c5bf001e 0x1b3a43dc2cf10f6 0x422dec3610b7a 0x25bc20a48bb86e2) (w 0xb741c98354882b 0x3154008435586e2 0x35dc325879286e3 0x3bc07a8d230dda)) (q (w 0x296436a867f0d72 0xb3c1b18d210da2 0x1b442468a4c9183 0x25d2477c3631182) (w 0xb2c66549258222 0x61c0c2850692df 0x1edc0a6887c937f 0x25d4541807b034a))))) (q (q (q (q (w 0x25d608885310272 0x29b24eac353173d 0x1f7221cc1110872 0x25d405687fd0342) (w 0x27024ecc45d0336 0x17a628c86c90bd2 0x60c2d98def1845 0x27964378a2f0656)) (q (w 0x27644ba8c230b65 0xde42f489e51036 0x356c658832b0e36 0x216442f85310d6e) (w 0x28bc245845d10d2 0x17a6431886f10c2 0x1adc70e844b0b95 0x276626a85cb8ab2))) (q (q (w 0x218c20b88610bd2 0x17a6245886f10da 0x17a429784030a41 0x1e5c621885e8bd3) (w 0x1ec3db846518ba 0x1f745ff8445033e 0x21b443189410a5e 0x12a42bb860d098e)) (q (w 0x1e5e2f485a11036 0x14c45dc8acb0275 0x1e5c43089d910be 0x105c30685e90952) (w 0x122c437886d10c6 0x26ac49f45e9898e 0x2d5c40d87978ab2 0x2443084030a5e)))) (q (q (q (w 0x21bc436886310b2 0xcac43745e98bd2 0x153421c8c229283 0x26c221cc86310be) (w 0x67c3fe87dd0222 0x14c421c85b3033a 0x21bc431858910be 0x2d5a4d5c5e90873)) (q (w 0x136c65749d98806 0x25ec29185bb1942 0x277c38d864d1582 0x1e7c6588d5b0d6e) (w 0x30ec3d54523927e 0x16cc658879f0a46 0x24fc4ef82711bce 0x148c33083168a47))) (q (q (w 0x157c4ba87fc8a47 0x28bc19583790a46 0x26ac40d89d910c2 0x21642f4885f0a62) (w 0x1174437886310d2 0x1ad44bd445d8916 0x9c41c3818117e6 0x1b442d985af0e36)) (q (w 0x156435b89df0656 0x10e4291c5891696 0x21bc431886910b2 0x36f40b180d88873) (w 0x25ec39084d70d6a 0x16cc3cf82710e9e 0x15644ef8bdf0e36 0x21a442c89410db2)))))) (q (q (q (q (q (w 0x197c32e88630872 0xcec53840d990de 0xe9a0b1ccc70d12 0x29c419b833b90d6) (w 0x9c41ab857b10b2 0x15644ef86d717be 0x2aec0d245e990de 0x17a62bb85e908ce)) (q (w 0x3b46b8852f00a9 0x219427d81510c5e 0x119c3e083db034a 0x15644ef864908ba) (w 0x10e440d886f10c6 0xe6442b886b1912 0x21a42f483970726 0x142421c881b08ba))) (q (q (w 0x58c2bb865d0bce 0x2f7c2ac89df04e2 0x3642bd86d70bda 0x216443788630622) (w 0x215c37a821c80ab 0x19bc5ad80710e9e 0x58c34380550ffa 0x15644ef8bdf04e2)) (q (w 0x10e420b886910b2 0x1424188886d09de 0x1b74431857b0cbe 0x17b443780d90dae) (w 0x32d462f87b680ab 0x58e008852f184e 0x1c210ec31113a6 0x105c10e88571876)))) (q (q (q (w 0x876437886d10c6 0x5444bd84670349 0x21640388abd06b6 0x36a1c9c86d10d2) (w 0xe4c42b89d313ae 0x15644ef8bdf04e2 0x1b5c02a821d0ffa 0x3642bb857b0dba)) (q (w 0x105c434865d0cbe 0x218c21c881b08ba 0x1d9a02ac31110de 0x2aac1b3832b17ca) (w 0x180434f8ca281b3 0x219c35784070c52 0x13ea02ac65b00aa 0x30ec0b1421d8b9e))) (q (q (w 0x58e3fe886310de 0x2a0c4b28c2d032d 0x2b842bb83790a5e 0x206c02a8163180a) (w 0x172a02ac86f0872 0x2450b84d508b2 0x218c20b805510c2 0x25ea02ac86f10da)) (q (w 0x28bc658871b0f3e 0x9c4434885910c2 0x21bc35b86cd0da2 0xcac683848482c7) (w 0x1aac65681a48727 0x1ff4008811d0956 0x17cc538835d06b6 0x25944338c5d0b76))))) (q (q (q (q (w 0x1e141c9857716de 0x21645dd875d0b86 0x21bc436841710d2 0xd5c21c881b08ba) (w 0x14ac271850904e2 0x353208ec05510be 0x15dc43289651596 0x14ac08e871b0c96)) (q (w 0x1b4402a885f02c6 0x21bc35b88630d9a 0x68472e87fc823b 0xf4c3a3879b1712) (w 0x16cc2d7879f052e 0x15ec58781a5180a 0x117420b88690a6a 0x1b44138805510be))) (q (q (w 0x21bc35b88630d9a 0x2fcc2c285ae82c7 0x218c0b1811d06bb 0x3ac3db411d90de) (w 0x1a44349807b02a2 0xf4c6d28139034a 0x14c46d88a6d0222 0x16341b980a282c7)) (q (w 0x1ff21e9c4570956 0x4742a6855f02c6 0x10e440d845d10c6 0x334a08ec05510be) (w 0x2ef44ef41638806 0x1adc2ac850d17be 0x375a201c5850af6 0x10e63ae89c10e7a)))) (q (q (q (w 0x4222bc57f0989 0xb7c008410f821e 0x11762a885b285bf 0x3902242c6870b79) (w 0x9d40c944c58136 0x33c3c1814f02f6 0x46c08487b70152 0x9d604d8c09098a)) (q (w 0x42262c6270ed1 0x24b400841cb8396 0xc1618280108a57 0x42184c3090021) (w 0xda40084307860e 0xdbe1b7801086d3 0x4208bc1170021 0xb9c09043038606))) (q (q (w 0x40e08180108243 0x1ab2089c1130021 0x1aac00845cb85ce 0x17ce35480108bd3) (w 0x42180c3010021 0xb6c00841cf839e 0xbfe17f801085b7 0x4216ec2dd0021)) (q (w 0x75c00841d183a2 0x76e0ed801083af 0x78a0eec2e703b9 0x269c00841e385ce) (w 0x1aa64f980108cdf 0x42017c02f0021 0x1b0c00846ab9492 0x1b0e55380108d5b))))))) (q (q (q (q (q (q (w 0x4236bcb190021 0x2c0c00846d994d6 0x1d9e64d80108deb 0x423b4cbab0021) (w 0x47c00847859322 0x1e6e5928010823f 0x423d5cc270021 0x6bc008492d962e)) (q (w 0x250669a8010835f 0x424b2cce50021 0x33ac008497599ee 0x182630480109323) (w 0x420adc15b0021 0x358c00849a798be 0x275e1738c5a9357 0x424f2cc0b0021))) (q (q (w 0x2afc00842338466 0x27a66fb801093cf 0x42486c90d0021 0x69c00841498292) (w 0x6ae0d58010834f 0x4219fc33f0021 0x41c008478d8f1a 0x97e12f8010820f)) (q (w 0x42293c5270021 0xdb400841198232 0x27b663a801086db 0x42213c4270021) (w 0x31ac00849f19cd2 0x26064c0801093e7 0x2cf21a5c34b0021 0xc2c00849f785ce)))) (q (q (q (w 0xe461c880108617 0x42173c2e707c5 0x313c008403d807a 0x27fe5f5801087c7) (w 0x423d0c7a10021 0xc340084a039cd6 0x17362e68010861b 0x420a3c1470021)) (q (w 0x399c00840938126 0x30e06180109413 0x4204bc0970021 0x754008446f88de) (w 0x21e643c801083ab 0x42369c6d30021 0x1314008435586aa 0x17cc0d889bc8023))) (q (q (w 0x2ed2262c5db0bbe 0x15944e149bd8b7e 0x2fcc22c84229387 0x255c4408226942b) (w 0xdec1c0874e9463 0x3437987170266 0x3ec3c482fa9493 0x166664185988f13)) (q (w 0x23ca525c1b305f5 0xdf41fa4a4d927e 0x157c19888c0949f 0x15fc47785ae9183) (w 0x157c368863f1182 0xd8c198830f1116 0xb6016825a8c7f 0x23066b98b7f0de5))))) (q (q (q (q (w 0x14fc477c47b1169 0x29a6341891c94c3 0x1462535c6b71bc9 0x2cd23bbccf90eee) (w 0x7da53ac31b0d0a 0x2b82547c363066a 0x9c45388a959a0e 0x2a6e49f89df0af6)) (q (w 0xd8411182691a09 0x21ca551c3350366 0x1adc2ac84fb07b6 0x280458f8872954f) (w 0x1d860d0876090e7 0xc7c18d84371491 0x29d2555c68709b2 0x14240604a7583de))) (q (q (w 0x105c2778d5d01da 0x218c0fc88f69567 0x188428484171566 0x22820fcc0090c2a) (w 0x222c44d88950a46 0x359409d41f983f2 0xfb440a86ff041a 0x188c48d8a171882)) (q (w 0x1c744834ab3921e 0x13bc28485331566 0x290c40a471d882e 0x2ace16d81ab1236) (w 0x13542c1891d0e39 0x243440a471d91fa 0x7e438e889e957b 0x1acc185830c83f3)))) (q (q (q (w 0x227c0fc88f1061b 0x246c6a488fc8e3b 0x24342a686f4957f 0x96c1e18abf102a) (w 0x187c10a86b313ce 0x7e4478871d120e 0x40c3c6471d913e 0x21b43ca81cb117e)) (q (w 0x2efc12d81d50e3a 0x7e447886b313ce 0x205238ec89f05b6 0x162409d8d651a7e) (w 0x288a3cac91b11fa 0x2d612a80b511de 0x14a425184b11445 0x2640be80b5081a))) (q (q (w 0x1acc09a808f04e6 0x4da05ac8bf09d6 0xdcc05a82739aca 0x23f448d8d49102a) (w 0x6b4108879502fe 0x22fc1718bbf04aa 0x346c58d40b58d66 0x1acc5df8257016a)) (q (w 0x246c20b88fd0b12 0x1fd205ac8bf05c6 0x4dc04384b19a36 0x2d46a488151aca) (w 0x2d648d88fd0b12 0x156c26085890b61 0x4dc03a87f51236 0x13bc0b0819d0242)))))) (q (q (q (q (q (w 0x30fc0bc45b1802a 0x14a4260819f16d6 0x4d403a80590fea 0x23f42c4801502fe) (w 0x2dac530817a8f2b 0x34c13b805d0a52 0x1fd458d80990196 0xf241b987950166)) (q (w 0x1acc32389a10646 0x33a447e801502fe 0x2c6c5a3405d816a 0xff468d82570fea) (w 0x17402d80570412 0x16c440a86b30b12 0x17648d80b511fa 0x67c2ac8be11235))) (q (q (w 0x246a05ac9930fea 0x2d412bc8151882 0x227c478805d11fa 0x4a418f405d83f2) (w 0x6cc68940b583da 0xf0c5d180a683f3 0x194c31785da87fb 0x14bc09e45b187aa)) (q (w 0x11d4328464780f6 0x1e565f28a3e88eb 0x239a477c55911cd 0x209c1c2832b0b12) (w 0x224c13082bb120a 0xc1c3c281d705ba 0x23cc08b86a70606 0x29342af88e68577)))) (q (q (q (w 0xaec45d880906ae 0x279e0d88ab68577 0x19c2511c1b11879 0x1a0c5554a4d8342) (w 0xa4c14b89d294c3 0x32f44044aab8662 0x2afe47880ed0222 0x23ca561c2df060d)) (q (w 0x25c413819d17c2 0x1d42ad813f0a66 0x347c0878a091012 0x282615d88e711ae) (w 0x2b1609d8c650a65 0xb7c18181db0f9a 0x17cc087852b1176 0x2ef43684acb8576))) (q (q (w 0x16dc25f86b713be 0x156c0d085850af6 0x22ac4768809028e 0x235c2e18acb11ce) (w 0x23cc50487e90576 0x384c0dd8474828f 0x36ea15dc24d1b4e 0x14c409f44758222)) (q (w 0x22ae1278741097f 0xed2504c6251985 0x10f6223843d00f6 0x22ac085824f117d) (w 0x14c465a86a70a62 0x110c02f8cd4888f 0xf64298807b0c5e 0x16dc20a82389597))))) (q (q (q (q (w 0x202c1b18a26882b 0x10245658a57082a 0x2824221853f0a86 0x3b423a807b002e) (w 0x11ec25b854d194e 0x10f426384cf1336 0x93c353810b0c5e 0x14c445586ab088e)) (q (w 0x11842b9441587b2 0x18bc21e847b082a 0x22ac23a899b0216 0xf64353824f0a62) (w 0x19540eb85de8217 0x99c7098818849f 0x1adc187888b059e 0xf664ef85510aba))) (q (q (w 0x198220ac58112bd 0x42c42444478b02 0x30ec330447598ba 0x2164434886f10c6) (w 0x11e02386f688f7 0x218c437858108f5 0xcee16e833a88f7 0x11ec3fe852b1176)) (q (w 0x21bc2c0832b06f2 0x9d223dc5e910c6 0x10e213ac56d099a 0x3164e08615018a) (w 0x14141ef83e507a5 0x134c4ea8c2b0d4e 0x1544062848b1b36 0x21742608de70a9a)))) (q (q (q (w 0x216443480b7023a 0xcac6588d5b0222 0x28bc43786b70e36 0x163221cc8630a12) (w 0x122c0d284ab02e2 0xcf456044c78222 0x335c48e8d150da2 0x131c06284db0aa2)) (q (w 0x11ec42c886904ea 0x1adc38d8cb11ab6 0x2174431832b06f2 0x1424517886f023a) (w 0x1ff421c87dd10c6 0xb2c1058636818b 0x1f7463888670646 0x2a6468d885706f2))) (q (q (w 0x474437885d1262 0x1ff4062881b0b06 0x30ec43740c590c6 0x316431847b018a) (w 0x2c3a13ac57b08b9 0x2eec3788be50dfa 0x194467387bd0f86 0x16245a5433d8d96)) (q (w 0x31470d88608873 0x218c4378c3b0ffa 0x11ee296837088bb 0x31622e80c510c2) (w 0x21b222ec56d180d 0x9c419e40c5818a 0x15644ef871b0672 0x131e35b832b17be))))))))) (q (q (q (q (q (q (q (q (w 0x1ea4214452b90c6 0x21a4295442992f6 0x217c42e85c310b2 0x2ff2295c86f018a) (w 0x14fe357801514ca 0x13922a1cdd317fd 0x150c3db840b1aaa 0x1abc31285bf0a7e)) (q (w 0x14aa205c4070552 0x13a421744e5823a 0x10be20386af0aee 0x1394217852f0815) (w 0xe661cc8ac68817 0x2f7c217c3570935 0x31442f886f0d6e 0x180c1cc8e2c8a57))) (q (q (w 0x1ff21ccc52b0b7e 0x3b40b481a51472 0x15d41de84fb02da 0x196c5708d0708ce) (w 0x9c429588570732 0x277c40d8bdf06ae 0x162435b857b0b0a 0x2164434855910de)) (q (w 0x217435784e50aee 0x218c062885f0816 0xe660ed89fe834b 0x262a0d2c6230349) (w 0xe0c2fc885707da 0x197c2bb8ae106f2 0x102e0d2886709ca 0x14ae1de84bd083d)))) (q (q (q (w 0x2e3a29fc72f10ad 0x5a400f86f31b66 0x331c5d2842509b2 0x30dc5dd83bd097a) (w 0x100c4ef83f704e2 0x15ec2c2855917be 0x218c2a1c6b70c2a 0x21a443686150816)) (q (w 0x170c062885f10b2 0x6960d2886709ca 0x6960d2811d10b9 0x102e2c7859708a1) (w 0xa265af82891c55 0x218a0d2c1a510dd 0x69443084e5145a 0x13960208c36834b))) (q (q (w 0x15ce35984eb0a51 0x13e4e9804f0a0d 0x2aec1bc83970a7d 0x119c1de856f09f6) (w 0x131c19e85770b02 0x148c138835b1036 0x21a4437893f13be 0x15342e188590622)) (q (w 0x6942b8885f10ba 0x3482188c863018a 0x11f434a433d8d02 0x241223ec5710072) (w 0xb740eb881b10d6 0x22ec0d583030a46 0x21a4188810f10de 0x6942b8885f10b2))))) (q (q (q (q (w 0x30da0d2c863018a 0x4740d2431183be 0x135470e84a0823b 0x9c17881c4834b) (w 0x29c59384fb08a2 0x339c615864b0c9a 0x156443689df127e 0x2194444885910d2)) (q (w 0x31442f885d023a 0x123453b411d90de 0x15408e41c5884a 0x156062885f10c6) (w 0x23c2062c62116fd 0x2eca08ec8d3125e 0x73c181448d894a 0x129626e8a808943))) (q (q (w 0x274a29fc37b1275 0x37a22b7c3830e6e 0x15c63c98b690efa 0x2fcc32e8591092d) (w 0x107c00f8046892f 0x15645004047884a 0x1a560a68b148cc3 0x3d40b382d50009)) (q (w 0x99c2b789dd138e 0xd8c16786b7127e 0xe0c1338d9e800b 0x1aae2ac889082cf) (w 0x228237eca191121 0x11f40be473793be 0x1ede30f859a88fb 0x1f7643e89330325)))) (q (q (q (w 0x1ff60a380c31c61 0x2b9a40cc5851525 0x6845db8275167e 0x1c3c34480d90a96) (w 0x15419988191912 0x25c06188930fd2 0x1c413885c50b9e 0x1e5c49f89df104e)) (q (w 0x23bc4768b610d6e 0xf2c4f488c71076 0x23a447887fd0da6 0x7bc4e04097828e) (w 0xde42bd8ae10636 0x231c1d3894319ce 0x21ac0d88333036a 0xc0c44982cd0a62))) (q (q (w 0x1e144f683710db2 0x24fc4ef83570c96 0x23a43fe88ed16c2 0x15408b85e9028e) (w 0x23cc04b88d702b6 0x243440440c391e2 0x56c0a3854d0abe 0x30c479809711ae)) (q (w 0x30e23d809791ce 0x50206cc24700a9 0x22ec1bb41478226 0x51c017827586ae) (w 0x153448a414791b2 0x76c47a89ab1406 0x76e08983030942 0x76c1ab88bb04b1)))))) (q (q (q (q (q (w 0x51c4a988fd11fe 0x31620a3c0c311b2 0x2bac48484f5038a 0x23d20edc9170c42) (w 0x188430d80550ece 0x21ac2b2894284b3 0x20a436b81571016 0xde43b488951242)) (q (w 0x16fc1a841578656 0xfb453b88f50be6 0x202a1bbc6af0a52 0x17cc0d5830715aa) (w 0x152e45d83028797 0x280c55b880b0362 0x23dc1e588f50786 0xb7c0ab857706ee))) (q (q (w 0x4dc031892d09d6 0x236447f810304b2 0x51c3eb89a712a6 0x51e47e80970186) (w 0x55e30a833314e9 0x23dc02a801111e9 0x96630a86210c36 0xc1a1bbca0311e9)) (q (w 0x25c21e5c68f0d42 0x9d418183a70362 0x1e402a86210666 0x23f4464813700c6) (w 0x1a8c0d883048b8b 0x324199822b0d22 0x18c03c813500aa 0x1abc33c86068d1f)))) (q (q (q (w 0xdda33cc6c3081e 0x1e0c6ce43778be6 0xc140f282dd0452 0x15415688c90cf2) (w 0x88c0f28aae8cf3 0xccc33c81b114ba 0xab4207800f00aa 0x8ec2dc467991fa)) (q (w 0x23d416e83c3060a 0xddc33c8011116e 0x9641d382ad0d1e 0x43c40588fd1192) (w 0x32e43b488950b8a 0x4646c827511b2 0xad43f588c300a9 0xc1211dc2ad0572))) (q (q (w 0x1e0c40582dd06ee 0x1bc0d887eb06da 0xccc0f78b930446 0x15215cc615055a) (w 0x8ec15c85b98592 0x4447b8275074e 0x32e44648769112a 0x279a008c8d911fa)) (q (w 0xb7447a83050786 0xcac47f423b8782 0x1a8c02f85290aee 0x72c21389e51a72) (w 0x202c1bb823b04c2 0x232403c8137021e 0x17e47e83791972 0x13e411385630c21))))) (q (q (q (q (w 0x3b40d88c371866 0x23e41bb8307060a 0xdb451188f48477 0x1a1c11d880b0356) (w 0xc6c07082cd0d0a 0x7bc0ab83f10642 0x10402f80550666 0x23f41bc8cb91192)) (q (w 0x15c0f08a9e80bf 0x43c070c1370796 0x3820f0c40f0d5e 0x298a070c40f0d5e) (w 0x9841a786a509a6 0x299c47a85bf03ae 0x384076830105fe 0x78440586af0362))) (q (q (w 0x1c42070ccb91192 0x8ee36185f30c46 0xc6c57f82170389 0x1bd434381bd0ac6) (w 0x23d41e18c3314ce 0x38418180ed0476 0x10419981e11016 0x17c47b837911f2)) (q (w 0x23f465c88c904b2 0x1c4a070c8d90022 0x38402a8079040e 0x964008805f11ee) (w 0x236447e8cb91192 0xf2c09a852480bf 0x103c30580610d3e 0xccc5e740e18d5e)))) (q (q (q (w 0x716031807900aa 0x23d40f0c1d100a9 0x3b41f68a6702ae 0x6c40e2813700c2) (w 0xc6c166830480c3 0x202c19981ef06ee 0xc0c29c810f00aa 0xa7407088f700c2)) (q (w 0x17c14d82a7054a 0x232412c801106f2 0x17e46c88fd1972 0x299a030c3770d51) (w 0x43c40580610362 0x15c47a813701da 0x17c44a83e30616 0x23f465c88c904b2))) (q (q (w 0x30c0a3801111b2 0x30c46c8275012e 0x250c05d87f68023 0x43c1a285b30b5e) (w 0xab423d80750276 0xd1455c84c680bf 0x45c0d787bb0f8e 0x2d840768113021e)) (q (w 0x24c447240619a3a 0x18409d40bb904a 0x100a02fc9a700be 0x1efc3da89e917aa) (w 0x15dc5b087bb0f8e 0x15dc459847b151a 0x34aa02fc9a700be 0x22ec1a28061927e))))))) (q (q (q (q (q (q (w 0x30e017807f06ae 0x96c5ad828716c9 0x17cc0d58307102e 0x15644f48b7b1212) (w 0x239446a891705be 0x1e9433240e18f8e 0x89c15981ef0ea6 0xc0c1bc81b10dc2)) (q (w 0x24fc6738357074e 0x2cfc35b82ad16f6 0x22ec08341478666 0x15641a288250f7e) (w 0x20145ad8b6482af 0x51c3dd88230dae 0x24c40ab8b5516f6 0x23c05b80e1167e))) (q (q (w 0x14b4061813500c6 0x51e02a833300be 0x14a434886a3060d 0x250c1ab85770a4e) (w 0x11bc1d341c5927e 0xd1441288bb121a 0x24c40e2854d0ab2 0x15dc34d8d6c838b)) (q (w 0x76c40b85af0356 0x1fdc2ac8d290982 0x1640e288e511aa 0x4d40a3804100ea) (w 0x154031805f0a5a 0x24c43ed405f855a 0x269c3e341478fee 0x269c41041c59262)))) (q (q (q (w 0x32220e2c52f038a 0x2dec37487611032 0x1f1c3da87e30036 0x55c076810f035e) (w 0x7140bf813b134e 0x14bc03d808908f6 0x25c5b0805f010a 0x17e00880550666)) (q (w 0x269c1dc8aad0fa9 0x24c441041578a5e 0x1ec0ab41c58f8e 0x395c46d4157810a) (w 0x9b46b98b9b037a 0xd1436886d50d76 0xd5c45d85f316a2 0xb7c23d83030612))) (q (q (w 0xccc5b080d50206 0x43c2a541bd8362 0xcc35680c283b7 0xc0c1ab80608187) (w 0xd94560406183b6 0x2aa449f8bf3062e 0x15dc69585af180a 0x2d5403081350a42)) (q (w 0x23c23d8059068a 0x1f1a030c0c303b6 0x17cc4bb823b8e0e 0x1efc1a289e90f72) (w 0x6f423d87bb0faa 0x76c061806100ea 0x6c40f281e702ae 0x17c11582291726))))) (q (q (q (q (w 0xccc0318011012e 0x11ec1f3405f80aa 0x25dc2f086530066 0x22a454b85f30b7e) (w 0xee45fe40338c1a 0x1863578465080e 0x17cc08182df0611 0x1ec0308c5d0faa)) (q (w 0x185c3068033010a 0x269c3ea403380aa 0x1834297807b00c2 0xcc01880550c2e) (w 0x13ac1a8892c80c3 0x1abc54f87bb05be 0x22a454b85f30b7e 0x1884019803100c2))) (q (q (w 0x25c187805f0c1a 0x1c4447403380aa 0x17cc183405f8c42 0x27a449f889706ae) (w 0x224408182df1142 0x223c23d87d30d56 0x1f84694880080c3 0x184018807f03b6)) (q (w 0x192c4e04061911e 0x1b844ef8b5f1056 0x250c2bd85851752 0x6c411280e10d6e) (w 0x17e02f8b610f1a 0x30e08181351681 0x17c2a6825f0689 0x23c05b82c10186)))) (q (q (q (w 0xdbc2f3802f13da 0x79410883790616 0xf8c3b483c9072a 0x15403082db0f36) (w 0x26ac44b405f80c6 0x1a8c5824061911e 0x43c0d585af0a4e 0x30e2608d291002)) (q (w 0x30c69488bb1001 0x1aac44887e100c2 0x15c02c83e3111e 0x17e02f847b00ea) (w 0x21429789a70fa5 0xe5433a406180f6 0x1ec03083e30ed2 0x320402f80850a5e))) (q (q (w 0xce00880970066 0x75202fc41700e1 0x33bc04b406186de 0x12e461b40c38066) (w 0x1f5446e88cd0082 0x13ec55c847681c3 0x6741c988d482af 0x9c43e181570902)) (q (w 0x135c3668c190ebe 0x13dc41e867f0d06 0x16cc0768b611cae 0x55e5aa85770b5e) (w 0x23940dec9a50fcd 0x55c4b681d58342 0x16cc2d78b5501c2 0x40c08980ed1092)))))) (q (q (q (q (q (w 0x43c08b83450186 0x16ca070c5770022 0xd144b6857703aa 0x55e008810f022e) (w 0x67446a8bf31911 0x2eea0eacb610902 0x75412ccab90972 0x11b413884f709ae)) (q (w 0x2d841998a010c72 0x395c2bb85af0b66 0x11b412c41d581da 0x8341f142598b5e) (w 0x40c08987bb111e 0x1f4c01e87b884bf 0xf655c8c370082 0x9d608181130f8d))) (q (q (w 0x320412f84b90079 0x3840ab85af03aa 0x3b402a80970aee 0xd1406181030226) (w 0xf6008810f022e 0x1e8429484d31b79 0x11da070c0ed0d66 0x136437386cd0f7a)) (q (w 0x13dc55c83c50cfe 0x200472b836509f6 0x25c5b0804101c2 0x43c08b834501da) (w 0x1e5c41041578022 0x1f4c13a879b03ab 0x97e081811316c2 0x97c0708157111d)))) (q (q (q (w 0x3222070c011012e 0x55e5b0879706ba 0x1c5c0998bc9075d 0x96461b800d0b0e) (w 0x2d8402088d5078a 0x136426b84fb0c72 0x55c3e3827109ee 0x9c427d84710c72)) (q (w 0x280427b867f0da2 0x3b407080110666 0x45c1a281030226 0x2372006c011021e) (w 0x236c01d864b1536 0x9ec12786c313ca 0x34406586e10cee 0xe9c054890506f2))) (q (q (w 0x290c1ab8271104a 0x11e435b893f19ce 0x2d8416587191286 0xc3c0d788df0226) (w 0x23145ad8d290fce 0x43c08b834512da 0xec4ef87188077 0xee08b810f068a)) (q (w 0x1e6c4128a430e31 0x344b6803b1122 0x43c08b8345007a 0xcc02a8011012e) (w 0x2ea4472400d8186 0x1e6c3b4882506f2 0x1e5c40f403b9122 0x1e5c46a403d9142))))) (q (q (q (q (w 0x3409b40c39046 0x3524415400d8066 0x2012019c909101a 0x3542065c8231486) (w 0x12745fd40e18aee 0x18d44ce833f039e 0x6be43c852f011a 0x2814484804d11c9)) (q (w 0x18c41a2804d927e 0x12844ce81db06ae 0x44e0ad8113039e 0x17d45ad836514e1) (w 0x242448084d7077a 0x13dc27d8b79101a 0x19144a141cf9356 0xd94278864b0cbe))) (q (q (w 0x236c46e89df16b6 0x2d840e788e5100e 0x2bfa0e7c34516aa 0x20ec6fe804113f2) (w 0x1eec27b84fb0d6e 0x25e446a88cb119a 0xc0c0768103039e 0x7945aa804d06ae)) (q (w 0x267411f862b0c62 0x25c0d781130592 0x44006815b068a 0x32e06588d48227) (w 0xea019c9ab0065 0x241406580330176 0xce1a2804d06ae 0xb2408981cb03a2)))) (q (q (q (w 0x3404b815b035e 0x3494402403b8022 0xda44828aef1486 0x7446498aed014a) (w 0x18343378247048a 0x6bc16483450076 0x44006815b012e 0x72c019403b93e2)) (q (w 0x56c0d782c90606 0xca026c1030ece 0xb24019c04d06de 0x1363b3815b035e) (w 0x7543df40a58206 0x121c0be40bb8f8e 0x12dc33d84830cb2 0x8f413082a70b6e))) (q (q (w 0x76c0a983a70396 0x24b43b380a51176 0xb245b080bb0206 0xec041807902b6) (w 0x2960088097001a 0xca065c10f0231 0x32c02640338ece 0x1eec69487e2809b)) (q (w 0x40c02641138036 0x6bc05280cb0226 0x1e404b801102b6 0x3401d80870106) (w 0x44c0818032809b 0x56c0d782c90196 0xce043808300f2 0x20aa052c0c31189)))))))) (q (q (q (q (q (q (w 0xf40538147033e 0x23945d48824807b 0xf2464980a5007a 0x72c11e877506f2) (w 0x149c1e583a70362 0x1d9c45d81db02a6 0x2ec11c8103125a 0xb245b0804d0066)) (q (w 0x20c03c815b035e 0x44006803b010e 0xde45d44033812e 0x32c4728825074e) (w 0xcc1a285591176 0x44006815b0592 0x1b0c1968284801b 0x20cc498871c8067))) (q (q (w 0x6bc46988e30196 0x3b455c403b82b6 0x156c48281cb0606 0x56c4718d491066) (w 0x238c2ad83c317de 0x1904123403d82b6 0x13630481d10c62 0x2054026803d120d)) (q (w 0x6bc48d88d30076 0x56c00680970592 0x269c45f403b8022 0x2b0a01ec52f1972) (w 0x24c4419404d8206 0xc3444f846f0177 0x75c32a80328187 0x20546a48833089e)))) (q (q (q (w 0xe8c01e80c3021e 0xe642f9847b11c6 0xb2c69387f48067 0xe6401e83a711a6) (w 0x238c2ac810f102a 0xc1a061c03308f6 0x25c01980c30676 0x241c2f9891b0022)) (q (w 0x30e440a4033801a 0x30e48d83571176 0x32e46989990f55 0x3400880c30065) (w 0x187c1e186d28067 0x25c23d88e30196 0x30e02a800d0022 0x32e2a6855b1579))) (q (q (w 0x40e30f83c3132d 0x15430f8c7b0de9 0x234c1e185c30196 0x11ec4718011007a) (w 0xec48d80330186 0x882006c00d012e 0x291c2d94011804e 0x6844fe403b974a)) (q (w 0xf628484ef1836 0x28740cd40979236 0x22ec0068509005a 0x273a016c25b0156) (w 0x3440a81a10abe 0xb2055c91b1176 0x157c05587f50c9e 0x22ec1b78815089e))))) (q (q (q (q (w 0xb648d800d0b02 0x27b416e886b1a79 0x246c35b800d0b02 0x23f445f8ac50157) (w 0x22061c00d0a12 0x32e3dc87bf0c3a 0x23da089c509158a 0x196c0f280590c16)) (q (w 0x2b8418d81371bb2 0x225447a87d70666 0xdc401b8dc112a2 0xb7c061811309de) (w 0x341e58527059a 0xde40eb80611692 0x24140e58055074e 0x297408989ed0606))) (q (q (w 0x166181800d00aa 0xc0c0e582c91209 0x241416e886a8227 0x1642f981d7060e) (w 0x30202cc1130606 0x370447240c19302 0xde462e800911b2 0x10ec1d38b4917fa)) (q (w 0x4dc09d8a5d0866 0x260402680c10be6 0x342848059002a 0x44c1e585270606) (w 0x540178136802b 0x21ac1a58354802b 0xe644828097102a 0x238c006811300c2)))) (q (q (q (w 0xbe00a88fd0156 0x30c083803d1029 0x23f405588e3005e 0x5600680151236) (w 0xbe44a8a7b1051 0x36fa01eca7b1049 0xe9c1bc802f0a12 0x52401b82dd10d6)) (q (w 0x14cc27785e913da 0xc0c00a85270a12 0xf4448404d801a 0x136026813a807b) (w 0xbe006802f11fd 0x14246a182c918f1 0x16600a802f001a 0x8e40d589f514b9))) (q (q (w 0x34f443582cb05ba 0x18635b800d1836 0x18401e853106e1 0xbc6a1830300b2) (w 0x34284804d002a 0x228454e8036807b 0x34181802f007a 0x67c4fe403d802a)) (q (w 0x20cc48d88e31836 0xb6c03889ed11fa 0x3420b8509007a 0x20a200ac04d002a) (w 0x23f201ec57f0b26 0x42c464402d805a 0x29ec2af87f8809b 0x310440f4059927e)))))) (q (q (w 0x205a02cc0591002 0x3401780590122 0xbe00a88bb06ae 0x22ec1ab815b0521) (w 0x27544e04059802a 0x20143108dcd180a 0x17a412d8da5050e 0x15441a288111002)) (w 0x31ec2a6855f0aba 0x22ec5b0805900aa 0xb40068581002a 0x2cc02f002a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,172883549119456018583477910718246922985490),(3,88859811269310238687559699),(4,66527433515093),(5,218259904036963),(6,704564),(8,16926732546704361415311365),(9,119860593524869),(10,12617678900),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(18,8523702359),(22,103914520117300),(23,100066162540596),(25,6711590964),(27,11073994836),(28,116561655931021),(29,1405091243349759389256101747436039044876992542),(30,86867794649167),(35,1012666387158558897180176982034),(36,4464503924088960884743),(37,556723056231522445206479249962560507011125),(38,125908376354888),(39,4464391319804625461255),(42,1376296),(44,819736504565506100),(46,4427601423794417606687),(47,110513200504884),(56,100613434703924),(59,8560262138234951311495),(64,126457260597391),(73,1044961019913642036),(82,7822320294046252728386),(83,3837377681477190885412),(87,609136323133382041685091147919),(88,86321663098964),(89,572010483889201169),(90,2066283061725517570055),(92,8523210791),(93,711638568166760503),(95,486445941139333156),(98,36572699520205264292986887),(99,314470321470447075263718572076),(100,1040450275608510599),(101,564564736369625805149405110313),(102,936835043887792261),(108,1044931881580167208),(109,32038784983802034472189980),(111,10404368998033204142103),(112,122610378350672),(113,855771350375227534),(114,69823915677937673894011027),(115,73753182891143743805882501),(116,802216581217963555740656402436),(129,3726679198787327827985),(133,15369674953),(135,10537312308),(139,14295408692),(142,7896107249450772840470),(143,7969952817075350298676),(144,7822122130718134927413),(152,122408425204430165802319938),(161,36874525164759746403885085),(165,53331481927712),(170,74357129228999522687541286),(171,172881056634402428091192259159963931697196),(172,544758907139085354416674603140),(173,14295572532),(174,4949482416688577839797037869613064),(177,7969961827575354916999),(178,1416245700833052628831042351110314079472173100),(179,122106193799066102127845429),(182,127008962699471),(184,7010614015760914325645),(195,436899746759041055),(196,262470492295739760873408970758),(198,207995991008910979545320988678),(199,4058752127206894788649),(204,14497259667),(210,302087596125729434168235507784),(211,999899733865783348),(212,224307217989731),(214,118209782268051),(218,31434137593042084462665764),(222,7821991496088747147280),(226,5829828726513952628791),(227,10773348923201055662084),(228,10773348927599370608644),(229,95119098552372),(238,774711505958502453),(239,14647097636781151133702),(240,125905154768936),(241,1026915284114505781),(244,727940178971566247381821734952),(250,468430991934283783),(251,414364154825449508),(252,32947065759496695808598024),(253,10847144912193109417993),(255,544982287847432221),(269,32040297805993102333558828),(270,4021845122214286106644),(281,8412674664948774764596),(282,544965795038674966),(284,711654512695975969),(285,1067433385029304412),(293,1040453574210543826),(297,1806001728584532012),(299,85769960824863),(301,12685000756),(302,6087970526611999465501),(304,12483674284),(307,572023676820955181),(311,86321663098976),(313,86320790683768),(315,932341889620869256),(319,69825498570799),(320,604184865318429917035959107732),(321,4381527869490330890829133836099625),(324,4685968447862754123823),(340,1071983720276877513),(344,52782262878237),(347,572010484829118496),(349,13429648552865250582569),(350,936844940431990920),(362,571990141984759834),(364,105015642783903),(365,12282388532),(367,12013690932),(370,12282355881),(371,64685353471478738324987954),(372,1099008066954502340),(373,391847256200241171),(375,896273505350877192),(380,414364154623983636),(382,25692293347692855668432917),(392,8052379083746471807875246555832326),(394,53332622925904),(401,12752183462),(402,116011228913830),(405,8523595838),(414,553993335459979309),(416,7248511027),(417,2150158273491089243907087965470759),(418,116558702321757),(419,8560329705974398378119),(420,999920074226901139),(425,1212425),(431,2454434025279486026121456887504902),(437,12685000861),(439,12684992564),(442,3837233546495422439429),(453,71335183677961896652873934),(455,105011816611870),(456,1044962119425269812),(461,1824030971037630470),(462,571987942558769172),(466,4685896367175817945126),(468,80273342496835),(469,262473514794756239832910438404),(470,14647138180724011819012),(471,17613995154482023720002075248344350724),(472,30226798351064124178899015),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(484,12819292332),(486,11953868503918762827785),(487,11953940561512800755716),(488,11953940565911115702276),(489,66196547653035009932132484),(491,71334740861516989435453573),(492,2576165633798177509130532335050805),(493,8187912261),(495,1031444175731146949),(496,65894427121817113412665477),(500,9039863975001919627396),(501,1026937276964839556),(506,21103644531929143198848045331077283846),(509,1108005919353659551),(510,3837377677628094783524),(511,963851693916823638),(512,807168341448901064183173947460),(513,21103644626025281455358577397369192514),(517,123315119551120690450546719),(520,40878466961411727328514890921005203589),(521,1035941177416278150),(522,572017632325853206),(524,31435281412775142526058503),(532,2150145891370613264440178894028844),(534,671086927717965897),(535,127005875232829),(536,702630817612669013),(538,990910679572619397),(539,31435871780643096209276935),(540,69825498406943),(542,70125667467947571225444484),(547,38387305919405099762221085),(549,544985588530061384),(551,12819202207),(552,15053020595190753755202),(553,14832795855),(554,112709740839044),(555,436896997912944672),(556,8523472967),(557,113809252466820),(558,7859236316688510255249),(559,69824827506767),(560,120406322233476),(561,117107988611100),(562,127008023060627),(564,9002997515050206601364),(565,468425493705203782),(569,990889235472162964),(570,1035945023558852713),(571,1639370194458026028),(574,64080448024517321302376588),(575,8560325190828690899118),(578,549484788030283821),(580,8117504253867792375965),(582,9076843046387410673871),(587,572013783364001862),(589,127006210973855),(590,968384434159108228),(591,544992186539229222),(594,463918595274096659),(597,8080633274370178130068),(600,5313202778516258103327),(601,131401304367238),(602,1040449725315408017),(607,14295834760),(610,584377824689863845275177992221),(611,314468810202492093086023884866),(624,14757823148216879308818),(626,40805157536115261268631572),(630,986388934245384339),(639,990910679573102740),(643,544969643463712790),(646,572014332448677958),(653,9933299847),(654,6107603004),(655,32038858770779428822024222),(656,122060287959238),(657,4685950429614746124319),(661,3837359663229853835334),(667,51133398310982),(669,572010484829167638),(671,3209999211993493839903),(672,722987209224468274106188791845),(673,172883549119463450153866410536890612072494),(674,9076770979995937456286),(675,105016045330589),(679,123314344747336099095494722),(681,262472305979648617592566333456),(683,2474706541639984282934696663859250),(695,4686022464666782310447),(696,1182081069604059418390190195560087866774667280),(697,999917328065290387),(698,53332018831392),(709,1010197459362812227416389943362),(710,8080633258427125235852),(716,17614218290706688381977924330357768212),(717,534854476108556421643033288745),(728,1099004218328064201),(732,1450024),(734,549469944421957677),(736,15436906723),(739,4501496501875354517541),(740,8191178622027521302673),(741,134705476960309),(742,117110270623796),(744,1204384537726240838788763832915610643194134574),(746,454917443333464069),(748,53332153114692),(751,1062977070777794724),(754,495452590638293065),(756,16443416628),(757,9076843046387410395302),(761,16443547700),(764,468430990793498671),(765,118757793079429),(766,64080447839805958127001650),(767,2150192940043835355005619037085725),(770,1071984270166769830),(795,104465417224349),(798,544994385696727110),(799,36573585103536239895969821),(801,2576140873788355229375174743089196),(803,118210990080135),(808,1639370194458083372),(811,2576128493783278118354723858382920),(816,59380138156052),(817,995412629462950021),(818,1648378493358686254),(819,1648386740299874350),(822,131407076245678),(824,53332018855968),(825,110016271425549869557055508),(838,571987392802971689),(842,7932901679850490855571),(846,8275485593014081778220100504617026),(853,954863183070994486),(854,118211795779636),(858,51683154108442),(864,860288146155643045),(866,2555846071786624006220452909531158),(868,53332421566486),(877,4685909891720541708343),(882,572017632124198943),(883,1751936540138848260),(885,1769950938648330244),(886,1787965337157812228),(887,3394583746320766631956),(888,1751958533056086060),(889,1823994134176776196),(891,1842008532686258180),(892,688320656035441644330211852306),(894,7822239228153448603702),(895,8560329707622524969126),(896,15089760920264280948740),(897,400217923933899419159358254057230923112452),(898,436899747497435168),(901,3252501),(903,53881573171255),(909,67076719624269),(912,3318043),(913,3350811),(918,3318049),(919,212951378718400715111855800341),(921,3219749),(922,3252517),(923,100062806638646),(925,3350821),(927,3252519),(928,116011966808201),(929,67102983966009075791274104),(930,3350823),(931,1769972931565568044),(932,48851238468251133071118254148711137285),(933,1783483730447679532),(934,14352044320389790793794),(935,1819512527466643500),(936,1842030525603495980),(939,125907840344228),(940,3285297),(942,14499618272979467206722),(943,14942340130748496445506),(944,53331481567249),(945,232759024621416237632183123972),(949,3187007),(952,38085074311364760144543774),(955,574473998380395573307746213910),(957,3219781),(958,3252549),(959,3318085),(961,12483698833),(963,3252551),(964,382838957433856005),(965,3318087),(967,14942268070955837972498),(968,14647120165776485146642),(969,14610298737421724516418),(970,551278538056528997677131735270465764425760),(971,572010484694794271),(974,3318097),(975,69825297096763),(977,4949472509843348838667799039115412),(980,262471398990104467996261335084),(981,118760745771060),(982,3318111),(983,544994935452770340),(984,11811676221),(985,38085074311364760010285086),(986,80273342496875),(987,534854475997749856411209605161),(988,1026900988382969956),(989,900800198816596040),(991,954843394345042004),(992,6778691661),(995,80273342496894),(998,963850593599782998),(1001,819735405523927094),(1002,1035908187637710950),(1003,80273342496864),(1004,1035932929870848134),(1006,855775749092884624),(1007,2576140869556192473976843096408108),(1009,657604719426961424),(1017,21103948867120189582488760444699205685),(1021,69823399128548118870745222),(1023,38387232159433359519793199),(1025,436892599463444511),(1033,14462814841979846115358),(1038,6174498869),(1040,711649014467035166),(1048,32947139744644019507281964),(1051,57181383041069),(1052,3800484173536549052457),(1053,57181383336013),(1054,5704917069),(1055,4021840607618468773892),(1056,574473094970082794893888102536),(1057,1035953266741813289),(1058,4464566959640202780692),(1059,463926291520200745),(1061,172883549119423825795300789949117025820692),(1062,117661972635796),(1063,2066274051777483743252),(1064,38386863175029333871370295),(1065,436896998315450399),(1066,36573585094538386959949877),(1069,262462028744987703457804894212),(1077,1523889),(1080,262461726476630302804435681284),(1081,299609297937183944940527648788),(1082,567041827846159069795573997618),(1083,101553347930357050122698768),(1085,2150074083896162586769539110944772),(1086,113812205461658),(1087,549493036447866899),(1088,262468980252917933260457435157),(1089,8523368657784785150085),(1090,3837386678229943779335),(1091,69826236555293),(1093,1491011),(1094,3984965149812410720297),(1102,104465886683271),(1106,31435797858561011640344617),(1108,1026930674324283433),(1110,17613609731753707957505723450309787652),(1112,17613609731753707957505723451719188486),(1114,119860593524856),(1116,468430991934496847),(1117,12684861492),(1119,80273342496888),(1120,36995442276003597423411863691861632971538744623108),(1128,3837386668883222863919),(1136,46733002711069),(1143,117653986000981),(1149,262473513614020486333089488900),(1154,103365905580191),(1164,122060220833975),(1166,463922444504809545),(1167,101553347930352102320373776),(1168,69825297047583),(1169,51682885672982),(1170,972894631259349149),(1171,59379802611780),(1172,69825297276990),(1173,108313439240333),(1176,69825498374175),(1178,1071984270166614182),(1179,14647106643980540108804),(1180,51682885394454),(1181,3210012722792375951391),(1182,50583374045204),(1183,8523579452),(1184,7859258839086102732852),(1185,96765546840156),(1186,2555838656236901012812690897838146),(1187,495453140528439366),(1188,119305065365576),(1189,38387490409355038364647468),(1190,51682885673030),(1191,65289853238753650522161189),(1192,119303454752840),(1193,119303454769224),(1194,21103644596310186339579000805967339540),(1195,544965795038658580),(1196,1040457422434017446),(1197,118210252169394),(1198,1040450275608510665),(1200,702630816807034901),(1201,454893802491289620),(1202,117109935079476),(1203,977381180335259702),(1204,1035953266741813344),(1205,3837359658831538847752),(1206,81919253839900),(1207,936861432972189832),(1209,252231819058339855),(1210,1031424931324395572),(1211,1099008066954502308),(1213,262470492037476332793191841836),(1214,3726494533608875917317),(1215,59849059762110673145364496),(1217,135252212596799),(1218,454914145738465353),(1219,963883583378350223),(1220,314468810276252043934337310764),(1222,14430052500),(1223,772469053518189961025717502580278072901234825549163151366),(1224,1031424930988851252),(1225,10537279621),(1226,8560262140434176327816),(1227,3837359656632179826705),(1231,127007486189734),(1232,14161469606),(1233,837764099362381959),(1236,118209782366374),(1238,69823435981488475943780484),(1239,67076719288349),(1240,118760745894033),(1241,14496727049),(1242,14497161361),(1243,118757793005701),(1244,14295834781),(1245,963879734416236686),(1246,9003051565391755378821),(1247,2454411751124856262146163608920095),(1248,274854729019115366590001463342),(1249,46732801187860),(1250,30225949719762040749342724),(1251,270246767659229220),(1252,118210117951647),(1253,3800281511003225923606),(1254,572010484829143110),(1256,423386199232012295),(1257,279253966913970214),(1259,954848892909838389),(1260,972895730905194655),(1261,31435797804513967284232230),(1262,270246767659229204),(1263,8523710556),(1264,436895898602479645),(1265,2150190453584401461496005454520324),(1269,104465416798300),(1271,1071984268623085677),(1272,10537205812),(1273,73752887513523093794488372),(1274,13490167941),(1275,5755951655133668589621),(1277,8560262140434176311432),(1282,6174695484),(1283,53332018757692),(1285,990895282651799685),(1286,69825297104947),(1287,436895898602676297),(1288,12752126013),(1289,436900846605959197),(1290,572014332582895624),(1291,572010484829167686),(1293,3800281511003427250198),(1295,8560320698775009263749),(1296,8117526762517597233299),(1298,3726656667044154875945),(1300,936843840786145422),(1301,9003002017000365522965),(1304,164714279970259433476226556364241213095944),(1305,7748434239113395339411),(1306,959367336615452819),(1307,999912929481711761),(1309,752135226389880885),(1310,3136216739298283003933),(1311,2150175606767148711559750597574688),(1312,3837386689776091471910),(1313,572010485164269597),(1314,8523595823),(1315,2555846082063747991168796903096350),(1316,17614015394803177156301048845757890564),(1317,2213861519564357312532),(1318,436895898468065297),(1319,21103644531930654356122563617545666566),(1320,53332622417937),(1321,4058752127208774099017),(1322,9002984003701568995476),(1324,544968543952085012),(1325,47834460299284),(1327,33249297426088228964261943),(1328,1182081070102317080333794064074129976655659012),(1330,972895730301067411),(1331,3837377677628094578708),(1332,463925193753681993),(1333,314467902622544037393637670943),(1334,990909029500354717),(1335,604183958513357732669514031252),(1336,314470321470415540720478142508),(1337,55313042188794999574552649),(1338,31435871654545605244936233),(1340,2656412220204165152772),(1341,69824827285535),(1342,3800484189480675614761),(1343,752158319288557638),(1344,463918595878494230),(1345,118760745967749),(1346,69824693051421),(1347,423386199433338911),(1348,609136323133165828765366542398),(1349,12818833502),(1350,1769605),(1351,4464526426143239471133),(1352,1026913082473914473),(1354,2576138398512259912545276376047660),(1355,1035937873579024425),(1356,69824827342879),(1358,5829738634177420107831),(1360,463926292795432998),(1361,38387859353233815333314598),(1362,14832099388),(1363,2576165630472856602304527909355540),(1364,69825297080375),(1365,544996581498593327),(1368,105015642161182),(1369,69217755221753785720668191),(1370,8053817404),(1372,454914145604149268),(1373,999919526551478429),(1375,7896165812187706089525),(1376,4095636594410358423596),(1380,122058073039007),(1382,4464607518426269147177),(1383,792725353370058887),(1384,47834460495901),(1388,3837174991453258162181),(1389,12282282143),(1391,100059383767081),(1392,8523726910),(1394,454896551404675113),(1396,74357424381469331744686228),(1398,1026930674659958889),(1399,8412616104406569263134),(1400,8412616117600708796470),(1401,8412670170691841892436),(1403,544755883902032456230150242424),(1404,40545916528959928319303275651009159238),(1405,7248502869),(1406,486445941139406884),(1411,2150190453584585897409895756611588),(1412,1108012517094449353),(1413,12617908287),(1414,7822131125818600448055),(1415,69825498669118),(1416,57430728408456855898742857),(1417,436899747496984607),(1418,968371786755506323),(1422,17614035657403322253988199937570127876),(1424,486445391383175204),(1425,135252212596895),(1427,53332421550148),(1428,572010485097603104),(1430,436899197338517535),(1431,8486403093895547002934),(1432,127005875339423),(1433,999903581552386183),(1434,3837386691973973729321),(1436,572017632325591071),(1437,1004420928095117432),(1440,7969961794035753451574),(1441,3209985700644520271879),(1442,436900846203306001),(1445,69825297080351),(1446,51682885427219),(1447,7932996253789706584092),(1448,876604),(1449,252230719546695721),(1450,876636),(1451,972895730905170079),(1453,6174498845),(1454,8154442782410202652792),(1455,69827176046639),(1456,67),(1457,73753035317191154867970181),(1458,3910970979345934680080),(1459,3984965149810598518789),(1460,262472305868950137102397882384),(1464,17282012676570774013580267975096999942),(1465,15906349183),(1466,1026879545892315177),(1468,54432000286740),(1469,6174416941),(1472,1044962122311065775),(1473,3837386691975651647561),(1474,3837377684772437008389),(1475,544994935452770372),(1477,468429892825489444),(1478,4685945929314257789010),(1480,468430992672546863),(1482,8560194582591139094664),(1483,463926290647785513),(1484,572024229395554336),(1485,3837174995301750185989),(1486,8486403079601895841820),(1487,3837359664329499680776),(1490,436895898267099168),(1491,127008023158985),(1492,69825498431519),(1494,105011884277854),(1495,572024229395554366),(1496,11879301136),(1501,269902968788186869195566759980),(1503,135252212596908),(1505,6715317451105015078933),(1506,981902380337037398),(1507,6161680925769314107400),(1509,7969961825925885845624),(1512,1819515279198765102),(1513,116004651442244),(1515,8523368657784785150088),(1516,119860794826872),(1517,963857188186193952),(1519,67076719550524),(1522,122408425186410819356295234),(1523,119688342092277903713206338),(1526,1108007568553951303),(1528,6936691930377139413132),(1529,8523489359),(1530,1010191112280821755587106193452),(1531,7248552027),(1532,8080520668436440973452),(1533,574473094970082794893887996036),(1536,31434764786843090300469265),(1537,1040453574210543748),(1538,8523726942),(1540,936844940431990924),(1542,468429893161033801),(1543,968374537145335967),(1546,31434322064983672003805220),(1547,14966956190),(1549,572010484829167648),(1551,15905554492),(1552,16846110911),(1554,8191282197671789592710),(1556,1108004270019092678),(1563,32039928803546089866297350),(1565,69825498357789),(1568,69825498177565),(1569,53332622876704),(1570,1769493),(1573,972895729294057607),(1576,8486470664937690030214),(1579,13490094213),(1585,1035920281392980064),(1586,13490094215),(1587,1035920281728655465),(1588,7674638263315883761800),(1590,436900847075713041),(1592,55313042265356193239851081),(1593,436900846606295057),(1596,103365905211486),(1598,103363824836702),(1599,15235268791),(1600,876630),(1602,1035953267077488745),(1607,8117540287063193264261),(1608,572014334059495469),(1609,1035953272043544681),(1610,1114133),(1611,954875284611965065),(1612,1035941177416278183),(1614,3837359656632179630088),(1615,968378385771675814),(1617,127008023134409),(1618,945858736420978835),(1620,1108004270019068111),(1622,9002984002601856114836),(1623,549493036112338997),(1624,69825498636335),(1625,14610298739071461736514),(1626,14497161351),(1627,2576128491667288936085707345477676),(1629,17614238573117500627372516487536672799),(1630,544965795038601236),(1631,999917328870719671),(1634,391843957598109715),(1635,67075914219597),(1636,1062976521022120100),(1638,923334691171475592),(1639,2597141),(1640,270246767524741139),(1646,135252212498579),(1648,13503588686185123004494),(1649,38387896246746154290192452),(1651,572010485164662857),(1652,118761685704839),(1654,270248416993779732),(1658,8560325190828959309989),(1661,831924723608170158329017245737),(1662,3468379729814993911815),(1666,8523710524),(1667,2576128490155799620174094440783916),(1669,3099179116718851145732),(1670,166075409255384171247969878629070812626950),(1671,927845989125062799),(1674,67076383744045),(1676,436900846270406673),(1677,436900845800644625),(1678,876638),(1680,414361955600842797),(1684,53331213131793),(1685,900805697045774433),(1686,1765472083670319150),(1688,4464566973385440542788),(1689,1022438075987951764),(1693,117107988676704),(1695,436900846605951005),(1696,127005875388591),(1697,117658348167263),(1698,15906611322),(1699,846773495492517975),(1701,119311306784854),(1704,121502545199184),(1707,10537205893),(1708,65977207676959),(1709,69826371133527),(1710,53332153114644),(1711,15503646892),(1714,86321663099000),(1715,252559716987521837668862312452),(1716,122610379243678),(1719,3726494533608875991045),(1721,2150098843603716459575852614696964),(1724,119860593524832),(1725,423386198426705951),(1728,4685936896273862271023),(1730,999917878961954963),(1731,3726494533608876089364),(1732,59379735519302),(1733,3910970979345800421392),(1735,14161526967),(1737,8707908163811694452869),(1739,1035897189366833223),(1740,9113790571682171748500),(1741,572004986935435337),(1745,50582702825532),(1746,1098999269653291156),(1747,32439351549988),(1748,119687567288493311217205314),(1749,1648378493358686257),(1755,232759024621528827622867386372),(1756,9076870068535266394151),(1758,53332018872340),(1760,69825498636350),(1761,1182081070102033059742419758270957438919294980),(1762,14966317118),(1763,963883583378350217),(1766,31435871762645741338026025),(1767,13503588675189469765710),(1768,1035945022283628572),(1770,9076838537839242788999),(1771,727940178971566247382023061544),(1773,3099219652963989602310),(1776,463904850171043881),(1777,4464494902046164852741),(1779,572010485164728400),(1780,802216581217963559589350285382),(1781,1035937873914699881),(1783,14497259677),(1784,3726512549656854413353),(1788,4538394495273078022217),(1789,609138438975003871660595593416),(1790,572024229798355023),(1791,55531444805705),(1792,3099179117818564100100),(1795,4464575992130506661895),(1797,262471398731841019023376564228),(1799,2576170584953281332432423753203756),(1800,981897982155399259),(1801,7248240693),(1805,14430150813),(1806,67076048461901),(1808,544994385696464934),(1810,4464607518428148318249),(1811,1103503968993730758),(1813,554003234286264358),(1815,66498447197157976588894352),(1820,118209782366367),(1822,123314344747336098625716290),(1823,74357129233564148096352388),(1825,7822122118620218294325),(1827,572013783632502857),(1830,3837386691974577856580),(1831,2150170653798176453410861072367660),(1832,50583239565331),(1833,12752224401),(1835,50583239622676),(1836,436899746759172127),(1839,9076766438458326548575),(1841,67625804152854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34284815b1099 0xeec60f84c480c3 0x2f7c27a85bf0d02 0xb4548833318ce) (w 0x22ec1ab88a1102e 0x183400684d500aa 0x164030802f002a 0x184004802c80c3)) (q (w 0x22ec1a2800d005e 0xbe02c88e5002a 0x34ac28d807f0f8d 0x22ec09b813b0a62) (w 0xdc4b282df002a 0xbe017805909de 0x29d42fb86dd14d1 0x369446483f3159a))) (q (q (w 0x23fc35b86d10a9a 0xd5c47b8c6303de 0xccc2f48015001a 0x23f444a815b00aa) (w 0x2fcc57c4059805e 0x30042b840618b22 0x341c326826904da 0x13bc03089c115c2)) (q (w 0x88a03fc3330c42 0x9a413685570626 0x2b842858d070c9a 0x1fc22c89c1180a) (w 0x34142a685550ace 0x1adc1998621127e 0x47c3d587d680ff 0x13bc464895118ca)))) (q (q (q (w 0x23e403f88fe8123 0x15402c85e70122 0xd5c5b085e902b6 0x3444a88bb1016) (w 0x23f400a825b050e 0xac446c4059805e 0xd5c017880b00b2 0x25a2017c0151176)) (q (w 0x243068c630126 0x236412d8d4111fa 0xbc16d8015001a 0x261462b88d280b3) (w 0x1641a2800d120e 0x2efa03fc0151176 0xdbc03f89f30d16 0x1fe01782db002a))) (q (q (w 0xbc559802d1065 0x5445d8059068a 0x96c47182e500fe 0x324a016c02f002a) (w 0x17e306839100be 0x2403fc93f11c9 0xd5c006897500be 0x1fa02fc02f002a)) (q (w 0x5445d834506ae 0x24310807080ff 0xb402f805500fe 0x22ec0068059068a) (w 0xda016c02f002a 0x69c01e4059927e 0x2be43bc85770e9a 0x17a42778b611bd2))))) (q (q (q (q (w 0x35040ad8475001a 0xb6c00a802d04b6 0x250447f403d805e 0xb41b783c9064a) (w 0x17e01782db002a 0x8cc47a803f14fe 0xfcc0ad84750b9a 0xb412d8d4111ee)) (q (w 0xbc03882db002a 0x79402f403f801a 0x108413483bb044a 0x2da4682806f1776) (w 0x15342aa8061007a 0x170c47f893f0a1a 0x202c47b83f3007e 0x22ec1ab8b6111f2))) (q (q (w 0x17340d880550bd2 0x96c6a0815b08ea 0x1c416d8015005a 0xda01ec00d005e) (w 0x1642af880f14e6 0x3423a8071007a 0x56c27788bb06ae 0xb412d8d410b9a)) (q (w 0xb601782db002a 0x2ad2017c55f1029 0x22ec016802f06ae 0x5601688fd002a) (w 0x25b45b0844711c9 0x5408b88d911be 0xd1449e402d801a 0xbc52d880a805f)))) (q (q (q (w 0x5408b810f01da 0x22006c00d005a 0x15200ac91b1bd6 0xe146f0402d80f2) (w 0xf630c8dcc805f 0x42c447403f8b02 0x157c36a4059912e 0x90c02a405f86c6)) (q (w 0x14bc23289ac80c3 0x384c178884a80e3 0x25dc47f86491a0a 0xc3c44583f311ee) (w 0x23d40d8833111f2 0x293c47f40798376 0x1de4074821713a6 0x145c09386e700ff))) (q (q (w 0x6ec47a86a700f2 0x23e4187888b0372 0xb3c5a1862111b2 0x2b6449b40918662) (w 0xc3c44581ef1396 0x277c6c485688127 0x2447f850d02ca 0x25e47c87510f4e)) (q (w 0x1a240d4864b1119 0x33842c5850b07b6 0x23fc04b86b707de 0x1d443a587d10126) (w 0x255c0da8da706be 0x188447c830f1116 0xcc41678b531686 0x1b9c03c807e8127)))))) (q (q (q (q (q (w 0x24447a84dd0d4e 0x2d0c04981b90376 0xc3c445800911b2 0x188419882cf11f2) (w 0x16842cf8d7880f3 0x246161828480ff 0x3802049c4991581 0xf6c5c34097804e)) (q (w 0x2a40c940ab8c96 0x1cbc0278c368183 0x41e31a80548187 0xf82087c52f13b1) (w 0x14bc0b141138236 0x466266896e822f 0x270208dc6391061 0x18e45dd411f8c76))) (q (q (w 0x5262a38170828f 0x38420adc28d0511 0x15642a941638a6a 0x5c62a8870482cb) (w 0x2c720d3c3f9092d 0x185432141a98372 0x6be5b08a488357 0x12a0e7c44d1311)) (q (w 0xa0c2cd404b8662 0x756197887a83a3 0x1520ebc2bf00a9 0xad402a41cb8396) (w 0x85e163805483b7 0x152112c63100a9 0x18cc02a42338c4e 0x90e3158054847b)))) (q (q (q (w 0x152123c62d00a9 0x21c02a422d845a 0x22e0458054810f 0x152046c08d00a9) (w 0x1f402a40838106 0x8de11b805480fb 0x1520fec1fd00a9 0x81c02a42018402)) (q (w 0x8161028054840f 0x1520e6c1cd00a9 0x8bc02a41d383a6 0x8c61188054845f) (w 0x152101c20300a9 0x8fc02a42418482 0x1561228054847f 0x842107c215041d))) (q (q (w 0x8540ee4211842a 0x23e10a808e83bb 0x8562bb84c700fd 0x14a422d84610b49) (w 0x91635983b7076a 0xdec0c58381147d 0x378411a8b530306 0x93e0f78333059e)) (q (w 0x9143e981c51af1 0x71622d846108aa 0x1f1c263868d0a85 0x11541d487b51af2) (w 0x1eec122c45b08c2 0x343e987bf117e 0x188c3ea85c3044a 0x8543e342598c5e))))) (q (q (q (q (w 0xea43da8259197e 0x170c22a83b7076a 0x71431787bb0f7e 0xd840fc8d04838b) (w 0x9662a88b1283f3 0x6c29681110a05 0xedc1d987c71876 0x71435387d704b7)) (q (w 0x7161d981c50d5a 0x314465f82150f7d 0x105c22a83a90f6a 0x8561db83b50f8e) (w 0x1f4c28482450065 0x1ab2019c5e7042a 0xcc3df86a704b6 0x118422a83b31af2))) (q (q (w 0xce41085c308b6 0x83c65f85771809 0x18043e3865b0546 0xee43578607041f) (w 0x8560e283b7076a 0xed4359852f0a49 0x9c408d4245876e 0x2f7c14b825b8d9a)) (q (w 0xcac38d8aa90ab2 0x1adc2bb807f180a 0x2f7c38d825a84bf 0x2aa414b8d790ab2) (w 0x118422a8c050656 0x55212dc6b708b6 0x51c2ed8cc70d16 0x15ec36682710c92)))) (q (q (q (w 0x170c2ac8bdf1bfa 0x7bc12f825b0d6e 0xee41d482450fa6 0x35e410a87d50b86) (w 0x116c23083b3038a 0x1f1c08587bf08aa 0x8543ea80330f76 0x7842f040339042)) (q (w 0x8ec2ed41558be6 0x241210ac3b90766 0x6c40e681f706ae 0x8ec2ef42458b72) (w 0xecc0aa8559048a 0xb344ad423b8772 0x3b44ab82f70fa6 0x113c10a854d0a0a))) (q (q (w 0x17840d8827d076e 0xe2c1d981550d4e 0x116c1dc823b0f7e 0xcc3eb81c508c2) (w 0x71411d40339042 0x15345158956842b 0x8144ef87d30477 0x1f5435786070f8e)) (q (w 0x1eec32481b10c2a 0x1a9c085838b0bc2 0xedc1da82150f7e 0x5543eb845b08c2) (w 0x8561dc83b3038a 0x1f544ac86af041d 0x85431086170f76 0xedc1da83b90066))))))) (q (q (q (q (q (q (w 0xce45f8821038a 0x1f1a107c27d03b9 0x1efc6bc82158a46 0x11541d487b50d4e) (w 0x916019845b08c2 0x83e2f0820f0bb5 0xecc0e2800d048a 0x16e402a42458772)) (q (w 0x11842d28e3e84b7 0x97e019817f08b6 0x14b410ac2150f7d 0xcc1d487b504be) (w 0x1f541ec87d284bf 0x97c35786b30f8e 0x5543da85db0c92 0x71445f83b90766))) (q (q (w 0x97c353821484bf 0xce01983a90f6a 0x1f1a10ac2050c0d 0x35e42bb85591286) (w 0x14b42dc85290f7e 0xcc43e98b410d66 0xed41d983b902aa 0x116c2308455076e)) (q (w 0x320e2c8bf038a 0x71645f81c5066a 0xcc3eb425f848a 0x110a019c25f038a) (w 0x2e520e2c52f011a 0x712045c1070116 0xed41d987bb020e 0xf0c64e8d7884bf)))) (q (q (q (w 0x116c230845504d3 0xcc3dc825f0c36 0x13fc0708e2684eb 0x34a400d80b10f46) (w 0x9d43df8d790982 0x11541db83b50766 0x97c20b845b08c2 0x9a43df40e18066)) (q (w 0x118422a80e10a5a 0x1ee412f861b08b6 0x1b82070c0630066 0x110a134c65f1722) (w 0x178213ac08d020e 0x284213ec2250d4e 0xa0e18788550fb2 0x7f4142c3c90c6d))) (q (q (w 0x293400d82830fa6 0x12dc3eb87e3039a 0x110404580d900aa 0x1ee43dd8155011a) (w 0xecc306860f0c2a 0x1efc2f383b50772 0x1f5c63880368507 0x14b429887cd0f76)) (q (w 0x2a843e6428989de 0xa2413a8b410f76 0xecc12a8213061e 0x179c0f283b50f72) (w 0x84c0f1800c8427 0x1f1c11d89de8427 0x78c353838b0c92 0x6c41dc83b3001a))))) (q (q (q (q (w 0x8ee22d8461076e 0x1f4c1988b0b13a5 0x72c10987d5040a 0x8b40f281cd04f2) (w 0x72c118823a8397 0xd8c68280368477 0x55432482850036 0x7f43ea82130716)) (q (w 0x72c11d87d3040a 0x13bc22d84610772 0x22fc1d98231045a 0xbcc363887e82ab) (w 0x1f3455089e3160e 0x369c3e9864d18a2 0x6ec2ea8b970f5e 0x1eec3da83a9066a))) (q (q (w 0x1d2a0e5c5bb0bce 0x35c2af86ed16b6 0x29640e181c1012e 0x3932109c331138e) (w 0x1ae4296897b129e 0x2a04344870f0f9a 0x16ec60687b50752 0x157c685422d8c2a)) (q (w 0x8ee06e8a050463 0x1ed41d482130459 0x70c11d80ed0382 0xb3c21b8a59138e) (w 0x13bc30a85bb0662 0x2aac2bf898e8427 0x93c5a9867d198a 0x7bc566803d1bc2)))) (q (q (q (w 0x18540fa83f3166a 0x1ee201ec331059e 0x29b428286a70396 0x72e08883b70766) (w 0x8ac3f1806f0799 0xde41d382ad0596 0x25ec3a78b0f0efe 0x2ac0dd884704d2)) (q (w 0x37f43da83a90b76 0x2ae35b8617066a 0xcc3dd8a730f99 0xd6c05587b90216) (w 0x15343688d1506ae 0x185c61d801b0396 0x2ae3e386b709de 0x57a0e5c4c10845))) (q (q (w 0x24141d38175069a 0x14142a686d506ae 0x1f5c02f801b0222 0x16e402a80870146) (w 0x192432983b708c2 0x9f42ed8155039a 0xee41d986a7044a 0x160470d87cc8147)) (q (w 0x6c3e385b91286 0x15346f3415586c6 0x1a2c35785050f9a 0x397c3e6415f8766) (w 0x180432d8d5b0dbe 0xed41db83b902be 0x38406c415f8d6e 0x9540ed87cd03c6)))))) (q (q (q (q (q (w 0x1ee432d866d0bca 0x3412070c7d508b6 0x19245fb8e130ba2 0x9a407085b90cf6) (w 0x57c3ea85bb1bfa 0x1adc694801b0222 0x186c3da83a90f8e 0x115426880a30f72)) (q (w 0x1f8c260841708b6 0x5540b1897a81c3 0x11543da83a906b6 0x30341348c9108b6) (w 0x1adc6fe85bb0c36 0x55605187b90f8e 0x1f4c6388c510f99 0x1adc13481550426))) (q (q (w 0x105c3ea85bb0f8e 0x55605187b90c36 0x34c04c81e301b1 0x6c088815f096e) (w 0x1f1c10b80871876 0x28c0aa824301c2 0x38629882748147 0x3843dd80a30fad)) (q (w 0x3382051c3b3076a 0x1f5c67380e197ca 0x192c3a787510fa2 0x7446d388390d96) (w 0x1adc13381b50f6e 0x1ed41d481bb0f8e 0x2d0416780a3066a 0x1ee20aac7cd0a5a)))) (q (q (q (w 0x28c19a8155048a 0x25743ea41558f9a 0x1eec08587b91072 0x138c051833502aa) (w 0x5563e6852d1682 0x18843dc810b0f75 0x28c0aa815f8c3a 0x106411887d682ab)) (q (w 0xbec34382d30052 0x6ec6f888a5144a 0xfc01e416389de 0x1ed41d480ab0fa6) (w 0x1a9c10786230faa 0x42c3dd83b90766 0xf63eb81550146 0x1ee45cb80ab0fa5))) (q (q (w 0x2ae05187d7007a 0x78e3e384b71bcd 0x29b42a68629087a 0x47a109c3b30a62) (w 0x8b657e864b19ce 0x2b0436580bf1b35 0x32c46ad81cf045a 0x1f5410987bb0f8e)) (q (w 0xd8c1b0801b0156 0xea43eb81631b4e 0x5540af83350f6a 0x28c01e87b90376) (w 0x24dc3e6403d801a 0x3cc01981d50e96 0x2a9c0d8868d01f6 0x192424d85df0fa6))))) (q (q (q (q (w 0xd5c1b0835b1042 0x1f1c49f852313be 0x183430b86210faa 0x341d987b50752) (w 0xf43df85590f72 0x2401987cc8147 0x1ee401e87bf0146 0x10c0d740a38fae)) (q (w 0x22040ea89d30157 0x9c42978b411462 0x29c57e81f70f76 0x156437780fb01e6) (w 0x6ec06587cd0fae 0xcd405185c30c3a 0x3401e87bf0f6a 0x281c1788ab88147))) (q (q (w 0x2fe1e18559014e 0x97c01987b90c36 0x2340f184408067 0xed41d9861b0f76) (w 0x1f34004860d0ab2 0x1efc00680a30066 0xdac48240cb807a 0x67c0e682011042)) (q (w 0x2343f180d900aa 0x16e41da83b30116 0x1f4c35882148117 0x6c04587bb10a2) (w 0x1f1c54285811836 0x1ee42dc82830faa 0x1f34004860d0196 0x1efc1dc85590066)))) (q (q (q (w 0x28c1da800d007a 0x362a00dc8bf0fae 0xf61158227106e 0xc8c1d381fd06d5) (w 0x178a051c3970117 0x1a1c20c40cb8d4e 0x147a0aac2f316e2 0x277c523415f873a)) (q (w 0x6b400d416397ee 0x73a018c031039f 0x23412d41cf8106 0x84e0ed826083c7) (w 0x337400d421583ae 0x8b6041802d046e 0x32118cd0511e5 0xb409f423b8662))) (q (q (w 0x93e171801a848b 0x97e09f889d0035 0xca41bc86a11511 0x9d635882050646) (w 0xeb4000806d0e91 0x9c0e342798e7e 0xd6c1688da705ea 0x6a0e3c7330e8e)) (q (w 0x4ec5468ce90202 0x9161228c5084fb 0x323a141c2030645 0xd5c0bc42898cc6) (w 0x54e0a98ca4851b 0x502148c21701b1 0x74c50f429b9a76 0x29520e9c2330b7e)))))))) (q (q (q (q (q (q (q (w 0x23409f429d87ca 0x13fc21a83e88547 0xa9660b8d690a02 0xa9e29080810335) (w 0xa6a158ccf503b9 0x81412d42b5996a 0x96c101829a8573 0x8144d0429b820e)) (q (w 0xb8410a42bf9946 0x27ea160c9a900aa 0x3262163c3d50c5e 0x19743d442c98952) (w 0xb7610281ce85b7 0x6b4193829f0421 0xb4137429f85c6 0x15216fc13b027e))) (q (q (w 0xb9619183290d82 0x5340a789a30035 0xad217fc1970336 0x23644648951011a) (w 0xc0647e8009056b 0xfcc0d58a5f15c1 0x225419882670602 0x5720d5c00d11fa)) (q (w 0x1a9c0318237045e 0x127c69d88f5026e 0x31fc19181e50406 0x375c2ca8829072e) (w 0x391c28684510e8a 0x236447c88af07e6 0xc3c47e81a70012 0x23414d415d8356)))) (q (q (q (w 0x6ac0ae88c912a2 0x57647e800911b2 0x7465a81990035 0x324443f8da71b86) (w 0x23d42dd8e070376 0x23e446489510216 0xcd400488d90d6e 0x7600688fd02ba)) (q (w 0x3a20d5c5950759 0xc8c03181e5093e 0x6ac4148397026e 0x391c3c9877d0012) (w 0x69c00e83f30a1a 0x3a647c88af11fa 0x8ac0f58cfb12f5 0x1b46d382270846))) (q (q (w 0x23e43a687990372 0xd8c66841ab915e 0x444020880b0dee 0x6ac07480ed1a76) (w 0xfcc723850d08a2 0x236447c88af003a 0x57419a81a70012 0x232200ec00d11fa)) (q (w 0x42c379822700da 0x331447a8167149e 0x7bc41c81f51bc2 0x57419a801d112a) (w 0x22bc00488d9001a 0x202a00ec8fd11f2 0x694025856513e2 0x112c70e81a708a2))))) (q (q (q (q (w 0x183c35b88f9115e 0x42c46c8617011a 0x744b486151192 0x2642025c5e711fa) (w 0x296c07680f903c2 0x1854464810b11b2 0x12c44a85e712d2 0x1b647e801d0c2e)) (q (w 0x9bc074c20304b5 0x2254036880b026e 0x185c464808d0096 0x23f400e860d0c2a) (w 0x20a42ca8274803b 0x23dc1028323072e 0x2a64558404b803a 0xd4a036c32306f2))) (q (q (w 0x79410682271a76 0xcd400e88f700da 0x2446c800d0376 0x57647e804b0c3a) (w 0x14645a984951581 0x3419a8939034b 0x16545a58a45180a 0x6ae47e801d0096)) (q (w 0xb8c3a7839b0fad 0x4946af832704c6 0x1b410681ab0256 0x2a645228b4b06f2) (w 0x1ac447c88af0b2a 0x1412092c01d11ee 0x34ec1f280cb1a8a 0x2324310800911b2)))) (q (q (q (w 0xb8c3eb81d9137a 0x16fc35b86930d46 0x834598815d11ea 0x12c092882900da) (w 0x2c8c00e88f711fa 0x23dc35881251052 0xbac686404b803a 0x1adc554837d06b6)) (q (w 0x1e444a406d859e 0x64a03cc8fd0096 0x1a6c2278261015e 0x5340a980eb0502) (w 0x4dc01687d709ce 0x1c002880b0222 0x8cc0e981c70e7a 0x22bc133856f00f2))) (q (q (w 0x29ec41486b711f2 0x142402588950476 0x23dc2df85c311fa 0x42c46486a7003a) (w 0x86a002c00d11b2 0x15bc0248caf00da 0x135422f800d04ce 0x23e445785c3000a)) (q (w 0x225411d801d0d6e 0xad2002c8fd0096 0x175a036c61d0c36 0x1c37981c3078e) (w 0x22bc00288f50602 0x1d2c39f874f003a 0x23e435b823b0ade 0x23f4025889504ce)))))) (q (q (q (q (q (w 0x2e2c65b8762800f 0x1c42281bb16ce 0x1b43668d0506c6 0x99c47c86b70ade) (w 0x29ec00288f5115e 0x23f402588950476 0x192c65b8ce0800f 0x1e63a887d10d6e)) (q (w 0x53c04e8213074d 0xa340be87d706f2 0x13c5a181111442 0x2364003880b0082) (w 0x15343d4835706c6 0x23e403c86cd1a0a 0x99c00288f51052 0x22bc35b856f059e))) (q (q (w 0x23f411d8a7b003a 0x2e12003c04b112a 0x24dc036897d0386 0x116434184d50a32) (w 0x1d2c003845f0b22 0x99c00288f511f2 0x8ec35b856f059e 0x23f40258895115e)) (q (w 0xbac0278d0c800b 0x2aa41be835b0b22 0x23e445782cf000a 0x12c44a823b0d6e) (w 0x4da002c00d11fa 0x90c02a4007810e 0x18744ed401d840a 0x1600288fe8097)))) (q (q (q (w 0x1b6015802912ad 0x6a203cc7471025 0x2764ab89dd06b6 0x1bfa057c35b19d9) (w 0x182065c2050466 0x2e44727406185ca 0x29c43708947180a 0x174a092c6b70b76)) (q (w 0x132095c64d0382 0x13647b89690c2a 0x2d920aec00511cd 0x255a0d5c22700ca) (w 0x6be0d781b915b2 0x1f603e810701d1 0xb72074c331138d 0x361200ec01d005a))) (q (q (w 0x17aa0e0ca650592 0x6a0e1c2430402 0x4e00980170032 0x5e0e686551991) (w 0x6601680830035 0x62041c69117d9 0x21c63441d385c6 0x2244004889283b3)) (q (w 0x3cc279804683c3 0x3ce4df85b6808f 0x11f2106c08701b1 0x281c27d835701da) (w 0x84e2ac83bb0072 0x16ba10dc4b91cb1 0x2b4009422f81e6 0x8ee0f28240846f))))) (q (q (q (q (w 0xa0600d80191aad 0x16ba146c0f91385 0xa6e5bc84b91706 0x21ca15ac6151191) (w 0xb2616783311a42 0xb962ac8a051b79 0x23ea175c217074d 0x29644ab80af06c2)) (q (w 0xb7403043018662 0x8cc2df8347040a 0x7141ee807085bb 0x81c2038247011a) (w 0x62c2d9407192b2 0x80402a418b8306 0x7820edc24303b6 0x2c409b430395e2))) (q (q (w 0x7c406240b1840e 0x8461508210818b 0x2f7a150c1df1159 0x1d2a182c35b0d76) (w 0x2d8472886ed103a 0xdec1c0874a860f 0x2b3c00d430990b6 0xc2e04d89930f06)) (q (w 0xccc16781b506bd 0x7bc09181ae861b 0xccc05a8de11436 0x2a3412f41af859e) (w 0xc4e53c822884bf 0x6a02dc05b0421 0x1d7a108c8251666 0xc5e5968ba51006)))) (q (q (q (w 0x276c115828f03f5 0x11dc36a41fb8376 0x2aa190c559140e 0xb3c5a98e511bc6) (w 0xbc416443258666 0x8a4110862110aa 0x2d4c6b98235064a 0x378c16783051ca2)) (q (w 0x15645aa830f1116 0x15040da43258666 0x1f1441f86f10e76 0x2e6c34086bb0f7a) (w 0x281c19086d5140a 0x15645aa8e570da2 0xc5c1e743218666 0x20f43bc819d09ea))) (q (q (w 0x1bc43a780db075e 0x222c1c0818b030e 0xccc2ac8b55061e 0x19cc33043178672) (w 0x19448f432d8ab2 0x5a437388c10aea 0x1d941b3832d01e2 0x1cec39a879d0f8a)) (q (w 0x8a40e487310e72 0x222c18b87b30446 0xccc2ac8b55061e 0x13ea032c3210672) (w 0x1ca18bc3751736 0x7b40c386fb0976 0x8ac03c86f10852 0xf0c2e781b50446))))))) (q (q (q (q (q (q (w 0x281c36a86810d76 0x2d54187888b0da2 0xccc41d8559062e 0x96465d8a1280e7) (w 0x222c1c080db033a 0x1982190c339061e 0xc7a10ec559043a 0x3f206bc2d701ae)) (q (w 0x2c9a07ec367199e 0x123c0b18a470b9e 0x3f40b48a130b6e 0x1ecc111821d01ae) (w 0x20ec03983390642 0x2d54187888b00ca 0xccc2ac8317064a 0x1e0425d870080cb))) (q (q (w 0x61c20e83cf0756 0x16da039c55916aa 0x3f620e806f0346 0x1bac39683cf01e2) (w 0xe343b687730ef6 0x88c11581ed00e6 0x147436a847104da 0xc3c4458e57140e)) (q (w 0x9341998559062e 0x20f403940f18492 0x16ba039c559030e 0xf3c224883d0b3a) (w 0x1dec39687ad01fa 0x1cc1c6876d0ee6 0x8ac57d892703da 0x9ac1b282710446)))) (q (q (q (w 0xccc2ac831701e2 0x2bf2039c249049a 0x19403981b70c9a 0xa441f40658ab2) (w 0x15641728a070daa 0x13d42ba83ce80e7 0x36c1d7877d033a 0x2d541c0818b0612)) (q (w 0x3c619c83330ab2 0x5ac0b480bd10ed 0x1f143b2832d06ce 0x1ce439d87350f3a) (w 0x18842ac821f0392 0x20fc27d40bd8c3a 0xd020b1c5590cc2 0xebc18f84f5107e))) (q (q (w 0x8840b180d70156 0x1ecc03c8295017a 0xc942ac8b5501e2 0x188430e80730672) (w 0xcb2055c33300ca 0x1bc406d87bd01ee 0xac0118220817b 0x13ec00f80108047)) (q (w 0x2ac05e81e70046 0x15645aa80730672 0x187431083250666 0x158408d401180ca) (w 0x35ca011c6d10d9e 0xccc4e983051ca2 0x15645aa830f1116 0x19603481888057))))) (q (q (q (q (w 0x255a039c2cf16a5 0x274c10c89c71102 0x2ae30b890b0666 0xa2c11a818b00f1) (w 0xc14728802b1ae6 0x2d54187888b1bc6 0x1dc205ec55916f6 0x274c11a828b0316)) (q (w 0x3c60dd815481b7 0x77207bc19102e9 0x1dfc6f4415587ae 0x9340a38e1282c7) (w 0x5ae353829c82d3 0x51a0c5c1150035 0x23920c8c9df1a2a 0x81456d41b78862))) (q (q (w 0x40408687c68393 0x108c1f6857283bb 0xa0a0f6c0630032 0x6b400c4219872e) (w 0x87612182050582 0xc4402081dd026d 0x87e48b857d0f26 0xec05685350025)) (q (w 0x3334068821f106a 0x169c3fb8087042e 0x19c425b84c10972 0xee5d289170a12) (w 0x16cc26084b902c9 0x239401d822b8b6a 0x64201dcb61122e 0x2d8455c84f70cfe)))) (q (q (q (w 0x114c61242498b0a 0x643ed8349029a 0x9240768137010e 0x2d845f383110082) (w 0x16142bb8ba51652 0x162433884c10b4e 0xec33885a716aa 0x8ae68e822a8493)) (q (w 0x342124cb610492 0xd6c16a40d1846e 0x1c8c4bd850701be 0x99c228856f1a0e) (w 0x22440a586b70662 0x162441285b90146 0x2d840b085850af6 0x5cc09b40df91be))) (q (q (w 0x34c195837905d6 0x13043f38087042e 0x92406f85b5096e 0x3334068403b8076) (w 0xcc42b7897a81a3 0x1adc133883d103a 0x169c2dc80a3111e 0x16142c488230ce2)) (q (w 0x235459488cf1146 0xee01d88c51886 0x16da051c28d102d 0x104c65f40df868a) (w 0x8de61d87f882e7 0x161435b80bf0321 0x37c2d381918af6 0xec0518ba516c2)))))) (q (q (q (q (q (w 0x239206fcb610456 0x37c115c8071876 0xa3440240df8076 0xec06f88c50493) (w 0x4dc216821e8077 0x15dc07988a103da 0x4dc10c81dc81bf 0x13940ee40f383da)) (q (w 0x6409b821f81da 0x30c1bc8197029a 0x20d407988a10662 0x245c5b0850901be) (w 0x245c10f40df8aee 0xcc407686ee843f 0x36445081370362 0x108c11280f300c6))) (q (q (w 0x86c2498909106a 0x16ac2dc80df017e 0x4a06fc5770b52 0x85c66680d10992) (w 0x1fdc10f800681a3 0x15642d784c10972 0xb8c14040df81be 0x3ce3598283064e)) (q (w 0x43461b80410065 0x4da019c0ed0202 0x1a6c294410d83da 0x13ac0a683ed01d6) (w 0x4dc03180190846 0x16ac2c4810d103e 0x16e44a141ed8aee 0x320401981ed04db)))) (q (q (q (w 0xce06f8ce70a12 0x150c1de878b0801 0x339c0c880bf02ce 0x162406181ed8706) (w 0xcc45b085090b56 0x1cb40b3427199ce 0x13043cb80c30346 0x58428482710b5e)) (q (w 0xcc406f8ce716c2 0xec2ac8b550066 0x3cc1cb80a48067 0x1baa061c03316c2) (w 0x1cbc38a84fb00da 0xcc45b0804f0df2 0xe9a06fce51059e 0x6410a813702de))) (q (q (w 0xde40cb814d029e 0x15dc2c4882301be 0x9b42ac88d50a12 0x2354061888f0ab2) (w 0x16a419540338066 0x12dc0ec40c386f2 0x16240cf85af0fce 0xe5c1e4882503ae)) (q (w 0x96a061c0f30186 0x237403182430162 0x99c6028a710846 0x15742a887f308b2) (w 0x237c2d685a91552 0x3620b7c8e5114e 0x8944828197839a 0x109446d85b900c6))))) (q (q (q (q (w 0xd5c4bd83db0c96 0x277c40e82670ade 0x16ac2bd86b7127e 0x339c19888a711be) (w 0x1d720ecc931104a 0x21c06887270a6a 0x130425e87e70346 0x24c441281d90b5e)) (q (w 0x30c448816f19ce 0x229c46f81610076 0xce01988e5118a 0x104a061c28d1001) (w 0x7241cb87ef146e 0x108c03380450bee 0x30dc2698cbf07da 0x3b44eb8b7909ee))) (q (q (w 0x16142bb8237021a 0x16a42d580c30b12 0x1424640803b0146 0x28dc0b940458066) (w 0xe5c10c87e509a6 0x208c0d089e10392 0x16240618045100a 0xec01980a30aee)) (q (w 0x24a41718982808b 0x3b401a84f70242 0x1acc043813701a6 0x16bc25b8239042e) (w 0x9840eb8942806b 0x38e419182e103fa 0x30c1a28035072e 0xec01980a3008a)))) (q (q (q (w 0xd5c1bc82ea806b 0x68451e80df0fee 0x142440b81b7033a 0xcc1a240458662) (w 0x222c28481ec80cf 0x17f45aa85ab061e 0xb3c198858901be 0xcc01a804500ce)) (q (w 0x19c13685090076 0xec0198035008a 0xb72019c0330456 0x228457680358d5e) (w 0xd4416403b9bd6 0x208c30a881f15de 0x24401c85de806b 0xe64828655039a))) (q (q (w 0xde41958589006a 0x16fc0e1836b074e 0x2bc459785b90d5e 0x2ea401a40458c1a) (w 0x1140798379072e 0xc412040458066 0xcc022803a8063 0x19e61d8800808b)) (q (w 0x6c471c81d301b1 0x31041b182f9006a 0x18345ce855b01f2 0x19c2dc801d0b72) (w 0x7601980450076 0x87c00c84eb02a5 0x5fc10d8055073e 0xde418d80df03ca))))))))) (q (q (q (q (q (q (q (q (w 0x15640e1836b074e 0x2bb435785b90b7e 0x183428488d51bd6 0xd61678331061e) (w 0xe1432d8db90749 0x1f7201dc5891672 0x1ec406f4045829e 0x16e42ac8931127e)) (q (w 0x740198509006a 0xcc44708816806b 0x1ec2068c035003a 0x48606f810d8b72) (w 0x3441a28931127e 0x7600e80350a12 0xd1c2dc803104b5 0xe2018c5bf040a))) (q (q (w 0x70c2dc803586d6 0x390c46e86af0b7e 0x2244198803b104a 0x237435785bf0062) (w 0x23944628af30c2a 0x76019860d003a 0x67c294838f1b1d 0x16bc2db83ed0aee)) (q (w 0x1acc03784c10396 0xa7c3e340319142 0xa6c10f40338d66 0x264c019851b01da) (w 0x228448880310fee 0x18c5e340318ab2 0x7743e38137035a 0x364c2ef83470362)))) (q (q (q (w 0x357c2df86230caa 0x2fc10989090062 0xc600e83351142 0x150c507868304d1) (w 0x1adc2ac84c70322 0x1424640889914fa 0x20c174403396c2 0x225c32485770806)) (q (w 0x2fc4ef84c70426 0x2d8401986af0ab2 0xc42848c81003a 0x107c03284228067) (w 0xee0c48bd28073 0x3892032c1bb014d 0x37f432e83f10cfa 0x29c4372897a8107))) (q (q (w 0x1a40f88226814f 0x1e2406282a0817f 0x934128879f0566 0x6cc05f40d1866a) (w 0x29e3c980a70622 0x1af458781810a79 0x16cc25e80a709ae 0x29e2c484390b5e)) (q (w 0xfb41fb803b0a51 0x9940ad82b28077 0x1d6c18880c5017e 0xe45f28be70982) (w 0x15dc2bd803b0a56 0x31619a8e510106 0x3441fb85f90711 0x1dac3ac8311161e))))) (q (q (q (q (w 0x1c9439587290eba 0x130425e81a30e4e 0x29c06285af0b66 0xcd45b080830ab2) (w 0x5842848c81003a 0x29e01986b30062 0x2e04068c36b0935 0xabc707855682df)) (q (w 0x89c11481b305da 0x106c39280530346 0x13d427b874d0312 0xfb429484d3141e) (w 0x19467385b70072 0xe62c4857b0aee 0x2d8401c84bd0321 0xc40b085091902))) (q (q (w 0x394405380330d66 0x131c00e83350ab2 0x745b0855900ca 0xc601885091902) (w 0x24fc05283571391 0x223c2ac88d516c2 0xce1a280318062 0xd5c062849b101d)) (q (w 0x1e5c49f84c70ff2 0x1acc2848c811876 0x2d8401980650186 0x92400e80310146) (w 0x4401540318062 0x378c2848073017a 0x14411a4011866a 0x131c201830710e2)))) (q (q (q (w 0x2aea015c93f04ce 0xaa019c0130aee 0x1a340328e511bc6 0x2d842ac8b550022) (w 0x55a008c031003a 0x13dc1ce866108e2 0x2f42015c33509f6 0x8bc3798de10922)) (q (w 0xb3c05a8b39070a 0x21f201cc3350d1a 0x6ac1834053829e 0x99c192888105e2) (w 0x14241be802b127e 0x23542ac88cf0d1a 0xb22015c3351bc6 0x394401c802b0e5e))) (q (q (w 0x142400888d50ab2 0xc46f1833516c2 0x37c408d4011803a 0x7ec6f4402b96a6) (w 0x11640418d1b0566 0x2f9439e87550972 0x1d1c4bd851f0efe 0xcd4057839d0e9e)) (q (w 0xd2450582108063 0x1b7c03785770fce 0xa5c1b588250452 0xa1c1c3828f16be) (w 0x237c19a83790062 0xa1c06840318d6e 0x2094538897b11ba 0xc45d48ae1175e)))))) (q (q (q (q (q (w 0x237c19a839d015e 0x157435b854d1122 0x146c12740318aa2 0x346c3f383271326) (w 0x338a01cc6b30b12 0x6e40a3877f07a2 0xaec6d38df10f86 0x9341688e1306b6)) (q (w 0x1962a8855d0d6e 0x2a8c16681e5181d 0x1b3a051c33516a6 0x12c111814705e2) (w 0x147c13f828f16be 0xde401c88250146 0x237c00e833516c2 0x239435b8891118a))) (q (q (w 0xf4201cc0ed0022 0xa4c200804b1736 0x1df43c38a711b56 0x2f9c05187cf0e9e) (w 0x2ebc41285a717ca 0xe45d4832b15c2 0x15742a8803100ca 0xcd45b085090d6e)) (q (w 0x239446288df003a 0x6a018c0111122 0xfec08986930d2a 0x44406485011952) (w 0x1abc27185091a96 0x1d5c24481548073 0x156446e40a387aa 0x2f61b08a4a814f)))) (q (q (q (w 0x5da061c55911c9 0x4240a68a210292 0x3463578dd4818b 0x238c40a8d4b1bdd) (w 0x142447e85590abe 0x526062801a8213 0x4a0aacc3b1235 0x1d2a0abc56d0ad6)) (q (w 0x4a0b9c35b06c2 0x16c64f418187f6 0x16e0408cbf0d46 0x66a048c6550121) (w 0x41400c405b80b6 0x5aa0c4c13f0276 0x8f40cb4115822a 0x23f461d881482d7))) (q (q (w 0x65e57289068323 0x2b920c8c1911235 0x260c506419d86c6 0x21415841a1859a) (w 0x6ae31782c70eae 0x25745ec874117ad 0x1194357852f07f6 0x151434f8b08835b)) (q (w 0x101c357852f1946 0x14a40408194836f 0x62040c4eb029a 0x1a6c34c81371466) (w 0x3b42728d648393 0x40400c41d99226 0x2020eec13f0276 0x4dc0e480191b8a))))) (q (q (q (q (w 0x37f429688e303b2 0x243c46981910d6e 0xde44f541d98212 0x42435b85b903b2) (w 0x20cc498805c83b3 0x14b447181d903db 0x7740c841d991a6 0x7c40ec891a83e3)) (q (w 0x2f941de899683b3 0x7ee26085af0c32 0xbfa108cb3b0e85 0xe9c1b985b30aee) (w 0x1fd40d182cb1326 0x1d1c3a7872703f6 0x36046f0837906fa 0x22f4167832f16a6))) (q (q (w 0x8560bf81611226 0x2cec1858c730fe9 0x16c17082e30aee 0x227c1cb8e390646) (w 0x234c4878109042a 0x14b447181d90322 0x234c29688e303da 0xa9c2bb8c4280b7)) (q (w 0x1d3c39381fb0346 0x37841bc837d0e8e 0x4240bf8b531b02 0x238c0b08913117a) (w 0x243c56f82cf1bde 0x16c13e889f03b2 0x227c05d88d30322 0x246c0c8805b04fa)))) (q (q (q (w 0x146c4c988be80b7 0x16e02d88fc8177 0x258c5e581ab120d 0x2a0c0768101093a) (w 0x246c47e89311066 0x6440f8827d113e 0x89a0ecc05b0a5e 0x16c448381bb0c26)) (q (w 0x309434986a11676 0x22fc031814d162a 0x7644d886470272 0x24c4419810f1506) (w 0x7bc56f88fd1236 0x7c40c8827d113e 0x16e487805b0a5e 0x4a609481230dd9))) (q (q (w 0x4d46b2820700a9 0x6540508b3a83b3 0xdac13087fb02ea 0x53458a86a10386) (w 0x13ac0a989311066 0x4dc00c802d010e 0x246c10e889f0d5e 0x90c0f885b903b2)) (q (w 0xb647e819100b6 0x177c0d8872f05ed 0xb3c10986cd0c92 0x16ba050c6230d6e) (w 0x1d3c108846717ca 0x2841bc838306fa 0x1304081890702da 0x16c48988bd0a12))))))) (q (q (q (q (q (q (w 0x6440bf88fd11a6 0xb41678b5311c6 0x35945fc40a18212 0x151c22780d10132) (w 0x2cec45a821109d2 0x2ec1b58bf081a3 0x133404d81351812 0x12d416580d1199a)) (q (w 0x16fc311816e8213 0x227c56f80a082a7 0x1fd4081890702a6 0x16c29688e30212) (w 0x246c01688fd11a6 0x32a45ae41038322 0x1abc1fd84e30072 0x35941b580f68073))) (q (q (w 0x26c03a8c09019e 0x3446018ccd099a 0x26e25a82cb0bf6 0xe404d80a10fe9) (w 0x40c13e889f15be 0xb402d81911236 0x9f46ac889e805b 0xb441981910a5a)) (q (w 0x356402e403991fa 0xb4419803911c6 0x6da016c8d311fa 0xb6016805b035a) (w 0xe60f5815b0451 0x325a02dc47112f5 0x73406c85df08fe 0x26e12a81d70caa)))) (q (q (q (w 0x180a050c4050881 0x33e2df82050466 0x19ac10589351a81 0x12b44c340d186d6) (w 0x44409b40f79376 0x4260aa88150207 0x14140bb83731255 0x56e0a684e71442)) (q (w 0x3ac26086931aa2 0x21c273814d0fea 0x234c08881090032 0x246c01688f10b02) (w 0x772084c155102a 0x55440a81090a66 0x4744874109805a 0x5be2c18d1a823b))) (q (q (w 0x40c47186db00b9 0x246c0b787f5010e 0x4244198155102a 0x40e01688f111a6) (w 0x248c084c949027d 0x105c046891b0b02 0x40e01688f10206 0x20520bac53b1235)) (q (w 0x5de47189491bde 0x246c0ba858114a2 0x246a0c8c02d11e2 0x69420a41958b02) (w 0xb3c195838306fa 0xb40ca88f0834b 0xcbc4e581a4832b 0x186452041a5859e))))) (q (q (q (q (w 0x18dc0d6c20b121e 0x7943ee814f10d6 0xe5c51a83230176 0x238c08881a5113e) (w 0x246c0aa8175102a 0x234c01688f1032a 0x264552817c8177 0x44408e8d5f06e6)) (q (w 0x2054471889f0fea 0x5540ba8a7b02de 0x23c42c188d31236 0x2ee05d8833005a) (w 0x42404481910fe9 0x105c01688f102ea 0x66445f40bb8176 0x42609f8cb5010a))) (q (q (w 0x4da05dc0bb0205 0x1a4c0ad41038032 0x21c273814d01d6 0x205408881370032) (w 0x15342ac855f11c6 0x12c20a7cab5023b 0x20540888137010e 0x17447185831882)) (q (w 0x246c01688f1025a 0x2ec469814f1066 0x4dc07682f880bb 0x9cc12b411d823a) (w 0x20cc096889f00fa 0x41c06c81b1023a 0x23c402e808d0b72 0x1a2202ec0bb005a)))) (q (q (q (w 0xb3c211850f0762 0xc540378ae50d6e 0x356a03ec5810982 0x122c3718383023e) (w 0xb44788581117a 0x366420841078d6e 0xf7a08ec6a707ca 0x1a9c08e820f07a6)) (q (w 0x5440c9414f8b7e 0x83c00d83df0152 0x4b44198107023a 0x1b6c47186a70222) (w 0xb447888d31236 0x243c31185bf113e 0x53a054c89f032e 0x241c02b811d0292))) (q (q (w 0x183430f81070c0a 0x243c0968833061e 0x1b6c4718111007e 0x15e01688f111a6) (w 0x1f43fa80c50151 0x3dc31b866b00ae 0x154401f890f061e 0x4dc2a684730aba)) (q (w 0x238c2af88150222 0x20cc469891b0db6 0x2eb401688f1025a 0x23c448d86b70b02) (w 0x246c35b86d1005a 0x18dc0f281ac807f 0x4441cb84730646 0x2a2c30c8b1080af)))))) (q (q (q (q (q (w 0xdcc63c407d8b02 0x1f44878d5f0586 0x246c2c0855f102a 0x174469803f113e) (w 0x1b4401688f10176 0x5da01fc91b0d6e 0xbca02ec5590abe 0xcbc0938aa90352)) (q (w 0x174368407d859e 0xfc20b891b0d6e 0x22d404f82fe807f 0x341c24585a315ee) (w 0x246c48988bd06f2 0x15442ae832b02fa 0x12ac1b085810a9a 0xd5c1b188150222))) (q (q (w 0x20cc46986db11c6 0xb4478891b14f6 0x27e2608de680bb 0x1cb404f81a30b65) (w 0x244c19583830e9e 0x27e48d858111a6 0xfc1ab85b918f1 0xb4478891b0b02)) (q (w 0xd8402e809e8153 0xfc53d836306b6 0x17601688f11236 0xe9a02bc05711a5) (w 0x27e16580990792 0x5f402b88330962 0x15342ac88e30222 0x21aa02bc58111a6)))) (q (q (q (w 0xc8c1d382cb008a 0x16046364045872e 0x2ec63e87f48177 0x205402b80451066) (w 0x2a402e889f06c6 0xfc1ab891b0b02 0x42202bc02d11e2 0x77c6ae405d8a62)) (q (w 0x17447184d513a2 0x1d2c2c08057117a 0xb4478891b1962 0xfc1ad891306c2) (w 0xb2c04f80d28153 0x67c3fa8089099e 0x20cc02e88e31836 0x246c054889f008a))) (q (q (w 0x15c1ab802d11e2 0xb601f8363102a 0x81419481d300c1 0x62a01fc6b10486) (w 0x28d40814057820a 0x15c09d405d8222 0x343c071825e8113 0x23f2054c3970276)) (q (w 0x42c480402d805a 0x235408589088177 0xbd46ed89c681a7 0x15fc4a240e3859e) (w 0x14345f241038af2 0x33e35880ce820b 0x41e016801111c9 0x147c195809315c1))))) (q (q (q (q (w 0x60c0c2832a8127 0x23dc00e88ea8213 0x7446b411d805a 0x23ca09dc02d11b2) (w 0xb447288ff0022 0xb400888dc8293 0x19942bd8a9482ab 0x1adc0a58b9919c2)) (q (w 0x13842268dce82df 0x193468241758f22 0x44448417786c2 0x2d7c05c8228830b) (w 0x6ec01e418b8d6e 0x64e26f81248323 0x65632f838715c1 0x109422c83bf01c1))) (q (q (w 0x38626086b70396 0xb452c826b12ad 0x1a2406e8174832f 0xcdc3a582530016) (w 0x5e277801704c2 0x8d42f884bd0261 0x4c60998421084a 0xc000806d0042)) (q (w 0xb430a893116c2 0x1a240c986f28043 0xc042dd8437181a 0x1d1c3a787150042) (w 0xb3c5b08957015e 0x185419886b71b02 0x7c0984021805a 0x24c45b0800300da)))) (q (q (q (w 0x301200fc02d0c2a 0x1a242f685ef020a 0xb3c35b80d701ba 0x35e01686150662) (w 0x35c07f8001003d 0x2d84129874f0e1a 0xb41988c3b1b02 0xc7402780968003)) (q (w 0xcc4167837d1b4e 0x1c54000401f805a 0x6010801f0e8e 0xb2010c65d17e9) (w 0x16ec09540d784ce 0x294c24c891c81bb 0x11ac33e867f1c16 0x49c69085bd037e))) (q (q (w 0xcc40fa819701d2 0xb430a83f3059e 0x368c20f40e986c2 0x2732082c4bd0aba) (w 0x16f2095c6b7090a 0xfcc16780e91cc6 0x1c240c586f081d3 0xa468580ff00d2)) (q (w 0xbcc17d88a505a6 0x188419a81bb1b4e 0x1bc0704029805a 0x1c9c3e4816f0346) (w 0x1a3449887470e9e 0x6ec6d38c3b16c2 0x3860168621066a 0xcd45af80b90095)))))))) (q (q (q (q (q (w 0x2072025c6b7005a 0xb4310833500ca 0x1bc08481a280cb 0x11645cf87270a32) (w 0x19451f8ac10e8e 0x32c461d85811ab6 0xb4310800916c2 0x32c4032874e8173)) (q (w 0x3fe01686210012 0x5a4037803912f5 0x188428683350ae2 0x369c0924109805a) (w 0x1d7c07f81090376 0xcd472381a70a1a 0xfcc01686210012 0x37a46c4869c81ff))) (q (q (w 0xfcc01680090236 0x3f2084c7510f02 0x108c2d783630b06 0x12f42ae8105083e) (w 0x2d843a7872d0212 0x3f61f9802d0c42 0x51c3e188b902c5 0x384c23585370576)) (q (w 0x18840048335103a 0x15c2092c3f3005a 0x3740fc812b00de 0x391c0d3850d01fe) (w 0xb43108009066a 0x199c6fc40dd87e6 0x112423587d10da2 0x188409281090ea2)))) (q (q (q (w 0x3fe06e83f3005a 0x2a846f883c713c5 0xb419a80ff108e 0x274c0278d6681ff) (w 0x171c1794109805a 0xb400888c4824b 0x13602688d88263 0x197c0f58e2b0dbd)) (q (w 0x57e057815e8267 0x34520b1c55d1c79 0x2c3c02d4193867a 0x147c6fe88471642) (w 0x12c0bb8da70126 0x3c202dc6b70376 0x18740dd8a251716 0x12ec3ef4093805a))) (q (q (w 0x16bc60286b50346 0x1d3c5b08be50b66 0x34b2078c6f10e4a 0x65e57081c70b2e) (w 0x5c65e8def1015 0x1abc2df81c30a5a 0x15bc0e387c9059e 0x23fc13385c30d6e)) (q (w 0x5e016833111f2 0x4242aa878f02cd 0x221c077893f024a 0x32f41b188e11ade) (w 0x15bc16788f916c2 0xb447f83310d6e 0x49629782a28213 0x59e22c8bf31a61))))) (q (q (q (q (w 0x59c683811f15c1 0x4ec3e08dff0786 0x49446482df0a5a 0x99c2b781091016) (w 0x23fc47c8b610d6e 0x23dc10e88950662 0x4260ae88f5005a 0x1adc2b781971241)) (q (w 0x202a0b3c38501ae 0x236441488e1006a 0x70c2dc801702ce 0x8cc47c88ff0b86) (w 0x225419880710b7e 0x57447b86af05ba 0x1400bc02d0212 0xbcc04b82f4800b))) (q (q (w 0x14b4271824a806b 0x16e41068d2a812f 0xd8c0fb81b10486 0x1419881610abe) (w 0x772084c02d0bce 0x23ca0b3c8f30a5a 0x59c40b8109174e 0x59e04382908213)) (q (w 0x65e385873f0e05 0xb4198812f0069 0x33f46db412f859e 0xb3c17a82f3004e) (w 0x20720ccc02d0662 0x160c6d4838d0aba 0x141c11a828f0332 0x9c0cb876f025e)))) (w 0x2d8417982f516a2 0xb431f82cf0662 0x1ac2124027800a 0x6b8982)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11601851326022017841639010710192432630982307545116),(2,56081535901736),(3,9933299752),(4,66527433515093),(5,218259904036963),(6,52),(8,532378297340395715772730220597),(9,14631420108),(10,1035937873914421333),(11,459419944321720360),(12,9799016488),(13,9798992004),(14,64987585124560023427915816),(15,38386494091511477643214869),(16,67793203925905102336291895957195866156),(17,36875927229899889306877996),(18,8523702359),(19,311991720718427806501735669800),(20,21103644618592804630766478112126738460),(21,2210970831820030822774742532341801),(22,983093),(23,4685936895723972141087),(24,35727302752779058755572169248577339445),(25,7600977397156595081311),(26,207992062553512160146063810566),(27,11073994836),(28,38387232159433358982848520),(29,2743293865886245016945506692978156251214569490),(30,2150192940042765443841646160642056),(31,15503646760),(34,103366375235741),(35,8295763047532366175352370523185173),(36,4464503924088960884743),(37,572012681570410537),(38,1035894441795911764),(39,4464391319804625461255),(41,932349589020991645),(42,1044931881714384936),(43,14295408774),(44,959366782899519542),(45,21103644618596733381407794776861122590),(46,959367336615452712),(47,59380137893917),(48,9076843019995104477224),(50,314466089528994048025710469161),(51,6715317474197644951605),(53,3837359656632179630085),(54,544973491754409989),(56,1040457422434017320),(57,252231819259650089),(59,8560262138234951311495),(60,38085074311363110877102110),(62,21103644601262550295498001320969052183),(63,1004420928095117408),(64,609136020754357689036674670739),(65,38387859348754407243718697),(67,9731907624),(68,14497259654),(69,855784546326781992),(70,13490004008),(71,7379346223155702169641),(72,1031427680372031628),(73,250090185171600730259655663657),(75,127008492937429),(77,70126184071363274850279464),(78,20106723587083333481246357016090411026),(79,846777345796874381),(80,70126220870273081382830216),(81,4787215709498381771905157950775337),(82,7822320294046252728386),(83,1035944469373657181),(84,972890781491912848),(85,569488991951517364522016219177),(87,32439351549972),(88,8523147949512373993512),(89,572010483889201169),(90,2066283061725517570055),(92,2576128493783278104836226448457769),(93,1035945025773289572),(94,252230719211118612),(95,31435871668053104585375751),(96,855771350710755463),(97,116556689055837),(98,8117526746574544330897),(99,314470321470447075263718572076),(100,1040450275608510599),(101,1040457421293019176),(102,936835043887792261),(103,1071983720276615208),(104,1044962119828037789),(105,117106444894280),(107,69822679785517),(108,1044931881580167208),(109,1405111661787257557814161466035567234455535654),(110,314468810313127509985860165673),(111,299609297974135983731527557150),(112,21103644621073823529572864269247414313),(113,207992062553521168994585952262),(114,69823915677937673894011027),(115,73753182891143743805882501),(116,262474421378417957368140046381),(120,1416241615949024688444445902901212789975777306),(121,968378385771503656),(123,963880284776284319),(126,144296839413404786329952938725891067183145),(127,17614360247762943605133707777931575337),(129,2555838656237159303263467652849730),(130,3837359658831538864188),(131,64987585124562772677107765),(132,69823324963221070848368680),(133,15369674953),(134,4228358184),(135,118211393167519),(137,8043753310768690602117),(138,1031443076353794181),(139,968387732828618887),(140,112710479126664),(141,4021840609816753848364),(142,69521056948104436734402600),(143,33551455035463848864268334),(144,2454399369004121974225074120884254),(146,14430052392),(148,14647012062339440762884),(149,38386973832966430196670509),(151,26297235899868785523523607),(152,64987585124550677579235381),(153,4685941425714630090793),(157,7822320254462961557544),(161,36874525164759746403885085),(163,32946918338680239438708780),(164,7822320276454536560693),(165,53331481927712),(167,1422328737565390818693975171126537529599834185680374112297),(169,1040457420286189725),(170,569517405656399477131512127541),(171,121510330744989),(172,544758907139085354416674603140),(173,604181237950373512817998454928),(174,1753184),(175,2576128481994738581949764522459156),(177,15053020599040051101762),(178,32039965697035886888763408),(179,127554355863592),(180,30226466255621553893367861),(181,8449514106052710301736),(182,127008962699471),(183,498194488816874983124098703289012814446624),(184,53332421566496),(185,1783483730649063470),(186,8113946876473259188664908760375314),(187,69825766793261),(192,9076770979995937505439),(194,4361243011814772282952241293738037),(195,436899746759041055),(196,14497259560),(197,4685941399872952672264),(198,207995991008910979545320988678),(199,4058752127206894788649),(200,2150192940042765443848243565953032),(201,50581293408301),(202,69825900961823),(204,28412966872747968806952988),(206,454893802491289629),(208,1107986122170679347),(211,69825901289551),(212,2150150837085366486082543937691666),(213,69521684209517169463435305),(215,20106723629187500839036901873202569247),(218,31434137593042084462665764),(219,127008023060638),(222,7821991496088747147280),(224,69521204589664903401627795),(226,8560257634635324358696),(228,1112476529672224808),(231,7932924201695576113192),(232,534854476256143907571580182569),(234,262459913014059858620387049476),(237,127005338173480),(238,14496800808),(239,14647097636781151133702),(240,7896161326732369788982),(241,127556839063592),(244,727940178971566247381821734952),(250,468430991934283783),(252,38387231947762527094775816),(254,100617059360808),(255,544982287847432221),(256,127005338427432),(257,100616522227752),(258,127005875298344),(263,604184865318429929678664278057),(267,11879456808),(274,15638241320),(278,1108013613719822376),(280,117654992633916),(282,544965795038674966),(285,1044931881579380775),(287,792724804889280552),(289,15638257704),(290,69521204589672051368189992),(291,128108608430120),(297,1806001728584532012),(300,53332421115935),(301,127554490007592),(302,6087970526611999465501),(303,118760007983250),(304,12483674284),(307,572023676820955181),(311,86321663098976),(314,8523219990610918957096),(315,932341889620869256),(316,540385680703434022482872714311947878998047),(322,824255500510396573),(324,7969952819826344042629),(326,5704687645),(335,74357424376948135702872105),(337,14497161256),(338,4523512196094342243660440028741769),(339,69521425955105635021865119),(340,1071983720276877513),(346,900786452974854240),(347,572010484829118496),(348,1044962119424999464),(350,936844940431990920),(351,1040449724912951336),(356,36573400627097649528872980),(364,105015642783903),(365,21103746043025966417597930172785737772),(371,64685353471478738324987954),(375,896273505350877192),(380,414364154623983636),(382,25692293347692855668432917),(385,68916667879370495026470966),(386,53332018683957),(387,262471096758536963352227266564),(390,20106723629176317131498320186482860038),(392,8052379083746471807875246555832326),(393,17281424417359162290622143051237212164),(405,8523595838),(417,2150158273491089243907087965470759),(419,8560329705974398378119),(437,12685000861),(462,571987942558769172),(484,12819292332),(488,11953940565911115702276),(489,66196547653035009932132484),(493,8187912261),(495,1031444175731146949),(501,1026937276964839556),(506,21103644531929143198848045331077283846),(509,1108005919353659551),(510,3837377677628094783524),(511,963851693916823638),(517,123315119551120690450546719),(524,31435281412775142526058503),(532,2150145891370613264440178894028844),(535,127005875232829),(538,990910679572619397),(539,31435871780643096209276935),(540,69825498406943),(549,544985588530061384),(551,12819202207),(552,15053020595190753755202),(555,436896997912944672),(556,8523472967),(558,7859236316688510255249),(561,117107988611100),(562,127008023060627),(564,9002997515050206601364),(571,1639370194458026028),(582,9076843046387410673871),(594,463918595274096659),(597,8080633274370178130068),(601,131401304367238),(607,14295834760),(611,314468810202492093086023884866),(630,986388934245384339),(643,544969643463712790),(646,572014332448677958),(656,122060287959238),(657,4685950429614746124319),(661,3837359663229853835334),(671,3209999211993493839903),(674,9076770979995937456286),(675,105016045330589),(679,123314344747336099095494722),(695,4686022464666782310447),(698,53332018831392),(710,8080633258427125235852),(716,17614218290706688381977924330357768212),(732,1450024),(736,15436906723),(740,8191178622027521302673),(741,134705476960309),(748,53332153114692),(764,468430990793498671),(767,2150192940043835355005619037085725),(770,1071984270166769830),(795,104465417224349),(798,544994385696727110),(799,36573585103536239895969821),(803,118210990080135),(808,1639370194458083372),(811,2576128493783278118354723858382920),(818,1648378493358686254),(838,571987392802971689),(853,954863183070994486),(866,2555846071786624006220452909531158),(868,53332421566486),(883,1751936540138848260),(886,1787965337157812228),(888,1751958533056086060),(891,1842008532686258180),(894,7822239228153448603702),(909,67076719624269),(912,3318043),(918,3318049),(919,212951378718400715111855800341),(923,100062806638646),(928,116011966808201),(931,1769972931565568044),(933,1783483730447679532),(935,1819512527466643500),(936,1842030525603495980),(942,14499618272979467206722),(944,53331481567249),(952,38085074311364760144543774),(955,574473998380395573307746213910),(958,3252549),(968,14647120165776485146642),(970,551278538056528997677131735270465764425760),(971,572010484694794271),(974,3318097),(980,262471398990104467996261335084),(984,11811676221),(1006,855775749092884624),(1017,21103948867120189582488760444699205685),(1023,38387232159433359519793199),(1038,6174498869),(1052,3800484173536549052457),(1054,5704917069),(1055,4021840607618468773892),(1056,574473094970082794893888102536),(1057,1035953266741813289),(1059,463926291520200745),(1063,2066274051777483743252),(1065,436896998315450399),(1066,36573585094538386959949877),(1077,1523889),(1080,262461726476630302804435681284),(1082,567041827846159069795573997618),(1088,262468980252917933260457435157),(1089,8523368657784785150085),(1090,3837386678229943779335),(1106,31435797858561011640344617),(1108,1026930674324283433),(1112,17613609731753707957505723451719188486),(1128,3837386668883222863919),(1136,46733002711069),(1143,117653986000981),(1154,103365905580191),(1164,122060220833975),(1166,463922444504809545),(1168,69825297047583),(1169,51682885672982),(1170,972894631259349149),(1176,69825498374175),(1179,14647106643980540108804),(1181,3210012722792375951391),(1183,8523579452),(1185,96765546840156),(1189,38387490409355038364647468),(1190,51682885673030),(1193,119303454769224),(1194,21103644596310186339579000805967339540),(1200,702630816807034901),(1201,454893802491289620),(1203,977381180335259702),(1205,3837359658831538847752),(1209,252231819058339855),(1213,262470492037476332793191841836),(1215,59849059762110673145364496),(1222,14430052500),(1226,8560262140434176327816),(1227,3837359656632179826705),(1231,127007486189734),(1239,67076719288349),(1240,118760745894033),(1241,14496727049),(1242,14497161361),(1243,118757793005701),(1244,14295834781),(1250,30225949719762040749342724),(1251,270246767659229220),(1254,572010484829143110),(1257,279253966913970214),(1259,954848892909838389),(1263,8523710556),(1264,436895898602479645),(1271,1071984268623085677),(1274,13490167941),(1275,5755951655133668589621),(1282,6174695484),(1290,572014332582895624),(1291,572010484829167686),(1293,3800281511003427250198),(1298,3726656667044154875945),(1300,936843840786145422),(1304,164714279970259433476226556364241213095944),(1306,959367336615452819),(1309,752135226389880885),(1313,572010485164269597),(1314,8523595823),(1319,21103644531930654356122563617545666566),(1320,53332622417937),(1322,9002984003701568995476),(1324,544968543952085012),(1328,1182081070102317080333794064074129976655659012),(1331,3837377677628094578708),(1333,314467902622544037393637670943),(1334,990909029500354717),(1335,604183958513357732669514031252),(1341,69824827285535),(1342,3800484189480675614761),(1345,118760745967749),(1347,423386199433338911),(1351,4464526426143239471133),(1355,1035937873579024425),(1358,5829738634177420107831),(1361,38387859353233815333314598),(1363,2576165630472856602304527909355540),(1364,69825297080375),(1365,544996581498593327),(1373,999919526551478429),(1375,7896165812187706089525),(1376,4095636594410358423596),(1380,122058073039007),(1384,47834460495901),(1388,3837174991453258162181),(1389,12282282143),(1392,8523726910),(1394,454896551404675113),(1396,74357424381469331744686228),(1398,1026930674659958889),(1414,7822131125818600448055),(1431,8486403093895547002934),(1441,3209985700644520271879),(1442,436900846203306001),(1445,69825297080351),(1446,51682885427219),(1447,7932996253789706584092),(1448,876604),(1449,252230719546695721),(1451,972895730905170079),(1456,67),(1457,73753035317191154867970181),(1458,3910970979345934680080),(1465,15906349183),(1466,1026879545892315177),(1478,4685945929314257789010),(1485,3837174995301750185989),(1491,127008023158985),(1492,69825498431519),(1496,11879301136),(1505,6715317451105015078933),(1506,981902380337037398),(1517,963857188186193952),(1519,67076719550524),(1522,122408425186410819356295234),(1529,8523489359),(1530,1010191112280821755587106193452),(1532,8080520668436440973452),(1533,574473094970082794893887996036),(1537,1040453574210543748),(1538,8523726942),(1546,31434322064983672003805220),(1547,14966956190),(1552,16846110911),(1554,8191282197671789592710),(1556,1108004270019092678),(1565,69825498357789),(1568,69825498177565),(1570,1769493),(1573,972895729294057607),(1586,13490094215),(1592,55313042265356193239851081),(1599,15235268791),(1600,876630),(1602,1035953267077488745),(1610,1114133),(1617,127008023134409),(1620,1108004270019068111),(1622,9002984002601856114836),(1624,69825498636335),(1625,14610298739071461736514),(1626,14497161351),(1630,544965795038601236),(1634,391843957598109715),(1635,67075914219597),(1636,1062976521022120100),(1648,13503588686185123004494),(1652,118761685704839),(1666,8523710524),(1669,3099179116718851145732),(1670,166075409255384171247969878629070812626950),(1674,67076383744045),(1676,436900846270406673),(1677,436900845800644625),(1678,876638),(1685,900805697045774433),(1689,1022438075987951764),(1695,436900846605951005),(1697,117658348167263),(1699,846773495492517975),(1709,69826371133527),(1710,53332153114644),(1711,15503646892),(1716,122610379243678),(1721,2150098843603716459575852614696964),(1725,423386198426705951),(1728,4685936896273862271023),(1731,3726494533608876089364),(1739,1035897189366833223),(1741,572004986935435337),(1747,32439351549988),(1758,53332018872340),(1760,69825498636350),(1763,963883583378350217),(1768,1035945022283628572),(1770,9076838537839242788999),(1776,463904850171043881),(1777,4464494902046164852741),(1781,1035937873914699881),(1784,3726512549656854413353),(1789,609138438975003871660595593416),(1790,572024229798355023),(1801,7248240693),(1805,14430150813),(1808,544994385696464934),(1815,66498447197157976588894352),(1820,118209782366367),(1827,572013783632502857),(1832,50583239565331),(1833,12752224401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xde401b823b0635 0xcc412185b9074e 0xb40138357059e 0x9e2f384ef0212) (w 0x2282084c08d097d 0x662013c027007e 0x160431f832b021a 0x9c277810d805a)) (q (w 0x9a0cbc5e7000a 0x16e42f380051a8e 0x12b41d082aa834b 0x19ac10086051b8e) (w 0x20040d2836b03b6 0x16e412181970a12 0x140138c3b007e 0x32d404441978bce))) (q (q (w 0x65e0cb80898a62 0x277c334848d13dd 0x1a840ad854d02ae 0x534075869b0d26) (w 0x21c2738e1b104e 0x90c0cb80270032 0x152075c1110b72 0x90c27780eb0162)) (q (w 0x14b40c440b18b72 0x24c4058880901d7 0x65c01385e7000a 0x1adc2f38005135e) (w 0xfc4494027804e 0x9e0758197004e 0x23cc56881dd102d 0xfe013853311ca)))) (q (q (q (w 0x434554894b1299 0x99c00285811ab6 0xb419886b70ade 0x2c40ee82e68163) (w 0xb429982cf0662 0xfe01f80270bce 0x7944e387b113a5 0x16e406c80550362)) (q (w 0x234123802d0662 0x21040a0403f807e 0x1c40468247080e 0x1401f801d0a5e) (w 0xfe01680270bce 0x33c12d86691b8d 0x18341028aed0196 0x24102860d03c6))) (q (q (w 0x9c47288f31142 0x131a02ac03f005a 0x2244181888f0b86 0xfc5b08275004a) (w 0x1402a8581005a 0xae2065c0270bce 0x248a067c247011a 0x2d842918d5d05fa)) (q (w 0x285c44d81418b02 0x32c067815b9122 0xfc01385e7000a 0x34fc404405580aa) (w 0x209c6a1853303ba 0x224c1028adb019e 0x179c002805511ae 0x60202ac03f004e))))) (q (q (q (q (w 0x13ea065c52f021e 0xeec4db86fd1786 0x101c5fd8891038a 0x1c40468247057e) (w 0xfc02a801d0a5e 0xb42f38005004e 0x2aac2fc8298804f 0xcc40f9897311a2)) (q (w 0x244201fc02d059e 0x12940714055804e 0x18540fa8331025e 0x160c6bd4071805a) (w 0x1c03587f6819f 0x1b1449b846300da 0x3a40388173019e 0x18541f9863d007e))) (q (q (w 0x154167833116c2 0x2354016863f09de 0xfe08488f302ba 0x1561bc8a3b047d) (w 0x1fda01fc03f1141 0x20d46a18d1b000e 0x1c60ae811100ba 0x89448e81031211)) (q (w 0xd8c0b38105140a 0x2d8440b8d2b0abe 0x9c48888d507e6 0x13bc01b88d500e2) (w 0xb46f5803f02ba 0xfe4798109004e 0x7a439e8e470eb9 0x30141f9865d0a1a)))) (q (q (q (w 0x226444d8b2f111e 0x2d840168581021a 0x13bc0ae8071804e 0x1fba067c109007e) (w 0x80c5288057000e 0x9c02e8adb101e 0x21c68d87ee800f 0x374409b8581004e)) (q (w 0x2334003882d1882 0x2012003c581004e 0x37041bc8c3b0116 0xb40038c710b72) (w 0x33c01f815d0212 0x13bc61d8000800f 0xfc06b8d8111da 0xcc400388eb118e))) (q (q (w 0x1c473802d004e 0x85c04540018212 0x346c5d487e906f2 0x202402e88271a86) (w 0x239c01f88c71876 0x42400380011126 0x1e00a88e48003 0x245978b8d0161)) (q (w 0xb42c0807109aa 0x4003815d004e 0x241454e4015804e 0x21542dc835702d6) (w 0x2284004815d190a 0xb4013800111ca 0x5600a808d082e 0x5401380b11131)))))) (q (q (q (q (q (w 0x13545c68008807f 0x1604016810d00bb 0x78426a8b8c80e3 0x160401f80711122) (w 0x57400a8001005a 0x205c1b182f8802b 0x36414281b112c2 0x96c2dc81fd02d6)) (q (w 0x2343068c850186 0x2394003800902ba 0x5401680270002 0xfe0a08a16800f) (w 0x9c485800511ba 0x1c00a830f0002 0x30ec0458806800b 0x16e40008dc106f2))) (q (q (w 0x160402e8007002a 0x5740028007005a 0x148c0908bde800b 0x235c5b0815d11de) (w 0x1447986b711da 0x112003c02d0002 0x209c404801586ae 0x2d843cb828d127e)) (q (w 0x176477815d11e6 0x446b80071126 0x160928001800a 0x14003c0eb0039) (w 0x13ea038c001005a 0x1e442b083db01f6 0xd6c0b98a6b0252 0x17b409186891a1a)))) (q (q (q (w 0x13c2cb858f0c76 0x248457089d3063a 0x1ffc2848b61070a 0x35c35b8331059e) (w 0x202a043c02d0002 0x311465e408b83ba 0xe9a045c02d0116 0xbdc1ab81b100aa)) (q (w 0xcc41678c9514b2 0xb6c4a14055805a 0x2042bb8c051552 0x15400c81350392) (w 0x2364470880b0b72 0x22c29688f91052 0x1ffc00280d7010e 0xb4198802716c2))) (q (q (w 0x42848017059e 0x36412e804c80ab 0x16e43068027011a 0x254c0ee880b005a) (w 0x142401680170c2a 0xad402a404d8002 0x4284802d002e 0x1c447f8055009a)) (q (w 0x14bc0ee8066802f 0x1c00b80011142 0x207a003c02d0002 0x13640086fd1486) (w 0x1e00b80071129 0x312c00c81c1039d 0x1c01382a3027e 0x299c47a40178002))))) (q (q (q (q (w 0x18411f82250362 0x4dc076826f0406 0x1a9202ac5b90d66 0x26c61085c10b96) (w 0x8b417184eb09da 0x1541e48019026a 0x1acc146880b01e6 0x4ec00e88c9000e)) (q (w 0x5c284852d0a5e 0x5e01680270002 0xad200cc52d0489 0x1400c811d003a) (w 0x42848027005a 0x2212000c017000e 0x28545fa400580d2 0x2d84037818b0ea2))) (q (q (w 0x1e0168001066a 0xfd435f83590285 0x2d418e830d0246 0xcd45b082cf070a) (w 0xa7a00bc02d0002 0x4042801b08ca 0x2ec54b40198d66 0x185c30e84e30192)) (q (w 0x6a00ec001005a 0x1772013c08508ca 0x5ec717864904f6 0x22c4063835713be) (w 0x2d8460280af017a 0x3b40168001066a 0x1dc68e80410c8e 0x15dc00081330c5e)))) (q (q (q (w 0x15629784090a42 0x1fda030c9d70279 0x2262038c8351a32 0x15441680819262) (w 0x15dc60b806100e2 0x35a425b80770216 0x15242a286970d16 0x18bc22284a30b4a)) (q (w 0x14bc204852100f6 0x2254017882880ab 0xbe00088ff11ee 0x19dc21f405580aa) (w 0x191c0888bfb07d6 0x148460b807b001e 0x18602a852f0812 0x19c41c89311055))) (q (q (w 0x419a8055005e 0x2282038c061005a 0xcd403889091072 0x15602a802d0002) (w 0x226400b8061101d 0x347402a882d1222 0x14bc20485210aee 0x16bc41e80f0802f)) (q (w 0x5146fe86dd0a9e 0x14438f867d031e 0x94c3a88825086e 0xdf41c281b3149e) (w 0x7bc6f08e21044e 0xe45b082cf1436 0xe60168001066a 0x207c02ac7971121))))))) (q (q (q (q (q (q (w 0x26ca030c10b16c2 0x6c06a80390202 0x14bc0b080611506 0x213c53040398216) (w 0x1fe46f189e101f2 0x37847108385104a 0x419a8b6103de 0x42c01c804d005a)) (q (w 0xe1441540398a12 0x419a8de11072 0x1a2c654404d805a 0x15c5368a5502ae) (w 0x2d8402a852f09c6 0x211c1dd8067103e 0x401c804d112e 0x6cc60a89c68073))) (q (q (w 0x20d445081af03de 0xcd42848039122e 0x244201cc02d0002 0x5c01c882d0102) (w 0xaa41f54017805e 0x151460b84af022e 0x14bc0078ba71806 0x5a007c4070d5e)) (q (w 0x6409f4017836e 0x5c00cc52f19d2 0xe1405588dc802f 0x226441689110176) (w 0x400b86170c3a 0x16242da4039805a 0x242447a882b033e 0x12dc26783dd0fda)))) (q (q (q (w 0x6c01388830886 0xe42328407001e 0x5c30e860d0a5e 0x3e00c802d0002) (w 0x44400989b107a5 0x203200bc9250512 0x5c61d880f1072 0xb400083350216)) (q (w 0x66007810f0a5e 0x1484107842b027d 0x1a2c34b859f16c6 0x6ac31780cb0026) (w 0x3c087852f0002 0x2a9c6c388da804f 0xb3c0168001066a 0xe4076898c8073))) (q (q (w 0x9c20b801901ae 0x6402d88968033 0x2dd4007817f16c2 0x40168335004e) (w 0x23dc41c88f48033 0xcd40138019112a 0x242200cc02d0002 0x24444508839004e)) (q (w 0xb400083350032 0x23d46de88da8033 0x134c5d3800112c6 0x2654312813901da) (w 0x14bc2328ca30e82 0x3c35780cb080e 0x224435584f68073 0x4e40768039112a))))) (q (q (q (q (w 0x328c5d384d30e82 0x66297801908ca 0xb400080271085 0x32c3a08994804f) (w 0x1abc23284071946 0x3c297860d004e 0x644da80a8804f 0x14bc007810f004e)) (q (w 0x445868de0801f 0x3c000802d02aa 0xeec4b5811a8033 0x4e452a89df00c6) (w 0x1343a886a702c6 0x44404180651072 0x1fe44178823105a 0x3c5b08c3b1262))) (q (q (w 0x419a868d00e6 0x9e01784ef005a 0x9a00cc019005d 0x46a00cc0190a5a) (w 0x58c00989df08ce 0xa9c3a885a10b3e 0x37f4710837906fa 0x2d840f78de11072)) (q (w 0xb419a8073001e 0x9e35b80010d1a 0xeec017c9970345 0x1cb43e48a5502de) (w 0x2ba43a787470d16 0x23344858dd100ca 0x3c5b08c3b004e 0x1a34016833500e6)))) (q (q (q (w 0x138c277817f0002 0x46c2a689de8073 0xf7c23386a709fa 0x16842cf807f11ea) (w 0x20e41bc837d054e 0xcd4039800f1bc2 0x138c000868d005a 0xe601c88f70072)) (q (w 0x9e007802702a9 0x301446c84670041 0xa9c3a8857700fe 0x20e4710837906fa) (w 0x3c5b081ef1bc2 0x1a34016833500e6 0xe401388f70002 0x11dc017814a8043))) (q (q (w 0x1ef40b189df0236 0x1d3c37887510e5a 0x20c032883911be 0x4c40aa8c3b0022) (w 0xcd4039800f16c2 0x9e000868d005a 0x422c865d031d 0xc4417880be805f)) (q (w 0x8c01787a912aa 0x29f46f0837d0e96 0x254c46c88f911ee 0x5fc010852d004e) (w 0x2d8434686b70032 0x419a80730a12 0xd8c2314019805a 0xf7c353887514aa)))))) (q (q (q (q (q (w 0xa9c2d0859f0292 0xb42848001066a 0x14b40a44021801e 0x20d41bc89090042) (w 0x24440d78de11072 0x14240398019122e 0xb40008335001e 0x6140164019859e)) (q (w 0x46c39b4021801e 0x2d840fc8191018e 0x22640ca84391136 0x162438d8d1b180a) (w 0x1adc0008335103e 0x64447802d1142 0x200408889b3001e 0x225400c88a11876))) (q (q (w 0x8444a40238032 0x9c2968022804f 0xbbc5ab40238032 0x32b452a80130776) (w 0x2ba4031868b08d2 0x30ec40081110272 0x3c00c888f1142 0x6444a84e30046)) (q (w 0x9a011c019004e 0x6600c80230a5a 0x32a404b82a50271 0x138c06480570d5e) (w 0x6400780238a5a 0x6c062808e804f 0x2d3a017c11302ae 0x461d880d01c2)))) (q (q (q (w 0x205c0ce89088073 0x3474353802f0072 0x4e40098577195a 0xfec65480971852) (w 0xcd40078073004e 0x1abc2f3802d0002 0x6427180c900ae 0x248441440278a5a)) (q (w 0x9c00c80970aee 0x23d201cc02711fe 0x32b440586a7033a 0x32a409c8013005e) (w 0x15c013803907f6 0x3c29684e30192 0x9e00c86af0002 0xf4201cc40d16ad))) (q (q (w 0x68c001899707b6 0x1f24344816f02ea 0x94c3be800b0e5a 0x3843a5874f0e8e) (w 0x179c2848b6100ca 0x1a3409882cf0032 0x1cc00888df1262 0x9c0838c3b0d6e)) (q (w 0xb40008335001e 0x165c0948cb28007 0x2d44908507060e 0x20a43468de3070a) (w 0x2d8447f88d911f2 0x419a8073059e 0x2e0138003005a 0x2b8439784990b31))))) (q (q (q (q (w 0x419a8b610656 0x4643f5404d805a 0xff202ac06300de 0x28545fa84290376) (w 0x1341be875100aa 0x1cc2848b6108ce 0x202c00788c911f2 0xcd447f868d11c2)) (q (w 0x2fe2026c02d0002 0x151c1378c250132 0x54455d8dd5089e 0x1fc357801309d2) (w 0x6ec1fe8ae480ab 0x13402a816d11ea 0x5fc00788c91016 0xc00588d911c2))) (q (q (w 0x419a8019004e 0x8c0104003805a 0x2254001800f0032 0xbc09c400b8006) (w 0xfec01c80c90222 0x30ec29684e31002 0x1abc000800f0042 0x2c00188a10032)) (q (w 0x4f2001c003112a 0x35a402b8159086a 0x24646748ca9182e 0x2e359852d09c6) (w 0x201c68d80310379 0x1adc41289af0b12 0x2c0a480a50022 0x3c016850916c2)))) (q (q (q (w 0x77a00cc003061e 0x1d2c1ed8955000a 0x1adc5b080070f52 0x1bc0fc8a1514fa) (w 0x160168001066a 0x384c2c78561028d 0x7e40028b4b103a 0x6545b0806f142a)) (q (w 0x40168a7d066a 0x19745a987a8800b 0x30140d08b4b1286 0x419a819516c2) (w 0x11c1ce4007805a 0x5940b4897b0816 0x419a8b610ac2 0x862c78597005a))) (q (q (w 0x207401d850d12f5 0x163c0108e510326 0xb2c00385770b2e 0x65453e80050fd6) (w 0x1acc000833516c2 0x232428480031902 0x1601688ff001e 0x2b0408f85611039)) (q (w 0xd1c137400796c2 0x23d409b85bf0c46 0x1c0c5804b00c6 0xcac57085970b1e) (w 0xb0c1b983a706f2 0x1447b8d5f04c6 0x202c0018001066a 0x236401688ff051a)))))))) (q (q (q (q (q (q (q (w 0xc007800b1052 0x5449f40058032 0x444d788070062 0x52435b802d061e) (w 0x38e4171825f0a5a 0x3c0018005072e 0x6c407340078a12 0x1fc00d864911ea)) (q (w 0x8246828df105e6 0x11431b83571592 0x2364146880b10d6 0x97c2968149000e) (w 0xb3434982e305c2 0x2b6c1cb8e3918fe 0x419a8003000a 0xe007802d0a12))) (q (q (w 0x6c10780e507bd 0x14b400e81150d4e 0x22a40b685bf0c1a 0x40168003152e) (w 0xcc38d4005801e 0x274c08d837908ce 0x277c16488810ade 0x1564182882304ce)) (q (w 0x2014464852310aa 0x187419a8b6103fe 0x22a435b816d119e 0x1446288d5152e) (w 0x40018621001e 0x10bc4114007805a 0x223c464852317be 0x1adc00288c5000e)))) (q (q (q (w 0x188454b88d5119e 0x45b0800f0006 0x10646854003805a 0xbec34382d3078e) (w 0xcd40dd8df1114a 0x23ca002c02d0002 0x1092003c0031262 0x277c328847708da)) (q (w 0x2e5b08a1502c6 0x1bc0d1814b0f29 0x1d4439687bd0016 0x2d84032874f0de2) (w 0x2ba005cc3b0002 0xb40008335003e 0x2f142458ce0801f 0xd5c32584ab17ca))) (q (q (w 0x23a441c8ae503a2 0x2d84298810b124a 0x1d3c40486b7157e 0x30ec00787470f92) (w 0xc476868d09de 0xb4000833500e6 0x2c41c80e08023 0x1a34016833500e6)) (q (w 0x13bc00888c70002 0xc003882711da 0x141c0278034800f 0xb3c0168001066a) (w 0xc00388f28023 0x146422c87f2800f 0x1bb456c83190d92 0x3c5a6874b013a))))) (q (q (q (q (w 0x30ec6e08581004a 0x2d0c0398b610d1a 0xb40008335059e 0x25ec0cf8b44802b) (w 0x2745cd871b16ca 0x14545a68d730cfe 0x160c1c082350d92 0x2d8449d812d0a7e)) (q (w 0xb4000833500e6 0x14c44cf80168033 0x20d446a88171222 0x6d43b889d303ca) (w 0x34c0dd883915ca 0x419a8073059e 0x1c00c8015005a 0x1d84189401789de))) (q (q (w 0x1f144e986510516 0x20740d486f71ae6 0x17c18680ef01ea 0x5c2ff8cbd0abe) (w 0x1c5a1807316c2 0xb40008335059e 0x2e6c0358b64802f 0x49c49b809d00da)) (q (w 0x2d841ad81730d8a 0x419a8073059e 0x15740b4401d805a 0x1b2403c857f103a) (w 0x7409780110332 0x419a807316c2 0x4600c8015005a 0x52c22b817108a1)))) (q (q (q (w 0x1c94114806f0346 0x6e437b86e70516 0x79c0da8cc513a6 0xb3c5a18b610022) (w 0x640168001066a 0x2b940da801c8023 0xb400083350376 0x14442d7401d859e)) (q (w 0x8d4328846d020a 0x207437b8d730f8a 0xd8c02f80ef01ea 0x740088cbd0abe) (w 0x2d0c0398b61002e 0xb40008335059e 0x13bc0038019002a 0x208c085882a8023))) (q (q (w 0x5448b8010802f 0xc0ae84ef000e 0x34542a88342800f 0x37405c812b1546) (w 0x1adc000833516c2 0x130a008c02d1962 0x2f6c3ce8bf3033e 0x1b2c0bf874f030e)) (q (w 0x5dc0e8805b1b4e 0x1644b381bb0126 0x37042c0871b0022 0xcd45b0815d1962) (w 0x226c277802d0002 0x1adc00180071126 0x2d4c3438d9a8033 0x9e43e5874b0cca)))))) (q (q (q (q (q (w 0x30145228b6101ba 0x419a832b06fe 0x64450401d805a 0x2a1c4794007800e) (w 0x5fc4988d4311ca 0x14ac55340198006 0x51451880f105e2 0x1c8411a804300a2)) (q (w 0x39443a78d73060e 0xc146f1868d127e 0x235c47988e10ab2 0x640398b6111da) (w 0xc00381e102ba 0x660168001066a 0x64004801511c9 0xc00381e102ba))) (q (q (w 0x2cc0054007805a 0x23b403781f90316 0x419a800311e6 0x1a40c6400b805a) (w 0xac1ce81f905a6 0xe9c1ab82310236 0x2ea438d8379070e 0xb419a86b70b12)) (q (w 0x2d8400088f300ca 0xc00587e90596 0x209c51a83fe802b 0x231c00587e9002a) (w 0x13bc00385c30216 0x2e00188090222 0x346c1bc8e530fd1 0xa42c48ba906ae)))) (q (q (q (w 0x5dc4dc88c700b6 0x2d84277800b11d2 0x1c47988ed061e 0x419a80031012) (w 0x17446b400b805a 0xc0ae80070016 0x2c61d88f28017 0x982005c00311ce)) (q (w 0x132451482d900a6 0x11740094015815a 0x30400d40198956 0x163404c809505b2) (w 0x29ba00fca3502a2 0x168c1ef85c91a66 0x7e00f86a702ae 0xaf406680750035))) (q (q (w 0x7c2648015015a 0x4440018835146a 0x4ac2f88aa2802b 0x96415b897b023e) (w 0x32c45b0819f0872 0xcd42c0871b1ab6 0xb400586b70002 0x2a8c2a881468043)) (q (w 0x794682893f034e 0x54c56d8357119a 0x1c6c0108017008a 0x1f9446a86b70b02) (w 0x40038b61119e 0x42c2e1802d0016 0x1fc400e87f68047 0x1c18785831a36))))) (q (q (q (q (w 0x1c6c008401d8016 0x1c18786b70b02 0x365c21140118016 0x20d4260806f02a6) (w 0x2c00080070fee 0x9c0128010804f 0x5740058023003a 0x17c432b40238006)) (q (w 0xac0958aa30d0e 0x1c6c6ad8cb10236 0x341400585810d6e 0x9e0168001066a) (w 0x5a400b848b003d 0xe9c1ab802706fe 0x250c38d83790aa2 0x235435b8dc10b02))) (q (q (w 0x1c5b088cf0596 0x444005800302ba 0xf2200fc10b0b86 0x9e1d3809f0122) (w 0x3fc48e868716a5 0x419a800b16c2 0x188c0684029805a 0xdac14380291222)) (q (w 0xdc5d8802706ae 0xb40058009000e 0x9e68e8011016e 0x9c2c085830029) (w 0x2c0038023003e 0x235200ac00302ba 0x7e4dc87e50042 0x26e4465805b11a9)))) (q (q (q (w 0x1c1878b61003e 0x4016833516ea 0x1141ab8004803f 0x2c00488351212) (w 0x740088007005a 0x760008b75003e 0x235404987b11b81 0xcd416589b91196)) (q (w 0xb400580090002 0x5f413b8156803f 0x18c1e48099058a 0x369c1ab803d074e) (w 0xb2c48481bb000a 0x2c5ba81110012 0x2dc000802d066a 0x7400f8011000e))) (q (q (w 0x545ba800302ba 0x22440240058002 0x4440b4015800a 0xc0ae80151022) (w 0x24c0694005800a 0xcd400483631876 0xb400580050002 0x17da00ac00302ba)) (q (w 0x2c1f980fd03d6 0x3324488401d8002 0x17c3248c3b1212 0x19f400e8a8f0362) (w 0x28940c9881d135e 0x141b18b510abe 0x540168001066a 0x19ea002c00302ba))))))) (q (q (q (q (q (q (w 0xb2c26783a716e6 0x14005800911ca 0x319400d4015805a 0x1f7407689f5029a) (w 0x84412815f15b6 0xde432d80150fce 0x30ec6e08d5b100e 0x2314317815d1962)) (q (w 0x23940008335061e 0x14003800311be 0x56016800b0012 0x237c472801102b9) (w 0x2c00480050006 0x394c3f34011805a 0x24c1bc802106ae 0x57446d8dc100b6))) (q (q (w 0xc3c5b08011002a 0x237c4728001066a 0xc002800b0012 0x23a2002c007005a) (w 0x188400188c70216 0x401680050c3a 0x122c0958ac0800f 0x1ac43008dfb07da)) (q (w 0xc4988b4b00b2 0x2a5c2df86170c1a 0x196c65885810216 0x188419a80071ab6) (w 0x401680050c3a 0x153400c814e8013 0x2b041ab89df0916 0x1cc00781990236)))) (q (q (q (w 0x185c3068003111e 0x32c46ad8a9709de 0x44435b85810e36 0x30ec4028009002e) (w 0x42c30e8335000e 0xb400080050c42 0x1ac407b86008017 0xde400480170016)) (q (w 0x16046ad832b0cb6 0x1884003860d0006 0x42c54b85bf0c3a 0x34c0028001005a) (w 0xb4002861d0c42 0x26e440640078002 0x1c454861d1876 0x34c0028001005a))) (q (q (w 0xb4002861d0c42 0x1e001815d0002 0x378c6588b43060d 0x242c05382cf04ce) (w 0x226446e88eb1222 0x419a80050c2e 0x26001802d000e 0x4c25984a70cf5)) (q (w 0x2aec0cd80b7055a 0x10c2bb81a30442 0x1c9c233871b0aea 0x192408d81d50082) (w 0x1d1c1bc888105e2 0xb244ef8e51060e 0x1a34404882701be 0x156418286b704ce))))) (q (q (q (q (w 0x238442a8de30a46 0x23b446b88f31126 0x1874310860d16c2 0x1c0008335000a) (w 0x28a005c003005a 0x54400986530996 0x2094403854d02f2 0x3b40ef835713be)) (q (w 0x1d2c03e811b0916 0x1ddc38d8ac1013a 0xb3c5a18b4d1552 0x1a3461d85811ab6) (w 0x56c35b8a7b04ce 0x18743068b61004a 0x419a80050c2e 0x2c004802d000e))) (q (q (w 0x4c25380a0801f 0x18c2bb8abb0336 0x20f41bc82210b5e 0xbc44e980db08ce) (w 0x20d443883bb138a 0x64c72882cf1686 0x378c2ec8d5d12c2 0x228448b885310aa)) (q (w 0x2c00788e50186 0x188430683350012 0x1c00080050c3a 0x26001815d005a) (w 0x1adc663865702b9 0x233c46a84d50896 0x185c31088c7118a 0xb40038001000a)))) (q (q (q (w 0x1564183400b8006 0x99c024815d1962 0x242444b84d51bc6 0x2446d890311d2) (w 0x1c00080050c3a 0x260058003005a 0x238441381531011 0x23ac46b88f30a46)) (q (w 0x1430b8b6111da 0x1c00083350012 0x2092005c003005a 0x47c15b818302a6) (w 0xfb44e6851909b6 0xcac38d865b0c02 0x356c2df86b1100e 0x1adc61d85811962))) (q (q (w 0x18345b088e511ba 0x400480050c2e 0x3e005802d000e 0x67c28983ed12fd) (w 0x54c41a8d4317b6 0x20fc4ef891113ee 0x17640c980fb0776 0x3c26a85591aba)) (q (w 0x187431083350016 0xb400080050c2e 0xc0ae80090006 0x242401f815c8017) (w 0x2c46d890311d2 0x18740038009061e 0xb40008003000a 0x1a)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h59 h62 h64 h75 h76 h80 h81 h92 h96 h120 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3945,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,Z1791,Z2641⟩,⟨⟨Z179,Z4043,Z179,Z179⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z486 76),Z4141,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1334,Z2166,Z3359⟩,⟨Z727,Z1570,Z2388,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1010 u148 148),(R (R Z1842 u44 44) u164 164),Z2667⟩,⟨⟨Z293,(R Z4064 u127 127),Z293,Z293⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨Z510,(R (R Z1366 u59 59) u155 155),(R Z2218 u75 75),Z3447⟩,⟨Z792,(R u128 (R u96 Z1636 96) 128),Z2426,Z3701⟩⟩,⟨⟨⟨Z88,Z3993,Z88,Z88⟩,(R Z1037 u92 92),Z1867,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z376 u136 136),(R Z4101 u127 127),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 Z1222 96),Z2029,(R u121 Z3150 121)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u21 Z1461 21),(R u101 Z2307 101),Z3503⟩,⟨Z901,Z1725,(R Z2537 u81 81),Z3814⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4024,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1898 101),Z2826⟩,⟨⟨(R u1 Z420 1),Z4119,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1274 121),Z2086,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z671,(R u62 Z1518 62),(R u62 Z2346 62),Z3598⟩,⟨(R Z933 u81 81),Z1756,Z2591,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3951,(R u1 Z10 1),(R u1 Z10 1)⟩,Z979,Z1800,Z2645⟩,⟨⟨(R u76 Z185 76),(R Z4049 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1130 21),Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z492,(R Z4147 u127 127),Z492,Z492⟩,(R Z1338 u92 92),Z2170,Z3412⟩,⟨Z736,(R Z1574 u32 32),Z2392,Z3647⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3972 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1014 u148 148),Z1847,(R u120 Z2679 120)⟩,⟨⟨Z331,Z4082,Z331,Z331⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z2981 121)⟩,⟨Z529,(R (R Z1391 u75 75) u92 92),(R Z2222 u75 75),Z3471⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,Z2439,Z3752⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4001,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1044 21),(R u37 Z1873 37),Z2753⟩,⟨⟨Z386,(R Z4105 u112 112),Z386,Z386⟩,(R u120 (R u96 Z1226 96) 120),(R u120 Z2047 120),(R u62 Z3168 62)⟩,⟨(R Z643 u5 5),(R u85 Z1481 85),(R u101 Z2317 101),Z3519⟩,⟨Z908,Z1729,Z2551,Z3820⟩⟩,⟨⟨⟨Z151,Z4028,Z151,Z151⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z449 65),Z4125,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1293,(R u121 Z2102 121),Z3318⟩,⟨Z683,(R u96 Z1527 96),Z2351,Z3604⟩,⟨Z942,Z1761,Z2600,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z985 u81 81),Z1813,Z2650⟩,⟨⟨(R Z270 u5 5),Z4054,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z498 76),(R Z4153 u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1344,Z2188,Z3420⟩,⟨Z765,(R u96 Z1580 96),Z2399,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,Z1852,(R u120 Z2686 120)⟩,⟨⟨Z346,(R Z4086 u112 112),Z346,Z346⟩,Z1194,(R u101 Z1999 101),(R u121 Z3040 121)⟩,⟨(R Z533 u12 12),Z1398,(R u76 Z2264 76),Z3488⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),(R (R Z2457 u44 44) u176 176),Z3757⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4011 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56)⟩,⟨⟨(R Z404 u80 80),Z4109,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1242 57),(R Z2059 u112 112),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z648,(R u85 Z1490 85),(R u62 Z2332 62),Z3525⟩,⟨Z924,Z1737,(R (R Z2562 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4034,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z466,(R Z4130 u124 124),Z466,Z466⟩,Z1305,Z2126,Z3323⟩,⟨Z705,(R u96 Z1538 96),(R (R Z2378 u112 112) u126 126),Z3610⟩,⟨Z946,Z1771,Z2613,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z993,Z1819,Z2657⟩,⟨⟨Z287,Z4058,Z287,Z287⟩,(R Z1154 u151 151),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨Z502,(R Z4161 u127 127),Z502,Z502⟩,Z1358,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3428⟩,⟨(R Z774 u80 80),(R u96 Z1587 96),Z2404,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1027,Z1859,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z370,Z4093,Z370,Z370⟩,(R u96 Z1216 96),Z2016,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R u21 Z1449 21),(R u37 Z2287 37),Z3495⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),Z2488,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z411 1),(R Z4115 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R u57 Z2074 57),Z3226⟩,⟨Z657,Z1506,(R u62 Z2341 62),Z3548⟩,⟨Z928,Z1752,Z2583,Z3896⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4039,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z478,(R Z4135 u112 112),Z478,Z478⟩,(R (R Z1313 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3328⟩,⟨(R Z720 u80 80),Z1553,Z2383,Z3632⟩,⟨Z959,Z1782,(R (R Z2619 u59 59) u179 179),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3948,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,Z1796,Z2642⟩,⟨⟨(R u76 Z181 76),Z4044,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z488 76),Z4142,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1335 u92 92),Z2167,Z3372⟩,⟨Z730,Z1571,Z2389,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3969,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1011 u148 148),(R (R Z1843 u44 44) u164 164),(R u120 Z2674 120)⟩,⟨⟨(R Z296 u69 69),Z4079,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨Z524,(R (R Z1388 u75 75) u92 92),(R Z2219 u75 75),Z3449⟩,⟨(R (R Z798 u12 12) u32 32),(R u128 (R u96 Z1641 96) 128),(R (R Z2429 u112 112) u127 127),Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3995,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1039 u92 92),Z1868,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z377 u136 136),(R Z4102 u127 127),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 (R u96 Z1223 96) 120),(R Z2034 u56 56),(R (R Z3155 u126 126) u127 127)⟩,⟨Z621,(R u21 Z1462 21),(R u101 Z2311 101),Z3505⟩,⟨Z903,Z1726,Z2541,Z3816⟩⟩,⟨⟨⟨Z141,(R Z4025 u112 112),Z141,Z141⟩,Z1076,(R u101 Z1901 101),(R Z2827 u56 56)⟩,⟨⟨(R u65 Z437 65),(R Z4121 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z674,(R u62 Z1519 62),Z2347,Z3599⟩,⟨(R Z934 u81 81),Z1757,Z2592,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3952 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,Z980,Z1801,Z2646⟩,⟨⟨Z186,Z4051,Z186,Z186⟩,(R u21 Z1131 21),Z1958,(R u121 Z2930 121)⟩,⟨⟨Z495,Z4148,Z495,Z495⟩,Z1339,Z2181,Z3415⟩,⟨Z743,(R Z1576 u32 32),Z2394,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1015 u148 148),Z1848,(R u120 Z2680 120)⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,Z1180,(R u101 Z1996 101),(R u121 Z2982 121)⟩,⟨Z530,(R (R Z1392 u75 75) u92 92),Z2251,Z3472⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),Z2444,Z3754⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1045 21),(R u37 Z1875 37),(R u62 Z2770 62)⟩,⟨⟨(R Z400 u80 80),Z4106,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u120 (R u96 Z1228 96) 120),(R u120 Z2049 120),(R u62 Z3178 62)⟩,⟨(R Z644 u5 5),(R u85 Z1482 85),(R u101 Z2322 101),Z3521⟩,⟨Z920,Z1732,Z2553,Z3821⟩⟩,⟨⟨⟨Z154,Z4029,Z154,Z154⟩,(R u21 Z1081 21),(R u37 Z1907 37),(R u120 Z2839 120)⟩,⟨⟨(R Z455 u75 75),Z4126,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1294,(R u121 Z2106 121),Z3319⟩,⟨Z688,(R u96 Z1529 96),Z2362,Z3606⟩,⟨Z943,Z1763,Z2606,(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z988 u81 81),Z1814,Z2651⟩,⟨⟨(R Z272 u5 5),Z4055,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z499 76),(R Z4156 u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1352,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3422⟩,⟨(R (R Z771 u75 75) u80 80),(R u96 Z1582 96),Z2400,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,Z1853,Z2689⟩,⟨⟨(R Z349 u69 69),Z4088,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1206 u32 32) u56 56),(R u101 Z2000 101),(R u121 Z3041 121)⟩,⟨(R Z534 u12 12),Z1403,(R (R Z2270 u112 112) u124 124),Z3489⟩,⟨Z894,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4015 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u120 Z2791 120)⟩,⟨⟨(R Z405 u80 80),(R Z4111 u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1245 57),Z2064,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z650,(R u85 Z1493 85),(R u62 Z2335 62),Z3545⟩,⟨Z925,Z1749,(R (R Z2563 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4036,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1103 85),(R u37 Z1912 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z469,(R Z4132 u127 127),Z469,Z469⟩,(R (R Z1310 u58 58) u154 154),Z2135,Z3325⟩,⟨Z714,(R u96 Z1540 96),(R (R Z2379 u112 112) u126 126),Z3611⟩,⟨Z954,Z1773,(R (R Z2615 u59 59) u179 179),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3963,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z995,Z1822,Z2661⟩,⟨⟨Z288,Z4059,Z288,Z288⟩,(R u85 Z1156 85),(R u37 Z1973 37),(R u121 Z2938 121)⟩,⟨⟨Z503,(R (R Z4166 u124 124) u127 127),Z503,Z503⟩,(R (R Z1363 u59 59) u155 155),Z2198,Z3430⟩,⟨(R (R Z775 u75 75) u80 80),Z1591,Z2406,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3985,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1028,Z1864,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z373,Z4094,Z373,Z373⟩,(R u120 (R u96 Z1217 96) 120),Z2020,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R u21 Z1452 21),(R u37 Z2290 37),Z3496⟩,⟨Z898,Z1712,(R u57 Z2490 57),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u101 Z1894 101),Z2806⟩,⟨⟨(R u1 Z414 1),Z4116,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1265 121),(R u57 Z2076 57),Z3227⟩,⟨(R Z668 u69 69),(R u62 Z1507 62),Z2342,Z3550⟩,⟨Z929,Z1753,Z2588,Z3897⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4040,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R u120 Z2908 120)⟩,⟨⟨Z479,(R Z4136 u112 112),Z479,Z479⟩,(R (R Z1314 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3351⟩,⟨(R Z721 u80 80),Z1565,Z2385,Z3633⟩,⟨Z962,Z1785,Z2630,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3949,(R u1 Z6 1),(R u1 Z6 1)⟩,Z971,Z1797,Z2643⟩,⟨⟨(R u76 Z182 76),Z4045,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1128,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z489 76),Z4143,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1336 u92 92),Z2168,Z3375⟩,⟨Z731,Z1572,Z2390,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3970,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1012 u148 148),(R (R Z1844 u44 44) u164 164),Z2676⟩,⟨⟨(R Z298 u69 69),Z4080,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R u121 Z2945 121)⟩,⟨Z525,(R Z1389 u92 92),(R Z2220 u75 75),Z3469⟩,⟨(R (R Z800 u12 12) u32 32),(R u128 (R u96 Z1647 96) 128),(R (R Z2432 u112 112) u127 127),Z3704⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3997,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1040 u92 92),Z1869,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z383,Z4103,Z383,Z383⟩,(R u120 Z1224 120),(R Z2035 u56 56),(R u62 Z3166 62)⟩,⟨(R Z639 u5 5),(R Z1470 u157 157),(R u101 Z2313 101),Z3506⟩,⟨Z904,Z1727,Z2547,Z3817⟩⟩,⟨⟨⟨Z147,Z4026,Z147,Z147⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z440 65),(R Z4123 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z677,(R u62 Z1520 62),(R u62 Z2348 62),Z3601⟩,⟨Z936,Z1758,Z2593,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,Z1808,Z2647⟩,⟨⟨(R u76 Z187 76),Z4052,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z496 76),Z4149,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1340 u92 92),Z2183,Z3417⟩,⟨Z744,(R Z1577 u32 32),Z2395,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,Z1850,Z2683⟩,⟨⟨Z335,Z4084,Z335,Z335⟩,Z1182,(R u101 Z1997 101),(R (R Z2998 u124 124) u126 126)⟩,⟨Z531,(R Z1393 u75 75),(R u76 Z2253 76),Z3473⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),Z2450,Z3755⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1046 21),(R u37 Z1879 37),(R u62 Z2771 62)⟩,⟨⟨(R Z401 u80 80),Z4107,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1235,(R u120 Z2053 120),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z645,(R u85 Z1487 85),Z2329,Z3522⟩,⟨Z922,Z1734,Z2554,Z3823⟩⟩,⟨⟨⟨Z157,(R Z4031 u124 124),Z157,Z157⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R Z2858 u127 127)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1296,(R u121 Z2109 121),Z3321⟩,⟨(R Z695 u142 142),Z1532,Z2373,Z3608⟩,⟨Z944,Z1765,Z2607,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,Z1817,Z2655⟩,⟨⟨Z284,(R Z4056 u112 112),Z284,Z284⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z500 76),(R Z4157 u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1353,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3424⟩,⟨(R (R Z772 u75 75) u80 80),(R u96 Z1584 96),Z2401,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1022,Z1856,(R u120 Z2692 120)⟩,⟨⟨(R Z352 u69 69),Z4090,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1213 96),Z2009,Z3105⟩,⟨(R u76 Z606 76),Z1409,Z2276,Z3491⟩,⟨Z895,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4017,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u120 Z2792 120)⟩,⟨⟨Z406,(R Z4113 u127 127),Z406,Z406⟩,(R u57 Z1248 57),(R u57 Z2067 57),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z651,Z1496,(R u62 Z2339 62),Z3546⟩,⟨Z926,Z1750,(R (R Z2565 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4037,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z476,(R Z4133 u112 112),Z476,Z476⟩,(R (R Z1311 u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3326⟩,⟨(R Z718 u80 80),Z1543,(R (R Z2381 u112 112) u126 126),Z3612⟩,⟨Z956,Z1774,(R (R Z2616 u59 59) u179 179),(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,Z1001,Z1831,Z2662⟩,⟨⟨Z290,Z4060,Z290,Z290⟩,(R u85 Z1157 85),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨Z504,(R (R Z1364 u59 59) u155 155),Z2201,Z3441⟩,⟨Z781,Z1596,Z2408,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1031,Z1865,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z374 u136 136),(R Z4097 u124 124),(R Z374 u136 136),(R Z374 u136 136)⟩,(R u120 Z1218 120),Z2022,(R u57 Z3117 57)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R u21 Z1455 21),(R Z2299 u173 173),Z3500⟩,⟨Z899,Z1723,Z2511,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4022,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),(R u101 Z1895 101),Z2823⟩,⟨⟨(R u1 Z415 1),Z4117,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1268 121),(R u57 Z2080 57),Z3231⟩,⟨(R Z669 u69 69),(R u62 Z1510 62),(R u62 Z2343 62),Z3560⟩,⟨(R Z930 u81 81),Z1754,Z2589,Z3900⟩⟩,⟨⟨⟨Z177,(R Z4041 u112 112),Z177,Z177⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨(R Z480 u12 12),(R (R Z4138 u112 112) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1319,Z2164,Z3352⟩,⟨(R Z723 u80 80),Z1566,Z2386,Z3635⟩,⟨Z967,Z1787,Z2639,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3950,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,Z1799,Z2644⟩,⟨⟨(R u76 Z184 76),(R Z4047 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1129,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z491,(R Z4145 u124 124),Z491,Z491⟩,(R Z1337 u92 92),Z2169,Z3380⟩,⟨Z734,Z1573,Z2391,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1013 u148 148),Z1845,Z2677⟩,⟨⟨Z300,Z4081,Z300,Z300⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R u121 Z2980 121)⟩,⟨Z528,(R (R Z1390 u75 75) u92 92),(R Z2221 u75 75),Z3470⟩,⟨(R (R Z803 u12 12) u32 32),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2437,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3999 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1041 u92 92),Z1870,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z385,Z4104,Z385,Z385⟩,(R u96 Z1225 96),(R u120 Z2043 120),(R u62 Z3167 62)⟩,⟨(R Z640 u5 5),(R u85 Z1475 85),(R u101 Z2316 101),Z3517⟩,⟨Z906,Z1728,Z2548,Z3818⟩⟩,⟨⟨⟨Z148,Z4027,Z148,Z148⟩,(R u21 Z1078 21),Z1905,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z441 65),(R Z4124 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u121 Z2100 121),Z3317⟩,⟨Z678,(R Z1521 u32 32),(R u62 Z2349 62),Z3603⟩,⟨Z941,Z1760,Z2594,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u81 81),Z1811,Z2649⟩,⟨⟨Z190,Z4053,Z190,Z190⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z497 76),(R Z4151 u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1341,Z2185,Z3418⟩,⟨(R Z745 u143 143),(R Z1578 u32 32),Z2398,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1018,Z1851,(R u120 Z2685 120)⟩,⟨⟨Z343,(R Z4085 u112 112),Z343,Z343⟩,Z1188,(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨Z532,Z1396,(R u76 Z2258 76),Z3475⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1049 21),(R u37 Z1885 37),(R u62 Z2773 62)⟩,⟨⟨(R Z403 u80 80),Z4108,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1239 57),(R u120 Z2056 120),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z647,(R u85 Z1488 85),Z2330,Z3524⟩,⟨Z923,Z1735,Z2560,Z3824⟩⟩,⟨⟨⟨Z160,(R Z4033 u127 127),Z160,Z160⟩,(R u21 Z1084 21),(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨⟨Z465,Z4128,Z465,Z465⟩,Z1300,Z2117,Z3322⟩,⟨Z703,(R u96 Z1537 96),(R (R Z2376 u112 112) u126 126),Z3609⟩,⟨Z945,Z1770,Z2610,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3960 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,Z1818,Z2656⟩,⟨⟨Z285,Z4057,Z285,Z285⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z501 76),(R Z4160 u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1355,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3427⟩,⟨(R (R Z773 u75 75) u80 80),(R u96 Z1585 96),Z2402,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1025,Z1857,Z2700⟩,⟨⟨Z353,Z4092,Z353,Z353⟩,(R u120 Z1215 120),Z2011,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),Z1447,(R u37 Z2278 37),Z3493⟩,⟨Z896,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4018,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),(R u57 Z2070 57),Z3225⟩,⟨Z656,Z1500,Z2340,Z3547⟩,⟨Z927,Z1751,(R (R Z2567 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨Z174,Z4038,Z174,Z174⟩,(R u85 Z1105 85),(R u37 Z1915 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z477,(R Z4134 u112 112),Z477,Z477⟩,(R (R Z1312 u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3327⟩,⟨(R Z719 u80 80),(R Z1551 u126 126),Z2382,Z3613⟩,⟨Z957,Z1775,(R (R Z2618 u59 59) u179 179),(R Z3917 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3965,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1005,(R (R Z1839 u44 44) u164 164),Z2663⟩,⟨⟨Z291,(R Z4062 u124 124),Z291,Z291⟩,(R u85 Z1166 85),(R Z1983 u167 167),(R u121 Z2942 121)⟩,⟨Z505,(R (R Z1365 u59 59) u155 155),Z2217,Z3446⟩,⟨Z786,(R Z1605 u127 127),Z2421,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1036 u92 92),Z1866,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z375 u136 136),(R Z4098 u124 124),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u96 Z1219 96),Z2026,(R u57 Z3118 57)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R u21 Z1458 21),(R u101 Z2304 101),Z3501⟩,⟨Z900,Z1724,(R u121 Z2516 121),Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1896 101),Z2824⟩,⟨⟨(R u1 Z417 1),Z4118,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),(R u57 Z2083 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z670 u69 69),Z1517,(R u62 Z2345 62),Z3561⟩,⟨(R Z932 u81 81),Z1755,Z2590,Z3901⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4042,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨(R Z481 u12 12),(R (R Z4140 u112 112) u127 127),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1322,Z2165,Z3355⟩,⟨Z724,Z1569,Z2387,Z3639⟩,⟨Z968,Z1788,Z2640,Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
