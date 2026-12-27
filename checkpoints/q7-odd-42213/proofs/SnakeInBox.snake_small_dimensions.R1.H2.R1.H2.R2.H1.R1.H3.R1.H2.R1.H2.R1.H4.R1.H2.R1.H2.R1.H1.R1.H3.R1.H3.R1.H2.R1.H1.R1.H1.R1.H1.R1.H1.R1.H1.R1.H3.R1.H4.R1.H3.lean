import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2608124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1966192) (lf 57349) (lf 57349)) (lf 4228243495) (lf 53331750395977) (lf 62129789829168)) (node (lf 92919001391241) (lf 30239925518358) (lf 123709622509769) (lf 2089087)) (node (lf 47832446984211) (lf 8523341883) (lf 139103322218653) (lf 3309861)) (node (lf 29140078370853) (lf 40136939708425) (lf 60480052543558) (lf 3260781))) (node (node (node (lf 11074084997) (lf 109963242962996) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 123709085556937) (lf 2056419)) (node (lf 113261375774854) (lf 100067639099544) (lf 6376104027) (lf 141304359002353)) (node (lf 2214797335) (lf 4161241136) (lf 12913153249393756520526) (lf 3244337)) (node (lf 56627600613383) (lf 1794255) (lf 1974441) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 117661166649416) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 14698586323) (lf 2105593)) (node (lf 679955) (lf 12550824091) (lf 53332555817045) (lf 3260675)) (node (lf 119859250954395) (lf 13490495621) (lf 53332555735073) (lf 3260743)) (node (lf 22542605918217) (lf 14832738501) (lf 16980484301) (lf 98966247473176))) (node (node (node (lf 40133852274697) (lf 138552827412566) (lf 40133852274697) (lf 40133852274697)) (lf 1482805) (lf 51682885648454) (lf 2072701)) (node (lf 3556974597) (lf 68723570745373) (lf 105180088500219139439820828) (lf 3227927)) (node (lf 2214830105) (lf 12027736550504854511622) (lf 9445746397716005126304) (lf 3277149)) (node (lf 3288702989) (lf 4058707078566841466894) (lf 13503584176538181550126) (lf 116558702215196)))) (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 62128917192777) (lf 9445818464107209818288)) (node (lf 7379454317793297612932) (lf 105015642742935) (lf 136903762043033) (lf 69827176546366)) (node (lf 10256777044238822162438) (lf 69823216705591) (lf 139103053652125) (lf 3227943)) (node (lf 1315079681447600132) (lf 360328107062231048) (lf 16040911047) (lf 3211631))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 62125695688745) (lf 132506252353737) (lf 1859763)) (node (lf 88520417992841) (lf 4228358203) (lf 8255168603) (lf 141304224751841)) (node (lf 17593863946248) (lf 1613893) (lf 140202833862875) (lf 3326269)) (node (lf 10846928735012546469894) (lf 6241787981) (lf 16711753897) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 138551887888456) (lf 11208417415) (lf 11208417415)) (lf 1080961229026328744) (lf 14698569875) (lf 8389615675)) (node (lf 14161207443) (lf 4094124061) (lf 51133398294557) (lf 3350935)) (node (lf 4093911069) (lf 954875284611965060) (lf 53332622835744) (lf 3195211)) (node (lf 26391030841352) (lf 14832738445) (lf 1135039063399170220) (lf 117657945423896))) (node (node (node (lf 79791760533807327459983364) (lf 136354475212896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094074917) (lf 119311441649815) (lf 68727664902204)) (node (lf 5704491013) (lf 139100906021021) (lf 105181121531399715324264476) (lf 3195163)) (node (lf 6509830173) (lf 127008023060679) (lf 23757373539) (lf 3277151)) (node (lf 7315365933) (lf 14966972615) (lf 132507191861423) (lf 131951865233436)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 11879702671) (lf 101553901283135817486237712) (lf 811091)) (node (lf 95118293082253) (lf 16711606453) (lf 119311307448473) (lf 140203773386943)) (node (lf 118207768879239) (lf 140200551833775) (lf 1826911) (lf 3162411)) (node (lf 12148056197) (lf 14027399367) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 62125695672361) (lf 1728595) (lf 16712130775)) (node (lf 7674566190327676371080) (lf 4228341787) (lf 16846135515) (lf 1157564758855909600)) (node (lf 14563942553) (lf 46734412128261) (lf 140202699612375) (lf 3350935)) (node (lf 100617059360903) (lf 5167947789) (lf 68727060930605) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 990910679573217476) (lf 13946306041455445753914)) (node (lf 3556974611) (lf 4094074925) (lf 53332555767837) (lf 3293449)) (node (lf 103914654638235) (lf 43435608825863) (lf 141302345474265) (lf 3342667)) (node (lf 163831125229612) (lf 5436465223) (lf 62129856897071) (lf 136349643374616))) (node (node (node (lf 92918464454791) (lf 138553901154406) (lf 92918464454791) (lf 92918464454791)) (lf 103366241173668) (lf 9076798002144061571222) (lf 139105067180253)) (node (lf 10182981046451145162756) (lf 139100905906333) (lf 139103053766869) (lf 3244321)) (node (lf 10625756950164750401552) (lf 118211393151111) (lf 1613989) (lf 3162467)) (node (lf 11611185293) (lf 14966972559) (lf 140203773255855) (lf 1376296)))) (node (node (node (node (lf 303109) (lf 136350717116456) (lf 303109) (lf 303109)) (lf 16040452263) (lf 114912858284177) (lf 2056439)) (node (lf 918828892453707908) (lf 12148088985) (lf 9150593986187843240136) (lf 9445881521099197104318)) (node (lf 819738705199775878) (lf 4228358177) (lf 69825498701911) (lf 3309867)) (node (lf 25841275035655) (lf 745551) (lf 1892521) (lf 3195259))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 7583703081) (lf 6107619411) (lf 16577781975)) (node (lf 7674638256168252833928) (lf 12685107355) (lf 14967070875) (lf 3195139)) (node (lf 1270064576834265106) (lf 13758963909) (lf 1843297) (lf 3342661)) (node (lf 819750800968704134) (lf 14027432133) (lf 16980517101) (lf 139647641436176))) (node (node (node (lf 13745036271621) (lf 139652204838996) (lf 13745036271621) (lf 13745036271621)) (lf 12282405043) (lf 120960776315076) (lf 17114816731)) (node (lf 5704687635) (lf 8389107757) (lf 68725718556749) (lf 3277077)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 141302345441489) (lf 3277139)) (node (lf 12483674284) (lf 7449731143) (lf 69826438291503) (lf 92369446043676))) (node (node (node (lf 84122371432581) (lf 139654083887216) (lf 84122371432581) (lf 84122371432581)) (lf 30239992635415) (lf 123709622509781) (lf 1153060609606910140)) (node (lf 47830433718291) (lf 1135011022429847708) (lf 139103322218709) (lf 3178789)) (node (lf 123705863905425) (lf 1035945575462789254) (lf 61029808365639) (lf 3342691)) (node (lf 1433647) (lf 53331750412361) (lf 62129856946257) (lf 1736788))))) (node (node (node (node (node (lf 155653) (lf 2031736) (lf 155653) (lf 155653)) (lf 3154436111) (lf 62127843418185) (lf 508967238280806448)) (node (lf 110511187435657) (lf 34088551759894) (lf 136904298930391) (lf 69827243532351)) (node (lf 47832446984199) (lf 4228309039) (lf 139103053717709) (lf 3326245)) (node (lf 29139809902597) (lf 44535120453641) (lf 60480052543526) (lf 3309933))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 114912724066449) (lf 2056403)) (node (lf 26940249612297) (lf 136351657132200) (lf 6241869907) (lf 141304359002337)) (node (lf 1677910025) (lf 4161241120) (lf 12913288357932669026382) (lf 3309873)) (node (lf 56628540203047) (lf 14631420108) (lf 2040009) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 123158724870216) (lf 10134610055) (lf 10134610055)) (lf 132503030849681) (lf 14295916691) (lf 2056315)) (node (lf 3422740499) (lf 16845856923) (lf 68725987057755) (lf 3293443)) (node (lf 119859250946194) (lf 14295867589) (lf 53332622934096) (lf 3293511)) (node (lf 26940786647049) (lf 15906480325) (lf 16980484269) (lf 100065759117336))) (node (node (node (lf 40134926016521) (lf 139652339056726) (lf 40134926016521) (lf 40134926016521)) (lf 33538661834789) (lf 51682885648406) (lf 68727731888189)) (node (lf 5704458245) (lf 95509714816837451367415836) (lf 105181121531399715726983196) (lf 3277079)) (node (lf 53328528777241) (lf 118211393167559) (lf 9445746397715736690848) (lf 3342685)) (node (lf 7315267629) (lf 14027448519) (lf 140203907735783) (lf 117658213859356)))) (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (lf 4058562945784431820814) (lf 53331750363153) (lf 1007715)) (node (lf 7379454317793767399558) (lf 9076653868811560468630) (lf 123709622493385) (lf 69827176415294)) (node (lf 100615582834835) (lf 69823216672815) (lf 8265136760400524181660) (lf 3260711)) (node (lf 12148088997) (lf 40136872591368) (lf 16040911015) (lf 3244399))) (node (node (node (lf 882795696314450053) (lf 139650057355316) (lf 882795696314450053) (lf 882795696314450053)) (lf 7583703087) (lf 123709085524113) (lf 1728691)) (node (lf 114910844559501) (lf 4094124083) (lf 6376087579) (lf 141304224686305)) (node (lf 10805780631) (lf 46734412161093) (lf 123710025162959) (lf 3211583)) (node (lf 10847144907794660253702) (lf 7315529805) (lf 1117024664419893416) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 139651399532616) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 1744981) (lf 8523833435)) (node (lf 14161240211) (lf 8389107771) (lf 68725718605853) (lf 3178761)) (node (lf 6241394717) (lf 1630279) (lf 53332488618016) (lf 3244363)) (node (lf 26391030824968) (lf 15906480269) (lf 1957999) (lf 123155503644696))) (node (node (node (lf 79791760605864921497911300) (lf 138553498501216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32988906012708) (lf 118211661586583) (lf 68727664771132)) (node (lf 5704687645) (lf 103915996946589) (lf 123709890978005) (lf 3244315)) (node (lf 2214797329) (lf 118210990497927) (lf 1892579) (lf 3293535)) (node (lf 11879686309) (lf 16040714439) (lf 140203773452495) (lf 136349911810076)))) (node (node (node (node (lf 73733) (lf 123156577386536) (lf 73733) (lf 73733)) (lf 16040468655) (lf 101553901350691461298487312) (lf 811059)) (node (lf 112710479126669) (lf 12282306713) (lf 136903762026649) (lf 9445881521099734106334)) (node (lf 118209782161559) (lf 105015844192430) (lf 53332690034775) (lf 3195179)) (node (lf 810742502202318980) (lf 7969930299079227113608) (lf 1974503) (lf 3342703))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 3288702993) (lf 5839167571) (lf 17114783975)) (node (lf 7674638247921714299016) (lf 8254906427) (lf 14832853147) (lf 1157563659344281824)) (node (lf 972865490711134344) (lf 1459208065542299652) (lf 140202699579599) (lf 3178821)) (node (lf 127005875364007) (lf 7315628109) (lf 62129722466349) (lf 123154966773776))) (node (node (node (lf 22541666164743) (lf 131955623329876) (lf 22541666164743) (lf 22541666164743)) (lf 3959873587) (lf 120960776315090) (lf 17114833147)) (node (lf 5704458259) (lf 4094074909) (lf 68725987057741) (lf 3326217)) (node (lf 846764701413228684) (lf 56630687899719) (lf 123709890961569) (lf 3178833)) (node (lf 1433773) (lf 6376005711) (lf 69826572574799) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 139653412798566) (lf 92919001325703) (lf 92919001325703)) (lf 1499191) (lf 9076770979996205891734) (lf 139105067180221)) (node (lf 10182981059645553131524) (lf 851282596235411612) (lf 121510733455517) (lf 3277089)) (node (lf 88521223381137) (lf 127007486173319) (lf 15906414757) (lf 3195235)) (node (lf 12684992653) (lf 16040714383) (lf 1080995317645164718) (lf 1474612)))) (node (node (node (node (lf 565253) (lf 138549740404776) (lf 565253) (lf 565253)) (lf 12819226767) (lf 132506252353743) (lf 2023651)) (node (lf 96216999387271) (lf 16711590057) (lf 9150593986187843141784) (lf 9445881518900173848766)) (node (lf 963853893275631750) (lf 4228259873) (lf 69825498701903) (lf 3326251)) (node (lf 56628003282983) (lf 181425459019852) (lf 15503794345) (lf 3219847))) (node (node (node (lf 9597689991) (lf 138550679928886) (lf 9597689991) (lf 9597689991)) (lf 62125695639569) (lf 5839151123) (lf 16577781943)) (node (lf 1204243) (lf 16845873339) (lf 16846119067) (lf 3219847)) (node (lf 102814874558611) (lf 112713432342661) (lf 53332690051153) (lf 3162439)) (node (lf 1035923583082487942) (lf 14832771277) (lf 16175177901) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 123159664394326) (lf 40133852209157) (lf 40133852209157)) (lf 12550840499) (lf 1761367) (lf 17114816699)) (node (lf 1946361861) (lf 8389107741) (lf 51132995575837) (lf 3293461)) (node (lf 990895282651873420) (lf 56630687883271) (lf 9445746397716005191888) (lf 3178845)) (node (lf 1417261) (lf 5302181903) (lf 13503584177088541540430) (lf 98966515908636))) (node (node (node (lf 110510650499205) (lf 139654620758136) (lf 110510650499205) (lf 110510650499205)) (lf 34638307581975) (lf 119311441764553) (lf 1153060609606779068)) (node (lf 30238247673863) (lf 1135011022027194524) (lf 123709890928797) (lf 3195173)) (node (lf 123156108116120) (lf 1035945575865442438) (lf 61029808365607) (lf 3178861)) (node (lf 3288719399) (lf 62127843434569) (lf 62129856946225) (lf 1753174))))) (node (node (node (node (node (lf 155655) (lf 2064508) (lf 155655) (lf 155655)) (lf 7449468967) (lf 62128917192781) (lf 62129789599792)) (node (lf 110512261243017) (lf 12819292311) (lf 123709622509721) (lf 69826438225983)) (node (lf 10256632912558071889926) (lf 8523341879) (lf 121510330736797) (lf 3162407)) (node (lf 29140078338053) (lf 44535120437257) (lf 56631426072614) (lf 3342701))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 3288719401) (lf 132506252353741) (lf 2056371)) (node (lf 44533509398537) (lf 136351657033880) (lf 8255152219) (lf 141304358969569)) (node (lf 18143619768329) (lf 4161142816) (lf 12913288357382577635406) (lf 3309875)) (node (lf 56628003266567) (lf 1679437) (lf 2039977) (lf 1179664))) (node (node (node (lf 11208351879) (lf 126457259802696) (lf 11208351879) (lf 11208351879)) (lf 97318390276241) (lf 14698602707) (lf 8523849851)) (node (lf 10403111059) (lf 1548349) (lf 53332555816989) (lf 3318163)) (node (lf 1286173) (lf 13758931077) (lf 436900847076114464) (lf 3342663)) (node (lf 26391030841380) (lf 13758931085) (lf 15906480301) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 4094074931) (lf 47834259308566) (lf 68726792364093)) (node (lf 5704687641) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3293463)) (node (lf 2214830097) (lf 127007486189767) (lf 9445746396616225063072) (lf 3211615)) (node (lf 4094009381) (lf 14966989007) (lf 140203907735759) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 109962437656616) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 62127843385361) (lf 1007699)) (node (lf 7379454317793767399556) (lf 12282405033) (lf 136904298930389) (lf 69826371108926)) (node (lf 118207768879251) (lf 11732696719070832541742) (lf 9298167940976811278492) (lf 3309863)) (node (lf 12148121765) (lf 43985364631560) (lf 15503777959) (lf 3260783))) (node (node (node (lf 1105927) (lf 109963377180726) (lf 1105927) (lf 1105927)) (lf 3288703017) (lf 132506252353681) (lf 1126035161941164210)) (node (lf 97317584773257) (lf 8254890043) (lf 4501428942933745877018) (lf 141303956250849)) (node (lf 10268893321) (lf 42336097181701) (lf 140202833862871) (lf 3277119)) (node (lf 10847144912193109417990) (lf 6241755205) (lf 1941613) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 117661971955796) (lf 13356032135) (lf 13356032135)) (lf 3691421747) (lf 6241820741) (lf 8523833403)) (node (lf 945853788618670227) (lf 68723570860085) (lf 53332555767885) (lf 3211529)) (node (lf 6241624093) (lf 47834058006599) (lf 141302345490649) (lf 3260747)) (node (lf 385069) (lf 8707854109071898083468) (lf 69826572574823) (lf 126454038577176))) (node (node (node (lf 79791760605869319544422404) (lf 139653010145376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12685058227) (lf 9076798002144061571270) (lf 563017030879117372)) (node (lf 5704687621) (lf 139100905971885) (lf 139103322218715) (lf 3277083)) (node (lf 6509830169) (lf 127007083520135) (lf 1941701) (lf 3318163)) (node (lf 12685025453) (lf 13893165199) (lf 140203773452463) (lf 138548935098396)))) (node (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 123709085573321) (lf 679987)) (node (lf 112710479093893) (lf 16711606441) (lf 123709622395033) (lf 9445881521099734106302)) (node (lf 118209782145171) (lf 139650796044462) (lf 69825498701915) (lf 3244331)) (node (lf 1368103) (lf 647245) (lf 2040039) (lf 3252619))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 7583703085) (lf 6107603027) (lf 17114783959)) (node (lf 7674638256168252850316) (lf 4501284810151336230938) (lf 14967070931) (lf 3162371)) (node (lf 1270046982634954770) (lf 1459212463857246212) (lf 1008928926708973774) (lf 3227973)) (node (lf 127005338427527) (lf 6241755149) (lf 1639371844329504812) (lf 126453501706256))) (node (node (node (lf 40133852209159) (lf 136353669906516) (lf 40133852209159) (lf 40133852209159)) (lf 3691405331) (lf 118761551708356) (lf 16980599003)) (node (lf 3557007379) (lf 8389107765) (lf 53332555702301) (lf 3178773)) (node (lf 990879889489084556) (lf 47833655336967) (lf 141302345474257) (lf 3211601)) (node (lf 1532077) (lf 7449747535) (lf 69826572574767) (lf 139648178307096))) (node (node (node (lf 110511187370119) (lf 136355548954736) (lf 110511187370119) (lf 110511187370119)) (lf 34638307680295) (lf 9076798002144061472918) (lf 139104127525053)) (node (lf 1237015) (lf 1135011022429913260) (lf 139103053766813) (lf 3293473)) (node (lf 123705863938201) (lf 127008023044231) (lf 129757540286628) (lf 3228003)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 1144046262788145326) (lf 1490998)))) (node (node (node (node (lf 4630814725) (lf 139649252048936) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 123709085573265) (lf 2023635)) (node (lf 113809185431687) (lf 16711590041) (lf 9150593986187708924056) (lf 9408965512754617893054)) (node (lf 963870385950048390) (lf 4094042145) (lf 69825364451415) (lf 3178801)) (node (lf 30239321546759) (lf 1695949) (lf 2040049) (lf 3309947))) (node (node (node (lf 10134560903) (lf 139650191573046) (lf 10134560903) (lf 10134560903)) (lf 7583703057) (lf 12470404365078758055954) (lf 16577650871)) (node (lf 188435) (lf 12819325083) (lf 9224371956933029675162) (lf 3227907)) (node (lf 120407060603027) (lf 14295834821) (lf 53332690051105) (lf 3211591)) (node (lf 1384489) (lf 15906513101) (lf 139104396091597) (lf 1245208))) (node (node (node (lf 40134925950981) (lf 126458199326806) (lf 40134925950981) (lf 40134925950981)) (lf 12148170899) (lf 52232641470535) (lf 16846119099)) (node (lf 3557007385) (lf 68723570810925) (lf 68725718556701) (lf 3326229)) (node (lf 990895282853224588) (lf 12027664488512367419398) (lf 8302034753247350751392) (lf 3195229)) (node (lf 3288703013) (lf 7449862223) (lf 13503521126143398363182) (lf 100066027552796))) (node (node (node (lf 92919001325701) (lf 139654889193596) (lf 92919001325701) (lf 92919001325701)) (lf 34088551858214) (lf 136903762043093) (lf 1139548160517701820)) (node (lf 47830433718279) (lf 1564735) (lf 139103322218701) (lf 3227941)) (node (lf 123156108116112) (lf 1646665) (lf 56631493189671) (lf 3195245)) (node (lf 4228259887) (lf 62128917192783) (lf 62129722499121) (lf 1835104))))) (node (node (node (node (node (lf 141838207991812) (lf 2080894) (lf 141838207991812) (lf 141838207991812)) (lf 4228243471) (lf 53331750395921) (lf 62129655382064)) (node (lf 7379454313395251101828) (lf 12282290327) (lf 119311441666201) (lf 69827176546398)) (node (lf 10256777027746147745798) (lf 8523341871) (lf 139103053717661) (lf 3211559)) (node (lf 1315075283132653572) (lf 43985364631620) (lf 60480052314150) (lf 3162479))) (node (node (node (lf 13221601413) (lf 131953475846196) (lf 13221601413) (lf 13221601413)) (lf 26941189333009) (lf 123709085556881) (lf 1859795)) (node (lf 2951695233922430500872) (lf 136351522816152) (lf 6376087635) (lf 141304358904033)) (node (lf 2214797321) (lf 4026925088) (lf 123710025195735) (lf 3277117)) (node (lf 56628540137479) (lf 5436448837) (lf 1646761) (lf 92368640737296))) (node (node (node (lf 13355835527) (lf 131954818023496) (lf 13355835527) (lf 13355835527)) (lf 132503030833297) (lf 14430134419) (lf 8389615707)) (node (lf 12013723795) (lf 4094124085) (lf 68725718605909) (lf 3326211)) (node (lf 4093878299) (lf 14295801989) (lf 53332622934048) (lf 3162443)) (node (lf 22542538801160) (lf 15906611405) (lf 139104127393965) (lf 116558433779736))) (node (node (node (lf 79790579942186610048679940) (lf 131956428636256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3557187621) (lf 51682885550102) (lf 68727664902236)) (node (lf 3557007365) (lf 139100906021045) (lf 105181121517887267174711324) (lf 3326231)) (node (lf 53328528777233) (lf 113812943986823) (lf 1859683) (lf 3244383)) (node (lf 7315234853) (lf 16040730831) (lf 140203907735727) (lf 126454307012636)))) (node (node (node (node (lf 9798992004) (lf 116559507521576) (lf 9798992004) (lf 9798992004)) (lf 12819243183) (lf 62128917192721) (lf 1007667)) (node (lf 86321394720901) (lf 12282405017) (lf 123709622493337) (lf 140204578824415)) (node (lf 100615582834823) (lf 140200551866551) (lf 9298154428528259072156) (lf 3326247)) (node (lf 11611185285) (lf 43985364615176) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (lf 26941055115281) (lf 8855378520966094717072) (lf 17114800375)) (node (lf 6493974569610265067656) (lf 4228341811) (lf 14967087323) (lf 1157564759124410608)) (node (lf 14563877015) (lf 46734143692805) (lf 140202833862863) (lf 3326271)) (node (lf 127004935774343) (lf 7315497029) (lf 68727060930637) (lf 116557896908816))) (node (node (node (lf 7305658333200028598407) (lf 123159530176596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959857203) (lf 50583239802948) (lf 8255135803)) (node (lf 1946361875) (lf 68723570860061) (lf 68725987057749) (lf 3227913)) (node (lf 3394471143134332141580) (lf 56630151028807) (lf 123709890961617) (lf 3293515)) (node (lf 483373) (lf 1695823) (lf 62129856897103) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 12685058213) (lf 8191327264458147414166) (lf 68726725247036)) (node (lf 10182836931263069306884) (lf 139100905971869) (lf 123709890977949) (lf 3178785)) (node (lf 6509830161) (lf 127008023109831) (lf 1941669) (lf 3342687)) (node (lf 15906250925) (lf 16040845519) (lf 131407143362735) (lf 139648446742556)))) (node (node (node (node (lf 4630585349) (lf 131952670539816) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 132505178595529) (lf 67076786634802)) (node (lf 918828891648401540) (lf 16711606425) (lf 136904298930329) (lf 9445881521099733975230)) (node (lf 118209782145159) (lf 4228358193) (lf 53332690001999) (lf 3260715)) (node (lf 30239724216359) (lf 745549) (lf 1892553) (lf 3187075))) (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 5704933395) (lf 17114783927)) (node (lf 7674638256168252850312) (lf 12819341499) (lf 16846151899) (lf 3187075)) (node (lf 1270064574820999186) (lf 117111747322053) (lf 1144037465621479630) (lf 3293509)) (node (lf 127005875298439) (lf 3984911095072614285324) (lf 1639378441399271468) (lf 131951059927056))) (node (node (node (lf 40134925950983) (lf 138552693194836) (lf 40134925950983) (lf 40134925950983)) (lf 11289668611578937106450) (lf 120960574963908) (lf 16980598971)) (node (lf 5704491027) (lf 4094009373) (lf 68725987057693) (lf 3227925)) (node (lf 990895282853224602) (lf 56629748359175) (lf 123709890896033) (lf 3293521)) (node (lf 1532079) (lf 6375989319) (lf 69826438291535) (lf 1277980))) (node (node (node (lf 110512261111943) (lf 138554572243056) (lf 110512261111943) (lf 110512261111943)) (lf 34638307680279) (lf 9076798001593970114710) (lf 1153060609606910172)) (node (lf 30238247673875) (lf 1135011022429913244) (lf 123709890928845) (lf 3326241)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 1892455) (lf 3309923)) (node (lf 15906218125) (lf 1712209) (lf 1974385) (lf 1638472)))) (node (node (node (node (lf 9463472261) (lf 100067638165556) (lf 9463472261) (lf 9463472261)) (lf 16040452239) (lf 132505178595473) (lf 2023603)) (node (lf 113811198713999) (lf 16711491737) (lf 1794139) (lf 141304359002361)) (node (lf 1253401) (lf 34088887386144) (lf 69825364418639) (lf 3211569)) (node (lf 56628540153895) (lf 1794253) (lf 1974473) (lf 3342715))) (node (node (node (lf 11208302727) (lf 116561655005256) (lf 11208302727) (lf 11208302727)) (lf 91882494582086001678942224) (lf 14430150867) (lf 2039929)) (node (lf 417811) (lf 16845889723) (lf 1810525) (lf 3252619)) (node (lf 102265051635858) (lf 117111478853765) (lf 53332689952801) (lf 3227975)) (node (lf 26940786663461) (lf 14027432077) (lf 139104396091565) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 12282388627) (lf 52232641372183) (lf 1144052860663316666)) (node (lf 5704491033) (lf 68723570810909) (lf 68725718491165) (lf 3211543)) (node (lf 1318945) (lf 12027736546106405347334) (lf 9445746397716005191840) (lf 3244381)) (node (lf 4094042157) (lf 7449731087) (lf 13503584177088541343790) (lf 109961632350236))) (node (node (lf 110511187370117) (lf 34088551858198) (lf 119311441764505) (lf 1153060608667254972)) (node (lf 47832447000599) (lf 4228341815) (lf 123709890863261) (lf 3260709)) (node (lf 1351717) (lf 44535120453701) (lf 61029808136231) (lf 3244397)) (node (lf 7449485359) (lf 53331750412305) (lf 62129789829200) (lf 1884262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118243fc35308c1 0x1a2a440c3590a2e 0x10cc23148838c8a 0x199c306844e910b) (w 0x2226306868a910f 0x222e03a807f001d 0x11b204bc3c5012d 0xa02446c6350a66)) (q (w 0x119a447c5850c26 0x1734344489186a6 0x18ac0c582709127 0x18743118692912b) (w 0x22662dc8676912f 0xae40a1489b8caa 0x9fa44ec15502ba 0x1854231489f8c1e))) (q (q (w 0x19dc31184529143 0x2296126827e9147 0x11c2453c6530ced 0x187423a48a98c6a) (w 0x14ac1b1846f88de 0x22ae19f845488eb 0x229a385c78f0e15 0x16e445348ad8d3e)) (q (w 0x205c40e881b115f 0x22ce3cd87489163 0x19ea3c0c78f0f01 0x124442748b58ca6) (w 0x123c41f484f9086 0x13a427c84f092a 0xda423948b786d6 0x22ee30686869173)))) (q (q (q (w 0x194c33c48bd88c2 0x2306182868a917f 0x1ba2461c6a31169 0x23163b286e98f36) (w 0x9f2463c6df0209 0x1162101c2070406 0x10a42b24207866e 0x12fc2d6867c9193)) (q (w 0x23362dc867e9197 0x1d3a362c6c50dc9 0x7441cd87190eda 0xf6c1ef88bc8dcb) (w 0xf7e1b5800e87b7 0x1c6e0e886c90e35 0x19ea45ec43f08a5 0xbf419248cf85de))) (q (q (w 0x1b863ca86e091a3 0xe8a469c50708a5 0x207a46ac4f30a0a 0x202a46bc8090526) (w 0x235e46b8299051e 0x414373c6c90dcd 0x236e0f581d891b3 0x142446ec5bd0cfd)) (q (w 0xcdc282845891bf 0x238e18781d891c3 0xcf4138862b08ad 0x5d43fe48e58316) (w 0x23a60ba813291cf 0x12f2475c64b0d15 0x13d41d148ed8caa 0x1c6638c81d091df))))) (q (q (q (q (w 0x12f2478c501119d 0x118a224c449027a 0x43400748f39112 0x42c00748f58222) (w 0xd9442048f7821e 0xd1c007436586de 0x23ee46a845291f3 0xe8a47ec3430745)) (q (w 0xcf422a48ff878e 0x240e04181329203 0xc14482c2390649 0x24261a38454920f) (w 0xc92485c6450cd5 0xd0c228490d860a 0xc1413e490f8746 0x244e16a890a9223))) (q (q (w 0x1e2232ec65d0c59 0x177448ac39b1166 0x24660bf81c4922f 0x244448dc60f1181) (w 0x194c349491d8a32 0x248603187a0923f 0x1c54491c7950d79 0x1ccc19a4925800e)) (q (w 0x249e1cd87470d6e 0x24a617382ed03b1 0xe6c00389230e95 0x24ae00e81c69247) (w 0x1c35c86bb118d 0x231e126826a8d77 0x9f2496c51908c1 0x24c058492f849a)))) (q (q (q (w 0xba417881d89263 0x23be28488ee9267 0x332363c6c90d8d 0x1ccc19946c984ba) (w 0xe6c3a389358d6e 0x24e62198460926f 0x24ba49dc6450ccd 0x1954316493d860a)) (q (w 0x25062e083a2927f 0x152a4a1c2d50cd5 0xb5419149458812 0x252632d81d8928f) (w 0x5b44a5c2d5064d 0x253e11c81c8929b 0x1944a8c4090719 0x255607f87f492a7))) (q (q (w 0x19a24abc24d0501 0x10242a449598b62 0x25762fd866892b7 0x15224afc0f50251) (w 0x16b43334961881e 0x1afc35e800692c7 0x259e07287bc92cb 0x19aa4b4c2910fe5)) (q (w 0x3fc232496b858a 0x19724b7c43312db 0x1c6c3c9465d888a 0x1e243cd86b892e3) (w 0x199a4b9c5dd000e 0x1dec2da4975875e 0xe6c3a386b712ef 0x25ee07287f292f3)))))) (q (q (q (q (q (w 0x1ef2492c92503a1 0x102c2a5497d92f6 0x2606204838692ff 0x9f24c1c71503a1) (w 0x1941c549858c26 0x1d2e3a5839a930f 0x262617582e503b1 0x113c4c5c60d0cd5)) (q (w 0x263e06f87de931b 0x1adc4c8c6f9030d 0x5724c9c0070d6a 0x170c33e4995811e) (w 0x19403087a6932f 0x266e16983269333 0x113a4cec60f0d15 0x1ad4003499f899a))) (q (q (w 0x268607d86b78d6e 0x1ad600389350d69 0x119a49ac4d10a8d 0x14442a349a381ea) (w 0x269e07d8128934b 0x11924d4c69f100d 0x194c34a49ab8866 0x26be07f87fa935b)) (q (w 0x25c24d8c4d10fb9 0x1a2c10485dd0602 0x38400349b38d0e 0x74438a86bf0d7a) (w 0x1afe25f84528d7b 0xf0438ac4f10745 0x1c524dac45508a6 0x14642a447158a06)))) (q (q (q (w 0x26e60c8800e936f 0x26ee23286150501 0x26ea4dec61508c9 0xa400749bb81fe) (w 0x7d415d82f88053 0x270607a8280937f 0x1fda4e1c5190a85 0xd1c22c49c58812)) (q (w 0xb5425f866a938f 0x271440049c988a6 0x204428c881c938b 0x110c12f862c9397) (w 0x273e03c80b0939b 0x17724e8c1f50b91 0x10fc23849d392e2 0xb0c160862c93ab))) (q (q (w 0x16c416e86688583 0xe6c45987648587 0x273a4ebc5251167 0xae417a49cf811e) (w 0x27660b787a485eb 0xc9a4edc0eb0fad 0xa5c3fa49dd846e 0x2786204854293bf)) (q (w 0x201a4f1c29d0fe5 0x75417d49e58a32 0x57c2b042f785ee 0xca422c42fb897e) (w 0x27a627d87ee93cf 0xc9a4f5c43f08a9 0x27be16d89ed82c2 0x16024f8c0650391))))) (q (q (q (q (w 0x27d623289f38c22 0x1f724fbc5cd0c09 0x18a42ba49f981be 0x27ee206838c8c53) (w 0x9224fec5cd0d0d 0x27fe107831503aa 0xc560e981d50629 0x46e00580090235)) (q (w 0xbe2500c5ed03b1 0x14ac2364a03856e 0x1114293846c940b 0x4542238472940f) (w 0x4540074a098c7a 0x19402f87ac9417 0x283e1948574941b 0x161a508c6110b09))) (q (q (w 0x182c2c04a13833e 0x285e3228686942b 0x115250cc41b0ac5 0xd2c2c84a1b8ae2) (w 0x116250fc5cb143b 0x28442324a21897e 0x289623c89d49447 0x6e2513c5ad0ae9)) (q (w 0x6e610a82890092 0x236a10ac5b90cf1 0x173450b4289841e 0x28a6194838e91b7) (w 0x262515c3bd0ac9 0x1b1c0034a2d8796 0x28be296846e8d8f 0xe3a0f7c1ef0ae9)))) (q (q (q (w 0xd4c2324a3180c6 0x28d621580b69467 0x238a51bc3530b0d 0xd2c23048e38622) (w 0x28ee29688a89473 0x1a7251ec5cd0c01 0x8dc3db4a3f8b96 0x173451b4a418472)) (q (w 0xfc02280ae9487 0x291e27c8452948b 0x1a22524c5110abd 0xb6c4ee4a4b8c8a) (w 0x293640287d70f4a 0x293e41d82db0fb9 0x1a6c34b85e71291 0x21c416d87e694a3))) (q (q (w 0x212416d87de94a7 0x295e310857494ab 0x1a6634c86190d35 0x11d204bc027012d) (w 0x19cc4df44758902 0x1a6e23f89ea8ce7 0xf6a4dfc173139d 0x1b0c00343db8a3e)) (q (w 0x1ae635c80068d87 0x742003c6c1000d 0x1c4c0e846c18e22 0x74638b81d08e23) (w 0xe6a12bc72504ad 0x1d241cd47138e8e 0x1c963a6839a8e2f 0xe6a3a3c74f0735))))))) (q (q (q (q (q (q (w 0x1d6421e439b8ea2 0x1d263ba8568887b 0x15a23a6c7790ad1 0x1ddc2b4474f8ee6) (w 0x15a63b885688ea3 0x19423acc79f0ca1 0x1e7432847718f32 0x1c163cb87048ca3)) (q (w 0x1e1a39dc7970e75 0x1e5c36047738f2e 0x1c4e3cb87128d83 0x1bea2b4c7970ad1) (w 0x1e6c3ae46fb8f36 0x1dd63cd877c8ebb 0x1c4235cc79b0d71 0x1e6c38b47118f36))) (q (q (w 0x1d3e3cd874e8e2f 0x1b3a3b8c79b0ee1 0x1e5436b46cf8f2a 0x1bf63ca86fc8daf) (w 0x1cd2384c7950e11 0x1e5439f47358f2a 0x1d263ca87488e7f 0x1e3237fc78f0dfd)) (q (w 0x1e3c3a047778f1e 0x1e3c780068e83 0x1c920e8c78f03a1 0x1db436847258f1e) (w 0x1b6e3b686da8da3 0x1cda37ac76d0de9 0x1db43a147378eda 0x1d5e3b687568e87)))) (q (q (q (w 0x1b0a3b5c76d0ed5 0x1db43a346c38eda 0x1cbe398872e8e8f 0x1c3a381c7310e05) (w 0x1cc4369470f8e62 0x1b7639886dc8da7 0x1bda394c7310e51 0x289c33746f78e62)) (q (w 0xb4c16a87ec8e63 0x1de629783a28edb 0x7d433d477d8a52 0x1a5c10e83128f0f) (w 0x25923c6c653123e 0x119c21d878f86aa 0x8f4192479588c6 0x14bc20d855a8f2f))) (q (q (w 0x1e6e20686068f33 0x1a223cec32908ad 0x188432185910b96 0x273e125827e8f3f) (w 0x2ba513c16d1289 0x248a52cc20f0436 0xe3a52dc437086a 0x194c34b4a5d8812)) (q (w 0x298607b896494bf 0xe6a531c51511d5 0x181a532c3fd080a 0x722465c54b1196) (w 0x29a60948a6784f6 0x29ae2e585110d25 0x1522536c2531249 0x8e41934a6f8d0a))))) (q (q (q (q (w 0x29ce00386e294e3 0x273c1384a758212 0x1e0c2db49cf8242 0x95413f4a778e8e) (w 0x113a53dc0f714f3 0x14542a34a7d8982 0x712540c4c114ff 0x18d452f4a83835a)) (q (w 0x2a1e29883a2950b 0x9fa544c14302a5 0x5fc1384a8b8c2a 0x2a3e32b867a951b) (w 0x1c9e17181d10e4d 0x29fa548c0070db1 0x67c2c24a7f898a 0x2a561b1888c9527))) (q (q (w 0x9f254bc0cf0d85 0x6741404a998c1e 0x2a762e685809537 0x298254fc4050a95) (w 0x1940944a6181f6 0x2a8e267854a9543 0x19aa552c47b08a5 0xb3e1678aa78c92)) (q (w 0x282a554c6350d39 0x7fc3444a0b822e 0x7fc3464aab83fa 0x9641524aad83fa) (w 0x2a645554aaf84e2 0x1c7254cc1fd03f6 0x1c4c3a9471d8d82 0x11b2558c4110ea7)))) (q (q (q (w 0x11c2559c63906d2 0x247a55ac43f08f6 0x1a845424ab78d42 0x2aee30985849573) (w 0x2af60fe81fb0505 0x2a9a55fc1df0cdd 0x2a440794ac18596 0x2b0e01b85849523)) (q (w 0xf5c562c3dd0b01 0x2b0e01a8ac2958f 0x9f2390c9650e41 0x24a41384ac985fa) (w 0x34c06784e69597 0x1d2c39289650ec2 0x2a9621f8aa4959b 0x2b3e13886250cf5))) (q (q (w 0xc04568c64d0d15 0x2b5621f845695a7 0xe3256bc2c50645 0xf543434ad980ca) (w 0xc8a56dc51b0a92 0xfe41c64add8602 0x2b8605e8a9095bf 0x71a571c053134d)) (q (w 0x78c55f4ae58032 0x2b9e17e868a957f 0x1a22574c51b0d15 0x141c3eb4aeb8c9a) (w 0xbb42df88be95db 0x2bc635088b495df 0x2bce07a81950515 0x2bd61d383ab110d)))))) (q (q (q (q (q (w 0x249257bc1e912f1 0x191c3354af985b2 0x2b761658adc95f7 0x2bf6112822d0e31) (w 0x2bba57fc3070649 0x1cb41864b018d42 0x2c16310869c9607 0x1a8457788e30d2d)) (q (w 0x10fc23b4aef8ca6 0x2c2656986e4960f 0x113a0a3c1470959 0x195c33e4b0b886a) (w 0x246e48d827e961b 0x113a587c6550745 0x10fc5594b118862 0x172c3434ab388f6))) (q (q (w 0x3d41a5846e9627 0x2c5e194838a962b 0x19aa58cc1990391 0x2c7626b8b1b85b6) (w 0x2c7e28d85150e8d 0x2c8628d85150e95 0x29f2292c4a10a49 0x11f42294a7d886a)) (q (w 0x133c2a34b23887e 0x2c9e203854a964b 0x11da594c4d70a8d 0x20ea595c0f50696) (w 0xd8c1d14b2d899e 0x22ae21f88aa965f 0x11ba598c2d9064d 0xc1448d4b3386d2)))) (q (q (q (w 0x2cd610e85f29237 0xe4a542ca85123e 0x1ee03d833b0846 0x11ba59bc4b10cbd) (w 0x3a59cc36b022e 0x24c0ae4b3b888e 0x2cfe06f87e2967b 0xd825a0c3e70be9)) (q (w 0xf5c2a44b438e8a 0x4a25a2c3f9070e 0xb141384b4780aa 0x2d2e1c181289693) (w 0x1522562c34f1589 0xe41ae4ac7958e 0xccc39b8782969b 0x68c13e4b4f8b6a))) (q (q (w 0x69c1404b518606 0x260c3618a6116a7 0xf442c04b558e32 0x2b1e5638b5787aa) (w 0x2d6605b801f0169 0x11b2119c233064d 0x172c2c14b5b8a62 0x19ac321860b0d3a)) (q (w 0x2d7e16a866896bb 0x16245b0c3eb06ed 0x2d96062814296c7 0x2624bbc6c112ed) (w 0x2d9e05a80b7003e 0xc8a49ac1691269 0x10542b14b69860a 0x2db603a800e96d7))))) (q (q (q (q (w 0x19da5b7c6371359 0x13e422c4b718d56 0x2dd6020837696e7 0x16025bbc11308e1) (w 0x1a325bcc5cf069e 0x284443f4b7b8b9a 0x2df62b984569423 0x1a1a5bfc33d08b1)) (q (w 0x3f43634b818ba6 0xe6c3ca8b8381f2 0xf6c1f047958e96 0xf862e9834d07b7) (w 0x2dfa5c2c62f14bd 0x11e445e4b878916 0x83610681ba9713 0x2e2e26185130a8d))) (q (q (w 0xc9a5c6c4d31289 0x29b25c7c2d9157e 0xa0c13f8a7b0346 0x2e46214856294db) (w 0x58c2a54b938902 0x25764ae8688972b 0x9c25cbc48f08a5 0x12042ad46298c52)) (q (w 0xcfc22c44298852 0x2e6e21685609733 0x25444e4b9d8d56 0x14ac20a855c973f) (w 0x179429786989743 0x2e9631c84729747 0x19f245cc6391171 0x1bf40c34ba78a0e)))) (q (q (q (w 0x2eae32988f09753 0x4ca5d6c5c10cf9 0x11ca00fc15d003e 0x2e125d7c47107d2) (w 0xf0422a4b858d3e 0xdbc4464bb188a6 0x2ed611b83249767 0x23025dbc5cb0b01)) (q (w 0xc144494bb98c8a 0x2ef627b84589777 0x2efe236804b08e1 0x2dca1b8c37108dd) (w 0x1a5a5e0c8a30ada 0x18bc5e1c693166a 0x24760cf891c978b 0x234a5e3c5191771))) (q (q (w 0x2efa5e4c43f08fe 0x19fa5e5c6190c46 0x13ec5c34a2b9456 0x2f3e210855c979b) (w 0x156a5e8c5cd1495 0x110c2294bd38a5a 0x83e107860897ab 0xdc6295811106e1)) (q (w 0x24025ebc1f70b91 0x149c4764bd98886 0x2f6e182832091db 0x12f629486590979) (w 0x25625eec07f0725 0xc1413f495985b2 0x3fc5f0c24d17bf 0x2f96322861697c7)))))))) (q (q (q (q (q (q (q (w 0x18125f3c445177d 0x111c45c4be98472 0x2fae17788cc9173 0x2fb632982ef0429) (w 0x11b25f7c1690645 0x12445bf4bf186ee 0x2fce267844e96ff 0xa2a45ec47f1179)) (q (w 0x11142384bf585fa 0x2fe62d6860697ef 0xbf41904bfb8cfa 0x2ffe35588cc97fb) (w 0x19da600c63d0515 0x300e32985b90d42 0x301627c86a3114d 0x6b24eac63d13a9))) (q (q (w 0x7c40c94c078e12 0x104c3ab870c83e3 0x302e45082809813 0x11bc23883751675) (w 0x24c0aa4b3b8c72 0x2f44924c0d89fe 0x9f45a8828105fe 0xecc250839a981f)) (q (w 0x161410281a89823 0xeb41c34c138b02 0x30562d784030cce 0x2c3260bc16d0f79) (w 0x1b1a586c1d91266 0x263260cc0d901da 0x110c3644c1b899e 0x13b422288ec983b)))) (q (q (q (w 0x105421083a291db 0x2dbe4718b6e983f 0x308607f88a104fd 0x19dc0fa82b703b1) (w 0x11145ad4c238cf6 0x12142374b5b8c6a 0x17142ba4c258226 0xecc0f38976984f)) (q (w 0x61a614c66b0cd2 0x1b0c37e81031536 0x19ba615c7191306 0xfcc2f94c2d83ce) (w 0x30b41354c2f843e 0xe42324c3185ba 0xd7a619c1030502 0x14644794c3587a2))) (q (q (w 0x12fc48548f3860a 0x22ae23d88aa986f 0x1e2a61cc52d1849 0x22ec2314c3b8e7e) (w 0x30f627c88bc9177 0x30fe21f847b1201 0x178e2f186331359 0x12fc2d682c50cf9)) (q (w 0x5bc2a58607064e 0xe1a620c23d081e 0x144434c4c43875e 0x188c23b4c458b96) (w 0x191428c8686988f 0x312e26b854a9893 0x150a626c5b50cd1 0x12444804c4f86fe))))) (q (q (q (q (w 0x232624a88c898a3 0x2a7a629c6ab1131 0x1a8410a4c55899a 0x3166280867a98af) (w 0x1592042c0850265 0xea42734c5b87ca 0xf44306892c98bb 0x43445c4c5f95b6)) (q (w 0x28ae27e8a2a9173 0x31860bc842d0ac5 0x318e21f8479148d 0x2f5a632c4fb08a5) (w 0x1a842f14bd78796 0x2f662488bd88bc7 0x1e6245cc4871171 0x12045d047998d4e))) (q (q (w 0x2fb63508bec9743 0x226a606c1771819 0x18dc577489b89e2 0x2a1631a8a8495df) (w 0x2cc23cfc6190f3d 0x147c1f04c67846a 0x22c004808c87c3 0x23626c8af48117)) (q (w 0xf8257ac51910fd 0x13341cd43e187f6 0x36c54b4c698982 0x2fae2808bea952f) (w 0x19fc567862316f9 0x2df617785070cf6 0x248650689210f89 0x1d32506c74d0c2d)))) (q (q (q (w 0x14c0e34c6b8e36 0x1a8c48f4c6d8342 0x2e6e3538b9a98df 0x233a638c0ff1109) (w 0x19fa639c65509ea 0x3e42324c758786 0x31e61a98c778876 0x31ee15482ab04f9)) (q (w 0x7f44c2c9850b05 0xd4c2c04c7d83fe 0xe1c218879c98ff 0x18dc316479d88c2) (w 0xbb433f4c818ca6 0x12146304c838b7e 0xc40d44c858a5a 0x322607c8462990f))) (q (q (w 0x322e38b87650a45 0x323631a844508ed 0x323e1cd84c7089d 0xa02648c6c70d6a) (w 0x113a649c10104aa 0x2be264ac4d912ea 0x2be6227866b0036 0x3ba64bc2050bc1)) (q (w 0xe3264cc6b70daa 0x326e1a6893907a6 0x62264ec1dd0311 0x27943fd4c9f8df2) (w 0x18cc50085909943 0x316e62d855e9403 0x3262651c69f123d 0x329607f81010206)))))) (q (q (q (q (q (w 0x11da653c5010cf9 0x1582654c6350a5a 0x1812655c42509fe 0x2e02656c1fb040a) (w 0x78c53b4b818c1a 0x10f2657c5ff0c0a 0xb64335443d894e 0x8ce0b582329963)) (q (w 0x9fc13e8035020d 0x124026846e9967 0xf4020846e996b 0x18e41b48a06996f) (w 0x192c28e86869973 0x32f644f86889977 0x1b9265fc74506bd 0xe8a660c51d0a3e))) (q (q (w 0x115a661c427083a 0xea42a34cc58c4e 0x1c340d54cc78a92 0xa4c41d4cc98d86) (w 0x1c943b04ccb8fa6 0x14da667cc5d199b 0xd5c2c24cd1895e 0xf641aa897299a7)) (q (w 0x56a4b9c87f125a 0x56e00580250286 0x1ac66ac6b70d95 0x260c38481a899af) (w 0x336e3178ca299b3 0x2bf266ec4090c09 0x337e191832705fe 0x33861fc834d070d)))) (q (q (q (w 0x24da594c1691651 0x184c2c14ce38812 0x11c2672c19f0502 0x339e223863d022a) (w 0x57263ac3c118e9 0x4ca674c1f703ea 0x2752675c111196e 0x1d6c27049d58226)) (q (w 0x644c94ced8e26 0xf4c2ff499384d6 0x1d32677c5d30d0e 0x33c61a983551832) (w 0x33ce0e981d705e5 0x240a581c1d11605 0x2f464c4cf5890e 0x145c289874a99ef))) (q (q (w 0x33ee0ff85dc99f3 0x248a67ec8e30d39 0x3a406b8cff8656 0xd541a68433089e) (w 0xcfc24884589a03 0x28760ca8a1c867f 0x340e12680ff04fd 0x1cfe3a5873f06bd)) (q (w 0x24ba682c7490e95 0x5fc5074d07833e 0x34262d886e4941f 0x722685c19f0391) (w 0x1b1c65f4d0d80be 0xa2c1a589a2997f 0x25b24d1c63b0b22 0x185a687c2810c2a))))) (q (q (q (q (w 0x1d2430b4d118876 0x345608084629a27 0x246e28c80ff1235 0x158268bc1730265) (w 0x267413e4d1989f6 0x3fc545896c9a37 0x347622f82829517 0x347e16382d10e35)) (q (w 0xc92690c88910fd 0x2aec4884d2382da 0x1b1c3a24d25833e 0x28461a98a109a4f) (w 0x288a66accd500d1 0xc9a511c35b0206 0x1bf44c14d2983ca 0x191c26386669a57))) (q (q (w 0x67c55d827c9a5b 0x34be2888d1a9577 0x4ca698c0650395 0x1aea5bac47316ea) (w 0x347468d4d3381b2 0x34760cf83051a4a 0x19a269ac5d10dc9 0xc145e84d378c8a)) (q (w 0x290e0cf8a429a73 0x2d5269dc4091385 0x34f60708b5581a2 0x248a69fc17f0ae9) (w 0x93c1354d4181a2 0x3516129827c9a87 0x351e28d85d70d0d 0x352636387390669)))) (q (q (q (w 0x2c2a6a5c51d1245 0x1d4c2094d4d898e 0xe3c1d6854a8ea7 0x1543904d4f8802) (w 0x2baa390c23f00b6 0x8046864d518602 0x354e032838e9a1b 0x2592215c42b0ab9)) (q (w 0xc826aac983033a 0x356617e8d578472 0x356e32384a10ccd 0x29926aec1211109) (w 0x357e2a385490986 0x358632482cd0cd1 0x260a6b1c3ab0b6d 0x77c3724d658baa))) (q (q (w 0x35a600989649acf 0xb646b5c2350641 0x35be0f185fe9adb 0x1b3c4c14d718c0a) (w 0x35ce266854a8d9f 0x3fc01980311a1d 0x35d638887069a1f 0x17fa6bbc3a90c0d)) (q (w 0x35e62d786670752 0x35ee1e983d7070d 0x35d40d54d7d8652 0xc1c18087189aeb) (w 0x360650a88929aff 0x224a64ac4331929 0x6046bf4d838c9a 0x8dc03183210396))))))) (q (q (q (q (q (q (w 0x361e11b899a9b0b 0x324a6c4c60b0b05 0x67c5084d8b833e 0x2c9e2698b269b1b) (w 0x260a6c7c10312c9 0x6fc4974d9185fe 0x36565d489829b27 0x160a6cbc1a71445)) (q (w 0x334a6ccc2010412 0x6fc1354cd38342 0x32ca6cdc321125e 0x7a43034a7394e6) (w 0x367e0b78bb49b3b 0x7226d0c0ed12c9 0xd7c0198da38072 0xf741e986049b4b))) (q (q (w 0x36a601b8cf69b4f 0x36ae219888508c2 0xc826d6c01d0395 0x11920a4c3250292) (w 0x36c64428daf87ae 0x297a6d9c1030d8d 0x79438c4db58d46 0x72c36182010552)) (q (w 0x3f419283270392 0x6226dbc1210246 0x7240e281271a52 0x36e635a844e9a53) (w 0x181430083ab1822 0x1b1c3808d290afe 0x11946d3835b0d86 0x38c2198db7110a)))) (q (q (q (w 0x11926ddc23901a6 0x36f65c186c706b6 0xccc6dfc4a11615 0x26aa6e0c7390736) (w 0x6841ad81c9005e 0xabc15583209357 0x4846d84dc384ae 0x131c157874b0646)) (q (w 0x192456082cb0c2e 0x10cc36189650e32 0x323a157c0d301c6 0x160a647c7390666) (w 0xf6450b4db18bbe 0x371e28f84611b8b 0x3726392876109c9 0x368a6e5c39909c9))) (q (q (w 0x2e0c363846500a6 0x373667d8aea9b47 0x373e4c18d7f0a3e 0x37363c58dcd1305) (w 0x1d2a6e8c4c715f5 0x331c2a383d10982 0x374e219854908c2 0x6b26eac30314d9)) (q (w 0x375e0e381cb03f6 0x13bc6ecc4ff0745 0x377602f81ca9bb7 0x11946efc039038d) (w 0x13926f0c0fd00a6 0x190c3434de38eb6 0x1aac5f54de58cfa 0x379e436887917d7))))) (q (q (q (q (w 0x1f5c6f388c30ff9 0x20dc5f6883c9bd3 0xbbc3eb4deb8fba 0x19246264ded9bd2) (w 0x1c4c372877b189b 0x19243344def898e 0x7240e681ac9be3 0x37ce6eb8c9d0312)) (q (w 0x1b0c5698afd1b6d 0xc7a6fac0f901fa 0x73c0e681e5061a 0x1ff26fbcc9d0312) (w 0x1f5c1778de90a02 0x192426c866a9bd3 0x37a440282af0596 0x66c2be822d15fa))) (q (q (w 0x37d46fb81c70396 0x37cc1a98dd31b76 0x2594383872b0e02 0x48409186b90d86) (w 0x3fc13080df01c6 0x118444280fd01f2 0xf4c1cd42af8866 0x3e45c186b515b2)) (q (w 0x15ec30b4de988be 0x378a2bdc2ab15d6 0x31326f1c7131bde 0x36dc57e822d0596) (w 0x37c67c84e51b76 0x1adc3ad878312ca 0x1c1c36187011be6 0x3f407180d30d72)))) (q (q (q (w 0xe2c250826101fe 0x313622f8123089a 0xc04326857b0645 0x36dc64e8afd038e) (w 0xe54266857b8a46 0x48415784a1189a 0x1c046f984330eca 0x34c35c87070d86)) (q (w 0x3fc07e80e30246 0x8e42094c4d84c2 0x2b646fb81cb046e 0x33e435a83990a3a) (w 0x1cac4b2845f1bd2 0x1ae436187010eaa 0x36de13080ff01fa 0x37cc3b281210af5))) (q (q (w 0x1ae438386c30e02 0x98407f80fd0246 0xe541cb83a70a96 0x10cc626844f1b6e) (w 0x48406980e3055e 0xebc227457b8246 0x36de1d3854a989b 0x368c3638c9d1bc1)) (q (w 0x15fc3444da38e06 0x2bf418d81c70c9a 0xc826ddc701193a 0x62430b81e50d06) (w 0x7240e58dc30afa 0x1b0c65f87011b76 0x1bf46e64dbb87ae 0x89464e831b0472)))))) (q (q (q (q (q (w 0xd6c6f08da503ba 0x11941eb81291b76 0x185a6ddcda30e8a 0x2bac19185790556) (w 0x8b457e8d7f0c9a 0x37a62be86169bc3 0xc946948dc30d06 0x1b0c65f87011bc2)) (q (w 0x34a66dd8053024e 0xea46a9876f0a46 0x38c0698da30736 0x15ec23283d704c2) (w 0x113415784a10866 0xabc23283d718d2 0x38c069857b1b46 0x32fa6ddc43304c2))) (q (q (w 0xc1468e8283033a 0x36ec22683a91aa6 0x11941eb84a10a46 0x15ec6d1876f055e) (w 0x10cc13080e301a6 0x370e18286889b77 0x11941eb8dbb0735 0x38c069857b1b46)) (q (w 0xabc250843304c2 0x38c0698da318d2 0x15ec23283d704c2 0x1fba6ddc2af0866) (w 0x233444c82ef0ca6 0x37d632886169bc3 0x1b0c38387011be5 0xd4c1aa8df78d72)))) (q (q (q (w 0x148c1cb8dc100ca 0xe6c1958d289bf3 0x368c23283d70a3a 0x37e421980e301a6) (w 0x368c3b7846507ae 0x34a621980e301a6 0x6741cd832b197d 0x14741828d1d0506)) (q (w 0x37e6219846507ae 0x18fc69482730549 0x9842bd82af023e 0xabe2198dbb089e) (w 0x67c6858c9d038d 0x34a63618cbf0e02 0x152c03283a70665 0x1ce4157816d0252))) (q (q (w 0x38c069857b1b46 0x10cc6dd844f04c2 0x21f46f387ee855f 0x71c64e81c88af7) (w 0x36ee0f281ca9b47 0x379e00b83810d69 0xa0a157c2af0fe1 0x181a6fdccbd0afe)) (q (w 0xabc4bd4dfd847a 0x95e3618256855f 0x147c3228c950735 0xe9c35a497b8a3a) (w 0x38060b6854a9bff 0x1eec3e986a31755 0x2eae3e087cb0faa 0x22ba701c5290745))))) (q (q (q (q (w 0x20a441588270d46 0x1b140824e059046 0x38260c481c49c0f 0xb2c6f14e0b8402) (w 0x37c26f1c4c70dca 0x24ac35a4e0d8596 0x24ae6f38353033e 0x379e197834d1245)) (q (w 0x20f2603cc071305 0xab430b4e0f851e 0x36b600b8dac9c23 0x21ca709c28f1bd5) (w 0x21ba70ac84b0b2e 0x21c270bc8470b2e 0x136c4914e198b2e 0x2b9270dc0e90992))) (q (q (w 0x3a435d4ae58026 0x4c00c81ca9c3b 0x8b44b88cfa9c3f 0x386c6d58e1f0472) (w 0x1a3468d83d9040a 0xdc05e8d1d060a 0x2b4c442843308c2 0x388e147883a9c43)) (q (w 0x381c57e4e258fa6 0x1aec01b80bd1c3e 0x2f41578ad31c42 0x22142198461006e) (w 0x1f7435188f09c0f 0xa3c710c6531066 0x389e3308bab1c1e 0x1a444718ce90c11)))) (q (q (q (w 0x5dc5cd86a70516 0x1f3c12c8637085a 0x1f543e187bb0f42 0x1d4c1c74ce98f96) (w 0x23244168e29869a 0x1f7441b81750d4e 0x131c147883d1066 0x389c6748e2309b2)) (q (w 0x88c11b8239032a 0x4c00c8e1f038e 0x3d422684bf1b56 0x38742198461110a) (w 0x10cc2308037017a 0x23243fb4ce9910a 0x388e0ba88010d4e 0x388c43285971085))) (q (q (w 0x201426c84c71c52 0x37b43de88070fae 0x71c11b8239033e 0x36ac00980191c3e) (w 0x10cc230844d097e 0x52c66f4e2799d2 0x38a607486c3029a 0x1d32715c1790f49)) (q (w 0x194430b8e1b06b2 0x10cc18f82ff04ee 0x1374264814d0296 0x2f407486c30d8e) (w 0x2f4714431f806e 0x22142198461006e 0xabc7038ce91c4e 0x381e70787d48993))))))))) (q (q (q (q (q (q (q (q (w 0x1eec3e786a1119d 0x381c7098e0f8ca6 0x1322703ce250472 0xdc35d4e1384c2) (w 0x2bf40a44e2588c2 0x1b0c7128ad3060a 0x113c00d8cf7017a 0x10cc23080371c26)) (q (w 0x384e1578261110a 0x1ef2113c2271305 0x9ec4754e25855e 0x1c041958da31bce) (w 0x10cc23080370d86 0x3b469948eb910a 0x38b670987f29c53 0x1a2c1ec864b0735))) (q (q (w 0x78c0e54e2f8d1a 0x118401b8d329c63 0x34ce07688850866 0x384c31f82730545) (w 0xdc1578e2d1c52 0x384e442843308c2 0x23aa6fbc01b1bed 0x23ae21984610702)) (q (w 0x38b61c083531bad 0x19ea568c30915a1 0x2f470e4e338c86 0x1c2c4408dd69c3b) (w 0x41436f86e30e2e 0x642278a7d099a 0x38746d580130036 0x2f42198461006e)))) (q (q (q (w 0x23ac6ff4e1d910a 0x33dc268844f0a86 0x2f42198461006e 0x33ea475ce1d110a) (w 0x1c6c3a382310f22 0x1a2c71783d90c9a 0x9ec0cf84cd0d1a 0x71c2278a7d155a)) (q (w 0x4c00d80191c3e 0x22141578e1d11d6 0x23ae709843308c2 0x17742668d3b197d) (w 0x1a34717819707b2 0x1e4c1828d07125e 0x34cc08080ed1832 0x118401b82af11d6))) (q (q (w 0x23ae70988850866 0x384e41e88af106d 0x8a40e482050c05 0xd341a98d048c07) (w 0x38743a38df49c3b 0x5d44644e35869a 0x38de31b828a9193 0x38e611882291305)) (q (w 0x1d2a71dc3b30b6d 0x89a71ec4d9098e 0x24cc3f34227845e 0x16e410a85750ad6) (w 0x210c28087de845f 0x219c28087e89c7f 0x7ec66a81c69c83 0x390e4b28983044e))))) (q (q (q (q (w 0x38126a1c2cd1a85 0x132647584bf0992 0x37de1a983811bed 0x34ca6e5c3951b95) (w 0xea46044e05855e 0xe3c6eb82370472 0x36ac00980191c3e 0xd4c6fb844f1c36)) (q (w 0x1aea604c433069a 0x118401b8e45817a 0x240a723c8850866 0x20843d4849502f2) (w 0x8dc67488230f82 0x391c00d8e1f089e 0x3d447582af1812 0x10cc2308037017a))) (q (q (w 0x6b23d4ce05110a 0xd341a9839b0e1e 0x30260e0838e9207 0x139417f83a9125e) (w 0x33c430b84a50eb2 0x11343b1824d0866 0x7140cb898299d3 0x65c101820a9c0b)) (q (w 0x193c6158afd0606 0x113c30b832b1bce 0xd4c2ed8ce919e2 0x1e4c3618433069a) (w 0x60412680eb0d8e 0x391e0cf8c0e9857 0x36e61ca8dcb1b71 0x1f5a724c6750ae9)))) (q (q (q (w 0x299a725c8050a02 0x8e422783210702 0x10cc615826919d2 0x40c07580ed0d8e) (w 0x2bf47024a678202 0x93413582d1058e 0x19bc626839a9857 0x9a45338dd11c7a)) (q (w 0x259436384331856 0x40408180ed0d86 0x7044974a67869a 0x1b1c3b18db8989b) (w 0x9340c08e4699d3 0x10cc0758ce9197e 0x77c63d8e429b73 0x67c6dc81c504d6))) (q (q (w 0x10cc1268ce9197e 0xc0c4c14db981d6 0x8dc30b83210566 0x337c72381710ea2) (w 0x93461582d50302 0xebc3374e058de2 0x38f4648844f1c87 0x10cc7024e4d92ca)) (q (w 0x36e407589650d86 0x40415780ed14ce 0x22bc4004a678206 0x15ac3ff48af900a) (w 0x392210ac2151c92 0x386c2274db98ad6 0x53a724c1cb0702 0x34a409c8cd502ca)))))) (q (q (q (q (q (w 0x113c35a8395072e 0x25943758433063e 0xc8209cc1030202 0xe046d18e4f84f6) (w 0x6240f28e1b089e 0x392636187011c92 0x185c57e864f1bcd 0xe041958da304f2)) (q (w 0x1c0411c84c9089e 0x1b0c1a987511c92 0x23ac5338dab069a 0x2214080810308c2) (w 0x193e21982af0f52 0x260c1d881e50271 0xc0c17f86b5038a 0xc7c0a4844f04f6))) (q (q (w 0x40c08089650866 0x22146d5843308c2 0x113c1ca86b48273 0x8e466a84c91a52) (w 0x4e40818101046e 0x10cc2308a670c9e 0xabc47587a9110a 0x9f4158814e8273)) (q (w 0x28c113825318f6 0x32fc694819f19aa 0x113435a83950762 0x191c0a340a392ca) (w 0x51e26e84331ba2 0x39340cf82e11c11 0x1ad405183951b4a 0x137422781471a02)))) (q (q (q (w 0x11845338dab0272 0x1b1c3a288eb0866 0xabc08086c30e02 0x28e3d488850206) (w 0x1fca09cc60f0ccd 0x113c07482af1c4e 0x118453380a30036 0x10cc3d488eb110a)) (q (w 0x51e627844e8147 0x51c1a68c1918d1 0x10cc4428461006e 0x7241348e4e828f) (w 0x5bc35d8cd51856 0x3b436189651ba6 0x10cc2308037017a 0x364c35d414f910a))) (q (q (w 0x93c163831b04d6 0x1b0c4b28afd1ba6 0x118401b80bd01da 0x51c442814f0866) (w 0x209a0a3c2af0146 0x53e41588291806 0x150430b82ad19bd 0xe3c71a8e1d0e8e)) (q (w 0x300c70b4227869a 0x386442442b19c2a 0x9e40cf82270562 0x118411c814f1c0e) (w 0x4c00c81cb038e 0xabc21988851b56 0x133426084bf11d6 0x113405184d1099e))))) (q (q (q (q (w 0x6c722414f828e 0x59c66a4227806e 0xe541d38d290a8a 0x36ac1138c4f0d6a) (w 0x113c230801b006e 0xabc2198885017a 0x28e0a781470146 0x170c31b88e314bd)) (q (w 0x194c44c8677106e 0x1a8c3508866828f 0x59e3508800829f 0xe341994227828e) (w 0x144425f82268563 0xcac1aa8de6844f 0x179c2c0822e863f 0x15d430485670b96))) (q (q (w 0xe34111817f07ee 0xd401781c9038e 0x16e4329845f0d76 0x1c1c1338e2c845f) (w 0xd5425486b90c2e 0x8bc232831f19e2 0x3b4219859f1c7e 0x3904075832901b2)) (q (w 0x3ac288814f028e 0x8bc18f84648993 0x10cc350859f0fee 0x132428988010652) (w 0x3ac2198227089e 0x2e42113c0d901da 0x89c402422f892a 0x2c3a113c2af0146)))) (q (q (q (w 0x15845b884c98836 0x140435581751956 0x1514650886c8a8b 0x21f443c87ef0b72) (w 0x116c07582270faa 0x89e0518511055e 0x377a2a2c5011191 0xbc0e3464f8066)) (q (w 0x193e3278465006a 0xe341348d850825 0x1d5418f80570c9e 0x1d1c38b89371832) (w 0x36407684330736 0xc8c11b81708827 0x6041348d7f0642 0x226426485608eab))) (q (q (w 0x1aac1178e3f0993 0x1ea60ba87d6845f 0x8be3de87fd045e 0x3ac20983a50656) (w 0x1aac71584c88827 0x1324518822e8993 0x12fc0518511055e 0x1ef43fe8433089e)) (q (w 0x113c6e483a50752 0x147c07585110826 0x89c05185190a3a 0x20144008433055e) (w 0x8be1d78606844f 0x104e6e483b31aed 0x18dc34b82c517f9 0x201c3fa86531186))))))) (q (q (q (q (q (q (w 0x13263fe8e4b0472 0x962ba802503e1 0x13243fe86a3100d 0x104a0f8c0eb0a22) (w 0x2012209cda70942 0x8bc1cd41f183e2 0xebc53b422f94ca 0x9a4193853f0c0e)) (q (w 0x8bc60c864f0302 0x144c21982391b4e 0xc9c134864e8993 0x113c634853d1832) (w 0x10cc11c8da70992 0x29dc16883208993 0x2fa43038685075e 0x193a464c2391b4e))) (q (q (w 0x1d1c37b8c190eaa 0x147446483a70736 0x132420981f1089e 0x10cc11c8da701d6) (w 0x7c611380a3055e 0x1192113c6370fe9 0x31341c646f78202 0xf5c1e98ce905fe)) (q (w 0x12a43b785230eb2 0x391c3a686170eaa 0x30640758c2b0302 0x1adc37789650d86) (w 0x10cc1268c3301b2 0xacc3ac475581da 0x24bc2c3874d0c2e 0x1a142c342b3849a)))) (q (q (q (w 0x28323acc19f1a0e 0x1d5405148c98d06 0xc823aac2af03e2 0x1194159827b037e) (w 0x9a4723835f0bb6 0x1b0c2648c2b0302 0x144c28c87930e8a 0x145c634844f0656)) (q (w 0x3644b28cf91832 0x10cc1268c3301da 0x6fe0f880a30eaa 0x7c61cd8da70b69) (w 0x1b9402b8afd1631 0x1b02264c9370e8e 0x16d40e4877b044a 0x11945f4802f006a))) (q (q (w 0x13241eb83d307ba 0x1aec71684648993 0x113433683af0d6a 0x1ae438382650c1e) (w 0x3b421982670c9e 0x1aec6d7426581b2 0x10cc32789651c7a 0x113c2edc0d901da)) (q (w 0x996219826704ca 0x30c433783af03e1 0xb545608afd1ba2 0x12a430b41f18f0a) (w 0x306436181f08cdb 0x113413280d901da 0x19bc1d784c88eab 0x13262198ac11ba2))))) (q (q (q (q (w 0x192471c85b50cdd 0x1cd42b487830c2e 0x161c19987330e6e 0xbc01a838d0392) (w 0xf5c1e983dd08ca 0x60422680ed1916 0x390c219864f04d2 0x193c134890b1ba2)) (q (w 0x10cc132844d0eaa 0x23ae15780a3037e 0x15c3c189510b69 0xebc49b874706aa) (w 0x23ac28b85130cde 0x1d54327818104d2 0x28c0df80ed089a 0x11923aac433055e))) (q (q (w 0x1b8c475c3d7020a 0x10cc60c80070736 0xe2a506c0d901da 0x37ba533c35500ae) (w 0x2c3e26c82250472 0x2c3c1908d7f0a45 0x133c3a387170eca 0xc8a587c4d90942)) (q (w 0x1bd43968171061a 0x1dfa396c71903a2 0x185c58cc5b50e92 0x89439686491be2) (w 0xd40e48587046e 0x147c2328be9005e 0x2c3c1eb83d307ba 0x1cb626c84cf0866)))) (q (q (q (w 0x2c3e30b8b190cd1 0x604134872d1419 0x113c25084d90bb6 0x28c15782650eaa) (w 0x99621981bf01d6 0x1b0c07584cf1c09 0x93461980d912ca 0x113a2edc0ed0866)) (q (w 0x306436185db03e2 0x6fc05182af01b2 0x10cc1268c3301da 0xe046f941bf84ca) (w 0x1c020f8c4651466 0x368c19982658e6e 0x11940178035071a 0x176e00083d707a6))) (q (q (w 0x15c6d1803508c9 0x1d1c49b870106aa 0x104a2edc0010bb6 0x1c340f8472d89b6) (w 0x11920f8c0bd0e02 0x6c21986bb1bee 0x1d5258cc6b50eab 0xcac2ed874703e2)) (q (w 0x24dc0f8c4330036 0x35c70d47558036 0x1fd414787bc96e3 0x2e460df82af0fe6) (w 0x31ba5fec6830c2d 0x24a4615c6330bda 0x194c33d889910de 0x313444c8866989b)))))) (q (q (q (q (q (w 0x21e2626c653029e 0x31344398c4f8b26 0x32ac11c8da69957 0xf5c655c3dd1426) (w 0x40453c4ce98a22 0x2ff612a8bfd14f3 0x1b1c00e8017038d 0x52464c4d019926)) (q (w 0xe3a694c2391c3e 0x164c43b4d778026 0x364e0198da29b0b 0x364c2324dab833a) (w 0x1bec35c8103033a 0x364e0df87f28df7 0x31346d7c2390c0d 0xd7a6efc37f1466))) (q (q (w 0x36ac680873b033e 0x370419987030e66 0x16b46ef4d01872e 0x21ba6d5c6530cee) (w 0x5fc10a82711b72 0x9d457e8d290396 0x185c6d1824b04a6 0x1adc361874d0df2)) (q (w 0x194c00d83290d8e 0x35c3eb42158d46 0x1a8c4788dab042a 0x10cc51983550ca6) (w 0x16b469f42158702 0x8e430381cb1a7f 0x313e439856b189e 0xe0462782150ff9)))) (q (q (q (w 0x117c680837f1466 0x6c19485110866 0x9dc69442158952 0x2f43a68c4d0c2e) (w 0x184c564869884ef 0x67c50985850b96 0x15d430d878c989f 0x5fc13882e70cea)) (q (w 0x94c13c8afd038a 0x1d3413b86170496 0xca413986a3189e 0x6c05e86c30d8e) (w 0x181c0f381c485cf 0x184c1c282391c8e 0x313c2c28da3029e 0x15d2680c01b033e))) (q (q (w 0x9e42e08afd1232 0x185c285856b04a6 0x34043a6827710ca 0x28c288844b05ce) (w 0x51436186c70652 0x1adc37c81bf194a 0x10cc2328103017a 0x1ad4403801b055e)) (q (w 0x85423280bd0206 0x10cc1cb849f0952 0x6c0df80a3055e 0x322c195835e842b) (w 0x4046498465033e 0x1da437d8741000a 0x10cc10a85230eca 0x85600d81bf0146))))) (q (q (q (q (w 0x9de27e84ed0745 0x8541e78ce90ffa 0x8566c980a31722 0x128411c872d1915) (w 0x184c1818db085cf 0x1cb60cf82810506 0x313464584db0af5 0x1da43bb82e70e5a)) (q (w 0x14441eb845f0a46 0x37b22bdc4a1097e 0xb9c3b286fb01d2 0x2f425084bf0a46) (w 0x10cc227857b08ca 0x113c25f857b1956 0x2e442888433042a 0x8566c980a3037e))) (q (q (w 0x37e4141819d0d8d 0x373a173c30514f2 0x1b0c0a48225045a 0x40c6528d2912ca) (w 0x6c37d878905ce 0x34741828a790866 0x387c116871085cf 0x2dc42ee8c990f12)) (q (w 0x94c0ce81971a52 0xc1413f8283197a 0x5340a583228af7 0x1bcc0b883228e5b) (w 0x185c32681d10e4e 0x8dc13c8dcd0e92 0x387c0e38225045a 0x1cb465280130032)))) (q (q (q (w 0x113c2bd81031a52 0xc1453c8d1d05ce 0x20122bdc4330a3e 0x6fc5c8857b042a) (w 0x209a10ac2af0146 0x8522bdc8250b26 0x3ba379c1bd0cc2 0xe6a3a0cc9315ca)) (q (w 0x326436381691b6e 0xc6c6d249198036 0xa0c1d3832b0a96 0x40c0ce85db08ca) (w 0x10cc37d873d1232 0x145c5c882af037e 0x1bcc0de80a30a26 0x185a626c01b089a))) (q (q (w 0x38d23a7c74f0ee2 0x1d3c39e835f0656 0x2fc53c846505fe 0x10cc62680050202) (w 0x146428b86611722 0x6f405186f30a26 0x1dc61298e108e9f 0x194419282750c2d)) (q (w 0x337c3a0877115fa 0x31a43a386dd0ea2 0x113c268853d099a 0xabc0df84330e9e) (w 0x1bcc28c85130a2e 0x6f405186611722 0xe9c1c286b48e9f 0x1be4227854b1b46)))))))) (q (q (q (q (q (q (q (w 0x326435b84d102d2 0x67c6498a2315ca 0x10cc5c886f30e9e 0x1bce0de82af037e) (w 0x6223a7c1e51505 0x6223b8c6d90dfe 0x6f45c84a2383ce 0xd40178da29507)) (q (w 0x1c4c37f83d708ca 0x407786d50db2 0x2f946454c4d800a 0x2fc1eb873f1c3a) (w 0x2f967228c9908ca 0x1c3438b86c511d5 0x4c00c8dd70e0e 0x23ae6268be50006))) (q (q (w 0x17fc2f082290c0d 0x1a241188cfa97cb 0x94c13a8e1f1982 0x1e445fe86171932) (w 0x1d1c3a4819d032e 0x136471e86dd0e82 0x10cc4bd864509ba 0x28c25082af037e)) (q (w 0x164c3e64bfd837a 0x28cc05e80ee9957 0x6c1cd89370dba 0x26ac37f8c9c99d3) (w 0x3bc64c86d90c9e 0x6f415781bf0866 0xc7c495873e8db3 0x6fc05184330bb6)))) (q (q (q (w 0x66c6d246ff837a 0x1b2c388873b0e7f 0x391403484650d9a 0x24ae32781c50396) (w 0x1a4232873f0391 0x1b6c0778005017a 0x1c0439d86c10da2 0xc7449581890df2)) (q (w 0x19bc0b4816f05b2 0x7c41d383af0a96 0x145c0df82af0eaa 0x133c56080a30a26) (w 0x10cc5f9801b037a 0x24645c784c883e3 0x6fc06b816905b6 0x28c2898517055e))) (q (q (w 0x2fcc00d81bd099e 0x362c36c44c98866 0xa0c0ce89188da3 0x288c337473f94f2) (w 0x2bf41c082d90396 0x1d1c49b86e50dfa 0x2b04289851719f2 0x152c18c866e9257)) (q (w 0xc0c49583a7075e 0x132465284650e7e 0x133c5f9801b03e2 0x28c21985170a26) (w 0x7c60de82af037e 0x19bc1d785db1631 0x137416d844f1ba2 0x28c21980d701d2))))) (q (q (q (q (w 0x13260de82af037e 0x14327877101dd 0x11941eb8c8a8c9f 0x24ae13d81c48ee3) (w 0x1be457e8a230292 0xf5c35b86c308ca 0x1d9430785231866 0x1bec6e8866b0cde)) (q (w 0x3a426e82cf05b6 0x6fc051843301ae 0x1bee54181f1037a 0x1da43a4866d0a45) (w 0x324c0cb81d11306 0xf5c3278c99017e 0x322a327cca508ca 0xb646e8866f075e))) (q (q (w 0x1b4456081f10c9e 0x6c652846507ae 0xabc37d81bf089e 0x6f405184331506) (w 0x10cc65287708c9f 0x1bec54181f1037e 0x13640de80a30942 0x344c4c1466d8c9e)) (q (w 0x2bf2331c2cb0cc6 0xc8c32481710dea 0x9e413d8663161e 0x67c6f183d708ca) (w 0x89411682370472 0x13643368e1f15ca 0x28c21986fb0c9e 0x2a0c0f881bd055e)))) (q (q (q (w 0x256461481c484f3 0xc046bf823705b2 0x368c5258069060e 0x28cc30b857d0af2) (w 0x1b6467b80bf08ca 0x23ac28f8747189a 0x7c42648645192a 0x1c0c21981bf0a3a)) (q (w 0xabc13c897b0da6 0x378a327c1bd0146 0x387c112822d0472 0x10cc3aa844f0c9e) (w 0x14740f882af037e 0x191464a80a30a3e 0x7c626481bd04f2 0xb9c68e8bfd089d))) (q (q (w 0x10cc13c851f03e2 0x6f40df80a3055e 0x9e6181871883e3 0xe9c06b85db1231) (w 0x5a4268854b089e 0x145c15781bf0866 0x7c410a80a30a26 0x2fc71a42e7837a)) (q (w 0x119428c89370dfe 0x6c652873f05fe 0x145c219844f05ce 0x6fc10a80a30a26) (w 0x6f40f88b91055e 0xcac2cb88488993 0x6c36888710992 0x6f45c88433089e)))))) (q (q (q (q (q (w 0x132617381f10de6 0x325c4388caf1b09 0x1d043a38791033e 0x14ec2668c690dba) (w 0x146428982e70992 0x7c45c882150a2e 0xabc0df80a30de6 0xbc0e440a3837a)) (q (w 0x93461941bf806a 0x338a10acc1903e3 0x1fc2157c54b18aa 0xca439842e78146) (w 0x176e61889928993 0x30644c981dd045d 0x10cc12681f104d6 0x2942327c0d90146))) (q (q (w 0x161a331c63711c6 0x33c43a881a30ba2 0xe541cb85228cdb 0x187c12d878c8da3) (w 0x207c07287c28c3f 0x20940698dbc8db3 0x852379c4330f82 0x343c4b242158866)) (q (w 0x1f040698a610252 0x2af237ac6d9042a 0x29e419289650206 0x2e3c38c46fb8606) (w 0x33e437a839a8dff 0x144c28b83a70a7e 0x9342ed46f58036 0x176e16a81f101b2)))) (q (q (q (w 0x1bd470087d30f82 0x10cc22780a30db2 0x1bd651989368db3 0x1bec37fcac10dfd) (w 0x1cfe40d880b0e63 0x6aa3a0cac31825 0x29e4649830319d2 0x1b5c38480ef000a)) (q (w 0x6c289851719f2 0x23c015474982d2 0x9ac6188ba88eab 0x19ac1d7860f19f2) (w 0x206c40482d50cde 0xc9c0fe83228ee3 0x20ec16a88098dfe 0x1bfc41448eb903e))) (q (q (w 0x6c47582150df6 0x1d2237dc433089e 0xb5433746ff842a 0x26ae40f883b11d7) (w 0x32543378319113d 0x6c4148ca51507 0x2c3e219844f075e 0x2c3e58788eb1009)) (q (w 0x33e43a387490e7d 0x1cfe00d85130a2e 0x5a418c8ca5113d 0xebc64a854b0cde) (w 0x235c40d873f074e 0x6c1308299051e 0x1cfe08f8433089e 0x19ac3078c310b69))))) (q (q (q (q (w 0x235c66589ab05aa 0x1bec37f8293023e 0x33e41cd87470f06 0xa4c08f85130a2e) (w 0x113c00d873f0ee2 0x2c3a44fc0a30866 0xebc2a589ab02d2 0xcc23248d7874e)) (q (w 0x34c5c181290d8e 0x1cc2587c43302da 0x2c3c3e987c30e92 0x145c67c839b0e8e) (w 0x10cc227801b0a26 0x113c1d78a828e93 0x183c1354a838866 0x16c433581871633))) (q (q (w 0x20ec4d5883705aa 0x2a0a37fc6ff103e 0x1f4c3e18169194a 0x1d241d38e010a96) (w 0x6c05182610e7e 0x1bfa39fc433089e 0x227c37e86fb0bee 0x28c67c839b0e8e)) (q (w 0x113c00d85130a2e 0x1cfc36c811f0866 0x8bc18e864e8db3 0x235c36c422f842a) (w 0x193e219844f0e7e 0x1b66147828d1c49 0x1bee3e989430f81 0x380458783a70735)))) (q (q (q (w 0x1bfe219844f0036 0x1ee239fc6d90c9d 0x1cfc4be474982de 0x193c39f87710526) (w 0x28c219844f0036 0x19c64d83328c9f 0x1ce4365880902ca 0xb6c36386b70d86)) (q (w 0x32fa39fcca50206 0x343c1c08af91baa 0x11946588ac1089e 0xc0c14147718866) (w 0x326436a80390d82 0x15f4635480981de 0x29e464986170606 0x1dac398489f817e))) (q (q (w 0x32942918a830ece 0xe5400d866f05b6 0x10cc22783af072e 0x48c39c82b08e63) (w 0xf5c1e984651706 0x10cc227801b1916 0x18a23b5c7c30c9e 0x37442d682c50316)) (q (w 0x113c194876b1ab6 0x1cfa314ce250866 0xf5c232896d017a 0x10cc227801b0146) (w 0x16d41bf86048e7f 0x29b43bf8205197e 0xa0c01c896515f2 0x1dc40948319063a))))))) (q (q (q (q (q (q (w 0x3294232889f1012 0x356c6e88cb105b6 0x18a439f8c8b0952 0x113c00d82610c9e) (w 0xb9a314cac10866 0x18a6314873f8532 0x1cc441685a71015 0x193c05186290656)) (q (w 0x18a6219844f04c2 0x21241a9859910e1 0xa643e9896d0b4e 0x18a441d80a31036) (w 0x166441a46298866 0x322c1eb83dd0b02 0xb543358dd10c16 0x193c051880b103e))) (q (q (w 0x10cc2ed476b8c52 0x18a4051876b0fe6 0x26ac47587308bb7 0x113c32785db075e) (w 0x2122edc4330c52 0x7741904085892a 0x1d42398c26b1326 0x19444c186170346)) (q (w 0x9ec39882c705a2 0xf5c1ee84650566 0x259405184331916 0x1dbc12686d10d86) (w 0x1dae2be81aa8567 0x117c13f82810606 0x5c43cd85de8ee3 0x79c13d83270b0e)))) (q (q (q (w 0x9ac4c9873103ba 0xb4438c477f849a 0x2d443bf879b858e 0x3d404288490ea2) (w 0x12a430b877108ca 0x1bc438682b30732 0x1e4c4b286c302ea 0x7c412687d30fda)) (q (w 0x39407580d9042a 0x206c41d882910d6 0x6c32780a30bb6 0xace2198629089e) (w 0xaca2edc2db0fb1 0x39441146298db2 0x16643e648098f96 0x322c1eb83dd0b02))) (q (q (w 0x18a432786fb0c16 0xe3435a481f9c4a 0xf4c232812301fa 0x207c0698c8b07ae) (w 0x10cc227801b0c9e 0x1bcc3b786d0903f 0x207c1d788eb0b32 0x10cc227801b0c9e)) (q (w 0x323a40fce250c52 0x166437988251466 0x161a379c43308be 0x17e43a883250402) (w 0x16d41c686170456 0x323c361825715f2 0x48409180fd0f0a 0x39437984651706))))) (q (q (q (q (w 0x356c37d8cb101a6 0x207c1cc83970952 0x2b0415982731c4a 0x18a4219844f0036) (w 0x1bce58c866a84af 0xac2314c6290fe5 0x1194380802f0e6e 0x9ac1eb83d3030e)) (q (w 0x28343078c8b1862 0xb541d7866b1ba2 0x95c08f862911d6 0x28c219844f0036) (w 0x201415982730c9e 0x145c28986fe84af 0xace0b587a28563 0x1f7a314c5a71085))) (q (q (w 0x18a435188f10b4e 0x194c219844f063e 0x92c30b431f84ae 0xd4c13886c30ea2) (w 0x18a40c582ef06aa 0x23c43eb46298fca 0x194c25486290d46 0x25b418f843312da)) (q (w 0x6c15882571c42 0x10cc22780d301be 0x6ac519884a8563 0x1b0c18185a70e1a) (w 0x92c619827f0502 0x3fc0c582ef04e2 0x34c158883d0fde 0x1ef4227801b01be)))) (q (q (q (w 0x389412b80a30866 0xbfc6fa42b18db2 0x2fc53c84650ee2 0x2fe0778ca5000a) (w 0x25f4077c73f0561 0x1c2410a80be8563 0x33e43a3839b0dae 0x2fe28985170866)) (q (w 0x208218fc63f0545 0x167c40046298b4e 0x8bc37dc7f70c9f 0xcac2a5831f0c52) (w 0x28c0a280bf074e 0x10cc227801b0cc2 0x1fd42898517023e 0xc7e12b80ef0562))) (q (q (w 0xe9c2bd81030de9 0x35c2a582af1232 0x6c21987db02d2 0x8bc2cf87e8855f) (w 0xe9c195854b0fbe 0xc7c15780eb017e 0x28c28b85130fea 0x113c00d82570cc2)) (q (w 0xac408f843301de 0xabe07787f2845f 0x369c64d823d00cd 0x172c34c431f8146) (w 0x1bd647387d68af7 0x1dfc16382d11305 0x1dc43a8866d08ca 0xc7c64584a90c2e)))))) (q (q (q (q (q (w 0x25943c980eb0146 0x93410a876f0da2 0x1c3435b86ef0d96 0x36421981f10d86) (w 0x198428088ae863f 0x12a42d087e88953 0xb9c18f814f0ffa 0x3643b786d10d6a)) (q (w 0xabc10a81f101d6 0x6c12b822f0fea 0xac408f8433089e 0x5cc3d2422f900e) (w 0xa4c3f842578fae 0xac6051897d055f 0x1e8a18fc9331169 0x57c0ba81790f2e))) (q (q (w 0x8bc07782b08953 0x4a46878acc81df 0x20ec3e980ff01c6 0xac60718b0e845f) (w 0x4c52e85a70f89 0xac43e18e0f017e 0x12fc0518e25045e 0x14f426884cf0942)) (q (w 0x113428b8c69099a 0xa643f840bf81de 0x2fe36c80a3017e 0xf5c3de896f0fe9) (w 0x3bc26c84a11916 0x36f42f0422f900a 0x1ddc0ff80e301a6 0x1da43b785ff0826)))) (q (q (q (w 0xf5c6e485230752 0x19f40a7896f0b5a 0x51417788cf1756 0x3bc25084bf0866) (w 0x53e3298661017e 0x322c1eb896f0f79 0x1fd40a787d709b6 0x2fc11780ef0942)) (q (w 0xb2c19140bf8e7e 0x1fcc36c80be829f 0x8be351831e817f 0x1fd218fc967017d) (w 0x3bc28b8c69042a 0x28c15744db817e 0x1ff418f84db0cdb 0x148c60c876e89b7))) (q (q (w 0x8543b146d18942 0x10cc0f886d11b96 0x1bbe07580be8da3 0x11340428d7b1059) (w 0x322c1eb846501ea 0x1ea429c84a10866 0x28c40584db063e 0xe8a37fc0ef09b2)) (q (w 0x38ec2ff4751897a 0x1d841ee82350f02 0x384c2728dc90826 0x20ec25084bf075a) (w 0x8bc615883489cb 0x20b4272838706a6 0x157c2b0849507ee 0x144437f883b0d46))))) (q (q (w 0xc7c3d48539097e 0xc7a272c0ef09b6 0x1bbc3eb84e50cda 0x369c11a899289cb) (w 0x388c3ef466d85aa 0xc7c37a82e7010a 0x3d40808d7b0cda 0x322c1eb8465089a)) (w 0x128425f80a309b2 0x7c426d853901de 0x2fc272824d0866 0x63f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,544758906216522944908151144581),(18,8707881124070914588813),(20,108312969494662),(61,7969916788280344584325),(66,8301940149613870915734),(69,900812294652559497),(70,68725181653069),(75,108313439240333),(81,66526292647977),(95,77073670124926972247842868),(119,4649124494362695884885),(141,117657945956485),(156,68726725247027),(163,77380661434346625332805686),(164,4161142813),(167,68723637968928),(173,66498963705999737574629509),(179,141304359002224),(220,105014636109975),(223,26391030718471),(232,220455974060076),(247,1017921279804940452),(248,391858251249393671),(257,30239925592079),(259,990910679573176521),(262,1035925232349929606),(263,77380144857966262831538351),(266,1842020082055045173),(275,17114783798),(279,9408979012007419560093),(281,32988368936977),(299,88520953921552),(306,2662693),(315,139103322218702),(316,1819488887966720044),(324,105015844151461),(343,12282175528),(344,1842025579747647513),(345,702640708921819161),(352,1108009767241474203),(353,563017031214342189),(359,68725651234845),(371,92367097618517),(378,1135011022027194523),(379,138551150149788),(381,9445746397715198877729),(394,17047216301),(399,631387505811092807232497819676),(415,990909029500002437),(434,1040445326731427912),(440,8302007728900203028615),(461,224306412503116),(493,38387453479846891496267846),(495,968384434159108228),(496,572019280922140745),(521,37480869804611960045961244),(532,77380144799411771899830473),(533,68010268698602296885641361),(542,14757823148216879308818),(548,9224371956933029240979),(567,999917878962077846),(570,1013428127551529110),(596,8301759996829528211484),(606,9408852908469007302810),(612,8338666980381257408572),(621,77077285709297711644860501),(626,77073670124926972247842870),(658,12913288357382778961998),(674,77380587593328782958895257),(692,26106183779),(701,1153061707239112815),(749,756690507694317608),(753,1148557009375518910),(769,4169450593401734242312),(783,77380661434346622783234227),(788,98967388487732),(807,1646704),(808,14905536733288342437946),(814,9076816018191838306482),(817,9445881516150320717996),(825,138004615635100),(844,1153061708313116862),(845,118211795779737),(858,2804229396311381688324),(859,213856219611140),(860,216055242866692),(861,1992356458997280194564),(862,17531379946473710038433798),(863,118761551708253),(864,213858904293420),(865,222652312633348),(866,3318039),(867,224851335888900),(868,945855437886111891),(871,145689183371308),(872,20937856190116480767862648492599451676),(873,3350793),(875,3252501),(876,824258245731999829),(877,3318037),(878,3350805),(880,3252503),(882,3320765255823988736044),(883,3350807),(884,3219739),(889,563000534983155748),(890,88520954478620),(891,391858252256043027),(893,917576),(894,3252517),(897,3350821),(898,3186983),(900,3252519),(901,3285287),(903,3350823),(904,216057927548972),(905,213861052039244),(906,139103053717710),(907,216060075294796),(908,222105241501740),(909,224854020571180),(910,167679415926828),(912,18610672678221916912980718385530798089),(914,220458121805900),(915,37478951172067865758367772),(916,3350845),(918,6241632285),(919,3350847),(920,18740564052033868079972358),(922,3252549),(923,3318085),(925,3187015),(927,815235653314469973),(928,88859848212345678522023959),(929,3318087),(931,222657145061452),(932,1143993478645817377),(933,217709342736460),(934,27381252195),(935,5963280981679716535897700746731526),(936,77077323026173159754268826),(937,33853465129440271045066768),(938,7231862353554427674757),(939,3318097),(940,38387195229924111663145001),(942,3219805),(949,88859700516782703827542022),(950,138548934582325),(953,3187055),(954,3219821),(956,1148541615004664012),(958,140202833862860),(960,3285357),(963,9445872513899875238061),(966,77380661434359819607163062),(967,14647106647829904506884),(970,232759931426677612220204130308),(972,9408924968811891458255),(973,222105442885678),(974,66498778815166203975770182),(975,9261305965378909757502),(1028,1008905282778824789),(1063,977365238222061640),(1087,463922444504809545),(1088,463924093772251215),(1089,69827377741886),(1090,51682885672982),(1091,563009333223923780),(1092,69825297276990),(1093,110511187443849),(1094,9408812373322977894598),(1095,463909248217432086),(1096,463922444504735766),(1097,572024230469492798),(1098,116011094679721),(1099,1153061708313116883),(1100,1153060609606951132),(1101,1153060609002791125),(1102,8117549265122436989068),(1104,51682885394454),(1105,9445872506202152960213),(1106,34088551882774),(1107,1153061709319864540),(1108,9408839395470833500310),(1109,118211795820677),(1110,1148557009912430812),(1112,77379369779402714337116200),(1113,192970331111500),(1114,1153061709319733436),(1115,64987179143083960426365063),(1116,1040449724912705683),(1117,572017632124526614),(1118,120960709206169),(1119,1153061709319864508),(1120,69827176415287),(1121,1148557008301686972),(1122,2875675),(1123,32989040255012),(1124,123315119533106292343693362),(1125,626473224678613065226743316512),(1126,1153060609002799292),(1127,9445872513898734067869),(1128,12818186272),(1129,1139529467276443805),(1130,121510330744989),(1132,15089679859869974413318),(1133,572025879736934494),(1134,9445872508950931939516),(1135,9445872508949925167261),(1136,972894631259349149),(1137,140200551833772),(1138,8117526769666369167529),(1140,8302007697010741919880),(1141,68726725247029),(1142,1139534415481462938),(1143,139103053660317),(1144,9445872513899069612189),(1145,572010484828921878),(1146,118207768879236),(1147,100615582834820),(1148,117111210000518),(1149,972894631594934429),(1150,119861063303365),(1151,130306960736462),(1152,118761551708361),(1153,1825632288867770111421064421892102),(1154,62126568054816),(1155,572019278774345760),(1156,118761551708293),(1157,69827377725500),(1158,69822679744544),(1159,8117549295912521187534),(1160,69822679760934),(1161,69827377725493),(1162,201766424133708),(1163,33854018585810625662386222),(1165,572010484828921881),(1166,4685936918815998140457),(1167,9445881522749001547998),(1168,900803498021822473),(1169,3320765255821304053764),(1170,2140029502323630850052),(1171,3320792278522472734724),(1172,139100905971886),(1173,2324537477657939705879),(1174,572010484829143110),(1175,34088551882790),(1176,62871706505693199774892168),(1177,139100905914525),(1178,53332622876701),(1179,3320765255824928448516),(1180,51682885673030),(1181,69827377856604),(1182,69822679785510),(1183,9335160511064878760114),(1184,139104127500494),(1186,508960090381426720),(1187,68723637919776),(1188,140204578291884),(1189,68723033899040),(1190,563003283292422169),(1191,62125158744072),(1192,508960089106333704),(1193,4169401049959085973529),(1194,100061396803607),(1195,30240126844950),(1196,68727664943149),(1197,508960090515644448),(1198,38388007008284184792236081),(1199,83015275585544),(1200,508960090515308561),(1201,130300517498972),(1202,218254266122244),(1203,10201243701),(1204,16711606324),(1205,103912238432348),(1206,391858252256043033),(1207,391859901523484697),(1208,201764276387884),(1209,172882053839365383047538598453573272616964),(1210,563017029805252677),(1211,4132561606655657492524),(1212,4132561614353581309996),(1213,15053115190025522962517),(1214,12080840789),(1215,436899746289025041),(1216,508960089106333764),(1217,217707194990636),(1218,495452588020785190),(1219,328801260268757017),(1220,103915996954781),(1221,68725651431484),(1222,563000536661000252),(1223,900805693085909017),(1224,1747420847360221188),(1225,18135842874295424141901830),(1226,8117414157133615865989),(1227,1139548159443697837),(1228,756683907134595081),(1229,29140279623709),(1230,69825297104947),(1231,436895898602676292),(1232,14351814601070975533060),(1233,4827785482278566801817606686490711),(1234,122602056810528),(1235,247715573369208839),(1236,141304224751742),(1238,9445881522749001547966),(1239,117651435364375),(1240,6715317457704702353462),(1241,38387896282777701094899756),(1242,1139529467276443854),(1243,572010484829126688),(1244,99516876472454),(1245,391851654179504153),(1246,47833453846550),(1247,7674552683927042113669),(1248,83016819294246),(1249,572010485164728400),(1250,131954817900625),(1251,120960776315013),(1252,7969952822020266737717),(1253,9371909852130196578344),(1254,9224480046622218576019),(1255,56826191981866681509355545),(1256,1135039063399170237),(1257,33854018585804027250196524),(1258,8191327264458348617881),(1259,4649007398023202455628),(1260,9664471073),(1261,10469679157),(1262,32988100558865),(1263,16711360566),(1264,508960090515800137),(1265,16711360564),(1266,139644487065687),(1267,120960776314949),(1268,9371959420870940672028),(1269,118761685950660),(1270,32988570296345),(1271,68722698199065),(1272,328789163828887577),(1273,60480052420678),(1274,495452589698629654),(1275,572019281995890736),(1276,819740899793092633),(1277,508946894765039624),(1278,572024230469492830),(1279,1144046259566682280),(1280,77077544414117043620905126),(1281,1135012122142802076),(1282,74357239914028594649227462),(1283,9076811514592278274246),(1284,972895730301067411),(1285,118209782145156),(1287,129757539246117),(1288,463922444504735782),(1289,495452588557656105),(1290,67627347927110),(1291,69827377872990),(1292,77380144799411771631329440),(1293,118761551708325),(1294,9076870067985173766183),(1295,9076838540034976899143),(1296,118761551593565),(1297,1315111018065862660),(1298,9076811516241478590614),(1299,508960090381426713),(1300,108307264643080),(1301,77380587521266241387331744),(1302,1067447680156934276),(1303,9408852906269715513494),(1304,360328106927792145),(1305,463918595878494230),(1306,68009493737162027396350088),(1307,495452589698654246),(1308,109407715909714),(1309,9408852906269715611798),(1310,572019282331623472),(1311,9408965512753543889007),(1312,131951059410985),(1313,38387564200843729929953321),(1314,6494006103054195196039),(1315,1139534415280120018),(1316,9445746396616224669791),(1317,69827377872958),(1318,1134992877668343840),(1319,1135007172124975158),(1320,77380661402831873436532908),(1321,1135033560404377661),(1322,1135017067729715261),(1323,138004548583588),(1324,7047444454062500708488),(1325,3136320334185749331972),(1326,508960089106317320),(1327,9445881522749001416894),(1328,1787959290313760772),(1329,69825498669118),(1330,1837530776884428881),(1331,391853304319385607),(1332,19042611016973841802141704),(1333,9445881521099733065823),(1335,4685972947612547407904),(1336,62126433837088),(1337,212944427136656475319624056836),(1338,3173083187703512612868),(1339,4575283472122610548780),(1340,47832917008403),(1341,34088551653395),(1342,53332421550148),(1343,572010485097168925),(1344,572010485097603104),(1346,633902378470248625024578281678),(1347,1148540514956067020),(1348,65893393982526506971316364),(1349,391851654649405465),(1350,103366241173541),(1351,1153060607593251003),(1352,3099287206958198734852),(1353,463924642386993193),(1354,9408812373322977894601),(1355,222653050986502),(1356,69822679752751),(1357,247725470047715335),(1358,572019281996038214),(1359,508960090381459488),(1360,328785314934104086),(1361,563003285440167968),(1362,120960709206217),(1363,68725651243067),(1364,9408965508355497582782),(1365,69827176046639),(1366,69825296998447),(1367,9150431836806961201304),(1368,33853243727977340482420752),(1369,1040453574143418569),(1370,9076798001594171465878),(1371,9408979023553701462238),(1372,9408979020803647135934),(1373,463909248687333417),(1374,30239858483222),(1375,68725651152941),(1376,8389361723),(1377,56631425687559),(1378,463924644064911433),(1379,463924644199129120),(1380,105007051849766),(1381,1139510223473852580),(1382,307037240588845604125068541956),(1383,9445872497403912167588),(1384,69825297080375),(1385,8523595835),(1386,120960709206212),(1387,12684083232),(1388,360328107062009881),(1389,572024229395554336),(1390,69827377455136),(1391,436892599463755784),(1392,3099287206958534279172),(1393,247720521641435143),(1394,2751774725),(1395,105011884277854),(1396,572024229395554366),(1397,69826370846779),(1398,139103053717532),(1399,9408979020803646873781),(1400,1148557009375428796),(1401,9076653868811559428119),(1402,4685936918815998361673),(1403,4132561614353581310013),(1405,68725651497020),(1406,222105241526313),(1407,69822209974304),(1408,1148557009375109293),(1409,4648863265240792809516),(1410,9408947493957323702462),(1411,9076798001594171441302),(1412,38386863166017186210103340),(1413,50583642480708),(1414,9335115471767049961629),(1416,116004651442244),(1417,131400163344478),(1418,999917878961037335),(1419,108306794856456),(1420,67623992074276),(1421,68727664771101),(1422,68727664812061),(1423,1824027674583752780),(1424,1783495277937418316),(1425,136903963369685),(1426,563003286044188704),(1427,563003284902903825),(1428,68725987065885),(1429,9076798001593969074199),(1430,9297978721614351212598),(1431,981902929958609095),(1432,68722698330144),(1433,8523395679932774949014),(1434,1080995317645164735),(1435,1144052860663341242),(1436,8191327264457543311495),(1437,8523395679932774531204),(1438,8117490733720645378193),(1439,963856087936311321),(1440,1144046262788169902),(1441,15053002578593220976646),(1442,436892599463739424),(1443,328780366661992455),(1444,99517749035069),(1445,2988701341748555882518),(1446,12027664488512367419431),(1447,33853944681730844303654916),(1448,56628540227631),(1449,463901001544548359),(1450,2089231806845364757556692634509316),(1451,56631426162767),(1452,7674638256168252850309),(1453,1148538315999994054),(1454,5172623582532897679568312717508646),(1455,68727664902197),(1456,1076486768202145926),(1457,131405062922374),(1458,119859250946199),(1459,515044718053547161499015979150),(1460,69823015346208),(1461,77379554490087314904653984),(1462,905307647540011140),(1463,9445881522748464226476),(1464,418881499824365574),(1465,1139534415280120004),(1466,40878426359450087458638502489129951382),(1467,74357129233564152391721113),(1468,508963389319012425),(1469,572019281996005438),(1470,1153060607123431581),(1471,120960574890137),(1472,572019281391935567),(1473,1842020078028251140),(1474,1148557009912316094),(1475,123709823819977),(1476,123709823836373),(1477,563003285842878496),(1478,4612194978516762697760),(1479,68725651120160),(1481,77380144799411771564171424),(1482,436899746758762521),(1483,1013430876733325465),(1484,990910679573143685),(1485,77077913344508114605703313),(1486,76473450434700800018350225),(1487,66498963782546637051805829),(1488,8302025743298712903840),(1489,9445881516150522241214),(1490,8523368657784919343254),(1491,9335178530960543547549),(1493,45943830283361617287807000),(1494,1139548159443837116),(1495,9076770979996205965462),(1496,118761551708365),(1497,9408879927867479834831),(1498,34087612186641),(1499,131398552535110),(1500,69827377741879),(1501,572024230469492791),(1502,1013428677710028996),(1503,9076798002144061571207),(1504,9445872500154839007445),(1505,633902378359595187678180262094),(1506,633902378359608698477062373582),(1507,572025878663061559),(1508,1139528917520195737),(1509,1130525566757953671),(1510,123709353959581),(1511,68010268698602297154412704),(1512,572025879736934462),(1513,77380661308244735987212496),(1514,120960776315027),(1515,138554573168781),(1516,117111478493331),(1517,69823015346224),(1518,65289669010057028514816133),(1519,69822679760918),(1520,69822679785494),(1521,572004985123282969),(1522,906210194089666827543739220009),(1523,9076798003793396162695),(1524,62129789599785),(1525,1139543211976859805),(1526,1148557009375109277),(1527,53330475188253),(1528,4990042282019735149658621567631494),(1530,9076622340864584368191),(1531,9076798003793396162710),(1532,130299711848496),(1533,76473782453557429774450736),(1535,1139543211977179324),(1536,7932955736241568268438),(1537,140204713058524),(1538,1148557009039925461),(1539,30829748465705265861550086),(1540,2951807851952473432101),(1541,423386197419933718),(1542,1013422626637562001),(1543,31131869222128982473883652),(1544,1837528577726980174),(1545,88859848212345678522023942),(1546,4612235519709502054470),(1547,10201341985),(1548,224855832567814),(1549,563003285440069692),(1550,959366236768223379),(1551,123709689569481),(1552,423386197889835033),(1553,9445872513898734149806),(1554,8302034750497363517593),(1555,1017926228882333860),(1558,563000534983090213),(1559,131957436235919),(1560,563000534513369133),(1562,12027736547755672788998),(1563,121504558719036),(1564,9408852905718818726041),(1565,3006791),(1566,1139534415213011097),(1567,14430150857),(1568,1139548152262303761),(1569,490936345016475718),(1570,1153061705090981983),(1571,9261373532570748764310),(1572,572025879535558743),(1573,563003285104230429),(1575,77380661294669605875671081),(1576,117112082866329),(1577,1139548160853287132),(1578,508960089911697440),(1579,1148557009979580604),(1580,9445872513899069669533),(1581,9445746396616225054880),(1582,105181121517887267174752284),(1583,4685909891720273322016),(1584,77380144799411771630887057),(1585,139103322169557),(1586,1013428677710069917),(1587,68727060406304),(1588,1837521980522930254),(1590,463893304023654407),(1591,9408979023553500029150),(1592,423386199433338905),(1593,1153060607526084765),(1594,1153060606586691772),(1595,47833453633555),(1596,463918595274121235),(1597,33539064520742),(1598,463901001477644326),(1599,495452590436966473),(1600,9408979012556504359090),(1601,9445872508950931742893),(1602,77380661380305078736593041),(1603,10846928735012546469897),(1604,423386199231766547),(1605,4649011904371877331020),(1606,9408839397120100843670),(1608,2535511675048994654128691340165124),(1609,47832447107091),(1611,13503584176538181550119),(1615,1747425245675167748),(1616,139652338819167),(1617,9408979025203304448222),(1619,9335178530961348853917),(1620,9408852905719624155286),(1621,132501352529944),(1622,62127776063527),(1623,37480869867659605177909324),(1625,84023517582450822507331602),(1626,999917878961823879),(1627,999917878961578119),(1628,8523409192380991725769),(1629,69826371084375),(1630,572017629976780822),(1631,30830486416546749686530052),(1632,38386900045993434027507756),(1633,123709689569425),(1634,124809335447748),(1635,53332622811168),(1636,30829305680793252013326340),(1638,191870819483724),(1639,307037240588872628475169177628),(1640,1144037465621504206),(1641,463924642588205063),(1642,21761550277852453192908804),(1643,21762140573662811898560516),(1644,17531416839961858464342022),(1645,1148557009912447198),(1646,508967237542551600),(1647,1819487238497837088),(1648,436896997912944708),(1650,495452587550908438),(1651,999917878961954963),(1653,8191327264454791602311),(1654,29017651170518961356374044),(1655,572024230469533775),(1657,103915929854108),(1658,7933005263191407771793),(1659,1918587497651042828292),(1660,1783478785128718412),(1661,13503521126143398363185),(1662,77078245480485829779841196),(1663,222854899623056136557652131844),(1665,391847256133115929),(1666,459421593857802316),(1667,463904850171043881),(1668,309519165997544756920166334510),(1669,463901001410486280),(1670,2324505951910792208401),(1671,391843405828792327),(1672,549493036447842323),(1673,1787996129121157170),(1674,423386199232012307),(1675,7969700589106730508424),(1676,77379554490085665703985309),(1677,572008833883758630),(1678,572013783363805225),(1679,224854221955118),(1680,4685936917166730846270),(1681,53330475089945),(1682,572013782222954537),(1683,179771359150084),(1685,161082346160172),(1686,68726725238869),(1687,1004372540053184550),(1688,328789163828871193),(1689,3468379745757845430296),(1690,279808000370424894123485380652),(1691,69827377856572),(1692,572025879736934455),(1693,4685981954812607651913),(1694,255033179546553315131432206361),(1695,124257968168997),(1696,27203708975707365537005572),(1697,68723436593188),(1698,34088820334630),(1699,572024229798355023),(1700,3099395315889243996164),(1701,314465485176787228646323568644),(1702,68725584339012),(1703,436891499951816712),(1704,8523726907),(1705,360328106927792153),(1706,143617668984422448746939432964),(1707,62126568210473),(1708,105010944245801),(1709,68726725271643),(1710,423386199433158681),(1711,15053106176229332729888),(1712,68726724976693),(1713,1639378441399312428),(1714,14610393325660497461292),(1715,27203708975711765798461486),(1716,218254266146822),(1717,62126568210477),(1718,68727060545581),(1719,508967236401504301),(1720,62129789599789),(1721,436895898468458528),(1722,30829748429675369062522886),(1723,43985364615173),(1724,563017031214809165),(1725,52232104517700),(1726,108308271325257),(1727,222109872152620),(1728,4685981961960171290686),(1729,572019281995743291),(1731,238713322386726929),(1732,67627347927078),(1734,3800452665382795665449),(1735,14647106637931078631428),(1736,1783460090746355756),(1738,2140029502325107499012),(1739,56630687752199),(1740,56631426015279),(1741,2287666511357753573417),(1742,508950742452011053),(1743,53330475032593),(1744,1787975784867184646),(1745,10773132748769539981316),(1747,62128782958640),(1748,2619671861042153185284),(1750,37936372719621),(1751,62129655382057),(1753,15089828495700107870212),(1754,9408979023552627589310),(1757,274745968568901640),(1759,52232909922372),(1761,69827176546359),(1762,572025878461669447),(1763,572025877991931983),(1764,37480242601799905253621788),(1768,68725584339004),(1769,14610258207224705490976),(1772,1013431426824650909),(1773,123709890871453),(1774,216195324518277137),(1776,77380587593326032837394460),(1778,76473265944723366846775390),(1780,4501469469831491633191),(1781,76471273520688934880198684),(1789,4685936904520669257750),(1790,62129655382033),(1791,2988696837048477204484),(1793,1148541615004565708),(1797,722976025442998593239973699588),(1798,8389492795),(1807,3221561349),(1810,756688308402839637),(1812,3136189716049170718726),(1813,123705863905296),(1815,15053115172981817532478),(1816,490917101146767368),(1817,1153060607593250939),(1819,9408695262138332397718),(1820,1783487578738401321),(1821,1639378441399410732),(1822,1783494178157273166),(1825,563000536124137532),(1826,243207575561093124),(1829,123709890199580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b42336c76b0c2d 0x136c29c80ef063e 0x2fc07580bf09ca 0x357435d40bf900e) (w 0x11842a3801b006e 0x10cc44280bd089e 0x1f0414687c281df 0xf44634431f9c4a)) (q (w 0xc7c0b682b10a92 0x2fc21980ef08c2 0xdc0728e2881df 0xac6442843308c2) (w 0x39405f8d3301dd 0x31c43de40ef81de 0x3be05f80ef063f 0x297c4d683ef0a69))) (q (q (w 0xe9c1bf86b489b7 0x150c22780bd0036 0x22142198461006e 0x14d614c87f289cb) (w 0x28c07786b58fe2 0xc6c0d5892e8d77 0x2012368c6050456 0x1bbe05f84e5099e)) (q (w 0x200237fc16f12c1 0x139425f876b9806 0x1aea377c6ef017e 0x2fc077811f1a66) (w 0x22041ec86d081df 0x31a45328dd30e0e 0x3b460c89650d72 0x28c37780ef0202)))) (q (q (q (w 0x118444280370982 0x2fc27286bb0866 0x13964fc87c281df 0x1fcc35dc6d90fe9) (w 0x1fcc39f80bf063e 0x1b661a68b708da3 0x1c62377c0ef0ff9 0x250239fc993058e)) (q (w 0xac23b7c52f0a52 0x1ffa158c6d1017e 0x1dde1a987718b32 0xac605f831f0561) (w 0xe8a053c0a702e1 0x1ddc3fb4171884e 0x3d405187f1010a 0x1bbc21984610dea))) (q (q (w 0x1b4407580bf110a 0x1fd2042c2b101de 0x21440340bf8526 0x3be2e88604810b) (w 0xac6181822b0649 0x6aa18fc23d1335 0x324c53c86d18402 0x2e0c1e8839a8ddf)) (q (w 0x38c2a48a81198e 0x19b23bfc5190242 0x9fc14086830616 0x1b6411a84128cdb) (w 0xcc41af85dd089e 0x1c443a1879312f6 0x1c3438787170d72 0x94c01c81ab0e0e))))) (q (q (q (q (w 0x9fc141857f040a 0x1b662198465197a 0x1e5e19780130715 0x35da3d1c32f19fd) (w 0xcc41af85dd0806 0x1c5c35c87430f26 0x6ac383870d0e1e 0x192c1ec857f040a)) (q (w 0x2304080868d1a36 0x118401b80a3060a 0xcc604288850866 0x1ea606980e30d8d) (w 0x147428c80a30db1 0x2141828a790a3e 0x1f6e4c482708db3 0x1b6440fc0ff0f79))) (q (q (w 0x175434446d98d76 0xb9c14c86d89047 0xb9c19886ba85cf 0x1aee4b382e78fe6) (w 0xc8236cc1e704d5 0xb0c6bf86890bf6 0x209632282d50cd2 0x20a63448cfb0641)) (q (w 0x1fc43fa82930d75 0x2aac19046bb8146 0x22be2ea8600913f 0x36407689651c79) (w 0x3b449248d7889e 0x79c30348e781b2 0x9fc38788c89233 0x10cc22f83530cda)))) (q (q (q (w 0xea41c348c9849a 0x1b1c3d1839b1283 0x232423287970202 0x1aec21981f10146) (w 0x21428f851d05ce 0x185c2be835e8f2f 0x9fc38686830e86 0x147c22f866d0502)) (q (w 0x80c05383248afb 0x1cfa053c3051532 0x29e053873105a2 0xed437886cb00da) (w 0x259435b86c30752 0xc1446b80ed1b92 0x1474226824d01d6 0x15f423281010a3e))) (q (q (w 0x21412681f10f2e 0x1aec21982e70146 0x14643cb857d12de 0x10cc0f8824d0146) (w 0xcc435d82e7010a 0xc1405343b58d76 0x1b41d883a7049a 0x147428f87a30736)) (q (w 0x39404280a30a32 0x1b0c10a80eb089e 0x1adc36589650de2 0xed406c81f101da) (w 0xcc417386bb0866 0xa343f9406d8d76 0x28e06f87bc810b 0x29e009801b14b9)))))) (q (q (q (q (q (w 0x10cc442877f08c1 0x108419d839283e3 0x28e05187d6842b 0x22d2173c511147d) (w 0x1aa462c43318d3e 0xed628c88848763 0x5b44b68b4b0a95 0x5bc4bf457d81fe)) (q (w 0x1aac21685648cdb 0x1aee2e68a148d07 0x220a365c5c303b1 0x16bc68446f18a32) (w 0xed23bfc6470e7f 0xf54300479781fe 0xbac13848858c0e 0xf1c257850a916b))) (q (q (w 0x227e183889e9193 0x1d9a457c22b115d 0x250e29188d792ca 0x25861c580310b09) (w 0x25be26c84c70dc9 0x16ee2f285bb0c11 0x24924bdc4250ac9 0x103c302497f834e)) (q (w 0x27e61f383a29357 0x283617f83031249 0x8ba13cc2ff04f1 0x10941d1422f8a02) (w 0x29b61828b7a947f 0x158a541c2971069 0xd4c49c4af9892e 0x1d663ac84609273)))) (q (q (q (w 0x297a587c401071d 0x297e329869507de 0x1a1a5a5c10308c5 0x3ac3f34b719c66) (w 0x232646488be9723 0x27f25d4c5c1117d 0x16fc0ec4bf38c16 0xbc42f38b6e97fb)) (q (w 0x5843f24c299266 0x30ce2ce88029857 0x13d632a84f50cf9 0x1f32626c5011185) (w 0x17cc4d64a839506 0x2c4108824898b3 0xffc2a44c6b8172 0x323e361879a98e3))) (q (q (w 0x19da365c6570d95 0x1fda64ac5c10a12 0x380c2af4c998b46 0xc146834c9b98b6) (w 0x32962ca87cc993b 0x1182658c3050fe9 0x2d2c5414ccb86b6 0xeac53b4b4b9996)) (q (w 0x338e02981289997 0x2fa20f8c51903e1 0x24e43ff4ce98b96 0x33a465149398b2a) (w 0x33a602b87a29947 0x14444f2862f1945 0x1fc449c88010812 0x328e0bb80b69273))))) (q (q (q (q (w 0x33c624b81750ac9 0x24cc33d86cb0cfd 0x316c701878c8d97 0x18bc24b829702ea) (w 0x32541d882e90a02 0x297c62c42e98ca6 0x1e3615b82f28763 0x1f5c3fe82e912cd)) (q (w 0xba649c880701d6 0x1d6249cc87f10dd 0xd54496475986a6 0x13041f0839b1832) (w 0x1ff42198d3b099a 0x292252fc2e91002 0x1fa449c850102ea 0x7e43cd83209273))) (q (q (w 0x2a0c36186cb060a 0x157c288887f1696 0x3b4219850102ea 0x8e424b80e501b2) (w 0x1f9c3ac87dc9493 0x125c14b89391492 0x3ac52f859512fa 0xba63f882e90866)) (q (w 0x1ffa24bc23919b9 0x10cc57a87598b2a 0xba435489a90ffa 0x24e6115879a85d3) (w 0x30cc64c82e90fe5 0x26a62e78d3485d3 0x142421180930799 0x200a19cc5c10672)))) (q (q (q (w 0x5bc1934a4985d2 0x2a0e0c0826a94bf 0x72257ac4b90285 0x1bc0074b4b80ae) (w 0x32e62408cb898b3 0x2752646c5311919 0x1a9c64249d588fe 0x15163558544990b)) (q (w 0x30a267ec63719f9 0x96430f4c298d42 0x31f60d18c7c8c3f 0x240a377c0050ddd) (w 0x296c648490386aa 0x32460b4832694b7 0x248e201805d1245 0x1ffa665cccb0c09))) (q (q (w 0x8e44004cff923a 0x19fc32b8bfc9a03 0x300a5fec9330cf6 0x18941454d0984ee) (w 0x173465f4d298c32 0x7a43004cbf8ba6 0x30ee61d85dc9a67 0x248e1c389230715)) (q (w 0x1eea69ac9710bc1 0x326269dc16902da 0x7c441e4d5d86fa 0x35de0cf828083e3) (w 0xed440e8aa11095 0xed60b681f101fe 0x1f543e1891d1949 0xed614883b50f7e))))))) (q (q (q (q (q (q (w 0x219c521859510c9 0x204c43688330b3a 0xba414883b51086 0x33fa148c2971aba) (w 0x201c3f887f50b2a 0xa4640182910ffa 0x151c28888d11709 0x1674400816d0472)) (q (w 0x1a7c32988cf097e 0xa4452480a30f7a 0x200c3f88a49053a 0xed603c81328523) (w 0x1f12148c2910ff9 0x15bc33f48cf931e 0x1aa428082ef159e 0xa7417482910146))) (q (q (w 0x3ac3ee429185d2 0xec415b8312853b 0xa4440142b799e6 0xa4414f897c8523) (w 0x1f3406f87e685d3 0xa4414d82e88627 0x8ac38d42919006 0x32543be42e9846a)) (q (w 0xa46036829091a3 0x4a42a580331bfd 0x5b407f896d0afa 0x10cc227801b01a6) (w 0x24a454781d88867 0x73c16389928afb 0x263e6bf832492fb 0x1d1c61a84a308c1)))) (q (q (q (w 0x122c5b944a38e86 0x1e1c4534a43867a 0x317c2a447878ca6 0x119c65f88ba9493) (w 0x6cc0ec4a8f8a32 0x16b42fc8de4959f 0xc8c49c8324970b 0x1b0a61acd7f1273)) (q (w 0xd0c2ba4ca58306 0xfe43ca4cbf8b82 0x357611a8d7e99ff 0x361616482d70e31) (w 0x35761918d5d064d 0x30d46ae81cd0f35 0x30d41fe84a2986b 0xc745fd4d8b8a32))) (q (q (w 0xe42334bfb858a 0x25926c9c1030502 0xf8c1d14da580ba 0x13e45c387f69b57) (w 0x190c58989a29b63 0x190c57386210c4a 0x2b9e52087f09347 0xfdc3f88d530fed)) (q (w 0x2e760bb8b9c9627 0xa9a6dbc2370395 0x6cc3654db98b32 0x37060b683229b7b) (w 0x25ca6e4c0dd0fad 0x10e465d8a63060e 0x25ce28c83f90f2a 0x338a6e5c3a70715))))) (q (q (q (q (w 0x3f45a34ce381fa 0x373632a8c52968f 0x263a6dcc5951b71 0x263e6ae823905ae) (w 0xc9c191830115f9 0x374e22483a29b9f 0x23f26eacc2911bd 0x8c0584dd78bd6)) (q (w 0x6044c14ddf804e 0x10e42314de384d6 0x3c26f3c51d1bcb 0x35926f6c6b70daa) (w 0x100c30386050b66 0x2a3a6b2c74b1c72 0x10ec68a4a8f9c8a 0x37be30a826a9a2b))) (q (q (w 0x15c2338035129d 0x10ec2314df186aa 0x32426f9cded1c8a 0x14646f88df305a6) (w 0x1fc26f8c2391c3e 0xfbc2ae4df58472 0xe3c2c883f711fa 0x6dc09980510082)) (q (w 0x1164194863b021e 0x9c44e4df7891e 0x189c6fb800e9bf3 0x11043eb81751bf2) (w 0x123c22c84530886 0x2b9c4cd4dff89f2 0x23e2573c15f02f2 0x110422c8ae71bee)))) (q (q (q (w 0x123c31384430526 0x13e424784531bfe 0xe8a47ccdb90ffa 0x6dc2c8804f07e6) (w 0x3c03a836d066e 0x24ca1b6c63b0fbe 0x329c0db85910bde 0x18ec020856d11fa)) (q (w 0xdb40ba8133001e 0x110c313862316e6 0x1f7a1b6ca470882 0xdb419f802311d2) (w 0x1fda1b6cb7309f2 0x43e087800f067e 0x291c22184f906da 0x36e414888f9109e))) (q (q (w 0xbf46fa814886db 0x18ec00781b70516 0x4ca653c4430c56 0x2002573c02315ce) (w 0x43c1498ae7194e 0x110c5b984f91b72 0xfcc027410f948e 0x213c087836c809f)) (q (w 0x1ff46dc829111f2 0xdcc0278590821f 0x43e08787f2809f 0x2004715831f0de9) (w 0x13c47e431f82be 0xd1c00781af00e6 0x110c313861d16e6 0x36e42478a470882)))))) (q (q (q (q (q (w 0x4720d7c10f0546 0x123c523844308b6 0xee44fc411d9b72 0x144418f855c86db) (w 0x1242c8836d08c6 0x189c220811d0096 0x291c5b9861d0862 0x36e424784f9021e)) (q (w 0x1263f981af01ea 0x1ff2087c1031535 0x1262ca85930092 0x141c33d8dbd1345) (w 0x2a3a08ec5190fae 0x9446f88e1f0062 0x8e413581cb038a 0x18dc44d84da835f))) (q (q (w 0x136e1268d7686db 0x1822427c61108c1 0x18223dcc7b9083e 0x1f7244dc5bf03da) (w 0x1c243c548f985a6 0x13e42208b969347 0x67c1a989ba93f3 0xf9c44b8b969377)) (q (w 0x2a3e297848f0ab6 0x17bc0da83730b21 0xdce06e87dc836b 0x2a2c4fa82fd0af5) (w 0x2a3c1d1457b81fe 0x13e45e049f993f2 0x320c2be4a8f891a 0x15ec28884668afb)))) (q (q (q (w 0x16f41d1457b81fe 0x2b9e6c28cde9537 0x100426ac4d50a95 0x320e11283249783) (w 0x26ca573cae70606 0x329e21c864b10fe 0xd7a6dbc0631b6d 0x15fc10283d91876)) (q (w 0x1a344ce827d125a 0x23cc18281031112 0x387c6f948f38a32 0x1b9416b8232933b) (w 0x331c53f8c5f1562 0x8ce28c8ad30a92 0x34a2558c3071905 0xbf440580f5032a))) (q (q (w 0x1a2c46088911422 0x22c44e58815101a 0x37ba405c64308b6 0x3284508887f0382) (w 0x21cc42583530716 0x88c30441c188b6 0x28462a4832707ee 0x1e9220fc41f0f49)) (q (w 0x182417986cb0486 0x28440b7841f1136 0x70428c86870b96 0xca419e88fd1016) (w 0x1984130859308ae 0x188c2dc8c030bee 0x226432a86570c86 0x1ee20e0c8cd058a))))) (q (q (q (q (w 0x17a41938223046e 0x37840b4845711fa 0x1984458882b0afa 0x188c60185b90bee) (w 0x233416288990caa 0xbce0e087f28487 0x284420fc1690fad 0x2df428c86870b96)) (q (w 0xb140e0824305e6 0x16e444c88cd0c86 0xe8c2f288068383 0x152c11183f70c12) (w 0x2bb40b482c5064e 0x12fc28184f10b72 0x22fc40342438382 0x151a121c5b90486))) (q (q (w 0x12fc1218519083e 0x7063fe81c10a0e 0x1802121ca390725 0x29dc37282f38412) (w 0x263c53f874689e3 0x1c343a7457d998e 0xdc6c584a30e4e 0x7060e088008947)) (q (w 0x21fa2f4cd151bd9 0x9aa3a7c9fd0c1a 0x34541268d93194a 0x329c20847b984f2) (w 0x35fc62f87570e8e 0x8dc1918549198e 0x202e28c8327045a 0x331c53f8c5f0e8d)))) (q (q (q (w 0xc8c1168d7f0a92 0x1fc244cc519064e 0x226e0e082c514e2 0x1ee63dc824d1505) (w 0x18042e582271359 0x201c113c8a70b5a 0xbf43dc8aed0472 0x1ee63f982390642)) (q (w 0x2fa42e58699100d 0x5a43dc85110a7e 0xb1411c832105fa 0x229e5be87d68f73) (w 0x18123dcc1690f72 0x22c62e68a3d1ac6 0x1ffc466c5970fed 0x1c6c3c288b11be2))) (q (q (w 0xa4433081af0302 0xc1c5ed851915a6 0x1fc411c83210f72 0xb140e0889b02da) (w 0x226c0b488a70fe6 0x18046228546835f 0x22fc33d85ad097e 0x82458147b98ca6)) (q (w 0xbf43dc88069137 0x201a3dcc239064a 0x5a4576867b0ca6 0x7040d787f10f72) (w 0x118c25184608f73 0x15f46678a3d0872 0xc1425f83fd170a 0xc942a38cc70a92)))))))) (q (q (q (q (q (q (q (w 0x19845388ab112b6 0x146456982390522 0x1fd408e87fe8947 0x2dc432185cd1182) (w 0x128c0b485190cf6 0x1fc4251816915da 0x1ff40d781c10f72 0xc8c11a8278823b)) (q (w 0x36c3ca41af864e 0xc1c5568d228383 0x152462f81c10466 0x20744e58a7f198e) (w 0x5a422d85f70d42 0x128e20284d48467 0x15f63cd80e10d85 0x118c07c8a63060e))) (q (q (w 0x333427347b98872 0x263e68a8db2914f 0x1b1c4c788a11b25 0x29fc584498f9a2a) (w 0x226452482d71562 0x292244cc1690a32 0x8b44d949ad8a32 0x26b44b9887f1c3e)) (q (w 0x118c07c816d0a92 0x1ee440549738a32 0x10e423180fd02da 0x8b419347b98a32) (w 0x8242ee49cb85ae 0x183444485dd8d0e 0x10c403a82429113 0xcd2121c451001e)))) (q (q (q (w 0x10244a8838700ba 0x17840e68a7692a3 0x1e244a8835317ca 0x32bc38987170e66) (w 0x52c2a149518812 0x15ac2d54a118812 0xca42d6817f0aea 0x18c51886070396)) (q (w 0x1ef2518c37d0476 0x141c22c416382c6 0x212c3f7833d0922 0x2dc631385749473) (w 0x119a3b5c95b0ed5 0x21fc1a986110e82 0x1fc444c88068e83 0x20023b5cbc10ed6))) (q (q (w 0x198460187f112a2 0x145c28c8bc10522 0x1dac650876b0a26 0x59c650476b88b6) (w 0x12fc2a585470812 0x14e408e845b0ed6 0x144c26285468ed7 0xbce53b82f292a3)) (q (w 0xc9416b82c90e36 0x8e45388a6507fa 0x212a5c2ccc70a92 0x2e1442388990d42) (w 0x2f964a88661198e 0xe4a3b5c76b0fed 0xcfc1214c3b96da 0x151c2a484bf07ee))))) (q (q (q (q (w 0x90e5ec8491067a 0x59e29c81670239 0x361219fc59f0d61 0x1d1c19282d705e6) (w 0xbce3f8823914e2 0x145c19f81670946 0x19844a8876b0486 0x90e29c811d0c7e)) (q (w 0xc9a19fc5931029 0x201c4d9822d1b76 0x118443f8383067e 0xfe46678439094a) (w 0x1ac412182910cc2 0x331c29c811d0c7e 0x185a19fc5490a8e 0x15fc2bc81c504c6))) (q (q (w 0x164c4058845062e 0x32ec14784611042 0x20b421c84a514c6 0x28e44d688f3199e) (w 0x1524663833f101a 0x90c14886610a8e 0x47431f81670d62 0x116c0b38ca10a72)) (q (w 0x98e4ad87f682cf 0x36bc3f8433f82ce 0x10242a588a70766 0x144c3fb82910cc2) (w 0x90c0b3833f0a2e 0x59c5768b7e82cf 0xfe40e041678486 0x1efa0e0c8470f9e)))) (q (q (q (w 0x33fc5f242338466 0x8cc44c87d501b6 0x15244a881c10d42 0x14e408e864f198e) (w 0x2e0c09441c182ce 0x2f0403280db0736 0x8cc42587d50487 0x145c28c89510d42)) (q (w 0x205c12187ce8467 0x145c4a88233108e 0x4740e088010b3e 0x2b320e0c1670a72) (w 0x2e0c09484670066 0x19843df8a6501b6 0xff42a384a312a2 0x25443308b850a92))) (q (q (w 0x8cc28b82f28467 0x19844a881c10946 0x167c42541c182ce 0x19844538a4907f2) (w 0x8ce66385490522 0x10e43e2887f1955 0x331c4b988068487 0x234c3118ba685e7)) (q (w 0x212c3dc882105de 0x126c12182f30fbe 0x16e429c863f08b6 0x151c1198439094a) (w 0x1fc440086a10b3e 0x7040b38539023a 0x79436780688467 0x15fc0e481c5002a)))))) (q (q (q (q (q (w 0x1a63e285970f9a 0xc343958e1f0d71 0x82403480f901fe 0x11842d680370c02) (w 0xaa421c867d08c6 0x29c41928ccf058a 0x1a0432987f10472 0x256c20783fd0d62)) (q (w 0x331c25f82330bee 0xa4433085470a92 0x59c29c811d0c7e 0x2c5c22c40698382) (w 0x212c032812908be 0x14e431f845b0936 0x141c2cf85190faa 0x200428c86a10fde))) (q (q (w 0x18040cf8c968467 0x1cbc3c8830d038a 0x1d1c0e681e503d2 0x101415484f114ca) (w 0xc9416286531196 0x17dc11c8a710d62 0x145c28987f10466 0x59c0e080690a32)) (q (w 0x14e408e863f0cc2 0x10ec02b86b680d3 0x1d6c230838d002e 0x229c273834d19c2) (w 0x7062c987fe82cf 0xeb41c3823386a6 0xa44330854302ce 0x90e3f8806902d2)))) (q (q (q (w 0xbce1a985930fcd 0x22244608ac30209 0x119c30686110876 0x1e443f782f308c2) (w 0x299c6d2838a820b 0x10c421d84570652 0x10043a5823308c2 0x8ce3f8824307f2)) (q (w 0x1a2c460831b1339 0xdc0b4816d0522 0x192c21c846108c6 0x1a411988070487) (w 0x14e408e86a10fe2 0x1c9437181048467 0xf3c20082430e8e 0x141c38a85430fde))) (q (q (w 0x5b40b48233097e 0x47435087f100d2 0x20042cf87f70a72 0x79c495830c820b) (w 0x1dd43978e3b039e 0x21fc2f087890f26 0xe6421c820908c6 0xecc5fd81670642)) (q (w 0x33742a18daf097e 0x5a414886610812 0x2dfc3fb41678472 0x1a0432981670467) (w 0x47431f85f70d62 0x1a43f881050a72 0x305c034816915da 0x1a84650410580d2))))) (q (q (q (q (w 0x18cc2d5416788b6 0xc842e582fd0d3a 0x200411c8be917f6 0xdf43eb85070fe2) (w 0x59c35886530a22 0x1a40b481050a7e 0x41629c811d0c7e 0x4143eb85070465)) (q (w 0x1a460b806902d2 0x416508895a80d3 0x10e4383875d18b9 0x1fd208ec87f0e82) (w 0x2ff20b3c80706da 0x59c3eb83110a0e 0x36120b3c6a10fea 0x8ce3a381af0562))) (q (q (w 0x1fca121c0a71bd9 0xa641cd898f01ce 0x151c66383f9098a 0xbce0b480690a92) (w 0x2002186c5a100d1 0xa441268d930486 0xbcc1868d15023e 0x1a2121c0690a6a)) (q (w 0x1fdc12180bf817e 0x1fda121c0690b4e 0xcfe03482f38b4e 0x209a1b6c4bf0a95) (w 0x20b21ccc837051a 0x363a207c821051a 0x36140d744f18202 0xe1c00b83348d9f)))) (q (q (q (w 0x1cd467c46e3871a 0xe1c1d687258dc6 0x10242a587770e57 0x1a414885a11002) (w 0x1cac2a5472f8486 0x1bde21d86f68e57 0x1dc41a98d971bda 0x20045fd826b0032)) (q (w 0x5a43eb85071806 0x14fc08f80690522 0x93432982430e5e 0x1b3437b86b88e5f) (w 0xe1c1c6801700ce 0x14d237bc3531b2e 0x164229ac0690e5e 0x14d44f246218c42))) (q (q (w 0x2fe19f80bf0486 0x90e3a3879b035d 0x61a29ac4a30465 0xd4c2bd472f8032) (w 0x38406886c68af7 0x15241c184668e83 0x1dae5e08cf90ebb 0x119c1e884c51599)) (q (w 0x13162a48547198e 0x131467c840709a9 0x1ae4366876b00d6 0x131600980cf12ca) (w 0x1c1c38b801b161d 0xd3466481ab00b6 0x234a26ac03906a6 0x239424d476b912a))))))) (q (q (q (q (q (q (w 0x365c49247718ed6 0x35418182ff03ba 0x374191826b0f9a 0x5a44cd80e705a6) (w 0xd4c3954775849a 0x1dde05f87bc8e57 0x151c231843918b9 0x102439547b98a92)) (q (w 0xd4c4fa85df0e57 0x11746f4480b8a2e 0x335c62085df13ea 0x145c28986511016) (w 0x1b0c3c4875b0f72 0x343c66486b90d6e 0x384068830305fe 0x3fc68181290502))) (q (q (w 0x6f414886610eee 0x934329868100d2 0x2fc1308db90eea 0x1dc222ec0bf182e) (w 0x19463dd850705de 0x335c0a680a5064d 0x15242a3875d1522 0x13120a6c0131a2a)) (q (w 0x4a403481bd0cc2 0x1f5c3508b7c8ebb 0x343c3ae87f31002 0x11743bb80ff0252) (w 0x299411a88ca8ebb 0x1ac36686d30e22 0xbbc3b5849b06fa 0x14e422d87f30fae)))) (q (q (q (w 0x29ec10082ff037a 0x31042628a911926 0x4c0a685130eba 0x1ddc07f81291a1e) (w 0x6f431f82910cc2 0x117405f865300d2 0x5a432887c080d7 0x116c22e806b02da)) (q (w 0x2fc03485390c7e 0x22244d181aa80d7 0x201c45d83d90afe 0xe42318069037a) (w 0x1c320a6c0ff08ce 0x27f40d5835f0e86 0x13540a688071702 0x80401c860d0872))) (q (q (w 0x302c68a846708c6 0x1ac03481bd1842 0x116c650877701fe 0x37408e406b80d6) (w 0x3745638cce823b 0xcfa0a6c6110872 0x1ddc2a48547023a 0xa4403481bd00d6)) (q (w 0x256c314411d8cc2 0x1a408e8c03104e 0x200208ec547097e 0x27f4403430d861a) (w 0xc3406e8ccf094a 0xa44330814d1102 0x1ddc2a38549198e 0x36e43ff811d0fe6))))) (q (q (q (q (w 0x59c400411d817e 0x1ac29c845b01ba 0x32843bb811d0a32 0xbca0a6c11d08b6) (w 0x1a408e814d0e56 0x36e43ff87f30522 0x1ac3fa40bf817e 0x5b403480bf051a)) (q (w 0x3743f340698eee 0x1fdc4dd87fe80d7 0x4761a98986817f 0x228a0a6c0690ff9) (w 0x1aac27c848f0b72 0xca408e87f682cf 0x1fc43de84570ffe 0x13e40b38c530c46))) (q (q (w 0x27e20b3c59f029a 0x1ce2186cc050b82 0x59c2d5433f9706 0x290c0a641678c7e) (w 0xa2a0b3c16706bf 0x13c45a9445d807e 0xbfc13c89830d86 0x182c22f8580894b)) (q (w 0xc146fd8a8a898b 0x6c1c544d581fe 0x194621d8c888c53 0x1cae0b08a970d9d) (w 0x27d2215c1770855 0xc321adc0fd06b6 0x1ef4186c4f90d46 0x161a3aec14d100e)))) (q (q (q (w 0x31fa3b5c9f504f6 0x173434487718c16 0xe1c19686c28eeb 0x15741fb879b1982) (w 0x2d441a98d210a22 0xc1453c8d97049a 0x13145bd477785a2 0x1ddc42385cd1126)) (q (w 0x29e418f873112fa 0xc145f0824d1b2e 0x33641fb8d70898b 0x161c28880350aba) (w 0x20dc2e6874f13ea 0xa4c1a983070602 0xa4e3fb848f037a 0x15741fb89e7070d))) (q (q (w 0x13e41a98d210a22 0xc7c14987f7091e 0x13e40de8069098a 0x16843ae85a7091e) (w 0x28f2149c167029a 0x1c1c11a87170b66 0xd418fc1a919b2 0xd4c1f089f50b0e)) (q (w 0xc1c18085cd1976 0xa4e14987bc898b 0x20022d9c2991055 0x2082398c3050eea) (w 0x13143ba42998532 0xa643988399098b 0x6f42d3830d0b66 0x59c0a685a10526)))))) (q (q (q (q (q (w 0x1a1423342938f7a 0xa6607f8a8b13ea 0x38421c83dd1285 0x365c4b6889113ea) (w 0xc3663c835301fe 0x3014351876f028d 0x264a0a3c4f910f2 0x31fc1ad82350c26)) (q (w 0x2dbc47185cb044e 0x230c3c382c50fea 0x89e63c84f90d46 0x321a1ccc24f12f9) (w 0x100c3b4838d0e16 0x10e42c28c8b0a46 0xd4c4488a330c22 0x51c11388068b67))) (q (q (w 0x5342d08069061a 0xa4c0a68db1037a 0x16c1c5422782ce 0xc5c458430d865a) (w 0xe6436089930ef6 0xb4436c8a3c865b 0x224c196870b846a 0xc7c2c186130c16)) (q (w 0x22ba196c5cd0732 0xcb40e6822b1996 0x27d41ac80d1065b 0x32ec1ad8be3037a) (w 0xd6419647318b9a 0xc7a196c5cd1976 0x2fcc449851f060e 0xcb42c385810c16)))) (q (q (q (w 0x32ec39880f90732 0x2f8c40085cd06b6 0x16840de8661044e 0x1ae2113c29302ce) (w 0x148c6458765061a 0x27d4233843907ba 0xd4c07f8d9712da 0x173c2d9430d98f2)) (q (w 0xc7e1a989f50ba2 0x1fcc18f828d12a9 0x6f4034830d028e 0x1fca0a3c14d0b42) (w 0x2e1c207418b8316 0x51e0a382f2851b 0x135440084c50519 0x13e40de8227028e))) (q (q (w 0xa4c0b3814d0b42 0x8ec6ee41478ffe 0x89e183832082cf 0xc9a11dc2391a61) (w 0xb143eb81611a02 0xa4e05e8dec851b 0xbce33e857304e1 0x12218fc3470ae9)) (q (w 0x24a2024c14700d2 0x23f4179800f036a 0x18ac2218441068e 0x2e5c5b9861d0c46) (w 0x1a627c856b091e 0x51c0a680490f7a 0x51c2c987f1051a 0xc7a0dac04905de))))) (q (q (q (q (w 0x34040e5428d8322 0x5fc3f887bd00ca 0x18fc0da8bff155e 0x534024806909f2) (w 0x5843eb4049828e 0x166402487f680d3 0x8fa024c35f028e 0xfac2f941478e3a)) (q (w 0x34a423b82190b1e 0x18dc34b86990c46 0x14b4240846c829b 0xbce0bb8560836b) (w 0xc7e21f847908d9 0x3552196c0150389 0x132c6f6435b832e 0xd7e4b2874b1c7a))) (q (q (w 0x16d21ccc59f1091 0xf4c427440f875e 0x5bc2a444c596ae 0xd6c530828089ab) (w 0x148e12680d101c2 0x4fa2b9c6a31509 0x54606282b902a2 0xe44237458f8cf6)) (q (w 0x156c32a88ed0b1e 0xa443fd84ed0abe 0x16ce14887fa8723 0x4fc237800d06ed) (w 0x4fe33d82b902a2 0x2fda0a8c4ed1b99 0x23b409f86390b1e 0x54421781770b66)))) (q (q (q (w 0x19541cf83a10722 0x4fe276855f0ab6 0x291a0a8c5a31005 0x4fe09f87f90882) (w 0xae60948b2b0719 0x361a1c8c0490ff1 0x5ac3d2442f82ca 0x136026828a89db)) (q (w 0x1a221c8c2910721 0x16422c7c5cd1b12 0x203238ec56b159e 0x2daa398c9991242) (w 0x16423aec4810a56 0x1d9631c846d0c4e 0x72a3b4c63518dd 0x149c09f476f82fe))) (q (q (w 0x6d631a81b4827f 0x11bc23984b50a6d 0x146c2e9868c896b 0xde623483788eeb) (w 0x2cc23bbc0130251 0x2b044c14787845a 0x14b46da47b9971e 0x194c35847c18c6a)) (q (w 0x2a0a405c67f0cfa 0x17a46f9481585ba 0x2086261839a8bd3 0x111c12f81150199) (w 0x209e55e8324819b 0x4a412980311249 0x209c13f82830eee 0xa44417403194f6))))))))) (q (q (q (q (q (q (q (q (w 0x1034518482b9062 0x1c6c3c285b6909f 0x222628c874e9103 0xc823bfc6490efd) (w 0x29ac233489585aa 0x5ac4ee489993ea 0x10e428e887e9147 0x22c616a826a915f)) (q (w 0x6d245dc533150d 0x1182460c52d112e 0x2502461c4390942 0x17f437148e5875a) (w 0x24961d98cec91e7 0x1da2459c8b30a41 0x17042ba47698a5a 0x25063298c569257))) (q (q (w 0x2eb24a1c4ff179d 0x3b4539496d8a12 0x36824b9c24d01b2 0xd5c2c3497d81b2) (w 0x2c7c6bf498f834e 0x49c5148ad49337 0x268e1848aea933b 0x221e19585af110d)) (q (w 0x16024d6c11908ed 0x26324f2c583169a 0x13ec22c44c98992 0x279e2968a24931b) (w 0x27e611e816b064d 0x2f6a508c4fb1711 0x2576322830512ba 0x2896318848308d9)))) (q (q (q (w 0x221a514c2591901 0x38c361488789b2 0x11e422a4a3181a6 0x290e26785429473) (w 0x7ba512c52d1449 0x356c23041eb83d6 0x144c2a141ef8872 0x123c4c64a498812)) (q (w 0x29ae2938bbe931b 0xe8a541c60d08c9 0x15ac1b7862d0976 0x9bc3398574950b) (w 0x307422182c08ce7 0x369c2e98a16957b 0x1cfc1708668958f 0x24240074acd8e36))) (q (q (w 0x11fc2388bbf021a 0x2b3e06886b89213 0x21f24eec16f13b9 0x134c2a5487d899e) (w 0x712587c40115db 0x8e444a4b178472 0x2cc628b8466912b 0x11cc25783e911f9)) (q (w 0x12be31c843f1676 0x2d361f583ef08dd 0x2d5e02a80350251 0x28125b5c0650571) (w 0x25ea502c63906de 0x78c193497b89ee 0x1544d34b6f83d2 0x2dce17e88a4934f))))) (q (q (q (q (w 0x50a5bdc0c502a5 0x110c22a44b38966 0xb842d8866e9703 0x2e1612688b085c3) (w 0x152c2a383d30821 0x2e1e245855c8823 0xbd60aa82f502b9 0xc9a5d3c3a70669)) (q (w 0x2fda5d6c2db02ca 0x1ab42ad4bcf8a4e 0x13cc2294be38836 0x2e1e27d8b8697cb) (w 0x2fce004859706f5 0x152a5fdc2db16d1 0x11ca5fec4cf011a 0xd0c5de4bff821a))) (q (q (w 0x4ac1f1846e977b 0x30162958c5b0ab6 0x2e7e1cf84ff173d 0x26fa10fc21f0141) (w 0x332463d49bf87da 0x2f2c5b18a249817 0x30dc2b04a258c46 0x3086129835a96c7)) (q (w 0x18b2118c2310c0d 0x115425884af018e 0x15ac31c843f08a6 0x2f9c1bb40c78016) (w 0xfcc10f44af96b6 0x16c02a8964843f 0x10fc23f846c97cf 0x31160b4854a986f)))) (q (q (q (w 0x22325bbc63d16ed 0xf8e1f383e3112e 0x360262bc7350dc5 0x10246224c5d8b9a) (w 0x2d4e5618b5298bf 0x1c524d2c4bf1349 0x2a9621f8aa5152a 0x2ada2b9c52d0ae5)) (q (w 0x2ade2f285330c6a 0x1a2a4cfc32b133d 0xf641c345dd8bba 0xf6628d83f90d0e) (w 0xe1c1c7803306c1 0x146c1fc85429907 0x2e961ba8ba49913 0x15225b4c16d16d1))) (q (q (w 0x32862388c938a22 0xe8a652c4fb138d 0x77c1924ca789ee 0xc140188b691977) (w 0x2e9c1c54cc982da 0x19645e14ccb871a 0x33361a38ad49787 0x247a667c1df0061)) (q (w 0x194c34b8c23043a 0x335e0bb855c9847 0x163a66cc6a11845 0x8742fa4cff860a) (w 0x2e7e0058b9e9a07 0xf141a44d1582ea 0x3845674027804e 0xf461e884c48693)))))) (q (q (q (q (q (w 0x11b451784470231 0x248a262c6350a5a 0x2052491c4390876 0xf32517c9590c1e) (w 0x213c3e74025804a 0x123c3de43cd8f7e 0xe661cc8876959f 0xe5e274839709c5)) (q (w 0x197a271c21d0515 0xafc2e285c111c6 0x164c40044e9873e 0x24fe222893e9a43) (w 0x6441d183451255 0x35564c387bc9257 0x2f9c3458dbf0e95 0xfec6aa87bf103a))) (q (q (w 0x2c2a6aac38b070e 0x369c45981610826 0x8e434583251a46 0x35543e2880d1096) (w 0x328a209c0bb0652 0x213c3d04b0b884e 0x8ec3d34ca38f7e 0x328c4cc838d081a)) (q (w 0x14244058b0b0fee 0x764364821b0282 0x5fc0c6826f0512 0x190c15f84130aea) (w 0xe942e0808905fa 0xa3c600862d1902 0x3c08a84470746 0x18ec330893f1256)))) (q (q (q (w 0x16542cb82590ad6 0x16341a585930b32 0x348422d836f06ea 0x5fc5a489f88437) (w 0x9643e2880d02ce 0x1034490838c82cf 0x1efc4cc838c8513 0x59e0b3840d0512)) (q (w 0x111c60084e90c59 0x2f5c015800f022a 0xca40e5817f0aea 0x1e844908239130e) (w 0x22c0b387ad0f4e 0x16642cb82590ad6 0x164c2c683750696 0x63445a408b8c76))) (q (q (w 0x18b409d865f11c6 0x45422386c91802 0xa2612c856b0c76 0xbf444e815f0645) (w 0x882209c093073e 0x104c44e80a9015a 0x15d41628989078e 0x6441a2802b04e2)) (q (w 0x22c0498289001e 0x16342c482590ad6 0x9c2045c39f06ea 0x18b40c883450ce6) (w 0xa2c08a846b001e 0x163412c856b0c76 0x348410d808b06ea 0x1f141e687a08153))))) (q (q (q (q (w 0x17145018270815b 0x86c04582590ade 0x15d2110c0a91a42 0x332144c191068a) (w 0x111c31682bf0282 0x18ec1108289001e 0xe7c1ba82590ad6 0x2a4690821b0116)) (q (w 0x2a61c388ce8117 0x20643f5823913d9 0x59c3d242218fa2 0xc5417c815502ee) (w 0x59e1428471093a 0xe1c0bb84091025 0x2032144c99900ca 0x156c3e5431594e2))) (q (q (w 0xe2c1fb84090512 0x5540af8315070e 0x4a44cc83148513 0x2cc05684ed062b) (w 0x7b405080a907ee 0x11a414482f903a6 0x1abc0b3828b01ea 0x12ec25884b7058a)) (q (w 0x8c31682710cb2 0x19742228329004e 0x18ec0c883a30aea 0x164c2cb82590ad6) (w 0x16341a585990b2a 0x22c690836f06ea 0x2a1406640238436 0x18ec011800f088e)))) (q (q (q (w 0x8e045837504b2 0x8c2b789d104e1 0x86c2c982590116 0x6241328ba68047) (w 0x34c456c801d03ca 0xbf411c89870642 0x96413081151802 0x79469b8856804f)) (q (w 0x325c24f81891256 0x1ce43b987130e06 0x2e9c20183fb0e66 0x27c46988ad90c02) (w 0x261c19485750b5a 0x9842b585770472 0x9c00781910022 0x8c407883f0f8e))) (q (q (w 0xdd41b78d21051e 0x16341a585990b2e 0x2e0c21c84648047 0xfec39987390e26) (w 0x2b6400e8ba70806 0x9e11c89871a62 0xa3c426834b0f8e 0x16642cb880f107e)) (q (w 0x2cfc3e4408b8046 0x2102054c22100da 0x1b440887c91a62 0x86e2ca880282cf) (w 0x1fea054cb490151 0x22c10d822180da 0x261c420408b8046 0x21d2132c8110f92))))))) (q (q (q (q (q (q (w 0x22c429885f00da 0x8e2ca85930046 0x1ef43f880270fed 0x112c1a585990b2e) (w 0x9e690828f0046 0x3ca045c09918d5 0x6b46ae800502c2 0x62410285e103ca)) (q (w 0x1dcc38186dd0c02 0x1ce439b85ad0e0a 0xfec5d385750e66 0x34c456c817f003a) (w 0x99411c832913e2 0x9c40887c91082 0x9842b5857704e6 0x112c1a585990b2e))) (q (q (w 0x16690828f0046 0x333414684b111fd 0x115c2828140803b 0x2a1425d80278686) (w 0x3c08a8c1d157a 0xdbc21f862d003a 0x18ec011800506ea 0x9a002c2590ad6)) (q (w 0x202a00ec4bb087e 0x50417885c30a0e 0xfbc299871d0cbe 0x12ec23c801d0746) (w 0x307455e8a0908ee 0x142ca8593022a 0x15ac12c843f0c5a 0xf1c4e8401d8c76)))) (q (q (q (w 0x64414682710ce2 0x1a3c6814023999a 0x11dc2c88c0107de 0x9e31d8117036e) (w 0x9c011801d001d 0x15ac31d843f0c5a 0x76002859304b2 0x8e0c682ed04e1)) (q (w 0x76438e81b309c5 0x9e00282590c76 0x6b640b88a30f6d 0x63413882eb0281) (w 0x307455e84bb004e 0x15ac31d89cd04b2 0x9964cc81288283 0x1ef427683150359))) (q (q (w 0x2fa46a98846835b 0x126c0bb8d1907ee 0x12dc22b8bd50652 0xbe432f8b370d5e) (w 0xe8a144c2bb0886 0xdd632a8315997e 0x1ef41ba82890fe1 0x172c0ec8a010bde)) (q (w 0x6b400282870b22 0x740a080f50216 0x165c2c985950b32 0x15ac31d89cd0576) (w 0x155c3a8428984de 0xd0c5a083e702f6 0x7cc33980b3015e 0xa240e982eb03da))))) (q (q (q (q (w 0x22406289cd0886 0xa1c2c8821f0016 0x34002856b0c76 0x50407a810b035a) (w 0x2be2cb85930b32 0x13dc27d854f0115 0x286c22b849b0aa6 0x2bc1388571031a)) (q (w 0x16542c98259035a 0x22407a8443003a 0x342cc81410216 0x4a2045c00b0b2e) (w 0x31ac05684ed0e62 0x13dc27d854f0132 0x286c22b849b0aa6 0xb141388571031a))) (q (q (w 0x16542c982590116 0x22407a8443003a 0x342cc81410216 0x2802045c00b0b2e) (w 0xe842fa40998cb6 0x19646eb40af8cbe 0x3c0db8591015e 0xbac0fa8673051a)) (q (w 0x74c0ea818d04e2 0x164c12c856b0c76 0x3462057c08b000a 0x6b43de81771626) (w 0x126c13882c505f2 0x115c22983290ae2 0x197c59b80f5096e 0x742cc8597004e)))) (q (q (q (w 0x18ec2b582590c5a 0x5062ca85930d5e 0x2b3c276826514a9 0x154c27d8b67035a) (w 0x286c07a84570936 0xa2c1ce83f30ae2 0x9242fa8b4104e2 0x5040eb82bb057e)) (q (w 0x16542cb85910132 0x7400285930b32 0x18ec2b582590c5a 0x5064dc82708133) (w 0x162c0db871d0576 0x22c00280af0132 0x18ec2b582590c5a 0x140c22b408b851e))) (q (q (w 0x7642f788fd0746 0x195432b80230e3a 0x96431680050116 0x6b2045c63b0ad6) (w 0x116424d8b65181a 0x3d417c89d10a0a 0x9bc2ba8315058a 0x1fda04cc44111fa)) (q (w 0x1fc440087bd0476 0xa3c04c827102fe 0x1c7401381d90bde 0x165c12c856b0c76) (w 0x142c985990b2a 0x1f5a045c08b003a 0x72c4f7817f0fb6 0x1240328239100a)))))) (q (q (q (q (q (w 0x1fc440087bd0fee 0x63461340998ff6 0x5ee4718d02815f 0x22a04cc0991005) (w 0x164c04c81d303ae 0x165c2ca801d0b32 0x197a00ec28f04b2 0x127416084bb1952)) (q (w 0x111c50480cd0c5a 0xa2c10e89888117 0x6543f182710b22 0x59c4f889ef02fe) (w 0x18ec04588610f92 0x22e11c806d04b2 0x1b404581150ff5 0x16542cb856b051e))) (q (q (w 0x348400e80050b32 0x26608b87fa8117 0x87c6ef84ed0159 0x15d41628a7102be) (w 0x264007819104e2 0x2fa430083f70b5a 0x18ec14385910b96 0x142cb82590ad6)) (q (w 0x164c2ca823900da 0x22c14785991a42 0x1eec26e84c88133 0x6cc4f889890fa6) (w 0xc8417e8c01032a 0x9642b58271058a 0x5ec14540ad8472 0x1440ca804f0b22)))) (q (q (q (w 0x6340e581c5001e 0x15ac31d817f0322 0x13e002859304b2 0x2a417282eb004d) (w 0x2640278271015a 0x165412c808b051e 0x233469082390b32 0x1fe2027c5990fe2)) (q (w 0x13e10d804f003a 0xa1c2c885ef1595 0x45c00781911256 0x9642b5863b127e) (w 0x1f22045c04f000a 0x2a3204cc7c70522 0x1f8c11c8d3105de 0xa4406f885f1082))) (q (q (w 0x2a604c82590ff2 0x2a440782911021 0x165c147808b0153 0x13c00e85990b26) (w 0x45408580a88117 0x16642c985970116 0x1fe2045c04f003a 0x31d405740a98b66)) (q (w 0x14ac01383a305da 0x11dc24e86570a9a 0x24fc2238a090c5a 0x74045828f0152) (w 0x13c2cb8595000a 0x9e31d856b04b2 0x6dc2c88d030515 0x2a449f892b001e))))) (q (q (q (q (w 0x164c002801d0116 0x18ec2b58259009e 0x154433e40ad804e 0x15bc13840af8cf2) (w 0x9642f78929015e 0x11bc31d84770c46 0x22c05480ad0a56 0x2be002801d009e)) (q (w 0x42e4908a410391 0x6cc0db89290281 0x1405781418b22 0x18ec2b58259009e) (w 0x2d340a040af804e 0x2a405680af093a 0x1400e808b051e 0x96402785970b2a))) (q (q (w 0x2b6013863b0ad6 0x6dc2c886910515 0x24fc299892b001e 0x1400e808b0152) (w 0x18ec2b58259009e 0x238a013c0ad004e 0x11bc24e87c10046 0xa3c05480ad004e)) (q (w 0x1400e804f0116 0x1612c85970b2a 0x1fe200ec785081d 0xefc012402780da) (w 0x961e483cb078a 0x245a027c0e50ff1 0x7fc2fd83dd0942 0xecc190868b0d12)))) (q (q (q (w 0xb54485864516be 0x2b611b8bac8117 0x19bc0fe83ab0dc9 0x2e3c56083270646) (w 0x5063078910815f 0x19a441483b31229 0x19ac25086451216 0x292c44183dd0c8a)) (q (w 0x5ee21682f282cf 0xc8a0d6c1771735 0x18d44f341ed8242 0x9fc368828083e7) (w 0x14043518c2283eb 0x182c5db869c83fb 0x2a644b8423b8c86 0x78c334426599f6))) (q (q (w 0x16d20f1c2d90642 0x310a137c74707c2 0xa1e472893b0756 0x1e14230843904dd) (w 0x9be38c871b1982 0xa264418209142d 0x265215dc04b06f1 0x14045ce42bf82e6)) (q (w 0xbce3548a8e8583 0x2ffa17cc44514d5 0x10fc51c4315888e 0xde629983e286eb) (w 0x30121dfc48f11d1 0x194c4b643c5890a 0xf361a68b308793 0x2dd21f1c303104d)))))))) (q (q (q (q (q (q (q (w 0xadc17b43ef975e 0xbde0de884e856f 0x2e405882110141 0x25e04b82f48143) (w 0x1fc2108c2911009 0x341430b42f5810a 0x110e60c839a8827 0x1cfc56684e11275)) (q (w 0x1c4c3ad839b0c8a 0x11a6267866a88af 0x11ae32384a10cd5 0x12c609480fb0f51) (w 0x1ea225bc4011ae5 0x33f2264c4b100aa 0x13860ea81d70be6 0x138e28082ef02b9))) (q (q (w 0x226005800d0111 0x9fa274c111001d 0x2efa155c2ab0552 0x2ed22a7c6350a5a) (w 0x124428455382ca 0x14ac2ae45578522 0x10841bb456f883a 0xe742ad8bcb08da)) (q (w 0xe8a210c6230c32 0xf5c6e245898a4e 0x16360a5890a8b17 0x170e1ea83d3142d) (w 0x17be40d8049101d 0x17d610082090b0d 0x33fa31dc3790ac5 0x1fc0994657833e)))) (q (q (q (w 0xdd61a383748cbb 0x2cba32fc19f111d 0x121c59946719286 0x12965a884a48ce7) (w 0x2e5a002c0050fe5 0x28ea345c44109d6 0x1a3e242810d088e 0x243454c8a971b09)) (q (w 0x5b45b48cc901f6 0x1e7c1b283a28d23 0x12fc472867b0caa 0x17dc53286b10a96) (w 0x1e4c1d2836119f6 0x1c3438787170e86 0x2ba40ca81ab0e0e 0x1c9c1568c7b1aa2))) (q (q (w 0x1a0431f8539100a 0x77c531891b058a 0x2a6466480fb0afa 0x2da41828a7b121a) (w 0xd962bb869102da 0x1b9439f84d30ccd 0x292c1658ae904ca 0x2a642bb83650c8a)) (q (w 0x24340ef830514c6 0x9963ff8b6902da 0x2d0a1b2c50715a9 0x2994576457d8f52) (w 0x357c28b85130736 0x1b2628c82888cab 0xb9e2a182e70c09 0x1c5c5f38dcb0719))))) (q (q (q (q (w 0x1b462ef87890f16 0x2a8a382c377140d 0x66c2c1470d82da 0xd3456f470f8ba2) (w 0x1cc64de827e8e3b 0x345a3a8ca310e31 0x133c4a2475b8106 0x5a4625477382da)) (q (w 0x7638d801c8f17 0x34b23cfc3f90a91 0x1e863c2839b0b6a 0x30923d3cb6f1a6d) (w 0x1a723dbc36f0a56 0x135c5ca47bf9a52 0x1f6e32986b28fa3 0xe6a3adc4870eb5))) (q (q (w 0x2bc2a5480d87a2 0x203e26b82db015f 0x205e66c8ab70e29 0x161a40ccbe719f1) (w 0x17d419281fb03fe 0x172c0ca87be8b0f 0x1efe31b85810b0a 0x134c2a183ab0ccd)) (q (w 0x20a629d8724904f 0x1b02427c0930169 0x6c19948a38606 0x8c62d88230916b) (w 0x1cfa474c60d133d 0x7dc51648ff8a2a 0x349458a8282922b 0x335a48bc305033e)))) (q (q (q (w 0xe845e1492b89f6 0x7d612a81f4927f 0x16024b6c52f1431 0xeb44ba497187ae) (w 0x67c0a0868892eb 0x1244024141860a 0x26e626888569333 0x20609980810545)) (q (w 0x3c453c83031b21 0x61c38086fd0db6 0x5b419349bd8032 0xe1c50f8604939b) (w 0x1aee35d89fc93a3 0x30824f3c1111749 0x14c449f49ed84aa 0x16ce2d9880493df))) (q (q (w 0xe8a4fec81512ed 0x31f41054a018cb2 0xc2c10185d90346 0x12414888528407) (w 0x14c422483de8417 0xb3455344498cb2 0xebe1d78b4e9407 0x30ea310c6210d39)) (q (w 0x286624388b906d2 0x2294140820112fd 0x2db4099497f849a 0x14c45fb4a1f8cba) (w 0x13dc1034a2d8c6a 0xf4c2a54207892a 0x28e61288d10892b 0x34da51dc52d0cc5)))))) (q (q (q (q (q (w 0x1b442c4a5585be 0x1fea53cc86314d7 0x2f3c1d14a85804e 0x2a3e2938428951b) (w 0x2a8e0a984b302b9 0x1f8626784d70fc1 0x3a553cb2f08ed 0x350209dc1d90276)) (q (w 0x1e6c6e74abd81c2 0x124c3de4acb9562 0x264e06889928927 0x4fa4a6c2391299) (w 0x1ef209fc6a90906 0x2c7c61a4acd809e 0x2b7e2138564959f 0x2a82574c2d90e35))) (q (q (w 0x2bb62048ca101ea 0x572589c4b302a5 0x2343724b159312 0x203e235880e9663) (w 0x3162599c25d04e1 0x379259bc133076a 0x11f42284b3f8a26 0xb6c5384b41887e)) (q (w 0xa6c3f94b4382c2 0x297e11e8a5e8537 0x25ca5a4c4c30a85 0x2f8449e8973806a) (w 0x25cc13e493d860a 0x34d213ec24d04fe 0xa0a4b9c3050606 0x366a4f6c27f13da)))) (q (q (q (w 0xd841c44b4f849a 0xe2616a8b4e86c3 0x5c2274c4e91675 0x157c2b28c5b0a52) (w 0x13a40868b3a82e3 0x157e2208be489d3 0x28323c5c4090f15 0x43e1268b4f021e)) (q (w 0x28360b989db0ff1 0x308a59dc5091139 0x141c3f14b4f8d3e 0x176e2ed881a96cb) (w 0x348a40dc17715bd 0x14cc48f4adf8472 0x144c5a44b678bd6 0x2db663d87269693))) (q (q (w 0x2a5e6c280fb152d 0x9fc4f685b10271 0x2e562e9873e96eb 0x326a291c5231305) (w 0x1b64334481b9036 0x205429146d985ba 0x289434c4523849a 0x120c352862f0d2e)) (q (w 0x16345fd4a258a5a 0xea44d4458d85b6 0x143a1d4c6010c0e 0xe742ad856302ea) (w 0x13ec5ea450f8742 0x2e6e69c87f4972f 0x2c5a159c1610565 0xbfc4514b17833e))))) (q (q (q (q (w 0x281e3188a069147 0x24fa5cec635127d 0x2e962ca862f0a52 0x2d025d3c21316b1) (w 0x247a5a0c71511fa 0x18d4299888d07d6 0x247e1a389ea911b 0x2eb61fe85170a85)) (q (w 0x1a4c304864312c5 0x68c0d387508c13 0x11a457b893a834f 0x145432284cf050e) (w 0x1e9c6bf49638a36 0x17be03685ee8f4f 0x32f251cc6491471 0x14ac5f14af7860a))) (q (q (w 0x179c1078694976b 0x1a5628b879e841f 0xd0e282834308b1 0x12ba5dbc5af0cdd) (w 0x1fca257c3a10a62 0x130c2a3425d84ba 0x2f9630a86d89787 0xa1c2338c771a95)) (q (w 0x1754555860497ef 0xb34127899297f7 0x25924c9c6450586 0x2fec4c9898301a2) (w 0x19141618bf70706 0xa624c9c3e100aa 0x77458c429986a6 0xb445b7832716be)))) (q (q (q (w 0x115c20482309633 0x100c1c744578dca 0x30c232497592ea 0x25942fa89230826) (w 0x35946bc8383070a 0x19142ea882317f6 0x104e02e805707c2 0x1cfc22b84031b5d)) (q (w 0x344a209c3e10826 0x1c644c186c30186 0xa2423183830462 0x10e428e84610e9e) (w 0x17402b86450826 0xbae17587f28827 0x1fca138c2710fe5 0x9643f9428f851e))) (q (q (w 0x9b613687f284b3 0x1fca12dc25b0fe5 0x6343f942e585ca 0x6460c887f2831b) (w 0xa82153c261054d 0x98415142a184c2 0x64e13081928547 0x1fca177c2ef0fe5)) (q (w 0x26243f942ed85da 0x248e49487f288af 0x1fca494c9cf0fe5 0x2c043f9498995de) (w 0x2abe55787f2939f 0x1fca478c8f10fe5 0x2fac3f94aef97da 0x2fae63987f29603))))))) (q (q (q (q (q (w 0x33ca5becb7d0fe5 0x37ac3f94bed84c2 0x2026130880897ef 0xada30fc61f0fe5) (w 0x9843c642b784c2 0xa3614687f28f1b 0x92514ca290fe5 0x98404b402584c2)) (q (w 0x8e01187f2812f 0x202271c4e30fe5 0x2ccc3f9408184c2 0x1fce58a87f284c3) (w 0x215642a859510a1 0x158258ac485095d 0x22ca098c55b0262 0x1914344888307ba))) (q (q (w 0x17dc31f82f69667 0x72450e838c97ff 0x50c57a893e943b 0x301668f8c108287) (w 0x356c1548aab1acd 0x292c69b8cef0c02 0x285e3228d79142e 0x18cc34e87db0d31)) (q (w 0x22fc15b89228fb7 0x131465b83930ada 0x15cc1f584150a5a 0x1a8c31a8481045e) (w 0xade3e08769043a 0x9c220ac0df0fad 0x2e72262c25b05ca 0x158c5c98c1f1972)))) (q (q (q (w 0x10fc48745638a5a 0x18d4583456d88f2 0x243e1658ae8917f 0x28661b48bdd1431) (w 0x166c3b281b90d39 0x11b4311846f0bd6 0x1b0a0dcc3690c72 0x288a2cdc35b1696)) (q (w 0x2eda3b2c5b11a56 0x13bc0d64a2389a6 0x11ec54a4ae98a52 0x272c6bf4a95887e) (w 0x2c1e0b4874717de 0x2406240843f1201 0x242c69b846b1249 0x19642988692924b))) (q (q (w 0x4ac2374b938c6a 0x18ee296863a973b 0x11ce239854d08ed 0x4ca2a6c1811c61) (w 0x44603a84870222 0x2182394c7290f09 0x218616a82d316ca 0x72a5b2c3b30b69)) (q (w 0x2fec47f4bb780a6 0x3046451899097bb 0x3076076827d118e 0x8261028209125d) (w 0x19ac61886491b29 0x8a410486049843 0x19d633a85c88413 0xa0c01b8255020d))))) (q (q (q (q (w 0x1b840cf8abb1222 0x3096182898313a6 0x2d960e78b651ac1 0x63c2ba81f70055) (w 0x309e67e82a283ef 0x204440e89130bdd 0x21c43098a9c8bdf 0x5fc379826b0732)) (q (w 0xe6602485c90aea 0xc1c1d5870b1101 0x2fa46a88613147a 0x160411c8d571216) (w 0xe6442e885f0b9a 0x1db427d886a8733 0x2184024892d05aa 0x17bc40384bf0732))) (q (q (w 0x10c41be8803097e 0x2dfc1ce834b0b3e 0x3c31381f7184e 0x165c1f5836707d2) (w 0x169c19e83930b46 0x188c21f8bd91116 0x19d413843998922 0x7dc1cc8191051a)) (q (w 0xe741b3800f16fe 0x167c1c986270c56 0xcf45ec888b0922 0x2c5c5278a7083ef) (w 0x151c28b880e851b 0x204440985db0fb2 0x145c235874686cf 0x1fa42a38ae705b6)))) (q (q (w 0xe6642f883710ce 0xe641468a5314e1 0x15d40af817f06ce 0x140c1e38133100a) (w 0x2dfc10384bf0a0a 0x167c2d38627051e 0x12c22083a3074a 0x165c21f81f706f6)) (w 0x222c248833d0726 0x20797b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15503646772),(3,220453289377796),(14,4132561602807366795308),(15,544758906216522944908151144581),(17,139100167708724),(18,1017926227003023413),(19,14228070487),(20,108312969494662),(24,2287643987310893277206),(36,139102516093015),(38,74356280566225577106915463),(39,14227513369),(52,10469253145),(53,1035913683047718937),(54,8120885333),(61,7969916788280344584325),(64,614083548195143309218762858549),(66,12282306612),(68,900812294652584073),(69,572025878998401077),(70,68725181653069),(75,623988277988702335302706004021),(76,1139528367697231896),(80,62871743399174749788635270),(81,10470228053),(83,62128917127173),(84,16980295892),(86,68722228437009),(87,37782510945688110338900000),(95,8486403041664314974233),(99,8523382169133892935827),(102,118209782169747),(119,508963388110798895),(130,508960090515644445),(133,8855337958878606598182),(135,215419702752330950350376943620),(136,968384431541919879),(141,117657945956485),(142,3800421132488487018521),(152,9445746397716005126297),(156,68726725247027),(157,6420241643108897439876),(159,1139547610023682263),(160,572017632728244265),(161,633902378211994207990228148370),(163,33852062992223840661471248),(164,4161142813),(166,633902377990552206066352316566),(167,68723637968928),(168,1646712),(173,66498963705999737574629509),(177,83569393541149),(179,4686036006255144190012),(184,77380661308244735986761873),(189,77380144799411771899355281),(197,11342749748),(198,11611185204),(200,11074052148),(201,774711505958502453),(211,31132976062808249782820889),(214,77077913344508114605678737),(215,1819516375891632160),(218,9408852905719624179910),(220,77077544396112542662516937),(223,26391030718471),(224,1974374),(232,220455974060076),(241,68727664525357),(245,124257968726189),(246,34088887197719),(247,563009333156831302),(248,76773504597268781186072601),(249,1148541614467752086),(250,88859811125186252303917062),(251,7859263349284746633369),(254,9408979023552627589277),(257,572013781216280623),(259,7859263349284343586868),(260,4169324478868675223593),(261,1139542655241158743),(262,1035925232349929606),(263,633902378359595188228338614447),(264,8322211925),(266,68010047270111171421732997),(269,1892472),(271,16040190086),(272,14362288213),(275,69823015288879),(279,1148557008301310109),(280,563012081197359145),(281,34155475169369097972744221),(285,77078097798420454123036742),(289,279801652587471650594130083872),(299,88520953921552),(300,12282388532),(301,12550823988),(302,12013690932),(304,103365100068916),(305,900782054391398432),(306,38387859344250806005465113),(310,12685041716),(311,2576135916889267167259876921819180),(312,103366039732276),(315,139103322218702),(316,222105577119788),(318,3173222820734921252888),(323,572025877320769606),(324,69827377741871),(327,12282175540),(328,16979255381),(329,3099179118368454131716),(332,4685936913317500477465),(333,16711491636),(334,819740899793092661),(336,100066833662005),(337,136351657033781),(339,136350717378613),(341,33539064520726),(343,12282175528),(344,62126098341920),(345,85771570913305),(347,5172640919135090053105432059625624),(348,4990022472863264430258459691393032),(349,1035947224730230935),(351,8117414155484079988869),(352,9335137992517186986129),(353,563017031214342189),(359,68725651234845),(368,563012082002665501),(370,103916399468596),(371,5172633493306766826251792895574064),(372,224857711657009),(373,103915459944500),(374,139100905906228),(375,139100905775156),(377,139104932864213),(378,12281348136),(379,9150665986597812772881),(380,9076811514592278274183),(381,9445746397715198877729),(390,38084963779533401053650969),(393,1035913686403563605),(394,9076770979995400216723),(399,9076811516241478590662),(406,216195324652363781),(408,1148557009912299708),(412,1139523419156750481),(415,1463717709329129476),(417,118761551667357),(420,216057591832582),(429,17531453724441157293981700),(431,309513120224685471118810726404),(432,6612318096553315727870111797805062),(434,1139528917520515229),(438,121502545084448),(440,8302007728900203028615),(441,819740897712709657),(442,123709488275589),(444,9445881502405955821775),(452,562984041973194793),(456,16979533911),(459,12839492374438441811996),(461,224306412503116),(468,279807093676073700546348187692),(471,4132561604457372418052),(472,633902378470275652120437309614),(474,7969714099905612619909),(479,8301994186211859808392),(482,9445746396616157946009),(484,1148557006959247517),(486,436896997912944662),(488,56630687965263),(492,4686022487208381456452),(493,38387453479846891496267846),(495,968384434159108228),(496,572019280922140745),(497,30239724142614),(503,4990042280206309504225031604084886),(519,1639371844329447468),(520,831929559901807477600748306448),(521,2576175538828948004834630107996169),(522,10469679129),(527,10469777441),(528,5192918373956085552022920585994445),(532,77380144799411771899830473),(533,68010268698602296885616785),(535,29139809837073),(537,3579082729299831611417),(542,14757823148216879308818),(545,3320796782122099974150),(548,631415919036265033522105000068),(555,103915527053364),(558,74355948493304302285168775),(564,563017030140862524),(565,68725852823612),(567,999917878962077846),(569,77682560721752317327098006),(570,1013428127551529110),(585,136903762026520),(586,436901396831920160),(587,508967237542551593),(593,508960089374457885),(594,255041944553902433571421962244),(596,8301759996829528211484),(599,77078097834465200302645448),(600,15089819488501457166344),(601,121508518387858),(602,628947897159993720095716720790),(603,436895898267099168),(606,9408852908469007302810),(610,102815344336948),(612,15089819498398605377561),(618,53332622835729),(621,463901001746030614),(624,631424986754742959876469121207),(625,9335065899184658939956),(626,819740904289640502),(628,8523395679932774555780),(630,9663946777),(632,1787976884513071108),(634,1139540462795194525),(647,5192920848324896140774745310879897),(657,37781071932996831668412441),(658,12913288357382778961998),(666,34155733477830424946540573),(674,9335137992515777699993),(678,490921499461754888),(679,9408852906269715611783),(681,34087612162065),(683,1139537157682937943),(687,120411020501149),(689,77380661308242536896733344),(692,26106183779),(694,8302025744948517314766),(695,68010194893611054184792209),(697,77078356133924276428005582),(701,77380660758732454326886425),(702,30830781623002576042795014),(707,56629546836000),(708,1013432526134952140),(709,69827377619015),(710,69827377422365),(711,572019281995743270),(717,8214556646256115929675977248096260),(729,14362312789),(733,77380661380295732351074477),(737,69827377635407),(750,110621398517234025747955790),(753,1148557009375518910),(756,28412966872730374540148740),(762,56629546967087),(769,4169450593401734242312),(772,42540468488705584999568901700238418012),(783,9445881522747390451764),(784,631423777755140872551546732710),(788,40136872099845),(797,77380661308242536896782496),(807,1646704),(808,51682885181459),(810,15053106176229332672544),(811,572019281995685929),(814,7969898751338826875013),(815,463909248217456662),(817,9445881516150320717996),(822,53332488560657),(824,4564091872093495685051753457516701),(825,8523395679382079217814),(833,76473450434699700238286993),(837,123709756711065),(839,1148541614467260563),(840,572010482681225241),(842,436896997912944672),(844,1153061708313116862),(845,118211795779737),(858,10268082216),(859,213856219611140),(860,216055242866692),(861,572019281996005446),(862,17531379946473710038433798),(863,118761551708253),(864,213858904293420),(865,222652312633348),(866,3318039),(867,224851335888900),(868,572025878663061551),(869,1153060607593136285),(871,14905478148554867605533),(872,20937612838337926415639070233078210578),(873,3350793),(875,3252501),(876,563017027187785773),(877,3318037),(878,3350805),(880,3252503),(881,11953868506118054551622),(882,3320765255823988736044),(883,3350807),(884,3219739),(887,10847144930335655264275),(888,572025878663061566),(889,563000534983155748),(890,88520954478620),(891,255041945181172799619350069264),(893,917576),(894,3252517),(895,62128917299217),(897,3350821),(898,4990042282926540199340384112410758),(900,3252519),(902,563003285440167961),(903,508963389318750249),(904,216057927548972),(905,213861052039244),(906,139103053717710),(907,216060075294796),(908,222105241501740),(909,224854020571180),(910,436896997912944648),(912,18610672678221916912980718385530798089),(914,240189082819691435953056456774),(915,37478951172067865758367772),(916,2990397),(917,4169211883928577843206),(918,6241632285),(919,160531650773029),(920,391851654649405462),(922,3252549),(923,3318085),(925,3187015),(927,37783101318059662709833774),(928,224853684854790),(929,3318087),(931,222657145061452),(932,1143993478645817377),(933,217709342736460),(934,27381252195),(935,4685981958111276752969),(936,3136207726600731697158),(937,33853465129440271045066768),(938,7231862353554427674757),(939,3318097),(940,2039910),(941,7933005261542140330129),(942,9445746393866841956512),(946,309519165997400627436425879556),(948,1148557009174143191),(949,4058747614811174461495),(951,90712930852872),(952,554003234219024457),(953,4612194978517299568665),(954,572019281593229374),(955,17593863946245),(956,1148541615004664012),(958,140202833862860),(959,4612240023311276949550),(960,3285357),(963,68722496970784),(965,563012082338439197),(966,860291444220592181),(967,14647106647829904506884),(970,232759931426677612220204130308),(971,4685909891720541560857),(972,9408924968811891458255),(973,222105442885678),(974,66498778815166203975770182),(975,436900846203641888),(976,123315045791160495952724012),(977,27203967239142594794635270),(979,14905541237433698844704),(980,224855832338438),(987,8523409190181364228249),(988,1783494178089844768),(991,631416522429119541329473060934),(992,1148557008301646014),(1000,563003285104205849),(1005,631424382291869186307911303358),(1008,954848891298914397),(1017,8117351106738832638004),(1028,1008889885857849397),(1029,76473708756679523212951740),(1030,15053007084392475664460),(1034,562979093835259945),(1035,77078356160951921304854741),(1036,240189082819655403304323792905),(1037,633902377437140877203553362065),(1039,83568722632727),(1040,15053106167432971141196),(1041,572024230469156911),(1042,1819524076835577909),(1043,563017030140936269),(1044,240189083041065877835476443206),(1045,1139528367697477686),(1063,62871706577752443885592718),(1066,116556286443604),(1086,9372080965826292457557),(1087,463922444504809545),(1088,4575283464424686731308),(1089,69827377741886),(1090,62129655373872),(1091,563012081533165641),(1092,4685981958111478079561),(1093,110511187443849),(1094,77380661434343326463181007),(1095,463909248217432086),(1096,463922444504735766),(1097,572024230469492798),(1098,563012079989465129),(1099,1153061708313116883),(1100,633902378359595112352035946518),(1101,4649079440771954163756),(1102,8117549265122436989068),(1103,69827176136751),(1104,51682885394454),(1105,213859239911468),(1106,34088551882774),(1107,37480131907821365579317276),(1108,9408839395470833500310),(1109,118211795820677),(1110,1148557009912430812),(1111,572013783632502857),(1112,68723033915428),(1113,3542202753600629358668),(1114,178125984563269),(1115,64987179143083960426365063),(1116,1040449724912705683),(1117,140202699579596),(1118,120960709206169),(1119,9408839394920943370390),(1120,77380661366794279854874822),(1121,51133398310982),(1122,2875675),(1123,32989040255012),(1124,5192928284427686408865239228973212),(1125,626473224678613065226743316512),(1126,1892424),(1127,900805697582309448),(1128,77380661434362018832048285),(1129,1139529467276443805),(1130,121510330744989),(1131,192965498683396),(1132,15089679859869974413318),(1133,572025879736934494),(1134,9445872508950931939516),(1135,9445872508949925167261),(1136,972894631259349149),(1137,140200551833772),(1138,51132458672198),(1139,3136207730449156767750),(1140,553996086185402441),(1141,68726725247029),(1142,1139534415481462938),(1143,139103053660317),(1144,9445872513899069415476),(1145,802219301633099083632540696625),(1146,118207768879236),(1147,100615582834820),(1148,819740898182479925),(1149,972894631594934429),(1150,119861063303365),(1151,2576175538829759720132764454305838),(1152,123709488275657),(1153,222855504012178968679329153063),(1154,62126568054816),(1155,572019278774345760),(1156,9076798001594171539609),(1157,69827377725500),(1158,69822679744544),(1159,224858516987950),(1160,69822679760934),(1161,69827377725493),(1162,130302598029444),(1163,67103352950395507508174889),(1164,508950741579571237),(1165,572010484828921881),(1166,4685936918815998140457),(1167,118761685950597),(1168,900803498021822473),(1169,139100905914420),(1170,314474552452552297287644577820),(1171,3320792278522472734724),(1172,56825564333197164900786201),(1173,68010268680586249578455185),(1174,572010484829143110),(1175,34088551882790),(1176,62871706505693199774892168),(1177,139100905914525),(1178,53332622876701),(1179,3320765255824928448516),(1180,1819516376025833504),(1181,69827377856604),(1182,4685860351023115575320),(1183,77380661402831324217852123),(1184,140204713058492),(1185,68010268680581851062206621),(1186,508960090381426720),(1187,68723637919776),(1188,140204578291884),(1189,68723033899040),(1190,4612194978515151822873),(1191,62125158744072),(1192,436899197472735261),(1193,4169401049959085973529),(1194,100061396803607),(1195,30240126844950),(1196,68727664943149),(1197,508960090515644448),(1198,572025879736582199),(1199,83015275585544),(1200,3800470672084522532871),(1201,314474553042857120893388791878),(1202,218254266122244),(1203,10201243701),(1204,16711606324),(1205,103912238432348),(1206,77380661380305078804144288),(1207,37782363340203724858834988),(1208,495452590437032015),(1209,33551454981412405790564396),(1210,4612235519709502054408),(1211,4132561606655657492524),(1212,4132561614353581309996),(1213,77380144799408472895103136),(1214,218258762801158),(1215,255033179546553311831286497284),(1216,508960089106333764),(1217,217707194990636),(1218,495452588020785190),(1219,328801260268757017),(1220,9408979020803646873652),(1221,68725651431484),(1222,1013427027301343385),(1223,495452588758982663),(1224,1747420847360221188),(1225,172884213875398587594234579631053092233220),(1226,8117414157133615865989),(1227,1139548159443697837),(1228,117106310848599),(1229,4685909896117984157740),(1230,66498853138067005710278681),(1231,436895898602676297),(1232,14351814601070975533060),(1233,69826370822199),(1234,122610378350624),(1235,328793011515498503),(1236,34156250045217882449068076),(1237,508967237542346769),(1238,4990022472863264961743147158880390),(1239,117651435364375),(1240,6715317457704702353462),(1241,38387896282777701094899756),(1242,1139529467276443854),(1243,572010484829126688),(1244,9298113844446847803421),(1245,3800421132487614603289),(1246,215426956307208103529487237144),(1247,62871780468309880617443461),(1248,83016819294246),(1249,572010485164728400),(1250,131954817900625),(1251,120960776315013),(1252,7969952822020266737717),(1253,24741763350557),(1254,53330340872217),(1255,1148557009375043636),(1256,4990044759106894406187790411268144),(1257,33854018585804027250196524),(1258,999917329071923353),(1259,4649007398023202455628),(1260,9664471073),(1261,10469679157),(1262,53330340814865),(1263,16711360566),(1264,508960090515800137),(1265,16711360564),(1266,98531513046213137300832328),(1267,8523368657784918974599),(1268,9371959420870940672028),(1269,118761685950660),(1270,2287643987311497232388),(1271,77380661402831324217827543),(1272,328789163828887577),(1273,60480052420678),(1274,495452589698629654),(1275,572019281995890736),(1276,62126433706001),(1277,508946894765039624),(1278,2535578531971291479010751478612009),(1279,1144046259566682280),(1280,140204578554060),(1281,68725651234869),(1282,8523409190731657134287),(1283,9187491979034535583942),(1284,972895730301067411),(1285,118209782145156),(1286,954851641957425205),(1287,129757539246117),(1288,123709488275613),(1289,495452588557656105),(1290,67627347927110),(1291,572025879736991852),(1292,69823436044572959950012569),(1293,118761551708325),(1294,4990062091780815136696132941717512),(1295,7969898751338826875026),(1296,118761551593565),(1297,563012082338471996),(1298,9408960997608574746814),(1299,508960090381426713),(1300,9408979012556504358964),(1301,77380587521266241387331744),(1302,1148538315999994006),(1303,563012079385419817),(1304,222656809082886),(1305,463918595878494230),(1306,68009493737162027396350088),(1307,495452589698654246),(1308,4612127419023585878035),(1309,77380661380305078736838828),(1310,572019282331623472),(1311,1085491219885859022),(1312,131951059410985),(1313,563003286044188752),(1314,6494006103054195196039),(1315,1139534415280120018),(1316,4169401060405856100425),(1317,69827377872958),(1318,1134992877668343840),(1319,1135007172124975158),(1320,77380661402831873436532908),(1321,1135033560404377661),(1322,572025879400980509),(1323,138004548583588),(1324,7047444454062500708488),(1325,309510702373046268248740380676),(1326,508960089106317320),(1327,62128917020689),(1328,1787959290313760772),(1329,69825498669118),(1330,1837530776884428881),(1331,391853304319385607),(1332,19042611016973841802141704),(1333,1144030862041358423),(1334,572019281996005431),(1335,4685972947612547407904),(1336,62126433837088),(1337,212944427136656475319624056836),(1338,3173083187703512612868),(1339,4575283472122610548780),(1340,1144031967324389497),(1341,34088551653395),(1342,53332421550148),(1343,572010485097168925),(1344,572010485097603104),(1345,67625804152854),(1346,14363033721),(1347,1148540514956067020),(1348,65893393982526506971316364),(1349,391851654649405465),(1350,74357239914028594380767382),(1351,77380144799410672321093833),(1352,3099287206958198734852),(1353,463924642386993193),(1354,1148536116775346377),(1355,2250750500262784475159),(1356,69822679752751),(1357,1139543212782469326),(1359,508960090381459488),(1360,328785314934104086),(1361,6936813529216949829772),(1362,9408979007059282010313),(1363,609133602755144512689227243670),(1364,9408965508355497582782),(1365,69827176046639),(1366,69825296998447),(1367,9150431829659867086900),(1368,69822142816288),(1369,1040453574143418569),(1370,9076798001594171465878),(1371,1148557009375387855),(1372,9408979020803647135934),(1373,463909248687333417),(1374,3320765255823653019654),(1375,68725651152941),(1376,8389361723),(1377,56631425687559),(1378,463924644064911433),(1379,572025879736737840),(1380,105007051849766),(1381,1819524072003149856),(1382,14228324405),(1383,38387564173826530413551648),(1384,69825297080375),(1385,8523595835),(1386,120960709206212),(1387,12684083232),(1388,360328107062009881),(1389,572024229395554336),(1390,69827377455136),(1391,508960088367898649),(1392,3099287206958534279172),(1393,247720521641435143),(1394,2751774725),(1395,1819484488779169821),(1396,9408924968811823866001),(1397,69826370846779),(1398,40878142403238241520247975905333608473),(1399,1148557009374912564),(1400,1148557009375428796),(1401,9076653868811559428119),(1402,122608030015634),(1403,69826370789398),(1404,77380439947316950446899353),(1405,68725651497020),(1406,222105241526313),(1407,69822209974304),(1408,1139543211976663092),(1409,4648863265240792809516),(1410,9408947493957323702462),(1411,314466089750377500405987090461),(1412,38386863166017186210103340),(1413,68009641311112967805321352),(1414,9335115471767049961629),(1415,563003284903239712),(1416,116004651442244),(1417,66800088347237478852345996),(1418,631423777459965944126303174809),(1419,508963386433019940),(1420,68723033874464),(1421,68727664771101),(1422,68727664812061),(1423,1824027674583752780),(1424,1783495277937418316),(1425,136903963369685),(1426,563003286044188704),(1427,563003284902903825),(1428,68725987065885),(1429,9076798001593969074199),(1430,9297978721614351212598),(1431,981902929958609095),(1432,309512213788597724866498904108),(1433,38388006891177951707627582),(1434,1080995317645164735),(1435,7969714099905612628113),(1436,8191327264457543311495),(1437,76472601794367327743131788),(1438,8117490733720645378193),(1439,53332421566486),(1440,9335174017465445949646),(1441,563012078579982361),(1442,436892599463739424),(1443,391853301903335431),(1444,563003285842878544),(1445,328789163828887559),(1446,1076479072627450006),(1447,9408979025203304317148),(1448,56628540227631),(1449,463924641380319239),(1450,2089231806845364757556692634509316),(1451,328784215422476295),(1452,7674638256168252850309),(1453,1148538315999994054),(1454,5172623582532897679568312717508646),(1455,68727664902197),(1456,1076486768202145926),(1457,633893310382759229058416877628),(1458,13429792697192867651637),(1459,77380661434359820211380431),(1460,572010483016982553),(1461,4990022472863264430258460295430169),(1462,307027567890899491850291560476),(1463,7315234848),(1464,129756533653668),(1465,105007051874326),(1466,309519165370229344977742381060),(1467,8191327264458147291289),(1468,508963389319012425),(1469,6936696433976968110220),(1470,1153060607123234868),(1471,120960574890137),(1472,118761551593619),(1473,1842020078028251140),(1474,68723168157732),(1475,68010268667072701447536797),(1476,123709823836373),(1477,563003285842878496),(1478,4612194978516762697760),(1479,68725651120160),(1480,1035913683047981109),(1481,1153061708313092311),(1482,314474553079813667132507897902),(1483,1013428677709635731),(1484,990910679573143685),(1485,819724959559327847),(1486,8191327264457341804697),(1487,1013422626838913157),(1488,8302025743298712903840),(1489,9445881516150522241214),(1490,9445881520549575532763),(1491,72240992355726661814173829),(1492,1153061709319610556),(1493,45943830283361617287807000),(1494,508960090381541455),(1495,9076770979996205965462),(1496,118761551708365),(1497,9408879927867479834831),(1498,75264524615085071064031439),(1499,216195324518277127),(1500,69827377741879),(1501,572024230469492791),(1502,123709555384525),(1503,9076798002144061571207),(1504,436891499951816733),(1505,563003286044237856),(1506,633902378359608698477062373582),(1507,572025878663061559),(1508,1139528917520195737),(1509,1130525566757953671),(1510,123709353959581),(1511,9076811514592278274198),(1512,572025879736934462),(1513,77380661308244735987212496),(1514,120960776315027),(1515,138554573168781),(1516,117111478493331),(1517,69823015346224),(1518,21104030036377521703014940302641840186),(1519,69822679760918),(1520,69822679785494),(1521,75264524615086170844102863),(1522,563017029201076269),(1523,1787969185918369801),(1524,62129789599785),(1525,1153060607525888052),(1526,103915594154037),(1527,53330475188253),(1528,4990042282019735149658621567631494),(1529,963883583445459077),(1530,9076622340864584368191),(1531,76471273272983254901096476),(1532,130299711848496),(1533,572024230469304367),(1534,563003285440143392),(1535,544997682218082321),(1536,7932955736241568268438),(1537,140204713058524),(1538,32946733884750300218564654),(1539,30829748465705265861550086),(1540,2951807851952473432101),(1541,2068956826090948387987620001529860),(1542,1013422626637562001),(1543,31131869222128982473883652),(1544,2324537475458849349636),(1545,88859848212345678522023942),(1546,4612235519709502054470),(1547,10201341985),(1548,224855832567814),(1549,563003285440069692),(1550,212951378644609234117274697752),(1551,123709689569481),(1552,2535528999559530187260511503294468),(1553,9445881522749001416924),(1554,172882053839338143529901008860700159057944),(1556,9408979020801432281245),(1557,1008892084880678937),(1558,563000534983090213),(1559,131957436235919),(1560,563000534513369133),(1561,1974392),(1562,1819524076029780000),(1563,9076798001594171441305),(1564,9408852905718818726041),(1566,1139534415213011097),(1567,14430150857),(1568,1139548152262303761),(1570,53332488618013),(1571,9261373532570748764310),(1572,572025879535558743),(1574,1148557008301424797),(1575,77380661294669605875671081),(1576,117112082866329),(1577,1139548160853287132),(1578,508960089911697440),(1579,14647093140879649087558),(1581,9445746396616225054880),(1582,572019281995808830),(1583,508960090381426717),(1584,77380144799411771630887057),(1585,139103322169557),(1586,1013428677710069917),(1587,68727060406304),(1588,1837521980522930254),(1590,463893304023654407),(1591,9408979023553500029150),(1592,436900846203306001),(1596,463918595274121235),(1597,33539064520742),(1598,56628540219439),(1599,495452590436966473),(1601,98531217821736868141146180),(1602,9408924968811555397777),(1603,10846928735012546469897),(1604,572010485164662857),(1605,4649011904371877331020),(1606,1148538315932745878),(1607,2250741493062791380996),(1608,53330340872221),(1609,122602056712224),(1610,1153060609606656157),(1612,2039880),(1614,572013781216305193),(1615,1747425245675167748),(1618,1013428677709635717),(1619,1013431426824708302),(1620,9408852905719624155286),(1621,132501352529944),(1622,62127776063527),(1623,37480869867659605177909324),(1624,12214853695),(1625,84023517582450822507331602),(1626,999917878961823879),(1628,1040455223679312073),(1629,34088954470432),(1632,38386900045993434027507756),(1633,123709689569425),(1634,124809335447748),(1635,53332622811168),(1637,11953868502269360668676),(1639,18740600954528664461189142),(1640,1144037465621504206),(1641,463924642588205063),(1642,21761550277852453192908804),(1645,1148557009912447198),(1646,508967237542551600),(1647,1819487238497837088),(1648,436896997912944708),(1649,391835709717291015),(1650,495452587550908438),(1651,999917878961954963),(1652,222854899623056136559195734025),(1653,8191327264454791602311),(1654,29017651170518961356374044),(1656,77380439947315850935247001),(1658,7933005263191407771793),(1659,1918587497651042828292),(1661,13503521126143398363185),(1662,9408965508355497320620),(1664,16106528809),(1667,463904850171043881),(1668,1148557009375469774),(1669,463901001410486280),(1670,2324505951910792208401),(1671,391843405828792327),(1674,1013422626637553797),(1677,572008833883758630),(1678,572013783363805225),(1679,224854221955118),(1681,53330475089945),(1682,572013782222954537),(1683,179771359150084),(1684,1130507972356915350),(1686,68726725238869),(1687,1004372540053184550),(1688,328789163828871193),(1689,508967235126427693),(1690,38085258954455229361668140),(1691,69827377856572),(1692,572025879736934455),(1693,85772108308513),(1694,255033179546553315131432206361),(1695,124257968168997),(1697,68723436593188),(1698,34088820334630),(1699,572024229798355023),(1700,3099395315889243996164),(1702,68725584339012),(1703,436891499951816712),(1704,8523726907),(1705,360328106927792153),(1707,62126568210473),(1708,105010944245801),(1712,68726724976693),(1716,218254266146822),(1717,62126568210477),(1718,68727060545581),(1719,508967236401504301),(1720,62129789599789),(1722,30829748429675369062522886),(1723,463901001544704022),(1724,563017031214809165),(1725,52232104517700),(1726,108308271325257),(1727,222109872152620),(1729,572019281995743291),(1730,222105442828317),(1732,67627347927078),(1734,3800452665382795665449),(1739,56630687752199),(1740,56631426015279),(1742,508950742452011053),(1743,53330475032593),(1745,10773132748769539981316),(1747,62128782958640),(1748,2619671861042153185284),(1749,119860794851527),(1750,37936372719621),(1751,62129655382057),(1755,40134926172177),(1760,53330475188249),(1761,69827176546359),(1763,572025877991931983),(1764,10469416985),(1768,68725584339004),(1769,75566055071188231870718099),(1770,77380661434357069687218333),(1772,1013431426824650909),(1773,123709890871453),(1775,7674732831760427630725),(1777,119685870012375052243550249),(1779,69825095983126),(1782,3099179118368118587396),(1788,66498963746517840032841861),(1790,62129655382033),(1797,722976025442998593239973699588),(1798,8389492795),(1807,3221561349),(1813,123705863905296),(1815,15053115172981817532478),(1819,9408695262138332397718),(1821,1639378441399410732),(1825,563000536124137532),(1826,243207575561093124),(1829,123709890199580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c0f580b302f9 0x13dc1e381330aea 0x11c0258bf30a0a 0xe4c2cb843f06f6) (w 0x944458491067a 0x11040fb83a3040e 0x2dfc2d3862717b2 0x2ce1dd850c804b)) (q (w 0x27da077c22901dd 0x2194433886d1482 0x270c3a4417d9026 0x12fc1fb817d0a96) (w 0x124359417d8ff6 0x200c0be86930ff6 0xf9c20c83e50b2e 0xeec2d183a3082e))) (q (q (w 0x9460f85a716fe 0x18743118441087e 0x26bc418402598a2 0x12c026417d92aa) (w 0x7ae30d8b04809b 0x28520fbc0490ff5 0x81e337866b0bf2 0x1182146cce30e81)) (q (w 0x145c2e7835913e6 0xdee245842a86cf 0x31921ccc7a70645 0x1a9c5d143c7887e) (w 0xfa601986c687cb 0x13520c6c18d04e1 0x14545e1440b8816 0x10664468b40882f)))) (q (q (q (w 0x1802220c62f169d 0xb4411a826b03ce 0x18040f4832088c3 0x137458d448b846a) (w 0x1b944b78afa8923 0x140e69b85b109ab 0x231a282c4091485 0xf4c3d0450d83ba)) (q (w 0x176e20485fe8b03 0x2dda2f7c3fb0bfd 0x39413e461b890a 0x281c17c837684fb) (w 0xe1a33ac6310906 0xc8a349c32b0802 0x10846d5470b9976 0x1086311846d0ab6))) (q (q (w 0x10dc1c783571ad1 0x16d4227808d050e 0x2792046c93b081e 0x1a24388860b0e7a) (w 0x7ec6c4473d95d6 0x35bc6d341fb9556 0xe8433a474987a6 0x64413846758b2a)) (q (w 0x1e9e2ec8a4a8edb 0x18f4223811508ed 0x24bc01a88a48fb3 0x9346188c1c901f) (w 0x8ac6d3481185aa 0x1e141fc85b50a86 0x1be438186c10e26 0x1bcc4cf88eb030e))))) (q (q (q (q (w 0x11a430686470c92 0x30c20c3c0ed05aa 0xb5423481870c1e 0xcc0768d26830f) (w 0x1a4c52e8c83086e 0x10de204832b133e 0x113c1d380e3126d 0x35ec20580668e27)) (q (w 0x25f435c874b0d9a 0x13341c3803301b2 0x1b362048a7d14ba 0x200a27ec4fd11b9) (w 0x166c38c48138eb2 0x9ec21d8a328b37 0xbfc2cd427b894a 0x2fb433d44a58606))) (q (q (w 0x11da1d8c6530762 0x3302097c46d025e 0x236c6bc8d51060e 0x19144ac85cd17a2) (w 0x1d2c3a98c568cf7 0x175c28f83da903b 0x19c423743db8b86 0x260c3c2808c8b87)) (q (w 0x2361658665121e 0x10aa338c6bf0cd5 0x1134560442b8902 0xa1444b88a890c3) (w 0x223635284830a5a 0x22341428b4d1669 0xfa2142c5950906 0x4e1c783870026)))) (q (q (q (w 0x22c445180ed1321 0xc1404543e9849a 0x22a607b89a0911b 0x1fb2458cb2d105d) (w 0x20ba3f0c7e11372 0xa4443148dd9362 0x1b4418486390b2 0x172c230492f905e)) (q (w 0xbf41f4869d1002 0x1ec21f4c24d04fe 0x29d23d7c7af0522 0x62c3f847b1806e) (w 0xe741d0850a8317 0x10362068dfc873b 0xe644878aab15fd 0x2c9c20b87470736))) (q (q (w 0xe4a1ccc64502de 0x1c621dec3c3077a 0x35c36182cf05c2 0xf0e5b0869c859f) (w 0x1fc220bc0250fed 0x22243fb407380e6 0x16962d287f08a17 0xc9c180822d0e35)) (q (w 0x24de5588d1f0646 0x22024aac3dd13a5 0xc5c51e86050756 0x26462e6858f060e) (w 0x203c149c0190525 0x239440c499f914a 0x256c513845f071a 0x3e607c840902da)))))) (q (q (q (q (q (w 0x131c40cc4d91665 0x201c402806d1216 0x213e213884e9343 0x1df40ac84bb0d39) (w 0x109c6ed85f30746 0x29140588247083a 0x566022803f0122 0xf9421689310745)) (q (w 0x157c2ac893e848f 0x1df420e842d0746 0x33f2498cb0b016e 0x1df40e982130976) (w 0x109c3f98155113a 0x2ae27d800d0156 0x84c1fa8a0119f9 0x24c3be81ad0492))) (q (q (w 0x24c405580b10122 0x2a8a055c63709f6 0x754175809116f6 0x84e14787bc83a7) (w 0x14451a406980d2 0x8e44f881c90fee 0x12ee34c86a71002 0x14a4297884f0745)) (q (w 0xc4410b82190976 0x1fc40ca81bb041a 0xe8c27f87f2841b 0xc440af85290a5e) (w 0x85e27688e30122 0xbac05880891511 0x154444b40898122 0xfcc1f6846f1952)))) (q (q (q (w 0x1b43fd84750112 0x13ec1d187f9083a 0x85c0ae84ef09fe 0xc3c40182eb0122) (w 0x83471b896911c6 0x1a4276811f02be 0x2c4a044c21304b2 0x1fcc04882eb001a)) (q (w 0x238c18783110122 0x91c12480b6841b 0x32d464686970ab2 0x1b44a487fb0a5a) (w 0x2ac22b87f902b2 0xfc02281b11006 0x8341458969009a 0x57c12c84ed0112))) (q (q (w 0x21403482130c6e 0x116109816d0ffa 0xaec4018b87004d 0x15842ae83f50d4a) (w 0x14bc20e809f0be2 0x55c25e83a308ae 0x3c06280c9181a 0x200a034c7fb0236)) (q (w 0x1fe4036808992d2 0x12c01e80ab0193 0xf63fd80690086 0xf2021c4fb0191) (w 0xf63fd8043010a 0x1a742ac821f174d 0xb940a18659095e 0x6b40aa889d08ae))))) (q (q (q (q (w 0x23c29689950856 0x7ac01085748087 0x27c2f88ddf0162 0x2d62010c8e30a5a) (w 0x1a74042821f0492 0xf942e480211292 0x10c2778ddb1986 0x74c5cf84e311c6)) (q (w 0x45408b800f011e 0x18dc276803d0a5a 0x47c0b680450ffa 0x5843eb815f0426) (w 0x5843de40218426 0x1ff2021c7d7007b 0x12e0898045982e 0x1a669d8c2b0f95))) (q (q (w 0x1e92010c0050041 0x1f5c007816500f2 0x2ae4ec87fc813f 0x2c649d8d2d1031) (w 0xc6449d85f91495 0xfdc2b08b63097e 0x1dbc55740c982be 0x1ffa08ac7f1024e)) (q (w 0xc7408a4117800a 0x46e25f890b058a 0x1764215808d0fed 0x78c05889a10a22) (w 0x191433088831496 0x23603687fb100e 0x34c4058c59f0fed 0x13640a1c97703ce)))) (q (q (q (w 0xc6c180890b1a6e 0x46c04683070632 0x2143f880050ffe 0x844038043182e) (w 0x11440089691006 0x23610984ed051e 0x34dc1d981431001 0xc6418d83011216)) (q (w 0x5fc557411b860e 0xb1418e81439a62 0x147c1bd89250fee 0x1fec08d88830a22) (w 0x2343fc84fb1422 0x11460b80850fe2 0x201c276803d0086 0xa3c4b480210426))) (q (q (w 0x1fec33d8116811b 0x201c02180451422 0x45e010808d051e 0xc6418085af0a05) (w 0x1ffc5e88a3d060e 0x2b1c08b87f9000a 0x2143f8808d0472 0xe8a010c021100e)) (q (w 0x1aac293852b11be 0x8e408a408d8582 0xe443fd808d1002 0x13b4010880505de) (w 0x11402188030426 0xa3c04289690fe2 0x1fc411c81428043 0x2e8424187f7010a))))))) (q (q (q (q (q (q (w 0xbbc280811f0ade 0x2da046c177100a 0x104026808513fe 0x11dc2ac800f008e) (w 0x2fac2228bcf027a 0x18f412c852711da 0x5dc4ca8a0b189a 0x10640282ef0a02)) (q (w 0x1041d1809309c5 0x20142fb8177011a 0x72417e8af28083 0x1fc402f83250252) (w 0x1043d2823d010a 0x10631e802104b2 0x11e63180df0ff1 0x714046c17f04e1))) (q (q (w 0x1f5c0238804822b 0xff41ae40418082 0x1be407785f50e76 0x14c4c881891606) (w 0x7140e4801503ca 0x8e469182a913e2 0x30043b68a0a808f 0x348c17e8047032a)) (q (w 0x143ff8a71058a 0x1ff404287f10472 0x964139845b0082 0xe4404440418042) (w 0x10640280410ff6 0x28c023cc630ff1 0x3d455080b080a7 0x14a044c7f10042)))) (q (q (q (w 0x10c455340539602 0xe6c20087f70e26 0x144428a851b0f52 0x141c2a3854b0ff2) (w 0xe443fd84bf0a12 0x1fdc2888aa6822f 0xe6c5508547074a 0x1ea45408a7518d2)) (q (w 0x46e3fd80e301a6 0x46c3fc857106c9 0x19f431186431a8e 0x201c0bf8c6d022e) (w 0xbbc57784f5155e 0x14c3fe85b90fe2 0x200c08f83910ff6 0x261c2b38a0e80a7))) (q (q (w 0x29d41ab8ac318da 0x33c2cf87f71542 0x1ffc02987d701b6 0x9cc04480050b72) (w 0xe443fd863d0042 0x20044b488030fe2 0x10604288050082 0x20aa029c6ab09f9)) (q (w 0xe32042c8310092 0x16c4c9408997ce 0x45e1cf8b3a819f 0x2f0a08dc6a717a5) (w 0x18f45fa413d88d6 0x5563528ba48287 0x27ba0acc1730769 0x18cc5b341658c6a))))) (q (q (q (q (w 0x74e31a84ae8363 0x1d520dcc5330371 0x12042b141eb80f2 0x84e2ca8bc4841b) (w 0x2c5210bc6a71475 0x121c50c421f8c6a 0x9260bb881a848f 0x1f6a0fdc1ff03f5)) (q (w 0x17545ca42bb8b2a 0x2e0058df88583 0x2cda172c645113d 0xd641ed430f82e6) (w 0xd662d788f28623 0x1fc21b2c6190841 0x9143f8429f853e 0xdee2d487f0848b))) (q (q (w 0x1fc21dac5a10fe1 0x169c3f843db8b32 0xa5614a87f087db 0x1fc2120c2410fe1) (w 0x1c43f8407d80fa 0x1de03b87f080e3 0x6ea14dc29b0fe1 0x6f40c941bb837a)) (q (w 0xa960de82a48327 0x21a1f9c1bd0b55 0x6f41534087837a 0xa860de82a0854f) (w 0xbda0dec1bd0545 0x333c19142a38bee 0x94c61242f7864a 0xb742a68d3687eb)))) (q (q (q (w 0x51e5558146883b 0x152c1e9846b015d 0x10865f48876815f 0x146c29d8bfb0dc9) (w 0x23aa215c64509a6 0x1a846ea44af899e 0x12f62e0880a8977 0x332a271c4831769)) (q (w 0x173c2f744ed8e72 0x1ce41fd86e289fb 0x1545f386c70e96 0xec05a450380b6) (w 0x132c39f403b8172 0x132e66285748173 0x4ee0d981b70275 0x25d422f8065019d))) (q (q (w 0x2092067c645050e 0x1ef428e80cf0e8e 0x1fdc1f08391100a 0x6de0708794819f) (w 0xf840db85af16bd 0xb0c35e43e18c8a 0xf846f380fd15a6 0x191406782890ca2)) (q (w 0xe443de88050fee 0x1f4c02487c6819f 0x7241aa8c068513 0x8e42d7826f0826) (w 0x2d7c1728a2f0602 0x201432282d50116 0x22e13982af0722 0xe44402888d0fe9)))))) (q (q (q (q (q (w 0x1fdc03680cf0116 0xe4433d88048117 0x1cbc6a1408b8116 0x9be1688d6a819f) (w 0x11221c8c8d51731 0x2a541c88b5b09e6 0xf8621f84188723 0x172c3098ac91551)) (q (w 0x104e0cf8a131526 0x114a20cc3470d35 0x8146ba444999a2 0x13ce697891688bf) (w 0x118a29dc3a70ea5 0x17fa2a6c46507ae 0x9ea2a8c2311a6a 0x9e46a2427584ea))) (q (q (w 0xd6a13dc22d15fa 0x1e9a1adc2cb05b2 0xeec1074563860e 0x16f45d486771246) (w 0x187c138420f8ca6 0x3ac0c589230777 0x15d60cf89848ae3 0x342a2cccab71a11)) (q (w 0x308a2d0c063046e 0x18d40d885a784ee 0x1e6451f41b18a5a 0x16a6242821f0236) (w 0x2fc2287c41b0a1d 0x16ae31a852d0a9e 0xe8c59785e51181 0x16e621484ff09de)))) (q (q (q (w 0x17140c7834514ad 0x1a641f585aa831f 0x14b421f8479063e 0x1ae03587cc868b) (w 0x32a22ddc41b0b75 0xd2c2e580f5112e 0x67c62785750506 0x14a42b045bd8a5a)) (q (w 0xbe438244eb89d6 0x21fc21c81b685f3 0x14a615787f4836f 0x1ce039807d001d) (w 0x229a03ec6c31271 0x61c42045c591ca 0x2b320c3c06d099e 0xba41cd45c98a52))) (q (q (w 0x1fd42e482f485d3 0x90c2268b448b93 0x10244ad854b0942 0x90e1268b51096e) (w 0x17be3fb87ff1002 0x1b322f8c31904f9 0xbf418d82e7089a 0x1fdc20480ed04fa)) (q (w 0x18d422d85ef1002 0x17be3fc811f0ca6 0x4e06c844d0025 0x17222fcc1df1b39) (w 0x133c40845ef8bde 0x1fe422d811f100a 0x17be3fe85c90bde 0xbfc18d891912fd))))) (q (q (q (q (w 0x20413e80d901ea 0x5bc2f887af118e 0x90c076840902be 0x217442f8841100a) (w 0x9cc31f806d030e 0x19b460283268103 0x5bc11e840b081a 0xd9c5a884090dee)) (q (w 0x20fc4288853109a 0x1ff4126811f0102 0x172431f85ef0932 0x202c17f8ad68103) (w 0x1d242ff85ad1102 0x128425f89d707ba 0x12dc4ad82b10a96 0x5be204806d0c7e))) (q (q (w 0x61e40582ef0fad 0x181c17385ad097e 0x18d431f82fd0636 0x90e0b484090ca6) (w 0x1f2040c0810d69 0x5bc40242e794f6 0x20402285c90d02 0x190c234440b9002)) (q (w 0x103617e83190d2e 0x160224cc7730f79 0x2c9438684b7171e 0x12643e7816d0992) (w 0x1724040840b099e 0xecc440440b8fee 0x1a742e585ff1ae2 0x144417e82ff0606)))) (q (q (q (w 0x13f447289d68933 0x19f423785ad0696 0x1c2c01882c501ea 0x116c31a84991b82) (w 0x144425f84090d02 0x194c0b6895b0942 0xf8c39585c48993 0x3e46cb835306ce)) (q (w 0x128442b84c9109a 0x6ba07cc16d12b6 0x13f41ac86650e6e 0x15ec4eb8da707ae) (w 0x3e433084d30d66 0x289c0b6895b0942 0x20fc3e3885110a6 0x12742e486810816))) (q (q (w 0x11b2040c63f0102 0x1a643118bcb16c2 0x1ff207cc6350d2e 0x23bc60140818102) (w 0x133c057854686b3 0xed4040436785aa 0x5b401087c28103 0x251c58c8c1087c7)) (q (w 0x23440fe440b970a 0x1fa20fec6530d46 0x7f431d82fd0952 0x18d435185730f82) (w 0x1fec0758805090a 0xfa20fec08100da 0x25fc40082c30c86 0x4cc07a88a505fe)))))))) (q (q (q (q (q (q (q (w 0x36431a840b02be 0x121403985290ffe 0x884076852d0d1e 0x1582039c1fd0102) (w 0x15cc3b4850107ce 0x259a0fec52d0d46 0xfac5ce407380e6 0x1a8c2b987690c76)) (q (w 0xb0e2968485100a 0x1f043b4821d0ae1 0x1a043e98bab0d46 0x24521f4c52d0a72) (w 0x88c33c80b516b2 0xc84491815f0566 0x30bc10e83e70646 0x1f043b488f105fa))) (q (q (w 0x201435186530ae6 0x62c1dd40b587d2 0xb14402852d0d46 0x1b43fd82c3016a) (w 0x1ad205ac0730102 0x2741d142b380e6 0x330c01d80b70126 0x24404d81d8813b)) (q (w 0xbe42ac803b016e 0x1c404e83a102ca 0x374c4d6403b8c6a 0xe7c32c844506ee) (w 0x1582038c6350742 0x3c06280cb08e6 0xddc5cf8c0d084e 0x2d4c16740918746)))) (q (q (q (w 0x3a4307860b16a2 0x27617a87f48137 0x1bb41c7832f000d 0x17f413f8137024a) (w 0x19247068253056a 0x222003ca7b1ba2 0x22663e8983069e 0xec122824103b1)) (q (w 0xee3d2818b098a 0x181205bc1770f49 0x37444d484d507f6 0x15fc14040c5910e) (w 0x16c4307823b0c02 0xbfc17e80c512b2 0xfec04440c58606 0x32e4fc87a48113))) (q (q (w 0x3a619381210189 0xf3c6ed80710121 0x14b43ff80e905d2 0x221c1398dd10c6a) (w 0x27e405b80cb05fe 0x2744fc80b70076 0x17ec4c7403b8f7a 0x1352003ce0d000e)) (q (w 0x221c06f80070112 0x8ac53d83231ada 0x27401d87ff0642 0x37c3eb88010f7a) (w 0x199422740078f7a 0x1814300861106fe 0x2c0c2e88d990b0e 0xb2c16c8319062e))))) (q (q (q (q (w 0x1c651882788077 0x1d42044c319134e 0xa0a048c2b1134e 0x2240488121034e) (w 0x2743ff82d90596 0xacc3de80071002 0x88405a80730102 0x19fa003c7f90fee)) (q (w 0x1a9c55b85bf04ee 0x76415e88ec80e7 0x14c03985e70746 0x14e3e08769156e) (w 0x87c2d4850f1bb1 0x1ce29686a7090a 0x20616280531009 0x1822003c3b5000d))) (q (q (w 0x2261d184bf0bca 0x11b2048c5cb1551 0xc54007409d8c46 0x32e1de880a816b) (w 0x198a074c23d1355 0xe8c33f85310b7e 0x30a43508ab711de 0xfb400341258976)) (q (w 0xbfc11a8b54800f 0xac41268dc1139a 0x35320d3c16d01c2 0xf4c39a86e5116a) (w 0x151c633854b0f72 0x133c56082b118aa 0x87e35a87bc83b3 0x26e26e809b0921)))) (q (q (q (w 0x34b44428b310c0d 0x14b435385b8846b 0x8f606f87ec8477 0x2542120c65311e1) (w 0xf6c003424582d2 0x6c635181b0800f 0xe8a13bc0050fe9 0x2adc350820f1726)) (q (w 0x24d424a823284ff 0xc92159cc5509a2 0x1d1c2588279014a 0x101c0b683ff0736) (w 0x2a60548804814b 0xb0e29686a30b4d 0x3c44cf88a30da9 0x33c38d42cf8032))) (q (q (w 0x195458c822b0e06 0x33e16a816d139a 0xba638486ef12c9 0x239a0d0c1a11695) (w 0x8e420481a101de 0x355c13787ff058e 0x172c329869d05fa 0x110a137c23919ba)) (q (w 0x130426681a10b9e 0x9bc28885430ffe 0x18d411c840919ba 0x1c3fe88010fee) (w 0xb140ad802a84df 0x1424270833b012a 0xd8c1ef888b064e 0x339c2378a41165e)))))) (q (q (q (q (q (w 0x28b432980070eb6 0x1d6c0558113090e 0x29dc1d440958226 0xb4416384c107fa) (w 0x198453885470a92 0xce44ec415b8472 0x14cc1d183a502b6 0x28b43eb80950a22)) (q (w 0x1c07587f50226 0x259c3ff826f090e 0xa443fd87fd1002 0x12c67a89d8812b) (w 0x3941b387bd02be 0xfcc025c8050fea 0x3664581415b8c7e 0x9be036889510ba))) (q (q (w 0x1924137806d10bd 0x1bcc33581810c16 0x56c40284cf05aa 0x1ff404a80070d02) (w 0x22041ca8d34812b 0xd2c623869682b7 0x136c62782fd01ea 0x6f2137c6351a0e)) (q (w 0x1c31f809504e6 0x201428287f6812b 0xd2c20942f98a22 0x18d4238846f0c46) (w 0xcbe5618a74862b 0xfac1178c390539 0x31bc2b987c1043a 0x254402852d0c6a)))) (q (q (q (w 0x38dc10c81ba843b 0x2252026c04d0d3a 0x188c315804d05fa 0x1fd461c861b0226) (w 0x87404a852d0c6a 0x259a026c967000e 0x136c07a8315090a 0x1c04a852d009a)) (q (w 0x25607a8314809b 0x13440041bb89b6 0x15ca026c2210ffe 0x34d210cc6a30c76) (w 0x33746d381c5040a 0x8be2d6880a843b 0xaec2e58cdd0ff9 0xcee11c8d5705fa))) (q (q (w 0x12fc2a182690439 0x10246d785ad1016 0x1342bb86810c7e 0xb4416280070472) (w 0x13419d87fd058e 0x13433987f7000e 0x45a10ec7f50226 0x5cc59e411784be)) (q (w 0x38dc0d9893302e7 0x276417e8093022e 0x45e5388d5702be 0x18fc204822f1b5d) (w 0x222c065422f8ffa 0x1fdc1b484871172 0x23bc08b82c5045e 0x18fc3fe80eb0fae))))) (q (q (q (q (w 0x1fd40898007009a 0x87429985310746 0xbf40a640cb900a 0x18fc33088950d66) (w 0x12c17c41178226 0x32c08b86610ffa 0x36ba025c0070fea 0xb44163820902b6)) (q (w 0x1a0419d840919ba 0x8e4025804d0aee 0x13433987f7000e 0x24cc15f87a48197) (w 0x17ac2f680e911de 0x1f5c17e82bb0b96 0x32c07a88f5114a 0x201402580eb009a))) (q (q (w 0x10343fe40cb8ffa 0x198444a894b0d66 0x134319863f0196 0x2202065c0070472) (w 0x355c13582ff0302 0x8bc1048daf058a 0x23341d2824d0812 0x13440287d711de)) (q (w 0x14c429983a301d6 0x306a08bc7fd000e 0x129439b87fd0666 0x225406c80ed04f2) (w 0xe9408b881505aa 0x32c29985310746 0x12c12680070472 0x9ac2268c088097)))) (q (q (q (w 0xb3432484688197 0x536022895a822f 0x12e400804b12cd 0x28b41d18d1513b5) (w 0x6f424287b70226 0x13431f848509d2 0x259c003804b0a5a 0x355a025c06d0ff6)) (q (w 0x90c0b481e716da 0x10240b780ef1b5e 0x1ffc3fb8b17033e 0x1c14787f50d02) (w 0x3352026c04b100a 0x3d4019828104aa 0x56e0cf83150826 0x24d41d183390fad))) (q (q (w 0x56c28885330a62 0x1e9458b8d0b002a 0xdf411c86530ffe 0x1fd408f804d090e) (w 0x194c0038c41051e 0x1363fe804b100a 0x56e025828f0fe9 0x17402b8cf70505)) (q (w 0x79e2c88a1d032a 0xdbc0f38627025d 0xf2427a83a30a66 0x107c12185ad05de) (w 0x5bc6d785cb02d2 0x18d4340840919ba 0x5be4028239023e 0x14441e08935030d))))))) (q (q (q (q (q (q (w 0xef421184e9048e 0x20c5ad83a300f6 0x1fdc1b484870372 0x310431f87a502de) (w 0x56c00388050ca6 0x1363fe804b009a 0xa0c67282fd0121 0x1043fa407b833e)) (q (w 0x7a439382b10f7a 0xaa455485cb0c02 0x114538832505fa 0x1ca417140918472) (w 0x2420b7c1e90b6e 0x194c0258007009a 0x17cc0fc88808123 0x18042d6867d073a))) (q (q (w 0xb2417e8aa90b96 0x29c44e58325058a 0x2440a281690946 0x61e32980070472) (w 0x181430083ab02dd 0xbf41548aa90b96 0x5be11c8a71064a 0x61c3e580df0121)) (q (w 0x12fc25e4091809a 0xb1431f81878a8e 0x22ec02287fd14e2 0x1c02680910a22) (w 0x165c4674091900a 0x18042d6867d11de 0xaec20485cb0bd6 0xc9416282fd1196)))) (q (q (q (w 0x8e4048804d14e2 0x1340228653000e 0x29c416281868123 0x144445d863f008a) (w 0x1ff402680070122 0x80408a404d900a 0x18940ec80919606 0xbf428884090d2e)) (q (w 0xc942a3854b058a 0x18d43408c6714e2 0x4562678ac10472 0xa0c00a803319ed) (w 0x2c5c0cf8d0b189e 0x5b411c87f50ffe 0x18d4010840d02d2 0x1d9411a4033822a))) (q (q (w 0x342c2e88015030f 0x35b411c8575162e 0x18fc359803283b3 0x1c025804d0cc2) (w 0x20c08880a08067 0x2ac20f80930846 0x14cc45d82f9008a 0x1acc08a815f0066)) (q (w 0x1984003804b0c7e 0x1acc08a4033809a 0x1984003804b0c7e 0x843fa4083809a) (w 0x2860178cf68127 0x387c5ba81bf19ed 0x18d411c8169081a 0x1acc049811f099e))))) (q (q (q (q (w 0x1984003804b0c7e 0xf8c055c083009a 0x1ef208ac04b0106 0xb42be41bf8156) (w 0x11b423784470232 0x254c24e834b07ae 0x233422d863f06fa 0x150c2bb80070c6a)) (q (w 0x454139804d099e 0x2ae0df80330156 0xa040e485fd0271 0x38c0698a5b033a) (w 0xff42028121024e 0x4540df80ab0812 0x13426780070106 0x20c2cb82f88107))) (q (q (w 0xce02686610066 0xac416c82cb030d 0x762026c23914e2 0x2c5a041cd570596) (w 0xcc3fe40ab809a 0xc9416c80708067 0x1c6571823914e2 0x96c1c9802904e1)) (q (w 0x13bc2aa84b3165e 0x2aa2014c15d02a6 0x12cc2f5865b057a 0x14b40ae81531bb6) (w 0x28141d14115811e 0x2aa209cc6230cb2 0x45422b85ed14b2 0x1a3c2968079011e)))) (q (q (q (w 0x1e62428d150272 0x45665c81b90745 0x6d209cc1b10431 0x197c03d834b0c46) (w 0x14b418a80f50a5a 0x1fc10a83a282a7 0x13a41b48cb90372 0xd2c02889fa830f)) (q (w 0xc3c09988450f6a 0x3120cec31508de 0x8e404180ab0632 0x67407a87ff0fee) (w 0x2014003815b0c6a 0x33ac00780110272 0x1a3c29684850096 0x2ffc3d240838066))) (q (q (w 0x1c04187f700f2 0x12140258ceb001e 0x1e6019868f0a5a 0xd2c5eb8b710369) (w 0xd040c8888f0056 0x454015c7ff033e 0x250c50f807f01ea 0x1c675800f00f2)) (q (w 0x4e40ad868f0a5a 0x1e60258033090a 0x20e29683150ffd 0x2ae3eb809b0ffd) (w 0x1440e5809f0099 0x2014242868f0266 0x2611c80110012 0xb845ba80d70949)))))) (q (q (q (q (q (w 0x3d43eb87f709ba 0x8e400888050012 0x201403c80ab09d2 0x14b4003815b0272) (w 0x260258033090a 0x3d447a812d0055 0x240c384850106 0x14b402580070272)) (q (w 0x260ad8033090a 0x154c52682fd0f81 0x5e471581750dea 0xcc29c800902be) (w 0xbac0c64009800e 0x14b451685c28023 0xc9401d8a708057 0x1fd401087ff0fee))) (q (q (w 0x201402586810472 0xee003803303fa 0x17c014808f0f49 0x29c409482c500a2) (w 0x2ce40108ce71416 0x250c01580f50fea 0x1ef401d8481041a 0xcc29680070096)) (q (w 0x2405140298012 0xa602582770052 0x342a015c0090f79 0xbf42de403b80ca) (w 0x26c40286a30f82 0x1f7a026c7cd0f76 0x8e406f87e70076 0x24152403b809a)))) (q (q (q (w 0x18fc003802904e6 0x13635182408053 0xc9202fc45b0211 0x1ae436f805f14d2) (w 0x248409480bd006a 0x38c0bb810b1482 0x17e0af87bd006b 0x34c53a82390341)) (q (w 0x38c03281290626 0x116c02f803b0fee 0x2401487bd02be 0xd201dc0070066) (w 0x14527403582be 0x1c411e405f94e2 0x6c401a805f02be 0x57c02587bd0076))) (q (q (w 0x1c01980090052 0xee020883a806b 0xb6405b8d0d1605 0x1a0453883250596) (w 0x134520803b02be 0xa4025841502ee 0xee00380330056 0x2415b807110e1)) (q (w 0x12040a9802902be 0x1c019802b006a 0xd42cb803b04e6 0x25403d40099002) (w 0xa41a5809c8053 0x28c2015c635189e 0x484141403395c6 0x27c413d80330636))))) (q (q (q (q (w 0x12040a94033833e 0x260048220806b 0xee4f88e1f06b5 0x2a7a004c0090ff1) (w 0x2d34161404b89a6 0x185a026c6350ed2 0x3c4321874d0182 0x5a436d86970e36)) (q (w 0xbf417f83031c3e 0x22541378a7104f2 0x18d416a824d145e 0x1be46d1405f8472) (w 0x1c657288a90246 0x10246568b491205 0x15a451c86b680f3 0x60c19a87330d82))) (q (q (w 0x1e44f881c70452 0xd4c204823100ca 0x180c2a8407986aa 0x1e42d78d6100f7) (w 0x254c6a9871d06a6 0x382a03cc40900ca 0xb64381890f1c3e 0x348c0b689cd0caa)) (q (w 0xcb40e440838472 0x2560328a68811f 0x28bc16c802114e1 0x225401083248137) (w 0x262455c8084813b 0x4943eb40858012 0x27e3fd88050fea 0x27c1698c910ff9)))) (q (q (q (w 0x2bc2055c2110012 0x21419382c51192 0x20140b481450d42 0x84400487fd013e) (w 0x1ada042c2fd0156 0x2c0c3bd82011696 0x12bc0c0840f075e 0x262c22786f310c2)) (q (w 0xb5426780ed01b2 0x1c00485f70d02 0xeba055c7fd010a 0x29f46968015070a) (w 0x8044eb81c50392 0x2ff42a38b0307a6 0x1fd4010854b171e 0x242fb86811582))) (q (q (w 0x2ac22d84cf000e 0x2163fe8221010a 0x303a055c2690389 0x67c01781c50302) (w 0x9340768d0b09b6 0x1ffc2f188048183 0xbf400480070182 0x83c54340c1810a)) (q (w 0x18d43508ab9156e 0x2406080c5900a 0x205400e40c185fa 0xb5412684af1836) (w 0x35e4518c9e81a7 0x5406b82d91859 0x42e685819f038a 0x133c60d840f0cdd))))))))) (q (q (q (q (q (q (q (q (w 0x133c08581c0822b 0xbfc18180c101a6 0x1c00485f7010a 0x2f414040858442) (w 0x13644bb40c184aa 0x1ff2069c66b0cd2 0x65471b4085810a 0x63c4248a0b13e2)) (q (w 0xe8c3e986250b3e 0x198c31186590c36 0x1f0429686971076 0xf9400386a70c6a) (w 0x1fec04282fd0012 0xbec335410b80da 0x6b43eb4125864e 0x12fc21481311242))) (q (q (w 0x1c0c3c285b50cce 0x7140e480150312 0xb6c1658b030402 0x17dc340812505aa) (w 0xe94321810b000e 0x1a5c32c83a3084a 0xf94353852d0c6a 0x884004808505fa)) (q (w 0x156c24282a48217 0x18fc4bb8667097e 0x9cc21283a50bee 0x190c32c83a3100a) (w 0x18d43e0852d0d2e 0x1c00483e50d4e 0xbf417f83030ff6 0x42e042806d0216)))) (q (q (q (w 0x1a9c31a852d14a1 0x1b408581db0ff6 0x21600482fd010a 0x342a049c2d50125) (w 0x2860e08e1f0142 0x22085c8e30fe9 0xc8416281259282 0xc82096c805010a)) (q (w 0x21409683250126 0x5a405080088127 0x348c092880505aa 0x1c1928321058a) (w 0x1c70f89ed010a 0x2863fe8093010a 0xb1416c81251009 0x28605080850642))) (q (q (w 0xc82092c24d1029 0x28404280090102 0x1f3453d803a8103 0x8343f38073108a) (w 0xb6c16280530d4e 0x1a9c2de80810b26 0xc84192815f0012 0x21400380a10126)) (q (w 0x2adc1ac403b8442 0x12bc00e8c1a80a7 0x20ec00ec2d5022e 0x20cc07587dd00a6) (w 0x269460140538bee 0x27c00440739572 0x1d6a040c0eb00da 0xd3c1c540858226))))) (q (q (q (q (w 0x350c1d989790386 0x8b47068ac110c2 0x334a049c2d51ba2 0x260c069897d0c16) (w 0xb5411682250126 0x210c04288088127 0x21943d987e50126 0x8dc2fb80eb003a)) (q (w 0x14c040822d044a 0xec11682250012 0x24062801d800e 0x2fdc1628bee80a7) (w 0x17dc340883b1282 0x238c4e788048103 0x1ff402982fd0102 0x1e8200ec01d0012))) (q (q (w 0x2ff42a5841107f2 0x1d5c3bd8115063a 0x2b0438c86c10e36 0x8b43fe8053899e) (w 0x8dc00485f7044a 0x74040c03b000e 0x201200ec06d0ff6 0x341c17e831b00e6)) (q (w 0x1ffc003803b0012 0x9fc2f3892280e7 0x2014042c6351282 0x1ff4110800900e6) (w 0x894029401d803a 0x14e2678abf046e 0x2200ec0810039 0x7600e80738b26)))) (q (q (q (w 0x201400e85990011 0x20b2040c06d0ff6 0x20d414e80930476 0x20401d80090bee) (w 0x5ea04fc007003a 0x16ec3ef80a19bb6 0x1a9c01d82230f5a 0x31600e852d0012)) (q (w 0x24c3da80a10fcd 0x88c2fb85bb018a 0xec11b80090d4e 0x3ac003801d0a5a) (w 0x27c10b859f0102 0x222049c01d0012 0x13940bd8ae909fe 0x1a9c3d58c85085a))) (q (q (w 0x28a044c52d0c6a 0x85c12c828f0022 0x20411b80930112 0x74004803b0446) (w 0x1ed2008c073000e 0x1a9c64284850056 0xae29680070012 0xc5c1a7896f16b9)) (q (w 0x16f462782fd05fe 0x8b411287cd033e 0x1ffa039c52d0c6a 0x2435380730066) (w 0x8dc008802b0102 0xce00e803b000e 0x1ce3e680350f89 0x1f9a040c0330fed)))))) (q (q (q (q (q (w 0x37c040823b006a 0x24015803300e6 0x74008803b046e 0x8840048593000e) (w 0xbfc29140078ff2 0x1afc2a540118606 0x20cc416841f0812 0x2f2423f843f106e)) (q (w 0xf0a00ec63f0d66 0x10fc31a8c37177e 0x3d45b9402b88fe 0x22ec238802b0067) (w 0x11fc21f86351762 0x1ad401ac653000e 0x1c31f86b3003a 0x3e40198470803b))) (q (q (w 0xce003843f0c6a 0x20044ad8343083d 0x11fc01988bb0a22 0x743fb87fd000e) (w 0x1c01286b50fea 0xbf4068807c803b 0xecc2ff85cb1552 0x10fc15c805b00aa)) (q (w 0x38ea01dc635000e 0x1d845b780738f02 0xec45384e709fa 0x3744ad85110942) (w 0x1f0c2048a2702da 0x20dc4198835105a 0x194c33080070896 0x269c24c82e680fb)))) (q (q (q (w 0x29c204895b144e 0x198460b88010f7a 0x2063fe86350ca6 0x2d4416882c71a79) (w 0x210c42287c5034e 0x1f4040824d108e 0x9b43164081803a 0x202c4eb8b790ace)) (q (w 0x172c2ff85ad0766 0x128425f84090c7e 0x42c17689968113 0x12fc28880891552) (w 0x1f0c1f18a2712b6 0x20dc4198835105a 0x10fc31a845b0d02 0x2040038653003a))) (q (q (w 0x23942bf8c7a8113 0x17fc29a88a70e4e 0x8ac40585ad09fa 0xc8c3858325058a) (w 0x152c25f84a10932 0x1984225863f12b6 0x24e20480070ca6 0x18d43e787cd008a)) (q (w 0x1c2453081f4813f 0x35c413c89830d86 0xbfc181869d0b96 0x302c38c40a185fa) (w 0x348c38586c30456 0x16c0508a7b1b82 0x102404982b900aa 0x194c003843f0c6a))))) (q (q (q (q (w 0x257c45f409382da 0x1c82050c34b0706 0x24c400406180c2 0x1acc0448081013e) (w 0x2063fb801d0c7e 0x144402289c50a91 0x2063fe801d0102 0x1b0a00ec01d0f79)) (q (w 0x172c230827901a2 0x93417382fd0d32 0x2260b6895b0a22 0x275c39b834f0dc5) (w 0x17fc6b883b304f2 0x1a0417e86990b96 0x139a04fc5110942 0x1b3c29282cb072a))) (q (q (w 0x8ac3af87671306 0x348c3858be70d86 0x112c3408a7b1b82 0x5b44ad84a1000e) (w 0x1b8a051c05b00aa 0x9e41eb80c58e6e 0x190c587895913ae 0xbf404f869710e2)) (q (w 0x1fd404480930146 0x144415c805500b6 0x289c204895b0942 0x18d422d844b0d02) (w 0x5b40408007087e 0x1ff43fb8801003a 0x16e23d8aa4803b 0xf7c00780770725)))) (q (q (q (w 0x11445c088d50166 0xcdc23d843f1156 0x1de35981650746 0x18fc00e8a9500b6) (w 0x27543de401d800e 0x1f12049c0070103 0x7204fc7cf029a 0xabc04f40a38126)) (q (w 0x1f2c00e80a30a22 0x1d8204fc01d055e 0x13f42e7874900e6 0xec06e88a709ce) (w 0x256c4a284090942 0x1c22587f70ffe 0xbd4329866102da 0xee04f801d1002))) (q (q (w 0x275c068834f0a05 0xae43ff8805161e 0x256c4a284090942 0x10fc31a844b0d02) (w 0x1fdc0b6845b000e 0x7401d880105ea 0x1444131401d813e 0x27c00e880102da)) (q (w 0x18fc03b401d8ffa 0x1c00e805b152a 0xee31a8816803b 0xb6c59484d7015d) (w 0x2b84050862880b7 0x18d422581290572 0x3a039c007087e 0x153c3e1868f06ea))))))) (q (q (q (q (q (q (w 0x19c203bc479087e 0x229417e8aa90c86 0x11e421f82d500ee 0xc7c1f581f301ea) (w 0x31bc40280070c6a 0x18d4003831f07d6 0x10fc2d580070102 0x81a03bc00708f2)) (q (w 0x1a3c13087cf058a 0x27ac0c58347001e 0x11e42a78453097e 0x1a3c3e2409f887e) (w 0xd1c04f800f070e 0x11e42a789eb0652 0x20143ff8007087e 0xfac1a58c6f00ee))) (q (q (w 0x7423c85ab063e 0x1de003843f0c6a 0xbf455486431391 0x7cc07a87f5114a) (w 0xc7c1f58c6f100a 0x11e421f85ab0c6a 0x372204fc007003a 0x27c5058479194a)) (q (w 0x7400381f300ee 0x223c0d1872a813f 0x28e41d88710fda 0x140c138864712d5) (w 0x46405d825d0316 0xe2c20180550146 0x3d408f844b070e 0x12fc4f583291422)))) (q (q (q (w 0xbd421f847908a6 0x31bc04f88010fee 0x153c18f834b07d6 0x740f984790b56) (w 0x1dc003843f0c6a 0x26d200ec007187e 0x1de21f847f1766 0x16a00ec3db0039)) (q (w 0x269c044405b82d2 0x1acc044c0a702da 0x28e47e8ad4813f 0x255c17e81950c41) (w 0xdbc23b80f5114a 0x1c21f86350bd6 0x1de03b87bc814f 0x2cba057cd7d13ad))) (q (q (w 0x2ce23d839111c2 0x1f0a05dcdc90f79 0xec402410b86e6 0x73c4bc8d608077) (w 0x761da801c822b 0xac47c8d59106d 0x20143298bc9006a 0xca015c01d000e)) (q (w 0x11fc31f87f50d66 0x940158661000e 0x2cac209402b800e 0x2112019c63509b6) (w 0x172c019886f092e 0x18d4329807d0d3a 0xac00e8007087e 0x21dc04f8848806b))))) (q (q (q (q (w 0x27e31f87d31076 0xbf44378adf0f99 0x194c03e80350066 0xac003843f013e) (w 0x194c0194035803a 0xd4435883310ca 0xce00e8007087e 0xd63e7805f0f85)) (q (w 0x211202fc94d106d 0x17c137886f0112 0x74003844b006a 0x20cc137886480bf) (w 0xac31f86b300be 0xce0198661003a 0x2cc08581bb00d5 0xac019847b08da))) (q (q (w 0x74003843f0c6a 0x11fc48f84e88057 0x2daa019c02b000e 0x1f0c02fc40902da) (w 0x10fc31a8837105a 0x1f601987bc80d7 0x102403e899d16d5 0x29c38a843f0c6a)) (q (w 0x1fdc015801d000e 0x2acc019806b013e 0x2004015801d000e 0x253401a402b8ffa) (w 0x1984225863f0d66 0x7400380330056 0x4600883888057 0xae3fe802b1001)))) (q (q (q (w 0x18d43de805f0fed 0x1c01589d5087e 0x282a019c801003a 0xcc23d8ab5123e) (w 0x1ff401580070c6a 0xce003803b0057 0x1c21f86351211 0x3040cf8caa806b)) (q (w 0x112c5c2805b059e 0xd43e18125000e 0x1ae019802b003a 0x4f41fc8927130d) (w 0x3845b580a1161e 0x112c31a82d502da 0x1f600e8007087e 0x7403e80111059))) (q (q (w 0xac2cf803300d6 0xcc03e87bc8023 0x1fdc003801113aa 0x463fe802b0b3e) (w 0x260441b802910dd 0x30dc34d834b0652 0x7431a800708fe 0xa640286530f7a)) (q (w 0xa4015c11f0549 0x2012014c63f003a 0xa4015800700ee 0x1c01d863f003a) (w 0x238c3df40298fee 0x4a405080f50046 0x28a4010856716d6 0x1402f887710de)))))) (q (q (q (q (q (w 0x10fc31a87bd00ca 0x7412c800713aa 0x2c0a011c0070076 0x1c3c0b782a91396) (w 0x211453882391a46 0x1401088470ace 0x1f1432989891452 0x9cc4ea80231092)) (q (w 0x1c21f86810052 0x1c61f8011003a 0x261c06d8d488047 0x2b8c05080f700e6) (w 0x18d45b58aa11a9e 0x194003843f0896 0xfdc4df4029803a 0x3c1c387ab11f6))) (q (q (w 0xca433687dd021a 0x16c2388bbf0696 0x11fc61b869b0d7e 0x1f5a015c43f0f86) (w 0x1ffc02d836f11aa 0x11c41a580f50cbe 0x18d423f8c37117a 0x740118007087e)) (q (w 0x1c31a802b0f7a 0x1b7439c402b8046 0x466580f30067 0x2a8403980bd0142) (w 0xf8c01dc05b16d6 0x1c21f844b0c6a 0x17e00e8065023e 0xac02f816d0051)))) (q (q (q (w 0xa63fb80230022 0xae0038c3f0102 0x112c31a80210075 0x740328007087e) (w 0x8c61f80290056 0x30fc3fb8011000e 0xa92008c7fd000e 0x24c00e863f006a)) (q (w 0x261c19484548047 0x11e400e843f0046 0x1c31a831f0696 0x4448087f70022) (w 0x11fc5d84011800e 0x28a00ec7bd087e 0x1a011c547097e 0x14cc29883a3003a))) (q (q (w 0x5b4011401d8022 0x14cc2888007003a 0x14b43fe80110a62 0x7640380118022) (w 0x1ef422d893d0a51 0x2ab41924023803a 0xa63a38b091afe 0x184c2ee835712c1)) (q (w 0x11340ee826b0c1e 0xa416883271832 0x1d1c3c8839b0a8e 0x12dc540854907f2) (w 0xae05e89648053 0x8e02780230ff1 0x8a01ac30504f9 0x141201dc63f07e6))))) (q (q (q (q (w 0x2004322840917ba 0x133c08b893b1912 0x2fa444d889480bf 0x8e422689d080d7) (w 0x12fc36581b30ad6 0x2872039c4090c72 0x25f42e580570472 0x10dc28a8b21195e)) (q (w 0x15ac2bb8c890a86 0x1ac403940778812 0x1dc29c80110c7e 0x1fd4330863908b6) (w 0x1ce01d8023003a 0x1dc03ec01318d1 0x17c20484210ba6 0x18e422d802300e6))) (q (q (w 0xee400801d0076 0x1bfc6cf868501d1 0x276c01d87f680bf 0x27741348db68077) (w 0x14f449b8c6880e7 0x175c03e40778a36 0x183c0658d888103 0x20434686870632)) (q (w 0x20603b80290a82 0x100429f89370735 0x33a41c640898a2a 0x1e8c5884093870e) (w 0x24c1a58357025e 0x36428885150112 0x6844be409f9912 0x2863a3874b15fa)))) (q (q (q (w 0x4d40d0897d0dd5 0x192c53184ad0636 0x150c20080a1086a 0x322404f802915a6) (w 0x1e92040c08101b2 0x1f2039c02300e6 0x1f603b80290a82 0xc1c18c897d1bc5)) (q (w 0xf6471783510c1e 0x1f42268013070e 0x1dc0148ad30a82 0x5fc0f54013899a) (w 0xb401c800f038e 0x113c19487a30702 0xd2c23b87d90862 0x144428a80890126))) (q (q (w 0x2c2201cc1130c7a 0x15c0cc81cb0302 0x1d2c57e897d1696 0x72a02bcad30e8e) (w 0x26cc18d83850302 0x15c3258a6314fa 0xe401485430802 0x1cc00980d91912)) (q (w 0xec2fb80230102 0x1fd431e801d028a 0x4e4ed87f712ce 0x116c072893d0039) (w 0x8a466e40138026 0xcd41ec40298baa 0x1e0c0c189790e6e 0x73c6b08b651a86)))))))) (q (q (q (q (q (q (w 0xe626184d30c8a 0x22ea01dc2951005 0x110434f8653192a 0x1ce14f87c480af) (w 0x200c03bc29f0f79 0x274a040c0e500fb 0xc015408983fe 0x2c8c04087f88007)) (q (w 0x2a6a015c4bf1006 0x2adc45684410a62 0xec42e3878c8103 0x1104198869f1176) (w 0x2043188595115a 0x24e5ab85848103 0x27e25f8b230ff1 0x28e26780a19006))) (q (q (w 0x201a053c2f10325 0x15e40284bf00ae 0x15c64e89df12cd 0x1eec14b88dc80af) (w 0x2043f780e5193a 0x112c26880570fc2 0x28c01584bf0142 0x19d2015c8131006)) (q (w 0x28fc02bc6ad151e 0xde41b282128143 0x1a940aa852d0ab6 0x2ce01587fc8147) (w 0x295a060c3f717d1 0x32541dc8a2b014e 0xf141d18d150b82 0x4fc4b3817519e2)))) (q (q (q (w 0x2cc2d284830d52 0x22ca053c09f097e 0x200411c88db1b4e 0x32e2ca845b0ffe) (w 0x28e24185950145 0x167406580d9900e 0x201426c84c7097e 0x2cc04f802b014e)) (q (w 0xb546588322813f 0x46c2b2815f100e 0x15c1d18295084a 0x15e24184e30d5a) (w 0x200469c82950fe9 0x36402b85950ffe 0x2014059809f00ae 0x28202bc4bf014e))) (q (q (w 0x14b4051855b17c6 0x2ea04fc4830d4a 0x32743ee40a180ae 0x29e64e89de8147) (w 0x16540538b2310a1 0x29c5918858814f 0x29e14f87fd013e 0x21b464e82971065)) (q (w 0x20414f859510ca 0x12fc3f284dd100a 0xa5c07580a28103 0x27c40385951722) (w 0x29c14f84bf0102 0xac25f80570142 0x133c429402b9006 0x21f442c405790ee))))) (q (q (q (q (w 0xd3c1ab8abc8103 0x149c295856c8143 0x29e14f88028147 0x2ce24084751519) (w 0x93406a80e714e5 0xfbc223830e8177 0x36624283708197 0x13a074c485078d)) (q (w 0x72207bc7bd08fa 0x200a085c19b03f6 0xac4a240f781ee 0x4363de816d1002) (w 0x45e0e9869f07c1 0x200a086c10d0fed 0x27a459141198b4a 0x1ff208dc91301ba))) (q (q (w 0x28a096c43f148e 0x46a051c52b194e 0x20143fe88030056 0x46e08680f7025a) (w 0x1eec40282df1215 0x1f2c59184fb09f2 0x434015811b0faa 0x46e3de804f1006)) (q (w 0xa82086c10d0ff9 0x14b435280f9050a 0x46408d810d0b2a 0x29c07bc80301ee) (w 0x1d6464e8806814f 0x46e14b883c821b 0x436401810d014d 0x277a051c0a313a9)))) (q (q (q (w 0x43640180f7021a 0x95c3eb89c10195 0x10243368c450f4a 0x1ffc3fe819f049a) (w 0x277c2ca84890c62 0x864095804c825b 0x13444a8804809b 0x14b435280f905fa)) (q (w 0x20042448595025a 0x200c07b802b021a 0x200c2d187f7014e 0x1543a0402b9866) (w 0x2e2c1e6838d0736 0x2af2026c35302da 0x29e0b68b8b0a2e 0x152445784011579))) (q (q (w 0x5b434a8519168e 0x43627889ec81ef 0x123c4bd877d18c1 0xc3a095c1790d4e) (w 0xe8400588f7172e 0x2e4c6848f02ea 0x201c3ac850b1001 0x200c01587fb0ffa)) (q (w 0x10241b68440825b 0x4b440184091926 0x2262097c1631002 0x4c6329869f0c5e) (w 0x4bc3eb413986a6 0x125c14f412f8fee 0x41209eccdb0b96 0x4bc096813d0a22)))))) (q (q (q (w 0x1fdc3eb88011006 0xac3fd41058ffa 0x4143c58804825b 0x1ff43fb87d71002) (w 0x4be01287d2820b 0x200a082c1510209 0xbcc3fc413d86f6 0x1fec40188050422)) (q (w 0x3ac3fc413f8056 0x354073810e829b 0x546169824d102a 0x330c27b877915f1) (w 0x1a94246817902e2 0x54c05687aa82a7 0x5443e1883d02aa 0x16940a687591736))) (q (w 0x1fec0828803027e 0x29c2056c02b01ba 0x200c14b82d3007a 0x1f5c40080ad0076) (w 0x10240b689b68077 0x1d6428587fc815b 0x20b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,218254601773062),(2,15503646772),(3,17114497145),(4,140203840405625),(5,557139516457745249448200708241),(8,17114521721),(9,64987585124560023428177973),(14,14429438073),(15,544758906216522944908151144581),(16,12281348129),(17,968390476237807656),(18,14295834777),(19,14228070487),(20,4685981954811332255785),(21,14429388853),(24,2287643987310893277206),(25,2662677),(26,572004437380751413),(28,21104030011613884623674507038061666345),(29,131951865298997),(30,10200817693),(32,100613635866649),(33,10470228001),(34,15033630753),(35,139103322169428),(36,139102516093015),(37,563012082338471968),(38,20771276762515151345937408899682607126),(39,14227513369),(41,4612190474917672001577),(43,9298239993615932465245),(45,8389402653),(47,572019281592918033),(48,2271810629665761341916591599796233),(52,123155772538913),(53,2555893129225037962889614915371049),(54,8120885333),(56,2029376057831212654615),(57,1121506263210197016),(59,16710434840),(60,171523084407739596773551004225328808009753),(61,20937876514619975096159613612529623048),(62,8053391384),(64,9372081013107238641757),(65,37783101264014816168976409),(66,1148557009375387700),(67,7379346223155702169641),(68,33854018585804027250221100),(69,7379269653164534194229),(70,103366038814757),(71,26391030841349),(72,31240468481834905632215223732107837481),(73,31133455745716406173507591),(74,22065220745444640378060825),(75,623988277988702335302706004021),(76,1139528367697231896),(77,824227458869207081),(78,6752071343057685315625),(79,1148554809278431447),(80,31133160611323677587709977),(81,8302016736099860668569),(82,240187571588616416826824531985),(83,309514329777743952439662551046),(84,14363033724),(85,274748717549297702),(86,4685981954812271992857),(87,59544245623418510056718409),(88,1974344),(89,9076811512392449597590),(90,74356907868122318575288452),(91,123705863938064),(92,309519165997558267717840388125),(93,25994192765706785750450182),(95,8486403041664314974233),(96,114906549305385),(98,14942241046059001913414),(99,8523382169133892935827),(100,633893310382394418246206496801),(101,40878426359450087089496431792110092433),(102,118209782169747),(103,37783101264014816236077081),(105,309521886191296826383117172780),(107,2324537479857164296196),(108,1013428127551135879),(116,1013428127953821849),(119,508963388110790697),(123,38387195238940657974681625),(124,633902377621617325143594959038),(130,9187487464983574224983),(133,572013780679335944),(134,119989097609474187471429636),(135,215419702752330950350376943620),(136,968384431541919879),(138,37783064338996525166714933),(139,631425893781149060877191389384),(140,983080),(141,1144051204818452534),(142,3800421132488487018521),(146,562980193548214313),(149,9408924968811421180049),(150,8053768245),(151,1135024217575620632),(152,77078356174386844823765014),(156,77078356174386844823789590),(157,69822218365786768201179268),(158,13489864744),(160,572017632728244265),(161,7932924208294592167999),(163,314473646348316744244521140240),(164,4161142813),(166,14227513373),(167,68723637968928),(172,7969700589106730508421),(179,4686036006255144190012),(185,8117490733720444018833),(190,117659958190103),(197,11073388584),(215,1819516375891632160),(219,255044061059634071797563301913),(222,136351656091689),(224,1974374),(232,220455974060076),(241,68727664525357),(246,34088887197719),(247,563009333156831302),(248,76773504597268781186072601),(251,139102583955577),(253,69825900978223),(257,572013781216280623),(260,4169324478868675223593),(261,1139542655241158743),(264,8322211925),(269,1892472),(271,3489988632),(275,69823015288879),(280,563012081197359145),(281,34155475169369097972744221),(290,53332421566493),(292,77380661308244735986737297),(299,88520953921552),(300,12282388532),(304,103365100068916),(305,900782054391398432),(306,38387859344250806005465113),(312,103366039732276),(314,255041944922873346591411200004),(316,222105577119788),(317,1819484489316114470),(323,572025877320769606),(324,5608368711287790272536),(326,15089828494601804316697),(327,12282175540),(328,16979255381),(329,3099219652964190969862),(330,16711606312),(332,4685936913317500477465),(333,16710533160),(337,1116954834894135313),(338,136351656902697),(339,136349642825769),(341,33539064520726),(343,12282175528),(344,62126098341920),(345,34155733477834273237237789),(351,8117414155484079988869),(352,38388006967750691788636218),(370,69827377463343),(372,119989651124386389173518340),(377,139104932864213),(378,12281348136),(379,279253415614423062),(390,38084963779533401053650969),(392,572025879065714767),(407,31133455804254404632264708),(408,1148557009912299708),(415,1463717709329129476),(418,5192928282312287594472423474921662),(420,216057591832582),(431,309513120224685471118810726404),(432,6612318096553315727870111797805062),(445,16711753768),(459,12839492374438441811996),(460,572025878662987793),(461,224306412503116),(474,1974312),(479,8301994186211859808392),(486,436896997912944662),(488,56630687965263),(493,1892392),(497,684600473298567201),(502,1646632),(506,172882053839338143529790310381859392266264),(523,14295441480),(524,118211795427461),(526,4686035973815725793288),(533,2576175538829316989266697464004652),(535,29139809837073),(537,3579082729299831611417),(542,14757823148216879308818),(548,76775054691295452928295118),(558,74355948493304302285168775),(559,33551454891329966674599942),(565,68725852823612),(581,62129789452333),(585,136903762026520),(600,15089819488501457166344),(602,628947897159993720095716720790),(613,1062970472634286244),(621,463901001746030614),(628,8523395679932774555780),(629,77380661308244186030014624),(630,15052921506652565340164),(633,534855081420025464646959177766),(642,4612194978517903646793),(646,270246217769164845),(657,37781071932996831668412441),(669,33853465129440271045009424),(674,9335137992515777699993),(678,47834259382294),(683,1139537157682937943),(687,120411020501149),(689,69827377815599),(695,68010194893611054184792209),(708,1013432526134952140),(709,69827377619015),(710,69827377422365),(711,572019281995743270),(717,1480759518735630159382039777918980),(720,463910897484898321),(722,2039848),(729,14362312789),(749,508967238280945737),(756,28412966872730374540148740),(762,56629546967087),(764,62127776178221),(797,77380661308242536896782496),(807,1646704),(810,15053106176229332672544),(811,572019281995685929),(814,7969898751338826875013),(815,463909248217456662),(829,572025879736934487),(833,76473450434699700238286993),(837,123709756711065),(840,572010482681225241),(841,436895898267099206),(842,436896997912944672),(845,118211795779737),(858,10268082216),(859,213856219611140),(860,216055242866692),(861,572019281996005446),(863,118761551708253),(864,213858904293420),(865,222652312633348),(866,3318039),(867,224851335888900),(868,572025878663061551),(872,20937612838337926415639070233078210578),(873,3350793),(875,3252501),(876,563017027187785773),(880,3252503),(881,11953868506118054551622),(882,3320765255823988736044),(883,3350807),(884,3219739),(888,572025878663061566),(893,917576),(894,3252517),(900,3252519),(901,4161118240),(903,508963389318750249),(904,216057927548972),(906,139103053717710),(907,216060075294796),(908,222105241501740),(909,224854020571180),(914,240189082819691435953056456774),(915,37478951172067865758367772),(918,6241632285),(920,391851654649405462),(922,3252549),(923,3318085),(926,2576138397605417973879515526840364),(927,37783101318059662709833774),(928,224853684854790),(929,3318087),(931,222657145061452),(933,217709342736460),(934,27381252195),(935,4685981958111276752969),(937,33853465129440271045066768),(940,2039910),(942,9445746393866841956512),(946,309519165997400627436425879556),(949,4058747614811174461495),(952,554003234219024457),(954,572019281593229374),(955,17593863946245),(959,4612240023311276949550),(963,68722496970784),(967,14647106647829904506884),(971,4685909891720541560857),(973,222105442885678),(974,66498778815166203975770182),(975,436900846203641888),(980,224855832338438),(984,3173159765939943784452),(1000,563003285104205849),(1030,15053007084392475664460),(1031,34088551882759),(1033,983142),(1038,2271867587300460226150969687719952),(1039,83568722632727),(1040,15053106167432971141196),(1041,572024230469156911),(1043,563017030140936269),(1044,240189083041065877835476443206),(1066,116556286443604),(1073,1144053407936053374),(1087,463922444504809545),(1089,69827377741886),(1092,4685981958111478079561),(1093,110511187443849),(1096,463922444504735766),(1097,572024230469492798),(1098,563012079989465129),(1104,51682885394454),(1110,1148557009912430812),(1111,572013783632502857),(1112,9298113876332685008950),(1115,64987179143083960426365063),(1116,1040449724912705683),(1118,120960709206169),(1121,51133398310982),(1122,2875675),(1123,32989040255012),(1126,1892424),(1129,1139529467276443805),(1131,192965498683396),(1132,15089679859869974413318),(1133,572025879736934494),(1138,51132458672198),(1140,553996086185402441),(1146,118207768879236),(1147,100615582834820),(1150,119861063303365),(1151,2576175538829759720132764454305838),(1154,62126568054816),(1155,572019278774345760),(1157,69827377725500),(1158,69822679744544),(1159,224858516987950),(1160,69822679760934),(1163,67103352950395507508174889),(1165,572010484828921881),(1166,4685936918815998140457),(1171,3320792278522472734724),(1172,56825564333197164900786201),(1173,68010268680586249578455185),(1174,572010484829143110),(1175,963886880704634934),(1181,69827377856604),(1185,68010268680581851062206621),(1190,4612194978515151822873),(1191,62125158744072),(1193,4169401049959085973529),(1194,33854018585813373099032620),(1196,68727664943149),(1197,508960090515644448),(1198,572025879736582199),(1201,314474553042857120893388791878),(1202,218254266122244),(1204,16711606324),(1206,77380661380305078804144288),(1207,37782363340203724858834988),(1208,495452590437032015),(1209,33551454981412405790564396),(1210,4612235519709502054408),(1211,4132561606655657492524),(1212,4132561614353581309996),(1213,77380144799408472895103136),(1216,508960089106333764),(1217,217707194990636),(1221,68725651431484),(1222,1013427027301343385),(1228,117106310848599),(1229,4685909896117984157740),(1233,69826370822199),(1235,328793011515498503),(1245,3800421132487614603289),(1246,215426956307208103529487237144),(1251,120960776315013),(1253,24741763350557),(1254,53330340872217),(1256,4990044759106894406187790411268144),(1257,33854018585804027250196524),(1258,999917329071923353),(1259,4649007398023202455628),(1262,53330340814865),(1263,16711360566),(1264,508960090515800137),(1265,16711360564),(1267,8523368657784918974599),(1270,2287643987311497232388),(1274,495452589698629654),(1276,62126433706001),(1278,2535578531971291479010751478612009),(1281,68725651234869),(1284,972895730301067411),(1286,954851641957425205),(1288,123709488275613),(1291,572025879736991852),(1293,118761551708325),(1296,118761551593565),(1297,563012082338471996),(1298,9408960997608574746814),(1299,508960090381426713),(1303,563012079385419817),(1304,222656809082886),(1305,463918595878494230),(1307,495452589698654246),(1312,131951059410985),(1316,4169401060405856100425),(1317,69827377872958),(1321,1135033560404377661),(1322,572025879400980509),(1326,508960089106317320),(1327,62128917020689),(1329,69825498669118),(1330,1837530776884428881),(1331,391853304319385607),(1333,1144030862041358423),(1334,572019281996005431),(1335,4685972947612547407904),(1336,62126433837088),(1338,3173083187703512612868),(1339,4575283472122610548780),(1340,1144031967324389497),(1341,34088551653395),(1343,572010485097168925),(1344,572010485097603104),(1345,67625804152854),(1346,14363033721),(1349,391851654649405465),(1352,3099287206958198734852),(1355,2250750500262784475159),(1356,69822679752751),(1360,328785314934104086),(1368,69822142816288),(1373,463909248687333417),(1376,8389361723),(1377,56631425687559),(1378,463924644064911433),(1379,572025879736737840),(1381,1819524072003149856),(1383,38387564173826530413551648),(1384,69825297080375),(1385,8523595835),(1386,120960709206212),(1388,360328107062009881),(1389,572024229395554336),(1390,69827377455136),(1393,247720521641435143),(1395,1819484488779169821),(1398,40878142403238241520247975905333608473),(1402,122608030015634),(1403,69826370789398),(1406,222105241526313),(1407,69822209974304),(1409,4648863265240792809516),(1411,314466089750377500405987090461),(1414,9335115471767049961629),(1415,563003284903239712),(1419,508963386433019940),(1420,68723033874464),(1422,68727664812061),(1423,1824027674583752780),(1424,1783495277937418316),(1425,136903963369685),(1433,38388006891177951707627582),(1436,8191327264457543311495),(1439,53332421566486),(1441,563012078579982361),(1445,328789163828887559),(1448,56628540227631),(1451,328784215422476295),(1458,13429792697192867651637),(1460,572010483016982553),(1463,7315234848),(1466,309519165370229344977742381060),(1467,8191327264458147291289),(1470,1153060607123234868),(1473,1842020078028251140),(1474,68723168157732),(1476,123709823836373),(1478,4612194978516762697760),(1483,1013428677709635731),(1494,508960090381541455),(1495,9076770979996205965462),(1499,216195324518277127),(1500,69827377741879),(1501,572024230469492791),(1502,123709555384525),(1504,436891499951816733),(1507,572025878663061559),(1508,1139528917520195737),(1510,123709353959581),(1511,9076811514592278274198),(1512,572025879736934462),(1514,120960776315027),(1517,69823015346224),(1519,69822679760918),(1520,69822679785494),(1522,563017029201076269),(1523,1787969185918369801),(1532,130299711848496),(1535,544997682218082321),(1543,31131869222128982473883652),(1545,88859848212345678522023942),(1546,4612235519709502054470),(1551,123709689569481),(1552,2535528999559530187260511503294468),(1554,172882053839338143529901008860700159057944),(1560,563000534513369133),(1561,1974392),(1562,1819524076029780000),(1566,1139534415213011097),(1567,14430150857),(1572,572025879535558743),(1577,1139548160853287132),(1581,9445746396616225054880),(1582,572019281995808830),(1583,508960090381426717),(1585,139103322169557),(1586,1013428677710069917),(1588,1837521980522930254),(1590,463893304023654407),(1592,436900846203306001),(1596,463918595274121235),(1597,33539064520742),(1598,56628540219439),(1599,495452590436966473),(1601,98531217821736868141146180),(1603,10846928735012546469897),(1605,4649011904371877331020),(1607,2250741493062791380996),(1612,2039880),(1623,37480869867659605177909324),(1625,84023517582450822507331602),(1633,123709689569425),(1635,53332622811168),(1637,11953868502269360668676),(1646,508967237542551600),(1647,1819487238497837088),(1648,436896997912944708),(1653,8191327264454791602311),(1654,29017651170518961356374044),(1659,1918587497651042828292),(1661,13503521126143398363185),(1664,16106528809),(1669,463901001410486280),(1671,391843405828792327),(1677,572008833883758630),(1678,572013783363805225),(1681,53330475089945),(1682,572013782222954537),(1684,1130507972356915350),(1688,328789163828871193),(1689,508967235126427693),(1690,38085258954455229361668140),(1691,69827377856572),(1692,572025879736934455),(1695,124257968168997),(1697,68723436593188),(1698,34088820334630),(1699,572024229798355023),(1703,436891499951816712),(1704,8523726907),(1707,62126568210473),(1712,68726724976693),(1718,68727060545581),(1723,463901001544704022),(1724,563017031214809165),(1727,222109872152620),(1729,572019281995743291),(1730,222105442828317),(1732,67627347927078),(1734,3800452665382795665449),(1739,56630687752199),(1743,53330475032593),(1745,10773132748769539981316),(1748,2619671861042153185284),(1750,37936372719621),(1751,62129655382057),(1760,53330475188249),(1761,69827176546359),(1763,572025877991931983),(1768,68725584339004),(1773,123709890871453),(1782,3099179118368118587396),(1807,3221561349),(1813,123705863905296),(1821,1639378441399410732),(1825,563000536124137532),(1826,243207575561093124),(1829,123709890199580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x41407f8139100d 0x200c01587fb0eb2 0x20f40be8138827f 0x1fec0828759027e) (w 0xa543fb802b1006 0x1f409e88051006 0xcc41628a7080fb 0x16540b680ad10e6)) (q (w 0x4142d18844820b 0x254a082c5070b2a 0xec0828c9906a6 0x1f4401802b0ff6) (w 0x1f52082c7fd100a 0x4c408dc8030236 0x200c1a9888909b6 0x4e664c88028263))) (q (q (w 0x342c080805d1bd9 0x22b2081c2390206 0x4c4081811b17f2 0x204c09c88890812) (w 0x84401d81450a0e 0x1f411c88030ff6 0x1f601581050ffa 0x2012082c12f1091)) (q (w 0xac054407d80fa 0x201203ec80100fa 0x1fe4401807d05e6 0x1f601587fb0422) (w 0x2e3402680fd014d 0x1fdc0b6807d0812 0x5b4131812d1026 0x20043fe880306f6)))) (q (q (q (w 0x1344a6807c809b 0x1c92026c8010ffa 0x124c40140a786a6 0x288c05340a9809a) (w 0x112c039840905aa 0x1fec3fe88030eb2 0x29e03e804d0056 0x1ce400b86d300cd)) (q (w 0xb44c086e3071a 0x102422589c7001e 0x12fc2698a5f17aa 0xb543ac89e106a6) (w 0x1f43fd880300e6 0x29c015804d0ffa 0x5e401837b0152 0x277c12681031aed))) (q (q (w 0x1fec3ac87bd028a 0x13401580171006 0x168c3fb803b0896 0x157200bc8011006) (w 0x17343a785110182 0xb544fc80b7100e 0x9243d2402d89f6 0x13ec4fc802d0d4a)) (q (w 0x204c3fb82d5091a 0x5c01d807d025a 0x316a016c8030232 0x13ec2af88fd0c82) (w 0x1ef40ba898d091a 0xec00b8803005a 0x5e40088030b46 0x200c03b802d809e))))) (q (q (q (q (w 0x404092810e8077 0x1fe416a84db01da 0xec01587fb1026 0x1ef200bc07d002e) (w 0x200c016801713be 0x161200bc8030b3a 0x77c699402b840a 0x174c28d8686805b)) (q (w 0x1d0c1d68c828077 0x256c61a8acf0a36 0x5b42048a27015a 0x2b3a026c8071002) (w 0x289c4ad85db0766 0x201c400816d0b9a 0x1363de87fd009a 0x7da009c0130ff1))) (q (q (w 0x201400b80090022 0x443fd4067809a 0x19c02680cf002e 0x288450140739002) (w 0x1024104852280ef 0x1f403c883080fb 0x9cc03c87fa80fb 0xca4033807700fa)) (q (w 0x24225868114ba 0x18fc02680110936 0x5c039837d00ca 0x10e4645404d9002) (w 0x13602687fc80cf 0x1ce1a683fb15b1 0x2922026c04d0f79 0x31943eb40778986)))) (q (q (q (w 0x37403cc43f08f2 0x13e026804f0ff6 0x1b0c03ec3571995 0x5c0458806814f) (w 0x13b2045c04f06fa 0x1e3c1c540a98246 0x25d4056c9270e96 0x1ea05bc01700da)) (q (w 0x2b432484030b5e 0x1cc032806d016e 0xcfc6654073802e 0x22c4cc800880f7) (w 0x1ffa004c017009e 0x2e0c3a640ad87b6 0x10e423584630c2e 0x9a413380730c8e))) (q (q (w 0x8e406880e11a62 0x13c0458681015a 0x305467640738012 0x2a0c235898b0b9e) (w 0x1b44488a3313ea 0x1ea045c01706a6 0x384054407b8246 0x37404580fd0e82)) (q (w 0x5c1a9806d05aa 0x24027804d0a72 0x263de880100e6 0x3914232806708cd) (w 0x8040e48b4b0706 0x1ac58183fb0806 0x8e470f8895145e 0x13e00e8016809b)))))) (q (q (q (q (q (w 0x743fd40678ff6 0x4a43d8838a80e7 0x2a60e080088117 0x2de42d801110d9) (w 0x3060fd83071a45 0x3845b489a7191d 0x33e060816d01a2 0x353c04587370669)) (q (w 0x27346e080611afe 0x5b406880e101ca 0x1f2045c0cf0182 0x260c39b86c317ce) (w 0x22c163879b00fb 0x30406880e101ca 0x160c1c18a6e8117 0xd2438381a91826))) (q (q (w 0xcbc09440ed80aa 0x774135861301da 0x22c168870b139a 0x5b406880e1019e) (w 0x323c0f6408b8182 0x80c1828bdf101e 0x30606880e1049a 0x184053c737014d)) (q (w 0xc8c19383071afe 0xad4255813680c3 0x1c441278ad30c9a 0xc8411f871f0dd2) (w 0x35fc19081fb019f 0x1840b58127014e 0x34406e80e101ca 0x1f603e871881db)))) (q (q (q (w 0x3f603e81fb15fd 0x2b140d288d70a41 0x1a24305864b1b12 0x29c3cd85d90d1a) (w 0xb1c07e81270632 0x34407080e501da 0xb1c07e40ed8116 0xedc25680a081fb)) (q (w 0x160c1c083830d0a 0xe5c6438c13026a 0x1d8c38386eb0252 0x1d041a4896514ea) (w 0x34406e80e101ca 0x2841ab80928143 0x9ac30786130c2a 0xc9c5b781dd03c2))) (q (q (w 0x7340e780c10e16 0x11c022409385a2 0x3b404987fb100a 0x17dc054808b01ca) (w 0x2b7403e40478012 0x29c6bf407d8ac6 0x1f40b58127019e 0x38416a80e50ac6)) (q (w 0x1fe203ec0d101ba 0x2c643fd80451712 0x242c25f80e500fa 0x17dc054804705aa) (w 0x182022c0670012 0x1ec519404781fa 0xc9c0ee826b0c2a 0x38463c804705a2))))) (q (q (q (q (w 0x11e00b835300da 0xe2c1c6851f0a75 0x5ac09081271122 0x17dc45780f7008e) (w 0x154665404786a6 0x1be438086b70e6e 0xf7401586d080c3 0x28cc4fa86110872)) (q (w 0x1ec63c83531122 0x17dc023802b81c2 0x11400b806d06a6 0x1c62022c0a90012) (w 0x3840728065014e 0x231409b404781a2 0xad42eb84ab0a42 0xc043268d511b82))) (q (q (w 0x19e163824f15a6 0x11c0c0822d1a61 0x374032810b00ce 0x2a400b807301a2) (w 0x5ac1464047808a 0x22bc28c839b0ea6 0x4741d381b70bee 0xac1a98ad907a2)) (q (w 0x114023835300da 0x242fb80170152 0x2c7c3cf87468013 0x1ef2015cbc114fe) (w 0x5a401540098012 0xb442868bda8057 0xe0018cb2808b 0x231c40780350525)))) (q (q (q (w 0xb541828be10b1a 0x31fc1ee887e806b 0x2394305860d06be 0x40461886d9030a) (w 0xd4c1268d97118e 0x2394414404785ba 0xd4c4488a331316 0xe1a033c01700da)) (q (w 0x1f620084d31c86 0x22e3228be51259 0x9340238a830db1 0xe4501404786a6) (w 0x5c03686c90e32 0x18c08586e48073 0xe4143881d022a 0x22bc18882870e8e))) (q (q (w 0xe61a9801700da 0x25dc37181ef1019 0x1ce41a9801700da 0xf4406240938e36) (w 0x230c5b289790f06 0x1b45018d6111ca 0x2072050c353002e 0xe420e808b00c6)) (q (w 0x1b44578311050e 0xc8201cc353002e 0x1dc2031c2250bea 0x23943c9866b0bbe) (w 0x284049871b072a 0x31c201cc03906a6 0x22e3cd86e5163e 0x24e42f801110f1))))))) (q (q (q (q (q (q (w 0x20fa050cbaf0e29 0x218a053c8410422 0x18fc15340a9800e 0x1a3430589708183) (w 0x3161828dc30e7a 0x298c160842b1275 0x212a067ca4b1106 0x1f8a068c8410022)) (q (w 0x1fea06ec7ef0022 0x134c41040e1987e 0x241f687f681cb 0x3b600388068013) (w 0x12fc0bf85ad0995 0x3de5018d431ac2 0x2600480c1002d 0x22060c2110511))) (q (q (w 0x47c05d40fd855e 0x2ee182880f0012 0x9aa07ec0fd0fe9 0x406004811f0526) (w 0x308413a872d1379 0x47c0238d97181e 0x9345a8844b0012 0x1fdc5c2801905aa)) (q (w 0x5c0248805015a 0x6600480250ff6 0xbc665803301e1 0x3f2017c0bd0002) (w 0x1fec00b80270032 0x9e00b801d0033 0x1fd2019c0251095 0x2408f8035806a)))) (q (q (q (w 0x11e00c845b004e 0x1e6c4c186c50005 0x20145e487e70406 0x2f844078101058e) (w 0x93418280bb008a 0xf6c004811f0896 0x11c00c845b004e 0x8c00c40038fea)) (q (w 0x241578003002e 0x5c31f81bc8007 0x121c00940198006 0x44224402388fe) (w 0x10fc5d7843f002e 0x244ea863d0226 0x2ac19340278032 0x167c0ca8d010006))) (q (q (w 0x57c25a83f1116e 0x1d459c811106d6 0x18f400b80110006 0x22a022c0090226) (w 0x1e944ee8cc705a2 0x57c50680031562 0x334007807f0266 0x14dc569849f0972)) (q (w 0x445bb8baf0a22 0x5c00481130c7a 0x11600c8027008a 0xc3d2805f0c9d) (w 0x111c4458133141a 0x640048113008a 0x5c0138013004e 0x89411340138ffa))))) (q (q (q (q (w 0x4c02740278006 0x4c01180088027 0x2b1c0694013802e 0x2ccc180831b12de) (w 0x374469b890b0766 0x1ff2011c0270c8a 0x3a400440138026 0x15bc0b983a2804f)) (q (w 0x1160048175090a 0x7540eb83cb1619 0x3646758af50746 0x55c0228087001a) (w 0x36280801f02ba 0x5c31f859f0d5d 0x1ffc35d8800803f 0x22e41a5801f0a8a))) (q (q (w 0x3c2b285111412 0x197460f894309fe 0x2f3c00880b300ea 0x5c0ba84850266) (w 0x6431e80090226 0xb54402401f8026 0x2f3c00182c5001a 0x121408981330c7a)) (q (w 0x1d1a006c00902ea 0x8c1c58acb0b16 0x242c20e83b3089a 0x1fe44028dd11a6e) (w 0x14422d85390fee 0x9c00f8003001a 0x5d424281130266 0x8e00980190012)))) (q (q (q (w 0x2ffc6948c531001 0xc840e482fd032a 0x9e00b8003046e 0x33409d81431aad) (w 0x3c178880104be 0x32c03780450d06 0x1fdc01387a502b2 0x7c00680230a02)) (q (w 0x4cc028863d179e 0x5d424280190226 0x13c00180090026 0x47c01a8804801b) (w 0x2f3c051401f8012 0x1f5c07587f90226 0x4c242801f0c7a 0x7e22d800d0012))) (q (q (w 0x532011c42f0005 0x4c00f87d718c6 0x5c22d8073001a 0x4e4cc87fa801b) (w 0x39200fc00d002e 0x24b46e3803711b2 0x27f430a82511142 0x209c18084c30582)) (q (w 0x312428c890b1a6e 0x47c36486450de2 0x9e16a80030012 0x22006c00d0ff5) (w 0x157c47e4035882e 0x2e27d800a806f 0x8b470f802f1c89 0xd4c03380630072)))))) (q (q (q (q (q (w 0xb54036801904e6 0xc0068009023e 0x704400402f802e 0x1ff400f8035005e) (w 0xca453385e8805f 0x2b0407b8e1f0a7a 0x47c01a840900d6 0x64139802700da)) (q (w 0xbc5388a2f0472 0x5c00680090ffa 0x9e00f82d50006 0x1eb401c85930f69) (w 0xc8411b82251482 0xfc0ed828b05fa 0x187431583bf012e 0x114c47b800f0016))) (q (q (w 0x2e5c2af834711fa 0x640ba898d09f6 0x5c00680490006 0x9c247801f05aa) (w 0x2e3eb8009004a 0x25b44bd84eb0745 0x11741df40258d4e 0x23dc007861d0c56)) (q (w 0x123c1a38b9708a6 0x6427d8009131a 0x2c44a82fd004e 0x2e3eb8003003e) (w 0x2408f805b0209 0x5c006800b0092 0xcd453340278ffa 0x1cd407380d50d8e)))) (q (q (q (w 0x2f0434a839b0e96 0xc036824502d2 0x5c00687fd0016 0x2b744bb4027804e) (w 0xb9426f814b1396 0xb7c0018a551216 0x2b1c18080b8805f 0xb7c52a890b05ca)) (q (w 0xe60018239112a 0x2c00f802f100d 0x2c01187a4805f 0x24013802f0256) (w 0x280c02640239002 0x641398009023e 0x3400180270a72 0x8c00f8039006a))) (q (q (w 0x8c538814b0016 0xc005801f05be 0x5c006806d0ff2 0x13ca004c6b50007) (w 0x1f9c005c305033e 0x3614583400d8fba 0x10045588a7f0056 0x340b484170a96)) (q (w 0xf3c25f8bc908fe 0x3640288bd0e2a 0x164c0048011100e 0x21b40058864802f) (w 0x11fc2c980171066 0x20140048011187a 0x279c1b780b4802f 0x317c43c40198c72))))) (q (q (q (q (w 0x116c00680dd0066 0x22f425f88051792 0x195c432400d8022 0x34419886d10ce) (w 0x640048c3d002e 0x106440288bd0e2a 0xa3c008847f087e 0xc4f1400d8006)) (q (w 0x30cc4838874802f 0x2f243f581691072 0x21ec0048c3d10d2 0x106447a8baf0c6a) (w 0x11fc21f88bd0e2a 0x23d45d7863d002e 0x22f420c8715001a 0x36402847f087e))) (q (q (w 0x1b7c116808f0d71 0x94c0618107184a 0x1764488828306ae 0x5042eb819f1a4a) (w 0x34009401f860a 0x4e00b8802801b 0x4a011c00312d1 0x360c393400d801a)) (q (w 0xc143488b6904ca 0x2cfc36840278006 0x2a2c181876b18f2 0xbe07f83cd06a6) (w 0x243454c8a970061 0xc140b0832305ae 0xce2e68af68063 0xd4c094801b00f5)))) (q (q (q (w 0x8ca00dc065023a 0x2df43dd80691782 0x1f2c358877514c6 0x1f5418287cf0c7e) (w 0xc02487c90022 0xed402487c918c6 0x1243e48c3f0f8a 0x1f0a01ac00d100a)) (q (w 0xc006803505ea 0xe661f87f6806b 0x31f45be80270fd1 0x99469186b10e16) (w 0xc1431f853902da 0x2df43f240278006 0x9c03c80030d62 0x1cc008863f0062))) (q (q (w 0xd440283b50092 0x9e00182f48023 0x20140fb80110fea 0xc600687bc8023) (w 0xc431f80410549 0x46001800d0022 0x159c0e28d3f0c01 0x2c0c38782010ba2)) (q (w 0xfe0088118806b 0x11661f8595022d 0x253a008c0111005 0x2c8a023c065033e) (w 0xe455080f50142 0x11f421f863102da 0x24344b488328073 0x21b403488670472)))))))) (q (q (q (q (q (q (q (w 0x1674022803918c6 0xc4008847d11a6 0xfc402843f001a 0x26ec14d400d8006) (w 0x25a43fa40398006 0x1fec0188c990072 0x1ffc0018011001a 0x87a006c0110b2a)) (q (w 0x98400740118006 0x1444162825719d6 0x1afc441890b1b3e 0x191458e843f08fe) (w 0x11fc20c8a1b0006 0x1fec182800d087e 0x284452940318022 0x242c288891710ca))) (q (q (w 0xe618286611106 0x3c063801911f9 0x1a6c23f843f13ce 0x22f425f80390832) (w 0x443fd800d08fe 0x2f1c006400f8062 0x714125808c8033 0x2244e981971222)) (q (w 0x59c0f182c50596 0xc143228a4b1a3a 0xf3c2fb80318006 0x123c5de868b0746) (w 0x1cfc3034039801a 0xc945ed80c90596 0x144428e85d50472 0x1abc4418a4b0062)))) (q (q (q (w 0xf3c34086610072 0x123c5de868b0746 0xc1400680190ffa 0x3e3de8011001e) (w 0x543b280d71a89 0x67c58b80ef1a16 0x1dfa00ac0030472 0x1f200cc66f0606)) (q (w 0x1e243c98717121e 0x144c55d83030bbe 0x36341a98a370a2e 0x3403981c1033e) (w 0x9e408640318bee 0x29743a5874700ba 0x12fc3ce403999c2 0x249c28b8bad069a))) (q (q (w 0x36bc2d780391b5a 0x8e420480770462 0x105c018844b1002 0x34007800900e6) (w 0x38ac01288068063 0x70420d848f0b42 0x1a2c2478bbd0746 0x355c00c866a804b)) (q (w 0x15743eb84bf05b6 0x38ac3d28cc31256 0x201c29788010546 0x123c5de83a3079e) (w 0x105c012800d0d16 0x3c00480310ffa 0x51a007c7bd1006 0x5b40f18399029e))))) (q (q (q (q (w 0x6632283051a46 0x9642f8c3f108d 0xec47f40318162 0xfb43228843142e) (w 0x173446d83090616 0x210a01cc00d17a2 0x210201dcc3f04ca 0xc401c803b07da)) (q (w 0x64006403180e6 0x343228d47001e 0x99400740198ffa 0xed443340198032) (w 0x99200cc0730032 0x643fe800d1a72 0x2bc56a4039801e 0x256c58784bf0986))) (q (q (w 0xda01dc16d144e 0x126c22c89d7079e 0x256c58784bf0986 0x3740b68a270076) (w 0xe405b84090fa2 0x47c018837d0032 0x1ff200cc00d001e 0x1d2a018c00d178e)) (q (w 0x4a43bb805505d2 0xbc0b68b0f0d2a 0x3401880ff167e 0xbe00780190df6) (w 0x210c2c9830d10c9 0xc401788670b3e 0x6ba017c019001e 0x153432a8747121e)))) (q (q (q (w 0x1ddc6878a910876 0x16c158804b0252 0xc07f8b3f02da 0x3c00c800d0896) (w 0x9c200cc7fd005e 0xed4400402f8496 0x94c1aa845e8063 0x2f7c39881e30506)) (q (w 0x191414c83051b86 0xbc30b403781fe 0x243c0e8874d087a 0x29ec41182c50596) (w 0x25745dc895917a2 0x62c2258645060a 0xbe0398003001a 0xdc01983db1089))) (q (q (w 0xc34056403381fe 0x341f680330fee 0x640188539005e 0x210200cc803001e) (w 0xbe3ef88431422 0x47c00c82730549 0x30fc017400f801e 0x67c03882828033)) (q (w 0xa3a018c003060a 0x1fd43de80338006 0x3c3fa4037801e 0x26c025899a8073) (w 0x21741f18bd111b6 0x345e68c3f10b6 0x2c7a01dc003000a 0x236c04d8d7f1af2)))))) (q (q (q (q (q (w 0x21140178bd10b9a 0x1400686450076 0x342017c003028a 0x2c4012802f01c2) (w 0x422017c027023e 0x1b5c37080f30002 0x2b740948983017a 0x19401087871562)) (q (w 0x34225803b8006 0x1cc0178027028a 0xbe01b800f0072 0x2c7a00cc0190fc5) (w 0x646bf88db0096 0x26c04e80dd0fce 0x8401282391686 0x2c40018005001a))) (q (q (w 0xec06e4019804e 0xd5c0308da2804b 0x36c3ff8a7516ae 0x8409480bd004a) (w 0xbc00c800300ca 0x9c002800d0896 0xc00780370072 0x2c404188008033)) (q (w 0xe40138019001a 0x2002012c003006e 0x219a017c7ff0cf6 0x24201dc847179a) (w 0x29c404e82c50596 0x2c4017803b0472 0x140108787004a 0x3c01c802704b2)))) (q (q (q (w 0x96001800d0032 0xb2c33d833d0069 0x29c404e87df0fce 0x1e1c37d82391686) (w 0x3401380050042 0x3c01c80250006 0x1ffa006c0370032 0x1400180210036)) (q (w 0x9c00c800d0896 0x200c00180370072 0xc4f187bc800b 0xc43ff400d800a) (w 0x142d285950fea 0x662ce8004801f 0x6e3fb80471001 0x21bc432816d15d9))) (q (q (w 0xf8c5764025908a 0x6c4168833106e 0x11f421f811f004a 0x6e00185950c62) (w 0xbf440386a50689 0x18c42ca8801120a 0x6c08f8a110086 0x30fc2d2800f0032)) (q (w 0x3e00687fb000a 0x66001829b0009 0xc9200dc3530cbd 0x207c00d402582be) (w 0x1fdc2d180048037 0x64007800d1376 0x1fd400285950ffe 0x344b48004801b))))) (q (q (q (q (w 0x5a415940058006 0x32ba006c8470fbe 0x1dd42e6889311d2 0x257402b400f8812) (w 0x66330890b1162 0xbe4b18da913d9 0x1d12018c00b0ffd 0x2b0c1ae81070dce)) (q (w 0xa0c2eb857904aa 0x50400f8d251222 0x2b9a01ac305033e 0x1ffa015c1690056) (w 0x1cc2c985f7006a 0xd600888030fea 0x1cc24385970061 0xc63fd80110f7a))) (q (q (w 0x14c4238e1f005d 0x78c16580cf10a6 0xc143228bb90032 0xc002880500b6) (w 0x2dd45a58cf68033 0x5469a8973032e 0x387c1ee8daf0462 0x337456084090a0a)) (q (w 0x21e404080d10472 0x201402d801910b2 0x560018005000e 0x274200cc0050ff1) (w 0x18e41958c7b032a 0x1ffc53b87270ad6 0x355c3ba8daf0bf2 0x1024014800f0472)))) (q (q (q (w 0xc1453187f71002 0x387c6d4400f8006 0x29dc39386930556 0x10240148daf0bf2) (w 0xa600182390cc2 0x643308145001d 0x4401a8031002a 0x355c3ba8028801f)) (q (w 0x3401587e90053 0x298c00a8019001e 0xd40088031060a 0x298c014400d80e6) (w 0x213442f83050056 0x198400680a9014e 0x140088031002a 0x3640187f5006a))) (q (q (w 0x201448e85930aad 0x116c002892f178e 0x1400383b514d6 0x17e4393400f801a) (w 0x29c5ed8ad10812 0xc940cb859702d2 0x29b411c85571a36 0x2f1c18288050416)) (q (w 0xc28c845b000a 0xa6036882e802b 0x24014801514d5 0x14003800d001e) (w 0x1f545e380c0801f 0x14003800f0f86 0x2162006c803001a 0x202007c0071236))))))) (q (q (q (q (q (q (w 0x3c14884330f2e 0x7c4417400f800e 0x33ea007c007001e 0xab44d1819f15b6) (w 0x24341918afd04f6 0x563c8816d060a 0x645718a3100e6 0x3c1da85f702da)) (q (w 0xa63fa800d000a 0x6ac02c85cd047d 0x1c244b287230962 0x2b6c5908b1f18d2) (w 0xab456889a318f6 0x77c26784cd0e4e 0x1c8c11f402b8006 0x2943d48a3114ca))) (q (q (w 0x77c07d802b0a96 0xc8c53d80df1532 0xc144868a8105ee 0xae00c807302da) (w 0x5b448682390029 0xf5458b85e0802b 0x9e401685f903ca 0x21e415882391a46)) (q (w 0x28c43c88cdf002a 0x1c00c802b15c6 0xa43fa816d000a 0x36002800d001e) (w 0x200a007c00501d9 0xc4f1800d801a 0x168c00640158f7a 0x20042ce800c8053)))) (q (q (q (w 0xc14d800c8057 0x5b404a8904801b 0xac00687f70472 0x363fa80150052) (w 0x24a200ac0030311 0xc02040298006 0x8600180208057 0x1f3a001c0030109)) (q (w 0x2a004c3b50012 0x7c421402d890e 0xbc242800a805f 0x6410887fb005a) (w 0x1f12016c009001a 0x2640058481003e 0x34002802d0f96 0x2400c8211100a))) (q (q (w 0x7e00b88748013 0x1674001807310f5 0x6440282110ff6 0x7c3e740038012) (w 0x84400480030126 0x343fe40038032 0x1214005801c8013 0xfd2005c0171006)) (q (w 0x17642eb891103c6 0x29e432283050282 0x4c0cf800700da 0x44004800b000a) (w 0xe3de80190006 0x292c16582d912a9 0x702003c1671106 0x162427440038006))))) (q (q (q (q (w 0x15bc24282bf02e6 0xe00188008017 0xed408f859d0549 0x2fc3fd40038006) (w 0x460028a84801b 0xe3fa80031001 0x1dec2ff8e3b089d 0x1b9436084030656)) (q (w 0x1834325834f0346 0x122c4498c5d0b1e 0x3142e689a3060a 0x163c24587f90346) (w 0x173400283051a72 0x4e3ff845b0006 0x392c005401d87b6 0xb140a484850fae))) (q (q (w 0x2ffc71587a51aae 0x8e418280090026 0x23343de801d0006 0x4c2ca88030026) (w 0x34c40bf80288017 0x355c19282c5119a 0x2c0018239060a 0xe8a005c01d0026)) (q (w 0x294c240875d1286 0x17dc35788cd108a 0xd8200fc5110006 0x166c000805d1b5a) (w 0x129c30b8255003e 0x1d346d782c1093e 0x243c0af80c90e8a 0x355c6b683250596)))) (q (q (q (w 0x220c56385d50a22 0x17dc31f8a4b0d5e 0x1984004845b0d02 0x745dd8239060a) (w 0x6001800b0c8a 0x6000821b0025 0x46401800b8022 0x195c42a40138b4a)) (q (w 0x1d640084005800a 0x142d986451776 0x400580030026 0x16401800f0003) (w 0x4403400b8b4a 0x376c012863a8003 0xf448240118472 0x3e417e80110f76))) (q (q (w 0x27c2d1852d0b2a 0xc00584830d4a 0x140048001002e 0x1a9424180108027) (w 0x10c4824011813e 0x168c51282fd0022 0x2c00280090002 0x6009811f0006)) (q (w 0x168c3e6801b0fed 0x165400587fb002e 0x32001c001000a 0x2c2d180030002) (w 0x63fa80050b2a 0xcc0004003804e 0x401580058f7a 0x2edc18b80068013)))))) (q (q (w 0x5438c8a3118da 0x34c07189830dfa 0x2ac456e87870c8a 0x40108019000a) (w 0x2edc51840078006 0x1bf400a80070472 0x2ac407189830e32 0x84002878715ba)) (q (w 0x3c00180010032 0x401188030012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h32 h44 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3977 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),Z2022,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z184,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2254,Z3211⟩,⟨Z528,(R u32 Z1557 32),Z2371,Z3495⟩,⟨Z894,Z1822,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3814⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,Z2048,(R u121 Z2939 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R u92 Z1441 92) u96 96),(R u37 Z2278 37),Z3292⟩,⟨(R u10 Z566 10),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2404 u15 15),Z3547⟩,⟨Z946,(R u101 Z1895 101),(R u116 (R u114 Z2686 114) 116),Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R u121 Z2096 121),(R u116 (R u92 Z3096 92) 116)⟩,⟨(R u10 (R u1 Z415 1) 10),(R u85 Z1490 85),Z2330,Z3323⟩,⟨(R (R Z668 u69 69) u79 79),(R u114 Z1754 114),Z2450,Z3647⟩,⟨Z992,(R u101 Z1936 101),(R u114 Z2796 114),Z3923⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u10 Z473 10),Z1520,Z2351,Z3425⟩,⟨(R u32 Z789 32),(R Z1791 u33 33),Z2485,Z3746⟩,⟨(R u21 Z1079 21),(R Z1983 u167 167),(R Z2832 u53 53),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),Z2028,Z2909⟩,⟨Z191,Z1384,Z2259,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z538 u15 15),Z1566,Z2375,Z3501⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z1841 u52 52) u164 164),(R u116 Z2626 116),Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1189,Z2054,(R u121 Z2943 121)⟩,⟨Z384,(R u21 Z1449 21),(R u37 Z2290 37),Z3302⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1712,Z2411,Z3604⟩,⟨(R Z957 u17 17),(R u37 Z1907 37),(R u116 Z2693 116),Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1230 u96 96),(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),Z2336,Z3328⟩,⟨(R u10 Z683 10),(R Z1760 u97 97),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R Z2803 u117 117),Z3930⟩⟩,⟨⟨⟨Z163,Z4138,Z163,Z163⟩,(R u10 Z1305 10),Z2205,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z477 10),Z1536,Z2355,Z3443⟩,⟨(R u32 Z793 32),Z1799,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3754⟩,⟨(R u21 Z1085 21),(R u101 Z1995 101),Z2842,Z3957⟩⟩⟩,⟨⟨⟨⟨Z35,Z4024,Z35,Z35⟩,(R u85 Z1158 85),Z2034,(R u57 Z2926 57)⟩,⟨Z287,(R u92 Z1424 92),Z2264,Z3257⟩,⟨Z547,Z1597,Z2382,Z3517⟩,⟨(R u114 Z929 114),(R u116 Z1850 116),Z2646,Z3824⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1195,Z2064,(R u121 Z3028 121)⟩,⟨Z401,(R u21 Z1461 21),(R u101 Z2310 101),(R Z3315 u96 96)⟩,⟨(R u92 Z610 92),Z1730,Z2420,Z3613⟩,⟨Z979,(R u37 Z1912 37),Z2768,Z3908⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,(R u57 Z1245 57),(R Z2164 u122 122),(R Z3129 u53 53)⟩,⟨(R u10 Z462 10),(R u32 Z1511 32),Z2342,Z3357⟩,⟨Z700,Z1772,Z2473,Z3670⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),Z2813,Z3937⟩⟩,⟨⟨⟨Z173,Z4152,Z173,Z173⟩,(R (R Z1339 u74 74) u122 122),Z2219,Z3192⟩,⟨(R u10 Z481 10),Z1546,Z2361,Z3471⟩,⟨(R Z799 u15 15),Z1809,(R u116 (R u114 Z2583 114) 116),Z3765⟩,⟨(R u85 Z1108 85),(R u101 Z1999 101),Z2852,(R (R Z3963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4031,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1168 85),Z2044,(R u121 Z2935 121)⟩,⟨(R Z298 u69 69),(R u92 Z1434 92),Z2270,Z3261⟩,⟨(R Z559 u79 79),(R u32 Z1609 32),Z2388,Z3524⟩,⟨Z942,(R u37 Z1879 37),(R u116 (R u114 Z2677 114) 116),Z3867⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1200 32),(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨Z405,(R u85 Z1481 85),(R u101 Z2317 101),Z3319⟩,⟨(R (R Z644 u5 5) u15 15),(R u114 Z1750 114),Z2435,Z3641⟩,⟨(R Z983 u81 81),(R u101 Z1932 101),(R u114 Z2790 114),Z3917⟩⟩,⟨⟨⟨Z152,Z4123,Z152,Z152⟩,(R u121 Z1265 121),(R (R Z2169 u74 74) u122 122),(R u121 Z3143 121)⟩,⟨(R u10 Z469 10),(R u32 Z1515 32),Z2346,Z3417⟩,⟨Z721,Z1782,Z2478,Z3703⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),Z2824,Z3943⟩⟩,⟨⟨⟨Z178,Z4164,Z178,Z178⟩,Z1355,Z2250,(R Z3206 u122 122)⟩,⟨Z516,(R Z1550 u96 96),Z2367,Z3488⟩,⟨Z821,(R Z1815 u97 97),Z2606,Z3774⟩,⟨Z1129,Z2016,Z2862,(R (R Z3970 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3978 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1141 21),Z2023,(R (R Z2882 u52 52) u184 184)⟩,⟨Z185,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2255,Z3227⟩,⟨Z532,(R u32 Z1558 32),Z2372,Z3496⟩,⟨Z897,Z1825,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,Z2050,(R u121 Z2940 121)⟩,⟨Z370,(R (R u92 Z1442 92) u96 96),(R u37 Z2281 37),Z3293⟩,⟨(R u10 Z567 10),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2406 u15 15),Z3550⟩,⟨Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u116 (R u114 Z2687 114) 116),Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4105,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1218,(R u121 Z2100 121),Z3105⟩,⟨(R u1 Z420 1),(R u85 Z1493 85),Z2332,Z3325⟩,⟨(R (R Z670 u69 69) u79 79),(R u114 Z1755 114),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3649⟩,⟨Z1001,(R u101 Z1937 101),(R u114 Z2797 114),Z3924⟩⟩,⟨⟨⟨Z160,Z4132,Z160,Z160⟩,Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3168⟩,⟨(R u10 Z474 10),Z1525,Z2352,Z3427⟩,⟨Z790,Z1796,Z2486,Z3749⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),Z2837,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1154 u151 151),Z2029,(R u57 Z2923 57)⟩,⟨Z192,Z1393,Z2260,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z541,Z1571,Z2377,Z3503⟩,⟨(R u114 Z924 114),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 Z2627 116),Z3821⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4049,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u32 Z1191 32),Z2055,(R u121 Z2944 121)⟩,⟨Z395,(R u21 Z1452 21),(R u37 Z2291 37),Z3304⟩,⟨(R u92 Z597 92),Z1723,Z2413,Z3608⟩,⟨(R Z959 u17 17),(R u37 Z1908 37),(R u116 Z2698 116),Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4113,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,Z2117,(R u57 Z3117 57)⟩,⟨(R u65 Z450 65),(R u32 Z1504 32),Z2339,Z3351⟩,⟨(R u10 Z684 10),Z1765,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2806,Z3931⟩⟩,⟨⟨⟨Z164,Z4139,Z164,Z164⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2211,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z478 10),Z1543,Z2356,Z3445⟩,⟨(R u32 Z794 32),Z1800,(R u121 (R u114 Z2516 114) 121),Z3755⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),Z2849,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4025,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1159 85),Z2035,(R u57 Z2927 57)⟩,⟨Z288,(R u92 Z1428 92),Z2265,Z3258⟩,⟨Z548,(R (R Z1600 u79 79) u96 96),Z2383,Z3519⟩,⟨(R Z930 u81 81),Z1866,(R u116 (R u114 Z2674 114) 116),Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1196 32),(R u57 Z2067 57),(R u121 Z3036 121)⟩,⟨Z402,(R u21 Z1462 21),(R u101 Z2311 101),(R Z3316 u96 96)⟩,⟨(R Z613 u74 74),(R (R Z1735 u33 33) u50 50),Z2425,Z3632⟩,⟨Z980,(R u37 Z1913 37),Z2769,Z3909⟩⟩,⟨⟨⟨Z149,Z4120,Z149,Z149⟩,(R u57 Z1248 57),(R (R Z2166 u74 74) u122 122),(R u121 Z3132 121)⟩,⟨(R u10 Z463 10),(R u32 Z1512 32),Z2343,Z3359⟩,⟨(R Z718 u74 74),Z1773,Z2474,Z3689⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),Z2814,Z3938⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,Z1341,Z2220,Z3193⟩,⟨(R u10 Z484 10),(R Z1547 u96 96),Z2362,Z3472⟩,⟨Z814,Z1810,(R u114 Z2586 114),Z3767⟩,⟨(R u85 Z1110 85),(R u101 Z2000 101),(R Z2855 u117 117),(R (R Z3964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4032,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1169 85),Z2045,(R u121 Z2936 121)⟩,⟨Z332,(R u92 Z1435 92),Z2274,Z3262⟩,⟨(R Z560 u79 79),(R u32 Z1614 32),Z2390,Z3525⟩,⟨Z943,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u116 Z2683 116),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4063,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1201,(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨Z406,(R u85 Z1482 85),(R u101 Z2322 101),Z3320⟩,⟨Z650,Z1751,Z2437,Z3642⟩,⟨(R Z985 u81 81),(R u101 Z1933 101),(R u114 Z2792 114),Z3918⟩⟩,⟨⟨⟨Z156,Z4124,Z156,Z156⟩,(R u121 Z1268 121),Z2170,(R u121 Z3144 121)⟩,⟨(R u10 Z470 10),(R u32 Z1516 32),Z2347,Z3418⟩,⟨(R Z722 u74 74),Z1785,Z2482,Z3742⟩,⟨Z1076,(R u37 Z1971 37),(R Z2827 u53 53),Z3944⟩⟩,⟨⟨⟨Z180,Z4166,Z180,Z180⟩,Z1358,Z2251,(R Z3207 u122 122)⟩,⟨Z520,(R Z1552 u96 96),Z2368,Z3489⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1817 u97 97),Z2607,Z3810⟩,⟨(R u21 Z1130 21),Z2017,Z2863,(R (R Z3971 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3979 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1142 21),Z2025,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z187,(R u92 Z1373 92),Z2256,Z3231⟩,⟨(R Z533 u15 15),(R u32 Z1560 32),Z2373,Z3498⟩,⟨Z900,Z1831,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1187 32),Z2051,(R u121 Z2941 121)⟩,⟨Z372,(R (R u92 Z1445 92) u96 96),(R u37 Z2284 37),Z3296⟩,⟨Z570,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2408 u15 15),Z3560⟩,⟨Z955,Z1905,(R u116 (R u114 Z2688 114) 116),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1220,(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨(R u65 Z443 65),Z1500,Z2333,Z3326⟩,⟨Z671,(R u114 Z1757 114),(R (R Z2457 u44 44) u176 176),Z3651⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u114 Z2798 114),Z3928⟩⟩,⟨⟨⟨Z161,Z4134,Z161,Z161⟩,(R u10 Z1294 10),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u10 Z475 10),Z1532,Z2353,Z3428⟩,⟨(R u32 Z791 32),Z1797,Z2487,Z3752⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),Z2840,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),Z2030,(R u57 Z2924 57)⟩,⟨Z193,(R u92 Z1422 92),Z2261,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z542,(R Z1579 u15 15),Z2379,Z3505⟩,⟨(R u114 Z927 114),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 Z2630 116),Z3822⟩⟩,⟨⟨⟨Z88,Z4053,Z88,Z88⟩,(R u32 Z1193 32),Z2057,(R (R u121 Z2945 121) u122 122)⟩,⟨Z396,(R u21 Z1456 21),(R Z2299 u173 173),Z3307⟩,⟨(R u92 Z599 92),Z1725,Z2414,Z3610⟩,⟨(R Z962 u17 17),(R u37 Z1910 37),Z2753,Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1239 57),(R u10 Z2135 10),(R u57 Z3118 57)⟩,⟨(R Z455 u74 74),Z1507,Z2340,Z3352⟩,⟨(R u10 Z690 10),Z1770,Z2467,Z3666⟩,⟨(R u21 Z1044 21),Z1957,Z2811,Z3933⟩⟩,⟨⟨⟨Z165,Z4140,Z165,Z165⟩,(R u92 Z1315 92),Z2217,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u10 Z479 10),Z1544,Z2358,Z3446⟩,⟨(R u32 Z796 32),Z1801,(R u116 (R u114 Z2579 114) 116),Z3756⟩,⟨(R u85 Z1104 85),(R u101 Z1997 101),Z2850,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),Z2042,(R u57 Z2928 57)⟩,⟨Z291,(R u92 Z1429 92),Z2267,Z3259⟩,⟨Z554,(R (R Z1603 u79 79) u96 96),Z2385,Z3521⟩,⟨Z936,(R u37 Z1873 37),(R u116 (R u114 Z2675 114) 116),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1197 32),(R u57 Z2070 57),(R u121 Z3037 121)⟩,⟨Z403,(R Z1470 u157 157),(R u101 Z2313 101),Z3317⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1737 u33 33) u50 50),(R Z2430 u79 79),Z3635⟩,⟨Z981,(R u37 Z1914 37),(R (R Z2776 u50 50) u53 53),Z3911⟩⟩,⟨⟨⟨Z150,Z4121,Z150,Z150⟩,(R u57 Z1251 57),(R (R Z2167 u74 74) u122 122),(R u121 Z3137 121)⟩,⟨(R u10 Z465 10),(R u32 Z1513 32),Z2344,Z3412⟩,⟨(R Z719 u74 74),Z1774,Z2475,Z3690⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),Z2815,Z3939⟩⟩,⟨⟨⟨Z176,Z4162,Z176,Z176⟩,Z1352,Z2221,Z3204⟩,⟨Z512,(R Z1548 u96 96),Z2365,Z3473⟩,⟨Z816,Z1811,(R (R u114 Z2592 114) u122 122),Z3769⟩,⟨(R u85 Z1111 85),Z2009,(R Z2856 u117 117),(R (R Z3965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4033,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),Z2046,(R u121 Z2937 121)⟩,⟨Z333,(R u92 Z1436 92),Z2275,Z3263⟩,⟨(R Z564 u79 79),(R u32 Z1620 32),Z2394,Z3545⟩,⟨Z944,(R u101 Z1889 101),(R u116 (R u114 Z2684 114) 116),Z3871⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1202 32),(R Z2086 u33 33),(R u121 Z3041 121)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u85 Z1487 85),Z2325,Z3321⟩,⟨Z651,(R u114 Z1752 114),Z2439,Z3644⟩,⟨Z989,(R u101 Z1934 101),Z2793,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z157,Z4126,Z157,Z157⟩,(R u121 Z1271 121),Z2181,(R u121 Z3150 121)⟩,⟨(R u10 Z471 10),Z1518,Z2348,Z3420⟩,⟨(R Z723 u74 74),(R Z1787 u33 33),Z2483,Z3743⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),(R Z2829 u53 53),Z3945⟩⟩,⟨⟨⟨Z181,Z4167,Z181,Z181⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2252,(R Z3209 u122 122)⟩,⟨Z521,Z1553,Z2369,Z3491⟩,⟨(R (R Z827 u79 79) u96 96),Z1818,Z2610,Z3811⟩,⟨(R u21 Z1131 21),Z2019,Z2875,(R (R Z3972 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3980 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1143 21),Z2026,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z190,(R u92 Z1375 92),Z2258,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z534 u15 15),(R u32 Z1562 32),Z2374,Z3500⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1188,Z2052,(R u121 Z2942 121)⟩,⟨(R Z376 u136 136),(R (R u92 Z1446 92) u96 96),(R u37 Z2287 37),Z3298⟩,⟨(R u10 Z576 10),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2409,Z3602⟩,⟨Z956,(R u37 Z1906 37),(R u116 (R u114 Z2689 114) 116),Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1224,(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨(R u65 Z446 65),(R u32 Z1501 32),Z2335,Z3327⟩,⟨(R u10 Z677 10),(R u114 Z1758 114),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z2799,Z3929⟩⟩,⟨⟨⟨Z162,Z4137,Z162,Z162⟩,(R u10 Z1296 10),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z476 10),Z1533,Z2354,Z3430⟩,⟨Z792,Z1798,Z2488,Z3753⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),Z2841,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4023,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1157 85),Z2031,(R u57 Z2925 57)⟩,⟨Z284,(R u92 Z1423 92),Z2262,Z3251⟩,⟨Z546,Z1592,Z2380,Z3506⟩,⟨(R u114 Z928 114),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2639,Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1194,Z2060,(R u121 Z3026 121)⟩,⟨Z400,(R u21 Z1458 21),(R u101 Z2304 101),(R Z3312 u96 96)⟩,⟨(R u92 Z601 92),Z1727,Z2416,Z3612⟩,⟨Z972,(R u37 Z1911 37),Z2767,Z3907⟩⟩,⟨⟨⟨Z139,Z4115,Z139,Z139⟩,(R u57 Z1242 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R u10 Z460 10),Z1510,Z2341,Z3353⟩,⟨(R Z695 u142 142),Z1771,Z2472,Z3668⟩,⟨(R u21 Z1046 21),Z1958,Z2812,Z3936⟩⟩,⟨⟨⟨Z172,Z4150,Z172,Z172⟩,(R u92 Z1325 92),Z2218,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z480 10),Z1545,Z2359,Z3469⟩,⟨(R u32 Z797 32),Z1808,(R u116 (R u114 Z2580 114) 116),Z3757⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),Z2851,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4030,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),Z2043,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z296 u69 69),(R u92 Z1430 92),Z2268,Z3260⟩,⟨Z558,(R u32 Z1608 32),Z2387,Z3522⟩,⟨Z941,(R u37 Z1875 37),(R u116 (R u114 Z2676 114) 116),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),(R u57 Z2074 57),(R u121 Z3038 121)⟩,⟨Z404,(R u85 Z1475 85),(R u101 Z2316 101),Z3318⟩,⟨(R (R Z640 u5 5) u15 15),Z1749,(R Z2432 u79 79),Z3639⟩,⟨Z982,(R Z1931 u166 166),(R (R Z2778 u50 50) u53 53),Z3914⟩⟩,⟨⟨⟨Z151,Z4122,Z151,Z151⟩,(R Z1256 u17 17),(R (R Z2168 u74 74) u122 122),(R u121 Z3138 121)⟩,⟨(R u10 Z466 10),(R u32 Z1514 32),Z2345,Z3415⟩,⟨(R Z720 u74 74),Z1775,Z2476,Z3694⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),Z2823,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨Z177,Z4163,Z177,Z177⟩,Z1353,Z2222,(R Z3205 u122 122)⟩,⟨Z515,(R Z1549 u96 96),Z2366,Z3475⟩,⟨Z818,(R Z1814 u97 97),Z2594,Z3773⟩,⟨(R u85 Z1112 85),Z2011,Z2859,(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4034,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1171 85),Z2047,(R u121 Z2938 121)⟩,⟨Z336,(R u92 Z1440 92),Z2276,Z3291⟩,⟨Z565,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2399,Z3546⟩,⟨Z945,(R u101 Z1891 101),(R u116 (R u114 Z2685 114) 116),Z3872⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1205,(R u121 Z2093 121),Z3052⟩,⟨(R u10 (R u1 Z414 1) 10),(R u85 Z1488 85),Z2329,Z3322⟩,⟨(R (R Z665 u69 69) u79 79),Z1753,Z2444,Z3645⟩,⟨Z990,(R u101 Z1935 101),Z2794,Z3922⟩⟩,⟨⟨⟨Z158,Z4129,Z158,Z158⟩,(R u121 Z1277 121),Z2188,(R Z3155 u117 117)⟩,⟨(R u10 Z472 10),Z1519,Z2349,Z3424⟩,⟨Z777,(R Z1788 u33 33),Z2484,Z3745⟩,⟨(R u21 Z1078 21),(R u37 Z1974 37),(R Z2830 u53 53),Z3949⟩⟩,⟨⟨Z182,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2253,(R Z3210 u122 122)⟩,⟨Z522,(R u32 Z1554 32),Z2370,Z3493⟩,⟨Z883,Z1819,Z2613,Z3813⟩,⟨(R u21 Z1133 21),Z2020,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z3974 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
