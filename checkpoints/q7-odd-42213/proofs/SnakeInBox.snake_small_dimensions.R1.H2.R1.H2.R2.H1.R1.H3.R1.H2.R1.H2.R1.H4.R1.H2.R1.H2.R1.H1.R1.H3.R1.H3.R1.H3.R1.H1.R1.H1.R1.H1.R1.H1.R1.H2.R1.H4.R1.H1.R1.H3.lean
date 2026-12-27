import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2430316 : Store4 := (node (node (node (node (node (lf 57349) (lf 13758931085) (lf 16846119099) (lf 57349)) (node (lf 14429642887) (lf 51682885648406) (lf 3350935) (lf 14429642887)) (node (lf 16040468655) (lf 468430992672604198) (lf 131955757547606) (lf 16040468655)) (node (lf 55530236715013) (lf 132507192058031) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 1105927) (lf 14966972615) (lf 69827176546398) (lf 1105927)) (node (lf 1351717) (lf 6376104027) (lf 3178833) (lf 1351717)) (node (lf 1532083) (lf 7584161893) (lf 1532083) (lf 1532083)) (node (lf 47833655336967) (lf 9445818464107210014928) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 13490004103) (lf 1712329) (lf 3187075) (lf 13490004103)) (node (lf 15503515783) (lf 14967038159) (lf 3309933) (lf 15503515783)) (node (lf 12819341499) (lf 68727060930637) (lf 12819341499) (lf 12819341499)) (node (lf 1035941177416278150) (lf 2007219) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 10134659219) (lf 51132995624981) (lf 3178789) (lf 10134659219)) (node (lf 7315365933) (lf 57731139018789) (lf 2064508) (lf 7315365933)) (node (lf 8523341883) (lf 1080994217999302828) (lf 8523341883) (lf 8523341883)) (node (lf 8560262142083443753096) (lf 17114783959) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 1106053) (lf 6376005711) (lf 68727664902236) (lf 1106053)) (node (lf 172041) (lf 122609976533143) (lf 3293509) (lf 172041)) (node (lf 1450033) (lf 9076870068535266394278) (lf 131956697071716) (lf 1450033)) (node (lf 11953940565911115702276) (lf 140203773452495) (lf 11953940565911115702276) (lf 11953940565911115702276))) (node (node (lf 4764917767) (lf 62127843434569) (lf 141304358887615) (lf 4764917767)) (node (lf 1315106069726666756) (lf 1126021967331868826) (lf 3178845) (lf 1315106069726666756)) (node (lf 4093943829) (lf 15638257893) (lf 4093943829) (lf 4093943829)) (node (lf 56630687883271) (lf 9445818463007429755056) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1155205) (lf 6107603027) (lf 3260675) (lf 1155205)) (node (lf 385069) (lf 17248755921) (lf 3285391) (lf 385069)) (node (lf 9224227824150620029082) (lf 68726792429613) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 40136939708425) (lf 2023603) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 5704425491) (lf 46734747664404) (lf 3162407) (lf 5704425491)) (node (lf 11611185293) (lf 468429893160960036) (lf 125357748158536) (lf 11611185293)) (node (lf 17114325167) (lf 69826572574823) (lf 17114325167) (lf 17114325167)) (node (lf 1695949) (lf 2023639) (lf 1695949) (lf 1695949)))) (node (node (node (lf 2483101701) (lf 5302181903) (lf 1153060609606975724) (lf 2483101701)) (node (lf 14698111123) (lf 9076770979996205891734) (lf 3293511) (lf 14698111123)) (node (lf 1450159) (lf 9076870067985174806694) (lf 138553901154406) (lf 1450159)) (node (lf 125908377247941) (lf 1974385) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 13355786375) (lf 14027448521) (lf 9445881521099733975230) (lf 13355786375)) (node (lf 1368103) (lf 1567320846287716428) (lf 3342685) (lf 1368103)) (node (lf 4026826772) (lf 132506789388489) (lf 4026826772) (lf 4026826772)) (node (lf 127007486189767) (lf 811091) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 113261375774854) (lf 14430150867) (lf 3350935) (lf 113261375774854)) (node (lf 1532077) (lf 17181688016) (lf 3219847) (lf 1532077)) (node (lf 499757) (lf 132507057823917) (lf 499757) (lf 499757)) (node (lf 468418346611163144) (lf 1859795) (lf 468418346611163144) (lf 468418346611163144))) (node (node (lf 14295408787) (lf 972894631594852500) (lf 3162411) (lf 14295408787)) (node (lf 3288719399) (lf 8707908163813707907236) (lf 139651399532616) (lf 3288719399)) (node (lf 516145) (lf 69826572574767) (lf 516145) (lf 516145)) (node (lf 6241787981) (lf 8523833435) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 13221568645) (lf 4058707078566841466894) (lf 1153060609204256956) (lf 13221568645)) (node (lf 10335977612) (lf 119311441764553) (lf 3244363) (lf 10335977612)) (node (lf 1974449) (lf 57731273498697) (lf 1974449) (lf 1974449)) (node (lf 1630279) (lf 508967238281003056) (lf 1630279) (lf 1630279))) (node (node (lf 1122313) (lf 132505178579145) (lf 17249067249) (lf 1122313)) (node (lf 1368199) (lf 1576312102422495310) (lf 3342687) (lf 1368199)) (node (lf 4228358203) (lf 1941613) (lf 4228358203) (lf 4228358203)) (node (lf 127007083520135) (lf 2023669) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 114361021612168) (lf 14430134419) (lf 3293463) (lf 114361021612168)) (node (lf 4094042157) (lf 194620404039779) (lf 1753174) (lf 4094042157)) (node (lf 16980091067) (lf 139104127590605) (lf 16980091067) (lf 16980091067)) (node (lf 8560262142083443769540) (lf 16980549861) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 5838659603) (lf 1761367) (lf 3309867) (lf 5838659603)) (node (lf 7449468967) (lf 1892455) (lf 131955623329876) (lf 7449468967)) (node (lf 46734412161093) (lf 13503521126143398363182) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315628109) (lf 16980599003) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 155653) (lf 15906480269) (lf 2072701) (lf 155653)) (node (lf 117657878806662) (lf 47834259308566) (lf 3178821) (lf 117657878806662)) (node (lf 16040452263) (lf 495453140528185382) (lf 138552827412566) (lf 16040452263)) (node (lf 55531042086981) (lf 140203907735759) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 2617319431) (lf 16040714439) (lf 69827176546366) (lf 2617319431)) (node (lf 3020201989) (lf 8255152219) (lf 3211601) (lf 3020201989)) (node (lf 1466515) (lf 62129454227529) (lf 1466515) (lf 1466515)) (node (lf 56629748359175) (lf 9445818464107210014896) (lf 56629748359175) (lf 56629748359175))) (node (node (lf 1122437) (lf 1974481) (lf 3195139) (lf 1122437)) (node (lf 1908913) (lf 17114587351) (lf 3342701) (lf 1908913)) (node (lf 12685107355) (lf 68727060930605) (lf 12685107355) (lf 12685107355)) (node (lf 1646665) (lf 2056439) (lf 1646665) (lf 1646665))) (node (node (lf 10403111059) (lf 51132995510293) (lf 3227941) (lf 10403111059)) (node (lf 12685025453) (lf 59930162274341) (lf 2080894) (lf 12685025453)) (node (lf 8523341871) (lf 1135039063399170220) (lf 8523341871) (lf 8523341871)) (node (lf 647245) (lf 2089207) (lf 647245) (lf 647245)))) (node (node (node (lf 1204357) (lf 7449747535) (lf 68727664902204) (lf 1204357)) (node (lf 1476558856) (lf 9076798002144061571270) (lf 3342661) (lf 1476558856)) (node (lf 7583703087) (lf 8781695141208057757862) (lf 138553766936676) (lf 7583703087)) (node (lf 117111747322053) (lf 140203773452463) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 4765048839) (lf 62127843418185) (lf 140204578824383) (lf 4765048839)) (node (lf 15369347237) (lf 68725718605909) (lf 3244381) (lf 15369347237)) (node (lf 4026941476) (lf 132506789404873) (lf 4026941476) (lf 4026941476)) (node (lf 12027664488512367419398) (lf 1007715) (lf 12027664488512367419398) (lf 12027664488512367419398))) (node (node (lf 1417357) (lf 5704933395) (lf 3293443) (lf 1417357)) (node (lf 483373) (lf 140752388292816) (lf 3342703) (lf 483373)) (node (lf 1548349) (lf 13429734148748914294828) (lf 1548349) (lf 1548349)) (node (lf 44535120453641) (lf 2056419) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 172037) (lf 50583239688212) (lf 3211559) (lf 172037)) (node (lf 15906218149) (lf 486445941139210276) (lf 126457259802696) (lf 15906218149)) (node (lf 139650796044462) (lf 62129856897103) (lf 139650796044462) (lf 139650796044462)) (node (lf 1794253) (lf 2056315) (lf 1794253) (lf 1794253)))) (node (node (node (lf 4630585349) (lf 7449862223) (lf 1153060609606975676) (lf 4630585349)) (node (lf 14698373275) (lf 9076798002144061472918) (lf 3342663) (lf 14698373275)) (node (lf 16174686383) (lf 1908841) (lf 139653412798566) (lf 16174686383)) (node (lf 125908377182341) (lf 62129856946257) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 10134610055) (lf 16174948559) (lf 9445881518900173848766) (lf 10134610055)) (node (lf 161631296610310) (lf 1826911) (lf 3211615) (lf 161631296610310)) (node (lf 1564839) (lf 16175145189) (lf 1564839) (lf 1564839)) (node (lf 113812943986823) (lf 811059) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 96766553849992) (lf 14698586323) (lf 3178761) (lf 96766553849992)) (node (lf 12483674284) (lf 140752388292816) (lf 3342715) (lf 12483674284)) (node (lf 1024061) (lf 139104396091597) (lf 1024061) (lf 1024061)) (node (lf 468418346611146760) (lf 1859763) (lf 468418346611146760) (lf 468418346611146760))) (node (node (lf 14295408773) (lf 1098997070630109332) (lf 3195179) (lf 14295408773)) (node (lf 4228259887) (lf 9003056068993060733092) (lf 117661971955796) (lf 4228259887)) (node (lf 499761) (lf 62129856700463) (lf 499761) (lf 499761)) (node (lf 7315529805) (lf 8523833403) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 13221601413) (lf 14027448519) (lf 2089087) (lf 13221601413)) (node (lf 12617728140) (lf 14564384969) (lf 3260747) (lf 12617728140)) (node (lf 1466419) (lf 7584161895) (lf 1466419) (lf 1466419)) (node (lf 47834058006599) (lf 508967238012370992) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 4899020807) (lf 16174948557) (lf 17249050865) (lf 4899020807)) (node (lf 1892519) (lf 1576329145188302926) (lf 3309923) (lf 1892519)) (node (lf 4094124059) (lf 68727060930661) (lf 4094124059) (lf 4094124059)) (node (lf 127008023109831) (lf 2056437) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 114361021595784) (lf 14698569875) (lf 3162395) (lf 114361021595784)) (node (lf 7315267629) (lf 15504023779) (lf 1867876) (lf 7315267629)) (node (lf 16980091053) (lf 139104127590573) (lf 16980091053) (lf 16980091053)) (node (lf 8560226109437932765320) (lf 16980549845) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 5838659591) (lf 52232641470535) (lf 3326251) (lf 5838659591)) (node (lf 7449600047) (lf 61029808136231) (lf 139652204838996) (lf 7449600047)) (node (lf 55530505183301) (lf 13503584177088541343790) (lf 55530505183301) (lf 55530505183301)) (node (lf 14027432133) (lf 16980598971) (lf 14027432133) (lf 14027432133))))) (node (node (node (node (lf 155655) (lf 1695823) (lf 68727731888189) (lf 155655)) (node (lf 188437) (lf 51682885550102) (lf 3227973) (lf 188437)) (node (lf 16040583343) (lf 131407143526599) (lf 139652339056726) (lf 16040583343)) (node (lf 55531042021381) (lf 140203907735727) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 4764803079) (lf 16040714383) (lf 69827176415294) (lf 4764803079)) (node (lf 6778363941) (lf 6376087635) (lf 3293521) (lf 6778363941)) (node (lf 4094058533) (lf 7047258185) (lf 4094058533) (lf 4094058533)) (node (lf 56630687948871) (lf 9445818464107209818288) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 13490004101) (lf 1728595) (lf 3227907) (lf 13490004101)) (node (lf 1908873) (lf 17114587343) (lf 3211631) (lf 1908873)) (node (lf 16845873339) (lf 62129722466349) (lf 16845873339) (lf 16845873339)) (node (lf 44535120453701) (lf 2023651) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1220629) (lf 50583239802948) (lf 3309861) (lf 1220629)) (node (lf 15906250925) (lf 486445941139456068) (lf 116561655005256) (lf 15906250925)) (node (lf 1432213954964701230) (lf 1135037413527748780) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 745551) (lf 16577781975) (lf 745551) (lf 745551)))) (node (node (node (lf 1204359) (lf 6375989319) (lf 68727664771132) (lf 1204359)) (node (lf 155037179535378) (lf 8191327264458147414166) (lf 3211591) (lf 155037179535378)) (node (lf 7583703085) (lf 9076843046387410583718) (lf 139653278580836) (lf 7583703085)) (node (lf 125908377215173) (lf 1080995317645164718) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 10134560903) (lf 1513254010252525640) (lf 9445881521099734106334) (lf 10134560903)) (node (lf 15369281669) (lf 68725718556749) (lf 3277149) (lf 15369281669)) (node (lf 4026941460) (lf 16175145191) (lf 4026941460) (lf 4026941460)) (node (lf 12027736546106405347334) (lf 1007699) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 1679501) (lf 6107619411) (lf 3318163) (lf 1679501)) (node (lf 163831125229612) (lf 14899937488) (lf 3252619) (lf 163831125229612)) (node (lf 499771) (lf 13429788191944442740780) (lf 499771) (lf 499771)) (node (lf 468418346611163204) (lf 2056403) (lf 468418346611163204) (lf 468418346611163204))) (node (node (lf 696341) (lf 117112149942421) (lf 3227943) (lf 696341)) (node (lf 15906349229) (lf 9003074085041039229124) (lf 131954818023496) (lf 15906349229)) (node (lf 4228358193) (lf 62129856897071) (lf 4228358193) (lf 4228358193)) (node (lf 14631420108) (lf 8523849851) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 2483200005) (lf 6375989263) (lf 1153060609606910140) (lf 2483200005)) (node (lf 119859250946194) (lf 9076798001593970114710) (lf 3162443) (lf 119859250946194)) (node (lf 1450157) (lf 62129454243941) (lf 139654083887216) (lf 1450157)) (node (lf 954875284611965060) (lf 62129856946225) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 11208417415) (lf 1712335) (lf 141304359002353) (lf 11208417415)) (node (lf 161635054706694) (lf 69825364451415) (lf 3244383) (lf 161635054706694)) (node (lf 2023591) (lf 15638241481) (lf 2023591) (lf 2023591)) (node (lf 127008023060679) (lf 679987) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 114358739894408) (lf 14295916691) (lf 3244303) (lf 114358739894408)) (node (lf 1417261) (lf 17181638864) (lf 1638472) (lf 1417261)) (node (lf 8389107757) (lf 139104396091565) (lf 8389107757) (lf 8389107757)) (node (lf 119310502125765) (lf 1728691) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 116558232961156) (lf 1098995421161226388) (lf 3244331) (lf 116558232961156)) (node (lf 7449485359) (lf 9003074083391570215076) (lf 125358553464916) (lf 7449485359)) (node (lf 4161241136) (lf 69826438291535) (lf 4161241136) (lf 4161241136)) (node (lf 6241755205) (lf 13946306041455445753914) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 13221666949) (lf 14966989007) (lf 69827243532351) (lf 13221666949)) (node (lf 103364428988556) (lf 14564368585) (lf 3293515) (lf 103364428988556)) (node (lf 483379) (lf 62129454243913) (lf 483379) (lf 483379)) (node (lf 56630151028807) (lf 508966138500743216) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 4899020805) (lf 1712333) (lf 141304291885296) (lf 4899020805)) (node (lf 15503515783) (lf 14967070935) (lf 3178861) (lf 15503515783)) (node (lf 8254890043) (lf 62129722662989) (lf 8254890043) (lf 8254890043)) (node (lf 127008023044231) (lf 2007267) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 3422740499) (lf 981902380739747986) (lf 3195163) (lf 3422740499)) (node (lf 4094009381) (lf 1876069) (lf 1884262) (lf 4094009381)) (node (lf 138551150198956) (lf 130307497500845) (lf 138551150198956) (lf 138551150198956)) (node (lf 8560262138234951729288) (lf 16443547861) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 1252047976952643590) (lf 52232641372183) (lf 3211569) (lf 1252047976952643590)) (node (lf 4058562945784431820814) (lf 495453140528414790) (lf 125358687682646) (lf 4058562945784431820814)) (node (lf 55531042054213) (lf 140203907735783) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906513101) (lf 17114816731) (lf 15906513101) (lf 15906513101))))) (node (node (node (node (lf 141838207991812) (lf 5436465223) (lf 68726792364093) (lf 141838207991812)) (node (lf 1543675913) (lf 118211661586583) (lf 3260741) (lf 1543675913)) (node (lf 16040452239) (lf 9076870068535266394310) (lf 126459138850916) (lf 16040452239)) (node (lf 11953940561512800755716) (lf 132507191861423) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 2617434119) (lf 1712209) (lf 69826371108926) (lf 2617434119)) (node (lf 6778298373) (lf 6376087579) (lf 3342673) (lf 6778298373)) (node (lf 3422855189) (lf 7584161865) (lf 3422855189) (lf 3422855189)) (node (lf 56630151012359) (lf 9445818464106941382832) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 1646729) (lf 5839167571) (lf 3252619) (lf 1646729)) (node (lf 1044931881714614408) (lf 1144036915530088654) (lf 3244399) (lf 1044931881714614408)) (node (lf 12819325083) (lf 68726792429645) (lf 12819325083) (lf 12819325083)) (node (lf 57729259987013) (lf 2023635) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 172051) (lf 50583239802900) (lf 3326245) (lf 172051)) (node (lf 12684992677) (lf 486445941139456036) (lf 117661166649416) (lf 12684992677)) (node (lf 17114325179) (lf 1957999) (lf 17114325179) (lf 17114325179)) (node (lf 181425459019852) (lf 2023655) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 9798992004) (lf 7449731143) (lf 68726725247036) (lf 9798992004)) (node (lf 155037179789339) (lf 9076798002144061571222) (lf 3227975) (lf 155037179789339)) (node (lf 1369155862660497452) (lf 9076870068535266164902) (lf 131956831289446) (lf 1369155862660497452)) (node (lf 117111478853765) (lf 1144046262788145326) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 11208302727) (lf 1513271052884099148) (lf 9445881521099734106302) (lf 11208302727)) (node (lf 125355869642884) (lf 1567303803656110156) (lf 3293533) (lf 125355869642884)) (node (lf 3355738132) (lf 15638257865) (lf 3355738132) (lf 3355738132)) (node (lf 118211393167559) (lf 1007667) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 148439304364038) (lf 5839151123) (lf 3326211) (lf 148439304364038)) (node (lf 1433773) (lf 17181688024) (lf 3187075) (lf 1433773)) (node (lf 8389107771) (lf 139104396091621) (lf 8389107771) (lf 8389107771)) (node (lf 468414498119122952) (lf 2056371) (lf 468414498119122952) (lf 468414498119122952))) (node (node (lf 5704425477) (lf 1098997070630109380) (lf 3309863) (lf 5704425477)) (node (lf 15906218125) (lf 9003074085041039229092) (lf 138551887888456) (lf 15906218125)) (node (lf 516157) (lf 69826572574799) (lf 516157) (lf 516157)) (node (lf 5436448837) (lf 8389615707) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 4630814725) (lf 7449731087) (lf 1139548161054703804) (lf 4630814725)) (node (lf 10403094669) (lf 14564384981) (lf 3195211) (lf 10403094669)) (node (lf 16174686381) (lf 7047274597) (lf 139654889193596) (lf 16174686381)) (node (lf 1026932878649892996) (lf 508967238281003088) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 13355901063) (lf 14027432137) (lf 17249067261) (lf 13355901063)) (node (lf 15503581351) (lf 69825364418639) (lf 3318163) (lf 15503581351)) (node (lf 1107989973884518550) (lf 16175145161) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 118210990497927) (lf 67076786634802) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 114361021612172) (lf 14698602707) (lf 3277079) (lf 114361021612172)) (node (lf 3288703013) (lf 6913040483) (lf 1736788) (lf 3288703013)) (node (lf 8389107757) (lf 132507057627309) (lf 8389107757) (lf 8389107757)) (node (lf 119311039013063) (lf 9224480056518695862450) (lf 119311039013063) (lf 119311039013063))) (node (node (lf 1237015) (lf 1098997070629994644) (lf 3260715) (lf 1237015)) (node (lf 4228243495) (lf 9003074085041038983332) (lf 126458065109076) (lf 4228243495)) (node (lf 1613893) (lf 69826438291503) (lf 1613893) (lf 1613893)) (node (lf 7315497029) (lf 17114833147) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 13221798021) (lf 16040730831) (lf 69826438225983) (lf 13221798021)) (node (lf 12617678988) (lf 119311374647496) (lf 3342667) (lf 12617678988)) (node (lf 417811) (lf 7047274569) (lf 417811) (lf 417811)) (node (lf 56630687899719) (lf 132507191877809) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1188989884648439812) (lf 16174948553) (lf 3162371) (lf 1188989884648439812)) (node (lf 15503581351) (lf 17114587355) (lf 3244397) (lf 15503581351)) (node (lf 4501284810151336230938) (lf 62129722662957) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 963883583378350214) (lf 2007251) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 3025491222364862709779) (lf 1744981) (lf 3293467) (lf 3025491222364862709779)) (node (lf 7315234853) (lf 55531981545509) (lf 1966192) (lf 7315234853)) (node (lf 1564735) (lf 139104127393965) (lf 1564735) (lf 1564735)) (node (lf 8560262142083443769480) (lf 17114783975) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 14429642899) (lf 51682885648454) (lf 3277119) (lf 14429642899)) (node (lf 12819243183) (lf 495453140528414758) (lf 126458199326806) (lf 12819243183)) (node (lf 46734143692805) (lf 132507192058063) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906480325) (lf 17114816699) (lf 15906480325) (lf 15906480325))))))
set_option maxRecDepth 65536 in
private def p2430316 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0228cc3ed0849 0xeb4132451b848e 0xeb4212451d8812 0x10641dd84148a3f) (w 0x1056036812c8777 0x4da04ec2010139 0x34c0b4842f0206 0x10661dd815902b6)) (q (w 0xbc617883bd05ed 0x110417bc4610151 0xc22290c007087e 0x108a1e4c3c907a6) (w 0xed4140452386d2 0x9dc1df82708a4b 0x10441e6827284e3 0xfdc208427787b6))) (q (q (w 0x91c13343bf87b6 0x14a61f6840c8a4f 0xa3614683c70525 0x125a149c2d705f9) (w 0xfdc20943c789a2 0x14b61d8827e8a57 0x1082297c3ed0841 0x14ce13f8531875a)) (q (w 0x108a29ac24704d1 0x10dc295453787da 0x1176268845c8a57 0xeea29cc18b04e1) (w 0x113422c453b869e 0x11e425b849c889b 0x14ca22cc0cd03ce 0x11ea108c211042e)))) (q (q (q (w 0x109a10bc0cd08a2 0xf6c139447b86d2 0x14fe1a983ba8a7b 0x15060c5807104e1) (w 0x9a22a1c16701a5 0x11e40664545876a 0x10641e0841088f3 0x96c04882a88833)) (q (w 0x96e28f82808123 0x10322a3c3b50259 0xf1c262454982a6 0x10b22a5c37903ce) (w 0x1334222454d87ee 0x154600384750a9f 0xbb417980eb06c5 0x1c2a7849886c7))) (q (q (w 0x133424c454f83ce 0x5640ad80d28aa7 0x113e228844e8aab 0xf5a228c3b105c9) (w 0xfb420445578242 0x86c1ab81ec8ab3 0xe822adc3a70746 0xd94072c3a701ca)) (q (w 0xffc06943658742 0x111c22280068abb 0x4bc1da8266888b 0x157e19d8408888f) (w 0x34a2b0c1f70811 0x15440664563816e 0x15961d7812c8aa3 0x15262a4815300da))))) (q (q (q (q (w 0xb9223ac4750199 0x12640f345678756 0x15a61d6840c8933 0x4ba2b5c545025d) (w 0xd6c177456d80da 0x15c61d784248adf 0x10fe220843f000d 0xa12220c06d0a4d)) (q (w 0xfdc217452780ee 0x15d612382828ae7 0x10320c9c19305e5 0x116a2bbc12d075e) (w 0x944147445b899e 0xd0c0ab840a8af3 0x79c1e384b28687 0x50e0a1815c878f))) (q (q (w 0x9c20aec1530815 0x7f41d1457b82ee 0xec417e457d874e 0xda4210457f8506) (w 0x33c068816a8b03 0x2c004808281a3 0x95c15e828a8017 0x1fc12c82908b07)) (q (w 0xb5c17f458587d2 0x1626111838e8b0f 0x162e1ba837708b1 0xb522c6c2db0611) (w 0xb04169458f846e 0xaf416745918466 0x165619d840a8b27 0xa122cbc2450505)))) (q (q (q (w 0xa5c2bc4599833e 0x166e018830c8af3 0xa32227c44f000d 0x5a42a1459d8586) (w 0x150e1b4839882d3 0x67c2cfc2d70601 0x8fc19581de8b43 0xe142ae45a38372)) (q (w 0x1212219c4330862 0x154e0c381e70aa6 0xbd22d2c33b0682 0x15ba17ac4110796) (w 0xf740c9456f87b2 0x168618c85a08327 0x84217ac3d905e9 0xfdc20c4211856e))) (q (q (w 0x112e22580068833 0x1a221c443000d 0x11c406640078892 0x11c623980cc8893) (w 0x79a066c4770199 0x125c0f34473892a 0x125624d81e688ef 0x79a24bc49d03cd)) (q (w 0x12ec16c41e7893e 0xfd626983f485b3 0x1122234c4cf08d1 0x133c2394449899e) (w 0x110e268844288e7 0x11da238c4d108e1 0x1334231447789a2 0x11b6266846c88c7)))))) (q (q (q (q (q (w 0x123a242c4cd0909 0x1324243448f899a 0x1e2648006890f 0x1252066c4c90199) (w 0x12dc22f44958992 0x122625b848888bf 0x1292248c4b70921 0x12dc257449b896e)) (q (w 0x112e25b844a893b 0x119a24bc4b7092d 0xf8c20c44678902 0x12061d9812e8833) (w 0x9c412a818f001d 0x154224fc3db04e6 0xc32252c11f023a 0x12de05d84af87ce))) (q (q (w 0x12ee15f82c503d9 0xd84264c0ed0825 0x9c40ff83cd099b 0x9de13b83db04e6) (w 0xa1412781a10889 0xc9426a44cf8502 0xc9c27444d189b6 0xc8428744d38642)) (q (w 0x133420845a7862e 0xb1411982ca899b 0x16ae0bb82748b53 0xfac18883670845) (w 0xeac20445ad8796 0x9242a745af85ce 0x151409642498496 0x15161fb84308497)))) (q (q (q (w 0x115a2d8c33d03cd 0xd32003c07d000e 0x151222bc4970982 0xda417e45b387c2) (w 0xb8c1ce45b585ae 0x16e61f685948b6f 0x6e100801b032d 0x3ce07980f50845)) (q (w 0xa2a100c4730941 0x3a250c3e5036a 0x10222ddc08100fe 0x16f61a381ef0ace) (w 0x161a2dfc0290601 0xbf22e0c0f501e2 0x9c2df45c38426 0x171616b82e48b7f))) (q (q (w 0x171e0b083f30849 0x102a2e4c2d70b7d 0x57c21245cb8ace 0x173e1f984228b9b) (w 0xc221bcc4cb06f1 0x5922e8c32b06fa 0x204148416588fe 0x105a23fc3e9036e)) (q (w 0x6040e745d387f6 0xa6412884a08303 0x17561b384208943 0xc34183810301a5) (w 0x104c1aa83cb07f6 0x6d40ef41038776 0x17661c0830e8baf 0x7622edc1af03d9))))) (q (q (q (q (w 0xe320ecc1df0032 0x16ce2d9854d020a 0xa322eec3ed0a45 0xd920dbc1b70102) (w 0x87c1c7428d8706 0xe0e0ce85c286cb 0xd1e0bd834705c9 0x6aa2e1c0a1018d)) (q (w 0x122426045df8056 0x1032260c34b030e 0x81c17e45e187de 0x13141bd45e38416) (w 0x88414481be8bcb 0xda42974221806e 0x179e1f185728513 0x172a2f4c34f0821))) (q (q (w 0xbc2cd45eb8676 0x166e0a985ea805f 0x17ae1b5819d05f9 0x120e21f8483030d) (w 0x113a148c2510521 0x133c2f6c07900f6 0x8622f7c49903ce 0xdbc0cd82118422)) (q (w 0xa740c6826e8433 0x20604082908be3 0xa4616b831505cd 0xa9615082a504cd) (w 0x76137801d04e5 0x63e039818f04e1 0x90e21d824305a1 0x17ce1ef837d0859)))) (q (q (q (w 0xbc22fac4630151 0xdc14745f7831a 0xd3c17745f98516 0xd3c1a981968bf7) (w 0x17a61ec85e88bfb 0xbca2ffc18d04e1 0xe1c1d1460185b6 0x7060e0828a870f)) (q (w 0x78212bc257051d 0xce41ce4603847e 0x10ec29d4605882e 0x18261f481368c0f) (w 0x9ba305c0f906f5 0x10dc1df460d87b6 0x7a4119828c8c1f 0x4041c7428d8872))) (q (q (w 0xe0408983a2871f 0xc1a1d1c3bb0aaa 0xf9c2ab430787be 0xdf41ef830e8aaf) (w 0xc0407c80b28c23 0xb6c25b461385fa 0x10240fa81cc8c2b 0x17aa30bc3410456)) (q (w 0x15542e9431d863a 0x8dc0f645d381a6 0xc9c28742378462 0x5a42f345eb863e) (w 0x3b40a080d28c33 0x4b230dc4130822 0x55c20644a5894a 0x185619486148c3b))))))) (q (q (q (q (q (q (w 0x103a2fac5f508e9 0x8941c6461f81be 0x187c095438d820e 0x2fc2c6461f82ae) (w 0x14c62988280817f 0x15ce1be83df0ae5 0xc161eb83050529 0x17622c6c1f70399)) (q (w 0x88c0df40b7816e 0xd822ecc4b70612 0xb52077c20301de 0xa7416a421d843a) (w 0xf9c05f4621847e 0x7e00f8194817f 0xea2311c3550775 0x9ca312c3530476))) (q (q (w 0x189e12883db052e 0x15ca00dc3dd0035 0x10e42d44573886a 0x167e18b859e8b53) (w 0x17c2314c3170b91 0xfa404045f187ba 0x2de19680b68103 0x16d224fc29d093d)) (q (w 0xf842d945b5862a 0x16b61e185ac8b67 0xc1210cc2b70431 0xcb41d1430587ca) (w 0xc2c1e2830e8747 0xc3e0f885bc8617 0xd8210cc2290431 0x3bc04f43c58406)))) (q (q (q (w 0x4ba2dec3bb01df 0x10dc2a6462b814e 0x93c03c82828a9b 0xbf2317c19f0c5b) (w 0x18ce16b8631833e 0x9fc0e682450b55 0x16ae0808364848b 0x18d611f829d0595)) (q (w 0xaea31bc0790501 0xa0a15dc4770966 0xcf417244b3833e 0x18e61d8817b05cb) (w 0x9920eac1d504e5 0x13b231dc2ad0ac2 0x134e2698509064a 0xe6a10ec21d059d))) (q (q (w 0x183231ec0f101f2 0xb14168463f852e 0x6d42c146418462 0xad4210458387ca) (w 0x124c0d6464387e2 0xad415b84588c8b 0x105608e84148c8f 0x8d611e823503d9)) (q (w 0x19261de83d104e9 0x192e225846f0165 0xb6c05d83290611 0xfc21f84528c9b) (w 0x11d423680b2807f 0x193e15b842688a7 0xd4e1a982390741 0x9641f4807f051d))))) (q (q (q (q (w 0x11cc25482ae851f 0x4b400a85208743 0x66c13f40158256 0x2940954521856e) (w 0x2f40de830c8ca3 0x5e42a743e587ca 0x19561f3864c8ca7 0x22a32bc031037d)) (q (w 0x1b429a465980da 0x191622786448cb7 0xc4409b81990a4d 0x94431f431187ce) (w 0xf6c128801c8a4f 0x18fe036824a803b 0x116232ec15302e9 0xfb4205465f86da))) (q (q (w 0x184c225846e8cc3 0x199605081308cc7 0x199e19f833d08b1 0x4b2334c17d04d1) (w 0x1ac315466b8296 0x1b40be824a8cdb 0x19c615a854e8cdf 0x67c12682b504fd)) (q (w 0x19d622484bc8ce7 0x79a100c201045d 0x5842e74677856e 0xfbc15084088cf3) (w 0x19f60f9834c8cf7 0x36e1cd80db072d 0xe5a33fc1f10739 0x10261a0840903e2)))) (q (q (q (w 0x1a060b1816108f1 0x79a31dc2470c75 0xeac17f4683841e 0x3dc07d82fe8d0b) (w 0x1a2605780c68d0f 0x1a2e10982090735 0xa0a346c4370a89 0x1a3e2f6844f0352)) (q (w 0xadc13f820f0a5d 0x125425682b08d23 0xa9425882b0892b 0x7d4141827f0bda) (w 0x1a4e123826704d2 0x6b20edc23f03b5 0x124c25882b103ca 0xe4045807b0bda))) (q (q (w 0x17820edc19903b6 0xd2420546958556 0x12a410684728d2f 0x7d415282b10d26) (w 0x1a4e123826704d2 0x1a6600981c90905 0x83400981c90aa5 0x146c15282830116)) (q (w 0x91c133826903ea 0x72620381308027 0xadc1f6863b03cd 0x294098469b856a) (w 0xa8c34140a582a2 0x112c3408425084e 0x61405285ed0d07 0x1ec03c81f500da)))))) (q (q (q (q (q (w 0x5560aa86968d3b 0xcc61a783310751 0x1842341c44f0d05 0x83c1cb46118656) (w 0x83c24a4697840e 0x1a7e212842707e2 0x1092350c371084d 0x61a09cc3f30272)) (q (w 0x12b423984870336 0x121e0fa82b10952 0x4da16cc49705b1 0xaac24c44ad87c6) (w 0x7d424146a3855a 0xfd2241c26704d2 0x151209ec2a3027a 0x10441ad83e302d2))) (q (q (w 0xbd2151c3d907ee 0x181c21d814b0cca 0x7e433f42f5869e 0xfd634582a1092a) (w 0xbb22a2c2b50ced 0xe2c2a646078796 0x4a4207466587be 0x19fe03682668cef)) (q (w 0xbc22d7c6770b5d 0x19de19980ab06a2 0x2a230fc61f08b1 0x54c20746a585c6) (w 0x180619486008d4f 0x1aa60a6815108f1 0x1aae199834f05e1 0x1ab6089811701a5)))) (q (q (q (w 0x10fc17180df05ed 0x4c41d780170816 0x1ec03c863f025a 0x54c2ba82f780da) (w 0xab415082bb041a 0x2d407e42bb8882 0x5bc0a884690892 0x12a408e82fd02e6)) (q (w 0x4c410682150426 0x1254158812f0902 0x1a4c0fa80170002 0x91c15d806d04d2) (w 0x184a10ac4410542 0x11a623582bb85ae 0x113c16f813d076d 0x9a4097812d0c56))) (q (q (w 0x39e07383ba827b 0x120a17bc15305ed 0x4bc09e8481802e 0x194209ec26904ce) (w 0xbfc26e44a982a2 0x4dc1b380b10176 0x46c1f181690c32 0xdb41cc40b18766)) (q (w 0x191422584790216 0x137c26d8697030a 0x2c41aa835b01aa 0xce4134813d023a) (w 0x4f630a84da8163 0x2c40cf817d09ba 0x1dc27084370832 0x9fc17b80290332))))) (q (q (q (q (w 0x146c03c824704d2 0x2c6271821500da 0x4a10ac17f0ca5 0x108a009c26902fa) (w 0x162432642f786e2 0x4aa20cc3e70c2a 0xe540ba458981be 0x102c1a186810846)) (q (w 0x5d2322c3ed02a6 0x5c352465181e6 0x54c205813101be 0x1a4e1b883988ca7) (w 0xfb434d84670ca5 0x1a5e036865b0162 0xad424ac1f50929 0x1a5c32d80b1056e))) (q (q (w 0x111435144418882 0x9a4132806900de 0x1a8c231865284cb 0x83c13283ed04c6) (w 0x91c13f80290a5e 0x1a40378550841f 0x14a4133861d0272 0x14bc01480fb041e)) (q (w 0xfb428c851b04fe 0x1a622080b1048e 0xccc1a783d90c0d 0xde432141398bd2) (w 0x1a7c24381630bda 0x67c0be817f03ea 0x4c406f839c841f 0x1e4341816f02e2)))) (q (q (q (w 0x714290869f041e 0x7d413180b102fe 0x146c123827f0052 0x5bc09841c58882) (w 0x1a7403c8483002e 0x1a7c0148263048e 0x9fc05881c503ea 0x1a4220851b048e)) (q (w 0x1a6123867f0cb6 0x4bc09680dd0151 0x3760f881cc8163 0x17a20e2c0ab0add) (w 0xd6c06941cd8876 0x83e0f582c683e3 0x1532132c5670abd 0x19421bcc38907be))) (q (q (w 0x159c2ca444182c6 0x572241c33b02fa 0x1a4a243c1530aca 0x66413f455f8216) (w 0x18760cf85b48acf 0x153a328c389037d 0x5c125454f8342 0xab415584588ca7)) (q (w 0xb7e16f82688cb7 0x195a33ac6750695 0xb5233fc3a70466 0x116c23046838476) (w 0x1254133445b811e 0x112c340449584d2 0x1a5e2aa852a8d27 0x120612584810261)))))))) (q (q (q (q (q (q (q (w 0x40e05b85550205 0x15fa1cec1730739 0x114a34dc07b0352 0xdfc185469d821a) (w 0x17ee1ec85fa8d3f 0x2fa351c38b0611 0xeac2c041018202 0xcc611f83308b03)) (q (w 0x1426284831b0a0d 0x1a8a0d8c1b10d3d 0x1a7e1ef80d30ac6 0x1862049c0930551) (w 0xaa62aa815b070a 0xe1630c838b0aa9 0xe12351c38b0c31 0xfec0f846a582b6))) (q (q (w 0x1abe1ac841083e3 0x133222bc1f308ad 0x7c41dd46b183fa 0x10420f8c5550826) (w 0xd7c1dd46b18d62 0x15ba1afc55501a6 0x2fa073c35b01ce 0xdac32f40bf8716)) (q (w 0xe2e14d858286b7 0x6c200ec2970039 0xc8c31c41b18656 0x15be21d86248657) (w 0x1aba198c43b0661 0xc6c2a1458387b2 0xaa621a82a88a87 0x40a0f8c3d903e1)))) (q (q (q (w 0xc643194103865a 0x18ce0128698886b 0x4da22bc4570735 0x105a31cc3c3079e) (w 0xe62303c1770c0e 0x181c29a40e181c2 0x1592303c0690626 0x156c34f456582de)) (q (w 0xef430d455b8d5a 0x9fc0cc8307016e 0xdf42f983df0566 0x10ec27183f70ae6) (w 0x2de0348313048e 0x136c034831709b9 0x17b42a240b7816e 0x6140ed857504fe))) (q (q (w 0x14d4133817703ea 0xc94189824700da 0xbe4201818580d2 0x136c05b806909a2) (w 0xc5c0c284ea83b7 0x136c0348403064a 0xe8a05bc0b703b6 0x1aaa0c2c43b069e)) (q (w 0x52c0bb81310142 0xf64123860704d2 0x2de05b806d069e 0x76e192831709d5) (w 0x76c274831f0a0d 0xe8e2d3850883b7 0x136c034832109bd 0xef42094507816e))))) (q (q (q (q (w 0x41420c45098796 0x32c0a680148a8b 0x14ac2a281368197 0x4c4097814b0236) (w 0x14d40bb86010142 0xf9c32a83d9016e 0x6642ba80770176 0x141e03685070c2a)) (q (w 0x137205bc0b709bd 0x141c05b80690636 0x141e15f81ec816f 0x15ce276831b09d5) (w 0x29409880a70949 0x181e03d82808b4f 0x186e03882550a79 0xf6c1fb84c9077d))) (q (q (w 0x197e08d81368993 0x1a660248073013d 0x31a066c0cd02c9 0x42c2d34165871e) (w 0x2ec1f385d8871f 0xd961b283088bb3 0x18e4184810502d5 0xf9c209850907f6)) (q (w 0x88c0b246398176 0xf2409784b70142 0x59605d811b07a6 0xacc16781d705a1) (w 0x66401b82850bb2 0x18e42848077096e 0xe7c2d541d784f2 0x66406382d10616)))) (q (q (q (w 0x149414180390566 0x136a1cfc3b50116 0x3cc08285a70caa 0x504271816b02ea) (w 0x1dc03d813702be 0x46c1d780a1073e 0x75c0a5812d0262 0x191a082c3e70176)) (q (w 0xbdc17482e703ee 0xebc1d981250ae2 0x193c32185b0824b 0x111423a83710abe) (w 0x534092862b0bda 0x50603d8079014a 0x1ec0a0838f02e9 0xf2c1b241418642))) (q (q (w 0x3ac074841700b6 0x45405d83e7018e 0x116022800e81d3 0x48c0b2802f0bb2) (w 0x1952017c3e707a6 0x80c04d40eb8a8a 0x5ac2e9814706c2 0x1a6405780c701fe)) (q (w 0x3fc2e1409b81a2 0x26c0a585550262 0x136c0a0808b0072 0x2dc26b815f01d6) (w 0x26e26f84e30176 0x7f4041803300a9 0x3bc1b08063012e 0x34c2e983fb0292)))))) (q (q (q (q (q (w 0xf9c05d813701d2 0x15608886888067 0x4dc0058033019e 0x162019c3e70176) (w 0x6fc08381010482 0x195420c8223006e 0x1542aa40598c2a 0xe402c803302b6)) (q (w 0x4dc03b800b0116 0x41421d802f0136 0x2e1f380bb04f2 0x10dc20880ed0709) (w 0x2e005852b07ee 0x4c4097811d0249 0x1a5c26486a2805f 0xf6c26b4033886e))) (q (q (w 0x2e05b800b0073 0x3f202ac6a90b4d 0x13c02a810b06e2 0x11142378455016a) (w 0x16b4302404f8896 0x4b40cc81cb02e6 0x13c127811f0506 0x169a02cc21905f2)) (q (w 0x20e0b1806382de 0x13c02c811f0cd5 0xbc04580110076 0x86405282f90282) (w 0x13e0b7812c805f 0x1dc045803b0105 0x57c027811b026e 0x136c01984e3005e)))) (q (q (q (w 0x2dc26b84df09aa 0xcbc19680bb07ce 0x2dc01c83290626 0xcac24c400b8016) (w 0xbe14084cf049a 0xe60b48121026d 0xb4202cc11d0259 0xb4204bc3f9046a)) (q (w 0x26e20884cd03fa 0xb7404bc3db012e 0x1ab42b740af8566 0xfe4184837f03da) (w 0xcb41e183cb07f6 0x31c1c0867e816b 0xf9c08186ad01a6 0x3b409580a102b2))) (q (q (w 0x2d420984110296 0x9e4057832d0176 0xba2057c1c307b6 0x9d40bb84df0646) (w 0x26c1ed8065079a 0x26e16e82b307b6 0x104419c84d105cd 0x49c04d80bb016a)) (q (w 0xb741ed80af0766 0xa7426a409b8386 0x18d426a40af84ee 0x19416e809b015e) (w 0x86c0f6409b8566 0x9d42b18191061a 0xf0c1e683fb07f2 0x33e19482db07b6))))) (q (q (q (q (w 0x1952068c327072d 0xce426f80d106ce 0xb4411380cf0822 0xca416d80e707b6) (w 0x61426d40cf89b6 0x2c03280cf01a3 0xa742ff40cf8566 0x34405784d501cf)) (q (w 0x2c032809b019e 0xfac2ea83108137 0xfac2e683cb079e 0x13340f4820e815f) (w 0x56c0ac8563015e 0x106c13c80970b7a 0x14ca04bc06507b6 0x185432a819906ce))) (q (q (w 0x25e0058097015f 0x6641d382270489 0x155408186ad0702 0xcb41ed84d107ce) (w 0x2d420984d502b2 0x94c16340b587b6 0xa7431a81b10a7a 0x61413c841b016a)) (q (w 0x2c03280970176 0x6440f640978136 0x2d605b84d68137 0x15ec0e94097812e) (w 0x12da067c2270592 0x7440bb81990c92 0x5dc32440d183a6 0x840d085d9039e)))) (q (q (q (w 0x34411581e7089e 0x5ec2a740d184f2 0x9d2074c1d303a2 0x113c0cb81a10b2e) (w 0x16c0f38049009a 0x3a406280c30456 0x136c04480d1019e 0x214033806b00ca)) (q (w 0x342024c4d5064e 0xc9c02483290112 0x19c035806509aa 0x6e41e884b68093) (w 0xa74197849f0a7a 0xadc26f8049009b 0x1261ed8065056a 0x864057802f09b5))) (q (q (w 0x1ac26f84d5010a 0x25c0328049009a 0x25c21d80b50016 0xbe0f781ce8017) (w 0x2c1ed803309c5 0xa02005c0b709ae 0x7b2019c2b5049a 0x9ba024c1fb043e)) (q (w 0x26a026c3db04a6 0x16e2f4813907f2 0x34a04bc2bf0be5 0xfec0e286ad070e) (w 0x2be199834f0796 0x138c1ed82a90a55 0x16e057805a8187 0x7b2057c5eb0ae5))))))) (q (q (q (q (q (q (w 0x26c30683cd0b06 0x33e1628378818b 0xed4068c4a908a5 0xe641b385e681d3) (w 0xe6a075c3bf0672 0x3b61b485430cfa 0x3be1b581a50525 0x168423b80f90bc9)) (q (w 0x9ec17e40fd886a 0x10402240ff8762 0x137c19384d48083 0x144c18f84f0808b) (w 0x40e2f6848a8203 0xcf423b84a30459 0x1a1a082c3990736 0x47c22141118766))) (q (q (w 0x107405983b708d6 0x4342a141258d0e 0x190c0d484530cce 0xda42da80ef0b0e) (w 0x342093c16302c2 0xa4c21081a9075e 0x3460b181610b0e 0xa1413f862901d1)) (q (w 0x1ac05240e985f6 0x3fc0d4812508a6 0xb5c20f85870526 0x154207fc16302c2) (w 0xddc254862900f2 0x109c2e3857104b6 0x1a4a092c5710cda 0xa04292824f0952)))) (q (q (q (w 0x112c04280548257 0xc040d4812b00f2 0x58416b80d101d2 0x1ac041405582c6) (w 0x15607f80550002 0x15409282b30485 0x20e01e818080ab 0x15626d80550185)) (q (w 0x1540ed843b0c41 0xa4c0d4864a80ab 0x6a414240c38b0e 0x93c31b40d180f6) (w 0x18e035806281d3 0x13e08f8067009d 0x6a402780630185 0x13e16b86870526))) (q (q (w 0x18e0cf862f0cc5 0x132402783670c31 0x138c02a83a3086e 0x18641c68056809f) (w 0x52c1e281750212 0x10dc29584c90d62 0x138c1ed83f70c1e 0x13e26d804f00aa)) (q (w 0x1a7202bc12709bd 0x173c0d481050b82 0x16d430e86430b0e 0x15c26f836901de) (w 0x1541d1804f09b6 0x10ec02d81cc809f 0x11dc1a2854280ab 0x2cc229846b021a))))) (q (q (q (q (w 0xa8c1ac84ba80af 0x16e28a860f086e 0x1a6c08683b30029 0x5a41b380eb0c62) (w 0x14ac264814b0c32 0x18bc16e83db086e 0x30e08e80ca8167 0x15402d80b309c5)) (q (w 0x13432080c480b7 0x10dc26a829d031a 0x16e271804f00b6 0x5425e816d01d9) (w 0x150a059c0c30892 0x2cc08681510b12 0xbfc1d983ab0a46 0x2ce1b480c300ae))) (q (q (w 0x4b4058813b08b5 0xc08f806700be 0x42c22b855e818b 0x314059c0b30192) (w 0x15fc29881a504f6 0xda4321869b05ba 0x190c0d280b2818b 0x58c02b40b386d2)) (q (w 0xeac2c08523056e 0x30c059830305fa 0x1a6c32180c500f2 0x100c02d84df06d2) (w 0x15e027805505ba 0x10402dc23703c1 0x6342f8804d04aa 0x15c18980af053a)))) (q (q (q (w 0x2c26e804f00aa 0xb0c14d828a809b 0x94414b828a809f 0x15e03b808a80ab) (w 0x57203cc54704cd 0x82429640b38672 0x91c00940c38bc6 0x31621b85b28027)) (q (w 0x3260be83190b89 0x32e1da811f0901 0x6dc14781d9001d 0xb0414d8231035e) (w 0x9a419c845081d7 0x3b631f814b0776 0x13a07fc3e10a99 0xb0c346404f87c2))) (q (q (w 0x26c137410587c2 0x85c261834c8213 0xebc05982f0821b 0x54c098812d0142) (w 0x934150827e8167 0x3760fa80dc824b 0xae2093c1f90741 0xb0c07f412b878e)) (q (w 0x122c23380a881ff 0x5e41a0851c8273 0xbfc2ef82fc8277 0xebc202812c8283) (w 0x5261618578828f 0x181a0acc263081d 0xabc225824d056a 0x1274035806d00ce)))))) (q (q (q (q (q (w 0x596011808a82b7 0x172a09dc2ad0275 0x5f433482eb0252 0x93433d827e8253) (w 0xffc2ad830682d7 0xdf419683cb07fa 0xa0a0b6c4390be6 0x10dc1674179875a)) (q (w 0x1a2c1b7852e8303 0x6460338442830b 0x18e01e803b00c5 0x3a0cbc3af0b29) (w 0xb6c25741a1815a 0x2640a1809e8353 0x27e0f781888133 0x14320a1c2bd04ad))) (q (q (w 0x5dc09880b305c2 0x1b403485350626 0x35c098418982a6 0x41c02841af81b2) (w 0x150c06b829080a3 0x6f404040d7867e 0x41e1ee81088103 0x1112028c22500a1)) (q (w 0x114a084c03d0076 0xb0c062402b8056 0xcec2288668818b 0x1ac0c841b182fa) (w 0x30e10380c28323 0x6de1de83b90ba1 0xf241858221026d 0x6e61f3832d0176)))) (q (q (q (w 0x6fe1eb842b026d 0x2fc055803901a5 0xe61f383290c02 0x1a7a04dc3dd0136) (w 0x7fc09082ef0156 0xb6c1f38039037e 0x27201cc6550652 0x2ac06382f101c6)) (q (w 0x5a40b3809506ba 0x1d401c83c1026e 0xdc194809b04ba 0x3041f381bd0062) (w 0x152a018c00f03da 0x3d41ca82130542 0x7e40ba84250846 0x54c29483ed02ba))) (q (q (w 0x62c11c81e08073 0x26e02684d6812b 0x2762cf860b0525 0x1632060c3e10291) (w 0x37606e855903e6 0x38e28c80fb0a5d 0x3b2090c2bf0301 0xc7c28840ed80da)) (q (w 0x18cc2ba413789de 0x91c13381f50116 0x8342a941498a6a 0x15d40a4851b0006) (w 0x60605b84e08293 0xb84065807b0291 0x4c4096853503ea 0x54c03685490d2a))))) (q (q (q (q (w 0x5260c081c300d2 0xeda0c4c1890a2d 0x15d40af80770cbe 0x1de12383ed0a6e) (w 0xfb403b863b05b1 0x91c13f82b70c86 0x10e41fe809680ef 0xf8c0b48432812f)) (q (w 0x5741a486808317 0x62605b8188837f 0x394119823b03d9 0x10e4189837d012e) (w 0x4cc09a843081cb 0x641fe82bf018e 0x8cc11d819503da 0xd4433b80ab0752))) (q (q (w 0xc4c07281db022e 0xdf40dc40198872 0x137418f84d481cb 0x10e40c5816901ca) (w 0x97c03481490032 0x3400480308033 0x7a416d86150bb2 0x134c189827903d6)) (q (w 0x1a40a48019015e 0x2bc2b3861481cb 0x52400c824709a6 0x10a4167413380d2) (w 0xa7c1b183c1095a 0x176401b8009032a 0xb6c30a80bb0caa 0x2bc07281330566)))) (q (q (q (w 0x97c13c801909a6 0x5240348313016e 0xde16c83b68033 0x39618982790bb1) (w 0x6641b380770301 0xbe430a865507ce 0x6405e818905ba 0x1de0a4806909a2)) (q (w 0x2f60a484d100d1 0x15d401b805d0429 0x14d413381c70556 0x1a4192863b048e) (w 0x5240728068806f 0x17605e82db00ee 0x91c34883ed006d 0xc7c036801300f6))) (q (q (w 0x17408080b7026e 0x135400c814900d2 0xa8420640138292 0x2dc27a401987de) (w 0xf8416185f8806f 0x1de21d83ba80bb 0x2f605b804d09ed 0x39616a85930469)) (q (w 0x4aa080c10d072d 0x824297410d854a 0x3ec18141338416 0x27c0e740f781ee) (w 0x94c2f8409f83a2 0x4d611b81d881f7 0x9ac33481f90491 0xbc0e8414982fa))))))))) (q (q (q (q (q (q (q (q (w 0x131426384770212 0x10e431a402f86f6 0x5ec18781d28313 0x34c2ae8556832b) (w 0xd041ce840a81a7 0x7d42b041b98456 0x73614b8592838f 0x3a01bc04d006d)) (q (w 0xb520ebc07300e2 0x2dc27c41d9847e 0x7dc26041e1809a 0x7a6161818a83cf) (w 0x176a0f5c06d088d 0xa6c03f85850286 0xa7429c407f87d2 0x7de06f81308287))) (q (q (w 0x13fa0fdc1570cc2 0xdc27e40bd817a 0x7f60a68414806f 0x5609680670029) (w 0x151a0ffc23d05a9 0xcec243420382a6 0x82e0be80ec840f 0x83e1bf81bb0615)) (q (w 0x80e03682030cd1 0x77a10ac33b04c9 0x1260ee830b0092 0x8540d882610251) (w 0x172a094c3230676 0x1220d8c33b0af6 0x4aa016c02d006a 0x874283403587e2)))) (q (q (q (w 0x102a024c1ff059e 0x4b2095c1570b12 0x2ca0acc5cb02b2 0x65c0ac40b382ee) (w 0x3ec02d41598676 0x54c0ac405b831a 0x63614c854082b3 0xb32028c05100a5)) (q (w 0x14e07d829d046e 0xecc1d882df0ad9 0x8140d540fb80da 0x7760a98576832f) (w 0x374142862d0ce1 0xdc4079839a83ff 0x4742dc8014840b 0x561f68343029e))) (q (q (w 0x47c033808f00bd 0x111422f82b504f6 0x5423a8479099e 0xd0c0ff81cb040a) (w 0xc9c10c803b07da 0x23e06f854280bf 0x71e0e3822b03a5 0x1be03786530261)) (q (w 0x2d20e5c57d03d9 0x8dc16540b5809a 0x85614d85d683ff 0x41e14b8251020d) (w 0x14f403085f9001d 0xb0c1f08251003a 0x1fa030c2970182 0xa6c0c7407f831a))))) (q (q (q (q (w 0xa6c128847f001e 0x17f4293407f80fe 0x7603f8077003a 0x10340ae81f90695) (w 0xeec281407782a6 0x7b20c6c14b02a6 0x5a4217421d84a6 0x5360a680588443)) (q (w 0x88e22c865b0bc1 0x54c03680b30c7d 0x8960b186a08167 0x72603681c903d5) (w 0xbbc0bb80a10ad5 0x1a120f5c06d05da 0x8161b482050c7a 0x3c607980f10d09))) (q (q (w 0x9aa079c3770a6d 0x4840ff4231880e 0x7fe14d82c3086e 0x102433c81630c8d) (w 0xd0c1b485dd0512 0xadc108423387da 0x5b2099c13306ea 0xa1c256416d8586)) (q (w 0x13ec05b85048423 0xc24328830c816f 0x13e0da804e846b 0xbda11cc31b00d1) (w 0x7cc01a423d82c6 0x63e14e818e83e7 0x14fa120c07f09ad 0xf402f42458876)))) (q (q (q (w 0x524064405f84fa 0x3be18a80ee8293 0x8820f4c43903d1 0xc8c241422187c6) (w 0x3c607a80f0848f 0x27207ac3df0469 0xfb4220409d862e 0x4ce0d28132846b)) (q (w 0x19ba0cac3250329 0x1b40be80c90462 0xb8c118863e8193 0x132a0d2c06d0392) (w 0x3f404e824d0d1e 0x2f204ec62f033e 0x4ba07ec2790016 0x46035808b0022))) (q (q (w 0x852055c0ab018d 0x8c32c41c9847e 0x6740a442318c52 0x6761ba82928293) (w 0x71a00ac0010029 0x17e1f680dd00be 0xad402f84970c89 0x2d42708391008a)) (q (w 0x116202fc4d50432 0xfb41a185ef002a 0x541a0815c802b 0x5607183ed0432) (w 0x4c41c9801703a5 0x11140a9815d00d6 0x171c1a184750212 0x3a400a803300f6)))))) (q (q (q (q (q (w 0xfb402f852f01c6 0x2d402284e109aa 0x13427240158722 0x94014808a808b) (w 0xb6c0568192804b 0x7bc10040298652 0x1660a7805880bf 0x1292056c16301e5)) (q (w 0x7a05ac00500ce 0x1ab417685fb0ade 0x14ec2f481450796 0x7e19983d9069e) (w 0x10e004804300a1 0x14604880750b79 0xf84161805d0381 0x744061809c80bb))) (q (q (w 0x67c03183470106 0xe92031c2d7063e 0x7b203ac23b06ae 0xa5c2c881cd0d06) (w 0x2761d980b08107 0x30e0548463097d 0x31407f821f05a1 0x1384062c2c3086e)) (q (w 0x138421b804881c7 0x1da024c0e3053e 0x119c23984c3063a 0x37c1d980a908c2) (w 0x51c0968131055a 0x1bc0368549090e 0x32606481530d2a 0x8a408583730735)))) (q (q (q (w 0x2a423084730892 0x7f4243813101be 0x143c123813b00da 0x1bc06481530d2a) (w 0x126057804902a6 0x4c27380c509dd 0xd6c0d382fc818b 0x37c2d283b30196)) (q (w 0x121c0968131055a 0x1b40fe85490c7e 0x1a54276815900de 0x31427580af02a6) (w 0x1962024c4d70092 0x118421f803b0b7e 0x4c41d9811f0152 0x1bc036866f025a))) (q (q (w 0x12426e81e901aa 0x76c00f8136815f 0x1352062c0490872 0x4c26c80c5015e) (w 0x138421c8622815f 0x2bc0a5804903d2 0xd5425d818a818b 0x314270818d048a)) (q (w 0x12421c80af0296 0x30c03b40af8026 0x1524098814700ef 0x54c037806d0cde) (w 0xe440f480d50187 0x79a062c0af0092 0x18fc0378487034a 0x3140f480d500da))))) (q (q (q (q (w 0x2bc0a980490722 0x3260fb8486818b 0x314273806d0186 0x1241c880af02a6) (w 0x114a024c4d70026 0x4e40c340af81f2 0x92c15680df05c6 0x1524243806f0262)) (q (w 0x70c270806d02a6 0x12626b804903fe 0x124061c01309b1 0x4b408880cc8093) (w 0x12426b40c580b2 0x32e0c182e48093 0x5a406983d50421 0x2fc16d83d9038a))) (q (q (w 0x33605d83290352 0xca4071c0b309c1 0x142066c049019a 0x12c08a81ed0086) (w 0x59c0b486a506be 0x41407f80cf0cca 0x10e161843707ee 0x10c270820309b5)) (q (w 0x10e26a8049019a 0xc414f812101c5 0x3d41c4800d0012 0xb6c19481a90612) (w 0x2602480bb07be 0x5f4270843701d9 0xc9c00484fd02b2 0x4c02184e70a02)))) (q (q (q (w 0x964016800e8013 0x6d4027859d026a 0xcbc061829b0716 0x1d2004c0490012) (w 0x10b411084bb022e 0xf7c05d83090796 0x2421c832d06fa 0x5f409440098092)) (q (w 0x2600484d6805b 0x163c11b84bb05a5 0xb32021c4370242 0x17402a821b052e) (w 0xf84004829704a2 0x187a024c00900fe 0x48c007404b8742 0x16ec14a84ad037a))) (q (q (w 0x1382027c0bb07c2 0x6c2028c00900c2 0x137c0a984db00e6 0x3042dd802900a2) (w 0x1460048049052e 0x3c21581230609 0x16ec02783e50612 0x134c01483dd05b6)) (q (w 0xf8405d80510626 0x2402484a104a2 0x5b42d4805c8093 0x944024807f052e) (w 0x109a024c2c30012 0x7b2027c4210aca 0x5fc03b405186b2 0x17621d808280ab))))))) (q (q (q (q (q (q (w 0x18615e82c1020d 0x7a028c1bb00a1 0x102a03ac05d0876 0x1de1f68529024e) (w 0x19bc09880df00a9 0x1560a984870496 0xc241e881d50c91 0xdf405d8611036e)) (q (w 0xc02041c33707c6 0x36407040c181f2 0x68c01d81d08187 0x2f605e8510819b) (w 0x206313808103ad 0x33e14b84dd09c2 0x5bc0b983f50a3d 0x1b431f826904d6))) (q (q (w 0x185402881ea81b3 0x1461ec82db0652 0xaf41fc80910341 0xca402883e505e6) (w 0x5f426d83d905b6 0x138a028c4dd02ee 0x135c193805101b2 0x14626c80cf09c2)) (q (w 0xa5c201843d01c9 0xca4059409189b2 0x144c27d802d0a1a 0x61411184d6805b) (w 0x6e411a817102c2 0xfb41a181530072 0xb40288091064e 0x11ea016c0510122)))) (q (q (q (w 0x8f4114822b006a 0xd6193820502c6 0x1460d7808f0261 0x189c28580610599) (w 0x30c113805100ca 0xda419380db01ae 0x17d40984061852e 0xac17f408f882a)) (q (w 0x5bc291402b85fa 0xac1d983ab025a 0x2461b483270cf2 0x189c26b4035806a) (w 0x19403684e10167 0x1b426b4035806a 0x30c0308051019f 0xd61b48327006a))) (q (q (w 0x112c0d185b5013d 0x1b403580670112 0xc9c23c84890122 0x1362028c3690cf2) (w 0xd6271802d006a 0xfb41a180ad00a1 0xb6016803509c6 0xb6016804909b1)) (q (w 0x197408583950055 0x138a01ac3b3018a 0x5601681c3002a 0xe840cd822903a1) (w 0x1461938069032a 0xabc02881090955 0x16540bd86a707de 0xc9c034859b0676))))) (q (q (q (q (w 0x5ac1d0405182a6 0xcec07783470b5e 0x67c193806905ae 0x246081809e80c3) (w 0x54004804d09c1 0x45405540c3805a 0x34018825301a6 0x3d405f83890cae)) (q (w 0xa4194864d0c2a 0x2ec1ef82db07ba 0x3410384da801b 0xb413c81c309ba) (w 0xa606180150012 0x1374006805109b5 0x9e40e1802900ce 0x30c01680150012))) (q (q (w 0xecc18e83a0801b 0x7740968341024a 0x67c1938069090e 0x185c1d0401582a6) (w 0x5e400c856906d6 0x1a42cc84b30afe 0x24200cc19f064e 0x53c0254029810e)) (q (w 0x9341b5836d0c2e 0x15fc0bc8019076a 0x67c19380690966 0x1ac03080288033) (w 0xc9c0348019002a 0x34061802d033e 0x5614b8080801b 0x152006c00d09bd)))) (q (q (q (w 0x3dc29b401980da 0x3740fd858b08b2 0x67c18f81330ce6 0x174006402d80b2) (w 0x82c26d403189c2 0x7c025c43b09ae 0x138400681c30876 0x7b200fc4d90062)) (q (w 0x4641218625057a 0x136421d80bb041e 0x3426e84e10626 0x3f4270401f803e) (w 0x15a00fc01f0063 0x46c08f86090212 0x1460fd812d08ea 0x11d408484d1039d))) (q (q (w 0x12dc26d819902aa 0x9c41de83dd02ee 0x144032806704e6 0x2ec01c815f02c2) (w 0x13741288297065a 0x54c11a83ed0386 0x661f6801880a3 0xe4400c805109ad)) (q (w 0x169c01281ce80a3 0x47c1718109064a 0x4b409884750cea 0x5740fc823503f6) (w 0x1560a9852907da 0x7c006805109b1 0xcc290807680a3 0x1a040958085076a)))))) (q (q (q (q (q (w 0xe40b0805502b6 0x5740a9852903f2 0x1441c8801907da 0x138a028c01f001a) (w 0x138a02bc4d90092 0x45c110405180a2 0xc2414683cb0396 0x10e404b80bb0c9a)) (q (w 0xcb402883df06fa 0x7c201800d09ba 0x18a404e85be803f 0x424045807d0002) (w 0x135a028c463063e 0x52400ec4e1003a 0x2d4058814b0576 0x1440018005023e))) (q (q (w 0x11d4226846308da 0x7c18f800d08f2 0xe0c24a801c800b 0xeac1d683f10296) (w 0x58c213842302ea 0x3418f837701e2 0x13640a68005003e 0x7602e84e0800b)) (q (w 0x5dc27082f50095 0x3400e84d70c7e 0x54426c801f063e 0xa9c0464005800a) (w 0x4742e383f3027e 0x43c23e845d08e2 0x674117401d82ea 0x3340e7809f02f6)))) (q (q (q (w 0x122424d844b0346 0x3402e84d68097 0x1403684d909c2 0x14602c8054800b) (w 0x22400e804b0d01 0x54c00c80ad063e 0x76028806700d6 0xa5c138801b04e5)) (q (w 0x70c04c84d704a2 0x7406a84d900ca 0x1402880190806 0x15c0068391003e) (w 0x6604d84e0800b 0x6e18f8069005a 0x73c0e882b700bd 0x6c04280890b32))) (q (q (w 0x67c18f83910ce6 0x122401d809e8037 0x762308465087e 0xc042598027015d) (w 0x4bc1d983b50c62 0x9e0cf831f0152 0xecc31880af0601 0x5c098812f02ae)) (q (w 0xc7c000803d039e 0x32200bc059033e 0x74013802d82ae 0x67c02c8063002e) (w 0x64317831f00d2 0x6c18f80690722 0x84c060802e802f 0x12cc2bf83b1049a))))) (q (q (q (q (w 0x18bc0cf831f0b32 0xa40c884688033 0x5c035801900f6 0x1a40cf83910036) (w 0x7c0068005063e 0xe2c11b8214800b 0x195427e84e9065e 0x195402384e8801b)) (q (w 0x54272400d801a 0x6d405d830a802b 0x138426c8015065e 0x5c42db8130802f) (w 0x4341f8842502de 0x3ec0658497045a 0xdbc006801701b2 0x5200cc4dd06ce))) (q (q (w 0x14c27e40158942 0x138426b801509ce 0x78c10481008037 0xacc00d82a50572) (w 0x135c00a84d88037 0x5cc03c401589c2 0xa9424b82b10d16 0x6c00a80fb0196)) (q (w 0x12e400c804f0566 0x85c23c84a70962 0x137200ac4dd029a 0x5e00a806d002e) (w 0x135c313849f09cd 0x11e4225802109c2 0x19c00b83670cf2 0x54032806d00d6)))) (q (q (q (w 0x7cc17b401580ae 0x8940b1839b0d16 0x15c085855f06e2 0x85200ac005002a) (w 0xcbc1c58237008e 0x10200bc4ed0a02 0xcb414d81c90b0a 0x5e00b84d5036a)) (q (w 0x9141a983810aa9 0x5c26c40198876 0x5600a800509ba 0x4f200bc61509e9) (w 0x7b200dc1b50642 0x137c1c580eb0032 0x135400d84e10626 0x1364002801509ba))) (q (q (w 0x1426a40158062 0xac424284aa8033 0x10840fa8187054a 0x28c03c824b06ce) (w 0x4c400b800d075e 0x9e426e80a5025a 0x6d403f80cf02a2 0x1400a84dd0032)) (q (w 0x1362006c27900ae 0x138400680bd0016 0x139c0c084e48017 0x5600480b6801b) (w 0x1b401282310b3d 0x184c1ba81aa802f 0x441d980198056 0x1134001800100fa)))))))) (q (q (q (q (q (w 0x11c423584790922 0x5941804001829a 0x112c001c0250b7e 0x405883b3023e) (w 0x53423c844908c2 0x1c01f808a8003 0xecc08f80a30006 0x40a8812d0262)) (q (w 0x11e424880188003 0x2001c47108d6 0x194059400784f2 0x167a003c0070023) (w 0x1724012808b0046 0x9e40a680a50006 0x2c003801105ae 0x123c25a4007800a))) (q (q (w 0xbf410681410572 0x108c21383ab07e2 0xa008c37702c6 0xb5c00b8003814a) (w 0x1b4000c1fd0002 0x1413c8011000e 0xcd402d40078016 0x5340014017853a)) (q (w 0x65c15d400385ae 0x14e4235848d043a 0xc03281910a7a 0x3c010801709fa) (w 0xa7430d818f0082 0xe04d84e709e6 0xe001809b0021 0x4c03680110001)))) (q (q (q (w 0x1400580070006 0xe08981f08003 0x1e274807509d9 0xa6c26f843b03b1) (w 0xc6c18b8005000e 0xcc2003c00b0002 0x784006843b0006 0x1c01b84d9009a)) (q (w 0x2c00083170636 0x1142734001800a 0x13c403f84fa8007 0x10c28240078092) (w 0x54001804d053a 0x60402b4003800e 0x138400280010006 0x139c02484f08003))) (q (q (w 0x1e00484fa8007 0x17da005c08309bd 0x90426c400d866a 0x9fc03d81ac8023) (w 0x79415a824d0066 0x1b4037808e802b 0x124424e8015055e 0x198432283430682)) (q (w 0xfb411a85290b72 0xc842cd401782a6 0x39c13884db02ee 0x3426d4019853a) (w 0x4c419c833b0142 0x54c00c8065090e 0x5c26a8013000e 0x5e18d8232801b))))) (q (q (q (q (w 0x1940d880e709b5 0xd40964019853a 0x54c243814d005a 0x6426a401b8636) (w 0x8e400b80070036 0x360a9800d0636 0x136c01c815b037d 0x14a433081f907da)) (q (w 0x135c03280e702a6 0xaba00bc4d50026 0x85c24984b1002a 0x4c00b814d005a) (w 0x14a433081f9046a 0x2c271401582a6 0x168c26e400b89ba 0x1c4020800f09be))) (q (q (w 0x135414e800b00e6 0x3400a8013000e 0xca005c0050002 0x54c0998077010a) (w 0x34425240158026 0x19d40538459056a 0x2b40a6802d0262 0x14a433081f90266)) (q (w 0x56006801502a6 0x138c0c485a90a0d 0x5e26f8143053a 0x4c003806509aa) (w 0xacc20080928033 0x31c13f81ed0d5a 0x2e413681990366 0x3c04a860303be)))) (q (q (w 0x1c419b823f0082 0x5c14e818f09be 0x4c41da80a109aa 0x4c0038019025a) (w 0x34005801502a6 0x1352003c001000a 0x1c002800b8022 0x8d4047400d80da)) (q (w 0x121c125813105c6 0x2c0a9806f005a 0x40068005000e 0x2e03f84d88003) (w 0xc005800909c5 0x280070002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2430316 : (runProg 5 (evenMask 217) (s2430316,get4 s2430316 0) p2430316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h110 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u12 Z783 12) 16) 32)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u72 := (R (R (R Z3897 u8 8) u15 15) u79 79)
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u91 := (R (R (R Z3965 u15 15) u27 27) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u112 := (R (R (R Z3972 u15 15) u48 48) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u90 := (R u92 (R u91 (R u84 Z1422 84) 91) 92)
  have u124 := (R u92 (R u91 (R u84 Z1429 84) 91) 92)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have good : Claims4 f s2430316 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1938 101),(R u121 Z3150 121),(R u1 Z3 1)⟩,⟨(R u91 Z558 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3613,(R u91 Z558 91)⟩,⟨(R u85 Z1159 85),(R (R Z2618 u59 59) u179 179),Z4129,(R u85 Z1159 85)⟩,⟨Z1728,Z2839,Z1728,Z1728⟩⟩,⟨⟨Z88,(R u101 Z1995 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z88⟩,⟨Z883,(R u37 Z2278 37),Z3689,Z883⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u60 Z2658 60),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1774,Z2906,Z1774,Z1774⟩⟩,⟨⟨(R u84 Z177 84),(R u112 (R u72 Z2055 72) 112),Z3318,(R u84 Z177 84)⟩,⟨(R u91 Z982 91),(R u112 Z2413 112),Z3816,(R u91 Z982 91)⟩,⟨(R u85 Z1475 85),Z2767,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z1814 u97 97),(R u121 Z2934 121),(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨(R u65 Z434 65),Z2124,Z3488,(R u65 Z434 65)⟩,⟨(R u21 Z1085 21),Z2557,(R (R Z3979 u15 15) u79 79),(R u21 Z1085 21)⟩,⟨(R u32 Z1557 32),(R Z2802 u117 117),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z1870,(R u121 Z3037 121),Z1870,Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u37 Z1960 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z19 65)⟩,⟨(R u16 (R u12 Z576 12) 16),Z2214,Z3639,(R u16 (R u12 Z576 12) 16)⟩,⟨Z1182,Z2642,Z4144,Z1182⟩,⟨(R Z1737 u33 33),Z2849,(R Z1737 u33 33),(R Z1737 u33 33)⟩⟩,⟨⟨(R u1 Z103 1),Z2017,Z3246,(R u1 Z103 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R Z2325 u110 110),Z3742,(R (R Z906 u17 17) u20 20)⟩,⟨(R u26 Z1305 26),(R u84 Z2677 84),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z1785,Z2911,Z1785,Z1785⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R u57 Z2070 57),Z3323,(R u78 (R u72 Z284 72) 78)⟩,⟨(R u21 Z1044 21),(R u112 Z2478 112),Z3823,(R u21 Z1044 21)⟩,⟨Z1496,Z2771,Z1496,Z1496⟩,⟨Z1822,(R u121 Z2938 121),Z1822,Z1822⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3498,(R u26 Z469 26)⟩,⟨(R u85 Z1108 85),(R (R Z2565 u58 58) u178 178),Z4106,(R u85 Z1108 85)⟩,⟨(R u91 Z1597 91),Z2811,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z1889 101),(R u121 (R u91 Z3041 91) 121),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1971 37),(R Z3205 u110 110),(R u1 Z38 1)⟩,⟨(R u78 Z651 78),Z2220,Z3649,(R u78 Z651 78)⟩,⟨(R u84 (R u72 Z1214 72) 84),Z2646,Z4152,(R u84 (R u72 Z1214 72) 84)⟩,⟨Z1755,Z2859,Z1755,Z1755⟩⟩,⟨⟨(R u65 Z118 65),(R u112 Z2042 112),Z3260,(R u65 Z118 65)⟩,⟨Z936,(R (R Z2353 u14 14) u48 48),Z3749,Z936⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2685,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩,⟨Z1797,(R u57 Z2926 57),Z1797,Z1797⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u121 Z2093 121),Z3328,(R (R Z352 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),(R u112 (R (R Z2485 u80 80) u110 110) 112),Z3868,(R u85 Z1062 85)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2792,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R (R Z1843 u44 44) u164 164),(R u121 Z2942 121),(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨(R u78 Z492 78),(R Z2165 u110 110),Z3517,(R u78 Z492 78)⟩,⟨(R u21 Z1130 21),Z2590,Z4113,(R u21 Z1130 21)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z2815,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u37 Z1907 37),(R u57 Z3117 57),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1983 u167 167),(R Z3210 u110 110),(R u65 Z65 65)⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z2251,Z3665,(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u84 (R u72 Z1227 72) 84),Z2650,(R u84 (R u72 Z1227 72) 84),(R u84 (R u72 Z1227 72) 84)⟩,⟨Z1765,(R (R Z2881 u64 64) u184 184),Z1765,Z1765⟩⟩,⟨⟨Z141,Z2049,(R u112 Z3298 112),Z141⟩,⟨(R u91 (R u84 Z970 84) 91),(R (R Z2404 u15 15) u48 48),Z3757,(R u91 (R u84 Z970 84) 91)⟩,⟨(R u21 Z1449 21),Z2753,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1801,(R u121 Z2930 121),Z1801,Z1801⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R u121 Z2106 121),Z3428,(R (R u72 Z404 72) u80 80)⟩,⟨(R u21 Z1078 21),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3971 u15 15) u79 79),(R u21 Z1078 21)⟩,⟨(R u78 Z1536 78),Z2796,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z1865,(R u121 Z2977 121),Z1865,Z1865⟩⟩,⟨⟨(R u12 Z516 12),Z2170,Z3524,(R u12 Z516 12)⟩,⟨(R u21 Z1142 21),Z2594,Z4120,(R u21 Z1142 21)⟩,⟨Z1723,(R Z2829 u53 53),Z1723,Z1723⟩,⟨(R u37 Z1913 37),(R u121 Z3137 121),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1941 101),Z3158,(R u1 Z5 1)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3632,(R (R Z560 u76 76) u79 79)⟩,⟨(R u85 Z1168 85),(R (R Z2619 u59 59) u179 179),Z4131,(R u85 Z1168 85)⟩,⟨Z1729,Z2840,Z1729,Z1729⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1996 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z91 1)⟩,⟨(R u26 Z900 26),(R u37 Z2284 37),Z3690,(R u26 Z900 26)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2659,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1775,Z2907,Z1775,Z1775⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R u112 (R u72 Z2057 72) 112),Z3319,(R u84 (R u72 Z179 72) 84)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R u112 Z2414 112),Z3817,(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u85 Z1481 85),Z2768,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1818,(R u121 Z2935 121),Z1818,Z1818⟩⟩,⟨⟨(R u65 Z443 65),Z2135,Z3491,(R u65 Z443 65)⟩,⟨(R u85 Z1104 85),Z2560,(R (R Z3980 u15 15) u79 79),(R u85 Z1104 85)⟩,⟨(R u32 Z1562 32),(R Z2803 u117 117),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u37 Z1873 37),(R u121 (R u91 Z3038 91) 121),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u37 Z1961 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z21 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2217,Z3641,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1191 32),Z2643,Z4146,(R u32 Z1191 32)⟩,⟨Z1749,Z2850,Z1749,Z1749⟩⟩,⟨⟨(R u1 Z104 1),Z2023,Z3252,(R u1 Z104 1)⟩,⟨(R u84 Z922 84),Z2335,Z3745,(R u84 Z922 84)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2679,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩,⟨(R Z1787 u33 33),(R u57 Z2923 57),(R Z1787 u33 33),(R Z1787 u33 33)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R u57 Z2074 57),Z3325,(R u78 (R u72 Z287 72) 78)⟩,⟨(R u21 Z1046 21),(R u112 (R Z2482 u110 110) 112),Z3825,(R u21 Z1046 21)⟩,⟨Z1500,(R Z2776 u53 53),Z1500,Z1500⟩,⟨Z1825,(R u121 Z2939 121),Z1825,Z1825⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3500,(R u26 (R u12 Z473 12) 26)⟩,⟨(R u85 Z1109 85),(R (R Z2567 u58 58) u178 178),Z4107,(R u85 Z1109 85)⟩,⟨(R (R Z1603 u79 79) u96 96),Z2812,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u101 Z1891 101),Z3105,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1972 37),(R Z3207 u110 110),(R u1 Z39 1)⟩,⟨(R u78 Z654 78),Z2221,Z3651,(R u78 Z654 78)⟩,⟨(R u84 Z1215 84),Z2647,Z4153,(R u84 Z1215 84)⟩,⟨Z1758,Z2862,Z1758,Z1758⟩⟩,⟨⟨(R u65 Z125 65),(R u112 Z2045 112),Z3262,(R u65 Z125 65)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2382,Z3752,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R u84 Z2686 84),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨Z1798,(R u57 Z2927 57),Z1798,Z1798⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R u121 Z2096 121),Z3351,(R (R u72 Z400 72) u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u112 (R Z2486 u80 80) 112),Z3872,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z2793,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R (R Z1844 u44 44) u164 164),(R u121 Z2943 121),(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨(R u78 Z503 78),(R Z2166 u110 110),Z3519,(R u78 Z503 78)⟩,⟨(R u21 Z1131 21),Z2591,Z4114,(R u21 Z1131 21)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z2816,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u37 Z1908 37),(R u57 Z3118 57),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1985 101),Z3211,(R u65 Z68 65)⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u112 Z2254 112),Z3666,(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1235,(R u60 Z2652 60),Z1235,Z1235⟩,⟨Z1770,(R (R Z2884 u64 64) u184 184),Z1770,Z1770⟩⟩,⟨⟨(R u12 Z150 12),(R u112 Z2051 112),(R u112 Z3304 112),(R u12 Z150 12)⟩,⟨(R u91 (R u84 Z971 84) 91),(R (R Z2406 u15 15) u48 48),Z3773,(R u91 (R u84 Z971 84) 91)⟩,⟨(R u21 Z1455 21),Z2764,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z1808,(R u121 Z2931 121),Z1808,Z1808⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R u121 Z2109 121),Z3441,(R (R u72 Z405 72) u80 80)⟩,⟨(R u21 Z1080 21),(R u121 Z2516 121),(R (R Z3973 u15 15) u79 79),(R u21 Z1080 21)⟩,⟨(R u78 Z1546 78),Z2797,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z1867,(R u121 Z2978 121),Z1867,Z1867⟩⟩,⟨⟨(R u12 Z521 12),Z2181,Z3525,(R u12 Z521 12)⟩,⟨(R u21 Z1144 21),Z2613,Z4123,(R u21 Z1144 21)⟩,⟨Z1724,(R Z2830 u53 53),Z1724,Z1724⟩,⟨(R u101 Z1932 101),(R u121 Z3138 121),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1958,Z3168,(R u1 Z9 1)⟩,⟨(R u16 (R u12 Z566 12) 16),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3635,(R u16 (R u12 Z566 12) 16)⟩,⟨(R u85 Z1170 85),Z2632,Z4132,(R u85 Z1170 85)⟩,⟨Z1732,Z2841,Z1732,Z1732⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z2000 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u1 Z92 1)⟩,⟨(R u26 Z901 26),(R u37 Z2287 37),Z3694,(R u26 Z901 26)⟩,⟨(R u26 Z1293 26),(R u60 Z2661 60),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z1782,Z2909,Z1782,Z1782⟩⟩,⟨⟨(R u84 Z183 84),Z2064,Z3321,(R u84 Z183 84)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R u112 Z2416 112),Z3820,(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u85 Z1482 85),Z2769,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z1819,(R u121 Z2936 121),Z1819,Z1819⟩⟩,⟨⟨Z459,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3495,Z459⟩,⟨(R u85 Z1106 85),(R (R Z2562 u58 58) u178 178),Z4103,(R u85 Z1106 85)⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z2804 u117 117),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u37 Z1879 37),(R u121 Z3039 121),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1969 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z25 65)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2218,Z3644,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u32 Z1197 32),Z2644,Z4147,(R u32 Z1197 32)⟩,⟨Z1752,(R Z2855 u117 117),Z1752,Z1752⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z2033 u8 8) u48 48),Z3258,(R u65 Z116 65)⟩,⟨(R u84 Z925 84),Z2346,Z3746,(R u84 Z925 84)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u84 Z2680 84),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩,⟨(R Z1788 u33 33),(R u57 Z2924 57),(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R u57 Z2076 57),Z3326,(R u78 (R u72 Z288 72) 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3854,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z2778 u53 53),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R (R Z1839 u44 44) u164 164),(R u121 Z2940 121),(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z2152,Z3501,(R u26 (R u12 Z475 12) 26)⟩,⟨(R u85 Z1111 85),Z2588,Z4110,(R u85 Z1111 85)⟩,⟨(R u32 Z1608 32),Z2813,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3106 57),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1973 37),(R Z3208 u110 110),(R u1 Z43 1)⟩,⟨(R (R Z670 u69 69) u79 79),Z2222,Z3661,(R (R Z670 u69 69) u79 79)⟩,⟨(R u84 (R u72 Z1220 72) 84),Z2648,Z4164,(R u84 (R u72 Z1220 72) 84)⟩,⟨(R Z1760 u97 97),Z2863,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u65 Z128 65),(R u112 (R u72 Z2046 72) 112),Z3292,(R u65 Z128 65)⟩,⟨(R (R (R Z960 u17 17) u20 20) u27 27),Z2394,Z3753,(R (R (R Z960 u17 17) u20 20) u27 27)⟩,⟨(R u92 (R u91 Z1376 91) 92),(R u84 Z2689 84),(R u92 (R u91 Z1376 91) 92),(R u92 (R u91 Z1376 91) 92)⟩,⟨Z1799,(R u57 Z2928 57),Z1799,Z1799⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R u121 Z2100 121),Z3385,(R (R u72 Z401 72) u80 80)⟩,⟨Z1076,(R u112 (R (R Z2487 u80 80) u110 110) 112),(R (R Z3969 u15 15) u79 79),Z1076⟩,⟨(R u32 Z1515 32),Z2794,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z1846,(R u121 Z2944 121),Z1846,Z1846⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z2168 u110 110),Z3521,(R (R Z509 u76 76) u90 90)⟩,⟨(R u21 Z1133 21),Z2592,Z4116,(R u21 Z1133 21)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2823,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩,⟨(R u37 Z1910 37),(R Z3129 u53 53),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1986 101),Z3227,(R u65 Z70 65)⟩,⟨(R (R u78 Z722 78) u110 110),(R u112 Z2260 112),Z3668,(R (R u78 Z722 78) u110 110)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2653,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1771,(R (R Z2885 u64 64) u184 184),Z1771,Z1771⟩⟩,⟨⟨(R u12 Z156 12),(R u112 (R u72 Z2052 72) 112),(R (R Z3312 u96 96) u124 124),(R u12 Z156 12)⟩,⟨(R u84 Z972 84),(R u112 Z2409 112),Z3810,(R u84 Z972 84)⟩,⟨(R u21 Z1456 21),Z2765,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z1811,(R u121 Z2932 121),Z1811,Z1811⟩⟩,⟨⟨(R u1 Z420 1),(R Z2112 u97 97),Z3443,(R u1 Z420 1)⟩,⟨(R u21 Z1081 21),Z2541,(R (R Z3974 u15 15) u79 79),(R u21 Z1081 21)⟩,⟨(R (R Z1548 u90 90) u96 96),Z2798,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z1868,(R u121 Z2980 121),Z1868,Z1868⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z2188,Z3546,(R (R Z538 u15 15) u27 27)⟩,⟨(R Z1154 u151 151),(R (R Z2615 u59 59) u179 179),Z4125,(R Z1154 u151 151)⟩,⟨Z1726,Z2837,Z1726,Z1726⟩,⟨(R u101 Z1934 101),(R u121 Z3143 121),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1959 37),Z3178,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z567 12),Z2211,Z3637,(R u12 Z567 12)⟩,⟨(R u85 Z1171 85),Z2641,Z4141,(R u85 Z1171 85)⟩,⟨(R Z1735 u33 33),Z2842,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨(R u1 Z102 1),Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z102 1)⟩,⟨(R u26 Z903 26),(R u37 Z2291 37),Z3696,(R u26 Z903 26)⟩,⟨(R u26 Z1296 26),(R u60 Z2664 60),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z1784,Z2910,Z1784,Z1784⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R u57 Z2067 57),Z3322,(R u84 (R u72 Z186 72) 84)⟩,⟨(R u84 Z1038 84),(R Z2434 u79 79),Z3821,(R u84 Z1038 84)⟩,⟨(R u85 Z1487 85),Z2770,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z1821,(R u121 Z2937 121),Z1821,Z1821⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3496,(R u26 (R u12 Z462 12) 26)⟩,⟨(R u85 Z1107 85),(R (R Z2563 u58 58) u178 178),Z4104,(R u85 Z1107 85)⟩,⟨(R u91 Z1592 91),Z2806,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 (R u91 Z3040 91) 121),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1970 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2219,Z3645,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1205 u8 8) u20 20),Z2645,Z4150,(R (R Z1205 u8 8) u20 20)⟩,⟨Z1753,(R Z2856 u117 117),Z1753,Z1753⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z2035 u8 8) u48 48),Z3259,(R u65 Z117 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R (R Z2351 u14 14) u48 48),Z3747,(R (R Z934 u81 81) u90 90)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u84 Z2683 84),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z1796,(R u57 Z2925 57),Z1796,Z1796⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u15 15),(R u57 Z2080 57),Z3327,(R (R (R Z322 u5 5) u8 8) u15 15)⟩,⟨(R u85 Z1060 85),(R u112 (R (R Z2484 u80 80) u110 110) 112),Z3866,(R u85 Z1060 85)⟩,⟨(R u26 Z1507 26),Z2790,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z1842 u44 44) u164 164),(R u121 Z2941 121),(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩⟩,⟨⟨(R u26 Z479 26),(R Z2164 u110 110),Z3505,(R u26 Z479 26)⟩,⟨(R u85 Z1112 85),Z2589,Z4112,(R u85 Z1112 85)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z2814,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u37 Z1906 37),(R u57 Z3111 57),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1974 37),(R Z3209 u110 110),(R u1 Z45 1)⟩,⟨(R u78 Z702 78),(R u112 Z2250 112),Z3663,(R u78 Z702 78)⟩,⟨(R u84 Z1221 84),(R u60 Z2649 60),Z4167,(R u84 Z1221 84)⟩,⟨(R Z1761 u97 97),(R (R Z2880 u64 64) u184 184),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u65 Z129 65),(R u112 Z2048 112),(R u112 Z3293 112),(R u65 Z129 65)⟩,⟨(R u84 Z969 84),Z2399,Z3756,(R u84 Z969 84)⟩,⟨(R u91 Z1393 91),(R u84 Z2692 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z1800,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1800,Z1800⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u121 Z2102 121),Z3427,(R (R u72 Z403 72) u80 80)⟩,⟨(R u21 Z1077 21),(R u57 Z2490 57),(R (R Z3970 u15 15) u79 79),(R u21 Z1077 21)⟩,⟨(R u26 Z1518 26),Z2795,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z1849,(R u121 Z2945 121),Z1849,Z1849⟩⟩,⟨⟨Z512,(R Z2169 u110 110),Z3522,Z512⟩,⟨(R u21 Z1140 21),Z2593,Z4117,(R u21 Z1140 21)⟩,⟨Z1712,Z2824,Z1712,Z1712⟩,⟨(R u37 Z1911 37),(R u121 Z3132 121),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1987 101),Z3231,(R u65 Z71 65)⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R (R Z2273 u76 76) u124 124),Z3670,(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u60 Z2655 60),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z1773,Z2895,Z1773,Z1773⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R u112 Z2054 112),Z3317,(R (R Z164 u8 8) u20 20)⟩,⟨(R u91 Z980 91),(R u112 Z2411 112),Z3813,(R u91 Z980 91)⟩,⟨(R Z1470 u157 157),Z2766,(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R Z1813 u97 97),(R u121 Z2933 121),(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨(R Z429 u137 137),Z2117,Z3447,(R Z429 u137 137)⟩,⟨(R u21 Z1083 21),Z2551,(R (R Z3977 u15 15) u79 79),(R u21 Z1083 21)⟩,⟨Z1553,Z2799,Z1553,Z1553⟩,⟨Z1869,(R u121 Z3036 121),Z1869,Z1869⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3610,(R u91 Z554 91)⟩,⟨(R u85 Z1157 85),(R (R Z2616 u59 59) u179 179),Z4126,(R u85 Z1157 85)⟩,⟨Z1727,Z2838,Z1727,Z1727⟩,⟨(R u101 Z1937 101),(R u121 Z3144 121),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2430316 ok2430316)
