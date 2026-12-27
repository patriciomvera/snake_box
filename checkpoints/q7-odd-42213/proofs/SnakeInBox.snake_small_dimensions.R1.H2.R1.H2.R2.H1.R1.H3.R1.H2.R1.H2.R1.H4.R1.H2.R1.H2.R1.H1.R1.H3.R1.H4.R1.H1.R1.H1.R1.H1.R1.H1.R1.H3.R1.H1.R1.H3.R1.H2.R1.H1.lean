import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 125908377247941) (lf 15638257893)) (node (node (lf 110511187370117) (lf 86871619387416) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 5436448837) (lf 2072805)) (node (node (lf 7822230218758660702340) (lf 100066832859176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 188022327394326) (lf 3490067)) (node (node (lf 120407194837147) (lf 1597547) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 69825364418591) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 127007486189767) (lf 15638012073)) (node (node (lf 112711552868493) (lf 138548666662936) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 1695823) (lf 114248139091603012690067514)) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036711958) (lf 119311441666201) (lf 3375389)) (node (node (lf 10478164998020239958028) (lf 13422805064) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 96114251522628260181950494) (lf 14899937488) (lf 3342661))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 12101424440460528091144) (lf 15906676941)) (node (node (lf 927837190414786694) (lf 138548935098396) (lf 927837190414786694) (lf 927837190414786694)) (lf 91277957943850287122137102) (lf 16040714383) (lf 8523735135)) (node (node (lf 118208171532423) (lf 116560447045686) (lf 118208171532423) (lf 118208171532423)) (lf 8254873627) (lf 8255135771) (lf 3211559)) (node (node (lf 105014032031895) (lf 126459138850916) (lf 105014032031895) (lf 105014032031895)) (lf 4362575905) (lf 1062977070777794724) (lf 3178833))) (node (node (node (lf 40133852209157) (lf 92368640737296) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289417) (lf 647245) (lf 15906513073)) (node (node (lf 1234013787435221011) (lf 138549069316126) (lf 1234013787435221011) (lf 1234013787435221011)) (lf 26941055115281) (lf 14027399313) (lf 3318163)) (node (node (lf 153933775577096) (lf 12885778496) (lf 153933775577096) (lf 153933775577096)) (lf 68723570745373) (lf 14832853149) (lf 3326251)) (node (node (lf 35736342732825) (lf 1925246) (lf 35736342732825) (lf 35736342732825)) (lf 1613893) (lf 130857454854310) (lf 3244381)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 1630279) (lf 15638257865)) (node (node (lf 110512261243017) (lf 100065759117336) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 7315497029) (lf 1876149)) (node (node (lf 30238247673875) (lf 109962437656616) (lf 30238247673875) (lf 30238247673875)) (lf 92484965266054652776169490) (lf 119311441649815) (lf 3277079)) (node (node (lf 120409073868947) (lf 16912449603) (lf 120409073868947) (lf 120409073868947)) (lf 35738356211743) (lf 14967038159) (lf 3162431))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 127008023109831) (lf 893035)) (node (node (lf 1171471) (lf 98966515908636) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 6375989319) (lf 68727732019293)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 14564368537) (lf 3522845)) (node (node (lf 990895282651873428) (lf 14227955796) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115691372703) (lf 1876069) (lf 3293511))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 12101532530700077006856) (lf 15906480301)) (node (node (lf 44533509398541) (lf 100066161770526) (lf 44533509398541) (lf 44533509398541)) (lf 12819226791) (lf 1513254010252525584) (lf 14093884496544365527102)) (node (node (lf 7895918115861830975622) (lf 12214689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325083) (lf 14967070875) (lf 3326247)) (node (node (lf 855771350710796430) (lf 138553766936676) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115624304816) (lf 61029808365639) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 9664225296) (lf 40134926016521) (lf 40134926016521)) (lf 1044928033423917192) (lf 12175328519692063703106) (lf 1071986469257216176)) (node (node (lf 86321931657363) (lf 12214255651) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 186923151433796) (lf 3514795)) (node (node (lf 118757524684948) (lf 12885934144) (lf 118757524684948) (lf 118757524684948)) (lf 139101174472891) (lf 16980353237) (lf 3309875)) (node (lf 10625612834976808763408) (lf 46734143692805) (lf 1908841) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 47833655336967) (lf 128108608430249)) (node (node (lf 15944059559941) (lf 109961363914776) (lf 15944059559941) (lf 15944059559941)) (lf 4094009381) (lf 14832771277) (lf 16712016089)) (node (node (lf 47830836387863) (lf 126455112319016) (lf 47830836387863) (lf 47830836387863)) (lf 169328347856932) (lf 118761685827734) (lf 3424537)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 1004422578034032798) (lf 3440961))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 8486430125394151096454) (lf 1941739)) (node (node (lf 43433863536647) (lf 109961632350236) (lf 43433863536647) (lf 43433863536647)) (lf 3288719399) (lf 14027448519) (lf 8389500989)) (node (node (lf 100615985504407) (lf 15772057652) (lf 100615985504407) (lf 100615985504407)) (lf 12282282134) (lf 16711884953) (lf 3211553)) (node (node (lf 52229017165847) (lf 14228111444) (lf 52229017165847) (lf 52229017165847)) (lf 864796144299262110) (lf 55531981545509) (lf 3457353))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 57727112224777) (lf 128107668906183) (lf 69826438291503)) (node (node (lf 82209907429036952849072136) (lf 109961766567966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040583343) (lf 14027448465) (lf 8389599297)) (node (node (lf 7896026205551422750854) (lf 12214845494) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064504349) (lf 51133398294557) (lf 3457321)) (node (node (lf 999903581552427150) (lf 136354877866086) (lf 999903581552427150) (lf 999903581552427150)) (lf 12953567408) (lf 13208364209916567371846) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 117657408552976) (lf 84122371432583) (lf 84122371432583)) (lf 483373) (lf 1925325) (lf 1007715)) (node (node (lf 86321931657349) (lf 14227767331) (lf 86321931657349) (lf 86321931657349)) (lf 11879686313) (lf 186923151433796) (lf 3326217)) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (lf 139101174472885) (lf 16980353181) (lf 3473717)) (node (lf 811043) (lf 97926681079912863791333380) (lf 66527500755017) (lf 3162467)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 1026915284316102788) (lf 56630687883271) (lf 136904835899593)) (node (node (lf 9887797121271134789636) (lf 126454038577176) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315365933) (lf 15906611405) (lf 8389615675)) (node (node (lf 30238650327059) (lf 138549740404776) (lf 30238650327059) (lf 30238650327059)) (lf 103366241058964) (lf 14564384969) (lf 3244315)) (node (node (lf 51131384602653) (lf 13422649416) (lf 51131384602653) (lf 51131384602653)) (lf 69823216672799) (lf 122060556402896) (lf 3178821))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 40136939708425) (lf 68726792429613)) (node (node (lf 96217938911367) (lf 126454307012636) (lf 96217938911367) (lf 96217938911367)) (lf 3154436111) (lf 16040714439) (lf 16980353213)) (node (node (lf 118209782161559) (lf 105565330604086) (lf 118209782161559) (lf 118209782161559)) (lf 4094124083) (lf 6376104027) (lf 3227941)) (node (node (lf 86441664369572614550798358) (lf 15772336214) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592317) (lf 13134568226422340206628) (lf 3244363))) (node (node (node (lf 40133852209159) (lf 3539327) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 16040911023)) (node (node (lf 936845489248256140) (lf 126454441230366) (lf 936845489248256140) (lf 936845489248256140)) (lf 35737416622121) (lf 1712333) (lf 3227907)) (node (node (lf 1261025489527685128) (lf 116561118134336) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723839311925) (lf 68725718556701) (lf 3195179)) (node (node (lf 18144022437905) (lf 16644923512) (lf 18144022437905) (lf 18144022437905)) (lf 581699) (lf 131407277777063) (lf 3539287))) (node (node (node (lf 110512261111943) (lf 136349106503696) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 1794243) (lf 2072825)) (node (node (lf 117108257235077) (lf 16643981347) (lf 117108257235077) (lf 117108257235077)) (lf 12953460905) (lf 1761367) (lf 3457297)) (node (node (lf 10404369013426501156891) (lf 15302418532) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905971869) (lf 69825364451415) (lf 3408183)) (node (lf 29139809902597) (lf 112713432342661) (lf 66527500738601) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (lf 88255274378863047984037892) (lf 7822338331541218279556) (lf 128108608659657)) (node (node (lf 110512261111941) (lf 10200834072) (lf 110512261111941) (lf 110512261111941)) (lf 1925295) (lf 6241787981) (lf 2072789)) (node (node (lf 7822230220957683957892) (lf 105564391079976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 1540282755446259734) (lf 3522835)) (node (node (lf 120409073885339) (lf 1925315) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244511) (lf 12913288357382577569822) (lf 3178813))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 30239321546759) (lf 127008023060679) (lf 136904835670185)) (node (node (lf 112710479093893) (lf 10201579544) (lf 112710479093893) (lf 112710479093893)) (lf 12684992677) (lf 5436465223) (lf 2072701)) (node (node (lf 47832446984199) (lf 13087703092) (lf 47832446984199) (lf 47832446984199)) (lf 1396146124410372118) (lf 136903762043033) (lf 3391773)) (node (node (lf 121506572230805) (lf 117661971955796) (lf 121506572230805) (lf 121506572230805)) (lf 106115691405495) (lf 14765719760) (lf 3162439))) (node (node (node (lf 10134560903) (lf 3277179) (lf 10134560903) (lf 10134560903)) (lf 819750800968704134) (lf 99135754491495030974873608) (lf 15906676909)) (node (node (lf 927837191354310790) (lf 10470015004) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 8781650092566125265038) (lf 8523735103)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665754) (lf 12765696389844770185242) (lf 3227943)) (node (node (lf 122606218076311) (lf 15301697636) (lf 122606218076311) (lf 122606218076311)) (lf 4362477601) (lf 1892455) (lf 3293521))) (node (node (node (lf 40134925950981) (lf 98965710602256) (lf 40134925950981) (lf 40134925950981)) (lf 792726454291169416) (lf 745551) (lf 15638077617)) (node (node (lf 10134659219) (lf 10604232734) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 14027399313) (lf 3326211)) (node (node (lf 84122774184073) (lf 15772155968) (lf 84122774184073) (lf 84122774184073)) (lf 95509714830349899919622172) (lf 121510733455517) (lf 3457327)) (node (node (lf 35736342732817) (lf 138555109113976) (lf 35736342732817) (lf 35736342732817)) (lf 46734412161093) (lf 1071984270166769830) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 47834058006599) (lf 15638257833)) (node (node (lf 6198790635083801870468) (lf 105563317338136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 7315628109) (lf 1745077)) (node (node (lf 47830433718291) (lf 116559507521576) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 122060287959238) (lf 3293463)) (node (node (lf 981871590655615122) (lf 16913031292) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956087) (lf 14967038111) (lf 3211583))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (lf 56628540137479) (lf 118211393151111) (lf 909419)) (node (node (lf 17043571204103) (lf 100066027552796) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 7449731143) (lf 68727732019261)) (node (node (lf 100615582834835) (lf 125356405981236) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 119311307448473) (lf 3440927)) (node (node (lf 990895282651873420) (lf 15772319828) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115691307167) (lf 57731139264549) (lf 3342663))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 22542605918217) (lf 119310502125765) (lf 9298226494919463764140)) (node (node (lf 44533509529617) (lf 105563719991326) (lf 44533509529617) (lf 44533509529617)) (lf 11745419407) (lf 14027448521) (lf 8523849849)) (node (node (lf 7896026205551489900690) (lf 15772074038) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 104466222637210) (lf 122060556427418) (lf 3375401)) (node (node (lf 999886538786652302) (lf 15301853284) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115624304816) (lf 61029808365607) (lf 3473749))) (node (node (node (lf 40134926082057) (lf 13087408144) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957384) (lf 1695949) (lf 130857723101360)) (node (node (lf 99516071190675) (lf 12885426211) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783057) (lf 186923151433796) (lf 3547567)) (node (node (lf 972861642219094152) (lf 13422362691) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100906021021) (lf 14832803997) (lf 3375413)) (node (lf 303139) (lf 55530236715013) (lf 66527500755045) (lf 3277151)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (lf 125906229436549) (lf 56629748359175) (lf 16712016101)) (node (node (lf 24740957921293) (lf 116558433779736) (lf 24740957921293) (lf 24740957921293)) (lf 3020201997) (lf 15906513101) (lf 16712007896)) (node (node (lf 30238247673863) (lf 11275165736) (lf 30238247673863) (lf 30238247673863)) (lf 1387141674136125476) (lf 122060220711062) (lf 3473689)) (node (node (lf 51129505521691) (lf 117661166649416) (lf 51129505521691) (lf 51129505521691)) (lf 69823216705591) (lf 14967087313) (lf 3506497))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (lf 100617059377319) (lf 8486466157489704943750) (lf 1958123)) (node (node (lf 9961593105863934074886) (lf 116558702215196) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228259887) (lf 14966989007) (lf 8389369917)) (node (node (lf 118208171548823) (lf 136351522422836) (lf 118208171548823) (lf 118208171548823)) (lf 104465886920854) (lf 136903761928345) (lf 3244321)) (node (node (lf 52231030448159) (lf 125358687682646) (lf 52231030448159) (lf 52231030448159)) (lf 860289795624386718) (lf 57731139018789) (lf 3490121))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929636) (lf 128106595147913) (lf 13503516619794991923246)) (node (node (lf 792713258540826760) (lf 116558836432926) (lf 792713258540826760) (lf 792713258540826760)) (lf 16040452239) (lf 14027448465) (lf 3162371)) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 68725718605853) (lf 3506473)) (node (node (lf 18144022470681) (lf 138553901154406) (lf 18144022470681) (lf 18144022470681)) (lf 12953551024) (lf 13208364209916567371814) (lf 3408215))) (node (node (node (lf 110510650499207) (lf 125353990062096) (lf 110510650499207) (lf 110510650499207)) (lf 483375) (lf 1695939) (lf 1007667)) (node (node (lf 99516339658901) (lf 14362001443) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 186923151433796) (lf 3178765)) (node (node (lf 17044376608787) (lf 14362001475) (lf 17044376608787) (lf 17044376608787)) (lf 106115557073053) (lf 139103053652125) (lf 3506485)) (node (lf 1351717) (lf 97926681115943859833552900) (lf 66527500754985) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (lf 1026919682631049348) (lf 98531217785703672605851654) (lf 128108474212521)) (node (node (lf 95117487743109) (lf 10201423896) (lf 95117487743109) (lf 95117487743109)) (lf 7315234829) (lf 14832738445) (lf 8523833435)) (node (node (lf 47830836371475) (lf 11275321384) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 16711885015) (lf 3277083)) (node (node (lf 10478020867438799962124) (lf 15772221512) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 69823216607263) (lf 122060556402896) (lf 3227973))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 57729259986953) (lf 13429720636300764741676)) (node (node (lf 113810124955783) (lf 10469859356) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 13893165199) (lf 139104060407996)) (node (node (lf 100615985488019) (lf 12214362166) (lf 100615985488019) (lf 100615985488019)) (lf 8254890043) (lf 8255152219) (lf 3309861)) (node (node (lf 86441664369572614550798350) (lf 136353804124246) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4362592289) (lf 13134550210374361710628) (lf 3260747))) (node (node (node (lf 40134925950983) (lf 83572547584016) (lf 40134925950983) (lf 40134925950983)) (lf 128104984289447) (lf 8560226109437932765320) (lf 16040714415)) (node (node (lf 936845489248256136) (lf 10604077086) (lf 936845489248256136) (lf 936845489248256136)) (lf 26941189333009) (lf 14027432081) (lf 3252619)) (node (node (lf 153933775577110) (lf 117660629778496) (lf 153933775577110) (lf 153933775577110)) (lf 33538661785629) (lf 12839492372788972978204) (lf 3244331)) (node (node (lf 35736342749209) (lf 16912449643) (lf 35736342749209) (lf 35736342749209)) (lf 811075) (lf 128108608413863) (lf 3359067))) (node (node (node (lf 84122371432581) (lf 138548129792016) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 1925339) (lf 2040037)) (node (node (lf 117110136316053) (lf 16912449571) (lf 117110136316053) (lf 117110136316053)) (lf 11879653521) (lf 52232641372183) (lf 3522833)) (node (node (lf 10404369013426366930962) (lf 15435874371) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905906333) (lf 52232909938719) (lf 3473719)) (node (lf 55528894308389) (lf 125908377215173) (lf 57731139051561) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (lf 88255274414894044026257412) (lf 8412634141899923931268) (lf 128108608659625)) (node (node (lf 110511187435657) (lf 92369177608216) (lf 110511187435657) (lf 110511187435657)) (lf 1925307) (lf 7315529805) (lf 2072757)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 1540282755446259734) (lf 3211543)) (node (node (lf 102815008776339) (lf 16643981379) (lf 102815008776339) (lf 102815008776339)) (lf 69823350956091) (lf 14967070935) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 118210990497927) (lf 9150634525732254580904)) (node (node (lf 918828891648401540) (lf 86871887822876) (lf 918828891648401540) (lf 918828891648401540)) (lf 11611185293) (lf 6376005711) (lf 8389615709)) (node (node (lf 84022336846697872777953286) (lf 109963242962996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396149973036613654) (lf 14564368585) (lf 3440925)) (node (node (lf 121508719730843) (lf 125358553464916) (lf 121508719730843) (lf 121508719730843)) (lf 106115691405471) (lf 6913040483) (lf 3211591))) (node (node (node (lf 11208302727) (lf 3342715) (lf 11208302727) (lf 11208302727)) (lf 1035923583082487942) (lf 12101532526851584983048) (lf 16980484301)) (node (node (lf 1187857) (lf 92369580261406) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1712209) (lf 8523604031)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 14967087323) (lf 3260711)) (node (node (lf 122608365592731) (lf 15772450916) (lf 122608365592731) (lf 122608365592731)) (lf 11806208975238779502624) (lf 61029942616163) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 100065222246416) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957412) (lf 876623) (lf 130857723298000)) (node (node (lf 10403094675) (lf 11274616867) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681342992) (lf 1712273) (lf 3350935)) (node (node (lf 84122707067016) (lf 136352327729216) (lf 84122707067016) (lf 84122707067016)) (lf 106115557187765) (lf 139103053766813) (lf 3178801)) (node (node (lf 35736342700049) (lf 16644030584) (lf 35736342700049) (lf 35736342700049)) (lf 55530505183301) (lf 127558852591782) (lf 3293533)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094042157) (lf 7315496973) (lf 2039929)) (node (node (lf 17044108140551) (lf 117659019165736) (lf 17044108140551) (lf 17044108140551)) (lf 1387141674136125476) (lf 999917878962077846) (lf 3375385)) (node (node (lf 981886983818403986) (lf 1032259) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956079) (lf 14966972575) (lf 3277119))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 127008023044231) (lf 876643)) (node (node (lf 25840603766799) (lf 105563585773596) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 5302181903) (lf 68727731888189)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 12752183462) (lf 16711885001) (lf 3490079)) (node (node (lf 990895282651824268) (lf 136353669906516) (lf 990895282651824268) (lf 990895282651824268)) (lf 105015911309471) (lf 59930162520133) (lf 3375433))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 57727112241189) (lf 119311039013063) (lf 1957999)) (node (node (lf 82209907356971112272592904) (lf 10603749406) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 16040452263) (lf 14027448521) (lf 8523849793)) (node (node (lf 7896026202252887867526) (lf 136351656640566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1548349) (lf 1810525) (lf 3408169)) (node (node (lf 999903581552459926) (lf 15435915366) (lf 999903581552459926) (lf 999903581552459926)) (lf 12953567420) (lf 56631493189671) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 109960827043856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915941000) (lf 1679555) (lf 130857454665904)) (node (node (lf 117108257235091) (lf 1597475) (lf 117108257235091) (lf 117108257235091)) (lf 12953460911) (lf 22817767509) (lf 3383707)) (node (node (lf 118757524684936) (lf 13423370312) (lf 118757524684936) (lf 118757524684936)) (lf 106115557138605) (lf 16980353229) (lf 3391797)) (node (lf 319523) (lf 55531042086981) (lf 57731273498697) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 810742502202318980) (lf 56630687948871) (lf 15638241481)) (node (node (lf 42333143965709) (lf 117657945423896) (lf 42333143965709) (lf 42333143965709)) (lf 7315234853) (lf 14832738501) (lf 8523849851)) (node (node (lf 47830433718279) (lf 15771959336) (lf 47830433718279) (lf 47830433718279)) (lf 169328817643556) (lf 14564384981) (lf 3490073)) (node (node (lf 51129237069837) (lf 125357748158536) (lf 51129237069837) (lf 51129237069837)) (lf 34638307647519) (lf 14967054545) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 1646665) (lf 1941613)) (node (node (lf 96217938927759) (lf 117658213859356) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 14027448463) (lf 68726792364093)) (node (node (lf 100615582834823) (lf 138550545711156) (lf 100615582834823) (lf 100615582834823)) (lf 1531963) (lf 9150562459341049888920) (lf 3178789)) (node (node (lf 17044242358287) (lf 126458199326806) (lf 17044242358287) (lf 17044242358287)) (lf 1581121) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 114912455598217) (lf 13503584176538449985582)) (node (node (lf 936828446616682632) (lf 117658348077086) (lf 936828446616682632) (lf 936828446616682632)) (lf 8781505959783715618958) (lf 14027432137) (lf 3187075)) (node (node (lf 18143619768329) (lf 13087801408) (lf 18143619768329) (lf 18143619768329)) (lf 35738221977645) (lf 68725718556749) (lf 3522857)) (node (node (lf 18144022470673) (lf 15436071014) (lf 18144022470673) (lf 18144022470673)) (lf 1597507) (lf 13208337187768711561254) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 9664552976) (lf 92919001325703) (lf 92919001325703)) (lf 876591) (lf 1794255) (lf 811059)) (node (node (lf 117108525703317) (lf 15301640227) (lf 117108525703317) (lf 117108525703317)) (lf 12953460909) (lf 121510330671253) (lf 3244301)) (node (node (lf 32437673631771) (lf 14362894422) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472877) (lf 9298154428528259072156) (lf 3522869)) (node (lf 29140078370853) (lf 117111747322053) (lf 57731273269289) (lf 3309923)))) (node (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (lf 1368103) (lf 98531217821735768159698950) (lf 16712016073)) (node (node (lf 95118293082253) (lf 15771828248) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 15906480269) (lf 8523833403)) (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 14564384921) (lf 3293467)) (node (node (lf 10478164982626875817996) (lf 136352864600136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 96111964126363120197550110) (lf 14899970264) (lf 3260741))) (node (node (node (lf 4765048839) (lf 3162491) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 57729259970569) (lf 13429788191944845393964)) (node (node (lf 113811198828687) (lf 15771861020) (lf 113811198828687) (lf 113811198828687)) (lf 7449600047) (lf 16040845519) (lf 8523833439)) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 6241869851) (lf 3326245)) (node (node (lf 86441664369572614550765582) (lf 138552827412566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221944865) (lf 13134568226422339960868) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 85771570872336) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402121) (lf 8560262142083443769480) (lf 1076488969238724782)) (node (node (lf 936845489248239752) (lf 15771877406) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737416622097) (lf 14027432081) (lf 3260675)) (node (node (lf 153933305790472) (lf 125357211287616) (lf 153933305790472) (lf 153933305790472)) (lf 68723570810925) (lf 14832853205) (lf 3260715)) (node (node (lf 35736342749201) (lf 16913358972) (lf 35736342749201) (lf 35736342749201)) (lf 1614019) (lf 131407143297191) (lf 3178845))) (node (node (node (lf 110510650499205) (lf 9664708624) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 1053962173398220994) (lf 2040021)) (node (node (lf 99516339626117) (lf 1032227) (lf 99516339626117) (lf 99516339626117)) (lf 12953460881) (lf 188022797295686) (lf 3358995)) (node (node (lf 10404369013426501148690) (lf 15436636262) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7084401006900703232156) (lf 69825364418639) (lf 3506487)) (node (lf 55528088969221) (lf 117111478853765) (lf 66527500509225) (lf 3424613))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (lf 99517413531813) (lf 8412670172895966150788) (lf 16712016103)) (node (node (lf 110512261177481) (lf 98966247473176) (lf 110512261177481) (lf 110512261177481)) (lf 128655344124076) (lf 6241755205) (lf 1876181)) (node (node (lf 17044108140563) (lf 13087604776) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 122610110881943) (lf 3227927)) (node (node (lf 120409073901723) (lf 16644595832) (lf 120409073901723) (lf 120409073901723)) (lf 35738356211759) (lf 14967070879) (lf 3309885))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 56627600613383) (lf 127007083520135) (lf 1925227)) (node (node (lf 918828892453707908) (lf 92369446043676) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 7449747535) (lf 8389615677)) (node (node (lf 84023517546408279781031942) (lf 116560312827956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579116744491030) (lf 16711885013) (lf 3490077)) (node (node (lf 990878240020267148) (lf 126458065109076) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691372719) (lf 106993846205060452603936802) (lf 3227975))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (lf 1035927981531652230) (lf 12101532530700077023240) (lf 16980484269)) (node (node (lf 26939175837705) (lf 98966650126366) (lf 26939175837705) (lf 26939175837705)) (lf 16040468655) (lf 44535523123217) (lf 69827243532351)) (node (node (lf 6715326495144419672198) (lf 126456051843126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107355) (lf 14832853147) (lf 3309863)) (node (node (lf 105014031999119) (lf 136354743648356) (lf 105014031999119) (lf 105014031999119)) (lf 106115691421873) (lf 57731273252903) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 105562780467216) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 876635) (lf 130857723297968)) (node (node (lf 10403111059) (lf 12080021539) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 1744981) (lf 3416479)) (node (node (lf 972861642219094152) (lf 138551351017536) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187741) (lf 14832804045) (lf 3277107)) (node (node (lf 10625612834976808796176) (lf 16912466044) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 55531042054213) (lf 130857387475110) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 56630687899719) (lf 136904835915945)) (node (node (lf 7379454313395251101828) (lf 13087473688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315267629) (lf 14027432133) (lf 25233924200)) (node (node (lf 30238650343447) (lf 125355600674856) (lf 30238650343447) (lf 30238650343447)) (lf 169328817643570) (lf 122060287959190) (lf 3408153)) (node (node (lf 981886983952621714) (lf 1597566) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956063) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 1007723)) (node (node (lf 43432789811215) (lf 10469531676) (lf 43432789811215) (lf 43432789811215)) (lf 1433647) (lf 7449862223) (lf 8389501021)) (node (node (lf 87421443301511) (lf 12080472116) (lf 87421443301511) (lf 87421443301511)) (lf 12752183446) (lf 14564270233) (lf 3522847)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 105015642808479) (lf 59930162520101) (lf 3408201))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 57727112241161) (lf 114912455614601) (lf 69826438291535)) (node (node (lf 82209907429028706310520840) (lf 13087522846) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12819226767) (lf 1712335) (lf 8523817025)) (node (node (lf 7896026205551489900678) (lf 138550679928886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35738222026805) (lf 68725718605909) (lf 3424553)) (node (node (lf 999903581552459918) (lf 15772467302) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115624304816) (lf 61029808136231) (lf 3539285))) (node (node (node (lf 79791760605864921497911300) (lf 116557896908816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 385069) (lf 1794253) (lf 129757943038128)) (node (node (lf 99516339626131) (lf 13422362659) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 22817710148) (lf 3457287)) (node (node (lf 118757524668552) (lf 14227767363) (lf 118757524668552) (lf 118757524668552)) (lf 106115557138589) (lf 14832738461) (lf 3424565)) (node (lf 417827) (lf 55531042021381) (lf 57731273498665) (lf 3514795)))) (node (node (node (node (lf 106662426886276) (lf 3244397) (lf 106662426886276) (lf 106662426886276)) (lf 1026919682631073957) (lf 47834057990151) (lf 15638241449)) (node (node (lf 9887797121270329483268) (lf 125354526933016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009357) (lf 15906480325) (lf 8389615707)) (node (node (lf 47832447000599) (lf 136350717116456) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 119311441764505) (lf 3522841)) (node (node (lf 51131384569883) (lf 126457259802696) (lf 51131384569883) (lf 51131384569883)) (lf 69823216672815) (lf 14832836817) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 44535120453701) (lf 68726792429645)) (node (node (lf 113810124972175) (lf 125354795368476) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 14966972615) (lf 14020088513050138345532)) (node (node (lf 118207768879239) (lf 12080627764) (lf 118207768879239) (lf 118207768879239)) (lf 4228358203) (lf 1794139) (lf 3195173)) (node (node (lf 52231030431771) (lf 14362173526) (lf 52231030431771) (lf 52231030431771)) (lf 35738356260897) (lf 13134568226422340206660) (lf 3195211))) (node (node (node (lf 22541666164743) (lf 3506559) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929608) (lf 8560262142083443769540) (lf 16040911055)) (node (node (lf 7674638247921714299016) (lf 125354929586206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 14027432137) (lf 3195139)) (node (node (lf 1261025489527685128) (lf 109964048269376) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738221977629) (lf 51132995575837) (lf 3162411)) (node (node (lf 35736342749213) (lf 16643981419) (lf 35736342749213) (lf 35736342749213)) (lf 565315) (lf 13208364209916567142438) (lf 3490135))) (node (node (node (lf 110511187370119) (lf 15771762704) (lf 110511187370119) (lf 110511187370119)) (lf 876603) (lf 1925327) (lf 203417839222834)) (node (node (lf 99516071190661) (lf 1925155) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 990910679573102740) (lf 3326223)) (node (node (lf 50029859676187) (lf 15301640259) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472861) (lf 1826911) (lf 3359031)) (node (lf 55528357437477) (lf 125907840344261) (lf 66527500738633) (lf 3342691)))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 118211393167559) (lf 16712016041)) (node (node (lf 112710479126669) (lf 136349643374616) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 8707854109071898083468) (lf 8255135803)) (node (node (lf 47830836371463) (lf 105565196386356) (lf 47830836371463) (lf 47830836371463)) (lf 1396149973036711974) (lf 136903762043081) (lf 3326235)) (node (node (lf 10478164998020239958042) (lf 138551887888456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 96114251527134608856825886) (lf 14899970256) (lf 3293509))) (node (node (node (lf 79187223900077411688054791) (lf 3187075) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875364007) (lf 12101532530700077023300) (lf 16980484325)) (node (node (lf 927828394321764486) (lf 136349911810076) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449468943) (lf 14966972559) (lf 8523833407)) (node (node (lf 100615985488007) (lf 109963377180726) (lf 100615985488007) (lf 100615985488007)) (lf 3959840795) (lf 6376087579) (lf 3162407)) (node (node (lf 86441664369572064459407374) (lf 14362329174) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4362575921) (lf 15906676933) (lf 3342667))) (node (node (node (lf 22541666164741) (lf 86871082516496) (lf 22541666164741) (lf 22541666164741)) (lf 97318121808009) (lf 8560262142083443753096) (lf 16040960177)) (node (node (lf 3422740499) (lf 136350046027806) (lf 3422740499) (lf 3422740499)) (lf 35737416605737) (lf 1712329) (lf 3293443)) (node (node (lf 1261025489527685128) (lf 126456722931776) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570810909) (lf 16980353243) (lf 3309867)) (node (node (lf 18143888220177) (lf 1032299) (lf 18143888220177) (lf 18143888220177)) (lf 1630403) (lf 130857454854342) (lf 3195229))) (node (node (node (lf 92919001325701) (lf 85772107743256) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 1679437) (lf 2039989)) (node (node (lf 117108525670533) (lf 98967321215016) (lf 117108525670533) (lf 117108525670533)) (lf 3691421747) (lf 188022797295638) (lf 3391763)) (node (node (lf 102815008792731) (lf 1925187) (lf 102815008792731) (lf 102815008792731)) (lf 9298010295745849426076) (lf 52232641437727) (lf 3522871)) (node (lf 55528894341157) (lf 125907571875973) (lf 13282128667113555558440) (lf 3457381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f2350c62f0d41 0x21243fd49e9881e 0x27ae17f830e8ff7 0x1eb44f6c8530fa1) (w 0x27c6429877693df 0x56c19089f38e1a 0x212442349f585fe 0xe5c10f831e908f)) (q (w 0x1cd43ad820304f2 0x1b4c36c86d50db6 0x45c0ad49f78012 0x6b41a3818e93f3) (w 0x27b438649fb834e 0x11f24ffc4ff13fb 0xc82500c58d0b0e 0x28160908a0385fe))) (q (q (w 0x1402428c85310a1 0x107c2864a078242 0x207c3a24a098b12 0x24d431f892a8e8b) (w 0x19fc34289e29417 0xe941d58286941b 0xeae2d285d0874b 0x283e298852f1339)) (q (w 0x283c44f852d1121 0x1c8e42487229423 0x284e3e888530f89 0x285627e84eb89d6) (w 0x13f450bca1309dd 0x1bb441286769433 0x1dbe41a876e904b 0x286e40588230fa9)))) (q (q (q (w 0x1a4a50ec9f10ed5 0x21243e34a1f8c46 0x255c30d895c9443 0xd040be4a239206) (w 0x108c28843418a82 0x1f2641a87c88a83 0x28960d084f10e4a 0x255a513c58b0a1d)) (q (w 0x14bc4d04a298a5e 0x28b638281249457 0xf143c8876f0629 0x28c630e8692945f) (w 0xf4a519c2ef050d 0x1ddc18f4a3585f2 0x28e626f85a2946f 0x24d251dc2ff0621))) (q (q (w 0x28fe33f8a3d8cf2 0x290649980fb1359 0x1c2a521c63f0d75 0x1ba439346e18dc2) (w 0x19e434189ac8dd3 0x1c9e34189268e17 0x291649b80fb1361 0x1ef2393c6850e4d)) (q (w 0x9e4234875f0fda 0x1a1433c8932948f 0x292e11c83309493 0x2674526c67f1249) (w 0x294617c83ca949f 0x1d8613c86e50ec1 0x294e3b688491065 0x1c1a52ac6750b75))))) (q (q (q (q (w 0xa741434707905e 0x2966424876c94af 0x1aea4c3c987002d 0x15ce2b98a5b8c8a) (w 0x29763e687ef0ee5 0x29862778a5f8622 0x208c3e54a6385fe 0x16ec2778a658ffe)) (q (w 0x29a63f787cc94cf 0x29ae10782f904d9 0x20ca536c6350d75 0x29c62778a6f9442) (w 0x1432539c2a1050d 0x214c4024a758b16 0x29e607281c894ef 0x9e253dc56d0b31))) (q (q (w 0xb241d9475f8ebe 0x151c2ce4a7d868a 0x2a0625c865c94ff 0xcc2541c4970cc9) (w 0x125423e4a858476 0x16842d184b70a8a 0x2a2617c83d0950f 0x2a2e32382f10cdd)) (q (w 0x1db419086e70ef1 0x5a546ca3b05fe 0x4ac00b48cf919e 0xbe41354a8f826a) (w 0x2a3c4a84a918c42 0xddc1e94a8f931e 0x2a563b7884a9527 0x5b254bc8351095)))) (q (q (q (w 0xb0c1e44a99810a 0x21243a64a9b8592 0x5ba54fc76d153b 0x20d43c84aa181e2) (w 0x1bac3ec474f8e9e 0x216a3c8c77f0a0a 0x20bc36c485b80d2 0x2a96004875b1547)) (q (w 0x11a40048aa30f71 0x2a9e00f82549547 0x1ee2554c2ff0619 0x21243d74aab905e) (w 0x15942a54aad8f8e 0xbfc18f45658302 0xdac1bd8286955f 0x2ac60fd85ba86f7))) (q (q (w 0x13a2371c6e50dc5 0x1f5a372c6e70f8e 0x1f5e3be86e78fde 0x2ace0fd85fb0b75) (w 0x255a55ac3a30799 0xf3a55bc95d07ce 0xa843324ab9869a 0x2aee332864b0cda)) (q (w 0x1eca3ebc7d70645 0x111c3a987b38fde 0x1bac38b475384ae 0xf441b983a48e2f) (w 0xf9c2744abd87a6 0x1f263e4884a957f 0x1b6636d86d90011 0x58236dc6ed146d)))))) (q (q (q (q (q (w 0x2a743e346ed8e1e 0x212e26286648f8f 0x199c33684930c95 0x1ac2fd8444946f) (w 0x24941f3892a953b 0x25141f3893e9583 0x1d5637587549587 0xa1a3bfc6eb0efd)) (q (w 0x1bac3ba4ac5846e 0x1dd655282788dd7 0x9e20aac1550889 0x19d418f475b8eb6) (w 0x242411d893e954b 0x2b260358444958f 0xa1a3dcc7b908d1 0x6042a54acb86ca))) (q (q (w 0x2b3e02a8160959b 0x1db63b688490e1d 0x1d32568c7fb0f5d 0xe644fa4ad38ff6) (w 0x208c3d84ad5821e 0x2b5e55684ee8f63 0x2b66035806710c1 0x1c3a56dc10f0649)) (q (w 0x1b4c0044add9442 0xe6456d46d38daa 0x28fc0fd89c88dab 0x27b43b54adf8cf6) (w 0x1d46411875095c3 0x27f42804ae38e26 0x2b9e08b89f915cb 0xf32574c7d70a01)))) (q (q (q (w 0x1bac1884aeb8752 0x13b456e815a95db 0x7ac0f7831095df 0x1c4641a871095e3) (w 0x2322579c3890649 0x1db41884af58222 0x2be617f832295ef 0x2bee0fd85fb04a9)) (q (w 0x1c3a04ec09d01b1 0x2bea391c19f0e46 0x8ec4814afd80d6 0x214c3d64aff9272) (w 0x35603d80d49603 0x1ddc581c8530e95 0x2c1629186928eef 0x302583c055088d))) (q (q (w 0x2240b74b098596 0x2c361af88ac9617 0x2b2a587c7ad087d 0x14c43494acb86da) (w 0x2c4e50e830e9623 0x1fe258ac75504a5 0x4c41974b1790a6 0xc4433a85b89633)) (q (w 0x19b424986669637 0x2c7e16580c2963b 0x862590c06b04ad 0x19c43644b23853a) (w 0x16042814b258ba2 0x15642764b27881e 0x2cae17683d09653 0x2cb60ba8177148d))))) (q (q (q (q (w 0xec613d827d0761 0x2cbe006800b0291 0x1ff2556caad0891 0x162428547fd952e) (w 0x2cc62c2850a952f 0x261a599c13d0a21 0x17643374b35827a 0x16044f245d98cd6)) (q (w 0x13fc50984ec966f 0x1ac032886c9673 0xdc44ee8aca9677 0x214c3e284ec967b) (w 0x249c27f87d10ab2 0xa1a59fc8a90cfa 0xa1a1b3c36706e6 0xbd41e94b4185ea))) (q (q (w 0x2d1655b84ee9687 0x2d1e02880530661 0x291a568cad10889 0x117a5a4c64f0ca2) (w 0x14b45184b4b89be 0x2d3e3038692969b 0x9124f7c9ef0889 0x1140b64b518592)) (q (w 0xcbc5a38b5096a7 0x2d4609c85110662 0x13b45aaca130a01 0x15642784b57881e) (w 0xf4c1d3836696b3 0xd9c55a4b5b87a2 0x2d6c17a82ed050e 0x2d761768aca956b)))) (q (q (q (w 0x168a5a1c36d1685 0x150a5afc56d09aa 0x1f2435b454382ee 0x18dc5b0c4f10f93) (w 0x1ff42dc4b6387da 0x1ff631c81f70d6e 0x16da5b2c61d1335 0x5dc0cf4a6594ca)) (q (w 0x1f6c429872096cf 0x150e0bb8543033e 0x231a390c6131289 0x1f6e49189311402) (w 0xf341e982f50749 0x202e411880a9403 0x16825b4cac109dd 0x162c2d04b6b899e))) (q (q (w 0x1ff61b087fc96db 0x2dbe26785890b41 0x13645b8c56f0b45 0x2dd62b0859c96e7) (w 0x2c0c4024b778b0a 0x141457083129607 0x4d41224b798606 0x2dee196832f0586)) (q (w 0x5cc05580ad0ee9 0x7540dc81bd02ea 0x2df633986c88157 0x2382275c55909d5) (w 0x2dfe4de89e70b02 0x13c25acc7cb16b1 0x176c1984b8194ba 0x2e1609c8b838a22))))))) (q (q (q (q (q (q (w 0x2e1e10e81050661 0x5a25c4c8230ffd 0x2d3a5c5c16d0046 0xb0c1e84b8d8a62) (w 0xf4c17983a4971f 0xe9c5a04b91879a 0x2d061e683d30746 0x8745c9c4090bc9)) (q (w 0x19d43b98312972b 0x1ffc3e68ab30fde 0x2d642ac882309d2 0xcb23e6c1fb07ce) (w 0xe8c14347ff847e 0x2e5e0bf834a96b3 0x2e6601180250631 0x265a5cdc17f0351))) (q (q (w 0x26ba5cec5fd0be6 0x2c5c3e84b9f8d96 0xf9c28085bb0fa3 0x295a58bc5a5081e) (w 0x11c2f24a57858a 0x2e8e1d983c89743 0x19b2249c4930b45 0x2e9e30a8ba589be)) (q (w 0x225d4c49d014d 0x24c59646e38dc6 0x24e0ea819f0342 0x19aa5d5c5850a19) (w 0x2eb617683d105a2 0x2b459683610125 0x1cac0de81b9015e 0x1122049c1d50e4a)))) (q (q (q (w 0xe041e640ad80d2 0x1b2c4a840af869a 0xe9c5c7832c837b 0x5b4022833086c3) (w 0x1cae12083308e4b 0xf4c1e883a71595 0x2ec63e284ee975f 0x2ece1f38a1709fd)) (q (w 0x19b25dac2cd0659 0x16942e94bb7899e 0x3400581509773 0x2eee56b844482a3) (w 0x7423cac7970f29 0x2ef61d7832b0596 0x3725dfc2c30655 0x16942ea4bc189ca))) (q (q (w 0x3625e2c40f1787 0x182422e4bc789ca 0x440a54bc989be 0xe941e8414b829e) (w 0x20145808444829f 0x2c0621c84ee900b 0xa1a404c8351011 0x2f2e1ba836906c2)) (q (w 0xa1a5e6c5770b39 0xdfa5e7c37506d2 0xf425e8c27b0502 0x27425dfc3a7177e) (w 0xea41954bd3881e 0x1cbe3cb872e97ab 0x2f325ebc13102d1 0x109c5e44bcd8a9a))))) (q (q (q (q (w 0x11a4555879a9793 0x4844a74aab87e2 0x2d745a04bd991c2 0xf9c4e44b5d975e) (w 0xa9410c4baf933e 0x12c58f4bdb8052 0x2c260258b08963f 0x10ca32ec6330cb9)) (q (w 0xf7c218443387be 0x10be1ef842e8863 0x100a203c3dd080d 0xf74202440387ba) (w 0x282628c8a08880b 0x2a02325c6310c95 0x19e456f4a818c66 0x18f6314863c95bf))) (q (q (w 0x8b231dc6290c75 0x7b4118422d83da 0x8be0f6822e8463 0xfca184c1ef0611) (w 0xf5c1f843f387ae 0x10761ec841c87e3 0x195220dc3d90835 0x18ac32946558c56)) (q (w 0x169e31685a68ca7 0x812101c1eb0405 0x17b45e2420583d6 0x2c9e0888b26978b) (w 0x2d8a543c3dd150d 0x15ec2a14b638aaa 0x2d263158b488a87 0x27da59fc67f167d)))) (q (q (q (w 0x1b7c00449f783d6 0x1b5e36b80088dbf 0xfa004c6dd0011 0x1bf4070403f8dde) (w 0x1bbe37f80e08dbb 0x38237ec70101c1 0x1d5c13c40e18e06 0x1c063ac82788dff)) (q (w 0xb0213cc75d04f1 0x1d9c18442c18ec6 0xc263b483088e07 0x11a21a1c7810685) (w 0x1edc23447578f6a 0x1d763dd84688eb3 0x11a23b1c7bd08d1 0x1fcc2d344698f7e))) (q (q (w 0x1da63fb85a68ecf 0x169a3c0c7f50b4d 0x209c33b45a78fe2 0x1ede41486768f6b) (w 0x19da3ddc82d0ced 0x210c35046779056 0x1efe42286a08f7b 0x1b72350c83d0d41)) (q (w 0x214c1a146dd90a6 0x1bbe42486ee8687 0x1be23dac8490f69 0x208c01f46f99046) (w 0xb0641182c0807f 0x1c523dbc8350f6d 0x1fbc39647158fde 0x1bf63f786fc8e5b)))))) (q (q (q (q (q (w 0x1bea394c7970e51 0x1e5c07046fb8f2e 0x1e2641f878881c3 0x1e8a39fc83f0e7d) (w 0x20fc37f4797907e 0x1d5e41f87568dff 0x1a822d3c83f0b4d 0x210439b46a1907e)) (q (w 0x1e8e42087de8e6f 0x1c0236bc8410dad 0x21043ac47019082 0x1ce641787388eb3) (w 0x1e6a3a1c82f0e85 0x20bc3d3479b905e 0x1d9e41787668f4f 0x223cec81f0f39))) (q (q (w 0x207c13c4009903e 0x1d7640f875c84f3 0x1e7a38ec7ed0e39 0x1fb43d4479f8fda) (w 0x1f0e3f687c28f53 0x1b7a3efc7ed0fc9 0x1fb43b146df8fda 0x1bde3c786f68ec7)) (q (w 0x1c7a39ec78f0e79 0x1e3c3a4471f8f1e 0x1bc63c786f08e93 0x5a3c7c983002d) (w 0xf7400b447388e6 0x1f96476801687bb 0x5a3f6c981002d 0xf7c00b43d587aa)))) (q (q (q (w 0x11b6236801687bf 0x5a23cc479002d 0x25e400b47ef920e 0x1fce4b680168fe3) (w 0x5a3fac971002d 0x262c00b47f792aa 0x208e4c78016903f 0x5a413c975002d)) (q (w 0x25f400b4829927a 0x20b644780169057 0x5a417c923002d 0x5423e401790d6) (w 0x3e007847c802b 0x1da2009c01308f9 0x7c43c0447d83e2 0x169e0f885a68ed3))) (q (q (w 0x28fa3b3c1f10ecd 0xd7c3e64781967e 0x20d62f68b168f9b 0xc3241ec1fb1635) (w 0x2f2241fc1fb14aa 0x17e44ca484180ee 0xc043ba48438bfa 0xc3c0fc88458606)) (q (w 0xfec22f4849862a 0x20fa429c4df0c2a 0x261a41fca590ff6 0x27640078013002a) (w 0x137c1ff845e90d7 0x4ac1ee488f8c2a 0x4ac4c348ed826a 0x4841904907826a))))) (q (q (q (q (w 0x8ec2f243898712 0x24f63bf83209247 0xc3a4aac3991409 0x29c4347496d94a6) (w 0x137c310845c92e3 0xa3c2448a4692eb 0x25e62dc85bb0c52 0x25f6492840f1259)) (q (w 0x26062bf857b0ec5 0x260e4e583e71341 0x262e4d085f71395 0x263e46b85f711a1) (w 0x294e4a285f7127d 0x29c64d285f71321 0x2c5e36886cf13cd 0x24aa58dc4cf0b31))) (q (q (w 0x267a59fc9250bee 0x28125e4c9c90bee 0x20ba5eec2ff1626 0x2d625efc1350256) (w 0xf4c1e682eb05e6 0x2f861d383d096b3 0x2f8e5ac8bcf05d6 0x2f6e18c8bdb0359)) (q (w 0x5845f2cadd09e5 0x2fa651084ee97cf 0x1dd611082270ee9 0xbce17982eb050d) (w 0x2ee25f5c1090db1 0x163c2b24bed844a 0x276417988788acb 0x49c004870897df)))) (q (q (q (w 0x2fc61838320824f 0xea41974bf38212 0x2fde3a8883697eb 0x29b25fcc23104a5) (w 0x7c2794bfb8a9a 0x25441d488e297fb 0x300651084ec97ff 0x43c5774c038e1e)) (q (w 0x301e11285d4980b 0x3c00980150fed 0x1ac1f384489813 0x303611183229817) (w 0x278400780131045 0x30462a684ec981f 0x2faa609c3a90791 0x5144114beb8226))) (q (q (w 0x305e0878320982b 0x1e3260cc8510e19 0xe7e19b839f04f2 0x13a23c6c1451669) (w 0x205431e4b3587ae 0x260c2744c1b8eae 0x306e3148c1a983b 0x1d9260fc3a5079d)) (q (w 0x1f02172c2e50dfe 0x108c28547658eae 0x3086147863c8f83 0x1752611c62d0b71) (w 0x4f440f4c258cea 0xdbc1e44c27828a 0xacc18f4c2997fe 0x30b601d85d49857)))))))) (q (q (q (q (q (q (q (w 0x30be15a82b11771 0x20da618c05f02c1 0x169434785b91712 0x30d625785d09867) (w 0x30de1b8836f1181 0x1a144f34c398796 0x30b601c8c2c9877 0x20ea61ec6851311)) (q (w 0x1a3c0af8c3f8e2e 0x310e2d285b69883 0x276a622c68512cd 0x122c2de4c478d0a) (w 0x191c1d245bd890e 0x122e24585b69893 0x30b2625cbff065d 0x1ac2234c4d8b4a))) (q (q (w 0x308e3148c22989f 0x1fc2628c06b02c1 0x314e00780150026 0x96262ac60908b5) (w 0xa1a571c16115c6 0x50c1994c5785da 0x30264b18c0898b3 0x21f241bc8370d1d)) (q (w 0x18b42db4c5b85fa 0x43c1914c5d8c52 0x2dc26980d898bf 0x318610e833289a7) (w 0x19ba631c01507bd 0x1d7a624c3cf1892 0x178216cc2d905be 0x209a632c659047e)))) (q (q (q (w 0x26e400a800f0026 0x31a61d383ca98cf 0x31ae21281450a21 0x952636c3eb0889) (w 0x169411285bb15a6 0x31be112825495a7 0x1792638c2fd0791 0x138c6244c73843a)) (q (w 0x12ac2ea4c4985fa 0x8942d285ef17da 0x31de211845c98eb 0x19343644c798c12) (w 0x135c4354c7b8ce6 0x31fe3bf880e98fb 0xf1236dc6db0e95 0x54607474f8e9e))) (q (q (w 0x1c540ab4c0f93c2 0x320e38881569903 0x144a62bc2f518ad 0x21da642c1050812) (w 0x10946314c8785fa 0xfe422f4c63883e 0x177c16682429913 0x9c22b4c8b8bca)) (q (w 0x101c22b4c8d88ba 0x14340828324991f 0x1ffe1d787fe9923 0x16da649c10f11a9) (w 0x25ba64ac3e50c6e 0x1e7c40c4c97966a 0xe1c114831e9933 0x2fac1158322870f))))) (q (q (q (q (w 0x326e3af875b0dbe 0x129e25384a30ba1 0xf641eb843f12d5 0x327e247886a993b) (w 0x2bca650c70f02b5 0x1c240924af3821e 0x840534ca38012 0xcaa053c0d901b6)) (q (w 0x132c2d04ca5820a 0x12dc2194ca78b1a 0x20407b816e9953 0x40c008808e9957) (w 0x32b65c5816902da 0x2d825e5cbcb1681 0x29a42784b618ce2 0x2d84657c5b71002))) (q (q (w 0x32ce09c81689963 0x103c65ac3e70889 0x32e60238430996f 0x32ee28785110b12) (w 0x32f628e8133144d 0x1364009800f011d 0x1145d04cbf89ca 0x3306320866e9743)) (q (w 0x330e0f986eb0625 0x1aea662c1390a1d 0x17741224cc78c8e 0x14422eec053059a) (w 0x12dc2184cc98272 0x3336288850f1997 0x13fa667c6130d25 0x17c44884cd18242)))) (q (q (q (w 0x10c0b74cd39212 0x1e641f84cd582d2 0x27b427f4cd78da6 0x2ed61688bb499b3) (w 0x336e09d813f0fdd 0x19aa077c0ef0fdd 0x140a66ec635098a 0x13c1224cdf881e)) (q (w 0x338e14a8c1a99c3 0x13fc08581150dc5 0x286c2e84ce588d2 0x286c2ea4ce78a06) (w 0x33ae1f38a6699d3 0x19ba676c171033d 0x12c0e84cef89be 0x2994277404b8656))) (q (q (w 0x33c62bb84fe94cb 0x1662077c0fd01dd 0x1682679c5890996 0x33de28c8cf589be) (w 0x140267cc53909d9 0x19c4344cfb822e 0xf6426284e50882 0xd2452b486987ae)) (q (w 0x20c252bc3d3079a 0x1a543da4cfd93e2 0x34065f2815a99ff 0x340e2a385490b39) (w 0x340a550c07f1541 0x19e44c44d058a36 0x342634a898c9a0f 0x25ba685c67d12dd)))))) (q (q (q (q (q (w 0x16742938d0d89de 0xf6467d87d31442 0x25cc2a3854907ae 0x344607283d49a1f) (w 0x341468785311119 0x33ea681cd031276 0x156459a4d0587b2 0x344e298859c9a1f)) (q (w 0x344268aca5d061d 0x1af44c64d1181f2 0x27b44128d1789fa 0x25bc5d883db07b2) (w 0x167428e852912e6 0x15242a383d705fe 0x29ac4bb4bb19276 0x17f42fb8055120a))) (q (q (w 0xf6421f84410bd2 0x343c457444187ae 0x233434281811312 0x1eb451089ed140e) (w 0x25bc4b584410f5e 0x1474294852f12e6 0xf642cf859d098a 0x2ec449085470a92)) (q (w 0x110649d8d03130a 0x26243d6c6cb1319 0x2ec63d68c3c94d7 0x27b461ec8310d1d) (w 0x340c3d689849a1f 0x137c28c85988f5b 0x25dc2fb896b1a33 0x341434789730d02)))) (q (q (q (w 0x1f1451089ed1066 0x25ca68dc3d709de 0x1a0c4b74d1d99f6 0x1eb44c48d1f9a36) (w 0x110444685470a92 0x110668189851276 0x1eb607f83fd09ed 0x18fc4bb85f70b6d)) (q (w 0x34861ed83d70c6a 0x167a691c6cf1319 0x348c4a94d2589ca 0x34a626f896a9a4f) (w 0x340c695cd231309 0x223a220c44112a6 0xf64503488f8102 0x340e21085de940f))) (q (q (w 0x27ea696c5f90b75 0x17f448240a38146 0xf6402a807f088a 0xbfc67f49fb87ae) (w 0x5400783d499ff 0x1244698c4cf1a5f 0x2e041874d3392fe 0x168425a81d09a6b)) (q (w 0x34e61a483cc9a6f 0x68c69dc18d068e 0x1a044bb41a381ca 0x295e52b83189a7b) (w 0x342441241a5834a 0x248417f8b350f8a 0x34ec2b88989034a 0x68c2a683db12fe))))) (q (q (q (q (w 0x147468b8972834b 0x209407383d902d2 0xbfc1ed87c513da 0x25bc2a683d709d2) (w 0x17dc34489769a13 0x25ac3e587b1088a 0x5a402a852f166a 0x39c684892102ca)) (q (w 0xf5c1ec81a3034a 0x5a20d1c96f0a9a 0x2cd607381a58a52 0x110469385290345) (w 0x27ec4b54d099276 0x5bc3d8808113f7 0xf6408285010faa 0x2cd40d28d0907aa))) (q (q (w 0x349c49d81a31a22 0x15ac0c541a58882 0x25cc28b8b8b0266 0x344459a83d5034a) (w 0x24ec2208d270346 0xf5c0fd8d2c8347 0x20cc34741a587b6 0x1aea684c7fb166b)) (q (w 0xf5c6864d1786ee 0x14a44198a211a5b 0x111402a816e9a77 0xf6434389770bee) (w 0x344441c87b307ae 0x2414044816a9a7f 0x25dc1ea81a501ce 0x34fc4b583fb07fa)))) (q (q (q (w 0x344427b868b1242 0x5ae69d88330ff6 0x27ec1ea808102dd 0x5a40b780e707aa) (w 0xf6c1ec8c0693f7 0x28840b58d0c9a7f 0x5ae0d183d71066 0x29aa686c3d709dd)) (q (w 0x4cc0c54d418d06 0x3941ea80f11716 0x1f2c3d8851d13f6 0x11046a0896f1a1a) (w 0x123c2598d2e93f7 0x14a42d1859d09ee 0x52688cd1112fe 0x19b40c78641097a))) (q (q (w 0xd242ca81c50cde 0x34c626c8d30838b 0xbe41e881c50b3e 0x17f42fb890512ee) (w 0x17a44bf852f12d6 0x16742bb8a18838b 0x25bc1eb83d9038a 0x27ec4b9868f1a22)) (q (w 0x68c693844102d6 0x108c26f8c8c82d7 0x7166468c8e8347 0x33bc26f85190c8a) (w 0x25ac4bd82f90846 0x17a42fb85eb1312 0x1a3c3538973120a 0x20cc4f58d05034a))))))) (q (q (q (q (q (q (w 0x1bac4f688251712 0x1f3c3e287cb1442 0x25dc6a0896f09de 0x5ac44683db07ae) (w 0x2ec4490893b05fe 0x1b2c340898882d7 0x34a20b5c16b131a 0x24f43ec486990d2)) (q (w 0x5ae0b58d26927b 0x27ee1ed83d71561 0x59a58acb151005 0x8607881ad0042) (w 0x16820b3cd330b41 0x1bac4014bb189a2 0x5ac33c8984991f 0x143c25b85109a23))) (q (q (w 0x34ce29881689a53 0xf341e982c514e5 0x1dac1874a7392fe 0x146c5134d43904a) (w 0x351617f8c16944f 0x34d26a3c77f1409 0x17d469f4d3587ae 0x34c64bf8d309a93)) (q (w 0x39e07280e71a65 0xc842a681050041 0x1ed43e2877909d2 0x19fc49082ff104a) (w 0x39c1ea818f068e 0x1a5429883db07ae 0x8668588cd0732 0x8601080e70315)))) (q (q (q (w 0x34cc0728b8b07a9 0x8629880210386 0x344a072c7b10889 0x2634010853102ce) (w 0xe041e840219312 0x1104010893a81cf 0x86688816b130a 0x34fc40687b31539)) (q (w 0x184c4b5890512ee 0xf5c1ec861d0c3e 0x63e17f87b482cf 0x149c4b98a1912dd) (w 0xf640b386930a36 0x19da0b3c57707ae 0x248427e82ff0dce 0x2d3c28d867f12e6))) (q (q (w 0x59c4bd83db07b2 0x167a0b3c6950aee 0x28840e1cc970a9a 0x149c4b98cfb0fa6) (w 0x2012685c3d90a36 0x25ec4828d3f00d6 0x342c3498b4f0c3e 0xf5c1ec8b4d12d6)) (q (w 0x1412402cd3102ce 0x146c68e4d0b822e 0x261422088049a3b 0x24ec010888d02d6) (w 0x3472402cd111312 0xf646854d1d87b2 0x34ce1cc8d449a17 0x342c4b9858b119a))))) (q (q (q (q (w 0x19dc3dd86e70efe 0x15dc34a83db05fe 0x34fe33f89209a17 0x34c40e14d0b9a16) (w 0x70e2f486930a4e 0x1a541ed82ff0ced 0x1f4c51081c29a97 0x17a434941c39a16)) (q (w 0x262440281c31a3a 0x8444684411a22 0x8649d816b130a 0x25cc4b78a171a09) (w 0x5ae1eb851b0a4e 0x26320e1c61f1209 0x14428740218042 0x59c28d84418a16))) (q (q (w 0x844c689890bd2 0x148c22041679276 0x1dc65f85a2900b 0x4c2b7816d00ea) (w 0x25fc2c585890316 0x152429181370022 0x840b3888d100a 0x504215850c82cf)) (q (w 0x15c42b6818b0026 0x19e40b3442b8022 0x2016396877c82cf 0x342e0b680470a21) (w 0x59c688c51b0d25 0x13c28f851082cf 0x353602785109a3b 0x13f26a7c4d90b45)))) (q (q (q (w 0x29a437384e9179a 0x24844b789891a96 0x263433f867d0cf2 0x25cc49d83d707b2) (w 0x5ac446416782ce 0x59e49d81670a62 0x1f4c0b5ca211a19 0x13640094d4b9a0a)) (q (w 0x16742d185490966 0x354e09781d09aa3 0x9aa6aac06702bd 0xd7c1874d5780ea) (w 0x356e2fe868e9ab3 0x34f2695c1671a55 0x25ac64e8d3d8bee 0x167c2ce84c50a5e))) (q (q (w 0xd2405d8d529abb 0x151c2b6818d0026 0x1ec450388cd1aba 0x1f143e5857713da) (w 0x25fc1ec84ef1432 0x352c446801107ae 0x2614010868312de 0x29ca503c93b02ce)) (q (w 0x254c1bb86bb1a72 0x281e50385711a56 0x15242c4849d0025 0x25bc0808d1b035a) (w 0xddc35d86850d06 0x2c008897f0ae2 0x162c0c54101911a 0x4468f8a738a92)))))) (q (q (q (q (q (w 0xd2405d81d09a37 0x62c0c680130282 0x29cc68d85470ada 0x2234008897f0202) (w 0x261450389731a4e 0x2ee49d802102ce 0x4060dc88050641 0x35420a0c4930d75)) (q (w 0x444bf8a730ae2 0x10ac6a8418b8a3a 0x62c53f851d12fe 0x281c4b980bb0a3a) (w 0xbfc6ac40218042 0x26140108a6a8177 0x285c67d402182ce 0x1464292897312de))) (q (q (w 0x59e49d83d707b2 0x241469082f90cdd 0x21a434785e90bfa 0x1ec45c488330317) (w 0x6364b587cb1442 0x1fec3d888310315 0x33ec3e987d513da 0x634696851512e6)) (q (w 0x59c4b5893b07b2 0x59e5358d2312a6 0x28d20c5c3711485 0xb445e7418d86e2) (w 0xbe433383d307a2 0x17f44bb89050c7e 0x25fc34785e90bee 0x29ac69d852f12d6)))) (q (q (q (w 0x59e0b3888d1a4e 0x1a3a0dcc0131a61 0x59c51c442b8bf2 0x201626285a28927) (w 0x1a3c41c87b3193a 0x25dc249896b0bee 0x34ba249c1670d12 0xb241e848698026)) (q (w 0x29ce1748265140f 0x6e6267897f0371 0xdc45354a7f8922 0x2dbc4344c9d946a) (w 0x16842bb84fd12e6 0x325c2ae856714fe 0x20cc4188a2113da 0x254c64e89050856))) (q (q (w 0xf6434489771a46 0x124c2a6816712fe 0x21a64bf88688927 0x152a53fc58d0b35) (w 0x29bc3474c978b0a 0x25d4543845e94df 0x25dc0d289050112 0x17a44bf868109be)) (q (w 0x101a0d2cd3d12d6 0x108c041845716be 0x223467d897318f2 0x13bc3e58b89034a) (w 0x17a44b783d707b2 0x17e448285eb12f6 0x25ac26f868112ee 0x27b4419868f1a7a))))) (q (q (q (q (w 0xf5c27787c51442 0x59c249896f1242 0x345427741679276 0x59e0b38a6a834b) (w 0x124e2c2858910d1 0x34d20b3cd4102cd 0x346e4578c9d86be 0x1e46090879112a9)) (q (w 0x1a4a4aac2ff1939 0x25544c44c9d8c3e 0x15bc4b788af1a7e 0x168c2a685670ada) (w 0x22be49d8167130a 0x346a4aac38b0641 0x233268dc54d0ac2 0x15dc2c386c90732))) (q (q (w 0x1edc42a8d1b0b32 0x195c434898d0d2a 0x262455d82ff0c9a 0x19e433d892112de) (w 0x25fc303867f0cfa 0x1e4446647b787b6 0x15dc1ec8587131a 0x1fec5598d3e90ab)) (q (w 0x25dc4828d49100e 0x2d34309861f12d6 0xf5c3db897b0d26 0x59c4c2893b07b6) (w 0xbfc68d47b7915e 0x19f42a5892112de 0x8449d81b90cfe 0x341c3db8167130a)))) (q (q (q (w 0x34fa010c167130a 0x12cc4b9886910aa 0x261449d80210926 0x1edc26c87b702ce) (w 0x146c6a589728043 0x25bc298888d1276 0x59c4c280210a4e 0x322c68e85e48043)) (q (w 0x5a20b3c60d0846 0x147c51841b981e6 0x27e04f80dc8927 0xde452147b789ba) (w 0x21a60f9826c90ab 0x142a457c2490c49 0x3cc0d4493b8862 0x25ee10e825692e7))) (q (q (w 0x844bf8bcb14d5 0x1dc0b64a6b9a4e 0x1702683c1351567 0x19ec4c24d1b8c86) (w 0x27ec0e14d1d94d6 0x34320e1c5e912ee 0x34740e1880114d2 0x19f44b7867f1242)) (q (w 0x117a0e1c5310d26 0x29ac4c249fb8112 0x11c66441c38386 0x1836306869294d7) (w 0x14bc68ec08902d9 0xa9615282149a3f 0x101a690c07d08b1 0x348e22b8c8d092e))))))))) (q (q (q (q (q (q (q (q (w 0x4c00780150fe9 0xb9c5194d279356 0x8dc174826a9467 0x12e402384329a57) (w 0x101a22fc45708be 0x111227ac02d09ea 0x34b65e2840f0496 0x34be1c98397148d)) (q (w 0x8b21bcc3791159 0x34c62e885d50576 0x3c00980151059 0x157c64b4d35913a) (w 0x132c26a8012992f 0x27b408b84fe9a73 0x34f61a282869a77 0x2fa69fc1d302b5))) (q (q (w 0x2c2419580490262 0xac01182628093 0x2116422830e817f 0xbfc181801f1945) (w 0x248a651c30f062a 0x30341014d418c0a 0x1d6c36f87390246 0xf42804d498ebe)) (q (w 0x20c43bf89ed0646 0x13fa6a5c1231076 0x4846a8c77d0dce 0x30fc3474d53940a) (w 0x140a6afc15b1abb 0x35862078bc51436 0x292a5c2cb8516a1 0x1b2c47c4a4b828a)))) (q (q (q (w 0x16ea6b2c67f1ac7 0x359447e4d6787ce 0x359434288fa9acb 0x20de3a888369acb) (w 0x5826b4c6cb11f9 0x139406d4d6b987e 0x35be53784ec9adb 0x5b26b4cd6911f1)) (q (w 0x27c461e4a6b94d6 0x1a3c67e83229ae3 0x4c00a87e49ae7 0x45c19147e5801e) (w 0x1f5e3eb84fe9aeb 0x35d2103c20704c9 0x5820f6c1ef03da 0x12e42174d7583be))) (q (q (w 0x35e64918d778bc2 0x35a6478867d1ad1 0x168a6bdc5270d25 0x137c2928d7d8ad6) (w 0x826104826c9aff 0x209453486a509d9 0x35a4578876b0ee6 0x359447381f103de)) (q (w 0x1b3c5e588ea83e3 0x7c447d88f711fa 0x7b64f881ed11d2 0x23ec474c68111e9) (w 0x35a62fc88e891d7 0x36063478aed1075 0x7c447d81eb1ad2 0x35a66b288e703de))))) (q (q (q (q (w 0x239c0f581ef1b01 0x14bc51c4d819aca 0x2242978b4a9b07 0xf8447585f711de) (w 0x23946c085e909de 0x7b444181f11ad2 0x220e2978b0a83db 0x23e2472c7a50835)) (q (w 0x1dac18841ed83da 0x239c0f581ef03da 0x2bc447341ed9aca 0x7b43e786eb1aca) (w 0x7c433c88fa83db 0x23c20f6c1ed11d7 0x7c447d81ed0d06 0x7c652c8b3483db))) (q (q (w 0x1ed2478c4b30b45 0x14942d14af18d36 0x29742764b0b89be 0x35a630f8d10966b) (w 0x1f926c0c07f02dd 0x4b42a047e591ee 0x191426c866e91ef 0x361e28c8a389b0b)) (q (w 0x1a0447a85f711de 0x20cc34781ed11e6 0x7ac0f7831114b2 0x23ac47c8d6511ce) (w 0x7b45b788f291eb 0x23bc2fb88e89b13 0x157c3f28d890a32 0x23cc34788f50ada)))) (q (q (q (w 0xc4452c883303da 0x239c0f788eb11f2 0x5020f5c1eb1aca 0x13942d041418ada) (w 0x7be1bb857283db 0x358a0f5c1eb11f5 0x7ae47e81eb11d6 0x22323f2c34d07a5)) (q (w 0xf6c3b441c38386 0x1d9e1ed87668ed3 0x169a23ec3db08f9 0x125427a43db87b6) (w 0x169e68281c289eb 0x214a446c52111ed 0x14bc42048538a4a 0x239e2f58bc29083))) (q (q (w 0x3132474c5eb1771 0x14bc44748eb8bd6 0x23be3058d2a911f 0x30ca479c36f12e5) (w 0x4466648f58bd6 0x23e628c8cf291ef 0x32fa47dc5fb1815 0x17bc56948fd899e)) (q (w 0x2b4e2f78bec92e7 0x270247ec4df11f9 0x14425e1c5f30bf2 0x16945584bed81c6) (w 0x21562b888549563 0x22425cecb9d19a5 0x2ac242dcb3b10b6 0x1a3a59dc5eb1a12)))))) (q (q (q (q (q (w 0xbfc576496d92da 0xaf436d825295db 0x2b4c11285ef185e 0x1d3452c8310857b) (w 0x1eea36dc1fb05fe 0x25e42448c210d2e 0x2bb440185bb0b72 0x1bfc40a86db04a6)) (q (w 0x17bc63a831b0042 0xbfc15e85a5044a 0x7ac569862b03f6 0x1a5e34f87ba857b) (w 0x122460d86990f75 0x16e414782bd0d2e 0x8457688030b76 0x17bc1298c750636))) (q (q (w 0xc4234bc5a5044a 0x2ab427446998402 0x335a36dc3e70d3f 0x297418a481583d6) (w 0x2e2469685ba92f3 0x1f143e58a770f62 0x140252ec5a5157e 0x3372556c40f0216)) (q (w 0x137c29a4c0b85ae 0x56a617c59d0b3e 0x45c5ab49ff93fe 0xcdc19c831e9867) (w 0x2a9655285d2989b 0x1742159c2b50566 0x32fe2d28c75881e 0x314a669c11702b9)))) (q (q (q (w 0x42c27f4c53938a 0x4dc096882299af 0x34162fc891a99bb 0x3426008800b0205) (w 0x13f408584151545 0x160a551c1eb09fe 0x277c695c7590fd2 0x103c2804d2d931a)) (q (w 0x2f1463f83229ac7 0x47418383229acb 0x362e14582049b13 0x363609680eb02d1) (w 0x5ba6c7cd0f09fd 0x1b2c6074d918a52 0x276436589e09b27 0x365e36588e29b2b))) (q (q (w 0x4c0078015002d 0x23c42ce4d9990ee 0x13642b7859e91e3 0x36763fd883c9b37) (w 0x1a3c41d88330dd6 0xb3c1548d3c9b3f 0x7340e581a70352 0x13c029850c834f)) (q (w 0x10c023850c8353 0x36862118b309a7b 0x368e1cc81210649 0x13fa690c3fd1a41) (w 0x106a6d2c1110af6 0x15f45234da78f56 0xc3a6d4c1eb0af2 0x13440074dab8602))))) (q (q (q (q (w 0x7ac0554dad89b6 0x2cb60f58b2c8157 0x2d22049c1eb0125 0x7ac4244b4983d6) (w 0x1dd60f587749093 0x22369c1eb0da5 0x7ac36b400983d6 0x1b8e0f586e28daf)) (q (w 0x1b7a36cc1eb0db1 0x7ac3af46df83d6 0x1d860f587608ebf 0x1bfa3adc1eb0eb5) (w 0x7ac38046ff83d6 0x9e60f582788e03 0x291a093c1eb024d 0x7ac16c4a4783d6))) (q (q (w 0xb960f582e485b3 0x2faa1cfc1eb073d 0x7ac64d4beb83d6 0x33960f58ce49937) (w 0x328a697c1eb1a5d 0x7ac4224ca383d6 0x7ae0f58d48908b 0x13fa6a4c4c50cdd)) (q (w 0x18142f04daf823e 0x7ec4864db18476 0x19743344db39366 0x16e4244863c9b6b) (w 0x36de0fd85a51562 0x19a6153829d0cd1 0x36e610186df0e75 0x8b26ddc67b1391)))) (q (q (q (w 0x33aa116c75b0e86 0x45c4ff4dbd8b4a 0x191426b86649b7f 0x370e37184689b83) (w 0x2d826e2c36707a5 0x20945b0c3130b5e 0x13c43e787c50dd6 0x2d8633a8b609b8f)) (q (w 0x29dc19186750ba5 0x372641d88310efe 0x137c6e5c63f0cdd 0x373e36588a11b9b) (w 0x9926e8c1fb0621 0x2b526e9c26b004a 0x22c44d08dd583a6 0x375e49f892511a2))) (q (q (w 0x37660ec81df1149 0x178a6edc51d0b45 0x2b442db4ddd958a 0xbcc04d80d295a3) (w 0xa841e7409b80f6 0x102c27e40d38556 0x1b5c5164ddf8afa 0x378608889fe945b)) (q (w 0xa041be4de383b6 0xd5c1874de584f6 0x37a61f18dc29bcf 0xff427b802308b1) (w 0xbfc08b83209bd7 0x160408884fe9bdb 0xea44f088dd1bdf 0x1dfc4f68ded1296))))))) (q (q (q (q (q (q (w 0x37c61c087cf0f8a 0xf9c6f9c67b1389 0x266c69a8df109de 0x11dc238852d0a62) (w 0x37c628d89b908f6 0x24c46f8867d1355 0x321a6f8cb4f0cfe 0xb5c3aa825900d2)) (q (w 0x1a3a6fac1fb0bee 0x37d62fb8df51076 0x37d46fbc2f91229 0x27626facdf113b2) (w 0x30044194df99ade 0x37f62fc8df69bf7 0x27846ffc6cb13b9 0x37e42a68a389c03))) (q (q (w 0x266c6f889d91bfa 0x137c3324a399bea 0x180c6fac6310c66 0x1d4a6fcca39138a) (w 0x17842ef821d0812 0x13142fe80690c66 0x180417c8665122a 0x11c431982d71b32)) (q (w 0x2764318847b08ee 0x27146fc899b1be2 0x37da3a9c2fd1472 0x11c2174a398bfa) (w 0x37f66b88a049bf3 0x1a0c4ee8df11b29 0x177a3a9c7531356 0x28e44cd8665089a)))) (q (q (q (w 0x113631886330bd2 0x7cc0fd85c11389 0x177c10e844b04a6 0x1d5431886330bc2) (w 0x2454304868f1076 0x113416b82f913b2 0x112e6f889d90ea6 0x8744e286010bc1)) (q (w 0x1d5412c825703f6 0x3656319868f1076 0x3652701c1fb04b1 0x245417e8d9900d2) (w 0x1134225899b05f2 0x11dc23882d70ea6 0x112e6f889d908f6 0x18cc2f080530bbd))) (q (q (w 0x1d4e6b8831e889b 0x36564ec86851c01 0x96c1214e059262 0x37c42258e049c0f) (w 0x1ee43d3841a8897 0x20d4297899a9be3 0x314c0f9868b1356 0x11dc238847b0426)) (q (w 0xeca109c0f70632 0x84c63381330272 0x3dc0b2816f020a 0x11c414282831732) (w 0x2ca20b2c47b08ee 0x26ac45e821394de 0x3652702c0fb01e6 0x97c10c4e098a62))))) (q (q (q (q (w 0x17ac702831902de 0x11dc238827f18a6 0x1a144ee816508f6 0xf1c704844b139e) (w 0x2fdc12b41658d12 0x5944ec42198d1e 0x8943a941658cfe 0x314a13fc5f305fe)) (q (w 0x1d54340825903f6 0x356c365883b13ba 0x27844cd816d00aa 0x9fc4a58d07026a) (w 0x11ec23b84710be6 0x273c16b8df70702 0x9fe0b289310896 0x5ba3a9c12b0661))) (q (q (w 0x154071c16d01c6 0x2abc3bd875104ae 0x17cc3a9894b044a 0x1e3c17c8915048a) (w 0xe0414182d704fe 0x594498844b139e 0x1d4e3bb825684ff 0x98448a8225155e)) (q (w 0x1dde2f482d700aa 0xbfc11287530641 0x1e3c09783b28ea7 0xc6c3bb816d01c6) (w 0x273c1c082850506 0x1a4c0b289310896 0x1e3a142c27f13b2 0x9123c7c12b026a)))) (q (q (q (w 0x5b4198804504c2 0x1a4c142894b0f1e 0x112c141827f13b2 0x7ec41a8b6484c3) (w 0x19f433d89ab18a6 0x9fe23d847708e2 0xa164d586831bfd 0x17a413f8d8f13b1)) (q (w 0x363a13fcb8b020a 0x9fc34989d90be6 0x16046fb8b8b020a 0x4e44f088dd1372) (w 0x24c422589cf0752 0x9fe1308b8b02ca 0x22f43408d5913b9 0x5bc0fd80f1138a))) (q (q (w 0xb5c2f4877704a6 0x1d443bc8a59044a 0x41417f83210ef6 0xb42e047779716) (w 0x7cc0fd816f138a 0x17cc3a9825300aa 0x1d443bb869313b2 0x245411283210ef6)) (q (w 0x9fc4a582ff05f2 0xb5c1308b8b020a 0x112c4e783810c62 0x37fa016c1651262) (w 0x89455741658d02 0x19942cb86ba84c3 0x18c431986cb13ba 0x9fe01683c713c2)))))) (q (q (q (q (q (w 0x27623a9c5310059 0x189213fc75304fe 0x1a344f0852f02ca 0x59429889d882cb) (w 0x9fc016844b05f2 0x1aec2a68dfa805b 0x89456d41658c62 0x95c0328c8684ff)) (q (w 0x17ac0b2868e8ea7 0x1a0c34089ab18a6 0x11c423b847b078e 0x596700844b139e) (w 0x1fec18a86b10b71 0x7ec12c874d14b2 0x2454032867f1262 0xb5c17e82f91b32))) (q (q (w 0x11dc23d802d1a6a 0x112c4e785a508e2 0x5944ec867913ba 0xb42f78df6805b) (w 0x27646f9844b139e 0x7640af402d82ca 0x112e082815c82cb 0x19ec4ec86811c01)) (q (w 0x1dde38b815c8d63 0x95a358c6b11389 0xa6415e478f844a 0xbfc130830d0726) (w 0x1d2c53b89f114b2 0x7ec3a687fb0b72 0xcba15ec5ef0b4a 0x16e256dc32d19c2)))) (q (q (q (w 0x1a144ee4b15962a 0x3652670c6cb190f 0x3e46c84d958cfe 0x37de38a8d3e9be7) (w 0xa0c56d4e018ee6 0x94a702c5c3005a 0x252c1128e09857a 0x365449881fb1c0a)) (q (w 0x245435885ef05ae 0x3e40b746b193c2 0x1ac617c86b09c0b 0x382e358860d139d) (w 0x383612b821d0659 0x383e3588607139d 0x177c2268d11085d 0x273c23b86331c1e))) (q (q (w 0x14b4705444d8d62 0x10242f1444d889a 0xbdc43b4e0b843a 0x313c223891500ce) (w 0x383e22689d91472 0x18cc35885df139d 0x1ecc4258e0e9c23 0x18cc318868f1072)) (q (w 0x11344ec899b1472 0x34d46fa8e110812 0x383e238847708f6 0x87412d87531229) (w 0x369a12dc5e905ae 0x96c2f347538dc6 0x273c347883b0eaa 0x383c2f486330d62))))) (q (q (q (q (w 0x11ec69a844d13b2 0x26e212dc47108ee 0xf9c4d5851519f6 0x180448a8c53153a) (w 0x11ec23b847105f2 0x11444cd86b1139e 0x20c44f6825b0812 0x252c34788390f66)) (q (w 0x11344ec8e0f0bd2 0x11c423b847b1a6a 0x26ac345893084b7 0x2a7412c83e703f6) (w 0x366448a8c5300ce 0x266c17e82f90c02 0x1ecc41d875505ae 0x1ac44e7868f1072))) (q (q (w 0x11344ec8e0f0bd2 0x11c423b847b1a6a 0x1ac44e784090c12 0x87436a44519c1e) (w 0x18cc2c585e711ba 0x33c64f68cf0953b 0x168408b868f1062 0x11344ec85e90cc6)) (q (w 0x6a470346639296 0x198c6338a9d0bce 0x20ec3bf828308a2 0x273c4f0894b0d1e) (w 0x383c2f486330d62 0x11ec69a844d13b2 0x6a612d847108ee 0xbf4304885b1c19)))) (q (q (q (w 0x273c01682d7122a 0x6a470785e90d62 0x17a43478bf705f2 0xb622689d91c1e) (w 0x17a451c8df51335 0x2e344ec41a98d1e 0xb435889cf0352 0x314c0348e028353)) (q (w 0x17a430486011336 0x96e23d847708e2 0x1a412b8e0b088d 0x37d4262899b1472) (w 0x321c498825b0cca 0xbf417c8d99122a 0x27845c689d90d96 0x11dc238863305ae))) (q (q (w 0x1ac44e7863108f6 0x1ecc41d8755005a 0x13fa016c1a91072 0x3b40b441a9823a) (w 0xa0e2ba859c84b7 0x2782027c04f16a5 0x113601689630d9e 0x10ba228c56b0b3d)) (q (w 0x2762238c51b0a5a 0x4c40b644778d9e 0x16e223dc0890a5e 0x3822331c2910532) (w 0x1ac62f7822503f6 0x28e618083030ee9 0x2ac254ec4411275 0x309418f4b5387ce)))))))) (q (q (q (q (q (q (q (w 0x9625fbc77f14ee 0x14c6a64c2580d6 0x19543b0882098cf 0x321e36789628cab) (w 0x19e44ee86cd13c1 0xb44b1844d13b2 0x11362fa8a5c805b 0xb431886330ccd)) (q (w 0x29764f68d6293bb 0x34d669886df0e8d 0x22f26a6c60713b9 0x33244dc4da786de) (w 0x1024207894b113a 0x1ecc221897311f6 0x7ec43b880100d2 0x245426284e51562))) (q (q (w 0x2d9430f866b07ce 0x17a401686310c66 0x24c46a689cf13ba 0x19f44d5867f0d22) (w 0x184c4e2469193ba 0x5a2348c9dd0d22 0x7ec186480181ea 0x136026843096cb)) (q (w 0x369a6a6c3e709dd 0xb40af83d303be 0x162c28a850c9b4f 0x45c08789b911ba) (w 0x33844984df5820a 0x10242f3821d15f6 0x20e43aa87b3189e 0x2454035868f1076)))) (q (q (q (w 0x182430589c51336 0x276444e89e10c02 0x131433385e90d22 0xb431886330cd6) (w 0xf9c6fa89aa9c0f 0x1c5c30b89c51b4e 0x111c20484491076 0x276434788390f66)) (q (w 0x21dc03384c50d22 0x19ac26f899b09ca 0x18cc01686670bd2 0x1a243124da78c62) (w 0x137c33386911b4e 0xb431886330cd6 0xa161f382849b4f 0x1d6a6fac69113b2))) (q (q (w 0xe4c0fc8beb97d6 0x95419182b305c2 0x2454112878f04c2 0xbfc6fa89c50c2e) (w 0x1ecc2248da71262 0x20e43bf875514ee 0x189c347883b1062 0x199c2f489e112fe)) (q (w 0x1a444ec89cf098a 0x266c272887700ce 0x18c4319866b09be 0xa144e24915805a) (w 0x199c34889d90c2e 0x18cc33584df1336 0xc3a142c02d0c62 0xc0c1e78da7869a))))) (q (q (q (q (w 0x76446e81270752 0x26ac1f4815d02c2 0x103c14286250d0e 0x1ecc22384490826) (w 0x20ec41c87170dd6 0x252c6ca89310d1e 0x266c43b8067122a 0x381c4e784df09ca)) (q (w 0x199c33585e9098a 0xb44bf86310c66 0x276444e896313c2 0x15443441278d22) (w 0x2fa2142c4490b76 0x1dd42ea441387ce 0x7dc16f82588c4b 0x1d963b284c88c67))) (q (q (w 0x16ea434c10b02b9 0x239a43bc1fd07de 0x11da44ec2270832 0x49e09389e10d22) (w 0x1b6223bc36f1825 0x1b8a473c75b0446 0x1aea48ac10b022a 0x13b4187854d069a)) (q (w 0x273e028842e92c7 0x14d26cac03719f5 0x37d62cf859d09c2 0x1d0219ec33d02f1) (w 0x1d7a703c22f0e02 0xf421c2c38d070a 0x33844ec438d8752 0x7d44244ce18d22)))) (q (q (q (w 0x13da705c3151c13 0x321c4ec4e0f804e 0x12ac2344c878d22 0x121c2a886c90dc6) (w 0x13b427e8673003e 0x27b4428830f062a 0x47c08d86eb1442 0x20ec419883117d2)) (q (w 0x189c2c0868f1b1e 0x189e34889d912fe 0x113c4cd83e712e1 0x1a0435c89c51bb6) (w 0x2e2c0b481031666 0x26e428e813902da 0x22f41a688dd0c4e 0x2a4c1e983810752))) (q (q (w 0x3384498802d07a2 0x26ac093869113b2 0x15c468b402d8d06 0x1bac5108962824f) (w 0x18c4347883b1066 0x252c17f869113b2 0x24c434189ab005a 0x27646438dff19c2)) (q (w 0x131434f402d8d22 0x189e0448974889f 0x2782318c4e50cd5 0x17a44ee402d805a) (w 0x1a4223402d805a 0x22f609186d88d23 0x2bb246ec6170435 0x4540ae493183f6)))))) (q (q (q (q (q (w 0x4446af494b80ae 0x1064280496383b6 0x13a24bac9150dc6 0x2092245c3ed0916) (w 0x9de31782770e06 0x2ee2381c53b1049 0x25fe3158c230496 0x266e55184151869)) (q (w 0x1ee24d5c6cf1235 0x2436c82771336 0x156a4cdca7713da 0x156a4dcc75d0fc6) (w 0x13f448a8cf90fce 0xf5c41889ed0a02 0x288427684ef090e 0x137c22d49c59066))) (q (q (w 0x2776231855a93b3 0x1f9c2ad84630835 0x45448a81e10f56 0x276402a815d02c2) (w 0x1a1458b47ab8812 0x30d60358cb693c3 0x370a643c62d04ed 0x8945698d890c56)) (q (w 0x92c6118758996f 0x1d4c20d8d890f4a 0xf9c1f78d95196e 0x13bc6698cf9090e) (w 0x20ec38b877f09da 0x29dc41987fb1442 0x13fc67d84a90b4e 0x1a3c41889ed022e)))) (q (q (q (w 0xcac16b897a8b4f 0x238461b8c130752 0x30224bdc94f12ce 0x304e61785730b1a) (w 0x25421bcc37106f1 0x33865ff8c23865e 0x1b2c4b44d1792d2 0x2fd44704dff92ce)) (q (w 0x37fa708c94f12ce 0x1a1470886cb19c2 0x363c088810513c2 0x964158823099c3) (w 0x15bc6044e1384aa 0x34944334e158ac2 0x3866270859e9c2f 0x219a70dc93f10ca))) (q (q (w 0x13b42a68b451c32 0xdbc5ac887c9c3b 0x1b2c70d802d1186 0x386e2a685770ab6) (w 0x2ca44cf8e1910f5 0x1f743428e1d1c36 0x194254897f0eae 0x266c08588690a02)) (q (w 0xc2c2768cf90a9a 0x20ec38b89e10b52 0x2274670857713da 0x1ecc61a883114ee) (w 0x169424588771072 0x1a3c4198a210ff6 0x1f7425487568917 0x121c67c855b138a))))) (q (q (q (q (w 0x20cc51084ed09de 0x1b8c02b815c90ef 0x15f44b4489d922a 0x1404003841a92ff) (w 0x1d6448a889d0f4a 0x25844bf89c588d2 0x20c44f6883b0e2e 0x13b4277848719f2)) (q (w 0x30d634788331442 0x15fc28081051a2d 0x308a70dc4a90afa 0x15fc2808bff020a) (w 0x20c44f684a90afa 0x387636589de9847 0x308c4e24e1f93b6 0xfbc3428c351c3e))) (q (q (w 0x13bc67c848707ce 0x288441d871709da 0x1a3c41889ed1066 0x30d601e8254938b) (w 0x338424589e11389 0x1a3c419816b0b4e 0x4445fa88c482d7 0x169e480848b820a)) (q (w 0x2784481848b1b1d 0x12a245c16b1202 0x76446283a919b6 0x12a423486f100de) (w 0x42c43485011abe 0x3f407780311336 0x16a4185836f17b6 0x20c44f6883b0e2e)))) (q (q (q (w 0x15dc4f089031202 0x13b4243854d19f2 0x288427783ef07ce 0x122c489868f1066) (w 0x12e2d2816b120a 0x1d6401888e50a01 0x2f6c61180ef0b4e 0x2ca4453836f0096)) (q (w 0x121c1f386851232 0x13b42778cf90a9a 0x288448989050b52 0x1a3c41889ed1066) (w 0x122c4f0816b1206 0x76419e86fc8097 0x1bc5f9830703be 0x11a438f86f10dc6))) (q (q (w 0x121c1f383ef1b2a 0x13bc4fc8cd319f2 0x13fc67d84a909da 0x1b2c48d406f822e) (w 0x20cc510806e81df 0x20e441d877f0e2e 0x20c44f689051226 0x12e0b5804b0d1e)) (q (w 0x13e434685371825 0x1a8c4b0854d1372 0x54c2738415115a 0x20c44f684fd07b2) (w 0x288427684ef090e 0x444465868f1066 0x9c418440fd9b1e 0x384c412816b840a))))))) (q (q (q (q (q (q (w 0x33943a0873b0a76 0x1b7c23e806b0816 0x45c48a88150dae 0x13f41ec81150216) (w 0x31ca245c48713da 0x7c4ab82550c06 0x257c24583e90036 0x25744f684fd0812)) (q (w 0xde407e45a792c2 0x288427684ef0b4e 0x20ec3aa8d8f1066 0x3f6185868f1062) (w 0x13841bcc6151b95 0x257407e81df10ce 0xb5c38b8c3112ae 0x205400d801f04b2))) (q (q (w 0x20ec3aa85a7081e 0x121c08a810b0616 0x27b427e83d909da 0x20cc51084ef1062) (w 0x259a07ecd8f0d1e 0x25a407e85a78d96 0x180e42a89ca81fb 0x7c61883c304b1)) (q (w 0x103c40a88558036 0x321c245486987b2 0x45408581170012 0x122e4f684fd07b2) (w 0x122a434c48710d1 0x13bc07e886910aa 0x1d5438b830b09da 0x13f44198a211076)))) (q (q (q (w 0x42c347883113da 0x290a07ecd8f022a 0x9bc11848558a9a 0x384c6c5820504ae) (w 0xa441d083c48463 0x362c102827104de 0x180e30188c28743 0xf4a07ec04b01f9)) (q (w 0x96416b886986e2 0x2054472c01b003e 0x42c41d8755081e 0x13f41ec8d8f022a) (w 0x13bc243883113da 0x1a3c4198a2109da 0x266c472848a9337 0x363c41d87550616))) (q (q (w 0x288427684ef1062 0x2052472c68f1066 0x454085848b081e 0x121c4f684fd07b2) (w 0x266e61488c28917 0x25ee1da897b0d96 0x27164a78bd511c1 0xb5c4e28b2912f5)) (q (w 0x7c12a8259043a 0x13bc472848b0036 0x20ec3aa830b09da 0x45c08288331442) (w 0x1a3c4188d8f0222 0x11a207ec04b01fa 0x20546438c4f094a 0x45c1eb89150012))))) (q (q (q (q (w 0x1d5a472c4fb0216 0x1f741e1896112fe 0xf0c6ff86a30ab6 0x7840ef8e1692f7) (w 0xf5c2a6857712f6 0x6c3aa801f04b2 0x252c24388e51862 0x20e43d984ef19f2)) (q (w 0x1c5c185804b1062 0x20cc51084ed1076 0x160a4bdc0fd0d1e 0x1fae3ae87eb0d96) (w 0x252445d847711b5 0x27144cd857d0fd6 0xb5c12a821d10d2 0x1a3c41d875504b2))) (q (q (w 0x2ca443489c488ef 0x87416b897b08ee 0x6c00f825504b2 0x41408b811111ca) (w 0x1d54418804b0616 0x3f467c88390f66 0xf5c41d87171296 0x288427684ef090e)) (q (w 0x116a23bc68f1066 0x266443a84e10c2a 0x17c0328aab1386 0x1024254805500d6) (w 0x121c23b850102ba 0x13bc67c83e107ae 0x20ec38b804b09da 0x20c44f688331442)))) (q (q (q (w 0x25a2025c0fd0d1e 0x1b444b040fd8da2 0x1d0439d823088ef 0x95243ac6d70dbe) (w 0x25ee112878f1b16 0x270a301c60313cd 0x362c12b497f8d12 0x1a244e5499b84aa)) (q (w 0x6c21c8814938b 0x6c21c8aaa93c3 0x308e280815d0952 0x13bc24384ff19f2) (w 0x1a1448c4c2989da 0x12c48d8c878d96 0x26ae4d589028097 0xc54180866306c5))) (q (q (w 0x36da670c91f03f6 0x24dc0fd831506aa 0x16944128ce10d9e 0x156c231853b0ea6) (w 0x33861ec86df0f0e 0x7ec35ac6b50629 0x1b2c49b4d959b3e 0x338470bcd951b97)) (q (w 0x4543fd86eb07ce 0x288427684ef090e 0x227440d87e71066 0x20c44f684fd07b2) (w 0x20ec38b8d8f0216 0x95a70fc1910d1e 0xdec42a4e218576 0xb4157895d12ce)))))) (q (q (q (q (q (w 0x2514340894e90ab 0xb64590821d0662 0x2094180875f10aa 0x4142ad84670a76) (w 0x1c5c0c8889d0fce 0x384c0fa86df0ed2 0x1b5c3a08815081e 0xf6408a810b13c2)) (q (w 0x45c24389ed09fa 0x288427784ed0916 0x20c441d87551066 0x339242acd8f0d1e) (w 0x102c42a854f08ee 0x4540858e1f102a 0x27b427e83d91b1e 0x13b427784871062))) (q (q (w 0x11de34788331442 0x19cc19783810d91 0x7ec4b484ab0622 0x258448f893908d2) (w 0xc52255c4fd07b2 0x1b3c49b81fb06ae 0x1bac67085510956 0x45c08288510ff6)) (q (w 0x1f9c08a84ed090e 0x13f41ec889d1036 0x363c085883113da 0x13bc1f3883b0e2e) (w 0x12ae34788331442 0x12ac5948d951151 0x2884276883b0dd6 0x12ae23b868f1066)))) (q (q (q (w 0x215645686cf1185 0x15440f0896119c9 0x215427e840b07b2 0x12ac4f0881502c2) (w 0x42c41d871708ee 0x13f41ec8d8f022a 0x13bc243883113da 0x1a3c4198a2109da)) (q (w 0xd8c13c878488ef 0xc54180828d0957 0x1e164b0891f0622 0x247c3c281990629) (w 0x13b441d86eb0786 0xac434788331442 0x215635983148f0b 0xc5449b4b21923e))) (q (q (w 0x1e1459083bd0d96 0x7c618825504b2 0x13b427784770036 0x20ec37587550e2e) (w 0x11de34788331442 0x247c3c2c6cf126d 0x11de02584769643 0x2094184833518ad)) (q (w 0xddc3a983cf0b4a 0x156c45484630a76 0x24741d483d90dbe 0x20ba670c02d126a) (w 0x1f40398e1f802a 0xbf4304845b1b0a 0x218c270859f0b0e 0x24b41f0816103be))))) (q (q (q (q (w 0x138462a4073805a 0x1cc02a806510c6 0x2a8c234892d0942 0x24d45608ce10aa2) (w 0x20ec38b892f118e 0x1f9c2048111022e 0x363c0858115122a 0x20c44f684fd07b2)) (q (w 0x13b424383e10a9a 0x288427783e70b52 0x18f2039c68f1066 0x7ec03ec3150532) (w 0x20ec37580731b3e 0x13f41ec89151036 0x121c6c7883113da 0x20cc51084ed09de))) (q (q (w 0xae406740738d1e 0xc043af82db04ae 0x79c233853b104a 0x277a04cc55b0132) (w 0x9d4315839d0d92 0x6646728dab0c5e 0x384c0fa80990aa2 0x103c21b840b0ed2)) (q (w 0x122c4f0881502c2 0x1bac3aa871700e6 0x45c428883b0df6 0x1f9c36f83b50222) (w 0x1e2c3a08731122a 0x42c36986f30dae 0x20c44f684fd07b2 0x13bc2438d8f022a)))) (q (q (q (w 0x1a3c4198a2109da 0x102c70e8ce480e7 0x1cc2a78e17102a 0x1bac27684ef090e) (w 0x42c4198a211076 0x13f41ec8d8f022a 0x1ce347883113da 0x26649586811269)) (q (w 0x1bfc3ef84670ab5 0xa341b187830f0e 0xc4418a83010332 0x372a067c3b50132) (w 0x96415880cf10aa 0x121c1f7801f04aa 0x17c61884ed09de 0x1d5438b847700e6))) (w 0x20cc510883b0dd6 0x39c04b0d1e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(16,1491011),(22,235),(31,128450951049373550557331463),(36,7600914342913118437519),(37,54710091988563471920439321),(38,1035941177416278159),(39,118758464233607),(55,39190326541199315507543640824677730869109844148249),(57,415984427043277268429660561433),(62,110023613337786942260420644),(73,4683326650489069047411050351887272877389692945),(76,98964368818228),(77,579414275919322376788329480325),(78,7674638263315883761806),(79,7674768869354344947848),(81,544759511306613043529272934533),(83,62871669684270893469147278),(85,389300641935207681905832873525591345864708),(86,99135754491495030840434705),(87,12952526909),(93,1387177408398270493),(95,792726454291046533),(105,130305081458861),(106,7674534665130284777605),(112,1950086128187129875),(113,118757524660360),(114,15680200877151237996552),(115,12953452607),(119,92367366332456),(126,105561573007481),(128,232751467765222564116929134614),(147,139104060186781),(160,139102718107836),(165,963870386419859607),(167,1053948427489345695),(168,963870386419851397),(170,812120100536059364813488463895),(178,10330316306611169271816),(179,9187518998432269648040),(181,8194816467083355486296141260275716),(197,1139536614571647157),(198,139101174407337),(199,1878068121399910453),(209,8560329700476840386693),(210,382843355748802610),(211,579423041885830131666939723924),(212,1540282755446136851),(220,972877035851686038),(222,100063947726902),(225,548888),(226,574473094970082798742581878982),(245,28317776298909169624835092882556359134184931999748),(246,14899937425),(247,139101979811997),(248,20737630312),(257,10773348923201055662084),(258,10773348927599370608644),(259,8560104498502420471974),(260,8560081978854747472005),(265,563016480854810653),(268,4464580466589988864008),(278,262460819745340580137078677510),(279,10847144907794660253702),(280,3300910509964962717898521519793856967237222404),(301,972894627769270419),(304,11437445230550093045801),(315,124836348752408469752414226),(316,1806001728584532012),(319,93695551328666361425813529),(321,76170517971993845298725020),(322,484616593549198387544603745687694238883908),(338,810740302977540228),(345,886458763716739078921877053478),(350,89767428043307229095829545),(352,128452426897000134244352014),(364,14905446628855839596585),(370,32038895664264827462058000),(377,1053948428160475281),(388,14905230450026009223186),(414,10404369016175280226331),(416,1270082716897075218),(417,124826092160020613624643610),(432,12953510063),(435,1053948428361777309),(444,1139536613766406320),(445,1139539361270186141),(450,14905541226988472623148),(451,11437445232199360462895),(452,11437373174605322534943),(454,106115154444447),(463,311992928795602618697247981598),(464,3568552119455000813738384701714126292297957380),(466,1053948428495978655),(469,13208364209916567396422),(472,105565935476894),(490,80273342496835),(493,213861857525859),(494,108311694327940),(495,109411205955716),(504,11953940561512800755716),(505,11953940565911115702276),(513,954875284611965060),(514,1026932878649892996),(515,1026937276964839556),(521,229254953082953),(525,12027736546106405347334),(526,12027736550504854511622),(533,206716307021865),(535,963883583378350214),(536,1035941177416278150),(537,1035945575865442438),(544,122060287959175),(549,153941761531912),(550,255046176864326375480163336233),(551,63170211412009605826904072),(552,122060086575261),(559,591805464962424588981524570308),(564,15053020595190753755202),(566,112709740839044),(568,1121515618052923526),(569,113809252466820),(572,120406322233476),(573,905324141758111897),(574,224307217989731),(585,16711868617),(595,13208337187768711651407),(597,307041168638452088749129302044),(617,932341890560434316),(629,1544803397369626653),(634,125359158239381),(672,1040450275608436886),(673,302085178237183191116620750877),(690,1139531116677685405),(697,139101979771037),(723,1135012667737448512),(734,13134550210374026240036),(748,1062976519612530855),(750,131404995559591),(769,815220810108928028),(774,136904701575369),(786,3991977687542609296293890848450006720660520964),(787,972888033719558297),(792,130857722839185),(793,89464348029149190027550728),(797,1639370194458083372),(798,1639378441399271468),(805,1135037413527748780),(809,1648378493358686254),(810,38085258972469627871150124),(814,131407076245678),(817,13134550210374361653293),(820,1071984268623061157),(827,235303676428338),(840,99135754491495030974652433),(843,7261835529744121302002566739337252),(844,1387164214124494853),(847,31435465893739874790965256),(848,14352134411077055889466),(856,38387195256937462955900969),(858,11363757359288130379812),(873,1751936540138848260),(874,11437553313091718209561),(875,1769950938648330244),(876,1787965337157812228),(877,31435797966661148203360264),(878,1860014135639719955),(879,1823994134176776196),(880,3318039),(881,1842008532686258180),(882,229254349103172),(883,3514711),(884,3514653),(885,3547445),(886,228700566265864),(887,1878028534149201939),(888,3350793),(891,3350799),(892,3481873),(893,3547409),(894,1932071729677647891),(895,1751958533056086060),(896,1769972931565568044),(897,1860040528415645746),(899,3252503),(901,16979525716),(904,3449113),(906,3514649),(907,3547417),(910,3318043),(911,3350811),(912,1121524412534521910),(913,10367484533577982648346),(914,972878135094853767),(915,16979230772),(916,3547421),(917,127005875159175),(918,3514655),(919,3547423),(923,3219749),(924,3252517),(926,3350821),(927,3186983),(929,3252519),(930,3285287),(932,3350823),(935,10957658747848140128288),(936,3481897),(937,252563344724350999821138575364),(938,3547433),(939,14352044320389790793794),(940,14499618272979467206722),(941,1783483730447679532),(942,14794766178158820032578),(943,1819512527466643500),(944,1842030525603495980),(945,14942340130748496445506),(946,32039854998555396720312336),(947,218259904036963),(948,222108194734179),(950,2531609),(951,3449141),(954,2150190453584585897409895756611588),(955,238045945315336),(959,3547447),(960,9187181161932111904790),(962,98964167204916),(964,3187007),(966,9150553435095270719608),(967,89464348038150891925479432),(968,38386863152501987872251935),(970,3547457),(971,3187015),(973,3252549),(974,3285317),(975,3318085),(977,3219805),(979,3252551),(980,3318087),(981,1716568627142584196129512024120430101905777638524766593028),(982,8117540287063193264261),(984,3481929),(985,3514697),(986,229256362475570),(987,923334691171475592),(988,14610298737421724516418),(989,237502699683890),(990,14757962780698666025018),(991,15053110685878018850874),(992,1040453574210543817),(993,3318097),(995,2793769),(996,12581242475300793319484),(998,37782658488106155097006109),(1000,2924887),(1003,3468379729264902455318),(1005,1004414879169675294),(1007,3318109),(1010,12953452605),(1013,2535600813986005371548462460977182),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1017,900800198816596040),(1018,954843394345042004),(1019,864771401797632064),(1021,3416421),(1022,2535603289261842429467073706270749),(1023,127005875363999),(1024,972894628037730454),(1026,14765719633),(1028,3449191),(1029,3481959),(1034,247610980104290664207699984388),(1039,1134987379439861884),(1041,80273342496894),(1042,227057339220018),(1043,963850593599782998),(1044,819735405523927094),(1045,1035908187637710950),(1046,684627416702812184),(1047,810728206269186100),(1050,31133566489239492302766102),(1051,19932323944),(1054,107605761626497342771732521),(1055,126034354072493372836585513),(1056,127007083143303),(1057,1026930674324283433),(1058,6247244621162532862840330510188548),(1059,3416445),(1060,6247244621162532862840330510475270),(1061,130857723297873),(1064,3383679),(1065,125908377215112),(1069,900803498021822473),(1076,139101174407344),(1077,1117012568181407864),(1082,3300651863796856685990537217635618789364121604),(1083,62642384582627016844557253975935754244),(1089,110512261243028),(1094,1040449724912705683),(1095,125907571515525),(1102,1012719580152844817852247719940),(1111,9150634525732254580777),(1118,119989097627488584571437060),(1127,711649014467035166),(1134,8596993480850920480900),(1138,2531928081750291005753511252016425690821075750418529697796),(1139,17613609726801645310645872814238875652),(1140,13208413752811003355174),(1141,13208413748962577801223),(1142,887309742174822532),(1143,127005338443912),(1144,14765719759),(1145,8117436686676624883865),(1146,544994935452770340),(1147,8486475169636828758163),(1148,120960709157065),(1149,99135643833552435346219033),(1150,1053962173599252617),(1155,9150409303414520447096),(1162,15089828501747556081668),(1169,1044962120432017577),(1176,1950114167680049193),(1181,69521425955105635424600198),(1182,1544768760739938326),(1189,1261055727171215367),(1194,11437553318590417354774),(1201,4464580488032076161049),(1206,544992733543440434),(1208,66527433498692),(1209,31133566403654604560826376),(1210,1012738319093439244299231444996),(1212,187470759501860),(1213,49187358565168815286015369019484340228),(1214,8486403092793753395252),(1215,12147581028),(1216,122407650373614628820762655),(1217,1026930674659663941),(1219,1116972980930379896),(1221,1026930674659958889),(1223,8412616104406569263134),(1229,6004316231099598000573751083728900),(1237,105564391546920),(1244,307041169708493860410606764060),(1250,12147736676),(1255,963883583378350231),(1260,1044945627757707400),(1262,12839492372788234780700),(1264,247610980067397176060280905734),(1268,1540287703718486089),(1269,169328817659957),(1270,3383639),(1271,12654934849062871531528),(1272,3383607),(1273,2547993),(1274,2287643992258695602198),(1275,28318010464902690997973752619012672195767316824068),(1276,1261055728110796825),(1277,70125667467947571225632921),(1278,2810137),(1279,423386195876323350),(1280,128655814000799),(1281,1396149973036736534),(1282,11437373172956055117855),(1283,106114684674215),(1284,118211393167510),(1285,1067452076055625780),(1286,12147720312),(1287,119307280253000),(1288,119305065267224),(1289,2810197),(1290,3468402264857574424644),(1291,23019036740),(1292,423386199433461828),(1293,2941271),(1294,2548021),(1295,136903694819497),(1296,3416405),(1297,8597047484457519939624),(1298,27808430103906763799765004),(1299,136903627366550),(1300,977386682523910208),(1301,119307280302152),(1302,163424406791147737239764647940),(1303,19647332235247981995261984),(1304,16711876809),(1305,1053948428160475305),(1306,12953551017),(1307,76171108339870595208839340),(1308,2150190453584401461496005454520324),(1309,169328482099236),(1310,136901278269492),(1311,16711122996),(1312,9150274193224595308596),(1313,139103590645948),(1314,689132665060360244),(1315,262470492037476332793191841836),(1316,16979525684),(1317,118209782292615),(1318,136902620020788),(1319,109959216431156),(1320,106115624304809),(1321,8412616117600708796470),(1322,13134550210372348305444),(1323,8633945524590393647252),(1324,3416373),(1325,139102986543292),(1326,1860043276791914518),(1327,187470289715236),(1328,382843355279015972),(1329,382843355413258276),(1330,3984965149814424248388),(1331,3837377684775725727780),(1332,3514709),(1333,7969961814377993781383),(1334,139102986403949),(1335,22885113960),(1336,8412670170691841892436),(1337,1044941228167471268),(1338,972895730300870806),(1339,3383655),(1340,7010478902823754031246),(1341,1139532766012637389),(1342,860291444891771038),(1343,990910679237648543),(1344,131407076188334),(1345,1071984268623323333),(1346,127005875314838),(1347,1053961074020769989),(1348,12953567401),(1349,1139538263033618601),(1350,279253417023799318),(1351,689133764974985270),(1352,905329639316308104),(1353,139101174366365),(1354,3121461),(1355,118761685901510),(1356,972888030699503761),(1357,106115489980583),(1358,8486502191785355886792),(1359,2531625),(1360,972870438781919365),(1361,465523892308108917260761160676294680166404),(1362,886458763938104537795170590758),(1363,89464347885020807342129157),(1364,1387141674270367780),(1365,2150183033198643116711202311913476),(1366,12618036865012607426579),(1367,1396149973036736550),(1368,107598235332395619655786537),(1369,972888030699503751),(1370,128655813959837),(1371,8412616123095850721344),(1372,106115624206397),(1373,76171108339870595209101516),(1374,1053948427489239197),(1375,1531279404817883209),(1376,8412616116498780954676),(1377,8412616117598292582454),(1378,8634116660276118233255),(1379,8523296573793340145704),(1380,99135754459968184181399577),(1381,1053948428361834670),(1382,999920078253449373),(1383,153940822065177),(1384,267426484283635815526437519368),(1385,13208364209366676987945),(1386,4685720721840937361433),(1387,22079512644),(1388,756683907134595081),(1389,1035932380182200488),(1390,2793753),(1391,136897519493157),(1392,2810165),(1393,31433842382078812738494472),(1394,154487222747158),(1395,391851654179455001),(1396,3210048751039303434262),(1397,106115490046111),(1398,238047958835236),(1399,414377897109954582),(1400,1878070870179274802),(1401,11437274089914821238809),(1402,6715326459403781218327),(1403,154484940881956),(1404,1396146124611698710),(1405,89464237222577360865640456),(1406,89464237222577360865640473),(1407,8523260544995784310824),(1408,1531270607449677833),(1409,2941225),(1410,136904768675993),(1411,12101681162682389569606),(1412,113260906021007),(1413,14765695177),(1414,7084252354570109820981),(1415,15200585535083281694788),(1416,16712007833),(1417,170978085085234),(1418,267426484283635801780595769380),(1419,16912425025),(1420,104465886863513),(1421,122060556402895),(1422,130857454641328),(1423,113260906135695),(1424,105565196853300),(1425,1026918033095172228),(1426,7748766872050519959116362566647870),(1427,103367843513964111937658905),(1428,186925366026269),(1429,12953567407),(1430,2150128559605231334346751075393563),(1431,963857191877664901),(1432,120411020517574),(1433,972895730301067411),(1434,20737392725),(1435,1116958684661604383),(1436,423388948346871830),(1437,4464575992129231691817),(1438,869298644079460476),(1439,8412616116501197168692),(1440,128655814000823),(1441,12953493677),(1442,12544812900801583947840),(1443,13356163207),(1444,314470321470415540720478142508),(1445,1044953874296242312),(1446,2040009),(1447,16711999704),(1448,8486475169635688054937),(1449,881444743842984925567394422825),(1450,187472571580438),(1451,3800443658184346378262),(1452,1053948428294742161),(1453,1053948427959140509),(1454,128655813959861),(1455,139102718107849),(1456,6247291673463565650618358855860277),(1457,4612235513112969191484),(1458,11363649245956354228265),(1459,85837127803408787548921885),(1460,12544812900800778641460),(1461,14899937487),(1462,118761685909663),(1463,14497276111),(1464,118761216123037),(1465,14497194141),(1466,122060489293981),(1467,120411020517533),(1468,232759024105042525302038904851),(1469,8486358058452787724441),(1470,14093884489946221756467),(1471,1135024764445753439),(1472,169880721203268),(1473,8597223188624259342486),(1474,8597155634077945364633),(1475,12281241623),(1476,3481957),(1477,118757524684933),(1478,16711999641),(1479,106115624198311),(1480,1053948428294545553),(1481,127558852329543),(1482,127558851551271),(1483,855787295844065437),(1484,103366240837765),(1485,8117414171977157157012),(1486,1035937876733272169),(1487,1135023662853726292),(1488,127558852092039),(1489,58337607609947170532606110),(1490,130857454608560),(1491,130857253281968),(1492,1067447680156934276),(1493,986407080079966358),(1494,129756332302511),(1495,9298185943824139460677),(1496,122060287893649),(1497,3726665689088762912790),(1498,16040517807),(1499,130857454657712),(1500,13208364209916567396390),(1501,3837305613436785819656),(1502,999899734335545494),(1503,106115154436246),(1504,96766755176584),(1505,1035953266741813289),(1506,13208332683068834390054),(1507,96766755192972),(1508,9298185943824139755625),(1509,139103925969079),(1510,14496292957),(1511,1139539361538744494),(1512,1135011022027219100),(1513,9150620954450769551431),(1514,869295344537821334),(1515,972878135497531540),(1516,9297978755151536250903),(1517,68916889132202542184505492),(1518,3210012724991399206943),(1519,6752319063033396625460),(1520,106115154444463),(1521,1139539361538695313),(1522,154487558414404),(1523,3394583752916427022344),(1524,27985092676),(1525,2150098843603716468584700197396484),(1526,972895730300788883),(1527,9150454357554480742416),(1528,1396149973036482579),(1529,1396149973036507155),(1530,106115154305174),(1531,1072180899449401205105204060198),(1532,49187399129987718660769329979488239622),(1533,139100838273117),(1534,1531274456545402885),(1535,869299739899117598),(1536,27985150037),(1537,18858344533),(1538,3394583745769601490969),(1539,108202698242201285109932073),(1540,981897982156210240),(1541,130849199235121),(1542,11437229051169969717255),(1543,119860593524862),(1544,22818824277),(1545,2821381864280301377641223565086526162271928384),(1546,7932924193449842868350),(1547,11437260579116744433689),(1548,3137817),(1549,37480722203628425615786028),(1550,12544812900797154820181),(1551,8633945524590058242207),(1552,1639378441399271473),(1553,3813808562813987428627998792440393393749827606),(1554,89464347903039054343864345),(1555,9298127387684947132540),(1556,56831393532348857358355310152226381846),(1557,11437229051170506792998),(1558,13208337187768711176199),(1559,9150584980637855940760),(1560,1261030437799796741),(1561,31133234447846165530992665),(1562,89464347894028006462652423),(1563,869298644079050780),(1564,7121298995898701807644),(1565,12147736700),(1566,27649843304),(1567,3088665),(1568,4464580457792821968904),(1569,13134568226422474448964),(1570,105565263986752),(1571,12147720299),(1572,626468390599044454747500437649),(1573,7121267453655523967006),(1574,1396149423549374502),(1575,99135754491495030974652441),(1576,1261048030589878297),(1577,1026940575633997924),(1579,128655813984433),(1580,968378385771577503),(1581,106114751381520),(1582,1603340298196131908),(1583,11437229051169768464409),(1584,104465886789671),(1585,70730204196258027646017668),(1586,127558852468911),(1587,118761685573767),(1588,869298094457880751),(1589,972895730502393991),(1590,99135754586070623149162501),(1591,89464348038150891455676424),(1592,106115624304785),(1593,127558852591655),(1594,108202919607636519910301769),(1595,70126220906306276918108296),(1596,8523368657784785150088),(1597,14094388902450336088115),(1598,9150566960191495544952),(1599,2941239),(1600,1932061834005889032),(1601,1896033036986925064),(1602,122060219670551),(1603,815243900054609960),(1604,70125667467949770584162437),(1605,8560329690579020873862),(1606,8560262142083443769477),(1607,2924853),(1608,767589927709886204974876516390),(1609,7895918079571503816727),(1610,107599010100150317097787465),(1611,139102919516314),(1612,2990405),(1613,3456759802610970293228846808983953707041439748),(1614,16711876777),(1615,9150566960191495512184),(1616,228700566265878),(1617,6247153013599625744691190539935750),(1618,104465886920727),(1619,118761148981407),(1620,1035950524204638342),(1621,972888032578576517),(1622,4381525421418350378097667254435984),(1623,32644834507279763912695876),(1624,309517654655852345189688967228),(1625,972895729294188692),(1626,99135754586077220420763656),(1627,32704555890997843541900107150508521062232009785348),(1628,1035941177416278153),(1629,8486475169636828758153),(1630,14429708441),(1631,108202919607636520111628361),(1632,1044961021591658672),(1633,1950149352387682354),(1634,999917878961954969),(1635,139102986404013),(1636,972895730301067417),(1637,1035950523265114246),(1638,8486475169636828758150),(1639,16711983320),(1640,1540282755446136863),(1641,1261055728110739464),(1642,118757524668551),(1643,1540282755445891091),(1644,227055460081686),(1645,6752265023136403062824),(1646,968358042658701438),(1647,12618036868861838041110),(1649,37480722203628425615786021),(1651,272378244514564324466885181462),(1652,12654934865557425012774),(1653,3837377684775725768740),(1654,10478448742390829416477),(1655,129757942980784),(1656,227064117125142),(1657,990910679707410633),(1658,14899937481),(1659,14899929289),(1660,186923352809557),(1661,1540278906014588953),(1662,3088695),(1663,15385156583352495956021),(1664,3394583752916427022358),(1665,1071984270166843593),(1666,756674014751826021),(1667,972888032712794247),(1668,954862087519248519),(1669,972895727280898183),(1670,22817710147),(1671,23019331688),(1672,16712007895),(1673,136904097628313),(1674,187470759501874),(1675,675609217633533982),(1676,122060556394697),(1677,1044961020786090148),(1678,972888031773270166),(1679,110512261243030),(1680,65289853509024612403519621),(1681,586853704731496090487578239174),(1682,14899970193),(1683,981901280825409620),(1684,118761685901462),(1685,311992929939422357805041467422),(1686,4649007398022665568286),(1687,2576128490155799620174094440783916),(1688,7261830578286269596025549368918022),(1689,11437553313092724842521),(1690,487301631484059930168359232224634370834436),(1691,8191327260058758406294),(1692,1053962173599522951),(1693,1860038328989442073),(1694,999917878961578119),(1695,1261024940040331286),(1696,1040457421293019305),(1697,549493034635927602),(1698,11437260579116945760281),(1699,15975272215088604815391),(1700,129757942775889),(1701,1697904891965882375),(1702,186923755413577),(1703,14765719757),(1704,170980367065110),(1705,3468379733113528819743),(1706,10330505461644010897425),(1707,8560081976655523029127),(1708,1387177408264028189),(1709,206716306792489),(1710,18858582120),(1711,544992731664162838),(1712,31133566520765789206003734),(1713,1540287703248609302),(1714,255046176679795867854066466838),(1715,107598235323386772274618404),(1716,16711868585),(1717,207260089524232),(1718,96766755192968),(1719,66527433556053),(1720,20871848040),(1721,4464580470438883541014),(1722,1261023840260202504),(1723,70126220897290830721892486),(1724,574474001590606476477851811974),(1725,16712007893),(1726,118761551691933),(1727,14295834781),(1728,972870438513442949),(1729,14765596825),(1730,139103791849648),(1731,14765711561),(1732,1396163716931960851),(1733,10773348927599706152964),(1734,972895729159970963),(1735,544992735825420310),(1736,117108257226888),(1737,981897982155661433),(1738,762608847596237702230106873897),(1739,86869808193566),(1740,981897982155816976),(1741,14899847325),(1742,126041880375620437686001705),(1743,4464598511778850578473),(1744,1040451924943102153),(1745,11437553330685045162015),(1746,1540281106178498585),(1747,169337474687026),(1748,2576128491667288936085707345477676),(1749,169328817692725),(1750,1053962173599064197),(1751,1540282755445940231),(1752,1071983720276615337),(1753,8412679160296561352741),(1754,71335183682455599869984942),(1755,7383678546517717019819654160678953),(1756,247607956756593339174915981316),(1757,138555176222820),(1758,3837386693624247951396),(1759,423386197419884569),(1760,1139541563179376841),(1761,262470492037476332790507159556),(1762,1053948427489362077),(1763,2535603288354815964802786764693554),(1764,113945317250806005604073494),(1765,98964436099124),(1766,1139538264443134128),(1767,574473396647973219810510053400),(1768,1387164214124494889),(1769,1044931881915957381),(1770,4685720721840870236185),(1771,60453006406309093826953241),(1772,711654505246302225),(1773,120960709165209),(1774,589330189420618157237992784041),(1775,1540300897388191817),(1776,423386195876372505),(1777,423386198090965017),(1778,864795044384989340),(1779,1387144422915194909),(1780,17614096571487847391846150224063021060),(1781,66498890031625530464845957),(1782,11437373172956055117849),(1783,1540300897387798553),(1784,2150187984958800258232302042628102),(1785,117108257128581),(1786,74961592161385315866706065),(1787,1932061284518535190),(1788,963883583378350217),(1789,25300795477),(1790,36573843357957120254713887),(1791,138551350992960),(1792,1391629329234075670),(1793,89464348029142593159110664),(1794,972894627769155717),(1795,262474118076930293647676858374),(1796,6247244621162532862840330309115910),(1797,762603103169254499858438758406),(1798,89467521238446478192877576),(1799,8117540287059636330629),(1800,9297834621267735920670),(1801,6004321182859828938078344638955526),(1802,995408780232728640),(1804,122060556279953),(1805,12618000836215991435318),(1807,579421832443704357600170639412),(1808,89464606297067675128766472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27b449788e51845 0x2092067c3d71296 0x2784317862d0606 0x9d6280815d1852) (w 0x11a414cc57d126d 0x166a15cc92f122a 0x10d46278535098a 0x13e408584fb102a)) (q (w 0xf5c4a5857702a6 0x27b427380cf04ea 0xf5c2a68cf91296 0x33e27684ef090e) (w 0x5740328e1910c5 0x15dc13acac10572 0x121c1eb854d19f2 0x33c2d484ed09de))) (q (q (w 0x20cc51088390f66 0x1a3c418883b0e2e 0x206c31e42b98d1a 0xc541818663113a) (w 0x367c0fd85ad0622 0xf5c3fd86eb0572 0x33c27684ef090e 0x20cc51088390f66)) (q (w 0x1a3c418883b0e2e 0x365413a42b98d1a 0x121c06785a90572 0x13bc67c854d07ae) (w 0x20ec375871709da 0x1ecc41888331442 0x1a34025868f1072 0x24d2067c0730aee)))) (q (q (q (w 0xa643f542759b96 0x33e4002892f0132 0x121c0398c310362 0x1c5c0ae83ef09da) (w 0x20ec4198a2109de 0x33c02f804b0d1e 0x25a44b08da88133 0x1d042e88e128533)) (q (w 0xac45238701095e 0x236a15cc25504b2 0xa6415c894917aa 0x19d418083bd051a) (w 0xac404c8311062a 0x13ec12a8259043a 0x6c4243801f020a 0x13bc67c8cd302ba))) (q (q (w 0x402f8c3109da 0x1c5c03980cf000a 0x288441d86eb0eaa 0x1a3c4188a771066) (w 0x20542058468800b 0xf6408a810b122a 0xd540ff831480e7 0x33e00289aa8133)) (q (w 0xddc1e78b9718ad 0x15442a788a71232 0x240406783a909da 0x363c08888c5022e) (w 0x1a3c4198a21000a 0x182462441b1805a 0x7fc3af82af179e 0x66443083151b56))))) (q (q (q (q (w 0xf9c484891303be 0x18244ec4299805a 0x156c14c816100aa 0x2a8c48886cb1232) (w 0x20ec37587170362 0x13b424383e11226 0x20c44f684fd0812 0x1b7c0678111118a)) (q (w 0xf9c48481150216 0x13bc1f789150fce 0x1a3c4198a2111fe 0x14482804b1b1e) (w 0x49a0d8c0051236 0x153c45389190c7e 0x121c48980730aa2 0x1acc48c4299921e))) (q (q (w 0xa6400f83150d02 0x13f406781b1121e 0x27b441d86eb1b1e 0x23fc27684ef1062) (w 0x12c34788331442 0x15dc617404b800a 0x13e4273804b019f 0x20cc51084ed0a9a)) (q (w 0x12e34681530d1e 0x247a0d8c6cf1115 0xae63678299988a 0xae21dec6cf123d) (w 0x1a144cf42b98d96 0x228c21bc54d1b06 0x34e40078e1e88ef 0x14bc47885a316be)))) (q (q (q (w 0x228c23b8ac1126a 0x153402585370a9e 0x11de01683e70b52 0x122e15c804b1145) (w 0x18ae30484df08ad 0x14bc0dcc1b91185 0x30ea331c1051342 0x1bce15c89370572)) (q (w 0x1b8c06f86a51049 0xec2d2841508d2 0x260c31589d48d4b 0xf9c2d483e11456) (w 0x20c402581c30d4a 0xfbc20484870d1e 0x1a3c41889ed09fa 0x122c37984771b1e))) (q (q (w 0x288427784ed0572 0x228223bc68f1066 0x207a245c8870d0a 0x5b407586a580ee) (w 0x2ebc2978cab02d2 0x363c08286f38d0a 0x360c56047878b52 0x16a4025848b0f0e)) (q (w 0x3cc1b78bda8917 0x228c49b88c30f0f 0x11dc2458b290d96 0x16a4276854d0096) (w 0x1a3c4198a2109de 0x9dc65b875288ef 0x18b441280df0012 0x11dc317846508ce)))))) (q (q (q (q (q (w 0x12c0e183ef07ce 0x121c53b883b0efe 0x20cc51084ed09de 0x20c44f684fd0076) (w 0x8c213bcd8f0d1e 0x1d5c3dc87350e86 0x119e36788a288cb 0x62c23bc6cb1141)) (q (w 0x228c44b88870a9a 0x288427684671116 0x266a0c5c68f1066 0x8c2233c825063a) (w 0xf6c23e87350e92 0x2aac2a881b88917 0x26842978487082a 0xe841398bf88373))) (q (q (w 0x198c17181e30d42 0x1da4231806d104a 0x4140dc841b0462 0x46c49b879f01be) (w 0x70c01d8815023a 0x1e643cb873f0f12 0xfc43d086f10e7a 0x14ec232406d890e)) (q (w 0x21d406f848b104a 0x1cec29d84668373 0x1b7c23481e388fa 0x103c0dc811d0dc6) (w 0xa64036840b0872 0x1b601d84870386 0x6ea14cc5510c05 0x2cc0eb8b2d0706)))) (q (q (q (w 0x1c1c37b855b024a 0x1ee42348a470fba 0x6ea059c1c30eae 0x4940eb838302ea) (w 0x1e8c38086e10ab6 0x105470987410e8e 0xec14c80b3095a 0xb7c17182550562)) (q (w 0x28ac31540b384b2 0x2cc11289d51342 0x7c12a8969126e 0x1b400183e90036) (w 0x1cbc3aa87951b1e 0x102424383e11076 0x1a3c41889ed09fa 0x2a9c40a406d8572))) (q (q (w 0x2ce4f0840f044a 0xa661f4840b1b85 0x13bc15c80fd00d9 0x1a3c4198a2109da) (w 0x1b602582770316 0x209439e85cd1335 0xfc406f853b0f42 0xec24388151556)) (q (w 0xb7e6c189248573 0x154436483811872 0x253a1c1c54d0a76 0xf4c1b88b3d177e) (w 0x96416b82df0743 0x41415c8465803e 0x363c2a6883b0eaa 0x27b427e8415081e))))) (q (q (q (q (w 0xe7215cc68f1062 0x94c102827104de 0x17241c186c905ae 0x20943c4873d0b9a) (w 0x46c29d87990f42 0x278455583f101be 0x103c20a82b90036 0x121c428883b0eaa)) (q (w 0x20c44f684fd0076 0x8161da8d8f0d1e 0x1e8439f873d0461 0x9be23283f10f32) (w 0x9bc1f4840b0371 0x20ec3aa81051062 0xec243854d0d1e 0xed43428e108373))) (q (q (w 0x2494297816c84df 0x10e44f0811b04de 0x41410281b900aa 0x27b427e803b090e) (w 0x6e66c7868f1062 0x78a102cd83133d 0xfa414c86e30dbe 0xec08e80b313c2)) (q (w 0x10dc16f41e3890e 0x20ec3aa81b903c6 0x20c44f684fd0a9a 0x25420dccd8f0d1e) (w 0x46c68b426f8662 0x362c39a86d304e3 0x70c12b8255003e 0x278215cc03b020a)))) (q (q (q (w 0x9bc10e82b904e2 0xec24381050386 0x21a44f34271876a 0x7c12c82d7126e) (w 0x4740f189e1102a 0x1d540e181b904e2 0x13f401d84871076 0x363c347883113da)) (q (w 0x23cc1b78a568373 0x24dc01688c301e6 0x6e42a686cb03c7 0x1b40dc8b290096) (w 0x13b4277804b0316 0x9dc34788331442 0x62e36789de80db 0x9dc036897f125d))) (q (q (w 0x10541108a4680db 0x9c619d88248373 0x179213bcc47125d 0xe9c14342b98482) (w 0xb7e016832f0746 0xe0e317862d1049 0x1b21cec7411c25 0x194c36444378616)) (q (w 0x169a231c4630d36 0xb6c3ad44658d9e 0x119e36589da85b7 0x122e0fa83550629) (w 0xef20d8c04b0361 0xa3418a43bd886e 0x1a045a245a783ea 0x15414782588b9b))))))) (q (q (q (q (q (q (w 0x257c0fd883d1b6e 0x137c31583f108b2 0x1b3c2e684350a5e 0x1fec41d86eb0eaa) (w 0x121c1f086a30812 0x20cc51084ed09de 0xec371881b0f42 0x1a3c41889ed09fa)) (q (w 0x2572301c1c31b1e 0x7ec1a686cf1486 0x180c1818311061e 0x13b42a6883b0dd6) (w 0x180e34788331442 0xa64139839308c5 0x208440a80b313ee 0x28ec37181fb03ea))) (q (q (w 0x1d543bf82ff023a 0xec428883b0dd6 0x363c41889ed09fa 0x288427684ef090e) (w 0x290a231c68f1066 0x1b3c18a895d069a 0x153430181f907de 0x20ec37584ed09de)) (q (w 0xef434788331442 0x115a0d8c04b0362 0xef629784df0c2a 0x1f60fd807d1079) (w 0x118a301c681112d 0x198e51d846383f2 0xe6c36482b51c41 0x7d441283010eb6)))) (q (q (q (w 0xa64709847d0a76 0x1f440a89e1081e 0x1fec41d86eb0eaa 0x13b4277848710a2) (w 0x206c36c88331442 0xec36b87410dc6 0x1a3c41889ed09fa 0x2f2c4a442b59b1e)) (q (w 0xad451646a1805a 0x27b427e803b0386 0xad66c7868f1062 0x290c0168b411289) (w 0xc3c0fd86e1869a 0x1bac15a83030622 0x13b42a686a31076 0x1a3c35088331442))) (q (q (w 0xfbc37083148d43 0x20ec37586a103f2 0x2884276854d09de 0x118a350c68f1066) (w 0x1a8417f8a3b0706 0x20ec37588310386 0x2f2c4a244638d1e 0x103c70946a1805a)) (q (w 0x7d44fb46e18872 0x12c23146f185fe 0x1bc20d8c06d0362 0x1b2c49a446383f6) (w 0x10de0d884370de3 0x238215ac6cb0569 0xd34365894f15d6 0x1bde181811b061e))))) (q (q (q (q (w 0x1b2c1b1c55106c5 0x1d0c3c18e130372 0xac42d3875b0dfe 0xc5412a82590602) (w 0x1d540fc801b0622 0x13f401d883b0dd6 0x121c6c7883113da 0x20cc51084ed09de)) (q (w 0x1bdc15a47018d1e 0x70c23283b50e02 0x119c41d86eb1b1e 0x1bac33142b58d1e) (w 0x119c15a868f1076 0x12c0e181b1086e 0x6e43a18e128363 0x272a0dcc2550eb6))) (q (q (w 0x10de4f382b58d02 0x7ec40a82990a9e 0x1f440a4663890e 0x198c18a86e10d66) (w 0x1b8c36b881b0e82 0x20ec37587550386 0x13b427784870ff6 0x13f401d88331442)) (q (w 0x363c347883113da 0x279c52189ca8cc7 0xc3c0fd834d0d66 0x1b862a683030622) (w 0x1bfc0dc878306c5 0x1acc2d382b1077e 0xc5412a82590602 0x198c0fc801b0622)))) (q (q (q (w 0x1b8401d84870386 0x13bc41889ed09fa 0x1bac4198a2109da 0x363c347883b0eaa) (w 0x102c1f841b993be 0x1f743f187570f3a 0x1da2158c4870ab6 0xd8e205840f0ec6)) (q (w 0x2aac3cc841507b5 0x1ab4412836307e2 0x1b21dfc4870562 0x6c60d8804b0372) (w 0x6e64518a2b02d1 0xf6e2aa854f0f71 0x22da16dc2e105b5 0xef44ab45a78ae2))) (q (q (w 0x2512331c88b12ba 0x1b86016892b16ba 0x78e2a681e31145 0x255c4af8a290c55) (w 0x11844ee46f79116 0x13263e184c888c3 0x121c14c87690e05 0x28ec27684ef03f6)) (q (w 0x1c0620782ff0706 0x1b7c41888331442 0x1c0e347883b0dd6 0x13b427784871029) (w 0x14ec19d87be8e0f 0x12c0e187028677 0x28ec0fd87068a77 0x47402581c30a76)))))) (q (q (q (q (q (w 0x288441d86eb0246 0x28ea29dc68f1066 0x1bac29d870383f2 0x279a29dc68f1076) (w 0x14ec036473d8d02 0x363c41889ed09fa 0x2282036c1b10d1e 0x1a844ae41b18c06)) (q (w 0x1f2350c6810a77 0xc0c371807d9036 0x2ad44a8478387de 0x25a43c4c02d1186) (w 0x267c26286908f17 0x34946c1859f10f6 0xf8c20882988d23 0x1e5e2978cf48533))) (q (q (w 0xd5c40c87df08c1 0xc542de863d1836 0x13b441e8cf90916 0x15c46c1479d83f6) (w 0xde01b8c348f47 0x140401c803304a9 0x1e7421b4037806e 0x1bac036804b0386)) (q (w 0x20cc3fd8a211076 0x1a044ca479d8d1e 0x1e76367879c8f7f 0x1394267804903a1) (w 0x23842cf83a90262 0x1a844b388a1129e 0x10dc2c084ed0a9a 0x16f43c146a18aee)))) (q (q (q (w 0x7ec27684ef0622 0x1e7435081fb006e 0x1d54036804b0386 0x1fec510883b0dd6) (w 0x1a3c41889ed1066 0xa601482a48b7b 0x111a152c7750ba5 0xd6c18a45d380b6)) (q (w 0xc0c37146a183ea 0x140408e86d28f07 0x121c2ad82b10fba 0x1e7608e86fc8563) (w 0x209425785d70ed1 0x1ef43808469043e 0x1c1c371846303d6 0x65c3ce80090dbe))) (q (q (w 0x29dc3bf883906a2 0x352c41883830e06 0x121c17f830f19f2 0x20cc51084ed09de) (w 0x20ec3758a3b03ea 0x13bc67c82b10d1e 0x27b44198a2109da 0xe0c41d86eb0e06)) (q (w 0x1a3c17f8d4b1062 0x12c0e185bd00da 0xac60fd8a3a8013 0x20ec37585bd0012) (w 0x2d242eb40098d1e 0x1fa408d82210b06 0x1d6452386e30ece 0x111a2dec4690f72))))) (q (q (q (q (w 0x11f41f885d70496 0x1ecc4188a770f42 0x122431d47019072 0x222c3cb89568913) (w 0x1b2c368878a8c77 0x1a3c4198a211652 0x2884594878a8f43 0x1e863d080088f17)) (q (w 0x1c023dec1250a01 0x47425284af0dc6 0xefc41285010b7a 0x15540fa83530d5a) (w 0x13bc51d8cf9061e 0x2ca453b89ed09da 0x1bac38188331442 0x352c41883831076))) (q (q (w 0x175a1dfc68f05fe 0x70c1df45bd844a 0x1e84004806d0096 0x20ec37587a10562) (w 0x10e411840098d1e 0x1b8c06f85011ac6 0x2a3c137423187e2 0xef44be426f9146)) (q (w 0x207a1d0c4090742 0x2f7c09a812b10d2 0x253c434891c877f 0x1b8461783a1077e) (w 0x13e434684090cc6 0x384c2e1825905ae 0x1ef40e187630e8e 0x66c1e1826f0b02)))) (q (q (q (w 0x15344f685770ab6 0x1d743f187590e0a 0x95410e81c304b2 0x74184833f0672) (w 0xc00f83e90036 0x1d1c3cc82310032 0x1d8c3ab84690e76 0x1d544f681c309ce)) (q (w 0xf8467c883b0e52 0x288427684ef090e 0x384a118c68f1066 0x1c2400f801b0e8a) (w 0x174406f8125145a 0x12a4257857f0a02 0x27b433a81c30462 0x13bc41d875514ee))) (q (q (w 0x37e34788331442 0x174a092c73b02d5 0x1d8c1f884a9094a 0x401b81250f3e) (w 0x33e424380df000e 0x28843d984ed09de 0x20ec41988390eaa 0x12c4f681c30d1e)) (q (w 0x9da003c00900da 0x1c61e40df8012 0x46c37e400781be 0x1b3c21b40df82e6) (w 0xfc43cf873a824b 0xcc01c84471336 0x425484a50a02 0x266c01c85008067)))))))) (q (q (q (q (q (q (q (w 0x2aac39d841100b6 0xce00080330ec6 0x6c12a821d04dd 0x37c3718019003e) (w 0x24aa0b5c1c30b06 0x2c62118c6850d02 0x23844b3826f8752 0x160411888a1129e)) (q (w 0x11a44dc87e902d6 0x121c01981250eb2 0x28842778cf909da 0xe0c41c87b31066) (w 0x1d5441889ed000e 0x1b4004868f1076 0x49470d804b0386 0x1b4347883113da))) (q (q (w 0x49609a881e800f 0x15ec2bf80331b85 0x272c344893682d7 0xc263cb88b084ef) (w 0x37a19fc6891391 0x37e3d9816b060e 0xd8c0b5c6c71049 0x47418385010642)) (q (w 0x24dc2be84690dc6 0x1674297892507d2 0x70c443892f0066 0x20ec3aa877f0aee) (w 0x20e43d9883113da 0x13bc243854d19f2 0x1a3c4198a2109da 0xfa4059841a86c7)))) (q (q (q (w 0x1d6406f87a50006 0x14044ef80331372 0x1d5409085810afe 0x1ecc41889ed1076) (w 0x13bc2438cf91072 0x1a3c4198a2109da 0x2ce08e8bf08007 0x140206fc30702d6)) (q (w 0x6c12a841b063a 0x2094371801f07d2 0x15f44f6876901be 0x7c00d825482d7) (w 0xd8a18ecd890dc6 0x12a434843638d0a 0x20e43d985771a56 0x7a40cd43a193b6))) (q (q (w 0x7412c828d05c2 0x1b8c6d4801f0036 0x37c34e83410d9e 0x87c112876902d6) (w 0x1cc43d2871b063a 0x1d8c3ac875d08d2 0xcc1d0857d1372 0xc1b189db1142)) (q (w 0x13bc67c854d090e 0x1d543bf81c309da 0x20cc510883b0e52 0x20e43d9883113da) (w 0x243c240038d1e 0x37e2af8c0e8067 0x1b3c4f386850065 0x5ae01682868067))))) (q (q (q (q (w 0xe920f4c02d150d 0xb455e4287805a 0xb860168a36851b 0x2b2a18ec02d06f5) (w 0xb41b34341805a 0xd9e0168aba86c7 0x28021bdc02d16b5 0xb45ae43a1805a)) (q (w 0xefe0168b40874b 0x53a1e1c02d1721 0xb45e7414f805a 0x3e016800e886f) (w 0xbca21cc02d16b1 0xb400942f3805a 0x5601680148027 0x23f22adc02d1891))) (q (q (w 0xb462b4583805a 0x175e0168bca8ba7 0x318a331c02d1569 0xb452b4691805a) (w 0x1ab60168be28d3b 0x34e2363c02d1465 0xb46d646e1805a 0x69e01681a68dfb)) (q (w 0x3712380c02d183d 0xb46ee4703805a 0x26e016809a8e0b 0x8c2016c02d1589) (w 0x9c2118c2490012 0x1b2c13b4271860a 0x37fa13bc2490012 0x2ca40f147098462)))) (q (q (q (w 0x1a3c4198a2109da 0x1c241248009000a 0x1c26007882e83c7 0x78e11881e313cd) (w 0x78a118c13f0655 0xc00341e38d96 0x24036800503c6 0x9dc01940038492)) (q (w 0x2b02001c0030492 0x10aa003c8870f2e 0x34aa019c0031bf6 0x78e6978a470722) (w 0x18ec61787870611 0x1a3427c84e7000e 0x16a42a6806d0aee 0xcc12480050012))) (q (q (w 0x2884277800307ce 0x2ca4001842b1066 0xc21588331442 0xe5c6d440078da2) (w 0x207c2978caa8067 0xc2621b83cc84ef 0x2ebc094812f04ed 0x22845bf84ef0de6)) (q (w 0x288400385a909f2 0x1b4001842b1066 0x1e3428249000a 0x221c2ce852f16d1) (w 0x15dc0028009000e 0x28846b7854d0b52 0x1b4001842b1066 0x102431540038492)))))) (q (q (q (q (q (w 0x3c00a8828800b 0x2600a881e800f 0x1b626a84cb181d 0x3c00a80131055) (w 0x18ee3cb89a084ef 0x12e001804b1109 0x382379c2f90719 0xdbc51a40e182e6)) (q (w 0x1cee17383628e63 0x10fa3a2c2ff1a95 0x53a3abc4a9094a 0x358a3acc2f91686) (w 0x182c4ea475d9426 0xb444f68d6305c2 0x25441a087c50242 0x28d45a18abf07a2))) (q (q (w 0x220c4d082f9074a 0x1da6001891b0b52 0xd0418b82c904c5 0x1d417c8a3507a2) (w 0x1da407580f71046 0x2d2a3b4c0031236 0x1c223c3c0890c42 0x1e7e00a87098026)) (q (w 0x1e8630b820b1a35 0x1e961078a730681 0x19bc1f08055089d 0x9b2227c7a104da) (w 0xf323dec40300fe 0xda436347c397fe 0x3c00a87ee8fbb 0xf341d186c68fbf)))) (q (q (q (w 0x1b1c5f047e387a6 0x1f8c3f4c369086e 0x20662d285b88fd7 0x22410c08708b5) (w 0x1d7a004c00f0026 0x189a1aac34f06aa 0x21564cf86278a5e 0x1402434c63f0b81)) (q (w 0x14bc3c348758822 0x22762d285ba8f0f 0x21d2472c4c5160d 0x188467748fd8246) (w 0x266e6878cfa92ff 0x26ae4558cfb10fd 0x28844f6806f1851 0x20c441c877f0e2e))) (q (q (w 0xc347883b1066 0x220c4cf49dd8242 0xdbc34e49e19232 0x34aa34ec0f311e6) (w 0x35bc29c855513ba 0x189a479c99b0952 0x258c695499b8812 0x1e724eecd6f0a72)) (q (w 0x7c36c80b3067a 0x1d1417f831109de 0x20ec375877f1072 0xcf638f88331442) (w 0x1be03781171851 0x13ba38fc1111a7d 0x14e4695879d890e 0x1f9c19e87e093ef))))) (q (q (q (q (w 0x288429c89f708c2 0x74c6af433d9066 0x34744ab44618222 0x1d5c4fb47e19452) (w 0x20e43d988331442 0x1f9e08f88748eaf 0x13bc18783e90f05 0x70c2bf84690fce)) (q (w 0x1f9e27085a08f07 0x1bac17f86b3061d 0x5aa43ac68f1076 0x34c24fbc3af075a) (w 0x2a3c0b64a018b4a 0x28ac4d08aa10112 0x28b66a089d49427 0x3f46b785590f11))) (q (q (w 0x28ac68e89a081fb 0x1a7443a89369467 0x1564461854d12d2 0x3f447988a31ade) (w 0x1f8a07ec6d1131a 0x1f741c6469d86ee 0x118447187c30fbb 0x246c4b4869d1186)) (q (w 0x254407e89e70006 0x3f461d47c39146 0x21dc1f782b490eb 0x13bc4c680fd13ce) (w 0x21de34788331442 0xf1414980c7012d 0xccc0be83810336 0x1b6411d86f50e32)))) (q (q (q (w 0xc542e8801b13aa 0xd5c33a830102c2 0x42c43b8de703c2 0x12bc2808105022a) (w 0x13bc24389dd0952 0x29dc43a893712c6 0x1bac3948a2113da 0x20cc41887950e2e)) (q (w 0x228c3e1868f1076 0xc48d8d6f0a72 0x25a2063c951131a 0x26e20bec9510fd6) (w 0x28ac2ce419b8f3a 0xa4e2ab83570f06 0x121c46187571425 0x263429c8d2d0aae))) (q (q (w 0xa4c4c6819a895f 0x14e42a68577095e 0x288441d86eb02a6 0x1a3c41889ed1066) (w 0x31c0be8875126e 0xc48d80fd13ce 0x1a044c1419b9ade 0x230c50984350eae)) (q (w 0x1a3c0cd857f131a 0x246c07e89e7018e 0x2752149cd6f0006 0x19d461684af950a) (w 0xd5c4b88de71946 0x15fc28081050526 0x27b453b819b0952 0x1a3c41d88310dd6))))))) (q (q (q (q (q (q (w 0x54c0be8875126e 0xc48d8951018e 0x31e07e89e7131a 0xf320bec18d12d1) (w 0xe241c089691b4e 0xe820cdc2ff140a 0xc3c4b48293869a 0x66c471833d1bce)) (q (w 0xbfc41d877f0dd6 0x31c43a89370d1e 0x31e6b7898d01fa 0x257a07ec01f1545) (w 0x288c30883ef1546 0x45c6c7419b92ae 0x16c419d8824867b 0xc4418786990dc6))) (q (q (w 0xf843c3433b89de 0x137c310866c8a73 0x496092894e8ba3 0x1d5e2a8829909dd) (w 0x3823c1c01f0e0d 0xcec3c140e18606 0xcee27784ed0622 0x1e565d78d4113a5)) (q (w 0x255a3ceca8512bd 0x4c3ef47c38c4e 0x21d668f899e8fbf 0x253a43bc013000d) (w 0xe8c0b547958f2a 0x258e1e58c6911e7 0x363c08281111895 0x31c451833d12a2)))) (q (q (q (w 0x1da44e249dd92d2 0x1d6446188e30ab2 0x279c001891b0e62 0x246c4ee893702fa) (w 0x370a0bec9690006 0x103c257476987de 0x1f4a257c0031236 0x254425784fd0f16)) (q (w 0x13b42a78298895f 0x28844f684fd09de 0x1a3c08e88331062 0x414519898d095e) (w 0x246c4ee80c71b1e 0x2efc21b42998006 0xf9c6dc44af8fc6 0xc3c277801f0522))) (q (q (w 0x20cc3758a211476 0x1a3c3a2811d1076 0x279c257895105fe 0x363c0828a330532) (w 0x31c4b489dd02fa 0x5f64c680031236 0xa6649b8c3b0da2 0x79430d882110f9)) (q (w 0x6c1f781611396 0x28b44c1401b87c2 0x186e2048435081e 0xc742c68573181d) (w 0x2643af82af0b3e 0x1b400d87070dbe 0x102446189b90a6e 0x26844f384870a9a))))) (q (q (q (q (w 0x13bc30d833b0602 0xc48d833d12a2 0x1b4427e84150216 0x1bac14c8d6f131a) (w 0x20c44f6811111c6 0x20ec38b88331442 0x5f46c781150d1e 0xc5200dc0c71146)) (q (w 0x6c1ab855101fa 0x31c6c78115131a 0x20c44f6883b0dd6 0xa642778d6f090e) (w 0x228c34788331442 0xfbc3d5401b82fa 0x27546a086111396 0xf8430d89a10036))) (q (q (w 0x35bc36884ef090e 0x28844f684fd0812 0x20ec41988310e2e 0x228c19e89510d1e) (w 0x2634001891b018e 0x266c27e401b82fa 0xc313891a80db 0x27b427e84090036)) (q (w 0x2684063868f1062 0x260c368873c8037 0x2884277801b086a 0x6e0be868f1066) (w 0x321a063c2b7045d 0xc47f801b0006 0x5f611d832c81fb 0x228214cc6cb0035)))) (q (q (q (w 0x27b4037433b831a 0x20e43bf87171442 0x1a3c41d88331062 0x186e18d80210c23) (w 0xa641d2818d129d 0xc19d861b01fa 0x184219dc0fd0532 0xcec62246118006)) (q (w 0x1f743f1433b8532 0x231c308891d0c37 0x248448f8887126a 0x6c2c080fd0676) (w 0x8ec54046118532 0x1da444b473d8466 0x1e2e14c8c448ed3 0x1744548873d13b1))) (q (q (w 0x19c1f089250c42 0xbe40ac84ef00aa 0x1f643e987171442 0x186c463811109fe) (w 0x1a7443188a903be 0x247414c89350d5a 0xcec48f8887067a 0x2dfa19dc0fd0c22)) (q (w 0xa6427c818d0eb2 0xa1a308c78b01fa 0x1cf61e683d305de 0xdd41b486c7029d) (w 0x1bc4410c73d0fbb 0x1604308891f118e 0x23ca308c0fd0036 0x2ecc19f48f3874e)))))) (q (q (q (q (q (w 0x1b1c1d2814f17b2 0xdc41b6836513c2 0xc3088299146a 0x98a19fc0fd0676) (w 0x207c363823500ea 0xdc41b28b3d062e 0x3ac07b8299146a 0x1e2c19d80fd067e)) (q (w 0xcfe31a8ad0862f 0x1e2e25781211239 0x98e13188dd04d5 0x24ac50586170ccd) (w 0x1e2e082878a91bb 0x10dc16883e711b9 0x13bc1e983d1124a 0x153451082f91b06))) (q (q (w 0x1e2c27f8b390fa6 0xa6449a8821118e 0xcec3088317123e 0xaec11740fd81fa) (w 0xc5e2978d06845f 0x37a219dc3e909dd 0xf9c614461187d2 0x23ac500478b89de)) (q (w 0xcea46ec8971132 0x2bc219dc8331442 0x16343cf48eb88fa 0x1b3c07e499b8b0e) (w 0x175c46540fd8036 0x14ec4e449c591c2 0x257c30d89d293bb 0x139c61749e1950a)))) (q (q (q (w 0x208449c4a0189f2 0x278620789e09427 0x288e450861b1115 0x6a515c4cf0b3d) (w 0x186c5d74a2d8d9e 0x27dc1974a33956e 0x1b3c51981310f42 0x4c468f829907c2)) (q (w 0x2712519c01b12e2 0x28cc14c89c58d9e 0xa32519c01b0b02 0x1b3c5094a3785f2) (w 0x28cc4648299129e 0x30ba509c01b0b02 0x284c6b78a338a9a 0x15dc34684f909ce))) (q (q (w 0x2ef41d483089427 0x28b448081311206 0x12c46282991232 0xc2bb85811426) (w 0x198c46043098036 0x1e72516c4af1427 0x2a144e9479d8d9e 0x414207879d095e)) (q (w 0x21d425787e08f3b 0x257a3cec1050f3a 0x14ec6a088b90d3a 0x271409889e08fc3) (w 0x1e543f0875701c2 0xf5c21a83e7081e 0x284a070c4090d9e 0x175c42a47578bae))))) (q (q (q (q (w 0x1f4c51080e10f86 0x102436784ff0fb2 0x1192070c6cf0f3a 0xdfa2e6c6cf0b9a) (w 0xbe43d083d10746 0x1f8c3ab81910fd2 0x10d41f385cd13ba 0x255a3abc6cf07c2)) (q (w 0x175c10247958f0e 0x1f4c51087570f2a 0x6c36780e109fa 0xa6418480fd0616) (w 0x3864b883e10a9a 0xc746c282c71b81 0x16346098c09040b 0x18844658c2f0b0e))) (q (q (w 0x222c45689570222 0x219a18ec4f912ce 0x154043816103be 0x222c4ab819b13b2) (w 0x13f420483d707c2 0x18fc20a87688337 0x220467788990236 0x288c17c8a850c42)) (q (w 0x4141eb88a11122 0x1bcc47047578076 0x1d5c08884af0ed3 0x13f401d81050336) (w 0x17323cac5510337 0x1a7443f45cd94de 0x414516479d9142 0x1cc27e47c39b1e)))) (q (q (q (w 0x1a3c4188d8f13da 0x17343e185510362 0x121c21a83e907ce 0x86c13240738036) (w 0x27b40cd45cd9ba6 0x154441d88310e2e 0x1a34273831d0d1e 0x66e243854d0006)) (q (w 0x1f544058a8511b9 0x1d5c36f84fd0e8e 0x16a41f7811b023e 0x1e740d888810aa2) (w 0x121c1eb80031446 0x1cc6c7819b020a 0x25c4070801b0d9e 0x22920d8c3090532))) (q (q (w 0x27b434e861b0f2a 0x20ec41887690e2e 0x66c0d8868f0222 0x38436780731b1e) (w 0xa64184801b0006 0x2b0a039c971090e 0x253c4b884350d02 0x25c2070c29900e6)) (q (w 0x1cc070893f0a72 0x163403c800681c3 0x30bc6c289d90b0e 0x24e456182f90c42) (w 0x13e427386cf0d02 0xf842a6801b0d1a 0x232414c894f12e2 0x13f42048d8f0222))))))))) (q (q (q (q (q (q (q (q (w 0x2224347883113da 0x35bc184807301c2 0x1ce1488202800f 0x1b2c48185d71231) (w 0xc00389010d9e 0x1b8c47540078036 0x3861f483e70c22 0x10fc371848308d1)) (q (w 0x20e43d986110676 0x7c2d888148337 0x6c62778311090e 0x6c214ccd831211) (w 0xc6c01087450336 0x15f42bc8a210dd6 0x2cc41986bd0f6a 0x6c362832109f6))) (q (q (w 0x1a3c41d877f05fe 0x288427680fd000e 0x1b22059c68f1066 0x13ba0cdcaaf045e) (w 0xbfc6ef840f01c2 0x288418d80210e8a 0x27b427e801b1066 0x363c08e868f1062)) (q (w 0x38600380fd0166 0x2abc1148a350ded 0x9c436c86bf0eb6 0x7c1a682910f6a) (w 0xc4418781b107c2 0xc6c01082ff09de 0x12a0d8c4091442 0x153407081b10532)))) (q (q (q (w 0x1bac41987450006 0x6c367883b0efe 0x20c44f684fd067a 0x2cc6c7811d0d1e) (w 0x2884276800701fa 0x311a001c68f1066 0x1e001892f0d96 0x277a00dc0f31105)) (q (w 0xdea003c003000e 0x20c2025c7e30e76 0x2ce17f868f0706 0x276a070c18b0005) (w 0x1f2207ec6cb0bae 0x62e594855906be 0x3844b080fd13bd 0xc00380b31292))) (q (q (w 0x4fc09d89868007 0x358c50d8bc4800f 0x3865a689248167 0x3f63078d770bc9) (w 0x17920d8c7af0889 0x287a117c0fd168e 0xfe422c42998a5a 0x121c4dc430989aa)) (q (w 0xfb404a8a24863b 0x14cc68e433b8aae 0x4a40978986867b 0x1a7632c85e08907) (w 0x133c35fc56110d5 0x1bde2d0859d1b36 0x1cee2778add13f1 0x120a3a2cce919f5))))) (q (q (q (q (w 0x267444f8a111956 0x1d6e27285a28eaf 0x1d5e4ce87571a3d 0x26e23cac58d10d5) (w 0x1634515479d87da 0x1d5e0a987568f87 0x227c45f81e115dd 0x1d763ae8abe8f93)) (q (w 0x288438a86e71851 0x16423f0c7790efa 0x166420384b708de 0x1fa63c3862709be) (w 0x1e1c3f4856d080d 0x21562988c9c8fd3 0x207a43ac0751045 0x9a2441c07f00ea))) (q (q (w 0x193442548dd843a 0x212e2078cbf087e 0x1f62475c7790641 0xa8c1e947778eee) (w 0x2c10d49b9829e 0x358a4e2c29d01fa 0x2494496897d13de 0x23760f988dc92fb)) (q (w 0x9aa059c8350166 0x5241ac269138a 0x9a24e2c5610ade 0x60443549d98c3e) (w 0x27863d8844693bb 0x25924f7c5710b39 0x215c5924a1b8d9a 0x13f43ea86e71016)))) (q (q (q (w 0x288e20a857d0c9e 0xc512c6cd13c9 0x28b41d28964945b 0xc4a68a0d0006) (w 0x28944b24a578cfe 0x4845aa84e894df 0xf8420488df0ab2 0x1e1c3138757117e)) (q (w 0x32ba00dc4350036 0xf9c2d2884b0c6a 0x1f2c3d887c514ee 0x185c3d24757957e) (w 0x1f4c5108abf138e 0x237c2c0812109fe 0x267451a875913ca 0x1cc445f85590036))) (q (q (w 0x25943ac88de8037 0x45c59b8b388f4b 0x22fc2ac801b113e 0x137c0f4401b8e62) (w 0x1e92543c7870c4e 0x295c51689650036 0x6e0018a0d0006 0x170235fc56f0d7d)) (q (w 0x16da3d2c64107ee 0x19fc00d4a2d8d5e 0x295e0ef8aee8037 0x1d5c496823b045d) (w 0x19ec454892b0ab2 0x249430f84f90096 0x8be00189330532 0xd8c1e882c90d39)))))) (q (q (q (q (q (w 0x15426286da9543 0x26e4155826d0cde 0x15642c088c7029e 0xbe455088a90f02) (w 0x247408b8299124a 0x187c5888887045e 0x2ca551c0031266 0x2494496897d00aa)) (q (w 0xf4a059cac11256 0xbe449580b31546 0x8bc48e81170532 0x24cc30f8b11110e) (w 0x1b3448f867b0006 0x24d449b80031266 0x271438440b38036 0x19c223422f8ac2))) (q (q (w 0x5ac016869c8e13 0x24cc33c80b292fb 0x1e7a00dc0030036 0x358a059c55f0ada) (w 0x285e1f389c5942e 0x87413481f31b79 0x201c2228bc500aa 0xf9c2078be90f5e)) (q (w 0x2a8e0988a8484d3 0x13e44708b7f1bc5 0x15f420a8ce6954f 0x1c545348c28956b) (w 0x2aee3b5877313da 0x8ec07e4abd93d6 0x2af608b8abc81fb 0x4a609781291045)))) (q (q (q (w 0x87411d8bc513a1 0x183c3118996825f 0xc8c46e8a3a958b 0x271c3f08abb0c0a) (w 0x37b2302c2ff130a 0x153c52348dd8efe 0x16c42774a478aaa 0x278a565ca3b0b63)) (q (w 0x27940018aeb8d9a 0x21aa578c00312ca 0x69c2cf8181099e 0x136443541a79b36) (w 0x16744788587160f 0xebc1994b198b46 0x271c30b844e875f 0x209437583130b5e))) (q (q (w 0x62c17f87cf0f8a 0x25341558b290ab2 0xe340a789b9117e 0xbe41e9834d146e) (w 0x103c54289d0889f 0x27b40828b2589fa 0x2ca42ac87c51672 0x37e259ec663117e)) (q (w 0x23bc382866d099e 0x1b242e589d10c16 0x1dfc3da8857064e 0x13fc3ec87d30dce) (w 0xbfc090827b05a2 0x160459e894d0766 0x279434a844f11be 0xd1421a800309f2))))) (q (q (q (q (w 0xbe41e8838107a6 0x227c5088a86864f 0x6c0018327133a 0xc9e578800313c6) (w 0x163443586bf1a9d 0x3452227c6f70b0e 0x22fc2e5cb2906be 0xe344a682ff089e)) (q (w 0x76443c46f785f2 0x168c27289ff167b 0x4442c08b390a9a 0xc4f286f711be) (w 0x54c27c84350a6a 0x74c57746f789ce 0x6a5aac5591683 0x2b2c4e346f78dee))) (q (q (w 0x19043758a210f6a 0x13fc43587d90fa6 0xbfc2bb85870b1a 0x1b1446e4acb822e) (w 0x23762768b390f9e 0x45c5658c2f0a9a 0x13e4273838d129a 0x279434a82f902a6)) (q (w 0x215c07386c89597 0x4442c084ff0dce 0x279434a8acb11be 0x1744677864d05f2) (w 0x19ba565c62105f2 0x2b2c4f14b5989ae 0xc4f186f7133a 0xc9e00d832715e2)))) (q (q (q (w 0x2bbc3e781b31a8d 0x1bde08884ed1672 0x9a64ae826912bd 0x2b2e542813f01f9) (w 0x187c27c86cd04d2 0x9a619382990cf6 0x9a4578c6cd12ad 0x2752134c3270532)) (q (w 0x299431a884b1596 0x6943d788070cea 0x260c4d0835917d2 0x187c27c89691396) (w 0x6c14c82690cf6 0x1b344454269864e 0x37b401984fe96b7 0x1dfc4f6835306ba))) (q (q (w 0x2adc3e787c5034a 0x19ec08b82ff168a 0xce00d8435064e 0x45c019855511b9) (w 0x6c01086cd1272 0x9a4193885516b6 0x15dc2a68b388067 0x137c08b85a10b46)) (q (w 0x1b344ab89390a5a 0xc9c42a8b5b0066 0x33e4696403384d2 0x29a467d84ff0952) (w 0x1dcc55d83ed13da 0x45c4f581a50ed6 0x25a44a8835905fe 0x9a401080331146))))))) (q (q (q (q (q (q (w 0xc9c42a801b035e 0x160466c87c48067 0x1b344658b450222 0x2fa4650426996b6) (w 0x238c4c1811103b6 0xa6413488a312d2 0xcc19388550cf6 0x6941f38aba8067)) (q (w 0x14b467a426993d6 0x45c17f826891bb 0x2d760ed815a84d3 0x29925b4c6cd1185) (w 0x212e2d2884b0c6a 0x29dc3d88acb13a6 0x2ebc27787c50f96 0x36ec33d8299133e))) (q (q (w 0x116a565c61f09f2 0x2ebc5c8c0550812 0x57467d84e507c2 0x1b9c2d4887b09de) (w 0x1f840f28a210e2a 0x37b44fa87790efa 0x2b2c4a781170716 0x262430f89e7154e)) (q (w 0x6c19388551142 0x2b2e52c8de6954f 0xce0198aa712cd 0xcc2553c60f0d25) (w 0x2e8441a425d84ba 0x20d6307823b01fa 0x27b41918b9519f5 0x20d633d8834972b)))) (q (q (q (w 0x22625d9c6430cdd 0x9740b64bbd90aa 0x1d5a12ecb110a62 0x12c43f85590c3e) (w 0x97650b810504ba 0x2ef25e5ca111939 0x2f2c21a825d106a 0x976185800309f2)) (q (w 0x371a550caa107a5 0x2f2e43f855906be 0x1a545e582f91541 0x222445182ff07ce) (w 0xb82550c60f1622 0x9745504bcb85a2 0x2f3e58888889543 0x1a4a550caa11779))) (q (q (w 0xc5508a11158a 0x5b402a8bba9543 0x156443f4ac58a62 0x187c3ab8a371777) (w 0x2b1444481211102 0x41420783e704ba 0xc9a12ecaa1142e 0xc12e8a11193a)) (q (w 0x97619380330036 0xa143abc6351a91 0x15641af818b16c2 0x2e243d887cf0dd6) (w 0xa161f384ef0f96 0x2a8641a804b1171 0x1c0c1e8827b1795 0x2d866398322958b))))) (q (q (q (q (w 0x26ac17f81170812 0x1dfc0a988ab1172 0x26ae3e289ed0f9e 0xc2c34a82851542) (w 0x187c17c83e709de 0x2752142c43509f2 0x10d427c830b106a 0x27ac1af89aa9543)) (q (w 0x1bac1428aa112a2 0x187c1f384ef0f9e 0x187c17c8ac51096 0x1ec43e28a770b52) (w 0xa161f384ef0f96 0xca425cdd30435 0x6c12e8327050a 0xa16267865c84bb))) (q (q (w 0x26ae333866f176a 0x2a8634a818b0c6a 0x27ac49f88351342 0x2ca41af87cf0dd6) (w 0xc2c27c8ac51162 0xcc14c861f05f2 0x97400d85a9064e 0x19ec42a889684bb)) (q (w 0x2ed633d89ca958b 0x2b1612e8ac5064d 0x2a825decb11112d 0x12c45b861f05f2) (w 0x2a8618584f9106a 0x1f8413480af0641 0x2a844a282ff022e 0xcc33d843512ee)))) (q (q (q (w 0x6c562825d064e 0x19ec14c899484d3 0x2ed412e832704d2 0x228212ec25d064e) (w 0x974193826990aa 0x274c593876892ef 0xa644cf84f9106a 0x37b405789ea9543)) (q (w 0x27b4550894f015f 0x1f3c3e2877f0dd6 0x19ec5d74aa18616 0xcc14c8aa109de) (w 0x6c4bb825d064e 0x370a019c25d13ce 0x274212ec419082a 0x2b2c3bc43279546))) (q (q (w 0x25de00f84ee882b 0x379c277879d09d9 0x13fa3ceca591442 0x27740e64aa1927a) (w 0x2b1659b88de93bb 0x27b46b189d11546 0x26741f384ef0f8a 0x2a8c23d8ac49547)) (q (w 0x23aa551c003113e 0x15f42bc838b0f3a 0x15b4435479d85fe 0x1e744f248eb8abe) (w 0x1a8c00d8aa3129a 0x1e7600189850066 0x2a8e4b288211589 0x1f1453b812f0661)))))) (q (q (q (q (q (w 0x347c4ce83e709de 0x4be001889f020a 0x167c50884c5087d 0x1ec445f857113de) (w 0x13bc0d287cb06ae 0x329c2af886a958b 0x26745088b5f0b3a 0x237c56283e71597)) (q (w 0x4bc4a682ff0242 0x6c551879d09f6 0x4be2bb80030066 0x8ae115841915d1) (w 0x179a3cec2ff12a9 0x1e1c4ce45e7885e 0x13bc4aac3e107ce 0xc27f87d31442))) (q (q (w 0x26745088b5e958b 0x4bc562889e9797 0x27b45924ac58006 0x2c961f384ef0f8a) (w 0x13bc3e289ed00d9 0x14e64ce806d8a72 0x2f560018105164a 0xe1c53286710335)) (q (w 0x1aec3af87410c6a 0x1dfc42886d70dbe 0x7fc100834d069e 0x298c0d287cf0f8a) (w 0x66e1c582ff09de 0xe1e653858710d5 0x26745088bcb13de 0x26142b8819b07ce)))) (q (q (q (w 0xd5c4aa81a48337 0x47446f819b117e 0x253417f81210246 0x6c12489e517aa) (w 0xc097889f0066 0x4844a6412f958a 0x259441084af11be 0xcc5628105025e)) (q (w 0x1a044e3412f8006 0xc019812f0337 0x2b2c5e58386825f 0x379a1c3c99d1422) (w 0x15342b888bf166a 0x21ac1028572895f 0x30bc29a85870c42 0x8162b887c3089e))) (q (q (w 0x54c01984f909ce 0x378a227c003025e 0x15fc18e46718b02 0x19c44f247418af6) (w 0x4bc227895591be 0xb741e2444f8006 0x2646d583850ec2 0x1c3c38a8a590f26)) (q (w 0x245204cc1e106ae 0x2640ad816100ba 0xd5c19d84690ec6 0x1762bc857d03c2) (w 0x2dc3948ced0395 0x13b443581050f9e 0x15342af856d0f92 0x15dc02e88791bea))))) (q (q (q (q (w 0x54c4c284f909ce 0x17645f81e106ae 0x19744fb823b0665 0x37943108dc11516) (w 0x19142d186bb0a6a 0x1f0c2c3886b09b2 0x2a2c4fb4099985e 0x14d40b88621039a)) (q (w 0x133c39485a1033e 0x13b443587cf0b1a 0x2642a6855f0ada 0x41445f84f909ce) (w 0x279402ec05d13fe 0xed40a980330616 0x22fc0f0801b06ae 0x25540978003089e))) (q (q (w 0xcca04cc12f0006 0x2644a642dd93ee 0x1e0c18a40998006 0xcee52c8a2117d2) (w 0xc04c819b0065 0x14dc254831c8133 0x21ac39d8ae715de 0x21e426a84cb03ca)) (q (w 0x27bc6fa859f0a6a 0x1a8c27c84e70aee 0x64408b8153130a 0xf1637589ea870b) (w 0x13fc55083b70fb2 0xede08b82ff1b7e 0x7846f3876d13f1 0x12bc1c2444f85fe)))) (q (q (q (w 0x113c45f83b705fe 0xc0198099070b 0xca04cc01b025e 0xc04c89650fd6) (w 0xd6e1ad89ea876f 0x12a452c8d2b1a5e 0x27d4577870f090e 0x77c4fc873b15ce)) (q (w 0x21ac29b8acd117e 0x14d443c84d50996 0x139c2ce8df50b3e 0x45c0a9898509f2) (w 0x2ae2227c1af0aee 0x27ac17b84d58702 0x1dfc37588791bda 0x13b445f87cf03be))) (q (q (w 0x113c2a6857115de 0x2cf439d444f822e 0x139c0c887411bea 0x15dc0a9898509f2) (w 0xd6c3af473b8a9a 0x26041c8839514b2 0x34fc2ab89f50e1e 0x1bdc39d88bf03a6)) (q (w 0x2614351844f11be 0xa44255435b822e 0xadc0cc8337089f 0x1bac19189eb1476) (w 0x2ce455087d90efe 0x45c1ad8dbf09fe 0x1a8c1db894d05fe 0x259400d812f0066)))))))) (q (q (q (q (q (q (w 0x258a097c0030132 0x2fa20ccc2f90c8e 0x56c577870f063a 0x5ee0bd81be863b) (w 0xce09786790065 0x11f20dfc5310b41 0x4445ae43b78dc6 0x1cee14383cc8957)) (q (w 0x1a5a299c5331461 0xc443b5874194ee 0x1d8617f81fb057a 0x8aa231c1f908c5) (w 0xf9c530422b8246 0x2f34276476383f6 0x1dcc4f68a6909fe 0x9c423147838ed6))) (q (q (w 0x9c63e787c50efe 0x9c23c9ca5f09d9 0xc3c18881f9076e 0x9c617f87cf0dd6) (w 0x88e111841115d1 0xede30386131381 0x1d02208cb4d127d 0x16e440187f90eaa)) (q (w 0x1d0617f85a503f6 0x1d8e3b1867514cd 0x1de43f08a590561 0x255608b8ded0f93) (w 0x11f23bbc77709fd 0xf9c3b1447d8e92 0x16043bb474983f6 0xf5c30847638222)))) (q (q (q (w 0x258e0e989fe8c23 0x2a824c0c1110b02 0x2b6a4f7c5810732 0x212252fc32d1536) (w 0x1f241914a638d42 0x20f23e4c11705fe 0x1aec37587fb0c6a 0x13fc2a687d90fa6)) (q (w 0x15c7054a659672 0xc5254dc7771576 0x13fc1a687d90dd6 0x178a532c1fb14ca) (w 0x2e5c0b54ab98cae 0x28ec2d984ee9577 0x1f643e986eb1442 0x24fa562c11709fe))) (q (q (w 0x1db40ae4acb8a5a 0xc8c2e38cfa966b 0xbfc0c787790fa6 0x195c3364b3d822e) (w 0x1e0e3c1831096bb 0x1e0a4f7c12113dd 0x25323c1c2ff0242 0x237c3c18b978bae)) (q (w 0x7ec0018a11070e 0x245c34289330e92 0x1e0e33c8003025e 0x66a5e5c2ff13dd) (w 0x1e0e33c80030f06 0x237c2eb8bcb1299 0x279433c8bcd870e 0x66a5ecc67917ab))))) (q (q (q (q (w 0x1f625edc9170bf6 0x10dc27f8a731986 0x237c1e98121069a 0x2f6c4108aa305f2) (w 0x17a42eb894d05fe 0x2a8e3c18bd90cf2 0x292203bc077130d 0x17e43014aa39546)) (q (w 0x2f2c4404bd9910a 0xf441ba8889050e 0x2f6e17c83d30bae 0x2f625f0c8f30659) (w 0x228c3c18aa317b6 0x17e42b888a697b3 0x191c67745a78b4e 0x210a5edc8d7050e))) (q (q (w 0x2fc64848be38d02 0x235a5d2c5e91749 0x14ee39d853b1796 0x175c4628bcb1201) (w 0x1a0429d85f90e76 0x1e0c55183d305ea 0x174c32c8ba48a77 0x14ec1b48437174b)) (q (w 0x14ee551878317e2 0x374c333863f0435 0x10dc016865904ca 0xbe451a837506d2) (w 0x1b1c1354bf98616 0x17a45fc853a9827 0x1a045e1453b8f06 0x251a5fcc9111787)))) (q (q (q (w 0x208446c8bcb0fd6 0x2a8c3c1853b17f2 0x306e68289ca8a77 0x2244d04c1f8d02) (w 0xda4363802d04d6 0x17a460f8a3506ea 0x1e0c5ec853b13aa 0x17e447f453b9546)) (q (w 0x1a043428bd99256 0x308e29d8aa30f06 0x18fc2e986590ccd 0x30b651a8c229853) (w 0x221c49280891825 0xdd41b48371005a 0x1e0c2f48c23185a 0x6344884c238a76))) (q (q (w 0x1e0c611892d1786 0x243a29dc53b1546 0x1a044c54c238d02 0x30c651a8c22985b) (w 0x10ba61ac5fd0bee 0x18fc25888971aae 0x196433686670e0a 0xdd401682f9086e)) (q (w 0x4ac1974c3986d2 0x13e461c4c3b91e6 0x199c16883d09873 0x270417c84370c7e) (w 0x17dc6118c351872 0x17a429d84350bfa 0x304a29dcaa30f06 0x1a044e14783805a)))))) (q (q (q (q (w 0x244a61ac5f91547 0x275c0018c35146a 0x1e0a61ac53b0cf2 0x30a44e147838112) (w 0x10dc3c189130bf2 0x266461a837506d2 0xc2f489cd1136 0x1e0e33c853b13ae)) (q (w 0xc3c185f71545 0x14ee33c853b13ae 0x1a5a3c1cbcd1491 0x7ec3bd87511016) (w 0x1e0c4f2489b85fe 0x1a0446b47838cf2 0x17cc2f58c309547 0x1e0e29d87830006))) (q (q (w 0x1e0c1b88bd51265 0x281c6094bcd8cf2 0x1b1c6e74a078112 0x17a44488885112e) (w 0xb343334bd58006 0x373448742cd9826 0x1fac49f4c139212 0x208450388d11796)) (q (w 0xc2f485d31826 0xda45ea8369086e 0xc2f585f30f06 0x26825eac53b179a) (w 0x17a42e9891b140e 0xda421b80030be6 0x2f343c18bd51146 0x1b1c1664a078a76)))) (q (q (w 0x23fc5058089086e 0x1a8c5038925110e 0x17a43c1837106d2 0x2f3400185eb0be6) (w 0x2f2c46f42cd8a76 0x1e0e1df83a1129a 0x237c4a685811aa5 0x281e1c0828711e6)) (q (w 0x292433c878313c9 0x27945038b2a8f07 0xdd41b884371266 0xa3c1c6790f06) (w 0x14ec16687830be2 0x59b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1040450274668871751),(3,9150409306713055330424),(4,1135026966690889852),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(13,761165517469425716),(16,1491011),(20,98967322140813),(22,1040433780048076967),(25,761166618121920597),(27,103374078517964623246032903),(31,128450951049373550557331463),(36,7600914342913118437519),(37,106115154387101),(38,1035941177416278159),(39,118758464233607),(46,57224422525273225253678026724933272573805756850186678816131330126867696189465),(54,7416352310087213834325),(55,4783975407861244568791947826338316609762164761),(57,10773348932546904498180),(59,74960817096355656603041912),(62,8276104624689716095012824806760489),(73,4683326650489069047411050351887272877389692945),(76,74959636293042663605313601),(77,58337533764408135539343493),(78,7674638263315883761806),(79,7674768869354344947848),(81,544759511306613043529272934533),(83,62871669684270893469147278),(85,389300641935207681905832873525591345864708),(86,99135754491495030840434705),(87,93703115083725726653259801),(89,1139532215585505332),(93,1387177408398270493),(95,792726454291046533),(99,10847144917140509089798),(103,9150575970139931607135),(105,130305081458861),(106,7674534665130284777605),(111,1139532215585702014),(112,136901277843508),(113,118757524660360),(114,15680200877151237996552),(115,12953452607),(119,92367366332456),(126,75264155630653003640676486),(128,232751467765222564116929134614),(146,76167972019532010070442038),(147,139104060186781),(148,716156463525953662),(151,9150346227178059522133),(160,139102718107836),(165,963870386419859607),(167,106114684649631),(168,963870386419851397),(170,812120100536059364813488463895),(178,10330316306611169271816),(179,9187518998432269648040),(181,12483674284),(189,389329884951174371177438964367626783047694),(190,127006345191593),(197,4612235516961259692061),(198,139101174407337),(199,1878068121399910453),(204,9335119960524209971369),(205,139104864895076),(209,8560329700476840386693),(210,382843355748802610),(211,614085362985820779363846750328),(212,1540282755446136851),(216,15348159483824466067464),(220,675621316422336536),(222,100063947726902),(223,136904097530009),(225,548888),(226,574473094970082798742581878982),(241,17614197995915266153719024705901805612),(244,118761216073925),(245,28317776298909169624835092882556359134184931999748),(246,14899937425),(247,139101979811997),(248,20737630312),(257,10773348923201055662084),(258,5132063712668711695940676975001720),(259,8560104498502420471974),(260,8560081978854747472005),(265,563016480854810653),(268,4464580466589988864008),(273,26296830048978416192110599),(277,463918594066366471),(278,262460819745340580137078677510),(279,8154388734265127051316),(280,855784545655709831),(301,972894627769270419),(302,2150190460839210870385628521054212),(304,11437445230550093045801),(305,54408155911284314405404804),(308,1135044006637436952),(311,106115154305177),(312,464166252124781137684197303299080192147462),(314,138550545686580),(315,1035947774888738918),(316,1806001728584532012),(319,93695551328666361425813529),(321,76170517971993845298725020),(322,131407076270254),(323,106115691282591),(326,106114684543133),(329,12953313341),(332,16711753897),(338,3991983132392807325053001755931206494487461892),(344,1387164214258737193),(345,886458763716739078921877053478),(346,16979574884),(348,1044962120432017543),(350,89767428043307229095829545),(352,128452426897000134244352014),(358,9334921743859576209432),(364,14905446628855839596585),(365,14610298719827592028177),(366,824253300950163606),(367,106115154411670),(368,9298230997419579277484),(370,32038895664264827462058000),(377,106115355779217),(388,7969916788280344510597),(395,110513200767111),(398,20605184092939082730098538862948327446),(403,74960153085633744996335718),(413,8458012418422933938069032061255686),(414,1121506819476496534),(415,586815014419263926450411569160),(416,106115557138606),(417,124826092160020613624643610),(426,14905446628856040955950),(429,2821381859793162821031786063190870013554106393),(432,12953510063),(433,106115557081245),(435,9298230997419579539660),(444,1139536613766406320),(445,106115154444445),(449,27716837426),(450,42041865701417319267675401380212154393),(451,9335169481423849062424),(452,11437373174605322534943),(454,106115154444447),(462,7951437456570546440298380358909958),(463,311992928795602618697247981598),(464,12953551007),(466,12953510069),(469,13208364209916567396422),(471,824254950217605270),(472,105565935476894),(475,136904834859108),(478,1031434828875595929),(479,12953551031),(481,106115489849489),(482,238048294395957),(490,80273342496835),(493,119688268305299409180672066),(494,108311694327940),(495,109411205955716),(504,11953940561512800755716),(505,11953940565911115702276),(513,954875284611965060),(514,1026932878649892996),(515,1026937276964839556),(520,136901412061238),(521,229254953082953),(522,1400655221797306397),(525,12027736546106405347334),(526,12027736550504854511622),(533,206716307021865),(535,963883583378350214),(536,1035941177416278150),(537,1035945575865442438),(539,139101174472878),(540,106115490046097),(544,122060287959175),(549,153941761531912),(550,255046176864326375480163336233),(551,307041168638452088749129244700),(552,122060086575261),(559,591805464962424588981524570308),(560,4464580488029794443289),(561,421971238626495623837783361260723659489286),(562,138551351042169),(563,138546988916843),(564,15053020595190753755202),(566,112709740839044),(568,1121515618052923526),(569,113809252466820),(571,1134990677504892952),(572,120406322233476),(573,905324141758111897),(574,162184811020387),(577,9150301217023463555192),(580,1639370194458026028),(581,1387144422915153961),(585,16711868617),(595,13208337187768711651407),(597,1261055728781877273),(599,626472621433219885376301604914),(612,1824002384541089808),(617,932341890560434316),(618,106114683756605),(629,1544803397369626653),(634,125359158239381),(665,16711753881),(668,614069342246671504625889878088),(672,1040450275608436886),(673,302085178237183191116620750877),(685,76473118285205137123434641),(690,1139531116677685405),(697,139101979771037),(705,119860794556553),(723,76472970801310791602348060),(728,1531279405287645221),(734,108202919607636518030991401),(741,562996686222671901),(742,70126110063690805182537894),(744,130855374028969),(745,12953534641),(747,16980123831),(748,1062976519612530855),(750,131404995559591),(755,71939609626716073085943942),(769,139098422280216),(770,22655851344752904867764333106528035197033023479830),(774,136904701575369),(776,262470492295739760873408970758),(781,1139516820879122591),(786,3991977687542609296293890848450006720660520964),(787,110514207531161),(789,1040450274668888260),(792,130857722839185),(793,89464348029149190027550728),(797,122056059371592),(798,1639378441399271468),(805,1135037413527748780),(809,1648378493358686254),(810,38085258972469627871150124),(814,131407076245678),(817,12953510045),(820,1071984268623061157),(824,572004985794191385),(827,235303676428338),(840,8043748802220925706372),(843,7261835529744121302002566739337252),(844,1387164214124494853),(846,127558852403366),(847,31435465893739874790965256),(848,1387137825308483613),(850,76169742915970285777748092),(854,139101174423697),(856,38387195256937462955900969),(858,11363757359288130379812),(863,1117014217448464504),(867,106115355779241),(873,1751936540138848260),(874,11437553313091718209561),(875,1769950938648330244),(876,1787965337157812228),(877,31435797966661148203360264),(878,1860014135639719955),(879,1823994134176776196),(880,119860794826887),(881,1842008532686258180),(882,229254349103172),(883,3514711),(884,3514653),(885,3547445),(886,228700566265864),(887,1878028534149201939),(888,1135006070667681844),(889,106115154387103),(891,27808503967441504933503001),(892,3481873),(893,3547409),(894,119860794368133),(895,1751958533056086060),(896,869298093988085919),(897,106114684666013),(898,71939646596761015184359593),(899,841829452995819740649658302468),(900,99135754491495030974521361),(901,16979525716),(904,3449113),(906,3514649),(907,3547417),(910,3318043),(911,1261055726500159513),(912,1121524412534521910),(913,10367484533577982648346),(914,972878135094853767),(915,16979230772),(916,3547421),(917,127005875159175),(918,3514655),(919,3547423),(920,106115020169373),(923,3219749),(924,3252517),(925,106115489955999),(926,106115489931423),(927,3186983),(928,32644834516288609951588393),(929,3252519),(930,257522661627167863981518143513),(932,3837377677628094717993),(935,10957658747848140128288),(936,3481897),(937,252563344724350999821138575364),(938,3547433),(939,127555160875089),(940,106115020169375),(941,14765719697),(942,31133566511758590756855830),(943,1819512527466643500),(944,4685936921012873895977),(945,572004983512440840),(946,32039854998555396720312336),(947,218259904036963),(948,9298028308494352875550),(950,2531609),(951,3449141),(954,2150190453584585897409895756611588),(955,423386195406536712),(959,3547447),(960,9187181161932111904790),(962,98964167204916),(963,110514073313433),(964,106111328239644),(965,56831393532348856878730950439453532182),(966,9150553435095270719608),(967,89464348038150891925479432),(968,38386863152501987872251935),(969,414377898519445540),(970,9150589483137300160632),(971,14899814553),(973,3252549),(974,11437553318590417379350),(975,981897982156111924),(976,125907236135081),(977,139101711081625),(978,1044961021390299300),(979,3252551),(980,3318087),(981,1716568627142584196129512024120430101905777638524766593028),(982,8117540287063193264261),(984,3481929),(985,3514697),(986,229256362475570),(987,923334691171475592),(988,14610298737421724516418),(989,237502699683890),(990,4706043976286440924873786215661721),(991,139101643505736),(992,1040453574210543817),(993,14765645983),(995,2793769),(996,2150150845246021605861960022540313),(998,37782658488106155097006109),(1000,2924887),(1003,3468379729264902455318),(1005,1004414879169675294),(1006,1139516821281775775),(1007,981897982156013608),(1008,770030744659466993303550107670),(1009,106115490046121),(1010,12953452605),(1011,122060287844497),(1012,42041460290942379386398023369215910020),(1013,139101174423721),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1017,900800198816596040),(1018,954843394345042004),(1019,864771401797632064),(1021,3416421),(1022,2535603289261842429467073706270749),(1023,127005875363999),(1024,972894628037730454),(1026,14765719633),(1028,3449191),(1029,3481959),(1034,247610980104290664207699984388),(1036,13134568226422474448932),(1039,1134987379439861884),(1040,139101174309023),(1041,80273342496894),(1042,227057339220018),(1043,963850593599782998),(1044,819735405523927094),(1045,1035908187637710950),(1046,684627416702812184),(1047,810728206269186100),(1050,75264155630653003640766633),(1051,19932323944),(1054,107605761626497342771732521),(1055,126034354072493372836585513),(1056,127007083143303),(1057,1026930674324283433),(1058,6247244621162532862840330510188548),(1059,3416445),(1060,6247244621162532862840330510475270),(1061,574473093641755076055350427813),(1064,3383679),(1065,125908377215112),(1066,16711491737),(1069,900803498021822473),(1076,1139538264443093156),(1077,1117012568181407864),(1082,6235688627930359955582),(1083,981897982156128310),(1089,9297920205609078169724),(1094,1040449724912705683),(1095,125907571515525),(1101,11474338740137988890665),(1102,13134550211474074664996),(1111,9150634525732254580777),(1118,119989097627488584571437060),(1127,711649014467035166),(1134,16711925961),(1138,12102005439999112716358),(1139,17613609726801645310645872814238875652),(1140,13208413752811003355174),(1141,1139547059999326328),(1142,887309742174822532),(1143,127005338443912),(1144,14765719759),(1145,106115691372716),(1146,544994935452770340),(1147,8486475169636828758163),(1148,120960709157065),(1149,99135643833552435346219033),(1150,1540278906215915527),(1155,9150409303414520447096),(1162,15089828501747556081668),(1169,1044962120432017577),(1176,1950114167680049193),(1181,69521425955105635424600198),(1182,1544768760739938326),(1189,1261055727171215367),(1194,2150150845246021637388257731092505),(1201,3468379716069353529366),(1206,544992733543440434),(1208,66527433498692),(1209,31133566403654604560826376),(1210,1012738319093439244299231444996),(1211,186922681278469),(1212,187470759501860),(1213,49187358565168815286015369019484340228),(1214,1044962119626621097),(1215,129755862401193),(1216,572004983512473625),(1217,1026930674659663941),(1219,1116972980930379896),(1221,1026930674659958889),(1223,8412616104406569263134),(1229,1004414879170551860),(1237,1062977070844797104),(1244,106114684592287),(1250,3800421139085892550678),(1255,963883583378350231),(1260,1121489227089215624),(1262,5030587289350263811487800436637816),(1264,15680200880999730036744),(1268,1540287703718486089),(1269,169328817659957),(1270,3383639),(1271,572004985123258399),(1272,3383607),(1273,2547993),(1274,2287643992258695602198),(1275,105015642783903),(1276,1261055728110796825),(1277,70125667467947571225632921),(1278,2810137),(1279,423386195876323350),(1280,9150584980633694167125),(1281,1396149973036736534),(1282,11437373172956055117855),(1284,118211393167510),(1286,12147720312),(1287,119307280253000),(1288,119305065267224),(1289,1135013221251383324),(1290,3468402264857574424644),(1291,3800484190580992712726),(1292,423386199433461828),(1293,1116998269227999352),(1294,2548021),(1295,136903694819497),(1296,3416405),(1297,4685941425714160590910),(1298,136347831435329),(1299,136903627366550),(1300,977386682523910208),(1301,14899970255),(1302,107599010100150317097918532),(1303,19647332235247981995261984),(1304,16711876809),(1305,9150584977339186348125),(1306,12953551017),(1307,106114214781085),(1308,2150190453584401461496005454520324),(1309,169328482099236),(1310,136901278269492),(1311,16711122996),(1312,9150274193224595308596),(1313,139103590645948),(1314,689132665060360244),(1315,2535563671855448907461402672087084),(1316,16979525684),(1317,118209782292615),(1318,136902620020788),(1319,109959216431156),(1320,106115624304809),(1321,8412616117600708796470),(1322,13134550210372348305444),(1323,3394583731475480494097),(1324,3416373),(1325,139102986543292),(1326,1860043276791914518),(1327,8486371573100698853544),(1328,382843355279015972),(1329,6247244621162532862840330309050374),(1330,5131707151780889301370978032754710),(1331,3837377684775725727780),(1332,3514709),(1333,7969961814377993781383),(1334,139102986403949),(1335,136352327770232),(1336,8412670170691841892436),(1337,1044941228167471268),(1338,972895730300870806),(1339,3383655),(1340,7010478902823754031246),(1341,1139532766012637389),(1342,860291444891771038),(1343,990910679237648543),(1344,131407076188334),(1345,1071984268623323333),(1346,127005875314838),(1347,118760746066073),(1348,12953567401),(1349,1139538263033618601),(1350,279253417023799318),(1351,689133764974985270),(1352,905329639316308104),(1353,139101174366365),(1354,3121461),(1355,118761685901510),(1356,972888030699503761),(1357,1182075624089085132464813788626245267407183894),(1358,8486502191785355886792),(1359,2531625),(1360,3468379733113528795158),(1361,139098824933406),(1362,886458763938104537795170590758),(1363,136904701575337),(1364,1387141674270367780),(1365,2150183033198643116711202311913476),(1366,12618036865012607426579),(1367,1396149973036736550),(1368,107598235332395619655786537),(1369,972888030699503751),(1370,314470019275912684101796749334),(1371,8412616123095850721344),(1372,1044962121036120230),(1373,7010609520408630911133),(1374,2150183032292206961374668081504281),(1375,1531279404817883209),(1376,8412616116498780954676),(1377,8412616117598292582454),(1378,259997937095254872873389957145),(1379,8523296573793340145704),(1380,99135754459968184181399577),(1381,1121515616441270326),(1382,999920078253449373),(1383,153940822065177),(1384,267426484283635815526437519368),(1385,13208364209366676987945),(1386,4685720721840937361433),(1387,22079512644),(1388,756683907134595081),(1389,1035932380182200488),(1390,2793753),(1391,136897519493157),(1392,2810165),(1393,31433842382078812738494472),(1394,154487222747158),(1395,391851654179455001),(1396,3210048751039303434262),(1397,1135043454063018049),(1398,238047958835236),(1399,414377897109954582),(1400,900825487114215496),(1401,11437274089914821238809),(1402,6715326459403781218327),(1403,154484940881956),(1404,1396146124611698710),(1405,89464237222577360865640456),(1406,89464237222577360865640473),(1407,8523260544995784310824),(1408,1531270607449677833),(1409,2941225),(1410,136904768675993),(1411,1117012568382750840),(1412,113260906021007),(1413,14765695177),(1414,7084252354570109820981),(1415,15200585535083281694788),(1416,16712007833),(1417,170978085085234),(1418,267426484283635801780595769380),(1419,16912425025),(1420,1117013668363755640),(1421,122060556402895),(1422,130857454641328),(1423,113260906135695),(1424,105565196853300),(1425,1026918033095172228),(1426,41209779968758932740073175661173973065),(1427,103367843513964111937658905),(1428,186925366026269),(1430,2150128559605231334346751075393563),(1431,963857191877664901),(1432,120411020517574),(1433,972895730301067411),(1434,169876224393224),(1435,1116958684661604383),(1436,423388948346871830),(1437,4464575992129231691817),(1438,302089107688868350871319519257),(1439,8412616116501197168692),(1440,3394583732575260581910),(1441,12953493677),(1442,12544812900801583947840),(1443,13356163207),(1444,314470321470415540720478142508),(1445,1044953874296242312),(1446,2040009),(1447,16711999704),(1448,8486475169635688054937),(1449,881444743842984925567394422825),(1450,4612068841440090988566),(1451,3800443658184346378262),(1452,1062977069167222960),(1453,864774699862695960),(1454,1044962121103302832),(1455,139102718107849),(1456,93700311349824331536810006),(1457,4612235513112969191484),(1458,11363649245956354228265),(1459,85837127803408787548921885),(1460,85770296107036),(1461,14899937487),(1462,118761685909663),(1463,14497276111),(1464,118761216123037),(1465,14497194141),(1466,122060489293981),(1467,120411020517533),(1468,232759024105042525302038904851),(1469,8486358058452787724441),(1470,14093884489946221756467),(1471,1135024764445753439),(1472,169880721203268),(1473,8597223188624259342486),(1474,8597155634077945364633),(1475,12281241623),(1476,3481957),(1477,118757524684933),(1478,16711999641),(1479,106115624198311),(1480,8560226109437797523465),(1481,127558852329543),(1482,8377402759258717146114605690593302),(1483,1139547058119573558),(1484,103366240837765),(1485,8117414171977157157012),(1486,1035937876733272169),(1487,1135023662853726292),(1488,127558852092039),(1489,58337607609947170532606110),(1490,8523301091694270079081),(1491,130857253281968),(1492,1067447680156934276),(1493,986407080079966358),(1494,129756332302511),(1495,9298185943824139460677),(1496,122060287893649),(1497,1044961021591421101),(1498,16711139428),(1499,130857454657712),(1500,13208364209916567396390),(1501,5756068766866458976280),(1502,1121523865865715736),(1503,106115154436246),(1504,96766755176584),(1505,1139537157682962473),(1506,13208332683068834390054),(1507,96766755192972),(1508,9298185943824139755625),(1509,572004985123282975),(1511,1121523862778331160),(1512,1135011022027219100),(1513,9150620954450769551431),(1515,972878135497531540),(1516,8412526037911579992116),(1517,5132024102818289212157445221941278),(1518,3210012724991399206943),(1519,6752319063033396625460),(1520,106115154411686),(1521,1139520665008545833),(1522,154487558414404),(1523,3394583752916427022344),(1524,27985092676),(1525,2150098843603716468584700197396484),(1526,972895730300788883),(1527,9150454357554480742416),(1528,9334953313589604982856),(1529,1396149973036507155),(1530,106115154305174),(1531,1072180899449401205105204060198),(1532,9335088421578426097766),(1533,139100838273117),(1534,1531274456545402885),(1535,869299739899117598),(1536,27985150037),(1537,18858344533),(1538,3394583745769601490969),(1539,108202698242201285109932073),(1540,981897982156210240),(1541,130849199235121),(1542,11437229051169969717255),(1543,119860593524862),(1544,22818824277),(1545,76473118172601396637532200),(1546,7932924193449842868350),(1547,11437260579116744433689),(1548,3137817),(1549,1026913082473914473),(1550,12544812900797154820181),(1551,1139503073158176873),(1552,1639378441399271473),(1553,139099496022056),(1554,89464347903039054343864345),(1555,9298127387684947132540),(1557,11437229051170506792998),(1558,1139520665344221289),(1559,9150584980637855940760),(1561,31133234447846165530992665),(1563,869298644079050780),(1565,869295344940425363),(1567,3088665),(1568,4464580457792821968904),(1569,13134568226422474448964),(1574,1396149423549374502),(1575,99135754491495030974652441),(1576,1261048030589878297),(1577,1026940575633997924),(1580,968378385771577503),(1581,106114751381520),(1582,1603340298196131908),(1583,11437229051169768464409),(1584,104465886789671),(1586,127558852468911),(1587,118761685573767),(1589,972895730502393991),(1590,99135754586070623149162501),(1591,89464348038150891455676424),(1592,106115624304785),(1594,108202919607636519910301769),(1595,70126220906306276918108296),(1596,8523368657784785150088),(1597,14094388902450336088115),(1598,9150566960191495544952),(1599,2941239),(1600,1932061834005889032),(1601,1896033036986925064),(1602,122060219670551),(1604,70125667467949770584162437),(1605,8560329690579020873862),(1606,8560262142083443769477),(1607,2924853),(1608,767589927709886204974876516390),(1609,7895918079571503816727),(1610,107599010100150317097787465),(1611,139102919516314),(1612,2990405),(1613,3456759802610970293228846808983953707041439748),(1614,16711876777),(1615,9150566960191495512184),(1618,104465886920727),(1619,118761148981407),(1620,1035950524204638342),(1621,972888032578576517),(1622,4381525421418350378097667254435984),(1624,309517654655852345189688967228),(1625,972895729294188692),(1626,99135754586077220420763656),(1628,1035941177416278153),(1629,8486475169636828758153),(1630,14429708441),(1631,108202919607636520111628361),(1632,1044961021591658672),(1634,999917878961954969),(1635,139102986404013),(1636,972895730301067417),(1637,1035950523265114246),(1638,8486475169636828758150),(1639,16711983320),(1640,1540282755446136863),(1641,1261055728110739464),(1642,118757524668551),(1643,1540282755445891091),(1644,227055460081686),(1645,6752265023136403062824),(1646,968358042658701438),(1647,12618036868861838041110),(1649,37480722203628425615786021),(1651,272378244514564324466885181462),(1652,12654934865557425012774),(1653,3837377684775725768740),(1655,129757942980784),(1656,227064117125142),(1657,990910679707410633),(1658,14899937481),(1659,14899929289),(1661,1540278906014588953),(1662,3088695),(1663,15385156583352495956021),(1664,3394583752916427022358),(1665,1071984270166843593),(1668,954862087519248519),(1669,972895727280898183),(1670,22817710147),(1672,16712007895),(1673,136904097628313),(1676,122060556394697),(1679,110512261243030),(1680,65289853509024612403519621),(1681,586853704731496090487578239174),(1682,14899970193),(1683,981901280825409620),(1684,118761685901462),(1689,11437553313092724842521),(1690,487301631484059930168359232224634370834436),(1691,8191327260058758406294),(1693,1860038328989442073),(1694,999917878961578119),(1696,1040457421293019305),(1697,549493034635927602),(1698,11437260579116945760281),(1702,186923755413577),(1703,14765719757),(1704,170980367065110),(1706,10330505461644010897425),(1707,8560081976655523029127),(1708,1387177408264028189),(1709,206716306792489),(1710,18858582120),(1711,544992731664162838),(1712,31133566520765789206003734),(1713,1540287703248609302),(1714,255046176679795867854066466838),(1715,107598235323386772274618404),(1716,16711868585),(1717,207260089524232),(1718,96766755192968),(1719,66527433556053),(1720,20871848040),(1721,4464580470438883541014),(1722,1261023840260202504),(1724,574474001590606476477851811974),(1725,16712007893),(1726,118761551691933),(1727,14295834781),(1728,972870438513442949),(1729,14765596825),(1730,139103791849648),(1731,14765711561),(1732,1396163716931960851),(1734,972895729159970963),(1735,544992735825420310),(1736,117108257226888),(1737,981897982155661433),(1739,86869808193566),(1740,981897982155816976),(1741,14899847325),(1742,126041880375620437686001705),(1744,1040451924943102153),(1745,11437553330685045162015),(1746,1540281106178498585),(1748,2576128491667288936085707345477676),(1749,169328817692725),(1751,1540282755445940231),(1752,1071983720276615337),(1753,8412679160296561352741),(1754,71335183682455599869984942),(1755,7383678546517717019819654160678953),(1764,113945317250806005604073494),(1768,1387164214124494889),(1769,1044931881915957381),(1770,4685720721840870236185),(1771,60453006406309093826953241),(1772,711654505246302225),(1773,120960709165209),(1776,423386195876372505),(1777,423386198090965017),(1778,864795044384989340),(1779,1387144422915194909),(1781,66498890031625530464845957),(1782,11437373172956055117849),(1783,1540300897387798553),(1784,2150187984958800258232302042628102),(1785,117108257128581),(1787,1932061284518535190),(1788,963883583378350217),(1789,25300795477),(1790,36573843357957120254713887),(1792,1391629329234075670),(1793,89464348029142593159110664),(1794,972894627769155717),(1795,262474118076930293647676858374),(1796,6247244621162532862840330309115910),(1798,89467521238446478192877576),(1799,8117540287059636330629),(1801,6004321182859828938078344638955526),(1802,995408780232728640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714885 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fec2768bfb1079 0x1d8a29dca591442 0xea443c88df00ca 0xe044aa894d0872) (w 0x1d8e4c289d7079a 0x1e0e33c82cd13ca 0x18121adc9d706b5 0xd6c562877700aa)) (q (w 0x18164eb812f022e 0x181441ec7eb1299 0x1e0c48b82cd0cf2 0x28ca3c1c67913a2) (w 0xea446f4a078aee 0x1e0e3c18a489417 0x29644f587ff1299 0x1940ef81610e1e))) (q (q (w 0x237c14383d117de 0xdd41a689d11302 0xddc45f843706d2 0x19e43c183711266) (w 0x2f844a647ff859a 0x1ffc48b802d0c0a 0xda41b8893313ca 0x2744166878306ea)) (q (w 0x8fc55d46058cf2 0x1d8c49947838666 0x1f223b1c679059a 0x1d8c4f247c9844a) (w 0x66a3b1c6850cf2 0x275c097883d158a 0x25323ffc2cd0cf2 0x16041ad88df0c36)))) (q (q (q (w 0xd6e33c82cd0ffe 0x19e43b189171492 0x2a6a30dc67913ca 0x137c1bc476394ca) (w 0x1d8c0828bbe86f3 0x10dc15787c9129a 0x275c4c2834d1266 0x174c1bc476386e2)) (q (w 0x30ba3ffc5ef138e 0x15dc27c84e70d72 0xb340a987ff0ec6 0x2674302861b06d2) (w 0x1f7446f46058cf2 0xddc45f82cd1302 0x245c33c89e50cf2 0xdde33c861b0c0a))) (q (q (w 0xc4468683030e0d 0x15c12886eb1442 0x1ddc3ec87d300be 0x15e00185f909fe) (w 0x1c1a302c6811289 0x77c00c816115ba 0x1e0c12088b70fe2 0x1941a5818505ba)) (q (w 0xf3c43985d305ea 0x1a0455183a90ab6 0x186e2fc85e91786 0x286235cc24917e1) (w 0x186c383c3d907ae 0x42c08886050d72 0x15c0828117022a 0x2f6202bc0030bf2))))) (q (q (q (q (w 0x15c34282490d02 0x295c2d340578006 0x156c61788730a9a 0x13e427386811546) (w 0x15dc12485e902a6 0xc2fc80570b02 0x186c5fa88cc8ec7 0x45c08a810b0c0a)) (q (w 0x16045f18763020a 0x307c00180570bf2 0x2fe202bc0030492 0x17cc35c8249174a) (w 0x15c1b484370006 0x1f7c2a4834a80af 0x116c1e784210ba6 0x191c32283e111e6))) (q (q (w 0x288435d8c2f09de 0x1ddc3e9854d00aa 0x13e427384ff1672 0x244426f85e902a6) (w 0xc56289010bd6 0x27b43a984fc8a93 0x13b43ef87c50942 0x1f7a250c54d0ada)) (q (w 0x128435d87c30c8a 0xb7412087ef0032 0xbd41a58185030e 0x23141d483cf0ba6) (w 0x41408a810b0222 0x2b1448889010a92 0xc4848c230bd6 0x17420c2c70700ae)))) (q (q (q (w 0xe042d9831118f6 0x288442b83cf09de 0x1f643e986e70dd6 0x128600182f909fe) (w 0xf3c26f8a8b050d 0x186e17c88c90a93 0x44430d819919dd 0x2b1417c85e90942)) (q (w 0x10c04644a18006 0x1ab4542826b1ba6 0x12844cb8ac714a6 0x17a40a985a9158a) (w 0xf3a250c2f90006 0x6643028bcb17b6 0xc2f4868119de 0x12843df86b985f2))) (q (q (w 0x3c00987f28943 0x157c2678707802a 0x265431f8a430cde 0x12842f586b91b0a) (w 0xc2f4818505f2 0x2df4550418580ae 0x1b9c42b83cf0702 0x193448e811709fe)) (q (w 0xbe467785d10332 0x17a40c288ff124a 0x61634280570006 0x2542250c5eb13a9) (w 0xc49b8ac50fd6 0xc60f8685056a 0x28ec03989ea856b 0x6160c282b480e7)))))) (q (q (q (q (q (w 0x1ed215ac3a11189 0x37b454687790b56 0xbfc08b86c50d7a 0x195c05946b98006) (w 0x249449685d1185e 0x139c15a82f90d72 0x15dc2c0805702a6 0xc2f584f9030a)) (q (w 0x1b041608da8856b 0x67c14b80950d8a 0x5c40ce821d0152 0xd2c39485e30986) (w 0x1f3c3e584210cae 0x13b40ef87df066a 0x169c2af82d70ba6 0x21841e7854d0ada))) (q (q (w 0x137c2ad83a90b3e 0x24144888901118a 0xc2f489131212 0x24fa04ac5810aee) (w 0xad404a83bf0c36 0xc2f485a90bd6 0x2560c2858100ae 0x2a2c267868118a5)) (q (w 0x30bc1e7855f050e 0x308c55182f91b0a 0x2a434280948153 0x17a40a984f909ce) (w 0x16042bb80570006 0x63c4974095830a 0x25402b891a8153 0x67633c82cd06ee)))) (q (q (q (w 0xbe44d0854911c5 0x15dc0a98a00852f 0x24dc14b86f70a9a 0xb3404a81850bd2) (w 0xddc001819d0cf2 0x66467789a0830b 0x17a40c282f912a2 0xb341bb80950006)) (q (w 0x256342819d0cf2 0x17ac4848ba51221 0x67632c85d0830b 0x2b1414bc925125a) (w 0x251a15ac0030bd6 0x1732160ca53033a 0xad416042338466 0x17a42d482330bd6))) (q (q (w 0x1ae414b42b58006 0xc2f585a90582 0x6143638233056a 0x61600185e90b52) (w 0xc2f485d31825 0x24941bc892a852f 0x13fc3ec86eb13d6 0x8cc4a242b5822e)) (q (w 0x175c1bc893e8583 0x17a415a84c38582 0x2af449542b58006 0x152618d80211386) (w 0x2cf22adc379132d 0x840018abd0c5a 0xde449245a78636 0x199c32c855b0b4e))))) (q (q (q (q (w 0x17a435e85490c7e 0x17a415a84c30006 0x1db418a42b58006 0xa5c36382b48987) (w 0xdd41a68437030a 0x61602b837106d2 0xe0c38a8a6900dd 0x1dac3b989f113da)) (q (w 0x2544037c2ff13d6 0x1b1c1198021126e 0xc2f485a9183e 0x8403789368467) (w 0xa5e1a683710636 0x1b1c16083791341 0x10dc11982971236 0xd3402b80030bd2))) (q (q (w 0x6141b8836906ea 0x19e41668377012a 0x2562fd874880af 0x15c49981858336) (w 0x163469b42338cf2 0x8cc1ad8916852f 0x2862119c6791266 0xc3bb843d0876)) (q (w 0x18b43da42b5822e 0x1af46f687790fc2 0x17dc17f82b50d8a 0xc6c01081170006) (w 0xb063408b3e856b 0x17f461187eb0c09 0xb0415a80030bee 0x10d416682330006)))) (q (q (q (w 0x2792119c68500ae 0xb3611982b58cf2 0x8cc1668c2d0005 0x1ba02bc057086a) (w 0x2572037c31b0042 0xb362fc82338d02 0x240c4ab8a29150d 0x25944458003059a)) (q (w 0x2b121adc0570cf2 0x5221bbc0030d72 0xd2c6048189030e 0x1aec1c086450666) (w 0x13b4339854d0d92 0x1bac51088570622 0x16cc3ec87d30dce 0x109c0b58a1909fa))) (q (q (w 0x1a7432686570812 0x17a427c85e10bca 0xc2f5895f02a6 0x15c4b283771272) (w 0x108455c43798cf2 0x157c2b68c088707 0xde42bb8383185e 0xddc57f84df1516)) (q (w 0x13e427385eb12be 0xb34481891f0bd2 0x255c33c89650006 0x8cc1ad815300ae) (w 0x17dc119437780ae 0x2594001837706f3 0xc521bbc0570cf2 0x1bac5f485498b66))))))) (q (q (q (q (q (q (w 0x232a2adc7d90fa6 0x169e082811105ba 0x169c28084091245 0x2bfc26f8a8b0ab6) (w 0x257c1ad806f1272 0x240c48f85e90bd6 0x19e44b28003059a 0x15c4ab8377069a)) (q (w 0xde44b480570466 0x15c33c89650006 0x8ce2668b5c80af 0x303a02bc68500ad) (w 0x18244ce42cd8cae 0x33c27e435b8c0e 0xfbc1f6854d0f56 0x29a427784ed07c2))) (q (q (w 0x1dac3b989ed0e2a 0x13e42738153062a 0x26141ad85c30d46 0x35b21bbc1fb00ae) (w 0x8cc43c80c3010a 0x75c51782d705c6 0x237c45f8de5071e 0xed41c387a31082)) (q (w 0x227c499834d06b6 0x1de040807686f3 0x340a2d3c1830a95 0x161c2d345b38cae) (w 0x191c338816b11be 0x15cc44f86bb10d6 0x19e402b87a30ae2 0xf8400284fc8b9b)))) (q (q (q (w 0x29a446f84ef0b02 0x1dcc508838713da 0xd5c18a83770ed6 0x15c63285cd117e) (w 0x16cc4f28a4903f6 0x161ad8679133a 0x25542e6c38711bd 0x144a6838b1796)) (q (w 0x292402b898513ae 0xde2002c67913ca 0x15c002834d06ee 0x279452481fb133a) (w 0x1633c89c70cf2 0x1f21bbcb4d1341 0xc0c3758b8912ea 0x13b43c987cf0f96))) (q (q (w 0x169453383ed07de 0x98203ec5ef03f6 0x17bc40c43799136 0x1dd416c8b148c0b) (w 0xc441a783030dbe 0x200c37583150916 0x153435d86350c0a 0x299c1f786a300fa)) (q (w 0x7ec3e980370b4a 0x17bc02b853b0e9a 0x154434d8542806f 0x299427e811b04ba) (w 0x22fc2c0835703ae 0x227c1c387a311be 0x1f4c1f783ed006e 0x26144eb853b14ce))))) (q (q (q (q (w 0x17bc0fd8057133a 0x27dc63040378b4a 0x36dc610828904a6 0x7ec08289151036) (w 0x33c27f407d8bde 0x54c33888df00fa 0x261435184f909ce 0x299c1f683ef00ae)) (q (w 0x7ec30285ef0b4a 0x360c44f407d9266 0x29a4276854d00fa 0x1dcc4f687511712) (w 0x267418a876b0ee2 0xad401b834d03f6 0x24cc4e3800513a2 0xe242e640378cf2))) (q (q (w 0x25343e482ff1136 0x24cc4e389d1006e 0x1433c89d7130a 0x2422002c68100ae) (w 0x160028917169a 0xde18183010c49 0x19e44998185122d 0x7945714005800a)) (q (w 0x1b7c1aa407d80ca 0x75e29885a2819f 0xeba15ac34506f9 0xbfc6f342d9847e) (w 0xd5629f8178869f 0x95a186c1f50619 0x48c111405b80b6 0x2e416985e68447)))) (q (q (q (w 0x14646d040b9817a 0xdf628b8cc4817b 0xe0a1c3c6150f49 0x17bc55843838c12) (w 0xebe30485b28713 0x1e3a245c3d71029 0x17ec5a9453b8be6 0x150e2978a868a7f)) (q (w 0x37c22d9c3d71555 0xf6412e45cd87b2 0x2e616580b884bb 0x1d02159c2290565) (w 0x7ec34b42cb8bde 0x186e29787e88bcf 0x1132312c5ed197d 0x1ac669444d87ce))) (q (q (w 0x133432d866c8d2f 0x7940338160899b 0x268430c89ca8cb7 0x29dc3a885e68c33) (w 0x97612e85d48d37 0x17235cc4d110d9 0x275c1c2894d076a 0x81445f835703c2)) (q (w 0x13e4002867111be 0x24cc44f805709ce 0x279433c819b0cf2 0x161c3ca405d8cf2) (w 0x66c2f68326840b 0x26402e847b133a 0x19e44eb8057000a 0x12bc6c1805c8133)))))) (q (q (q (q (q (w 0x253402b893305fe 0x6aa193c6790132 0x34940c080f1014a 0x8144358647034e) (w 0x1e742b986bb020a 0xd5c3bf87c3117e 0x35340d287cf069a 0x174193899d07ce)) (q (w 0x253417f8057095e 0x279433c89330132 0x26633c819b0cf2 0x1f14052c10519b1) (w 0x253429c8d4d164a 0x27942c0800500ba 0x1633c809911be 0x350454284b9139d))) (q (q (w 0x140cd405d9b62 0x26446f89e51796 0x1634286791266 0x2663e78bf70f89) (w 0x6960b784f508b1 0x45c3a2867515d1 0x4846a88da2834f 0x13442cf43278b02)) (q (w 0x12be26c8204870b 0x279227ac2050b3d 0x242229cc8df1796 0x17dc48746719086) (w 0x2752338c8430ce2 0x243a360c91b0be6 0x306a37bc5f70bfa 0x132c53f47418d9e)))) (q (q (q (w 0x15c3a080028997 0x56a3a0c681000a 0x1f642ad87170782 0x156c5c985008ab7) (w 0xb7423d81051146 0x137c54580570476 0x1400185e90e82 0x1b456288a288f7)) (q (w 0xee41e089f48ab7 0x18ec451811700de 0x11ec4a8855b0aee 0x17dc3a0824900ae) (w 0x228a1dcc0050006 0x13ba036c06d1bc6 0x296451083570a92 0x12ac0ed870f063a))) (q (q (w 0xfe406f431d8222 0x1e1c30d85990842 0xc74451852f0c4e 0x1b42bb857f0af6) (w 0x24dc26f83b911c6 0x272c4ef898d1316 0xc27386a309f2 0x1b600280570e82)) (q (w 0x1b406fc4a11395 0x15c36780050006 0x208a02bc681000a 0x1a1402b406d827e) (w 0x17dc2f5899680af 0x26542f889c0863b 0x54467431d863a 0x23bc6fc87048773))))) (q (q (q (q (w 0x24aa1e0c2810cb2 0x367223dc8ff0bf6 0x196433644a194b2 0x156e01584f68a93) (w 0x1282179c2f301b1 0x7e470944a18bf2 0x163405b81d08af7 0x157c2b68d26816f)) (q (w 0x186e25980da8aff 0x183c07e80511245 0x374c153821a81fb 0xb140b5462784ca) (w 0x18ee11d8d78858b 0x30ba382c9e10e25 0x1d0669387138b0e 0x80434c83eb14a9))) (q (q (w 0x1a6617e866c8403 0x7aa1cec6d70739 0x218a0f5c1fb03ea 0x174c0a746d783be) (w 0x7aa3a2c37506d2 0x7ae18d802105fe 0x1b623a4c11715e9 0x87c55747539b5e)) (q (w 0x48c6064763872e 0x1e3e26c88768f07 0x9643c9ca9f0629 0x23ca3cac16d00aa) (w 0x191e1e5866f0c8e 0x1e960ad876d13d5 0xbfc2f982251ae5 0x1efe10e86268f57)))) (q (q (q (w 0xb4333863f0c4d 0x37dc3be402d8c16 0x1a3a3e1c1211bda 0x19c4ce47c99b92) (w 0x9f41d947dd90f2 0x45c44047e984f6 0xe643e147ff8242 0x1c1638281608f87)) (q (w 0x20565e28b0315f5 0xc5240cc4c302c1 0x1d141d0481b991e 0x20f625e866a8e8b) (w 0x2f12421cd71155d 0x4846c74861844a 0xfac2dd48738b02 0x16ee2fd81fd83fa))) (q (q (w 0x29dc2818b871789 0x37b2281c40f13da 0x77c6aa48cd8d86 0x1e462c0879091df) (w 0x69e112840f034d 0x1a5a491cb131bd9 0x1974335495595ee 0x15c158890a92eb)) (q (w 0xac6347883b0dd6 0xac44e7c5d71281 0x26944c885f70e4e 0x27863418057135a) (w 0x27d64ac86cf1361 0x1a0c02b89ad13c2 0x208641088d293c3 0x26c4367895910e6)))))))) (q (q (q (q (q (q (q (w 0x27de2fb80570d06 0x2562500c4d91a4d 0x25044d886cf0bae 0x278402b868313ee) (w 0x1a0c4d28991135a 0x69a4f0c67900ae 0x1a044f041a78bea 0x26942fc82b093c3)) (q (w 0x1c9c34180571216 0x273c02b870b00ae 0x27d4340868300ae 0x26b2158c0570d06) (w 0x1a0c4f082b1169a 0x1efc47442b180ae 0xc2c347883114ee 0x26942f5862105f2))) (q (q (w 0x234c43989408f7f 0x249c1b887590c8e 0x137c4d285eb0f7e 0x1744326862119de) (w 0x26c4367895905f2 0x15c34189e10562 0x1f0c38188b28c8f 0x6644a0874111a6)) (q (w 0x1964493857f086e 0x191c4d386850466 0x17446c285431126 0x256417c862119de) (w 0x13e434689b10d9e 0xac44f080570d06 0x66414c89ac8333 0xac44f0868300ae)))) (q (q (q (w 0x182411941998d02 0x36415480a68563 0xf661ec84fc814f 0x46e27f811b0ea5) (w 0x22f2323c05f1229 0x13ec5b04741823a 0x1ea43a347538812 0x1b609d806c8f53)) (q (w 0x1efe4ea85f11341 0x1e723e1c40f1591 0x291445148bd822e 0x21d6076887491d3) (w 0x31b248acb8b02da 0x2ab469a49e180c2 0x74c0af49f5881e 0xe8c1a549f78222))) (q (q (w 0x8c612082309433 0x27d64f68a7713e9 0x28a60fd85fb19d5 0x4c00780150fd9) (w 0x28be51489c28fdb 0x2582519c5150a15 0x119e23386cf0bae 0x244c3098a2f125d)) (q (w 0x1a4c33f89a91332 0x146c33e8b4d193a 0x35ac3474a2f8c5a 0x28bc23389d6948b) (w 0x28be1f38c5c88cf 0x1fb2524c6570bbd 0x277a3f6c55f0ada 0x119e4a489b708ce))))) (q (q (q (q (w 0x19a24dbca211821 0x9ec23584d70cba 0x239e10f88e68cd3 0x13f204bc48d012d) (w 0x152c00a44a5894a 0x14245a3842e94ab 0x17842f283310cae 0xc3c54a86b68a13)) (q (w 0x334252bc35f0ab2 0xd942e94a658b02 0x29fe5a183a1029e 0xf9c55f85fb1459) (w 0x28b434489c6945b 0x2f2c4f789330cea 0x1fec510800513c6 0x24ca543ca650fa6))) (q (q (w 0x274410785c5031e 0x133c1e08a7305c2 0x199c33683b30556 0xf441e985e9068a) (w 0x2a1c48b82f9025e 0x259442b86c90c9a 0x299436687d30dce 0x275c46f83990b02)) (q (w 0x253434a84f9086a 0x1e2a097c00513c6 0x171638a8a690dce 0x1e2e0fc83e914c1) (w 0x1672532c2c9171d 0x43c6af4a738abe 0x2a2e33c89ba950f 0x253417f84150f39)))) (q (q (q (w 0x1e760cc89a2882b 0x32142234a958d06 0x20e438b87b302be 0x2644033868f1076) (w 0x1a3426284df185e 0x224c43781d90abe 0x234c692855f0b3e 0x15946174a9b8abe)) (q (w 0x15962af868d1536 0x1464538c68114e1 0x29cc2b281991346 0x1a044d945658d06) (w 0x2a7e692886e9537 0x29c44c88a4500ce 0x29c40ef8a9e94e3 0x146428a88931166))) (q (q (w 0x29cc2af8565152a 0x14a428e879c8acb 0xcea2b2ca730aca 0x77c522433b8606) (w 0x7940ed885e94e3 0x232c0ec886690bf 0x14c199485f90be 0xdd61ba8cc680a7)) (q (w 0x164dd80050e15 0x219e43780671321 0x95254ac5f91535 0x17e4198821d106e) (w 0x7ec449886f00ca 0x142a41bc9a51216 0x7646af4a9b883e 0x20dc082814311a6)))))) (q (q (q (q (q (w 0x21bc48589a50bf2 0x1c2c39389a31126 0x1a0435681990d06 0xf9c62147278fd6) (w 0x20e454a868e906f 0x2a5602b890d0e2a 0x194356c6ad10e1 0x19e44dd8a9502c2)) (q (w 0x15c44a87eb121a 0x77c3564a958e4e 0x15c44a8127116a 0x26ca093ca950e4e) (w 0x2a562fc86ad8c7e 0x243441984a10d59 0x18d434289290fd6 0x1a3c3938057024e))) (q (q (w 0x15c3f5890d152a 0x15c54581270e4e 0x146454d41278e4e 0x14642d144a18b12) (w 0x1c9e2c5859e8d5b 0x1fae56c885b1211 0x18aa0b2c06502c9 0x3c13b83dd0d22)) (q (w 0x2a2e28c8013002a 0x26ca54ac51916bd 0x2a6e48689bb0bf2 0x2a7e081808f02dd) (w 0x4b454f8b6f001d 0x15b428e8cad026e 0x1fc254fc55f0ae2 0x20bc4158cdd0ec2)))) (q (q (q (w 0x4b409b87ef1052 0x23c45008dda8ec3 0x1fbe28e859d0b0a 0x314a500c34d13d5) (w 0x366431f80ad07ce 0x1aec0a087070fbe 0x20e437587b31402 0x1314478868f1076)) (q (w 0x50434086708283 0x23c46ed8679160e 0x1fbc28e859d0b0a 0x376c47885d70f1e) (w 0x50628e859d0b0a 0x50431fc4d90f3d 0x376c2ce88f10b0a 0x136c3c7c51d153e))) (q (q (w 0x16144788ddb0f3e 0x50254fc51d0b3a 0x139c28e8a9f0eb6 0x541ef850a8283) (w 0x13442c986fd0026 0x13462af856d0a3a 0x1c1c3ef85fd1add 0x14742d0858911d6)) (q (w 0x157c2b6854d0cf2 0x139c268878e8dfb 0x5060a086fd0282 0x15fc2c48bb10f1d) (w 0x13460a0851d0ad2 0x50426886830fdd 0x13462c48bb08283 0x520a0c6850281))))) (q (q (q (q (w 0x40c0b184311756 0x1a0c131802d1a12 0xa0413d818d0a3a 0xf441688a9314ca) (w 0x376a016c14105ce 0xb42b6816389b2 0x1de452c89ea805b 0x20a441782ff0642)) (q (w 0x5a466a8105025a 0x63428e85d7005a 0xf441c083d3069a 0x3602016c14105ce) (w 0xb9c532802d017e 0x29ca016c1410a3a 0x10dc51a40bf8b0a 0x14745b78141005a))) (q (q (w 0x226c1cc8aae805b 0x314c11288cf0f3e 0x2a2c3ef858b0d0a 0x303c2a18797077a) (w 0x4c43b869107ba 0x2d7c250800f002a 0x175c28e80bf005a 0x5062c58cf6805b)) (q (w 0x142c288858b028d 0x2fc348802d0bae 0x185420341478a32 0x15a469e845908ba) (w 0x1b840098cf30b12 0x146405f8691028e 0x51e00a800f152a 0x20dc0c6c7d113d1)))) (q (q (q (w 0xc361ae830c8503 0x208a285c38b1045 0x15c4a0457f8d9e 0x161c2b246e19286) (w 0x1e3e33c89ae8dfb 0xb8c034874f04b1 0x1f4636689ae8e9f 0x29964d887ef8cf2)) (q (w 0x1dd43278b2d0685 0x17541d58c950442 0x1dac3b88a771712 0x16941af869516ca) (w 0x28e467485048687 0xe0447982890686 0x16940fd8adb16f2 0xefc1af89a517a2))) (q (q (w 0x22cc2f486131216 0x25bc3318b1110aa 0x1fd400c81051352 0x103c4ac812b026a) (w 0x269c5328b4d1322 0x19fc49386a3171a 0x234c09c89a30b02 0xd0e3c789b10262)) (q (w 0xcc4164804f0489 0xb262988855065e 0x28e21a1cb8d0686 0x1fe43198b6503fa) (w 0x17b42d2874b0ed6 0x1e3e1b183cc8eeb 0x1f4241ac67f1069 0x1e4c57d47d18332))))))) (q (q (q (q (q (q (w 0x1424459821d06be 0x25643038663169e 0x26bc49381fb0fa2 0x26c421a86790cfe) (w 0x26941a1889300d6 0x18143268c0a8fa3 0x2e243128259189e 0x1dc453b87510f62)) (q (w 0x7ec1af83150ed6 0x299620785fb00d6 0x2994539c67f124d 0x269c44989a51166) (w 0x13e409389af0fa2 0x27a2093c6630686 0x193c2348a658af2 0x2ab431283e50dc6))) (q (q (w 0x27b453b838903fa 0x17ec3a6874b0ff6 0x2ab40674a938b4a 0x1bac4f68b65019f) (w 0xfac40187f91472 0x16942fd8ad10c0a 0x88411381fb081e 0x33a54ac06b102a)) (q (w 0x1fec373877503fa 0x1894403880d14ee 0x2a5431a866b0c9a 0xb5c171886f09ca) (w 0x884549863304b2 0x25bc0fd8815044e 0x16942fd806b1352 0x269c093895914e6)))) (q (q (q (w 0xd0c44989a50fa2 0x8744ec40cf9362 0x57a093c9a71ac2 0x2564437886703ca) (w 0x25620f2c2f905f6 0x26bc37981fd8d9a 0x13e459782278cf2 0x187c13542598686)) (q (w 0x1604093821b05e2 0x8e409f804311a6 0x26c44d282590fea 0x41433f80cf1216) (w 0x242c27c8435106a 0x89c4694127819e 0x8746b08581027f 0x4fa113c9a70662))) (q (q (w 0x49c54282270222 0x26c41a18893134a 0x2562093c0cf1216 0x4fe09d8bf50fde) (w 0x1c340f286270ccd 0x140c30f821d0c9a 0x4442c08d6119ce 0x1694207813f11a6)) (q (w 0xd0c44989a5086a 0x19fc067890b1362 0x13e441a4127824e 0x269c2f68126827f) (w 0x10d4067890b027e 0x123c6da40cf934a 0xbfc491412788d6 0x7960cc8928827f))))) (q (q (q (q (w 0x1442113cc7f10c1 0x145c09c837d1996 0x129c206843e84b3 0x129e2f9868e86fb) (w 0x1dc228bc4b10861 0x189617f876b0d36 0x13da313cae119f5 0x12442ce46338ad6)) (q (w 0x1dd62ae859c8d37 0x29b42db47d18b0a 0x14740998a748fdf 0x2bec3e38d4c901b) (w 0x1ac0ae47c780d6 0x276603587769247 0x1a5c536cadd1a99 0x18ce294863294e7))) (q (q (w 0x1102392c1350e49 0x6644f14a758b0a 0x3ac07b88269527 0x4ac09a8826952b) (w 0x1ec0388826953f 0x189e31389ea9543 0x27d2551c67d1361 0x27924fac06100b2)) (q (w 0x10a45244aab9546 0x2ac61128af8955b 0x156a4aac2ff12a9 0x163c287402f805e) (w 0x8942078ae88ab7 0x5b443a81688b1f 0x940b748758252 0x2e8a43ac87501f2)))) (q (q (q (w 0x2ae613d827d0546 0x380255dc5271939 0x26c255eca3b021e 0x7c451d4ac58d0e) (w 0x2b260358c6e958f 0x305256cc26113a9 0x10a454b4add827a 0x159c2ae800e952f)) (q (w 0x1ac522402f805e 0x2b8e2c2850e95c3 0x353a57ac68b126d 0x1f446074af78ace) (w 0x26c457dcb6f15ee 0x2c0e58b896895ff 0x2bfe4d8851515fd 0x26c248ac91502d1))) (q (q (w 0xd7c18a4b078d16 0x2a2434382169627 0x22a10bc2a311e6 0x306c42980251742) (w 0x26842f486c118e2 0x1c7c6ad868f17fe 0x1dcc52c87151066 0x6644f381f31626)) (q (w 0x214e48d831b02a6 0xf3c0ae811117fd 0x85441d829d0e2e 0x2684015806b1ab6) (w 0x230c2b58d7f035a 0xc6c48d802910a6 0x26fc10b87e3126e 0x2bfc55589b10d16)))))) (q (q (q (q (q (w 0x8cc292802e835b 0xa9c4bf402f85f2 0x37c17c802f0436 0x2aa2017c5e91316) (w 0x1dfc3758ded09aa 0xe04546421785f2 0x33ea119c34d079e 0x1dcc38a815d0876)) (q (w 0x45c4d082331552 0x53c55e88e28467 0x1f641198d7f1186 0x82c0f982f9042e) (w 0x24dc5638937005e 0x26fc4d881f3160e 0x2aac0d6895115fe 0x85e3438c1a805f))) (q (q (w 0x2bb441d82338d1e 0x10ee34581f3126e 0x10ea2e6c4a90b99 0x26c40d68951005e) (w 0x17f4612402f9556 0x6640178b02835b 0xbe5558aff137e 0xbc0f9831511d1)) (q (w 0x26fc0cc8b168877 0x3602429caab15fe 0x2a3c48a402b8056 0x2ae4343821a922b) (w 0x21d46c8825f0d16 0x14a401589150636 0x82c17c826284bf 0x2ae2131c5290056)))) (q (q (q (w 0x98c10d497f853a 0x208c03a804f01f6 0xc6c4bf825f01da 0x14a443a802b122a) (w 0x228c42989691362 0x2bd44d8402b805e 0x2a3c18d83b2809f 0xa8c0b483c90252)) (q (w 0x85413d827d053a 0x3642094c30b0a52 0x10ea094c129004a 0x230c1af821703e2) (w 0xac027812901ea 0xbc451885312d2 0x2bfc4df819913ce 0x2542015c9b11556))) (q (q (w 0x20ec37589eb0e4a 0x208c461835f0466 0x54c47480ed01ea 0x26c40cc89e70a52) (w 0x54c54781b8805f 0x7c634389ca8253 0x10d409482ff16ca 0xfca094c91b1362)) (q (w 0x2b144e542178902 0x279c1af82ff16ca 0x5a210dc91b0332 0x14a42d1425f951e) (w 0x1a1c20242638ad6 0x13dc131848f053b 0x1bac10d88c30ad6 0x10d42fe868f1076))))) (q (q (q (q (w 0x14a4017825f1236 0x1bac094421b9362 0x230c1af82331076 0x279c10d89a11afe) (w 0x2bd401789b10332 0x2bec4df402f9362 0xbe4d88529005e 0x992094c6d113c9)) (q (w 0x108c315421b85f2 0xbfc3128b648467 0x98e07a863284bf 0xf262e586730315) (w 0x2d621f9c6790335 0x107c00744058c92 0x12443cf441f8d22 0x1e7a21dc5450966))) (q (q (w 0x6fc2ce84cf0aba 0x12ce2988af71336 0x16742d184d90fb5 0x24ac23d86da8c67) (w 0x15342598927199e 0x131429881af0c66 0x2494272886300d2 0x11ee42a88ff09be)) (q (w 0x2e34495844d1259 0x2db44948ccf01c2 0x23fc493854d08f6 0x14c442a84b30c66) (w 0x184c588447b835e 0x11bc2b780a28967 0xb4e16980c28147 0x8ba319c6cd123d)))) (q (q (q (w 0x28e00680f10146 0x3c649b86cd147d 0x1cb406a80ab10c5 0x1ff45d6877d0186) (w 0x22a424d8499064a 0x28c3cf82250732 0x24845a88589123a 0x17a400c800b125e)) (q (w 0x14c45c581051622 0x23fc48f847b118e 0x2e3449685a510aa 0x24dc34a84b31256) (w 0x15dc51f854d01e2 0x249a051c5450876 0x24a422680ab8cfa 0x10ee259892b01ab))) (q (q (w 0x10ec5b780a31275 0x21545c688ff125a 0x14c4492854d0016 0x249a051cb110c3a) (w 0x161433e89290502 0x353c3cf443b8aee 0xa0449485890d23 0x181c496843b0aee)) (q (w 0x17a40518533124a 0x14c4259892b1622 0x1abc226443b8156 0x23fc4928a3f1256) (w 0x2c44303892d10aa 0x14cc33e89270876 0x1614348443b8966 0x10ec49486af8b12))))))))) (q (q (q (q (q (q (q (q (w 0x28c68980a30a62 0x24b422689248147 0x6c47f86070c3a 0x38221dc5e9124e) (w 0x89e1128da3044e 0x12cc495867d0875 0x5b221dcb110a9a 0x18743b086db9976)) (q (w 0xc6c29888550c0e 0x14c425986930146 0x1b6a392c43b1252 0x4e45c28b83067a) (w 0x24a43498725123a 0x24b219ec5310876 0x16144948b8d044e 0x168c47884d90f3e))) (q (q (w 0x23fc49b84b31256 0xcf423d88c710aa 0x2e3416442278a62 0x89c48e8bdf067b) (w 0x14c42ce82278146 0x1104096882e8877 0x89c05185310a1e 0x24b421d854d01aa)) (q (w 0x12cc49580e1171a 0x5aa051c85511fe 0x2cc34840d585a2 0x18fa059c0bf16de) (w 0x15bc3cf4227899e 0x366c117859c8877 0x1abc2ce422f96de 0x28f42ac80aa8883)))) (q (q (q (w 0x161421d40ab9152 0x8be5b7822f0882 0x231c43184e516d9 0x1ac5f381d303be) (w 0x23fc56088a90156 0x35a430e822f01c2 0x19ec28d80a3110e 0x146c349867d124e)) (q (w 0x156433188a88157 0x24940d3844d123a 0x221c51e88ff169a 0x38649589270146) (w 0xa6400d85ed1249 0x19ec495867d124e 0x8be331891c8037 0x19f433d801b01c1))) (q (q (w 0x6e0558929125a 0x19bc33682ab01a9 0x79437840d5868a 0x6c49984f901c3) (w 0x1994176865c8877 0x113627286d68883 0x239a23dc363079d 0x147c50f463f860a)) (q (w 0x1106220866e8a3f 0x143a2dec4090b79 0x1964170450f8286 0xd8a170c36306e6) (w 0xdce14683a105da 0x2884594828d1151 0x19f449384ff0fa6 0x2472348c933147a))))) (q (q (q (q (w 0x221c3488117071a 0x1782348c9330146 0x1b54364821d0c9a 0x1dfc42b822f0732) (w 0x22a427f87d90dce 0x1a4446389810222 0x181c05188870d2a 0x24cc49b801b147a)) (q (w 0x19408b87768d23 0x28c44382fd10c6 0x24cc34882f911fe 0xcbc08287808d5f) (w 0x1abc48e822f0746 0x1a4649986910ba6 0x1832055c0ab1265 0x13ec0ae460d8a5a))) (q (q (w 0x1f2c38b87b1088a 0x24ac2fd8abf0f9e 0x8ba222c88700d6 0x11142ac88a914e6) (w 0x24940518887147a 0x15dc46e8ac11256 0x249c05589290d22 0x3402117c9330cfa)) (q (w 0x35408b8559089a 0x28dc1e8891d1152 0x23fc39e82f9071a 0x221c51e8ac1045e) (w 0x160446388dd0146 0x2ac49486910aee 0x6c303867d124e 0x1a5a00dc933126e)))) (q (q (q (w 0x19ec00d40a39806 0x135c660401b9266 0x50e0a185128157 0x1b62117c4c105a5) (w 0xa72169c06100b2 0xe3627b848f08aa 0x27ea222c01b0c65 0x1e14499444d8c42)) (q (w 0xbac05a80a688ab 0x79428c80b2814f 0x13ee3008aac89af 0x1112318c2fd0c61) (w 0x111626b89350d96 0x383a26bc4d70de1 0xbf406e463381f2 0x158e2b18acc8d23))) (q (q (w 0x1abe2c285890f3d 0x1292167c2cf0185 0xa7c16244a38946 0x114c65c42c5868a) (w 0x722229cd290a22 0x12960bf83331612 0x218a36bc7eb02b9 0x326410b46db91de)) (q (w 0x7c14a85b50912 0x132c2c38008803f 0x41c08686d8852b 0x13b4243848a820f) (w 0x109c15c448989de 0x122e23289e6884f 0x132e48d85fd1341 0x26822dac6cb1361)))))) (q (q (q (q (q (w 0x1b2c41147258d9a 0x1dde36789668ec3 0x225215cc42d0571 0x2432216c89300ae) (w 0x26ea3c0c90b00ae 0x127a3c2c9ad00ae 0x3e423940298052 0x1ea4063449f81da)) (q (w 0x1c5c4fc479f8836 0x31c19147a99076 0x10c428840c78642 0x21aa288ca4b150a) (w 0x123edc55d0ace 0xa6c04b47eb8cf2 0x20be09c8a9e812f 0x349204dc27d0135))) (q (q (w 0x180452448538ae2 0x2ae30a80aa90eb 0x1da2119c5190465 0x17dc65a47698bae) (w 0x1f0e2fa87c291bb 0x29aa06ac2c501a9 0xf43cf48e9826a 0x179e17f85e68f3f)) (q (w 0x49a327c64f1569 0x17d45644127892e 0x1b961f386e491ff 0xf0203ec2e300f9) (w 0xf6408d42e384f6 0xf060a986d68237 0x274a1ecc06b13e9 0x272236bc99f0be2)))) (q (q (q (w 0x81a48ac9d30bd6 0x5f41d188f30d8e 0x1ef43d042078476 0x2a44a446c78416) (w 0x1e7a054c62f0c5a 0x33ec27f824f0952 0xc38787d319a6 0x1acc276424f822e)) (q (w 0x93c52c8a2113d6 0xbfc3f083230642 0x2e44280424f822e 0x1c3c00185e902ba) (w 0x1194581462f8fa6 0x15c2a184768f3f 0x1ef62a188a28f43 0x1b2c45147a18f42))) (q (q (w 0x2542495c8a11243 0x24dc4ef89e7049e 0x1bc2127c02100ae 0x1b1469d492d80ae) (w 0x28ec546892f8ed6 0x1b2c4a7493b822e 0x15c496893b12ff 0x5f6479817c9337)) (q (w 0x27d602b899b08ca 0x93c094817d12d1 0x7cc10589f513ce 0x16a421a80570d1a) (w 0x5f63d086890b86 0x279c094821b12d1 0x1a3412780570476 0x16a421a80030bd2))))) (q (q (q (q (w 0x5f43d086890b86 0x27e602b897e93eb 0x276c00087e1018d 0xbfc14886cb0406) (w 0x25fc02b811700de 0x15c010892d1336 0x204439f88130e6e 0xc2d482490bfe)) (q (w 0x1e8434485c3086a 0x86c232420393ea 0x5f44fa82030476 0x5f600185e900ae) (w 0x15dc3cb8c11185d 0xe1a101c4e709f2 0x2cba014c6410052 0x223c199834b030e))) (q (q (w 0xc5410a88f3069a 0x33bc0f982f50ba6 0x190c5f042918b82 0x153401480090522) (w 0x288427784ed07c2 0x137c2f484f914b2 0x2eca148c057126a 0x4145bf82dd05ea)) (q (w 0xa443e9850109fa 0x179420484650d96 0x5f426f805709f2 0xebc00185e90d12) (w 0x1cec1a381ce8523 0x41427f857716fe 0x15c27c87d3065e 0x9404542dd91e6)))) (q (q (q (w 0xf841de845b0b82 0x30416e8a2109de 0x177417a82fd0ba6 0x137c23286650bb2) (w 0xc2f4842718ca 0x15c0be8291075e 0xef602b846485bb 0x28622ecc71311c1)) (q (w 0xfa0c1c3630306 0x161c05888e1023e 0x13f42a586ff0faa 0x16cc1f884170f32) (w 0xc3c0fc82510676 0x16a41a5834d062a 0x14dc02b898913b6 0x121c2a68a59066a))) (q (q (w 0xfe51084ef09da 0x207c4c0888f1141 0xfc0c3818911c2 0x80c0c188c10d42) (w 0x296451083bd11e6 0x87421384350d1a 0x1a2449a817d1232 0xebc02b86410012)) (q (w 0x319416e864302d6 0xfe14880030bd2 0x2c64478c3b08f1 0x73408285bf0c5d) (w 0x1c7c4708587030e 0x60c46080b11142 0xfc387846511e6 0x1904321800902d6))))))) (q (q (q (q (q (q (w 0x319426f805705ba 0xebc00185e9084e 0xa542cd403f8d96 0x9c41268d88823f) (w 0x1dfc3c186eb1476 0x13bc0c4c2ff0f9e 0x276c2d4800307c2 0xa101c057126a)) (q (w 0x842e185a90312 0x253c4ed817d1232 0x1b2c02b8935007e 0x1f8412683228313) (w 0xbfc00181171276 0x2284297811e849b 0x13b42a68029049a 0x2f2c47082030312))) (q (q (w 0x24644ed894f126a 0x16a426f80570d96 0xfc010817d0b86 0x193417e8ba6807f) (w 0x215c0b286c910f6 0x19cc69d86e70e1a 0x27bc1cc896709fe 0x45c02b86cf0b02)) (q (w 0xfe344803e823f 0x230c276835f12f1 0x15bc0c4c9e7126e 0xe1c01481f30a9a) (w 0x1a241d78c0f07ee 0xfc0be84df00ae 0x5ac2e98bb28053 0x1a3409489690306)))) (q (q (q (w 0x319402b89e709be 0xfc01480030bd2 0x2c46ba88a28253 0x94467782f518b6) (w 0x1f3c0c486350e2e 0x2ca42ac83c912d2 0x24dc09488c30da2 0xc2f48689084e)) (q (w 0xa44f3817d1236 0x93a058c057007e 0x16a421a88a30d12 0x15146c141298b86) (w 0xa4094817d8f2e 0x167a014c03f0162 0x2ce201fc5610b0e 0x24dc2bb806f0d66))) (q (q (w 0x137c2b087310b3e 0x2c6124805713ce 0x25a40588b551185 0x48402b89e7162e) (w 0x24da058c7bd12a2 0x1bac4b480bb0eb2 0x2ca457787cf03c2 0x228c46181170ab2)) (q (w 0x279c26f8543007e 0x254405888e300ae 0x11da058c0030d82 0x17cc4e9412980ae) (w 0x150c36589190307 0xa402b80030252 0xa44fc80b08253 0x2464107821a8313))))) (q (q (q (q (w 0x47c10e893508ca 0x15c36583271796 0x2ce208fc0030bd2 0x15343f083210d8a) (w 0x1d6421d85d905fe 0x1a3427384f908ca 0x276c08b81530b52 0x17cc48c811f11c2)) (q (w 0x15c001802913a6 0x2c409481890d96 0x167a058c0210052 0x23b468f41298ac2) (w 0x223c48c844d0313 0x274c45085f30a5e 0x624490420389be 0xa4058820307fe))) (q (q (w 0x24820c4c00300ae 0x2c410181890f0e 0x62600180570052 0x624107c6cb0d81) (w 0x15c01480b10406 0x1b2c4ea41898006 0x15640888b408407 0x12c37988c311c6)) (q (w 0x1b2c3608b1712d2 0x2c401480570006 0x2604460424d8312 0x15c4b3804b0ed2) (w 0x2464138cb17049f 0x9344f389d30be6 0x2c4014800300ae 0x9c445040b18312)))) (q (q (q (w 0x17cc48c89e70a86 0x15c001802913a6 0x2ac2c680088313 0x238423282f90b3e) (w 0xf843c388a1023e 0x137c27684ef0a9a 0x274c2f989190162 0x6244a780030052)) (q (w 0x171c191411f80ae 0x24d408b8cfb05fe 0x11942a187311142 0x1f3c3e2877f13da) (w 0x274c2f98919023e 0x6244a780030052 0x12f42cf411f80ae 0x2ac2e880090aea))) (q (q (w 0x137c273846505f2 0x274c2f989190162 0x47c02b80030052 0x2c623585748157) (w 0x2ae02b80ab13cd 0xc8c0d98229073d 0x1f845778b391bda 0xbfc03786b306ba)) (q (w 0x277c08b8689126e 0x228c368895113aa 0x8405580290b52 0x83a08fc0ab0d96) (w 0xa4001811f0492 0xa44ea411f8156 0x6ce02b8b168313 0x24dc46186350791)))))) (q (q (q (q (q (w 0xbe4344804b0cde 0xc2f481b312d2 0x47c48d80ab09be 0x1b2c00181890be6) (w 0x150c360411f8156 0x2ac01480030d96 0x1b2c06f4029823e 0xc0148057122a)) (q (w 0x1f8426a83208157 0x37e08b82ff00de 0x47e4e485f91231 0x306a0c4ca8306cd) (w 0x150c08f41b38a86 0x15c49581b30d96 0x34a0d9c0290006 0x9f401f804b0766))) (q (q (w 0x294410383b2807f 0x230c1e489370eb2 0x192c13e82ab007e 0x19bc31a89e7059a) (w 0x28d2025c65905f2 0x279c1e4893706ca 0xd241e740d380ae 0x34c46182e10356)) (q (w 0x192424e849902d6 0x174431a86590096 0x17a402b82f90cde 0x2ac01484df0006) (w 0xc02b8c1b1606 0xa1c2c8404b8052 0x11bc170859f079e 0x34e33784990c92)))) (q (q (q (w 0x24d41e7834d00dd 0x26044708759050e 0x13e432480d31182 0x17a433789c90bf2) (w 0x119417c82b109be 0x1b3c127894f0156 0xc014811f0366 0x34e02b804b0d96)) (q (w 0x1f1435e85ab1049 0x13b459c893b05fe 0x17643ac854d126a 0xfc460898111c2) (w 0x45c06980090c96 0x1744158894f0cb2 0x47c17c824f0cde 0x1b2c23286cf1392))) (q (q (w 0x15c27384f90096 0x137c00185e90d1a 0x6cc0a980ab0052 0x13e402e89508053) (w 0x25fc27c805c807f 0x228201fc057007e 0x119417c8d5701be 0x16a402b86cb13b6)) (q (w 0xc2f4823d0492 0xa401f831b0042 0x355c06f88a28097 0x17a402b8b0305f2) (w 0xc6c01082490006 0xa401f804b13be 0x1a2413a823d0b52 0x17f448c403f80ae))))) (q (q (q (q (w 0xfc365804b933e 0x132c00180570052 0xfe0148003007e 0x1765e486cb1315) (w 0xa40018057007e 0x15c02e8002807f 0xe0449e405d8052 0xf4409188fd05fe)) (q (w 0x1a2417c8951126e 0x26842fe891b0c76 0x13e458b86cb12d2 0xa400185e900ae) (w 0x19da055c05d007e 0x171435380c708fa 0x45c03782ff0fc2 0x18ec3448951126e))) (q (q (w 0x277c4c685fd1236 0x17a427c86cb1342 0xfc2e180290006 0x1be055805d0b52) (w 0x136417186c702d5 0xf4406a8345099e 0x17f448d82f907a6 0x1b2c4b489a11146)) (q (w 0x13e403785e9162e 0xa402b800309ce 0x1364363406f80ba 0x1cf41e8814f01aa) (w 0x2f2c47080df1142 0x119434482f9126a 0x12c2fe863b129e 0x276c4c4899f13ce)))) (q (q (q (w 0xfc02e85a900de 0x17a402b84e709f2 0x1b5a01fc0290006 0xfc02ec7bf0d96) (w 0xe00180570052 0x2a2a014c2f90ce1 0x8cc27d80bd07ee 0x3324414403f8b86)) (q (w 0xe244e5406f87be 0x314a055c9d51236 0x94a05ec4d9099e 0xcdc19040d39856) (w 0x156457740df8672 0xadc0f141239122 0x37b419184ff0952 0xbfc4f889ed19f6))) (q (q (w 0x8942e641ab822e 0x33ec27f85550a9e 0x27b427687830646 0x1c3c3868a2113e2) (w 0x13b20d9c2ff022e 0x1e9c53481e387b6 0x12a451d841b0ee6 0x33ec27f82250496)) (q (w 0x25ac4f889ed0646 0x6cc0ae894b05fe 0x45c4cc8057133e 0x92c3f08d88840f) (w 0x1f1451d8dd10912 0x57402f82070ed6 0x266417f81b31296 0x15c4cf811712d6)))))))) (q (q (q (q (q (q (w 0x17e02f815c840f 0xc4848207149d 0x4440e98122840f 0x48e0a98057133e) (w 0x83e2c5869b16d9 0xc72126c5891635 0xbc451424f8d02 0x26bc00189bc805f)) (q (w 0x1dd2129c5290a3a 0x32043b942718b0e 0xa5633e89ae8523 0xb762ce84910b41) (w 0x2ebc4e28d691379 0x19f44d7899f0cf6 0x2a9a19ac9190532 0x1d4c67d43378a36))) (q (q (w 0x1f143bf89ed1a76 0x253c6a682ff0f9e 0x267c19b89bd01fa 0x19ec4e48a3f0532) (w 0x9a430f867d135e 0x9a648c833513a6 0x267a19ccd691231 0xce01985ed0532)) (q (w 0x35343be8b950f89 0x267c58888a10b8a 0x19ec4e4898913b6 0xbfc33e89af0c3e) (w 0x253c5a689bd147e 0xce419a89d3150a 0x274a134c91904d2 0x45c4a78a850066)))) (q (q (q (w 0x35a44de88551142 0x27244d78269020a 0x24644ed867b0cfa 0x9a6033887a8067) (w 0x1d6a14cc5fb1c05 0x78446043358ade 0xcee2b5859c8673 0xd2e514867514c1)) (q (w 0x168c2a280b10b21 0xd2a058c531037e 0x19ec56f89c9175e 0x267c33e89af0066) (w 0x712019ca3f169a 0xc8a1a5c457092a 0x27f449143af9136 0x2b5c3e143bd9ac6))) (q (q (w 0x15e42be861087bf 0xffe2728d7c87e3 0x1eb20f4c1e91695 0x15842a544178ad6) (w 0x23820c0c1810837 0x20c10444278732 0xcc00189e28413 0x3dc075881e8877)) (q (w 0x11be108826c889b 0x1bac0ae824b1475 0x13fc3eb87d90e2e 0x1a92125c2ff022e) (w 0x4ac09244778102 0x11f61298168824b 0x10ca243c49b01b1 0x4944a744898c12))))) (q (q (q (q (w 0x1ec038881e824b 0x124601f89bc80e3 0x47c21d8687135d 0x12c2f989d30922) (w 0x207a025c919023e 0x220a08fc137025a 0x10ec4de816f1b1a 0x26f428e868b135e)) (q (w 0x124634589af0876 0x5b2254c67f13c5 0x47c44184cb8a3a 0x26f424880f701d6) (w 0x3ae34589af0876 0x26bc075804b1add 0x148455944918d16 0x132c4de44d5826e))) (q (q (w 0x132e34589af0876 0xf9c1f4897b0839 0x1ce43d380ad088e 0x6540dd40ad8f72) (w 0x111c05684ad019a 0x155c2a881d5100a 0x3cc2bb83991182 0x1ecc0b48d3d11c2)) (q (w 0x20343aa872f0df6 0x1a3c41d88390a3a 0x11443d8331129e 0x132c02a8071008e) (w 0x13544cf84910a9a 0x2464185898913b6 0x444f380eb0096 0x10ec4de81370062)))) (q (q (q (w 0x359a008c68b135e 0x1a2447389c903ee 0xc9433a8307060a 0x20cc3bf87fb0642) (w 0x644cf868f1076 0x41408f839908ee 0x11f4470816f1b1a 0x276c2328a7f0a3a)) (q (w 0x26bc21d89bd1312 0x3ac02589190d16 0xc6008844d13ce 0x253c09c851d02d1) (w 0x26f4008844d0062 0x12a434589af0876 0xc634289bc8023 0x24a2025ca7f11a9))) (q (q (w 0x54c29a80950cfe 0x26fa038c43509ce 0x24a401880ad8d9a 0x19fc4dd4031812a) (w 0x201447d40cd8d1e 0x1ecc41c80cc81d7 0x17ec279854d01d6 0x1c404a892907ce)) (q (w 0x250c087804a80e3 0x1f3c38b815d074a 0x1ac018895b00e2 0x692018c0951252) (w 0x191c0b0404b8c2a 0x1274325407182b6 0x10411740cd855a 0x247a075c0d901ba)))))) (q (q (q (q (q (w 0x6e346801b01e2 0x320a078c0831911 0x17f4627411f80aa 0x69600d8454832b) (w 0x223c33487870429 0x6ee30a838707ee 0x9d2041c08308dd 0x247c00d89330bae)) (q (w 0xab45d441a5834a 0x79428e80b284eb 0x79602282468167 0x91e00d8b211265) (w 0x193431886db1151 0x24d4364864503de 0x43c60b86cb0ce6 0x162c35788c70732))) (q (q (w 0x1c5c428859f0aee 0x1a3c41d88310efe 0x24dc0d2891d048e 0x24dc070801b1266) (w 0x3820d2c01b1266 0x38600d89330b0a 0x24cc2b286811581 0x1ecc22486f10036)) (q (w 0x19c070868f1072 0x1314272822710c6 0x6c4998925034a 0x6c49984d7126e) (w 0x111449b40e1926e 0x2cfc34086f0834b 0x38449b801b1266 0xb046b740e1834a)))) (q (q (q (w 0x249c0d280e10a9a 0x24dc378801b1266 0x1bc20d2c01b1266 0x24dc07081a50ad2) (w 0x1bc2070c01b1266 0x24dc00d89330166 0x310200dc0e1110e 0x132059c06703b2)) (q (w 0x1d54069404d8976 0xf42069c21f0efe 0xd0400d40e196f6 0x9fc67e84a6834b) (w 0x26d40ce8992844f 0x1a044d985eb0bee 0x6761b485d3086e 0x1a3c0ce86811535))) (q (q (w 0xd344f58a591066 0x6762eb89430d1a 0x10ac41d86eb1ba1 0xbfc48686811366) (w 0x67451a85d71286 0x91e342801a833b 0x1b2c4ad89bd033a 0x6a0cec9bf0d9e)) (q (w 0xc44d142ad86e2 0xd0617e887a8583 0x1f821fbc5150fa1 0x18fa20ecded022e) (w 0x14cc4d04307860e 0x10de29988d08857 0x21b2222c68d141d 0x1dbc1c084e50126))))) (q (q (w 0xc5407080b1020a 0x10dc2c08b630592 0xd7c137899303f6 0x2d4452786950ab2) (w 0x19e421588b1133e 0x1a3433e83430cc6 0x2d3c4cc81530386 0x184c4ca861f1212)) (w 0x70c4450d26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,139104865665144),(3,9150409306713055330424),(4,1135026966690889852),(7,119860593524869),(8,138550613057660),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(13,1474612),(15,490938544308133925),(16,1491011),(20,8412616123651780976745),(21,11073994836),(22,139102650900633),(23,6198700553194575659032),(24,64681257979041852273532953),(25,16913473660),(27,3991977687542609296293890848427492571015880708),(31,127008962699465),(36,7600914342913118437519),(37,576946859428451215444121165960),(38,126457260597391),(39,8456405044),(41,896320791733518471),(43,16979255381),(45,89464347903039054343880711),(46,1135033563357323369),(47,1261030437330010117),(54,824246153117728894),(55,65289927048272686871511094),(56,123622995624126564679286809),(57,93098061459255695694430212),(59,9150490368207477612664),(62,3837215523849770311697),(65,8560320685028630929541),(73,4683326650489069047411050351887272877389692945),(74,454910296507981865),(75,1207024624592855044),(76,103064763508823717417771046),(77,7121222419309793493125),(78,7674638263315883761806),(79,7674768869354344947848),(81,27808503967451400672452633),(82,227059285344343),(83,515044718680813029445344657553),(84,229260389679211),(85,107602884474888985416073269),(86,117656133484609),(87,93703115083725726653259801),(88,623997043328264010243788472473),(89,36573843294889681027776529),(91,932349587141869713),(92,8523359642336978264207),(93,1387177408398270493),(94,125358957011044),(95,139102919524567),(99,767611684168060962188527058950),(102,138554371768461),(103,75264044941172009836642377),(105,130870057143776410199203876),(106,127557309030589),(111,1396149423549374486),(112,9187379374747985059912),(113,118757524660360),(114,15680200877151237996552),(115,12953452607),(117,8818480512723286368396),(119,92367366332456),(120,70125667467949770584432773),(126,75264155630653003640676503),(128,232751467765222564116929134614),(131,14647012049144898576388),(141,14648255077280829923332),(143,1896090761817169942),(145,60449501097045837022994457),(146,9297848146914588983350),(147,8560325190828690899118),(148,122060489228445),(151,614073271440084232398845943881),(159,3210012724991399206937),(160,14430052511),(161,999917328065290399),(163,76472601839428615938842817),(165,963870386419859607),(167,106114684649631),(168,963870386419851397),(170,812120100536059364813488463895),(177,120960709140633),(178,10330361345906179227665),(179,9187518998432269648040),(181,12483674284),(189,389329884951174371177438964367626783047694),(190,14698487961),(192,122060488827037),(193,9298194909241751183401),(194,76473708216164544665788457),(196,9298230997419579539653),(197,4612235516961259692061),(198,1607841698129043529),(199,1878068121399910453),(202,99136381680793537099407385),(204,2072663),(205,139104864895076),(206,14362288214),(209,8560329700476840386693),(210,106115557081140),(211,3800421132487614603289),(212,1540282755446136851),(213,68623545440669773027871412581386518553),(214,89464975092337560468619289),(216,15348159483824466067464),(217,46691668915615212095897234805843370009),(220,675621316422336536),(221,8486533710934493790361),(222,100063947726902),(223,136904097530009),(225,548888),(226,574473094970082798742581878982),(235,136903963312281),(241,119696200490826644033486914),(242,1035927981531652233),(244,8560262142083443777672),(245,421967749017621098016838501415330152333316),(246,14899937425),(247,139101979811997),(248,14295220324),(254,954868682642661460),(256,107605761608481293115760645),(257,126452226793574),(258,1117015316825890936),(259,60452489478600126802354201),(260,8560194570494967881861),(263,118761685885087),(265,563016480854810653),(267,11953940565911451246596),(268,4464580466589988864008),(269,1044941227764793508),(273,3210062261838185570311),(275,36573806351875132920946713),(277,463918594066366471),(278,262460819745340580137078677510),(279,131402243891334),(280,1040435979809448071),(281,127008023060676),(291,2072628),(293,3468379729265103806489),(294,120960776331471),(295,1139537162984693865),(297,1135026413377650809),(300,69521167687169556727668870),(301,972894627769270419),(302,487301963811353673864738312059618219671556),(303,3800484175735572308009),(304,11437445230550093045801),(305,117111142981785),(308,9297807599670575439881),(311,106115154305177),(312,120411020501151),(314,130302598029444),(315,1035947774888738918),(316,1806001728584532012),(319,93695551328666361425813529),(320,267426484357436314166170918985),(321,76170517971993845298725020),(322,131407076270254),(323,106115691282591),(326,106114684543133),(328,1391629878721429512),(329,12953313341),(330,138555176222804),(331,972891331717488790),(332,89464237222577361335427080),(334,959378884239335556),(338,3991983132392807325053001755931206494487461892),(342,139101174472756),(344,127007486189744),(345,108210298305266000844955695),(346,7084410015749225414812),(348,1044962121572868231),(350,89767428043307229095829545),(352,64685353223780759960363033),(354,12819341489),(357,3984960646211910934569),(358,1076487319165960318),(359,927846537203146886),(361,14647043593583743614985),(364,1040432130981879958),(365,14610298719827592028177),(366,14899937485),(367,106115154411670),(368,623991906020791995925701984413),(369,70126220897294129323958441),(370,32038895664264827462058000),(377,7674714831655569309836),(387,262463237633895815541051154436),(388,7969916788280344510597),(390,11363757328498919055401),(395,110513200767111),(398,1035953272043544681),(403,572004985123160095),(410,118761014403217),(411,136904701567145),(412,9297861642865567080473),(413,122060287942813),(414,136901479833750),(415,586815014419263926450411569160),(416,1135013220848730128),(417,1121512867729973332),(421,574473095154568256077478568134),(423,1387144423049437213),(426,10404391531424638009371),(429,128108607766600),(432,12953510063),(433,106115557081245),(435,9298230997419579539660),(441,12953313437),(442,139102986444973),(443,16711139400),(444,3800484176835083935785),(445,106115154444445),(446,886464203882927368394676707396),(449,127007486189734),(450,122060556329105),(451,125907840344228),(452,13134545706772720951337),(454,66498890031626076663390340),(462,402911604467305548626650698080924291088388),(463,311992928795602618697247981598),(464,12953551007),(466,12953510069),(469,13208364209916567396422),(471,255046175499114172394724704278),(472,105565935476894),(475,136904834859108),(476,65894058146376852752597022),(478,3800421132486674948118),(479,12953551031),(480,10331077493571463618582),(481,106115489849489),(482,238048294395957),(484,563009332753899549),(490,80273342496835),(492,68623504908040331697814292930874253321),(493,119688268305299409180672066),(494,108311694327940),(495,31133049971391631775309849),(504,2576128491667288976621953020477446),(505,16979525732),(507,14698602709),(511,118761551274129),(513,954875284611965060),(514,1044947826982125741),(515,1026937276964839556),(520,136901412061238),(521,229254953082953),(522,614073270296354544392610226198),(523,972894630990553221),(525,122060488810650),(526,2150183032292206961375767593132057),(527,981902929958609095),(531,9297870651718048931895),(533,136899466346568),(534,1139528367697231896),(535,963883583378350214),(536,1035941177416278150),(537,1035945575865442438),(540,106115490046097),(541,138546787311701),(544,8707908164362255843521),(546,136903761535048),(549,153941761531912),(551,307041168638452088749129244700),(552,122060086575261),(553,8597218685024631701641),(559,591805464962424588981524570308),(560,4464580488029794443289),(561,421971238626495623837783361260723659489286),(563,7181353014),(564,15053020595190753755202),(566,112709740839044),(568,1121515618052923526),(569,113809252466820),(572,120406322233476),(573,869299193499730077),(577,9150301217023463555192),(579,8154397742013869072526),(580,8597146621932096512134),(581,138551351017593),(585,16711868617),(591,959380530352267398),(592,14430101705),(593,188022327484495),(594,510088727061914897865130557584),(595,206716307038249),(597,1261055728781877273),(599,1117015317161435256),(601,16711983257),(609,154485410668580),(612,1824002384541089808),(614,1044948926493753519),(616,118761685901457),(617,932341890560434316),(629,1544803397369626653),(634,9150575966840859910264),(637,127008962699471),(641,124828342847467733249613897),(644,8560329701025589420198),(645,5387052824445386743863),(647,999917878961954975),(648,65289927286993157224734870),(651,1035942826683719814),(655,136903627710633),(665,16711753881),(668,9150296695277598728245),(669,89464975227449398050234376),(671,107598198429891477224464425),(672,1040450275608436886),(673,13490266265),(676,1044962121103048879),(685,986407080079646870),(689,999919528094982301),(697,139101979771037),(701,49187399129987718660791845226631184389),(703,657599221734514753),(705,119860794556553),(711,31133049917338539434254358),(723,999920078253678749),(728,1531279405287645221),(730,116556622143572),(733,13134536697924534214661),(734,108206203155103788065808425),(738,1062184593451192378466970574870),(741,562996686222671901),(745,12953534641),(747,16980123831),(755,108209781791927237838544937),(769,139098422280216),(770,13134568225872583925796),(774,16711999689),(776,262470492295739760873408970758),(780,1121524408776425544),(781,8228180198764080906376),(786,11400551763843150684201),(787,3210048753788418170905),(789,1040450274668888260),(792,130857722978449),(793,8117540287059971874949),(798,1639378441399271468),(805,1135037413527748780),(807,38387232159456451411697686),(809,1648378493358686254),(810,38085258972469627871150124),(813,1261048032200433681),(814,131407076245678),(817,12953510045),(824,1026930677478531177),(827,235303676428338),(840,936854835097075848),(843,10330568534580795875353),(844,1071984268623224977),(846,127558852403366),(847,31435465893739874790965256),(848,1387137825308483613),(854,120960709165257),(856,38387195256937462955900969),(858,11363757359288130379812),(860,941366134996271120),(863,1117014217448464504),(873,1751936540138848260),(874,11437553313091718209561),(875,9298194951023394496617),(876,1787965337157812228),(878,1860014135639719955),(879,1823994134176776196),(880,1139528367697477686),(881,1842008532686258180),(882,1878056576125411401),(883,3514711),(884,3514653),(885,3547445),(886,228700566265864),(887,1878028534149201939),(891,1026913082138239049),(892,3481873),(894,1139531112919277652),(896,869298093988085919),(897,106114684666013),(898,31435023117833409923325960),(899,981897982156275784),(900,99135754491495030974521361),(901,16979525716),(904,3449113),(906,3514649),(907,3547417),(910,3318043),(911,1261055726500159513),(912,1121524412534521910),(913,10367484533577982648346),(914,109959551975489),(915,120960709165215),(916,3547421),(917,127005875159175),(918,3514655),(927,3186983),(928,14647106643980540108804),(929,3252519),(930,16980123807),(932,819741999438700567),(935,2109551357672841624852033526038545),(936,3481897),(938,3547433),(939,127555160875089),(941,14765719697),(942,31133566511758590756855830),(943,1819512527466643500),(944,657599221734547577),(945,11437553313092724973609),(946,32039854998555396720312336),(947,218259904036963),(950,2531609),(955,1135012667737473145),(959,3547447),(960,1139528367697362984),(962,1139547059529613432),(964,106111328239644),(965,3136275284443835736069),(966,9150553435095270719608),(967,106115624190109),(968,4685864846376405737503),(969,163281503690788),(970,4381379329379337566497768969936932),(971,14899814553),(973,3252549),(974,139102583947348),(975,16913006713),(977,139101711081625),(978,2213857015963857395734),(980,1697904891965734937),(981,4464575966839457521686),(984,3481929),(985,3514697),(986,229256362475570),(987,923334691171475592),(988,14610298737421724516418),(989,237502699683890),(992,1040453574210543817),(993,99135717629532080812924953),(995,30528513220553829893062681),(996,36574064795469738422878230),(998,37782658488106155097006109),(1005,1117014217918627960),(1006,9150485859658302169097),(1007,981897982156013608),(1009,106115490046121),(1010,12953452605),(1011,122060287844497),(1012,105015575683230),(1013,16980295800),(1014,139103053660267),(1015,881489780646695507367008419908),(1016,1026900988382969956),(1017,900800198816596040),(1018,954843394345042004),(1019,864771401797632064),(1021,3416421),(1022,2535603289261842429467073706270749),(1023,711652309847171095),(1024,972894628037730454),(1028,3449191),(1029,3481959),(1030,118210788843673),(1034,255046176679795866753950859272),(1036,2213847999418753818632),(1037,196266852524068),(1039,1134987379439861884),(1040,9335007370532249829406),(1041,80273342496894),(1042,227057339220018),(1043,963850593599782998),(1044,819735405523927094),(1045,1035908187637710950),(1046,684627416702812184),(1047,824242854582845526),(1050,9187518997882446733481),(1051,107598382910852910686052425),(1054,1062972121566273712),(1055,126034354072493372836585513),(1056,127007083143303),(1057,4464580474287509905446),(1058,6247244621162532862840330510188548),(1059,3416445),(1060,6247244621162532862840330510475270),(1061,574473093641755076055350427813),(1064,3383679),(1065,139103120367761),(1066,16711491737),(1069,900803498021822473),(1071,864777999537676313),(1072,108202661339699891323461673),(1075,7822320286348798533641),(1076,1139538264443093156),(1077,1117012568181407864),(1081,4686017987457581506591),(1082,127008962633926),(1083,981897982156128310),(1094,1040449724912705683),(1101,11474338740137988890665),(1102,13134550211474074664996),(1111,9150634525732254580777),(1118,93696436884977388666396697),(1126,93696436993075874351194137),(1127,711649014467035166),(1134,99136381775375726545518600),(1138,12102005439999112716358),(1139,2150098843603716459575852614696964),(1140,972895729294188679),(1141,1139547059999326328),(1143,10330505459994743455761),(1144,14765719759),(1145,106115691372716),(1146,544994935452770340),(1147,8486475169636828758163),(1148,120960709157065),(1149,99135643833552435346219033),(1151,89464311009554755215458329),(1155,9150409303414520447096),(1162,9298194966416557285481),(1169,1261048030589820950),(1173,138548666638360),(1175,11400659842538163068953),(1176,1950114167680049193),(1189,1261055727171215367),(1194,26296830048980065459666969),(1201,3468379716069353529366),(1206,544992733543440434),(1208,66527433498692),(1209,31133566403654604560826376),(1210,8707899145068238733486),(1211,186922681278469),(1214,1044962119626621097),(1216,572004983512473625),(1217,1026930674659663941),(1219,1116972980930379896),(1221,1026930674659958889),(1223,8412616104406569263134),(1237,1062977070844797104),(1243,27986206805),(1244,106114684592287),(1250,3800421139085892550678),(1255,1139527266909978678),(1260,3468379739159903019030),(1262,5030587289350263811487800436637816),(1264,99135754586070623149301765),(1268,1540287703718486089),(1269,169328817659957),(1270,3383639),(1271,572004985123258399),(1272,3383607),(1273,2547993),(1275,10330568511489306730504),(1279,423386195876323350),(1280,169337474703413),(1281,1396149973036736534),(1282,11437373172956055117855),(1283,9150548947438628757597),(1284,118211393167510),(1285,9150454360303662465054),(1286,12147720312),(1288,119305065267224),(1289,1135013221251383324),(1290,3468402264857574424644),(1291,3800484190580992712726),(1293,1116998269227999352),(1294,2548021),(1296,3416405),(1297,4685941425714160590910),(1298,136347831435329),(1299,136903627366550),(1301,14899970255),(1302,881516071277998935079553409065),(1303,13134563722822712729673),(1304,16711876809),(1305,122060220833990),(1306,12953551017),(1307,106114214781085),(1308,2150190453584401461496005454520324),(1309,169328482099236),(1312,9150274193224595308596),(1313,139103590645948),(1314,544992731664162824),(1315,2535563671855448907461402672087084),(1318,136902620020788),(1321,8412616117600708796470),(1322,8191345273908451557523),(1323,37783433354946639397535773),(1324,3416373),(1325,139102986543292),(1326,1860043276791914518),(1327,8486371573100698853544),(1329,6247244621162532862840330309050374),(1330,12618144960200965808201),(1331,3837377684775725727780),(1332,3514709),(1334,154488162394185),(1335,136352327770232),(1336,4464580456143554486280),(1338,120411020517511),(1339,3383655),(1340,7010478902823754031246),(1341,1139532766012637389),(1342,860291444891771038),(1343,12953493663),(1344,131407076188334),(1346,127005875314838),(1347,4464580470437675524121),(1348,12953567401),(1350,279253417023799318),(1351,689133764974985270),(1352,905329639316308104),(1353,136347764326487),(1354,7896021699202881994838),(1355,127008090284239),(1356,972888030699503761),(1358,8486502191785355886792),(1360,7895895594564756512854),(1361,16711139412),(1362,886458763938104537795170590758),(1363,136904701575337),(1367,1396149973036736550),(1368,11437445226701668032534),(1371,8412616123095850721344),(1373,16711852201),(1375,1531279404817883209),(1377,8412616117598292582454),(1379,544992733207896100),(1381,1121515616441270326),(1383,153940822065177),(1384,267426484283635815526437519368),(1385,13208364209366676987945),(1386,4685720721840937361433),(1388,93700237089895309034037289),(1389,1035932380182200488),(1390,968374535333118078),(1392,4464580480333884162073),(1393,120411020517526),(1394,154487222747158),(1395,391851654179455001),(1396,3210048751039303434262),(1397,1135043454063018049),(1400,900825487114215496),(1401,11437274089914821238809),(1403,14497259725),(1404,1396146124611698710),(1406,89464237222577360865640473),(1408,1531270607449677833),(1410,136904768675993),(1412,113260906021007),(1413,14765695177),(1414,7084252354570109820981),(1415,15200585535083281694788),(1416,16712007833),(1417,1387177408263913501),(1420,1117013668363755640),(1422,130857454641328),(1423,113260906135695),(1425,1026918033095172228),(1427,103367843513964111937658905),(1428,186925366026269),(1431,963857191877664901),(1432,120411020517574),(1433,972895730301067411),(1434,169876224393224),(1435,1116958684661604383),(1436,423388948346871830),(1437,4464575992129231691817),(1442,12544812900801583947840),(1444,314470321470415540720478142508),(1445,1044953874296242312),(1446,2040009),(1447,16711999704),(1448,8486475169635688054937),(1451,3800443658184346378262),(1452,1062977069167222960),(1453,864774699862695960),(1455,139102718107849),(1458,11363649245956354228265),(1459,85837127803408787548921885),(1460,85770296107036),(1461,14899937487),(1462,118761685909663),(1463,14497276111),(1464,118761216123037),(1465,14497194141),(1466,122060489293981),(1467,120411020517533),(1472,169880721203268),(1476,3481957),(1477,118757524684933),(1478,16711999641),(1483,1139547058119573558),(1484,103366240837765),(1485,8117414171977157157012),(1486,1035937876733272169),(1487,1135023662853726292),(1488,127558852092039),(1494,129756332302511),(1495,9298185943824139460677),(1498,16711139428),(1499,130857454657712),(1500,13208364209916567396390),(1501,5756068766866458976280),(1502,1121523865865715736),(1503,106115154436246),(1504,96766755176584),(1507,96766755192972),(1508,9298185943824139755625),(1509,572004985123282975),(1511,1121523862778331160),(1512,1135011022027219100),(1513,9150620954450769551431),(1515,972878135497531540),(1518,3210012724991399206943),(1520,106115154411686),(1522,154487558414404),(1523,3394583752916427022344),(1524,27985092676),(1525,2150098843603716468584700197396484),(1526,972895730300788883),(1529,1396149973036507155),(1530,106115154305174),(1534,1531274456545402885),(1535,869299739899117598),(1536,27985150037),(1537,18858344533),(1538,3394583745769601490969),(1539,108202698242201285109932073),(1540,981897982156210240),(1543,119860593524862),(1544,22818824277),(1547,11437260579116744433689),(1548,3137817),(1550,12544812900797154820181),(1555,9298127387684947132540),(1559,9150584980637855940760),(1561,31133234447846165530992665),(1563,869298644079050780),(1567,3088665),(1568,4464580457792821968904),(1569,13134568226422474448964),(1574,1396149423549374502),(1575,99135754491495030974652441),(1576,1261048030589878297),(1577,1026940575633997924),(1580,968378385771577503),(1581,106114751381520),(1583,11437229051169768464409),(1586,127558852468911),(1587,118761685573767),(1589,972895730502393991),(1592,106115624304785),(1594,108202919607636519910301769),(1595,70126220906306276918108296),(1596,8523368657784785150088),(1598,9150566960191495544952),(1605,8560329690579020873862),(1606,8560262142083443769477),(1608,767589927709886204974876516390),(1609,7895918079571503816727),(1611,139102919516314),(1613,3456759802610970293228846808983953707041439748),(1614,16711876777),(1615,9150566960191495512184),(1618,104465886920727),(1619,118761148981407),(1620,1035950524204638342),(1621,972888032578576517),(1624,309517654655852345189688967228),(1625,972895729294188692),(1630,14429708441),(1632,1044961021591658672),(1634,999917878961954969),(1638,8486475169636828758150),(1639,16711983320),(1642,118757524668551),(1643,1540282755445891091),(1644,227055460081686),(1645,6752265023136403062824),(1647,12618036868861838041110),(1649,37480722203628425615786021),(1651,272378244514564324466885181462),(1655,129757942980784),(1656,227064117125142),(1658,14899937481),(1663,15385156583352495956021),(1668,954862087519248519),(1669,972895727280898183),(1670,22817710147),(1672,16712007895),(1676,122060556394697),(1680,65289853509024612403519621),(1681,586853704731496090487578239174),(1682,14899970193),(1683,981901280825409620),(1684,118761685901462),(1689,11437553313092724842521),(1693,1860038328989442073),(1697,549493034635927602),(1698,11437260579116945760281),(1702,186923755413577),(1703,14765719757),(1708,1387177408264028189),(1709,206716306792489),(1710,18858582120),(1712,31133566520765789206003734),(1713,1540287703248609302),(1714,255046176679795867854066466838),(1715,107598235323386772274618404),(1716,16711868585),(1720,20871848040),(1722,1261023840260202504),(1725,16712007893),(1727,14295834781),(1728,972870438513442949),(1729,14765596825),(1730,139103791849648),(1731,14765711561),(1734,972895729159970963),(1735,544992735825420310),(1736,117108257226888),(1737,981897982155661433),(1739,86869808193566),(1741,14899847325),(1746,1540281106178498585),(1749,169328817692725),(1751,1540282755445940231),(1753,8412679160296561352741),(1768,1387164214124494889),(1770,4685720721840870236185),(1771,60453006406309093826953241),(1772,711654505246302225),(1773,120960709165209),(1776,423386195876372505),(1779,1387144422915194909),(1781,66498890031625530464845957),(1782,11437373172956055117849),(1783,1540300897387798553),(1785,117108257128581),(1789,25300795477),(1790,36573843357957120254713887),(1794,972894627769155717),(1795,262474118076930293647676858374),(1796,6247244621162532862840330309115910),(1798,89467521238446478192877576),(1801,6004321182859828938078344638955526),(1802,995408780232728640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2714885 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac416b87e504bd 0x2d3c4cb8a4d0593 0x184c4ca861f1212 0x38449f842b0d26) (w 0x26ba070c533088a 0x6a215c9bd0876 0x18946e844378cfe 0x194172444585fe)) (q (w 0xebe11283ae889b 0xa3c3b18c4d0899 0x226c12f82550c52 0x17bc16586b1057a) (w 0x35d212ac22503f6 0x2642147cd590eda 0x34c3dd444d8cfa 0x4845b2839f0d56))) (q (q (w 0xde431c83230c4a 0x16942f782cb1136 0xe7e17f81fb044a 0x1a344488a111461) (w 0x23441b988b088ab 0x15c5e5899f0b96 0x149c28d89911326 0x81c226446585fe)) (q (w 0x2d341bb8465193a 0x81e21b80e108aa 0x2ddc0ab81df1161 0x1c1c082886d10b6) (w 0x2db41078a2709ca 0x27c438a8d3311a2 0x26546e8876b0ee6 0x81c4c9867b16de)))) (q (q (q (w 0xbfc2328c9d1212 0xddc070843708aa 0x15dc3644207969a 0x5d40bb8a9d1692) (w 0x18140cf8b6f091a 0x2e2437489930342 0x1dcc09181d310a2 0xa24468876b0ee2)) (q (w 0xe0447983a91626 0x242456d899703f6 0x26544b58c9d169e 0xefc5e8834d0cf6) (w 0x22c42ac86950616 0x26442eb899f0cc6 0x7ec58941238cfa 0x199a232c909089b))) (q (q (w 0x187c41a866f050a 0x18d4375846505f2 0x146c594818b0f9e 0x2f444c886950246) (w 0x19f44cf89951162 0x175c33d8663077e 0xddc5a68207127e 0x38421b830b08aa)) (q (w 0x81e2ac88aa8247 0x28ea142c2ff075d 0x44c3bf86eb08c6 0x1eac41d83930212) (w 0xdde112868f1086 0x113a0c0c5870301 0xc8c19080df056e 0x73425f81c881bf))))) (q (q (q (q (w 0x3c4104864a8393 0xbe43108cef0106 0x192a041c4df0bae 0x108c64640f18932) (w 0x28cc2ba42098c12 0x11ac23a858911f2 0xaac335865d1502 0x175c47983a7078e)) (q (w 0xbb456d42b789be 0x297c33182b707a2 0x146404184df0412 0x20c15b83be8107) (w 0x137c28c82090cc6 0xade0328d748107 0xc221d7c2f50809 0x14bc0408b4b0912))) (q (q (w 0xc261fc846b0016 0x6741e3c0030b69 0x175c202c42b07f3 0x2c2a232c083089f) (w 0x1196232846f8ace 0x10cc01186091695 0x3c2ae8deb09ee 0xff4292800b09be)) (q (w 0x1086210862a8867 0x168223bc6cb11c1 0x108400584df1952 0x108629283fd0866) (w 0x6e645086cb0371 0x27dc0af8dd910b9 0x11dc471415f8222 0x1a3c41d871702be)))) (q (q (q (w 0x8c59781b900aa 0x20465385d7033a 0x323469084590bd2 0x105c1fe84330842) (w 0x168a0afc4df0a4a 0x26c20dcc5a10a8a 0x113a1fec9bf0006 0x20e041846502be)) (q (w 0x220afc61519dd 0x10862eb84179b26 0x230a219c9f71b2d 0xe9400d44658d96) (w 0x1c5c2198464874b 0x2302219c68f1076 0x1c5c21988e10e3e 0x17a402a868f1076))) (q (q (w 0x137c2eb845708b2 0x6a219cd7f0a4a 0x24644e989c91676 0x1b2c05544598d16) (w 0x20cc3fd8459074a 0x17a431086090d1e 0x10cc1f083fb0312 0x168465384bd096e)) (q (w 0x2ae29284df0bae 0x10e02280430655 0x11622780ab0841 0x49418b849f02d1) (w 0xc6c01786cb1142 0xbe29284e70bae 0x11401785431255 0x6e422785d70842)))))) (q (q (q (q (q (w 0x674227852509be 0x1d8440f402f8106 0x2ccc571841e808b 0x4a055c519027a) (w 0x14640a28a751412 0x175c0558044824b 0x161468c4045824a 0x20c022802e8157)) (q (w 0x11628c8c6a805f 0xe9c2e9864912e9 0x49623583a311e6 0x114236813d065e) (w 0x274a022c4df0b86 0x14642a085d70406 0x51409e846c8313 0x36a022c0450312))) (q (q (w 0x11bc22740db85fa 0xbe041802f008a 0x267c022c6cb1341 0xbe01785d70107) (w 0x86c09ec2a311e5 0x182c3f1823b07a2 0xd8c5cd414585f2 0x22820c4c2ed0ba6)) (q (w 0x6640ce42038022 0xc5e36689388437 0x229a1b1c3431125 0x11c21fdc90b0792) (w 0x1b344d8441f8972 0x33e06789908843 0x10ce0c587031155 0x168a227cac309dd)))) (q (q (q (w 0x15c435d445989b6 0x256404a895688ef 0x296418a447d92ba 0x25445b448983f6) (w 0x2544e4448d9162 0x127636680328923 0x11c423584cf06cd 0x181c33d85df08e3)) (q (w 0x33c4d1449f969e 0x27645dd8b38819f 0x26cc01888948953 0x2c240e785770952) (w 0xa7c1bf82fd068e 0x11f409183cd07a2 0x2d3400d86a30d9a 0x73e366847c8063))) (q (q (w 0x195c06780310cc6 0x5242848329093e 0x2e345a78b4d0a36 0x34082867d0cf6) (w 0x19fc00d86a30016 0x2544c940318c0e 0x107c23841499366 0x15bc2b0800e853f)) (q (w 0xd7c5c083148653 0x7a220fc55903f6 0xa7c34941e989be 0x181c33d80311916) (w 0xc635182490016 0xc4238c6790065 0x12a636689028063 0x78433782fd1205))))) (q (q (q (q (w 0xca41fd88a70c6a 0x13fc27285770b3e 0x1c5c4f6815b0782 0x24346a687cf0f8a) (w 0x33c48788851212 0x127c28d8657106a 0x6c5c68b4f169a 0x181c33e867b0cfe)) (q (w 0x19e4019800b020a 0x35a40a6415b8062 0xc40ad890110aa 0x2544018c00b001a) (w 0x2d3c5a68508829b 0x56e303891b0476 0x26820a6c14d0062 0xf064e58329812a))) (q (q (w 0x272c4d88b4d0651 0xc433f801b029a 0x12aa018c67d0cf6 0x48c4b483590986) (w 0x26fc45188e3012a 0x2b74547806d03f6 0x56c01989cb1362 0xc433e867b0cf2)) (q (w 0x246a036c67f0036 0x1b44a8414d8782 0x56e2cb8a5480db 0x56a14fc051053d) (w 0xc5c036415b89b2 0x7040ad43c18066 0xf4441485770cde 0x8f432b8b390c6a)))) (q (q (q (w 0x17942ac818b05f2 0xa7c45589010bbe 0x6c5a78373012a 0x1a541e081230cfe) (w 0x250c370814b0066 0x25040368031020a 0x19ec4a286070cfa 0x52e5c686071a22)) (q (w 0x2d6a0adc1cf0951 0x28443e6887f0cc6 0x73e44281c1912e 0x235a1e0c47d1205) (w 0xfee3e3848d1302 0xfec4628981114d 0x1b341e081230cc6 0x1fc21fdcb4d019e))) (q (q (w 0x4ec66d87f30f8e 0x33c34681cf07f6 0x243209dc51b169a 0x874120813b0292) (w 0x146c07e80cf0bca 0x2d3c5a68033053e 0x19fc00d8679171a 0x19ec018806d0296)) (q (w 0x56a018c6070cfa 0x87401983fb17ea 0x5340a486790a12 0x2d3c28d80cf150a) (w 0x6c5a6867d0062 0x70433d86070cfe 0x33c542814d0d1a 0x19f419e8b4f0a36))))))) (q (q (q (q (q (q (w 0x19ec33f801b169a 0x1b633c80310066 0x1b344628bf50781 0x1f1442886c90b02) (w 0x243448789091a9a 0xe0434a864d00da 0x1cac197814d093e 0xcc28d80cf150a)) (q (w 0x19ec33c8b4f169a 0x19fc00d867d0062 0xc421a84108063 0x13940ef886480db) (w 0xf4c17080d51156 0x15640cf40fd87a2 0x1c0c2a588ab02e2 0x165c2ca82e310ee))) (q (q (w 0x4ee17c84cf09b2 0x19bc32c86350865 0x1f9409d41498cda 0xc5c17c80fd0292) (w 0x1a546a687cf0e52 0x2d3c4a88d690066 0x6c04a89010cf2 0x1b449f867b128a)) (q (w 0x181c33e80311282 0x181c0188bcf0cfe 0xd6405789688063 0x17143be877313d6) (w 0x8429888a3022e 0x15c21d89df0636 0x14b44d0867f0036 0x1b655389bf0062)))) (q (q (q (w 0x7d42aa854f0355 0x248c4aa80a30e1a 0x15c21d831b0042 0x1f9c43e40a3822e) (w 0x6cc296815d00ca 0x92c2bb80a31342 0x10ec4ef88a3022e 0x19fc00d89bf00ae)) (q (w 0x2e34018806d1236 0x3f61948bb480db 0x1b407e83371235 0x1b428f80fd886e) (w 0x3f4018831b02ce 0xaac325406d80da 0x8dc173826481fb 0x1b60368aa28277))) (q (q (w 0x183c58841498d9a 0x53633e88930297 0xc4a0adcb111129 0x1f1437588250b5e) (w 0x35341af818b0f9e 0xf4a0b3c01b10fe 0x2ef417f816705c2 0x19fc17c867b0036)) (q (w 0x19e40a681230296 0x1b434a80310c1e 0x53427386790856 0x2e340a4888a8297) (w 0x52e19b84710296 0x221433f80950035 0x2d3c50885310296 0x1d9c0f1414b8d1a))))) (q (q (q (q (w 0xc6c0108a21031e 0x19ec5c68896829b 0x19f4449414b8296 0x52e0a586071622) (w 0x8419083070649 0x1a2c00d41678636 0x24241f3890a8357 0x70608b8c928367)) (q (w 0x5720e7c2c11365 0x248a125c77d0e2a 0xa7e0878d3313e6 0x2b8c10784d11a4d) (w 0x268c469886f0a36 0x574082810f0b96 0x35643b98715051e 0x10dc17f86790066))) (q (q (w 0x172a160c14b0062 0xc421b82e185fe 0x1ac19b890a85c7 0xb0417189a31322) (w 0x52c33c80330c1a 0x212c09d42c18cfa 0x4ee13d823705ce 0x2db428684b118a5)) (q (w 0x43c46b858b041e 0x34cc03642e3820a 0x2a5c629820f11ae 0xb8c491870d13e2) (w 0x52c21b8031012a 0x1f7a171c51b16ee 0x2ddc1718b73152e 0x123445342e38a36)))) (q (q (q (w 0x10dc091860d05c6 0x349a171c67b066e 0x2ddc33e8a9716e6 0x19f445943078a36) (w 0x22b2171c2e3060e 0x116442f43078292 0x16144658c0915aa 0x38542ce8e150b16)) (q (w 0x52c0188a970d9a 0xcc183851b086e 0x196a171c2e30cf2 0xb8c03643078e1e) (w 0xbe438142e38582 0x73c486860f0276 0x10dc16088b50616 0xb8c4c9814b0cfa))) (q (q (w 0x26f209dc67b0c1a 0x4ec4ad86790292 0x6dc1aa413b85c6 0x7e40f584ff0dba) (w 0x27b43af871d12aa 0x27c4191821f1bda 0x35620a4c2ff022e 0x74c3d241b7966a)) (q (w 0x19e433e842a843f 0x1402160c13b09f2 0x1f4c534815d1602 0x1eec3da86770e2e) (w 0xbfc316867d1352 0x4ec21b8031022e 0x19ec06642e38296 0xbec272866f01ba)))))) (q (q (q (q (q (w 0x19e40a5890b10ce 0xc5e02a867d0c1a 0xe4c1cb835d1c0d 0x1dcc6f6832313d6) (w 0x16418b85c50efa 0x842e1869702ba 0xc408b82ff0636 0xb8c0a5813b086e)) (q (w 0x16603682c10d2a 0xbfc6ac830d0291 0x256451b890a8293 0x15f40a6430d9166) (w 0x5241868d4d09fe 0x35646f688bd0726 0x296451089f113da 0x19f402c870f0e1a))) (q (q (w 0x45c21b82ff0b86 0x1a54171814b0062 0x181c09d82c100da 0x1640918af080b3) (w 0x16603682c10c1a 0x232a0a4c9ef11a1 0x17144f7877d117a 0x45c17f831b0042)) (q (w 0x19342ef414d83fa 0x1dfc20488590d92 0x34cc1cc85810f22 0x16433e869511a6) (w 0x10dc09d82c100da 0x2ba0fec0310296 0x2be2e2877d0ee6 0x524171814d03fa)))) (q (q (q (w 0xbfc18d80210cfa 0x52c09d81170c1a 0x1b434a84370062 0xc630380590582) (w 0xd6409f83bb0f49 0x16602b843b022e 0xb1c13d864b19dd 0x137c0e283671502)) (q (w 0x264c02b849c80db 0x2aec4c88c9d0a36 0x48c5a689a112ae 0x15c594843a8277) (w 0x240c1b988c48293 0xcc48d86cd0f22 0xc4488840f00ae 0x6cc08289c48297))) (q (q (w 0x240433d890f067a 0x244421a84e70296 0x2fd20a5c4370062 0x30cc5ab8901020a) (w 0x7f61b7801a829b 0x24041b0812515b5 0x1de43ef8d3309b2 0x6c54e84130b0a)) (q (w 0x246c018867f16de 0x19f44858ccf121e 0x2402092c123086a 0x198c3da8a47060a) (w 0x1d74673864f0576 0x1a5445386390fa6 0xa0459381111ac2 0x103c21d85811302))))) (q (q (q (q (w 0x2414092890d0f02 0x17a448d81231226 0xc448885a50d26 0x19f44858ccf121e) (w 0x229c27589e8824b 0x15c21d814b0b02 0x52e1f380311222 0x15bc453835f1a85)) (q (w 0xbfc3ef84d90b46 0x2a7434a89010b0a 0x2dbc00d891916a2 0x52c486867f0cf2) (w 0x246c21a8125110a 0x243c01889110b4a 0x48c33e890b199e 0x1dcc5348d4c824b))) (q (q (w 0x9bc48082ff061e 0x29fc00d83a1069a 0x333c4878125118a 0xa06091867d1216) (w 0xc42c58b6f1539 0x5362ac814c8577 0xaec48687810876 0xdcc4538281110a)) (q (w 0xc44888125118a 0x19f44858123086a 0xdcc0a688a6824b 0x221409180311222) (w 0x1e04486843b0a62 0x19f448581250a36 0x24045e58436829b 0x246c4c088a70cc6)))) (q (q (q (w 0x146c4868531110a 0x5344624125824a 0x4cc0b44125824a 0x27e17e809e829b) (w 0x2ca140c06102b9 0x287405d40b3821e 0xc42163cd450583 0x20ec37586750b62)) (q (w 0x19c2171c8331442 0x353a186cb9d09f6 0xc5e5b787df0ada 0x19e448c86cd1235) (w 0x29ea092c1251206 0x2fc18b432989b2 0x245c48d86cb1232 0x17a46c24317824a))) (q (q (w 0x6c2e982ff12da 0x1aec1a6837106d2 0x175c480856d0c8a 0x13b42a68a2a866f) (w 0xd5634788331442 0x1fba186c589061a 0x25b4419834d0ff6 0xbfc34782e30366)) (q (w 0x1a0400d890f0dee 0xc343ef855f0d0a 0x240c2eb8901066e 0x242c28c89090d9e) (w 0x49448b83170a2a 0x24640cc890d1236 0x3be092891701de 0x19ba079c0f30035)))))))) (q (q (q (q (q (q (q (w 0xd9400d41258c02 0xc361b6801a8367 0x6a07dc0fb0035 0xc2c08143178632) (w 0x3de07b801a8207 0x6a18cc6890035 0xc2c1bf420d841a 0x8561858214866f)) (q (w 0x6a1b0ca0d0035 0xc2c5e843659732 0xdb661b801a86d3 0x34221b7cd8d0035) (w 0x32ac00d43718616 0xe5e1858dd686ff 0x6a15ac30b0569 0xc2c05443a194fe))) (q (q (w 0x6ee18581ba8153 0x6a008c0110035 0x2a5400d42038406 0x26b401889a68037) (w 0x71e0e382ce8617 0x26ec4f2812f1339 0x360c025845c825f 0xdc466a404b89be)) (q (w 0xdc60fa8314859f 0xabe18a82af1c11 0x2faa1ddc0671ae9 0xf0617f83230ec6) (w 0x17021fdc39308c5 0x1046320866f091e 0xf02125c24b0645 0x7e40fa8aaf0726)))) (q (q (q (w 0x27c43a888ff0647 0x22d21c9c76b0ee2 0x48c33183e7083e 0x19ec4d9861f121a) (w 0x56c33e843706c6 0x26f40a9819d1376 0x3c1dc415b8bae 0x146463b43638026)) (q (w 0xf061af8bdc8773 0x1afc5bb8c7d0b45 0x692219c4a10a32 0x31444ce40a7814e) (w 0x239c02d86de88b3 0x117657589e480b7 0x261c3658683103d 0x253a247c8230cfa))) (q (q (w 0x105c3ed41bd837a 0x15742b3867d0942 0x26b220bcb0b0ad2 0x19d4603449f8cf2) (w 0x20c43bf8a77063e 0xb244d844a99076 0x12ae01889a7086e 0x242c255867b1349)) (q (w 0x15c21d44ab9ad2 0x10242e78c90895b 0x12a611284a88963 0x2124326839b0d91) (w 0xa2417a89170cce 0xb7c54286350c02 0x36bc34a81050316 0x26144eb89e51672))))) (q (q (q (q (w 0x21444f687cf0dd6 0xd7c2ac8b290f8a 0x27b44f489d1095a 0x198c45f8b290f8a) (w 0x12ee1d28b37095a 0x245c50a814517a5 0x198c45f85590f9a 0x27942c084ad07ce)) (q (w 0x51625d89c7074a 0x253225dc319138d 0xbca0a2c003028a 0x21ac04784db0142) (w 0x5b469480c30a22 0x9f413d851d15c6 0x6bc21a813905be 0x28428e88e88143))) (q (q (w 0x4e428e8b8a8143 0x5144a689bb0142 0x11d42ba88f08143 0x23ac2d1414588d6) (w 0x2154486427d96de 0x26d433d89b3088a 0x6c0ad89430062 0x2c298895b02de)) (q (w 0x22d423b89bc8037 0xbce1a6835706b2 0x19e44de80ad0035 0x1d3c1c789be8037) (w 0x23546d9835903ba 0x2f5c21b895b137a 0x8c298815b0cf2 0x12cc0068aa110e2)))) (q (q (q (w 0x243404089930bea 0xc44da801b00fe 0x36cc1f38972801b 0x250c33e84371346) (w 0x15401889b5001a 0x2044c9807f121a 0x3600d84b31366 0xb2c31a82f304bd)) (q (w 0x250c417833c8037 0xc44da890d0036 0x26ec42a89b3001a 0x2432006c9bb086e) (w 0x26d421b88550592 0x56c4a189b30062 0x26fc4dd800d12b6 0x101a006c9bb0966))) (q (q (w 0x19e44de401b824e 0x22ac1af894e8047 0x1d240e089428103 0x1460288052815b) (w 0x121a029c27501ad 0x69405382eb016a 0x2d61108a62814f 0x331201ec03d0459)) (q (w 0x1ad46fd40d78a3a 0x10c2093c83b0dd6 0x56e28d8b3114ea 0x56a0e0c6cd0959) (w 0x280a0adc03108ea 0x118a0eecaaf0072 0x280c0ee83510232 0x4661cc89eb1476)))))) (q (q (q (q (q (w 0x37a0eec56d14b5 0x25b441d81d30efe 0x43c3478ac7150e 0x2d7c60740df85fe) (w 0x88628c80bf0942 0x34116c0570339 0x20241d5427580ae 0x146405f81468593)) (q (w 0x51e28c84a116be 0x48c3c242eb8436 0x1a0c21a814705d6 0x267466f89ba828f) (w 0x86e016821a85d7 0x2884179cd4d0c05 0x51c448868f1066 0xcf6341821b1126))) (q (q (w 0x17c444b84fb1131 0x2244216833d0bee 0xcf634181470436 0xcf619e8679113d) (w 0xcf401682750f39 0xc8c51d42758d06 0x21e42b883848647 0x2b540e981d9117e)) (q (w 0xd463a288de867b 0x1e142c489e5067a 0xcf633c82750d06 0x3ba1c2c6831041) (w 0x1bac17f83851ba2 0xcf42fb868f1076 0xe3e69989b0870b 0x1a3c41d877f070a)))) (q (q (q (w 0x1a0c19e82750bee 0xe1434089a4870b 0x104c41943858d06 0x8b42c48354885b) (w 0x2eda1aac33d070a 0x17a418e80290cae 0xcf40a3868106aa 0x76435c859e863b)) (q (w 0x23441cb8ad50ae2 0x8b42c489a10e8a 0x9d419e831d1322 0x9d60a3831b0d06) (w 0x99c2728b1f01b5 0x15412880ef05ee 0x21b438a81f302ba 0xe640ec877d151a))) (q (q (w 0x43c2f48ad51a66 0x51c13a89a111a2 0xa46c240db8e8a 0x145405f86870e0e) (w 0xa62f481991326 0xa601486791339 0x264c01680db1121 0x51c014899100ae)) (q (w 0x37544c7402984ea 0x25f42d38187116e 0x161464b898b06ea 0x51c3408c530abe) (w 0xbe46c285f704ea 0xa42f485fd01de 0xb43018147049e 0x1e7206dc0290bee))))) (q (q (q (q (w 0x36e34180db045a 0x93e435803104ed 0x61c45f8dd511bd 0x27444f2897d0b4e) (w 0x56c64b8375113e 0x17b4127855f0b0a 0x9d401480db005a 0x17a417c8d85028e)) (q (w 0xa41f985fb01de 0xa606d87eb01b6 0x214c06dc58510d5 0x76445f887903de) (w 0x227c13a8ad503a6 0x27941a887eb005a 0xf1441d41878cf2 0x280435d41ef8d1e))) (q (q (w 0x20ec375856d0c8a 0x9460c380290d1e 0x224c37e838f11a5 0xb8c2db42779a4e) (w 0x1fec46888d707ce 0x28bc4e142e39066 0x18d417180df1332 0xed435186bb1486)) (q (w 0xd3441987fb028e 0x1a3c41d86eb13d6 0xd8a171c1870052 0xb8c2af87ed01be) (w 0xa413a83b50d46 0x1a043f840df830e 0x3c00a801307ce 0x15342af84f30e0e)))) (q (q (q (w 0x167c330870085c7 0x162c17183750d76 0x51c4f5834d01be 0x288441d86eb04ea) (w 0x61c014868f1066 0x37c179889081bf 0x1a3c4198a21028e 0x9dc11681870052)) (q (w 0x1a3c41d877f04a2 0x86c0c3802904ea 0x271a014c683030e 0xa412340df87ce) (w 0x51e0e98c048053 0xc6c010805b0ebd 0x61e1c88a0480b7 0x24aa10dc6cb113d))) (q (q (w 0x86c451422d8bae 0x94633e85d71142 0x8b6116867b113d 0x22542c0840f1429) (w 0x9d601888991ad2 0xf9c13a841f01dd 0x198c21b887f0ab2 0x86c44b88930246)) (q (w 0x175c4508251045a 0x86e1d488a31102 0x1b4a116c5ed106d 0x31a084c1090226) (w 0x42457c815d006a 0xd603987350e7e 0x73a039c51d1b01 0x67400640c78cf6))))))) (q (q (q (q (q (q (w 0x44e13680ee8213 0x288436583191839 0x73e2fe868f1066 0x73e0e7855908c9) (w 0x59c33a87fd0975 0x664eb80190642 0x37a128c5fb0975 0x102428b84430c02)) (q (w 0x160c1688b310cce 0x174c5d683d1098a 0x211c3d886b70c6a 0x94400c87790ef6) (w 0x253434a83990ab2 0x73c4f288df117e 0xd3402a80ef086e 0xd940d281b303fa))) (q (q (w 0x64022899c8033 0x1b2c4d64019886e 0x41400c89b1008b 0x5a40b78011029a) (w 0x91c28e837f1966 0x42407b843700e6 0x1b2c00840198356 0x443b0898680e7)) (q (w 0x10dc016851d06de 0x1a3a00cc1090032 0x3ba06fc5f10952 0xbb41e940f785f2) (w 0x147409b8d0a829b 0x26b200cc1090032 0x6427c83c7025e 0x91c00884370356)))) (q (q (q (w 0x14bc1bf8b228213 0xf4c51a81090632 0x42618b83a50742 0x6ac09bc1450b21) (w 0x7f4156801909f2 0xe840be87970a5e 0x114027416f8212 0x4ba008c2ad0022)) (q (w 0x6ac00880458006 0x5bc084801909f2 0x13e40224011886e 0xe941d08010808b) (w 0x1e5c0be81368023 0x25040148072809f 0x3ec00c8003074a 0x3ec27c83fd0022))) (q (q (w 0x13a001c0190022 0xe841d280450a5e 0x13e421b87851482 0x4407d80f30032) (w 0x1d407740038006 0x6630f80ee8023 0x13e17f858f01dd 0x2c3a039c85501dd)) (q (w 0x160445b83e70a06 0x2c4452867b098a 0x22ac461840f04de 0x139c01888b91162) (w 0x1d658885e909f2 0x1c8442a853f0295 0x16044f487d30ff6 0x2322058c031128e))))) (q (q (q (q (w 0x24fc4a880b106e6 0x1d43318b110006 0x5b203ac5330d46 0x14c40df85e911ca) (w 0x27a408285771622 0x3ba058c40f16ae 0x2c4442a83b70f9a 0x1f2c4f687b10162)) (q (w 0xc07081490f8a 0x1d603a80b18ab2 0x4ec30c839f01dd 0x3ce4ef803113aa) (w 0x238c0908855009d 0x3cc05888c306e6 0xc1da89d51622 0x982058c0750062))) (q (q (w 0x2a44f8831107f6 0x95c3a6874b14b2 0x41408e816d00aa 0x54c0e18225009e) (w 0x2c442f485310636 0x3bc00182ff0446 0x288c04c81e28153 0x1d0416b83d10702)) (q (w 0x894027840f0152 0x70c45c88bb009f 0x172c058803102a6 0x3bc3c58b110bd2) (w 0xc03a885505fe 0x236446d804e8133 0x70c3c5809906e6 0x27bc077803102a6)))) (q (q (q (w 0x2c400182ff10aa 0x38458885e900ea 0x4b422980e2809f 0x272c1c0837880eb) (w 0x19ec1e8878901de 0xc4ea8c5b193a 0x13c00685230062 0x71a04cc0c50d1a)) (q (w 0x1ec04d8691096a 0x1114415407b9716 0xaa403d87f100de 0xd14167807502d6) (w 0xf4c1e8819106d2 0xbf404c869301de 0xc40018c9d0cf6 0x3429186a309ce))) (q (q (w 0x25ca037c68d009e 0x21f44a881fb00d2 0x2d444ea89cb1306 0x19ec64e806f01de) (w 0x3429180030062 0x38421a868d009e 0x1fe453b85e680df 0x58a03ac53f057a)) (q (w 0x2dbc127807b8ade 0x107c03a88b902b6 0x1bc21a80030062 0x342918c9d01de) (w 0x3841f3868d009e 0x21dc03d88aa8133 0x2640ad8b6f083e 0x38421a800307ce)))))) (q (q (q (q (q (w 0xc464e8b5101de 0x1a34027800d0a46 0x98416088b68133 0x235c2d183990ade) (w 0xaec5b78c53017a 0x2641db872102b6 0x1bc07084350006 0x2d4407786930cf6)) (q (w 0x342918031193a 0x23da027c68d009e 0x1be2918031025a 0xe244a789311005) (w 0x2ebc0778b511392 0x38421a8c9d0cf6 0x34291867913a6 0xc4001804f095a))) (q (q (w 0x19e414a404f8d1a 0xb9402d4099809e 0x1a41a9875501a6 0x97c407811d00c6) (w 0xbfc4308d65102a 0x18e40fd82250bda 0x12ac006405b8596 0x13c1a189410d1a)) (q (w 0x215402d80ee8137 0x26a404c8003076a 0xd0c4a0868d0616 0x16e027809b01c2) (w 0x13c02d84b31349 0x16e4748258809f 0x2660fd87930531 0x3ba027c67d009d)))) (q (q (q (w 0x2a24077409b9522 0x237c0ed889e8153 0x22fc0f0889e8163 0x34e6b88d44817b) (w 0x6644a140e192a2 0xeec242876481e7 0x1a5430886b7087e 0x27a45ff85790afa)) (q (w 0x213408a810b0222 0x2d5c38b89ed0f62 0x1f3c3e287cb14d2 0x22ac0408b290ab2) (w 0x10ec20789490042 0x28dc3e180ee8103 0x1ec44f485790c22 0x25243e287cb13da))) (q (q (w 0x42c08a8031128e 0x13bc2a7861081f7 0x45408580fb09da 0x28dc07740fb9292) (w 0x288c07d83bd0213 0x251c1c088c917fe 0x19ec56140fb8062 0x20407d8111138a)) (q (w 0x20621d8031128e 0x2042f6867b1289 0x22244a186e11282 0x2b2c2968527128e) (w 0x20601885310a36 0x2044a680f30379 0x3ce2bf87f68103 0x3cc2eb80291051))))) (q (q (q (q (w 0x3ee31080ee81e7 0x21aa079c0f3103d 0x207c23c80f30cf2 0x27a079c47308da) (w 0xf04256409f89ba 0x29e0fe80a6823b 0x7aa096c3ad0949 0x1b2c079412f83f2)) (q (w 0x4ee17780ee826f 0x3ba0a5c2f101dd 0xbdc077415385ce 0x5be31180ee82c7) (w 0x3ba0d9c61701dd 0xbec07741bf8c16 0x73e17480ee838f 0x3ba043c08701dd))) (q (q (w 0x1fc07740898112 0x1e603c80ee80ff 0x3ba0edc20d01dd 0x8dc07741e1846a) (w 0x7ae11e80ee83c7 0x3ba106c23b01dd 0x844077420b8416 0x88e11c80ee8423)) (q (w 0x3ba11ac26501dd 0x99c077423784d6 0x8e6124824281df 0x85211dc2490489) (w 0x92404742158492 0x22e124808a811f 0xb9211ec76101e5 0x2cc5798c5f060a)))) (q (q (q (w 0x90e347883b0efe 0x91611e867b130d 0xcda124c0f7046d 0x1b34079424f868a) (w 0x8f44c3804f0fee 0x124c3f942519046 0x95c347898684af 0x23d212bca591066)) (q (w 0x48c4c3868f024e 0x95c18a83590fee 0x3cc2f781fb012a 0x91612287f0824f) (w 0x8cc3f94127824e 0x49c41583dd012a 0x646884127848a 0x8f44c38127048b))) (q (q (w 0x49c33e87f4824f 0x95e106832a824f 0x208c0938137130d 0xb5c14c80f6826f) (w 0x4445fa88ce84b3 0x19ec3f88a17020a 0x4dc4138251105a 0xc4415848f0fea)) (q (w 0x1f94313425f8246 0x48c207825f1052 0x20b409b882701ee 0x97e018882b04a2) (w 0x4dc413850b027d 0x3cc128882d06b2 0x1f141ec81b081e7 0x16941f38413081e))))))))) (q (q (q (q (q (q (q (q (w 0x1fc43f985ed1a9a 0x1fdc079867b169a 0xf54018882b04be 0x4dc413848f0fea) (w 0x7b2079c251105a 0x137c29684571952 0x18743fb807d002e 0x7ec2f787f30246)) (q (w 0x20ac33d87f1012a 0x8f44c3803101e6 0xf7409b848f0fea 0x5e21b8251105a) (w 0x261a079c0190d25 0x13a200bc23d002e 0x23ec262859f0a9a 0x1ecc4198a2107ce))) (q (q (w 0x19aa09bc68f1072 0xd0433641b1819a 0x2304267865711de 0x159c2ae856b0012) (w 0x7b62b5833912ce 0x195c17e81b109a5 0x23bc004860110f6 0x23042b3855d03da)) (q (w 0x23020d8c4510b3e 0x2443d88ef0302 0x6c426784d909ca 0x2e7c4e988e112ce) (w 0x60608b8c408013 0x15dc2c08d5d0011 0x45c01989e3095a 0x1a1c4e44009937a)))) (q (q (q (w 0x7b66c789bc8363 0x8f610681bf01dd 0x122a12fc5e50dad 0x17cc03c823701ee) (w 0x1dda132c5e513a6 0x83411b826781ee 0x24542fc807913ce 0x9040c1426b9392)) (q (w 0x109421541838446 0x60c135868704ca 0x52c10580ee8447 0x14447987768483) (w 0x17f402389e70482 0x88c4cf8bc904be 0x99c07740478306 0x279c1988c270422))) (q (q (w 0x170432f823480a3 0x60e6138025004e 0x3dc16f820b0469 0x10bc02881830f3e) (w 0x97c2fe85e10972 0x1464cf8bc90dae 0x14421a802f0f3d 0x60e26f83b880a3)) (q (w 0x22fa023c04700a1 0x48c4b0405196ce 0x13c4af421193ae 0x5aa111c0311132) (w 0x32c20e7c14b039e 0x36a120c55907ce 0x146c12640db8b12 0x190420085c084bf))))) (q (q (q (q (w 0x3dc0d9866e84cb 0x27b459389e484cf 0x1364320826684d7 0x37402080d884db) (w 0x1e07f80068083 0x37ca07fc72711c1 0x4d400b407f80fe 0x96a071c0e302da)) (q (w 0x10c00b412b8256 0x4400b404381c6 0x18c2bd413581c6 0x63a1811b0002) (w 0x2e2c47480e9002d 0x319c66640639966 0x253a074c1390656 0x96e45089af00b6))) (q (q (w 0x95612a838b06f1 0xc0c51c80390739 0x7ec6e8820102ba 0x20cc3fd86eb0e2e) (w 0x20ec3aa8afd00d6 0x80611d832c8073 0x8e213ac1170509 0x440b642398586)) (q (w 0x38e70280e28023 0x8de10681bf046d 0x97213bc3531b55 0x1aa46a183031472) (w 0x181427686390a9e 0x1dcc53b8b8914d2 0xfb41f7876b0ee2 0x17bc0fd8a67062a)))) (q (q (q (w 0x252a12ec4ad0b4a 0xa1608a841915ca 0x8b444e837d19c5 0x10a42ef422d8b4a) (w 0x1a7214acc0f059a 0x2d620f1c1bf03c6 0x89455242ad81f6 0x20c453b883b0efe)) (q (w 0x4c00a80168577 0x15b42af800f801e 0x8b42a884e88027 0x28843fd8a770f66) (w 0x5641988311072 0x1b3c4c1898b12e1 0x1b3c4d886810442 0x273a00bc199033a))) (q (q (w 0x73a110c9590052 0x8b6332866b115e 0x20cc5108681089d 0x12c415d42bd8d1e) (w 0x20ec3bf83990952 0x2adc2fb89708583 0x8844ab868112ba 0x294c15e42c3802e)) (q (w 0xb0c01485d70d02 0x67200bc0170442 0x5c26f81990d5a 0xaf42508012857b) (w 0x1a0c0cc819d002e 0x190c0a5866e8027 0x9a422340178366 0x21ea0a5c4c509ca)))))) (q (q (q (q (q (w 0x4c3cf426989ca 0x253c11388e0857b 0x26ba113c9d31142 0x34c47042c38922) (w 0x248a069c8a1129e 0x274c45084a7187e 0x274c0d3894e8597 0x7b608b81ec859b)) (q (w 0x172168c5290b41 0xfe4129405d8026 0x2382171c0130a3a 0x279c4e9894f0582) (w 0x26c417088c28583 0x4c16086cb12a2 0x4c20242c18d1e 0x4c5cf89b085c3))) (q (q (w 0x20e009808285cb 0x253a173c3d10579 0xd344f58c01040e 0x20cc375878f079a) (w 0x3dc1768d5b1076 0xb9415e801305ce 0x2a415e42e98106 0x23841cc826085db)) (q (w 0xbbe4f389d3129e 0x3c3f48b75066d 0x2dbc16e8cbd068a 0xb8400982e307a6) (w 0x326a178c2bd01ee 0x9dc1ae86b317fa 0x2fcc51d89eb0452 0x275445182ff1086)))) (q (q (q (w 0x8436589df12a2 0x34c14981ee85e7 0x1bac51082f3129e 0x1a3c41d88330efe) (w 0x17415e801305e2 0xbde174838105ca 0x2034099804d0395 0x3c5ba85470582)) (q (w 0xb8c5b7859d05ba 0x72e17b82e100ba 0x274c4a783771141 0x72c17989e713b6) (w 0x20cc3bf86eb1442 0x4c17b8d5b1076 0x20c172802100ba 0xcda0e5c2e90702))) (q (q (w 0xf4c6ed83450ade 0x1b2c21689ca8583 0x9b416080d30d1e 0x17415e801301ee) (w 0x1fa41c0808305ca 0x3c26c82e90b16 0xb840e585890b0a 0x1b2c56c89508583)) (q (w 0x356c41d877f05de 0xe040e5858b0582 0x20c00982e105d2 0xd34638887a8397) (w 0x230417f896d0776 0xaf4009894f1142 0x1a3c41d87170106 0x2ec46142c180ba))))) (q (q (q (q (w 0x1bac16086cb12a2 0xb0602e868f1076 0x274c450840f0295 0x21f4207870885d3) (w 0xba436589d51146 0x349428a84c5033a 0xb042b5833b0b3e 0x4c34788390f66)) (q (w 0xb060e5805d0106 0x3a174c0131255 0x16242c282f395ee 0x157400742f78a2a) (w 0xb4457b859d099e 0x2dbc00742d18a52 0xbe628a820f04e2 0x34c36580e111c5))) (q (q (w 0x34e174805d0026 0x37b44a786cb17fd 0x34c0d782f9033a 0xba4347883b0efe) (w 0x72c02e82bd0026 0x4c0de40d38702 0xb4406982c0837b 0x27a44e940d38396)) (q (w 0x1b2c4f489d48583 0x1a3c41889ed0582 0xb0602e80830026 0x72c16082f70339) (w 0x21ea069c0d30aee 0x34920e5c8e10166 0x29c443d84e5014e 0xb5c47083cf06da)))) (q (q (q (w 0x274c112853b0daa 0x20ec3aa877f13ce 0xbb403580130d1e 0xba4041805d037a) (w 0x29e15e80d30006 0xf3c0fe8b291185 0x1b2c4ea853b05ae 0xb94176806b014e)) (q (w 0x20cc510883b0eaa 0xba402e80830d1e 0x6f415e80d30006 0x1394608859e814f) (w 0x288417283a10396 0x20c009868f1066 0x6f400182e900ba 0x230a0e5c0d3057a))) (q (q (w 0x1b2c59483d303fa 0x288417280f70396 0x34c02e868f1066 0x25dc36f41cb857a) (w 0x194414583050ebe 0x14ec18f83250076 0x89447f80df0576 0x1d544f389db13a6)) (q (w 0x1dfc5f988331442 0xee035868f1076 0xacc14583050ca9 0xaec29d831f081a) (w 0x275411288ff01be 0x1ac01d86cb13be 0x8405383810396 0x20ec3aa877f05ca))))))) (q (q (q (q (q (q (w 0x4c347883114ee 0xc174805d0106 0xee0de82bd01a6 0x29e4f38427044d) (w 0x14ec159828b0485 0x2754471822511fe 0x1ac05386cb13be 0x29dc41d87550efe)) (q (w 0x20c009868f1062 0x34c00182e900ba 0xec2c581bd057a 0xdb41e940df85c2) (w 0x274c4e48baf002a 0x4c34782e50042 0x3dc23f805d0106 0xaf406f826d01a6))) (q (q (w 0xec2c48585001e 0x260c277401585c2 0x37c13680150d96 0xec2c48585001e) (w 0xb9434788331442 0x6ac15e805d05c2 0x2fb4081401581a6 0x2dbc6598b8b0862)) (q (w 0xb84171813911d2 0xee00a82bd0cc6 0x139421c82a901b9 0x291402a806710f6) (w 0x4c46088e103a6 0xaf4331808300ba 0x156460040d3802a 0x20cc06986cb1186)))) (q (q (q (w 0xea401d82e90d1e 0x3dc33182e711e6 0xb9400a805d057a 0x5417180e881bb) (w 0xd3415740df85c2 0xbf4074cc7108f6 0x7640e9887b1182 0x1340a14103821a)) (q (w 0x72e2c581d1009b 0x2b84082810311c2 0x17415e80130596 0xc6c17084f908ce) (w 0x343441d86eb002a 0xb946ad88331442 0x37404180df05d2 0x316c07488c2844f))) (q (q (w 0x4340ec81d310fa 0x3a40e588e281d3 0x248c52286cb020a 0x37c174806b044e) (w 0x13e4233805d057a 0x1c5c00a831b05c2 0x2884686883b0dd6 0xb9406e8d5b1066)) (q (w 0x130432e40df8106 0x2762728631013a 0x174c1d480d311e5 0xaf400a80df0746) (w 0x230a069c03b05d2 0x7640e9887d013a 0x1b2c4e58bff0c86 0x1ac0698095148a))))) (q (q (q (q (w 0x23cc2e9803b05d2 0x37406f83a70746 0x17404182bd05ca 0x80201dc0150636) (w 0xf4402180f70016 0x1fc09a409d8256 0x27a2069c5290256 0x3766ad883113da)) (q (w 0x96c2bb819d01a6 0x20c450852905a2 0xec27380150636 0x8b206fc01313a6) (w 0x6cc15582a901d6 0x3541d188f30752 0x21ec272843907a2 0x3dc33188c10776))) (q (q (w 0x2dbc1fb82f281d3 0x7e410b40eb8a2a 0x1e6c06581ad0532 0x11a43dc876500e2) (w 0x1f0c0ca84810946 0x3ac0ce840f14ca 0x27b43d980e900d6 0x20c441c87170eaa)) (q (w 0x274c06f868f1076 0x1a344f3898913b6 0x17404182bd0026 0x1c601d84e7002a) (w 0x16c2bb80dd0339 0x228c29482d101a6 0x275401d80150106 0x2ffa02dc0710d96)))) (q (q (q (w 0x3ac1e8819d08c2 0xaf407b86631186 0x1b2c01d80150636 0x32e02d805d00e2) (w 0x2c4c339801f0d6d 0x1534461835f1ab2 0x27a42bb859f08a2 0x103c3e18195098a)) (q (w 0xec27380eb033a 0x1bac03886cb13aa 0x27b441988471076 0x1a3c41c87b31062) (w 0x32c041805b00ba 0x7c1d28014803f 0x35c1784015857a 0x35426c800f0b0a))) (q (q (w 0x6fc07b83d307a2 0x7e1708015057a 0x6f43758a010799 0x7c0418d5b1076) (w 0x4c12982e116de 0x230201dc2e9057a 0x376c470856f0232 0x2b8c00784d9041e)) (q (w 0xec1c08a03020a 0x1dfc4ed81c3037a 0x7c6ad883b0dd6 0xba412982e116de) (w 0xee00989e70106 0x23c17a82a9178d 0x2e2c16f8bbf0186 0x23a465e83bf02da)))))) (q (q (q (q (q (w 0x2dbc00f803b0272 0x4c12982bd05c2 0x1a1c5e4403b85d2 0xd340de81ef00b7) (w 0x4c07b83d301a6 0x1634007405d857a 0x154706407184e2 0xf4402182d71be6)) (q (w 0x18f42dc40c38256 0x20fc5b283e50cea 0xa2434389c903f6 0xefc1a680c311e6) (w 0x21cc000894f102e 0x1fec4f6807111c2 0x20cc41887550dd6 0x1742fe8d5b1076))) (q (q (w 0x3ac57b8577033a 0x279c129803b05a2 0x542e180830026 0x3a000c2bd05d2) (w 0xee5b78b7700f6 0x17f401d82131185 0xb941718b6f003e 0x1b2c174808305c2)) (q (w 0x29f41e8401f8002 0x3dc1e980d3046a 0xb4457b8071037e 0x4bc51d405d8a52) (w 0x37f40c381a9072a 0x1bac3bf85fd13be 0x356c41889ed1076 0x1a1c24489ca80f7)))) (q (q (q (w 0x20cc03d878906be 0x1c4471805d1ab6 0x2bdc0158577033a 0x139c29482d101d6) (w 0xba400086cb003e 0x600a8083057a 0x52c46e80171391 0x3bc28980550812)) (q (w 0x162c143821d020a 0xe0447088431406 0x1dfc3d983cf1a66 0x20ec41c834d03e6) (w 0x20c347896d158e 0x4c17282e113ce 0x3dc00a81bf0002 0x112a00bc2ff057a))) (q (q (w 0x151c27981cd087a 0x238443d8d250a9a 0x1c545348d330776 0x27ac3b5877313e2) (w 0xf3c23d834d1182 0x4c4f38083057a 0x1394094401f8002 0x7640e9887b1182)) (q (w 0x9c089402b95aa 0x190c013c5c10806 0x238402ec2870416 0x78c2c2801f0056) (w 0x2f2413684fb001e 0x4c4f38001002e 0x540df82e105ca 0x8d200bc2bd01ee))))) (q (q (q (q (w 0x8341df83d1027a 0x6fc0098017129e 0x5e15e80f7002a 0xa7c4f5829311c1) (w 0x20ec37582bd037a 0x20c00080171ab6 0x349200fc01313ce 0x162c0e880c1136e)) (q (w 0x276c4c4810311c2 0x9a4337402b820a 0x23842e9864303b2 0xac1d483a311e6) (w 0x248c00f8c650572 0x20ec41987170dd6 0x356c570860109f6 0xb9400b85fd0586))) (q (q (w 0x20c00a82bd05c2 0x1ea200bc0130002 0xed40f6868f0012 0x20c00a85c3057a) (w 0x40ce801313ce 0x4c075805b003f 0x74c522402b802e 0x15446089b911c2)) (q (w 0x8dc3318235008e 0x3dc015894f041a 0x400a82bd037e 0x1184509402b8026) (w 0x7c4a7819d057a 0x17f400b800101d6 0x11e00980830056 0x196411f80b905a9)))) (q (q (q (w 0x6c202dc3a908f6 0x16c46086a10072 0x1bac07589db1312 0x6c203dc94f1076) (w 0x11c470807b04b2 0x3ac41d801f0eaa 0xac2fe806b1ab6 0x5415e8013002e)) (q (w 0xd200bc0010106 0x288427983e707d2 0x1acc3bf87170dd6 0x1a3c4b6883b1066) (w 0x263404180150b86 0x6f417f80170d96 0x87c461401f8002 0x43c1e7847b069a))) (q (q (w 0xd2420d88c28057 0xac1c083b3058e 0x6f436582bd035e 0xeec272887c8057) (w 0x18d438a8267006b 0x230c4f583c90ee6 0x20c1e7847b069a 0x3dc00b86cb0002)) (q (w 0xac471805d057a 0x9b414a81e30b0a 0xb84172801f1316 0x6fc00b86cb0002) (w 0x6f415e80f7002a 0x1dfc0738dec803f 0x1a1c4c5402b81ee 0x674015883b0d1e)))))))) (q (q (q (q (q (w 0x1b2c000801f01d6 0x7e0de82bd002e 0xd7c47181d31031 0x15446181f31372) (w 0x8341248663046a 0xaf40df80f7003e 0x5c3658001002a 0x38462d80e6803f)) (q (w 0x230c1b988e30166 0xbfc41d86eb1ab2 0x415e81bd1ab6 0x7c2fe80170d96) (w 0x1c3c01a402b8106 0x156431a8c010cde 0x180433188c30792 0xaf417280951396))) (q (q (w 0x5c3658001002a 0xd60158083003e 0x11e01586630579 0x230c350803903e1) (w 0x356c41d86eb008e 0x1b2c4ef898d006a 0x20c00f85fd002e 0x5e015831b0002)) (q (w 0x87438b844b0665 0x23cc6ad82191076 0xaf400b82d705ea 0x20c00f806b0bfa) (w 0x692000c02b0002 0x5e07b83d303c6 0x7e00082bd002a 0x359c2dd81f702cd)))) (q (q (q (w 0x305c075867505ca 0x21cc0878399033a 0x27241d281bd13b6 0x20cc3fd883b0efe) (w 0x17f400989e70d1e 0x400182e9003e 0x1b92015c083057a 0x23ec26280ff0a9a)) (q (w 0x20cc4e482f905ca 0x17f434788390f66 0x400182e9003e 0xaf400988e10106) (w 0x6040048d3a806b 0x170c1da8035033a 0x1a3c418806b002a 0x7c2fe801313ce))) (q (q (w 0xaf4000800305d2 0xe940de802b0106 0x418c82bd0002 0x1ac087815c8013) (w 0xc6409b89ca802b 0xb9400a88e30b16 0x20ec38b81bd01d6 0x2436583a50d1e)) (q (w 0xc174801f0bfa 0x5604182bd0002 0x1b2c00a81ab07f9 0x33d2000c0010012) (w 0x126400740098a4a 0x146425081b90b46 0x6e425e800e802b 0xb84292846f0012))))) (q (q (q (q (w 0x3dc3368cef002a 0x426f82bd01f6 0x274c44d89c8803f 0x11144ea402b85de) (w 0xae01586cb1396 0x125411984410c2a 0x540dc85a3001e 0xb8428c81410942)) (q (w 0x4c01781bd09be 0x7c15e8001086a 0xd9c304802a806b 0x6e4038800f097a) (w 0x149423780090d0e 0xbc0de801f006a 0x10d415e801309be 0x59443e40098002))) (q (q (w 0x193400a87170c62 0x17cc25387c91076 0x238c4ea810f044a 0x50426f80a70d96) (w 0x4c01781bd05c2 0xc1748001086a 0x4e00f82bd0012 0xd2c3ad8ba10115)) (q (w 0x82401f84230306 0x146400f80130c12 0xc00082e109be 0x6aa000c2bd0012) (w 0x1642000c0010012 0x6e41b38071097a 0x44a004caf70b42 0x44a009c2a1054e)))) (q (q (q (w 0x1e3a00fc163010e 0x12a015c3d102a6 0x3ec044852f03d2 0xd626c800e805f) (w 0x94201ccb8b0085 0xd64586404381f2 0x12e0d98cc0808f 0x26844ea853f1395)) (q (w 0x7cc0d9886880bb 0x2fa418a89c707c2 0xe2203dca590826 0x271a041c1fb1036) (w 0x148c03140898d0e 0x22e055815a80c7 0xd2053c67d0841 0xd612f81d70116))) (q (w 0x29e33c80a70065 0x1f2055c52301e5 0x21f445185ef03f6 0xcd436689d51396) (w 0x19ec12f808b001e 0xcc28d80310a9a 0x9142a680350cf2 0xfb)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,12953264180),(2,139104865665144),(3,614082641537667584993763958904),(4,76170886951911315897753808),(6,117658012811350),(7,14631420108),(8,972861642218987560),(9,1067480666646577192),(10,130306558001353),(11,127006545444904),(12,16712015912),(13,574473699875714457777005248644),(15,8560194579840212541480),(16,1491011),(17,136903559970902),(19,4787223139858848147768164557815848),(20,16980123703),(21,106115624050728),(22,139102650900633),(23,13490135080),(24,2040039),(25,16913473660),(26,136903963369625),(27,3991977687542609296293890848427492571015880708),(28,7969849224387309518994),(29,118761685491865),(30,262464748901864310168371920935),(31,127008962699465),(32,936845489248239751),(33,959350843269857414),(34,9150485880551573741653),(35,864776898751209525),(36,7600914342913118437519),(37,1031438677635891240),(38,69521425950593787916181647),(39,16711688345),(40,5760818392849094546946794960715807),(41,586846449257846766231025156228),(43,16979255381),(44,3210116310531607797785),(45,571992983060761994493271728285),(46,881482829618434683717688926249),(47,1261030437330010117),(49,9187446923243092648086),(54,623991905983898520424210333897),(55,1121514518138265747),(56,1004421478455279775),(57,16711360552),(58,314467903544966815519147991081),(59,9150490368207477612664),(60,110510113611816),(61,8458391277340453386735906395168808),(62,9187446908945145798709),(63,117108257103912),(64,65592121789856924073115701),(65,3800484180133954363433),(67,110510650499112),(68,136353737015396),(69,136903963402455),(71,7379346223155702169641),(73,4683326650489069047411050351887272877389692945),(74,454910296507981865),(75,1207024624592855044),(76,30528070440149266177794056),(77,905329639114735656),(78,569517707924716391023269757081),(79,923344037020311688),(80,614076595801589187452196012063),(81,262469585601352522006712885273),(82,227059285344343),(83,16710795329),(84,12953567272),(85,136903627317288),(86,963870386418819095),(87,32069775549156341713714165017437478934),(88,9150296712871999447073),(90,51177428028172845766521490408034508806),(91,932349587141869713),(93,1387177408398270493),(94,9150287705672744706081),(95,139102919524567),(99,75263528432284618715373593),(102,138554371768461),(103,75264044950195159594098772),(105,117110270533672),(109,1117015317564457080),(113,972894629782560904),(114,15680200877151237996552),(115,12953452607),(117,1761493),(120,1135037413527888044),(121,16711876648),(123,12953460776),(125,15638011944),(126,1135037413527748797),(128,232751467765222564116929134614),(131,14647012049144898576388),(132,106113543675944),(137,1044931881580167208),(141,14648255077280829923332),(142,26297272802364132197392413),(143,1896090761817169942),(145,16711688264),(146,1062976521022079152),(147,9187446902900583858229),(149,972894629782560915),(150,62266579616683123390202000),(157,106114751766568),(159,3210012724991399206937),(160,14430052511),(161,999917328065290399),(162,1135025867581939868),(163,3394583745769534365721),(164,186922815889437),(166,12953551023),(167,106114684649631),(168,963870386419851397),(170,812120100536059364813488463895),(175,129757741654192),(178,10330361345906179227665),(181,12483674284),(183,136904835670056),(189,389329884951174371177438964367626783047694),(190,14698487961),(193,1044962121573015688),(194,76473708216164544665788457),(196,8117436684477735870612),(197,4612235516961259692061),(198,1607841698129043529),(199,1878068121399910453),(204,2072663),(205,139104864895076),(209,8560329700476840386693),(211,3800421132487614603289),(213,1744948),(217,15638241320),(219,37780887443024900887068680),(221,8486533710934493569077),(223,15638257704),(224,69824827531329),(226,574473094970082798742581878982),(227,11879456808),(228,932349587141902486),(231,12483698728),(237,90718635196456),(238,16980222140),(240,96218475716648),(242,1035927981531652233),(245,127004801294376),(248,14295220324),(254,106115556941876),(257,138546787024920),(258,1117015316825890936),(259,6715317473097865142326),(260,8523368657784785150085),(262,127005875298344),(263,118761685885087),(264,65977878904896),(266,774709854475821097),(269,869299743725125656),(271,18135916674775370298499094),(272,139102448681024),(273,136896043286552),(277,463918594066366471),(279,131402243891334),(280,1040435979809448071),(281,127008023060676),(282,1044931881714614312),(283,1040432131048800296),(284,819752450168766505),(285,1035923583015108649),(286,8523220017553651859496),(288,309517654655852341340592898077),(290,16711868456),(291,2072628),(293,2029367048981818032136),(294,120960776331471),(295,9298019304593834606645),(298,38387195256937462955843609),(299,1040435979809374248),(300,89467631891887675096342536),(302,2150190464163756914855506216394793),(303,136903963369679),(304,11437445230550093045801),(305,117111142981785),(306,1044961021927202980),(307,1062975420101042216),(309,1022613430278222710361074950169),(310,125907840278568),(311,106115154305177),(312,120411020501151),(314,31133566489222998286213145),(315,169333179768885),(316,1806001728584532012),(318,9335169512766306910328),(319,93695551328666361425813529),(320,1261048029516054533),(321,76170517971993845298725020),(322,463918593126637575),(326,106114684543133),(327,37780887443024900887027720),(328,1391629878721429512),(331,972891331717488790),(334,959378884239335556),(335,38386088245126357206687769),(338,3991983132392807325053001755931206494487461892),(342,1062962225491607592),(344,127007486189744),(346,7084410015748688412725),(347,1261030437598470161),(354,12819341489),(356,15532653963203970900038),(358,623991299749632836744430034969),(359,7969948288735704571957),(360,14899912857),(361,14647043593583743614985),(364,1040432130981879958),(365,14610298719827592028177),(366,14899937485),(367,106115154411670),(373,846825948168123464490605592598),(387,1873537581522821137),(388,963883033689268357),(390,106115557072948),(396,1876020),(401,51513832133292223737437421685742813209),(403,572004985123160095),(404,139103120851149),(410,118761014403217),(411,9298010295745312423989),(413,122060287942813),(415,586815014419263926450411569160),(421,574473095154568256077478568134),(423,1387144423049437213),(429,128108607766600),(432,8322482228),(436,1135011021691519029),(440,1387141674136084521),(441,12953313437),(445,106115154444445),(449,127007486189734),(451,125907840344228),(452,13134545706772720951337),(454,66498890031626076663390340),(457,420610109158903482080714641909616730226713),(462,402911604467305548626650698080924291088388),(464,12953313332),(466,12953509940),(469,13208364209916567396422),(471,1044947826982265005),(472,105565935476894),(477,1261048029784514577),(478,3800421132486674948118),(479,12953551031),(481,106115489849489),(484,563009332753899549),(492,68623504908040331697814292930874253321),(493,119688268305299409180672066),(495,31133049971391631775309849),(504,2576128491667288976621953020477446),(511,118761551274129),(515,1026937276964839556),(520,1044961021390094500),(521,229254953082953),(522,614073270296354544392610226198),(523,14430150857),(526,2150183032292206961375767593132057),(528,116556621840449),(533,138552828133500),(537,1117010918578036856),(539,2039860),(540,106115490046097),(544,8707908164362255843521),(546,463926290647785513),(550,11363757354887399415837),(553,8597218685024631701641),(554,136899398795288),(556,84633957858870501090525209),(558,138555109081153),(559,591805464962424588981524570308),(563,7181353014),(564,15053020595190753755202),(568,2039932),(573,869299193499730077),(574,68916594038346598693904425),(577,9150301217023463555192),(582,68916151118271621449981980),(585,16711868617),(590,138555176247361),(591,139102448975956),(592,14430101705),(593,188022327484495),(598,8322211925),(599,1117015317161435256),(612,1824002384541089808),(614,1044948926493753519),(634,9150575966840859910264),(647,999917878961954975),(665,16711753881),(668,9150296695277598728245),(676,1044962121103048879),(685,986407080079646870),(689,999919528094982301),(697,139101979771037),(734,108206203155103788065808425),(741,562996686222671901),(745,12953534641),(770,13134568225872583925796),(781,8228180198764080906376),(787,3210048753788418170905),(792,130857722978449),(793,8117540287059971874949),(805,1135037413527748780),(809,1648378493358686254),(813,1261048032200433681),(814,131407076245678),(817,12953510045),(840,936854835097075848),(844,1071984268623224977),(847,31435465893739874790965256),(863,1117014217448464504),(876,1787965337157812228),(879,1823994134176776196),(881,1842008532686258180),(883,3514711),(884,3514653),(885,3547445),(886,228700566265864),(887,1878028534149201939),(892,3481873),(897,106114684666013),(898,31435023117833409923325960),(901,16979525716),(904,3449113),(906,3514649),(907,3547417),(911,1261055726500159513),(913,10367484533577982648346),(914,109959551975489),(916,3547421),(917,127005875159175),(918,3514655),(932,819741999438700567),(936,3481897),(939,127555160875089),(941,14765719697),(943,1819512527466643500),(959,3547447),(966,9150553435095270719608),(968,4685864846376405737503),(970,4381379329379337566497768969936932),(971,14899814553),(977,139101711081625),(984,3481929),(987,923334691171475592),(992,1040453574210543817),(998,37782658488106155097006109),(1005,1117014217918627960),(1006,9150485859658302169097),(1010,12953452605),(1012,105015575683230),(1023,711652309847171095),(1024,972894628037730454),(1029,3481959),(1030,118210788843673),(1036,2213847999418753818632),(1042,227057339220018),(1054,1062972121566273712),(1056,127007083143303),(1058,6247244621162532862840330510188548),(1064,3383679),(1065,139103120367761),(1077,1117012568181407864),(1082,127008962633926),(1094,1040449724912705683),(1111,9150634525732254580777),(1126,93696436993075874351194137),(1141,1139547059999326328),(1144,14765719759),(1145,106115691372716),(1155,9150409303414520447096),(1169,1261048030589820950),(1175,11400659842538163068953),(1176,1950114167680049193),(1201,3468379716069353529366),(1216,572004983512473625),(1217,1026930674659663941),(1219,1116972980930379896),(1237,1062977070844797104),(1244,106114684592287),(1250,3800421139085892550678),(1262,5030587289350263811487800436637816),(1264,99135754586070623149301765),(1268,1540287703718486089),(1269,169328817659957),(1270,3383639),(1271,572004985123258399),(1272,3383607),(1279,423386195876323350),(1282,11437373172956055117855),(1283,9150548947438628757597),(1284,118211393167510),(1285,9150454360303662465054),(1291,3800484190580992712726),(1293,1116998269227999352),(1294,2548021),(1296,3416405),(1298,136347831435329),(1302,881516071277998935079553409065),(1323,37783433354946639397535773),(1324,3416373),(1326,1860043276791914518),(1330,12618144960200965808201),(1332,3514709),(1334,154488162394185),(1335,136352327770232),(1339,3383655),(1340,7010478902823754031246),(1353,136347764326487),(1356,972888030699503761),(1361,16711139412),(1368,11437445226701668032534),(1371,8412616123095850721344),(1375,1531279404817883209),(1383,153940822065177),(1384,267426484283635815526437519368),(1385,13208364209366676987945),(1386,4685720721840937361433),(1393,120411020517526),(1394,154487222747158),(1395,391851654179455001),(1396,3210048751039303434262),(1397,1135043454063018049),(1403,14497259725),(1410,136904768675993),(1413,14765695177),(1417,1387177408263913501),(1420,1117013668363755640),(1422,130857454641328),(1428,186925366026269),(1435,1116958684661604383),(1436,423388948346871830),(1442,12544812900801583947840),(1444,314470321470415540720478142508),(1445,1044953874296242312),(1446,2040009),(1451,3800443658184346378262),(1460,85770296107036),(1461,14899937487),(1463,14497276111),(1464,118761216123037),(1476,3481957),(1477,118757524684933),(1483,1139547058119573558),(1488,127558852092039),(1498,16711139428),(1500,13208364209916567396390),(1504,96766755176584),(1509,572004985123282975),(1518,3210012724991399206943),(1520,106115154411686),(1522,154487558414404),(1523,3394583752916427022344),(1524,27985092676),(1536,27985150037),(1537,18858344533),(1548,3137817),(1559,9150584980637855940760),(1561,31133234447846165530992665),(1569,13134568226422474448964),(1575,99135754491495030974652441),(1580,968378385771577503),(1586,127558852468911),(1592,106115624304785),(1594,108202919607636519910301769),(1596,8523368657784785150088),(1615,9150566960191495512184),(1618,104465886920727),(1619,118761148981407),(1630,14429708441),(1643,1540282755445891091),(1644,227055460081686),(1651,272378244514564324466885181462),(1655,129757942980784),(1656,227064117125142),(1663,15385156583352495956021),(1672,16712007895),(1676,122060556394697),(1681,586853704731496090487578239174),(1682,14899970193),(1689,11437553313092724842521),(1693,1860038328989442073),(1697,549493034635927602),(1702,186923755413577),(1703,14765719757),(1708,1387177408264028189),(1713,1540287703248609302),(1725,16712007893),(1727,14295834781),(1729,14765596825),(1731,14765711561),(1736,117108257226888),(1741,14899847325),(1746,1540281106178498585),(1776,423386195876372505),(1779,1387144422915194909),(1782,11437373172956055117849),(1783,1540300897387798553),(1801,6004321182859828938078344638955526),(1802,995408780232728640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2714885 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x29c238855916d1 0x19e424e407d80fa 0x2ce3418aea814f 0x1f44f2807d135a) (w 0x21ac26c827c8173 0x2672061c0bf049a 0x32e0618519030a 0x271c4ce8413060d)) (q (w 0x21e40e7804b055a 0x191426c833506d6 0x2fc126886b0ae6 0x1edc0588ace8097) (w 0x214c0e3858b01b6 0x2c644f865b10f2 0xf9c0588be90e1d 0x14644ce8681138e))) (q (q (w 0x12e44f80cb0096 0x2bac03e80b90a9a 0x2e603e89e500fa 0x2e428e80c308b9) (w 0xad205cc07d0a9a 0x2b544a6832f0762 0x36c06181dd0a0e 0x2f42c588df13ca)) (q (w 0x32e1da889f08ba 0x156404a819b13c5 0x145428c89ad133a 0x35603e80b9117e) (w 0xca405f824d001d 0x35406bc45d017f 0x153403e80b90196 0x2e406580d681ab)))) (q (q (q (w 0x21e206bc54d00fa 0x1ec387865b1a4a 0x26b44ce855913c6 0x35406b85150a32) (w 0x32c45f889f06ae 0x1ee2a6807d0172 0x2e608281390829 0x1534061c51d0185)) (q (w 0x1f4575807d00f6 0xe4a03dc07d13ca 0x29b40b0407d844a 0x35e1ae837081ab) (w 0xc3a06ec16f0d25 0x1de40808a59032e 0xbfc699810f0732 0x38625f861a81bf))) (q (q (w 0x27e02a809f0fb9 0x26b2014c029172d 0x22fc074c55901d6 0x1ec4b2802913c6) (w 0x3e60ec8ad481df 0x253407c828d11bd 0x3bc69288790cc6 0x259407b889f0a9a)) (q (w 0xf207cc9e500f6 0x2ee41d586c90736 0xc0453b88511692 0x58414781ff0e1a) (w 0x74c1af86951032 0x15dc4c289d701be 0x237c0e9855308fe 0x1d6c3ee88790b16))))) (q (q (q (q (w 0x22fc2ac89ad0a2a 0x10d42a6802913c6 0x27442f689e5113e 0x3e406d826d138e) (w 0x2f8201ec07b12ca 0x37c4a640ff841a 0x6fc337864901fe 0x227c45f81d3007a)) (q (w 0x279403d896501ee 0x13642c588df0aee 0x1de201ec0f901b6 0x26b469983e717d2) (w 0xf433180eb129a 0x36c46f826d138e 0x227c4f280f90b16 0x361a01ec07b12ca))) (q (q (w 0x198c4a640db8a9a 0x27941b988df053e 0xf4077899d113e 0x1ec4b280db133a) (w 0xdec09d88f2807b 0x22c6a7800e81b7 0xf428d854d04be 0xb407489e2807b)) (q (w 0x1ee03d8965007a 0x22fc01dc51d0075 0x256203dc03d00f6 0xd403d408b8cfa) (w 0x34201ac54d007a 0x55c08381b505b6 0xf60ba80650122 0x1961af829113d5)))) (q (q (q (w 0x1ee0a185db18b1 0x25340878c031245 0x162c2874091913e 0x196087806481a3) (w 0x271c43c84e504cd 0x3ac4d68abf0776 0xd434a86b70c6a 0x1dcc534871506be)) (q (w 0xbfc6ac86eb109e 0x227c4b2802913c6 0x42445f40df93ca 0x37e4b2899d01be) (w 0x237c6998c010ef1 0x26b401a89e501be 0x18c206fc89f01d6 0xaac02080d9045e))) (q (q (w 0xf441d488f30552 0xeea020c4e50872 0x3ac4d68c010e1e 0x22fc44f899d006a) (w 0x253402088790cc6 0x3664b280f701be 0x3dc07d801519dd 0x3664b280d909be)) (q (w 0x274206fc3af05bd 0x18d427282fd024a 0x356452b887900fa 0x279445f8695051e) (w 0x2444e388df06e6 0xbfc07589ad012a 0x26144eb8035129a 0x1ac4b2802913c6)))))) (q (q (q (q (q (w 0xf203ec89f01b2 0x1ba40cf81a10192 0x1dc43b986f90e2a 0x1ac0fd80991626) (w 0xa8c208403d86be 0x1340b5800f00f6 0x7441b483470a8e 0xf0c2cf80b7039a)) (q (w 0x139417e858b0752 0x4140e9887911be 0x1c3c49184590776 0xa401a81911802) (w 0x2544e3807d12ca 0x227c4ce80eb135a 0xdcc45f404d81b2 0x2674331807c80f7))) (q (q (w 0x1364b2804d117e 0x43c05d8a1d1561 0x137c00a844080fb 0x18544b2803f0942) (w 0x31e44e8403f809a 0x74c032807d00aa 0x2d2400e82a480cb 0x761c485ef0b4a)) (q (w 0x8240e2878d01bd 0x744e8842306b6 0x1a5435b86390c6e 0x10d44c289d7006a) (w 0xd7c26f8519082e 0x271c01489e3117e 0x5cc032894d13ca 0x67c0d0805102ea)))) (q (q (q (w 0x29dc5c486e9109e 0x1dac3b887730dd6 0xfc4e381fb1626 0xd445f835f03a6) (w 0x146406c802913c6 0x25940a088df09be 0x134219889f009a 0x2794026c6cd007f)) (q (w 0xfc340845c80a3 0x25c2f68c4280cb 0xb4c11e86f513a2 0x71c4a6830303e6) (w 0xd3c6f383150342 0x1543ee806100ce 0x2f9c37587291712 0x2afc1f387cf0f96))) (q (q (w 0xd5c44f899d130a 0x14602889e280c3 0x1944e380610e16 0xfc01a88bf017a) (w 0xf9c5f280b080c3 0xfc01a8683135a 0x18403289c708ba 0x1162030c99d007e)) (q (w 0x2fa032c9ad1806 0x145401f85690196 0xd405e806500a2 0x14644f8061007e) (w 0x15c4341804b1359 0xfc22e8051007e 0x23ac0658d1880a3 0x18601f80510942))))) (q (q (q (q (w 0x2794030804d13c5 0xfc2b8804a809b 0x1440268417135a 0xfe01f89e515d6) (w 0x93a025c5bd1019 0xf4465e83d30fd2 0x237a026c02d01ee 0x9841cc86c30096)) (q (w 0x27ac3b589f114ee 0x26744a6804d0bea 0x27944e888bf06be 0x259401f802d13c6) (w 0x14605088de8097 0xfc28e831b01a2 0x83c2ad828280c3 0xb428e858b0266))) (q (q (w 0x1b242bb82dc80fb 0x1784571864d001e 0xc7c190821d020a 0x1a5403e88df0732) (w 0x27c4428860113ca 0x27ac3e6876b138e 0x253402582ff009a 0x3ac1af89ad00c2)) (q (w 0x147401689e316de 0x267445f803f12ca 0x30c5b788ea8097 0x12c22e803f0a3a) (w 0x13647580c28097 0x5dc0ba81730039 0x18140cf81a10536 0xfb453b8b890dd2)))) (q (q (q (w 0x20c3b587710ee6 0x21e200ec1fb062a 0x25340ea81391532 0xd7c4e38445003a) (w 0x21ac01789e30376 0x5f40168b6f11be 0x275c4c280350282 0x105c4d6803f0a42)) (q (w 0x27944e888bf0096 0x2e4504804c803b 0x2bac02588bf007e 0x764f2801d12ca) (w 0x22344208209130d 0x12c29084df003a 0x1444d6401d807e 0x12e1b98964805b))) (q (q (w 0x7601f803b0039 0x1bac3bf82250645 0xfe06d802a8077 0xee01d87cf09d9) (w 0x22da026cc010dd9 0x72028c8d706e6 0x7940894061848a 0x19f400e407d846a)) (q (w 0x270404a89a68107 0x26c204bc0310123 0x2692058c09504aa 0x844e189cb0076) (w 0x48c04b831b0162 0x21bc16b80408077 0x74c1af803d0132 0x34433188d31166))))))) (q (q (q (q (q (q (w 0x1ac4b789a51282 0x146c27c84670246 0x12340e9804c807b 0x2514068866311ae) (w 0x19e4019803d012a 0x48c035803b0a36 0x21fa01dc6130cfa 0x1d43e688890cc6)) (q (w 0x225c44986790066 0x19f404b803b1146 0xd468881230c26 0x11f201ac061003a) (w 0x7401a867b0cfa 0x2544e5403580c2 0x20c05389a11362 0xd400e82450cf6))) (q (q (w 0x5b201ac01d0926 0x24e409c869308a6 0x256433d895d00ea 0xc44ab895f12d2) (w 0x19f4053804f0a46 0x2e2c093403b8156 0x254409c8063059e 0x1744e588031262)) (q (w 0x19f401d89b10cf6 0x1bc29180310156 0xec30e8b048077 0x56200ec01d006a) (w 0xd643c87dd03be 0xee00e8a931375 0x57201eca5d0e19 0x133c27a404d95ca)))) (q (q (q (w 0xf401a405d88d6 0xf600e899d1376 0xf4030c2fd0081 0x198c45f403d913e) (w 0xf64a6803d00c7 0x4fc3b586c519b1 0x1be17f835f1ab2 0x1f7404f82051a49)) (q (w 0x1dfc4668ce680eb 0x271c3ec85a50bda 0x13d42bb826d05d6 0x227c0d3840f0b3e) (w 0x20e00e89bb133a 0x1364102856310d5 0x22fc2b5805d0106 0x744dd889f00de))) (q (q (w 0x278c4b289e5007a 0x19ba01ec9d10d06 0x24bc09f406f89ca 0x20e17f835f1ab2) (w 0x19646f6838108f5 0x87438685e313e2 0x134125815d0812 0x20c45f856b00ea)) (q (w 0x6644f180f7037e 0x253417f801d1376 0x6dc03d404d913e 0x253417f899d00d6) (w 0x1344f24075913e 0x26ec0cc89e300ea 0x7ec044404d803a 0x26ec0cc89e31626))))) (q (q (q (q (w 0x1d63878a59003a 0x62402e80070259 0x16c2b582fd0ba6 0x1d40ae4007803a) (w 0x2a40358007117e 0x259401e804d0752 0x253201ec89f133a 0x25944eb8985015e)) (q (w 0x13600e89bb113e 0x27b42768a0709fd 0x248c387870d1442 0x26b402683a90152) (w 0x26744b289bb007a 0x4b201ec89f003a 0xbf42e9817f0392 0x29dc01b404d8752))) (q (q (w 0x1c3433a81f903ea 0x77c1dd828f1032 0xde1af85f500d6 0x22bc1b4865d1639) (w 0x81434382fd18e2 0x21e405b87db1a4a 0x275c4c288bf006e 0x103c01489e3113e)) (q (w 0x267400e89bb13a2 0x16e6cd89dc806f 0x110431a818d0b71 0x271c45785a503f6) (w 0x15dc10284d90d0e 0xdc2b5805d00b6 0x26744dd89d10bea 0x1c8c1dd4037803a)))) (q (q (q (w 0x21e40b8854d03be 0x163405b81c90b3e 0x81202ec89f099e 0x30430081d104ca) (w 0x7ec11882d9138e 0x21e40ef881903e6 0x132203ac35f113e 0x27843a384490816)) (q (w 0x1ec41ce8e1307d6 0x17ec58987710ea2 0x11fc34389c703f6 0x1d40628d25040a) (w 0x22fc1af805d0fb6 0x1ac01b85c3000e 0x261401489e30152 0x42c08a8105133a))) (q (q (w 0xf408b894d0752 0x259400e89bb113e 0x1bac05a85d4800f 0x30043e78675100e) (w 0xd7c2ac81490b96 0x12bc2d14037895a 0xdc45f86bf00b6 0x103c14b80a90bea)) (q (w 0x26744eb898513a2 0x25341d48115020a 0x26ec44f803d022e 0x1c29a89ad12ca) (w 0xbf4037405b803a 0x19431a81df10f2 0x12b444f85590792 0x17600e89bb135a)))))) (q (q (q (q (q (w 0x17445f804d08f5 0x2544e3860118ca 0x1c4d6805b04ae 0x41408b894d0752) (w 0x744dd899d007a 0x22003c965113e 0x2626f86870a4a 0x1afc3b58cf1185d)) (q (w 0x11ec1a684cd13d6 0x22fc07b8117079e 0x244d682ff0b96 0x227c00e89bb01f6) (w 0x1de201ec02913c6 0x37b44f285a519fe 0x26b401e8381083a 0x275c4c280fb0012))) (q (q (w 0x744a6889f1376 0x22fa01ec02913c6 0x1de41b98a591ab2 0xa44f1803d1562) (w 0xbfc003896513a2 0x26ec44f894d022e 0x172c03d403d803a 0xd6c4f18009135a)) (q (w 0x253417f803d0332 0x10d44b2801d1376 0x329c3ed4009800e 0x21e201ecb0b0a4a) (w 0x57c026c2fd056e 0x18d412e8717138e 0x5241e4835f0f9e 0xa44f189d7130a)))) (q (q (q (w 0x16e44f801d1376 0x26b41d480a900c6 0x134677405d807a 0xf243e786350e2e) (w 0x26ec01489e30292 0x11ea026c89f003a 0x13403140658a92 0x26b402e89d106b6)) (q (w 0x241d480a9007a 0x1e4b28007086a 0x1c46f879113c9 0x2600e89bb081e) (w 0x267201ec35f043d 0x9ac38640098012 0x198c02088bf006a 0x4444e88009129a))) (q (q (w 0x744dd800711be 0x259407b899d113e 0x9cc15f817a8013 0x46c38c881d0ca6) (w 0xa046d28cd70d92 0x1c3439686e710b2 0x102c69d877d0efe 0x1e4401e83991a66)) (q (w 0xd62c086950222 0x8d40128ba10119 0x253410682370082 0x170c0df89e5006a) (w 0x744dd80f70012 0x278c00388df113e 0x264ce89650052 0x25340d3803513c9))))) (q (q (q (q (w 0x744dd800711be 0x259401489e3113e 0x27fa004c009133a 0x237c08881d3166e) (w 0x227c00e89bb000e 0x243318964804b 0x23ca004c025117e 0x1804032866f0c86)) (q (w 0x26ec0038538804b 0x3064364403d803a 0xf2c02a838102b2 0xfd432580fd0026) (w 0x26b4343852508be 0x44434a85810316 0x744dd802913c6 0x19b43268cef0c6a))) (q (q (w 0x3dc00484df01f6 0x253433188bf03a6 0x1c46f8965007a 0x271a009c9e5113e) (w 0x1c3c3438a59089a 0x26ec02d871f135a 0x1c46f889f003a 0x244b2802913c6)) (q (w 0x211201ec01313a2 0x2d2436486b30736 0x215c02f80d704ee 0x1f6437387170dd6) (w 0x2ce46f785550a9e 0xa1408886950b02 0x35fc4d689e5009b 0x2744009803d117e)))) (q (q (q (w 0x744dd89d7130a 0x278c00388df113e 0x4e00489650052 0x2f0201ec11112c5) (w 0x33bc0128055019a 0x21e438b82fd02ba 0x13fc4a681d90fb2 0xf445f8bcb1bc2)) (q (w 0x4c1ad89e50b02 0x444004843509be 0x744dd800711be 0x1e4b28029113e) (w 0xea004c01d0009 0x1e0038013944a 0x1bbc0c9853d02f1 0x9e43af871b0dbe))) (q (q (w 0x4ac03b80e2804b 0x3b4021403b8a56 0x14a4241801102d2 0xe342d1401180fe) (w 0x15ac03f80f51b22 0x6cc013403d8a52 0xc4c2d789c704da 0x1f3c3e286eb104a)) (q (w 0x444d6818b1652 0xbfc4f287e90d2a 0xd3401789e3129a 0xcdc15182ab117e) (w 0xf4c01483d1068a 0x464b2800701ee 0xf408480451359 0x26ec4b2802f0022)))))))) (q (q (q (q (q (q (q (w 0x327a008c007003a 0x9e13885a311e2 0x282a008c0130021 0x34c4d680a90142) (w 0x29bc008831b000e 0x464ce800913c6 0x46008802f000d 0x81446f839917b9)) (q (w 0x2bdc4f182d106be 0x14a400e89bb0052 0x2592009c8bf000e 0xf6009802f8166) (w 0x1c2948801129a 0x9c0a8829c8087 0x98c2b5852915ee 0x253400e8043007a))) (q (q (w 0x12a013c9e5000e 0x22fc4f280450382 0x12b44a682ff0b96 0x744dd8027135a) (w 0x1c0508a1a804f 0x12b4013831b133a 0x10e00e89bb13ca 0x1b3446f826f12c9)) (q (w 0x14a44d684ad0086 0x9c003801d1376 0x1b34549404593ca 0x1a1c457404b92ca) (w 0x23cc16282ab0cce 0x197405089ad013a 0xc6c58c88f111be 0x1c1df8011008a)))) (q (q (q (w 0x2d5a02dc99d004e 0x26b4167823b194a 0x4400e89bb013a 0x1c01389d1133a) (w 0x1f6c2c9883c80bb 0xaac05089ad05a2 0xea447982c511be 0xda402d854d00ba)) (q (w 0x278c3668965077e 0x1c00e89bb0332 0x279402280270636 0x1cac047405b933a) (w 0xb40718633120e 0xc6c4ce80111632 0x1d2a016c007004e 0xb5c12c8795014a))) (q (q (w 0x3f40fd85fb0cd6 0x12f425b8875138e 0x2bdc3ed85770b26 0x4400e89bb05a2) (w 0x1c01383bf133a 0x10c13788de80bb 0x1c016805d135a 0x278c1af8027008a)) (q (w 0x1a400e89bb0332 0x286c4ce801110f2 0x744dd819913c6 0x18450d402d93ca) (w 0x6644f1802d0087 0x744dd89e500b6 0xba016c8bf004e 0xbe013802d0cc6))))) (q (q (q (q (w 0xbc022c1c11359 0x198c4b2801d1376 0x9e4f28027005a 0x5a40248a790071) (w 0x852016c1310752 0x271c30a8387075e 0x1dcc53484f10b5a 0x153405d8a571a86)) (q (w 0x8146c189ad0612 0x1b344b287970026 0xd7c013801105fe 0x144f18695117e) (w 0xbe4f2801d000e 0x1e5c2c6802d1435 0x144f1802f129a 0x1c013852f003a))) (q (q (w 0x4c4a6402d93ca 0x5f42c881450076 0x244f186cd12ca 0x9c297802d0f2e) (w 0x2600e89e5000e 0x4e0038797004d 0x14bc0098b710409 0x1c013800909be)) (q (w 0xe0c11c82b08027 0x1b242e489d11082 0x63c37388590a0a 0x28143bc877d0efe) (w 0x16444a681210732 0x1b344b2817d0cc6 0x4c46f85810f2e 0x243d189e30d2a)))) (q (q (q (w 0x27940138011000e 0x812004c01d1376 0x1e5c3ad86910936 0x286c04284e10a5e) (w 0x144f1802713ca 0x4600e80070012 0xe6401e811d1359 0x27944a6801111be)) (q (w 0x10c45f801d1376 0x74004800513c6 0x38435f401193ca 0x25943cb8d8305fa) (w 0x278c01380850d9a 0x440038009000a 0x251a002c01d13ca 0x1e0188223022e))) (q (q (w 0x2572004c06b0e09 0x2562008c897009e 0x2252009c893009e 0x14b406e400d801a) (w 0x22440278956804f 0x7433e89a2805b 0x9ec03e402f800a 0x235401cc9b9029e)) (q (w 0x27ac3b589f11a66 0x26fc00c80310636 0x74002895b01ee 0x256c07b89430fca) (w 0x1d5c34f403b803a 0xd7c120855900ce 0x22d443883e70bda 0x19ec01f80411366)))))) (q (q (q (q (q (w 0x256c09180f70076 0x740118031136a 0x1b340028019005e 0x26fc002801d0046) (w 0x31c091403b803a 0x139c00e800512b6 0x8c366803b005e 0x744df8005003a)) (q (w 0xbe33c80048047 0x25a201dc0e7027d 0x1f9401d403d8246 0x10e01180f70077) (w 0x2502024c67b019d 0x9c29380490086 0x9e002801d01e6 0x640138d7b12b1))) (q (q (w 0xac1034027800a 0x1d242c080811672 0x6401880391192 0xec00e80f3095a) (w 0xae01180f7000a 0xf9c2f6806715a1 0x22dc42e840f0b4a 0x26ac31a818b1172)) (q (w 0xac01f867b0082 0x12b400c80310d2a 0x1409180f70046 0xee01d89508057) (w 0x16942f68067067d 0x260c43e89ab081e 0x19ec02089d51396 0x3dc21a802b0076)))) (q (q (q (w 0x1400c80310246 0x8a4012402b8046 0x1f4c1f4835306ba 0x27143138ae715d2) (w 0x12b42078c331ac6 0x9617f822b022e 0x137c6538e150b45 0x232c01289570a5a)) (q (w 0x14018895f12a6 0xbfc2e588ad12c2 0x9601184ad1272 0x24e40128bcb12d1) (w 0x96013802b0046 0x1f2c20783d901c9 0x255c2d285ed0f8a 0x2d344ae8ab7168a))) (q (q (w 0x257c012831b0cf6 0x14018802b12a6 0x12012c023004e 0xcc21080278cfa) (w 0xae0028025005e 0xac01281c10045 0xec02c89508077 0x9601580250046)) (q (w 0x17b406a83d90f89 0x27544e585a51a9a 0x268418d8031131a 0x8c015803b169a) (w 0x9600280250cf6 0x285c2f687af02a9 0x272c4c1840f0826 0x2d344d0803113aa))))) (q (q (q (q (w 0xac33d80250076 0xcea012c0050046 0x22e42938af700e2 0xd40db89a711b2) (w 0x251c00382ff0146 0xbc166806b139a 0x9400280310046 0x1c45b5800e800f)) (q (w 0x3e2938af704e2 0x27b427684a307b5 0x1c3c38686d91442 0xf7c0b0870507d2) (w 0x454056800f1282 0x8400e83bd0216 0x252420785f500d6 0x140118025034e))) (q (q (w 0x22ac1ff88648057 0x3c46481d303b2 0x131c1ed400f8a4e 0x28843d884ed189e) (w 0x27a401ac7d30faa 0x1b6439981e707e2 0xa1408583e9006e 0x25041de83df009a)) (q (w 0x103c4a4802b001e 0xb3400385f5034e 0x8c0108025005e 0x255a003c0050062) (w 0x140038123169a 0x3e0538004800f 0xc44ea4007800e 0x2542015c007000a)))) (q (q (q (w 0x94011802b034e 0x1c4b4402f800e 0xee002802f0246 0x8c0f8827512a1) (w 0x1e0158025000e 0x2d3449f80591321 0x14017803b000e 0x19ec04840078046)) (q (w 0xae01280050062 0x31d2017c0570441 0x128c5a484690c5a 0x29dc13b80d714ca) (w 0x1c3c3868a5913da 0x17d4035800902c2 0xd40f34009881e 0x17d41f8803713d2))) (q (q (w 0x1b643998111081e 0xa141f486e30012 0xf7c1f183bd0216 0xd633d89c28013) (w 0xf7c01a83d70011 0x10d40158049012a 0x10ac0038025000a 0x9c00e8023005e)) (q (w 0x9745b880468013 0x14b433d895d00da 0x254c4ac861d09be 0x48c4ab821112be) (w 0x1401280310012 0x74011802f0856 0x142004c00f004e 0x2632007c9690cf6))))))) (q (q (q (q (q (q (w 0x9c024402f8012 0x14003801d086a 0x1c091808a800f 0x4440074007800a) (w 0x103c1de8285006e 0x25401580350bea 0x240128005005e 0xf4003802309ce)) (q (w 0x12003c009000a 0x2ed2007c0091546 0x27544ef898d04ba 0x2400280250062) (w 0x1c01184ad06b2 0x10840194007801e 0x140138013093e 0x19ec0024009800e))) (q (q (w 0xc6c01c87fe801f 0x222410d832e8027 0x225c50b81050026 0x3444580f7001e) (w 0x1cc44c80190012 0x1c0028031003a 0x1cc0e088a28027 0x340048013000a)) (q (w 0x42009c01d000e 0x24002800f012a 0x272a008c0070026 0x3425686cd001e) (w 0x7400380090022 0x3e0048013012a 0x46003800508aa 0x1c00785330059)))) (q (q (q (w 0x1c92009c011000a 0x242568013001e 0x14cc00e8007001a 0x1600080050022) (w 0x10da003c0f70cd9 0x141234009800a 0x3e0028318801b 0xc32008c00113c9)) (q (w 0x140d54013800a 0x7600283608033 0x80a011c0050749 0x140fe4025800a) (w 0xae00283a0804f 0x76a001c0050005 0x1400b402d800a 0x19342728698800b))) (q (q (w 0x215c0b286c910f2 0x37bc69d86e70e1a 0x5e08b83990b02 0x2742017c009113d) (w 0x78404d40318012 0x7ac04d403380f2 0x6c22d403580f2 0x1e421280350066)) (q (w 0x3c07d80f70016 0xb411780528017 0x7c336800b0cde 0x3dc07d808709c6) (w 0x6e36680248017 0x3c0008009138d 0x4366801c803f 0x137c07d8006804b))))) (q (q (q (q (w 0x4c3f483ca800f 0xc00489648027 0xb60128001005e 0x3dc013814d0e05) (w 0x76000801c804f 0x15dc4e882c90125 0x346423f84090846 0x21e4078864b1a46)) (q (w 0x2c0098cef0c9a 0x1a8c07b80fb000e 0x14644eb831b0042 0x10cc45f855909be) (w 0x237c1cc8417135a 0x18c2003c00f0282 0x5943268879002a 0x1df4405871515a6))) (q (q (w 0x43c26f827f0ef6 0x24a00ac14111be 0x55c2bb88790e22 0x1f04017c47f0eb6) (w 0x60c0e2834b00aa 0x54018835b0846 0x74c0878399000e 0x50445f88df0ab2)) (q (w 0x26b436689650866 0x10d420b851909be 0x3c4eb831b0042 0x26b42ac8146800f) (w 0x9c46f88bf0032 0x29b40ae40158056 0x237c00c89ad021e 0x944b2801500d6)))) (q (q (q (w 0xb400e8007133a 0x25940158001003e 0x1e0048001004a 0x56366802312c9) (w 0x1c00e8001129a 0x17ec4ce40078012 0x7450d80270866 0x860008007003e)) (q (w 0x15dc5a5811f0125 0x21e42cc847f092e 0x2c078864b0ab2 0x146426f8cef135a) (w 0x26144eb86a3082e 0x3dc45f88df03a6 0x14018400b801e 0x4c005899d0bda))) (q (q (w 0xe6408785e901ee 0x237c4a686cd12ca 0x1f042ac802e800b 0x26b4203834b00aa) (w 0x68c21181830466 0xc420b851909be 0x142fd85ef133a 0x17a44a6810f0732)) (q (w 0x237c0e9898513ae 0x1600a800f117e 0x84002802b1435 0x7c00e8001005a) (w 0x1c2f48d11000e 0x400489ba800b 0x1a0c00d4005800a 0x11444f800312ca)))))) (q (q (q (w 0x444f800312ca 0x260446f4003800a 0x2594013802b117e 0x140018001004a) (w 0x2e0068aea800f 0x28b41ad400d8002 0x19d43e287f913a2 0xc9c4f78d3b044a)) (q (w 0x160400c89ad002e 0x1c002801f11be 0x278c34a894d0006 0x400689650052) (w 0x400689650056 0x198c4c088be800f 0x446f80070096 0x2592001c0050006))) (q (w 0x4001802b0016 0x480110012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h41 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,Z903,Z1755,(R u120 Z2674 120)⟩,⟨⟨Z182,Z3919,Z182,Z182⟩,(R u85 Z1066 85),(R u37 Z1906 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z509,Z4018,Z509,Z509⟩,(R u57 Z1242 57),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3408⟩,⟨⟨Z648,Z4093,Z648,Z648⟩,Z1553,Z2401,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,Z1797,(R u120 Z2692 120)⟩,⟨⟨Z289,Z3938,Z289,Z289⟩,(R u85 Z1106 85),Z1958,Z3129⟩,⟨⟨Z531,Z4036,Z531,Z531⟩,(R (R Z1364 u28 28) u59 59),Z2258,Z3451⟩,⟨⟨(R Z697 u10 10),(R Z4113 u127 127),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1579,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,Z982,(R Z1840 u44 44),(R u120 Z2791 120)⟩,⟨⟨(R Z349 u69 69),Z3959,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1154,(R u101 Z2000 101),(R u64 Z3219 64)⟩,⟨⟨Z556,Z4054,Z556,Z556⟩,(R u21 Z1467 21),(R u37 Z2296 37),Z3500⟩,⟨⟨Z762,Z4141,Z762,Z762⟩,(R u64 Z1622 64),(R Z2590 u113 113),Z3689⟩⟩,⟨⟨⟨Z156,Z3900,Z156,Z156⟩,Z1034,(R u37 Z1873 37),(R u120 Z2901 120)⟩,⟨⟨(R (R Z429 u10 10) u41 41),Z3979,(R (R Z429 u10 10) u41 41),(R (R Z429 u10 10) u41 41)⟩,Z1194,(R u112 Z2055 112),Z3326⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4073,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,Z1520,(R u112 Z2359 112),Z3525⟩,⟨⟨Z789,(R Z4161 u127 127),Z789,Z789⟩,Z1712,(R (R Z2642 u113 113) u123 123),Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1765,(R u120 Z2679 120)⟩,⟨⟨Z187,Z3924,Z187,Z187⟩,Z1076,(R u37 Z1911 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z515,Z4022,Z515,Z515⟩,Z1256,Z2205,Z3427⟩,⟨⟨Z663,Z4099,Z663,Z663⟩,Z1559,(R u112 Z2413 112),Z3606⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z300,Z3944,Z300,Z300⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z3166⟩,⟨⟨Z539,Z4040,Z539,Z539⟩,Z1384,(R u112 Z2262 112),Z3458⟩,⟨⟨(R Z720 u80 80),Z4118,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1585,Z2541,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,Z989,(R Z1844 u44 44),(R u120 Z2795 120)⟩,⟨⟨Z369,Z3965,Z369,Z369⟩,(R u85 Z1166 85),(R (R Z2035 u48 48) u56 56),(R Z3237 u59 59)⟩,⟨⟨Z560,Z4059,Z560,Z560⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3506⟩,⟨⟨(R Z771 u80 80),Z4146,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1653 u80 80) u92 92),Z2606,Z3710⟩⟩,⟨⟨⟨Z160,Z3904,Z160,Z160⟩,(R Z1039 u92 92),(R u37 (R Z1888 u5 5) 37),(R u120 Z2908 120)⟩,⟨⟨Z486,Z3985,Z486,Z486⟩,(R u120 Z1215 120),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3337⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4078 u127 127),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1530,(R u112 Z2367 112),Z3560⟩,⟨(R Z802 u48 48),Z1727,Z2647,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,Z1774,Z2683⟩,⟨⟨Z258,Z3928,Z258,Z258⟩,(R u21 Z1081 21),(R u101 Z1933 101),(R u122 Z3092 122)⟩,⟨⟨Z519,Z4027,Z519,Z519⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2220 u105 105) u123 123),Z3434⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,Z1565,(R Z2434 u127 127),Z3616⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,Z962,Z1814,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z319,Z3949,Z319,Z319⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u64 Z3173 64)⟩,⟨⟨Z544,Z4045,Z544,Z544⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u112 Z2268 112),Z3470⟩,⟨⟨Z731,(R Z4123 u127 127),Z731,Z731⟩,(R Z1603 u127 127),Z2551,Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1005,Z1852,Z2824⟩,⟨⟨Z378,Z3969,Z378,Z378⟩,(R u85 Z1170 85),(R u112 Z2046 112),(R u64 Z3277 64)⟩,⟨⟨Z564,(R Z4064 u127 127),Z564,Z564⟩,Z1506,Z2336,Z3512⟩,⟨⟨(R Z775 u80 80),Z4151,(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z2615 u59 59),Z3716⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,(R u21 Z1046 21),(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨⟨Z496,Z3995,Z496,Z496⟩,(R u120 Z1221 120),(R (R (R Z2142 u10 10) u41 41) u58 58),Z3359⟩,⟨⟨Z618,Z4082,Z618,Z618⟩,Z1539,(R u112 Z2371 112),Z3568⟩,⟨(R u21 (R u1 Z849 1) 21),Z1735,Z2655,Z3765⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,(R Z932 u81 81),Z1785,Z2687⟩,⟨⟨(R Z272 u5 5),Z3933,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨⟨Z524,Z4032,Z524,Z524⟩,(R (R Z1335 u89 89) u92 92),(R u112 Z2254 112),Z3445⟩,⟨⟨Z687,Z4108,Z687,Z687⟩,Z1572,(R (R u112 Z2482 112) u128 128),Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,Z1822,Z2771⟩,⟨⟨Z343,Z3954,Z343,Z343⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u122 Z3203 122)⟩,⟨⟨Z548,Z4050,Z548,Z548⟩,(R u21 Z1452 21),(R u37 Z2278 37),Z3491⟩,⟨⟨Z747,Z4128,Z747,Z747⟩,(R u64 Z1610 64),(R Z2563 u58 58),Z3665⟩⟩,⟨⟨⟨Z150,Z3886,Z150,Z150⟩,(R Z1015 u28 28),Z1866,(R u120 Z2839 120)⟩,⟨⟨(R Z403 u80 80),Z3974,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1187,(R u120 (R u112 Z2051 112) 120),Z3321⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4068,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1513,Z2348,Z3519⟩,⟨⟨Z782,Z4157,Z782,Z782⟩,(R u37 (R u1 Z1672 1) 37),Z2627,Z3724⟩⟩,⟨⟨⟨Z177,Z3915,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z500,Z4011,Z500,Z500⟩,(R u120 Z1226 120),Z2170,Z3395⟩,⟨⟨(R Z642 u5 5),Z4088,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1545,Z2394,Z3574⟩,⟨Z897,Z1751,Z2662,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,Z906,Z1760,Z2676⟩,⟨⟨Z183,Z3920,Z183,Z183⟩,(R u85 Z1068 85),(R u37 Z1907 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z510,Z4019,Z510,Z510⟩,(R u57 Z1245 57),(R (R Z2195 u44 44) u59 59),Z3410⟩,⟨⟨Z654,Z4094,Z654,Z654⟩,Z1556,(R Z2406 u48 48),Z3598⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,Z1799,Z2693⟩,⟨⟨Z291,(R Z3939 u127 127),Z291,Z291⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z3158⟩,⟨⟨Z532,Z4037,Z532,Z532⟩,(R (R Z1365 u28 28) u59 59),Z2259,Z3452⟩,⟨⟨Z704,Z4114,Z704,Z704⟩,Z1580,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3870,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z983 u81 81),Z1841,(R u120 Z2792 120)⟩,⟨⟨(R Z352 u69 69),(R Z3960 u127 127),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),Z2009,(R u64 Z3220 64)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,Z1470,(R Z2299 u41 41),Z3501⟩,⟨⟨Z763,Z4142,Z763,Z763⟩,(R u64 Z1626 64),Z2594,Z3694⟩⟩,⟨⟨⟨Z157,Z3901,Z157,Z157⟩,(R Z1036 u92 92),(R u37 Z1879 37),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z434 65),(R Z3980 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,(R u120 Z2056 120),Z3327⟩,⟨⟨Z593,Z4074,Z593,Z593⟩,Z1524,Z2362,Z3540⟩,⟨⟨Z791,Z4165,Z791,Z791⟩,Z1723,(R Z2643 u113 113),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1770,(R u120 Z2680 120)⟩,⟨⟨Z188,Z3925,Z188,Z188⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z516,Z4023,Z516,Z516⟩,Z1288,(R (R Z2217 u105 105) u123 123),Z3428⟩,⟨⟨(R Z666 u69 69),Z4100,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1560,(R u112 Z2415 112),Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z305,Z3945,Z305,Z305⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z3167⟩,⟨⟨Z541,Z4042,Z541,Z541⟩,(R (R Z1388 u89 89) u92 92),Z2264,Z3463⟩,⟨⟨(R Z721 u80 80),Z4119,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1587,Z2545,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,Z992,Z1846,Z2804⟩,⟨⟨Z373,Z3966,Z373,Z373⟩,(R u85 Z1167 85),(R u112 Z2042 112),(R u64 Z3265 64)⟩,⟨⟨Z561,Z4060,Z561,Z561⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3508⟩,⟨⟨(R Z772 u80 80),(R Z4147 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1654 u92 92) u128 128),Z2607,Z3712⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,(R Z1040 u92 92),(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z488,Z3987,Z488,Z488⟩,Z1216,(R (R (R Z2139 u10 10) u41 41) u44 44),Z3339⟩,⟨⟨(R Z615 u92 92),Z4079,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1536,(R u112 Z2368 112),Z3563⟩,⟨(R u21 (R u1 Z836 1) 21),Z1728,Z2649,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,Z1775,(R u120 Z2684 120)⟩,⟨⟨Z261,Z3929,Z261,Z261⟩,(R u21 Z1082 21),(R u101 Z1934 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z520,Z4028,Z520,Z520⟩,(R (R Z1313 u10 10) u58 58),(R (R Z2222 u105 105) u123 123),Z3436⟩,⟨⟨Z675,Z4104,Z675,Z675⟩,Z1566,(R u112 Z2463 112),Z3618⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,Z1817,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3950,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u64 Z3174 64)⟩,⟨⟨Z545,Z4047,Z545,Z545⟩,(R (R Z1393 u89 89) u123 123),Z2269,Z3471⟩,⟨⟨Z734,Z4125,Z734,Z734⟩,(R Z1605 u127 127),Z2557,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1011 u28 28),Z1854,(R Z2829 u56 56)⟩,⟨⟨(R Z400 u80 80),Z3970,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1171 85),(R u120 Z2047 120),Z3317⟩,⟨⟨Z565,Z4065,Z565,Z565⟩,Z1507,Z2339,Z3514⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z2616 u59 59),Z3718⟩⟩,⟨⟨⟨Z174,Z3910,Z174,Z174⟩,(R u21 Z1050 21),(R u101 Z1894 101),(R u57 Z2925 57)⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,Z1222,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3372⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1540,Z2375,Z3569⟩,⟨Z883,Z1737,Z2656,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z934 u81 81),Z1788,Z2689⟩,⟨⟨Z285,Z3934,Z285,Z285⟩,(R u21 Z1086 21),(R u101 Z1940 101),(R u57 Z3117 57)⟩,⟨⟨Z525,(R Z4033 u127 127),Z525,Z525⟩,Z1341,(R u112 Z2255 112),Z3446⟩,⟨⟨(R Z692 u10 10),Z4109,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1573,(R u112 (R Z2483 u80 80) 112),Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,Z1828,(R Z2776 u56 56)⟩,⟨⟨Z344,Z3955,Z344,Z344⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z550,Z4051,Z550,Z550⟩,(R u21 Z1456 21),(R u37 Z2284 37),Z3495⟩,⟨⟨Z748,Z4130,Z748,Z748⟩,(R u64 Z1616 64),(R Z2565 u58 58),Z3666⟩⟩,⟨⟨⟨Z151,Z3895,Z151,Z151⟩,Z1022,Z1867,(R u120 Z2842 120)⟩,⟨⟨(R Z404 u80 80),Z3975,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1188,(R u112 Z2052 112),Z3322⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4069,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,Z1517,(R Z2353 u48 48),Z3521⟩,⟨⟨Z783,Z4158,Z783,Z783⟩,(R u37 (R u1 Z1678 1) 37),Z2630,Z3733⟩⟩,⟨⟨⟨Z178,Z3916,Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z501,Z4013,Z501,Z501⟩,(R u120 Z1227 120),Z2188,Z3399⟩,⟨⟨(R Z643 u5 5),Z4089,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1546,Z2395,Z3577⟩,⟨Z898,Z1752,Z2663,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,Z908,Z1761,Z2677⟩,⟨⟨Z185,Z3922,Z185,Z185⟩,(R u85 Z1073 85),(R u37 Z1908 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,(R u57 Z1248 57),(R (R Z2196 u41 41) u59 59),Z3424⟩,⟨⟨Z656,Z4097,Z656,Z656⟩,Z1557,(R u112 Z2409 112),Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,Z1800,Z2697⟩,⟨⟨(R Z296 u69 69),Z3940,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R u64 Z3161 64)⟩,⟨⟨Z533,Z4038,Z533,Z533⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2260 112),Z3454⟩,⟨⟨Z707,Z4116,Z707,Z707⟩,Z1582,(R u57 Z2490 57),Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3872,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z985 u81 81),(R Z1842 u44 44),(R u120 Z2793 120)⟩,⟨⟨Z353,Z3963,Z353,Z353⟩,(R u85 Z1157 85),Z2011,(R u64 Z3221 64)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,(R u85 Z1475 85),(R u101 Z2304 101),Z3503⟩,⟨⟨Z766,Z4143,Z766,Z766⟩,(R Z1627 u28 28),Z2595,Z3707⟩⟩,⟨⟨⟨Z158,Z3902,Z158,Z158⟩,(R Z1037 u92 92),(R u37 Z1880 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z3981,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1206 u56 56),(R u120 (R u112 Z2057 112) 120),Z3328⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4076,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1527,Z2365,Z3545⟩,⟨⟨Z794,(R Z4166 u127 127),Z794,Z794⟩,Z1724,(R (R Z2644 u113 113) u123 123),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,Z1771,Z2681⟩,⟨⟨Z189,Z3926,Z189,Z189⟩,(R u21 Z1078 21),(R u37 Z1915 37),Z3052⟩,⟨⟨Z517,Z4024,Z517,Z517⟩,(R (R Z1310 u28 28) u58 58),(R Z2218 u105 105),Z3432⟩,⟨⟨(R Z669 u69 69),(R Z4101 u127 127),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1562,(R u112 Z2417 112),Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,Z957,Z1811,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z308,Z3946,Z308,Z308⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z3168⟩,⟨⟨Z542,Z4043,Z542,Z542⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u112 Z2266 112),Z3465⟩,⟨⟨(R Z723 u80 80),Z4121,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1591,Z2547,Z3652⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,Z993,Z1849,Z2806⟩,⟨⟨Z375,Z3967,Z375,Z375⟩,(R u85 Z1168 85),(R u120 Z2043 120),(R u64 Z3268 64)⟩,⟨⟨Z562,Z4062,Z562,Z562⟩,Z1500,Z2329,Z3509⟩,⟨⟨(R Z773 u80 80),Z4148,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2610,Z3713⟩⟩,⟨⟨⟨Z163,Z3906,Z163,Z163⟩,(R Z1041 u92 92),(R u101 Z1890 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z489,Z3990,Z489,Z489⟩,(R u120 Z1217 120),(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3341⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4080,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1537,(R u112 Z2369 112),Z3564⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,Z2650,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z930 u81 81),Z1782,(R u120 Z2685 120)⟩,⟨⟨Z262,Z3930,Z262,Z262⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R u57 Z3106 57)⟩,⟨⟨Z521,Z4029,Z521,Z521⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u112 Z2250 112),Z3437⟩,⟨⟨Z680,Z4106,Z680,Z680⟩,Z1570,(R u112 Z2466 112),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1818,Z2753⟩,⟨⟨Z334,Z3951,Z334,Z334⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z3178⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,Z1447,Z2273,Z3488⟩,⟨⟨Z735,Z4126,Z735,Z735⟩,Z1606,Z2560,Z3661⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R Z1013 u28 28),Z1857,(R Z2830 u56 56)⟩,⟨⟨(R Z401 u80 80),Z3971,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1180,(R u112 Z2048 112),Z3318⟩,⟨⟨Z570,Z4066,Z570,Z570⟩,Z1511,Z2346,Z3515⟩,⟨⟨Z779,(R Z4153 u127 127),Z779,Z779⟩,Z1659,(R Z2618 u59 59),Z3721⟩⟩,⟨⟨⟨Z175,Z3912,Z175,Z175⟩,(R u21 Z1052 21),(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨Z498,Z4001,Z498,Z498⟩,(R u120 Z1223 120),Z2161,Z3375⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,Z1541,Z2380,Z3570⟩,⟨Z894,Z1749,Z2657,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,Z936,Z1791,(R u120 Z2690 120)⟩,⟨⟨Z287,Z3935,Z287,Z287⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨⟨Z528,Z4034,Z528,Z528⟩,Z1355,(R u112 Z2256 112),Z3447⟩,⟨⟨(R Z693 u10 10),Z4111,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1574,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3865,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,Z1834,(R Z2777 u56 56)⟩,⟨⟨Z346,Z3956,Z346,Z346⟩,(R u21 Z1144 21),(R u101 Z1998 101),(R u64 Z3214 64)⟩,⟨⟨Z554,Z4052,Z554,Z554⟩,(R u21 Z1461 21),(R u37 Z2285 37),Z3496⟩,⟨⟨Z749,Z4131,Z749,Z749⟩,Z1620,(R Z2567 u58 58),Z3668⟩⟩,⟨⟨⟨Z152,Z3896,Z152,Z152⟩,Z1025,Z1869,(R Z2858 u127 127)⟩,⟨⟨(R Z405 u80 80),Z3976,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1190,(R u120 Z2053 120),Z3323⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4071,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1518,(R u112 Z2356 112),Z3522⟩,⟨⟨Z785,Z4159,Z785,Z785⟩,(R u101 (R u65 Z1692 65) 101),Z2639,Z3742⟩⟩,⟨⟨⟨Z180,(R Z3917 u127 127),Z180,Z180⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z502,(R Z4015 u127 127),Z502,Z502⟩,(R u120 Z1228 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3401⟩,⟨⟨(R Z644 u5 5),Z4090,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1547,Z2399,Z3578⟩,⟨Z899,Z1753,Z2667,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,Z920,Z1763,(R u120 Z2678 120)⟩,⟨⟨Z186,Z3923,Z186,Z186⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z513,Z4021,Z513,Z513⟩,(R u57 Z1251 57),Z2203,Z3425⟩,⟨⟨Z660,Z4098,Z660,Z660⟩,Z1558,(R u112 Z2412 112),Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,Z946,Z1801,Z2700⟩,⟨⟨(R Z298 u69 69),Z3943,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u64 Z3162 64)⟩,⟨⟨Z538,Z4039,Z538,Z538⟩,(R Z1367 u59 59),(R u112 Z2261 112),Z3456⟩,⟨⟨(R Z719 u80 80),Z4117,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1584,Z2511,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z988 u81 81),(R Z1843 u44 44),(R u120 Z2794 120)⟩,⟨⟨Z365,Z3964,Z365,Z365⟩,(R u85 Z1159 85),Z2018,Z3227⟩,⟨⟨Z559,Z4058,Z559,Z559⟩,(R u85 Z1481 85),(R u101 Z2311 101),Z3505⟩,⟨⟨Z767,Z4145,Z767,Z767⟩,Z1634,Z2604,Z3708⟩⟩,⟨⟨⟨Z159,Z3903,Z159,Z159⟩,Z1038,(R u37 Z1885 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z443 65),Z3983,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,Z2117,Z3331⟩,⟨⟨(R Z613 u80 80),Z4077,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1529,(R u112 Z2366 112),Z3559⟩,⟨⟨(R Z801 u48 48),(R Z4167 u127 127),(R Z801 u48 48),(R Z801 u48 48)⟩,Z1726,(R (R Z2646 u113 113) u123 123),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1773,Z2682⟩,⟨⟨Z190,Z3927,Z190,Z190⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z518,Z4026,Z518,Z518⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2219 u105 105) u123 123),Z3433⟩,⟨⟨(R Z670 u69 69),(R Z4102 u127 127),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1563,Z2421,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,Z959,Z1813,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z309,Z3947,Z309,Z309⟩,Z1129,(R u37 Z1972 37),(R u64 Z3172 64)⟩,⟨⟨Z543,Z4044,Z543,Z543⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u112 Z2267 112),Z3467⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,Z1596,Z2548,Z3653⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,Z999,Z1851,Z2823⟩,⟨⟨Z376,Z3968,Z376,Z376⟩,(R u85 Z1169 85),(R u120 (R u112 Z2045 112) 120),(R u64 Z3271 64)⟩,⟨⟨Z563,Z4063,Z563,Z563⟩,Z1501,Z2335,Z3510⟩,⟨⟨(R Z774 u80 80),Z4149,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1656 u80 80) u128 128),Z2613,Z3715⟩⟩,⟨⟨⟨Z164,Z3907,Z164,Z164⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z491,Z3993,Z491,Z491⟩,Z1219,(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z3345⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4081,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1538,(R u112 Z2370 112),Z3566⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,Z2651,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3813,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z931 u81 81),Z1783,(R u120 Z2686 120)⟩,⟨⟨(R Z270 u5 5),Z3932,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1084 21),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨Z522,Z4031,Z522,Z522⟩,Z1331,Z2253,Z3439⟩,⟨⟨Z681,Z4107,Z681,Z681⟩,Z1571,(R u112 Z2472 112),Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z1819,Z2770⟩,⟨⟨Z335,Z3953,Z335,Z335⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R Z3183 u58 58)⟩,⟨⟨Z547,(R Z4049 u127 127),Z547,Z547⟩,(R u21 Z1449 21),Z2276,Z3489⟩,⟨⟨Z740,Z4127,Z740,Z740⟩,Z1609,(R Z2562 u58 58),Z3663⟩⟩,⟨⟨⟨Z149,Z3885,Z149,Z149⟩,(R Z1014 u28 28),Z1865,(R u120 Z2838 120)⟩,⟨⟨Z402,Z3973,Z402,Z402⟩,Z1182,(R u120 Z2049 120),Z3319⟩,⟨⟨(R (R Z586 u10 10) u28 28),Z4067,(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,Z1512,Z2347,Z3517⟩,⟨⟨Z780,Z4156,Z780,Z780⟩,(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3722⟩⟩,⟨⟨⟨Z176,Z3913,Z176,Z176⟩,(R u21 Z1057 21),(R u101 Z1896 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z499,Z4006,Z499,Z499⟩,Z1225,(R Z2165 u105 105),Z3390⟩,⟨⟨Z622,Z4087,Z622,Z622⟩,Z1542,Z2382,Z3572⟩,⟨Z896,Z1750,Z2661,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,Z941,Z1796,(R u120 Z2691 120)⟩,⟨⟨Z288,Z3937,Z288,Z288⟩,(R u85 Z1104 85),Z1957,(R u57 Z3124 57)⟩,⟨⟨Z530,Z4035,Z530,Z530⟩,(R (R Z1363 u28 28) u59 59),Z2257,Z3449⟩,⟨⟨(R Z694 u10 10),Z4112,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1577,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3639⟩⟩,⟨⟨⟨Z113,Z3866,Z113,Z113⟩,Z980,(R Z1839 u44 44),(R u120 Z2790 120)⟩,⟨⟨(R Z348 u69 69),Z3958,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1145 21),(R u101 Z1999 101),(R u64 Z3215 64)⟩,⟨⟨Z555,Z4053,Z555,Z555⟩,(R u21 Z1464 21),(R u37 Z2291 37),Z3498⟩,⟨⟨Z750,(R Z4132 u127 127),Z750,Z750⟩,(R u64 Z1621 64),(R u122 Z2584 122),Z3670⟩⟩,⟨⟨⟨Z155,Z3897,Z155,Z155⟩,Z1027,Z1870,(R u120 Z2889 120)⟩,⟨⟨(R u1 Z420 1),Z3978,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1193,(R u120 (R u112 Z2054 112) 120),Z3325⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4072,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1519,(R u112 Z2358 112),Z3524⟩,⟨⟨Z788,(R Z4160 u127 127),Z788,Z788⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u113 113) u123 123),Z3743⟩⟩,⟨⟨⟨Z181,Z3918,Z181,Z181⟩,(R u85 Z1064 85),Z1905,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,(R u57 Z1239 57),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3403⟩,⟨⟨Z647,Z4092,Z647,Z647⟩,Z1551,Z2400,Z3579⟩,⟨Z901,Z1754,(R Z2670 u56 56),Z3780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
