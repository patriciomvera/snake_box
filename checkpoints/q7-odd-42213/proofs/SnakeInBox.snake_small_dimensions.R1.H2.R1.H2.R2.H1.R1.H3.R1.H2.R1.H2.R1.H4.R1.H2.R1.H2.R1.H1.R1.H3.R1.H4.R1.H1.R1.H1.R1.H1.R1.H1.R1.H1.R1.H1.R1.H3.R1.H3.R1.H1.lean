import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2716604 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349643374616) (lf 57349) (lf 57349)) (lf 1369121227842879504) (lf 53331750395977) (lf 15906676909)) (node (node (lf 918828891648401540) (lf 117661971955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819341499) (lf 8191327264458147414166) (lf 16980549845)) (node (lf 7969714099905612644488) (lf 1581121) (lf 139103053766869) (lf 3252619)) (node (lf 12282290311) (lf 57729796874249) (lf 57731139018789) (lf 3293515))) (node (node (node (lf 13221568645) (lf 1474612) (lf 13221568645) (lf 13221568645)) (lf 12550840499) (lf 14027432081) (lf 16040911055)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 35738221912093) (lf 123709622493337) (lf 2056315)) (node (lf 103914654638229) (lf 46734143692805) (lf 1826911) (lf 3244315)) (node (lf 1450121) (lf 647245) (lf 61029942616103) (lf 3211615))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 30239992635415) (lf 14295916691) (lf 130857723297968)) (node (lf 117108525670533) (lf 106115557073053) (lf 6376087635) (lf 68726792364093)) (node (lf 123705863938201) (lf 1026937276964839556) (lf 140202699612375) (lf 3244331)) (node (lf 7315365933) (lf 14027432133) (lf 9076870068535266164902) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 1581237) (lf 9003002018649834406036) (lf 2007219)) (node (lf 118207768879251) (lf 69823216705591) (lf 53332555767837) (lf 69826438225983)) (node (lf 12148056197) (lf 127007083520135) (lf 123709890961617) (lf 3309887)) (node (lf 7449600047) (lf 5302181903) (lf 15638241481) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 12953460909) (lf 12396576851988690042896) (lf 139104127590605)) (node (node (lf 95667176464518) (lf 136353669906516) (lf 95667176464518) (lf 95667176464518)) (lf 12819325083) (lf 9076798001593970114710) (lf 16443416757)) (node (lf 1270064576834265106) (lf 35738289143856) (lf 139103322218709) (lf 3326211)) (node (lf 127005338427527) (lf 468418346611146760) (lf 468429893160960036) (lf 3260753))) (node (node (node (lf 13221666949) (lf 1736788) (lf 13221666949) (lf 13221666949)) (lf 12550824083) (lf 15101206673) (lf 16040714415)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 68723570810925) (lf 123709622395033) (lf 8523833435)) (node (lf 1318945) (lf 11953940561512800755716) (lf 69825498701911) (lf 3326241)) (node (lf 163831125229612) (lf 1695949) (lf 56631493189671) (lf 3195235))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (lf 30239925518358) (lf 1744981) (lf 129757943038128)) (node (lf 7822230218758660702340) (lf 139100905971885) (lf 14832853147) (lf 68726725247036)) (node (lf 123708011454617) (lf 56630687899719) (lf 1843297) (lf 3178801)) (node (lf 15906218149) (lf 15906480325) (lf 57731273498697) (lf 3187075))) (node (node (node (lf 13490004101) (lf 126456722931776) (lf 13490004101) (lf 13490004101)) (lf 1581209) (lf 1761367) (lf 2023603)) (node (lf 118209782145159) (lf 11732696719070832541742) (lf 68725718556749) (lf 69826371108926)) (node (lf 125906229436549) (lf 963883583378350214) (lf 1013431976714698912) (lf 3195205)) (node (lf 16040468655) (lf 4058707078566841466894) (lf 16712016073) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 14027448521) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 125358687682646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35738222026805) (lf 119311441764505) (lf 17114783975)) (node (lf 102265051635858) (lf 12953575585) (lf 139103322218653) (lf 3293449)) (node (lf 1368229) (lf 119311039013061) (lf 9003074085041039229124) (lf 3293523))) (node (node (node (lf 2617319431) (lf 1884262) (lf 2617319431) (lf 2617319431)) (lf 4026966066) (lf 6107603027) (lf 1144045712428351662)) (node (node (lf 86321931657363) (lf 139653412798566) (lf 86321931657363) (lf 86321931657363)) (lf 95509714816837451367415836) (lf 9150593986187843240088) (lf 16980599003)) (node (lf 53328528777233) (lf 112713432342661) (lf 12913153249393756520526) (lf 3326245)) (node (lf 12483674284) (lf 1679437) (lf 468430992672604198) (lf 3211625))) (node (node (node (lf 40133852209159) (lf 117659958689846) (lf 40133852209159) (lf 40133852209159)) (lf 12819292311) (lf 50583239802948) (lf 811091)) (node (lf 30238247673863) (lf 9298023808194401697948) (lf 53332555817045) (lf 1139548161054703804)) (node (lf 1351717) (lf 12027664488512367419398) (lf 53332555735073) (lf 3326257)) (node (lf 1433647) (lf 15906480269) (lf 15638257893) (lf 83572547584016))) (node (node (node (lf 42333143965709) (lf 116561655005256) (lf 42333143965709) (lf 42333143965709)) (lf 1116998272919437464) (lf 51682885648454) (lf 1859795)) (node (lf 18143619768329) (lf 140200686117047) (lf 105180088500219139439820828) (lf 1148555359906676926)) (node (lf 56628540203047) (lf 1646665) (lf 6913040483) (lf 3211591)) (node (lf 12819226767) (lf 14966972615) (lf 1941613) (lf 100065759117336)))) (node (node (node (node (lf 2483134469) (lf 126454307012636) (lf 2483134469) (lf 2483134469)) (lf 3959873587) (lf 123709085556937) (lf 69826438094895)) (node (node (lf 7674638256168252850312) (lf 139652339056726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570860085) (lf 136903762043081) (lf 16577781943)) (node (lf 51131384602653) (lf 46734412161093) (lf 139103053652125) (lf 3211543)) (node (lf 1450149) (lf 8560226109437932765320) (lf 9003074083391570215076) (lf 3244381))) (node (node (node (lf 4765048839) (lf 100067638165556) (lf 4765048839) (lf 4765048839)) (lf 12148056213) (lf 6107586579) (lf 16040730801)) (node (lf 86321931657349) (lf 139100906021045) (lf 1794139) (lf 16846119099)) (node (lf 53330676293657) (lf 125908377247941) (lf 140202833862875) (lf 3309863)) (node (lf 7315267629) (lf 6241755205) (lf 9076870068535266394310) (lf 3309933))) (node (node (node (lf 9740205138888510980100) (lf 136351656640566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1499317) (lf 117112149942421) (lf 2023669)) (node (lf 47832446984199) (lf 69823350956091) (lf 51133398294557) (lf 1139544861982818492)) (node (lf 1315106069726666756) (lf 127007486189767) (lf 53332488618016) (lf 3277117)) (node (lf 4228243495) (lf 6376005711) (lf 15638257865) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 8254890043) (lf 122610110881943) (lf 16980582645)) (node (lf 17593863946248) (lf 864796144299327662) (lf 105181121531399715324264476) (lf 3187075)) (node (lf 1324114369164140550) (lf 44535120453641) (lf 1876069) (lf 3162443)) (node (lf 1450033) (lf 16040714383) (lf 1639370194458083372) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 1450159) (lf 44535388905489) (lf 16980484301)) (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685107379) (lf 9076798002144061571222) (lf 16980549813)) (node (lf 1270046982634954770) (lf 35738356260897) (lf 121510733455517) (lf 3260675)) (node (lf 15503646887) (lf 468418346611163204) (lf 59930162274341) (lf 3342667))) (node (node (node (lf 10000375941) (lf 1490998) (lf 10000375941) (lf 10000375941)) (lf 12148170899) (lf 15101206729) (lf 16040911023)) (node (node (lf 5570224147) (lf 139653010145376) (lf 5570224147) (lf 5570224147)) (lf 68723839311917) (lf 136903762026697) (lf 8523849851)) (node (lf 103914654638221) (lf 55530236715013) (lf 53332690034775) (lf 3293467)) (node (lf 1908873) (lf 745549) (lf 57731273252903) (lf 3244383))) (node (node (node (lf 10134610055) (lf 125356405981236) (lf 10134610055) (lf 10134610055)) (lf 34638307581975) (lf 14698602707) (lf 1071986469257216176)) (node (lf 117110136348821) (lf 139101174472877) (lf 4501428942933745877018) (lf 68727664902236)) (node (lf 106113677893777) (lf 1630279) (lf 140202699579599) (lf 3260715)) (node (lf 11879686309) (lf 14832771277) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 9731907717) (lf 117660629778496) (lf 9731907717) (lf 9731907717)) (lf 16711688373) (lf 9002984002601856041108) (lf 2056439)) (node (lf 118207768879239) (lf 69823216672815) (lf 68725987057741) (lf 69827176546398)) (node (lf 15369412773) (lf 127008023109831) (lf 1013431976714764496) (lf 3326271)) (node (lf 4058562945784431820814) (lf 7449862223) (lf 1908965) (lf 125353990062096)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 1581233) (lf 12396644407632502292496) (lf 139104127590573)) (node (node (lf 113261375774854) (lf 138552693194836) (lf 113261375774854) (lf 113261375774854)) (lf 16845856923) (lf 123709622509781) (lf 17114800375)) (node (lf 102814874558611) (lf 35738289143840) (lf 123709890928797) (lf 3350935)) (node (lf 127005875298439) (lf 119310502125765) (lf 130307497681061) (lf 3293521))) (node (node (node (lf 13221798021) (lf 1753174) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 8265082710607389065360) (lf 140203773452495)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 68723570810909) (lf 136904298930329) (lf 8523833403)) (node (lf 18143888220177) (lf 11953940565911115702276) (lf 69825498701903) (lf 3178789)) (node (lf 1433773) (lf 1794253) (lf 61029808136231) (lf 3228003))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (lf 34088551759894) (lf 50583239802948) (lf 1007715)) (node (lf 1237015) (lf 139100905971869) (lf 14967070875) (lf 139105067049149)) (node (lf 123708011454609) (lf 47833655336967) (lf 53332690051153) (lf 3211569)) (node (lf 15906349229) (lf 13758931085) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 10268844169) (lf 136352327729216) (lf 10268844169) (lf 10268844169)) (lf 2040001) (lf 52232641470535) (lf 2056419)) (node (lf 819738705199775878) (lf 106115691405495) (lf 51132995575837) (lf 1148555360443678942)) (node (lf 1026919682631049348) (lf 1035941177416278150) (lf 1013431976446263456) (lf 3227973)) (node (lf 12819226791) (lf 14027448519) (lf 2040041) (lf 85772107743256)))) (node (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (lf 3691421747) (lf 114912858284177) (lf 69826438291535)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35738222026781) (lf 123709622509769) (lf 17114783959)) (node (lf 119857237680274) (lf 12953559201) (lf 139103053717709) (lf 3326217)) (node (lf 1450151) (lf 119311039013001) (lf 9003074085041039229092) (lf 3342675))) (node (node (node (lf 4764803079) (lf 2031736) (lf 4764803079) (lf 4764803079)) (lf 3557179428) (lf 5704933395) (lf 16040960209)) (node (node (lf 117108257235091) (lf 138555109113976) (lf 117108257235091) (lf 117108257235091)) (lf 106115557187741) (lf 9150562459341049888920) (lf 16980598971)) (node (lf 53330676293661) (lf 125908377215173) (lf 12913288357932669026382) (lf 3162407)) (node (lf 1417261) (lf 5436448837) (lf 495453140528185382) (lf 3228009))) (node (node (node (lf 13745036271621) (lf 123157516910646) (lf 13745036271621) (lf 13745036271621)) (lf 12282290327) (lf 6174711876) (lf 811059)) (node (lf 47830433718279) (lf 9298023808193998979228) (lf 68725987057755) (lf 1139548161054572732)) (node (lf 29140078338053) (lf 12027736546106405347334) (lf 53332622934096) (lf 3309875)) (node (lf 3288719399) (lf 8707854109071898083468) (lf 128108608659657) (lf 85771570872336))) (node (node (node (lf 9887797121270329483268) (lf 117661166649416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1531963) (lf 51682885648406) (lf 1859763)) (node (lf 17593863946248) (lf 140200686117039) (lf 105181121531399715726983196) (lf 1148553160883421374)) (node (lf 56628540137479) (lf 57729259987013) (lf 194620404039779) (lf 3227975)) (node (lf 16040583343) (lf 16040714439) (lf 68726792429645) (lf 105563317338136)))) (node (node (node (node (lf 4630618117) (lf 136349911810076) (lf 4630618117) (lf 4630618117)) (lf 3691405331) (lf 14027432137) (lf 1648378493358686254)) (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738221977645) (lf 119311441666201) (lf 16577650871)) (node (lf 270233571774644236) (lf 55530505183301) (lf 8265136760400524181660) (lf 3277079)) (node (lf 11879620745) (lf 8560262138234951729288) (lf 9003074085041038983332) (lf 3277149))) (node (node (node (lf 9597689991) (lf 105565196386356) (lf 9597689991) (lf 9597689991)) (lf 9002857884217955877012) (lf 12470404365078758055954) (lf 15906709713)) (node (lf 117108525703317) (lf 139100906021021) (lf 6376104027) (lf 2072701)) (node (lf 53330676293649) (lf 125908377182341) (lf 123710025162959) (lf 3326247)) (node (lf 4094009381) (lf 7315497029) (lf 9076870068535266394278) (lf 3342701))) (node (node (node (lf 9731907719) (lf 138550679928886) (lf 9731907719) (lf 9731907719)) (lf 1581239) (lf 121510330671253) (lf 2056437)) (node (lf 10256632912558071889926) (lf 35738356211759) (lf 68725718605853) (lf 2089087)) (node (lf 12148121765) (lf 113812943986823) (lf 123710025212121) (lf 3326269)) (node (lf 3154436111) (lf 7449747535) (lf 1908967) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 136352864600136) (lf 112710479126669) (lf 112710479126669)) (lf 4228341811) (lf 122609976533143) (lf 16712114405)) (node (lf 2147688456) (lf 1144019871287689398) (lf 123709890978005) (lf 3195139)) (node (lf 12282355879) (lf 57729796874309) (lf 59930162520133) (lf 3195211)) (node (lf 35737416622097) (lf 8781650092566125265038) (lf 1639378441399271468) (lf 123155503644696))))) (node (node (node (node (node (lf 155655) (lf 139648178307096) (lf 155655) (lf 155655)) (lf 12953460911) (lf 53331750395921) (lf 16980484269)) (node (node (lf 96216999387271) (lf 125358553464916) (lf 96216999387271) (lf 96216999387271)) (lf 12685107355) (lf 9076770979996205891734) (lf 16443547861)) (node (lf 1270064574820999186) (lf 35738221944865) (lf 139103053766813) (lf 3293443)) (node (lf 15503515783) (lf 468414498119122952) (lf 486445941139456068) (lf 3178833))) (node (node (node (lf 13221601413) (lf 1572928) (lf 13221601413) (lf 13221601413)) (lf 12550856883) (lf 123709085524113) (lf 17114718415)) (node (node (lf 369322658980085779) (lf 126459138850916) (lf 369322658980085779) (lf 369322658980085779)) (lf 68723839311901) (lf 119311307448473) (lf 8389615707)) (node (lf 8117414157133615939724) (lf 55531042086981) (lf 69825498701915) (lf 3326235)) (node (lf 1044931881714614408) (lf 745551) (lf 61029808365639) (lf 3293535))) (node (node (node (lf 13355835527) (lf 126455917625396) (lf 13355835527) (lf 13355835527)) (lf 34088551858214) (lf 14430134419) (lf 130857723101360)) (node (lf 117110136283269) (lf 139101174472861) (lf 14967087323) (lf 68727664902204)) (node (lf 123705863938193) (lf 47834058006599) (lf 1008928926708973774) (lf 3309867)) (node (lf 12685025453) (lf 15906513101) (lf 1908841) (lf 3342703))) (node (node (node (lf 110510650499205) (lf 123158187999296) (lf 110510650499205) (lf 110510650499205)) (lf 1482905) (lf 9003002017000365523092) (lf 2023651)) (node (lf 118209782161559) (lf 11732417495893935570990) (lf 53332555702301) (lf 69827176546366)) (node (lf 15369281669) (lf 118211393151111) (lf 8302034753247350751392) (lf 3350935)) (node (lf 11879702695) (lf 6375989263) (lf 136904835899593) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 1450129) (lf 12396644407632502259728) (lf 130307497500845)) (node (node (lf 44533509398537) (lf 139652204838996) (lf 44533509398537) (lf 44533509398537)) (lf 9224227824150620029082) (lf 119311441764553) (lf 16712130791)) (node (lf 120407060603027) (lf 35738289045536) (lf 139103322218701) (lf 3178761)) (node (lf 1035927981531652230) (lf 119311039013063) (lf 130307766132933) (lf 3227987))) (node (node (node (lf 1105927) (lf 1835104) (lf 1105927) (lf 1105927)) (lf 33538661834789) (lf 1728595) (lf 140203773452463)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 95507501207548606221221916) (lf 136903761928345) (lf 13946306041455445753914)) (node (lf 35736342732825) (lf 117111747322053) (lf 69825364451415) (lf 3227941)) (node (lf 1532077) (lf 1794255) (lf 495453140528414790) (lf 3309923))) (node (node (node (lf 1122313) (lf 109963377180726) (lf 1122313) (lf 1122313)) (lf 12282388647) (lf 6174711890) (lf 1007699)) (node (lf 30238247673875) (lf 139100905906333) (lf 9224371956933029675162) (lf 139104127525053)) (node (lf 864779649611399312) (lf 56630687948871) (lf 53332690051105) (lf 3244337)) (node (lf 15906218125) (lf 15906611405) (lf 66527500738633) (lf 3309947))) (node (node (node (lf 13490069641) (lf 138551351017536) (lf 13490069641) (lf 13490069641)) (lf 16711688345) (lf 52232641470487) (lf 2056403)) (node (lf 963853893275631750) (lf 140200686117051) (lf 68725718556701) (lf 1148555360443678910)) (node (lf 1368103) (lf 1035945575462789254) (lf 1013430876934635680) (lf 3260741)) (node (lf 11745419407) (lf 14966989007) (lf 1908937) (lf 1245208)))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 3959857203) (lf 15101206735) (lf 69826438291503)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723839311931) (lf 136904298930391) (lf 17114783927)) (node (lf 1286173) (lf 869299194305052832) (lf 121510330736797) (lf 3244301)) (node (lf 1368201) (lf 8560262142083443769540) (lf 8707908163813707907236) (lf 3178845))) (node (node (node (lf 2617434119) (lf 2064508) (lf 2617434119) (lf 2617434119)) (lf 4026966052) (lf 6107619411) (lf 16040960177)) (node (node (lf 117108525670547) (lf 139654620758136) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472891) (lf 9150593986187843141784) (lf 17114816731)) (node (lf 35736342700049) (lf 117111478853765) (lf 12913288357382577635406) (lf 3211559)) (node (lf 3288703013) (lf 6241787981) (lf 131407143297191) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 16577388711) (lf 121510599237843) (lf 679987)) (node (lf 47832447000599) (lf 1564735) (lf 53332555816989) (lf 1139548160517701820)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 53332622934048) (lf 3326259)) (node (lf 4228259887) (lf 1695823) (lf 15638257893) (lf 1179664))) (node (node (node (lf 86321394720901) (lf 123158724870216) (lf 86321394720901) (lf 86321394720901)) (lf 4228358203) (lf 47834259308566) (lf 1728691)) (node (lf 2147688470) (lf 140200551866551) (lf 105181121531399715726917660) (lf 9408965512754617893054)) (node (lf 1324087980348203014) (lf 40136939708425) (lf 15504023779) (lf 3293511)) (node (lf 16040452239) (lf 13893165199) (lf 68726792429613) (lf 109961363914776)))) (node (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (lf 11289668611578937106450) (lf 114912724066449) (lf 1648386740299874350)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 35738221977629) (lf 123709622493385) (lf 2039929)) (node (lf 414348759850500108) (lf 42336097181701) (lf 9298167940976811278492) (lf 3293463)) (node (lf 1351817) (lf 8560262142083443769480) (lf 1892455) (lf 3293533))) (node (node (node (lf 10134560903) (lf 109963242962996) (lf 10134560903) (lf 10134560903)) (lf 1499191) (lf 14430150867) (lf 15906513073)) (node (lf 117108257235077) (lf 106115557138589) (lf 6241869907) (lf 68727732019293)) (node (lf 10625756967207516209168) (lf 954875284611965060) (lf 140202833862871) (lf 3162411)) (node (lf 3020201997) (lf 7315628109) (lf 8781695141208057757862) (lf 3211631))) (node (node (node (lf 110511187370119) (lf 139650191573046) (lf 110511187370119) (lf 110511187370119)) (lf 1499289) (lf 9003002018649834406084) (lf 2007267)) (node (lf 10256777027746147745798) (lf 69823350956087) (lf 53332555767885) (lf 69827243663423)) (node (lf 11611185285) (lf 127008023060679) (lf 123710025212065) (lf 3211583)) (node (lf 7449468967) (lf 6375989319) (lf 15638257865) (lf 109960827043856))) (node (node (node (lf 112711552966797) (lf 138551887888456) (lf 112711552966797) (lf 112711552966797)) (lf 4228341787) (lf 135804653068439) (lf 16712114389)) (node (lf 88520954929301) (lf 1144019871287689390) (lf 139103322218715) (lf 3219847)) (node (lf 11745419399) (lf 44535120437257) (lf 59930162520101) (lf 3244363)) (node (lf 35737416605713) (lf 1712209) (lf 16980484325) (lf 125354526933016))))) (node (node (node (node (node (lf 141838207991812) (lf 1277980) (lf 141838207991812) (lf 141838207991812)) (lf 1450157) (lf 53331750363153) (lf 15906480301)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 16845873339) (lf 9076798002144061472918) (lf 16443547829)) (node (lf 1270064576834273307) (lf 292768064666468384) (lf 123709890928845) (lf 3318163)) (node (lf 127005875364007) (lf 468418346611163144) (lf 486445941139456036) (lf 3211601))) (node (node (node (lf 11074183301) (lf 1638472) (lf 11074183301) (lf 11074183301)) (lf 12282388627) (lf 14027399313) (lf 17114718383)) (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (lf 33538661785629) (lf 136904298930377) (lf 8389615675)) (node (lf 8117414155484147122316) (lf 55531042021381) (lf 53332690001999) (lf 3293473)) (node (lf 483375) (lf 181425459019852) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 34088551858198) (lf 14698569875) (lf 130857454665904)) (node (lf 6641530511650192507012) (lf 103915996946589) (lf 16846135515) (lf 68727664771132)) (node (lf 123708011454621) (lf 56630151028807) (lf 1144036915530088654) (lf 3326251)) (node (lf 15906250925) (lf 14832738501) (lf 66527500755045) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 125357211287616) (lf 110511187370117) (lf 110511187370117)) (lf 2039989) (lf 9003002018649834291348) (lf 2023635)) (node (lf 118209782145171) (lf 11732696719620923932718) (lf 68725987057693) (lf 69827176415294)) (node (lf 125906229502117) (lf 127008023044231) (lf 1013431976714764448) (lf 3178821)) (node (lf 12819243183) (lf 7449731087) (lf 15638241481) (lf 138548129792016)))) (node (node (node (node (lf 9798992004) (lf 109961632350236) (lf 9798992004) (lf 9798992004)) (lf 12953460881) (lf 123709085573321) (lf 1135037413527748780)) (node (node (lf 2951695233922430500872) (lf 123159664394326) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1548349) (lf 136903762043093) (lf 16712130775)) (node (lf 120409073885339) (lf 35738154827808) (lf 123709890863261) (lf 3211529)) (node (lf 11879637157) (lf 114912455614601) (lf 130307497435301) (lf 3277139))) (node (node (node (lf 1543577607) (lf 1867876) (lf 1543577607) (lf 1543577607)) (lf 32988906012708) (lf 5839167571) (lf 140203773255855)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 95509714830349899919622172) (lf 8265118743802991411352) (lf 17114833147)) (node (lf 53328528777241) (lf 125907840344261) (lf 69825364418639) (lf 3309861)) (node (lf 1532079) (lf 14631420108) (lf 495453140528414758) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 116560447045686) (lf 13745036271623) (lf 13745036271623)) (lf 12819292327) (lf 5704925252) (lf 1007667)) (node (lf 47830433718291) (lf 7084401006900703232156) (lf 1810525) (lf 1139548161054703836)) (node (lf 1008894837687255184) (lf 56630687883271) (lf 53332689952801) (lf 3309873)) (node (lf 8707709976289488437388) (lf 14832738445) (lf 1621353597059760200) (lf 3342715))) (node (node (node (lf 13490135177) (lf 139650862661696) (lf 13490135177) (lf 13490135177)) (lf 2039961) (lf 52232641372183) (lf 2056371)) (node (lf 1253401) (lf 106115691372719) (lf 68725718491165) (lf 1148555360443547838)) (node (lf 30239724199943) (lf 1035945575865442438) (lf 1859683) (lf 3293509)) (node (lf 16040452263) (lf 16040730831) (lf 16712016073) (lf 98966247473176)))) (node (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (lf 3557187603) (lf 14027448465) (lf 61029808201775)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33539064504349) (lf 123709622509721) (lf 16577781975)) (node (lf 51131384569883) (lf 1613893) (lf 139103053717661) (lf 3162391)) (node (lf 1908903) (lf 7969930299079227113608) (lf 9003056068993060733092) (lf 3195229))) (node (node (node (lf 4764917767) (lf 2080894) (lf 4764917767) (lf 4764917767)) (lf 12685058213) (lf 5839151123) (lf 16040927441)) (node (node (lf 117110136283283) (lf 139654889193596) (lf 117110136283283) (lf 117110136283283)) (lf 103916399665309) (lf 9150593986187708924056) (lf 17114816699)) (node (lf 53328528744465) (lf 125907571875973) (lf 123710025195735) (lf 3227943)) (node (lf 4094042157) (lf 7315529805) (lf 135805189808295) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 9076653868811560468630) (lf 119311307530389) (lf 67076786634802)) (node (lf 47832446984211) (lf 35738356244535) (lf 68725718605909) (lf 9335178535360133824700)) (node (lf 55528894275589) (lf 118211393167559) (lf 53332622835744) (lf 3178813)) (node (lf 7449485359) (lf 5436465223) (lf 16712016103) (lf 98965710602256))) (node (node (node (lf 95117487743109) (lf 125357748158536) (lf 95117487743109) (lf 95117487743109)) (lf 4094124083) (lf 51682885550102) (lf 9224480056518695862450)) (node (lf 1677901832) (lf 140200551833775) (lf 105181121517887267174711324) (lf 3162371)) (node (lf 1324114368627269638) (lf 57729796874311) (lf 15436906723) (lf 3342663)) (node (lf 8781505959783715618958) (lf 16040845519) (lf 1639378441399468076) (lf 116558433779736)))) (node (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (lf 12282405043) (lf 15101206733) (lf 17114718439)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 68723839311925) (lf 136904298930389) (lf 1121531563521933528)) (node (lf 103914654638235) (lf 55531042054213) (lf 9298154428528259072156) (lf 3195163)) (node (lf 1908901) (lf 8560262142083443753096) (lf 61029942616135) (lf 3342685))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 34638307680279) (lf 14698586323) (lf 130857723298000)) (node (lf 117110136316053) (lf 139101174472885) (lf 8255152219) (lf 68727731888189)) (node (lf 88521223381137) (lf 1026932878649892996) (lf 140202833862863) (lf 3195179)) (node (lf 7315234853) (lf 3984911095072614285324) (lf 9076843046387410583718) (lf 3244399))) (node (node (node (lf 13490004103) (lf 109964048269376) (lf 13490004103) (lf 13490004103)) (lf 2039991) (lf 8117540287063797563540) (lf 2007251)) (node (lf 10256777044238822162438) (lf 69823350956079) (lf 68725987057749) (lf 69827243532351)) (node (lf 15369347237) (lf 118210990497927) (lf 123710025113761) (lf 3277119)) (node (lf 4228243471) (lf 7449731143) (lf 16712016101) (lf 117657408552976))) (node (node (node (lf 918820095555379332) (lf 139651399532616) (lf 918820095555379332) (lf 918820095555379332)) (lf 4501284810151336230938) (lf 9076798002144061571270) (lf 16980549861)) (node (lf 10805780631) (lf 1144019871287656622) (lf 123709890977949) (lf 3227907)) (node (lf 15503581351) (lf 57729259970569) (lf 55531981545509) (lf 3260747)) (node (lf 1369129474381430828) (lf 53331750412361) (lf 15906676941) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11c245cc34908e1 0x1b9a45dc34d0a4e 0x10bc23948bd8d46 0x1b0c326844a917f) (w 0xbb417981b09183 0x230e32686e685db 0x3a462c5dd0731 0x1b52463c05d00ce)) (q (w 0x8c236ac6d90cb6 0x150c23f46d98426 0xd2423b48c98d26 0x1bb40f782569197) (w 0xaec16681b105ee 0x19742cd41ef8daa 0x1cac0ac45958b2a 0x1c37b86f90b37))) (q (q (w 0x19a433985ba919b 0x234606a80f4919f 0xebc04180870129 0x199c33686ea810f) (w 0x17f4014833e91a7 0x1ac4367845d08c2 0x91a46ac43f0d02 0x195423948d78c9e)) (q (w 0x236e05a800e91b3 0x117e233865f08bd 0x1a04367866d08c1 0x2376109824688cf) (w 0x1a0446fc6af0d9d 0x238e217844c91c3 0x8ea472c6930905 0x199c24348e7833a)))) (q (q (q (w 0x14ec1ab84818902 0x23a619a8462890f 0xa7411848eb818a 0x632477c65511db) (w 0x237a127c1eb049e 0x17f442148df8cf2 0x15c42d648f1908e 0x12b4255887491e7)) (q (w 0x227c254887a8957 0x129c3fd44ab8956 0x12ae25588010fea 0x2382256c6af0da5) (w 0x21b443788670bfa 0x1f2c3bd48f590c2 0x23e60a4882c91ef 0x12b247dc4230ac5))) (q (q (w 0x23fe15f88fd8d06 0x2092480c67d0d3d 0x179c43349038292 0x1294430490590be) (w 0x179c2c8490790be 0x242e12e884a9213 0x96c3f9490d84d2 0x1212487c90d0fe2)) (q (w 0x9ac400491186ba 0x245632686e29227 0x9843f9491788e2 0xcb422e491984ca) (w 0x247635786d09237 0x226a48fc2dd0dcd 0x1f2c38f49218b8e 0x248e38c80da8e3f))))) (q (q (q (q (w 0x2092492c2691019 0x76c122492784d2 0xcb422f41db83be 0x24a6211856c83bf) (w 0xba2495c2130465 0x24b632782150dc6 0x1c72497c5fd0da9 0x19bc36847078e0e)) (q (w 0x1a04444471d8cc2 0x1e9c3c049318cf2 0x24ce0d483a70e8a 0x6c2055c0ab001d) (w 0x2dc00749358c4e 0xf841f38916926f 0x245e1af800e87c3 0x24e6267828f0da5))) (q (q (w 0x1d1e0d4870b0e8d 0x11c249dc43d08c1 0x194c2c4493d9186 0xb2c34186d2927f) (w 0x250e35981b09283 0x20fa4a2c2d50619 0x1a04230483f84ca 0x14541d749478a2e)) (q (w 0x97441c49498a06 0x197c369494b84ca 0x253e30186d4929b 0x2d422f49518a32) (w 0x25024a9c32d0a2a 0xbd40d849558d5e 0x8ec33a846492af 0x256634481630666)))) (q (q (q (w 0x218a4adc4df1005 0x20b24aec88f0292 0x10bc227495f8282 0x258e35486e692c3) (w 0x13324b2c5fd0c7d 0x14342b149678d62 0x25ae28283ae92d3 0x6a24b6c655089d)) (q (w 0x142425647458e8a 0xfcc318496f8d02 0x25ce1e4863e92e3 0xfc426283c7075d) (w 0x1b3a4bac56b0ada 0x13320f7c1ef0cc2 0x11ca086c447021a 0xaac36346619186))) (q (q (w 0x31449b497789ce 0x24de2638676818b 0x3a4bcc51503bd 0xe7a4bdc0bd0166) (w 0x1b1a4bec3fd009a 0xb74186497f8d46 0x260e16e82449303 0x261605c80b1001d)) (q (w 0x165a4c3c29f12fd 0x1ae433b49898666 0xcb420d839e9317 0x263e32a8230931b) (w 0x26461d388f70f79 0x193c48f49938c36 0x265e35786ea932b 0x6c24ccc7c70dfd)))))) (q (q (q (q (q (w 0x1df215cc2b90592 0x26661d380071332 0x248a4cdc2df0c35 0x1bf600386fb0dfa) (w 0x1df2491c213045d 0x14a4238499d8f8e 0x26863048590933f 0x6c24d1c2130489)) (q (w 0x25aa15dc2bb059a 0x1c2c384496b8a32 0x1c2e32885848e13 0x11c24d2c2250ced) (w 0xb744d149a7885e 0x26ae35886769353 0xeba4d6c4e10899 0x4e42aa49af8c06))) (q (q (w 0x219c18f885e9363 0x26d616a89a29367 0x19041f58607075d 0x71c31f49b78c8e) (w 0x123c34f49b98c8e 0x26e430749bb8cfa 0x1adc0d849bd8c7e 0x270614f830e937f)) (q (w 0x270e29480d508ed 0x15624e2c0cb01f1 0x1a8c36149c787fa 0x272e2f886c29393) (w 0xa7c36c49cd8b26 0x274614f86c6939f 0x6a24e9c6a309be 0x1bfc38087418e82)))) (q (q (q (w 0x1bfc00349d5800e 0x195422646ff8e02 0x275e33d85908e03 0x8ca4ecc31f08a5) (w 0xc5c46047018e02 0x276e2c985970be2 0x262a4eec31f0709 0x1d1c3e249df8886)) (q (w 0x278e06580f493c3 0x279642a831f1099 0x6c24f3c3bb0d85 0xb5437249e982fe) (w 0x27b61e4833c93d7 0x8c24f7c4070ab1 0x274414f89f18c9e 0x27ce329824493a3))) (q (q (w 0x27d6226864d0d85 0xe9a4fbc64b0b09 0x1934363477d8efa 0x27ee0d682f893f3) (w 0x164a4fec4e108a5 0xf0c31f49ff8bfa 0x280e4b682329403 0x164a502c079039d)) (q (w 0xc7c4174a078c16 0x27942294a0988a6 0x4e4097880c9417 0x283e32786e6941b) (w 0x1bde37c86f7000d 0x13842aa46f981a2 0x284e06a84749423 0x11da50ac4df11c5))))) (q (q (q (q (w 0x10bc5094a178196 0x286e06880f89433 0x1bb250ec2250519 0x13844054a1f8d5e) (w 0x288e0e582ce9443 0x78430d82d913c1 0x3ea512c6e30dce 0x84c1244a2780aa)) (q (w 0x28ae02680f89453 0x165a516c441001d 0x195423a4a2f8676 0x28ce03c80969463) (w 0x8c451ac64f0d8d 0x28e61088230946f 0x155251dc33b08bd 0x1ed42fd4a3d8a52))) (q (q (w 0x1860308092947f 0x1182049c06b0131 0xaac1184a418a2e 0xa7c4bf88369487) (w 0x291e48f8824948b 0x120a524c9e10c35 0x23dc3d04a4b887a 0x14d629a88f7874e)) (q (w 0x2032030c07500c1 0x8340494a4d8556 0xb440d682d28127 0xb4e29e882c85a3) (w 0x238a527c43d08c5 0xf143204a5189da 0x19442d64a538c8e 0x13b42264a5588ea)))) (q (q (q (w 0x6ac0d682fc94af 0xbac17781b0835b 0xbbe29d847e85d7 0x2966221853708fd) (w 0x1a6c07384450909 0x2976073800e94b7 0xace15982c10361 0x24ca3b4c7cb0ed1)) (q (w 0x16c252fc6130c2a 0x108c1cf4a618ca2 0x2996267856294c7 0x15b2533c5750b75) (w 0x29ae2868a698832 0x29b620a853b0ad5 0x16c2537ca6108e9 0x122c5254a718686))) (q (q (w 0x29d62fe86d094e7 0x1baa53bc34908e9 0xf142b64a798c3e 0x1784211864694f7) (w 0x1c26384800694fb 0x16fa53fc5370901 0x2a062ba85d10d2e 0x16ba4abc2f712ad)) (q (w 0x14f44724a838ae2 0x2a1e2b885b0950b 0x26fc3764a898692 0x108c2ec839c9517) (w 0x2a3e2848460951b 0x2a4616182b50361 0x1b92549c5750b71 0xd845464a958d46))))))) (q (q (q (q (q (q (w 0x1bbc31389be951b 0xa9440c4a978de6 0xa944074a99915e 0x26743b54a9b90fa) (w 0x16624cec329074e 0x1bca2ccc6cf0cd6 0x121a378c6f10cc6 0x1a3c4dd44878926)) (q (w 0x262634289888de7 0x1824ddc67f140d 0x1a145174061827e 0x28be2e48a88940f) (w 0xf822ccc67f0b31 0x1abc0f743e18a5e 0x24b6109892c83df 0x1a382c705000d))) (q (q (w 0x1c0c00346fb8df6 0x1c0e39e81a8800f 0x6a239ec73f0351 0x1d4c10e41a98e86) (w 0x8763aa821c8e7f 0xe9a3a1c779074d 0x1dfc1d347538ef6 0x1de63c083a68eab)) (q (w 0x10ea1d3c783074d 0x1e3421d477b8f22 0x1e063c7843a8eff 0x15ca21dc7930875) (w 0x1ebc2b947838f56 0x1e3e3d485728f1b 0x1ab22b9c7ad0ae5 0x1f3435647918f9e)))) (q (q (q (w 0x1c5e3e487168d5b 0x1c0a399c7c90e65 0x1f243a147038f92 0x1e4e3e587968e87) (w 0x1cf237dc7cb0df5 0x1f2c3a9473d8f96 0x1e3e3e5878e8ea7 0x1cda396c7c70e59)) (q (w 0x1f1c3b547378f8e 0x1dce3e387728ed7 0x1dfa3cbc7c70f65 0x1f1c3c1477f8f8e) (w 0x1db63e0876c8f07 0x1a3c4c7c10f11 0x1f040d440078f82 0x1d563e087548353))) (q (q (w 0x1c8a388c7a70e21 0x1e9c39347238f4e 0x1dbe3d3876e8e4f 0x1e2a3bac7a70ee9) (w 0x1e9c3ce478b8f4e 0x1e963d387a48f3b 0x1de2382c7a70e09 0x1e9c3bd47798f4e)) (q (w 0x1d8e3b287628ef7 0x1c92398c7650e61 0x1d9439d47258eca 0x1c4e3b287128e77) (w 0x1ca23adc7650eb5 0x1d943a847298eca 0x8763b2821c8ea3 0x7ba3b2c3ab11a9))))) (q (q (q (q (w 0x2404341ef8d2a 0x1e9e3298232810f 0x3a3d4c53f075d 0xa7c40e47ab866a) (w 0x8544ea47ad853a 0xccc1cf47af842e 0x16fa3d9c4230bc2 0xb3a3e0c1830d32)) (q (w 0x1b3c32486b3040e 0x178c33f85fd0daa 0x17fc20f863e8f8f 0x1f2e29c87a88f93) (w 0xc3a3e6c1cb0da5 0x17b41ce47cf853a 0x24ca544c42311ab 0x161c2c481b90776))) (q (q (w 0x20f41a48844953b 0x176c30f8640953f 0x1bbc0f982f89543 0x1bfa551c6af132e) (w 0x11cc23b84370696 0x21fc2e688aa954b 0x2aa62e68826954f 0x17344264aab905e)) (q (w 0xa944044aad90aa 0x10542b14aaf853e 0x210a559c53f1563 0x16ea55ac83d0b9a) (w 0x178c2ba861f0306 0x10c44cc4ab78d2a 0x25b41184ab98866 0x1b4c0e389429577)))) (q (q (q (w 0x1abc37749438daa 0x2afe06686fe957b 0x195a4b1c52512c5 0x27c08246dd8dba) (w 0x37c003871a813f 0x4161dd8452800f 0x91a560c0cd01e9 0x2b160668ac38436)) (q (w 0x112a563c12913c5 0x14942aa4ac989a2 0x2af2566c4d11597 0xbc441b4acf8d26) (w 0x19541234ad19046 0x15ee2bd865695a7 0x1d6256ac6b30da5 0xac615887598352))) (q (q (w 0x20a565c4d51595 0xd5c4644ad78796 0x2b6e28083ae95b3 0x91256ec5131235) (w 0xc7c1c44adf8c9e 0x1d4032809a95c3 0x1d6097880680cb 0x2afa571c1430fa9)) (q (w 0x137c2ac4abf81a2 0x1c0c3ab82ac95cb 0xb9c0d4875e855b 0xc52574c27515cf) (w 0x12342304aeb85aa 0x1a9c3634aed8186 0x23ae34488ea95df 0x1b9252ec0e914b9)))))) (q (q (q (q (q (w 0x1ba2578c1d503ae 0x2472579c1d503ae 0x18443224af58c0a 0x1d4c3c34af78dca) (w 0x2bee30282ec95f3 0x28fa57ecaf90811 0x6e41db8a3f8e86 0x74c56f8af095ff)) (q (w 0x1c0c3a44adf83aa 0x1a5c1ae847e9603 0x2c161ab83ae9607 0x2c1e21e848d0905) (w 0xe9a584c61f132d 0x74c12547518ea2 0x6dc3644b0b83aa 0x2c3e14a8aee961b))) (q (q (w 0x17cc1d989f70d85 0x15f62be86569623 0x2a0a589c0370b61 0x2ae258ac1d703a6) (w 0x2c5e2268453064a 0xf7458cc3e30b59 0x2c4e01a8b129637 0x191a3a6c6ff0e99)) (q (w 0x15c42c24b1d8c3e 0x2c861ff877c963f 0x2c8e1d283a30811 0x2c9611d866f0da5) (w 0x2c9e16c86ab0dcd 0x2c92594c3bd0b09 0xd742dc4b258d06 0x2cb630f85d91657)))) (q (q (q (w 0xe62597c5711625 0xf6c3714b31884e 0xc2a599c52b0aae 0x10f45764b3585b2) (w 0x1af42be4aed8d12 0x2cde015800e8afb 0x2c3259cc4070711 0x187c37a4b0d8372)) (q (w 0x10f424689109677 0x216042800e967b 0x119259fc2050361 0x20925a0c43d0186) (w 0x14ac3734b438272 0x2d1e2c18452968b 0x14725a4c6ab0dc9 0x265a5a5c463078e))) (q (q (w 0xb2457a4b4d8c4a 0x145c3f34af58d06 0xedc4604b4f8fa6 0x1ee42fc4b518766) (w 0x1f1430d4b538ef2 0x2d5e1db893296ab 0x2d662ec861f0b75 0xc3259ac2951669)) (q (w 0x61c2dd4b5b85be 0x1d7c1744b5d8c46 0x1d7e33586f485d3 0x1a6c1af80e90909) (w 0x2bd44ab86ee81d3 0x10f42444b5f8d5e 0x2d8e150874496c3 0x24ca5b2c037000d))))) (q (q (q (q (w 0x10c42254b67964e 0x2dae35986d696d3 0x2a5a4cac995048d 0xbb45454b6d85da) (w 0xe12545c209040a 0x15c42c44b6f8646 0x2dce3e1861a96e3 0x2c0e246843d1605)) (q (w 0xe725bac0eb0911 0x106c1d74b7786ba 0xf1c19f4b798822 0x1b425bdc46108c6) (w 0xb7445e4b7d8d66 0x2e0631185c096ff 0x2e0e29585250ef1 0x2e1629585250ef9))) (q (q (w 0x1ba25c3c3ff0aad 0x10c45644b898c22 0x137420085589593 0x2e3635883ae9717) (w 0x15625c7c4df0aa9 0x139c2aa4405880a 0x2cfe1048b3e9723 0x122257acaf505d9)) (q (w 0x16fa5c9c0cb0686 0x216a5cac4890ce2 0x10f44754b9789be 0x265616e89949733) (w 0x2e6e1ce80210729 0x118a5cec3410729 0xf41cb4b9f816e 0x2e8e35186e29743)))) (q (q (q (w 0x1bb25d2c6251379 0x144c4704ba78c4e 0xf541d74ba98c06 0x2eb6345869e9757) (w 0x2ce23a8c7510401 0xf742ab4b3980ae 0xc325d7c3ff0706 0xd1c58c4bb1962a)) (q (w 0xc6c2f985849633 0x2ed626086569767 0x155a5dbc3c9067d 0xe41a84b1b9636) (w 0xca43b787b89773 0xc944604bbb8bf2 0x1340d248c18be6 0x2efe0c681a4977b))) (q (q (w 0x2f0616d81710489 0x2afc5e1c1730491 0x2f163a287410e0a 0x2f1e1ed83d70b59) (w 0x1ef430e4b1b9636 0x2f2e30f86429793 0x20c25e6c1fd061d 0x150423f4bcf8b8e)) (q (w 0x2cb63498b2c97a3 0x1b125e9c32708a5 0x13ec1d74bd5853e 0x11ec1b44bd78a0e) (w 0x17e25ecc04907e2 0x155a5edc7030f6a 0x5da5eec137080e 0x4cc5084bdf81b2)))))))) (q (q (q (q (q (q (q (w 0x2f8e16e830a97c3 0xdba5f2c40f0ad5 0x6bc17f4be787ea 0xfc41b742fb85f6) (w 0x17602e800e85ff 0x1b3a5f4c695143d 0x2fb633f8beb8bfa 0x187c5454bef8d62)) (q (w 0x107c1d74a8b8d22 0x2fce2ff864897e3 0x1b525fac5f10b09 0x1d9c1944bf78c0a) (w 0x10fc23247678dee 0x298653088b897f3 0x59e30081670b25 0x12125fdc5750b25))) (q (q (w 0x145c2564bfd887a 0x6fc51f4bff858a 0x33c0698708947f 0x1df41d38aa51803) (w 0xf861f083e89807 0x11721f4c72d0ef9 0xccc22e4c05887a 0x122c49d4c07893a)) (q (w 0x302628486d49277 0xc3a605c4230c91 0x158a586c2a3161a 0x303e29d8c0d881e) (w 0x124c608c4230ad5 0x12ec260844c9827 0x305e2ba8676982b 0x306622e802908c1)))) (q (q (q (w 0x3d260dc1490acd 0x4e407a4c1d825e 0x108c2498562983f 0x30419a845e9843) (w 0x309621485689847 0x16e259dc6911675 0x1a443158c2786b2 0x29e63488a789853)) (q (w 0x1bc2615c415075d 0x30be3128c2d8a7e 0x121253ac67f14e9 0xb1436a4c318d2e) (w 0x244634b89109867 0x118a61ac58f08c9 0x145c36b4c378666 0x2e6c5ce4c398d02))) (q (q (w 0x108c2498603173b 0x15d44c44c3b9816 0x120c1f88484987b 0x31062f48bac987f) (w 0x118a621c68d0d3d 0x1182622c461078e 0x18442d64b4b9696 0xa2c14486ee988f)) (q (w 0x312610986568517 0x175e34685d70d3d 0x117a625c1470ad1 0x1242414c4d8a0e) (w 0xd942404c4f88fe 0x314e347869e98a3 0x125434f4c558cf2 0xcf42cb4c578d1e))))) (q (q (q (q (w 0x316e023848498b3 0xcfa62ec41f0ad9 0x191a62fc5fd0c06 0x14a45bf4c61841a) (w 0x319610988ec98c7 0x2b7261bc685186d 0x10f42468add8d02 0x1a0405d8a4098cf)) (q (w 0x31a621e84911483 0x2532635c411073d 0xa3c4a8494d8cda 0x29ee53d86d498db) (w 0x1592637c12d0615 0x84c5214c71883e 0x31d629e8c1298e7 0x158a63bc20b0c91))) (q (q (w 0x11042304c798a7a 0x2df62fe8b7c98f7 0x314263ec1e70c89 0x110461b4c5181c6) (w 0x32062ba859698ff 0x4024b3c53712cd 0xb741844c83809a 0x2ffe3408bfe990b)) (q (w 0x321e29c86b50999 0xf1422e866d0d9d 0x1702644c6810782 0x91a645c69706ba) (w 0x1a8c32b4c8d85ba 0x32462218c4e991f 0x26a488c4451221 0x32562108c9380f6)))) (q (q (q (w 0x29d264bc2cb125d 0x191a64cc6af0596 0xccc1ca4c9b8822 0xd5c20885e1193b) (w 0x32860a88594993f 0x191a651c6290c81 0xdac23f4ca58c4a 0x30161998c04994f)) (q (w 0x1642654c4430905 0x2cc63f4cab8ce2 0x32b6300859498ff 0x2faa657c69b04ad) (w 0x18725f5c67f0d5e 0x1bc1cf4cb183ba 0x1424340845c9967 0x32de28488e0996b))) (q (q (w 0x1b5a525c69b1495 0x14fc5a64cb9899e 0x32ee14f830a969b 0xe545cd83c90681) (w 0xea420a8ba4997b 0x32fe46c8248974b 0xaec31182030c81 0x10bc23a4cc18daa)) (q (w 0xfcc020836e9987 0x16e2662c395073e 0x1a5c1b44cc78d22 0x2cf2664c5bb0b7a) (w 0x1a644d24b3d8d2e 0x187c34885c0934b 0xb8417189329997 0x240624f8900999b)))))) (q (q (q (q (q (w 0x5d2667c2cb1019 0x33462d685b103ba 0x1f52669c5750f81 0x4e43f64cd58276) (w 0x6c415d8b6a99af 0x13f4221896696d7 0x2fa64ab8be892cf 0x336606a88d9048d)) (q (w 0x1b3c0e582810361 0x1ebc1184cdb8da6 0x30163428c048f5f 0x2f46349844317a1) (w 0x1bf266ec6a312ed 0x8d41098217003a 0x17546694cdf8462 0x246e283891a99a7))) (q (q (w 0xaa411781bf0d91 0x92401c847499c3 0xf5c1a94ce381b2 0xb74294866099cb) (w 0x1ab63bc86ac99cf 0x2e62674c42f14ed 0x4dc2ab4b99891a 0x61e0c38a6699d7)) (q (w 0x11ca533c35d1501 0x180c48e4915922a 0x10f42468c369503 0x33be3488a1e99db) (w 0xa3c36b4cf18c3e 0x2cae2ba8b2a99e7 0xcfa67ac3bb0705 0x14a43714cf78012)))) (q (q (q (w 0x17e43624cf98d46 0x2e060bf8b8099f7 0x33f62de83eb1991 0x187267fc12b01f5) (w 0xfcc1b44d019322 0xccc2324d038b76 0x340c3e04d058d0a 0x326e3128c9a9a07)) (q (w 0x1a7a683c1430629 0x12a44944d09894e 0x342e1a1899e9253 0x402686c6271521) (w 0xfb42b64d0f80de 0x344e1da84f69a23 0x15b24d8c5291361 0x267a68ac423093a))) (q (q (w 0x345e59983d70c9a 0x155a0c3c699030d 0x3844884d1987fa 0x346e015833c9223) (w 0x3476301841f0c91 0x2a3a53dc50d14f5 0x2a3e21e86810916 0xdaa68fc2c512a1)) (q (w 0x12346024d218c3e 0x31fe2528c7e980b 0x1eca488c49b1221 0x1a245a047b3893a) (w 0x2a1e2e38a869683 0x2cba691c5c71505 0x1a146034d258b8e 0x32261e18c88980f))))) (q (q (q (q (w 0x327a5bec67f16f9 0x176c5c04c9f891a 0x1d9628087649703 0x303a460c4e91181) (w 0x1a545af4c0f8926 0x349e20a8bf096bf 0x1702660c5db1981 0x2c422dec5bd0cca)) (q (w 0x13a45a845c1876a 0x1f8c2e387e49623 0x134426e83a696a3 0x325e2888c969a53) (w 0x1b54592866d1869 0x30c16585170da6 0x191c31483ae986b 0xcfc0cf81990722))) (q (q (w 0x11940d8802b0792 0x1acc35881c908c2 0x250459286d50cda 0x1a0428b80c30596) (w 0x1c243c686568057 0xd2c1a480d7047e 0xc842388473117a 0x10bc225842f063e)) (q (w 0x8fe0ab82328393 0x22fa1c8c4cf0899 0x19ac2c94b2581aa 0x1e2c3dc4d2b94ea) (w 0x34be1e486d49a5b 0x346a289c51315b5 0x33c23a4d31878e 0x34d61a48d33886e)))) (q (q (q (w 0x159c2b484230965 0x34e63a682009a6f 0x34ee13a82770489 0x75c0ea89f30b5d) (w 0x34f61a485ac93e7 0x35407b4d3f8ae2 0x1abc34a86769a83 0x181416486d49a87)) (q (w 0x351628683ae8593 0x12742b14d4789fa 0x33c2394d498846 0x35361a689989a97) (w 0x353e45f8471019e 0x35463a987a10a65 0x11941c5c38b08c1 0x110c2444d53818a))) (q (q (w 0x86c1244d558d26 0x279c2254d5781ae 0x35465f4d5989d2 0x357619f84649ab7) (w 0x20ac6afc529106d 0x1f5409888069ac3 0x16140df85fa9ac7 0x159a2fdc6510b12)) (q (w 0x143c2b44d119a22 0x122c65a4d65883e 0x1e0626087809acf 0x3726b4c1351799) (w 0x35ae1238245006a 0x35b601e80410901 0x35be34b835d14b1 0x35c6354852d0dc5))))))) (q (q (q (q (q (q (w 0x24ca6b9c8d70dc9 0x8c26bac52d0a5e 0x19c42324d77842a 0xed42aa4d798cba) (w 0x32c2394d7b8aae 0x1c1439c81769afb 0x21542e388569aff 0x1d563aa879a9b03)) (q (w 0x30f44494d839a26 0x2caa61ec8731122 0x7f44994b2b8ba6 0x17542dd41fd95fa) (w 0x361e2ba81831b0b 0x362602c86f70e19 0x5d63a0873702e9 0x195c58b84bf0d59))) (q (q (w 0x362e29486e88d5b 0x1a36345868d1161 0x3636301841b0c7d 0x24626c7c1331721) (w 0xb8c4d14d918602 0x39c2414d9382e2 0x34ba6cac4450d36 0x343450f4d2f878e)) (q (w 0x365e09588069a1b 0x36660a484970ad9 0x292a6cdc9e90b79 0xfac6904a4b81ca) (w 0x72c0e383149a43 0x2a540ee89a2838f 0x13a426b8ccd1266 0x113a6cec2a90532)))) (q (q (q (w 0xd142384d9f863e 0x6d43d74da18a5e 0x3ec11a80d3002a 0x6a41744da381ea) (w 0x36960aa822e85d3 0x369e29385230ef9 0x28da6d4c1d70c35 0x255c37a4dab89da)) (q (w 0x36be18c89989b5b 0xcd405e84a508bd 0x117c00f83969b63 0x3541234db3866a) (w 0x1a646c34db58426 0x36e66b088bc9b6f 0xd4a6ddc04106d1 0x7226dec77d0ee6))) (q (q (w 0x92a0e4c6a30a52 0x52c2b64dbf8dc2 0x370634886ec8297 0x285a6e1c3430b79) (w 0x284a50bc2570686 0x195a6e2c2490caa 0x1e0c32b4dc7886e 0x372e06b84729b93)) (q (w 0x3a6e6c4cf0ab1 0x2652054c0290152 0x26626e7c52901aa 0x283c1224dd187b2) (w 0x3545698a129ba7 0x359e21e8d669bab 0x1424340843d1831 0x1cd40dd873c9baf))))) (q (q (q (q (w 0xa4414d87469bb3 0x27426eecd291bb7 0x4e41864ddf89be 0x378e6278ca69bc3) (w 0x379616a80cb04ad 0x29ba530c34914c1 0x1d02537c34f01b2 0x135c3614de78e5a)) (q (w 0x12c62d4de98d4a 0x37ae24e8a8898b7 0x1b126f6c04b06d5 0x1c1439c4def8d46) (w 0x134c52f4df199a2 0x37d60a882349be7 0x112a6fbc5290aa5 0x1141b54df9885e))) (q (q (w 0x37f616a8db49bf7 0x195a6ffcabf0e81 0x1c2421d4e018146 0x381610a822e9c07) (w 0x381e29586130dc5 0x2da2704c31f1575 0x382e18f8b6989ae 0xd2421a852d08e1)) (q (w 0x383e10b80069c1b 0xe9a57ccaf90815 0x2ca42ac4e118a5e 0x1d32709c4010636) (w 0x1d36100805500a2 0x1d1a70ac2d91691 0x124c2b24e1783ba 0x386e14c8d769c33)))) (q (q (q (w 0x387635284bb0d85 0x387e35382990d89 0x2582710c28f0da9 0x4e465d4e23862e) (w 0x389618d83829977 0x35401980311b89 0x9f613e81069c4f 0x38a60bb873d0e69)) (q (w 0x38ae16f82d90e89 0x3562716cd251985 0xf7c1d34e2f885e 0x28ee0608a3a9c63) (w 0x92a719c69714e5 0x1bc5444e3582da 0x38e632585ae9c6f 0x29ba202c4e30809))) (q (q (w 0x7842d74a6f82e6 0xff41cb4e3b83b2 0x23b432a89ac9c7b 0x343e24d8d0e9c7f) (w 0x11d20b5c16b0349 0x39066008709069e 0x1cfc13d82770611 0x391625f86569c87)) (q (w 0x2e8a723c75509e9 0x14bc2388e4987be 0x38b61a78e2c9c97 0x300460a879f09e9) (w 0x113c1dc847508e2 0x12c2726c42f089a 0x393e1cd83990846 0x187c728c691132d)))))) (q (q (q (q (q (w 0x2c2634c8b089ca7 0xd4a72ac3a509e9 0x1ddc3cf84f5074a 0x3ec0698c01025a) (w 0xd0c727804d01ee 0x1d0a72bc0ef08d2 0x1a943634e5987ba 0x17d43624e5b89ae)) (q (w 0x333e15f8cce8beb 0xeba72ec27b0e7d 0x1e5272fc4ff0a1e 0x305427a8e4d1cb2) (w 0x10bc226844f0772 0x39666008d289c9b 0x11342a6852701ea 0xb5454a4e61885e))) (q (q (w 0x4ac13e80a49cc7 0x1c2402c8ac50436 0x389c1d387250e26 0x30541dc831f064e) (w 0x113422788d11a82 0x22fc2178a1307ba 0x1a9c67d4e6581aa 0x1a9c3624cfb8f6a)) (q (w 0x399e0a3882c8d4f 0xe9a734c2dd0dc9 0xdd43b34e6b8a5a 0xdd44ce4e6d802e) (w 0x11d407b83dd002e 0x39be00b80fa86eb 0x113c2268e610a9a 0x30541ba4e61885e)))) (q (q (q (w 0x113422783b9117e 0x16ac1254375885e 0x1b0411a4e719ae6 0x39d614e82349ce7) (w 0x8d23acc759055d 0x38bc1d34e778232 0x39e6296852f0d46 0x30043b38345074d)) (q (w 0x156273dc0d3019e 0x55411a4e7d8272 0x12fc7184e7f8536 0x1c1471586e70dd2) (w 0xee41938e7f1802 0x3932718c0d3019e 0x4ac10b8571191e 0xcc02c870906a6))) (q (q (w 0x1dcc23a80f701ea 0xe9c3be87131802 0x305422683b90a5e 0x10bc227831f064e) (w 0xd4c3ba8b728e27 0x17d615185f4991f 0x3a062ec84230729 0x3a0e2fe85e10c91)) (q (w 0x16f2742c539075d 0x2fac4214b899712 0x36a743c8471092 0x1a9a744c7390e0e) (w 0xd144cc4e8b852a 0x133c4a04e8d8642 0x3a4613c86569d1f 0x16fa6c8cd910fdd))))) (q (q (q (q (w 0x2554403418b8316 0x3a4e2ec8cca92ab 0xf7c74ac6a9074d 0x391a74bc6e90dce) (w 0x1b9c37486a907be 0x1aac13a86e69d33 0x3a761eb85569d37 0x3a7e42e8beb13c9)) (q (w 0x174430f8575198d 0x1db41a283289d43 0x13d43ca879b0e86 0x1de42b943458772) (w 0x1e6e0a089288edb 0x3a8e40582c51095 0x3a9640a82c510c9 0x3a9e27484d70ef9))) (q (q (w 0x3aa62fe85e10b29 0x3952702c2991c09 0xee43b343a18742 0x1e423b3c44d089e) (w 0x1b0a25fc4bf04f2 0x137c2264e558c9e 0x3ab65f5882e9d57 0x24bc1478df50b31)) (q (w 0xd2c7464eaf8bfa 0x14443cd4e8d8632 0x208c58488308f37 0x3ac60a088069613) (w 0x292679ccf30461 0x187c6e04eb381ae 0x38462968e109d6b 0x1a442ba861f1b09)))) (q (q (q (w 0x1a5417886ee9b0b 0x3ae669b87fa9d6f 0x3aee194876f0e5d 0xeba75ecbeb106d) (w 0x3afe27e850d169a 0x3a1e42088491d0e 0x3b064108b5f1045 0x1642761c66b0b21)) (q (w 0x18b44cb4ec58cca 0x17442c84ec78d22 0x2b0e06b8ac29d93 0x3b22765c4fd075d) (w 0x8647484ec98aea 0x23e647c87ec9d23 0x3542766c1471d71 0x37243a04ecf87ba))) (q (q (w 0x3b4e16d87449da3 0x1b122bdc6bd0af5 0x13b436446bd8c9e 0x3b5e12d88229dab) (w 0x84c6714ed9904a 0xf741ec838299c7 0x1bc2f68a629db7 0x399e73388069dbb)) (q (w 0x32b62f1815f1959 0x3b7e34a8957152d 0x2a8a770c2611041 0x265a771c6690442) (w 0x1b4c36a86590c66 0x1bd2772c5690d5e 0x3b9e3378221126a 0x562774cb1319a1))))))))) (q (q (q (q (q (q (q (q (w 0xa7c3644eeb8b06 0x3bbe327822e9ddb 0x208c778ca130fd9 0x3bc2779cd5107ba) (w 0x3202778c42f07ba 0x16a40bb4c818baa 0xa4414d87449deb 0x38de2548e369def)) (q (w 0x32c64798cb1150d 0x3be62f185fd0b29 0x3b7277dc34b08e9 0x18443784edd8952) (w 0x3bee06c8efa9dfb 0x302a4afc95f100d 0xaec7724eff8bda 0x133c4aa88349dcb))) (q (q (w 0x255647184e109be 0x13a425d842f1de5 0x238a779c83511c6 0x3542747c6af1d1e) (w 0x3a3c40384eb1de2 0x3bcc47184bb1046 0xc2a4aac26512aa 0x58c6404e8f852a)) (q (w 0x9644aa4c818d0e 0x137c2748d5092ab 0x28641ee88e30976 0x25564aa88209de3) (w 0x3bce47184df1059 0x3c0610182070361 0x3aca781c5ed034a 0x7437f8ac304fa)))) (q (q (q (w 0x338c1098233089e 0x1fb213ec725085e 0x3541ba4ac39cc2 0x20b2732ce651cc3) (w 0x38b45844ac39586 0xa443564e2d9d5a 0x15c437f82170462 0x3ab4584844f064e)) (q (w 0x3bcc4868835085e 0x255426e877d04fa 0x13842938d290976 0x148456188e3099e) (w 0x9f441a84cf1c5a 0x149c69484dd0efa 0x238c25d895509c2 0x1ab641685211de6))) (q (q (w 0x12ec6a883b9089d 0x1e7c13e87989587 0x10bc25d8ac30742 0x38b60a3882484fb) (w 0x1a7423484491a6e 0x238c35684cf0a42 0x7546d14d37900e 0x4a4185830f0fda)) (q (w 0x15242908eb89b47 0x160c0df859a9d5b 0x193c00e86c50dee 0x33c55d8231046a) (w 0x368c7564eb981a6 0x34dc14f8cc31d72 0x11a42248d5107ba 0x255425d84cf0d3a))))) (q (q (q (q (w 0x238c27486ad0a92 0x23c0db82ae9a6f 0x1d6c394813d042a 0x1e7c07d8233046a) (w 0xe8400b801d0036 0x2b0c22783d907ca 0x2554471842f1c9a 0x78a00dc6ad0a92)) (q (w 0xa6c399870302f2 0x8542d683050606 0xf741f283e30f2a 0x3ec11987a7046a) (w 0x740008e4709ea 0x6c72683b9002e 0x10bc69b87ed089e 0x15244aa88e30976))) (q (q (w 0x3adc411401b8d5a 0x20d40bcc6af104a 0x1cc0fd87ce860b 0x42408d81bd0f5e) (w 0x7437f87150e42 0xa740968d77046a 0x11d406980cf060a 0x1fb42278d5107ba)) (q (w 0x152425d8521085e 0x13ac27689550d5a 0x203200dc8e30036 0x6a039c1490282) (w 0x174c2ca41bd921a 0x160c42b884d10aa 0x1b142d683870be2 0x193c3298151005e)))) (q (q (q (w 0x8c411a831719be 0xf641f18475089e 0x12ec2178d5107ba 0x1ab400d80ef0a92) (w 0x255414f88e309d2 0x3b6c5614305837a 0x216c2678e9e8e2b 0x3b9476388568e53)) (q (w 0x213439483830692 0x159c2b484a907fa 0x133c290830510b6 0x238c356801b1d62) (w 0xc1412e801a860b 0x16b4584401b900e 0x20d46a883dd07c6 0x23b432985490a42))) (q (q (w 0x255435684bb037a 0x238c00d84eb09da 0x1fac76687f28037 0x133c34e84690892) (w 0x12a42b341bd8a92 0xaa42cd43058a42 0xc8466f892b0dee 0xc144138715063e)) (q (w 0x35441ee847501ae 0x338c2a484bb099e 0x6f403984e9085e 0x238c4aa801b1de2) (w 0x6c4e786ad0a42 0x3bd432b407392aa 0x238c039827c837b 0x255400d86ad0a92)))))) (q (q (q (q (q (w 0x195c2bf815880e7 0x1c2437b87910e56 0xa5c08b82a71d66 0x24ac118844f003a) (w 0x338c109807309da 0x12ec21789550036 0x15c4668401b91c6 0x6e00d883680e7)) (q (w 0x113a08bcd910fe5 0x9f62178c011cde 0x3ec2ab804d1c79 0xc9c6a78868860b) (w 0x217c21789050bba 0x1ab659287ec89d7 0xfc438ac3f30dd5 0xfdc2a2472986de))) (q (q (w 0x7ba2a2cabd143e 0x12fc32b475b8c0a 0xae225fc7090afe 0x3634368864903d2) (w 0x1e4634186030836 0x8cc118823f097d 0x137c41a44bf889e 0x208a482c8e30f2b)) (q (w 0x2b0e410895584b2 0x2512584c01b0d5a 0x9945844d3783f2 0x17b43234b099042) (w 0x3a342274d8d8846 0x1d9a6c8c4d9085e 0x334c44d4da3803a 0x160c3b34e3d913a)))) (q (q (q (w 0x85c00e8e8d0d8a 0x8c411a844f0c9e 0xdc14f8e5b085e 0x8cc25f8da29c9b) (w 0x36926d1c44f089a 0x96c4124da58536 0x6c3568ed89cdf 0x60c2d788309d1b)) (q (w 0x2fa412b861102da 0x194c108869512ae 0x20ba6d1cda30c0a 0xd2418f883119a6) (w 0x20d440381ef1b46 0x393401b83430196 0x1134267844f08e2 0x208c45f80cf085e))) (q (q (w 0x6c5848e8d0fda 0x60c727887883df 0xc1c16a8257032e 0x1c3c3a2805903f6) (w 0x1bec3828d4f1cfe 0x3ec00e804d1cda 0x4b41088215046a 0x23b414e84d91b22)) (q (w 0x33c411869503de 0x113c1dc83170fda 0x1a742348449089a 0x11c401b83430196) (w 0x2c2474688bf085e 0x65e00d86ad0036 0x81c32041ef924e 0x337a183c5db0c3e))))) (q (q (q (q (w 0x9744114d4f853a 0x23320cbc1971b23 0x8c425f801d0536 0x65c10980d71256) (w 0xdc726844d089e 0x2c240f788bf08e2 0x6e41b801b085e 0x34a20cbc4e1103d)) (q (w 0x7be09c855504fa 0x363213ec1d902ed 0x12fe10585ed198a 0x92436f82e30379) (w 0x16942b941bd848e 0x1a9c13d857b0cae 0x9ee35186e31d36 0x20842bdc2611049))) (q (q (w 0x5dc39d8b548d4f 0x16ac0ee80391613 0x10bc23a8d730496 0x34a600d82dd0a5e) (w 0x36ba6d1c321089d 0x7745844daf8642 0x1ba46e983df0b56 0x10bc238803705ba)) (q (w 0x1fb2726c01b117e 0x25543538d2901aa 0x1ffc66987fc9a53 0x34a61328d289d1b) (w 0x255230dc1e10c35 0x20843538d291c9a 0x7bc09c8e9c8d4f 0x2a520f7c42f08e2)))) (q (q (q (w 0x36a418449559c56 0x10542b44d298dca 0x3a7657883089c9b 0x8d40df801d1dd5) (w 0x209474fc29f0d8a 0x1a8c73c87310d4e 0x39e612d89610036 0x5c00e8e7701f5)) (q (w 0x1a9c38983751802 0x14b41dc83a70a52 0x391c3f6801b0a5e 0x14bc29685290772) (w 0x39e46c889610036 0xb921bac82311c6 0x1cb43ae827b1d3e 0x135c75387530ef2))) (q (q (w 0x113c0f086a31c5e 0x10bc2388ba307be 0x6c21788bd089a 0x3b4213dc3750d4e) (w 0x337c37e829b042e 0x3a641a282df0d52 0x2c9c01b83b9085e 0x1bf61a4831f0642)) (q (w 0x178c2fe867f1d85 0x2d546b8471397da 0x1bf41a282df1802 0xc7c19083b91d32) (w 0x39ec6a743458692 0xc8401b83b909b2 0x6c6d08345063e 0xdd445f842f08e2))))))) (q (q (q (q (q (q (w 0xc0c11a43458d4e 0x39b43b380fb003a 0xee42178e31019e 0x3a643f684d9806e) (w 0x283a37ec5490772 0xdc4768d4f09b2 0x6c1a286fd16ab 0x10bc23885490d4e)) (q (w 0x9ec7378375117e 0x1ff21a2c25d12c2 0x1ba237ec8030e26 0x337a6a7ce2b14be) (w 0xee43bc8d4f0536 0x3a326a7c037069a 0xd2471e84d11806 0x10bc2388da10686))) (q (q (w 0x38c61dc8321063e 0xee43fd84d91d31 0x1ba41818cde89b3 0x36f41eb83df0aae) (w 0x136426881ef1a9e 0xdc1dc8b2716aa 0x7be45f842f08e2 0x393c09b806d0fb5)) (q (w 0x11243f984eb060a 0xd0c18b869d08d2 0x22fc2178471006e 0x12c41dc882704b6) (w 0x1344224869d08d2 0x258471881ef105a 0x9ec1a2825d0d4e 0x238c411801b06ea)))) (q (q (q (w 0x9ee0dd815883df 0x1e321a2c2330462 0x1cec36f86571b3e 0x11bc1a481bd048e) (w 0xe0a1bac213085e 0x36bc1d383b5876a 0x11d46d180d70e12 0x7bc2178ce306ea)) (q (w 0x6c297852d0d4e 0x195c2d4835286eb 0x91c39c86df0eea 0x14bc23781bd0492) (w 0xee400e8998837b 0x11d406b844f0466 0x14b42978375037a 0x6c2178ce30426))) (q (q (w 0x3a5a0dec1ef0d4e 0x1c2437f874105c6 0x8cc74d801d0376 0x35c22783b919be) (w 0x3bc0de89a7117e 0x6c2178ce30426 0x1ab200dc1ef0d4e 0x11340f7801b037a)) (q (w 0x2cfc18a401b885e 0x6f600d883281af 0x391a0f7ca9f08e1 0x57c4dd43758772) (w 0x13ae29488be89b3 0x27ba353c6230b75 0x18a432246ad8276 0xae436682030dbf))))) (q (q (q (q (w 0x17f42f18592917f 0x182e30581b09333 0x7224d3c12d01e9 0x27b42c941c989be) (w 0x13ae06a84ea9377 0x33a24f7c42f1b3d 0xa44f64b5581aa 0x284a014c5970b26)) (q (w 0x14a445e49ed8686 0x2024162883a99bf 0x33a6275883899c7 0x6f26a7c1dd0dc9) (w 0x30926d1c82104ce 0x59419e4145828a 0x38f629784709c63 0x394245fc415117d))) (q (q (w 0x80c53e4e478c56 0xcbc2ca4e4f8c4e 0x148453c4e518bfe 0x1f5c02b83869cef) (w 0x1f5e2b48c2507fa 0x1acc0d889e90d4d 0xb7c74e4c258cd6 0x39ee02880f69cf3)) (q (w 0xdba746c34308e1 0x3a5e1cd839f07d6 0x237274cc6110b79 0x7455d4e9d85ba) (w 0x196433285969d3f 0x15fe2bf844e9d5b 0x2ba612481d915d1 0x25d476e4eb19b6a)))) (q (q (q (w 0x1922759c4231c6e 0x35474e4eb78836 0x3b1e12f81bc9d73 0x1fb2608c4a71821) (w 0x3b460de8ecd84de 0xa7c76dc6d91045 0x368c7638ee5904a 0x3bae65e8c0a9d8f)) (q (w 0x20b2763cec71069 0x9bc3f84ef19bbe 0x6f41358ec69de7 0x35361a78d4c9d8f) (w 0x3a6277ac17313a9 0x742274e998686 0x2672782c2330ece 0x11340018f0789ba))) (q (q (w 0x562784cf05089e 0x3c2e11882330536 0x562783c0011e0d 0xdd42264de79bce) (w 0x1c147154375889e 0x11341938e589e1b 0xc3272cc42f089e 0xd0c1824f0f83f6)) (q (w 0x21ec2558a6a860b 0x18140d84f11913e 0x3b4a78ac6d51e27 0x19ac4cc4ed385ae) (w 0x300278bc67f17da 0x14c07d4f1980a6 0x1f1c3588d269e37 0x5411a47c797da)))))) (q (q (q (q (q (w 0x3c7e0dd87589e3b 0x97c42b4f2184ea 0x3c9612f88229e47 0xc5c4f284cf1d5d) (w 0xd02793c44f089a 0x6740d089991a3a 0x108c5448b9b072a 0x3b4475c8f249e53)) (q (w 0x3bca795c1bd1b46 0x394c42e4ef384be 0x12b2729cf2304be 0x214c2ad8edb051e) (w 0x394c12f869f10ba 0x156e34686790bd6 0x1b4a346cf250379 0x9bc4024e538576))) (q (q (w 0x24e649c82309db7 0x20dc3458dfd1579 0x1a347688b250a42 0x6f47638da31e56) (w 0x1a362538826837b 0x5da6d1c26b1049 0x24e44714dd99bb2 0x16e41a184749273)) (q (w 0x3b463358a749d8f 0x3c8e42a8d9f1099 0x2082795c28f0469 0x13141d7426384c6) (w 0x3cbe15f88209e5b 0xaec166862717d1 0x34262f28d08859b 0x113a798cb251045)))) (q (q (q (w 0x129c4264f338b02 0x18843234f3590a6 0x3ce6310863e9e6f 0x20ca79dc361001d) (w 0x2bec3204f3d9b46 0x2bee545861f19e2 0x5a619b81690b2d 0x192279fcd2f0679)) (q (w 0x2cfc19783af0822 0x2a427a0c5910d62 0x19fc4ff4f438c46 0x3d1613487ec93ff) (w 0x29d45be866b1e81 0x33ba7a0c5fd0cfe 0x18b42dd4cef8c5a 0x3d2648c88209e8f))) (q (q (w 0x17f40b28f3f0b21 0x3cfe33f85751332 0x3d2e3fa8f410ff9 0x3d364138f41105d) (w 0x2bea492c9250fd5 0xbb46774f4f8bb2 0x3d02677ca910586 0x108c7414f418bc2)) (q (w 0x1d9e10b87669d07 0x28f27a8cf41105d 0x3544114a3d899e 0x211457d88489ea7) (w 0x21347a788569eab 0x4a45754f4f90ba 0x24ac13d86d895d7 0x24ac2c089609eaf))))) (q (q (q (q (w 0x3b5c4108f598036 0x6c2e28f4d04c2 0x188c6c642619e7a 0x25842c082349eb7) (w 0x215a7aec01b1042 0x3d7e55688531eb6 0x1c4a7b0c25b10a9 0x10bc4b083170722)) (q (w 0x213474188529ec7 0x2c947b18f609ecb 0x3d9e36c88429ec7 0x39947b0825b1ec9) (w 0x3d7459f8f630a52 0x3d7615f82b5051e 0x3d562e385c51ea9 0x96c7aa86d91e9d))) (q (q (w 0x21027a7c01b0b8e 0x212440489ad1c9e 0x10bc7b386d9107a 0xafc1628a911e9e) (w 0x26b44514809851e 0x189c43f881f1d06 0x2cfc7b085fd0c82 0x10bc5488f4f1012)) (q (w 0xad4147801b0b8a 0x9847ae82bf058a 0x1902130cf451e7a 0x17f479f88099e86) (w 0x96c105885510ae 0x172c00d85c50892 0x39941b8801b0b9a 0x9861308f451e7a)))) (q (q (q (w 0x20925becb7d167d 0x1814183426184c2 0x6c44f48f46860f 0xcbc4d04e4f8d22) (w 0x3cde2088f369343 0x19ac3598b5d1e29 0x7143204f158da6 0x43c2664f3f8c0a)) (q (w 0x3d1e32f865b1e87 0xeba613c621184d 0x18a431f4f4f8822 0x189479686ee9eab) (w 0x18143018be912ae 0x1a54357891d0da6 0x3d760e186489e5b 0x3a627b0c12d1029))) (q (q (w 0x2fd43204f6382da 0x158479c8d4697eb 0x34bc68d45618d9a 0x29d433589d70b26) (w 0x275e2ef85fd0cf2 0xaea5fdc5d117f5 0x3bda697cbe90c5a 0x1acc3054f398e0a)) (q (w 0x1134783844e8c17 0x14643674f079e12 0x24b411746098c12 0x3c2609c88d0925b) (w 0x1b527b2c2151265 0x182e15d86d30c16 0x182a7b3c281059d 0x18b40c3460b8a22)))))))) (q (q (q (q (q (q (q (w 0x18b67428566830f 0x35ba56bc02515ad 0x15046aa4d6f8926 0x2cae34b8b2a9aab) (w 0x375a525c4911495 0x17847284dd78916 0x30d63438c349ca3 0x2662684c67b1a11)) (q (w 0x1a1c0b449998cfe 0x2d7634c8b5c82d3 0x1822613c5d9184d 0x1a546d646098cfe) (w 0x2e5634b8b949b5b 0x182a759c4a91d65 0x1a246a9460b8cfe 0x3a1e74388469aa7))) (q (q (w 0x3b9a10fc21f1dc5 0x3a0c61d4ee38cd2 0x27ce0b889f29877 0x34fa015cc350055) (w 0xcc7364c358b92 0x36ae1558daa9a7f 0x982736c5ed1e51 0xcbc1d74ee79e12)) (q (w 0x3da608c84529e53 0x3c927b5c5c50379 0x9bc3f6882d1dce 0x20dc3468bac9edb) (w 0x3db41308f6b0cf2 0x1b543598f128d1b 0x3db615d8f138da6 0x3dbe20886290c8d)))) (q (q (q (w 0x2e3636989511719 0x20827b8c33d0b29 0x3c9476682611d72 0x156a346c2670d1a) (w 0x156e13081bd0b92 0x21545a68d4717d5 0x1a7c25785490ab6 0x217434581bd0b8a)) (q (w 0x19e423484491072 0x97c077837104c2 0x19e41098938837b 0x1abc34586bb1d0e) (w 0x6f44f78ee7106e 0x3ea0dec68d1d9a 0x156e09a84af80ae 0x97c41c83711e4d))) (q (q (w 0x33043e34939885e 0x275c33c8c430ac2 0x211442186bb11e2 0x27bc674884116aa) (w 0x112449c823d1d72 0x9847b583710602 0x8c23e3cef30ac3 0x84c4eb88f1851e)) (q (w 0xdc422487ef0ffa 0x15843e3826f13de 0x6f6133868d037a 0x1586331866f04ad) (w 0x20ca346c66b0dad 0x3b0c36b41bd837a 0x18b23e3c4cf062e 0x14fc5f2462d9a22))))) (q (q (q (q (w 0x3c44316c62d1a8e 0x1faa43dc89f10f6 0xe6244fc1330272 0x4cc5f149399456) (w 0x2d56026839893df 0x146c0f384c50de1 0x17f42f087910c82 0xae43138c9917da)) (q (w 0x2eb228dc6af14ea 0x1f1c22647918cf2 0x6c2e2842f12c2 0x4e418247c7837a) (w 0x27c2182c529133e 0x27c637186e90606 0x267c1eb83df0aae 0x36f2621c42f0a52))) (q (q (w 0xdc47184dd09a2 0x267c621842f08e6 0x1ba2660c42f0a52 0x14a44cf8dd31ec6) (w 0x309e61383ae99d3 0x35c4371864f1e0d 0x14a44cf8c430b3e 0x18fa621c01b085e)) (q (w 0x29d421182b90c4e 0x146e2fe86af0a36 0x3a1e2908e8d198d 0x255a746c2dd19d1) (w 0x393a183ccf1060e 0x29e24dbcf01136e 0x20dc357861f1d0e 0x6f400d85c5085e)))) (q (q (q (w 0x2e041c88cda9c9f 0x29e429084710686 0x19ac32e883719e2 0x2e062178e4f0cca) (w 0x393e45585c71161 0x3a1e42185c71089 0x20bc5e7cbcf0035 0x2272761c1bd1702)) (q (w 0x300470849219242 0xc9c72b8cc308e2 0x258422683170772 0x171434e842f0892) (w 0x1ba2708c01b0b9a 0x19cc308825705aa 0xd0c06585bf0b7a 0x14a434c899f08e6))) (q (q (w 0x214a72bc89b0b7f 0x17342ce8cc11eb2 0x3a344204ee78036 0x3a3442a4f079072) (w 0x10bc7838ee71136 0x20b2773c01b0b8a 0x6c2e6859d1982 0x3b9c0c188211cae)) (q (w 0x3b0c00d85c5085e 0x2992660c1bd04c2 0xc5c238844b0a42 0x12a471b8edd0686) (w 0x10bc2118e110fda 0x299600d8aab0a92 0x6f41308ec30d76 0x33064178cc10b3a)))))) (q (q (q (q (q (w 0x229444d85cb1885 0x33047438bcf0036 0x6f41308ec30036 0x1aec2e38a64979f) (w 0x20bc0de82610036 0x2a82532cec3179e 0x19fc5fd8d85031e 0x271c3244aa18bfa)) (q (w 0x3be24e3c30f03f2 0xa3c18b823502a2 0x19fc21787c7089e 0x167c23847c78bfa) (w 0x20843e38a64979f 0x22c416688188f8f 0x310e2908f3094cb 0x133c2708941100d))) (q (q (w 0x171c3ff49418d5e 0x25044714cc18ffa 0x6c5c08e4f1242 0x1f1a4a0c7c7037a) (w 0xc143f84b8184b2 0x2584746831713ca 0x10bc22484690962 0x99400d85c50d3a)) (q (w 0x399413287fa860b 0x25043e3830510a6 0xc165c081bd04c2 0x155c69f83d71cb1) (w 0x33c26e80fb133e 0x4e44b080f50aaa 0x205a258c529085e 0x168c4184e118b8e)))) (q (q (q (w 0x360416e8dd3133e 0xc1449085291702 0x98400d842f1282 0x388c77c4261837a) (w 0x9863e3826102c6 0x1a0c15c8ad50361 0x17342e38878860b 0x21dc2e588a49283)) (q (w 0x80c7ad4ad59282 0x366c4f68f5e9caf 0x17140d782030c46 0x152400d83050b3a) (w 0x113426782c91702 0x9843e381bd085e 0xc1472b87f493db 0xb244f687fd0b9a))) (q (q (w 0x6c217844d099e 0x27b60de82610f8e 0x36026cdc06d0299 0x27b46608b811cca) (w 0x1f1c13281bd0036 0x29d445f83ae93db 0x266427e850d0cd6 0x9844f681631e2e)) (q (w 0x197436942618f8e 0xa4411847c78cd6 0x2666251869e917f 0x187c4ab8f3f1e59) (w 0x85c11949ed99e2 0x395e06780f49703 0x1eba72cc0d301e9 0x3a3673f823502ae))))) (q (q (q (q (w 0x1de467284bd08e1 0x34c2394ce58eea 0x3b0e3bc8ce5097a 0x3b9e05a8441128d) (w 0x12b2783c5171865 0x188c3234cef99de 0x281c013845e9e23 0x9844144f278676)) (q (w 0x1abc3e688e09e5b 0x10d44cf47cd8d02 0xffc1bc8c0311c3 0x84412b4c0380aa) (w 0x15d42e989889e7f 0x3d660f381b08ba7 0x340e0c186991a05 0x145c40a89b1103d))) (q (q (w 0x3d7e78a8f5b899e 0x3dae1838699053a 0x212478a81391479 0xc2a420c6991082) (w 0x28f609689a71bca 0x3dac11882111ebe 0xc1c0c186991082 0x145c50685549083)) (q (w 0x21bc78a8529099e 0x3cb434c884110ca 0x7e45de4841860e 0x20b25dec30f01f6) (w 0x8d40a88bbd0272 0x263c2df4de58306 0x3c5641d886510de 0xa3c78a8de51041)))) (q (q (q (w 0x21060c183071082 0x28f25decdf51779 0x281a51cc29d1472 0x285a503c57502ca) (w 0xb5430885bd119e 0x16fc32688c30dc6 0x20a22dfc6990a52 0x9844208a178d02)) (q (w 0x142428888109083 0x16ec0f982fc947b 0x1b4c3e386b30ac2 0x379651e81830d32) (w 0x3d40658bbd051e 0x1a640c18a3904c2 0x159c1c68568977b 0x12423b8d030a42))) (q (q (w 0x1f1c06587c10686 0x98451e84691bca 0x15a431c85bc9bcb 0x1342908343034a) (w 0x195407b88d908ea 0x3a346db882e88eb 0xbf41848af103e6 0x95c16a8281106e)) (q (w 0x54423a80cb01a6 0x8c411a82110c9e 0x28e451e8de5051e 0x4a413086990306) (w 0x72c69742fd977a 0x12b435786cf100e 0x98451c8a3d05fa 0x209441081830d32))))))) (q (q (q (q (q (q (w 0xbf61308a171082 0x3a3223acef71d19 0x2d8a31cc2df0606 0x1aa426148418526) (w 0x1d1250bc52d086a 0x24fa5b1c297054e 0x24fe0ab823f0646 0xbf25dec3c1067d)) (q (w 0x162217ec25b0bb6 0xbf44114589802e 0x41e38f810685fb 0x16fa17ec2fd0fd9) (w 0x37522dfc1830bb6 0x3546b986111b86 0xe7a697c0d51c6a 0x9d47144425884a))) (q (q (w 0x1b640ec8e270376 0x24ac6da82491a82 0x24526a0c0d50426 0x35ce4e18cbf1ec6) (w 0xbf42ce8d411041 0x35460f882c85fb 0x8d40da830e9b87 0x3546b94de58536)) (q (w 0xbf43f64d738a52 0x14a44618ce885fb 0x92401c847699d3 0x2f7c4d44df581b2) (w 0x145c7294bdf9d3a 0x38b44064e278d02 0x394e19c83ae9c6b 0xe1278ac1390615)))) (q (q (q (w 0x4341d74f5f8766 0x3dae16689509ec7 0x14b47b9c43508e5 0x1d0439b8bde9eeb) (w 0x372e21b8dca97bf 0x35ec2ab8acb1641 0x5b474c899e9643 0x14a44c188c30dd2)) (q (w 0x8945114f7785ba 0x158412b86d30d9e 0x283c3508cf28ac3 0x31944114a238dce) (w 0x1d945f84cf3900e 0x24a47bcc56d1a22 0xbf2494c4a10a12 0xa745f14f7b84ba))) (q (q (w 0x208c4818807106e 0x24a40a081291ef6 0x240e410882d05fa 0x3cb27bec33f1969) (w 0x19fc5fd49039206 0x28f468883ae9eff 0x28f6147829d14f6 0x30da53dc0b308c1)) (q (w 0x17f419985e11956 0x10fc22e4cab8d02 0x30727c0c6810a02 0x19027c1c23d1ea6) (w 0x17f42f185130c4a 0x3e0c4034f8597d6 0x12b27c1c7ed17fe 0x9a47c14f878a02))))) (q (q (q (q (w 0x34347c34f83904a 0x2b4441186950a8a 0x1b6c2a4868108d2 0x11c27c1c8251f06) (w 0x326c1d74f878ca2 0x1f5420388269f13 0x3dbe2f68f6e9f17 0x3432043c041010d)) (q (w 0x19da686c2c305da 0x1f342bb82cf0506 0x1514280843f17d6 0xa0e357868119e2) (w 0x3e3630281c50c89 0x189c3698e270505 0x1a042a28a1f0a02 0xfb47c642838d5e))) (q (q (w 0x20e041809487db 0x267a2a2c1ab13f5 0x1ac472949fb8caa 0x24a2389cbed0e26) (w 0x34547bc4e278292 0x1b7a7bcc5090626 0xad615a8a91167e 0x1a545f483ed132d)) (q (w 0x14e453c43ed8c4a 0x2fa609480f48dbf 0x2527c6c5091a2a 0x2a447894ad795ae) (w 0x36d457580f49e27 0x328c0d84aeb81aa 0x19ac35984d91e02 0x2a427c7c5e30bfa)))) (q (q (q (w 0x30b2651c20b1946 0x23c43694c2d85e6 0x202c7518b8c9f23 0x3a8e4d78c08971b) (w 0x119e3b289af08cd 0x3a8c7c9c28f0db1 0x3a8e3f684a10eca 0x3b7419687cb106d)) (q (w 0x3a127cac5091a92 0x35247ca88051752 0x321a751c5091d46 0xebc167843f050a) (w 0x5045d484ad0f9a 0x1a043f788491252 0xeba751cea30a12 0x107c2b14f959752))) (q (q (w 0x1d947ca83af0a8e 0x2af27cac5090942 0x1a544ab83af0a72 0x20143f88ba90f9a) (w 0x97442e4f978a12 0x352476e832d0f96 0x11a47518f971f2a 0x37f43784ea38a12)) (q (w 0x321c14281b10c4e 0xebc6fec43f0a72 0xb3c08f87d69f2b 0x321c53c8285153e) (w 0x20f41d7843f0a72 0x12b43e68f95156a 0x142434086af1752 0xb3c16688228faf)))))) (q (q (q (q (q (w 0x12b421f8c87050a 0xebc28487cd0d02 0x3572167c8371752 0x321c088800b016e) (w 0x1a045d483af087e 0xb2418281af0056 0x2fc2334d5d8a12 0x2172233c5090942)) (q (w 0x201409688d104b2 0x3574437881f08ce 0x189c41b44678056 0xc1410184671b1a) (w 0x1efa233c5090592 0x33dc2324d5d8e6e 0x3d9c1fd812106da 0x1bc47268cdb03e2))) (q (q (w 0x1f3429f86670d22 0x1abc2568b4d0c4a 0x10541d485090d02 0xdb2232c469106e) (w 0x5340f883fb010e 0xea429f86f11c9a 0xc143148415075a 0x130455240878592)) (q (w 0x1efc3a98c011c82 0xc6c30e87bd0f8a 0x161469a88f30646 0x201445885710692) (w 0x176c04388ab10fe 0x191432385f10b8a 0xc140e882030c52 0xb2420a83d508d2)))) (q (q (q (w 0x1424232802b04ca 0x250c15d814c810f 0x363471b8203041a 0x34546a483f707e2) (w 0x21e2848681010e 0x14243408c191ef9 0xc8e7c787128637 0x3442232c4a515b9)) (q (w 0x30b24a1c4a10292 0xb5477e462f8c5e 0x2a9606a8dd514aa 0x31a56ec49d1819) (w 0x1a047c84c0d814e 0x180c336831a985b 0x1a047bc8c090da6 0x19b465a4cf78a12))) (q (q (w 0x3bf63318900996b 0x3024369858d1969 0x1b4c77e85090d02 0x163624f85090d02) (w 0x391a65ac52108ed 0xb241824e478a7e 0x35465a8aa49dfb 0x32d60a48eb2954b)) (q (w 0x23f2759c2e10e89 0x155418584cf051e 0x148416a88070266 0x208453c8cf10056) (w 0x230a47ec6af1062 0x298446588b90486 0x3df67c585569ef3 0x19547c5cda502e9))))) (q (q (q (q (w 0x206409787fe9f1f 0x3e56097880a9f23 0x3e5e20084e50ab1 0x1727ccc133100d) (w 0x3e6e23081010882 0xe9c57e80530e11 0x2b2c07d8e571cb2 0x395e29485571af6)) (q (w 0x39662528db11f35 0x16ac0ee83df191d 0x1ba45078245133e 0x339c16e80d91186) (w 0x176479b4c8f8a52 0x1fac09887d099cf 0x333e6678ce29e6f 0x1172671c42d1af9))) (q (q (w 0x30da6bec333094a 0x4c08d4f9b894a 0x3c6c591401381f6 0x28943c587051172) (w 0x1aa409c829b1dee 0x11cc067896305be 0x1d5427b411b886a 0x11846718e5889ef)) (q (w 0x345c2ab4755894a 0x29062528a4099c7 0x338a5b9cec316e5 0x186c3714d178a52) (w 0x396632688c30c37 0x11c423980371b79 0x3c6e05d845e9b7b 0x3e763bc87c31cb1)))) (q (q (q (w 0x3c6a3aac0bb0ea9 0x207c19984a50a2e 0x3ba423b4f1b90fe 0x3e7e45c83490ca2) (w 0x3e8629184d50aa9 0x24e61a1846f1271 0x194421a8d011a79 0x3e8e53088b902e2)) (q (w 0x133c32386231e25 0x3e962ab855507fa 0x1b627d3c3011f05 0x10041d34fa98232) (w 0x208c2df88309f57 0x1abc7c986d28b7f 0x15542678681106e 0x209447e88369f5b))) (q (q (w 0x9a41ff8fa31f5a 0x21ba47ec5571af6 0x290443f4fa39f06 0x1b4c33686af103e) (w 0x3e8c36c828f053a 0x29062aa84cf0d02 0x29047d6c2651041 0x3a3247ec26911fa)) (q (w 0x3db436981d1051e 0x20bc09988070a2e 0x23f43578681104a 0x20dc1098df504d2) (w 0x4cc01588069483 0x23f413488251042 0x1aa4523402b9482 0x23f613086bb09ee)))))))))) (q (q (q (q (q (q (w 0xa6c37481dd17bd 0x2c9c36c89a905ba 0x291e21a8f9c9483 0x77445c8da11611) (w 0x374c37488c301b2 0x9a441282dd132a 0x323c41240d98056 0xae134802b01b2)) (q (w 0x232c01a84371d11 0x36653088b91f3e 0x21bc425830710d2 0xc1e015826901de) (w 0x10d439a87931a25 0xa0a3c9c8b91f3e 0x265641b88230d2a 0x11a414e830b05aa))) (q (q (w 0x2c261158a618a92 0xb546788a6510ad 0x1abc369828f0616 0x1aec5848793106e) (w 0xac134868104c2 0x15542678557060e 0xbdc28b8f6c94cb 0x1a044118995100e)) (q (w 0x4cc4cac83705ef 0x11a41158a651613 0xc1c01582690a92 0x1df2183c02b1296) (w 0x193421a87371c0e 0x16fa532c8b91f3e 0xac077830701b2 0xac530890a81b3)))) (q (q (q (w 0x11a44ca822b04d2 0x8ac134802b0a92 0x1524234822b1612 0x252c134802b1216) (w 0x7540fe43078056 0x2b2c14e87cf0616 0x3bdc5e68b2283fb 0x1c6c383873d0f12)) (q (w 0x169451245bf8e32 0x36c0508de50cae 0x11c416f80370b7e 0x1aa44b18d7108e6) (w 0x2c9c0fe84f7086a 0x155c67180ef104a 0x1aec4a58d7b0aaa 0x364015826904c2))) (q (q (w 0x1d5440340db860e 0x201c28b81fd904e 0x36c094890d0266 0xae340802b01b2) (w 0x1b6451182e316c5 0x1de463b88f51076 0x1aec2f185fd04ca 0xff46bd857904c2)) (q (w 0x1354267855707fe 0xac34080d98aaa 0x994632882081b7 0xff432440db81b6) (w 0x20ec1068fa90aa6 0x17f413282690fb6 0x4c4099802b0bc6 0x20da06dc0db0263))))) (q (q (q (q (w 0x36c1348beb11fa 0x155c1ff802b1af6 0x2902183c555099e 0x189463044d59ef2) (w 0x144c5a7881f082e 0x178c35d8ebd0a2e 0x33a446181ee8b7f 0x4ec2df82dd09aa)) (q (w 0xac2f18265124e 0x364418380db06e2 0x241c1998cb281b7 0x178c2fe8c7710be) (w 0x1bc2f3839e83df 0x7ba183c333094a 0x155c1fe80db04c2 0x323c43f44d58056))) (q (q (w 0xc1c26a85bf97d6 0x155c2aa83fd099e 0x4c609880db0056 0xc1c13085bf03dd) (w 0x15541fe84cf09ab 0x8347c245bf8aae 0x323c78d8beb169e 0x1aec13488250276)) (q (w 0xac06d81310b7e 0x203c1fe83068263 0x16fe26785170aa6 0x10747c08413075d) (w 0x1f4c19984a5060e 0xc1c4134413901e 0xac06d855707fa 0x4cc2df81fc8e37)))) (q (q (q (w 0x4c438d8129121a 0xae340802b01b6 0xff41f78dcd0e25 0x178c1058c770c82) (w 0x384c68040db8bfa 0x28bc61a857102e2 0x20bc3578a791062 0x14a429084691ac2)) (q (w 0x4c601585230a4e 0x28bc3a981dd1791 0x16fe7cb81fd986a 0x29d4267828f138d) (w 0x1c6e2fe86af17d6 0x178c06d88251ac2 0x36e098802b08d2 0x148423481791ac1))) (q (q (w 0x16fc41841318056 0x1524234882f132a 0x148411586af14f2 0xac29185270a52) (w 0x4c606d81310602 0x3b022dfcb5f1041 0xac29080db0262 0x4c601584691ac2)) (q (w 0x5e43aac5e30e35 0x4c406d802b0a42 0x7f206dc02b1abe 0x29e441883491c4a) (w 0x14a4290882f0d5e 0x36c2a785230a4e 0x145c5f541318056 0x249c099880702f3)))))) (q (q (q (q (w 0x170a06dc13101b6 0x36c6af41318cd6 0x19c44d040db8056 0x170e3578c2c8a9f) (w 0x1e261098559099e 0x201c2c28aff0f9d 0xe7c28b8571062e 0x29e42f685c31062)) (q (w 0x148c29385210d76 0x209c03784a50d5e 0x1e241fe80db0056 0x1d541098f83105e) (w 0x2147b645c39f06 0x19404c85171dce 0x1294037820d084e 0x1a044138cd5100e))) (q (q (w 0x36c032c1330252 0x35847d68f830b86 0xc2a015c02b08d2 0xac6c84085853a) (w 0x36e1a48aa48057 0x3c242e1c02b0fd9 0x16ac6a047899f06 0x1f6c48a88368fb7)) (q (w 0x5da3edc0d508ee 0xf7c2d58e591aba 0xe42398837122a 0x32fc0ec80d508ee) (w 0x170c06a878919b2 0xe623c4c7891abe 0x2e3247ac5e70666 0x3c4c105884d1ede)))) (q (q (w 0x212c6718a651cae 0x15542678d7b10ba 0x1e242e18f831cde 0x96c434490b8d02) (w 0xbf43c4890d90ae 0x208a485c90b0056 0xb54141494b8f12 0x11a4256828f1e2a)) (q (w 0x170c18085490d02 0x23bc3c942838d2a 0x14c6a647939172 0xd347d080fb15fa) (w 0x1173 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3173083187703512612868),(9,2213753419977885687813),(13,66527433515093),(20,604184865318429938479321612437),(21,9335011852137282674775),(46,905307647540011140),(48,7674552683927042113669),(50,76472417092704769703157793),(57,88859885128368867582066694),(58,85768416796697),(65,4219246330294658328979492876386436),(66,292768064196575261),(67,626466576952114666664182661207),(73,936836693692129422),(79,1270064574820999191),(84,108312298430598),(85,98416291004548),(98,117110136283270),(107,869299194305134752),(108,2821376421256493491545964770740196068611588125),(109,77072858387118536748621849),(116,7969961829224622252167),(130,59929558425677),(131,1769964135472398363),(134,9224371956933029240979),(139,83567179104280),(141,1416229365285334758784086169777373726223048710),(152,9261373541367915528358),(162,1013431976714281105),(165,8302025743848535761041),(179,9003056068993060610221),(180,8560320698774204096645),(181,574473093641755076055148855428),(186,2140065532221906542598),(188,1148557008570065053),(195,9408884439714383716527),(197,74357498236005667501957255),(203,9371648620262064889941),(212,220455974060076),(214,139650863194285),(222,139096274690133),(227,1067459227310989472),(228,38388006895679902000422967),(237,30239925592079),(239,8117540287063462060180),(247,626466878740825164860248096832),(254,311992023466418580665611681865),(270,15089697890763104739346),(271,9408979010356273127603),(287,55528894382085),(295,126456656355462),(304,16979255381),(305,16711688244),(317,1315106070867517444),(318,1324114369768120326),(321,42374274360031916659206944751916605505),(325,1148553159809392795),(342,19345063877848428137775132),(344,37478951172067865758367772),(345,106115557081245),(346,9335115465172194959549),(348,139100905971886),(349,139100905914525),(356,139102986346669),(358,1148557005885464733),(359,626465669814996564478738284598),(360,1135012671898681500),(361,140202699579488),(372,4648863265240792809516),(373,106115691372716),(374,140200686117036),(375,74357239914028594649227462),(379,42374274369935740311803620009892560924),(381,139650863194294),(382,1139537711398584407),(383,1035950524204638342),(386,1139531664151920812),(387,1031441426616492185),(397,626466576952128180762808254664),(401,1139548709803753685),(418,1315106070330753028),(442,37480242588286357860892700),(453,604181237950603220591673122964),(456,14831755346),(464,12839492374438441771036),(467,224306412503116),(474,3837341644433029382212),(496,38387453479846891496267846),(500,161084493905996),(502,1148557007093473463),(514,563003284902903825),(521,626466878740590977678819164176),(530,70125999545369695016329352),(541,15052948535398095282194),(559,990910679573102740),(562,9335011883480142913689),(563,5132014198391723344809388424544343),(570,14905424110857367175174),(576,999917878962077846),(579,1013428127551529110),(597,977347096280104984),(598,1148557009576755388),(599,40134322102289),(600,4685909891720541642777),(607,569520428118585573870157725889),(618,42041480583255200973106420899392323639),(620,1139538264443338925),(629,4685909891720541560857),(635,37480131907821365579317276),(649,139103053717710),(653,77078356097894928780697781),(666,4649007398023202455628),(674,105565935550637),(679,76473561146694287354339529),(685,40136536694801),(688,344406634034312806131769974060046991196310),(697,222108194734179),(701,1482816),(702,37782953708079925550268453),(703,454917993894920229),(708,3837377684772436910085),(710,9335174023513430991036),(714,1062977070777794724),(716,9335115476717939490980),(717,1747451633954234372),(734,1071984270166769830),(735,1148557008100057140),(736,563007134804615245),(737,9335011825198777950232),(745,1040457422299799716),(747,136905574113496),(762,563017030409134125),(765,110016824845891427021455428),(772,1139548160047816861),(773,1139536614907035805),(781,110621398517228527652814911),(790,77078356066362584026652832),(791,1148541613930717359),(796,38387121307835979578744838),(816,572008835561537558),(838,9335151509363719110844),(851,9076843046387410395302),(854,436899746289295377),(862,68726724984883),(874,139104060407996),(876,4026982453),(878,4685972948162437439538),(879,1148555359436939483),(888,140203706269886),(889,136904768676053),(891,213856219611140),(892,14351814601070975533060),(893,216055242866692),(894,8117450181530373357592),(895,218254266122244),(896,50583239565348),(897,213858904293420),(898,222652312633348),(899,3318039),(900,224851335888900),(901,486445941139333188),(904,3318025),(905,1139536614571811022),(906,9408965512753544028359),(907,3186967),(909,77078356097894921062064160),(910,139104060145843),(911,3219739),(913,3318043),(914,3350811),(915,3318049),(916,77078245480481431196590214),(918,3252517),(920,3350821),(921,3186983),(923,3252519),(925,3350823),(926,216057927548972),(927,14905230450026009223186),(928,217707194990636),(929,213861052039244),(930,222105241501740),(931,224854020571180),(934,180754056774254426252648775689),(936,27203708975705167923347472),(937,216060075294796),(938,9408979014198187532320),(940,37479061866046405432672284),(941,77078356043826441867206806),(943,9408947493957323702462),(945,3350847),(946,1139531116745236680),(947,247613700556333182251805229060),(948,3219781),(949,3252549),(950,3763586205431351590988),(951,3318085),(953,3252551),(954,3318087),(956,222657145061452),(957,14942268070955837972498),(958,217709342736460),(959,14647120165776485146642),(960,14757823148216879308818),(961,218259904036963),(964,9335011825198777950263),(965,3318097),(966,224307217989731),(967,216060880781411),(968,1148557009912398040),(969,1382787776889254967692694960472442377022652469),(970,138544975421525),(971,3252585),(973,1139534414273028249),(974,3318109),(978,3318111),(979,6644211748),(980,1148541615004664012),(981,959377234770149510),(982,1134992872366907445),(983,2213848004917117108228),(985,1031448024021803144),(992,1044962122311188663),(995,139103456428220),(996,1071984270032773325),(997,140202833862860),(998,1148557007966085293),(999,292763116058705949),(1003,23295503699603786872639298054667030339085310287897),(1005,76770257925258217697632281),(1028,76473265998790206305050800),(1055,117658012532788),(1056,1819489987679600669),(1085,5172640921552424890714416912859160),(1103,702645111263600673),(1116,140212453825645743828176079008175092867090),(1117,463924093772251215),(1118,69827377741886),(1119,35738087759922),(1120,68726255427661),(1121,69825297276990),(1122,8523332621290513662088),(1123,110511187443849),(1124,9408812373322977894598),(1125,463922444504735766),(1126,3689546993467687747588),(1127,1071984270166614182),(1128,47832447057945),(1129,140203706269907),(1130,972891882211819656),(1131,67624126308374),(1132,51682885394454),(1133,959353042293014660),(1134,34088551882774),(1135,1148557009912430812),(1136,572010485097619526),(1137,6174728277),(1138,9408839395470833500310),(1139,9002857884217955745929),(1140,73752444949314405024301189),(1141,7969952822025367494789),(1142,35737685082141),(1143,45634095063069),(1144,12684009522),(1145,495453140528439366),(1146,8449568166842304348296),(1147,192970331111500),(1148,106113677393944),(1149,1013431976714764489),(1150,42040729903807048768038083527208001564),(1151,1148557007965921461),(1152,1121531562716569813),(1153,9372085527155850346583),(1154,138544975372373),(1155,8006751703236677795904),(1156,9003074083391570256068),(1157,5131977046586107431582252791234592),(1158,126450682822710),(1159,4295409688),(1160,1040449724912705683),(1161,106113073610776),(1162,572017632124526614),(1163,968384434159108228),(1164,12147228696),(1165,73752777004220180550230217),(1166,1148557009576886460),(1167,572024229194113079),(1168,8486529217774857560160),(1169,32989040255012),(1170,85766202163224),(1171,1253440),(1172,1139534415078359193),(1173,3691421732),(1174,787363113913812902760973451300),(1175,139103590645948),(1176,139104663568468),(1177,3320765255823988736044),(1178,140203773083820),(1179,74357940935342691024781490),(1180,4706034071859284243751928628248601),(1181,9003024538847128756372),(1182,572008835561603134),(1183,468429891483115525),(1184,1035937873579024485),(1185,8302025742199201210521),(1186,105007722922016),(1187,9335025395928627650708),(1188,121510330744989),(1189,9335011868080201277527),(1190,139102986592444),(1191,139102986543292),(1192,139101979771037),(1193,7969952819276588228755),(1194,14905541237436853002284),(1195,140200551833772),(1196,69219120699707186621096084),(1197,9297843613625530097688),(1198,7895931627206777421888),(1199,88520954478620),(1200,5839167556),(1201,69825498669118),(1202,1139541563179573456),(1203,1139534415481462938),(1204,9335065933273479381197),(1205,139103053660317),(1206,5704810547),(1207,1148557008301629628),(1208,1144045712428294318),(1209,1071984268623323333),(1210,8302007725051375820960),(1211,563017030140600349),(1212,7969952819276588228756),(1213,117108257235078),(1214,8560262138234816569353),(1215,69827377725500),(1216,571992890495336480),(1217,571992890495352870),(1218,86321931657350),(1219,572025878327337013),(1220,8560320698775009566884),(1221,74357940935341590908985522),(1222,8560262144832491298952),(1223,5570527285),(1224,201766424133708),(1225,4095636601008770613294),(1227,1148557009711120606),(1228,9187586568371679437001),(1229,110621398467688930677891135),(1230,30226466255621554296102916),(1231,572010484829143110),(1233,34088551882790),(1234,75566866777478066511241399),(1235,35736074264598),(1236,571992890495377446),(1237,76473634987712128990462130),(1238,53332018872349),(1239,139104127500494),(1240,4685909894469454929945),(1241,8412616123095850721344),(1242,105007051874342),(1243,631421359682140716609048207546),(1244,130857454665901),(1245,4949482416688578056022604863799428),(1246,9298230997419579539660),(1247,140204578291884),(1248,562985691106377760),(1249,4685909891719534927897),(1250,83015275585544),(1252,69827377856604),(1253,130300517498972),(1254,604184865318429912086009036892),(1255,68723839262773),(1256,68725651284021),(1257,4686035998007666155573),(1258,2140029502323630850052),(1259,9335174023512558469308),(1260,55531511914569),(1261,604184865318429912086008791125),(1262,3837377677628094857224),(1263,74357940935341591244529842),(1264,201764276387884),(1265,10133700633),(1266,8412616117598292582454),(1267,563017029805252677),(1268,127006076666023),(1269,105011884277870),(1270,9408979022453585797303),(1271,4685909879624235933725),(1272,4685968442362645880865),(1273,468430989786751023),(1274,68726725247061),(1275,554002134774620228),(1276,68725651431484),(1277,572010484829044787),(1278,53332018757661),(1279,1139538264443338916),(1280,1071986469257322701),(1281,46733808017444),(1282,71333560125763489279221905),(1283,1044962122512638085),(1284,125350500278345),(1285,8412616117598762475574),(1286,864776896871931929),(1287,69825297104947),(1288,436900846605959197),(1289,391858252256043033),(1290,68725987008597),(1291,572007736318550042),(1292,391859901523484697),(1293,247715573369208839),(1294,9224227824150620070042),(1295,1148557009711120574),(1296,6715317457704702353462),(1299,40134322102277),(1300,30240126844950),(1301,75318694191126),(1302,117112149426308),(1304,47833453846550),(1305,62870636653085369849487502),(1306,68725651243059),(1307,68725651243061),(1308,74355690162263947768733721),(1309,8449599696438547423365),(1310,5132006768635977921441615959269429),(1311,4575283472122610548773),(1312,38387158331941711136612405),(1313,68723033915421),(1314,1143983031003390005),(1315,38387158331941712344760396),(1316,4095636594410358423596),(1317,999917329071923353),(1318,7084252354570109820981),(1319,9002984003701568995476),(1320,68725315903517),(1321,130857454641328),(1322,4058752127208035762198),(1323,68725181661213),(1324,9076811514592278274246),(1325,972895730301067411),(1326,118209782145156),(1327,38387490413869084560539692),(1329,8560302678878136598664),(1331,1040457422434017446),(1332,8302025743848334500000),(1333,9335065929974206242976),(1334,1013428677844263072),(1335,468430991934283783),(1336,896273507364388902),(1337,9076811516241478590614),(1338,139105000005820),(1339,463918595878494230),(1340,140204511650014),(1341,73752592536779443454288019),(1342,1071982620496699568),(1343,8302021240249378193558),(1344,1148557009576632508),(1345,495453140528439334),(1346,9408852906269715611798),(1347,544992186539229222),(1348,1013428676904665224),(1349,140203236270257),(1350,8523409190730717003911),(1351,1139534415213011092),(1352,139101174472878),(1353,9076870068535266418886),(1354,69827377872958),(1355,1148553159809417388),(1356,9298194926832661831741),(1357,9298059818841827450941),(1358,2109620692289712716710386317246500),(1359,8486403092793753395252),(1360,140204712976613),(1361,77078356160941473930887350),(1362,77072858387118536547295257),(1363,9371972920119112179817),(1364,109959283810405),(1365,125357748330601),(1366,8412616117600708796470),(1367,810733703222796349),(1368,1013431976714764495),(1369,1148541614803321039),(1370,8412616116501197168692),(1371,140203236565175),(1372,3136320334185749331972),(1373,46733808074805),(1374,1148557009710989502),(1375,1787959290313760772),(1376,30238717452307),(1377,442420),(1378,34088551653395),(1379,10805764121),(1380,53332421550148),(1381,572010485097168925),(1382,572010485097603104),(1383,1148557008100319422),(1384,106115690905654),(1385,45633893752854),(1386,1035953272043544681),(1387,515042602433362833698198765704),(1388,9408812373322977894601),(1389,1139532216055480524),(1390,8302034753247149416649),(1391,69822679752751),(1392,3837377677628564643848),(1393,106113677893648),(1394,563003285440167968),(1395,4648867771589467684908),(1396,311980235037594166445973274646),(1397,58337607564858939335417881),(1398,8117535783463566090397),(1399,68725651243067),(1400,69827176046639),(1401,69825296998447),(1402,1148557006153965749),(1403,8707800048278948495422),(1404,3542180230654153293840),(1405,1148557008771539137),(1406,3320778767723590647824),(1408,167679415926828),(1409,1040453574143418569),(1410,981902929958609095),(1411,9076798001594171465878),(1413,30239858483222),(1414,563000535318634528),(1415,68725651284027),(1416,68725181653069),(1417,468430992672219143),(1418,468430992873758767),(1419,3726656680789526233092),(1420,3837386691975651647561),(1421,3837386691975785865248),(1422,1148545463832150192),(1423,486445941273698372),(1424,119688342051743856322674717),(1426,423386199433338905),(1427,69825297129531),(1428,3837377684776262672452),(1429,1071983720276877513),(1430,1148544913740849353),(1431,468430992873545735),(1432,8560194582591139094664),(1433,572024229395554336),(1434,572025876515348512),(1435,108312969494662),(1436,3837359656632179695633),(1437,1148555359436914878),(1438,1040449725718405270),(1439,12953534641),(1440,8117535783463230546077),(1441,105559626096665),(1442,572024229395554366),(1443,490947890895298597),(1444,69826370846779),(1445,5111771402567281864138860839272596),(1446,1148557009711014095),(1448,8486529173794392449040),(1449,4021840617514677665836),(1450,8560226109437932765193),(1451,32946549363266367393218604),(1452,9408947490108965724326),(1453,571992890025566240),(1454,1044962122311065775),(1456,9076798001594171441302),(1458,3173159765939943784452),(1459,314465183056012789434441646124),(1460,68725584339012),(1461,76473561164703735578198173),(1462,1148553159809441964),(1463,3837377671030823256069),(1464,468430992873914404),(1465,151102320476619721342807250302579224461337),(1466,4990022472863264961743147158880390),(1467,70126220906306276918108296),(1468,14631444681),(1469,604183655912936430039030988932),(1470,1139536612759666865),(1471,572025878461554743),(1472,3557064723),(1473,1824027674583752780),(1474,1783495277937418316),(1475,436900846203641888),(1476,70126220825214540153864254),(1477,436895898267099168),(1479,563003286044188704),(1480,563003286043754525),(1481,9076798001593969074199),(1482,70126220933327874010955926),(1483,9297978721614351212598),(1484,968391031363379333),(1485,8560262142083443769477),(1486,574473094970082798742581878982),(1487,73752444949314404689027219),(1488,65289669010057028514799751),(1489,69827377872990),(1490,9408974512256620175567),(1491,1148555360443285679),(1492,140204712829133),(1493,14631403599),(1494,1148554810553598168),(1495,3837359659931050475552),(1496,31435871794158843363450912),(1497,4612154448320548937801),(1498,549493036985049138),(1499,1067478469435760772),(1500,12027664488512367419431),(1501,32946918275626545650696196),(1502,1026935627428962436),(1503,574473698178451860763951825030),(1504,463906499438460975),(1505,463901001544548359),(1506,2089231806845254059076751080964100),(1507,468430992672694351),(1509,9408902454662783434928),(1511,4095650118955552137298),(1512,1148538315999994054),(1513,55531511914501),(1514,563017030878896181),(1515,123709890928846),(1516,122608969900183),(1517,4021840609816753848364),(1518,436900845800595473),(1520,436900846606229533),(1521,571992890830938144),(1522,8302034751047723458720),(1523,1035945575395221638),(1524,10804731926),(1525,140204712960220),(1526,139105000005852),(1527,139103590645979),(1528,123709689569486),(1529,1044961021591658672),(1530,71939646349011352927617092),(1531,139102986404013),(1532,9003002020299101733012),(1533,1099008066954502308),(1534,9076770979996407218326),(1535,1148557007496159389),(1536,1842020078028251140),(1537,2576106208444350366860598569017353),(1538,1031445275377049801),(1539,8449622216635707965641),(1540,1139540463198052540),(1541,1062977070509400240),(1542,6641530511650326749316),(1543,1013430876867518665),(1544,1121520017173192864),(1545,1013431976379097248),(1546,6376087637),(1547,75566940623003906559590578),(1548,9003002018649834406021),(1549,8302034753247350628505),(1550,53328260309014),(1551,53330676228118),(1552,1013431976714756297),(1553,8117540287063193264261),(1554,9335183040059004477612),(1555,9076838540038467322057),(1556,9408884439714182586569),(1557,123709689569484),(1559,140202833731774),(1560,8523368657784919343254),(1561,1139540462862344349),(1563,8449581680390569533588),(1564,9335178530960543547549),(1565,626467785877943291241995747504),(1566,574468863618817452035002777672),(1567,9076770979996205965462),(1568,1148554810553467081),(1569,1004402778300915737),(1570,9002984002601856114836),(1571,1076417492459208774),(1572,549493036112338997),(1573,8302034753246813757597),(1574,8302007727800557535380),(1575,9076798002144061571207),(1576,8191327264457945718919),(1577,1121530463204868311),(1578,1139547610493419735),(1579,1121530463204942039),(1580,4949482416688578056024804088381572),(1581,9076770979996205637767),(1582,1013430876934611104),(1583,1139541011276013700),(1584,130857454665873),(1585,4686035998007800373303),(1586,35737819324445),(1587,1139528917520589001),(1588,1139528917520195737),(1589,8560262141533687939208),(1590,139101979516989),(1591,292768064666312729),(1592,8302034753247350726816),(1593,68723168157725),(1594,1148541614467653792),(1595,129757943038145),(1596,9408852908468806017232),(1597,9003002018649833898131),(1598,1071986467646464175),(1599,1031441426146336915),(1600,127008962543797),(1601,7969714099905612644361),(1602,571992890830938160),(1603,9408852908469007302810),(1604,1139529467276435661),(1605,8781695141207319584934),(1606,571992890495352854),(1607,4685909891719669227575),(1608,9076798003793396162695),(1609,62871706577752443885592712),(1610,7563957791726800871560),(1611,1139536614907093149),(1612,1148557008569802909),(1613,1148545462221480112),(1614,70126147119328882568274118),(1615,1031442526463713481),(1616,1062977070777794597),(1617,9335115478366334492861),(1618,1148545462288638128),(1619,4990042282019735149658621567631494),(1620,9076798003793396162710),(1621,9335083944373252595860),(1622,15369535661),(1623,7932955736241568268438),(1624,906210194384796718875747663942),(1626,123708548587673),(1627,1148557009039925461),(1628,9335178535360133562461),(1629,4612122903329531928601),(1630,586853704731496090487578239174),(1631,423386197419933718),(1632,8486529178192438960152),(1633,47834460635158),(1634,591805464962424588981524570308),(1635,9408911461862038323398),(1636,589329584920792348176835461254),(1637,1148545463832068262),(1638,38386715538020300621275180),(1639,1139514613868953628),(1640,88859885128367218314625030),(1641,127008962560183),(1642,79171347292193),(1643,83569393803297),(1645,9335178535359059845294),(1646,572025878662783005),(1647,572025878663061566),(1648,563000534513369133),(1649,4685909895568966672416),(1650,67294236325151776657194310137004228614),(1651,127007486189744),(1652,70126220505421030774784055),(1653,436900846270357521),(1654,1031442526463664276),(1655,9408979022453518598337),(1656,140204712976574),(1657,100066027642933),(1658,4021858626415561875526),(1659,76472970819351584565690561),(1660,572025879535558743),(1661,117270416639039205540323372),(1662,589329584920792349826102902918),(1663,15944596463624),(1665,70126220951341722898980998),(1666,8449599694789079015572),(1667,7121298999746992775313),(1668,1121531562515243209),(1669,896286151345365074),(1670,1148557009710751933),(1671,7933005263191407771796),(1672,1013430876934627488),(1674,1013430876733251744),(1675,572010484829118496),(1676,114905475432480),(1677,954875284611965093),(1678,1139538264174731440),(1679,139101979811997),(1680,9408915952815201378438),(1681,544996034964398118),(1682,544992186538844167),(1683,15101280465),(1684,906210496653136089734894305340),(1685,76473561164710336339083428),(1686,2990417),(1687,70126220505415531538866201),(1688,995412079304810661),(1689,47833453633555),(1690,463918595274121235),(1691,105015239254048),(1692,14811038588902268951642116),(1693,33539064520742),(1694,4058752127208774099017),(1695,3689691127350883926025),(1696,459414994439020569),(1697,77078356151936474907336882),(1698,1139534415615705294),(1699,139103322218702),(1700,1013431976714739913),(1701,423386199231766547),(1702,31133160660864922755940356),(1703,572024227046481959),(1704,4649011904371877331020),(1705,66498779337646440900370566),(1706,1148538315932745878),(1707,47832447107091),(1708,563017029335531597),(1709,423386197419933721),(1712,139652338819167),(1713,85771571437601),(1714,1013431975707672733),(1715,1139534415213011140),(1716,292766964148019217),(1717,84023517582450822507331602),(1718,999917878961578119),(1719,1040455223679312073),(1720,69826371084375),(1721,70126220505421030774726681),(1722,38386900045993434027507756),(1723,4027015221),(1724,1022438075987951764),(1725,53332622811168),(1726,73752924596187168736092313),(1727,3763342978061292322820),(1728,8486529194685113376822),(1729,307037240588872628475169177628),(1730,140203236565158),(1731,1108016365720871095),(1732,2656412220204165152772),(1733,572017632325853246),(1734,130856984846512),(1735,563003286044024861),(1736,1253430),(1737,572013781216305199),(1738,999917878961954963),(1739,85764121763857),(1740,8302025743298779947161),(1741,7416455897280851148937),(1742,314474552341826793549437788213),(1743,55531042127945),(1744,572004986935435337),(1745,2039872),(1746,454899300049502253),(1747,1783478785128718412),(1748,1648378493358686257),(1749,68725181423645),(1750,9408965508355497320620),(1751,27203967239142594794635270),(1752,990909029500002437),(1753,66498890031625530464845957),(1754,391847256133115929),(1755,130857387729079),(1756,9371909829592087273534),(1757,963883583378350217),(1758,252568181091784311385539313736),(1759,4685972946511357853718),(1760,1148555359906750654),(1761,1008854149649326105),(1762,3210048751038498021398),(1763,549493036447842323),(1764,14647264289761727758386),(1765,51682885427219),(1767,4685909891719199383577),(1768,28715308994614063085436932),(1769,572008833883758630),(1770,391851654649405465),(1771,1139534415213011077),(1772,30829859164184106292781062),(1773,1842007985816510510),(1774,240188478282967622498522669102),(1775,563003285440045109),(1776,436884902143983641),(1777,609136020754362200886062203080),(1778,35737685041184),(1779,3689610048812018343940),(1780,68726725238869),(1781,1013427027637223560),(1782,1035941177416278183),(1783,69827377856572),(1784,257522661627091293989276532740),(1785,2576175538225075449395465706487852),(1786,423386197420032007),(1787,572010485164728400),(1788,50583374045252),(1789,1035941177416278159),(1790,347125403259411078414415547388609178279961),(1791,17531453733450004876681220),(1792,549493033964593171),(1793,27204004159657834113449988),(1794,68723436593188),(1795,572024229798355023),(1796,454910296508039221),(1797,563005484866117705),(1798,572013783632502857),(1799,25993897608793307228454916),(1800,8412417925680926089244),(1802,69826370871355),(1803,1842033274382549031),(1804,68010268698601747599925408),(1805,8389091381),(1806,68726725271643),(1807,68726724976693),(1808,139104060407869),(1809,13221158997),(1811,1139534415078629529),(1812,3763397025106856566790),(1813,1819524072808636460),(1814,123705863938112),(1815,563017029469773901),(1816,8449563661043586605221),(1817,8523409194030192042134),(1818,1013415480079679516),(1819,123708548628633),(1820,554003234286264358),(1821,468430992672546863),(1822,572004986935435334),(1823,436895897461628957),(1824,123616465476733266517180420),(1825,122103906101030099490308114),(1826,441403896880578610),(1827,1148557008704381135),(1828,572025878461669447),(1829,572025877991931983),(1830,1013431976714690720),(1831,9371981942711529709673),(1832,125907840344228),(1833,1031444175731146949),(1834,68726725247027),(1835,314466089639697033762827378713),(1836,13503588675189469765710),(1837,68725584339004),(1838,14905252968024146075666),(1839,123709890871453),(1840,450407797197561881),(1841,105011884302446),(1842,47834460512281),(1843,106113677393948),(1844,572024230267854903),(1845,15053115173532311601228),(1846,626471412692340661472974151878),(1847,1499200),(1848,4685936904520669257750),(1849,563009883046584356),(1850,35737684967453),(1851,140204511649887),(1852,572024227247915055),(1853,40133852315655),(1854,436899746759057433),(1855,55529699713069),(1856,8523409190730717511876),(1857,1139536614907257008),(1858,1148541615004565708),(1859,8486529193585601749044),(1861,68726725025851),(1862,3726535069854014488582),(1863,562985691710447648),(1864,441397847553171511),(1865,1148544912062988454),(1866,1837538475210555468),(1867,574473699433001609407595872390),(1868,1044962118283944007),(1869,69825297096763),(1870,571992890495377430),(1871,382838957232398341),(1872,140203236565190),(1873,5132006767124451856209824027697176),(1874,9335061411523855908892),(1875,1783494178157273166),(1876,1139536613296603300),(1877,68725986992210),(1878,1112516666678870180),(1879,1139536614571671605),(1880,20937105661722705870220209271324483606),(1881,14905541203348301398060),(1882,140204511649982),(1883,1062977069167222960),(1884,4685864843627626668057),(1885,10810242428942808555524),(1887,1148557009711014109),(1889,67294236325151776657194310137004228633),(1890,9113790580479540109508),(1891,609138438975003871652071751702),(1892,1099008066954502340),(1893,1139534415615606988),(1894,2039832),(1895,4649011904371877314631),(1896,139103590703292),(1897,1819489987813892140),(1898,563009332753956893),(1899,1581110),(1900,524342),(1901,139654687866904),(1902,123708548612249),(1903,140202632208556),(1904,1581108),(1905,9408839381174900383916),(1906,105565331103797),(1907,1139529467276009619),(1908,88859885128367218314625047),(1909,4706083596715148973401333604860080),(1910,563009333223759925),(1911,67623992074276),(1912,1008875041712513077),(1913,16710549528),(1914,255033179546521786635035754500),(1915,1819489987679658030),(1916,139103590449316),(1917,391858252457369607),(1918,139102986346670),(1919,129757473218736),(1920,1523889),(1921,905325790824267912),(1922,247613700556333182251738218502),(1923,1139540462392582301),(1924,436896996973273113),(1925,10773348934746800275460),(1926,38385793133245025526792196),(1927,292768063793922065),(1928,1044962121103048879),(1929,1139544860908855470),(1930,436884902144081945),(1931,139103590645924),(1932,15089828479207433445385),(1933,628950012964631941544755658780),(1934,32988905676805),(1935,37479061866046405432614940),(1936,37479061875055253954797596),(1937,8412616117598292688950),(1938,2039862),(1939,70126147164368727669645445),(1940,1031444175261343941),(1941,12684009508),(1942,16980279383),(1943,139101174472756),(1944,819706815067103257),(1945,472933491916029989),(1946,9187455929888497270838),(1947,5756068777312087449624),(1948,19647295310230786880356356),(1949,1040442028197036164),(1950,983104),(1951,9076653868810755031091),(1952,1139536613296578748),(1953,75566055071195379099197597),(1954,1581080),(1955,9039904516195933970589),(1956,4295393304),(1957,626467784697230040342517579800),(1958,9335097442526072438856),(1959,119860794851529),(1960,1139521219596877924),(1961,100061396803607),(1962,1062977069368598703),(1963,1315106070464995332),(1964,105015844151468),(1965,5152358504695403008716067936895001),(1966,1062977069368320165),(1967,3837287601237500936200),(1968,8264843959344669401113),(1969,75566055071188231870718099),(1970,27203708975707367282163756),(1971,7084410015749225414812),(1972,382843355815747613),(1973,1148557006959206557),(1974,1139544860908699805),(1976,584377824689800799288105926788),(1977,51683154124822),(1978,69825095983126),(1979,574473998380409084107232305202),(1981,1139537711600140375),(1982,900799096821628960),(1983,1139540463600836772),(1984,1139531116745236676),(1985,9408979005402094690368),(1987,54432134520902),(1988,9408884432565880561840),(1989,2048684319705342683744764059508742),(1990,9335065928324668923926),(1991,2048728887662524720218100054941702),(1992,8486204919017993150497),(1993,12684025909),(1994,6715317457702084681753),(1995,436891499951816733),(1996,85768417058849),(1997,8449568167941815607444),(1999,88859885128365020432375862),(2000,436899197472735261),(2001,76472417268361099767111744),(2002,5132053814589264685534842909868064),(2003,9408979005408537223255),(2005,15052980062794308763721),(2006,1253428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716604,get4 s2716604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d44778b1b1b05 0xa0c4a548ef8ca2 0xa0e4858555099e 0x21dc2f185fd0c85) (w 0x184418781f91d1a 0x258c6b8811b05be 0x360c06983fd10fe 0x35ec07a80cf1172)) (q (w 0x1aec130834d0aae 0xb7c74649958aaa 0x20dc41789630236 0x3ec0ab85888237) (w 0x46e08d85568b13 0xccc47a819d0b29 0x26542f6811b0bfa 0x360c1a180d307fa))) (q (q (w 0x1e4c07a80cf1172 0x15542ab8d7b0f12 0x1aec130834d0b86 0x98435d88ef08e2) (w 0x20842aa85571af6 0x3ea08dc90b0506 0x6766bd85571806 0x360c4b1899b1ae1)) (q (w 0x6747618e570f86 0x46c14188b11a2e 0x242c2ab85551af6 0xbf42e182610d76) (w 0x1e9c774411b8056 0x3ec2378c01002a 0x369c1d3873701ea 0x35820cec5230a4e)))) (q (q (q (w 0xa0e08d84691f06 0x11a40ce84e505ed 0x46c29487890a92 0x6762e182830602) (w 0x34c04680151a71 0x3ec6f281d5042e 0x3c5411a823101ea 0x156417b87cf053a)) (q (w 0x1e242a48469033a 0xa0c180811b0a52 0x46c2348d610b86 0xac17e88311042) (w 0xac12c894a8057 0xac09c8e6e8057 0x2b6a015c94b0b86 0x31dc65186fd0836))) (q (q (w 0x1fd47a585fd0666 0x167435d82691982 0xac2e585c50b8e 0x46e7c083ae811b) (w 0x7bc19984110836 0x1fcc483886710be 0x172c2e38261011a 0xbf43ff408d8056)) (q (w 0x35847d28830833b 0x171434084690416 0x3cec1cd41ef8056 0x12940378c7f0666) (w 0x3e9c0f74283940e 0x1b6c7d141ef811a 0x219c06c88fc8b87 0x338c01586810b9a))))) (q (q (q (q (w 0x3662948d7b0aaa 0x1f0c1ce8e591a15 0x241c42f8ce500de 0x15546bd83fd01b2) (w 0x14a46718df50aae 0x212c10985c310de 0x2340ce81ef1076 0x23601585c504c2)) (q (w 0x35c206cc7db197d 0xff427b86470c22 0x155c2aa8d7b1cae 0x82c41b852919c6) (w 0x172c2e282610d76 0x7be7d3808d0056 0x170e42b8d411089 0x23407782fd03de))) (q (q (w 0x171c417408d904a 0xac2e2871b03df 0x346432346fd811a 0xb54290830d03f2) (w 0x20c430f8cf114f2 0x1abc046802b0b8a 0xf141e085908e37 0x1c6e37e871a8f13)) (q (w 0x16747278c8f1b01 0x135442647938b96 0x15541fe84cf060e 0x319478d44d58aae) (w 0x1e4c26a852910ba 0x135601585cb011a 0x135441c8c8f1091 0x135601585cb011a)))) (q (q (q (w 0x1e4e3f88c8f1009 0x23401585cb09aa 0xdc464744d58e36 0x1e9e42b88b115aa) (w 0x17141098f77106d 0x10fc53d47c38056 0xd841ac83af001e 0xe7c1ce8db1065a)) (q (w 0x155c2aa83fd099e 0x2ab429484a500de 0x1a043d387c310ba 0x67438d802b0b8a) (w 0x24f23d3c08d09aa 0x323c16e855706ee 0x1f0e42b88b10a52 0x35ec1bb8a4708e1))) (q (q (w 0x21342948d170aae 0x2fec0a8892b10ba 0x1e9c2fe87c30506 0x23401585c50d02) (w 0x67626a819d0e36 0x2114141c2dd19d1 0x17140ce88391092 0x135438d808d0056)) (q (w 0x35c42cf899e833b 0x35ec72b84f7086a 0x21742948d171362 0x23413086bb1e12) (w 0x1bf401585cb033a 0x67407782fd0b86 0x1fd41998ea8811b 0x171c417826502c6)))))) (q (q (q (q (q (w 0x3d320cec02b0b96 0x135643382bf857e 0x3be419982bf10bd 0xac2e284d502c6) (w 0xafe01585cb0b8e 0x23604682650fd9 0x23604688d11045 0x135643485c710cd)) (q (w 0x330429480d501b1 0x13547d382691c9e 0x209a06cc02b1d0e 0x170e01584d58b96) (w 0xc1c2328f811e9d 0x358a37ec333094a 0x1fcc63b8f07084e 0xccc2c886710dfa))) (q (q (w 0x171434088310b86 0x170e06c85fd0056 0x1bf642f8f07101d 0x1c6e4348f071f21) (w 0x31dc78384270fa5 0x1c6c2e586fd104a 0x170c077812f026e 0xac2e280d90bfa)) (q (w 0x36415f883081b3 0x3c1c7ca40d9811a 0x360413485fd0fe2 0x23401580d91096) (w 0xafe555802a81b3 0x170e43385cd10bd 0x246406c892705f9 0x3bc2bd82fc8dfb)))) (q (q (q (w 0x2f9a06cc0d90dfa 0x109c049839d008a 0x33045a884a500de 0x3c6a049c5c515aa) (w 0x104c28b8beb191e 0x22c42948a408827 0x2064422851717d6 0x1fac0bc87928af7)) (q (w 0x4cc2bd85cb0826 0x4a409c813b0126 0x364234802b011a 0x4e46c887f08127) (w 0x67413287fe82f3 0x36409c81790126 0xdc40324093811a 0x2122032c2fd057e))) (q (q (w 0x2fec0a8892b0506 0x1a040328aa10bfa 0x364411802b0b8a 0x205a032c093011a) (w 0x99466b40938b9a 0x19604680d900ca 0xfac1d7854f08c9 0x1bc1838f810736)) (q (w 0x2361998681094a 0x217a06cc25d00c9 0x35c20bcc8690b96 0x13da0cec435179e) (w 0x338c2aa8d7b1cae 0x39bc03242658a52 0x3bf41018f108507 0x104e21f83ae857f))))) (q (q (q (q (w 0x9340c98d431936 0xbda126cba90d02 0x19411e854908d2 0xbde36d82830602) (w 0x1a5417b824d1471 0x15dc56a80650b8a 0xac06c8cc11d0e 0xb7c5b9424d8506)) (q (w 0x9944b18d71033a 0x345c4d885571af6 0x1aec1268e4f0a52 0x4e456a837104c2) (w 0xa0c01580d91982 0x144a126c06504b2 0x1a045f5891d07da 0x172c43f42658bfa))) (q (q (w 0x23846c142f79162 0x15542ab8d7b06ee 0x20f21bbc5291a2e 0xeba232c8450b96) (w 0x24745d4876507da 0x24b21f6c5fd0d02 0x1d8c32181b50c22 0xff40fc8af31c56)) (q (w 0xc3c18583a70ef2 0x3e8468b85571af6 0x13de2948133053a 0xddc6c1819d10f1) (w 0x345c2aa85571af6 0x172c3fa419d8a52 0x153e09c83778ffe 0xfb417b84f7033a)))) (q (q (q (w 0x1aec23280d9096a 0x152434e826108d2 0xa0c032802b0b8a 0x212206cc24d0bfa) (w 0x64412b419d9cea 0x20821f6c6730cca 0x6760a8819d09ee 0x19ac3408f2b0dad)) (q (w 0x145c7ad87ea896b 0x6744108549096a 0x3aa42c8815104ca 0x1a0406c8333011a) (w 0xa0c032802b0b8a 0x19412c824d0bfa 0x19412c80651ef6 0x85c06988cc8057))) (q (q (w 0x8c407a8de5046a 0x3c7407d4065853a 0x19614e8065011b 0x3e3206cce271049) (w 0xac416419d81aa 0x99618b8598849b 0xa0e1cf80410729 0x13de12680d90fd9)) (q (w 0x3b5c10988f115d5 0x2a7c552457b8416 0x13dc2bd8ee08b33 0x2b4c53b44f7904a) (w 0x1bf611e8cf28af7 0x13dc49481411f5a 0x21c751471b849a 0x119e04384668f27))))))) (q (q (q (q (q (q (w 0x1e4a38dc71b0fd9 0x36443f6479388ce 0x375238dc71b0f4f 0x1f0e06a82dd1ce2) (w 0x1b8c1a7864f1f15 0xb7c16c8a8311e6 0x11c46928f8e8fb7 0x5d241dc5ab08ee)) (q (w 0x2a0c479834f1cfe 0x20f616f82d90dc2 0x369469280cf13a9 0x2c9c50786610c2a) (w 0x4b404246618dd2 0x283c11f8660810b 0x1f5e3eb887e8cc3 0x1f5c69a893f1789))) (q (q (w 0x21c11582131b4a 0x13dc126819d0602 0x166442447d78e36 0xb5c3eb859988ce) (w 0x38ec1268301033a 0x1f5e27b871b0ae2 0x2116043822b059d 0x21c3eb8467059d)) (q (w 0xb3e27b824d0602 0xc040ce8db50b31 0xb3c27b871b049a 0x119c4228820833b) (w 0x13dc1268301033a 0xebc6fe8844833b 0x2ea425687cd1086 0x21c0ce88ab08ce)))) (q (q (q (w 0x93428483010d02 0x3c32043c4f70e36 0x11cc46c84371b4a 0x33c3828474833b) (w 0x20ec2d8834f033a 0xb642b887c30fb6 0x18e42c4419d85be 0x1f0c41e819d0002)) (q (w 0x5143ea419d8ae2 0x11b407a42cf900e 0x2a74350822d0cae 0x2c5414782910da6) (w 0x8b62b8830d0616 0x14b41168135059d 0x1a0433085210a5e 0x6760ce80850a12))) (q (q (w 0x2b0a116c05516dd 0x93404387c3033a 0x7bc417871b09ee 0x34c1a78476810f) (w 0xb3e21b8d4a833b 0x10de1a48d351be1 0x2fb2032c12d00c9 0x16ca191c5090646)) (q (w 0x932121ca550486 0x21e04384678646 0x375452a86e108ed 0x85445f446d81aa) (w 0xc7402a838489ef 0x14cc6a887a10df6 0x295423b843507c6 0xd2406a8a6f1426))))) (q (q (q (q (w 0x21c418431d9a6a 0x14ce0fc8c84810f 0x93404380d905f9 0x3bc36d879281b3) (w 0xbf40158903049a 0xae06c8301010e 0x3bf206cca270e09 0x108c15f41af835e)) (q (w 0x8dc0d245898bba 0x188c20a85bd1b76 0x1b4c77e82bf1e02 0x6bc4f485db0d02) (w 0xc1211bc5090592 0x8dc331866b0d4e 0xb240d789e90bb6 0x93404384690a12))) (q (q (w 0x14242c442378056 0x934043802b046e 0x21e419802b88ce 0x1b9a11bcb010401) (w 0x11fa126c6ab05c2 0x1bba15fc53d0926 0x94634d853d04a2 0x2de2164c4951759)) (q (w 0x137c363430597a2 0x10f4245847e88cf 0x16663108a928b13 0x3a31cc65f08fd) (w 0x263c22646619736 0x1c6e3d688248dc3 0x3e1a3c9c5f117a9 0x155a3d6cbc707b2)))) (q (q (q (w 0x47c08847c38276 0x1d923e6c0ad050a 0x13f447d47d78846 0xc7c2e48b1e8fb7) (w 0x21cc44988911077 0x175c5f6863b18aa 0x13f433c86cf0be2 0x1d94440483d8d62)) (q (w 0x108c41e863b18aa 0x1ac427e86790d9e 0x1204006836a907b 0xa1614287cd0222) (w 0x378a421cc4f06d5 0xa1614286d30cb2 0x21164118e9d1041 0x211442f89b30705))) (q (q (w 0x2ab45148ab4908b 0x22e442288369173 0x18ec3198cfd02da 0x4443e386d5035e) (w 0x2b43e680e50686 0x32a423f8c4f0196 0x259c142869714f2 0x50460d83fd0886)) (q (w 0xeb42b1856717da 0x20ac3ed84fd0d62 0x12bc43940e584c2 0x6c2088c7df0ff2) (w 0x313c075836b16ba 0x181431d8ca908fe 0x1f1c36986d50cb2 0x110c4b3810f023e)))))) (q (q (q (q (q (w 0x4342b18567075a 0x44208fc4fd0d62 0x4a40a6811f04c2 0x10a407287db0ace) (w 0xe0a088c4fd0ac6 0xa1434b847f0686 0x110c4b385cd063e 0xeb43fa87f90ffa)) (q (w 0x1f6c130856307fa 0x4440a386b117da 0x6be07284fd0ace 0x18ec31982530b75) (w 0x1f3407587c70daa 0x1a5c6548c4f015a 0xeb42218967050a 0x159c0a385630d62))) (q (q (w 0x1734570425389fa 0x1f7c448887300ae 0x10a408881af04a6 0x158c1fe86b117da) (w 0x1f6c072826109fa 0x10a4129814c81cb 0x47c27e85630ace 0x44441e88948223)) (q (w 0x39413084fd0ac6 0x44627e85630846 0x32a208fc26f1129 0xa1434b81af81fe) (w 0x1f6c08f844312ce 0x98407281110282 0x13f42b386b1075a 0x158c3eb882881cb)))) (q (q (q (w 0x218a072c0e509fa 0xe1a088c8610056 0x383a08fc0f91726 0x8c401780550426) (w 0x3da129c0f501f6 0xac41442858196 0x18ee09a87d4895f 0x12c12b47c7904a)) (q (w 0xb0e1618bf68f9b 0x6f644a81bd1261 0x11fa3ebc261095d 0x4a407d47db86ae) (w 0xfac1e283ae907b 0x22e61f98644908b 0x1f6a45fc2611055 0x1c2a3edc53b0926))) (q (q (w 0xa3c36a844f0be2 0x23be18f88e19576 0x992478c951075d 0xa3c11a8abb02a2) (w 0x562132c5fd0daa 0x14ec5f248fd854e 0x29ac1d789038926 0x242e3498996920f)) (q (w 0x351a48cc3eb075d 0x247624b814914da 0x14dc6888bf11b31 0x125c0a4891d0ace) (w 0x24b653f83ae923b 0x18e2498c53701c9 0x1a4c15f46398cb2 0x240c5638486857f))))) (q (q (q (q (w 0x252e00480ea927b 0x263e3158363198d 0x26565d18e9908e1 0x266e15182951ae9) (w 0x1d024d0c405074d 0x2af24d9cb0d161e 0x2c5a4e3c6930a7a 0x2f4c07a80fb005e)) (q (w 0x165c01081a493d3 0x12c6c24a2382ca 0x176c6124a259d42 0x28be26983a6944f) (w 0x113401780171571 0x290607a80fb08a6 0x3e401880330b61 0x30c49d4a479a4a))) (q (q (w 0x2c2c186493b8d12 0x19a433a847e94ab 0x2144130884e94c3 0x3b605380ec94cb) (w 0x1652537c5211745 0x8c40a8864f0f26 0x220a3c9c29f046a 0x8ba53dc2610056)) (q (w 0x316c3304a7f853e 0xd7434b89110936 0x14f446982be8cc3 0x2a0e2fe8f7e857f) (w 0xed2549c4970ad5 0x23dc29843b58772 0x2a7629e890a91ef 0x2a7e5e383470705)))) (q (q (q (w 0x23da53ac6af14e9 0xf744994aa18c26 0x2ad6219844c954b 0xdaa563c36b0b11) (w 0x141c5344ad387d6 0x27e64fc844c94d3 0x2d22549c53d1525 0x2ee42d64adb85c2)) (q (w 0x1afc1184ae18b5e 0x14f453946bf8c9e 0x14dc27d856695d7 0xeb429b8ac695ff) (w 0x24ee285893a958f 0x3462580c03101ed 0x1a2422e4b098a42 0x2c5629d8c4e9617))) (q (q (w 0x331a591c537189d 0x19ac35a86b7136e 0x26de53c861f0bb6 0x52a5a7c68917f1) (w 0x2f4231414b8852 0x2d464b688ec817b 0x2d7e2b88e3b1761 0x10da5b1c4df116d)) (q (w 0x156221bc05500a2 0x16625b7c40109c6 0x2de41cf459986c6 0x1a5c1b182ee96e7) (w 0x2e363448b9e85df 0xeba5c9c50718b9 0x29b457fcb9315fe 0x7040dc830e9737)))))))) (q (q (q (q (q (q (q (w 0x286e0288a1a973f 0x8d25d8c2d511b9 0x11045c64bb98556 0x29fe1098a7e971b) (w 0xcaa574cae9048d 0x38c4764432b8766 0x32a25e4c67f1506 0x16044554bcd8a6e)) (q (w 0x171418b82350f26 0xa7c45a801b12c2 0x2f7e1ae8e8097a7 0x118205ec3350179) (w 0x2dc2304be58a06 0x31525f3c6890882 0x2aa5fbc4990bd2 0xa945f140ab804e))) (q (q (w 0x197c1288a8497f3 0x1562128c2c90cb6 0x3ada588c4df1622 0xeb428e4c038c0e) (w 0x179464e4c258752 0x30b619c8c4c8bcb 0x22a05cc0b90201 0x7cc0d8410183ea)) (q (w 0x30d600480c683eb 0xc325bdcc0d16f5 0x2ae2626c6e90a9a 0x31741d74c5b89ba) (w 0x191c0e581f498bb 0xc520e5c2810c92 0xb8c15641f58566 0x18445d142ad85c2)))) (q (q (q (w 0x2fce20d8bf2991f 0x8161028a9116f9 0x1662057c229015d 0x17fc76445998d2e) (w 0x32761d78e5316fb 0x32465e88c9106d5 0x1bfa080c3f90201 0x11fa1fcc05500a2)) (q (w 0xda2651c43d0922 0x2db21b4cea1144a 0x234c4644cb38d2a 0xab616e82ac9193) (w 0x23261f783eb1191 0x39a25e1cb131785 0x17b463048d791ae 0x27dc3734c61884e))) (q (q (w 0x33061078d0693ef 0x242e31285431215 0x1b9a2ccc5d10b31 0xf7c1c1461b8c36) (w 0x331e29583ff0dc6 0xd5266cc139061d 0xd561c183890066 0xe0e29583ff0aa5)) (q (w 0x30c2671c69316d9 0x4e45f14c3186ce 0x17c1ad88f499cb 0x33f634b848299e7) (w 0xb92680ce3b0dc9 0x78474d89330546 0x1d8435186e71746 0x14846384d078ef2))))) (q (q (q (q (w 0x30d60068c3498e3 0x2a622e80a90999 0x2c82685c1b70619 0x7cc4cb4b21970a) (w 0x7ce35786ef19b6 0x24d46d649978d02 0x336e0f8808a926b 0x2cf2689c2891eb1)) (q (w 0x136268bc33514ba 0xcf268cc5750baa 0x3c021e5c0250796 0x350e32386eb0d6e) (w 0x3d621ebc3d70f59 0x2d620e2c281038a 0x24aa3d6c65d0cb2 0x95a5acc0fb002a))) (q (q (w 0x60c46785bd17b2 0x3ba2467c6990bb6 0x2f6623b84710ca2 0x17de38187b50bed) (w 0x13ce27c83a309e5 0xd8634c83610315 0x262a27cc447126d 0x1a1c0b34447888e)) (q (w 0x1a641b3818a82cf 0x24de22189aa8317 0x262e3fb82610ff1 0x8ba4d5ca4d10d9) (w 0x394c2c8422f8e36 0x98444a471b8d0a 0x140c61a4a4d9112 0x118e21f846308ba)))) (q (q (q (w 0x167c3ff81831329 0x10bc2e284711746 0x12ec4c9459f8036 0x1b9c37281d707c6) (w 0x1a8c5ea83bd0612 0x2d5a6a5c29f12fe 0xc3c18586c903aa 0x2a0a364cb0d161e)) (q (w 0x2d5e2fe8ec91a62 0x1b1469483bd1321 0x1b1c25d86a312fe 0x2a5445e83e30d46) (w 0x305e3428c169323 0x2baa49dc93b1041 0x9f41244aeb8d26 0x19fc0f9427d848e))) (q (q (w 0x311c37a4d318a22 0x2782623c6a10c96 0x1b124f0cda915be 0x354615183090372) (w 0xed44e483b719e9 0x22f40f08ba2876b 0x6f633c81bc99eb 0x3926aec6790bad)) (q (w 0x19f44cc40e58a72 0x357e28881449333 0x246a6bac6851af9 0x524549491b893a) (w 0x2c8e2218b229527 0x17925f9c5e117e5 0x124c5ef45e58946 0x23262a188c897bf)))))) (q (q (q (q (q (w 0x289a4eec5cd13b9 0x7140e54a278cc6 0x12ae255887a8397 0x2f2228dc5e10a35) (w 0xb6c52a487b8bfa 0x291e2e38a4694ab 0x2f2643e85cb115d 0x22a20f7c1ef1061)) (q (w 0x215a6bec8af0b8e 0x330a6c1c84d0b96 0x11341dc80f71a7e 0x216a69fc961085e) (w 0x366613088031cca 0x6c2e28e230f25 0x369e7118c809b4b 0x11c42978ea71069))) (q (q (w 0x3b741a183170896 0x36ee21782611c6e 0x1fc43f786a31891 0x10bc1308dbb1006) (w 0x373629787529893 0xebc2cf8e2f0972 0x334c40183590d46 0x1e5c1308c4904ba)) (q (w 0x15e42e787b10f1e 0x6c1b88da70b3a 0x30a47424de39ca2 0x37c64028c29936e) (w 0x37c46face231db9 0x17142ba8e511bc6 0x29fc4374de38036 0x36ec42488b710ba)))) (q (q (q (w 0x32d61308cb504ba 0x31242cf8e2f1b99 0x98440188050d46 0x3124296859e9b77) (w 0x32d440188051b76 0x63c6c2459f84c2 0x5442cf8c49963a 0x1e5c21185c51bc6)) (q (w 0x6c2e787b10f1e 0x369c2ce857906e2 0x21246a0885c8b3f 0x15e47a98d3e996b) (w 0x38bc2968dcc9b77 0x211c41c86a3164a 0x274007484784c2 0x167c0c281831b76))) (q (q (w 0x14bc4ca4dbb82ca 0x24ac42d87011d4e 0x17142178261108e 0x193c4f54dcd8036) (w 0x32c0698f0504ae 0x274410842f1986 0xd0c0078611044a 0x1a646db83610362)) (q (w 0x17146e68b5d19a6 0x173c3cb87b10aea 0x16741b8801b0af2 0x27ae12d886e86c3) (w 0x22dc65a8de397a6 0x31246dd83611092 0x1a740a8815f02ca 0x108c00d85c504c2))))) (q (q (q (q (w 0xd862cf8da70b3a 0x2adc4248de3116d 0x30a465a4ab784c2 0x6c2e2869d156e) (w 0x167c6d385750b3a 0x3b1a55bc3611ca2 0x38f43a94c2981aa 0xebc35184b91c5e)) (q (w 0x16dc2da8c2910b6 0x10bc130834306b2 0x23121acc01b0b8a 0x108c4b08317032a) (w 0xd847288ab706b2 0x15e42e787b10b3e 0x15d42ce83710036 0x38bc00e832886b3))) (q (q (w 0x350442d86a312c2 0x98442383591b9a 0x173c3d887690f2e 0x16741b8801b0af2) (w 0xd6655b859f1b4e 0xb540658f3f0cad 0x10bc3518a951986 0x167e130883486c3)) (q (w 0x36dc1a1861106c2 0xd6466981830d32 0x173c3d8878f156e 0x16742bc83710036) (w 0xd84717876c86b3 0x11c42978d710d46 0x16d61308835085e 0x16de2a48e670ad1)))) (q (q (q (w 0x148422684cf09da 0xcbc5be4769885e 0xc4ce89608f63 0x397413b8d28908f) (w 0x12a44af8564918b 0x135c22645658a92 0x1ad436f495f885e 0x2ade6fa87ec8dbf)) (q (w 0x2adc5bece611045 0x355c69f4c298af2 0x354661801b0b46 0x312627f8c4a8b47) (w 0x255c30082071815 0x1a5435a85390dde 0x133c2768564996b 0x211c462821c8acb))) (q (q (w 0x1ef443486571b4a 0x1d4c3bc87690f06 0x392c6de83a70efa 0x10bc45886a31c5e) (w 0xd642bc842306e2 0x876614823d0972 0x1d0c52f899b19f5 0x23163bc89550c2a)) (q (w 0x36944aac2591041 0x108c3b488251337 0x2f3c5d14cfb9852 0x10bc00d8cfb179f) (w 0x21b210ec837043a 0x20d267dc26104b6 0x30a465a8261043a 0x1fca10ec01b0b8a))))))) (q (q (q (q (q (q (w 0x1fbe50c87ef14fe 0x1fbc41c8da51095 0x82c0cd83990686 0x544197801b0b8a) (w 0x21723f7ce5102c6 0x8747c488399cca 0x286600d85c517e6 0x2fcc50c8f891009)) (q (w 0x286610e801b0b8a 0x26ca614ce651095 0x4d43cb8a551d4e 0x168c1ee87e50b9e) (w 0x6c06a8b251426 0x251437845a3885e 0x1f64312853f026a 0x20e461485a3075e))) (q (q (w 0x15e42cf821d06b2 0x8343f787ed06e2 0x108c50c81f90416 0x323c6c645a38b3e) (w 0x173e211820b0ed2 0x23123cbc57916f9 0x1fcc5bf82dd1aa2 0x1e5c3f887ff0b9e)) (q (w 0x1a8c4af8e2f1c96 0xd642bc842f0b46 0x39441d743598b3e 0x26e460586250386) (w 0x171476f84230c02 0x2f4c12c88488387 0x9622d1c86f04b3 0xd642cf89eb0d3a)))) (q (q (q (w 0x39440cc8bf284b3 0x87412c81c30f52 0xd620e1c01b06b2 0x876412859f1336) (w 0x8743b48bcf1b79 0x1a8c4af8e2f1c96 0xdc4217801b0386 0x38da0e1c59f0846)) (q (w 0x70c21784710686 0x167c2118564843b 0x3b7212cc5210386 0x87412c844b062e) (w 0x20bc0e1c1c3085e 0x6c41885c7043b 0x3dc18b8b5484b3 0xd0c00d85c512c2))) (q (q (w 0x25cc4de43599986 0x82c58e88368897 0x964211801b0b8a 0xeac2a38c4a8acb) (w 0x36622e7c649079a 0x2adc0778a5119f6 0x34bc54a885a8ed3 0x71e12d81c705aa)) (q (w 0x173c2db8a6f1039 0x11a40e3860f079a 0x192436d81c304c2 0x339c211801b0b8a) (w 0xc043b48e6704b2 0x2adc1058d8d0c22 0xa5439f41c78a92 0x16de3518def17aa))))) (q (q (q (q (w 0x6e40df82351c85 0x211c2db86c10bf2 0x1de43c187b50cae 0x219c7308ea70e86) (w 0x392c3518e2f089a 0x25822dbc42f12be 0xe9c1ac8c01064e 0x10bc4af8e4b1182)) (q (w 0x98441a8ab70846 0xd642db88a886b3 0x70c1b88261038e 0x70e55b82590b3a) (w 0x19ac4df81e50b75 0x255c79841c78d22 0x71c53c8dc10a42 0x6c2e2861f163a))) (q (q (w 0x20dc12c8ab70846 0x3b3c50941e58386 0x10bc2a4885d164a 0x22dc460895f156e) (w 0x87610e82610386 0x8742d181c30ac9 0x70c130869d116e 0x70c30f89b88387)) (q (w 0x1714211825903ca 0x349c4dc41c38036 0x7962e2861f0dbe 0x63412782550ddd) (w 0x8435a8539034a 0x107c19e8009075e 0x32b40af8649082a 0x79456a82070c02)))) (q (q (q (w 0x233a0f2c5c50356 0x1354418421d8c3e 0x3b7c4ab821d04ab 0x112400d81c303ca) (w 0x70c26a801a843b 0xda455542599062 0x70c234853f04b2 0x63c62c42598036)) (q (w 0x63e31f86470bfe 0x107c19e81910b2d 0x1bac32c8665031e 0x7ac0c689bf0012) (w 0x8ba0c7c6f10892 0x8be109826109fe 0x119441a8da51049 0x1ad43758ead02c6))) (q (q (w 0x105420f83af067a 0x26dc56a85c504c2 0x79412c86f105da 0x24224801b0386) (w 0x20d452b880686b3 0x58c495846489ab 0xcf42cb856582a2 0x350c2ff86590cca)) (q (w 0x171400483590c7e 0x8744db8d8315aa 0x112400d81c304b2 0x7c4106808886b3) (w 0x22620a83fb0c8e 0x7c6217826109a9 0x3c0f8822f1ec5 0x5440b1816508ca)))))) (q (q (q (q (q (w 0x70c1d78d8315aa 0x13fc26a41f18036 0xcf45118d13190e 0x196433281f10b2e) (w 0x2241d786b50dd6 0x63c1ac836d0f92 0x11a437888d305da 0x2b542e2842f04c2)) (q (w 0x11240f28259136e 0x22600d81c3043a 0x63e40785cb1031 0x10bc1308a571069) (w 0x49a1acc01b031e 0x19c401485970796 0xa2427f8f47190e 0x2b542e283590502))) (q (q (w 0x9644db8625075e 0x79404486270362 0xdb600d81c30892 0x49409381410191) (w 0xd6411781450102 0x5940f88465001a 0xa041b6815102c6 0x360c56a82ed0512)) (q (w 0x189c4df81b1043a 0x26dc0448625075e 0x70c22481e504b2 0x159456a40818036) (w 0x9644db821d1b06 0x2efa064c01b0386 0xcf401086350012 0x19940648ead0b26)))) (q (q (q (w 0x17140408a970cb2 0x9644db8ad5043a 0x70c00d844903ca 0xd62010c0890c4e) (w 0x15a42b184b30282 0x8420f84690d3a 0x70c2248259136e 0xf1c2b285948103)) (q (w 0x360c01085ff0102 0x87412c89b715aa 0x860e1801b0b8a 0x195a040c103142d) (w 0x58c4dd40898eda 0x3262ba86871902 0x1a641a1861106c1 0x2582093ccd31b6e))) (q (q (w 0x14b4093884d1b5e 0x171421789951c96 0x167c10b86530036 0x2172093c185005a) (w 0x7c613088b71bc6 0x1a641a186110b69 0x15e42ce8cd31b6e 0x8be2968778843b)) (q (w 0x195c2b98da1132a 0x213442d86a31c5e 0x9840f88127043a 0x6c2e2842f0d3a) (w 0x49e0c285790b3a 0x15cc4ca8e4b045d 0x10bc3518e2f0cae 0x167c2ce801b0b8a))))) (q (q (q (q (w 0x49c10981850af2 0x8441b81c30042 0x171422480c91042 0x32600481c30036) (w 0x49e3e28e6b0c35 0x70c00d80c91555 0x70c555801a8193 0x2240508dae83e3)) (q (w 0x11341b984d71986 0x1734717842f12c2 0x340c41140898036 0x70c00d85c508d2) (w 0x3bec0f885750192 0x3260e18827085e 0x10bc72586a30111 0x20da044c0c90b3a))) (q (q (w 0x70c41380890042 0x22674a81268043 0x20c413080211069 0x70c413801b0b96) (w 0x37bc0df89228043 0x35bc79440c98552 0x1b1a093cbdf0b32 0x22120e1c6a50976)) (q (w 0xfe407d41f184c2 0x1445608708843b 0x161a117c0fb00aa 0x844314259836a) (w 0x91a19ec86b10c2 0x313a13bc27704ea 0x31ea1acc6930a7a 0x177c62b4361816a)))) (q (q (q (w 0x984015888686db 0xfee34d885686e7 0xebc232c53b1561 0x12ee1ee8e488967) (w 0xf6e1ed83d91745 0x13560ec81e10b65 0xcae1c3832b0709 0xfdc30781ab0c61)) (q (w 0x17940d089bd1dfe 0x108c24f85d71bd6 0x2404333867d1236 0x23242b545658bd6) (w 0x94624a82508ae7 0x2e22d1c8430c71 0xf1c5ce40b980ce 0x142c61145b3872a))) (q (q (w 0x10fc27d8c068b6b 0x173e09b87e68b6f 0x6242de804503ed 0x140c68241898ba2) (w 0x17965bc83968baf 0x113421884331b5d 0x1114542463588a6 0x802222c49701c2)) (q (w 0x1d2439fc0fb00a6 0x210438187050ed3 0x344066898115be 0x339460f82930542) (w 0x2d6479c42a18272 0x1cec3e28da88edb 0x34ec70a8b4502ee 0x278213cc2b104f2))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c54a8295168a 0x6dc13c81b705ba 0x2b7c60f80d10eda 0x339416e8ac51302) (w 0x2c7a13cc2a10272 0xef455c476d8b8e 0x1e5e18f84531b3e 0x1fbe26b84e915f1)) (q (w 0x7360e683d10c1d 0x1f121e8c52919e9 0x3d7c1c348399c2e 0x1ef43df875307f2) (w 0x4e4572461d8c3a 0x1efe51882468ea7 0xf3453181a11dfd 0x19ec1b643c7878e))) (q (q (w 0x168e32f85a286db 0x37a2421c4df1bf1 0x211e3dd83a70bf2 0x2fea424cb9f1bdd) (w 0x1f241d748c58d0a 0x26923e4c61f0dbe 0x1c6a467c1b1137e 0x1b242ac460d8c1a)) (q (w 0x265c48585128d93 0x154c1db86c291a7 0x1b447a494589c6 0xb6c38148f5884e) (w 0x234e34988d292c3 0x3a124b9ce0b108d 0x34473d49959566 0x266e3088e62932f)))) (q (q (q (w 0x269606a8dbf1ab5 0x37ea4d9cab9089d 0xad436843f587ea 0x18b6535862c856b) (w 0x34441e280e5075d 0x142465b849d0ada 0x1b540e28644878b 0x14fc72649b78c06)) (q (w 0xebc27e8bee9377 0x27ae1ee85ac93c3 0x26da25fc423097d 0x29e41d7855f0aba) (w 0x33c436f861f1c8e 0xee44f3455f8d5e 0x279e0668bc4936f 0x285e5918b15075d))) (q (q (w 0x59e2ba85d102cd 0x1aac10c82e104fd 0x2866270888a84ff 0x32720f8c02b03e1) (w 0x345c1cd4a238d0a 0x29460718c309463 0x29ae2948e4b1b79 0x20d2537c5ab1385)) (q (w 0x1ad41d74ab7917e 0xbfc0208a6295cb 0x6324bac42312ea 0x27cc0f141eb83d6) (w 0xb8c0ed861502e2 0x2c565ac8abe95f3 0x18540b88adf03c5 0x245a0edc2e303b6))))) (q (q (q (q (w 0x43635a8541021a 0xb9c0f1c2990db1 0xd344a287790ec2 0x11cc23b864d086a) (w 0x35412481711b6a 0xa6457742e78426 0x51c28585668ec3 0x9dc0ec8f1e8acf)) (q (w 0x2eea13bc249048e 0x4c437a4aef8776 0x1bd62c18bba8263 0x24ac4fa8453003a) (w 0x9240ec8ef4963f 0x24ca592c21311ba 0x32a25aac1db1c0e 0x77a5bcc6930a82))) (q (q (w 0x3446e841df8a0e 0x10cc21880170766 0x284407a855901f6 0x4bc27089ad13fa) (w 0xaac2738a34935b 0x85c6e349fd9486 0x290e29e8ede946b 0x37ba1e6c3cd0c1d)) (q (w 0x3d43f54b7d8556 0x2efe15588069777 0x300a5e9c0211051 0x2f4c4154bef8412) (w 0x15ac262856c97f7 0x2264010888c980f 0x30c618b8ca09853 0x844084c4b8be2)))) (q (q (q (w 0x2f345824c599026 0x1a6c24980e714b6 0x31ee29b8c2081cf 0x2e6a0efc49d03bd) (w 0x10c45a94b9b8916 0xb92640c453136e 0x18645d1475d8eba 0x6fc11a46198a56)) (q (w 0x32761548def191f 0xedc2048d2d0bf1 0x137c2738810876f 0x32d6796882a9943) (w 0x224a65bc01f001d 0xac415437386e6 0x29ee53d888e9987 0x2242673c0df01ed))) (q (q (w 0x138c6f941f183e2 0x1d7639e875c99eb 0x34645138b5717d9 0x111e22383ae99f7) (w 0xeba0c3c187119d 0x18364df86b50c1a 0x2f52467c29f0469 0x1c2c7914d038c9e)) (q (w 0x1d1a385c85513ca 0x340c1184d138546 0x187c3358dc09a07 0x34666ef88289a2f) (w 0x16f2693c2fd1055 0x2412310c62106c6 0x273c41a490584c2 0x8ea696c2611a53)))))) (q (q (q (q (q (w 0x3dca05bc223016e 0x99c4104d3f8a46 0x2e560b68b949aaf 0x35be74e89a90196) (w 0x204a5f2c43f17c9 0x10741cf4d718a2e 0x368606a882a9b33 0x369643182a51025)) (q (w 0x218a6d3c3e311ed 0x332a6d4c86104c2 0x12544314ccb82da 0x12644134daf90ca) (w 0x355c11582fd1056 0x349a6ddcecd01de 0x3b340778d278456 0x1ac460b4dbd9aae))) (q (q (w 0x19e467d4dbf887e 0x36f42478dbb06e2 0x36f4247882899f7 0x1b543028a269b7b) (w 0x8c4267828f0da6 0x36ec33c821313b2 0x20bc6ab8f251b7a 0x111a513cd5d19f6)) (q (w 0x289c41a42298452 0x289e0368d98888f 0x33ee14f86d91e49 0x33346aecabf11b9) (w 0x36ee26f89d89b33 0x84c412829f0461 0x355c2238f251b7b 0x15c5718806888f)))) (q (q (q (w 0x111a6e0c12901f6 0xaac362444784d6 0x1a2c48088288d8b 0x397c5f4856c9b8f) (w 0x129c6848423174a 0x295c696885f101a 0x371c1308835085e 0x99c410826b01aa)) (q (w 0x8340414a578d16 0x1514045800b00da 0x2a1472f80eb029a 0xf1c31386ef06b2) (w 0x350c32d865f174a 0xdb42118c130ac6 0x217c6d7853d0592 0x9bc345854910c6))) (q (q (w 0x20e4e7825f04d6 0x1e4462b84a710e5 0x20c41a4daf8cf2 0x99c4108a571b5e) (w 0x1b4106816a8107 0x93c0a685450016 0x30843778e5f01d6 0x18e4609835f150a)) (q (w 0x5ae32f865b0a7a 0xf1c1a080090e51 0x350c2b18cc50b66 0x5ac4288c430846) (w 0x1e445d68ba50cb6 0x213479a884f1a12 0x9bc2a484470106 0x9ac34582671202))))) (q (q (q (q (w 0x20e13787ed04be 0x196c31c87150b45 0x20a127c53d02d7 0x168e41b80838bd6) (w 0x30d417f8d9b1bd5 0x11843698d150242 0x180c1a047158a12 0x17c3678bed14c6)) (q (w 0x25d41b7855d0012 0x199c38a8e6d07e2 0x315434f86630cca 0x17ac13784470cf2) (w 0x212a38ac4a704ce 0xa3c4e087918db2 0x3c0c0d2828d03f2 0x208438a88350b1e))) (q (q (w 0x1a7c334866304ce 0x2a2402585eb14c6 0x129c12f82fb00be 0x164a17dc26b0106) (w 0x132c17d86490332 0x19942118341075e 0x17c53180090d3e 0x25c217dc5eb094e)) (q (w 0xf24225864903d2 0x298c54482fb065e 0x129c2f5844700be 0x20c13587150846) (w 0x14845d185a285f7 0x18441358715106a 0xbfc54481a11b1a 0x17ac62b844705f6)))) (q (q (q (w 0x68453e42fb894e 0xfc41fb8b9d1512 0xeba1a0c4230752 0x4a42b68c07078e) (w 0x129c1a0842305f6 0x2c144ba42fb8bd6 0x15b460383c70b66 0x183c60544cb8846)) (q (w 0x25c42c7c1e90356 0x19a62118b9d137a 0x240618582dd1045 0x20d412f829f0b46) (w 0x99c410826b0e2a 0xbec33d84cb0252 0x38d422385eb094e 0xf24513814d022a))) (q (q (w 0x9bc4b881e91816 0xbec33d86690996 0x111c041826b0e2a 0x298a265c4a70bd6) (w 0x108c323844b0342 0x7a42658eea8897 0xbec33d844b0c62 0x129c2f584470682)) (q (w 0x20c13587150846 0x112c2c7863083d3 0xfc448d805f0f66 0x1bcc2b2866705fe) (w 0x1c540f4867d1332 0x17ac0418447094e 0x262a0f4c82704d6 0x19e4137869f0d1e))))))) (q (q (q (q (q (q (w 0xd0613787f285f7 0xbec225c9871069 0x20d45fc87ea85f7 0x133c17d85090a16) (w 0x4a477985631042 0x9bc608842304ce 0x129c13581e90682 0x20c76d88270bde)) (q (w 0x30841e3866885f7 0x17bc2238bf706da 0xf1c2b14341894e 0x17bc22384230cd2) (w 0x132e33d83c7894e 0x199426781511399 0xf1c6848563046a 0x1a8c14f84cb0846))) (q (q (w 0x17bc0f48083106a 0x132e2d18827094e 0x158c2888c651025 0x1a7c3478a650846) (w 0x129c33c825f0bde 0x209c0f484cb04c2 0x19e46298da88997 0x133c47188628acb)) (q (w 0x108c1e3856306da 0x7a404184cb0aca 0x209c253826b0bde 0x3ae442743c79aae) (w 0x2184133882104be 0xd0444044a784d6 0x7a404183c7094e 0x20e2d182fb104e)))) (q (q (q (w 0x203217dcaaf12fd 0x208417d884b18e6 0x352413384cf0a16 0x20c12f85a304d6) (w 0x3522133c1e9104e 0x20c13388350a12 0x2582041c82703d2 0x1a3c52c41e985ae)) (q (w 0xbee28b8c2284cf 0x111c24a824f0591 0x2c4a5424f8d16 0xd06729845c8593) (w 0x154a1e3c7291b65 0x1a844e544a78a4e 0x2372265c6eb0c8a 0x83c64945658196))) (q (q (w 0x1b6441041438286 0x3da107c28f057a 0x176464542bd80aa 0x22f46668d068b1f) (w 0x176649883ae8b47 0x194c328857f0465 0x2440208ad28aff 0x1e61fa80791466)) (q (w 0xeba048c8491c55 0xb7446b45ef992a 0x30e06188208cd3 0xebc34fc41f12d1) (w 0x189c63e86ec8e2b 0x21262938b868e53 0x235e1d685411921 0x8c2111c2231041))))) (q (q (q (q (w 0xc3c0ea8de51eca 0x134c2aa494b8616 0xd242e5846c92c3 0x230c2d5899e88db) (w 0x41c38749759b16 0x1c3e0968de4820f 0xc3c5ea81b51ddd 0x2a4a4ccc29b173e)) (q (w 0x8e40d2499f9192 0xb1e16388208473 0x20820adc15b1041 0x8ec41040bf817e) (w 0x31e11580c68477 0x2082341c6831041 0x1a1c41046898d12 0x5860b088208d0f))) (q (q (w 0x2082473c8e71041 0xadc41042218442 0x58e0b18820856f 0xb42138c22b04e1) (w 0xb2c41042d18456 0x25664ac88208597 0x208215cc2b91041 0x23ac41049bd9682)) (q (w 0x23fe47f882091d7 0x2082062c0c51041 0x2bb441049cb95ea 0x289e64c8820939b) (w 0x2082519cb991041 0x325c4104a579aa6 0x87e10f882094b3 0x208253ecee31041)))) (q (q (q (w 0x8ac17e416982d2 0x146e28d882085fb 0x3d9a2b0c22b0ac1 0x8ac6064aaf8456) (w 0x2bd65f3882095db 0x2082585cb0b1041 0x8ac5bd4b41971a 0x2d3e5a7882096f7)) (q (w 0x30d2231c22b08c5 0x2dc410422b8456 0x59e0b38820816f 0x31ba11cc2391041) (w 0xb744c08adf1082 0x25b411f4821825a 0x545014327864e 0x111c443496d802e))) (q (q (w 0x125c46b4b8d9112 0x1b946d388bc9733 0x2afc07b4b9d8d46 0x2f9e74f8234973f) (w 0x27e247bcc1511ed 0x15c67f44ed89da 0x19241e0859493f3 0x294c1d743c18bfe)) (q (w 0x301e1b8808297f3 0x2e365c682611125 0x302e35b82210ced 0x8ea5bbc49316ed) (w 0xd0215bc221056e 0xd06245843d0d0a 0x344a5b0c69316c1 0x308c46d4c0d852a)))))) (q (q (q (q (q (w 0x10f42468ad89823 0xe7c0d08642986b 0x1b8c19685ed0c22 0xa7c6f785f1075e) (w 0x1f6c24986a30a42 0x20d429b843d0d36 0x10646338825106e 0x2bd46ca80e70a7a)) (q (w 0x20d20d0c25b0926 0x17c46814c4398ce 0xa7c007802307a6 0x310c21e832d1616) (w 0x10640ef825b104a 0x124c21e80e90342 0xebc29b88fa8047 0x10f434d87db0926))) (q (q (w 0x2e845fe40238046 0x1b621e9c35f0343 0x23ee4118835177e 0x19641e98c1103bd) (w 0x1064196843d1236 0x8c47d43d38926 0xcb421e8b0b18ce 0xeba1e9c3d30926)) (q (w 0x306457684870152 0x10f424986590cc6 0x2c1424240a987a6 0x124c50b80eb179a) (w 0x124c243892c8833 0x11f46a4435f86be 0x3064007847d86be 0x10f424984190cb2)))) (q (q (q (w 0x32a2242c3d30046 0x121c1d785370152 0x124c0068af5014e 0xd7a054c48507a6) (w 0x36c4059800f01c6 0xf4c23e40b387a6 0x2d42498c23001e 0x2d420c80b30152)) (q (w 0x8c21e80b30152 0x1eac22f402387a6 0x8c2308659142e 0x2a624983d3087a) (w 0x14dc65480ad0999 0x196c3ed80a9075e 0xf4c01184610cb2 0x2c92011c43d0926))) (q (q (w 0x5540ab86d90532 0x20bc41a82130466 0x216c1558a368153 0x20d2054c0a91016) (w 0x239c147883712fe 0x18e40548a611512 0x2c1461a853b0196 0x124c267850b013a)) (q (w 0xebc24380a719da 0x142428380e709f6 0x124c17788310046 0x8c28384fb075e) (w 0x35b465b40a9887a 0x2a22056c45b072e 0x121c05480eb007a 0x1f6c34d849306ae))))) (q (q (q (q (w 0x23a400740b3887a 0xd5c31c843d015a 0x124c29d80b318a2 0x2f5c21180a90046) (w 0x143458240238046 0x8b42fc40a989fa 0x1d1470e87b50e0a 0x8641da8a5f0e06)) (q (w 0x92c12385ab02e6 0x22f45628a950c2a 0x136c55040ad8b96 0x2ce4bf8a95117a) (w 0xa9405984ef12fd 0x38e79688808167 0x1baa073c1b904b1 0x55634986b50a82))) (q (q (w 0x30246eb8c5f1acd 0x35ec3be42598046 0xb8c76c42ef8dfe 0x2f34729435f85be) (w 0x10f42458d67187e 0x17345118866872f 0x15ca1e9c44710d6 0x26dc58f44198a7a)) (q (w 0x11f635184df08a6 0x12164fa8105163d 0x306a27ecc591035 0x15ce29e8a930786) (w 0x24223d5cd470ad9 0x38a2197c32f0bfe 0x206e27b82310536 0xa7c14e8d71112d)))) (q (q (q (w 0x2f541de85f891cf 0x24ca474c29f0d8e 0x58c2ca48fb9666 0x2dca50bc5e7125b) (w 0x7a42cd4a238bc2 0x287c0e2864083d3 0x7740f089a2838b 0x28de53a88908b37)) (q (w 0x37fa530cab91b3d 0x33aa544c297054e 0x318432387df07fa 0x2ec7cd4a938bda) (w 0x239e47388628177 0xe6a550c3c30a39 0x1a142f38909108a 0x10fc33884a50666))) (q (q (w 0xc1e1838c7f118e 0x156202ec05d073d 0x133c05d882d1ac6 0x174213842307fa) (w 0x35d463f8685017a 0xccc25285e1060e 0x204c4fe889680bb 0x1f4c09b85588177)) (q (w 0x33fc40140bd8fd6 0x33fc3fd43078fce 0x1562252c8150fc2 0x27f418347e79e6e) (w 0x129405e804d00ba 0x109c20883af0a02 0x1341fe83c30846 0x174199839b072a)))))))) (q (q (q (q (q (q (q (w 0x202a05ec4cf0bc2 0x24ac42d830793fa 0x30dc0558c170d32 0x54428e843f098e) (w 0x30941b785d30f62 0x2f434284690056 0x25f407d43958a92 0x319c08d44a58ab2)) (q (w 0x129208dcc9f0666 0x46c40184a5825e 0x174199880713fa 0x1fe2263c4cf0bc2) (w 0xe542638813094a 0x133c2f0805d0666 0x12962848a7a872b 0x174c263c1511771))) (q (q (w 0x228440a8c2506de 0x1ec61ca84a5017a 0x191a422c7c701f5 0x3ab41d7819b07e6) (w 0x16dc21185e10666 0x12fa463c7b30a0e 0x15d461344bf8666 0x13403688449213)) (q (w 0x141c4638909097e 0x2f43d887b30b6e 0x1b1225fc05d0fda 0x228c2c886a30be2) (w 0x1a1458388e50cca 0x141e011843d0666 0x131428e84c71ca1 0x17840348aed0a0e)))) (q (q (q (w 0x205408d88a119da 0xe5425f802300ba 0x33b40538506898f 0x5545be88a2814f) (w 0x9c2ca85f10c66 0x2a8426280a7001e 0x228440a84c7073e 0x12fc67680230236)) (q (w 0x29e2f08333072a 0x29c2f086f31065 0x29e05388328237 0xfcc60389651849) (w 0x111c74b836f071e 0xccc05e811b014e 0x1ecc28e40a78bc2 0x32ac338805f065e))) (q (q (w 0x29c1158463186e 0x29e02e83330d0a 0x19c42208f27018d 0x1a14053845d08be) (w 0x29e2f0805d0666 0x2f602f8c6b075d 0x19c421f800f065e 0x1a1422e8a3b06c2)) (q (w 0x31e05385e10666 0xebc007841119e5 0x236c61b411b8882 0x145428180bd0236) (w 0xccc2f080a7018e 0xd840348a2286c3 0xccc05380c70a06 0x2f40b4800e814f))))) (q (q (q (q (w 0x25e461b8be50ce2 0x2d042f086850186 0x3a063c333014e 0xd8619980a71682) (w 0x2f605e841b0505 0x5a60b4867111d5 0x5a419980bd06c1 0x1fea05ec5e1014e)) (q (w 0x368442843618fce 0x18f411c438f9ea6 0xa0c020804b142e 0x30dc5a08169001e) (w 0x178405380bd087e 0x358c3f0404b8666 0xff41b080fb1b2e 0x174025839b009a))) (q (q (w 0x2c2c26785b7018e 0x3c1418427087e 0x29c5a08169017a 0x175a025c3330bc2) (w 0xebc79b843f0186 0x30c5a740a780ba 0x4bc09b87d3075e 0x16f2053c333014e)) (q (w 0x174c76486330322 0xe342f083330d0a 0x96c43140bd8096 0x5a664e8cf4818f) (w 0x33e42ab81370fca 0x38144158df70a52 0x5a60b48cf88473 0x8e43fc87ff1bee)))) (q (q (q (w 0xff4246805d1c0a 0x54402580bd084e 0x18cc762423982c6 0x1f62141c6f116da) (w 0x155c09b87e505ce 0xbb412d82830a42 0x20ac4128cad07fa 0x1743f687930d0a)) (q (w 0x2f419984270bc2 0x20dc0b1804b091a 0xccc3c942398472 0x9c405385568507) (w 0x255c1768521098a 0x128c02e86ed0dd6 0x204c468880a86c3 0x30c2ac84e70fda))) (q (q (w 0x123402e8d05014e 0x133c4e48836814f 0x2012053c955014e 0x27242ac87e9026e) (w 0x356c09b87d8872b 0x84c5aa445d9526 0x20143f886a3193a 0x138c2a6845d0ffe)) (q (w 0x96c3e3890e88bb 0x1e4c2ab845d047a 0x29c70f83951ac2 0x12e40d2816d06c2) (w 0xebc2f8863d0c66 0x3ab44c485950cd6 0xff42f0805d0472 0xe4c208841b084e)))))) (q (q (q (q (q (w 0x123405e8333195a 0x173c40140a78096 0x1fe409b87de817b 0x12d205ec0bd0056) (w 0x3aa450b859102a2 0x178419986850bfa 0xff42ac84cf106a 0x123421380a7017a)) (q (w 0x104c416805d0096 0x12c24e841b0822 0x12c24e882c814f 0x2db46d68270817b) (w 0x8e6312839907e2 0x95a1b0c52116d9 0xfe1cc803f007a 0x264a024c0490f99))) (q (q (w 0x270c48a84bb0b56 0xb8c27184d31ab6 0x3542948cdf1392 0x341449580c28727) (w 0x264c0a883d50826 0x17841b88579187a 0x2d521cac04b091a 0x1a8c10980c91c3e)) (q (w 0x10464e484d309c6 0x3662209c0c312b1 0x14ac5c2854d16b2 0x2e8c30c839488bb) (w 0x324208845d0b46 0x204c6f7828f0826 0x133c27384e309a6 0x1743fc88971392)))) (q (q (q (w 0x17c405e804b091a 0x1fb21cac5fd0bfe 0xe542f8805d0726 0x16ac4574393817a) (w 0x35cc6ad89c3122a 0x14a41c9880301aa 0x178402e85fd072a 0x31dc4734393817a)) (q (w 0x5444958a16872b 0x178419983930b2a 0x10460a8892a8727 0x3954509854d1271) (w 0x3546ad82490caa 0x104e332875e8493 0x11760a88a7f02c5 0x117e025848d1055))) (q (q (w 0x692231cda10fd9 0x307c412804d0416 0x20d4124816d01ee 0x16542f884630fda) (w 0x117c01580a70bc2 0x174025848d017a 0xd8417342498666 0x20d4418845d104a)) (q (w 0x1fb40b185750cca 0xe4c05e805d0492 0x117c0158333195a 0x9241c988368493) (w 0x46e21f811a8493 0x26241b0c41102c5 0x2872124c2490bc2 0x1324659893505a2))))) (q (q (q (q (w 0x255c35a8503098a 0xe4e02e87ec85a3 0x8d221fc2491dad 0x3aa40158151072a) (w 0x12342f083330bfa 0xe621cac0a70096 0x18fc0cd820312e2 0x233c425419b8c92)) (q (w 0x283407a445d90b6 0x32c31283af0a2a 0xb440cc83ed0c86 0x5440cd845d12ae) (w 0x1a142c88ec90b2a 0x32b412480a70bc2 0x2f41ca83930666 0x1b0c41a4199887e))) (q (q (w 0x8ca0cdc4cf0d42 0x162c34286770422 0x17c422a81510336 0x66e02583950332) (w 0x272444b89b110d9 0x11740cd8695106e 0x12c2678249091a 0x10fc05e83950726)) (q (w 0x66e0a881990be2 0x36b429087c70aa9 0xebc11c862500da 0x19ac26784a305a2) (w 0x35845a185548473 0x8e6267848d0472 0x8e442d8eed1095 0x17fc0cd8ead1312)))) (q (q (q (w 0x10fc1ca81990be2 0x1741998cad0726 0x2f4053804b0bc2 0x208c4aa84cf0492) (w 0x92441141998492 0xbfc31284128337 0x18047ae85948473 0x92605385e10666)) (q (w 0xe6201fc049007d 0x5ec02f81f7008a 0x8940d886270406 0x29c2f08333007e) (w 0x66c12489570d2a 0x6440558256808b 0x66c12489570d2a 0x12c246804501da))) (q (q (w 0x8e41b7404980ba 0x2ac0ca83988157 0x1244c4867304ae 0x174199804501da) (w 0x29c025848d0bc2 0x66c12489570d2a 0x1142ba8186808b 0x66c2f086850492)) (q (w 0x1faa022c04b08ae 0x8ca024c8031722 0x2ec1a180ab93f6 0x358c07d804881db) (w 0x3b41cc88f5009a 0x17405a80bb0a52 0x544025848d014e 0x2f402288370bfa))))))) (q (q (q (q (w 0x17844c483330b22 0x2624013800f0d0a 0xa0c06340498bc2 0xe641a180ab112e) (w 0x20dc2fe804900be 0x1a144c4859102a2 0x2f405385e10666 0x12c24680450336)) (q (w 0xfc16a8db88093 0x2ec44b80b5001e 0x19940cd80a70bc2 0x20dc25a80270ce6) (w 0x12c2468045017a 0x162c0cc833302a2 0x32c1f640278092 0x14a437388d905aa))) (q (q (w 0x66c119864f004e 0x11441b81510092 0xb5401f4027817a 0x1fac05a86e7001e) (w 0x1a8c339866513fa 0x1240cd80a70bc2 0xccc0138ea91006 0x12c24687f90a52)) (q (w 0x1740228805017a 0x3044fe87ea8157 0x2f402e88030156 0x17619980271d52) (w 0x207c40c81691391 0xbba055c9fd1c3e 0x14a40978acb033a 0x2ac45b88af103a)))) (w 0xd0c1b78d3307aa 0x7c06083990176 0x21ba00fc0090022 0x31e16a82eb1b72)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,3173083187703512612868),(9,2213753419977885687813),(13,66527433515093),(15,1557204059501336680823223226381284006212214146800028131353),(16,123703179010133),(17,123709488275657),(19,69218862391227165331890229),(20,604184865318429938479321612437),(21,139102516093015),(31,4990047229548098434626918186107015),(34,9408870919018017628281),(36,69219342060636068517978165),(37,125908578640073),(46,69218862391218367359262744),(48,7674552683927042113669),(50,3689740663647176466457),(57,88859885128368867582066694),(58,85768416796697),(60,569512871704852527901645709457),(64,698236568946338024480699547666),(65,16711950408),(66,292768064196550681),(67,139104865656919),(68,15053115177380602298444),(70,270245116848054277),(72,122106193817057960648998944),(73,8412417925680925843484),(79,1270064574820999191),(83,1031441426683601017),(84,9335065932723656401095),(85,628943058947548181157240299573),(86,21104030033898617981571921893212233750),(87,7748474768760792842387),(89,314474552710811219017844899869),(91,9002970478055991173172),(92,65289410570969868984828037),(93,9298122869238288531509),(94,125908377215072),(95,117108257234996),(97,117108525670452),(98,117107988676660),(99,628938224535803051764848795712),(100,572025875844210733),(107,869299194305134752),(108,14942191480071398768646),(109,77072858387118536748621849),(113,139102583947348),(114,1148557008301678808),(115,468429893160804397),(116,7969961829224622252167),(128,16040190086),(130,59929558425677),(131,1193503383168974875),(134,631415919036265033522105000068),(136,9335016377178527531072),(139,83567179104280),(141,8449568168491773141124),(143,40878264097695863098152565067800059912),(147,1040457423105220809),(152,631423777755140872551546732710),(161,7674768878700193783944),(162,1013431976714281105),(165,1013430876934512785),(170,140203706245335),(173,11611185204),(176,11074052148),(177,15369281588),(179,127008962355252),(181,631423778013390785985061249224),(186,2140065532221906542598),(188,8486403099393105141824),(196,71939609694261269792940167),(197,8560329705974398378119),(199,8486403079601895841820),(203,9371648620262064889941),(204,1031445824998547577),(205,1031441426146574457),(206,463922444504342535),(208,4990007617582904262690735348285575),(212,220455974060076),(214,139650863194285),(215,74357129247075501365010585),(222,139104664338552),(225,68725852823612),(226,77078356160950272977076413),(227,77078282337941882249027756),(228,38388006895679902000422967),(229,127557309030589),(230,138554371768461),(237,572013781216280623),(239,1013427027905683604),(241,68723436609589),(242,77077322990138862961893481),(244,30225543850852327656562692),(245,1035932929870848134),(247,126459139006569),(248,1139536064412590180),(249,9408979023553902657756),(250,7121298993149788815517),(254,311992023466418580665611681865),(258,139103590424753),(263,106115556941879),(270,1787969186388189202),(271,9408979010356273111092),(272,12550823988),(273,12013690932),(276,74357940935334443680751763),(277,702645114753835061),(278,3837377671030823395333),(279,1842012383460196377),(283,261235719509737488),(285,9002857882567748780084),(287,55528894382085),(289,33249297426088228964261943),(294,69825297080375),(295,9408961001457536655560),(296,9408961001457536655543),(297,3173168776439746789401),(298,126457259958377),(300,1139534415213011132),(304,16979255381),(305,16711688244),(306,1139536614570762293),(307,9187491979034535583942),(312,1116998272919207989),(315,307028474806638644704122732566),(316,4685932415214894374937),(317,1315106070867517444),(318,10847144912743133528070),(319,571990141984759834),(322,10133643272),(325,1148553159809392795),(336,4685909879623900176409),(342,38385719337267581029810204),(344,37478951172067865758367772),(345,106115557081245),(346,76473782561670215486791873),(347,9002853371271070253108),(348,139100905914420),(349,139100905914525),(350,40133852315653),(351,9408911458012673679558),(353,139102986444973),(355,103915459944500),(356,100065759912069),(357,139100905775156),(358,1148557005885464733),(359,51682885181459),(361,140202699579488),(371,20937876489857849469331680205572841497),(372,4648863265240792809516),(374,140200686117036),(379,9371981927318366920809),(381,9335025395928023670917),(382,1139537709519003701),(386,9408812373322910736582),(387,6715317473098133323829),(397,626466576952128180762808254664),(398,311992325771687482215172071449),(401,139103590686933),(403,55531041890309),(405,802216581217963555740656402436),(407,1099004218328064201),(414,9150598488138068787264),(416,69219305198682468769243342),(418,1315106070330753028),(426,807168341448901064183173947460),(428,9408852906269715611783),(431,8523341871),(432,15369281591),(436,9408879935014238273736),(438,136904567431383),(441,1139537163924217958),(442,37480242588286357860892700),(443,8486403077402872586264),(449,572010485164662857),(453,604181237950603220591673122964),(455,117659958190103),(456,14831755346),(459,76473634920157584555679894),(464,12839492374438441771036),(467,224306412503116),(474,4686036001855420047430),(475,32946918298147842523758608),(480,1044961021390094500),(482,9408979012006950019232),(483,2843685336058001758363177606352028393706406021),(485,116561655931021),(486,1135037413527888044),(488,572025878663061551),(489,571994192466255506777087483968),(491,468430991934496847),(493,69827377635407),(496,38387453479846891496267846),(500,161084493905996),(506,126457260597391),(508,1787969185918369801),(509,1112515566226948150),(514,563003284902903825),(520,11073413173),(521,1148548762098712766),(524,9408852906269715587232),(530,70125999545369695016329352),(539,257522661627167865630718369801),(541,15052948535398095282194),(546,1148541614467260563),(547,2040039),(549,1134976931260276789),(562,1013430876934693071),(563,563017030140862524),(566,38387859348748909282779161),(570,14905424110857367175174),(574,314474552489400742840176648236),(576,999917878962077846),(578,37782326446712278703579180),(579,1013428127551529110),(594,9335047914476721348704),(595,436899747228942415),(597,631425893743940267971311108120),(598,1148557009576755388),(599,139096341798996),(600,4685909891720541642777),(601,8302025744948584440012),(613,631423777755100332456842076252),(618,468430990793498671),(620,1139538264443338925),(629,4685909891720541560857),(630,68725181480989),(633,12839492374438441811996),(635,4362559541),(636,74357940935342691024519315),(638,9150598488138068492316),(649,139103053717710),(653,9408979014205906165812),(665,797206957395509303),(666,4649007398023202455628),(674,105565935550637),(679,569512869970610849605818523681),(685,40136536694801),(687,1148557008704381089),(688,344406634034312806131769974052349738663989),(690,83017289097269),(691,8302034751048126046365),(697,77077323008161509956657305),(701,3800421132488084480022),(702,37782953708079925550268453),(703,55531981676597),(708,9076811516241478590662),(710,9335174023513430991036),(711,1071983719337238694),(714,1062977070777794724),(716,127008962699471),(717,61026586763311),(719,8322211925),(721,314474552378742799696000426028),(729,574473095154568256077478568134),(730,8302007727800288780421),(735,1148557008100057140),(736,563007134804615245),(737,8412616123098266935360),(748,9335065929974877372620),(754,8043753304171084284040),(759,65894058020277164241461384),(762,563017030409134125),(763,4575283477618826264620),(765,110016824845891427021455428),(772,1139548160047816861),(773,1139536614907035805),(774,631425288691045456954275774638),(781,13503588686185123004494),(782,20937592538597162213973322437239185426),(784,1044962121573064870),(790,9408979012007151345824),(791,1148541613930717359),(794,414377900197355526),(796,1103503968993730758),(797,79169199546393),(816,574474001627545014367587459225),(820,572017630178107414),(833,16980549684),(835,16443547700),(836,16443416628),(838,9335151509363719110844),(847,1139534415682797773),(851,9076843046387410395302),(854,436899746289295377),(862,68726724984883),(863,68727731888181),(868,309514329667076999896604573728),(874,139104060407996),(876,4026982453),(878,4685972948162437439538),(879,140203236532443),(880,50583239622709),(888,140203706269886),(889,136904768676053),(890,32946032813894958137516036),(891,213856219611140),(892,14351814601070975533060),(893,216055242866692),(894,85766269493301),(895,218254266122244),(896,50583239565348),(897,213858904293420),(898,222652312633348),(899,3318039),(900,224851335888900),(901,68916151235377859568246838),(903,292763115857354777),(904,3318025),(905,1139536614571811022),(906,9335065933273613664462),(907,3186967),(909,71335183677961896652873934),(910,139104060145843),(911,3219739),(913,3318043),(914,3350811),(915,3318049),(916,9408965512754483560623),(918,3252517),(920,3350821),(921,3186983),(923,3252519),(925,3350823),(926,216057927548972),(927,91880170278820815076270085),(928,217707194990636),(929,213861052039244),(930,222105241501740),(931,224854020571180),(934,180754056774254426252648775689),(936,27203708975705167923347472),(937,4612122914325856264217),(938,9408979014198187532320),(940,37479061866046405432672284),(941,77078356043826441867206806),(942,2361467000100808409132),(944,68725651234869),(945,3350847),(946,1139531116745236680),(947,247613700556333182251805229060),(948,117267612490728027745099781),(949,3252549),(950,544994935452770372),(951,3318085),(953,3252551),(954,3318087),(956,222657145061452),(957,14942268070955837972498),(958,217709342736460),(959,14647120165776485146642),(960,14757823148216879308818),(961,218259904036963),(964,9003056068993060839629),(965,3318097),(966,224307217989731),(967,216060880781411),(968,864791188308721717),(969,8560320682276428455989),(970,138544975421525),(971,32946955209650388519141380),(973,1139534414273028249),(974,3318109),(978,3318111),(979,442392),(980,1148541615004664012),(981,9335065929974407610528),(982,1148552610657673382),(983,2213848004917117108228),(985,1031448024021803144),(991,391851654649405462),(992,1044962122311188663),(993,436900846270685201),(996,9408884439714384060622),(997,140202833862860),(999,292763116058705949),(1003,16979533911),(1005,9076811512392852299977),(1015,37782474056700813969571856),(1028,76473265998790206305050800),(1037,30830006715620897325375494),(1040,14905541204447812886553),(1052,1652882090032988199),(1053,486445391383535689),(1054,10804731912),(1055,117658012532788),(1056,1819489987679600669),(1057,563003285574426692),(1059,123315045737117300424278060),(1060,436896997912944672),(1085,9335092958719265833160),(1103,702645111263600673),(1116,1062963875161890992),(1117,463924093772251215),(1118,69827377741886),(1119,16980295765),(1120,68726255427661),(1121,69825297276990),(1122,1062976521022120100),(1124,1148536666665394383),(1125,463922444504735766),(1126,3689546993467687747588),(1128,47832447057945),(1129,1148557008100319445),(1130,972891882211819656),(1131,77078097834465200302645448),(1134,34088551882774),(1135,1148557009912430812),(1136,76472675126447619791421493),(1137,6174728277),(1138,9408839395470833500310),(1139,66801047699544089108652085),(1140,110016861820443816769265708),(1142,35737685082141),(1143,76472675126447619791462453),(1144,1139530566318129309),(1145,495453140528439366),(1147,3542202751401538994252),(1148,106113677393944),(1149,2576168106353119658521862110281760),(1150,88255274455431388474875908),(1151,1148557007965921332),(1152,819724955532361760),(1153,1013428127551529120),(1154,6510272597),(1155,76472860107361945051013280),(1157,140204712845519),(1158,126450682822710),(1159,4295409688),(1160,1040449724912705683),(1161,106113073610776),(1162,572017632124526614),(1163,968384434159108228),(1164,119860794851527),(1165,9003024534998502449353),(1166,1139534415212847257),(1167,572024229194113079),(1168,8486529217774857560160),(1169,32989040255012),(1170,85766202163224),(1171,1253440),(1172,1139534415078359193),(1173,3691421732),(1174,1062977070777794612),(1175,139103590645948),(1176,1139534415481471191),(1177,3320765255823988736044),(1178,9408965499556988379308),(1179,76473634987712128990503090),(1181,1013428127953821748),(1182,1013428127551528985),(1183,468429891483115525),(1184,1035937873579024485),(1185,8302025742199201210521),(1186,563017030140936269),(1187,9335025395928627650708),(1188,121510330744989),(1189,27203708975713964955967520),(1190,139102986592444),(1191,139102986543292),(1192,139101979771037),(1193,7969952819276588228755),(1194,1499188),(1195,140200551833772),(1197,9297843613625530097688),(1198,7895931627206777421888),(1199,68725584355413),(1200,563003286044237856),(1201,69825498669118),(1203,1139534415481462938),(1204,9335065933273479381197),(1205,139103053660317),(1206,46732801024005),(1207,1148557008301629628),(1209,1010196854346423531748914176044),(1210,38387195238944507204976679),(1211,563017030140600349),(1212,7969952819276588228756),(1213,117108257235078),(1215,69827377725500),(1216,571992890495336480),(1217,571992890495352870),(1218,86321931657350),(1219,572025878327337013),(1220,8560320698775009566884),(1221,1139528367697231896),(1222,8560262144832491298952),(1223,9408884439714182652111),(1224,4686036000755103023164),(1225,4095636601008770613294),(1226,9408852910118341902540),(1227,40135865606151),(1228,562985691106353184),(1229,131404458352765),(1230,30226466255621554296102916),(1231,77077323008161510090875033),(1232,123315045723609250320875537),(1233,34088551882790),(1234,4685972942113311342617),(1235,35736074264598),(1236,571992890495377446),(1237,9298023790044271583285),(1238,436895896790343705),(1239,139104127500494),(1240,4685909894469454929945),(1241,3136297815087563980804),(1242,105007051874342),(1243,68727664648261),(1244,130857454665901),(1245,1148541614803247264),(1246,8117535783463230349364),(1247,140204578291884),(1248,562985691106377760),(1249,4685909891719534927897),(1250,83015275585544),(1251,1148557008301646014),(1252,69827377856604),(1253,1148557006153965620),(1254,8117535783463565893684),(1255,68723839262773),(1256,68725651284021),(1257,4686035998007666155573),(1258,2140029502323630850052),(1259,9335174023512558469308),(1260,55531511914569),(1261,604184865318429912086008791125),(1262,4464566976134219612168),(1263,74357940935341591244529842),(1264,1139536614907297996),(1265,10133700633),(1266,8412616117598292582454),(1267,2089231806845254059076751081005060),(1268,3726656680789526446105),(1269,4058752127208774164559),(1270,9408979022453585797303),(1271,4685909879624235933725),(1272,4685968442362645880865),(1273,468430989786751023),(1274,68726725247061),(1275,38387379737914290452594750),(1276,40134120775697),(1278,68725986730013),(1279,1139538264443338916),(1280,1071986469257322701),(1281,46733808017444),(1282,71333560125763489279221905),(1283,1044962122512638085),(1284,125350500278345),(1285,8412616117598762475574),(1286,864776896871931929),(1287,69825297104947),(1288,436900846605959197),(1289,391858252256043033),(1290,68725987008597),(1292,9298113844446847803421),(1293,328793011515498503),(1295,1148557009711120574),(1296,6715317457704702353462),(1298,140203236565127),(1299,1148557008569606196),(1300,30240126844950),(1301,75318694191126),(1302,117112149426308),(1303,15053106167432971141196),(1304,4706091021635264702561671072637064),(1305,968391031362986036),(1306,549493036447866899),(1307,9408979005957957517398),(1308,74355690162263947768733721),(1310,5132006768635977921441615959269429),(1311,4575283472122610548773),(1312,3394583758416938008601),(1313,1148541614467506348),(1314,1143983031003390005),(1315,36573806527539157284364295),(1316,4095636594410358423596),(1317,999917329071923353),(1318,1139547059529613432),(1319,9002984003701568995476),(1320,8523368657784918974599),(1321,130857454641328),(1322,292764215503224854),(1323,66498779337646440899985460),(1324,1139536614906896436),(1325,972895730301067411),(1326,118209782145156),(1327,38387490413869084560539692),(1328,30528513243084474560856068),(1329,8560302678878136598664),(1330,1139528367697477686),(1331,1040457422434017446),(1332,8302007727800557576352),(1333,2576175535504770962805170025103432),(1334,1013428677844263072),(1335,314470321470447071964445335577),(1336,896273507364388902),(1337,9076811516241478590614),(1338,140204712960188),(1339,463918595878494230),(1340,140204511650014),(1341,1139533865389334624),(1342,9408839381174766108724),(1343,562985691240636452),(1344,1148557009576632508),(1345,139103724937380),(1346,9408852906269715611798),(1347,544992186539229222),(1348,151045309478398148029513392132),(1349,140203236270257),(1350,8523409190730717003911),(1351,1139534415213011092),(1352,139101174472878),(1354,69827377872958),(1355,1148553159809417388),(1356,9298194926832661831741),(1357,9298059818841827450941),(1358,1148557009174143191),(1359,3837386691974577856580),(1361,77078356160941473930887350),(1362,28715308972093318854197292),(1363,9371972920119112179817),(1364,109959283810405),(1365,125357748330601),(1366,8412616117600708796470),(1367,7084410015748688412725),(1368,1013431976714764495),(1369,1148541614803321039),(1370,6174711827),(1371,14362312789),(1373,46733808074805),(1374,1148557009710989502),(1375,1787959290313760772),(1376,30238717452307),(1377,442420),(1378,34088551653395),(1379,609136020865056176127402901638),(1380,53332421550148),(1381,572010485097168925),(1382,572010485097603104),(1383,1148557008100319422),(1384,106115690905654),(1385,1035942826683719814),(1386,1035953272043544681),(1387,515042602433362833698198765704),(1388,9408812373322977894601),(1389,69826370822199),(1390,8302034753247149416649),(1391,69822679752751),(1392,807170154911494033511581073480),(1393,106113677893648),(1394,140204578554060),(1395,4648867771589467684908),(1396,38083524775852071021019158),(1397,1148541614467752086),(1398,5756068781163868618805),(1399,4021840607618468773892),(1400,69827176046639),(1401,69825296998447),(1403,8707800048278948495422),(1404,4685941425712012869679),(1405,1148557008771539137),(1406,3320778767723590647824),(1407,8302007728900606116000),(1408,21442154643463),(1409,1040453574143418569),(1410,981902929958609095),(1411,9076798001594171465878),(1412,122609573044256),(1414,563000535318634528),(1415,68725651284027),(1416,563003285440143392),(1417,468430992672219143),(1418,14646962521644095184919),(1419,3726656680789526233092),(1420,3837386691975651647561),(1421,3837386691975785865248),(1422,1148545463832150192),(1424,119688342051733960718024733),(1425,9076811514592278274183),(1426,255033179546553311831286497284),(1427,69825297129531),(1428,3837377684776262672452),(1429,1071983720276877513),(1430,1148544913740849353),(1431,468430992873545735),(1432,8560194582591139094664),(1433,572024229395554336),(1434,572025876515348512),(1435,108312969494662),(1436,3837359656632179695633),(1437,1148555359436914878),(1438,1040449725718405270),(1439,12953534641),(1441,105559626096665),(1442,572024229395554366),(1443,490947890895298597),(1444,69826370846779),(1445,5111771402567281864138860839272596),(1446,1148557009711014095),(1448,382843356084346909),(1449,4021840617514677665836),(1451,76473561142190688398115016),(1452,247727118711201797),(1453,571992890025566240),(1454,1044962122311065775),(1455,3837386693622905561120),(1456,9408839394920943370390),(1457,9372080965826292457557),(1458,3173159765939943784452),(1459,314465183056012789434441646124),(1460,68725584339012),(1461,76473561164703735578198173),(1462,1148553159809441964),(1463,563003284903239712),(1464,468430992873914404),(1466,4990022472863264961743147158880390),(1467,70126220946838673564442760),(1468,1148538315999994006),(1469,332153477494243710764112688966967449649205),(1471,572025878461554743),(1472,3557064723),(1473,1824027674583752780),(1474,1783495277937418316),(1475,436900846203641888),(1476,70126220825214540153864254),(1477,436895898267099168),(1478,9335088446873300566118),(1479,563003286044188704),(1481,1013428677710028960),(1482,70126220933327874010824743),(1483,9297978721614351212598),(1484,631423777459965944126303174809),(1485,123709488275616),(1486,38388006891177951707627582),(1487,1787959290313637892),(1489,69827377872990),(1490,9408974512256620175567),(1491,1148555360443285679),(1492,140204712829133),(1493,14631403599),(1494,1148554810553598168),(1495,3837359659931050475552),(1496,105007051874326),(1497,4612154448320548937801),(1498,549493036985049138),(1499,1067478469435760772),(1501,702645106901221398),(1502,1026935627428962436),(1504,463906499438460975),(1505,3837386691972967055367),(1506,2089231806845254059076751080964100),(1507,468430992672694351),(1508,9298194951023394496617),(1509,9408902454662783434928),(1510,9076811514592278274198),(1511,38388006931717495716503634),(1512,1148538315999994054),(1513,123709286195287),(1514,563017030878896181),(1516,88859885128365020432351286),(1517,4021840609816753848364),(1518,436900845800595473),(1519,1040455223410761924),(1520,436900846606229533),(1521,571992890830938144),(1523,46733271146501),(1524,10804731926),(1525,140204712960220),(1526,139105000005852),(1527,1044947826982265005),(1528,123709689569486),(1529,125907840344240),(1530,71939646349011352927617092),(1531,139104932782281),(1532,1071984269294420144),(1533,123709421158521),(1535,1148557007496159389),(1536,1842020078028251140),(1537,1044947826982125741),(1538,1031445275377049801),(1539,16711950537),(1541,77078097897519442973646900),(1542,1842040971433844782),(1543,1013430876867518665),(1544,66498890031621679220957318),(1545,1013431976379097248),(1546,6376087637),(1550,53328260309014),(1551,53330676228118),(1552,1013431976714756297),(1553,8117540287063193264261),(1556,9371959417022582866041),(1557,123709689569484),(1558,8449622214436684669076),(1559,140202833731774),(1560,1062977070776754213),(1561,1139540462862344349),(1562,1148536116775346377),(1564,9335178530960543547549),(1565,626467785877943291241995747504),(1568,1148554810553467081),(1570,9002984002601856114836),(1571,631423777164660360175984369734),(1572,8302034752697057943709),(1573,1044961014946766885),(1574,38387453493360987906490416),(1575,9076798002144061571207),(1578,1139547610493419735),(1579,1121530463204942039),(1580,8301998720048258031644),(1581,29319882602904070756810756),(1582,8302025744948584366240),(1585,4686035998007800373303),(1586,35737819324445),(1588,1139528917520195737),(1590,139101979516989),(1591,292768064666312729),(1592,8302025743848334164063),(1593,68723168157725),(1594,1148541614467653792),(1596,9408852908468806017232),(1597,1013430877136019657),(1600,2535603290772962783471769251069996),(1601,7969714099905612644361),(1602,571992890830938160),(1603,9408852908469007302810),(1604,1139529467276435661),(1606,571992890495352854),(1607,59927410679853),(1613,1148545462221480112),(1614,69827377405997),(1616,954848891298914397),(1617,9076798001594171441305),(1618,1148545462288638128),(1619,4990042282019735149658621567631494),(1623,7932955736241568268438),(1624,906210194384796718875747663942),(1626,16980295892),(1628,9335178535360133562461),(1629,4612122903329531928601),(1630,586853704731496090487578239174),(1631,423386197419933718),(1632,869299194304897169),(1633,139102583955577),(1635,38387896246746154290192452),(1636,589329584920792348176835461254),(1637,1148545463832068135),(1639,1139514613868953628),(1640,88859885128367218314625030),(1641,127008962560183),(1642,79171347292193),(1643,83569393803297),(1644,436884902009765913),(1645,113262516625542),(1646,572025878662783005),(1647,572025878663061566),(1648,563000534513369133),(1649,1148539965200146604),(1650,4685909879624235933721),(1651,84023517546405530666336262),(1652,70126220505421030774784055),(1655,9408979022453518598337),(1656,140204712976574),(1658,314474553005990655443782287404),(1659,76472970819351584565690561),(1660,572025879535558743),(1661,136897586798645),(1662,8523395679932775022742),(1664,38387896273771601955930159),(1665,563009331411779637),(1666,8449599694789079015572),(1669,292768064733552672),(1670,1148557009710751933),(1671,7933005263191407771796),(1672,1013430876934627488),(1674,1013430876733251744),(1675,140203236548798),(1676,954831846989373493),(1677,954875284611965093),(1678,1139538264174731440),(1679,139101979811997),(1680,9408915952815201378438),(1681,544996034964398118),(1682,544992186538844167),(1683,1139537713680285749),(1684,138542827626549),(1685,76473561164710336339083428),(1686,391859901187940405),(1687,70126220505415531538866201),(1688,77078356160945324436471965),(1690,463918595274121235),(1691,105015239254048),(1692,14811038588902268951642116),(1693,33539064520742),(1694,4058752127208774099017),(1695,53332421566486),(1696,459414994439020569),(1698,1139534415615705294),(1699,139103322218702),(1700,1013431976714739913),(1701,4686036000755103023157),(1702,31133160660864922755940356),(1703,572024227046481959),(1704,563017027993190445),(1706,1148538315932745878),(1707,2039860),(1708,563017029335531597),(1709,423386197419933721),(1710,14646994047942407692292),(1711,1139534415682314385),(1712,139652338819167),(1713,85771571437601),(1714,1013431975707672733),(1715,1139534415213011140),(1716,292766964148019217),(1717,84023517582450822507331602),(1719,4706091023448653364388929567383605),(1723,4027015221),(1724,1022438075987951764),(1726,9298194966416557285481),(1727,3763342978061292322820),(1728,8486529194685113376822),(1729,8486403093895547002934),(1730,140203236565158),(1731,1108016365720871095),(1732,2656412220204165152772),(1734,130856984846512),(1735,563003286044024861),(1736,1253430),(1737,572013781216305199),(1738,999917878961954963),(1742,314474552341826793549437788213),(1743,55531042127945),(1745,2039872),(1746,7896071240446439505981),(1748,1139528367697559616),(1749,68725181423645),(1754,391847256133115929),(1755,130857387729079),(1757,563005485268770889),(1758,105561505325109),(1759,76473634929166983102111922),(1760,869283243667718169),(1761,1008854149649326105),(1762,3210048751038498021398),(1764,14647264289761727758386),(1765,51682885427219),(1767,4685909891719199383577),(1769,572008833883758630),(1770,391851654649405465),(1771,1139534415213011077),(1772,30829859164184106292781062),(1773,1842007985816510510),(1774,240188478282967622498522669102),(1775,563003285440045109),(1776,436884902143983641),(1778,35737685041184),(1779,3689610048812018343940),(1780,68726725238869),(1782,1035941177416278183),(1783,69827377856572),(1792,549493033964593171),(1793,27204004159657834113449988),(1794,68723436593188),(1795,572024229798355023),(1796,454910296508039221),(1797,563005484866117705),(1798,572013783632502857),(1800,8412417925680926089244),(1804,68010268698601747599925408),(1805,8389091381),(1806,68726725271643),(1807,68726724976693),(1808,139104060407869),(1811,1139534415078629529),(1812,3763397025106856566790),(1813,1819524072808636460),(1814,123705863938112),(1815,563017029469773901),(1817,8523409194030192042134),(1820,554003234286264358),(1821,468430992672546863),(1823,436895897461628957),(1824,123616465476733266517180420),(1826,441403896880578610),(1833,1031444175731146949),(1834,68726725247027),(1836,13503588675189469765710),(1837,68725584339004),(1839,123709890871453),(1842,47834460512281),(1843,106113677393948),(1844,572024230267854903),(1847,1499200),(1849,563009883046584356),(1851,140204511649887),(1852,572024227247915055),(1854,436899746759057433),(1855,55529699713069),(1857,1139536614907257008),(1861,68726725025851),(1862,3726535069854014488582),(1863,562985691710447648),(1864,441397847553171511),(1865,1148544912062988454),(1870,571992890495377430),(1872,140203236565190),(1874,9335061411523855908892),(1876,1139536613296603300),(1877,68725986992210),(1879,1139536614571671605),(1880,20937105661722705870220209271324483606),(1881,14905541203348301398060),(1882,140204511649982),(1884,4685864843627626668057),(1885,10810242428942808555524),(1887,1148557009711014109),(1892,1099008066954502340),(1893,1139534415615606988),(1896,139103590703292),(1897,1819489987813892140),(1898,563009332753956893),(1899,1581110),(1900,524342),(1903,140202632208556),(1904,1581108),(1906,105565331103797),(1907,1139529467276009619),(1909,4706083596715148973401333604860080),(1910,563009333223759925),(1912,1008875041712513077),(1915,1819489987679658030),(1920,1523889),(1924,436896996973273113),(1925,10773348934746800275460),(1927,292768063793922065),(1928,1044962121103048879),(1929,1139544860908855470),(1930,436884902144081945),(1931,139103590645924),(1932,15089828479207433445385),(1935,37479061866046405432614940),(1936,37479061875055253954797596),(1938,2039862),(1943,139101174472756),(1945,472933491916029989),(1950,983104),(1952,1139536613296578748),(1953,75566055071195379099197597),(1954,1581080),(1955,9039904516195933970589),(1956,4295393304),(1960,1139521219596877924),(1961,100061396803607),(1962,1062977069368598703),(1963,1315106070464995332),(1968,8264843959344669401113),(1969,75566055071188231870718099),(1972,382843355815747613),(1973,1148557006959206557),(1974,1139544860908699805),(1976,584377824689800799288105926788),(1978,69825095983126),(1982,900799096821628960),(1993,12684025909),(1995,436891499951816733),(1996,85768417058849),(1999,88859885128365020432375862),(2005,15052980062794308763721),(2006,1253428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c05a80ab0175 0x20d43c980c7007e 0x17c4300805d003e 0x15d40138ea90b2a) (w 0x11402486650ce6 0x12c24685e10666 0x7e0cd80bd014e 0x262419781650235)) (q (w 0x1a1400f8d791a0a 0x25540cc85e10666 0x12c25188330336 0x9e4ab86ec803f) (w 0x245201fcf550571 0x24418540458a52 0x11cc06a82e48093 0x264c04484350ec6))) (q (q (w 0x17620387c28097 0x134c0dc8b3511f5 0x4e473c830f09c6 0x1a8c14f897f17aa) (w 0x24629289608113 0x5d2053c68b03e5 0x17443e440ab8072 0x2f60da89228177)) (q (w 0x280a063ce730e01 0x16442c9831702a2 0x4b406c882081db 0x99c591836a81b3) (w 0xc2a08dc68f092a 0x1dc457041659a16 0x2d24372873d0c96 0x2bc40e98e3882d3)))) (q (q (q (w 0x111c1d6811a82f7 0x61e30a8a948237 0x564218831907d1 0x1c042268453003a) (w 0xb8c0b789a28323 0x268c01a88dc82df 0x114c1d98a40832b 0x254439482ba8333)) (q (w 0x66e1d7841b0c06 0x1df20dcc1fb1bc1 0x1b0422941f7998e 0x15dc4ef8d44844b) (w 0x87c30f8aa303e6 0x2d3454e85bf0d06 0x253a11cc53d0d26 0x24c448342498a1a))) (q (q (w 0x25a41d742578926 0x20dc29e82679216 0xa0e24989310846 0x223401580831169) (w 0xa0c1b8889904c2 0x11041e3800e8107 0x77c48d822b0cce 0x39431783af1912)) (q (w 0x2ffc47f8cef1522 0x2934284896f093a 0x3bc13581bd0d5e 0x20ac45f84ae81cb) (w 0x20e141808301ca 0x1fdc25481490c59 0x1fe44ae83c481cb 0x152445f80e50056))))) (q (q (q (q (w 0x108c13340e58602 0x6f6249853d1262 0x8ae0728c071001 0x8ac0a4826d0955) (w 0xdc42a481bd01ca 0x984494888c81cb 0x201448e81491132 0x38a041c08301ca)) (q (w 0x244a071c8bf1c4e 0x38c3fc898b0056 0x19b42ae847e81c7 0x39636886d50cc6) (w 0x152407188f904ad 0x52624985d881c7 0x103c1ab85ed1979 0x6f601184930292))) (q (q (w 0x6f42f38a2b0739 0x121c48180cb0252 0x180c0a48357081e 0xad2071c49301c6) (w 0x303c31c80e50d96 0xd5c207853b1206 0x3cba072c0e30926 0x143436a828f0db2)) (q (w 0x38e07180e50292 0x82c6c640e5996a 0x3942848add07ee 0x1ac418986d28293) (w 0x5246a48d150a8e 0x142407180830db6 0x2fa2041c0e50d02 0x344429d823d071e)))) (q (q (q (w 0x2bb424040e38a12 0x14240718ab081cb 0x38c24f883281c7 0x38e071848b1986) (w 0x33dc68883130b19 0x3920a4c509093e 0x159c2b1846107d6 0x14ec6eb843d0916)) (q (w 0x524400802b0ff2 0x1424340894301c6 0x247465a40e38106 0x20ca072c7ed01c6) (w 0x38c414414984d6 0x6f62f1864881c7 0x8ae20a85fd040a 0x55c2c289970f2d))) (q (q (w 0x2aac18f892b0afe 0x2ca45304267905e 0xc7c2bf815708a6 0x394115826684db) (w 0x524071808307aa 0x209a071c083104e 0x82c68e40e58106 0x8ae2458931075e)) (q (w 0x3474041887b1555 0x2b52133c5c50416 0x82c68e826713c2 0x99e2e280e30106) (w 0x99c115832303e1 0x3942e280e30b9a 0xebc08d88328457 0x347404180e30456)))))) (q (q (q (q (q (w 0x1c4a133c5c50416 0xa0e1358a4d1a8e 0x1d9445684a105f9 0x225445383af0b92) (w 0x82c68e826b149a 0x8ac13382830b8a 0x39604180e301ca 0x14343018f930da9)) (q (w 0xc7c2bf85848457 0x24bc2f88827105e 0x1b6414780830daa 0x20a40718ecb01ca) (w 0x122c57f40838456 0xac41582590626 0x20e07181490106 0x38e3fa89d90ff9))) (q (q (w 0x362072c0831dc1 0x9b206cca1b158a 0x2f0c18f892b153e 0x268a0a4c2130ae2) (w 0x167a115c2e31a9e 0x14bc1f041c98392 0x1fd2133c3db0c26 0x132a136c7fd0b9a)) (q (w 0x137c4fa4283899e 0xb4616e8d4a856b 0x9f2172c0cd0df1 0xb9451480f70062) (w 0x9f67ab872b0e66 0xbae17180c91d65 0x2072177cb97109d 0x213a17fcca11432)))) (q (q (q (w 0x98444c43139442 0x844284319911a 0x9f2191c853109e 0x177c695427d8426) (w 0x2afc590432f8bfa 0x3ec07a8f9700aa 0x39412d88508667 0x37c001805886af)) (q (w 0x30345788b5a86df 0x2443bc83a70092 0x126351813b080a 0x44a048c911001d) (w 0x24c40741138a82 0x2e2c29a85548127 0xe4e421859e871f 0x19121cacd631059))) (q (q (w 0x19ac53c43b38786 0x37121e2c543131e 0x16e42dd834302da 0xd0c66543c781aa) (w 0xb546ea824b07c3 0x187c06a83c70826 0x34dc52943e98d22 0x31411d43ed8dda)) (q (w 0x9d613a8b4887ef 0x73a207c6230b1d 0xbb418a441b8412 0x10fe24b899e85db) (w 0x39a4220c3e31491 0x1eba22ac64f141e 0xbc185870f03aa 0xa7407d80f5061e))))) (q (q (q (q (w 0x135c2748b9c88af 0x117e24e85b488bb 0x1fea230ccd71059 0x20b2231c89f1ec2) (w 0xe8c298447399aa 0x17cc4db876c8747 0x128e60a8530890f 0x357c29b853b11e1)) (q (w 0x12ae01188288953 0x26ba25ac01f104d 0xac53244bb8a82 0x65431a44bf90a2) (w 0x131e0e18960898b 0x20ea264c4df08a5 0x17ec22745078f2e 0x2e2c5d787790f72))) (q (q (w 0x3bda286c31f1592 0x10c66d451d9782 0x2de34480b68087 0x29a2297c3731719) (w 0x1a4c46b4547893a 0x50e21081428abb 0x15ca053c679014d 0xbcc5d34567892e)) (q (w 0x15ce717859e85e7 0x2b1a28dc01f0a35 0x19fc5ab45858046 0x62631181888b17) (w 0x9a2c6c6931731 0x8c61d40278d2a 0x16de4af859e8b6b 0x5ea0b5c65902d5)))) (q (q (q (w 0xa7c681417b83ae 0xfde34483f683af 0x1fba2dcc5c71961 0x1a8c73c45bd89be) (w 0xfe366803e8b7f 0x291a133c34d04cd 0x58c2cb45c98ae2 0x1bc1cd45978d0e)) (q (w 0x1b4598439b8936 0x185468045cf8bda 0x166c0b885ae8ba7 0x176620383868baf) (w 0x38222efc5e30b2d 0x178618f883b044a 0x31c2c182251575 0x194c3608586844b))) (q (q (w 0x1d722c3c233046a 0x2bc411b45e7993a 0x8640ee8454846f 0x1b2222ac2470496) (w 0x70e2ac83d90386 0x39043e245f38aaa 0xd240fe85b9086a 0xf7c02541fd9a6a)) (q (w 0x33e44e18945049a 0x14a46318cdf07a2 0x17d422a404b8d46 0xf7e35182dd1cd2) (w 0x115607b80150465 0x8340c185db0349 0x81c0af81a48beb 0x186632a87668bf7))))))) (q (q (q (q (q (q (w 0x18b622783b90651 0x2c02317c42316ed 0xd1c28346339a4a 0x9dc08c8ab48c73) (w 0x265c17286f701ea 0x1966344823a8c7b 0x23614e808d08ad 0x2ad43824457825a)) (q (w 0x1cac00181588ccf 0xa6c383870301ba 0x8c41198ef70522 0x84c122824702e6) (w 0x19de26f8eec81bb 0x3042345c06f11a9 0x145c246894701d2 0x125423246c1887a))) (q (q (w 0x17fc19c85948d8b 0x17fc10581bc8673 0xec04b41bd883e 0x16a4514403b8136) (w 0x26e32880d51426 0x16a6401802b0fed 0x11a417e802b0a5d 0x1b26015887085fb)) (q (w 0x3da365ce1b0e79 0x308a019c033006e 0x140c08640379292 0x43661a803717a2) (w 0x3a057c10b015d 0x2cea02fc06900be 0x1754503410b85aa 0x17741ae8a308d9b)))) (q (q (q (w 0x11ce10684728ddb 0x21d237cc1dd1c51 0x5441974713803e 0x8c411988a1051e) (w 0xcbe33d8213139e 0x61a33dc01d1255 0x143d7418785be 0x2e8c71d8aa48e67)) (q (w 0x15c452f86e511e6 0x172c389475f8d46 0x22e2389c89d1242 0x1a4c68643eb87d6) (w 0xae41e187288ec7 0x1abc3018a810d9e 0x3d1c0f947298d06 0x1a4c2a085051546))) (q (q (w 0xebc31381548ecb 0x242c34987290572 0x1dc637088608ecf 0x2fac14784cf0a02) (w 0x1e5e53a87670ec6 0x1e5c1d78ba90ee1 0x242c5f5828f099e 0x1d9e53a87670ec6)) (q (w 0xdac25b80e11aa9 0x71436a47718aba 0x176c0aa83af0c06 0x1e5e48586930c3e) (w 0x106c04a814f05d9 0x1924134819f0346 0x1b541e183cf0416 0x22c3b186031a3e))))) (q (q (q (q (w 0x209434986af05e6 0xe346aa408b9216 0x3d4487414f96f2 0x5440a780cb1256) (w 0x109c03f8d630836 0x14043b885ed0c92 0xb0c10486050a0a 0x2b3c53c8ce31396)) (q (w 0x1d8c04583af0a82 0x1abc34e800f104a 0x2ec4567407f9216 0x19c2f2419f8196) (w 0x11e41d780eb0662 0x242c0cf854108f6 0x3fc06b40678016 0x347c38e8113051a))) (q (q (w 0x180c56786af0ec6 0x23cc0b9863881af 0x219c434886110be 0x3ac1d78ba901ae) (w 0x2b3c50f85410c22 0x2b541238a2905aa 0x2c485869300ce 0x2e06582130022)) (q (w 0x242c2a0808b075d 0x82c0ae81a480cf 0x9c403485ed19c6 0x12dc240408b8d3a) (w 0x7ac045836b16c2 0x242c34e8067159e 0x2dc454f8a3e80cf 0x2fe2045c5711076)))) (q (q (q (w 0x187c17a85db1e02 0x176c50040d799e2 0x3ae3018aaf0daa 0x151407585190f2d) (w 0x554678890b01ae 0x35e34987290c3e 0x1d8c54583b30da9 0x5541d7860301ae)) (q (w 0x21e206bc90b0c3e 0xd0c48b88f313b2 0x84c12380cb1aaa 0x240068ad103de) (w 0xb540aa861101ae 0xb0c2678acf1396 0x20a4417854119c6 0x150467182c30a02))) (q (q (w 0x3619088cc8013 0x191a06bc155075d 0x2f22075c6251192 0x162a07fcd7d003e) (w 0x17f4404892f1e82 0x1a9a089c2050ba2 0x1b420aec5db02fe 0x23820b9c6831e5e)) (q (w 0x346a0cfc85513ca 0x3c042c889ff1a3a 0x24bc5f682870cd6 0x8262f1867f0bfa) (w 0x574101856f17e9 0x2132143c5db0c46 0xb0e072828d84b6 0x2184072825b109d)))))) (q (q (q (q (q (w 0x17c47108e0885db 0x2134132870b10aa 0xbce76889fe84cb 0xe362f18163007e) (w 0x1b844ec82a70321 0x18041038648854f 0x178c49643b38bc6 0x14f41ac8ca6879f)) (q (w 0x6bc28f44798d26 0x1bc48b8a630662 0x1a4c29e85ed0d16 0x50422284230926) (w 0x2c1431282be835f 0x308428784ff075e 0xf341f542bf8a7a 0xbe452781e70676))) (q (q (w 0x292c07e800f0a8a 0x2acc21e8359088a 0x122c20c8aeb185e 0x16241f986eb0d6e) (w 0x7f207ec53d0d26 0x2ecc116838707ae 0x15c42e58349086e 0x394c2ff83ce83cf)) (q (w 0x23cc41c85b883fb 0x26e40e34331950e 0x11e20e3c61f163a 0x122c2c486f107e6) (w 0x21521f9c53d087a 0x106642788570bc2 0x204440c85e1102d 0x11160a38d64886f)))) (q (q (q (w 0x10fe21f858d075d 0x10447985fb0ff9 0x348431b86110686 0x14f462481551aaa) (w 0x2aec147841a8083 0x18042ca83170796 0x213c20c85e302be 0x10fe2b3843e8797)) (q (w 0x14f46178ae50ddd 0x51c0fa447b8d26 0x13ec29c856883eb 0x2c745298c2a89f7) (w 0x187c36f85db0416 0x107c30386448a0b 0x14661e083ae8a1f 0x147e0af86011189))) (q (q (w 0x108c27d87a90ad5 0x11ea27dc49d0a8e 0x14f46718bef0622 0x194c78543118bda) (w 0xc9c54f85068a73 0x141e06e8571063e 0x279a2a3c2131782 0x13dc5ac80f50536)) (q (w 0x1fd45e086d90272 0x1caa2b3c21310f2 0x22a2b4cf570c7a 0x21544f285919592) (w 0x215c405896b17d6 0x137c2f945b98d76 0x17ce41a85e5853e 0x17ee0ac872d0f6d))))) (q (q (q (q (w 0x14340e980dd1149 0x2fac16a89a3061a 0x1ab429084cf157a 0x17fe35d801b00ba) (w 0x834035813f0bdd 0x143440b87e30eca 0x17fc48586bb047a 0x1a4c632875501de)) (q (w 0x1434448413f904e 0x1aec00d813f10e6 0xc7c2c8413f8eaa 0x4fe09f8fac8b23) (w 0x1ae106806b0bdd 0x364409f85f31f59 0x189c15d8f98827f 0x178c2fe8a75038a))) (q (q (w 0x8342f741c58d26 0x20643f2804d0eca 0x13742a8808b0712 0xc7c48586bb0252) (w 0x20bc18f8ac913b2 0x714099813b047a 0x4fc00d882b0117 0x1d9403541c59b22)) (q (w 0x21cc40787dd1216 0x6c6c8823d038a 0x4fc099813b0252 0x4ee6ef883480d7) (w 0xc5c1e7406b80d6 0x1ac7d6413f8be2 0x2b547c98a7480d7 0x377c7d641c59f5a)))) (q (q (q (w 0x364403581c51792 0x16e47b5880680d7 0x203a0e2c3b11216 0xebc0e2884d1ed6) (w 0x6c415890b0aba 0x205c63686d8838b 0x38fc35d87550a1a 0x242c2ae83af0116)) (q (w 0x1d54448408b8ace 0x1fe444981390292 0x38fc0e285670116 0x1ac00d869d096e) (w 0x71639483ae8117 0x1436349890b0aba 0x1d545c5859103e1 0x1fe444988730272))) (q (q (w 0x12dc35d808b0a1a 0x22e035801b0d3a 0x279a2b3c4610be5 0x1ac2b345919bca) (w 0x4fc42a45678116 0x14d47058b691bd2 0x15541ec8b110036 0x1b6c4aa84df0ab2)) (q (w 0x25543f845b9904e 0x20d42dc81390bdf 0xc5c2b785968b73 0x1ff22cbcbaf1636) (w 0x382c5b48de9027e 0xe3a09fc01b0a6a 0x6c09f822f12e6 0x15541ec8b0d1622)))))))) (q (q (q (q (q (q (q (w 0x1fd209fc4df0ab2 0x15541ec813f1482 0x4fe26f8b110ab2 0x4fa1c7c31708a5) (w 0x1b6c2dc883508c2 0x22e035808b0ace 0x72c5f08521152d 0x18241e1818f0766)) (q (w 0x2fac53a890b075e 0x1a4c56a85c50d5e 0x172c439413f8aba 0x167c09f88930397) (w 0x8ea09fcddf1792 0x120c33a86710052 0xa3c3a38a550196 0x14841ec81c3108e))) (q (q (w 0x15545888b0d0ab2 0x118426f8b0f0d0e 0x14345e489551b06 0x58c4a085c50d26) (w 0x2b5434e84b7027e 0x9840e583728053 0x13241bd83b68397 0x7ec0e982451caa)) (q (w 0x211c3a382db061a 0x2c44586855907b2 0x8ee26f8b0f0aaa 0x2f244aa8d830a9e) (w 0x250409f80290396 0x1a7403584b70116 0x1ae25e8e448053 0xc3c18580e71da5)))) (q (q (q (w 0x22e1d38779181a 0x1d2a014c0291051 0x26640ea82010d96 0x39e09c8cbb1382) (w 0x114a014c0291049 0x4fe38082b51896 0x1f2a014c0291059 0x67c3578d310c12)) (q (w 0xb54042880b0a22 0x1a4c42d87f1138e 0x200c22b881c810b 0xdac7b18b74833f) (w 0xeb41d586b50886 0x8743a041cb8d26 0x876562830d13e6 0x2d3424b858d0e29))) (q (q (w 0x1a4c29e885b010a 0x14458980f6810b 0x85c0ac872b0dee 0x382411882350ca6) (w 0x6cc5f3825d0fda 0x7ca1bdc8311486 0x1b6404241f39d7e 0x822042c02906f6)) (q (w 0xa456a8bc91d7e 0x214413437b8d26 0xa4010882b06f6 0x18146a386d4810b) (w 0xa244b3437b9216 0xdec31383af0362 0x271c54e890b0492 0x214147883506f7))))) (q (q (q (q (w 0xa4010882b0052 0xc5c2f18792810b 0x21414f8abb0832 0x1afc2fd88e88757) (w 0x2f9c70489d1046a 0x21452181b3053e 0x1b641d543ad8052 0xeae042829f075a)) (q (w 0x2f9c0eb822515dd 0x213452181b31576 0xa7c01483ab0db2 0x844154085810a) (w 0x84042882a844b 0x351c10440858052 0xa441a82391216 0x2147d64239810a))) (q (q (w 0x181c03e81ce8757 0x1bbc0ad86b5075e 0x1a4c29e8c2f152e 0x189c14582f8839f) (w 0x110c27f8155190e 0x3292145c6930a7a 0x58c1e083af082a 0xb1c0e742f98bc6)) (q (w 0xf060428ac2875b 0xf0e30786250c89 0xeba1d5c3ab0fd9 0x359421482f90786) (w 0xc24094863b03f2 0x2a5c16a828b0616 0xeb21e1c6930a7a 0x201c1e182070a8a)))) (q (q (q (w 0x1aec014808509da 0xeac11c83c1047a 0x133c31284ca875b 0x10a41068145075e) (w 0x516094863b1aca 0xa2c0a2821d1061 0x8f4349853d05aa 0x2a5c10381ce828b)) (q (w 0x201c349853d028a 0x189414189ba828b 0x5120e7c3af082a 0xa3c15182a5052a) (w 0x21401483ab075a 0x95441382390782 0xa64148029044a 0x216349853d03e5))) (q (q (w 0x20920a2c1dd02e9 0x19ec22940298052 0x876134802883e7 0x52441a8767105d) (w 0x20d20a4c5cb0602 0x3b5c41881490a1a 0x178c28c4149904e 0x644417815107aa)) (q (w 0x84c6708dbb1256 0x3b5c26f855d0416 0x87434e84b70292 0x209c0148ee10052) (w 0x84c2b44149905a 0x2cfa10ec92b0db2 0x8e637783150d6e 0xdea12ac25b10b5)))))) (q (q (q (q (q (w 0x6f421b42838ec6 0xf2c178847b03ea 0x6ac10582551b56 0x524141853d19c6) (w 0x1040e741bd8052 0x23744d180cb02da 0x51c22281f505aa 0x1ffc4018c730fd6)) (q (w 0x338c0d5820b0d26 0x10621f82830a7a 0x442f186011ee1 0x17842228bc5105e) (w 0x268c418880702e2 0x370411c82d5158a 0x54441a8c731c36 0x10436c892b051e))) (q (q (w 0x6cc34981bd0426 0xa0c29e8ce303ca 0xa2008c0290292 0x4441340299dc2) (w 0x21d2008c8290052 0x6c482889d0b96 0x2fec41480111056 0x1d940cd40118022)) (q (w 0x216c014c6af1216 0x214c71f880b1bbe 0x97434980111096 0xa634980288083) (w 0x51e1098ce10909 0x4ec436814989be 0xa611e83710052 0x4401486fd1049)))) (q (q (q (w 0x3b7a014c82d0082 0xebc36a85410c0a 0x3dac166890b12d6 0x24d2020c7f11006) (w 0x150422184cd021e 0x242c26783af0eb6 0x20d455a8f6b0d5e 0x25b401780071046)) (q (w 0x10407a80fb0196 0x118440385e508d2 0x3aec78540419c7e 0x20b40208824821f) (w 0x7408740418052 0x43e226844f09ba 0x4ee34e823d04e1 0x1020cdcb1501e9))) (q (q (w 0x6ba014c0290276 0x30842b5868b0152 0x106249853d0846 0x1bd20d7c0110052) (w 0x8d455d84e9037e 0xa7c4e881d717ce 0x6f64858d468367 0xdc40d982bf033d)) (q (w 0x6bc29e8c21037a 0x1f6a0d7c0110052 0x133c72f844d085a 0x6cc4d586e08367) (w 0x6bc61084cf037a 0xa429e86930022 0x386c5ed81d68053 0x1b2c3a58201080a))))) (q (q (q (q (w 0x266466c830b03aa 0x20a20d7c29f0272 0x6c41540298052 0x22ec1dd899c8367) (w 0x10bc2db83930cee 0x6f65f3882b0b3e 0xa7c2cf8a371069 0xdc40de41bf851e)) (q (w 0x22ba0dec5c7037e 0x20b40de852f1bbe 0x89401480110366 0xa641488250052) (w 0x15c42e4835119a1 0x150410f8936837b 0x146c3948577075e 0x20d434986831216))) (q (q (w 0x5860b0800e837f 0x2dc20e7c9ad100d 0x3eb43f641e5802e 0x2e3c1ec8198843f) (w 0x87c09c82398ea6 0x4441681bf09be 0x6cc0dfc8250052 0xa2e1c785948507)) (q (w 0x1043f642a38be2 0x278c24140418022 0x31d40948391085a 0x14f424980411842) (w 0xa0c020c0110d26 0x13f46d28ed48507 0xa0c0d9437b8d3a 0x1fc4230823a8367)))) (q (q (q (w 0x10602081be8507 0x289c0dfc5c71121 0x1fea1c7c26106e6 0xa0e2bc8fad0506) (w 0x248448281bf1125 0x214c50a88508723 0xeae09c823a8727 0xe4c1d58e65111d)) (q (w 0xe442bc82830727 0xa41c7883512aa 0x6fa141c0410366 0x6fe13083730a36) (w 0xe4c3fd823b0fe1 0x20d42bc8fad08c6 0xa0c0df89550722 0x1040d980290022))) (q (q (w 0x20a40208225104a 0x216c177813e8053 0x3d478c80fa8083 0x386c1548de6827f) (w 0x53a0d9c6d91256 0x1bbc1d982d50aca 0xebc2a086b519c6 0x17b41058c9b17e6)) (q (w 0x3d14014414f8d26 0x1fc0058066837f 0x1b6c68f83af0012 0x52441a40098602) (w 0x82c64d83710012 0x20b40a780ef0bda 0x240e7882c8013 0x6fc01480111046))))))) (q (q (q (q (q (q (w 0x241473283228013 0x96c0df80091056 0xc4463a40098052 0xa40088009044a) (w 0x260148ee11052 0x17741cd83370121 0x2e533818506ba 0x1d02008cf33021d)) (q (w 0x11cc1f640298336 0x242c0aa83af14a6 0x187c34888350d5e 0x9743f640678bb6) (w 0x24778806680ff 0xc143304067904a 0x187c2c785db0936 0x246596867106ba))) (q (q (w 0x5260338ef1156d 0x524432890510c5 0x263c5f8406780ce 0x14f453c866b038e) (w 0x81c28741498dbe 0x19ac37580270f96 0x187c34881830b76 0x524112414f8bb6)) (q (w 0x19e00485db00ce 0x187c0aa83c5075d 0x154c3508e76830b 0x17c441a84df0d86) (w 0x2c743208afb07fa 0x82c30f85db105a 0x19c28280670012 0x1a1c4ed40678012)))) (q (q (q (w 0x35a0dfc57502c6 0x6fa06bc90b0e52 0x35c41a41bf8baa 0x38a06bc6910c3e) (w 0x26fc08540e389be 0x7e410382031bc2 0x14d46f485f10c86 0x2c441fe852107b2)) (q (w 0x1b6c09c87530aaa 0x42e26f85db0c3e 0x137c0df8fad01c5 0x38c04887ec81c7) (w 0x209406b84690216 0x246416800900ce 0x35e0488cb51069 0x2414085883f0ff1))) (q (q (w 0x35c004809100ce 0x612048c82d104a 0x82c30f85db14a6 0x19c770809081af) (w 0x38e5a681c48123 0x1b7c6c2819305f1 0x4a4092837a8217 0x8434e833d07da)) (q (w 0xa0420f863f0be2 0xf3475a81cd0512 0x26e40e3863f1e02 0x2e941d7841f14a6) (w 0x52407188350216 0x1a4430f85db0dbe 0x141404880670012 0x19e41480090122))))) (q (q (q (q (w 0x2461198c3108a5 0x277a071cc0b0361 0x10cc32b410b8442 0x2d1c15a41258436) (w 0x704361418589be 0x2e7c3a041938d8e 0x2f042c88c1e837f 0x2d820e0c1390426)) (q (w 0x7161a18379138a 0x21020e6c0570e99 0xb5c41141cf93e6 0x209c0ea8b6f1266) (w 0x27044cc830b098e 0x18466a421b853e 0xf5441a821b1f32 0x2b4c070836b001e))) (q (q (w 0x328c2418c4f07ea 0x19c21e86930922 0x1fc44e7880280c3 0x18603388d300c2) (w 0xa946c784e70385 0x20b4030821e8387 0x1ccc0e64061904a 0xffc5d7811f002e)) (q (w 0x1b6414881c0802f 0x216c0e0c13916b2 0x2ce40734225915e 0x6bc7028e1f0b06) (w 0x26646c1884d05d2 0x4e44e08cbb03aa 0x20b436d8225139e 0x896030806711a6)))) (q (q (q (w 0x8ee41a88d300cd 0xa066f680470911 0xa0e0b185e30349 0x12e402d85351ef9) (w 0xce478083af0506 0x58c2f18597056e 0x209c2e586890db6 0xcc2144c0670186)) (q (w 0x2c3c2ac8b0d038a 0x15c458d808b09a6 0x2dbc03386db16be 0xa220e2c5cb0272) (w 0xebc28181cb0502 0xce421e869308d2 0x72e0b180670bc6 0x1224023803d0505))) (q (q (w 0x48c1fb403d86ca 0x6ac53e80950132 0x6340f581ed082e 0x13402b82830faa) (w 0x3c040e5803d01f6 0x7144178163056e 0x209c4038b6f0186 0x1a24077843d0d26)) (q (w 0x20c409c81c300ce 0x18411d803d9046 0x214a023c82d044a 0x15c2ec4061860e) (w 0x207460e88028133 0x22bc47988a88247 0x202c046884a831b 0x70e09981c2838b)))))) (q (q (q (q (q (w 0x32c472849104e1 0x19c21e869d11ba 0x5b409841cb85aa 0x32c46e8a2905aa) (w 0x1a4c31583630912 0x712098c067087a 0x20920e2c80b025a 0x254c5824047808e)) (q (w 0x123401b810d122e 0x311c4184037986a 0x3e6418582d50d8e 0xaac3c884e70556) (w 0xdc41a882d100e 0x11c246847f0686 0x19c469843d0d26 0x1f545718078821b))) (q (q (w 0x82c13487ed0132 0x104420d40798686 0x18941d7860700fa 0xb5437786f10d6a) (w 0x1e424480cb11ba 0x10f41608823104e 0x1e63498b6d00ce 0x1e441a89fd100d)) (q (w 0x18203cc06711a6 0x184416a818d11ba 0xdc35a81550dde 0x11fc0658b050686) (w 0x123400f8b071806 0x2db441680790bda 0x10f4349810d0416 0x332203cc06711a6)))) (q (q (q (w 0x28a416a816d0826 0x294424180cb048e 0x2c0c21e86930922 0x1f6098821300ce) (w 0x86c4cc82db002d 0x4e414f8cbb061e 0x1f43f68825104e 0x10f434988351046)) (q (w 0x35c2ed861f11a6 0x1e441680671606 0x1f64e787f280f3 0x2d2a04ccabf1451) (w 0xdc52b822309f2 0x11fc2bb8917018a 0x123400f8a33189e 0x1a24469843d0d26))) (q (q (w 0x19c03c8047021b 0x26fa023c0791dc2 0x187c59d841302ba 0x19643378b3a8263) (w 0x5560ad8545058e 0x6c415b80af02c1 0x34e424481d106ce 0xc340b28ac50196)) (q (w 0x1a4c09882d501ea 0x19c0618689087a 0x30c02a805702aa 0x70c50d880701f6) (w 0x87c412882708c2 0x234c06b88351046 0x1e40238b031f5a 0x5e2023c82d00ce))))) (q (q (q (q (w 0x7ba03cc047044a 0x19c0238079003e 0x63c1598a0480f3 0xce4312842b13fa) (w 0x18040af83b30c82 0x234c07f85c515aa 0x6ac10580670e26 0x1bba057c69316da)) (q (w 0x32c58286b51762 0x2c1c5f7847f1b02 0x2db4057848d003e 0x171421e869300f2) (w 0x5e203cc04700ce 0x3eb41bb803d1dc2 0x234c07f8079021a 0xf603380470e26))) (q (q (w 0xdc4fe8e111031 0x1a4c246801f08fe 0x19c46980ff087a 0x3c3668aaa80f3) (w 0x1244528848301c2 0x19c581843d0d26 0x1f603e87f081c3 0x11c42685cd035d)) (q (w 0x436033803d1606 0x2d6441385cd03d1 0x29fc4e081b51976 0x384230807d021a) (w 0x8ec0338b0301ae 0x2cea03ec047007a 0x16640e5817f0c1a 0x17344338d850aea)))) (q (q (q (w 0x171403e884b10be 0xf458180d7008e 0x38a03ec82d00ce 0x36142ba816702fe) (w 0x10f43448aab01c3 0x1f4071c69300ce 0x19c023803d1606 0x14d402e80e6807b)) (q (w 0x1a4c36d8469002e 0xc2c0ea8067087a 0xa7c2638999061e 0x19c52587ed16de) (w 0x19c5258461104e 0xf4737803d0476 0x48c4504017905a 0x15642738bba808f))) (q (q (w 0x1761fe80671496 0x21943fd808d1029 0xe54023825b00ba 0xcd4034839f084e) (w 0x3654065800f006e 0x12345838c4f08fe 0x10f434980170bda 0xf40338a4b11a6)) (q (w 0xddc0d78178802f 0x1c4c03c8941015e 0x19c52588d301fe 0x20b2023c017007a) (w 0x9b420982d51976 0x36142dd88350b86 0x187c06b8b030306 0x1a4c00b85c5008e))))))))) (q (q (q (q (q (q (q (q (w 0x19c01e8a4b11a6 0x2dea00bc03d12aa 0xf342a282690592 0x3c0407583eb0bc6) (w 0x2acc375850b0d6e 0x11e40b583f30c4a 0x2bac01188d3087a 0xf634985890916)) (q (w 0x252023c5db0291 0x5345bd807700c6 0xbc45258f010766 0x2bac01e82f512ae) (w 0xfd41f9816b1736 0x1a4c2c4835915a6 0x11c23c8ab30a16 0xf62458023087a))) (q (q (w 0x68c19f80250129 0x293c0a682f901d6 0x1adc06280fd1e02 0x1bac285803d1dc2) (w 0x2b4c1d486251566 0x11e42c2816b07ea 0xd642c48b9b008e 0x234c00b80230916)) (q (w 0x5e033843d0d26 0xebc41a8ba900cd 0x9600b85430a82 0x68c323403d9dca) (w 0xee01d80970202 0x5a023cf450079 0xec0a1405d85a6 0x10841058ae300f6)))) (q (q (q (w 0x27f45ee88070faa 0x148401e805d008e 0x5c2a18541075e 0xf603f803b804a) (w 0x25840ea83ff0ea1 0x3c5418789990aae 0x14f4412829f08c2 0x150c2a083af0762)) (q (w 0x14845ee80ef004a 0x14f4416803d002e 0xee01d825b002e 0x10f424880bf1889) (w 0x176c5e5403d8d12 0x7f40718ad4808f 0x5c2a18541075e 0x15c4045405d80ce))) (q (q (w 0xf24023883116be 0xff41ff820d137a 0x3df440384cf09a6 0x11840e185550aae) (w 0x1744128823105e 0xdc41d8853d0a42 0xec0fe803d004a 0x5c2a18541075e)) (q (w 0x20b401d895500ce 0xec77080170a7a 0x22846348814804b 0x263201dc29f053a) (w 0x124441385ed00de 0x150c2a083af00ce 0xf63f68025002e 0xe7a023c025104d))))) (q (q (q (q (w 0xff407d804d0bda 0x123401e85210aae 0x150c2a083af065a 0x11e0238067002e) (w 0x25e4608841d0341 0x12341968515006e 0x4dc41388070faa 0x15041d78693025e)) (q (w 0x19c01e80470a86 0x14f44168025002e 0x65c4464017802e 0xc340bd8dda806f) (w 0xf66f28e2b0616 0x1cb41fc827b1701 0x25b42958b8514c2 0xdf44d9404780a2))) (q (q (w 0x20da02ec55707fe 0x193c11b4063802e 0xc7c18681fb1e16 0x38ac1488ef70642) (w 0xf46f2894b06aa 0x249c5c58acd074e 0x2e145c1872d0ee6 0xf62958b8b08d2)) (q (w 0x1a66c882dd0989 0x249c01e854b0a56 0xc3201ec0630fda 0x1de45b38e2b15e6) (w 0x2b342ab83ff1bca 0x3c7c36c40779716 0xc7c4fb40799256 0x33042f887fd05aa)))) (q (q (q (w 0x200c1628c33125e 0x1dc49387f30fa2 0x101c1ff84cf0b7a 0x18c01e85570aaa) (w 0x2cd40248236807b 0xf601e882880f7 0x2e2c234804704a5 0x18c023c05d01f6)) (q (w 0x2e2c07d805500a2 0xf6413803d1052 0x156402ec4e1100d 0x1c0447e86e080fb) (w 0x18d4000880713b2 0x1de4397807d0a96 0x18c292852b1716 0x1dc492407d807a))) (q (q (w 0xf4031807d1422 0x18d41ff855880ef 0x1445c58047006e 0x5c03b80fb00aa) (w 0xde4138829007a 0x151c2cd8dd90db1 0x26a416e80350dd2 0x2c9c1098c8d1256)) (q (w 0xf6234854d1b22 0x118401e838300d1 0xf601b80630a92 0x11e171859b0dd1) (w 0x209c3f6803d124d 0x114c33d86fa807b 0x84c0ca8d6b0e32 0x6ec0c84069956a)))))) (q (q (q (q (q (w 0x99442d407793b2 0x1f626784df04b6 0xe0c38080770dc1 0x5c41b8b4300fa) (w 0x87203bc03d006e 0x3c41c48321063e 0x4e42a884df04ee 0x1f649586d90426)) (q (w 0x2ad422989d90019 0x265c0dd807d001b 0x1dc36c892b00fb 0x209c01e8115006e) (w 0x3e6448740779052 0xdc03a8077006e 0x1f4407407580ee 0xf409786d90466))) (q (q (w 0x1dc01b80750426 0x5745b540379052 0x162c33f85fd09b2 0x216c34b8575007b) (w 0x1d62e28aad1b06 0x17f403bc4d916d5 0xdfc087407d8cfe 0x2845c0844f0b02)) (q (w 0xbc4b680070866 0xdc09c80f501f6 0x10203fc7a708d2 0x171455680750d76) (w 0x10603f8e6f006e 0x38fc405825d0fd5 0x17f42ba80ec80eb 0x234049818f0cfe)))) (q (q (q (w 0x3bc5068ddf033e 0x1d62e2830100ea 0x184425811310b5 0x1d47378aad1b06) (w 0x10601b85490082 0x1a5c2ba803d116d 0x5c17b8aa71bbe 0x27fa01ec0370b8a)) (q (w 0x2f2433f85fd0d1a 0x27c2030c5c515aa 0x2b7c0ee830d0a9a 0xa44030859d1c52) (w 0x1b640a881bb051e 0x654034892b099e 0xf416e89d31352 0xf6020803708d2))) (q (q (w 0xc0401e80ef04e1 0xf6020823d0d3a 0x2092030c96b00f9 0x3203acf45007a) (w 0x2a9c4cb8a8316c6 0x6ec0a8887f05ee 0x1f636c82130466 0x1934126822b0eb1)) (q (w 0x114c227854d09be 0x8cc0dd867b16b2 0x9da03fc6d90426 0x172c395847d05ca) (w 0x8cc0dd827d1eae 0x1fc55486d90426 0x45401e807500fa 0xf60208037002e))))) (q (q (q (q (w 0x63c40e83611505 0x1d663289d30126 0x36ac04885fd1791 0x171456a818f09c2) (w 0x20d42088a8280fb 0x1fe109807d1556 0x1d403f8cdd1249 0xdc020803d00c6)) (q (w 0x1fe4d6809280eb 0x2a0c13e82ff03e5 0x8cc0a8807f0af2 0xf403e859d00ea) (w 0x20a401b80410426 0xf613a8758806f 0x1061188f210465 0x24ca03acb1301bd))) (q (q (w 0xa3c14d89511756 0x13dc14786d30d62 0x19e47b681d10462 0x20cc12f88230426) (w 0x1f626784d109ba 0x176c2fe857500ed 0x14ac30986e880ef 0x18a43c483ae80ff)) (q (w 0x22e32486410cd6 0x1f42f586f31051 0x12ec053407d9066 0x2232046c90b11be) (w 0x204414e808d13de 0x133c12f831300ba 0x315202ec83300fa 0x174247807d8bd6)))) (q (q (q (w 0x33ec419405d9066 0x3b202ec05d106a 0x2362ba85d10bfa 0x2a3c5cd812104b1) (w 0x24e63d811a8123 0x174416849500f9 0x17602e882c812b 0x4a441b829f1201)) (q (w 0x97c20f8c790ada 0x12543628093075e 0x133c04a883500ba 0x6b4557405d9066) (w 0x1a7c49884b28127 0x17602e8da2812b 0x22e5f685fd0115 0x223204bc95b0fed))) (q (q (w 0x17441940a196c6 0x22e358808a80bb 0x29e29b853b0681 0x2be14c82a90e81) (w 0x122c28480a70129 0x14440488208814f 0x347458285b4817f 0x16ca062c4931262)) (q (w 0x8340a640a98152 0x8bc4b183a681af 0x2f12071c13905ba 0x39e1098ac509ee) (w 0x1092075c9d91105 0x276442740ed80da 0x261c45740fd90aa 0x1c1428e40ff9162))))))) (q (q (q (q (q (q (w 0x3ec066805519ca 0x4e450d88b701ea 0x20d2080c9d10426 0x261c43e410d948a) (w 0x112c451411b90fe 0x123c03e810c8243 0x22bc14789d6821b 0x111c458898717c6)) (q (w 0x1fc1178faa8247 0x22dc16e8e7d12c6 0xa3c4eb829f0272 0x3c9409c81230db2) (w 0x346441a4123821a 0xa3c5f1884c8263 0x377c43e89d704be 0x4e4091887f10e2))) (q (q (w 0xdb4197410d821a 0x48c12f88528247 0x4363f6836d021a 0x111c07f810110b5) (w 0x97c08d8837130e 0x221a07fc48f00fa 0x38a080c8a513b2 0x40403f8e7d0802)) (q (w 0x97c22380fd05ba 0x155429589e880ff 0x4e403f887710e2 0x22aa03fc10d01fe) (w 0x38e43f888d13b2 0x1fe08680ff00fe 0x19f403e8c570241 0x21d207ec5eb091e)))) (q (q (q (w 0x1f424a889b01d6 0x1f603f80fd021a 0x1f441a898701c5 0x1fb4086807f01fa) (w 0x1f679e805d1066 0x209a03fc5eb0de5 0x20a2071c8291412 0x1fc4eb828f0dc2)) (q (w 0x38a075c07f0262 0x17479e80eb00fe 0x21441640e39066 0x1b8444140858cf2) (w 0x21441a829f049e 0x174071807f0bd6 0x1f6419807d1e7a 0x1fe5228bf71069))) (q (q (w 0x3cf2042c0231059 0x20cc03e805d00fe 0x2fdc0988f3c80bb 0x20cc03e85e90de6) (w 0x83456b80ec80ff 0x534021854500da 0x31d41288a850dde 0x1a3c15f84230a7a)) (q (w 0x2b6432d85e904d6 0x10e24c8c410cbe 0x174021807f1059 0x20cc137883300fa) (w 0x3541098eb08087 0x1f651a8bc480bb 0x12b203fcf1103e9 0x142c6a440e3859a))))) (q (q (q (q (w 0x1d047158f0e81d7 0x13c02986ff0e0a 0x19c41c58d78809f 0x60c74987ad0b76) (w 0x3b62f686950c3e 0x3532071c51701c5 0x3544e184551a7e 0x3f629482cf0426)) (q (w 0x32fa021c0431055 0x116294804514de 0x3fe79e8dc30085 0x208a045c08b17d9) (w 0x3ae441b40ff81fe 0x10c33e849f175a 0x20a479e88330bd6 0x20cc12f882301fe))) (q (q (w 0x10c696882281ff 0x20cc12f80ff1e7a 0x21fc00f88aa8087 0x9bc02187ec81ff) (w 0x1dfc0fb40439066 0x138c269857d0b06 0x84c4bf8def0d46 0x4bc19941019246)) (q (w 0x69c0bb8d3a821b 0x1d5c37d82af0e6a 0x6ec13b82e5019a 0x26671480988237) (w 0x1a8c14c822b015e 0x8fc0dd810d0236 0x48610989970466 0x286c04cc0990e81)))) (q (q (q (w 0x4c60ca8e288247 0x47e5ee8521023d 0x22ba0a1cf691575 0xac409414986e6) (w 0x2b9c6ae414d903a 0x84c3b08ce10e82 0x56e293861c82ab 0x218a0afc69707f5)) (q (w 0xaa404c416186ae 0x6fa0b5c6d9132e 0x1543d7417f9c36 0x222a0c6c0fb00a2) (w 0x379c11a419185da 0x2ac2d741979aee 0x58444b40ab8b5a 0x39412d885c82c3))) (q (q (w 0x202c4fc87d881cb 0x68635e8230833f 0x367a0d1c1c51095 0x110454a41ab8c9a) (w 0x2a520d6c75d117a 0x327452f893309aa 0x172c1338e0d076a 0x6fe0218e1b0692)) (q (w 0x1a6c6eb8a5d072d 0x20b4090882e8387 0x54441a83011506 0x47a0e2c6d91256) (w 0x20c208fc137080e 0x9e441641cb838a 0x22020e5c1cb104a 0x7a60218883006e)))))) (q (q (q (q (q (w 0x7ae02b813701f5 0x20d20e5c1cb1045 0x1a7413881ed8106 0x68a0f9c1cb0086) (w 0x244284819f0296 0x162c505414b8916 0x52c4278265099e 0x7cc428885b10ae)) (q (w 0x224a0cfc3710396 0x10a0d1c8b1004a 0x7ce41581cb80c6 0x19c45180371131) (w 0x18c41541f58086 0x214400b885c83ef 0x67e0cf81f283f7 0x2e040a885f50fa9))) (q (q (w 0x1340288055000e 0x8f40f580fb01ea 0x3e45b2838483d7 0x20b409c81ea81f3) (w 0x7ae0cf88311cde 0x1a045bd80930ac1 0x24412c85091bae 0x10f424583710386)) (q (w 0x60c36d88350127 0x20c412d823d02be 0x20a4477882e8387 0x351c1b8820903fb) (w 0x20d42ed81830c42 0x67c0f588310386 0x1a044f641c39056 0x176c0e588971132)))) (q (q (q (w 0xdc402181a303ea 0x22c400b88928347 0x223447788aa83d7 0x18840498d470412) (w 0x60c44c88b704b6 0x7ac2ed814f0d32 0xdc40cf81c30346 0x74c40d40938086)) (q (w 0xb744d48981032a 0x714411414f8426 0x574030419f9062 0x4342cc8575101a) (w 0x67c42588650b86 0x1a5c2e2804306e2 0x145c03b40619062 0x4e423181d11136))) (q (q (w 0x26a40a789971036 0x18441186810426 0x24c41880430b9a 0x2cdc7644061906a) (w 0x17f454182270316 0xf4c2e18dbf0aea 0x1a0434b85c506e2 0x1b342fa87e2829f)) (q (w 0x2745c0800f02a2 0x14842448367000e 0x1541c080cb0aae 0x3ec07a804d00a2) (w 0x10f434b85cd0272 0x62e021855b047a 0x20542ba8b5d00ed 0x28e4289818b1136))))) (q (q (q (q (w 0x20d43108681029e 0x1a5c030818304b6 0x20c402185cd0b8a 0x232030c82b0126) (w 0x228444d80778cfe 0x225c03b8890811b 0x1840f4808d006e 0x20c402185cd06e2)) (q (w 0x1acc78040618126 0x2edc5de86cf0c92 0x359c2848dd7014e 0x17141b8882b0d02) (w 0x162c104408d906a 0x17341b8882f029f 0x18404688350086 0x3a82030c0931062))) (q (q (w 0x224453c836907e2 0x23641b80170d5e 0x23445b8025112d 0x9602185cd06e2) (w 0x23645b8017112d 0x184021802503d5 0xbf441a40258126 0x96021802500c3)) (q (w 0x1dfc3c083a51cb1 0x24c001816a8127 0x2bc0d487830cae 0x1b2c3de86d90532) (w 0x1a8c11580c90426 0x334090810082d7 0x186a080c0430b9a 0xed41c38b8307b6)))) (q (q (q (w 0x5ae224816a8243 0x14401c87c50241 0xb841758e290e8e 0x173408088dd1452) (w 0xb44064844902d6 0xe635180430456 0x24ac26f89970019 0x3241b8803903d2)) (q (w 0xe65ac8122801b 0x208c012800d1059 0x20b40448e6e801b 0x6b2006c025001a) (w 0x38a44da41019c36 0x386c4cb8121862a 0x399c5cd4123841e 0x4820b5c549104a))) (q (q (w 0x399c70d8997051e 0x152440686d90416 0x1a8c11580c918e6 0x82c0914121804a) (w 0x2094351822b0192 0x3416881211c5a 0x266c03f400d804a 0x34411407f8c8e)) (q (w 0xa12090ce6f001b 0x84410b8caf07f2 0xb6464e82310e82 0x20c40c18d4b05aa) (w 0xe12091c29f0b7e 0xfe42e68e8d0066 0x1d045ed82170b06 0x16fc64e8231046a)))))))) (q (q (q (q (q (q (w 0x25fc3518bd5077a 0x20aa0c5c043053e 0x9400681210246 0x4866a08822801b) (w 0x3274080400d801a 0x36737800c8203 0x20b2091ce1b0315 0xb640c5419f8112)) (q (w 0x36012800d1a96 0x62e437801710c5 0x7ca02bc057023d 0xb6c01c411f801a) (w 0x33640da8cbb05ae 0xe609c829f14fe 0x68e44780171145 0x486412825b0241))) (q (q (w 0x386c17441ad823e 0x26640e1c1d5036b 0x4e401c8cbb19b2 0x34012882d053e) (w 0x3441b4039835a 0xf1c16a8d16801b 0x6b630f86911b6a 0x19ac5fc8207004d)) (q (w 0x60c6c385bb174a 0x187c36f81ad1046 0x20c42ed800d0d22 0x9408f86bb0072) (w 0x144c0458630801b 0x17f4320864907de 0x3a42012c6810bc6 0x9e56289631c06)))) (q (q (q (w 0x1e40208231127e 0x15c45e1810d0426 0x10c10985cb15f2 0xdc2248025105e) (w 0x2094415882d0416 0x16740218371106a 0xbca012c6db001a 0x9476c40398bc6)) (q (w 0x202c1ea82a6804b 0x99426785111a8e 0xdc412d814b0322 0x954021800d0b96) (w 0x96012882b03da 0x22e24585090129 0x960f980251049 0x2ecc32b84390ebd))) (q (q (w 0xaf459281b30ae2 0x172c57c80c90d46 0x272204ac0430426 0xe24200855117b6) (w 0x2afc078867b047e 0x2be43a0819b012a 0x78c06482130b96 0x1694035410d8086)) (q (w 0x2f6c70e89c91746 0xe241a384030ef2 0x4f433d823f070a 0x1c9c0cd8abf01e2) (w 0x386c3a28741012a 0x32410985cb15f2 0x3b5c086804318e6 0x128a012c025001a))))) (q (q (q (q (w 0x2a5445e87a50c26 0x2092035c75d0e8a 0x27c2012c1f3004a 0xd1c2d5840b0746) (w 0xfe433d8389070a 0x2f143c587a50336 0xa4477b81c10e82 0x1b644d48ac50376)) (q (w 0x84c57c82dd1256 0x256021855b0b96 0x15c469186dd1bc1 0x1cb43a58f0b0402) (w 0x10c3a0873d02ea 0x5ec16f8de081e3 0x85c05180f0821b 0x156c0c680070522))) (q (q (w 0x1446f280f5012a 0x43409c80fb00aa 0x2c4a078c0430b96 0x37c0008d250a72) (w 0x10c2e583f901ee 0x964414411f8e5a 0x18e40a5c835105a 0x1ccc785828f00e6)) (q (w 0x47c0018005042e 0x1d04383872d0e6e 0x9400685cb0e8a 0xdd40a540058086) (w 0x1934354828f1632 0x1ba437283090c96 0x172c30a817b06be 0x94006845701e2)))) (q (q (q (w 0x3c404a80050086 0x20ac006802509ee 0x201c0488834800b 0x20d475781fc80e7) (w 0x2aec2268317099e 0x195441680731052 0x10c00685cb0462 0x115c002829b1056)) (q (w 0x48c006802501e2 0x2f044f34005804a 0x140f940258426 0x1ce25f885a800b) (w 0x6fc04ac4af1069 0x3c602185cb0036 0xcaa088c11110d9 0x1cbc37b876f00a2))) (q (q (w 0xd40a240518e56 0x195469e85b114ee 0x172c0ac82330ca6 0x2c9201ac0430692) (w 0x24ac36c82bd0376 0x47e70d8d3501aa 0x194c69e81450b61 0x7411a82330552)) (q (w 0x172c0008055070a 0x1560218e1b0692 0x48e1548c8f0341 0x79c02a8051006a) (w 0x6c1a48e1b023e 0x2540218d350b96 0x3c402185cb0036 0x1de2002c00d000a)))))) (q (q (q (q (q (w 0x3e5c5658b83170e 0x1600287ec801b 0xd636c81bb1255 0x3c4a006c1330019) (w 0x17f40ae871b0a02 0x1a5c2ed85990aea 0x3212028c1130d02 0x215202ac29b017a)) (q (w 0x213442b88511656 0x1f9459587e2812b 0x3a4205ec7dd0fbe 0x15343c784530ef6) (w 0x2d6433d87350e72 0x268c0ca8d7f02ee 0xb8436c8525158a 0x5467340f1849a))) (q (q (w 0x8c40ac82170002 0x2a2436c4113846a 0x47e1098c1d047e 0x8fc02081950235) (w 0x4ce109892b0db2 0x51610a82970461 0x52e07a802f01f5 0x220a0acc161111d)) (q (w 0x39445141618322 0x3960468159002e 0x5d607d8b591b11 0x3d407d814b06dd) (w 0xb7409889a882ef 0x226c2ee862e82f7 0x2546db889110ee 0x36dc0368876831b)))) (q (q (q (w 0x1b604a818d017a 0x268a014c4f70051 0x1b6401483030262 0x2b04466402989ee) (w 0x4bc08f814b16b2 0x3c403c40959256 0x47204ac0950266 0x2e1408484e500e2)) (q (w 0x4bc0cd81750e42 0x46c0ab882e80e3 0x5bc3548ac500e2 0x69c115804705c6) (w 0x1b640a88a83012a 0x20c400282131256 0x256146885e80e3 0x1c641a80711db1))) (q (q (w 0x2f62908b951345 0x21d2078c2591059 0x1f8208ec85f0106 0x50c18b8bdf0b9e) (w 0x11a08fc35d0256 0x1d04065835f017a 0x58408f819b01ea 0x51436c828f01e2)) (q (w 0x11e08e835d0bb6 0x2f60b58ea501e1 0xc9c43380831135 0x1dc13b80d10236) (w 0x2f40b086d91256 0x20d44188213008e 0x219412d8852808f 0x49c1058eea80ef))))) (q (q (w 0x124c0118423104a 0x176c04a835d00ee 0x1c40ac8047121a 0x11e02181f7000a) (w 0x1222038c9e31679 0xc5c4a683991612 0x8c422784cf051e 0x1c10b80a3156a)) (q (w 0x52c026896d0196 0x1c441480fb01ea 0x209c41a835d0bb6 0x9e4418882b02be) (w 0x718272 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,10201145397),(3,3173083187703512612868),(4,140203169316985),(5,1040457422434017433),(6,14942434710188626288669),(8,2129893194443746015421660999860261),(9,2213753419977885687813),(11,17114521721),(13,66527433515093),(15,15369674953),(16,123703179010133),(17,123709488275657),(18,2089249138912682918077506036883460),(19,1416230726913161521475881956690836822366928900),(20,30830006724629745847599129),(21,139102516093015),(25,4764934151),(26,3691421741),(27,7933054824775393484853),(28,139103590383780),(29,554662125221656728397125492789),(30,314474250737466603459238527004),(31,76473118375285377283366964),(32,37479061875050856176795676),(33,983093),(34,38387195238940656766492694),(35,376371252406686792866381266969),(36,4686035998007196393489),(37,38388006918203397829484569),(39,2576026969399917085296580452556809),(40,1139537714687434945),(42,571992890495377453),(43,609131486839312320218980884497),(46,311987186397950438711348264985),(47,13490077833),(48,5608368711288796930101),(49,14429438073),(50,3689740663647176466457),(51,17114497145),(52,27808467073957205939494936),(53,172884213672596778408614625709326139244588),(54,4827785444798545587967083126636560),(56,2576173059624692374021974239125529),(57,963870384137904182),(58,688326097714452092432729432082),(59,123151745286198),(60,37479061852533957752897564),(61,2576175541549400006823023527428128),(62,1360485669730347099899032106072221965416079364),(63,4706091024355089452191815587324029),(64,698236568946338024480699547666),(66,118211795820640),(67,139104865656919),(68,4686035998006323879961),(69,1139534415682789589),(70,1134976383652405334),(72,1139534415213011101),(73,8113946876473259188664908760375314),(74,109955995140150),(75,9298113859840010592280),(76,2068949397241713069117246086889476),(77,3800475183379724541977),(79,1270064574820999191),(80,9372081013107238641757),(83,1139536614907371733),(84,42041541450294679814041758599604732105),(85,272378244514564304673461092396),(86,21104030033898617981571921893212233750),(87,1783494176009527342),(89,314474552710811219017844899869),(91,959370085729984564),(92,65289410570969868984828037),(93,1148544913942257870),(95,9335083949321189130397),(97,117108525670452),(98,9335097460120071250096),(99,563009882509713444),(100,572025875844210733),(107,864788446039998616),(108,314458835273050539804672106521),(109,77072858387118536748621849),(110,2089335803178282607419073229078552),(112,77078097897522193027973172),(113,9408979022452310335645),(114,58335319934425313177157696),(115,2089249140121608737693235998302212),(116,7969961829224622252167),(117,1013431976244879517),(118,77077544387103693200613524),(124,17281708413189619858397408972308021252),(126,314467903397401871777993760793),(127,1144031411797000264),(128,38388006918185253673017390),(130,59929558425677),(131,1193503383168974875),(133,74357940935341591244529716),(134,38387232159455900179226649),(135,2028481146425487663301924743430181),(136,7896071222853985009728),(137,5923151929154449035817516712427545),(139,83567179104280),(144,459414995043000345),(145,8389042221),(146,549493036313665555),(157,864774699459469365),(159,1842020078498029585),(161,382843355278876701),(162,3959857181),(163,4612100396327182458933),(164,1035945570361876582),(165,2147688455),(166,7896165816038547464220),(167,9335092958720138313928),(170,2555893122877587100591103934668804),(172,963838496421363776),(173,1405098050160273728765800054509012618500579346),(174,135255434215599),(176,954831297166606400),(177,15369281588),(178,35738289020960),(179,127008962355252),(180,21103725755664602350500046195415957548),(181,1013428127953059868),(185,1139548160517480500),(187,688374454119930267909618868240),(188,8486403099393105141824),(189,314467599985224731469088669740),(191,309501634506926831462938378244),(194,563005485268770853),(195,572025879065534511),(196,8523427190833897922695),(197,864760405808562240),(199,8486403079601895841820),(200,1013426472713093184),(201,68727664771117),(202,34088551882759),(203,3689619059859698057220),(204,3394583760066339667993),(205,1787959292192882713),(206,463922444504342535),(207,8264713370898394423321),(209,1008875593884500054),(212,220455974060076),(213,67626743799881),(215,4612136431720801411097),(218,38085775287635713286586412),(220,3578961118363446878225),(222,3635421659530673657595164001299102036666875929),(224,3800466164085841895449),(225,38085775287635713286610988),(227,1148555909259911376),(228,4685909891720541708343),(229,14429438005),(230,22064704196075979767169033),(231,1000286987614219289175777484829),(235,68726725025845),(237,572013781216280623),(239,1013427027905683604),(241,68723436609589),(242,3837386693620959092741),(244,8265096218099816497205),(245,1035897191648772182),(247,126459139006569),(248,1139536064412590180),(249,8456421429),(251,8456708182),(253,819724409534857270),(258,139103590424753),(272,12550823988),(276,74357940935334443680751763),(277,572024226576769071),(278,3837377671030823395333),(283,4686022465765891211280),(284,37782510945685360687185945),(287,55528894382085),(289,33249297426088228964261943),(292,139103322087612),(294,69825297080375),(299,1139534415212912800),(304,16979255381),(305,16711688244),(307,572025879065714767),(315,307028474806638644704122732566),(316,4685932415214894374937),(319,571990141984759834),(321,1031421082832273460),(323,9076838511993269559364),(325,8707908163809546305621),(336,4685909879623900176409),(337,8560320664683168890965),(342,38385719337267581029810204),(344,37478951172067865758367772),(346,68726725288021),(347,9002853371271070253108),(348,139100905914420),(349,139100905914525),(353,1139534414206214216),(357,139100905775156),(359,51682885181459),(360,4686036000755102965813),(371,20937876489857849469331680205572841497),(373,14905541237433698803765),(375,9298113876332685008950),(381,9335025395928023670917),(393,7822239228153448603702),(396,1144053407936053374),(397,626466576952128180762808254664),(398,311992325771687482215172071449),(403,55531041890309),(408,2555883222985489329609869976092716),(418,1315106070330753028),(438,136904567431383),(442,37480242588286357860892700),(443,8486403077402872586264),(454,9335083947121696170036),(464,12839492374438441771036),(467,224306412503116),(474,4686036001855420047430),(475,32946918298147842523758608),(487,129757741613108),(488,572025878663061551),(491,468430991934496847),(493,69827377635407),(495,38388006918205595376345110),(496,1148545463831027751),(500,77077581330136376671658009),(502,631424986976139923055492735008),(508,1787969185918369801),(519,1040449724912885926),(541,15052948535398095282194),(554,238718269719232517),(555,35737684910105),(558,38388006891179600975142974),(559,1013427027636887685),(561,1008892088639037473),(562,1013430876934693071),(563,563017030140862524),(566,38387859348748909282779161),(570,14905424110857367175174),(574,314474552489400742840176648236),(576,999917878962077846),(579,4612235524109293625421),(594,9335047914476721348704),(595,436899747228942415),(596,9335065929423309217937),(597,123709488177236),(598,1148557009576755388),(599,139096341798996),(600,4685909891720541642777),(602,15369674824),(618,468430990793498671),(620,1139538264443338925),(629,4685909891720541560857),(633,12839492374438441811996),(635,4362559541),(637,1148541614333436064),(642,140203236532417),(643,1159778960949688970269853354096188220183347206),(655,127008962683053),(665,797206957395509303),(687,1148557008704381089),(697,67076048461901),(701,3800421132488084480022),(703,55531981676597),(707,4612154448320213196836),(709,9335092958719869878472),(716,127008962699471),(719,8322211925),(721,314474552378742799696000426028),(724,5608368711287790272536),(731,6107619413),(735,572025876515356719),(736,563007134804615245),(745,4686022491058282971183),(747,3837386691972967079983),(751,125909249589300),(755,314474551271816547086895587374),(759,83566508015640),(763,4575283477618826264620),(773,1139536614907035805),(780,30226281761146573642842116),(784,1044962121573064870),(790,97926681156481205154676740),(791,8560329705424642711688),(793,4464575992127285305351),(797,79169199546393),(812,7859159749997756579892),(819,1824008432324231172),(820,572017630178107414),(829,37936842579973),(835,16443547700),(837,972891882211819673),(864,9335020892328396513437),(868,9334953287748799856712),(870,127008962683013),(876,4026982453),(879,140203236532443),(880,50583239622709),(886,69823436044575708728975496),(891,213856219611140),(892,4095636583414302564358),(893,216055242866692),(895,218254266122244),(897,213858904293420),(898,222652312633348),(899,3318039),(900,224851335888900),(903,292763115857354777),(904,3318025),(905,8486511197329034125408),(907,3186967),(911,3219739),(913,3318043),(914,3350811),(915,3318049),(918,3252517),(920,3350821),(923,3252519),(925,3350823),(926,216057927548972),(927,91880170278820815076270085),(928,217707194990636),(929,213861052039244),(930,222105241501740),(931,224854020571180),(943,2576175536109455283082613892792364),(948,117267612490728027745099781),(949,3252549),(950,544994935452770372),(951,3318085),(953,3252551),(954,3318087),(958,217709342736460),(965,3318097),(966,224307217989731),(970,138544975421525),(973,1139534414273028249),(974,3318109),(978,3318111),(979,442392),(981,9335065929974407610528),(983,2213848004917117108228),(985,1031448024021803144),(991,391851654649405462),(992,1044962122311188663),(997,140202833862860),(999,292763116058705949),(1003,16979533911),(1054,10804731912),(1060,436896997912944672),(1103,702645111263600673),(1117,463924093772251215),(1118,69827377741886),(1120,68726255427661),(1121,69825297276990),(1122,1062976521022120100),(1125,463922444504735766),(1128,47832447057945),(1134,34088551882774),(1137,6174728277),(1139,66801047699544089108652085),(1142,35737685082141),(1147,3542202751401538994252),(1154,6510272597),(1163,968384434159108228),(1164,119860794851527),(1167,572024229194113079),(1169,32989040255012),(1173,3691421732),(1175,139103590645948),(1176,1139534415481471191),(1177,3320765255823988736044),(1181,1013428127953821748),(1182,1013428127551528985),(1186,563017030140936269),(1194,1499188),(1201,69825498669118),(1205,139103053660317),(1206,46732801024005),(1210,38387195238944507204976679),(1211,563017030140600349),(1213,117108257235078),(1215,69827377725500),(1216,571992890495336480),(1217,571992890495352870),(1218,86321931657350),(1222,8560262144832491298952),(1224,4686036000755103023164),(1225,4095636601008770613294),(1226,9408852910118341902540),(1228,562985691106353184),(1232,123315045723609250320875537),(1233,34088551882790),(1234,4685972942113311342617),(1235,35736074264598),(1236,571992890495377446),(1238,436895896790343705),(1240,4685909894469454929945),(1252,69827377856604),(1254,8117535783463565893684),(1255,68723839262773),(1256,68725651284021),(1258,2140029502323630850052),(1262,4464566976134219612168),(1269,4058752127208774164559),(1271,4685909879624235933725),(1278,68725986730013),(1279,1139538264443338916),(1298,140203236565127),(1300,30240126844950),(1302,117112149426308),(1303,15053106167432971141196),(1308,74355690162263947768733721),(1310,5132006768635977921441615959269429),(1316,4095636594410358423596),(1320,8523368657784918974599),(1324,1139536614906896436),(1325,972895730301067411),(1329,8560302678878136598664),(1333,2576175535504770962805170025103432),(1334,1013428677844263072),(1336,896273507364388902),(1337,9076811516241478590614),(1340,140204511650014),(1341,1139533865389334624),(1345,139103724937380),(1347,544992186539229222),(1350,8523409190730717003911),(1351,1139534415213011092),(1354,69827377872958),(1356,9298194926832661831741),(1357,9298059818841827450941),(1359,3837386691974577856580),(1365,125357748330601),(1370,6174711827),(1373,46733808074805),(1375,1787959290313760772),(1376,30238717452307),(1378,34088551653395),(1381,572010485097168925),(1389,69826370822199),(1391,69822679752751),(1392,807170154911494033511581073480),(1396,38083524775852071021019158),(1399,4021840607618468773892),(1403,8707800048278948495422),(1404,4685941425712012869679),(1406,3320778767723590647824),(1408,21442154643463),(1417,468430992672219143),(1419,3726656680789526233092),(1421,3837386691975785865248),(1431,468430992873545735),(1433,572024229395554336),(1438,1040449725718405270),(1442,572024229395554366),(1448,382843356084346909),(1449,4021840617514677665836),(1452,247727118711201797),(1455,3837386693622905561120),(1471,572025878461554743),(1472,3557064723),(1473,1824027674583752780),(1474,1783495277937418316),(1476,70126220825214540153864254),(1481,1013428677710028960),(1485,123709488275616),(1486,38388006891177951707627582),(1489,69827377872990),(1490,9408974512256620175567),(1492,140204712829133),(1498,549493036985049138),(1505,3837386691972967055367),(1506,2089231806845254059076751080964100),(1507,468430992672694351),(1510,9076811514592278274198),(1511,38388006931717495716503634),(1513,123709286195287),(1516,88859885128365020432351286),(1517,4021840609816753848364),(1523,46733271146501),(1536,1842020078028251140),(1538,1031445275377049801),(1545,1013431976379097248),(1546,6376087637),(1550,53328260309014),(1552,1013431976714756297),(1556,9371959417022582866041),(1558,8449622214436684669076),(1564,9335178530960543547549),(1574,38387453493360987906490416),(1580,8301998720048258031644),(1581,29319882602904070756810756),(1582,8302025744948584366240),(1585,4686035998007800373303),(1586,35737819324445),(1588,1139528917520195737),(1591,292768064666312729),(1592,8302025743848334164063),(1593,68723168157725),(1600,2535603290772962783471769251069996),(1601,7969714099905612644361),(1606,571992890495352854),(1614,69827377405997),(1626,16980295892),(1628,9335178535360133562461),(1629,4612122903329531928601),(1639,1139514613868953628),(1640,88859885128367218314625030),(1641,127008962560183),(1644,436884902009765913),(1652,70126220505421030774784055),(1656,140204712976574),(1658,314474553005990655443782287404),(1660,572025879535558743),(1662,8523395679932775022742),(1671,7933005263191407771796),(1678,1139538264174731440),(1681,544996034964398118),(1683,1139537713680285749),(1684,138542827626549),(1687,70126220505415531538866201),(1690,463918595274121235),(1693,33539064520742),(1695,53332421566486),(1696,459414994439020569),(1699,139103322218702),(1704,563017027993190445),(1707,2039860),(1708,563017029335531597),(1709,423386197419933721),(1712,139652338819167),(1716,292766964148019217),(1719,4706091023448653364388929567383605),(1729,8486403093895547002934),(1732,2656412220204165152772),(1736,1253430),(1737,572013781216305199),(1742,314474552341826793549437788213),(1748,1139528367697559616),(1754,391847256133115929),(1758,105561505325109),(1764,14647264289761727758386),(1765,51682885427219),(1767,4685909891719199383577),(1769,572008833883758630),(1770,391851654649405465),(1773,1842007985816510510),(1774,240188478282967622498522669102),(1775,563003285440045109),(1776,436884902143983641),(1778,35737685041184),(1783,69827377856572),(1792,549493033964593171),(1795,572024229798355023),(1804,68010268698601747599925408),(1805,8389091381),(1806,68726725271643),(1813,1819524072808636460),(1817,8523409194030192042134),(1833,1031444175731146949),(1834,68726725247027),(1837,68725584339004),(1839,123709890871453),(1844,572024230267854903),(1855,55529699713069),(1857,1139536614907257008),(1861,68726725025851),(1863,562985691710447648),(1864,441397847553171511),(1870,571992890495377430),(1877,68725986992210),(1884,4685864843627626668057),(1899,1581110),(1900,524342),(1904,1581108),(1906,105565331103797),(1907,1139529467276009619),(1915,1819489987679658030),(1920,1523889),(1924,436896996973273113),(1925,10773348934746800275460),(1930,436884902144081945),(1931,139103590645924),(1935,37479061866046405432614940),(1943,139101174472756),(1952,1139536613296578748),(1953,75566055071195379099197597),(1954,1581080),(1956,4295393304),(1960,1139521219596877924),(1961,100061396803607),(1978,69825095983126),(1995,436891499951816733),(1999,88859885128365020432375862),(2006,1253428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716604 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc04041c13b0085 0x18bc52d805e817b 0x176c411882d0926 0x25ac36940f186ba) (w 0x20ac07888268237 0x140388831017a 0x6e46c44071808e 0xa40a58ac105b6)) (q (w 0xa609c8b5901f6 0x197440f82bb0235 0x28e4310840f0cd6 0xa40fd81830f82) (w 0x5c34b887f06ba 0xa602181eb0bb6 0x3c5414788e70959 0x19c678868105aa))) (q (q (w 0x7ac18080291132 0x13441e40298086 0x5c43f862f04ae 0x2f6021808d105a) (w 0x2264033855f09f5 0xa441680bd10e6 0x1c40f5808d0bb6 0xa60028043008e)) (q (w 0x85c5c080a30021 0x46017896d000e 0x11e4428cd3109d 0x4e407a801101f5) (w 0x2e22038c8290023 0x26a46b7816d0a42 0x35c68e40bd85ba 0x171418d80911736)))) (q (q (q (w 0x1840144091887a 0x1441340298086 0x35e01a802880c3 0x3dc02686ed1045) (w 0x3c659e80cb091a 0x305427a876b0f31 0x184437183b90652 0x193c0a986e11576)) (q (w 0x8d409c804700da 0x20c46f28e7f0462 0xa6c6b4846908ae 0x1841ae80f11db2) (w 0x35c00280291062 0xa6021846903ee 0x10c0148d270291 0x2d644ea4029906a))) (q (q (w 0x51401a80d1019a 0x9a023cc1d025e 0x84c36c80790082 0x2f0c4958157008e) (w 0x84c0ed85c70ae2 0x112441780278086 0x209c00f804303ee 0x18600280291db2)) (q (w 0x205c1938c5b162d 0x2d147a085a70cae 0xf43558d3b032a 0xd403c8041051e) (w 0x11c4088231101a 0x1b6014821303b6 0x2c5a06bc2c51ea1 0x9345a28b8509ba))))) (q (q (q (q (w 0x10413b8abf0d56 0x1b64495832700f2 0x35c2b880271786 0x209c030806d0106) (w 0x84c0ed8047000a 0x16844d140278052 0x1b6401a8041007a 0x84c0ed8047004e)) (q (w 0x3b6402181f70052 0x10600f8890804f 0x9e02187d7004d 0x15418582910049) (w 0x6f2012c2dd1d3a 0x3c2c023c5711636 0x5dc06f8053042e 0x1c1c3ba872d0e6e))) (q (q (w 0x52c3a287410e22 0x13dc6f280f501f6 0x434030c1390086 0x1e60e0846900db) (w 0x3a442a4083800a 0xbec7738c05001e 0x10f4403848d0a2e 0x115c04185c7104e)) (q (w 0x9c00281c10086 0x1e401340838052 0x20c03880050052 0xa401381c108d2) (w 0x2d7c0874071800a 0x18410b80a31702 0x25b40178011000e 0x1b0444680f501f6)))) (q (q (q (w 0x21fc0fd8457103e 0x11a400b81c100e2 0x4e40218029000a 0x2d640124011804e) (w 0x10c015806d0272 0x942e38040804b 0x96021802b10e6 0x106439859f10e1)) (q (w 0x9c00280251969 0x2262012c0110052 0xac340814d01c6 0x10c22b81c100e6) (w 0x1b6033831880c3 0x10c008802500c2 0x21d2008c0270052 0x214012c85f0586))) (q (q (w 0x19ec55a8bc4804f 0x84c0cd81430232 0x1860a287410db2 0xe437d83271135) (w 0x14c42f680c50f42 0x9cc1268f01182a 0x3c7c06880cd0c26 0x5440308277007a)) (q (w 0x24ac01a81db051e 0x11a401282130db2 0xd12012c02702c2 0x9476c40278c32) (w 0x199c051862c804b 0x1cac39786f70ede 0x18cc5434027804e 0x64201ec0430066)))))) (q (q (q (q (q (w 0x29ec0ac80210056 0x96021802500c3 0x11a401280e50315 0x3ca012c04300c2) (w 0x8dc383804f00ea 0x193c32982171c56 0x23b40a287cf0616 0xa740968c650e1e)) (q (w 0x1aa45da891e809f 0x169c20683bf074e 0x1864d482130c26 0x5a4374864b13d5) (w 0x2d62038c2dd1cd2 0x1c42fb8061026a 0x19ec11f801909e6 0x376c382878b0f3a))) (q (q (w 0x2b140ca84f71dee 0x15449586d915f2 0x94234821305ba 0x3344309835080c3) (w 0x115432980758156 0x1c1c001800101be 0x1cf439a87450eea 0x2c042d8400189ee)) (q (w 0x1c1403cc0331626 0x47858653042e 0x13dc3a287030e56 0x1c6c480f68003) (w 0x194c10b815300f2 0xa6c09a8231046a 0x1d2000c0011bca 0x1cf439a87450eea)))) (q (q (q (w 0x13c030800080eb 0x2a1a03cc02508d2 0x2cbc01980f70062 0x13dc73f803380ea) (w 0x15c4021802508d2 0x11a4027806100f2 0x140148011004a 0x14c43b987a280c3)) (q (w 0x1aa42d683dd15c2 0xb7c37286e90c96 0x14c446140798c2a 0x184c3d2844f0862) (w 0x39c0388745003a 0x1e416e80551256 0x39fc03a408389ee 0x42b8803d00eb))) (q (q (w 0x1e403084f70106 0x14008802508d2 0x3ae441540618052 0x15c427b8074810b) (w 0xb43d9889100eb 0x3b9c22f805f001e 0x13c4408813093a 0x10c53d808510e6)) (q (w 0xb602184af004a 0x9401684af00f1 0xf403a402d8086 0x8404180790002) (w 0x10c0308a7b005a 0x140148011004a 0x8c05380908003 0x4422b8024805b))))) (q (q (q (q (w 0x220a01ec029000a 0x122c016404f8e26 0x186101860a805b 0x21c44088885018a) (w 0x1674027803d005a 0x1400880250602 0x10c00085c70b8a 0xbc013402d8052)) (q (w 0x9e07a80fb12da 0xf640780bf10ed 0x124c211893d0f55 0x9c094882d007a) (w 0x44012802d08ae 0x10c00085c7000a 0x184741402d8052 0xac032804118b2))) (q (q (w 0xb453d81f11056 0x9402180010b8e 0x600280290022 0x2232012c6c910e5) (w 0x5c43f88a30046 0x158c5d487ca8053 0x129424e88990846 0x1b453d80250056)) (q (w 0x7da012c0430052 0x401280430b3e 0x641a80050022 0x5fc55f80311451) (w 0x1b640578e1b0132 0x8fc0498dc88023 0x6a43de80110006 0x327470d80af0e7a)))) (q (q (q (w 0x1a8c11586d90426 0x40028c9d08fa 0xa6078882a804b 0x1441380251062) (w 0x61400e8aee804b 0x137c15a80c708a6 0x1464e80251052 0x386c2f3401d8002)) (q (w 0x14a41e888bd004b 0x224000801d1a82 0x5c43f401d8002 0x5c409402d90e6) (w 0x740fb4031903e 0x13e090803d8086 0x6d2030c0671119 0x33644cc81d51a82))) (q (q (w 0x13c14f81391976 0x76000801d007a 0x8fc5e1805902fd 0x84c0ed85c70ae2) (w 0x20a201ec0430192 0x11f401e882f003e 0x1d04386819b026e 0x32410981db0e06)) (q (w 0x2f1201ec82703c6 0x171c2b8823f0bae 0x334415801701fe 0x1b6401a8e1b15d2) (w 0xd6021803d0426 0x19c44680a1028d 0x10c35d803d006a 0x15c42e98032806b))))))) (q (q (q (q (q (q (w 0x7c2ce882f03de 0xd40218c9d1c36 0x400e88270d46 0x6146404033800a) (w 0x3aac26f82b5018e 0x1a8c7038c9d1052 0x7dc00e80330002 0x171c02340338086)) (q (w 0x1cf43ba8735035e 0x7040ea8e1b0e8a 0x4e465d8cd91332 0x40028033053e) (w 0x92019c043003a 0x22445e894501fa 0x9635183d10a52 0xb9c0aa854d11a1))) (q (q (w 0x28a40b8821308aa 0x28ba01ac02501aa 0xb3c081403d89c6 0x148c21a86a50986) (w 0x149c1eb8556808f 0x11bc3298cd0809f 0x102400a85570466 0x1cec09f8c010f0a)) (q (w 0x138c269803d0e86 0x13c07a80d301f6 0xedc72a823280cb 0x3622029c053002a) (w 0xcc40298c011342 0x15542ac852308de 0x386c012804f00ca 0x3d406780d301f6)))) (q (q (q (w 0x7c417404f8086 0x1962e38053904e 0x24140128061009e 0x161a027c043006a) (w 0xf4384805302ae 0x16b430b873c80db 0x22ec5ec86510e6a 0x674167806d069a)) (q (w 0x241401280610a9a 0x48c0278e1b006a 0x55c0f240358086 0x85c08380a480db) (w 0x3dc0368d8900b2 0xd3c291846f08d6 0x11c38f878680b3 0x154c2e08afd0812))) (q (q (w 0x944fe833100b2 0x11e02181231c36 0x15c40238bc7094d 0x94030803500a6) (w 0x48c0278137120a 0x9403080650086 0x140008043120a 0x70a01ac01d0066)) (q (w 0x32ec66c89990382 0x9401a829f0272 0x76000801d0066 0x1a8c008c22b0021) (w 0xa441340258246 0x42014c0051062 0x4609186a316b2 0x15fc00382171c01))))) (q (q (q (q (w 0xa4414802712da 0x3d407d802f0022 0x140fb80010d46 0x1cc408940078086) (w 0x17e43da87bb0e2e 0x1dc2118e188023 0x7845d18521012a 0xef426784db173a)) (q (w 0x31cc6f7897f0202 0x10c41581f70556 0xf941f38ba28053 0x51c6ce83db011e) (w 0x195c09e81ff0126 0x1f143c687270e92 0x6a400180150032 0x1d1c3a287410e06))) (q (q (w 0x24ac1158025047e 0x48c35182130db2 0xa402181f71c36 0x82c03f40038252) (w 0x25403b8423104a 0xa42ed8003100e 0x400381291062 0x10c002801d03ee)) (q (w 0x1e0b588708007 0x13bc00885c70ebd 0x31cc4bf8def09b6 0x10c70d81230556) (w 0x20b425580068023 0x20941058314800f 0x66c5ce812905aa 0x1d0414784d709d2)))) (q (q (q (w 0x84c0ed86d9028e 0x440038e1b0246 0x304c41340159056 0x348c0138129105a) (w 0x2a545d181d90a42 0x1c00a806b0c2a 0x20ac0918e1b0022 0xc02181f70086)) (q (w 0xe00e8001000a 0x115403e40078242 0x26c6c980c905c2 0x1a8c1098db501aa) (w 0x17436c40119db2 0x1c0088ed90246 0xd4a001c0010006 0x10d47ba847101a6))) (q (q (w 0x1e7c27883a50a5a 0x13dc09187470eee 0x37bc1de85bf0042 0x115c021829f12fe) (w 0x3b441b4007833e 0x201c411850b1062 0x3c54688308023 0x201c06080b500be)) (q (w 0x209c22b849d0022 0x10c01080611a82 0x740018007105a 0x1eba003c0050002) (w 0x55c499852d033a 0x13dc091823517b6 0x37bc1de8267030e 0x3aa008c29f12fe)))))) (q (q (q (q (q (w 0x12742858837132a 0x3d0a00ac80703be 0xebc78085210d72 0xd0c1ad81a508e2) (w 0x298c1ce818108b2 0x108c02f800f131a 0x127422f80b50bda 0x209c00a8823100e)) (q (w 0x133c32a815108ae 0x273c4e88231046a 0x10c14f802100c2 0x740038011105a) (w 0x1e00280010006 0x4641384ab1055 0x8d42c185bf032d 0x2f9c09181d71576))) (q (q (w 0x140038011053e 0x7441680010006 0x20da000c00703e6 0x2f4c021400380ce) (w 0x119412483ae800b 0x1e49885110576 0x1c2000c0010fd9 0x10bc5e7401180aa)) (q (w 0x16a200cc59f0036 0x974000401d8b3e 0x20ac317882c804b 0x2aac000806f0b8a) (w 0x20aa013c8310086 0x2014c0010016 0x71c53c402f84d2 0x3c61682288067)))) (q (q (q (w 0x10f40d88a5112f6 0x125c34286cd0a3e 0x1a5c2ba815d0b32 0x11e6c88000806b) (w 0x413482d11049 0x5c0238837009f 0x1ba2029c82b0086 0x397c30883af18e2)) (q (w 0x20742dd8bcd0282 0x3a74476816d0196 0x216c16e82131352 0x9a40a7886d011a) (w 0x10c2ba8599006a 0xd600084970d2e 0xa3c01d858b0dad 0x21940a886b31246))) (q (q (w 0x14426c8a830362 0x22840ae867f0bfa 0x1a5c029803510a6 0x42ba80291056) (w 0x20c401380250b8a 0x176c037862e804f 0x97416888228053 0x2a3c41a403b8002)) (q (w 0x125c21e8a5112f6 0x1c40540518002 0x213c18f8b51050e 0x125c426885510b6) (w 0x412e80290d2e 0x34741478532800f 0x261464140538492 0x222c40e89dd0282))))) (q (q (q (q (w 0x3194029887d1152 0xd8c1b38bcd075e 0x3a7405e80cb0686 0x125c01d8051000e) (w 0x401485db0d2e 0x1e01381cb0086 0x1c013c02f1049 0x1e41688311056)) (q (w 0xa620a853f0065 0xec017804f1095 0x1754012800b006a 0x20dc41580070002) (w 0x10c41580171062 0xb4441a4007905a 0x9c00380430056 0x84414800b808e))) (q (q (w 0x9e0218007105a 0x2e4c0e3812907d9 0x187c5d283af083e 0x9442e86df0d22) (w 0x403084a10bb6 0x1840158d290086 0x1c4168021004e 0xbc43740258086)) (q (w 0xcc28288248067 0x964168027004a 0x20dc013c0290175 0x2c41680250baa) (w 0x20c4003882d000a 0x10c0158d288017 0x9602181f7008e 0x3584248843d19f9)))) (q (q (q (w 0x5ec0ee86e90a42 0x1544c182310522 0x2c00088dd0196 0xb7436d82130b3a) (w 0x9a44128025008e 0x72442f40258002 0x21ba014cc6310c2 0xa4019c88d1bbe)) (q (w 0x2c415804300ce 0x2242014c0250b3a 0x5ec541822b0356 0x7a449584f702a2) (w 0xc6416e805519d2 0xa441a80411b52 0x2c2a480670bb6 0xa602180250b3a))) (q (q (w 0xce02180670065 0x10bc2db857314d5 0x1a8c168886110c6 0x77462640338066) (w 0x13dc0d2817b03f2 0x2204495806902a2 0x1544c18ce902da 0x20d46d4831905ba)) (q (w 0xdc403785dd0066 0x2c00080ef0052 0x84c01280670b3a 0x10c03180298086) (w 0xd7405e88248067 0x9401480370bba 0xcc021859d0016 0x46c8800104d2)))))))) (q (q (q (q (q (q (q (w 0x964e788688017 0x10c0158dbd1069 0xa6415800104d2 0x960058025115d) (w 0x202014c029008d 0x381c67a85a30e46 0x372c36c824d05d6 0x1b9c67c80250192)) (q (w 0x20d2012c5290d46 0x2441b40338fae 0x26021800b0052 0xd642b82d110d1) (w 0xd400c8025109d 0x2c2948977128a 0x1a8c35d80430052 0x2f4c41640198012))) (q (q (w 0x6602180290032 0xb7429489751ba5 0x940028a7a804b 0x5240398da90086) (w 0x10c0058019106a 0x97401780090052 0x18c002c82b0002 0x31a440340098086)) (q (w 0x209463288350002 0x664118ee5000a 0x20a40348ddd0db1 0x3bc0ed80110c26) (w 0x84c01b83710002 0x10c00282dd08d2 0x208c00580191062 0x10c002846903ee)))) (q (q (q (w 0x2c448b4011904a 0x108c68780b90d16 0x14000881d0282 0xa63cd8810804b) (w 0xbe11889311479 0x424d80251141 0xa44414025800a 0x125c0a0802e8053)) (q (w 0x84c00088111106 0x11441de876c805f 0x4943548933064a 0x3bdc11f87050866) (w 0xa436c84f701ba 0x1c430985a7004a 0x15400c80ef06e2 0x1c1098af91352))) (q (q (w 0x3a7406582dd032a 0x11a40218c650022 0x21f2012c001000a 0x4077888b0a0e) (w 0xa6002819508d2 0x1aa403483a106e9 0x1c143ce8433024a 0x3742b8823f08ea)) (q (w 0x6540128029005e 0x84c16e8c6515f2 0x1c00c800101de 0x208c00284690022) (w 0x665368c5c800f 0x62003c0071049 0xc428881411262 0x2340d18c65092e))))) (q (q (q (q (w 0x400381fb0316 0x1423480110086 0x76c06e40079dca 0x10c00080ef0b8e) (w 0x1423482dd0426 0x208c003800b1062 0x41348009104a 0x3eb4000c00104ba)) (q (w 0x41658c38800b 0x6c4000810a800f 0x16640ae85df1ca6 0x1a1c34b857502ce) (w 0x28b407040098002 0x289434886870d9a 0x4b406c400b8002 0x73c186401185ba))) (q (q (w 0xb74231800d13de 0x19ac00387eb022e 0x27fc3fd83770ffe 0x29c2fe85e30012) (w 0x1fd400b880502c6 0x401587f9003e 0x142f78005106a 0x116c32c400d8002)) (q (w 0xc2a00bc0010dae 0x29c41282dd08c6 0x5c797828f000e 0x178c4ff866b0ce6) (w 0x1a1c0b185fd079e 0x1401581f70002 0x44aa4019906a 0x5f402d8282804b)))) (q (q (q (w 0x3e2014c0010406 0x1c941fc81090026 0x3e5c56583a70efa 0x212c2318f1505b2) (w 0x2a7c014800f013a 0x214c6c180570fb2 0x213442b81fb1016 0xa3c79782b9004a)) (q (w 0xc5c19d8007002e 0x199433586730ade 0x178c00489ff079e 0xac34380a70bfa) (w 0x400f843d02c6 0x3441a80050032 0x1e41a802b1056 0x20ca006c0050fd9))) (q (q (w 0x58c78b4007800e 0x46ab40138002 0x3b82003c007002f 0x3a3c11b40198002) (w 0x378409c8d510092 0x1c41286a305ba 0x381c0008ee1001a 0xa641680070d46)) (q (w 0x2413c8ee110d1 0xae0008029001a 0xa401580091139 0x9e477088628057) (w 0x34014802b111e 0x1ec6f040298002 0xb7409c8d51168a 0xa40fb402b8d46)))))) (q (q (q (q (q (w 0x354022804a8053 0xd6003882d005f 0x232c12184d502b5 0x21a41a48d350af6) (w 0x34fc437800b02f2 0xd4784837101aa 0x3401484b50032 0x1c4c18e889c806f)) (q (w 0x228c00f88750016 0xa40068035006e 0xa654d8c6e8017 0xb449d82dd101e) (w 0x1c35d801f10e6 0x6442f402d8002 0x20aa00fc01f005a 0x2e72016c0011276))) (q (q (w 0x164c1da85f11c3a 0x29cc24086650686 0x32c01688130916 0x2dfc6a88521015a) (w 0x58c34386a305ba 0x178c003801f0a92 0x30c403402d8002 0x77412282110cb2)) (q (w 0x264414782951492 0xb746a88163005a 0x2dfc3518e6907c6 0xb6000800703ee) (w 0x6c474581d11491 0x224c462851f0be2 0x1a1c49d80c3056e 0xd60008163000e)))) (q (q (q (w 0xd44098009031d 0x35441f1802d0b96 0x1a8c16e8b7f1cd2 0x1c00f837103ee) (w 0x31bc16e81f68013 0x20940038009054a 0x2600c800d0016 0x92c10c834b0df1)) (q (w 0x39a464687bf1aa2 0x354351846d05ba 0xb62e5831c803f 0x178c41b80271061) (w 0x1c25a801f005a 0x6240d8401f8a92 0x46440640359e02 0x88432c80c311a2))) (q (q (w 0xa3c05b800f006a 0x17c416a89c91bde 0x2314366851f1a5e 0x58c003846d10d2) (w 0x21a2003c0010bc6 0x21bc013817901b6 0x178c00c801f000e 0x3400484b506e2)) (q (w 0x21ca003c8330016 0x440788751276 0x264c2e58f9e8013 0xf4401e84d30e76) (w 0x33e44a285551092 0x208a005c6a30a52 0x46ab8025000e 0x1a1c65c828a800f))))) (q (q (q (q (w 0x227c185400f8002 0x19ac007828f0596 0x7e00085fd13fe 0x25c013c2a31391) (w 0x201416e801f106a 0x20043f887f700ce 0x178c0b180071f5a 0x47a4401f8002)) (q (w 0x7200fc01f006b 0x1c414401d98c6 0xa0c02680fa806f 0xac1588d3b02da) (w 0x7e456f81b7135a 0x4e416e89810616 0x3a01dc001006e 0x17f44ff82cb0cd6))) (q (q (w 0x3e00085e302c6 0x3c45b80a10471 0xdc01d89ad0062 0xc609c800700ce) (w 0x213c189800f05dd 0x14ac0cc400f800e 0x3c01dc5550ab2 0x1c018884f03f6)) (q (w 0x2232007c01f0272 0x282018c0671b9e 0xc413088e309d6 0x12c442e403180ce) (w 0x3c0338031109e 0x1cfa007c01f000e 0x2e145c186ff0e9e 0x137c26e82b1049a)))) (q (q (q (w 0x34401d8001036e 0xc2c56289ad15be 0x4e416e898101ea 0x1e54667892e8063) (w 0x3c01b84cf09c2 0x4145a9403b8002 0x27241568963168a 0x20d435184670326)) (q (w 0x7c01b8579135a 0x209201ec0010076 0x2ccc0cc400f801e 0x246423f40418ab2) (w 0x32d43ea85210842 0xc5416a86e715ee 0x198c7978129026e 0x5cc35886a10cda))) (q (q (w 0x12dc35080410002 0x3cbc1028f4102e6 0xec01e85fd001e 0x7c01b80ef0a92) (w 0xa007c001000e 0x20cc411800f000e 0x98a001c0011aae 0x4061400f8002)) (q (w 0xde00082ca803f 0x273201dc0010561 0x452c403d8002 0x10e000893a8083) (w 0x58a01fc001007d 0x41c640458002 0x11e001882c8003 0x4c6a384150001))))))) (q (q (q (q (q (w 0xe401f8d468003 0x10441a40138026 0x108c0098834807f 0x11a009c5e3008a) (w 0xa3c637403f807e 0x11443e880f0072 0xe4008881c8073 0x23416e803f0026)) (q (w 0x4459800d08d2 0x9a000c04706da 0xc003882908ba 0x178c000800385ba) (w 0x20ca000c469008a 0x11c1b6800100c6 0x460038cb48003 0x260c32a8d5911ed))) (q (q (w 0x1142f180028027 0x4441a88290042 0x11c00380671852 0x5c41940018002) (w 0x6441240018002 0x641180010007 0x9fc392809f1919 0x24cc1d38219052a)) (q (w 0x460308888800f 0x208a000c0250001 0x8b438440218056 0xf421d85ab104e) (w 0x145c69d8e9115b6 0x15c415088070076 0x2b7c562883103de 0x378418581b712c6)))) (q (q (q (w 0x20bc16e80f501a2 0x9e2013c0010272 0x20cc41180270b3a 0x20ac4148021106a) (w 0x86416800d104a 0x1d043818769157d 0x2b7c0db829301ea 0x9e16e89810616)) (q (w 0x208a010c0250041 0x73407d402b8062 0x2b144c0816515be 0xac416403185ba) (w 0x864128021001a 0x82015c001105d 0x8600b8019004a 0x1401a801d1001))) (q (q (w 0x373c08840058042 0x21aa00ec59f08d2 0xbc00e40359b9e 0x160108005006a) (w 0x94039401d8f4e 0x84002883308d2 0x1242698afc806b 0x2ccc4d885570016)) (q (w 0x842948139128a 0x7400288250d46 0x9442c400b806a 0x1600b80050016) (w 0x20d2005c0251045 0x1200ec021010e 0x74010802f1e8a 0x222200ec0051dae))))) (q (q (q (q (w 0x74010859f0066 0x3d140178ed6803b 0x3c0028021003a 0xeba002c82d000a) (w 0x2a4610400f80a6 0x22c24984230bda 0x4b401340018002 0x15240ee8012803b)) (q (w 0x39a45bf83e3000a 0x441a40138d46 0x14dc00788348003 0x142f680010a76) (w 0xc4254863a8003 0x20d44038827006e 0x140068001003a 0x152446088f68003))) (q (q (w 0x2a5445e83e3000a 0x29c2007c2dd0056 0x32c32b84810482 0x2400380ad0982) (w 0x15c40598187090e 0x22f41f185210a92 0xb743518d51152a 0x20a4011848b0056)) (q (w 0x1e002800d001e 0xf7c54c80cb1c65 0x20a402180071322 0x1445e8521001e) (w 0x1e35d82dd0056 0xe9472d82951491 0x23040098d51173a 0xac0028549152a)))) (q (q (q (w 0x22007c6a305ba 0x20a401180430052 0x1c2e385cd001e 0x152416e80010d76) (w 0x2c006802b000a 0x5c419882b0006 0xf7c2d58dd48003 0x208c33482dd134a)) (q (w 0xcc0008f530056 0x9400c8001104a 0x600b8833001a 0x16419800383ee) (w 0x20b2003c001106d 0x454784801f002a 0x3c2401688270002 0x269c40340098002))) (q (q (w 0x3441180d50012 0xac2e3801b0022 0x944198001000a 0x356c1f084768003) (w 0x3542ed83e90a42 0xc00380011062 0x944198823001a 0xc8825002e)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h20 h28 h44 h58 h59 h64 h79 h92 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716604 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3937,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1205 u20 20) u56 56),Z2022,(R u120 Z2792 120)⟩,⟨⟨(R Z296 u69 69),Z4114,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1475 85),Z2218,(R u121 Z2978 121)⟩,⟨Z613,Z1606,Z2361,Z3322⟩,⟨(R u84 Z970 84),Z1837,Z2557,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3964 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1268 121),(R u120 Z2053 120),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z420 1),Z4139,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1514,Z2262,Z3105⟩,⟨Z709,Z1727,Z2382,Z3445⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u37 Z1873 37),Z2601,Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1355,(R u121 Z2100 121),(R (R u120 Z2907 120) u128 128)⟩,⟨Z503,Z1540,(R u37 Z2287 37),Z3178⟩,⟨Z816,(R Z1763 u97 97),Z2420,Z3521⟩,⟨(R u21 Z1085 21),(R u101 Z1932 101),Z2645,Z3823⟩⟩,⟨⟨⟨Z178,Z4068,Z178,Z178⟩,(R u92 (R u84 Z1431 84) 92),Z2166,(R u121 Z2934 121)⟩,⟨Z542,Z1566,Z2342,Z3231⟩,⟨(R u84 Z923 84),Z1801,Z2472,Z3611⟩,⟨(R u21 Z1144 21),(R u37 Z1971 37),(R u120 Z2685 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1223 120),(R Z2034 u56 56),Z2796⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4121,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1487 85),Z2222,(R u121 Z2982 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2367,Z3327⟩,⟨Z981,(R (R Z1844 u44 44) u164 164),(R (R Z2565 u58 58) u178 178),Z3692⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3970 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1280 121),(R u120 Z2057 120),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1518,Z2267,(R u57 Z3117 57)⟩,⟨Z777,(R Z1735 u33 33),Z2388,Z3475⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1889 101),Z2610,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2117,(R (R u120 Z2911 120) u128 128)⟩,⟨Z509,Z1544,(R u101 Z2311 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z822,Z1773,Z2435,Z3545⟩,⟨(R u85 Z1109 85),(R u101 Z1937 101),Z2650,Z3866⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4072,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u92 (R u84 Z1437 84) 92),Z2170,(R u121 Z2938 121)⟩,⟨Z558,(R Z1579 u15 15),Z2346,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z929,(R Z1813 u97 97),(R Z2485 u128 128),Z3633⟩,⟨(R u85 Z1159 85),(R Z1983 u167 167),(R u120 Z2690 120),Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3950,Z35,Z35⟩,Z1235,(R u120 Z2043 120),Z2806⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,Z1501,Z2253,(R u121 Z3036 121)⟩,⟨(R (R Z665 u69 69) u79 79),(R u92 Z1638 92),Z2371,Z3357⟩,⟨(R u92 (R u84 Z1017 84) 92),Z1855,Z2588,Z3704⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3974 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u57 Z2070 57),(R Z2858 u117 117)⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,Z1525,Z2272,(R u121 Z3137 121)⟩,⟨Z792,Z1751,(R Z2404 u15 15),Z3496⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1905,(R (R Z2618 u59 59) u179 179),Z3794⟩⟩,⟨⟨⟨Z150,Z4055,Z150,Z150⟩,(R u92 Z1373 92),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z520,Z1549,Z2330,(R Z3206 u128 128)⟩,⟨Z883,(R Z1787 u33 33),Z2450,Z3551⟩,⟨Z1129,(R u101 Z1941 101),(R u120 Z2674 120),Z3895⟩⟩,⟨⟨⟨Z262,Z4103,Z262,Z262⟩,(R u92 Z1443 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨Z570,Z1586,Z2351,(R Z3261 u128 128)⟩,⟨Z954,Z1818,(R u57 Z2490 57),Z3644⟩,⟨(R u85 Z1169 85),(R u101 Z1995 101),Z2753,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3954,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1248 57),Z2048,Z2826⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,Z1507,Z2257,(R u121 Z3040 121)⟩,⟨Z687,Z1723,Z2375,Z3424⟩,⟨(R u92 (R u84 Z1026 84) 92),Z1867,Z2592,Z3745⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1328 92),(R u57 Z2083 57),(R u120 Z2895 120)⟩,⟨Z496,Z1533,Z2276,(R u121 Z3150 121)⟩,⟨Z796,Z1755,Z2411,Z3505⟩,⟨(R u21 Z1080 21),(R u37 Z1910 37),Z2641,Z3816⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4062,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 (R u84 Z1422 84) 92),Z2152,(R u121 Z2930 121)⟩,⟨Z532,Z1557,Z2336,(R Z3210 u128 128)⟩,⟨(R (R Z906 u17 17) u20 20),Z1797,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3602⟩,⟨(R u21 Z1140 21),(R u37 Z1960 37),(R u120 Z2679 120),Z3902⟩⟩,⟨⟨⟨Z287,Z4107,Z287,Z287⟩,(R u21 Z1456 21),Z2203,(R u121 Z2973 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1600 u79 79),Z2355,Z3318⟩,⟨(R (R Z960 u17 17) u20 20),Z1825,Z2541,Z3661⟩,⟨Z1182,(R u101 Z2000 101),(R (R Z2776 u53 53) u56 56),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3938,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 (R u84 Z1215 84) 120),Z2024,(R u120 Z2793 120)⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1478 85),Z2219,(R u121 Z2979 121)⟩,⟨(R (R Z639 u5 5) u15 15),Z1609,Z2362,Z3323⟩,⟨(R u84 Z971 84),(R (R Z1839 u44 44) u164 164),Z2560,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3965 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1271 121),(R u120 Z2054 120),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z421 1),Z4140,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1515,Z2263,(R u57 Z3106 57)⟩,⟨Z711,Z1728,Z2383,Z3447⟩,⟨(R u92 (R u84 Z1035 84) 92),(R u37 Z1875 37),Z2604,Z3753⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1358,(R u121 Z2102 121),(R u120 Z2908 120)⟩,⟨Z504,Z1541,(R Z2299 u173 173),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z817,Z1765,Z2425,Z3522⟩,⟨(R u85 Z1103 85),(R u101 Z1933 101),Z2646,Z3824⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4069,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u92 Z1433 92),Z2167,(R u121 Z2935 121)⟩,⟨Z547,Z1571,Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u84 Z924 84),Z1808,(R Z2482 u128 128),Z3612⟩,⟨(R Z1154 u151 151),(R u37 Z1972 37),(R u120 (R u84 Z2686 84) 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 (R u84 Z1226 84) 120),(R Z2035 u56 56),Z2797⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4122,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1493 85),Z2250,(R u121 Z3026 121)⟩,⟨Z650,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2368,Z3328⟩,⟨Z982,Z1846,Z2574,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3971 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1288,Z2059,Z2849⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1519,Z2268,(R u57 Z3118 57)⟩,⟨Z788,(R Z1737 u33 33),Z2390,Z3488⟩,⟨(R u85 Z1060 85),(R u101 Z1891 101),Z2613,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨Z512,Z1545,(R u101 Z2317 101),Z3194⟩,⟨Z823,Z1774,Z2437,Z3546⟩,⟨(R u85 Z1111 85),(R u101 Z1938 101),Z2655,Z3868⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4076,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u92 (R u84 Z1438 84) 92),Z2181,(R u121 Z2939 121)⟩,⟨(R Z559 u79 79),Z1580,Z2347,(R Z3258 u128 128)⟩,⟨(R Z934 u81 81),(R Z1814 u97 97),(R Z2486 u128 128),Z3635⟩,⟨(R u85 Z1166 85),(R u101 Z1985 101),(R u120 (R u84 Z2691 84) 120),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3951,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1239 57),Z2044,Z2823⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,Z1503,Z2254,(R u121 Z3037 121)⟩,⟨(R (R Z666 u69 69) u79 79),(R u92 Z1644 92),Z2372,Z3359⟩,⟨(R u92 (R u84 Z1020 84) 92),Z1862,Z2589,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3978 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u120 Z2888 120)⟩,⟨⟨Z489,Z4165,Z489,Z489⟩,Z1529,Z2273,(R u121 Z3138 121)⟩,⟨Z793,Z1752,(R Z2406 u15 15),Z3498⟩,⟨Z1076,(R u37 Z1906 37),(R (R Z2619 u59 59) u179 179),Z3795⟩⟩,⟨⟨⟨Z152,Z4056,Z152,Z152⟩,(R u92 Z1375 92),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z521,Z1552,Z2332,(R Z3207 u128 128)⟩,⟨Z900,(R Z1788 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3560⟩,⟨(R u21 Z1130 21),Z1957,Z2676,Z3896⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4104,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1447,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),Z1588,Z2352,(R Z3262 u128 128)⟩,⟨Z956,Z1821,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3645⟩,⟨(R u85 Z1170 85),(R u101 Z1996 101),Z2770,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3958,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1251 57),(R u120 Z2049 120),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,Z1511,Z2258,(R u121 Z3041 121)⟩,⟨(R (R Z692 u10 10) u142 142),Z1724,Z2377,Z3427⟩,⟨(R u84 Z1027 84),Z1868,Z2593,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4035,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1339,(R Z2086 u33 33),(R u120 Z2897 120)⟩,⟨Z498,Z1536,(R u37 Z2278 37),Z3158⟩,⟨Z797,Z1758,Z2413,Z3506⟩,⟨(R u21 Z1081 21),(R u37 Z1911 37),Z2642,Z3817⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4063,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u92 (R u84 Z1425 84) 92),Z2161,(R u121 Z2931 121)⟩,⟨(R Z533 u15 15),Z1558,Z2339,Z3211⟩,⟨(R u84 Z920 84),Z1798,Z2462,Z3604⟩,⟨(R u21 Z1141 21),(R u37 Z1961 37),(R u120 (R u84 Z2680 84) 120),Z3903⟩⟩,⟨⟨⟨Z288,Z4111,Z288,Z288⟩,(R u21 Z1458 21),Z2214,(R u121 Z2974 121)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1602 u79 79),Z2356,Z3319⟩,⟨(R u84 Z967 84),Z1830,Z2547,Z3663⟩,⟨Z1190,Z2009,(R (R Z2777 u53 53) u56 56),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u120 Z1217 120),Z2026,(R u120 Z2794 120)⟩,⟨⟨Z332,Z4116,Z332,Z332⟩,(R u85 Z1481 85),Z2220,(R u121 Z2980 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1620,Z2365,Z3325⟩,⟨(R u84 Z972 84),(R (R Z1842 u44 44) u164 164),(R (R Z2562 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3966 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1274 121),Z2055,(R u120 Z2840 120)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4141,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,Z1516,Z2264,(R u57 Z3111 57)⟩,⟨Z721,Z1729,Z2385,Z3449⟩,⟨(R u84 Z1038 84),(R u37 Z1879 37),Z2606,Z3755⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2106 121),(R (R u120 Z2909 120) u128 128)⟩,⟨Z505,Z1542,(R u101 Z2304 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z818,Z1770,(R Z2430 u79 79),Z3524⟩,⟨(R u85 Z1104 85),(R u101 Z1934 101),Z2647,Z3825⟩⟩,⟨⟨⟨Z180,Z4070,Z180,Z180⟩,(R u92 (R u84 Z1434 84) 92),Z2168,(R u121 Z2936 121)⟩,⟨Z548,(R Z1574 u15 15),Z2344,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u84 Z925 84),Z1809,Z2483,Z3613⟩,⟨(R u85 Z1156 85),(R u37 Z1973 37),Z2687,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 (R u84 Z1227 84) 120),(R Z2036 u56 56),Z2798⟩,⟨⟨Z372,Z4123,Z372,Z372⟩,Z1496,Z2251,(R u121 Z3027 121)⟩,⟨Z651,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2369,Z3351⟩,⟨(R Z988 u81 81),Z1849,Z2579,Z3701⟩⟩,⟨⟨⟨Z88,(R (R Z3972 u15 15) u79 79),Z88,Z88⟩,Z1293,Z2064,Z2850⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1521,Z2269,(R Z3129 u53 53)⟩,⟨Z789,Z1749,Z2394,Z3491⟩,⟨(R u85 Z1062 85),(R u101 Z1895 101),(R (R Z2615 u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨Z141,Z4053,Z141,Z141⟩,(R u92 Z1369 92),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨Z515,Z1546,Z2325,Z3204⟩,⟨(R Z824 u79 79),Z1782,Z2439,Z3547⟩,⟨(R u85 Z1112 85),(R u101 Z1939 101),Z2661,Z3871⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4077,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u92 Z1439 92),Z2183,(R u121 Z2940 121)⟩,⟨(R Z560 u79 79),Z1583,Z2348,(R Z3259 u128 128)⟩,⟨Z936,(R Z1815 u97 97),(R Z2487 u128 128),Z3637⟩,⟨(R u85 Z1167 85),(R u101 Z1986 101),(R u120 (R u84 Z2692 84) 120),(R (R Z3919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1242 57),(R u120 Z2045 120),Z2824⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,Z1504,Z2255,(R u121 Z3038 121)⟩,⟨Z671,(R Z1656 u128 128),Z2373,Z3375⟩,⟨(R u92 (R u84 Z1023 84) 92),Z1865,Z2590,Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3979 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u120 Z2889 120)⟩,⟨⟨Z492,Z4166,Z492,Z492⟩,Z1530,Z2274,(R u121 Z3143 121)⟩,⟨Z794,Z1753,(R Z2408 u15 15),Z3500⟩,⟨(R u21 Z1077 21),(R u37 Z1907 37),Z2639,Z3810⟩⟩,⟨⟨⟨Z156,Z4057,Z156,Z156⟩,(R u92 Z1376 92),Z2144,(R u57 Z2928 57)⟩,⟨Z522,Z1553,Z2333,(R Z3208 u128 128)⟩,⟨Z901,(R Z1791 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3561⟩,⟨(R u21 Z1131 21),Z1958,(R u84 Z2677 84),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z284,Z4105,Z284,Z284⟩,(R u21 Z1449 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1592,Z2353,Z3263⟩,⟨(R (R Z957 u17 17) u20 20),Z1822,(R u121 Z2516 121),Z3649⟩,⟨(R u85 Z1171 85),(R u101 Z1997 101),Z2771,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1256 u17 17),Z2050,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,Z1512,Z2260,Z3052⟩,⟨(R (R Z693 u10 10) u142 142),Z1725,Z2379,Z3428⟩,⟨(R u92 (R u84 Z1029 84) 92),Z1869,Z2594,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1341,(R u121 Z2093 121),(R u120 Z2901 120)⟩,⟨Z500,Z1538,(R u37 Z2281 37),Z3166⟩,⟨(R Z801 u15 15),(R Z1760 u97 97),Z2414,Z3517⟩,⟨(R u21 Z1082 21),(R u37 Z1913 37),Z2643,Z3820⟩⟩,⟨⟨⟨Z176,Z4064,Z176,Z176⟩,(R u92 (R u84 Z1428 84) 92),Z2164,(R u121 Z2932 121)⟩,⟨(R Z534 u15 15),Z1560,Z2340,Z3226⟩,⟨(R u84 Z921 84),Z1799,Z2465,Z3608⟩,⟨(R u21 Z1142 21),(R u37 Z1969 37),(R u84 Z2683 84),Z3906⟩⟩,⟨⟨⟨Z293,Z4112,Z293,Z293⟩,(R u21 Z1461 21),Z2215,(R u121 Z2975 121)⟩,⟨Z592,(R Z1603 u79 79),Z2358,Z3320⟩,⟨(R u84 Z968 84),Z1831,Z2548,Z3665⟩,⟨Z1196,Z2011,(R u120 Z2790 120),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3940 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u120 (R u84 Z1221 84) 120),Z2029,(R u120 Z2795 120)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R u85 Z1482 85),Z2221,(R u121 Z2981 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1627 u28 28) u160 160),Z2366,Z3326⟩,⟨Z980,(R (R Z1843 u44 44) u164 164),(R (R Z2563 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3969 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1277 121),(R u120 Z2056 120),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1517,Z2266,(R u57 Z3112 57)⟩,⟨Z722,Z1732,Z2387,Z3473⟩,⟨(R u21 Z1050 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2607,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R (R u120 Z2910 120) u128 128)⟩,⟨Z506,Z1543,(R u101 Z2310 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z819,Z1771,(R Z2434 u79 79),Z3525⟩,⟨(R u85 Z1106 85),(R u101 Z1936 101),Z2649,Z3854⟩⟩,⟨⟨⟨Z182,Z4071,Z182,Z182⟩,(R u92 (R u84 Z1435 84) 92),Z2169,(R u121 Z2937 121)⟩,⟨Z554,(R Z1577 u15 15),Z2345,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z927,Z1811,(R Z2484 u128 128),Z3632⟩,⟨(R u85 Z1157 85),(R u37 Z1974 37),(R u84 Z2689 84),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3949,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u120 Z1228 120),Z2042,(R Z2804 u117 117)⟩,⟨⟨(R Z376 u136 136),Z4124,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1500,Z2252,(R u121 Z3028 121)⟩,⟨Z654,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2370,Z3352⟩,⟨(R u84 Z1016 84),Z1851,Z2586,Z3703⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3973 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2067 57),Z2852⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,Z1524,Z2271,(R u121 Z3132 121)⟩,⟨Z790,Z1750,Z2399,Z3495⟩,⟨(R u85 Z1066 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2616 u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨Z146,Z4054,Z146,Z146⟩,(R u92 Z1372 92),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z516,Z1547,Z2329,(R Z3205 u128 128)⟩,⟨(R Z825 u79 79),Z1785,Z2444,Z3550⟩,⟨Z1128,(R u101 Z1940 101),(R (R Z2670 u20 20) u56 56),Z3872⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4078,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u92 (R u84 Z1440 84) 92),Z2188,(R u121 Z2941 121)⟩,⟨Z565,Z1584,Z2349,(R Z3260 u128 128)⟩,⟨Z953,(R Z1817 u97 97),Z2488,Z3639⟩,⟨(R u85 Z1168 85),(R u101 Z1987 101),(R u84 Z2693 84),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1245 57),(R u120 Z2047 120),Z2825⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,Z1506,Z2256,(R u121 Z3039 121)⟩,⟨Z681,Z1712,Z2374,Z3422⟩,⟨(R u92 (R u84 Z1024 84) 92),Z1866,Z2591,Z3743⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3980 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1325 92),(R u57 Z2080 57),(R u120 Z2891 120)⟩,⟨⟨Z495,Z4167,Z495,Z495⟩,Z1532,Z2275,(R u121 Z3144 121)⟩,⟨Z795,Z1754,Z2409,Z3501⟩,⟨(R u21 Z1078 21),(R u37 Z1908 37),Z2640,Z3813⟩⟩,⟨⟨⟨Z159,Z4058,Z159,Z159⟩,Z1393,Z2147,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z528,Z1554,Z2335,Z3209⟩,⟨Z903,Z1796,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3598⟩,⟨(R u21 Z1133 21),(R u37 Z1959 37),(R u120 Z2678 120),Z3901⟩⟩,⟨⟨⟨Z285,Z4106,Z285,Z285⟩,(R u21 Z1452 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1597,Z2354,Z3317⟩,⟨(R (R Z959 u17 17) u20 20),Z1824,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3651⟩,⟨Z1180,(R u101 Z1998 101),(R (R Z2775 u53 53) u56 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3960,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1265 121),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z417 1),Z4138,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1513,Z2261,(R Z3099 u128 128)⟩,⟨Z700,Z1726,Z2380,Z3443⟩,⟨(R u92 (R u84 Z1030 84) 92),Z1870,Z2600,Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1353,(R u121 Z2096 121),(R (R u120 Z2906 120) u128 128)⟩,⟨Z501,Z1539,(R u37 Z2284 37),Z3168⟩,⟨Z814,(R Z1761 u97 97),Z2416,Z3519⟩,⟨(R u21 Z1083 21),(R Z1931 u166 166),Z2644,Z3821⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4067,(R u84 Z177 84),(R u84 Z177 84)⟩,(R u92 (R u84 Z1429 84) 92),Z2165,(R u121 Z2933 121)⟩,⟨(R Z538 u15 15),Z1562,Z2341,Z3227⟩,⟨(R u84 Z922 84),Z1800,Z2470,Z3610⟩,⟨(R u21 Z1143 21),(R u37 Z1970 37),(R u120 Z2684 120),Z3908⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4113,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1470 u157 157),Z2217,(R u121 Z2977 121)⟩,⟨(R u92 Z597 92),(R Z1604 u79 79),Z2359,Z3321⟩,⟨(R u84 Z969 84),Z1834,Z2551,Z3666⟩,⟨(R (R Z1204 u20 20) u56 56),Z2016,(R u120 Z2791 120),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
