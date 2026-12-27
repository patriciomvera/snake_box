import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2716483 : Store4 := (node (node (node (node (node (lf 57349) (lf 35738356244535) (lf 6913040483) (lf 3195235)) (node (lf 47832446984199) (lf 972891882010476680) (lf 62129856897103) (lf 131955757547606)) (node (lf 96768164659336) (lf 5704933395) (lf 16443547861) (lf 96768164659336)) (node (lf 12550856883) (lf 6510321755) (lf 141304358904033) (lf 12550856883))) (node (node (lf 13221666949) (lf 12819325111) (lf 1062975421309026468) (lf 1474612)) (node (lf 6241394709) (lf 7315497029) (lf 140203773255855) (lf 139653412798566)) (node (lf 15906250925) (lf 121510599237843) (lf 2056315) (lf 15906250925)) (node (lf 34088551858198) (lf 139103053766869) (lf 3195139) (lf 34088551858198))) (node (node (lf 112161729912964) (lf 1613893) (lf 1071983720075411622) (lf 125356405981236)) (node (lf 1351717) (lf 7449731143) (lf 1153054011731837136) (lf 1351717)) (node (lf 16040468655) (lf 122610110881991) (lf 68727664902204) (lf 16040468655)) (node (lf 4094124083) (lf 12913288357932669026382) (lf 3227943) (lf 4094124083))) (node (node (lf 14161207443) (lf 1468220762757849094) (lf 13429734148748914294828) (lf 123158187999296)) (node (lf 1324087980348203014) (lf 12396644407632502292496) (lf 2056439) (lf 1324087980348203014)) (node (lf 132503030849681) (lf 16711950553) (lf 69827176415294) (lf 132503030849681)) (node (lf 4362575925) (lf 17114587351) (lf 3293509) (lf 4362575925)))) (node (node (node (lf 1204357) (lf 69823350956079) (lf 1876069) (lf 3342701)) (node (lf 14429642899) (lf 118761216049288) (lf 69826438291535) (lf 125359358771296)) (node (lf 1532077) (lf 14698586323) (lf 16712130791) (lf 1532077)) (node (lf 1482805) (lf 53332555767885) (lf 141304224751841) (lf 1482805))) (node (node (lf 4765048839) (lf 140200551833775) (lf 1892455) (lf 1753174)) (node (lf 10805797015) (lf 14832771277) (lf 1144045712428351662) (lf 139654620758136)) (node (lf 15906218125) (lf 9003002018649834406036) (lf 8523833435) (lf 15906218125)) (node (lf 12819292327) (lf 139103053717709) (lf 3293443) (lf 12819292327))) (node (node (lf 11745222791) (lf 1459221259950268420) (lf 66527500755045) (lf 139650057355316)) (node (lf 1315079681447600132) (lf 16040730831) (lf 1153054011597390000) (lf 1315079681447600132)) (node (lf 1450033) (lf 9076770979996205891734) (lf 139104127525053) (lf 1450033)) (node (lf 12819325107) (lf 15101321435) (lf 3195179) (lf 12819325107))) (node (node (lf 3556941843) (lf 13893165191) (lf 132507057823917) (lf 136352327729216)) (node (lf 15503646887) (lf 14027448465) (lf 2056419) (lf 15503646887)) (node (lf 12953460881) (lf 8255152219) (lf 9445881521099734106302) (lf 12953460881)) (node (lf 8389140541) (lf 53332622934096) (lf 3342663) (lf 8389140541)))) (node (node (node (lf 2483134469) (lf 11732696719620923932718) (lf 59930162274341) (lf 3342703)) (node (lf 14429905047) (lf 1695949) (lf 140203907735783) (lf 139653010145376)) (node (lf 3288703013) (lf 14698569875) (lf 17114783959) (lf 3288703013)) (node (lf 29140413874196) (lf 6510321741) (lf 141304224555201) (lf 29140413874196))) (node (node (lf 11208417415) (lf 35738356260897) (lf 495453140528414790) (lf 1966192)) (node (lf 1318945) (lf 13758931085) (lf 508967238281003088) (lf 1318945)) (node (lf 7449485359) (lf 1761367) (lf 16980599003) (lf 7449485359)) (node (lf 1499317) (lf 1826911) (lf 3244303) (lf 1499317))) (node (node (lf 1204243) (lf 14295801989) (lf 1941613) (lf 123157516910646)) (node (lf 15369347237) (lf 16040845519) (lf 811091) (lf 15369347237)) (node (lf 62126769446957) (lf 14564384981) (lf 9445872513899808129212) (lf 62126769446957)) (node (lf 1548349) (lf 140202833862863) (lf 3326251) (lf 1548349))) (node (node (lf 5704425477) (lf 127008023044231) (lf 139104127590605) (lf 126458065109076)) (node (lf 1035927981531652230) (lf 14027432081) (lf 1728691) (lf 1035927981531652230)) (node (lf 3691421747) (lf 14967087323) (lf 9408965512754617893054) (lf 3691421747)) (node (lf 8389107757) (lf 123710025212065) (lf 3293515) (lf 8389107757)))) (node (node (node (lf 10000343173) (lf 140200686117047) (lf 486444291670442020) (lf 3342715)) (node (lf 14698373275) (lf 5436448837) (lf 140203907735727) (lf 139653278580836)) (node (lf 3020201997) (lf 50583239802948) (lf 16577650871) (lf 3020201997)) (node (lf 9002857884217955877012) (lf 8389369941) (lf 9482770506746634698944) (lf 9002857884217955877012))) (node (node (lf 145136138895364) (lf 35738289045536) (lf 127008828350631) (lf 100067638165556)) (node (lf 53330676293649) (lf 5436465223) (lf 141303419363565) (lf 53330676293649)) (node (lf 4228243471) (lf 51682885648406) (lf 16846119099) (lf 4228243471)) (node (lf 2039989) (lf 69825498701911) (lf 3178789) (lf 2039989))) (node (node (lf 10403094675) (lf 1026937276964839556) (lf 68727060930637) (lf 138550679928886)) (node (lf 125906229436549) (lf 53331750412305) (lf 2023669) (lf 125906229436549)) (node (lf 12953460911) (lf 16711885015) (lf 69827243532351) (lf 12953460911)) (node (lf 4094124085) (lf 14967070935) (lf 3309887) (lf 4094124085))) (node (node (lf 117110136283269) (lf 14564335815) (lf 1135039063399170220) (lf 139652204838996)) (node (lf 1368201) (lf 16174948497) (lf 16712114389) (lf 1368201)) (node (lf 3691405331) (lf 9224371956933029675162) (lf 141304359002305) (lf 3691405331)) (node (lf 139101174472877) (lf 9445746397716005126304) (lf 3293521) (lf 139101174472877))))) (node (node (node (node (lf 155655) (lf 69823350956091) (lf 194620404039779) (lf 3211625)) (node (lf 1252030384766599174) (lf 114362498449544) (lf 62129856897071) (lf 136353804124246)) (node (lf 385069) (lf 6107619411) (lf 16443547829) (lf 385069)) (node (lf 12282388627) (lf 68725718605909) (lf 141304358904001) (lf 12282388627))) (node (node (lf 7231862348606289805445) (lf 140200551866551) (lf 1099004218327990436) (lf 1490998)) (node (lf 4093812749) (lf 7315628109) (lf 1144046262788341966) (lf 138554572243056)) (node (lf 12684992677) (lf 121510330671253) (lf 8523849851) (lf 12684992677)) (node (lf 30239925518358) (lf 123709890928845) (lf 3227907) (lf 30239925518358))) (node (node (lf 1216014783430647814) (lf 55531042086981) (lf 1108012517094375590) (lf 126455917625396)) (node (lf 29140078338053) (lf 7449862223) (lf 1153054011731837104) (lf 29140078338053)) (node (lf 16040452263) (lf 9076798002144061571270) (lf 68727664771132) (lf 16040452263)) (node (lf 8254890043) (lf 12913288357382577635406) (lf 3309863) (lf 8254890043))) (node (node (lf 14161240211) (lf 1468229558850871302) (lf 13429788191944442740780) (lf 125357211287616)) (node (lf 1324114368627269638) (lf 12396716465226540220432) (lf 2023651) (lf 1324114368627269638)) (node (lf 16174686381) (lf 1117015867454570708) (lf 69826371108926) (lf 16174686381)) (node (lf 68723839311925) (lf 17114587343) (lf 3211591) (lf 68723839311925)))) (node (node (node (lf 1204359) (lf 69823216705591) (lf 55531981545509) (lf 3211631)) (node (lf 118209782145171) (lf 647245) (lf 69826438291503) (lf 126458870415456)) (node (lf 1532079) (lf 14295916691) (lf 16712130775) (lf 1532079)) (node (lf 33538661720085) (lf 68725987057749) (lf 141304224751809) (lf 33538661720085))) (node (node (lf 10134560903) (lf 17114325175) (lf 61029942616135) (lf 1835104)) (node (lf 12819112087) (lf 15906513101) (lf 1974385) (lf 139654889193596)) (node (lf 1433647) (lf 9002984002601856041108) (lf 8523833403) (lf 1433647)) (node (lf 12819292311) (lf 1008927827197329612) (lf 3326211) (lf 12819292311))) (node (node (lf 1771031555610981269512) (lf 14295867589) (lf 66528037642343) (lf 105565330604086)) (node (lf 1315106069726666756) (lf 14027448463) (lf 1007715) (lf 1315106069726666756)) (node (lf 35737416622097) (lf 9076798002144061472918) (lf 9445872513900345131228) (lf 35737416622097)) (node (lf 12550824091) (lf 123710025162959) (lf 3244331) (lf 12550824091))) (node (node (lf 5704425491) (lf 15503909063) (lf 139104396091597) (lf 138551351017536)) (node (lf 15503515783) (lf 132506252353743) (lf 2056403) (lf 15503515783)) (node (lf 16174817457) (lf 6376087635) (lf 9445881521099733975230) (lf 16174817457)) (node (lf 4094074925) (lf 53332622934048) (lf 3162443) (lf 4094074925)))) (node (node (node (lf 2483200005) (lf 12953575611) (lf 486445941139456068) (lf 3252619)) (node (lf 118209782145159) (lf 1794253) (lf 132507192058063) (lf 126459138850916)) (node (lf 4094042157) (lf 981902380739747986) (lf 17114783927) (lf 4094042157)) (node (lf 32988905898004) (lf 8389402717) (lf 141303956250849) (lf 32988905898004))) (node (node (lf 13355901063) (lf 35738289143856) (lf 495453140528414758) (lf 2031736)) (node (lf 4362346513) (lf 15906611405) (lf 508967238281003056) (lf 4362346513)) (node (lf 4228243495) (lf 52232641470535) (lf 16980598971) (lf 4228243495)) (node (lf 1581239) (lf 53332690034775) (lf 3211543) (lf 1581239))) (node (node (lf 1543675923) (lf 15369543813) (lf 68727060930661) (lf 125356540198966)) (node (lf 15369412773) (lf 16040714383) (lf 811059) (lf 15369412773)) (node (lf 62126769446929) (lf 136903762043093) (lf 9335178535360133824700) (lf 62126769446929)) (node (lf 35738222026805) (lf 15101321423) (lf 3211569) (lf 35738222026805))) (node (node (lf 5704687637) (lf 1035945575865442438) (lf 139104127590573) (lf 131955623329876)) (node (lf 11879637157) (lf 132506252353741) (lf 9224480056518695862450) (lf 11879637157)) (node (lf 3959857203) (lf 16846135515) (lf 141304359002361) (lf 3959857203)) (node (lf 139101174472891) (lf 9445746397716005191888) (lf 3342667) (lf 139101174472891)))) (node (node (node (lf 13221568645) (lf 12953575599) (lf 486445941139210276) (lf 1179664)) (node (lf 6241394715) (lf 6241787981) (lf 132507191861423) (lf 131956831289446)) (node (lf 7315234853) (lf 50583239802900) (lf 2039929) (lf 7315234853)) (node (lf 1499191) (lf 8389369933) (lf 9482761497348356702400) (lf 1499191))) (node (node (lf 1122439) (lf 35738154827808) (lf 131407143297191) (lf 116560312827956)) (node (lf 12953329809) (lf 6376005711) (lf 132507192107217) (lf 12953329809)) (node (lf 7449600047) (lf 47834259308566) (lf 1144052860663316666) (lf 7449600047)) (node (lf 2040001) (lf 69825498701903) (lf 3227941) (lf 2040001))) (node (node (lf 12013707411) (lf 1630279) (lf 68727060930605) (lf 139650191573046)) (node (lf 1368103) (lf 62128917192781) (lf 2056437) (lf 1368103)) (node (lf 11879702673) (lf 15101272277) (lf 69826438225983) (lf 11879702673)) (node (lf 68723570860085) (lf 17114587355) (lf 3350935) (lf 68723570860085))) (node (node (lf 98966046916740) (lf 14027382921) (lf 1135037413527748780) (lf 123159664394326)) (node (lf 1450149) (lf 1728595) (lf 16980549861) (lf 1450149)) (node (lf 12282405043) (lf 1810525) (lf 141304358969585) (lf 12282405043)) (node (lf 139100905971885) (lf 9445746397715736690848) (lf 3211615) (lf 139100905971885))))) (node (node (node (node (lf 141838207991812) (lf 35738356211759) (lf 15504023779) (lf 3244397)) (node (lf 1252047976952643590) (lf 118760544960648) (lf 69826572574799) (lf 138552827412566)) (node (lf 163831125229612) (lf 5839151123) (lf 16443416757) (lf 163831125229612)) (node (lf 12550824083) (lf 6241869909) (lf 141304358772929) (lf 12550824083))) (node (node (lf 2617434119) (lf 17114325179) (lf 9003074083391570215076) (lf 1572928)) (node (lf 6241624085) (lf 3984911095072614285324) (lf 1080995317645164718) (lf 139654083887216)) (node (lf 15906218149) (lf 9003002018649834406084) (lf 8389615707) (lf 15906218149)) (node (lf 34088551759894) (lf 139103322218709) (lf 3252619) (lf 34088551759894))) (node (node (lf 11745239183) (lf 55531042021381) (lf 1108016365720617126) (lf 131953475846196)) (node (lf 55528894341157) (lf 14027448519) (lf 9445818464107209818288) (lf 55528894341157)) (node (lf 16040583343) (lf 8191327264458147414166) (lf 68726725247036) (lf 16040583343)) (node (lf 4501284810151336230938) (lf 123710025195735) (lf 3326247) (lf 4501284810151336230938))) (node (node (lf 7748434236364146507923) (lf 14430101703) (lf 139104396091621) (lf 126456722931776)) (node (lf 11745419399) (lf 15101206735) (lf 2023635) (lf 11745419399)) (node (lf 132504104607917) (lf 1794139) (lf 140204578824383) (lf 132504104607917)) (node (lf 4362575917) (lf 1843297) (lf 3227975) (lf 4362575917)))) (node (node (node (lf 9798992004) (lf 69823216672815) (lf 59930430971973) (lf 3244399)) (node (lf 12282159239) (lf 745549) (lf 13503521126143398363182) (lf 136354475212896)) (node (lf 12483674284) (lf 14698602707) (lf 16712130743) (lf 12483674284)) (node (lf 32988906012708) (lf 6510321749) (lf 141304224686305) (lf 32988906012708))) (node (node (lf 11208302727) (lf 17114325167) (lf 56631493189671) (lf 1867876)) (node (lf 14966595735) (lf 14832738501) (lf 62129856946225) (lf 14966595735)) (node (lf 3288719399) (lf 9003002017000365523092) (lf 13946306041455445753914) (lf 3288719399)) (node (lf 12282290327) (lf 1135030266232520908) (lf 3350935) (lf 12282290327))) (node (node (lf 6493974569610265067656) (lf 15369609413) (lf 66528037642341) (lf 116560447045686)) (node (lf 12148121765) (lf 14966972615) (lf 1007699) (lf 12148121765)) (node (lf 62126769446959) (lf 9076798001593970114710) (lf 9445872513900345131196) (lf 62126769446959)) (node (lf 16845856923) (lf 140202833862871) (lf 3260715) (lf 16845856923))) (node (node (lf 46732801122323) (lf 14430036103) (lf 139104396091565) (lf 139650862661696)) (node (lf 127005875364007) (lf 15101206733) (lf 1859795) (lf 127005875364007)) (node (lf 132504104607889) (lf 8255168603) (lf 9445881521099197104318) (lf 132504104607889)) (node (lf 68723570810925) (lf 53332622835744) (lf 3195211) (lf 68723570810925)))) (node (node (node (lf 4630683653) (lf 140200686117051) (lf 486445941139456036) (lf 3187075)) (node (lf 1269787) (lf 1794255) (lf 132507192058031) (lf 131956697071716)) (node (lf 7315267629) (lf 1744981) (lf 16577781975) (lf 7315267629)) (node (lf 12685058213) (lf 68725718556749) (lf 141303419248833) (lf 12685058213))) (node (node (lf 13356032135) (lf 35738289143840) (lf 468430992672604198) (lf 2064508)) (node (lf 6509830161) (lf 15906480269) (lf 508967238012370992) (lf 6509830161)) (node (lf 3154436111) (lf 52232641372183) (lf 17114816731) (lf 3154436111)) (node (lf 2039991) (lf 69825498701915) (lf 3277079) (lf 2039991))) (node (node (lf 3025491222364862709779) (lf 125908377247941) (lf 62129722662989) (lf 126456051843126)) (node (lf 15369281669) (lf 1712209) (lf 679987) (lf 15369281669)) (node (lf 11215908654132681342992) (lf 15101272279) (lf 9445872510601273245884) (lf 11215908654132681342992)) (node (lf 4362575931) (lf 17114603743) (lf 3326257) (lf 4362575931))) (node (node (lf 46732801122309) (lf 14027382981) (lf 139104127393965) (lf 136353669906516)) (node (lf 1368229) (lf 16175079633) (lf 16980582645) (lf 1368229)) (node (lf 3557187603) (lf 16846151899) (lf 141304359002353) (lf 3557187603)) (node (lf 139100906021045) (lf 8302034753247350751392) (lf 3178833) (lf 139100906021045)))) (node (node (node (lf 13221601413) (lf 140200686117039) (lf 1099008066820260036) (lf 116557896908816)) (node (lf 6241624091) (lf 7315529805) (lf 140203773452495) (lf 136354877866086)) (node (lf 7315365933) (lf 46734747664404) (lf 17249018101) (lf 7315365933)) (node (lf 34638307581975) (lf 123709890978005) (lf 3162371) (lf 34638307581975))) (node (node (lf 1122437) (lf 12953575585) (lf 1108016365720846534) (lf 117659824472116)) (node (lf 15100813457) (lf 7449747535) (lf 141303419347153) (lf 15100813457)) (node (lf 4058562945784431820814) (lf 51682885550102) (lf 2072701) (lf 4058562945784431820814)) (node (lf 136352328237236) (lf 69825364451415) (lf 3309861) (lf 136352328237236))) (node (node (lf 14161191059) (lf 56630687948871) (lf 68726792429645) (lf 116561118134336)) (node (lf 56628540203047) (lf 53331750395921) (lf 2007267) (lf 56628540203047)) (node (lf 16174686383) (lf 136904298930389) (lf 69827176546398) (lf 16174686383)) (node (lf 8389107771) (lf 140202699579599) (lf 3178821) (lf 8389107771))) (node (node (lf 1237015) (lf 14027366537) (lf 1957999) (lf 125358687682646)) (node (lf 1351817) (lf 5839167571) (lf 16980549845) (lf 1351817)) (node (lf 12550840499) (lf 53332555817045) (lf 141304358969569) (lf 12550840499)) (node (lf 864795044787683500) (lf 9445746396616225063072) (lf 3244383) (lf 864795044787683500))))) (node (node (node (node (lf 1106053) (lf 69823350956087) (lf 15436906723) (lf 3309933)) (node (lf 12282159251) (lf 118761216065672) (lf 69826572574767) (lf 139652339056726)) (node (lf 1433773) (lf 14430150867) (lf 17114800375) (lf 1433773)) (node (lf 837769598330101906) (lf 8389369947) (lf 141304224751857) (lf 837769598330101906))) (node (node (lf 4764917767) (lf 12819292335) (lf 1099008066820014244) (lf 1736788)) (node (lf 414364153214615564) (lf 14027432133) (lf 1144046262788145326) (lf 138555109113976)) (node (lf 15906349229) (lf 8117540287063797563540) (lf 8389615675) (lf 15906349229)) (node (lf 12282388647) (lf 139103322218701) (lf 3260675) (lf 12282388647))) (node (node (lf 13892722831) (lf 1459212463857246212) (lf 62129454243941) (lf 138550545711156)) (node (lf 55528894275589) (lf 14966989007) (lf 1153054011731607728) (lf 55528894275589)) (node (lf 16040452239) (lf 9076798002144061571222) (lf 141304224522429) (lf 16040452239)) (node (lf 12819341499) (lf 140202833862875) (lf 3162411) (lf 12819341499))) (node (node (lf 1220629) (lf 15503843527) (lf 132507057823949) (lf 131954281152576)) (node (lf 15503581351) (lf 16174948559) (lf 2023603) (lf 15503581351)) (node (lf 132503030833297) (lf 6376104027) (lf 9445881521099734106334) (lf 132503030833297)) (node (lf 68723839311917) (lf 53332689952801) (lf 3293511) (lf 68723839311917)))) (node (node (node (lf 1089541) (lf 11732417495893935570990) (lf 57731139018789) (lf 3285391)) (node (lf 14429642887) (lf 181425459019852) (lf 13503584177088541343790) (lf 138553498501216)) (node (lf 1417261) (lf 14430134419) (lf 17114783975) (lf 1417261)) (node (lf 32988906012692) (lf 68725987057741) (lf 141304224686273) (lf 32988906012692))) (node (node (lf 13355786375) (lf 1581121) (lf 61029808136231) (lf 1884262)) (node (lf 999903581619536014) (lf 15906480325) (lf 62129856716849) (lf 999903581619536014)) (node (lf 4228259887) (lf 9003002018649834291348) (lf 17114833147) (lf 4228259887)) (node (lf 9076653868811560468630) (lf 1135028616763703500) (lf 3211529) (lf 9076653868811560468630))) (node (node (lf 7674638256168252850312) (lf 15369674949) (lf 1621357445551800420) (lf 117659958689846)) (node (lf 11611185285) (lf 16040714439) (lf 1007667) (lf 11611185285)) (node (lf 35737416605713) (lf 123709622509781) (lf 9445872513900345000124) (lf 35737416605713)) (node (lf 9224227824150620029082) (lf 15101321431) (lf 3309867) (lf 9224227824150620029082))) (node (node (lf 3556941829) (lf 15503777927) (lf 132507057627309) (lf 123159530176596)) (node (lf 127005875298439) (lf 16174948557) (lf 1859763) (lf 127005875298439)) (node (lf 1466419) (lf 6376087579) (lf 9445881518900173848766) (lf 1466419)) (node (lf 8389107765) (lf 53332488618016) (lf 3244363) (lf 8389107765)))) (node (node (node (lf 4630814725) (lf 12953575607) (lf 468429893160960036) (lf 3219847)) (node (lf 14698111123) (lf 14631420108) (lf 140203907735759) (lf 136354743648356)) (node (lf 4094009381) (lf 51132995510293) (lf 16577781943) (lf 4094009381)) (node (lf 12148056213) (lf 6241820749) (lf 9482770506747171700928) (lf 12148056213))) (node (node (lf 7305658333200028598407) (lf 292768064666468384) (lf 495453140528185382) (lf 2080894)) (node (lf 6510092321) (lf 1695823) (lf 508966138500743216) (lf 6510092321)) (node (lf 7449468967) (lf 51682885648454) (lf 17114816699) (lf 7449468967)) (node (lf 1581237) (lf 53332690001999) (lf 3326231) (lf 1581237))) (node (node (lf 10134659219) (lf 125908377182341) (lf 62129722662957) (lf 131953610063926)) (node (lf 125906229502117) (lf 62128917192783) (lf 67076786634802) (lf 125906229502117)) (node (lf 11216124826914795126800) (lf 136904298930391) (lf 2089087) (lf 11216124826914795126800)) (node (lf 68723839311931) (lf 140202699612375) (lf 3277119) (lf 68723839311931))) (node (node (lf 117110136283283) (lf 14564253893) (lf 1080994217999302828) (lf 138552693194836)) (node (lf 1450151) (lf 15101206673) (lf 16712114405) (lf 1450151)) (node (lf 3959873587) (lf 14698569883) (lf 141304359002337) (lf 3959873587)) (node (lf 139101174472885) (lf 9445746397716005191840) (lf 3244369) (lf 139101174472885)))) (node (node (node (lf 11074183301) (lf 17114341567) (lf 1099008066820260004) (lf 117657408552976)) (node (lf 4093911061) (lf 6241755205) (lf 140203773452463) (lf 138553901154406)) (node (lf 12685025453) (lf 50583239688212) (lf 1153058410315284696) (lf 12685025453)) (node (lf 34088551858214) (lf 139103322218715) (lf 3187075) (lf 34088551858214))) (node (node (lf 1187977) (lf 9445602264933595480224) (lf 1108016365720846502) (lf 123157382692916)) (node (lf 15101075617) (lf 6375989319) (lf 132507057660081) (lf 15101075617)) (node (lf 12819243183) (lf 423386199232135190) (lf 68727664902236) (lf 12819243183)) (node (lf 4228358203) (lf 69825364418639) (lf 3211559) (lf 4228358203))) (node (node (lf 10403111059) (lf 56630687883271) (lf 68726792429613) (lf 117660629778496)) (node (lf 56628540137479) (lf 62128917192721) (lf 2007251) (lf 56628540137479)) (node (lf 132504104607919) (lf 16711885013) (lf 69827176546366) (lf 132504104607919)) (node (lf 35738221977645) (lf 14967038159) (lf 3227973) (lf 35738221977645))) (node (node (lf 47832446984211) (lf 118761216065732) (lf 69826572574823) (lf 126458199326806)) (node (lf 1450121) (lf 6107603027) (lf 16980549813) (lf 1450121)) (node (lf 12148170899) (lf 68725987057755) (lf 141304358969537) (lf 12148170899)) (node (lf 1564735) (lf 1859683) (lf 3318163) (lf 1564735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ab632a844b0cad 0xce2357c5230ac1 0x133418c46b185fa 0x87408646b38a7e) (w 0x13342b04215842a 0x155426d8550843b 0x14441ee83428aa3 0x10d426981a28aab)) (q (w 0x108426e84268d6b 0x167c2dc80ca8843 0x10fa213c0050b3a 0x157a35bc4e709de) (w 0x13ac2b346b988fe 0x133c0d046bb89ca 0x1afe26a83388d7b 0xc9e19784df064d))) (q (q (w 0x152a197c1710341 0xc6a360c4fd0a5e 0x14441a346c385fa 0x1b1e07e81988d8b) (w 0xd161a284e50695 0xcaa364c3cb04ca 0x1b02365c07904a2 0x18d431386250af2)) (q (w 0x2fc33546cd8c6e 0x86c08646cf8d1e 0x100421842138426 0x18cc1af86268437) (w 0x1b4e1b0862a8da3 0x15e42a746d58c66 0x185c2f646d78a5e 0x1b6e297854e8db3)))) (q (q (q (w 0x147a36ec2fd066d 0x13e428f46df89ea 0x14bc0fd854e8dc3 0x15cc28f46e38aee) (w 0x1b9e0d986248dcb 0x9ac22146e98c46 0x1bb613583488dd7 0x1894377c1bb0c65)) (q (w 0x1bce291855c8de3 0x189237ac4cd0ab9 0x92c19246f7836e 0x1bee17e831c8df3) (w 0x153237ec5230abd 0x9b41a546ff8a5e 0xd121a5c51107c2 0x81c2b0470184da))) (q (q (w 0x1b6a382c5230e07 0x112434447078aee 0x1c2e0b881908e13 0x4d609c8135033d) (w 0x8e2386c24b064d 0x142c343470f83fe 0x13f433a47118a0e 0x13f431d471389ea)) (q (w 0x17fc2f8463b89fe 0x1c56082828f0b9e 0x3238bc4990219 0x16b42e8471984da) (w 0x87c05745d1820a 0x1c76299810c8e37 0x16da38fc47f0ac5 0x9b41a445b78b5a))))) (q (q (q (q (w 0x1c8e226862c8e43 0x88c08647258c62 0x1c9e29485608447 0xfca394c53106f1) (w 0x173c082472b874e 0x1cb616784a88b9f 0xa5a397c2af0981 0xb34398c371055a)) (q (w 0x1322399c3fb07fa 0x1cde236873582c6 0x1c6e05f83d50e35 0x150a39cc21d0671) (w 0x151239dc39303de 0x5c40c7473d88a6 0x1d061b984f28e7f 0x1cc619587310651))) (q (q (w 0x67a3a1c5230a85 0x107c3164745840e 0x1d0a3a3c45108a6 0x2e411d474983c6) (w 0x93c211474b82a6 0x1d3e29c84f28e9b 0xbbc30d874b0c61 0x3e4125828905e2)) (q (w 0xd7c28d81ef0de2 0x1d1431b47518c42 0x18d42c585730c4a 0x188406d81710ea2) (w 0x1d462b886368b17 0x162c3a9c1b50c45 0x162e27c835f0a3e 0x18d23aac4d5031d)))) (q (q (q (w 0x1d5e29085310e76 0x18dc2b881ff033d 0xe8431a81ef0e86 0xd7c398832906f6) (w 0x13e4279816f0c42 0x1d143a847318612 0x18940e4832506e2 0x340dd818704a2)) (q (w 0x69c311873100b6 0xc243ab84f302de 0x6e4310858b052e 0x36c284826706be) (w 0x13e421c843b006a 0xa3c36c860a830f 0x1c0a0e4c48d034f 0x162e1dc8745099e))) (q (q (w 0x11e2305c52f0acd 0x49620e8423024a 0x1c0e0fa81fb0219 0x632398c0e90c45) (w 0x184c2f7475182e2 0x1d6626584148eaf 0x10723adc3b9066d 0x14cc279475d88e2)) (q (w 0x134c0cf475f830a 0x1d8e0b8819e8ec3 0x1922d5c5ad0b55 0x1344209406582fe) (w 0x60427945ad8632 0x1d9e3ad86368ecb 0x15122bfc2fd0afe 0x3d43a3476983d2)))))) (q (q (q (q (q (w 0x10e431a838b0ed2 0x18c42bf86250a3a 0x61c313826b0c52 0x162c398451d84b6) (w 0x189428e85730c6e 0x9ac31480db0afe 0x147612d81870c4e 0xbf428e857b0ecd)) (q (w 0x189c12d826b0c52 0x9ac314451d830e 0x162e291853e8aff 0xc6a398c2070ec5) (w 0x1d9e1c6874780e6 0x189c17e825b0eb5 0x15fe31b857f030e 0x1dae26d83e10acd))) (q (q (w 0x7fc0d4819f0c45 0x1dac28f83410ade 0x36c26a82fd0c52 0x18b439e86308edb) (w 0x9dc13c8423098e 0x3dc378862103c6 0x10e428d81b901ea 0x10ec0c386270716)) (q (w 0x10e628e85090a3e 0x96c19b876b0c51 0xec40c386270eda 0x142421c84db0ace) (w 0x10e621d851d0afe 0xd041d886dd0c51 0x13d4297851f0ace 0x10e431a434184b6)))) (q (q (q (w 0x189c28e857f0682 0x61e21d8509030e 0xd0632984530cad 0x63a21cc1e30a85) (w 0xa5a28ec17103c6 0x131c26182c508de 0x131c09084c08aff 0x13e41a9851e8ed7)) (q (w 0x1dbe1af851e8edb 0x1dac23d477189f2 0x14dc086476b8982 0x1dd616a83ee8ee7) (w 0x168e2d285a30009 0x16960c884d50635 0xc7a3bbc2a10a7d 0x39c086477980ce))) (q (q (w 0x1df60ff855e8ef7 0x63a3bfc4530a7d 0x172c0824781899e 0x1e0e26584128b97) (w 0x150a2f7c5ef051d 0x1e1e18c8785899a 0x107a3c4c3b10ae1 0x133c2b0478b88e6)) (q (w 0x167c2ce80048f1b 0x167e1c6831a8b3b 0xcf23c7c38d07d5 0x148c3bf479180fa) (w 0x1e2629087888eff 0xc623c9c3db0ae1 0x14bc2b447958482 0x1e660ff81a48f2f))))) (q (q (q (q (w 0xca23cdc2fd0675 0x108a3cec06706f6 0x8ac2b8479f84ae 0x63c26785428f43) (w 0xc2c0c184f28f47 0x1cc1c686c28f4b 0x1ea6039818e8f4f 0xc1c1a347ab83de)) (q (w 0x7340e584f28f5b 0x116c0f685408397 0xa3c36c85fa839b 0x133419b43c38786) (w 0x136c369851e8db3 0x1b4c1ea85668da7 0x18ac21d8509030e 0x78c2a0443b830e))) (q (q (w 0x10ee21d86368da7 0x18aa3d7c3cf07e9 0x10ec31b857d030e 0x1ec61cc85428877) (w 0xaac26147b383de 0x134421847b5898e 0x1b0a3dcc33b0f6f 0x11402747bb8732)) (q (w 0x1efe23f855c8f7b 0xd0a3e0c3990635 0x15aa3e1c30d078a 0x100421947c587aa) (w 0x1f2616784a68f8f 0x1f2e244848b0e29 0x10fa3e6c4d10869 0x132c21847cf880a)))) (q (q (q (w 0x1f4e17683fc8fa3 0x11442a647d5874e 0x1f661e783fa8faf 0xc9a3edc4530a81) (w 0x1f3419d47dd86f6 0x1eb61a787ac8f9b 0x110a3efc4650a99 0x13a42b447e1805e)) (q (w 0x1f9628784428fc7 0x123f3c2f5098d 0xf341a245ab8b56 0x88e11482228fd3) (w 0x1512114c2f50991 0x9bc14347eb8732 0x1fbe1e686c48fdb 0x10d23f8c47f0965))) (q (q (w 0x1dcc2b447f38802 0x1fde17a82868feb 0x10723fcc3a50651 0x4323fdc467049a) (w 0x1f023fec1f903e6 0x9bc3fb47ff80e6 0x200e0f486589003 0x15bc2b584990ee5)) (q (w 0x6840ff856a900b 0x177a403c4cf0a42 0x1d5e124828f0eae 0x1dcc08682250ad5) (w 0x15b4270856e9013 0x15be1aa86c88adb 0x1b8a364c50b0ed9 0x23c1a546e389fe))))))) (q (q (q (q (q (q (w 0x1d36280874c8697 0x1e7a3b6c4fb0f15 0x16a4002478b8a02 0x16862d080048b53) (w 0x412002c5a70009 0x172408245a78b8e 0x4162e681048b8f 0xa3a2e4c5eb051d)) (q (w 0x17c414745cd8bda 0xa3e2f9828e8bd7 0x14b2201c6010805 0x18542d3452d8c32) (w 0x172630a85c88b4f 0x171a2d0c6170b41 0x185c2e645c78c2e 0x100e30b84028b9b))) (q (q (w 0x17022ddc6130b75 0x184c2ef45c18c26 0x179630985e48bbf 0x412002c60f0009) (w 0x17fc2f041058c1e 0x179e2ff85e68bc3 0x16a22f6c5ff0bf1 0x17fc2f545a98bfe)) (q (w 0x17162ed85c48bd7 0x322eac5db0ba9 0xc9c18585db84a2 0x17c627e83a50652) (w 0x17ce17a824f0511 0x110a2fcc1e10475 0x180607485ff8a2e 0x183e1e383d1052d)))) (q (q (q (w 0x11dc309c1270a9d 0x185624884c288ef 0x1a6a30bc1530471 0x152a30cc449089a) (w 0xbac1f9447788ee 0xc9415784768f3f 0xe9427e86c10a5e 0x2036074843e9017)) (q (w 0x1774123480f8922 0x1054265853e9023 0x153c090871c9027 0x14bc2b541218aa2) (w 0x1c9e1da87268e3b 0x205616b82db051d 0x205e2f5860708c5 0xc6240cc1790341))) (q (q (w 0xed41f5481b86fa 0x2076288871c876b 0x207240fc5330a9d 0x20862bc83e1043e) (w 0x1021dac3810769 0xd4419440418562 0x208e159854e8563 0x1be2412c2650aa9)) (q (w 0xf6414b48278752 0x10c2415c3df1053 0x20be200882d88fe 0x1c72418c4cf033d) (w 0x114425848338af2 0x20de16d83ee906b 0x12c241cc2c30961 0x23c380483b88fe))))) (q (q (q (q (w 0x20f622984128e03 0x204e229838b1025 0x6fc10881050bad 0x8460478720820b) (w 0x7742ebc5270a85 0x20fe28885708e43 0x32365c5050d95 0x157a047c089011e)) (q (w 0x20c4420c12f0262 0x17d2418c12f025a 0xd0a2fac2e30b92 0xd1a421c51504d6) (w 0x182a422c30706a2 0x8ac38e48478aea 0x4bc09681a49093 0x213608985449097))) (q (q (w 0x213e22e82430b59 0x19b2428c1d70bad 0x9c21a485387c2 0x4c409687c6886b) (w 0x215e200841490ab 0x216615f82c30861 0x131a21ac0250869 0x1004209485b8922)) (q (w 0xa7c151841a90bb 0xac618382b090bf 0x1582430c46d0425 0x199a431c2030a56) (w 0x1a92432c5750af2 0x2196432866d0b1e 0x1a8c33585830d55 0x9ac21e46a390ca)))) (q (q (q (w 0x10d2433c49110cb 0xaf42ae48698802 0x8d2435c3bb07da 0x1e0c2a0486d8406) (w 0x213608a884c8f07 0x15ac2b884910b35 0xc1c1a886ec90df 0x96c1d883448ddb)) (q (w 0xcac15683ac90e3 0x21d624b860a90e7 0x13fc0fd846d0dfd 0x1df623e877c90ef) (w 0x13fc36dc5750db5 0xa6414e86b290f3 0x8fc43084c890f7 0x21f6248843e90c3))) (q (q (w 0x10fa436c1d710d9 0x21da43fc49501da 0x13b421e48818aea 0x220e1358491069a) (w 0xc62442c4e90ae1 0x20ac1a2488785fe 0x8544024889811e 0x8543fa488b8b06)) (q (w 0x1fd62c1816502be 0x2182446c21f0ad9 0x163c0b682f90176 0x1fd424887b482db) (w 0x210a3fac5830922 0xeb2421c351060e 0x14cc2a64861852a 0xc64206853e911f)))))) (q (q (q (q (q (w 0x182c0a28808881b 0x153243bc877103a 0x2246086870308da 0x12442b384e9087d) (w 0x13a421e48938af6 0x224c24881870ace 0x8b440248938af6 0x225e0f48542912b)) (q (w 0xbfc40d48998726 0xc1c1a983289037 0x22761c583ea9137 0x43244fc39307d5) (w 0x16b20afc16502be 0xa5a2d6c38b08a6 0xa6420948a184ca 0x229603b800c9147))) (q (q (w 0x14fa453c3070d95 0x79c11d48a98a4a 0xa1c00d827e9157 0x22b612c827e8037) (w 0x1292457c0770655 0x207430588b1828a 0x9b40498344903b 0x22ce187800c8127)) (q (w 0x1dcc08682250ad1 0x1daa0b0c16702c2 0xea43604167892e 0x8b42b448b588d6) (w 0x58426348b78932 0x141c2bd851e82c3 0x215642a82389173 0x98242cc85907d9)))) (q (q (q (w 0x178430348bb8052 0x47400a84610492 0x14942a148bd8636 0x81406e819e917f) (w 0x230e06f81a29183 0x216415e82b90861 0x2316228854490b3 0x10fa433c51110cd)) (q (w 0x141c2ab843d0876 0x142da80828877 0x1e3e05b878e918f 0xf4c464c2e507f5) (w 0x233616682729197 0x152a467c5130f2d 0xe9419348d18b1a 0x2356232854a91a7))) (q (q (w 0x1f8246bc4530f05 0x119c26447e1805a 0x236e0f188d691b3 0x104a39ec1e30e79) (w 0x15e43cb48dd88a2 0x1036291840c91bf 0x23862ce85dd0491 0x107a471c3090659)) (q (w 0x10fa472c46901ae 0x107a0c3c43d030e 0x7a43a148e7880a 0x1424202818691d3) (w 0x23b6183832491d7 0xc92477c7750505 0x1052478c35b049e 0x8ea479c401088e))))) (q (q (q (q (w 0xfea426c1e7109a 0x23de1aa88f585ea 0xdae1b3836b0635 0xca247cc40509e5) (w 0x13e447dc3250042 0x23fe103861691fb 0x1e3a480c17109ad 0x12642b649038772)) (q (w 0x15b40a380ae920b 0xbd41aa83f2920f 0x242e133843c9213 0x159a486c50f093a) (w 0x15b2487c50f0922 0x63a488c49707a2 0x2456039891383c2 0x93c195491782e2))) (q (q (w 0x125c1f1856c9233 0x22b600d88ac9237 0x13ec29781f90a99 0x16ec065491d88e6) (w 0x24860f7818e923f 0x1082491c4050e99 0x13f43fc4925849e 0x24a629788b6924f)) (q (w 0x24ae1a382cd0691 0x24b62858353068d 0x147a372c5070dc9 0x81c11a492f8a12) (w 0x13d41ae87f89263 0x21ce43983288ff3 0x402499c5d302ad 0x10c249ac0c10292)))) (q (q (q (w 0xcc1a3493788fa 0xc1c1a989398686 0x164c28f493b8a16 0x107a49ec50b06ae) (w 0xc41a4493f88ca 0x250e1e983f29283 0x22c62b388b10ad5 0xee438249458a0e)) (q (w 0x24662808918928f 0xd44413c4fd104d 0xf7c3804949860e 0x235627d88d49297) (w 0x9bc20280eb0fc9 0x25360f0873e8fcb 0x253e1e783550e01 0x1bf2490c1711241))) (q (q (w 0x5ac264495188fe 0x2556127832692a7 0x223a4abc0b30475 0x4fc262488f88ca) (w 0x4a6094847892b3 0x108a4adc30b1231 0xf4c1fa495d880a 0x1ca61e2872892bf)) (q (w 0x8ca3efc4fb0fbd 0x9ac2224961840e 0x81c0d049638a2a 0x78c0c6496582e2) (w 0x25a61bd83ee92cf 0x81c1a183b10ac5 0x25b617384c692d7 0x25be26482c90985)))))))) (q (q (q (q (q (q (q (w 0x21da494c5751251 0x8bc0de48778aea 0x25ce127827e92e3 0x10824bac26505ce) (w 0x126c26149778182 0x25ee133828692f3 0x23b24bec0b70469 0xf641a348ed849e)) (q (w 0xc341a3497f861a 0x260e276841c9303 0x152a4c2c2f50511 0x13ec29784650aea) (w 0x262609b848e930f 0xc923d0c5130f41 0x1b024c5c3a509fa 0x154a4c6c3a50aee))) (q (q (w 0xf4443a498f86f6 0x6c157825890eb 0xbac0b3499184fe 0x22ca0b3c5810522) (w 0x14541a2834704e2 0x22ce0a084a684e3 0xa24167802f04e5 0x143c21e499384fe)) (q (w 0xa8c1b3828e932b 0x1bb628a86ec932f 0x1c523b2c5170ec9 0x1b824ccc20b041a) (w 0x101430046e186ba 0x1b403a85aa9337 0xe7c1868728933b 0xb9417682968e53)))) (q (q (q (w 0x233e11188ce933f 0x152c09381c70219 0x140447649a18a9e 0x268e291873a91db) (w 0x5c40ba8017118d 0x269618b818f0326 0x137437cc3a30df1 0x247c2e549a789da)) (q (w 0x26a608d8544923f 0x51e0a382d30949 0xb4e0f689a90319 0x2040d180290675) (w 0x26ae15c82629353 0x1ce610383b90e71 0x1f3a453c351114d 0x179430647cf81da))) (q (q (w 0x1bd637a8338935b 0x26be18383511231 0x1e5a4d8c4ed0e99 0x154a4d9c4910a1e) (w 0xdec4dac45103a2 0x2e41f784b70476 0x21924dbc15305be 0xee43df4865880a)) (q (w 0x93c19649b98a46 0x125c4b649bb8a02 0x3ac137844292db 0x10ee248843a937b) (w 0x1e524dfc3610a3d 0xe2441b479586f6 0x270616a827e906f 0xff20adc15b0f79))))) (q (q (q (q (w 0x1d6a3dec2f506b6 0x21ae43582b9099a 0x13223e7c5170f9d 0x15aa4e1c46b05e6) (w 0xad409449c58a42 0xad627c889a8253 0x247244dc3071259 0x15d44d9491d8af2)) (q (w 0x23b61a888ec925b 0x17ca4d3c35b134d 0x11243f945f386b6 0x26ce22487c68fe7) (w 0x224a434c44910d1 0x14240c348938a1e 0x203e287880e830f 0x223a478c50111e1))) (q (q (w 0xd444ba488f89f6 0x17c61ad85f092eb 0x220a417c447105d 0x112442b48838a22) (w 0x202e2bb880a90af 0x20723fac50f0fe9 0x113441e481d8a22 0x224627f8890907b)) (q (w 0x22aa430c29110c1 0x143c43748ab82a2 0x1104271844490df 0x11161ca884e8883) (w 0x21da427c39510f5 0x31c0c848778a22 0x271e2bb860a90f7 0xfe22f6c5ed0c0d)))) (q (q (q (w 0x144c42443f985ea 0x4bc3b084328c0f 0x7ec2a847618262 0xd6c1f941fb88da) (w 0x17ec1e0484985ea 0x1e445249c98b9a 0xcb413b8328914b 0xc341a64277914a)) (q (w 0x5e40d1434d8a22 0x1ddc18c417980fe 0x1d643ed4395872a 0x4b409b84b48eb3) (w 0x1f1610f87c49397 0x6840cf80250109 0xac0178344810b 0xf3c0448270939b))) (q (q (w 0x115c38a40098012 0x273e20b84150542 0x274628a826b0f85 0x274e29483bd0ab9) (w 0x98a35ec6bd0abd 0xefc38a49d58bd2 0x15dc30349d7877a 0x11dc239854a93b3)) (q (w 0x1374276832c93b7 0xfb414d83ea865b 0x142c2c386de93bb 0x18cc1a986288dbf) (w 0x16a42e180e293bf 0x194c224865493c3 0x27962d485ce93c7 0x53e2fa814f0e29)))))) (q (q (q (q (q (w 0x17d628d89df0c4d 0x186a406c4051019 0x16a42de49e7807e 0x172c2e080e08b7b) (w 0x27ae1df856293d3 0x27b623582ef0981 0x227a4f7c5ab051d 0x8bc37b489f816e)) (q (w 0x1464045834693e3 0x4c213408b861e 0x12c2213c18d031e 0x27ce242855d0576) (w 0x7f220dc18b0835 0x17ba4fac1070216 0x12324fbc3b70766 0x1cc3d149f98262))) (q (q (w 0x6414049fb8732 0x20324fec251064e 0x179413149ff8a2e 0x143c2b44a018bde) (w 0x27562d589d49407 0x1e460d7825b0f21 0xce2502c0670e7d 0x143c46f4a0780fe)) (q (w 0x8402c800c91bf 0x1663c6819e8043 0xe9427e830711f5 0x282e1bd83189413) (w 0x47608b811d0829 0x1f3612f80810f99 0x16ee06485bb0b95 0x283629283830a7d)))) (q (q (q (w 0x1fda4a0c0351281 0x148c2a04a0f86b6 0x284e17d831a9423 0x64a50ac20712a1) (w 0x12242ae4a178182 0xd3c1fa4a198776 0xe0c4434a1b879e 0xac627e82b0943b)) (q (w 0x14fa3d7c3550f5d 0x150250fc52506ce 0x632293c52703b6 0x7442a84a218822) (w 0x44e08987149447 0x1bea512c5230f7d 0x171c2df4a278482 0x14fc14d84b08b7f))) (q (q (w 0x2443d6429b88b2 0x16fe2df80e288b3 0x173a22cc51908b1 0x1ae2514c2090406) (w 0x21a43cd4a2b8fa2 0xe5617e839490d3 0x382516c4df068d 0x132c2194a2f8b8a)) (q (w 0x168a518c47f0f7e 0x37c3e64a338102 0x4cc09d84328f9b 0x21400285b4946b) (w 0x245426a8766946f 0xb0c15d84b49473 0x27661ea89d8896b 0x27e11c809f0465))))) (q (q (q (q (w 0x16aa3d8c1e90f61 0x15dc38e4a3b8102 0x28fe12f833a947b 0xefc19b82c10de5) (w 0x21a612f88689483 0xa1414182f506c5 0x26ae4d583369487 0x22fa522c22b1259)) (q (w 0x16040b048bf8706 0x19b20b0c2f50922 0x291e330864b13b2 0x692524c29f11c1) (w 0xf0410386bd085e 0xafc2d089d50bf6 0x292e14c83ee8bf7 0x191c31f89d90c91))) (q (q (w 0xe541474a4d8c72 0x293e1de83bf0a46 0x29460ef80c50325 0xfe2529c9d90c45) (w 0xf5430543f98b02 0xa5a52ac50f0922 0x27c43104a57878e 0x3be077844293e3)) (q (w 0x1c41c2839713dd 0xb04294828e870b 0x1582294c5630ac2 0x1a6252cc52b037e) (w 0x296e329868913b2 0xc7252ec4650841 0x14b2524c31b1492 0x10a0e1c3690386)))) (q (q (q (w 0x133c29f40438272 0x182c0e387168273 0x107409184e3100a 0x1f7c23284fb14ba) (w 0x168c30241238a5e 0x144c10c883286d3 0x1c5e03f80548c0b 0x21f2501c4911405)) (q (w 0x15aa43ec50f080a 0xcea10cc5130432 0xa3c2da82bf0106 0x1d417e899d000a) (w 0x13a420e400580da 0xe1603583848107 0x16d6287849f138d 0x8d240cc07f1031))) (q (q (w 0x1072052c0a50142 0x292c1474a5f880a 0x292e00a85ab016e 0x1d5a530c053118d) (w 0x2fc3154a63802a 0x299e10285ce94cb 0xa5a529ca530c6d 0x5c44d44a6985ca)) (q (w 0x272415d883894d7 0x1d5a41cc453143e 0x1cc3104a6d906e 0x29c636181b714df) (w 0x29ce06884690841 0x189253ac0730c91 0x22dc4044a7194e2 0x2416116890494ef))))))) (q (q (q (q (q (q (w 0x8b40864a798e06 0x18b4434862e94f7 0x21bc4c9857094fb 0xcc41b1822f0482) (w 0x212a2b8c3150a36 0x206411c85a30102 0x21342e7484b840a 0xfc17c828890df)) (q (w 0x9041f780b90c36 0x21444374a7f8632 0x188c425863510df 0xa641f389f70bd6) (w 0xc6400a83b3076e 0x1b0c0d88a7f05fa 0x146c198836305fa 0x121f3c3e5062a))) (q (q (w 0x13a4407862114fa 0x146c2cd83b10ae2 0x16289819b045e 0xa6400284090ead) (w 0x541d983b705aa 0x1b0c11582fd0632 0xf942cd83e7037a 0xd8c53f822f0a36)) (q (w 0x166c17e8331062a 0x1611783e50a36 0x292a1f3c84b10dd 0x15c619d80530102) (w 0x21bc11d812f0469 0x203e0f185448eaf 0xf9a002c00514e1 0x17ac31a8623016e)))) (q (q (q (w 0x541d983b713ee 0x6321f3c2fd0632 0x2dc1f7484b899e 0xc641f3829910df) (w 0xf9e53886c305fa 0x10e631a84390c41 0x27124fbc1b107cd 0x10e411580050a26)) (q (w 0xf9c53883b10c6e 0x584318400593ee 0xf9e01f828282c3 0x27164e481e9117d) (w 0xbf418c82a10ed1 0x92441c81608ed3 0x10c430d862f0a1e 0x17743ab84cb0166))) (q (q (w 0x7a42ce85a90a86 0xcec02980810c56 0x5453882bf0586 0x271436182fd0632) (w 0x18dc53880050c46 0x17ea002ca710ed2 0x1431a405384be 0x58621680e2800b)) (q (w 0x74e0e981df0b9d 0x2882002c1b10009 0x1884267880f03c6 0x1453883190872) (w 0x25dc0c641df85fa 0x133c40781e308a2 0x90421c86210c5a 0x1417e8a710632))))) (q (q (q (q (w 0x212c2a141df83be 0x143a386468873 0xfba002c2fd03be 0x90412d80b71382) (w 0xedc1d983630ae2 0x77e28d833107ca 0x26841b1c3a7052d 0x271c38e849f093a)) (q (w 0x1f5c25845718a1e 0x124424f86310e06 0x86c317850f138e 0xec415f82bb0586) (w 0x17ee2bb852f09fe 0x1bfc2e7812b0e05 0x4ae27f845108ae 0x29c25b80b305c1))) (q (q (w 0x32408c81170222 0x17dc2dc812b082a 0x168c2ce85a902ee 0x624200886909ae) (w 0x1ac18c8243002a 0x1c72053c2fd0636 0x275428780290f32 0x126438141198c5e)) (q (w 0x4ae07f86c7098e 0x18c40b782f51486 0x46420080a709ae 0xcc418a825b066a) (w 0x19c27f83b10a36 0x15dc18c8241002a 0x17ec17e831b00d6 0x14bc2b842e18c56)))) (q (q (q (w 0x29c4c444578aee 0x115c317821b0fe6 0xcec04085a30c1a 0xd941b6836f05c2) (w 0x15dc03585fb1392 0xec418a81df0c56 0x5431b800509fe 0x29c418c82430636)) (q (w 0x13fc09540a785fa 0x29e05386228257 0x5405380b714d9 0xedc17e83190636) (w 0x4620efca710766 0xc6c00a83b100a6 0x15dc53882fd0632 0xcd431b80050c56))) (q (q (w 0x18bc12f88e080a7 0x14c146836508ae 0x5431b80050762 0x18ac17e83190636) (w 0x271c250880880a7 0xe9c2738473052e 0x13fc38381990a9a 0xa5a08cc5770a5e)) (q (w 0x138c250842508e2 0x1c0c116871d0ada 0x17f41e083650232 0x14c19d80810b46) (w 0x5403384ff0762 0x1ac31b862b0aee 0x90452e863103be 0x29c31680d30632)))))) (q (q (q (q (q (w 0xbf4311831b000a 0x2041b4846280a7 0x12d419d84b102a2 0xa2c15f82bb0586) (w 0x2974318806b00a6 0xc6c18c80150482 0xbf4311862d01a6 0x29c002853d14e2)) (q (w 0x28c02540058362 0x185c0a980430476 0x15b40a380ae8087 0x2024086850f044a) (w 0x14e11689068097 0xc6a051c5750245 0x1617e800514de 0x1b0a025c0530095))) (q (q (w 0xe3400240a794de 0x15d453c8878815f 0x77e1cc86348247 0x20d42a5428b800a) (w 0x18ac09185770c62 0xe5c4e482bb0586 0x141b3837b0762 0x2bc14584ff0a5e)) (q (w 0x140c069895c8517 0xa2e145862085c3 0xda60ae81630219 0x2bc315436d8202) (w 0xdbe5298634815f 0xf9436780bf148d 0x15b42878146872f 0x87c2bb871b1066)))) (q (q (q (w 0x19aa1e0c6590c96 0x181452344258366 0xe5c1fc83c1084a 0xdbc057439787ca) (w 0x135a057c0050732 0x102c065416182c2 0x167429685b909ae 0x2740f587170b56)) (q (w 0x63c18e801703b2 0x5c403983990e16 0xbf414580af14d6 0x432002c00506ce) (w 0x18da057c2270442 0x27c43124005800a 0xa2e03a8a608443 0x1e3c17e87670441))) (q (q (w 0xb3c2b343c1800a 0x135a1fcc273059a 0x70e2d5840b0386 0x153426481410e05) (w 0x13fc23582ef13da 0xf6c1f18296884b 0xda424c84c488e3 0xaa4250c1f50e06)) (q (w 0x14bc235854b0a9a 0x21ec0e144b589fe 0x70e18e8191031e 0x1260728049006d) (w 0x39619b80270515 0x188a1f3c2f707cd 0x1536310852d8362 0x2f411d81530c35))))) (q (q (q (q (w 0x1c1c02581d10162 0x15dc27f83d50dc6 0xdec09185718c62 0x2cc1f3861a8bef) (w 0x9040f485a90eae 0x96c18d831900e2 0x1fc1cc82fd066e 0xf0431586b10102)) (q (w 0xf9e00282210a9a 0xa5c175812b0505 0x48c53b839f09ce 0xf5431884b51102) (w 0x4ae2bb852f04b6 0x2c405e80430c35 0x215c08c862c8087 0x33437f80c908a2))) (q (q (w 0x14c0258703021e 0x18bc15b80390086 0xe7c1d38457052e 0x16e409584ab0ae2) (w 0x16842ce85b10b5e 0x19c03882410b46 0xf5417e831b0632 0x17dc2bb862109fe)) (q (w 0x1f431083e70c6a 0xbf419b808100fe 0x18ac11086b107aa 0xe61e080050a9a) (w 0x2922021c1830019 0x12e0c881c3002e 0x2922029c3c10c55 0x5d400b85410822)))) (q (q (q (w 0x63c0c9831d099e 0xbf43ff40cd85fa 0xc74025831a821f 0x46608780388097) (w 0x46403e83d5072d 0x1ac417e831b06f6 0xe40298073000a 0x29bc3ff804a8233)) (q (w 0x5c453586b100fe 0x62400282fd0232 0xa2c066404b8072 0x14a066c02703c6) (w 0x1ac419b80cd06de 0xe402582fd000a 0xe448b804a800b 0x7844d24005800a))) (q (q (w 0x1600286368073 0x12e102814d0471 0x38a029c1530bf1 0x3360bc88190266) (w 0x68c2ac820d02c1 0x179c13141198342 0xa4071c0e30b86 0x1af40d2842f026e)) (q (w 0x81c1df82fd0676 0x4dc071412b800a 0x158c02c82c1085e 0xbf419b8027040e) (w 0x16aa071c0050d62 0x81c40c8a4f00e2 0x884296812b0102 0x18ba0b0c7bb000a))))))))) (q (q (q (q (q (q (q (q (w 0x297420286311076 0xa8431680d30846 0x16ac14782430532 0x5d627f8241002a) (w 0xbf40ba83850631 0x81c40c83bf077a 0x58431a80050102 0x5d629682210256)) (q (w 0x1014318882d0c5d 0x34c2118a5d07fe 0xa3c2d582450c5a 0x1b0c18e8241053e) (w 0x58431a84ff02ea 0x206409583350102 0x88417e852d040e 0x4ae00283bf077a))) (q (q (w 0x88409580e30a59 0x266c3e4880c81c7 0x38c310412b8a2e 0x157c4fc823281c7) (w 0xbf4537831c82c3 0x5e607181758312 0x28a44eb88410465 0x121c25941a594a2)) (q (w 0x5c0d282488387 0x24540c984cf02e6 0x17ac18b80e303c2 0xefc14f85c90bba) (w 0x5e43748005077a 0x29e0718189014e 0xbf435880e50639 0x20a0bcc0a701c6)))) (q (q (q (w 0x69646a846509f6 0xcdc07180270071 0x1b9c05386b105fa 0x694316403982f2) (w 0x17ba0bcc6350c62 0x188a122c0e10b82 0x39435840398072 0xe417e831b014e)) (q (w 0x10b4131403981c6 0x170c2ac85e709ae 0xcd408c81a30342 0x5c4f740a7877e) (w 0x39618e8191053e 0x168c2e5820d0a51 0x296400b81170b56 0xc5c14f89a50322))) (q (q (w 0x1fc53780e48233 0xef41df80a70676 0x29ac0b88189000a 0x29e071803905fa) (w 0x1ac403f811902e9 0x29ac0b880a70dba 0xe4071800505fa 0x1607182fd0e8e)) (q (w 0x8a01cc20b0b95 0x1db2011c4210252 0x125421f40a781a2 0x57424d84c481a3) (w 0x396381854901c7 0x1f4208cc58d11a9 0x54c11b412988fe 0xcfe12d833e82eb))))) (q (q (q (q (w 0x10ca1b7c8410385 0xe5e241838581ba 0x12ca1e0c1370abd 0x18ca1f3c4b7057a) (w 0x115e0dc842d800a 0x120e283857d0a3d 0x202222bc4570c41 0xbac072449b912a)) (q (w 0x127428789c681cb 0x119c1268420896f 0xd8e1cf83628a53 0x15660f187810da5) (w 0xa1414482c504e5 0x167623e84408ae3 0x16be06a82530841 0x16c626c84e30845))) (q (q (w 0xc722e1c0db0345 0x4cc08245f7802e 0x17ee4d583e8820b 0x4ac113c227035d) (w 0xbcc1fe45fd81d2 0x181617784c887fb 0x8a2306c36111e9 0x9744f746479322)) (q (w 0x37c4f2464b84be 0x167612d859c81bf 0x17de0c885f71491 0x13a05cc0b90c2d) (w 0x145c2fe4047808e 0x185e1008a668bfb 0x143c24f822d0f2d 0x464274893e8d63)))) (q (q (q (w 0x564090411989f6 0x1b1e23986fe8d87 0x13bc0c080d10219 0x1b3e28b80af035e) (w 0x1c7a36ec1530475 0x270c12c46e3840e 0x9fc07e80ff127e 0x1b9e17a87f70036)) (q (w 0x115c0da89170c45 0xd844974457885a 0x1d1e28d86f08e37 0x8523abc081147d) (w 0xb4438e4769923a 0x20223b6c52f0ad2 0x1c7411687030d8e 0x1f4624984408d8f))) (q (q (w 0x131a3ebc03f02b5 0x1d1c21648098926 0x94c06c8422885b 0x84c3fe823e901b) (w 0xbd43f38737092a 0x5ac3d3862b14ca 0x25743ca8120905b 0x13ec11f80fb02b2)) (q (w 0x744537818e81f7 0x84c3d38a6501f6 0x29c17e86e902e2 0x18c4226862d080a) (w 0x1bc43178189105a 0x26742f440fb885a 0x48617e831b0bf6 0x57c126896f052d)))))) (q (q (q (q (q (w 0x24fa0acc41d0a62 0x285c211415f89f6 0x562216c6fb0482 0x13ec3ef888f09d2) (w 0x127c46f415988ca 0x127e24f843e8bd3 0x257207dc0fb0441 0x18823cac25301aa)) (q (w 0x1644416c62b0f4e 0x1c5a07dc1b701f6 0xc6c2fb818f013a 0x2760b882fd00e6) (w 0x17de31881590c59 0x11242fb858f0c61 0x3ec37880050896 0x1c5e0b887a881f7))) (q (q (w 0x188407d81d10dd2 0x110207dc0fb03ee 0x8542f441f784ce 0x8fa10ac7fd03f2) (w 0x103c37d45e98d86 0x1f9a361c0050e16 0x112c34947a9892a 0x3ec31246958d2a)) (q (w 0x1f4613387d081f7 0x143c086877b093d 0x1d76126875c893f 0x432404c2e71011) (w 0x14cc43f855108da 0x130a419c54f09d2 0x242a41cc46d023e 0x36c2ce44938926)))) (q (q (q (w 0x215e1128a7a9077 0x1e5a434c7670d11 0xb944a14797894a 0x11fc475862e90f3) (w 0xf6c14b487f88fa 0xaae15584769103 0x7f23cbc76d0f2d 0xaac2a5488f838e)) (q (w 0x89e07682268557 0x89a44ac14d03a5 0xddc18942278a2e 0x6043b281cf00c6) (w 0x7600e804080c7 0xd32020c35513a1 0x145443241cf87ae 0xd361a78a088627))) (q (q (w 0x1f121bbc57710e9 0x13dc4df47658b0a 0x18362c9860c8f8b 0x21da406c5031019) (w 0x112c3f8486587c2 0x12d62ba84b48fe3 0x1d8213bc50504ed 0xc066476181ba)) (q (w 0x3362c680e48007 0x27ea072c58d0dcd 0x16d44d046e783de 0x89444845b58e3a) (w 0x8b6297822d10eb 0x1b1e31583d50d8d 0x21de1e4839f07e5 0x3ea46fc5bd0191))))) (q (q (q (q (w 0x6e43108753129a 0x6bc0ff856291d7 0x23d622084ef08fa 0x129a475c8eb0c65) (w 0x12414384410596 0xde13780eb006e 0xdec12080830aa5 0x20e4d6848c8093)) (q (w 0x14bc35888751259 0x208c37f42cb8aea 0x4fc1b8856c891b 0x119421284c30756) (w 0x1f7c381849911aa 0x190a09fc5750a5e 0x9446343ab80e6 0x23aa212c7b9086e))) (q (q (w 0xbe43eb46b194de 0x1ee62c3892e8dff 0x1ac2372c4f50dc9 0xc6a358c6330372) (w 0x12617e86fb0092 0x158c14582310f01 0xae416083ed0aba 0xee419c875b004e)) (q (w 0xdf4500423185fa 0xce401381210712 0xee43ad823105fa 0x20ec2b1412185fa) (w 0x8c61dc875b00b2 0x119427d8a0b0aa5 0x1f7c17a84a086fb 0x11942978575027e)))) (q (q (q (w 0x1cc0f0842c827f 0xe7c1e483f68713 0x1286172895e885b 0x4843c0c2070461) (w 0x9bc006412185fa 0x29143d386488faf 0x1b0a348ca450d22 0x1a64324865b14ea)) (q (w 0xda42bf849e9047 0x8944ca83db093f 0x15d44968491121e 0x1a4435888230a5e) (w 0x43423686148aff 0x24b4494822506d2 0x1a4435888230aea 0x1e6a2bfc57f09c6))) (q (q (w 0x1b3c300807d04b6 0x1374419461581d2 0x64c28b861503a2 0x1b0c207837b0cb6) (w 0x1cdc53a86fb0636 0xbf434c864905ea 0x15fc2c686b1000a 0x15fe2bf858d14aa)) (q (w 0x185634c84490d41 0xa5c0c9846b1445 0xc6c1bd8869081e 0x66c002828b0df6) (w 0xf6c289822b0eda 0xec419c8337004e 0x1ac417e85750c0e 0x19042248642804f))))))) (q (q (q (q (q (q (w 0x19541d586c28517 0x1414583ab8892 0xbf401388690d62 0x142bf828b0c2a) (w 0x1c2434540278d62 0x1ac41d58004881f 0x296c535809c8757 0x185417e89d90756)) (q (w 0x15fc145802707ca 0x18aa013c6b1000a 0x110a04ec4290242 0xce412d807d11ea) (w 0xa2e1dc85170eb6 0x27407482fd0c7e 0xc644cb8418813b 0x62c14784cb0486))) (q (q (w 0x274c2b189eb0abe 0x2784418813712c2 0x29ac40c8075133a 0x194410387310d86) (w 0x48621482fd0242 0x62e31c87810c7d 0x48434487810ca5 0x9c04e82fd0316)) (q (w 0x289a013c6b101f6 0x96c01e8a4314de 0x21c046879b001a 0xbd439b86cf00fa) (w 0x163428d83150662 0x9e01386b101d2 0x1ac43118a6f0d85 0x9e3168621004e)))) (q (q (q (w 0x9c04ec4490c5d 0x9e31686b1000a 0x8ec0a487750991 0x64c0608a5c8243) (w 0x12418e81d10482 0x12623284fb05fa 0x1220c5c42b066d 0x9e310802700e6)) (q (w 0x18b2024c6370596 0x14024809d813a 0x6c401340498d62 0xc76481862a8487) (w 0x18da024c0fb0092 0x138c1be87031252 0x57c2748a5d0482 0x12401382fd01a6))) (q (q (w 0x432024c0fb063a 0xc7627f8703103e 0x57618e815d0f51 0xc6c1bd81fb83f6) (w 0x1242c6802705fa 0x243c25a860e863b 0xce62c686370a5e 0xa5c4048149013d)) (q (w 0x5742c6839f074e 0x188c10382f50e6e 0x1634013831d0672 0x27412180fb0092) (w 0xa5a04fc6b1000a 0xe9c27487df019a 0x34c08c815f073e 0x9c024858d013e))))) (q (q (q (q (w 0x12630c8694804f 0x27e27484dd0a9d 0x1ac400280270e49 0x4ae0a2812a819b) (w 0x18bc0aec44b0c61 0x191422586428487 0x1c1c09581ae863b 0x64c0c881d102de)) (q (w 0x9041bd895d0182 0x9c17e86fb0636 0x3a428b89ff09f6 0x266c12d879b00fa) (w 0x4ae4168a6f019a 0x9bc2ab80430bf9 0x1f40958a4d0f2a 0x14f44cd825b0f36))) (q (q (w 0xf9406684fb004e 0x18c2021c19b105a 0x112c317412b804e 0x14021812b8256) (w 0x13ec1c440438d62 0x188407d80cd080a 0xc7448b86ac8673 0x10c01380050672)) (q (w 0xb82021c6b101f6 0xc760668043144e 0xbf418c838d0c55 0x10c06682e10482) (w 0xce412180048673 0x292013c0270d62 0xbf407d8319040e 0xc7429682e10482)))) (q (q (q (w 0x1b1a07dc0cd0086 0x13ec31b85770a1e 0x10c01380fb07ca 0x1ac4002812b019a) (w 0x10e2c486e0804f 0x33604680870019 0x1b5a07dc0b50c35 0x7c193412b842a)) (q (w 0x1b0210ac2570f16 0x95e27e852f0c26 0x1d6c18185ab1029 0xee41f682d713aa) (w 0xce643583ec863b 0xfa42fd83031029 0xe841d4829686fb 0x8d444a82388713))) (q (q (w 0x24d40c943ab9452 0x1ef405688488833 0x180447d87d6815b 0x12d627784f10306) (w 0x1e2a278c1511451 0x1e42296c40501aa 0x7fc23e84410d6e 0xa2c266821d0aba)) (q (w 0x20e2145c5170772 0x145c36781af0efa 0x7540f285ce8aff 0x8d4278823a8bf7) (w 0x7640f585ce89e3 0x209c27588d08bfb 0xf542da460188d6 0x16d6297850f0aee)))))) (q (q (q (q (q (w 0xeac278810303a5 0x23401d80368207 0x23626a8912806f 0xfd414383b1067d) (w 0x2cc30d82f7007e 0xd6c05883a5011a 0x402046c0270c4e 0x5240a980c113ce)) (q (w 0x3a40f0823b0326 0x188404686230c62 0x7fc05681ae83a7 0x7441ad84b5046a) (w 0x145c0e9858d1066 0xe9427e862301d2 0x188404680270c4e 0xf241bc408d8c4a))) (q (q (w 0x269c4c582970042 0x17c421f84e909da 0x89c2508037094e 0x145c058835b096a) (w 0x189c1d284fd01d2 0xde2ab807d004e 0x6bc0ff81e10469 0x145c01b835b096a)) (q (w 0x188427e862301d2 0x1f40138627074a 0x5bc267857e806f 0x163441981d1031e) (w 0x188c0748517006e 0x189c1d2862109fa 0x6ba01bc07d004e 0x95c0fe82230302)))) (q (q (q (w 0xdc31b85770e0e 0x145c1d2808d00fa 0x189c27e862301d2 0xa2a01bc625004e) (w 0x5cc0c7408d81d2 0x78420c823a815b 0x1c944db861b007e 0x18c429784fd01d2)) (q (w 0x320b7c623148a 0x14b43f281818f4a 0x5bc0e9c517080a 0x23431b852f016e) (w 0x9c31384fd0c46 0x188431280370c56 0x18ca01bc6230366 0xa2201bc0370ea6))) (q (q (w 0x66c0de416f85ee 0x14243b74227806e 0xcfe43d89e08517 0x11cc01281370c5a) (w 0x1d8c0d088190abe 0x14842f481ff0426 0x29940e8854f0aa2 0x189c27e81710e7e)) (q (w 0xa5a109c621004e 0x232c21683ab8faa 0x10662c883e514ca 0xe9409582130c6d) (w 0x13f421483e50b22 0x89c01b80270c4e 0x1dec23a82968427 0x11f421e843f04ce))))) (q (q (q (q (w 0x148429985310aba 0x153c2a8809f09c2 0x5a401f8046813f 0x2c405a82d50c36) (w 0xea41f583e9052e 0x13f404f837b0742 0x18ac1dc80270c4e 0x1cfc0e88227008f)) (q (w 0x27e01b86210426 0x87c095876d0711 0x27c31b850f016b 0x89c013862709fa) (w 0xee410e8230813f 0x68c014833c8257 0x170400142318102 0x8342e785cb0b52))) (q (q (w 0x18b443d82310256 0x18dc1dc8a591246 0x1cfc08b809f0af2 0x84c315870b0182) (w 0x9c3138429044e 0xe01b862102e2 0x142401380430c4d 0x20409b833e8087)) (q (w 0x10a44b287311032 0xa2a04fc20702e2 0xc013862709fa 0x21fc04f862c8427) (w 0x18ac10383b90ac6 0x84c2c386310c4a 0xdc00180430c42 0xa2a01bc0030376)))) (q (q (q (w 0x189c27e80438ae6 0xc01b8637004e 0xde1ad89548007 0x16d204fc255052d) (w 0x14c30d4213874a 0x128405880bd00a7 0x1894184824b052e 0xd6c20c832911a6)) (q (w 0x188400180670c62 0x189c31583a509fa 0x13b43f04227804e 0x17c4194880109ca) (w 0xc033822706b6 0x189c31583a509fa 0x18dc0468227804e 0xa2e1828a0684ab))) (q (q (w 0xc742f180a106f9 0xa2c03785a10b56 0x95431181710462 0x89c31883b90852) (w 0x95600186210c6e 0x131c220827b06d9 0x6343bd84950182 0x7440fc81f30ffa)) (q (w 0x18942c7816b008e 0x188c0b8812b040e 0x89c1f28255011a 0x84a023c6210c6e) (w 0x11c013862709fa 0xa842f08246811b 0x5cc20b84150b9e 0x404060818d09a6)))))))) (q (q (q (q (q (q (q (w 0x8d40a4812f02a2 0x1bc0f080b70476 0x18944db861b007e 0x6cc074862d0e4a) (w 0x9c31384fd03a6 0x188400186310a5e 0x18cc023808d0c56 0xe4b88047148a)) (q (w 0x189c27e85790169 0x1892046c50f004e 0xe023808d0006 0x13f40018043008d) (w 0xa5a001c0270c4e 0x16a2021c2a70592 0x2362fe806900de 0x119412789831231))) (q (q (w 0x1bc43d40b589fa 0xe84184832483a7 0x4406541f389fa 0xa5c1d086d68023) (w 0x13f424c84970ffa 0x84c238856c8427 0xa5a109c8b5043e 0x89448d42278742)) (q (w 0x11b408f84c484ab 0x13543ad411f858e 0xb1e27487de854f 0x23540d28531013d) (w 0x233c08f860a834b 0x243a08fc4970a26 0xf8c4824305878e 0x5ac4bc87fc863b)))) (q (q (q (w 0xd6c17283f2867b 0x223c252856c867f 0x15c03d436d93ea 0xd6c17683f286fb) (w 0xf461e884b68753 0xe844488255052d 0x190c2388123120a 0x48a12ac8b50a5e)) (q (w 0x246c14b83a107b6 0xe441f7422d845a 0x246c18e8874882f 0x20c131431d8a5e) (w 0x1d6c21781370582 0x8742b1878d033e 0xee439c82070102 0x20e4e985ea8103))) (q (q (w 0x8ec11a81510c2d 0xb0616d841684c7 0x8c220bc28b1475 0xa2c2d584170d7e) (w 0x120412e821a8463 0x6760ce86f48517 0x105e1d9838107d5 0xfb41f583811029)) (q (w 0x205c41881c28703 0x1c2c39f80c30bfa 0x17ac118806f03a6 0xce40b883b50702) (w 0x4bc0a740c393ba 0xed40f085f9046a 0x98c02585fa8387 0x163c4a943818bd6))))) (q (q (q (q (w 0x784037873e885b 0xb244b481a4887b 0x5ac21684c305aa 0x28ca0d2c4650b1e) (w 0x17ec131407f80fe 0xdec0e8812084c7 0x14bc4c385750fbe 0x15e4446412188ca)) (q (w 0x11c6174897a88db 0x53c2e382dd1265 0xb061608380829f 0x1a8c31882130c49) (w 0x1ff2109c5570a7a 0x1b5c05d803f02b6 0xb7c1bd86250c36 0x11ce1f683eb05aa))) (q (q (w 0x12c41bd84510d99 0xfc027447587de 0xb7c30d80bb02d2 0x11f40a3847505aa) (w 0x189423983b108da 0x155c27e80270a7a 0x84c25581890006 0x741d088e2809f)) (q (w 0xbc4174804d052e 0x1cfc0ad804500ce 0x8fc0e881f90ffa 0x15e410f8169007e) (w 0x2c427e862501f6 0x279200ec221009e 0x81410081110f9a 0x8d40c6862f00d2)))) (q (q (q (w 0x17e421e81e10e7e 0x6240018171016e 0xc744404045803a 0x1362ba88b50246) (w 0xb5c027c4170581 0xfac1bd804d0c62 0x114310801d07da 0x48c18e8226809b)) (q (w 0x18c205dc575116a 0xec41db80bb009e 0x11400e8621009a 0x18b200ec01d016e) (w 0x18c411881a503a6 0x14f41da80c3051e 0x18dc1dc89dd0672 0x18941108171003a))) (q (q (w 0x1bfc3fe816c808b 0x1c7a026c0b101f6 0x18c4518847f033a 0x624023862f009a) (w 0x88400e86370772 0x18ba022c625008a 0x158c19b842f0f02 0xee41038059043a)) (q (w 0x76022801d0c6e 0xf6c38e40458dd2 0x95c08f888f052e 0x13f42ba88b50db6) (w 0x192c21240478a26 0x5cc0c7806900de 0x12bc0a8814d0b9e 0x105c2fc81e10bd6)))))) (q (q (q (q (q (w 0x93c141404f85ae 0x11c027863080b3 0x18bc117801d0c46 0xfb44ee81890006) (w 0x11e02283eb06f6 0xce44ee81c307d9 0x11fc041404f90c6 0x18dc19c804f0206)) (q (w 0xc31789dd008e 0x1882023c0450312 0x188c023804f8362 0xccc2184047803a) (w 0x28bc4cb408389a2 0x2ee1f784b11396 0x3840a681330471 0x2ee05d88150b8a))) (q (q (w 0x93c16a88350839 0x10cc31683ff00b2 0x96c12f80bb0f8e 0x2ea061c3b3076e) (w 0x30c19d8437004a 0x26dc30d803f0106 0x11427e80030c5e 0x1e8423e83b3076e)) (q (w 0x181c2ba86310a5e 0x18dc00e86230762 0x188c0d880470772 0x7602280b7003a) (w 0x89a022c0d31245 0x10b419e817905de 0x2742fb8465049e 0x112c214853d0b1e)))) (q (q (q (w 0x574312801d0892 0xc3174047803a 0x272023c0470107 0x10a4023801d0242) (w 0x20c00e844b0c62 0x185404089e28177 0x18da061c44b0852 0x7422586230102)) (q (w 0x1a82023c0bb008e 0x170a040c6550102 0x1fe2e5810100fe 0x20a05dc2070255) (w 0x93c52e4047808e 0x6dc331408381a6 0x38600e84490106 0x40e2ba88b50459))) (q (q (w 0x38400e80830185 0x11a041c0470206 0x15d412a40c38dee 0x202070c1890596) (w 0x2ec31b40818956 0x20c02380e10102 0x72040c6230186 0x90c00e40838e4a)) (q (w 0x20c06989230177 0x72023c0470102 0x1343124081813a 0x2dc023404d808e) (w 0x1143924047809a 0x7402382430006 0x1160d88002803b 0x13bc27180f5035d))))) (q (q (q (q (w 0x297420e80af019a 0x13f412785af14e6 0xc0408465003a 0x11405d801d0362) (w 0x34c001401d803a 0x13f430040459246 0xa5a023c35b074a 0xbc13f404d90ee)) (q (w 0x7431540818512 0x18941ad8418803b 0x11541224083803a 0x1af205dc4b11396) (w 0xcd438f40c3866a 0x30c38f40cd905e 0x132061c47f105e 0x11c1ad82f510f2))) (q (q (w 0xdb2023c58d074a 0x95c1ea84770522 0x13f429785770e0e 0x3344b2404d874a) (w 0x6240268637040e 0x136318862d045e 0x15dc1ea83a908ed 0x13f410386370a5e)) (q (w 0x5c46f40cd874a 0x23cc42e82330222 0x2634383845103a2 0x18da070c3a509fa) (w 0x33440c80e10186 0x18b40238631009a 0x136041801d0f9a 0x27d2023c0470039)))) (q (q (q (w 0x95c11187970362 0x18dc2bb85130e0e 0x20c11784fd0c46 0x11c026801d074a) (w 0x273c06286208187 0x80c10481b113d2 0x26d43f840cd8c46 0x2f430d8153046e)) (q (w 0x14841d883f50162 0xb5406686b90e3e 0x1f1c4e9825f0176 0xe9427e882f0516) (w 0x18c41ad847f0802 0x13402380c30c5a 0x11e04e801d0106 0x13617382ef052d))) (q (q (w 0x13b4185821500f5 0xe941ad88f1006e 0x20e0c48047003a 0x188406989b111e1) (w 0x11c041801d074a 0x20e07e8288808f 0xc023c0470c5d 0x13b427289bc8177)) (q (w 0x3362c681fa8187 0x234c18580c30bb5 0x402070c35b124e 0x202c45980f5832e) (w 0x30c143844105ca 0x33413780eb0076 0x38403b8079001a 0x11c05d835b074a))))))) (q (q (q (q (q (q (w 0x504080401d803a 0x1dec08687e10d6e 0x139c0bf817d001a 0x11c022801c8177) (w 0xf341aa8342803b 0x11e0d5856a808b 0xd0a061c3570905 0x15ba066c307069e)) (q (w 0x137c1a140e18122 0x4463aa831a8207 0xfd208fc4510da5 0x2072090c3c9073a) (w 0x203400641238aee 0x4ae17a894f0556 0x14c417a88f10555 0x4ac0fe4147873e))) (q (q (w 0x1364271854f13b6 0x2a404b80991302 0x2fc29882930e52 0xe7c1f982f507ee) (w 0x1c4c18481468257 0x4ac341415b8cea 0xe7c1f9815b004e 0x187c47f864e8257)) (q (w 0x1434388865f0d02 0xbd415587c50a16 0x56e298839f09ea 0x19cc33c820702e9) (w 0x51c326865d0c3a 0xaac3e284e50a1a 0x1ac438d82f5128a 0x13d42a781d102b6)))) (q (q (q (w 0x2c429882950256 0xfdc05e80bf07e6 0x74411d412b873e 0x17e431d41478a9e) (w 0xbd43398153028e 0x9c00e865d0c3a 0x1a020a3c39f0a62 0x364006415b8dba)) (q (w 0x9d44c085b101b3 0x187a0aec94f068a 0xaac0ae865f02b6 0x2c4095814705ea) (w 0x25c0e883f3017a 0x2fc04c81fd0152 0x153c2a5812707ee 0x56a04bc531073e))) (q (q (w 0x197c30f809985ea 0x153c0e880970e52 0x2fc09581470a62 0xfcc1fb80bd0162) (w 0x78404c4097873e 0xd1c32f861f0c7a 0x137c27f83790152 0x4ac0a3809709b2)) (q (w 0xfcc29880bf017a 0x25e1cf83f70162 0x86204cc035035d 0x9941a1412b878e) (w 0xd3403d8926828f 0x51a0adc307069e 0x23220a3c3cb06aa 0x271a0aec3550796))))) (q (q (q (q (w 0xf1404b41698a22 0x40e26c810282e7 0x109a022c5110089 0xcda0bac45b08a6) (w 0x172a0bcc6f30b3a 0x28f20bec84d10a2 0x118a0cec511079a 0x10820d2c5d10c12)) (q (w 0x63c06084cf023e 0x19ba08fc1e30326 0xa5a0d5c027003a 0x5a20d8c3dd07ae) (w 0x81c35e4169879a 0xc9c1bd85448387 0x55e059815683f3 0x7e6120841103f1))) (q (q (w 0x7ee29785750fbd 0x5c40368075146d 0x80e15f871483fb 0x1b4104c3010635) (w 0x84e1d187d280db 0x86621988bb0861 0x1f62116c37f1151 0xe741fb4231817e)) (q (w 0xe643c287c0846f 0x91618b8544847f 0x1b9212ac2f70f5d 0x15cc364425786b2) (w 0x9d6282832484bf 0x492155c0670fb9 0x31442542bf89ee 0x115a160c1cd03da)))) (q (q (q (w 0xdbc38a42cb888e 0xe6c1c381dd03e2 0xba61e5893885af 0x2652178c3c51271) (w 0x13a429a8537093e 0xbde2c0890f0922 0x1f6a18bc577012d 0x148c2c589f305ae)) (q (w 0x28d442a42d788a6 0xe6c38a431d8802 0x7760ee81f1070e 0x492199c4cf0fb5) (w 0xb441a241258746 0x14144574335859e 0xcee1d183fc8673 0x151219cc30b0671))) (q (q (w 0x255a0f8c1f108b6 0xf144c0433d83d2 0xc2c03b8328869b 0xd6436f436d8a0a) (w 0x7c02d800c86df 0xece0f4893086ff 0xfba1dac58110b5 0x18121f6c38b109e)) (q (w 0x2ac1fd43fd88de 0x162428f4335866a 0xf6445083488823 0x2441838949108a) (w 0x23e04782708693 0x10ea138c00700f5 0x22c220bc92f09ba 0x40c26d826504d6)))))) (q (q (q (q (q (w 0xd542be83cd0186 0x111c42e40c38a16 0x1f8c0c3441988a6 0x3dc21f41878a0e) (w 0x109617788d881ef 0x13ca217c24b052d 0x15c02d834706ea 0xdd62338a5e80b7)) (q (w 0xcf213ec27d064d 0xe74534415382a6 0x1aec2aa433d8552 0x10ee16a886e886f) (w 0xb1616482c5086d 0x246412784ed057d 0x11fc51542bf86be 0x10d621a88c2886f))) (q (q (w 0x15e428887690ed9 0x115e3ca800c887b 0x13441a1825b0861 0x50c22142fb85f6) (w 0x129c28a826b080a 0xa44f441438946 0x48e1e681228053 0x125c1ee8511108d)) (q (w 0x116e288888a8887 0x16601d826900b1 0x32231c11d0b75 0x119e49d889b00ae) (w 0x83a236c3a3052d 0x4ec52c871503ce 0x176429185610de6 0x165419d420f8bd6)))) (q (q (q (w 0x9c600582708677 0x86192802106f1 0x22c2237c4db06f1 0x15d445a44738a6a) (w 0x26840a2860a88eb 0xad2241c52f0ad6 0xc1c1a988fd08ce 0x13f42ba8482892b)) (q (w 0x11b61ce846c893f 0xda2250c145094d 0x128e26385670a6e 0x1514265843502e9) (w 0x112c39f80690a86 0x3ba0bac1ef02e2 0x1d02077c51704de 0xc443a744a58622))) (q (q (w 0x88c250843e894f 0x12d628b80630352 0x6ba032c1ad00c9 0x145c07687cf028a) (w 0xa5c3fd84b481db 0x17fc0d782cf038e 0x140c0bd84050a2e 0xc3c18584eb0212)) (q (w 0xa5a030c31100c2 0x107c15784790926 0x7d40ca81458846 0x140c202851700c6) (w 0xc3c18584eb0212 0x18421f40638622 0x101428b80630352 0x1f243fd829680c3))))) (q (q (q (q (w 0x14e42ff843f059e 0x5ec03084f30ee6 0x42c2818517080a 0x65c0a240638212) (w 0x14cc29c806300ca 0x42403084f30396 0x140c0bd84050a2e 0x107c23484a080c3)) (q (w 0x13cc08681970aca 0x15c02e80ed035e 0xb3c030850302f6 0x1014074843f0bfe) (w 0x49c0cc40638a2e 0x19628180d7083e 0x194086808701d9 0x5ec202806100c6))) (q (q (w 0x3420280ee80c3 0x186202880d00c2 0x32031c50311c9 0x18a2032c0d90f16) (w 0x107206cc627004e 0xcaa04fc501013e 0x14ea076c30904e2 0x5e2084c7c90216)) (q (w 0x1bcc215862f01d2 0x42e00282fd066e 0x12b416183670391 0x8cc2b0855f0262) (w 0x1d0c29186d30546 0xbbc144412783c6 0xa7438a41318496 0x8ec11a8545025e)))) (q (q (q (w 0x69a097c84d10a2 0x1d0c2a081610546 0x148c2a183670a46 0x51637e86af0586) (w 0x15020b0c50111f1 0x4560f38233022a 0x105a0bcc4f50f71 0xf3c22c41958af6)) (q (w 0x6a61e38316834f 0xea20d6c4fb0eb9 0xd6c37c41c78746 0x4ae29a812a8393) (w 0x9520e5c30d05e1 0xd7c4b940bd817a 0x9561ee82c483eb 0xb5a0acc58f02b1))) (q (q (w 0x9c31a42a3889a 0x6dc53787bb058b 0xb5e513811e836f 0xc642a282a111c1) (w 0xa860f480710732 0xb1453782d70c49 0x1439281b70312 0xb5e3928004836f)) (q (w 0xb8412083990631 0x1417e82430c42 0x6de16b81b7058a 0x12441da850f01ed) (w 0x74450840f78c6e 0x18d437d80670332 0x90405d845101ee 0xb84031880d11ce)))))))))) (q (q (q (w 0xbd4013850301a6 0x240205dc405036e 0x18d431186210a46 0x173207bc2fd004e) (w 0xe541b282d7877e 0x99c29182970216 0x9c07b899b0c6a 0x12ac22786030806)) (q (w 0x1405d84290812 0x295a170c1b70a52 0xb8431b82f7121a 0xb860db84050a52) (w 0x3dc085839505ad 0x9c31a86370a46 0x3dc1de810a85af 0x9c31a863705ae))) (q (q (w 0xed4079887c81ef 0x100c17a82e101ee 0x6dc255844f0c06 0x2ec2148409000a) (w 0xc64531831a8177 0x3de126837481e7 0x22fc50688bd110d 0x42e17e828d0706)) (w 0xa362c085350609 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,139103724535895),(2,66527433515093),(4,1040455223477985427),(8,1315106069726666765),(13,118761216065669),(14,139102516093015),(16,41543324325933788479261859339272626310),(17,623994323798500117755466940549),(19,16979255381),(20,2619698896935045136423),(27,1031448024491663508),(28,14610393298168948572204),(32,127008694296791),(33,131406270963909),(34,1148541614467727558),(35,77380661420849020725026967),(36,1080990369707925609),(37,508942495712141344),(38,16175022289),(39,1499188),(41,648580473110831136),(44,1031441426616541319),(45,4990076945549871644891738849583251),(48,127008962437301),(49,1085493419445756077),(50,8449626716384896630918),(54,50583239565331),(63,29246342559189135040103373653181562884),(64,118761216049287),(65,118761216049317),(66,10256777048639016419346),(69,999917878961954963),(70,274748717414916102),(71,1040453574210543748),(73,999917878961954951),(75,9445872500154973249752),(76,74356280566225577106915463),(78,126459139006569),(79,8707894651365021622478),(81,9408979020804116955332),(82,51131653275669),(83,139103590695085),(86,32989308690452),(87,12819292332),(90,9335137994715808047252),(92,508960088569397265),(93,8523427210071659700309),(94,123709823836305),(97,1148554810285105367),(102,9076811516241478590662),(104,9076883578784056729766),(108,16980295892),(111,255033179546521786635035754500),(112,123709488226487),(113,9445818463005819134127),(114,626471413245747492231958921414),(118,73752555643291295095881863),(119,127008761110663),(121,30226540096645993136242764),(122,815248300718596232),(123,1099010815733571789),(125,9664471073),(129,1103503968993730758),(130,4648867771589668995111),(132,76776087835077566113988807),(133,4612190476567342407765),(135,68725315903541),(136,414377898989232148),(137,27203708975711765798461486),(138,563017027993190445),(140,9335137994716412084388),(142,468429893160902701),(143,8449491560009778503700),(144,8302021240249244057760),(145,77078356133924276428005582),(146,5111771407403391016009593230368964),(147,4686036000755103023157),(148,4686026999605779816518),(149,9445881507354026451127),(151,309512818435974972918651650080),(152,1085486271747956872),(154,30239925592079),(156,68726725247027),(159,9408979020804116873397),(161,9372026984762030350542),(162,38388006963242141405921340),(163,1108009217821393103),(167,18611159557574067129884908813524779052),(169,68727060570129),(171,91882494654145245118562337),(172,1139543212245393596),(173,9335065929424987127954),(174,1153045214095073440),(175,1139543212245663908),(176,75566940564456010818404530),(179,9408974517204422500559),(180,1148557009174143191),(182,1139543209829433489),(183,1013428676568686728),(185,9445872500154771898583),(186,37783396483986388337221685),(188,1139547611097522392),(190,14610384306913283522592),(192,619044377583625475740123840644),(195,77380661416341023655182433),(197,4095650118955552137298),(202,1148554810352263384),(206,1148557008301646014),(210,37480722248663321169739820),(211,123709488275639),(212,1148557008301678808),(213,1139533859148005463),(214,139103590695117),(216,140202699579596),(219,131949516218453),(225,572017630178107414),(227,1153045214564884685),(228,1099002018432434381),(229,9076811514592278274183),(230,563017031214342189),(231,1148538315932745878),(233,55528894382085),(238,563001085946994734),(239,16912195669),(248,68727060791341),(249,1139531116745236676),(250,1121522215592526022),(251,130857387548838),(252,534854477731978009061391564837),(253,1148557009375502524),(254,25995041347460474903633926),(257,28715308972093318854197292),(260,50583239294995),(263,314474552378742799696000426038),(264,1108004270019068039),(265,9445746394417000456352),(266,8449626720235536687237),(268,98531513050719486512644174),(269,495453140528439366),(270,69825297276990),(272,524340),(273,140200551833772),(275,1139532216055480524),(276,1153054011597529264),(278,68726725288027),(280,9445746394417134698689),(283,77379554490088964776173728),(287,68725181480980),(289,131956831363177),(290,4612172453921019101205),(298,9445881502405955821775),(299,140204713124055),(303,1148557009912258773),(305,14905478154053029838880),(312,12080816263),(314,8117540287063797563573),(315,8117526774614909689990),(318,8117540287063730061449),(325,4169432591651232735311),(326,1148550411634614491),(327,224306412503116),(333,4612235519711716900941),(336,309515236103151257889754202118),(337,572025880273887333),(339,572010484829044787),(341,972894630654484501),(344,1139531666433941652),(346,1121517267924459668),(351,76171514195260164309352596),(352,563012082606710829),(354,8322211925),(355,9445872508951536099516),(357,4169428086951154196545),(361,563000534513369133),(372,74357239914028594649227399),(379,1148550411634614494),(381,609133602681357481412095959123),(393,130857387729111),(398,3837386693622905561120),(403,990910679573102740),(406,1022438075987951764),(407,34088551882774),(409,563012082606768179),(410,5192888661883874720889247201091775),(412,972894630655205523),(413,72846082639509208333557920),(414,123709890928849),(415,9445746397716005167311),(416,8855464076159572877366),(418,999917878962077846),(420,9335160505567052210359),(421,140202229817479),(422,9076811514592278274198),(433,139103322218702),(436,16174760113),(437,52232909922324),(438,990910679572979859),(439,139104932995287),(443,9408979023553701355727),(446,98966181159044),(447,98417364869254),(448,34155475169369098644021280),(450,4058752127208773836847),(452,139103053717710),(458,563017029469773901),(459,4169432591651031146543),(469,77380587521267341637304480),(473,572025876515315744),(480,572024227046481959),(481,4649007398023202455628),(488,1148557008704381135),(499,508966138500735024),(502,563003285440143392),(508,633902378359595182179548192902),(510,1153054009516753069),(518,38388006931716396070641746),(519,8486529217774857560160),(520,9335174032860554993880),(524,563012082741321796),(525,32644834507263269157642261),(528,129757741613220),(530,1153054011127603376),(531,30225359338372845508116486),(534,1139543212715278529),(535,119861063303365),(538,3837386691972967055367),(539,4685981958661636407358),(540,563000534983155748),(541,114905475416129),(542,9408979014206107541697),(544,130857387475110),(545,1148557009375387855),(546,563007134804648013),(555,1099005318040535174),(557,9408924967162288283820),(561,2109620692288642715478819879559172),(563,9187478466036428349572),(566,123709890928846),(567,9039904516195934159002),(568,1040450275071107208),(569,633902378211994207992644591822),(570,1148557009375371469),(571,633901773896676373164203933900),(577,77380661434359821083853020),(582,77380661434362020106969276),(586,1121518367771648213),(589,9445881518900375175340),(591,77078356160951921304895701),(593,77380661402831874510536912),(594,74357940935342691024519315),(595,74357940935341589365407891),(654,562985691240636436),(659,68726724976693),(660,132506520756388),(662,127008962683013),(678,442420),(684,563009331411722260),(694,1153061708313116862),(695,123709488226454),(696,8486475169086804394118),(709,69827377856604),(719,53332018872340),(720,216055242866692),(721,218254266122244),(722,414377898519330836),(723,213858904293420),(726,37783101295547713162223684),(728,135805055565988),(730,9408979022453518639324),(731,3350807),(734,161079661477892),(735,3763397025106856566790),(739,216057927548972),(740,213861052039244),(741,217707194990636),(743,222105241501740),(744,224854020571180),(746,3350833),(747,68725651243067),(749,117111210000518),(751,3252549),(752,3318085),(754,3252551),(755,3318087),(758,2990417),(759,217709342736460),(761,1085493419378909320),(762,136903760986196),(774,1121528813467713696),(775,140202833862860),(803,5192893614550836907584111668412592),(855,69827377741886),(857,563009333223923780),(858,3837386676579804168214),(861,1153061708313116883),(866,9408839395470833500310),(868,140754200223957),(869,972894631594729605),(872,14563606612),(873,563017030878896181),(874,14563606624),(876,67626274054214),(879,1139547611097399511),(880,1153058410315129045),(881,4685981958111276572727),(882,140204713124056),(883,8389304373),(884,524342),(885,1108012517094514854),(886,127008023158934),(887,1581176),(888,983104),(889,69827377872990),(894,69827377872958),(896,122060287959175),(897,139100905971886),(898,572025878461554743),(901,30240126828564),(902,990910679573176468),(903,105007722922016),(905,139104663568468),(906,3320765255823988736044),(907,46733271162933),(908,118210855846020),(911,572019281996005438),(912,8389361723),(913,125352446664809),(914,131956697145449),(915,69825498669118),(917,77380587521269540660576461),(918,1144045712428294318),(919,9445818464105330745541),(921,77379554463061318557016224),(922,1153054011597389997),(925,68727664812085),(926,4612194980716792520757),(927,32989040254996),(929,69827377725500),(930,571992890495352870),(931,2039872),(932,572025878327337013),(933,508960088569380881),(934,125909249728676),(936,32989040255012),(937,2039862),(939,463918595878346759),(940,37783101313563761207377956),(943,76473634987712128386293907),(944,468430989786751023),(945,34088551882790),(946,1148555360443572417),(947,53332018872373),(949,77380550699847784177729740),(952,140754200477909),(955,563017029805252677),(956,81919790981188),(959,572025879736918108),(961,4612172464368527114300),(963,563000536661000252),(964,9408947493954839863391),(967,53332622876737),(969,9408965512754617868478),(972,105007051751446),(974,9002984002601855197205),(975,77380144799411771899838671),(977,563000534983155732),(979,53332153114677),(981,68725181423666),(982,9076811516241478590614),(983,1013430876867526816),(984,68727664713793),(985,68727664713781),(986,1153054011731583152),(987,495453140528291910),(991,572024230469492830),(992,68725181661204),(993,9076811514592278274246),(994,1153058410315161825),(997,38387490413869084560539692),(1000,132506654990502),(1005,563017031214735420),(1008,1108012517093875847),(1011,1153054011731746992),(1012,9408852906269715513494),(1013,68726725189692),(1014,1040450275138142343),(1015,9408852906269715611798),(1017,544992186539229222),(1018,1148550411634450625),(1019,1085491219751551112),(1020,9335174021313602404500),(1021,1099010815599329485),(1023,68725181661237),(1024,8892371098751481217159),(1025,1135007166018068534),(1026,77380661402831873436532908),(1027,77380661402821421431185430),(1030,125909249466501),(1031,563009333223759925),(1032,1747442840008957956),(1033,37783101295547713162223652),(1037,53332421550148),(1040,140204712845505),(1042,1148536666665402575),(1043,1139529467276443853),(1044,122609976590540),(1045,14967038156),(1048,69822679752751),(1051,508960089911697440),(1054,4612231016111485501508),(1055,9408965508355497582782),(1056,69827176046639),(1057,127008492937429),(1058,1108007568553975958),(1060,9445818456959444811989),(1062,563000535318634528),(1064,68725651284027),(1065,1004420927289540672),(1067,17114325164),(1068,3837386691975785865248),(1071,468429892825489444),(1072,138553499295951),(1074,1148557009375387829),(1075,1148550411634622679),(1078,572025876515348512),(1080,972895727079120967),(1081,623995532539951399431013286036),(1085,454892702778163205),(1089,9408924972110560551062),(1090,9408947493957323702462),(1092,972895730703843460),(1093,9408947495606255362220),(1097,9408961006405741690977),(1099,68727664771137),(1100,68727664812097),(1102,563003286044188704),(1103,68725987065921),(1104,119861197504711),(1105,3984965149814424215629),(1106,117110136283270),(1107,118211795656837),(1109,563012080190726176),(1110,8412688191693260423366),(1112,633902378359595187678180262094),(1115,9445881521099734130863),(1116,1148554810553671896),(1120,463906499438460975),(1122,130300517253180),(1126,1035950524204638342),(1128,76473782561672966145056988),(1130,9445872513900143747292),(1131,4612194982366663966780),(1133,37783101295547711215902773),(1134,1067410293070250052),(1139,1099008066954502308),(1140,69827377725505),(1142,125908847091925),(1143,7305793433489248059424),(1144,1031448024491663570),(1145,508966138433806372),(1147,9445818456959444770976),(1149,9003002018649834406021),(1150,9187469459386929922181),(1156,9445818456959444811991),(1158,140203236540623),(1160,9445881516150522241214),(1163,46733606707253),(1164,1031443076219551892),(1167,3689610048812018343940),(1168,68723168157716),(1169,127008962683044),(1170,129757741752484),(1173,9076770979996205965462),(1175,1153058410180960472),(1176,571992890830938144),(1179,1076417492459208774),(1180,9076798002144061571207),(1182,1121530463808921815),(1184,9076770979996205637767),(1187,4686035998007800373303),(1188,139102651064525),(1189,118761685901447),(1190,35737819324436),(1191,15101255815),(1192,572025879736934462),(1196,77380144857966262831538351),(1197,1031443076219043987),(1201,130857387614374),(1202,571992890495377430),(1203,562985691106394148),(1205,4990007617582793537149608980389943),(1206,1153061708514320560),(1210,1085493418707820751),(1214,53330676531260),(1215,1108005919353659542),(1216,9076798003793396162710),(1218,1085491219751534728),(1219,1148557009375502556),(1223,9335178535360133562461),(1225,8818579613909079687364),(1227,1837528577726980174),(1228,38386715538020300621275180),(1229,127008962560183),(1231,15101280465),(1233,69827377766453),(1236,391858251249369095),(1239,125908511531156),(1241,544996034964398118),(1243,626473226744648405331644784657),(1244,4686036006804967399511),(1245,1031445275242807444),(1254,999917878961578119),(1259,38386900045993434027507756),(1263,119311306784854),(1266,2140029502323630850052),(1272,1581108),(1273,4686022496006420889679),(1274,105565801316527),(1277,68725181481013),(1278,8117540287063663362181),(1279,130857387729079),(1281,9445881521099398504638),(1282,81917643251765),(1286,68726725238869),(1287,1085491219550224520),(1288,69827377856572),(1289,116004651442196),(1290,4686036006804967137335),(1292,572024229798355023),(1293,8302025743299115614368),(1294,68725584339012),(1295,68726725271643),(1298,572025879736934494),(1302,9076901588234093125782),(1306,468430992672546863),(1307,25994192765705135744663556),(1308,53332018733109),(1312,572025877991931983),(1326,1139543212245418148),(1327,1099008066954502340),(1330,12953329760),(1337,132506520682669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716483,get4 s2716483 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716483 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe641ca8a4101e5 0x1ffc4f840f38a46 0x1ac3ab82a085af 0x102431782fd0f82) (w 0xbf405d82d70c4a 0x2ee31180270c6a 0xa8623481630451 0x20120c5c18b0de5)) (q (w 0x160431b42238446 0x18dc4b6829685af 0x88e289822285c3 0x6dc31b83d50542) (w 0x2ee0db82d70176 0x12ac05d810b01e5 0xb1417e8409036e 0x2ec04e80048177))) (q (q (w 0x42e1ea82f681e7 0x42c31b83990819 0xbf401386350c5a 0x3cc05d81b7000a) (w 0x3ce397876a8177 0x7b4508811b0ea1 0x14941b385428237 0x7b61298422836f)) (q (w 0x7060e081bf0341 0xa8628a84050dd5 0xb5e013801d0ce1 0x12a211bc3c9046d) (w 0x8a4168847b020e 0x283c0fa80ff0ed6 0x72417a835d125e 0x7d637084e509f2)))) (q (q (q (w 0x22b2178c0ab0fdd 0x23c2182c27f055a 0x61a188c309073a 0x15aa0c3c57b0922) (w 0x188218bc53507b6 0x16dc04243198372 0xbfc180828f1332 0x1604424430189aa)) (q (w 0xd962e4881086bf 0xacc4c280ff0451 0x118450642ad855a 0x4aa147c609051e) (w 0xf84422412b8b0a 0xfba1b3c5130122 0xe4c0f4812f825e 0xfa414e853e86eb))) (q (q (w 0x541244383871e 0x2dc1ba424986d6 0xa5614a847286d7 0x2662035c06b13c9) (w 0x8742ae81eb057a 0x133417f82990e7e 0xfa40398767063e 0xa7c3bb421d871a)) (q (w 0x72c17482968533 0x18e20280628397 0x14ac0bb820b0389 0x7161c6867682ef) (w 0x1efa105c58d0e55 0x23ec00641298252 0xba61eb8294857b 0x1ccc466802f1309))))) (q (q (q (q (w 0x253c00642ff85ea 0x3743b0813c86eb 0x37610681350916 0xcbc0d1813301bd) (w 0xf5c4c040df82e2 0xe8c38641358a22 0xe56044856e827b 0xfba134c26904fd)) (q (w 0xd441a443a98576 0xed600c82888693 0x8c2111c3cd0445 0x8c61aa82f50b2a) (w 0xff21dfc1ef1421 0x2ec314416582ca 0x4f2201c62707bb 0x2ec338413d86b6))) (q (q (w 0x17b4230440d8cfe 0x26ea14ec29d05c6 0x6400642e386f6 0xb5e16b867e882f) (w 0xd220d5c1ab0cf5 0x129c14b43498a32 0x10fe22987588857 0x24ba227c1b50ca1)) (q (w 0xc9222cc4f50b12 0x118627c830706a6 0x89414b83690f69 0x224c0c383db07c6) (w 0x896318857b0922 0x5240a8803f00fd 0x8d411d82050402 0x63c0c680130182)))) (q (q (q (w 0x1d2c30d80b702e2 0x6ec31281e3044a 0xa1a009c7530c6e 0x10e14284410086) (w 0x155c0dc80130c41 0x1d4c4a386248027 0x18da009c0130c6e 0x1bc43a98225128e)) (q (w 0x148c44c407f8a36 0x17d40ca86370293 0x12ac28d86f100fe 0x5e400189de80ff) (w 0x189c28d807f0c6a 0x81c4be407f8372 0x18dc0f0875302a3 0x189c001862904be))) (q (q (w 0xf8404741798c42 0x80639e862c811f 0x16641c9808f0a5a 0x189c31485f50d92) (w 0x6ec0bc863507ca 0x6e4310807f0c62 0x18d4009851b0de2 0x146c37881bb02f2)) (q (w 0x2943a140138372 0x1fe0f182070e7e 0x15f431a86370c42 0x4c31586e10b12) (w 0x146c37881b90c4e 0x7f2009c7530a12 0x1ffc18c408f804a 0x364314863505fa)))))) (q (q (q (q (q (w 0x4a052c013062a 0x1eac31a4179871a 0x5e4315835708b2 0x18840b880a50026) (w 0x30a0bcc7530372 0x6560528357032a 0x78c0ca87430c6d 0x6560bc81b90c42)) (q (w 0x5c40d0808f033d 0x5e40f187a3011f 0x29419881b90c42 0x239a009c7530026) (w 0x1144229862d09ee 0x5c40c680c1101e 0x4c0ff81870c62 0x1d4c0f187490c6e))) (q (q (w 0x18840bc81950c56 0xd5c22c40138372 0x4c12b8634830f 0x10ec1434195814a) (w 0x186c1358359007e 0x65431b82070172 0x61c31581790ea6 0x2e605280130c6a)) (q (w 0x18d405c836f0c61 0x146c37880a50026 0x1e0c0fc843e8027 0x1f843f640a588a6) (w 0x5e637286348173 0x6a0c3c5730905 0xc40214195933e 0x7a432f40318056)))) (q (q (q (w 0x1974013865e8087 0x1f6c0ee877e8343 0x16fc3a241dd8a46 0xf441b185b483f3) (w 0x6160c2842a83fb 0x15aa112c1e31261 0x136c1e688f705e2 0x1c1fc423b89be)) (q (w 0x264c18282ad04b2 0xf5417a84a307e6 0x1f1445c84db0476 0xf94009851b0daa) (w 0x8ee2be85070dc2 0x18bc31882cb0c59 0x8ec3e280c30c52 0x189c2be85070026))) (q (q (w 0x95e2be85070dc2 0x18a412b810f0cb9 0x6ec0dc86210dc2 0x15f411d80c30a0e) (w 0x30e1b086e50c6a 0x48c0b482550669 0x289432d410f879a 0x4c0da86550cae)) (q (w 0x5a606183b10c6a 0x8ee0098a150c5d 0x4c11d8a250cc9 0x5a41d886350376) (w 0x9561e482968477 0x8ee061823b0c6d 0x8ec33387050d49 0xec406181bb02d2))))) (q (q (q (q (w 0x9140c741698c6a 0x1b8c327423b8f06 0x197c34086870cfe 0x209c23b42458762) (w 0x9c31383a511e2 0x1384272850b048a 0x6ec1b081b50a3e 0x4c0b484f50b12)) (q (w 0xf4c25441698186 0x233450780ff0fce 0xca42a7827113ea 0x11ac12c4245874a) (w 0xec46888d5130a 0xbfc13983f1000e 0x139412280e5059a 0x1b7c28f84e109c6))) (q (q (w 0xd840dc801309ea 0x50439640078b26 0x93415780f30992 0xec4c287f704aa) (w 0xbd41b085930026 0x30c0b481bb000e 0x8a4157825481cb 0x23343fb827f01fe)) (q (w 0x24f417a801301ca 0x3961b081690b26 0xb443fb80ff0fcd 0xd840728245859a) (w 0x8a2072c1690b26 0x41e0a0810708f6 0xbd4456876b0e5a 0xabc1e7899284ab)))) (q (q (q (w 0x95439681410452 0x6ec00380e509ee 0xd8400980c30b26 0x2612114c16905ea) (w 0xbd426380f301fe 0x504114864681e7 0x39427b80f30952 0xd842c98013048a)) (q (w 0x5a40dd800705ea 0x41c25440e58186 0x72401d85f301e6 0x7d427288cd059a) (w 0x39427c87710d92 0x30c0098361000e 0x1e0b481bb0b26 0x4c3178a150ea5))) (q (q (w 0x71c19f829681cb 0x18d42c483a5012e 0x25e1b0800701ca 0x162428f850b01b1) (w 0x39431a40f389ea 0x1bc41b0809701e6 0x1d2431a40978a36 0x18d2079c0f301cb)) (q (w 0xdec07983a50766 0x2c43a983f30c42 0x164c30682f50372 0x1c04b86250c62) (w 0x30c31b83610376 0x114c199823a800f 0xc3c0448346812f 0x3ce03e832e8187))))))) (q (q (q (q (q (q (w 0xa2207fc4f50821 0x41e1278311133e 0xbbc12680830a51 0x50628882948107) (w 0xe8427e80210651 0x219431041698a62 0x142c516851e8373 0x20941e688b0838f)) (q (w 0x17ba0fac4df09b6 0x26a42d1842708ba 0x1334292806900de 0xb4c2a1873f0a8a) (w 0x1b62114c17103de 0x7bc11485430572 0x91611786e88477 0x93626d84eb0655))) (q (q (w 0x83e3578999041d 0x82a044c0890689 0x25642b4420b85e6 0xf8424d42558932) (w 0x9661c987a284af 0x18820bfc17f0c41 0x62403d41998332 0x1de03b862080f7)) (q (w 0x188203cc0790c41 0x13fc3104197832e 0xa56282862084bf 0x1882156c5030c41) (w 0x34c310417b82f6 0x35e06b862081a7 0x18820dec1890379 0x1b2c31042af8e06)))) (q (q (q (w 0xb2e45386208573 0x188213bc2770c41 0x203431042cd914a 0x4fe09f862085a7) (w 0xdf2001c1890005 0x6240ad42f18312 0xbfe1b6862082b7 0x188213ac2750c41)) (q (w 0x19431043338672 0x3b60c480ec80cb 0x18820c4c18904e1 0x18c310406180c2) (w 0x3d607a862080c7 0x8620f6c40503d9 0x44a138c40108fe 0x12cc50f81bf1082))) (q (q (w 0x1bcc37e8a1113e6 0x8a2089c5230536 0x8ec1f441bf8726 0x6fe1c981bf076e) (w 0x18b4318872511ad 0x15dc1aa810e8453 0x1040a0410f833a 0xf341fd88f7133e)) (q (w 0x1942768918833b 0x9fc144802f059a 0xd4441240658666 0x62420b423b860e) (w 0x23c408380370616 0x41e1e6835e806f 0x267a14dc4530225 0xcd61aa89fd0f86))))) (q (q (q (q (w 0x165405882250cc9 0x41c42483f50d42 0x19541e2835505ea 0x91a112c1a70082) (w 0x236c40780c7053e 0x50214fc45312ce 0x19941df86a10b0a 0x4cc2e785e1053e)) (q (w 0xcbc0d182c10a4e 0x894024869b08a6 0x5a403e81710d3e 0x72c3e1898104ee) (w 0x1a4c183831506aa 0xf1424a869d11da 0x4ce0d380410caa 0x1384194894f0041))) (q (q (w 0xd541e2813309b2 0x15c1ba4133860e 0x9944fe84d90652 0xd542b782e5028e) (w 0x2fc50d4141860e 0x1eb205fc9650cca 0x195405f807d079e 0x92c13a82ed034e)) (q (w 0xc1c0e484d906aa 0x1cfc0f48664817f 0x1a8408381f50b0a 0x9d403384d9017e) (w 0x92c09e81c90d3e 0x195418383551292 0x4cc14b40bf834e 0x2fe05f81078282)))) (q (q (q (w 0x15c140802b0019 0x2fc376826b066a 0x92c09e81c909b2 0xc1c1aa810705da) (w 0x196c49086aa817f 0x289435441078252 0x12408341298d4e 0xbc2083c4290252)) (q (w 0x9d41e787ad076a 0x92c18381c909b2 0x4a609e835505da 0x2a447d846f052d) (w 0xd540a387ad05e2 0xa5a054c129060e 0x23ec178856f0042 0xc1c1aa84d909c2))) (q (q (w 0x1d940de40218252 0x37c17d80548267 0x70408b81050ab6 0x1cfc35a832f0e16) (w 0x194a02ac3b102e2 0x15432c865b0546 0x4cc2cb822f0c62 0xde404a86330092)) (q (w 0x23ec14b82f509b6 0xfdc0ad800f11fa 0x1f402b82f107ea 0x3343d680a904b6) (w 0xc1c1aa8021028e 0x2fc21481a711da 0x253c1d880670252 0x2602007c94f059a)))))) (q (q (q (q (q (w 0x15bc14b83c50042 0xd5400582ff00ae 0x136415e400b8252 0x2c4a7830706aa) (w 0x1564a782cc8043 0xbd409981070c61 0x23f447d83f509b6 0x15403d815b0152)) (q (w 0xf3c01080cd04b6 0xc1c1aa800f0016 0x19c05f81a711da 0x72c2ed83268017) (w 0xc1c005832909b2 0xde2007c3550252 0xa5c1e2898100be 0x136426d8147001e))) (q (q (w 0xd54094800b0652 0xe5414b400b860e 0x3e00583a3073a 0xc8c14089cd082d) (w 0xcac12883748043 0x22841e581030042 0xc1c1aa8297133e 0x3c00583a3073a)) (q (w 0xe7c1d388a08017 0x96c49b86ba801f 0xd541e687e90fde 0xf5c2b340218b02) (w 0x197a02ac5110a6a 0x34c210405783c2 0x136026828880bf 0x25609b813b0ec5)))) (q (q (q (w 0x74402181fb0d09 0x2fe26785408153 0x962066c2a90759 0x3ec1f740df83de) (w 0xb5417a82f90c56 0x40e1bd824f04fe 0x145c38580df0cb1 0x2464033837f02c2)) (q (w 0x3041d6830906e6 0x2184139892301ee 0x40c2808331003a 0x19c06f410587ca) (w 0x25240f98296820f 0x18d4094c975049e 0x41431489af020e 0x4ce1d281aa820b))) (q (q (w 0x1e8a09bc1050c55 0x256c31a806703de 0x4dc2f9803d001a 0x4ce082837b0266) (w 0x414099800b0c55 0x1a9c1df86a8820b 0x12ec25e86c900aa 0x134144842108a2)) (q (w 0x26bc1278019003e 0x1a344d186a88033 0xbc423386c50d4e 0xc1c00589af0032) (w 0xdc404183ac8033 0x41400581290032 0x7e08286328033 0x218423285870981))))) (q (q (q (q (w 0x9cc13d82cf000e 0x6400f80130ae2 0xeb200cc24f0206 0x13b401d87fb0be6) (w 0x6240768919016a 0x6612785010032 0x13b4185821500f5 0x140400c8325064e)) (q (w 0xb9c02c4019849e 0x7e1858297001a 0x13614b82e704d1 0x93c00c83330019) (w 0x134177808080ab 0xb4c27682b8809b 0x93c026805480b3 0x3d2026c01900b2))) (q (q (w 0xbc01a805f097e 0xccc02c800d0102 0x6402683091232 0xec142402f849e) (w 0xccc02c800d005e 0x18d200cc24f0032 0x19c171402f8726 0xfba01ac1930872)) (q (w 0xb5429e80fb005e 0x74314402f85f2 0x641a8802f0c6a 0xbe00c835b0c56) (w 0x13600c835b0c55 0x1e4a01ac1e30069 0x6ba02ac3170972 0xae141802d0056)))) (q (q (q (w 0x13ca016c0330131 0x35c210403382fe 0xe4c2c5405988d2 0x119431a804d08a2) (w 0x1a1421680568107 0x15c00e863480af 0x28641c1820e80af 0x18a431783b90606)) (q (w 0x15c291811b09ae 0xd4402f8171031a 0x297c026802f0032 0x304280841d07fe) (w 0x15e12780830842 0x261c26082d1044d 0x119423a80a30aea 0x138c4424083849e))) (q (q (w 0x28e24b83e30133 0x2d600c83510c51 0x28c1278a7310ad 0x28c02a82968147) (w 0x13a427185290842 0x1561278a7310ae 0x28e06981bf0c69 0x2d400e804d00aa)) (q (w 0x15402b863680ab 0x7e184801e80ab 0x7402a80a30e99 0x108202ac04d016a) (w 0x78c0608057918a 0xc841bd824f006a 0xd44314801d0c6a 0x13c02a86e90032)))))))) (q (q (q (q (q (q (q (w 0x188a01ac0550c46 0x37c31a405580aa 0xbc0418067009a 0xae016802a8107) (w 0x18a412d82a70321 0xb407e8282805b 0x641a88067005e 0x13404186370182)) (q (w 0x41c31a402d849e 0x134127802d14ba 0x34057802a805b 0x1fec06a801e8057) (w 0xb419689bb0e9a 0x7e01a824f0a02 0xb4c272830b0055 0xd4017832d1376))) (q (q (w 0x7c0bd824f00b2 0x7c0cb802d80aa 0xd42d8802a806b 0x5ec016807700f2) (w 0xbc02a801f00b2 0x38c157401f849e 0xc54368402b8a8e 0x3200cc019003e)) (q (w 0xb64d782cb00ee 0xd6c188899f00c9 0x1edc19b402f849e 0xd61db848104ba) (w 0x227a026c5811221 0x14941f7836b0576 0x1961c980558a86 0x61a03cc99f07e5)))) (q (q (q (w 0x9419740838a0e 0x20c40a740258ec6 0x2be3bc81988147 0x154a05ac48f0431) (w 0x35e29084cb11ba 0xf342bb81a900f1 0x74377407986aa 0xeaa06cc62901b2)) (q (w 0x29941aa817302ba 0x3662c883e501b2 0x95a071c0730c4d 0xf043b140ed8a22) (w 0x225c31240f5841a 0x27207ec523042e 0x189200fc429003e 0x17540ab410383d2))) (q (q (w 0x8d45088233132e 0x45424480fd0206 0x7fc35786fd0916 0x3f629182170c4a) (w 0x7fc07e8127009d 0x18b207ec2170c4a 0x49c317806103ba 0x1bf4161847f090e)) (q (w 0x18940ff80fd0d5e 0x78c04b4061842e 0x3f63ce8542812f 0x186030822b0c6d) (w 0x188a081c3cd05ed 0x21c0d74105837e 0x41e1c981c4810f 0x1aa022c26b0089))))) (q (q (q (q (w 0x12035c1f10e42 0x148c3d9411b8896 0x3f607e873e824f 0x4a60f783930a89) (w 0xc1c4a481691141 0x2dc315413384da 0x4ee297848c826f 0xba209ec4470515)) (q (w 0xd6c10941418a22 0x55e1aa819c829f 0xb12041c4f50105 0x6409f415b913a) (w 0x57600c82be827f 0x16a0b0c5810445 0x1d443d405b80ba 0xae2a4802a80bb))) (q (q (w 0x9c201bc35b006d 0x49c1624075888e 0xab40698422824f 0x25604a838482d3) (w 0xfbc15d81b7025d 0x19ac1b7865e825f 0x8a0bdc6310376 0x189a011c0d504a6)) (q (w 0x3206ac635003a 0x50c16480b90036 0x9ac28a8313080a 0x2e60f089fa8037) (w 0x50e13780eb0881 0x61e39f80670149 0x10da078c94101e1 0x1c2a0c4c71f10e2)))) (q (q (q (w 0x2b200ac017002a 0x28d410140ad83b6 0x1f2c2af821b0de6 0x10520c9c5230802) (w 0x9520cbc45f018a 0x4ec2a582af0552 0x66612f852f08d6 0x4d609a8279039d)) (q (w 0x442067c0cf0201 0x2542e5419d871a 0x44410481d90b46 0x5c4385805d018a) (w 0x50a02ec0730802 0x39c06840958922 0x4461e5879e81a3 0x34c01582c702bd))) (q (q (w 0x50e23487348057 0x1342b58535052d 0xa5a0d1c511079a 0xfda0d3c23707a6) (w 0x183c1ad83fb067a 0x8f40d1414f829e 0x5961e6845b02ca 0x68e19d81a707f5)) (q (w 0x20fa0ccc199052d 0x13a407688570972 0xf840b4805f00b2 0x67c14e813880b3) (w 0x81411c814b025a 0xfbc15d828f0ba2 0x21441f583ed109a 0x90402c405f8716)))))) (q (q (q (q (q (w 0x230421a806a80b3 0x1ae03884cf0996 0x16040268317052d 0x1c62c080ec809b) (w 0x1a3a096c8210c69 0x28e431241399042 0x1cc509414b8c56 0x48c03c814706f6)) (q (w 0x19c08f40798a22 0x3401e802304a6 0x25c049808b0c5a 0xf3431886230c6a) (w 0x1e648b807906aa 0x18d2045c44306c5 0x242404580938dce 0x1e603c83cd0b02))) (q (q (w 0x188c04e814302c1 0x90c48b858105ea 0x189c312814b00f2 0x22e30880b480f3) (w 0xb140ad838b025d 0xf7451c862a812f 0x68404940b580f2 0x1e63138079016a)) (q (w 0x1c3c41f40b58a9a 0x179c10c847d095e 0x141c6826307de 0x5a2091c8590096) (w 0xf0c1ff881b0482 0x1e3c09183ef0576 0x142ab862d071a 0x14bc09b83e1106e)))) (q (q (q (w 0xf8409b8122828f 0x1e429781470802 0x18bc3158635016a 0x1c541248a1c8247) (w 0xfbc0be82bb0bbe 0x12c41b83eb1156 0x12e09b838b10a2 0x20f400b839708c5)) (q (w 0x114c2a2862f0802 0xe2c428804b1026 0x2d403c81230c56 0x18d40dc86308097) (w 0xf0c02c8a1c816b 0xfb41f583ef0576 0x4dc1c580050aae 0x22a02cc6310c5a))) (q (q (w 0xc740be85d10bca 0x213415d862f0802 0x214400283eb07de 0x16405b85570716) (w 0x1e4025862b016a 0x18a2025c0790442 0x12e0258059800a 0x8fa011c03d0045)) (q (w 0xe643d881e900d6 0x43c31a854d0c5e 0x1ae03c804b0956 0x107c12084ef015d) (w 0x1144045c2ad0842 0x1ac03c8220815f 0x1e40dc810e80d7 0x16040a18070816b))))) (q (q (q (q (w 0x1f4403889680e3 0x1c431684010042 0xdec17a86350a22 0x18bc1e685811212) (w 0x1e405a854d0c62 0x86025806b0c4a 0x18a2021c0430fd5 0x90c010c0050042)) (q (w 0x7a4097878e8097 0x18d431581370716 0x88403c804b0372 0x2ac4bf404b80f2) (w 0x58c1fe83af009a 0x1604484815701da 0xf3428880210486 0x12e02580b506aa))) (q (q (w 0x9c16b844b0d01 0x1e1c1208056809b 0x18d41cc81e900af 0x1e402480d3009a) (w 0x19f2026c04b0042 0x9c16b813f0892 0x18ac02f8622804f 0x18d42558409026e)) (q (w 0x7a405b805480bf 0x18d402f840f020e 0x1e40268027009e 0x1e4110804b0042) (w 0x2a41cc8056809b 0x19f401380d30c6a 0x103422584490d02 0x84025804d0176)))) (q (q (q (w 0xa5a010c62700f2 0x10f427d81410276 0x10d42de40278af2 0x82400a84d10196) (w 0x9c083831f0636 0x1cfc38581d1022e 0x18c4225862302e2 0x18bc03984090042)) (q (w 0x744013868e8097 0x12c328873f0dce 0x172013c02100e6 0x18b41c68401086a) (w 0x18bc024804b82e2 0x12437381388093 0x16401080270c46 0x43c04940278486))) (q (q (w 0x9e01380bb0c52 0x9e01381b30041 0x27c2024c1d1015d 0x9e3138021004e) (w 0x12a026c2450041 0x3cc09a404b813a 0x116c2b5814303fe 0x109414b83d70a6a)) (q (w 0x14442c1816b12da 0x134315862f0096 0xb12025c021004e 0x12c314804d8dce) (w 0xf740b281568097 0x8401385830096 0x8601089f10c4e 0x434186875f08ad))))))) (q (q (q (q (q (q (w 0x6b427d80a7052e 0xa8407380eb080a 0x12e28d81bc804f 0x65418780310019) (w 0x10413580450fd2 0x84314803186aa 0x1b9c096814b0176 0x1561628628808b)) (q (w 0x9a022c6e7008a 0x9e2878405121a 0x108c22882410d65 0x101406982ad083e) (w 0x176022854c80b3 0x186c1c6803f11dd 0xea41c0405f8482 0x1ae41b838d0f1e))) (q (q (w 0x9ac05b805f1036 0x8412f852f136e 0x9c391804500ba 0x11411086310042) (w 0xf9a013c6350c56 0x16e42e485a7029a 0x28342a2811d0192 0x16b4229840b002e)) (q (w 0x18b439284451026 0x164318838b10a2 0x18941c580450042 0x1e62013c62b004e) (w 0xf84441809900fa 0x12444b1886701b6 0x9e010805d004e 0x7a404b405580aa)))) (q (q (q (w 0x614006405d816e 0x7b4068890d021a 0x18c06982ad01ee 0x17e04a850f080a) (w 0x154013805d0c51 0x1144f8862b0c4a 0x9c0188020804f 0x8412f81fc8063)) (q (w 0x16202ac027008a 0x18d402280210732 0x114c021405980aa 0x18d434080590cfa) (w 0x9c05d803100aa 0x16041bb81988063 0x114405d804280ab 0xa5c2c082f30982))) (q (q (w 0x15431a805f02ce 0xc4248828d0206 0x9c02280210a1e 0x86313804513e2) (w 0xd0a013c1db0bad 0x14444a481b10266 0xb32018c351060e 0x22c412680670a3a)) (q (w 0xf8418385111272 0x10e01086230c6a 0x1c64006803b0501 0xb2c13a8333019a) (w 0xa5c1258351060e 0x92c1a88042808b 0xc42cd8141052e 0x1894010823b0a36))))) (q (q (q (q (w 0x127a021c02106ce 0x144423a8443044e 0x1660f4806480ab 0x188c317839302e9) (w 0x10c096863100bb 0x2c31580210016 0x10e01083670042 0x1c6429a84070065)) (q (w 0xa541658045005a 0xc449c83430086 0x144400583510476 0x162018c021060e) (w 0x210c0184033816e 0xcbc31140318042 0x228429a856b03fe 0x21141fe834300fa))) (q (q (w 0x5ac2c1888b06a2 0xc418385110096 0xcc31240438042 0x5fc2528872808b) (w 0x101c38c82cd04ee 0x6416589390686 0x154183851106a2 0x10c0108031052a)) (q (w 0x82018c0211086 0x84005803106ce 0x252431a403187c2 0xaa4178827c8087) (w 0x1bb4142827f007a 0x12e125835104d6 0x16cc18f80150b41 0x5c40128085011e)))) (q (q (q (w 0x4cc444402580da 0xd444a488fb1056 0xe3433a8713060e 0xe34313405586f6) (w 0xa5c203805a80b3 0x24ac4a488ed00b7 0x23f418382f100f6 0x17e1838353056a)) (q (w 0x4c28584f500b2 0x1a9a02cc37b00aa 0x19602c80638726 0x6d4033894d0cb1) (w 0xe4c1bd8107056a 0x71a02cc05900ca 0x17a023c50b008e 0x17e27a850b0026))) (q (q (w 0x24ac476824b00b5 0x23f427c82f100f6 0xc1c2308353056a 0x189c02dc50b0026) (w 0x78439f844e80cb 0x3fc31a406d80e6 0x1b41ab850b00e3 0x1641bd80650732)) (q (w 0x196005867480b3 0x82c0b98111052d 0xe64032406d8b1a 0x16602c863280cb) (w 0xdec02d81070cdd 0xe2c33540798dbe 0x1e40dd807b8cc2 0x5ea03cc0590dbe)))))) (q (q (q (q (q (w 0x16425583310a7a 0x1ee03d865c810b 0x21408381df0cdd 0x17a03cc07906a6) (w 0xe34330405f86f6 0x16402f81bb0cba 0x1ec2cc86c880bf 0x17c0dd855700b2)) (q (w 0x214c041405f80f2 0x1641bd81bb0cda 0x1ec429849480f3 0x16403c81bb06f6) (w 0x154346405f80be 0x17c346806300be 0x36403286a680ab 0x17e02a80590cd2))) (q (q (w 0xe6403840638376 0xd5c285805b0cba 0x17c02c806306f6 0xe64313405580aa) (w 0x16e01e80ce80b3 0xd542b7834d052d 0x3e007830480bf 0x3d40f581d9123d)) (q (w 0x5c403987170322 0x1a40378a3680c7 0x784498406582e2 0x4c3174071816e) (w 0x20ac09940738c66 0x142c183882712d6 0x253203cc47f06b2 0x18dc319807901c6)))) (q (q (q (w 0x1ce319874700e6 0x18bc31b8a150c69 0x18cc3a380730026 0x5ba039c6330ea6) (w 0x1cc3184079807e 0xd2c061800c80e7 0x1474033802307c2 0xd6437286350a16)) (q (w 0xd6437286350402 0x18cc03980550de2 0x8e31886330ea6 0x6ec312836f01c9) (w 0x18cc01180550c6e 0x340b1805a80ab 0x22dc02380c301e2 0x4c07683e10696))) (q (q (w 0x137c26d857b0a16 0x18cc02a83591172 0xd6c0d140138046 0x53a011c59505ea) (w 0x12740fb40478b0a 0x16e05983b280ab 0x1ce0c6808d0321 0x18da03dc0130c51)) (q (w 0x18cc3a986f100e2 0x18cc368817880e3 0x20e03d8071058a 0x21631b83b30c45) (w 0xa4c15984ed013d 0x57448c83270522 0x14f412780df00ce 0x1b4431383930402))))) (q (q (q (q (w 0x1bc431887a70c66 0x1ee315807b0106 0x1e03d80070c65 0xee01e803b0019) (w 0x189a01ec0190c59 0x18cc03888b909f2 0x1fe2038c6d1000e 0x1ee31981e1140a)) (q (w 0x18d40f1852301f9 0x18dc37084e500f6 0xd7427c85930c4a 0x18cc00381bb0c56) (w 0xd7427c88b900e2 0x18cc00380710c56 0x13431386330ea6 0x9ca003c0130c52))) (q (q (w 0x1572009c27f0102 0x9a026c4850776 0x10ca013c0ad0556 0x63a014c4310052) (w 0x36431a4071817e 0xd3c1d2806c80f7 0x115445184b08103 0x174c16f81548107)) (q (w 0x6942e384b10966 0xa1c187803a811b 0x1044cf83cf0686 0x106135851506aa) (w 0xf7c1ec804b052d 0x1224130404b9086 0x24e0108678811f 0x6a04ac0c11249)))) (q (q (q (w 0x90420d40098012 0x114c0338327014a 0x4c1e3842e8037 0xd7c0b3846c8027) (w 0x140409240978032 0x2662028037049e 0x189400580b90c4d 0x18da04fc6310462)) (q (w 0x1c053c0311346 0x27e314809f0c56 0x1cfc1b180e10c45 0x2c1e780e300da) (w 0x1ec31281e106aa 0x24c4311406d8c6a 0x1c01886370692 0x189c071819c8153))) (q (q (w 0x18ac09b80a90157 0x18c404f806d0c6a 0x31401c40a98c52 0x1d4406e85a300ca) (w 0x1cfc0378069086a 0x12c317809d0802 0xc431b803d0032 0x2ac0b880070c52)) (q (w 0x188c318806d0c56 0x27c05486250366 0x23c3f940398c52 0xec08080db1366) (w 0x3042f185a300a2 0x37403985c70b96 0x274200843503a6 0xc431b804b0c5e))))))))) (q (q (q (q (q (q (q (w 0x18b40b580070c52 0xc043b3405182e2 0xe341f782d905ba 0x186c07d80510c4e) (w 0x1b4315863702da 0x18c40ac81eb03b2 0x18940d9862303a2 0x27c31a803903c2)) (q (w 0xe600386290062 0x1ebc05e80b100a5 0x146402f83a705da 0x18d403d86250122) (w 0x38c39f86230dce 0x90a028c00b0c4e 0x29c31440538096 0x224006405f800e))) (q (q (w 0x94445083df1296 0xac419583a10712 0x19627e830706a2 0x10c1a48623140a) (w 0x18ac055805f0c6a 0x14601c862900a2 0x12ac3148053000d 0xe2406b40538072)) (q (w 0x1d412382b71432 0xc540e984010106 0xa9202fc47f09fa 0xb6c1c8801508a2) (w 0x2340658011124a 0x17742f1805f0c5a 0x3742d385c70b72 0x304025862f08fe)))) (q (q (q (w 0x19c0b880530e16 0x10c1a480650c46 0x1c31480310c6e 0x1ec31586350072) (w 0x113404140118c4a 0x87403183010ab6 0x1340d98623004a 0xc7c26684d1002e)) (q (w 0x38c1c685a50b3e 0x1ec31580110c4e 0x7640f081eb0c4a 0x18dc02881d103de) (w 0xe400386290062 0x560c180868023 0xec4c288010bb5 0x18400a402586b6))) (q (q (w 0xa5a00ac51701d2 0x48401f84710262 0x21402d80b10c36 0x188c1ad82f50aae) (w 0xcc42018025002a 0x1c00880030c6a 0x8e5328022802b 0x100c01180150c49)) (q (w 0x18ac0088331000e 0xc31a85230e76 0x14d417040158022 0x5ac10f87f51406) (w 0x42c31580450b06 0xc31a80150c6e 0x28443640038022 0x11741c38193015a))))) (q (q (q (q (w 0x18940f187430da6 0x148c20081970366 0x5600380bb01aa 0x188c011807f0c49) (w 0xf405d80d5002a 0xcc43158403003e 0x59c0094015800e 0x6400a8637012e)) (q (w 0x100c17a835b003a 0x4419880070c56 0x352009c0030c5e 0x4400383151346) (w 0xbf40c540158026 0x189a00cc2c5000a 0x18bc1dc8019002a 0x1c00880130006))) (q (q (w 0xc5402280d48007 0x4c00186370042 0x4140d980070022 0x18dc010831501aa) (w 0x1c00880130006 0x3bc08481808007 0x266c29683110a02 0x4e28b840513fe)) (q (w 0x114c50881e30dd1 0x742ab80130c5a 0x3540cd83310806 0x18c400380110176) (w 0x11b401b40138006 0x1c20180e900aa 0x156200ac0110662 0x18b439284530036)))) (q (q (q (w 0x154312846d002a 0x3a400986370366 0x100c1ad80030c62 0x1c05d80d50662) (w 0x28d401440138022 0x140420e802707fe 0x1144229862d049e 0x148c23f81cd0226)) (q (w 0x100c1ad863112a2 0x66c05d80d50662 0xc00982430c5e 0x156200ac0070022) (w 0x78c22980a500ce 0xa244ad803a8033 0xc4408f899f00ce 0x18c400c862d049e))) (q (q (w 0xcc4201835b0006 0x1c00880bb01aa 0x29403380708033 0xfc42b6401b88a6) (w 0x18b412780371326 0x11c4cf81ef0036 0x6431285850256 0x184198840306b6)) (q (w 0x90c31880bb01aa 0x1c00880030026 0x262009c0150c6e 0x441988403003a) (w 0x7bc0c34015800e 0x18c400a862d0e4a 0xcc4201835b0006 0x4400380bb01aa)))))) (q (q (q (q (q (w 0x18b200ac0130c46 0x5d40c3837b006e 0xcc4201835b03de 0x1c12180bb01aa) (w 0x4c31180150c5e 0x4400186310c56 0x107422881288027 0x4c202824f0a02)) (q (w 0x18b42298128802b 0x4c0018631002a 0x189c0938636802b 0x1c00880150042) (w 0xfa423e8788802b 0xe3c16d80830532 0x105411680c706ca 0x18420084530832))) (q (q (w 0x114404a40198a26 0x7bc1c981290872 0x90c01a80190c5a 0x26e431b811b0c4e) (w 0x4c00380150c5e 0x17400880030c62 0xc3188013002a 0xb1406a4003800e)) (q (w 0x1c00880030027 0x1e1aa80088007 0x842004c94900c9 0x93c01683510b62) (w 0x4600180d3060e 0x81c0e1807d0311 0x44314401588fe 0x13a008c635003a)))) (q (q (q (w 0xc18c40198006 0xc06981188037 0x6c0088632803f 0x8e001802e8023) (w 0xc11080330021 0x27c2008c0230c56 0x263c04540238006 0x25f2013c003055a)) (q (w 0x57c274802703a2 0x1242c5402788ca 0x9c31a810700ae 0x189c0108637040e) (w 0x34c00886330c46 0x2dc03540278006 0x18dc014c2070e4e 0x188c31386310042))) (q (q (w 0x9e01380110c66 0x9c016c0030441 0xbe4a38012804f 0x189a013c01b004d) (w 0xbac01540358022 0x18ac2c6801f06c6 0x1da00fc003004e 0xc064402b8006)) (q (w 0xe600182ac806f 0xbfa01dc0030595 0xc166403d8006 0x18d400f86308007) (w 0xfe02c88e8803f 0x24f431980210c6e 0x44013862b0072 0x18ca00fc02d003e))))) (q (q (q (q (w 0x18a405d80398036 0xd4013862b003e 0x9c315401f8c62 0x18bc1218014804f) (w 0x7c255802d06aa 0x12ac0038039004e 0x1e0138557003e 0x7e32e81bb0ce9)) (q (w 0x1c01380110805 0x19d2003c01b0c66 0x8431b40278126 0x6c00386330022) (w 0x32003c0190c46 0x3601d83510e02 0x20a2008c1490c69 0xac001800d1296))) (q (q (w 0xe00483511292 0x189431486270022 0x19bc001868e8013 0x4dc103823503d2) (w 0x24328867b0cc2 0xeec05140038032 0xfbc11c81e503aa 0xe3405b81510f1e)) (q (w 0x188c00182070e4e 0x188c00180290c56 0x8c00c802d0c56 0xb401786328007) (w 0x6431140038006 0x18ca001c01b0006 0xc31540098026 0xbd400789088007)))) (q (q (q (w 0x1c040858d06aa 0x3e003862c801b 0x18a2008c00b0005 0x32005c0030016) (w 0x18d40018631079e 0x2c01f400d8c52 0x5da005c02d001a 0x8d40a281930136)) (q (w 0x45447481e90736 0x81c00786af077a 0x148c01680190c46 0x1fda006c00b0026) (w 0x11b43e8826701f2 0x2741ad8025007a 0xc05d8627001a 0x6c31980070016))) (q (q (w 0xd54314400b8c62 0x54020862e801b 0x18a43168633089a 0x1c0058003001a) (w 0x3600d80190c46 0x18d400180d90c49 0x16e401b4015801a 0xa6c33140258b4e)) (q (w 0x1c005844b08fe 0x8e00a800d0046 0x8c34980410005 0xa8c0054003800e) (w 0x198a001c0150006 0x8e00386970376 0x1dfc0088399003d 0xc005800d0046))))))) (q (q (q (w 0x4c001c629002a 0x134c00081f8801b 0xa6442f8413004a 0x75c0f3848713ae) (w 0x162c50886fd0d5e 0x148c0018453089a 0x81c006800b142a 0x200c5084001801e)) (q (w 0x2c25580010682 0x64003800d0a7a 0x18da000c039005a 0xe4001c6290062) (w 0x4001400b8002 0x26004800a8007 0xd92001c0030c65 0x151400b85250736))) (q (q (w 0x114c09e88f30fb6 0x7a404b82290c62 0x1429e863707aa 0x18ac00080070892) (w 0x1401380090066 0x400784490006 0x431b40038c66 0x90403c861a8003)) (q (w 0x42c318822902a6 0x18bc019862b06b6 0x7431a81e90006 0x400580070042) (w 0x16801b0c66 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h44 h58 h59 h64 h76 h78 h79 h92 h100 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716483 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1554,(R u57 Z2490 57),Z3767⟩,⟨Z532,(R u100 Z1866 100),Z2812,Z4129⟩,⟨(R (R u84 Z1038 84) u116 116),(R u57 Z2074 57),(R u121 Z2980 121),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u121 Z1274 121),(R u14 Z2333 14),Z3298,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z70 65),(R u79 Z1591 79),(R Z2590 u116 116),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u14 Z684 14),(R u37 Z1911 37),Z2852,Z4153⟩,⟨(R u85 Z1106 85),Z2144,Z3105,(R u85 Z1106 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2361,Z3319,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1712,(R Z2643 u116 116),Z4042⟩,⟨Z883,(R u37 Z1970 37),(R Z2906 u116 116),Z883⟩,⟨(R u85 Z1159 85),Z2201,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1159 85)⟩,⟨(R u21 Z1452 21),(R Z2406 u15 15),Z3501,(R u21 Z1452 21)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1787 u33 33) u36 36),(R Z2776 u53 53),Z4070⟩,⟨(R (R Z957 u17 17) u20 20),(R Z2033 u36 36),(R u121 Z2935 121),(R (R Z957 u17 17) u20 20)⟩,⟨Z1218,(R u100 Z2266 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1218⟩,⟨(R u14 Z1512 14),(R u79 Z2427 79),Z3639,(R u14 Z1512 14)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1562,Z2541,Z3817⟩,⟨(R u79 Z551 79),(R (R u100 Z1870 100) u116 116),Z2823,Z4133⟩,⟨(R u85 Z1062 85),(R u121 Z2096 121),(R u121 Z3027 121),(R u85 Z1062 85)⟩,⟨Z1288,Z2340,Z3302,Z1288⟩⟩,⟨⟨(R u1 Z104 1),Z1597,Z2594,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u79 Z751 79),(R u101 Z1933 101),(R Z2858 u117 117),Z4166⟩,⟨(R u85 Z1112 85),Z2166,(R u57 Z3117 57),(R u85 Z1112 85)⟩,⟨(R u92 Z1372 92),Z2372,Z3325,(R u92 Z1372 92)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1735 u33 33) u36 36),Z2649,Z4049⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1987 101),(R Z2911 u116 116),(R (R Z904 u17 17) u20 20)⟩,⟨Z1182,Z2220,Z3204,Z1182⟩,⟨(R u85 Z1484 85),(R u79 Z2412 79),Z3519,(R u85 Z1484 85)⟩⟩,⟨⟨(R u14 Z465 14),(R u100 Z1798 100),Z2792,Z4076⟩,⟨(R u84 Z971 84),(R u100 Z2044 100),(R u121 Z2939 121),(R u84 Z971 84)⟩,⟨(R u84 Z1225 84),(R u37 Z2284 37),Z3259,(R u84 Z1225 84)⟩,⟨(R u14 Z1516 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651,(R u14 Z1516 14)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1577 u15 15),Z2560,Z3825⟩,⟨(R u79 Z557 79),(R u101 Z1889 101),Z2837,Z4140⟩,⟨(R u21 Z1077 21),(R u121 Z2109 121),(R u121 Z3037 121),(R u21 Z1077 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2344 14),Z3306,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z128 65),Z1609,(R (R Z2615 u59 59) u179 179),(R (R Z3936 u12 12) u76 76)⟩,⟨Z777,(R u101 Z1938 101),(R (R Z2880 u64 64) u184 184),Z777⟩,⟨(R u21 Z1133 21),Z2170,(R u121 Z3137 121),(R u21 Z1133 21)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z2382,Z3385,(R u92 (R u84 Z1422 84) 92)⟩⟩,⟨⟨Z406,(R u100 Z1753 100),Z2753,Z4056⟩,⟨(R u84 Z922 84),(R u101 Z1998 101),(R u57 Z2926 57),(R u84 Z922 84)⟩,⟨Z1197,(R u100 Z2251 100),Z3208,Z1197⟩,⟨Z1500,Z2416,Z3525,Z1500⟩⟩,⟨⟨(R u14 Z477 14),Z1811,Z2796,Z4117⟩,⟨(R Z988 u81 81),(R u100 Z2050 100),(R u121 Z2944 121),(R Z988 u81 81)⟩,⟨(R u57 Z1239 57),(R u101 Z2304 101),Z3263,(R u57 Z1239 57)⟩,⟨(R u14 Z1520 14),Z2465,Z3668,(R u14 Z1520 14)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1586,(R (R Z2566 u58 58) u178 178),Z3872⟩,⟨(R u79 Z660 79),(R u37 Z1906 37),Z2841,Z4147⟩,⟨(R u21 Z1082 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3041 121),(R u21 Z1082 21)⟩,⟨Z1339,(R u14 Z2348 14),Z3314,Z1339⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2636,Z4034⟩,⟨Z797,(R u37 Z1959 37),Z2887,Z797⟩,⟨(R u21 Z1143 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121),(R u21 Z1143 21)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z2388,Z3488,(R u92 (R u84 Z1435 84) 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1763 u97 97),Z2767,Z4063⟩,⟨Z929,Z2020,(R u121 Z2930 121),Z929⟩,⟨(R u84 Z1213 84),(R u100 Z2257 100),Z3227,(R u84 Z1213 84)⟩,⟨(R u14 Z1506 14),(R u79 Z2421 79),Z3611,(R u14 Z1506 14)⟩⟩,⟨⟨Z505,(R u100 Z1849 100),(R Z2803 u117 117),Z4123⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u100 Z2056 100),(R u121 Z2975 121),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u57 Z1251 57),Z2325,Z3294,(R u57 Z1251 57)⟩,⟨Z1541,Z2485,Z3694,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1557,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3794⟩,⟨(R (R Z533 u12 12) u15 15),(R (R u100 Z1867 100) u116 116),Z2813,Z4130⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),(R u121 Z2981 121),(R u21 Z1044 21)⟩,⟨(R u121 Z1277 121),Z2335,Z3299,(R u121 Z1277 121)⟩⟩,⟨⟨Z87,Z1592,(R Z2591 u116 116),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u14 Z688 14),(R u37 Z1913 37),(R Z2853 u117 117),Z4163⟩,⟨(R u85 Z1107 85),Z2161,(R u57 Z3106 57),(R u85 Z1107 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2366,Z3321,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1729,(R Z2644 u116 116),Z4043⟩,⟨Z900,(R u37 Z1972 37),(R Z2907 u116 116),Z900⟩,⟨(R u85 Z1168 85),Z2217,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1168 85)⟩,⟨(R u21 Z1456 21),(R Z2408 u15 15),Z3505,(R u21 Z1456 21)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1788 u33 33) u36 36),(R Z2778 u53 53),Z4071⟩,⟨(R (R Z959 u17 17) u20 20),(R Z2034 u36 36),(R u121 Z2936 121),(R (R Z959 u17 17) u20 20)⟩,⟨(R u84 Z1221 84),(R Z2272 u76 76),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z1221 84)⟩,⟨Z1513,(R u79 Z2428 79),Z3644,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1566,Z2551,Z3820⟩,⟨Z554,(R u37 Z1873 37),Z2824,Z4134⟩,⟨(R u85 Z1066 85),(R u121 Z2100 121),(R u121 Z3028 121),(R u85 Z1066 85)⟩,⟨Z1305,Z2341,Z3303,Z1305⟩⟩,⟨⟨(R u65 Z116 65),(R u79 Z1598 79),Z2600,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u79 Z756 79),(R u101 Z1934 101),Z2859,Z4167⟩,⟨Z1129,Z2167,(R u57 Z3118 57),Z1129⟩,⟨(R u92 Z1373 92),(R Z2377 u78 78),Z3327,(R u92 Z1373 92)⟩⟩,⟨⟨(R Z374 u136 136),(R u100 Z1749 100),Z2652,Z4050⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1988 101),(R u57 Z2923 57),(R (R Z906 u17 17) u20 20)⟩,⟨Z1190,Z2221,Z3205,Z1190⟩,⟨(R u85 Z1490 85),Z2413,Z3521,(R u85 Z1490 85)⟩⟩,⟨⟨(R u14 Z466 14),(R u100 Z1799 100),Z2793,Z4077⟩,⟨(R u84 Z972 84),Z2045,(R u121 Z2940 121),(R u84 Z972 84)⟩,⟨(R u84 Z1226 84),(R u37 Z2287 37),Z3260,(R u84 Z1226 84)⟩,⟨(R u14 Z1517 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661,(R u14 Z1517 14)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1582 79),(R (R Z2562 u58 58) u178 178),Z3854⟩,⟨Z558,(R u101 Z1891 101),Z2838,Z4141⟩,⟨(R u21 Z1078 21),(R Z2112 u97 97),(R u121 Z3038 121),(R u21 Z1078 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2345 14),Z3307,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u14 Z791 14),(R u101 Z1939 101),(R (R Z2881 u64 64) u184 184),(R u14 Z791 14)⟩,⟨(R u21 Z1140 21),Z2181,(R u121 Z3138 121),(R u21 Z1140 21)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z2383,Z3424,(R u92 (R u84 Z1425 84) 92)⟩⟩,⟨⟨(R u1 Z408 1),(R u100 Z1754 100),Z2764,Z4057⟩,⟨(R u84 Z924 84),(R u101 Z2000 101),(R u57 Z2927 57),(R u84 Z924 84)⟩,⟨Z1202,Z2252,Z3209,Z1202⟩,⟨Z1501,(R u79 Z2417 79),Z3546,Z1501⟩⟩,⟨⟨(R u14 Z478 14),(R Z1817 u97 97),Z2797,Z4120⟩,⟨(R u84 Z1016 84),Z2051,(R u121 Z2945 121),(R u84 Z1016 84)⟩,⟨(R u57 Z1242 57),(R u101 Z2310 101),Z3291,(R u57 Z1242 57)⟩,⟨Z1530,Z2482,Z3670,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1587 79),(R (R Z2567 u58 58) u178 178),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u14 Z675 14),(R u37 Z1907 37),Z2842,Z4150⟩,⟨(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3052,(R u21 Z1083 21)⟩,⟨Z1341,(R u14 Z2349 14),Z3316,Z1341⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639,Z4039⟩,⟨(R u79 Z811 79),(R u37 Z1960 37),Z2888,(R u79 Z811 79)⟩,⟨(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3155 u117 117),(R u21 Z1144 21)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z2390,Z3491,(R u92 (R u84 Z1438 84) 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1765,Z2768,Z4064⟩,⟨Z936,Z2025,(R u121 Z2931 121),Z936⟩,⟨(R u84 Z1214 84),(R u100 Z2260 100),Z3231,(R u84 Z1214 84)⟩,⟨Z1507,(R u79 Z2424 79),Z3613,Z1507⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u100 Z1851 100),(R Z2804 u117 117),Z4124⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2064,(R u121 Z2977 121),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u121 Z1265 121),Z2329,Z3295,(R u121 Z1265 121)⟩,⟨Z1544,Z2486,Z3752,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1558,(R u121 Z2516 121),Z3813⟩,⟨(R (R Z534 u12 12) u15 15),(R (R u100 Z1868 100) u116 116),Z2814,Z4131⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2080 57),(R u121 Z2982 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1280 121),(R u14 Z2336 14),Z3300,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z102 1),(R u79 Z1595 79),Z2592,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u14 Z690 14),(R Z1931 u166 166),(R Z2855 u117 117),Z4164⟩,⟨(R u85 Z1109 85),Z2164,(R u57 Z3111 57),(R u85 Z1109 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2367,Z3322,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z334 79),Z1732,(R Z2645 u116 116),Z4046⟩,⟨Z901,(R u101 Z1985 101),Z2909,Z901⟩,⟨(R u85 Z1170 85),Z2218,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1170 85)⟩,⟨(R Z1470 u157 157),Z2409,Z3506,(R Z1470 u157 157)⟩⟩,⟨⟨Z455,(R u100 Z1796 100),Z2790,Z4072⟩,⟨(R u84 Z968 84),(R u100 Z2042 100),(R u121 Z2937 121),(R u84 Z968 84)⟩,⟨Z1223,Z2276,Z3252,Z1223⟩,⟨(R u14 Z1514 14),Z2435,Z3645,(R u14 Z1514 14)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1571,Z2553,Z3821⟩,⟨(R u79 Z555 79),(R u37 Z1875 37),(R Z2829 u53 53),Z4138⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2102 121),(R u121 Z3029 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2342 14),Z3304,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1599 79),Z2610,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u79 Z757 79),(R u101 Z1936 101),Z2863,(R u79 Z757 79)⟩,⟨(R u21 Z1130 21),Z2168,(R Z3129 u53 53),(R u21 Z1130 21)⟩,⟨(R u92 Z1375 92),(R Z2379 u78 78),Z3328,(R u92 Z1375 92)⟩⟩,⟨⟨Z400,(R u100 Z1750 100),Z2658,Z4054⟩,⟨(R u84 Z920 84),(R u101 Z1995 101),(R u57 Z2924 57),(R u84 Z920 84)⟩,⟨Z1191,Z2222,Z3206,Z1191⟩,⟨(R u85 Z1493 85),Z2414,Z3522,(R u85 Z1493 85)⟩⟩,⟨⟨Z469,(R u100 Z1800 100),Z2794,Z4078⟩,⟨Z980,(R u100 Z2048 100),(R u121 Z2942 121),Z980⟩,⟨Z1228,(R u37 Z2290 37),Z3261,Z1228⟩,⟨Z1518,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1583,(R (R Z2563 u58 58) u178 178),Z3866⟩,⟨Z618,(R u101 Z1895 101),Z2839,Z4144⟩,⟨(R u21 Z1080 21),Z2117,(R u121 Z3039 121),(R u21 Z1080 21)⟩,⟨(R u92 Z1325 92),Z2346,Z3310,(R u92 Z1325 92)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u14 Z792 14),(R u101 Z1941 101),(R (R Z2884 u64 64) u184 184),(R u14 Z792 14)⟩,⟨(R u21 Z1141 21),Z2188,(R u121 Z3143 121),(R u21 Z1141 21)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z2385,Z3427,(R u92 (R u84 Z1429 84) 92)⟩⟩,⟨⟨(R Z429 u137 137),Z1755,Z2765,Z4058⟩,⟨(R u84 Z925 84),Z2011,(R u57 Z2928 57),(R u84 Z925 84)⟩,⟨(R Z1203 u20 20),(R u100 Z2254 100),Z3210,(R Z1203 u20 20)⟩,⟨(R u14 Z1503 14),(R u79 Z2418 79),Z3551,(R u14 Z1503 14)⟩⟩,⟨⟨Z479,(R u100 Z1845 100),Z2799,Z4121⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u100 Z2054 100),(R u121 Z2973 121),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u57 Z1245 57),(R u101 Z2316 101),Z3292,(R u57 Z1245 57)⟩,⟨Z1533,Z2483,Z3689,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1588,(R Z2588 u116 116),Z3907⟩,⟨(R u14 Z681 14),(R u37 Z1908 37),Z2849,Z4151⟩,⟨(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u92 Z3091 92),(R u21 Z1085 21)⟩,⟨Z1358,Z2356,Z3317,Z1358⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u92 Z1638 92),(R Z2641 u116 116),Z4040⟩,⟨(R u79 Z812 79),(R u37 Z1961 37),Z2899,(R u79 Z812 79)⟩,⟨(R Z1154 u151 151),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3158,(R Z1154 u151 151)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z2394,Z3495,(R u92 (R Z1443 u76 76) 92)⟩⟩,⟨⟨(R u65 Z441 65),Z1782,Z2770,Z4068⟩,⟨Z954,Z2026,(R u121 Z2932 121),Z954⟩,⟨(R u84 Z1215 84),Z2261,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z1215 84)⟩,⟨(R u14 Z1510 14),Z2425,Z3632,(R u14 Z1510 14)⟩⟩,⟨⟨Z512,(R u100 Z1857 100),Z2806,Z4125⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u57 Z2067 57),(R u121 Z2978 121),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u121 Z1268 121),Z2330,Z3296,(R u121 Z1268 121)⟩,⟨(R Z1547 u78 78),Z2487,Z3753,(R Z1547 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1560,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3816⟩,⟨(R u79 Z550 79),(R (R u100 Z1869 100) u116 116),Z2815,Z4132⟩,⟨(R u85 Z1060 85),(R u121 Z2093 121),(R u121 Z3026 121),(R u85 Z1060 85)⟩,⟨(R Z1282 u81 81),(R u14 Z2339 14),Z3301,(R Z1282 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),(R u79 Z1596 79),(R Z2593 u116 116),(R (R Z3929 u12 12) u76 76)⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 Z1932 101),(R Z2856 u117 117),Z4165⟩,⟨(R u85 Z1111 85),Z2165,(R u57 Z3112 57),(R u85 Z1111 85)⟩,⟨(R u92 Z1369 92),Z2369,Z3323,(R u92 Z1369 92)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1734 u33 33) u36 36),Z2648,Z4048⟩,⟨Z903,(R u101 Z1986 101),(R Z2910 u116 116),Z903⟩,⟨(R u85 Z1171 85),Z2219,Z3200,(R u85 Z1171 85)⟩,⟨(R u85 Z1475 85),Z2411,Z3517,(R u85 Z1475 85)⟩⟩,⟨⟨Z459,(R u100 Z1797 100),Z2791,Z4075⟩,⟨(R u84 Z969 84),(R u100 Z2043 100),(R u121 Z2938 121),(R u84 Z969 84)⟩,⟨Z1224,(R u37 Z2278 37),Z3258,Z1224⟩,⟨Z1515,Z2444,Z3649,Z1515⟩⟩⟩,⟨⟨⟨Z35,(R Z1574 u15 15),Z2557,Z3823⟩,⟨(R u79 Z556 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2830 u53 53),Z4139⟩,⟨Z1076,(R u121 Z2106 121),(R u121 Z3036 121),Z1076⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2343,Z3305,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z118 65),Z1606,Z2613,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u79 Z775 79),(R u101 Z1937 101),Z2869,(R u79 Z775 79)⟩,⟨(R u21 Z1131 21),Z2169,(R u121 Z3132 121),(R u21 Z1131 21)⟩,⟨Z1393,(R Z2380 u78 78),Z3352,Z1393⟩⟩,⟨⟨Z404,(R u100 Z1752 100),(R (R Z2670 u20 20) u36 36),Z4055⟩,⟨(R u84 Z921 84),(R u101 Z1996 101),(R u57 Z2925 57),(R u84 Z921 84)⟩,⟨Z1196,Z2250,Z3207,Z1196⟩,⟨Z1496,(R u79 Z2415 79),Z3524,Z1496⟩⟩,⟨⟨(R u14 Z476 14),(R u100 Z1801 100),Z2795,Z4115⟩,⟨Z982,(R u100 Z2049 100),(R u121 Z2943 121),Z982⟩,⟨Z1235,(R u37 Z2291 37),Z3262,Z1235⟩,⟨(R u14 Z1519 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665,(R u14 Z1519 14)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u79 Z1585 79),(R (R Z2565 u58 58) u178 178),Z3868⟩,⟨(R u79 Z657 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2840,Z4145⟩,⟨(R u21 Z1081 21),Z2135,(R u121 Z3040 121),(R u21 Z1081 21)⟩,⟨(R u92 Z1328 92),(R u14 Z2347 14),Z3312,(R u92 Z1328 92)⟩⟩,⟨⟨Z139,(R (R Z1630 u64 64) u160 160),(R (R Z2619 u59 59) u179 179),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u14 Z793 14),Z1958,(R (R Z2885 u64 64) u184 184),(R u14 Z793 14)⟩,⟨(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121),(R u21 Z1142 21)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z2387,Z3430,(R u92 (R u84 Z1431 84) 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1758,Z2766,Z4061⟩,⟨Z927,Z2019,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z927⟩,⟨(R Z1205 u20 20),Z2255,Z3211,(R Z1205 u20 20)⟩,⟨Z1504,Z2420,Z3610,Z1504⟩⟩,⟨⟨Z495,(R u100 Z1846 100),(R Z2802 u117 117),Z4122⟩,⟨(R u92 (R u84 Z1020 84) 92),(R u100 Z2055 100),(R u121 Z2974 121),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u57 Z1248 57),(R u101 Z2320 101),Z3293,(R u57 Z1248 57)⟩,⟨Z1539,Z2484,Z3691,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u79 Z1589 79),(R Z2589 u116 116),Z3908⟩,⟨(R u14 Z683 14),(R u37 Z1910 37),Z2850,Z4152⟩,⟨(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3099 u116 116),(R u85 Z1104 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2358,Z3318,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1656,(R Z2642 u116 116),Z4041⟩,⟨(R u79 Z813 79),(R u37 Z1969 37),Z2901,(R u79 Z813 79)⟩,⟨(R u85 Z1157 85),(R (R Z2196 u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1157 85)⟩,⟨(R u21 Z1449 21),Z2399,Z3500,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z443 65),Z1785,Z2771,Z4069⟩,⟨Z956,Z2031,(R u121 Z2933 121),Z956⟩,⟨Z1217,(R u100 Z2263 100),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1217⟩,⟨Z1511,(R u79 Z2426 79),Z3635,Z1511⟩⟩,⟨⟨Z528,(R (R u100 Z1865 100) u116 116),Z2811,Z4126⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u57 Z2070 57),(R u121 Z2979 121),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u121 Z1271 121),Z2332,Z3297,(R u121 Z1271 121)⟩,⟨Z1553,Z2488,Z3756,Z1553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
