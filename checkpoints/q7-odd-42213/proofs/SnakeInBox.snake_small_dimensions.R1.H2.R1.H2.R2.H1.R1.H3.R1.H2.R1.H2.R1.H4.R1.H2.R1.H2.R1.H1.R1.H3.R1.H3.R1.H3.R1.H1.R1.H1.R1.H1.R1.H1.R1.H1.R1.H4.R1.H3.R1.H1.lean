import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2722807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126459138850916) (lf 57349) (lf 57349)) (lf 1532079) (lf 7583965201) (lf 7315628093)) (node (lf 113261375774854) (lf 3959873587) (lf 69825498701911) (lf 3178789)) (node (lf 13745439023113) (lf 103916399665309) (lf 9076870068535266394310) (lf 3178845)) (node (lf 35736342732817) (lf 5839052807) (lf 9445818464107210014928) (lf 105562780467216))) (node (node (lf 11074084997) (lf 12684992653) (lf 119861130453138) (lf 9445881521099733975230)) (node (lf 7748434236364146507923) (lf 1098981675319574692) (lf 140202833862863) (lf 3211569)) (node (lf 720660063086346376) (lf 8523358271) (lf 1117024664621465828) (lf 3457381)) (node (lf 123708011454609) (lf 181425459019852) (lf 2007251) (lf 131951596797976))) (node (node (lf 13355786375) (lf 12819226791) (lf 9076798002144061472918) (lf 1157564758318907584)) (node (lf 99516071190661) (lf 1107989974220161174) (lf 9445746397715736690848) (lf 3350935)) (node (lf 51129505521685) (lf 1144019871287689390) (lf 62129856897103) (lf 3457393)) (node (lf 1026919682631049348) (lf 14832738445) (lf 17114800375) (lf 1490998))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 53332555816989) (lf 3547567)) (node (lf 47832446984211) (lf 35738222026781) (lf 1892455) (lf 3457353)) (node (lf 10551960982613844508686) (lf 141300197728417) (lf 140203773255855) (lf 3375485)) (node (lf 15637733541) (lf 14966972615) (lf 141303956283609) (lf 1753174)))) (node (node (node (node (lf 1204357) (lf 131956831289446) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 132506252353741) (lf 208914457788476)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 8523620447) (lf 3326245)) (node (lf 1261025489527685140) (lf 103915996946589) (lf 9076870068535266164902) (lf 3375457)) (node (lf 53328528744465) (lf 12027736550504854511622) (lf 9445818464106941382832) (lf 126453501706256))) (node (node (lf 13221666949) (lf 4228259887) (lf 1540278906820018198) (lf 141304358969585)) (node (lf 29139004465171) (lf 1098981675319459988) (lf 1843297) (lf 3391797)) (node (lf 972865490711134344) (lf 4228309039) (lf 7584194637) (lf 3424615)) (node (lf 55528894275589) (lf 14631420108) (lf 2023635) (lf 100066027552796))) (node (node (lf 11208417415) (lf 16040583343) (lf 136903762043033) (lf 3195139)) (node (lf 1237015) (lf 1531963) (lf 194620404039779) (lf 3473729)) (node (lf 103914654638221) (lf 35738356260913) (lf 69826438291535) (lf 3391859)) (node (lf 1324087980348203014) (lf 7449747535) (lf 17114783975) (lf 126456051843126))) (node (node (lf 9731907717) (lf 16174686381) (lf 6510321693) (lf 3277077)) (node (lf 47832446984199) (lf 35738221977645) (lf 1612349146651181094) (lf 3244363)) (node (lf 2214830097) (lf 9445602264933595480224) (lf 1974385) (lf 3473789)) (node (lf 15637815461) (lf 16040714383) (lf 1153058410315284696) (lf 1966192)))) (node (node (node (node (lf 1409359877) (lf 139654620758136) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 1080987069898670284) (lf 1720444884831944766)) (node (lf 1204243) (lf 1482805) (lf 69825364418639) (lf 3326247)) (node (lf 88520954929301) (lf 35738356244535) (lf 15638257893) (lf 3490145)) (node (lf 106113677893785) (lf 117661570228358) (lf 1007667) (lf 98966247473176))) (node (node (lf 4764803079) (lf 3154436111) (lf 122610110881991) (lf 141304358904001)) (node (lf 29139004465157) (lf 1396146124410372118) (lf 1585320401457348640) (lf 3359031)) (node (lf 10404369013426366930962) (lf 106115691405495) (lf 13429734148748914294828) (lf 3178861)) (node (lf 11611185285) (lf 7315529805) (lf 2056371) (lf 123155772080156))) (node (node (lf 1122313) (lf 62125695688721) (lf 136354476007576) (lf 3293443)) (node (lf 1677910023) (lf 12819341499) (lf 1603340847750594628) (lf 3227973)) (node (lf 8117414157133615939732) (lf 11806208975238779502624) (lf 140203907735783) (lf 3408249)) (node (lf 15503581351) (lf 5302181903) (lf 16577781943) (lf 1572928))) (node (node (lf 15944059559941) (lf 16174817457) (lf 123709890863261) (lf 3473689)) (node (lf 118207768879239) (lf 4362575917) (lf 13208364209366475784230) (lf 3359055)) (node (lf 4362346521) (lf 6778626117) (lf 62129722499121) (lf 3383707)) (node (lf 1044931881714614408) (lf 62128917192783) (lf 2056315) (lf 125358687682646)))) (node (node (node (lf 4630683653) (lf 15906250925) (lf 5839151123) (lf 141304358756543)) (node (lf 12013707411) (lf 1387137825643986964) (lf 123710025195735) (lf 3309867)) (node (lf 119307817394327) (lf 4362592311) (lf 136905372803301) (lf 3228003)) (node (lf 123708011454621) (lf 180325276237892) (lf 1666398938913718322) (lf 117657945423896))) (node (node (lf 4765048839) (lf 91277957943850287122137102) (lf 9076798002144061571270) (lf 141303956119745)) (node (lf 99516071190675) (lf 100617327796375) (lf 141302345490593) (lf 3506487)) (node (lf 119859250946194) (lf 140200686117039) (lf 131957301805228) (lf 3285391)) (node (lf 15369281669) (lf 14027432133) (lf 9224480056518695862450) (lf 136349911810076))) (node (node (lf 1140924421) (lf 11216124826914795126800) (lf 14967070875) (lf 3391749)) (node (lf 47830433718279) (lf 16845889723) (lf 9003074085041039229092) (lf 3342663)) (node (lf 6375612439) (lf 141300197744829) (lf 140203907735727) (lf 3506553)) (node (lf 127005875364007) (lf 14027448519) (lf 3080313) (lf 126456722931776))) (node (node (lf 112710479126669) (lf 1466419) (lf 53332690034775) (lf 3522845)) (node (lf 963853893275631750) (lf 4094009373) (lf 131407143526599) (lf 3424599)) (node (lf 6510092321) (lf 1630279) (lf 1657386792527724592) (lf 3506559)) (node (lf 385069) (lf 62128917192781) (lf 8523833435) (lf 126458870415456))))) (node (node (node (node (node (lf 155655) (lf 131956697071716) (lf 155655) (lf 155655)) (lf 12483674284) (lf 62128917192721) (lf 208915397443676)) (node (lf 44531361898505) (lf 3691405331) (lf 6510338135) (lf 3195173)) (node (lf 18143619768329) (lf 106115557138605) (lf 9076870068535266394278) (lf 3277149)) (node (lf 53328528777233) (lf 6912794631) (lf 9445818464107210014896) (lf 1179664))) (node (node (lf 13221568645) (lf 15906349229) (lf 1761367) (lf 9445881521099197104318)) (node (lf 1220629) (lf 1098981675319574676) (lf 140202699612375) (lf 3244337)) (node (lf 7969714099905612644488) (lf 4228341815) (lf 1941613) (lf 3539301)) (node (lf 1008911880453062800) (lf 1695949) (lf 2007219) (lf 136349643374616))) (node (node (lf 10134610055) (lf 11745419407) (lf 9076798001593970114710) (lf 1157561459784024256)) (node (lf 99516339626117) (lf 1107986125593821334) (lf 9445746396616225063072) (lf 3375425)) (node (lf 51131384569877) (lf 1144019871287656622) (lf 62129856897071) (lf 3482023)) (node (lf 1368103) (lf 1695823) (lf 16712130791) (lf 117659958689846))) (node (node (lf 9731907719) (lf 132504104607919) (lf 6241869853) (lf 3383707)) (node (lf 3691175943) (lf 4362575931) (lf 61029808365607) (lf 3490121)) (node (lf 10551960982613844475918) (lf 869299194305052832) (lf 1080995317645164718) (lf 3391869)) (node (lf 15637815463) (lf 16040714439) (lf 141303956185305) (lf 1835104)))) (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 123709085556881) (lf 2089087)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 69825364451415) (lf 3211559)) (node (lf 1261021641035644936) (lf 864795044787617948) (lf 9076870067985174806694) (lf 3408225)) (node (lf 53330676293657) (lf 127008023109831) (lf 9445818463007429755056) (lf 131951059927056))) (node (node (lf 7231862348606289805445) (lf 3288719375) (lf 1540282755446259734) (lf 141304358969569)) (node (lf 15944596496389) (lf 1499191) (lf 53332690051153) (lf 3424565)) (node (lf 972865490711117960) (lf 69823216672815) (lf 7584194605) (lf 3457383)) (node (lf 1315079681447600132) (lf 1679437) (lf 2023603) (lf 105563585773596))) (node (node (lf 13355901063) (lf 16040452239) (lf 136904298930329) (lf 3227907)) (node (lf 1677910035) (lf 4228358203) (lf 15504023779) (lf 3506497)) (node (lf 103914386137229) (lf 11806208975238779502624) (lf 69826438291503) (lf 3424627)) (node (lf 1324114368627269638) (lf 5436465167) (lf 17114783959) (lf 131953610063926))) (node (node (lf 10268778629) (lf 106114751766673) (lf 6241755165) (lf 3375385)) (node (lf 100615582834835) (lf 35738221977629) (lf 13208364209366475784230) (lf 3260747)) (node (lf 4362346525) (lf 1153027620231053472) (lf 62129856946257) (lf 3506557)) (node (lf 15637717129) (lf 1712209) (lf 1121531563521933528) (lf 2031736)))) (node (node (node (lf 2483101701) (lf 7315365933) (lf 1080978823360118928) (lf 1720444884026638398)) (node (lf 1543675923) (lf 33538661720085) (lf 6376054863) (lf 3162411)) (node (lf 84122774184073) (lf 4362592315) (lf 136905372803303) (lf 3514795)) (node (lf 123705863938201) (lf 126457663250566) (lf 811091) (lf 100065759117336))) (node (node (lf 4764852231) (lf 7449468967) (lf 122610110881943) (lf 141304358772929)) (node (lf 10182728842672787832836) (lf 1396149973036613654) (lf 12986944728738600452128) (lf 3408183)) (node (lf 102814874558611) (lf 140200686117051) (lf 132507057823949) (lf 3309933)) (node (lf 15369347237) (lf 6241755205) (lf 1859795) (lf 125354795368476))) (node (node (lf 13745036271623) (lf 62126769446957) (lf 6376104027) (lf 3318163)) (node (lf 3691192343) (lf 12685107355) (lf 1603340847750594596) (lf 3293509)) (node (lf 8117414157133615890572) (lf 1441187619047604256) (lf 132507192058063) (lf 3424633)) (node (lf 12282290311) (lf 7449862223) (lf 16577650871) (lf 117660629778496))) (node (node (lf 86321394720901) (lf 16174686353) (lf 123160135155916) (lf 3490073)) (node (lf 118209782161559) (lf 4362575901) (lf 131407277777095) (lf 3227987)) (node (lf 6509830169) (lf 6778560517) (lf 1657386792662171728) (lf 3408255)) (node (lf 127554490237064) (lf 53331750412305) (lf 1040507) (lf 131955757547606)))) (node (node (node (lf 4630814725) (lf 12684992677) (lf 1522266157846519826) (lf 140204578693311)) (node (lf 14161191059) (lf 1387141674136010772) (lf 140202833862875) (lf 3326251)) (node (lf 119307280507017) (lf 69823350956087) (lf 16175145189) (lf 3375461)) (node (lf 106113677861009) (lf 180324605132808) (lf 2023669) (lf 123155503644696))) (node (node (lf 9597689991) (lf 11879702695) (lf 8191327264458147414166) (lf 141303419248833)) (node (lf 99516339626131) (lf 105015642742935) (lf 123709622460577) (lf 3522871)) (node (lf 1286173) (lf 140200551866551) (lf 130307430383788) (lf 3342703)) (node (lf 99517413499013) (lf 14832771277) (lf 16712114405) (lf 139648446742556))) (node (node (lf 1677795333) (lf 12953460911) (lf 16846119067) (lf 3416479)) (node (lf 47832447000599) (lf 9224227824150620029082) (lf 8707908163813707907236) (lf 3375433)) (node (lf 6375858209) (lf 141300197744817) (lf 140203773452495) (lf 3539321)) (node (lf 127005875298439) (lf 14966989007) (lf 3080313) (lf 131954281152576))) (node (node (lf 918828891648401540) (lf 3691421747) (lf 69825498701915) (lf 3408159)) (node (lf 963870385950048390) (lf 95507501207548606221221916) (lf 131407143526567) (lf 3473751)) (node (lf 18143888220177) (lf 5839118407) (lf 132507192107185) (lf 3539327)) (node (lf 163831125229612) (lf 53331750395921) (lf 8523833403) (lf 131956428636256))))) (node (node (node (node (node (lf 141838207991812) (lf 136354743648356) (lf 141838207991812) (lf 141838207991812)) (lf 1417261) (lf 132506252353743) (lf 208915397443644)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 69825498701903) (lf 3227941)) (node (lf 18143619751945) (lf 106115557138589) (lf 8781695141208057757862) (lf 3342685)) (node (lf 53330676293661) (lf 56630687948871) (lf 8892402629997261095088) (lf 117657408552976))) (node (node (lf 11074117765) (lf 1433647) (lf 1540282755446358086) (lf 9445881518900173848766)) (node (lf 15944596496403) (lf 1098977826827436180) (lf 140202699579599) (lf 3309873)) (node (lf 972865490711134356) (lf 69823216705591) (lf 7584194661) (lf 3359079)) (node (lf 1351717) (lf 1794253) (lf 2056439) (lf 139648178307096))) (node (node (lf 11208351879) (lf 16040452263) (lf 136904298930391) (lf 3162371)) (node (lf 702645114753925252) (lf 1107989974220062870) (lf 1859683) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 1144019321196298414) (lf 69826572574799) (lf 3539313)) (node (lf 56628540203047) (lf 5436465223) (lf 16712130775) (lf 123157516910646))) (node (node (lf 10268778631) (lf 12953460909) (lf 6510321741) (lf 3211529)) (node (lf 5838659591) (lf 4094124085) (lf 56631493189671) (lf 3162443)) (node (lf 1318945) (lf 1153027620231151792) (lf 1144046262788145326) (lf 3416479)) (node (lf 15637733513) (lf 13893165199) (lf 9445854497302812360920) (lf 1867876)))) (node (node (node (node (lf 9798992004) (lf 139653412798566) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 132505178579089) (lf 1720444884832075870)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 6376087639) (lf 3227943)) (node (lf 1261025489527685128) (lf 851282596235411612) (lf 132506789404901) (lf 3440993)) (node (lf 53330676293649) (lf 118211393151111) (lf 1007715) (lf 139647641436176))) (node (node (lf 1105927) (lf 7449485359) (lf 12617996332616565440534) (lf 141304358969537)) (node (lf 29139004497941) (lf 1396149973036711974) (lf 53332690051105) (lf 3506485)) (node (lf 3959660571) (lf 8523341879) (lf 7315693645) (lf 3506535)) (node (lf 1315106069726666756) (lf 5436448837) (lf 2056419) (lf 1277980))) (node (node (lf 13356032135) (lf 1450033) (lf 136354476007638) (lf 3252619)) (node (lf 30238247673875) (lf 4094124083) (lf 15436906723) (lf 3522881)) (node (lf 6936696433977169445004) (lf 1441187619047702576) (lf 13503521126143398363182) (lf 3252619)) (node (lf 12282355879) (lf 6375989319) (lf 17114783927) (lf 136351656640566))) (node (node (lf 10268844169) (lf 132504104607917) (lf 12839366271999406604316) (lf 3408153)) (node (lf 118207768879251) (lf 4362575925) (lf 1612345298024710182) (lf 3293515)) (node (lf 6509830173) (lf 1153027620096835744) (lf 62129856946225) (lf 3539325)) (node (lf 96768164659336) (lf 6510223439) (lf 1153058410315186392) (lf 2080894)))) (node (node (node (lf 4630585349) (lf 11879686309) (lf 1728595) (lf 141304358887647)) (node (lf 1812127763) (lf 1387141674136125476) (lf 8523604055) (lf 3195179)) (node (lf 119307280507029) (lf 69823350956091) (lf 16175145191) (lf 3539297)) (node (lf 106113677893777) (lf 5436399685) (lf 811059) (lf 105563317338136))) (node (node (lf 2617434119) (lf 4228243471) (lf 135804250415303) (lf 141303956250849)) (node (lf 10182836931262867980292) (lf 11437260579116744491030) (lf 1585320401457250336) (lf 3424567)) (node (lf 119857237680274) (lf 106115691372719) (lf 132507057823917) (lf 3211631)) (node (lf 12148056197) (lf 7315497029) (lf 1859763) (lf 126454307012636))) (node (node (lf 1140924423) (lf 62126769446929) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 5838675991) (lf 16845873339) (lf 1603336999258325028) (lf 3342661)) (node (lf 6375612443) (lf 1441187618913386528) (lf 132507192058031) (lf 3449251)) (node (lf 15503646887) (lf 7449731087) (lf 2039929) (lf 123158187999296))) (node (node (lf 95117487743109) (lf 132504104607889) (lf 121510666272924) (lf 3522841)) (node (lf 118209782145171) (lf 4094074925) (lf 131407277777063) (lf 3359063)) (node (lf 4362346513) (lf 1459221259950268420) (lf 1657386792662171696) (lf 3441023)) (node (lf 127555161342088) (lf 6510223437) (lf 1007707) (lf 139652339056726)))) (node (node (node (lf 78582687194285503361908741) (lf 11611185293) (lf 14698602707) (lf 9445881521099734106334)) (node (lf 10403111059) (lf 103915996881045) (lf 123710025162959) (lf 3457327)) (node (lf 119307817394325) (lf 4362592303) (lf 16712016101) (lf 3391845)) (node (lf 123705863905425) (lf 180325276237832) (lf 2056437) (lf 125354526933016))) (node (node (lf 10134560903) (lf 12819243183) (lf 9076798002144061571222) (lf 1157564758855909600)) (node (lf 86321931657349) (lf 855784546461073558) (lf 9445746397716005191888) (lf 3522875)) (node (lf 33537319477275) (lf 140200551833775) (lf 1957999) (lf 3375473)) (node (lf 125906229502117) (lf 15906513101) (lf 16712114357) (lf 1474612))) (node (node (lf 1677860873) (lf 11879702673) (lf 1810525) (lf 3449251)) (node (lf 3691175955) (lf 1548349) (lf 9003056068993060733092) (lf 3408201)) (node (lf 6375858199) (lf 141300197744801) (lf 140203773452463) (lf 3187075)) (node (lf 1035927981531652230) (lf 16040730831) (lf 3080313) (lf 136352327729216))) (node (node (lf 3154255887) (lf 3959857203) (lf 6510338139) (lf 3440927)) (node (lf 1253401) (lf 106115557187765) (lf 127008828350631) (lf 3490135)) (node (lf 35736342732825) (lf 6912860231) (lf 141303419363505) (lf 83572547584016)) (node (lf 1433773) (lf 7584096337) (lf 17114816731) (lf 136354475212896))))) (node (node (node (node (node (lf 1106053) (lf 139653278580836) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 123709085573265) (lf 208915397312572)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 6510338127) (lf 3309861)) (node (lf 10330320810210796666888) (lf 106115557073053) (lf 9076843046387410583718) (lf 3318163)) (node (lf 35736342700049) (lf 56630687883271) (lf 9445818464107209818288) (lf 123154966773776))) (node (node (lf 11074183301) (lf 3288719399) (lf 1540282755446358038) (lf 9408965512754617893054)) (node (lf 29138736029715) (lf 9002857884217955877012) (lf 1008928926708973774) (lf 3375413)) (node (lf 972861642219094152) (lf 8523341883) (lf 62129722662989) (lf 3408231)) (node (lf 55528894341157) (lf 1794255) (lf 2023651) (lf 98966515908636))) (node (node (lf 13355835527) (lf 12819226767) (lf 123709622509721) (lf 3187075)) (node (lf 810733704834072708) (lf 9076653868811560468630) (lf 6913040483) (lf 3440961)) (node (lf 85837127663781805736230924) (lf 1581121) (lf 69826572574767) (lf 3359091)) (node (lf 56628540137479) (lf 6376005711) (lf 16712130743) (lf 125356540198966))) (node (node (lf 84122371432581) (lf 11879686289) (lf 53332555702301) (lf 3178773)) (node (lf 5838921751) (lf 4094124061) (lf 1612349146651181126) (lf 3195211)) (node (lf 2214830105) (lf 1153027620231151776) (lf 1144045712428351662) (lf 3441021)) (node (lf 11879620745) (lf 16040845519) (lf 1153058410315284712) (lf 1884262)))) (node (node (node (node (lf 1089541) (lf 139654083887216) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 132506252353681) (lf 1720444884832075838)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 8523604059) (lf 3309863)) (node (lf 1261025489527668744) (lf 1564735) (lf 136904835916005) (lf 3473761)) (node (lf 88521223381137) (lf 127008023044231) (lf 1007699) (lf 85772107743256))) (node (node (lf 2617319431) (lf 4228243495) (lf 119311441748167) (lf 141304358904033)) (node (lf 29138736029701) (lf 1396149973036711958) (lf 1585320401457348688) (lf 3522869)) (node (lf 6107144219) (lf 8523341871) (lf 7315693613) (lf 3539303)) (node (lf 12148121765) (lf 6241787981) (lf 2056403) (lf 117658213859356))) (node (node (lf 7305658333200028598407) (lf 62126769446959) (lf 123159866687640) (lf 3260675)) (node (lf 47830433718291) (lf 94905178124558541550665754) (lf 1876069) (lf 3547567)) (node (lf 8117288054694580748428) (lf 1441187619047702560) (lf 13503584177088541343790) (lf 3375481)) (node (lf 11745419399) (lf 7449731143) (lf 16577781975) (lf 139650191573046))) (node (node (lf 684626317392527492) (lf 12953460881) (lf 123709890977949) (lf 3424537)) (node (lf 100615582834823) (lf 35738221912093) (lf 1612349146650951718) (lf 3342667)) (node (lf 2214797329) (lf 1613893) (lf 62129856716849) (lf 3359103)) (node (lf 127555161342116) (lf 7583965263) (lf 1153058410180968664) (lf 123159664394326)))) (node (node (node (lf 2483200005) (lf 12685025453) (lf 6107619411) (lf 141304358887615)) (node (lf 10134659219) (lf 1387141674136125460) (lf 8523604047) (lf 3244331)) (node (lf 88520954929289) (lf 35738356211759) (lf 16712016103) (lf 3162467)) (node (lf 123705863938193) (lf 5436383241) (lf 679987) (lf 1245208))) (node (node (lf 4764917767) (lf 7449600047) (lf 119311441649815) (lf 141303956250817)) (node (lf 86321931657363) (lf 105015642841255) (lf 1585320401323032608) (lf 3473719)) (node (lf 119859250954395) (lf 140200686117047) (lf 132507057627309) (lf 3244399)) (node (lf 15369412773) (lf 7315628109) (lf 1728691) (lf 131951865233436))) (node (node (lf 1677795335) (lf 11215908654132681342992) (lf 14832853147) (lf 3350935)) (node (lf 30238247673863) (lf 12819325083) (lf 1603340847750348836) (lf 3227975)) (node (lf 4228128791) (lf 106115691421857) (lf 140203907735759) (lf 3473785)) (node (lf 15503515783) (lf 100949364644900102929432590) (lf 3080313) (lf 125357211287616))) (node (node (lf 95118293082253) (lf 8855301943827497320592) (lf 1826911) (lf 3326235)) (node (lf 118209782145159) (lf 4094074909) (lf 128108608413863) (lf 3408215)) (node (lf 6509830161) (lf 13691822212) (lf 1657386792661942320) (lf 3473791)) (node (lf 127555161325704) (lf 7583965261) (lf 1007675) (lf 125359358771296)))) (node (node (node (lf 10000343173) (lf 15906218149) (lf 14430134419) (lf 9445881521099734106302)) (node (lf 14161207443) (lf 846776247694688404) (lf 140202833862871) (lf 3178801)) (node (lf 119307817394313) (lf 69823350956079) (lf 16712081641) (lf 3424613)) (node (lf 123708011454617) (lf 180325276221448) (lf 2007267) (lf 126454038577176))) (node (node (lf 11208302727) (lf 16040468655) (lf 9076770979996205891734) (lf 1157564758855909568)) (node (lf 99516339658901) (lf 1107989974220161190) (lf 9445746397716005191840) (lf 3178813)) (node (lf 51129237069845) (lf 1144019871287689398) (lf 69826572574823) (lf 3408241)) (node (lf 125906229436549) (lf 15906480325) (lf 16443547829) (lf 105565330604086))) (node (node (lf 9739988966106397196292) (lf 16174686383) (lf 6510321755) (lf 3514795)) (node (lf 5838659603) (lf 35738222026805) (lf 9003074085041038983332) (lf 3424585)) (node (lf 10551960982613844508694) (lf 141300197728433) (lf 131407143362735) (lf 3219847)) (node (lf 11879637157) (lf 14027448463) (lf 3080313) (lf 139650862661696))) (node (node (lf 5301739535) (lf 3557187603) (lf 53332690001999) (lf 3522847)) (node (lf 18143619768341) (lf 106115557187741) (lf 131407143297191) (lf 3440987)) (node (lf 53328528777241) (lf 6912925767) (lf 141303419347121) (lf 85771570872336)) (node (lf 1532077) (lf 6510223377) (lf 17114816699) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5ac409c319069d 0x205e1bf8424902b 0x20661c2847f0849 0x12c41fc84790741) (w 0x16ac162481b896e 0x1d5438642bd857a 0x168c15442c58cde 0x6ec184829f853e)) (q (w 0xa14160481d8186 0x30c0da829e903f 0x208e2f986109043 0x8740a64825865a) (w 0xce410148278436 0x163c30848298666 0x1c763b2871c9057 0x1bd4215482d8e7e))) (q (q (w 0x434417c66b0cc6 0x20ce241842a9063 0x10e241ac3050545 0x1bd241bc5cb094a) (w 0x165415848398ee2 0x1dc4358483b89da 0xabc41fc66b107b 0x2092420c27b0212)) (q (w 0x1d943b148438912 0x180c423c70b108b 0x14b423284b11093 0x136c2cf84de9097) (w 0x137e34081ac89b7 0x213600286450c8e 0x213e2d585b50a05 0x1872428c53f0c1d)))) (q (q (q (w 0x4e2429c5a90b5e 0x53e0a7815305a6 0xb4e21388390cd5 0x184442ac591055d) (w 0x197432f87750d72 0x109a42bc6f90dfa 0x9ec15748598b2e 0x10f242ec0e710b7)) (q (w 0x304006485f8b96 0x1dc43b748618172 0x1102432c76110c7 0xa8a21dc43b0b52) (w 0x211439f44418b36 0x21a62b9860310cf 0xbac435c0ad052d 0x354419486d8b2e))) (q (q (w 0x21be26384e69067 0x176c3b787710e9d 0x198c3a3859890e3 0x21ce3b286c48e8f) (w 0x17be2f7859b0bd9 0x1c2243ac75f0dcd 0x21e63b788778ee2 0x18cc25f487b896a)) (q (w 0x1aae3aa86aa90fb 0x109243fc7090969 0x1d0c37d48818b26 0x20f435348838e56) (w 0x19743a985da910b 0x1bd2444c70d110f 0x2236212888b90ee 0x223e331876f0c25))))) (q (q (q (q (w 0x1aa2448c7130e21 0x17cc306489390e6 0x225e2c7860c912b 0x21ec3084899884a) (w 0x196c3a885da9137 0x227e2f9860e913b 0x17cc450c31b0c21 0x22963b886c29147)) (q (w 0xd4c443c8870d8d 0x198c3618352914f 0x20f436148a98ede 0x22b613282029157) (w 0x1aa2457c8290fd9 0x9ec14c889d913a 0x8d411882ac9163 0x8d613d82988463))) (q (q (w 0x1cf2459c30f06a5 0x22de39288b58ee2 0x12d245cc5c70bd5 0x1c1c37648bb9112) (w 0x22f60fd83a10d32 0xb0a45fc5c50bd1 0x171c2f448c183a6 0x231614482a29187)) (q (w 0xf461e883d51131 0xa7a1eac27106c9 0xc3c1604899835e 0x7ec32b869a918f) (w 0x1f440c881288d37 0x168421f48c98f5a 0x1aa43b287509197 0x233e2e682c0919b)))) (q (q (q (w 0x20ac21248d1866e 0x23560e982bc91a7 0x1ef246bc59509a9 0x236e3d688d9817e) (w 0xb0a46ec53f0c25 0xa1415148df8b46 0x238e10a820291c3 0x1ab2472c7650d51)) (q (w 0x174428448e78e26 0x73415e48e983aa 0x23b619d820291d7 0x184a452c8a50edd) (w 0x67c3e848a99152 0x9c40fb48ef8fc6 0x23ce3aa875291e3 0x1dc439248f58d8e))) (q (q (w 0x23de2fc86108e4b 0x23e62d485b70585 0x7ea47dc5cd0585 0x17042f448fd8d32) (w 0x22d645a876e91ff 0x18ec2c449018c1e 0x9940d781f69207 0x241e138836a920b)) (q (w 0x4aa484c82b084d 0xb0a485c191017e 0x3ac006490d8ba6 0xd3a488c0ef121f) (w 0x1ac415849139156 0x1aac3b349158cc6 0x245e3aa87668d57 0x182248cc6ab0c0d)))))) (q (q (q (q (q (w 0x11a4303491b8a4a 0x247e0c184b2923b 0x181c156883d0ec1 0xd3a490c5f30636) (w 0x8ec1b149238d86 0x2dc00649258482 0x18b43f64927817a 0x244c15649298fa2)) (q (w 0x21cc3b1492b8636 0x4aa496c34f10e7 0x18a43f6492f817a 0x24ce1df85389263) (w 0x21d61d088750e69 0x1bf446949358a9a 0x1ae432e865f0eea 0xc6c24082ad0d6a))) (q (q (w 0x1be63aa86f88cbb 0x2284469c4250eea 0x120432e85910b2e 0x1b7e3aa86de8cbb) (w 0x12d449bc39d0e1a 0x1ad63aa86b49273 0x1844156893b8eea 0x1a5c3a6864a927b)) (q (w 0x1dbc421493f800a 0x86410f81f68edf 0x198c3b749418a72 0x212642484ae8edf) (w 0x250e32d87630c0d 0x12dc4a2c8470c0d 0x12d443b86b0928f 0x5e418c8483056a)))) (q (q (q (w 0x252613d829490ef 0xa924a5c58d09a5 0x1654156494d850a 0x254613d82ac929f) (w 0x18424a9c2430101 0x122444d495590f2 0x195244dc32102f2 0x15fc49946558cae)) (q (w 0x13640fb84dd0432 0x2ec006457f836e 0xa1415186578186 0xbb417987910f1e) (w 0xa2c2dc479185ba 0x1de444884ae9267 0x2566421848912af 0x1ae437ec7130df9))) (q (q (w 0x231605d88c492b7 0x80a4aec821001a 0x17cc301495f8516 0x258e18d895092c3) (w 0x179a4b2c5bd0bcd 0x17cc30349678b86 0x1224196893c92d3 0x211c25b496b8be6)) (q (w 0xd9a4b7c60312db 0x10c42f749718662 0x223644684b092e7 0xe424b9c4f712e5) (w 0x25ce026897307c2 0xd3a4bac92d0c0d 0x25e614b89779126 0xea24bdc3fd096d))))) (q (q (q (q (w 0x16242c183d90a6e 0x18742ce85e68a6f 0x13fc27b85c312e6 0x25f64a284b092e7) (w 0x25fe2c482190b01 0x1f024c0c95b0855 0x25fc29d498383aa 0x17fc10145818b02)) (q (w 0x261e4398604930b 0x9ec0c582ed1255 0x262e4ad82b09313 0x120406d827b0856) (w 0x263e2958604931b 0x1812371c7130dc5 0x198433a49918ada 0x264e13d896a8ceb))) (q (q (w 0x26560e181d50f82 0x1ef24cbc4030969 0x170c2f385bd132a 0x26564b987ed09ee) (w 0x124ccc5bb0bcd 0x264a325c64d0c96 0xef429d464d8386 0x1cea4c9c5830b12)) (q (w 0xed4301499b8d36 0x267e1268352933b 0x26860ec895f0581 0x1aea4d1c2850541) (w 0xa2400646bb8cc2 0x269e0e88202934b 0x7ea357c6610d5d 0x6f44d1493f927e)))) (q (q (q (w 0x26ae1df83769353 0x136426e89ad8046 0x26be2de81b70afe 0x134234bc69703f5) (w 0x1ba41d049b18b1a 0x26ce17e82028dd3 0x26d618483010405 0xaa415181b51349)) (q (w 0x269643986088553 0x1c3c3a0c7430e81 0x26e60698108936f 0xddc4a0c0231281) (w 0x16ec26c84dd077e 0x1aa43b2866c9377 0x15e43308744937b 0x86c15146618d9a))) (q (q (w 0x1b863a186e0937f 0xb1425b49c18ce2 0x34c15949c3821e 0x271e2c88610938b) (w 0x1241fc83f0219 0x2712322c6470c8a 0x262c2144647865a 0x272606d827b1317)) (q (w 0xac24e5c3370c3d 0x198c35889cd81a6 0x19be3aa866e939f 0xd4c08489d18d8e) (w 0x275618c82b293a7 0x8dc2a683151335 0xac24cdc60d0c22 0x120c3fa49d784f6))))))) (q (q (q (q (q (q (w 0x10a42cb82b093b3 0x27762cb842893b7 0x1bd635886f513b5 0x27461aa89d10219) (w 0x276e2f9831b12e9 0x1b2c32f871112f5 0x12c41e3881a8cbf 0x1bd43318709096e)) (q (w 0x17c44a3481b81b6 0x1f84218862707fa 0x1a6432986ed1036 0x93c187831103f6) (w 0x197c1aa834f04a6 0x276c3f686290fd2 0xbcc0ea87c10bd6 0x70c2e1837908d2))) (q (q (w 0x26542de84ff09ee 0x2572329c7970316 0x197e2de81d1136a 0x194e02686530f5a) (w 0x14940bf846912dd 0x26bc32f87e50f5a 0x1e5c27e804d07fa 0x1fa427b89290be6)) (q (w 0x265432987d10c6e 0x1f942dd84d88ca7 0xa542918525034a 0x1a9c3b087e90c0a) (w 0x24a4331862905da 0x26342c786f50fda 0x197e13d89c901b6 0x260a331c0af021d)))) (q (q (q (w 0x13dc0e183790cbe 0x194c3de879709fa 0x26243f6465f932a 0x1a6631b86290fa2) (w 0x16e44c2896b0fd9 0x34101842f051e 0x26ec0dc81b30bd6 0x1a6413d804d0b76)) (q (w 0x1c2237ac1c30f82 0x206e23b84b5139e 0xc3c4aec91312a1 0x9ec2f8881b0c4e) (w 0x1b14409481b8316 0x206c30287630cb6 0x1fb4494818b05da 0x1bd43f2852512d6))) (q (q (w 0x9ec34c87e907fa 0x1f840ea81d10f82 0x170c3de89950cbe 0x13f427f84f70386) (w 0x10f2329c6530f2e 0x22a32fc0c908ee 0x120c25a469980ee 0xa5c2c886068deb)) (q (w 0x196e32d86a90ec6 0xa5a354c2ed12b9 0x204e084867311ce 0x12d240dc70b12f5) (w 0x432473c42b1116 0x9e4160495d9382 0xbc43bc899a92d7 0x12c4388897d0e26))))) (q (q (q (q (w 0x1efa4b7c4810be6 0x1e4208498983aa 0x10460c78085011a 0x21a4c6c3fd11cd) (w 0x19743e5408780ce 0x19743e049958fe6 0x23232ec3790386 0x93412a878500da)) (q (w 0x1e124cdc17906a6 0xbac12a87af031e 0x266c0b2892b06a6 0x258c35887710d86) (w 0x19743e1827b0636 0x1341c883e507b2 0x19760e18379132a 0x1fb2358c31912a1))) (q (q (w 0xff4257464d8c9a 0x1d8e3b187650e16 0xa52326c64d0f81 0x5b44be478592ee) (w 0x1494301497785ee 0x19360ea864c932b 0x266e29582f50c09 0x2124ddc88b095d)) (q (w 0x1b2c1aa42438486 0x272625b87110e26 0x1f424e7c2f70f55 0x1092326c64d0c5a) (w 0x5e435449df8b1e 0x260c32681c30632 0x1aa62dd85ea8c9b 0x1ef44c1c5bd0bd5)))) (q (q (q (w 0x194c27b85c30892 0x19343de49e18c9a 0x26ce18189b28c9b 0x278e02688610551) (w 0x76423489590f81 0xc1417e82030f5a 0x1fa41fe89e30606 0x16f449487d10c6e)) (q (w 0x1f924acc6530c9a 0x1c4c4d7876b1236 0x13f41fe84b70e22 0x1eb40c2846905ba) (w 0x13dc32681d1136a 0x25bc49844fd92b2 0x11a40c284fd0fd2 0x13840e889b50f5a))) (q (q (w 0x256402683910786 0x13f632689e10fc2 0x218427e85bd0551 0xaa6329804d0c9a) (w 0x1ef43e8865d0fd9 0x1936234897689fb 0x1eb4240865d8be6 0xbfc3de87e10fda)) (q (w 0x11a40c1897c8e23 0x1eb43c184810be6 0x7dc03687e10fda 0x80c183821b042e) (w 0xd1210dc2dd0e22 0x6440a8836705ae 0x11a44244711924e 0x12041fe85250be6)))))) (q (q (q (q (q (w 0x1f943f687e90f5a 0x86c388891b8fc2 0x11cc30e858109fa 0xe8c1d383e107b2) (w 0x16742dd84490722 0x170c4b285e70bda 0x12a427f84f7009a 0x15d210dc2a90ca6)) (q (w 0x86a154c60d116a 0x17ba10dc1d503a2 0x221414b44738896 0x13f64b987ec89ef) (w 0x260a2f6c3bf09b1 0x18ac3f146538896 0x13f610d84fd0fda 0x1c4624a83210c21))) (q (q (w 0x160a442c59509a5 0x2712498c589077a 0x24042ba483f907e 0x25662c984e69203) (w 0x9844d9496f8852 0x20a24b9c36b06ce 0x25de1b3836d04d6 0x183245fc445117d)) (q (w 0x4bc45e49af8a7e 0x1d543ba49c5825a 0x278e31a85e693c3 0xd024f2c5c30a26) (w 0x141a4f3c1fd03fe 0x27a62e1850f0996 0x3e6004800701f1 0x22fa4f5c55d0405)))) (q (q (q (w 0x27be2de89ed8c72 0x27c630289170e3d 0x27ce20e84990871 0xa7a4fac0f50019) (w 0x80a4fbc36d042a 0x41a4fcc2ff060e 0x6641b649fb8cea 0xe744e0810693fb)) (q (w 0x12c02682c29383 0x28060d2829e93ff 0x32501c4750979 0xa8c4d18097004e) (w 0xf8c2b24a05850a 0x15242a588bc940f 0x282e2c984ec9413 0xa92506c03f0251))) (q (q (w 0x283e060812b0042 0xdaa508c4951049 0xcd44fc4a1384c6 0x25c250ac36b06da) (w 0x9b4131820313f2 0x16342734971942a 0x1c7e3aa871e942f 0x1caa4f0c9e10e51)) (q (w 0x1274260472b8e86 0x11bc25f4a19880a 0x1f44e24a1b8932 0x2876292860480fb) (w 0x135a50fc3790a15 0x9ac50a4a21872e 0x3241614a238406 0x1d0c3904a258386))))) (q (q (q (q (w 0x4a400f81248e43 0x170c28786a8944f 0x28ae28985ee9453 0x8ec1b54a2d8c6a) (w 0xcd41368202945f 0x28c61b3836d0662 0x1d4a519c1d9057d 0x175c3038753922e)) (q (w 0x10a251ac5f3122f 0x20e43a74a379416 0x28ee2eb842b1473 0x28e42134a3d86fe) (w 0xcc41014a3f8bae 0x173419b82be9483 0x291643888229487 0x291e00f8021053d))) (q (q (w 0x29263f4853f0fcd 0x238a525c37f0fe5 0x10428348e3847a 0x293e51c85d6949b) (w 0xa82528c5ad0c3d 0xa92529c59f0b6a 0x187a52ac59f0b6a 0x19540024a57847e)) (q (w 0x29663a985d68cab 0x296e16e830f06cd 0x272a52ec2631365 0xb0a4e5c59d0b36) (w 0xcd44d94a5f83b6 0xd02530c36d06d6 0xcf44764a6385a2 0x2996100830a91db)))) (q (q (q (w 0x299e2df81bf0549 0xb0a534c245057d 0x29ae142881f0482 0x207a536c4c709d1) (w 0x29ac5314a6f8ba2 0x26fc1524a71903e 0x29ce24f885e937f 0x29d6004800701f5)) (q (w 0x29de0e1830f0579 0x1b32500c2dd1401 0x10042bc46cd8d9e 0x29ee476881e94f3) (w 0xdfc53ec4c709d9 0xa1453882a294ff 0x29ee2e68a7a94e3 0x2a0619b85cd103d))) (q (q (w 0x230a541c9850c3d 0xafa542c5bd0c72 0x1d543944a878092 0x2a2611f89848e53) (w 0xaa545c477097d 0x16c430f4a8d86de 0x2a4610c84d8951f 0x1c4233fc6cf0cfd)) (q (w 0xc844534a938be6 0x2a5e17987a8952b 0x189431085591309 0x2a6e17987b49533) (w 0x17c4157830f0c41 0x29745184a9d8b22 0x9b41b64a3194c2 0x16943124a5d8606)))))))) (q (q (q (q (q (q (q (w 0x125441146238c46 0x11602289528c4b 0x207a4a9c5bd1345 0x16f44a64a618b8e) (w 0x2a7e2e38964929b 0x110241ac0bf1069 0x39c4ea44418b56 0x26862e889a093ab)) (q (w 0x15fa1e8c49107a1 0x654511457f8b7a 0x194632880049447 0x12324c6490009) (w 0x196400e40058c9e 0x193e34981fa803b 0x8e20fdc69503f5 0x1af416742398d3a))) (q (q (w 0x196637283a0859f 0xe82349c6e70741 0x1bb41d046958dd6 0xe8637783a08d3b) (w 0x106a1ebc6f107ad 0x1bfc22a441b8de6 0x1af638c84c888ab 0x1662264c7170991)) (q (w 0x1d2c2cc46e58e92 0xf5e3b883d68b33 0x1b9200ec7650039 0x1d0c11c46e58eca) (w 0x16663aa85988473 0x19e2339c7130ce5 0x1b3c16746798d9e 0x193e3ae864e859f)))) (q (q (q (w 0x132232cc75d0cb1 0x1d7c34144c98eba 0x19263af86488d07 0x1a4a0fdc75f03f5) (w 0x1d3434246938ebe 0x1a363a6868c8d0b 0x1b5a367c74d0da1 0x1d3420d46d18e9a)) (q (w 0x1af63a686bc8837 0x1a52002c7390009 0x1c1c36946958e72 0x194638386508da7) (w 0x1a2234ec7070d39 0x1b0433b46898d82 0x1a4636086908cef 0x15fa360c9a10579))) (q (q (w 0x39c43b457f8a3a 0x1b9e44383548daf 0x1bae13f827d127d 0x1bb618c80e7055d) (w 0x754377c5d10a0d 0x1dec35d82ae8de3 0x9ec1968a110de7 0x14d418546ff81ce)) (q (w 0xa7c15284d9050e 0x146c0db85bf14aa 0x9de11e82768e0f 0x1c4e0f982150381) (w 0xa5a38bc32d10b9 0x1c6613d85d9119a 0x1ce60db82890549 0xd3a3a1c8ed119d))))) (q (q (q (q (w 0x1d2e2ed874991ea 0x149453c474d8642 0x15442c1475584aa 0xe04325475d8a2a) (w 0x1d7e213842b0832 0x1d96249848d0d39 0x1dc619083190f9d 0x229a43bc27b0dd9)) (q (w 0x221c40a48f584aa 0xa140da82a4910f 0xbb417987a69343 0x57c03e81628f4f) (w 0x221a03ec16300fe 0x85c544407f85e6 0x29e619c836a82bf 0xd9c130826b1481))) (q (q (w 0x62c4bd4a4186da 0x2a8601382a09513 0x2114269858d0c05 0xff41cf4aa38e3a) (w 0x2a9e23b8442954b 0x2aa613582610405 0x23da555c0cd0c95 0xfe41d048f788f6)) (q (w 0x11f425843f987e2 0x14f423b861c955b 0x2ac643c84b0955f 0x334141c283055d) (w 0x2ace23d84b0819b 0x19a255ac597055d 0x11845594005800a 0xcb4244861288c3)))) (q (q (q (w 0x29605286508cd3 0x2ace263853f09cd 0x20255bc3270c21 0x35c5554ab987d2) (w 0x2aee06982ae9557 0x287255ec52509a1 0x2b063f28abf8be6 0x181a17dc6bf05f5)) (q (w 0x172c31346bf8bee 0x2b1607b89f49587 0x2b1e114822d0c1d 0x2b26114822d0c25) (w 0x2a62565c0d30f81 0x18c419b83650606 0x8a411382b2959b 0x2b461048608959f))) (q (q (w 0x2d2569c2e30d7d 0xdc2764005800a 0x8b41138a6c806f 0x2b563908756816b) (w 0x2b5e1e683d309cd 0x1d6a01bc035006d 0x17740868ad98cea 0x2b7632586a295b7)) (q (w 0x13422c4c5510b11 0x2b642ef4adf898e 0x2b8e263803695c3 0x2b9629782090c09) (w 0x1812573c315069d 0xc4c1a749b19362 0x252c5724ae985c6 0x8345684ae58a5e)))))) (q (q (q (q (q (w 0x2bae2448a4495a3 0x1d62576c5d3103d 0x11dc21d4aef8dc6 0x1cdc2a64af186f2) (w 0x2bd62fd860e95e7 0x2bde2ee872b0ead 0x1cce34e87330a61 0x2b9a57cc73b0a99)) (q (w 0x7642814ae785c6 0x9b454c4afb8aaa 0x18c42e68337159a 0x2bf62d68626959b) (w 0xd3a49bc937096d 0x43257fc66f0d8e 0x20a454c4b018cea 0x20a45414b038c62))) (q (q (w 0x98e318826d04c6 0x1842136c3730735 0x19cc0864b0590c6 0x2c261bc843a960f) (w 0x25a2585c93b1085 0x2ac4411492d925a 0x2c362aa85089563 0x1224587c5f312f9)) (q (w 0x2c4e35d872e9623 0x25d623482f312e9 0x1a724c3c987069d 0x15e258ac48508f6) (w 0xf8c3134b178a4a 0xfee1fd84b69633 0x1e0a58dc4690961 0x16c41524b1d87fe)))) (q (q (q (w 0x2c860ca836c963f 0xb1608782c50969 0x2c8e22185b30a0d 0x2c96361883d055d) (w 0xd52593c5f50c05 0x2696178852b134a 0x158a550caa10545 0x107c0064b298492)) (q (w 0x16062ab85809657 0x2cb62e086290bc9 0x12c2597c3dd0ac9 0x222425b4b319112) (w 0x2d605a83529113 0x2cce1b8852d09a1 0x34c59ac319055d 0x2ce656b84b4966f))) (q (q (w 0x2cee18b81c50559 0x2aac59ec1c70561 0x2cfe47e86970ca2 0x2d061e483c509cd) (w 0x9340fa4b399672 0x2d1639a854e9687 0xafa5a3c4870969 0x128c21c4b49839a)) (q (w 0x2d360ae84b09697 0x1634313853d09d1 0x211439286070be2 0x2d3e2eb87510e9e) (w 0x182c28084fd0a05 0xbb43024b518b82 0x2d561f1839296a7 0x27c2104b5789e6))))) (q (q (q (q (w 0x171422485e88843 0x2d6e31b85ee96b3 0x2d760c483ff0969 0xaf25afc58f102d) (w 0x17cc4344b618192 0x17cc1544b638a7e 0x211450e42a98a7e 0xd0a5b3c77316cb)) (q (w 0x23fa19fc33f0402 0x17cc48043438c56 0xc0c4fb49018a4a 0x297a4fbc6331052) (w 0x14944d84b698ba2 0x17242a8826296d7 0x1274020839284c7 0x29325b6c43d087e))) (q (q (w 0x18b447f4a4d807e 0x2dbe41c842691ff 0xfc0934b718e12 0xbb45b54b738586) (w 0x2dd62c7842696d7 0x10f25b8cb710961 0x120c51f4b7781e6 0x1976244865c947f)) (q (w 0x208c2f989430ee5 0x25f25bcc46905ee 0xff445d4b7b8b1e 0x2df6033812a9177) (w 0x2dfe07988f9087d 0x158a5c0c6290bdd 0x239a279c3e309e6 0x2e0e1fe848306fe)))) (q (q (q (w 0x10fc21e83e10725 0x139a5c2c5c5083e 0x12da5c3c54106fa 0xd9a4dbc577136e) (w 0x2e2e52e8b899052 0x2e36092803d0255 0x2e3e4be858f16e1 0x23a5c8c96d0c11)) (q (w 0x122445d4b9380ee 0x205a5cbc16d172b 0x1c940e18b999416 0x3243a782bd1072) (w 0x291451e85d7061e 0x6f426c4b9b86fe 0x86c2814b9d8a6a 0x5e437a4b9f8a02))) (q (q (w 0x2e863a785d68deb 0x2e8e31485190bcd 0x2982534c24914d1 0x2a1e14285c7150e) (w 0x226c384858f16dd 0xf9c2b14b6f896a 0x188421982c0974b 0x12c25d4c337174f)) (q (w 0x132c5cf4bab92aa 0x179a5d6c5c30a1e 0x18325d7c5c30a1e 0x36432a4bb18a8a) (w 0xf441eb4bb3819e 0x20e42a2837b07a3 0x113c2f743d790c6 0x2ede44184e6976b))))))) (q (q (q (q (q (q (w 0x2aa41b64bb98856 0x131c55e4bbb832a 0x2ef644184ec957b 0x26bc45ac8b50ae5) (w 0x29a44c24bbf8a7e 0x2f0647686230c42 0x180a5e1c62d0c41 0x1d4e2f985d70ea6)) (q (w 0x25be41c872512dd 0x299a5e2c9e10c1d 0x131c2694bc78186 0x11e420b8b709793) (w 0x211c3044bcb88be 0x1194294897b108f 0xbc45688354979b 0x17cc438860e95a3))) (q (q (w 0x2f4606d8428979f 0xdb41b382d711c5 0x2f5641e874e97a7 0x9ec5ebc2af0bb6) (w 0x2f6e13d829697b3 0x12da5eec06b125d 0x19d40844bdf82fe 0x2f8e056810897c3)) (q (w 0x183a5f2c18b0211 0x5dc4cb49919322 0x120c0b68b7097cf 0x176456a84d097d3) (w 0x2fae0db829e95ab 0x2fb62e485510c39 0x176a5f7c75b0bb5 0x12843114aef95de)))) (q (q (q (w 0x16fc39c44a18aae 0x2f4e5e9829e8e73 0x10fa203c4070981 0x2aea5f8c43d07c2) (w 0x18b45da4bf384f6 0x2a862de8aa097eb 0xbb4592cb25069d 0x2fe60b984b097ef)) (q (w 0x2e8a5fdc5bd0545 0x18e42f74ba38b76 0x144c2f24bfd8896 0xcb45f94bff8b86) (w 0x2142601c6bb1803 0x12c21e4c058636 0x116409c4c078872 0xc640bc835288b3))) (q (q (w 0x111431a85e49813 0x20b42b94c0b8b8a 0x303628c85ee905b 0x1882607c05d0219) (w 0x1704594c61d1652 0x304e24088a29823 0x7d260ac5f3135d 0x6244cb4c1780ca)) (q (w 0x1dbe3b7874e932f 0x16445eb4c198bb6 0x307617b82969837 0x307e2d285af180d) (w 0x3072610c27b0dc9 0xcb45224c1d84f6 0x309629f8bce9847 0x5c41a74c27865a))))) (q (q (q (q (w 0x1bb2615c3191853 0x30b62ed875b0d76 0x22862f988711141 0x17743ad80d317c1) (w 0xa2420f80a097c3 0x1b9a617c0ed0172 0x132c26e4c318302 0x30d60be89b89867)) (q (w 0x188a61bc31b0699 0x263a61cc3db07ba 0xc6c157498f85e2 0x88c29c4c3b84f6) (w 0x30fe20e8c06987b 0x17ba620c5170bd5 0x21ec3094c438a3e 0x1e603c808e988b))) (q (q (w 0x7ba623c27b10d5 0x11dc25a4c498386 0x31360c2834e9897 0x542627c3930871) (w 0x2cd20a8c191017e 0x107421e4b358192 0x314e176834e98a3 0x1aa262ac1d503e5)) (q (w 0x3bc5b94c578b8e 0x3166119854e96e7 0xb0a62dc3370579 0x1045bf4c5d83aa) (w 0x1c4262fc5d3007e 0x17cc2eb874f10c6 0xa142df82a498c3 0x10142c04c63836e)))) (q (q (q (w 0xac22c0c62f0746 0xe3c5954c6590b2 0x2cae2e7843b087a 0x24ac49084ad1279) (w 0x1592495c31b0be6 0xa1c150493d847e 0x96c4564c67836e 0x74412f81f4915b)) (q (w 0x31ae2e882be98d3 0xe82636c5c90a01 0x24ca637c3b708a6 0x172428449338ba2) (w 0xcac45e4c718aa2 0x8cc0e44c73864a 0x1bc263ac4e709da 0x149456a4c778996))) (q (q (w 0xe7408184b495ab 0x31e60b38be28207 0x181400b865518dd 0x31ee14a8607052e) (w 0x2d2a375c6eb052d 0x24725a5c5cb083a 0x12d248ec5f305ee 0x49263ec3ff02ee)) (q (w 0x111c21d4c7f889a 0x144463b4c8181e6 0x320e108860898ef 0x321612583e90ac5) (w 0x239417a8c830529 0xe42144c83908a 0x1d3c35d88390562 0x1532643c0e90eb6)))))) (q (q (q (q (q (w 0x21c44154c898e6a 0x12541908a4f084e 0x2b865708108949f 0xdfc53f88830855) (w 0x11a4179897c9107 0x32360ea82be9917 0x299a647c3790855 0x2bfc0844c918182)) (q (w 0x324e1fe893695ff 0xd0a64ac3351691 0x3dc4604c978896 0xbcc0b5874a9933) (w 0x176c56c810e9937 0x6d400f81f295b3 0x23ae19a88ea993b 0xd3a527c0d5149d))) (q (q (w 0x218c4154c9f82d6 0x225e44b84269943 0x110a62fcc5f0251 0xe6227cc5b909f2) (w 0x16f45ac4ca3876a 0x14f423b8622994b 0x32a631485e6994f 0x11141a14cab8a3e)) (q (w 0x2a9e1bc8aa6995b 0x179a657c19f06d5 0x1832658c5c10c56 0x2592659c5f30902) (w 0x11a425b4cb58c5a 0x2c360e88b0c996f 0x319e2df82fd18cd 0x284a65cc17b021d)))) (q (q (q (w 0x2e2c52e89b31052 0x297619b89069427 0x2e2e28183e30721 0x32ee07780650241) (w 0x32f63a0853d0ae5 0x7da65fcb8b0de1 0x12d2660c06b0362 0x15445a84cc382e6)) (q (w 0x331e14582be998b 0x130a664c89d0529 0xc841a743db87b6 0x179c2cf8b509997) (w 0x333631485130aa2 0x17ba662c5131989 0x1ac0954ccf888a 0x67420784c099a3))) (q (q (w 0x32d62e08cb499a7 0x2e7a666c5c91999 0x17045e14b9f8b86 0x32662e98c989787) (w 0x542634c51518d1 0x14545864151860a 0x2dfe2e98b7e961b 0x25d25c2c00b1709)) (q (w 0x18c45094975830a 0x2b961038ae49427 0xf5a4d2c2531349 0x17345e043d78922) (w 0x13e62e784f89783 0x14225b7c48116dd 0x2e8a282c5050b4e 0xfbc1eb45098b82))))) (q (q (q (q (w 0x29605580a487af 0x179a055c1a90531 0x20e46324ba38b8e 0x33c2144c65907a) (w 0x335e1bf8cd58832 0xab266cc51f1745 0x13a266dc2cb059a 0x253e1168229129e)) (q (w 0x33761fe85251721 0x131c66fc37f09cd 0x338e06d810a99c3 0x334e24f844719a5) (w 0x109a672c02f0391 0x74c0f94ce7819e 0x2a8c3854ce980ca 0x32675c52512f6))) (q (q (w 0x2f5a676c0f101da 0x1c0634bd781a6 0xdfc214400b8016 0xdc429384d0818f) (w 0x2c4c15845278b26 0x3045be4cef94fe 0x3b405c812496fb 0x33ce064888299e3)) (q (w 0x11a41ff81831111 0x33d612281ec8307 0x22ea4ecc48913b1 0x15742824cf78906) (w 0xff41ff878a99f3 0x10aa67dc8890f17 0x1254611488b9116 0x252e4a58a1c99fb)))) (q (q (q (w 0x33fe0b681770efd 0x27ae2e489eb0a15 0x34062d1859b18b9 0x24ae13d82ed1255) (w 0x15da1edc3db097d 0x2ec2681c2270466 0x7545214bb18b1e 0x341e43d89ae9a0b)) (q (w 0x3426024804d0875 0x342e01e80410875 0x343606a8495112d 0x343e06a848d084d) (w 0x344624584911179 0x344e3b686cd0699 0x35468ac1710219 0x12d41d784b09a2f))) (q (q (w 0x346e1f688bc9a33 0x7d268ec3211851 0x1f2268fc06503a6 0x348645c85eb0b86) (w 0x348e45e837109a1 0x34963f084490f2d 0x349e328868f0395 0x34a619084891045)) (q (w 0x340668085171171 0x213c1614d2b81e6 0x75428885029a5b 0x159c2c24d2f8996) (w 0x1dec366834e8acf 0x34a60bc83211a52 0x34c610f82150b09 0x63c699c06d0251))))))))) (q (q (q (q (q (q (q (q (w 0x179c2e087ce9a6b 0x1a340e44d379746 0xff42bb41c98d2e 0x34ee28e8c569a73) (w 0x2c6a69ec6550741 0x27e44fe4b1b830a 0x174c07a843c93fb 0x840f74d3f883e)) (q (w 0x2b43d64d4183ea 0x67c22384c29a87 0x351e4d385049a8b 0x342e0788d0b0245) (w 0x352632c870108d9 0xa5414b80171099 0x2aa403a8084909b 0x8641b44d4b80ce))) (q (q (w 0xf1c2b94d4d8446 0x1d3c43185450c1a 0x141a6a7c7570e82 0x35462e781d7071e) (w 0x354e23f84790dd1 0x257a6aac22d0a99 0xaf41608d57839a 0x355c3a14d598b8e)) (q (w 0x23b43134d57857a 0xabc45588149ab7 0x174462e48ab8632 0x9ec06d82ae98bb) (w 0x125406a84269abb 0x358617288bc9abf 0xe426b1c5d11a5d 0x1aec42e4d658082)))) (q (q (q (w 0x140a6b3c5d90eb6 0x3cc1614d698a1a 0x4a404b812a9ad7 0x35be2f988509adb) (w 0x24026b8c0a315c1 0x123c50449018a7e 0x13ba6b9c60f1046 0x14ac45e4d759612)) (q (w 0x18b42e0861e9aef 0x35ee07681249af3 0x187a6bec37f0731 0x36c2154d7f8b92) (w 0xac42cb8bd09b03 0x361605e81209b07 0xe426c3c0e1084d 0x1245064d8981de))) (q (q (w 0x362e0798128941b 0x1aec06d8ab517a1 0x2ad63a788390eb6 0xd4a6c6c2ed0699) (w 0x10f26c7c32102e2 0xa1415f48f991f2 0x364e00b81aa9b23 0x3656107821309a5)) (q (w 0xd326cbc0f30579 0x168c15f48939126 0x366e17888bc9b33 0x28da5ccc37f1731) (w 0xd4a51bc38701d2 0xbb43734d9d8316 0x2d861878b609b3f 0x2e6641c87251731))))) (q (q (q (q (w 0x1ac26d0c5431179 0x35726d1c6c3107a 0x17cc30249139226 0x21a61fe88689b4b) (w 0x369e0d285251791 0xff41bf81030855 0x36a61768d288207 0xa5c15780931099)) (q (w 0x263c50e81c704f6 0x1aec2f982ed12c6 0x1dcc422877b0d5e 0x1a3a4b1c31b1ade) (w 0x36ae63a868f8ca2 0x2efa6d6c45f1411 0x337a6d7c52507fa 0x1ca46d8c8170b26))) (q (q (w 0x120465987750df2 0x12240b98d069b67 0x17cc5b3860e9a0f 0x12042574b678a7e) (w 0x21426dbc3fd1b6b 0x1ddc50e85750692 0x1c9439588450e7a 0x17cc29f85250e4e)) (q (w 0x36e619086128693 0x1bca6ddc96f0cd5 0x228c42b86f390b2 0x26ba6dec31b01b6) (w 0xd2455948d391a6 0x37061fb85789b7f 0x1dd42c9872919bd 0xdfc29f89af11a6)))) (q (q (q (w 0x186030812891a7 0xe4a689cd131439 0x2bbc1ce4047808e 0x2cfe0538b3e95df) (w 0x2e6a6c0c4811b01 0x29c69e4b9b8902 0x371613e82949b87 0x183624285490c19)) (q (w 0x6aa6e3c2ed1a39 0x122c2124dc98d0e 0x2b726e5c37f082e 0x2b7612c805b00ae) (w 0x192a6e6c31515e9 0x114c3014dcf8832 0x117c1fc4dd18bea 0x18126e9c4b1096a))) (q (q (w 0x22f26eac5f705ca 0x94c1a64dd78412 0x15ca6edc2f11bb3 0x314a6eec577041a) (w 0x5cc45d4c538316 0x378612788bc9bbf 0x36c018802f1b05 0x37960fd868a9bc7)) (q (w 0xd3a6f3c1cb0502 0xebc2b94de9861e 0x1d4442285290c06 0x72a6f5c7570e82) (w 0x285c4284de59bca 0x17740c0874890a3 0x161e20785868e93 0x13a250bc27b1859)))))) (q (q (q (q (q (w 0x14fc4d78c2d8b1a 0x37be1e488bc9bdb 0x120c07388590dd9 0xfee23283fa9be3) (w 0x1aec6f8c8391be1 0x37ce2ef875b0e9e 0x28da6fac0e718c9 0x8dc2744a37838e)) (q (w 0x8c1bb4df7845e 0x37ee10985789bf3 0x10a247ac18711e9 0x37f65d98655070e) (w 0x18126ffc52f0c09 0xc6c3074e018bee 0xba40d3829a9c07 0x37fe1788dfe9c0b))) (q (q (w 0x2372703c2e31c01 0x141a53bcded14ee 0xcd41014ded83b6 0x382e1608e098662) (w 0x15ca706c28511f5 0x2ada707c3c5079e 0xb946e245fb8bf6 0xc4c18e8696956f)) (q (w 0xe841da85789b8b 0x3942144e1187f2 0x385607084289c27 0x35a270bc5511afd) (w 0x35a62e484cb0aa2 0x38662e683370c41 0xa0a709c3811c25 0x27dc1b340e181c2)))) (q (q (q (w 0x5041a74283833e 0x18ec51841418286 0x27de18b88fc8287 0x28065518a010c11) (w 0x22f217dc64f05f5 0x15644d94aa38646 0x1d444228a009c37 0xd92500c5250bae)) (q (w 0xc0c4144e1b9c36 0x387e1b5836d1c3b 0x96c13289b31711 0x9944144b899c3e) (w 0x136270fc36706da 0x388628d81b30a6a 0x2a6202ac0550739 0xdaa54cc5cd11da))) (q (q (w 0x15ca711c829115a 0xcc445643b5876a 0x31d2712c36d06ce 0x1cc0154e27806e) (w 0x38a617686088057 0x30ca715c5910529 0xba447e4e2d8a22 0x38ac3034e2f85be)) (q (w 0x38ce1c084289c63 0x38ca71ac53d0c45 0x1b40954e3381d2 0x38e6226812a9c6f) (w 0x38b62df81b71c59 0x226271dc6331711 0x226619e88ed136a 0x388a47dc1d311f5))))) (q (q (q (q (w 0x18cc70f82ff060e 0x14e029810c85ff 0x80a46ac0ef11a9 0x31e2711c25f04d2) (w 0x66417f4e3d81aa 0x16fc0db89a285ff 0x1a2c2638c749c7f 0x39061f1861c98eb)) (q (w 0x1e3a6abc8ed1aad 0xa1447d4e438cae 0x22ce12688b291f7 0x391617481a70529) (w 0xdaa723c28d18b9 0x3926319833704ca 0x229a725c28518b9 0x1bc2726c317049e))) (q (q (w 0x394662e8e4f8b6a 0x394e13d82ed052d 0x31aa0e5c22f0395 0x1440f64e5583aa) (w 0x73c03281ec9caf 0x396e2a3860e9cb3 0x34ba619c1b71865 0x34be2e88c77140e)) (q (w 0xd3272ec2110529 0x25c26aac60f1aaa 0x151c2ba4e5f8c76 0x394628a8e509cc3) (w 0xe62346c68d0dd1 0x96c4fc43af875e 0x4aa712ce25142a 0x2e2c2834e6383d6)))) (q (q (q (w 0x27fc2834b8b8a2e 0x7b410b88ec9ccb 0x1bd2733c5cd057e 0x2e643844e6987fa) (w 0x26fc7058a709cd7 0x18e47124e6d850a 0x84c17d4e6f8332 0x26ca739c2371ce3)) (q (w 0x18d466c4e75992a 0x35bc4f084ee9cef 0x3bc06249e18a7e 0x2d2273cc097000e) (w 0x2fec4df89b31c12 0x39ee2de85c7050a 0x350273ac2851ce9 0x7d273ec51f04be))) (q (q (w 0xf8c10182691aca 0x213c3788249140e 0xa2c2da82bd0a2e 0x259a73fc5c70586) (w 0x219c50e4e818a2e 0x3a0e2aa850290cf 0x188a5decbbd17a1 0x386e31882711c36)) (q (w 0x17ba742c19506c5 0x3a2628f8e878c6a 0x3a2e28b855d16a1 0x3a363b088631add) (w 0xa7a747c9ab09b1 0x1d12748c0bf136a 0x3a561a88e938d9a 0x36ca4f1c51f13c5))))))) (q (q (q (q (q (q (w 0x2b1c7304e978a7e 0x3a6e28b8d209d33 0x1362620c5c31881 0x30cc740857f135a) (w 0x6dc28e85bd0996 0x136401489aa8aff 0x16ac152802989ba 0x164430749ab8b4e)) (q (w 0xa1c0d78202935b 0x26d4619c2a3053e 0x150c0e284e89d3b 0x35de2948d769d3f) (w 0x8545c580070381 0x167c2cd81f303ea 0x11bc23883a8842b 0x1c4e38981f488df))) (q (q (w 0x183a749ce9306a5 0xbc6934ea18466 0x3a962258e889d47 0x2592712c1991c49) (w 0x3a9e28e81b71356 0x3a9a754c47717d9 0x17046554ea78b7a 0xc1c2ac89929957)) (q (w 0x388c6a04eab93f2 0x3abe0b881089d5b 0x1412730c24f1cc1 0x75473f4eb18a7a) (w 0x2ace1bf8ab29d67 0xe4275ac56d16a5 0x2a440f84eb78ab6 0x7545c54a918366)))) (q (q (q (w 0x3aee24a88d29d73 0x317415e8617109d 0x2f145364ebd83aa 0x3afe4ff800c978b) (w 0x772760c5171d79 0x70c1584ec38476 0x120c73586f49d8b 0x3b1e2f98eba9cd7)) (q (w 0x3aee2f98ebb0ff1 0x205a764c51d0d51 0x2eda4ddc3fd1376 0x234c1bf88170b1a) (w 0x22b41ad8cc6976f 0x3b2e3258dc4998f 0x2e8a75cc5c71d71 0x17ba766c51d0b76))) (q (q (w 0x293410a4ecf8a2e 0x167c2e381d51d72 0x3b3428b8e81042b 0x3b4e28e89989da3) (w 0x387a76ac2491325 0x27e41b64ed793f2 0x64476b4ed98322 0xce412d836a9daf)) (q (w 0x7345d24ed79dae 0x16745218e191396 0x2e945e149cb8b46 0x99412d88291af2) (w 0x3b560fe8ed4974b 0x2e2a76dcd410381 0x64476b4b8b8b86 0xe1c1c28d3c9daf))))) (q (q (q (q (w 0x3b7e0e3893e9dbb 0xe6a758c3791d61 0x9741014ee18026 0xc444fb4ee384ce) (w 0x3b9638486f493ef 0x2eda773c6bb1875 0x3547574bb78a7e 0x3ba622788c29d5f)) (q (w 0x14040e183791315 0x25c1614eeb8a06 0x3bbe12282bc9ddb 0x31aa778c2450ac5) (w 0x22b40fa4ef38516 0x3bde2ae85029deb 0x3bda77cc03d00dd 0x3bde2e48203134e))) (q (q (w 0x3ac2696c5d11a59 0xfcc25a4eb18386 0x3bee1278e2e87e7 0xa5a6d0c5411b41) (w 0x224e13d831b1126 0x334a648c2851921 0x174457d4cd38c5e 0x343e20b8d0e95f7)) (q (w 0x2c8a6adc5cd1ab5 0x174c47c4b238b9e 0x397e0cc8e5e91f3 0x2f9a52ec63114b9) (w 0x5e45b74be78912 0xa0e319828296df 0x2e924d5c59b1355 0x7144a74ba584e2)))) (q (q (q (w 0x85628b8214929f 0x1f2755c6311d55 0x66c6a5407d82d2 0x8562dd82149a97) (w 0xb1a545c1651515 0x13b2163c5a50b62 0x5f40844efd9626 0x3c0648a866a9dff)) (q (w 0x36c5de85951315 0x94c127869a977b 0x157e2af83909e07 0x15546348d651a8d) (w 0xa2c77b4d658402 0x7544768c6b0b6a 0x34be1248d2e9def 0xb4e75780d505a5))) (q (q (w 0x1baa417c82f0211 0x3816702829b0352 0xd4a4b5c30f12d5 0x15e277dc34f1df6) (w 0x2e8a782c211040e 0x3b0473f4f078a2e 0x12c3784e7f83aa 0x70275cc5171d72)) (q (w 0x87e0f78d41043e 0x32fa784c23d0405 0x19aa65fc1d50ba2 0x125475782d31942) (w 0x6c462a42d38642 0x34be6978d629943 0xb8617082ef11f9 0x122c20b85f908a9)))))) (q (q (q (q (q (w 0x2ac1b988d685df 0x149c37444558352 0x17e6213875f082e 0x235e388849516e9) (w 0x31aa5bac27d052d 0x14f4187850b0b6a 0x10ac44b882b06f2 0x174441c8863084e)) (q (w 0x14f450f84248a17 0x379250fc6131056 0x8bc6f1820f0596 0x35741588ce317b6) (w 0x1aec33a86af1072 0x22c42ed875b0e9e 0x225a671c0db04f6 0x31966c08c651d62))) (q (q (w 0xba414d820706a9 0x20e44318c649b03 0x244a632c48101b6 0x10aa757c31902e2) (w 0x3ac607482b10072 0x225c3af83cf15e5 0x157c2834af38856 0x3c2e1d6839a8abf)) (q (w 0x225c21382371055 0x39fc5d1489795e6 0x218c44b4af38a2e 0x61c60748979072) (w 0x3c3613d8b369cff 0x3b12787c22f1a4d 0xe942534ec584f6 0x100402a43a58746)))) (q (q (q (w 0x129e20b842680ab 0x199c0594f118916 0x3943af40b38c8a 0x10646c346678c96) (w 0x391e0758e469b0f 0x2be213bc9e704ed 0x26f45ed4af98d36 0x2b44094f138212)) (q (w 0x204e13d80db02fe 0x3c565cc8a250855 0x217251dc0e71475 0x3c5e19680e71302) (w 0x9ec07389810dd9 0x35c60b98d709303 0x37c278cc1af0541 0x7fc1a24df1907a))) (q (q (w 0x70c6794f1b83fa 0xe72679c2bf0582 0x164c77e495d92ba 0x2ef42cb898b0562) (w 0x2ef624d8bec9317 0x1c942158a2514fd 0x3c4a512c37f1072 0x5ec6074efd81b6)) (q (w 0x3c5e24a8f169e3b 0x262a78fc281127d 0x105c69e498b81b6 0x3c860638cd7170e) (w 0x2ad44b7830f1c69 0x357271ac0db0e9e 0x165c06344f789ee 0x3c960738f238dda))))) (q (q (q (q (w 0x3c9e29e84771771 0x10aa794c27303e9 0x38d441c8f2b88ee 0x16e271ac0db0e9e) (w 0xc3c65344218842 0x1ed40bf879e994f 0xfd423384b69e5b 0x215c379890888cf)) (q (w 0x2ce2379c32d01ce 0xc3c4aa4857898e 0x12c2484c3650962 0x2eda4aac47702da) (w 0x199a469c8d30b1e 0x21ba333c75f01be 0x10aa5dbc541070a 0x205c1bf85931c4e))) (q (q (w 0x3cc60b2836a9e5f 0x184a22ac0b108a9 0xdec2fc4f33865e 0xc5c1888de49e6b) (w 0x2d1279bcbd90562 0x338453f86930466 0xe6400a8374968b 0x106470a4f39873a)) (q (w 0x5402f86650c92 0xdfc51b8399073a 0x199606d8be280bf 0x2f8e05780a70ca9) (w 0x385677a83311de5 0x20e4388849516bd 0x2ecc36a471190c6 0x29605282e08dab)))) (q (q (q (w 0x1bca5afc4951479 0x2b457046f3892a 0x327e1758c9e9767 0x20e43ad86bb1e49) (w 0x28f2779c5d70e9e 0x1a3c7134f2588ee 0x9b602d826c8d1f 0x36aa673c41919cd)) (q (w 0x164c6d5c37f19ae 0x20e406d8f229e77 0x15c02d8f3a9e47 0x3cee06a8d17018e) (w 0x35479ec1670219 0x3cd679a842a9e7f 0x27027a0cb050e9d 0x17446c84f438802))) (q (q (w 0x24c0594d9183aa 0x1f6446987da9e8b 0x1c946d54f478902 0x16c3848dab9072) (w 0x24e425a8f4980ae 0xff47a5c48306fe 0x289418789229e9b 0x6343bf4f4f99e6)) (q (w 0x16400e4f51830a 0x6a41b980b100e2 0x1661f18562803b 0xb1c221824509fe) (w 0x173431086230b5e 0x97412181ec80e3 0x63c03981b51d22 0x14dc101424380da)))))))) (q (q (q (q (q (q (q (w 0x17f42ff8afb0a02 0x15441318d7f0b5a 0xa7a12ec3370c62 0xa140ea81b51cce) (w 0x3b0446f8d36858f 0x22e229bc1d50a2e 0x232e2e984491196 0x34de46885a311fd)) (q (w 0x187421c8c0716ad 0xd0c2f7859d0b42 0x174c222849f0c56 0xc3c23b861296af) (w 0x2db2309c2bd11f2 0x1b3468e4b6d883e 0x35fe5a982ed0eda 0x230a760c5a10871))) (q (q (w 0x21c444a4f538b7a 0x3d5e0648e6c9eab 0x1ba408380af0c95 0x12d41e580330106) (w 0xce0b1883319ce 0x19d433f86f91122 0x1dec3ba87790f06 0x1eb43088bcb1446)) (q (w 0x5cc32e85f31096 0xcc44ec87ed01aa 0xb041878337066a 0x1e0a041c7e10b8e) (w 0x22444258bcb0066 0x288c33a867f0df2 0x1dec3ba877902e6 0xcc45bc86110f5a)))) (q (q (q (w 0x17cc240830f066a 0x11a417b897c8067 0x1ba423180b28663 0x3ad430743cb8c96) (w 0x1a9c35788630eda 0x17cc13d82971126 0x2d041e388809097 0x3a9448e87e29103)) (q (w 0x1d841a882550fd2 0xd4617581810d86 0x1fa2449ccdd0fc9 0x1fb449486290eaa) (w 0x1cac39e87770c4a 0x315c3f28a7f0e4a 0x70c0f2830f0bde 0x1f9c16182c10fc2))) (q (q (w 0x391c14680eb170a 0x1b4032800d0f06 0x2e02312c5c700d6 0x11a466e47778a3e) (w 0x29fc45b87549447 0x2d5c0ce87e10f06 0x16ec3f28a230fc6 0x224a45bc1650fce)) (q (w 0x22e43f1851d08d2 0x1eb43d388b7192e 0x70c0e9892710c2 0x4a40b285c70586) (w 0x34dc3e88625024e 0x1e9e68087770fd2 0x3a52449c1851445 0x235412a8755061e))))) (q (q (q (q (w 0x49c69a89270f06 0x1d0470785f8916f 0x1c3c473871d1072 0x120c007870b0e12) (w 0x3bc075800d0dea 0x17e61fe85250192 0x163c29b88170fcd 0x20e456086050fda)) (q (w 0x12d43858709108a 0x171c3f285250556 0x1f8c2fc848307fa 0x1f9407e8d250896) (w 0x64c2fc87e29683 0x3bc3f089270256 0x2d0431288b701e6 0x69c6d045f98fca))) (q (q (w 0x1c743958bc919c2 0x17d421486f70df6 0x14943028e010b1e 0x2abc4b748b786fe) (w 0x22da5a0c37f144a 0x22de3b0871b1666 0x8543f384c71682 0x16742d185bd0f7a)) (q (w 0x171c3f08c970c56 0x2a4c4328ac09683 0x10dc4ff839098af 0x140c28382c30aa6) (w 0xcac0e28bc48aa7 0x28be1208a2e978b 0x2eca673cc070725 0x1e5c3f087ad01aa)))) (q (q (q (w 0x34062cd8d989767 0x1e0a69ac49b1c31 0x1c7456f4d9980ba 0x3a5602e8ad89c1f) (w 0x254275ac32f1cb5 0xf641d44f5997aa 0x101e24e84069eb7 0x204a760c59b1d81)) (q (w 0xe2c636481385ee 0xbdc6234f5d8ab6 0x14ac292884c988f 0x43400881089ebf) (w 0x71c1c3898a9ec3 0x2b445698696870f 0x3d960d0808c9ec7 0x2b3a7b3c45f0741))) (q (q (w 0x2f5645385db17aa 0x434140802f127d 0x2f5415782b31ec2 0x1d6c35d80cd0cea) (w 0x16dc21c4bd58bb6 0x17cc6894f698b56 0x18d47a94d138636 0x236c1514f6b8896)) (q (w 0x1f941a48ab29edb 0x171c32987e70a3a 0x1fa42de8c970fda 0x112c54287d11ed6) (w 0xb741798f6c9567 0x145c3294f6b8522 0x2832559cab30b8e 0xb0c4308d090972)))))) (q (q (q (q (q (w 0x2acc3f080f314e2 0x112c64b8a851ea6 0x12e62de82850b8e 0x3cc16181d310c1) (w 0x39b2506c5c7050a 0x298450689bf11da 0xa142e387e101e6 0x78415f4a0d8b7a)) (q (w 0x171c4df898311da 0x2a1614285bd054a 0x39b407581b50019 0xa141528b73150a) (w 0x2302542c5c70b7a 0x2a1405f88611cf2 0x3c52460c2850b8e 0x26fa542c83906fe))) (q (q (w 0xafc16188ed022a 0x7543f34ab3850a 0xff425a8709150a 0x18a449487e902f2) (w 0x39e6241860b0b8e 0x21844df88ed1505 0xa140ed81d909ea 0x1f4441a87ac89eb)) (q (w 0x1c2425786f508d2 0x120c14283fd150a 0x20d428f87e8906b 0x39e45d184f50fce) (w 0x16f414285c71566 0x230450684b90fc6 0x46408e8e6c89eb 0x28c631b8a30906b)))) (q (q (q (w 0x1be446d8f570855 0x2a4c38487751636 0xdfc24082910e22 0x12e43f18a310fa2) (w 0x13d441a87ed141a 0x1f9c2e385bd1182 0x1fb43f38e970fd2 0x13d450684b90fc6)) (q (w 0x3ac007800c8e23 0x1ba4736866701de 0x12c458d845f11b6 0xfb41fa86f91122) (w 0x2a4c44d87750ef2 0x28c43e885f302f2 0x12e43f184810522 0x13d441a8a0d0fda))) (q (q (w 0x199e2e385bd1182 0x1f447048a331365 0x2fec73680c916de 0x1fb45068285137e) (w 0x171c2de871109ea 0x1f8c33387e907fa 0x297c43044b98972 0x230438884b9022a)) (q (w 0x1b0a25cc5c7050a 0x143c26e44f5960a 0x31042248af28ccf 0x3152388cc5d0b46) (w 0x3401388358a2e 0x1c4407780eb0226 0x2d4430b8c8c8227 0x17ac2f7859f0b46))))) (q (q (q (q (w 0x226e3f685c70a2e 0x3bc08d8ca10019 0x8545798e471dee 0x11243f684b90a2e) (w 0x27e43d6489b9136 0x12e46d487bc9183 0x9462a4a0d9136 0x105c3744a3182a6)) (q (w 0x20e41eb84270ebe 0x36dc42487090a52 0x213a1ebc3fd0be6 0x76415f85b50abe) (w 0x1174518835913f2 0x46c32e87ad07ae 0x171c45c85e70232 0x27643f080c90226))) (q (q (w 0x3c44d860b01e6 0x1f4407780eb001a 0x12e43de8517141a 0x29a450386f08227) (w 0x44c2cf85a3173e 0x15a428b860b0b8e 0x92469641139136 0xf5e0fe81d90d82)) (q (w 0x226c30584231d65 0x86c46f455f8226 0x1f8469288cb0bd6 0x3f42e381130abe) (w 0x34ac3f041138a2e 0x28a43e882ed18ae 0x44c3f1844b17fa 0x145c44d84b90f7a)))) (q (q (q (w 0x86e2258a2c8227 0x2d6c2afcda90fa1 0x226c25c87bd0a2e 0x44c3f4821b0fc6) (w 0x1d7e31b89708d83 0x46432e87ad0abe 0x86c3f186c10e22 0x1ef444d81130fd2)) (q (w 0x1de454941138972 0x86e241842b0dfa 0x2ccc5e58b391689 0x1fb428487e5098e) (w 0x1c7439587090436 0x10ac37b86fb1072 0x1f8c1bf848302f2 0x1f8406485690896))) (q (q (w 0x86e08987e701e6 0x1eb40758bdd0019 0x1fb2360c21b01de 0x64c3f18d290eee) (w 0x1eb410d82ed0d82 0x2c6a10dc4b90f7a 0x1f8c1bf84831116 0x44c3f387770896)) (q (w 0x86c07987e10192 0x1dec3668c9e8d83 0x1b043f683211526 0x1f8425c87bd0436) (w 0x6443af421b81e6 0x3a9432687e28d83 0x12e43de84950be6 0x1b043d680f30fc2))))))) (q (q (q (q (q (q (w 0x33ca37dc21b0fa2 0x23bc46184830b46 0xcdc3f28a5d0232 0x171c37d87ed0a12) (w 0x3cc3f081130fce 0x86e10d87d10c6e 0xa341348cc10019 0x171c46a82c11ab2)) (q (w 0x3237dc51f0436 0x388c68f87119a82 0xade146828b056e 0x34c410e8ab90111) (w 0xffc3c1806d03ee 0x6cc3f2408987d6 0x1c240288a2503ee 0x1f9c1bf84b51272))) (q (q (w 0x73404484830226 0x1bec15b82c303a6 0x22628f85c70436 0xade6ab8d290fd9) (w 0xadc0bc82690111 0x86c25c87bd05da 0x1eb432e87ec8113 0x2243e886c1066e)) (q (w 0x1f8c25c87bd0df6 0x157c3f640899d4a 0x349428f877716b6 0x3f475287e30112) (w 0x1e9a044c4b90f7a 0xade45c821b8b46 0x1f942fc88930f59 0x34a43f682b70a3a)))) (q (q (q (w 0x1fa425c87bd05da 0x189409481650112 0x247443289ae856f 0x34dc3f685f30912) (w 0x1ef415b87d11192 0x1fa408987e70972 0xd4215bc6250112 0x2924190860f10c6)) (q (w 0x44c25c87bd0be6 0x86c64b43518112 0x1eb43c183510fda 0x1f8c4778193033a) (w 0x86e3128129056e 0xade2fb85f51aed 0x54324868b1e5d 0x1b7c01780df1afa))) (q (q (w 0x24e447388390e4a 0x5e473587090e1a 0xdfc15586f50906 0x44c3f38d2507fa) (w 0x1f8c07e80890fd2 0x3bc206fc21b0896 0x16c45e18d7907ce 0x1f4419b88d1057a)) (q (w 0x1f8c74b87ed01be 0x3f410d844b1a4a 0x2243f481130fce 0x1f944948ecc81bf) (w 0x44c3f388831d2e 0x70c06480890fd2 0x37c07987e10906 0x2ff40f1836a8437))))) (q (q (q (q (w 0x86c3f188ef0c72 0x86e3e880df0576 0x18940d8c1b103d9 0x149424a82a9049a) (w 0x290c3f28e090fda 0x230c2d185bb1a02 0x2243f4844b0c72 0x1f8407580ef001a)) (q (w 0x44c3f380df01e6 0x2aa21a8c21b0fa2 0x290c3c1836b0516 0x239c3f68177066e) (w 0x4641bf83fd1d2e 0x3cc3f084830192 0x9340c88a148abf 0x14945bc82a90f5a))) (q (q (w 0x290c3f2830f0fda 0x230c2d185bb1a02 0x2243f484b90f7a 0x86c3e881130fce) (w 0x1f841a887e30906 0x1f9c2af80df01e6 0x37c04487e90226 0xd443f1821b0fa2)) (q (w 0xaa674b89288437 0x1f9c1a887e30436 0x1f8404487e90226 0x263210dc0df01e6) (w 0x10644be84651dba 0x2f2c241800f0b1e 0x20e43848e6886a3 0x120c1768351084e)))) (q (q (q (w 0xdfc4c6435182f2 0x1ef406483508abf 0x1fa408987e70972 0x3407987e10112) (w 0x86c06f80eb01de 0x10b45578ce08227 0xd461bf88390e4a 0x34ea2fccda10ae5)) (q (w 0x189608987e30896 0x1f9462b8b410fd9 0x44c3f182ed0c4a 0x32407987e10436) (w 0x1ef404487e901be 0x131c45b40898972 0x163c5b2866c81bf 0x20e439280c71e76))) (q (q (w 0x1e5c15582ed01be 0x6c6e440df8112 0x134c26882050eca 0x11dc38d8bc11666) (w 0xdfc2638bb912de 0x16c02b8f208227 0x1c9438f81071666 0x1d843b386751072)) (q (w 0x268c16e8a1d0eda 0x26fc0d785f10146 0xa142638bc10c3a 0x186c21082c28437) (w 0x126c4418cf30386 0x44c29e821b08ee 0xa142de852502e2 0x1f942e380df0f7a)))))) (q (q (q (q (q (w 0x18ac04487970846 0x268a06fc4e1099a 0x2a7c52181e11cea 0x44e2e382850b7a) (w 0x1e0c6cc80ad1e85 0x39247b287ad02ca 0x30e40f181e51c4a 0x7f464285630bce)) (q (w 0x2f0c5e086230b3a 0x171c5218cf308ee 0x138431580890f2e 0x78619b856906fe) (w 0x16c45e18f270c3d 0xcdc08987bd03c2 0x18ac2e380df0fa2 0x37e1bf87e5098e))) (q (q (w 0x18ac3f485a319b1 0x25bc557842a8227 0x1140fa41e19072 0x65c28f808d0b02) (w 0x36643d68273081e 0x19ac68b8c7900a2 0x1fa41bf85c703c2 0x2243cb862b01be)) (q (w 0x2342ce8cd8811b 0x23631580df0fd2 0x6843978d9913f5 0x297453f80ad02ca) (w 0x290c72f81c30f5a 0x1f94089808d0fa2 0x37c3f480890f2e 0x1ef42de8cd8811b)))) (q (q (q (w 0x18ac06f87e9011a 0x236044879701aa 0x66406fc9f906cd 0x145c54f8ed08227) (w 0x18ac04687e703c7 0x16f410a408d8846 0x1f9c28b8d2103cb 0x224211844f0556)) (q (w 0x86e0c58f4c842b 0xaac31489290fd2 0x131c30580890f2e 0x1fa410d87d08843) (w 0xaac77487771396 0x108c22787e30f2e 0x131c21084e10112 0x1f9404687e3042a))) (q (q (w 0x113c28f88b8811b 0x3a5c3f484230952 0x856044808d0fda 0x171c0c582ed1e9d) (w 0x86e24080890f2e 0x20c67980c90065 0x1ef410d87d10c6e 0x1fa410a85a30b7a)) (q (w 0x108c3f285c71d2e 0x1fb424080890f2e 0x108c0f24033811a 0xaac74d40838fce) (w 0x85617a8d6083cb 0xcc3f3808303c9 0x22421184a9089e 0x39bc16987d08067))))) (q (q (q (q (w 0x3e43cb80a3018a 0x315a041c0890846 0x39ec47087d105ba 0x1f8c2de8e770fd2) (w 0x31604687ed0066 0xb0c3f381c31105 0x20a0f2c2851c96 0x125406281e5012e)) (q (w 0x1e5c3f285c701aa 0x1f8c04687ed0112 0x147c0f940838066 0x220c5dc81c31492) (w 0x3163f3837f098e 0x1e0c6cc81870219 0x61e13882730fa2 0x3e6044842301f1))) (q (q (w 0x2924134851f03e9 0x12540628bb90382 0x3e400681d3007a 0x1f943f384c706fe) (w 0x324041808d0fda 0x17cc2928d7e818b 0x18d431c87e90fa2 0x1e5c21180c503c6)) (q (w 0x1f8c04687ed0112 0x1f9404187bd0066 0x292424a8bb8818b 0x3e63f3837f098e) (w 0xb0c0e184951105 0x171c07c89e30b46 0x3acc06a87e70fc6 0x1e5c21187e5018a)))) (q (q (q (w 0xcc04687ed0112 0x61c10f8582818b 0x147c0e1853d0cd6 0x220c5dc8a250c6a) (w 0xdfc06a849501f2 0x1f942e384e1098e 0x2343f680890f2e 0xa3404180330fc6)) (q (w 0xbb462b40c5818a 0x18d431c87e90fa2 0x1ef43f6842303c6 0x3e406287e681f3) (w 0x23401987e30106 0x20e2228e888067 0x2361d183b90acd 0x32062c27b09ed))) (q (q (w 0x7cc67480f980d6 0x31a0c3ce4703aa 0x19ac472883910da 0x78e0568eff0cda) (w 0x38220f2c2ed1991 0x2bb41428e751e32 0xb4e29d85848437 0x26621dcc63517fd)) (q (w 0x5e45c144218a32 0x13de22384c08973 0x3ce21d7c3b3075d 0x352229dc5250ae2) (w 0x5e43a54567876e 0x16161e688bc8ae3 0x22222f3c3fd196d 0x110a30dc4af02b6)))))))))) (q (q (q (q (q (q (w 0x188c2d785570726 0xe4a2abc5cb0c42 0x2d844b7462587b2 0x1b06431853f1ade) (w 0x13da37ac487095d 0x2f5227bc633093e 0x224462546fb81a6 0x1cbe7498d388e37)) (q (w 0x2bd23afc30f1489 0x117c5934765864a 0x1c7444280aa8f4f 0x15d2436c1a911ca) (w 0x149429f85f310ce 0xc6c4c88c3690cf 0x300c3ad48858be6 0x111421c488b8bb2))) (q (q (w 0x9ec5fb48938b8a 0x22de1ca84d09137 0x33415780571e3d 0x19bc35a810d1ec2) (w 0x1bee12986fa8d6b 0x230e14289b317f5 0xdb2464c3fd1a0d 0x377a465c36711c6)) (q (w 0x57c1b348d58912 0x38aa0afc62306d6 0x237e4cd82f5034e 0x22f24b8c591122d) (w 0x118c17382f91d32 0x3744212498d88d6 0x12646034991882e 0x21f60cf887c9333)))) (q (q (q (w 0x7b2214c58f0851 0xbe430249af83a6 0x290a4e5c69b1aee 0x1261428a810092) (w 0x25846a7898d1439 0x1d4442285250be6 0x1d5c3a0874f10c6 0x23ee07788fa931b)) (q (w 0x3e24f1c0ef0019 0x29c32449fb80ca 0x3846ae80048c93 0x131c6fb80b4800b) (w 0x23944228e30816b 0x16c02b8daa81c3 0x28c623284b6941b 0x18dc2104a3387ea))) (q (q (w 0x25244de810c8843 0x171c2104a5d81b6 0x98613089f894bf 0x239a3c2c2ed0f09) (w 0x432473c47f07da 0x2a0e02b81c71e02 0x1da414a85911439 0x2f2439187210d5e)) (q (w 0x257c70547218a4a 0x86e2e9821a8e47 0x257e109820d0dcd 0x2a1602b80d715b5) (w 0x3952377c4cb0ddd 0x2abe0ea8ef50516 0x2ace04b809d0299 0x10aa09cc4570271))))) (q (q (q (q (w 0x378c01c8adb02b6 0x14ac304415b9a4e 0x9ec0f2445785f2 0x36402982589573) (w 0x23f40fd86510d42 0x14e1aa834f0452 0xdd244ec89d1291 0x18d460643ad875a)) (q (w 0x101431a84bc95eb 0x16ec2658666960b 0x260e22489828ccf 0xa6a58dc27103dd) (w 0x32593c209040e 0x1622013c0270132 0x3b421f40998c5e 0x2c3e2408b0e887f))) (q (q (w 0x219e4338a5b1201 0xb741878e8d0c09 0x219c126836d06d6 0x202433c5f30a4a) (w 0x1644592424b8496 0x1940064901930e 0x2d061f7857294b7 0x34b25adc4491881)) (q (w 0xf5e21b83d7140e 0x33125b0c4090751 0x28f25b2cbff0b3e 0x1b025b7c49501aa) (w 0x180a360c4ef0386 0xc9c4e58d7708da 0xe8434a8703065e 0x22dc43746958be6)))) (q (q (q (w 0x1d843b387250e3e 0xefc4a04703898e 0x22de0dc84d909ba 0x2e7a4a0c47712f9) (w 0xda2528c5c114a2 0x29e476c4b7993f2 0x13cc21c4a798322 0x18842ce85af0bca)) (q (w 0x167c2f544f38b82 0x28aa2f2c5c3173e 0x12245df45eb8c6e 0x2efe31b8c429457) (w 0x29025d7c5bb175d 0x3b3a130ca1504c2 0x2825e0c639088a 0x30fc1c940a1851e))) (q (q (w 0xfa4125428f9696 0x16c02b864a8497 0x2dde2e98b769697 0x2fb25e5c0c915b5) (w 0x214c41b4bf78c62 0x214e1ee83d9106f 0x34ca40cc8191179 0x218c4284bff833a)) (q (w 0x247a428c53f0e4a 0x306c7a0491f8806 0x300e19680d30bb6 0x36e201bc0371679) (w 0x12246614b3d8912 0x16dc15c8442980f 0x215642a8e028573 0x300a606c0390391)))))) (q (q (q (q (q (w 0xc643a54c038912 0x30de18c85709837 0xe641cf80310711 0x12141f684ae8063) (w 0x180c73988948713 0x1d3c165884510c6 0x175c5228a350ea2 0x5dc67b43998be6)) (q (w 0x30e61968c44873f 0x2c0a61fc47d1a79 0x3d41614c438b96 0x161a622c5d3051a) (w 0x1ba22c3c2750c76 0x12042a488171b9e 0x1494707873e9897 0x11f445e4c578eaa))) (q (q (w 0x327e38e8abc991b 0xe6226bc20f09ad 0x12245fc4ca182fe 0x12c40c58ca097f3) (w 0x32862eb87591122 0x2ca2607c189181d 0x2d2c56d4cb78bfa 0x330e1048bd49983)) (q (w 0x36741aa831d1b35 0x2d1a662c18b15d2 0x91c0404cc987da 0x33665a586e8848f) (w 0x189a198c5f30661 0x26c2218c431086a 0x159221ac71d108a 0x2bc32445658492)))) (q (q (q (w 0x7c01e800c8c93 0x16c415f49b1812e 0x3d7a674c5cd0c4e 0x181c304858d006e) (w 0x1aec35788450e4a 0x1d6c3a8874f0152 0xbdc13d85d90e32 0x22061e28880806f)) (q (w 0x33ce72389e31c95 0x341e16882171e11 0x1f8416388d70fd9 0x33cc079806b0182) (w 0x395a163ce4b0192 0xd4c476824d035e 0x293c0b88d170fda 0x7543ad86750d9a))) (q (q (w 0xb1c3cb8d91061e 0x176c3a7883910c6 0x5c44cf81ec86a7 0x3d40068069036a) (w 0x1e0c1a987e11932 0x1d6c366828511ea 0x36441878e4b03aa 0x20e443182c70f2e)) (q (w 0x1fa43e885db0e9e 0x7b43f5851504de 0x754034883518aa 0x2f2c7254069836a) (w 0x145c64e894c858f 0xb1a1a9c1b503aa 0x1e5c3d68d9902f6 0xd4c3f580c10186))))) (q (q (w 0x145475648358f06 0xb443e887550fd2 0x318c14f87e51cea 0x17446c88783106a) (w 0x1d5c3a081d5036a 0x1a41a987eb0bb6 0x20d654a87ea80d3 0xb443f6895302e2)) (q (w 0x99c77187d111da 0x1f4246bc24d04de 0xb1c14f8e7502e2 0x145c02889b10fd6) (w 0x364446b81ef03da 0x1e5c72585d103aa 0x8d799e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6287762397439232959580875475959812),(5,98966516703367),(14,15385039450175134900229),(19,98417364869254),(20,9003056068993060470933),(21,59243416400319521383055493),(24,99143944944950097314693188),(25,136904499978327),(27,36574175471424533738987549),(34,13825794191),(35,126457663250575),(36,1148524020133961863),(41,3568500366626807825299474953578387378423349252),(42,1477242804882251783),(44,1080995317645107374),(47,7261949488229886841417075192430608),(48,7969714099905612619911),(52,127005875413125),(56,633902377990552206066352316566),(60,62871706577752443885592712),(62,708130115032182807599855616017),(63,66524816007197),(65,136905372737751),(67,62870046267194771252543621),(68,16711606425),(70,5152328797761643523429053203087534),(76,77077913376038260135559344),(80,7748474768760792842387),(82,19647295278696244109811718),(85,11363649242107861958661),(89,1033125766064871882756),(90,108210667235642776568061984),(98,26296424243129542303227924),(99,1540287703248683030),(102,1396149973036507155),(111,9445602264932655825053),(112,1878051626175340580),(124,84122438541446),(129,7140255030608345825821808380272665),(137,9445746381771072979101),(156,121508518387858),(160,11806335077677747380245),(161,8892344059559316725920),(167,66498963579883003948712076),(168,8117436686676624883865),(173,31243054278167437134596807916368224186284795641860),(175,77380661425339424266764448),(193,66526963277841),(195,1044962119425228953),(216,792728653314195589),(228,2140065532221906542598),(229,1324114369768120326),(240,8377269068686499480202566817071126),(241,31133049881308641494245398),(242,544971292596912164),(253,216057927548972),(266,3320765255824190119982),(269,9002979488005300330646),(271,8744801651408284024998),(280,1396146124410445839),(282,1387138925356941332),(284,128452426897000134244352014),(289,815237854485684357),(291,113262516625542),(293,16040190086),(302,77078097884011944035754167),(304,9445602261083425579153),(305,1148550411634352305),(310,1477236207812550661),(315,9372026958920956649616),(321,77077322904563873509220500),(327,631423777459952433327488295118),(335,103366241058964),(340,77682670897752021083545664),(347,554004883889045550),(348,74357129229051205103542439),(350,104465886920854),(354,29319919473846178935898120),(355,69822218406293867690401800),(359,130870721258093759498174490),(361,596759038582136548216446255276),(368,1819489987679600669),(375,15495837029652341907482),(381,19345063877848428137775132),(383,140202833617053),(408,4685909895566684586013),(415,139650863194294),(417,1148554810553540824),(420,13245334264205454123073),(424,68626588210679803741819435063169400854),(425,1121523313090666629),(451,463918594066161671),(452,1585336894333091919),(460,38387859308219260811509788),(463,544997683829071889),(464,224306412503116),(466,123160269340877),(470,1459221260285812740),(471,180326148710470),(474,13577312605486631723077),(476,9187577559523090243800),(485,230280424164576413541132713988),(488,68629144009654251201440942259461283910),(490,1153054008711561404),(491,5152326320672602181024429347627174),(493,9445746396616225054880),(505,12986944728737727643665),(508,1837530776884428881),(509,1585320400316006417),(515,77379554463065167384281233),(520,4868332964280174423327107244474504),(525,1787978535861379090),(528,1121531563320582337),(532,1540298698364862486),(536,77078245444445487419154622),(538,1878060425019949116),(541,999917878962077846),(543,74356907868128918665109651),(544,135802303979668),(554,13135468944695325073413),(555,1711429986982141981),(556,122608030015634),(560,12987079838376621506589),(563,1585320400316006429),(567,123709890871453),(569,1153058409375604889),(592,9445881516150522241214),(595,1540282755714834454),(604,4169428084752130777110),(612,213861857525859),(619,13134568224770857869357),(621,1062977070777794724),(623,1747451633954234372),(633,42540468496132923040719772240422879406),(634,1445725307562344510),(635,77077323003654061233012889),(636,5071206587893929989214439466221718),(638,1121523314164293758),(642,1071984270166769830),(644,140204444623077),(645,1022608294668062850242652594198),(659,1603343596529541197),(667,631424684744653467259082096694),(669,99143871207526042492780593),(681,4990069519723467428926896219766950),(683,5192928280801130306443336580513926),(687,34155954870293305093259286),(690,1144046262788145343),(691,4021822604766240948252),(696,544988885588361276),(703,136904701681845),(704,9408924972660719100111),(706,28715308972093318854197292),(707,8892402629996791210129),(708,77380661380308928101482672),(716,1896082519909613618),(754,9187550532977523621985),(755,1585329197751205917),(757,1121528813870317761),(758,73753035317191154129739940),(759,140754200363224),(764,7464206541237490776196839589232684),(765,210015244501051),(774,14093884496543895789647),(777,945851479941213921694813511790),(781,12987052816778924785727),(785,1153061708313116862),(786,126457864577158),(802,213856219611140),(803,1396185707164516377),(804,1769943792292634630),(805,218254266122244),(806,549492487161815069),(807,213858904293420),(808,222652312633348),(809,9187586561774139646105),(810,224851335888900),(811,99516339626118),(812,213861052039244),(813,1878051626175340564),(814,69825498357789),(815,9076770979996205047831),(816,1445717610041311280),(817,10330415389651463372805),(818,84628017354219986402648089),(819,1121523316177797284),(820,1720444884026662967),(823,3449113),(825,3514649),(826,3547417),(827,3350811),(828,3547421),(831,3547423),(833,3219749),(834,3252517),(836,3350821),(838,162184005533772),(839,7261357683376656168045504767246340),(840,3350823),(841,216060075294796),(842,940872817421058329105475928127),(843,217707194990636),(844,62870636653085369849487502),(845,224854020571180),(846,222657145061452),(852,1121531562716602584),(853,3121461),(855,3547445),(856,1396151622304178214),(858,1042364253457843256099583762454),(861,3547447),(862,218259904036963),(863,208913383784507),(864,8377521586689310446698287468306502),(870,3547457),(871,3252549),(872,3252551),(873,3318085),(874,1463717709329129476),(875,29319661219447290957545510),(879,3449161),(880,3481929),(881,3514697),(882,1878068121400131634),(883,544971293066657824),(884,217709342736460),(885,762589200042650530362150666244),(886,1396163717603188786),(887,8560329707622524969126),(888,1044962122311188663),(889,8523538487),(890,1585320401323032655),(892,3449175),(893,299615644059822122798770552857),(894,3514711),(895,69824827285557),(897,14056914439506230026321),(899,8892362073407935971476),(904,1044931881714466950),(905,8560316169883460108420),(907,1396185709312139317),(908,544968543952085012),(909,1932166842198655008),(910,3416421),(911,3449189),(912,4169428086949341995044),(913,9076667379610174193814),(914,3383655),(916,3449191),(917,3481959),(919,34156213124694392430788640),(921,33853944789827131569438764),(924,125906229297299),(928,3481969),(929,1148518522240204950),(931,1860053722890649650),(932,4464404833902377803793),(933,544971293200973856),(934,572023677492101152),(937,69827109421148),(938,1657386792057839633),(942,9445881516151260635312),(943,105011884269662),(945,1715933586945458268),(946,1720444884026351671),(951,207266465456183),(952,139650191073343),(955,140204444623064),(962,2398355981899552555040),(965,131951059804241),(968,73751227189444172354920472),(979,208914457829467),(1033,3579060193707361017881),(1034,1441187618913443869),(1035,1540287703718486098),(1036,56826586148181901351099326660969087020),(1037,1873559573903409184),(1038,99517413433477),(1039,1107989974220185750),(1040,103366241001605),(1041,210015244501054),(1042,210015244501047),(1043,6383316631413488566420),(1044,140200686117036),(1045,1720444882952806462),(1046,1607847196761096272),(1047,28412966809682178847457300),(1048,28412966809682178847457288),(1049,1540284404713701401),(1050,1116962530938716192),(1051,633902377916765230322947842246),(1052,3383639),(1053,108210298300744259275636758),(1054,3383607),(1055,18740379517029239962648584),(1056,18740379584583234373206036),(1057,210015244525623),(1058,3416445),(1059,194071050813500),(1060,4501491996077509541968),(1061,314470924531246688846741938196),(1062,762601289559132622183368638470),(1063,1071984270166614182),(1064,15237582624166085443646),(1065,77380661294731738014687439),(1066,945879886451019090203496603670),(1067,108211847827263496127111200),(1068,1540282755446104086),(1069,1396149973036736534),(1070,1396163717401862197),(1071,9408839395470833500310),(1072,99516071190662),(1073,3383679),(1074,3137917),(1075,77378373619194486019907685),(1076,4501514521223411540060),(1077,11363464594523139842073),(1078,15385071001762416197637),(1079,1612349146651205702),(1080,3137657),(1081,3121473),(1082,201766424133708),(1083,1396163717603188789),(1084,3137889),(1085,1724931989905735712),(1086,77077323035185857238147225),(1087,1855536379099480096),(1088,13209409044479287631951),(1089,3800484194429417340950),(1090,945901049773382146248086618167),(1091,544971293066715165),(1092,544988887400448032),(1093,572023676820955161),(1094,29319919527919614859722784),(1095,1860056472475123774),(1096,3514721),(1097,9187491980683735875782),(1098,210015244632158),(1099,1022576859977026962898790039556),(1100,9408699765738161021076),(1101,2398355982999265476630),(1102,544968543952085028),(1103,210015244632126),(1104,572023679438299191),(1105,1720444882952658999),(1106,3137857),(1107,544971293200875552),(1108,38387453479834795660148768),(1109,2398346975799809384470),(1110,12953534641),(1111,106115691282558),(1112,544965795038658580),(1113,1441256895997812768),(1114,1724940787072729168),(1115,9003092099439548711045),(1116,1121530463204868279),(1117,544997683829129248),(1118,3320765255823988736044),(1119,1153058410180911319),(1120,106115557081116),(1121,9187347844052901281940),(1122,1098981675319402643),(1123,1107986125593690175),(1124,4686022496006085287961),(1125,9445602263833949544608),(1126,3088693),(1127,1148522370866495638),(1128,1148524020133937302),(1129,572019281996005463),(1130,572023680713629721),(1131,8523220020302431002756),(1132,86321931657268),(1133,84122639171612),(1134,14093884491596093440062),(1135,14020912666833674739757),(1136,1098981675453816980),(1137,105015844151461),(1138,3416373),(1139,3579060206902641426454),(1140,1071984270166769847),(1141,106115154436246),(1142,140200551833772),(1143,88520954478656),(1144,1085495066498465928),(1145,3449209),(1147,1720444883154198590),(1148,8191327264456335212694),(1149,1148518522441375879),(1150,222105241501740),(1151,1148554810553467073),(1152,32643395485580735895830550),(1153,72846562326919316090921136),(1154,1044941228570157192),(1155,1153054008711561376),(1156,42539210835689464898702162003615252512),(1157,7969862734086948462728),(1158,968374537145335958),(1159,824242854582861956),(1160,100615582834820),(1161,215421214167891416914290016281),(1162,1860016886029533206),(1163,67078330220604),(1164,169882734526524),(1165,9372026978713709281377),(1166,1711437683899146269),(1167,106389641527148872808505361),(1168,38386789266441003673731110),(1169,1855518784765788192),(1170,869298093920936096),(1171,86321931657350),(1172,141303955308608),(1173,4685909879623900373030),(1174,4685887361626233339936),(1175,7969714102104837128325),(1176,9445818464106941358256),(1177,75566866777478066511241399),(1178,33854018585810625662386222),(1179,3579082725450534092808),(1180,3579091732649788833800),(1181,3137847),(1182,1144046262788145329),(1183,2140029502323630850052),(1184,8227797349361487675424),(1185,229256362426428),(1186,194071990337596),(1187,4501442453731889610784),(1188,1387141674270367780),(1189,114861087454136391097090084),(1190,1121496924677243028),(1191,13209264929289064030255),(1192,1396149973036736550),(1193,1121499673590669476),(1194,1585389670891225117),(1195,1724931989905834064),(1196,1612349146651058246),(1197,2810167),(1198,2951794321361308139528),(1199,544995482657988640),(1200,208915732987996),(1201,4685981958109330333749),(1202,1153058410315186357),(1203,1153058410180968679),(1204,208915732856892),(1205,1107986123713929267),(1206,1715924790516776992),(1207,15237506057473788264470),(1208,66526627987507),(1209,9445602264933125587089),(1210,549492485215731741),(1211,9445881489759759761553),(1212,19647332235247982129446932),(1213,1585329197751697440),(1214,4501442454832206544928),(1215,9445818464106941382829),(1216,3468379737512246435893),(1217,9187586561773468557465),(1218,140204578291884),(1219,4501491978483175751712),(1220,1040437078246555702),(1221,3800421130838347137049),(1222,1697926886091169821),(1223,1711434936193916973),(1224,14021065786471555457094),(1225,77380144857964065150337196),(1226,1711434936194211932),(1227,12987016787982039588881),(1228,74357239927539943622721671),(1229,1711434936193818669),(1230,1711434934784729157),(1232,1098978926540259461),(1233,1098981675453816996),(1234,508957339790188576),(1235,127006076666023),(1236,9003042535651304448173),(1237,1112516666678747300),(1238,1720444884026376243),(1239,824255499839012999),(1240,10134659209),(1241,106115557138606),(1242,103915996954781),(1243,34156213124709237045723168),(1244,1261038134381191188),(1245,34155954870293305429254226),(1246,2531609),(1247,1098977826827509908),(1248,24181099080591836279111688),(1249,29319845686869884097691656),(1250,2878034374362090676251),(1251,1720444882952634419),(1252,29319845686888028388589600),(1253,8296446399199796960177048607113245),(1254,1396146124410372121),(1255,864776894657568821),(1256,19647258394216945212899336),(1257,19647332181193240051105812),(1258,1396163717603188774),(1259,1396146124611698710),(1260,139652338819167),(1261,4685887361626099081248),(1262,1540278906014556182),(1263,1540298698834763846),(1264,4685981958109665935398),(1265,824242854582960260),(1266,1121530463808970977),(1267,139650863194285),(1268,1121523316177813670),(1269,77077544414117043620905126),(1270,1121530462735098049),(1271,1121520016703365301),(1272,196271013724220),(1273,9076811514592278274246),(1274,968374535333134468),(1275,1819489987813892140),(1276,106115557081245),(1277,10268852361),(1278,9445746381770133455005),(1279,1107994922022486151),(1280,6678387953955746127964),(1281,633893310382804295846452625564),(1282,9002857885317668724870),(1283,1144046262788087982),(1284,38387490413869084560539692),(1285,1612345297018077222),(1286,124825391345890242318245897),(1287,73752444805181622010978437),(1288,210015244443703),(1289,1148550409084117152),(1290,9445602261084499345565),(1291,544983388030165045),(1292,77380144799408473029337248),(1293,77379554476576516559077533),(1294,1711434936194211900),(1295,63477573991950504935607605853692813374),(1296,13134568224771730079753),(1297,4169419077551063826461),(1298,1022612828139940435103916474455),(1299,972865490711134341),(1300,136904701681880),(1301,38387896287284599861289040),(1302,1121528813870391512),(1303,1153027619224346784),(1304,1585320400517701664),(1305,193520556679200),(1306,69827109290044),(1307,13209409044479287418887),(1308,3088727),(1309,544987237797380151),(1310,544992186069606422),(1311,544988887064920086),(1312,9445602263833748177041),(1313,1148524020133937318),(1314,69827109306430),(1315,103366240837765),(1316,131956831412335),(1317,1080981565830127687),(1318,9076843046387410083975),(1320,633902378322665666335762530401),(1321,124807187701924),(1322,124806717800596),(1323,77380661420849018577494191),(1324,3121273),(1325,84122438541444),(1326,215419702752330945951726510088),(1327,1121528813735911607),(1328,1121500773102297238),(1329,1144019871287713966),(1330,864795044049420444),(1331,1031423832416747653),(1332,1108016912255041711),(1333,1107986125795221654),(1334,1612349146651205670),(1335,1040435979809628310),(1336,628947897897755379059177734292),(1337,9408852906269715611798),(1338,117659959222405),(1339,945894395627069980082441085022),(1340,9445881489758954430617),(1341,1148518522441531542),(1342,1612345298226036774),(1343,1612345298226176038),(1344,1148524020133961878),(1345,31131869222122384531832839),(1346,544965793629282311),(1347,1121500773102297223),(1348,12987016787981905698841),(1349,9445746396616224137249),(1350,6051198665896525602885),(1351,9445881518900173586611),(1352,73753035317191151982002312),(1353,210015244443713),(1354,572023677492002848),(1355,819740898450972726),(1356,9445881516150320717996),(1357,1035913683047817277),(1358,767600205018338591858888204310),(1359,1153058409375260853),(1360,1121499673456427141),(1361,27203708975712865108738092),(1362,1477242806694608904),(1363,9076766473643772076103),(1364,106115355779217),(1365,1787959290313760772),(1366,1585320401323122720),(1367,8560329687830778798216),(1368,4685909895569302077472),(1369,6936696433976968110220),(1370,13909236883231651323929),(1371,169328750534692),(1372,544971292731154468),(1373,1396149973036711961),(1374,1603343596663906372),(1375,1711437684973281340),(1376,1711493211250106428),(1377,9408965508355497582782),(1378,118209782145156),(1379,1720444884831576111),(1380,1720444882952527919),(1381,12214018071),(1382,9408924967160811806901),(1383,1396146124343336982),(1384,14020966698481915109408),(1385,208913383825467),(1386,544997684097597508),(1387,1612345298024915023),(1388,544953148775759880),(1389,544953148775776264),(1390,277313379838514087694780465161),(1391,1603340847884836932),(1392,544953148775776276),(1393,1612345298225651719),(1394,1711563578248929325),(1395,1441221704109482016),(1396,175926223003680),(1397,69827109331006),(1398,968378385771700374),(1399,66525822763016),(1400,972895727079120967),(1401,9187577554024390910102),(1402,1121528813736173784),(1403,2941049),(1404,33854018585804027250196524),(1405,8892375605650314944687),(1406,9408947493957323702462),(1407,19647332235236435579551764),(1408,1950076232515371016),(1409,9408947495606255362220),(1410,75264524615086170844102863),(1411,1932061834005889032),(1412,999917878961684551),(1413,170982581739575),(1414,1108018014988058799),(1415,4685909894469454888992),(1416,572010485164507168),(1417,2941239),(1418,1824027674583752780),(1419,1657386792057962544),(1420,77078245480477032680317118),(1421,1085495066498482340),(1422,9664471121),(1423,1130537659036631188),(1424,9445602263833278390417),(1425,70126220933327874010955926),(1426,19647332235249081641074710),(1427,1387137825576951828),(1428,633902378359595187678180262094),(1429,8523395679932774531204),(1430,9408961008055680303320),(1431,1144046262788169902),(1432,544988887534764064),(1433,195719848542285),(1434,1396198901975277618),(1435,1396151622304153625),(1436,108211847827261846859669536),(1437,11437445232199360462895),(1438,1720444884026662977),(1439,421967249968925371922678417641454482661380),(1440,1657386792662171727),(1441,127554490007601),(1442,7261414632850921361004237825884236),(1443,1585320400517718048),(1444,1107989974220161199),(1445,218254735982601),(1446,12986944727637142274071),(1447,5172623582532897661553914208026662),(1448,9408961004756541432034),(1449,1711434935858372661),(1450,131407076188294),(1451,1148554809278390455),(1452,1153058410180829337),(1453,1121530463137751193),(1454,1585320401456799761),(1455,572023680042459158),(1456,1085491219885859022),(1457,4685981960860659843152),(1458,9445881520549642690776),(1459,4685981958111746310204),(1460,1040432131183132807),(1461,114861087454132540591841333),(1462,609136020865042665324292497545),(1463,572023680042459161),(1464,29319919527919614859411478),(1465,74356907723996135383269511),(1466,1387141674538803220),(1467,8191327264458147291289),(1468,77378373754329416970010781),(1469,3579091739247731245088),(1470,7969808679346279424133),(1471,7969961822626344386713),(1472,1148554810352271576),(1473,4169428084752130506774),(1474,9187514495383337353363),(1475,1612350795918622799),(1476,1153061705292882080),(1477,9187519004480455884934),(1478,972865490711117959),(1479,29319919527919613383016470),(1480,3984933619668022165536),(1481,62870636653085369849487496),(1482,572023680713629728),(1483,572023680713629725),(1484,1860043277261791270),(1485,6752080354657738432599),(1486,73753367372096930460377261),(1487,9187550532977523703905),(1488,3375225),(1489,1153058410180968631),(1490,9408965514403348226225),(1491,5192928283521803673868612792672434),(1492,5192928283521803673868612993999026),(1493,38387896215219308503482400),(1494,1121527164602982497),(1495,140754200355045),(1496,14093884491595489370191),(1497,7895909108660562206752),(1498,9445854489604888641688),(1499,13208377720165559361615),(1500,33249260510085932839911446),(1501,9445602263833949479057),(1502,77380661420846272550281435),(1503,136905372664001),(1504,1121523315909517505),(1505,9408965514402811355326),(1506,38387896273771052065546287),(1507,1031423832416821381),(1508,1603340847884836900),(1510,508960089374687264),(1511,69827109437502),(1512,12617964804669589348377),(1513,77378373745324965554774164),(1514,299601136839274751560570314774),(1515,544969643463688217),(1516,544969643463712790),(1517,1387141674270367764),(1518,972865490979594373),(1519,12986944727638283100185),(1520,544965793629282324),(1521,1842001386330562566),(1522,10330613566177009647636),(1523,1585336895406874641),(1524,3579082729299630071830),(1525,125906699329684),(1526,9445881521099398504670),(1527,3539065),(1528,9076770979996205965462),(1529,1396149973036736537),(1530,77078208523939590459367576),(1531,9408965510005369061569),(1532,1585336894333091865),(1533,1121499673456427156),(1534,1121523865665151129),(1535,1013428673683046545),(1536,1396185707164639257),(1537,572023679639543833),(1538,115457101795693092269465655),(1539,1585336894332993561),(1540,1441205211435032624),(1541,9187577559523157352663),(1542,2619698896935045136423),(1543,1261061223655587857),(1544,633902378359608698477062373582),(1545,14093884482798926438455),(1546,1720444884228038750),(1547,1044931881714524295),(1548,69827109330999),(1549,544971293066715168),(1550,1387138925356883988),(1551,1130525566757953671),(1552,15385134050509878386741),(1553,69827109306423),(1554,572023680713678910),(1555,572023680713678903),(1556,1441187619047702553),(1557,1441187618913443865),(1558,1612356293946564646),(1559,968373436022988947),(1560,4464404832802060869649),(1561,1098981675319541908),(1562,10330469445491644112916),(1563,544988885588344887),(1564,38387453493361538668879904),(1565,11437553318590417379350),(1566,131957301805245),(1567,29319956358351315886194692),(1568,136905574113496),(1569,9408924967162288283820),(1570,118209782268051),(1571,1387138925356883993),(1572,127555161325607),(1573,56827072960678639469064812956724805636),(1574,11806353092076257116189),(1575,609136020754362200886062203014),(1576,9076798003793396162710),(1577,11806353092076257058841),(1579,4169428086949878964241),(1580,13503584177088541343783),(1581,1148524020133838998),(1582,127005875388566),(1583,65289927183388373549236359),(1584,69827109249089),(1585,125906363785364),(1586,1022608598670229528097451335705),(1587,125907034923189),(1588,132506654728328),(1589,1040435979809603750),(1590,9408911461862038323398),(1591,1837528577726980174),(1592,9408924972660920205478),(1593,38386715538020300621275180),(1594,118487938654916726814588934),(1595,127008962560183),(1596,1261037034668236822),(1597,63144577084027513129232366251744051206),(1598,193520556818449),(1599,74961665921310322167300244),(1600,8302034750497363517593),(1601,1878051625705553965),(1602,131957436235919),(1603,13909236889828251287559),(1604,14462751817976295047214),(1605,4501442454830394376221),(1606,29319956358351318570876972),(1607,1540340480276619286),(1608,1031424932129742981),(1609,4169401060404446363656),(1610,1107991623487602863),(1611,1148554810553540761),(1612,118209782366343),(1613,66524816064541),(1615,1878063173933506628),(1616,38387859321731161084297241),(1617,1477240606530576454),(1618,1153058408234393753),(1619,1153061699789250623),(1620,9408961009155393331432),(1621,140204444647665),(1622,1148554810553540823),(1623,9445746381771072995481),(1624,1148554810553598177),(1625,1720444884026662999),(1626,1148554809747972277),(1627,633902378211994207992644591822),(1628,10330307299411780313096),(1629,824246703007891591),(1630,1914161240856166480),(1631,8560329705974331269254),(1632,14647259747674159759378),(1633,2454332512987560175262018752946198),(1634,792310944914534286517384642585),(1635,9482734445510197125286),(1636,193520556695584),(1637,1441221704109490208),(1638,140204444623079),(1639,1153058409375604951),(1640,972865490711117957),(1641,9408924968811555397777),(1642,1540278906014343187),(1643,1540287703248216083),(1644,3320765255821773914121),(1645,1396149423549374502),(1646,4169419077553211539488),(1647,1612349146651181143),(1648,1612349146651205719),(1649,36573769570976976991363092),(1650,1324087980348203017),(1651,609136020754362200886062203079),(1652,9408911456361728368806),(1653,4169419077553211342880),(1654,118207768879236),(1655,31133566489222998084861974),(1656,7969961813278951940243),(1657,1040432131384483972),(1658,1076457079710187656),(1659,544997683829071904),(1660,9408884439712303276198),(1661,8855085740253889921056),(1662,69827109249079),(1663,85771571437601),(1664,134702926586022),(1665,1657386790648406055),(1666,1148544911525994674),(1667,12819341489),(1668,999917878961823879),(1669,67103352950413652806238343),(1670,14094852773213029195801),(1671,188022595969049),(1672,38386900045993434027507756),(1673,38387564191824435174891568),(1674,1261043631469543432),(1676,1585320401457225760),(1677,29319771904421380357472300),(1678,1441221704109490201),(1681,7220805244477473225539284711620652),(1682,136903760986136),(1683,3763342978061292322820),(1686,8781695141205171814550),(1687,9372026980363983642807),(1690,77380661420837475651690679),(1692,1657386792662081584),(1693,136904567357623),(1694,3320765255821304053764),(1695,999917878961954963),(1696,127555161342085),(1697,85765463941141),(1698,77379554481079565961142425),(1699,8781695141206178611372),(1701,58337533764408135539343493),(1702,9445800424966601416864),(1703,13909417055807471452239),(1704,1044962122311327879),(1705,1783478785128718412),(1706,520012275326686678888104799910442517905468),(1707,140200014872726),(1709,9408965508355497320620),(1710,11437373172956055117849),(1711,1540300897388216345),(1713,130857387729079),(1714,72846340961480784500613292),(1715,544983387828838453),(1716,1148550411634647206),(1717,9076766458802244731033),(1718,972865490711109768),(1719,1720444884228038718),(1720,671102871441448982),(1721,945824577910272761031580663852),(1722,886432171481282684980134993958),(1723,4169455102501000265774),(1725,7969961801733610045587),(1726,1477237308465479748),(1728,96725429056282854917668884),(1729,846844681832268992830538719254),(1730,5903665252851260653701),(1731,1540282755446136851),(1732,7896134314484615553175),(1733,7969961814378463568008),(1734,1441187619047645232),(1735,1441221704109391897),(1736,127006345191605),(1737,1315079681447600149),(1738,1603336999258267693),(1739,968378385771577497),(1740,9663881225),(1743,544971292596895776),(1744,34156250045217882449068076),(1745,1445691218205253670),(1746,208915732987964),(1747,1603372184637333605),(1748,69825498456117),(1750,314470321470447075264389660716),(1751,38387896287281850948001886),(1752,13209409048328652177495),(1753,572017632728588375),(1754,12987079838376689066064),(1755,12987079847173117673559),(1757,10367565622014466637846),(1758,4685896380920317272089),(1759,4685981958111746375745),(1760,1657386792527700016),(1761,222852783928994738480156295172),(1762,217707664891948),(1763,1441221704109432857),(1765,1540300898462031959),(1766,1720444884026400827),(1768,208914457813083),(1769,15054128493344745832480),(1770,208914457518133),(1771,27203708975711765798461486),(1772,11806425149670295044141),(1773,1441214007528112173),(1774,1657386792661942317),(1776,279801652587471656092023791660),(1778,3763397025106856566790),(1779,30829637771730024722128902),(1780,1441256888481579040),(1781,1697924137312174157),(1782,74357498236005667501957255),(1783,33551012273072582468943916),(1784,1860039978256965687),(1785,544988887064780855),(1786,1860038328989442086),(1787,1612345298024652847),(1788,13691822217),(1789,13577312588992682000429),(1790,1012738319093439253095324467204),(1791,1711434935388610605),(1792,208914457526331),(1793,14093884496544365289527),(1794,762601591975086493424551100422),(1795,208914457567291),(1796,106115691372716),(1797,9076667379610442629270),(1798,1148518522441482390),(1800,1010270297401675909507230244912),(1801,188022327492615),(1802,8560329687830308896904),(1803,9445881521099398504638),(1804,9445881521098123124919),(1805,9408924967160811864245),(1806,1148524020670898357),(1807,1153061705292939424),(1808,1099010815599329453),(1809,16174760113),(1810,1153045212618481821),(1811,108209708004949294739537943),(1812,1711427238203236405),(1813,1387176309222187044),(1814,127008962543797),(1815,1819489987679658030),(1817,1540278906819895303),(1818,933484170281935459728065224729),(1819,972865490711117969),(1820,74961665921310322167283848),(1821,1148541612991094944),(1822,1261055727976554521),(1823,125906699346101),(1824,77380661420849020725223623),(1825,6678405983748827086872),(1826,11363649248705133297709),(1827,127005875183763),(1829,127005875413142),(1830,4464621008333423632416),(1831,1044962120432017587),(1832,1085494517078352022),(1833,1387144423049437204),(1836,792729752691744903),(1837,14093884496544566591535),(1838,11363685274753373192237),(1839,1085491218207924381),(1840,13577375657532561301551),(1841,8597155606588611043476),(1842,609136625549358419929361334407),(1843,77075994693949071583117448),(1844,1585329197751656513),(1846,76775866442592144233513108),(1848,32945590042491546430193692),(1850,1107991623890297013),(1854,1121528810111811717),(1855,1261043631469543441),(1856,140754200461543),(1857,74357830281905344559308966),(1858,7121298999746992775313),(1859,1121528813937500376),(1860,136905372737752),(1861,1148554809681133743),(1863,73753035317191153592598660),(1864,815247201072816281),(1866,544953148775759889),(1867,572019281996030039),(1868,115465993148859566883962927),(1870,1098977826558943380),(1871,13208377720165357772847),(1872,14093884496541143916583),(1873,3763342978061292347396),(1874,136905372737689),(1875,140754200338613),(1876,9445881521099398504543),(1877,631422266376491898638158921885),(1879,3210026235790281318425),(1880,103374594981762691779411975),(1881,9372067512759623278742),(1882,1720444884832100399),(1883,9408915964910768808070),(1884,9187519004480456024215),(1885,8486511150049497186391),(1886,9482774999350541475990),(1887,9076694401208206639236),(1888,1103503968993730758),(1889,1035927981732978822),(1890,1396207697397194774),(1891,69826572509271),(1892,136905708314840),(1893,2398360480549229871108),(1897,140754200477925),(1898,77380144830940265879830703),(1899,1153061705292685465),(1900,9445602257236074406041),(1901,70126110063690805182513317),(1903,255033179546521786635035754500),(1904,1477219165248200709),(1906,1855536378629718081),(1907,15975452360722967076886),(1909,40878588658345834222172338505426288662),(1910,9076622340864584360083),(1911,1076464776828543126),(1913,544992185599664183),(1916,684630166153011332),(1917,122113314206227216940310560),(1918,26296350433634148407255060),(1919,10330469431197724491796),(1921,1842034374364053553),(1922,1657386790648389669),(1923,1153058410180960439),(1925,1477225213166403592),(1926,1396151622304178201),(1927,3763419539254957621252),(1928,1540300897656692758),(1929,18135916674775919785852948),(1931,572004986129932341),(1933,139650796011693),(1934,1261023840260243473),(1937,124833028320454756947910681),(1938,1004369244270026774),(1940,1085495064686370952),(1941,1540353673946251286),(1942,8486204919017993150497),(1944,1153027620231053345),(1945,1720444884026638383),(1946,881516675298186882426222067716),(1947,51510039260786947015310701385824256006),(1948,12102523333613684621382),(1950,1261023840260243464),(1951,1261055726365909000),(1954,1033125767164584837124),(1955,72544035543912610829885504),(1956,106691504051670804697653257),(1957,255045270354429102495323389977),(1960,702640713217089569),(1962,69827109437534),(1964,1697891148070559782),(1965,119860794851527),(1966,9408884439714182652111),(1967,762605220375858815798784180230),(1968,1261025489527685125),(1969,119697677108546770211029024),(1971,1837521980522872908),(1972,999917878962077875),(1973,9002826357369618309181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722807,get4 s2722807 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722807 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1a47acef903d9 0x254c3f58d9902de 0x235c3c188f51a0e 0x1e5c72581d51b22) (w 0x1f82034c06919e6 0x3407b82c78066 0x392c2de8c33012e 0x8f403481b7036a)) (q (w 0x93441a8d911a0e 0x1e5c0b888ed0fda 0x38243e881b519e6 0x1a66c88069035e) (w 0x198c05780131161 0x235e0c28c8a906b 0x35941d183d905a5 0x312a169c25f161a))) (q (q (w 0x10ac1b9841715c6 0x1ca459984d5102e 0x1dcc3ba871d0df2 0x36cc1bf84c70902) (w 0x312c1b98ee089ab 0x10ac5998035082e 0x135453f881719c2 0x1dcc38e848106fe)) (q (w 0x1dd439486df0df2 0x1b479444d5898e 0x1c032871291eb 0x259c4b2859f1716) (w 0x1c4e28b84490b86 0x10ac21285931c4d 0x2c624b3c7251072 0x3b2a1c8c39107c2)))) (q (q (q (w 0x192a1f0c0cb01a2 0x193a4cfc0cb01a2 0x2382527c31d0626 0x27c5374ae385a2) (w 0x26e2df809b15c6 0xb64470809714dd 0x174404d85b905aa 0x26e2df82850996)) (q (w 0x1f4404fc2f30f59 0x136411189a285ab 0x132c0ec8203037a 0x3bb20ecc09b0b7e) (w 0xb662e881d9050a 0x6f426c8223054d 0x29a410148e18b7e 0x76428182d911c2))) (q (q (w 0xa1426585d10136 0x6fc0148a668137 0x76c73241bf8b7e 0x3414284cb0ba2) (w 0xa1426581bf0136 0x6fe2df8b9c8137 0x7662e8838f1bd9 0x16fc70489b31351)) (q (w 0xb660778b6883b7 0x29c2470c0f716d1 0x1d0e14289bf0e86 0x273a04dc5110135) (w 0x5d43c349a985da 0x29a60bc872e939f 0x228c7308dd11179 0xf4c229893494df))))) (q (q (q (q (w 0x1844307822d0ada 0x218c3ad86cd069a 0x17cc5a983b70e9e 0x1d4442282ed12d2) (w 0x29c614588e28c23 0x182411483b11179 0x2b445698355069e 0x2c661658e7095c7)) (q (w 0x26d25b4c0ad1971 0x2fac383850303a2 0x16fc0db80291356 0x21d2383c5150996) (w 0x28d43028d55076e 0x17cc30384530be6 0x1d44422875b0d9a 0xf4c2ec874f10c6))) (q (q (w 0x21ba43acbcf148a 0x346a5ceca7d18b2 0x346425884b508be 0xabc0e582b09797) (w 0xd3410686048397 0xec46514c4b85e2 0x1d4442283af12c2 0x31562eb87590dc6)) (q (w 0x316641182371129 0x2d924c1c5c51305 0x7fc6a54b658c52 0x13de0cf84f69917) (w 0x266264ec5fd1a69 0x107c21f441d883a 0x214e2528852887f 0x76a47ac51f11e9)))) (q (q (q (w 0x173412e41db866a 0xcd6078800c84bb 0x20da4ccc0ef18bd 0xefc0464837894a) (w 0x14de2e18536811b 0x154a1bdc37b11cd 0x35c54145538ba2 0x319c4d38b1a91cf)) (q (w 0x2a0e26581bf036e 0x2c6e31785fd1779 0x2ef60b882f117a9 0x140a5eac175114d) (w 0x17242d689850476 0x38b40db8e8e8477 0x7da62fc4cb0b7e 0x1c1c26c80230af6))) (q (q (w 0x16fc71681b718be 0x25222bdca830996 0x1abc17a8da50422 0x1c1e3a888450eb6) (w 0x35dc4e5846d12c1 0x196438083a10be6 0x1c060fe8a648cb3 0x147c4e5c63712c9)) (q (w 0x2a0e2448c3894cb 0x30e62fa84530c0d 0x328e54988a51a39 0x1a4c23283f51b69) (w 0x1dac448854d0e6a 0x1d844318c591966 0x134a2a6c4170902 0x1c7c2bc8cb9840e)))))) (q (q (q (q (q (w 0x164c3b487410ece 0x345e2f9899499e7 0x8dc2b583c915f1 0x291444a84af1412) (w 0x18c441483d48ad7 0x21ae17b886a9a37 0xb3616682cb055d 0x302a68fc0c1053d)) (q (w 0x8bc5514d218a32 0x35741588427079a 0x9ec41e883917a2 0x307c62743cd81b6) (w 0x109e2d785a50746 0x13d619084f51995 0xf261e483c71129 0x80a551c7070bb5))) (q (q (w 0x313e2da828b1c42 0x34a6117823709dd 0xeb61ce83ad0735 0x130259ac27b1669) (w 0xeec2604d2b90a6 0x339c7604d31897e 0x34ce0ce8e3699cf 0x302a69ac27b12f1)) (q (w 0x1c9441d4c0b8a3e 0x20ee3ad874f0d76 0x6dc63388ad03dd 0x154e0ea85529a6f) (w 0x1d12557cd2f155d 0x154452847459602 0x18c42c44a518c52 0x30405c8ebe8b13)))) (q (q (q (w 0x167458f4b01850a 0x2436142890c963f 0x111c076841f14e5 0x34be1968aba94e7) (w 0x28c26a4c1d51c29 0x11fc23c83a107f2 0x36546d24a319ba6 0x352e422871d0a5e)) (q (w 0x12c451a813d0731 0x2244479845f05de 0x316209ec4810eb2 0x3c2c1ce42ef8902) (w 0x1cd439b86931696 0xa0459243998a9e 0x2774157473785c6 0x3482479c83d1072))) (q (q (w 0x168467349dd8b76 0x5e42448baa99cf 0x35562f98d218642 0x288e0c282f31445) (w 0x61417984691391 0x1c2c2c789429393 0x14dc21b8c769287 0x223229bc60b0556)) (q (w 0x12c26acc479082e 0x150c4db4aa7954e 0x258458c86069ac3 0x293465f4b198be6) (w 0x17442658511155e 0x3dc1c78e50955f 0x9c46228d41001a 0x313a65fc51503aa))))) (q (q (q (q (w 0x1445a14c4f8b46 0x32763198c9c9687 0xff45efc46917bd 0x80c4c289329acb) (w 0x110c27f86269267 0x35e61f684b489ff 0x13ba6bfcae3096d 0x229c277c227045a)) (q (w 0x177c3a787251a52 0x366e06a842a9b23 0x31e2eb8a39018d 0x119425783b10c05) (w 0x180e18b864e8763 0x3b5a450c4811141 0x14542c44a398c62 0x34c5de4d9d84e2))) (q (q (w 0xfc0ee4bbd9856 0x2b6a6d5c1ef03ee 0x32da6dac05d02de 0xf940234cb7874e) (w 0xa2405c8bfa808f 0x12d41048dee87cb 0x2b2447b85fb1a32 0x218c4488ccb167a)) (q (w 0x1d6c3a787590d9a 0x23de1908179114e 0x2cfa509ca130f79 0x26cc3de4ac98646) (w 0x2cf67ac85dc9367 0x1ef259fc0d31b69 0xecc4ce4c6798ce 0x1d6c3668bbc933b)))) (q (q (q (w 0xdcc2684bbd8bb6 0x132c28681be89a3 0x17242fe8620837f 0x36e623487ac9997) (w 0x16a62d085a90e85 0x5c06e80e30165 0x9ec3c28979164a 0x6341a747858632)) (q (w 0x25e60c586e6831b 0xf4c45e8e5b0e65 0x1cca6e4c8230c1e 0x31ca6e7c8bd049e) (w 0x3a8a415c82b1762 0x163c5f44bb18652 0x1f04234864d01ce 0x193604487ad0906))) (q (q (w 0x772639c4a3196d 0x2c2c60042418482 0x7144a782389617 0x8c619582310a96) (w 0x8e6600893b1049 0x216c158822f1dbd 0x128c628493b84f6 0x2e340064c518b96)) (q (w 0x20a44c282da9ba7 0x11a44b84ddf8406 0xfca4b8c86b05ee 0x25c21f9c3a11aa6) (w 0x2a62466c5db119a 0x29646d24971893e 0x1ef254cc2f714b3 0x5bc3bf4de39a86))))))) (q (q (q (q (q (q (w 0x1dfe06a8f3f021a 0xaf26f6ca470f79 0x1ef26f7c03f007a 0x211448e4acd959a) (w 0x22f2707c5d90ea2 0x84414d4e159baa 0x369617a8da50423 0x22444b083b10ad5)) (q (w 0x1d6409e884510c6 0xbe417387510e9e 0x11a42f98a350bae 0x6ee0dd8d1e827b) (w 0x15ae5f4816d16f5 0x2d4a4b0c4651b59 0x317a439cd8d10e6 0x2bc6e14b7b8a1e))) (q (q (w 0x2bec627855297d3 0x1e5a57dc4cb0a1e 0x29c4264c4f8112 0x3ae45794c5f852e) (w 0x2bcc29b83d695e7 0x16ec0ea8d3b18ee 0x34ea1ebc50f0996 0x12a4227453795f6)) (q (w 0x36b62c88b5295f7 0xf5a355c6ab16a5 0x17ba1ebc7c10a6e 0x3ae42b284370c2e) (w 0x1bc42818c5d07c6 0x170c2cf85a31a02 0x2bca29bc1d50a2e 0x2bce2da86f1086e)))) (q (q (q (w 0x170c75e8617057e 0x145c5d188b903aa 0xafc57982bc9a03 0x145c45c81d50b86) (w 0x3504663864095e7 0x7542e18893158a 0x16cc2b283e71746 0x281c37885b518ba)) (q (w 0x14dc6808af30492 0x17cc43943e78a2e 0xcc3f987f50a4a 0x14dc1268af3061e) (w 0x1a43e887e50f7a 0x2e8c0ea85c3198e 0x145c1eb85371a02 0xd74045403387ce))) (q (q (w 0x30ca034c9e7043a 0x1a410181c105a2 0xf4037800d012e 0xcc6a081ef03ea) (w 0xfa45978ba303aa 0x1bc42da8c5d0aca 0x34045798249140e 0xce28b83d70a6e)) (q (w 0x3413b8025010d 0x46c0778d4903ea 0xcc0c38e470232 0xfa437885b518ba) (w 0x9242b28a07165e 0x145c45c81d51a02 0xb1a019c53715e6 0x145c29b88b9086e))))) (q (q (q (q (w 0x75401988e91a5a 0xce3e0851707ae 0x3a02034c1d119f1 0x1b7455240878c5a) (w 0x16c1b980af10da 0x156c1c588368233 0x61e20584c28237 0x1a6a0e0c8b51965)) (q (w 0x1aac14b424985e2 0xd7617685970b1e 0x2c421f3cdad052d 0x21144a543e985ba) (w 0x532205c5250e3a 0x168c2a941398272 0x1be421544c38b3e 0xbb465145378eea))) (q (q (w 0x28b422282c68aa7 0x1f0401987e307ae 0x3c1c26185ee8ab7 0x130e01985130f82) (w 0x1e0a2b2c65d0f5d 0x167c45c465d98fa 0x144c759844f1d72 0x18a43e0855b0952)) (q (w 0x1c42355c0330986 0x144c5cf81d90afa 0x3114261855b0066 0x15f46a047118f82) (w 0x326421b800d11d2 0x167c2da88b918ba 0x26243558c450e22 0x130c31b87c10a26)))) (q (q (q (w 0x2be221bc0fd0066 0x2243ca43cf879e 0x130c31b87c1086e 0x238400644378066) (w 0x754622828506a6 0xf5c3de82c70f82 0x10dc2ad8da90f82 0xf5e1268d4086a7)) (q (w 0x1fb221bc6570f59 0xcc261862906a6 0xd4e04487c08067 0x130e2e185131395) (w 0x31022adc1d11d05 0x11e425346ab8b7a 0x74412d81ee894f 0x20de06d8efe8e23))) (q (q (w 0x21b607e842315f5 0x81c34d8a3100a5 0x2244361829506aa 0x1ae441e88e50ce6) (w 0x2bc053818b0d66 0x31bc303405385da 0x20e4214869b16a6 0x19ac103847f108a)) (q (w 0x29744e888310cda 0x349c0178039021a 0xc5c18880530562 0x62c06d82ed1226) (w 0x1f4405780a704f6 0x19aa017c4e10066 0xcc06d8be51be2 0x1cda017c7d1005e)))))) (q (q (q (q (q (w 0xc6401940538622 0x1ef443686aa852b 0x20c66f88ee48e6f 0x387a017c02f0e6d) (w 0x1cde0b2817f1182 0x1fb407e8bf5005d 0xbe21184a90a2e 0x1e5c326ced70c99)) (q (w 0x145c65a87bd0c5a 0x132c45b8b7a90db 0x1fa22f0c5e10a2e 0xe042154873999a) (w 0x5e43c240e981d2 0x14f470148b785da 0x1d840e188630a06 0x22e62f989691242))) (q (q (w 0x28c12a8d330f05 0x1fa4320884b1a26 0xcc18d860b068e 0xbb43cb8a290fca) (w 0x18d46d487e29183 0x1e0a470cd251182 0x1dec47a86cd031a 0x1f8c4958c130386)) (q (w 0x63618d82ed0c6a 0x634320844b1181 0x1e5c1a3803311c2 0x70c495418d8c16) (w 0x17bc23987130fc6 0x1e5c019818d175e 0xff436b418d8a2e 0x1c4c69287e30386)))) (q (q (q (w 0x9ec5d785ef08e6 0x1fb466687e90066 0x11ce28b8797031a 0x349436bc3fd1061) (w 0x1f8c66687e90066 0x6343f684730c56 0x230618c8b249063 0x11cc31586d70fc5)) (q (w 0x6343f68ccd0fd2 0xf5c00648e18066 0x3b427e831914d2 0x1f846a8885f0872) (w 0x168429e861511c2 0x20c462085e50b3e 0x1fa4239862b0fc6 0x1e5c0c687ed199a))) (q (q (w 0x63628b80330b86 0x1cfc1ce8b430af1 0x3dac0d2840b0dba 0x1a42da8a5506f2) (w 0x1eb474e8e8b03a2 0x1494511864111b6 0x16f41a3856907fa 0x1ef432987e312ca)) (q (w 0xb4a034c5170b86 0x1eb474e81fd0aaa 0x17cc24088d711b6 0x1a43f488730fda) (w 0x349421185bd0fca 0x1e5c32987e30d56 0x145c2e1818d0f7a 0x1a42bd85e080d3))))) (q (q (q (q (w 0x1aac28b85c312ca 0x3852034c18d0f7a 0x33cc415418d9336 0x6343b088630e8e) (w 0x151c2a28b9f098a 0x117c23281c10a7a 0xcc13d83fd1092 0x70629284810be6)) (q (w 0x145c3e88bfd0fc6 0x27a2169c7ed0f7a 0x18dc38943d7991e 0x1f9416987e90bd6) (w 0x1be415a81c307ae 0xcb43bd87750d76 0x1fb4240882501ce 0x2ff43f187e110da))) (q (q (w 0x1e5c28b80690fa2 0xad601987bd04f6 0x354400689271af5 0x11245ad8bdd0b3e) (w 0x305c00643d78a2e 0x231441081d104b6 0x16f405f83051d3a 0x145c0c883d7056a)) (q (w 0xad603487d10f2e 0x259453285e11235 0x2ff43f185c30d56 0xe242a643d78a2e) (w 0x1f9426282d30b32 0x32cc29e8bad173e 0x1d9c3b588631122 0x1ef413d891d0ec2)))) (q (q (q (w 0x21b43f685f307ae 0x1eb401984e10fc2 0x2ff43f182b51b72 0x1e5c28b80690fa2) (w 0x17cc292886885a7 0x24a43f2853d0fd2 0x17bc51485e50bd6 0xad46dc82d30892)) (q (w 0x1e5c3e88bfd0fc6 0x1e5a034c0690a2e 0x17a215ac7e317fa 0x365469142d38b7a) (w 0x11ce19a8b2a87af 0x11ce23980ed1655 0xc146788a471ba5 0x13f60c8890b017e))) (q (q (w 0x1224196816d1755 0x25dc70e89728a8b 0x153637980328a8f 0x1ef22aac5ed0ccd) (w 0x2df46e9457b97f6 0x1ef42248cf1017e 0xe3c28240bf831e 0x188c2ae84f28b33)) (q (w 0x61e0cb818689e7 0x61c50d84070751 0x1aac3de4187832e 0x101e0698d14832f) (w 0x143e28784cb0aa9 0x1f8a2aac57f0f79 0x17960cb857f888a 0xabc7198e5b1bcd)))))))) (q (q (q (q (q (q (q (w 0x1bdc3b98ddb0566 0xc6c2f986c50d66 0x1a244c781aa8bd7 0x134c2f583a1108a) (w 0x17cc2ca85971666 0x165429284d10a4a 0x13462cb85eb0e3a 0x14f429384c51dd5)) (q (w 0x39847018a6f07ae 0x1dec560898f1c0e 0x1aec38e88450e82 0x134415786b30d6e) (w 0x36f429284910916 0x1fa43f685f30636 0x36c28b89e51962 0x1f443f187e10fca))) (q (q (w 0x170c27085550bca 0x1ef42de80690066 0x1f5422287d289a3 0x3f4211844e8aab) (w 0x18e474045e580d2 0x1ef42de84d10fc6 0x14f441684d289a3 0x13145298505034a)) (q (w 0x340eb8d51071e 0x141618288c51042 0x14146dc896d1a2d 0x1f941fe852502e6) (w 0x3f422785e10fd2 0x1344254819700d2 0x1fb474085170986 0x130e3de85bd010e)))) (q (q (q (w 0x2c1a282c6f30fd9 0xabc1b686b902ca 0x17922f5c30f11c6 0x17960cb84d10952) (w 0x101a2f6c4c30fa1 0xd3c203c6c70cde 0x10400688c505ba 0x2c346348e7d00a2)) (q (w 0x1ef42e185bd03a2 0x17b418d80690316 0x145c52887ed0066 0x75c2cc465389a2) (w 0x223a2ccc517001a 0x43c591866b08ee 0xe3c0fa8051007a 0x14f42be800d03ae))) (q (q (w 0x30c05d844f0b32 0x3f43298e9d0146 0x259425481970b7a 0x1a40c587bd0b86) (w 0x1fb401985ed0636 0x15f6268851714a2 0x194e32b8d51089d 0x199e74e855d0c81)) (q (w 0xc644e946538ca6 0x32401e81f5049a 0x12a4320861509f2 0x28c32b844f0316) (w 0x16d42d984fb0cce 0x3f401986530b5a 0x130c25481970b7a 0x145c2e187bd12ca))))) (q (q (q (q (w 0xf603484d10afa 0x30c05d8599089d 0x65c3de806901fa 0x1c2a061c4d10952) (w 0x11dc1fe84b50816 0x10c431387f30fe2 0x6946a382dd0c82 0x29544df82a30402)) (q (w 0x16b42da80c31d3a 0x1a40c5803d173e 0x134425481970b7a 0x1ef44b285e50986) (w 0x1f442be85170b86 0x194c5d6403d8986 0x16f403480fd0996 0x130c26884a9032e))) (q (q (w 0x145c2e187bd12ca 0xcfa01ec03d0afa 0x144203433f8c2e 0x8f416e81f5069e) (w 0x16d474e82a303a2 0x62c19f8b9f0186 0x170c28b89650bda 0x16f403480330556)) (q (w 0xc3c26184d10f7a 0x17cc4ba403d807a 0x1fb43e887ad0636 0x130c01e8033199a) (w 0x17840cb40c389a2 0x145c2e187bd12ca 0x1fa451187e4832f 0x1eb426880c3032e)))) (q (q (q (w 0xf626187d1007a 0x1d94101855d0fd9 0x30e29e80330592 0x65e11382330e5d) (w 0x16c33189bd0155 0x125411c40ab815e 0x19cc4dc423d8fde 0xcc13d886b0d5a)) (q (w 0x1a40bf803d015a 0x2f0461a87d08593 0x19cc05687e30fc2 0x9ec164886b0d5a) (w 0xb260348033007a 0xcfe08680a71695 0xf413d8b3700d1 0x314c361883d0066))) (q (q (w 0x1f4414a803d00d2 0x96c76d8710852b 0x2f6a203c1fd03a2 0xa4416e89f91bc6) (w 0xf458587ec8863 0x387a261c03300d2 0x36643a244d18c5a 0x14f40ca80d30ae6)) (q (w 0x2d4426883fd0a4a 0x167c39b89f90fd2 0x145c0438407199a 0xcc01e82910f5a) (w 0x1f94261862d00d2 0x3b4c58589288987 0xf403480330b86 0xb2414a84c3068e)))))) (q (q (q (q (q (w 0x130e1378b20852b 0x12fa27dcbc10fc5 0x22e444d845d02ca 0x1f4413d82ed0636) (w 0x8e221ec43d0192 0x167c2d0843d08ee 0x170c28983b90c6a 0x111401e80690066)) (q (w 0x1db407f8ee68473 0x14944258ac1130e 0xbb418d87e50fd2 0xcc2f982390fa2) (w 0x8e627d803d00d2 0x1fa43c187410ea9 0xbb41a786c90fca 0x61c18781650fa2))) (q (q (w 0x2d9423784f3097e 0x1fb4315849f0236 0x1eb4222803d0472 0x70c638411b89f6) (w 0x46e08d87e2830f 0x46c3f184451451 0x46e3f082c9052a 0x62c06983191135)) (q (w 0xa5604387ec8473 0x257433580391229 0x35e06b8057021a 0x15cc2bc822d11f9) (w 0x21143a088df1baa 0x149435986b711ca 0xee65a5810c8593 0x10d221ec4d10a09)))) (q (q (q (w 0x72c35982c9072e 0x15c32486510d16 0x2ac292810d0212 0x17d41e6439784f6) (w 0x237c50e83710b1e 0x19ac4728845086a 0xe5a1b8c5250cda 0x36c1b88109014e)) (q (w 0xac41178de4872f 0x2104084866b107a 0xf3613d8003014e 0x10a429383ef0319) (w 0x349c1c08e3301ae 0xac479a822f1ba2 0x211441e88391aba 0x36c336866b0e3a))) (q (q (w 0x35e13d80ab0a4a 0x1acc164871d1441 0x1924328868b0396 0x43408480570526) (w 0xbd417283cd01ae 0x9ec27080ab072e 0xcc034811b01b6 0x21fa055c525007a)) (q (w 0x145c0178c650902 0xff408d80690066 0x30c17a81fa81af 0x19ac472886317b6) (w 0x1a2c32481090cda 0xb452681cb1522 0x70c1178b8b0a06 0x170c2708d5d0562))))) (q (q (q (q (w 0x36c211803d04f6 0x145c01980690236 0x1fb2016c4cb0b76 0xcc3ea8087047a) (w 0x16ec08d842300d2 0x3b4a043c03d05da 0xbb404387d10c72 0x1362043c03d0b86)) (q (w 0x8140d2850f0a72 0x29c043884d1292 0x19cc086810900ae 0xb435986b911ca) (w 0x15a401980db04f6 0x35c28b80690236 0x132c2dd803d0156 0x46a016c0ab0fca))) (q (q (w 0x16ec14a80878a9a 0x30e1768eae8157 0x1f9405580d78fa2 0x1a408d803d0066) (w 0x1a40e0802e8157 0x1dfa017c11b007a 0x27e413783711b32 0xc3c1b3836b05ba)) (q (w 0xa4426784071aba 0x2394218843c831b 0x18e4203818d0d66 0x594019803d0522) (w 0x133c034811b005a 0xcc06b87e30156 0xbc01e811b00d2 0x3c4a016c5170156)))) (q (q (q (w 0x1eb4017c2f702ce 0x1812019c2911bc6 0x1f8a01ec2f51cba 0x21c3f640699616) (w 0xb601687e9199a 0x16747608e4119cd 0x280a055c49f010f 0x2ca430e83a307ba)) (q (w 0x219455f40d7996e 0x64c23a411b982a 0xe9c1d184bd0982 0x18e40cf8866831b) (w 0x34744528d6e8383 0x8f617681cb8642 0xcb435d877b1add 0xc4430142959802))) (q (q (w 0xe5e2e289f286e3 0x1ef2182c3050f79 0x126c65b43cd8a8e 0x30521eec02d0b82) (w 0xc0c150440792ae 0x122420341bd837a 0x3a7c58989cc8863 0x14fc5414435838a)) (q (w 0x213429686e8887b 0x2a40588c870c96 0x2f6c304858f0bea 0x9ec17b8c83122e) (w 0x1d44422875b0d5e 0x245c1e289de8937 0x1d3c41c82f70936 0x65413a8078878b))))))) (q (q (q (q (q (q (w 0x186c0ac885a80f3 0x130614688d0897f 0x134602d80af0215 0x1a6404280410c49) (w 0x23da020c04700ee 0x30e457140478912 0x13ce1bf8966810b 0x1d3c35d886310a9)) (q (w 0x2ef227dc31b0eb6 0x14bc65c450f8632 0x145e66b8cd88a27 0x198a293c45f1ab1) (w 0x11fc6bc45479696 0x9f411488188a9b 0x117c62983550b2e 0x20e436582971b02))) (q (q (w 0x19ac33988e50cb6 0x15f60c582ed0cda 0xa3a2ccca610f79 0x1ef2147c3a70946) (w 0x15f408742898512 0x117c4be457d8316 0x381c45e45c38bea 0x9f455f8c5e8bc3)) (q (w 0x17962f9899b05ca 0xd545a982071c55 0x214a2f6c2e912be 0x1ef22fac4f70c66) (w 0x6bc3de43098612 0xa8615087bc835f 0x1ef2152c2a50f79 0x207c3de4603903a)))) (q (q (q (w 0xa8e15187bc8c2b 0x1ef217ec2fd0f79 0xa9c3de43038606 0xa7e14f87bc854f) (w 0x1ef230bc8210f79 0x2e43de40bb8176 0x30606087bc8173 0x1ef22dec5bd0f79)) (q (w 0x6d43de45bf8b7e 0xa1614287bc836b 0x1ef2186c2910619 0xc043de4287850e) (w 0x6de0db87bc8603 0x1ef214ec29d0f79 0x268c3de461b920a 0x199e4a987bc8ca7))) (q (q (w 0x1ef2345c9b50f79 0x2a7c3de4699929a 0x1ab654087bc8d57 0x1ef2364ca050f79) (w 0x29ac3de46f794f6 0x1c4e50787bc8e23 0x1ef2397ca670f79 0x294c3de474592e6)) (q (w 0x1ce639c87bc8e8f 0x1ef23b5caed0f79 0x2fac3de477f950e 0x206655087bc8fe3) (w 0x1ef240ecbd30f79 0x2f1c3de481f985e 0x20ae65287bc9043 0x1ef2416c8610f79))))) (q (q (q (q (w 0x318c3de415182a2 0x110622087bc9063 0x1ef2424ccf10f79 0xa44005484b96fa) (w 0x215664887bc8017 0x1ef2141c2830f79 0x28043de485f9c1a 0x219673687bc90c3)) (q (w 0x1ef2434ce1b0f79 0x390c3de486d9cea 0x223e71f87bc90e7 0x1ef244dce3b0f79) (w 0x50c3de48a59712 0x226644c87bc8287 0x1ef245cce910f79 0x23143de48d19356))) (q (q (w 0x238675387bc918b 0x87a474cc330f79 0x90c3de421f8522 0x86e10d87bc8487) (w 0x1ef2148c9830f79 0x27bc3de48f791f6 0x230e46187bc91f7 0x1ef2024c0490f79)) (q (w 0x1d0c3de41db83b6 0x241653287bc8e87 0x1ef232bc6570f79 0x24343de409b8136) (w 0x243669b87bc9217 0x1ef2489cb1f0f79 0x26843de49159a3e 0x246e58087bc922f)))) (q (q (q (w 0x1ef2490c9cb0f79 0x6ec3de45a98b52 0x10de21b87bc8377 0x1ef21f2c3e50f79) (w 0xb4c3de41bf837e 0x13f627e87bc85a7 0x1f9a0dec1bd0f79 0x249e3f587bd805a)) (q (w 0x2e32495c447051d 0x2f4015400b8016 0x2f602e8b688057 0x37441658ac71bad) (w 0x211452c8d4f0aea 0x2f3c3ab87410ea2 0x37ac3a78863112a 0x1a52165c5f30bb2))) (q (q (w 0x176a34ac48f092e 0x12ba24dc4690936 0x224424d847f078a 0xf1623485db0eb2) (w 0x126e2ff82870b71 0xc061438301054d 0x1c82124c2e30491 0x235a2dcc2f5034e)) (q (w 0x21141f348d78b1e 0x21c460a43e791ca 0x252e2f98d7290e3 0x1bcc3f0494d8502) (w 0x255e6cc8ada92a7 0x18724afc19b1425 0x17f62e585fd0946 0x350c06a802f0f81)))))) (q (q (q (q (q (w 0x27f43f082c70f5a 0xbe3f182b5088a 0xc3c41f85eb1891 0xc1c5dd83651b32) (w 0x7f439b80d30066 0x160a15ac27b03fe 0x2ee40e1853d043e 0x39c1bf84831106)) (q (w 0x1f9426382b51a4a 0x3b4c3bb81fd005e 0x9c428f85c1120a 0xbe49386310fd6) (w 0x38644678433058d 0x3aac1b2421f866e 0x34c0178033115e 0x147c13884231a4a))) (q (q (w 0x168c10f87c1120a 0x3b4c3bb8cab0b3a 0x1fb431887eb0b82 0x14f40738bb88067) (w 0x17045e1861f08ee 0xad40178828856b 0x1f0401987e106fe 0x16742d184c7043e)) (q (w 0x3b4c65587770fca 0x1fb42e089270c62 0x1a4692402f8fd6 0x241401780830bde) (w 0x108c31b85d50a3e 0x346437440338b8a 0x1a605780ff0c96 0x3fe5bb80f30b51)))) (q (q (q (w 0xa920cec19d1095 0x34aa10fc59b0b56 0x1b2410d42b5893e 0x174c43682851932) (w 0x4e609c81528437 0xf6a0a9c1ff060e 0xe8e1d183a708ea 0x127c27b83bb10f9)) (q (w 0xf6e012807a8777 0x11d613d82eb1649 0x181c5a983b70a61 0x87c169453185da) (w 0xb4e53a8a26843f 0x2a2a2d4cda31029 0xdc426f45eb88ba 0x137e39f875486e3))) (q (q (w 0x241a30ec28d13f5 0x9c40c88ed91daa 0x3f46928bbe8d93 0x20a40d7829e8e6f) (w 0x8cc11b8b3c8e7f 0x20fe02385da902b 0x4aa425c2890545 0x198c4cf487d91b2)) (q (w 0xa5c2c886048cc7 0x241e17b87a89107 0x259617b84690cb5 0x25b606a80d30f85) (w 0xa7a2d3c5a715f9 0x76c15e4973987a 0x260e562876a83b7 0x20e439289590849))))) (q (q (q (q (w 0x109623f8541070a 0x339a09ec4810279 0x18bc25049598b36 0x262624485fa8943) (w 0x11d618c80e708e9 0x25224d0c44b15e9 0x111c5bb49a3840e 0xe5c20e83929357)) (q (w 0x2f3a1cbc5c5088a 0x109c7ad432f865e 0x10762d78439097a 0x109e24784970741) (w 0x26d656382271859 0xe5e01683a7072d 0xe9e4a8803510b5 0x2124dcc31b1899))) (q (q (w 0x19a2042c3c705da 0xc1414f46698a7e 0x84e10984d6937b 0xa7a24cc4990751) (w 0x36c41744d7836a 0xc0498f36905f 0x5ac23a400384f6 0x218c75089508127)) (q (w 0xafa195c32b107a 0x20f614285cd1132 0x37ac6e6831f1a21 0x218c29f8d6f182a) (w 0x1d44422898f0e9e 0x12441e8498f8be6 0x218c41c83c90a92 0x15262448dae87a3)))) (q (q (q (w 0x26fe5e58cc91919 0x269c48649cb9666 0x144430d851118ce 0x140c75b8506921b) (w 0x111c0cf8cd08a0f 0x1f0441287ec934f 0x22d645a860e93a3 0x21143ad86cd1afd)) (q (w 0x274e3ac88910ea2 0x20aa4efc1c71a79 0x269c3f149e58c5a 0x324d3c7e10182) (w 0x279e223819f1092 0x172c6218ccb196d 0x1f844f387e293d3 0x19409449a7934e))) (q (q (w 0x167c2da82a293cf 0x27ce09a8dde93df 0x28063d48c230f75 0x1f8c0cf844713cd) (w 0x269e3f089a701e2 0x26f2421c8430fd9 0xa2415249bd91b2 0xc0c0dd49e78172)) (q (w 0x3cc19b876a8377 0xc3c57587ec9407 0x1f04079876b066e 0x66c58e88888ed7) (w 0x15144074a0582ca 0xcd2503c7cb0f6e 0x17fc16d8121013a 0xd8c45681e7050e))))))))) (q (q (q (q (q (q (q (q (w 0x26f426b81af1052 0xcd646c83050322 0x26cc1af8cf50c4d 0x135c41489130866) (w 0x6ec0da806b19a2 0x172c07680f1001a 0x15841c94433914a 0x172c31384430aba)) (q (w 0x11dc67f8b308ac3 0x158422d8136941f 0xbf44d98359141e 0xd66006881f083e) (w 0x6bc0f3882906c5 0x1ac0368359053e 0x36e4219812100ca 0x13320f3c8a5066a))) (q (q (w 0xa1c2e5849b09f2 0x321402743598bfe 0xd642d9842f1aa2 0x13e2ff85cb0c4e) (w 0x13a09ac4a30269 0xa1c15081df03d2 0xe341c78562809f 0x189c02785a10886)) (q (w 0xa1c2ff82db026a 0xd8c456825b18ce 0x16dc0de404f8b96 0x13429084430b7e) (w 0x6bc30d81ed03ae 0x1754414861906b6 0xd7c72c41358b96 0x4d402789b3053a)))) (q (q (q (w 0x3407880650252 0x22940f380c10172 0x59467d404f866a 0xcd46dc804f0336) (w 0x310c6dc8a0e809f 0x6bc09ac95f1472 0x47468441bd809e 0x21a41ab8241053e)) (q (w 0x1d6444884b108ee 0x36e450985d702ca 0x23c44de81ed0a2a 0x13c1388a03037a) (w 0x385a0dec9a70fc2 0x4dc1c983330bfe 0x47c21f8c5117e2 0x107c40f8a131472))) (q (q (w 0x6f4032800d01da 0x269c02786310b96 0x6ec09a411f8fc2 0x269c3f0804f023e) (w 0x218c421876a809f 0x13c3f085d70e9e 0x1224484404f934e 0x54208fc5f307d2)) (q (w 0x23641828191103a 0x1174254863d1b72 0x14945b187e6826b 0x10c440041bb87fa) (w 0x24a401683fd0376 0x13c3f583471056 0x6ee3f487e1134e 0x11240dec5c51d91))))) (q (q (q (q (w 0x17cc2a287cc83af 0x75c408821b0f72 0x6ec2df81b7137a 0x6ee3f089a7009e) (w 0x4d46dc844909f9 0x4d64d387e10376 0x4d43f585c51209 0x238a09ac04f0fc2)) (q (w 0x6ee1b68367050e 0x1c420efc0b91095 0xa1c16d41e781e6 0x4d44f287ea83d3) (w 0x182027c04f0fc2 0x30426b40618336 0x16742d882a2826b 0x1fa46dc88608437))) (q (q (w 0x28fa120c7e30fca 0x31fc26980c90b26 0x177c29287510e3a 0x6440278423034a) (w 0x284c3f287e90fc6 0x15ec14f82830322 0x346a14ec2a30b7e 0x90216dc7e9035e)) (q (w 0xa0c14e82db0ad2 0xa7615185bf053e 0x20a41018a5706c9 0x18b4199c1af05b7) (w 0x86c22087eb050e 0x15ec3f54335853e 0xcca19ac33506af 0x110410d82870c62)))) (q (q (q (w 0xcce14f8335053a 0xa0c19987f10481 0x2aa41ed4333866a 0x11641b1814d104e) (w 0xd664658619074a 0x189c414821d02a5 0x13c211819106b2 0xa7c141821b0882)) (q (w 0xcd414e8289050e 0x8760d7882882a7 0x1f8a0a9c1530665 0x64419942838906) (w 0xa1c101823f06c6 0x6bc0a98335053a 0x54e14f821d053e 0x1edc2f98469140d))) (q (q (w 0x1f3210ec80f0ff6 0x28443e4423f904a 0x36da11fc23f005a 0x8fc3bc88911b72) (w 0x8fe02784811d2e 0x1ff4144c02d1d75 0x8743f6804f047e 0xa141ab423f82a6)) (q (w 0x8fe3f88241047e 0x941e084c300f5 0x20740ff8151029a 0x960c8829f1196) (w 0x24945c685e3182d 0x135c47488ad001a 0xf942de80250322 0x54c31e857b050e)))))) (q (q (q (q (q (w 0x1f02012c23f004a 0x5363f6807b99fa 0x8fe02781518fd6 0xa1465d890f1c15) (w 0x54c2bd823e853b 0x232c31c823e8667 0x135c14e8333050e 0x1104012819f035e)) (q (w 0x1132012c153053e 0x54214ec04f0846 0x2e34092800d01d6 0x840a9804f053a) (w 0x18dc0dd4021853e 0x8471c41bb8af6 0xa7c02784230376 0x54c0a84021804a))) (q (q (w 0x15120ddc285009e 0x17cc3e687b908d2 0x3ac26b800c853b 0x49c3f5814d16e6) (w 0x110421181bb089a 0x382a0ddc04f02a6 0xa7c2208285035e 0x13c0a9814c866b)) (q (w 0x840dd8117066a 0x1ff414e8810829b 0xcd40c88153029a 0x8601081bb022e) (w 0x17cc4ec8db91755 0x11044828020822f 0xa1c1994021804a 0x67c31d81431196)))) (q (q (q (w 0x8614f80250042 0x13c319863902a1 0x112c731821e804b 0x9411f819f17fa) (w 0x2e3a012c19f1136 0xa0c6dc814d81ce 0xb7402787e30f82 0x941b58165060a)) (q (w 0x54601083031052 0x33fc3d881690f0d 0x54417e88ac82a7 0x251448f41518042) (w 0x1e0c6dc85f30902 0xb7402787ad0fda 0x54401287e3060a 0x5b408b41698042))) (q (q (w 0xc3c3f187ad0fda 0x108c0b4819b0e8a 0x940108305009e 0x23d471c411782a2) (w 0x66c027842300da 0x9d41b58345145e 0x8417e8305043a 0x66c08b8151004a)) (q (w 0xb746dc8b0e822f 0x5320b4c04f060a 0x5a43e787bb08d2 0xb74027842313b2) (w 0x54c0a887e3060a 0x841828025022e 0x53601287e2822f 0x6dc39c8e5901f5))))) (q (q (q (q (w 0x13c2118c7f0482 0xd841af8025060a 0x45c31889b30c5a 0x11a42b540258042) (w 0x1f343dc848301ce 0xb74027862d004a 0x5340108117060a 0x45e2f98544804b)) (q (w 0x36e43f687ad0f82 0x5340128021060a 0x53662787ea804b 0x23ac2cd89171221) (w 0xa1401089b3192a 0x1c943604021804a 0x175c1bf874f004b 0x226c3f487ed0a7e))) (q (q (w 0x50e027819f0286 0x50c3e080e716bd 0x226c3f64143809e 0xd0a0a1c19f0286) (w 0x1fac3f6844b0b7a 0x2efc3f441518286 0x50c3f5844b02a7 0x50e0a187ea82d3)) (q (w 0x70431c88e10fc9 0x50e0b481510286 0x1fa4064816d1705 0x28143c18a1300c2) (w 0x20b446d84690306 0x50c3f18423089a 0x18601087eb009e 0x1fac030813d0fd9)))) (q (q (q (w 0x843f188db068e 0x45a030c04f0286 0x1f8c46d88d91b72 0x18404487c10286) (w 0x47445241178042 0x45c3f6892911fe 0x841a380610b7a 0x45e14282d880c3)) (q (w 0xff46dc8283095d 0x175c3ac88910fc6 0x1f94032890c823b 0x67c44d87ed131a) (w 0x236c46c85d7023a 0x1843f3804f124e 0x141208ec021105a 0x4743f4819f1426))) (q (q (w 0x13c41681170f82 0x50e03080210fce 0x257c4318a110fd9 0x60c2eb87830e9e) (w 0x249c46d81430fc6 0x1f9c08b87c1009e 0x4743f4882d00c2 0x57c5e140218042)) (q (w 0x16745d2404f8c5a 0x202030c02d192e 0x9ac645808f07be 0x206033819b03fa) (w 0x45e23884091a89 0x112401680ed1709 0xc3c0b28d4c823b 0x208c19885831326))))))) (q (q (q (q (q (q (w 0x13543d684810a7a 0x349436487e31b66 0x2efc28f8ea504e2 0x18dc07e8021005e) (w 0x175449387e50fd2 0x14dc508402f899e 0x2ff43f1848101ce 0x1f9428485190fda)) (q (w 0x1fa439b837f005e 0x2243e085d5124e 0x170474b87ec805f 0x1f8401789271da6) (w 0x2ff43f185d503ae 0x2ff43f182a90a3a 0xd1c0eb851d0fc2 0x50e01785d5124e))) (q (q (w 0x29fc5db841713bd 0x7437c8729085a 0x1e0c03e867b0cfa 0xeac0488d6d00da) (w 0x11dc073800d040a 0xb4c18788af0752 0x1eb400583a301ae 0x3b5c1ee859d06d6)) (q (w 0x1fb42e088ff00c2 0x23bc3f188670896 0x108c2b4802d068e 0x2243e0802f06fe) (w 0x249c0a187e50042 0x19343f6400b8baa 0x84017800b1d2e 0x12ca005c5d5124e)))) (q (q (q (w 0x11dc17b816d108e 0x3b5c0438db90f5a 0x171407e8d25005a 0xff400587e116b2) (w 0x50c3f280210a4a 0x17cc515401d805e 0x14941fe801d0fda 0x249c0a187e5005e)) (q (w 0x2ac3f6401d8baa 0x7447787e310ce 0x1f8469285c516b2 0xb407e83470016) (w 0x249c0a187e5005e 0x1524017400b8baa 0x175449381430fca 0x24a42f986390fc6))) (q (q (w 0x3392005c3470016 0x2fda00ecd030d1a 0xea42528f5d0b5a 0x1d746ce8515077a) (w 0x154431885fd04c6 0x1861138d26805f 0x140c1bc81c31b05 0x61a03ec0db0a02)) (q (w 0xc3c55a82b306f2 0x154406d807d0b4e 0x20e43ad86bb0b92 0x22cc498407d8e9e) (w 0x3cc37b40d78c3e 0x54622385f48287 0x380c0afc3d315f1 0x251a0b4c591138e))))) (q (q (q (q (w 0x2d8a0c3c46902fe 0x3d120cdc52908ca 0x2f641d381bb802e 0xafc0e6868a8383) (w 0x2acc09c421d850a 0x1de0ff830900ee 0x80c006809d03d1 0x73403b86170436)) (q (w 0x226441e8615043a 0x1de3c785cd10e6 0x23b413381af135d 0x1dc0e98063057e) (w 0xa140b581750efa 0x1eb2031c5cd02ca 0x90c3d6407782d6 0xaec10e87ac813b))) (q (q (w 0x1ac48a81211cce 0x59414280c1036a 0x22643d641398b9a 0x3ac05c85cd0c2a) (w 0x5ac47b8139001a 0x1e6a031c17100c6 0x1e0a09cc17902e2 0x1f820bac06d02ea)) (q (w 0x3cc03187ed18c2 0x23640b281750242 0x4ac22587eb00ee 0x59403b88d902ea) (w 0x5d60bc89ce80ef 0x340ba816b0139 0x27603b80ef01d6 0x1ec446c806d0241)))) (q (q (q (w 0x2740b5817902ea 0x5c43cb816500ee 0x2761428c9880ef 0x1f8a0bac50f0f81) (w 0x30e42e141e9907e 0x87e0b98be0843b 0xf72021c043048d 0x16ac15c42278c56)) (q (w 0x90e2e58c72847f 0x1e2123c5cb051d 0x19c0154079881a 0x19e22383ba8057) (w 0x982131c02d1821 0x18bc4b84261832a 0x9d62e5892a84d7 0x20207fc02101fd))) (q (q (w 0x152c5e24007800e 0x21e2cd80868103 0x26d2055c5cb0155 0xbb41f3428f845a) (w 0xaa62e48506853b 0x13fa15cc82913d1 0x8bc0cb42d38b92 0xb661c283d0832f)) (q (w 0x373a17ec5290a75 0x169420e420d841a 0x363c6618d1c8613 0xcce18d80d302e2) (w 0xcd64538cc3069d 0x7d21a1c45f1559 0x32c5a5434584e2 0xd6657b8a7e86af)))))) (q (q (q (q (q (w 0xd6e2e68a8f057d 0xc321b0c3ff15dd 0x18d4667436785a2 0xe3617689da870b) (w 0xfca1d1c5c11951 0x1a847b1825908ca 0x29c324864b0caa 0xbb410e8e05015e)) (q (w 0xe9662982290316 0xacc140823302d1 0x30e44e94169855e 0x12dc1e38751108a) (w 0x1cea159c7591122 0x2d145ce84171bfa 0x20e466b837f0e4a 0x380c6ff81688757))) (q (q (w 0xa620b4c5f30636 0xeee057810b0026 0xef60358c450019 0x321e0c5d31ad5) (w 0x127424c43c783a6 0x18ec28d858a87a3 0xf6e204853304e2 0x22a1eec5411681)) (q (w 0x275a01dc08f0076 0x164c06d8bd109ca 0x95c2948dc087bf 0x193c382869f08da) (w 0x278c09443e58d36 0xfa652d83e79ada 0x287a1f9ca0b018d 0xaf4161830f0b6a)))) (q (q (q (w 0x17440ea850b0192 0x2e84206c8631072 0x1f02216c495083b 0x1d6c35d842d0e2e) (w 0x10343a7442d8bae 0x10c621687e6885f 0x10c6218849510e1 0xa5c219c0170359)) (q (w 0x7ec172827d156e 0x6e40f7443f8d06 0x3cc4778a268373 0x216c0648a268883) (w 0x116e190861088b3 0x309460a8deb0d29 0x218c3a888450a7e 0x11b62f985d90e9e))) (q (q (w 0x11c60e980f70579 0xf9c2e98b6d0019 0x1f0407984411332 0x37621f3c7e311de) (w 0x32463c42e985d2 0x29c13f82988883 0x28609980a08933 0x315a099c1d50781)) (q (w 0xc6469a449b951a 0x5ac4e28144893b 0x14742e086a88947 0x130e13981f68967) (w 0x3be07781d318b5 0x2aea266c3371305 0x1d3c35d8863135a 0x135e2ec832d0eb6))))) (q (q (q (q (w 0x35d208dc2f70235 0x29dc30984770386 0x139629f872510c6 0xf040fa828b1c45) (w 0x237457888508517 0x218c0b444f990c6 0x1d443a786bb108a 0x30439741698eb6)) (q (w 0xef60ea83bc89fb 0x13fe0fb8ec303e5 0xaf41618a7103e9 0x1a4424a84f28a03) (w 0x116c2ed45058742 0x75428a81f48a0f 0x1e03a80068a17 0x34132806b0361))) (q (q (w 0x16d42db828d1266 0x341407781d50b46 0x6c00c823480eb 0x6c61728b748033) (w 0x16c42da839113d5 0x3bc0ea81fd0402 0xcdc2e480751a0a 0x8067928ce880eb)) (q (w 0x2b4a1c8c0eb0981 0x81434981fb075e 0x8042a788ed0e6a 0x28f429e841707a6) (w 0x1d3c1bf896f018e 0x1d643718751108a 0x279c00642018bae 0x7ae032806b03d6)))) (q (q (q (w 0x205c0ae81590e95 0x176c3a78839018e 0x34476877e875f 0x7ca260c1b5035e) (w 0x341c0f745018a02 0x152c44f4533857e 0x335c5a54537863e 0x22546fb85848a77)) (q (w 0x131c504860f10de 0x69c26945418be6 0xbd429789f10a5e 0xf5619b83d4834f) (w 0x7da297c33708e1 0x73c01f8203035e 0x15160d781ee839f 0xd6e2ac81cd06b5))) (q (q (w 0x156a1b2c73f06c9 0x10140c645498a2a 0xe7444083aa831b 0x28343718b3304da) (w 0x1d6438e88390e4a 0x131c1bf87510e9e 0x2644bf823a84db 0x1c15c40998aa2)) (q (w 0x19c23983a90826 0x127c0a8844709ee 0x8ee0d083cc800f 0xea215cc19f06d9) (w 0x19e033815104ea 0x7ba0a8c19916f1 0x10141d441cf839e 0x145413885891262)))))))) (q (q (q (q (q (q (q (w 0x7821b6c5511636 0x45c1d443ab8192 0x45e0cf8a191436 0x101607580b90e85) (w 0xfa6142871307d1 0x1d0c42f80c1078d 0x1d2a060c5cd080a 0x194477d43c7918e)) (q (w 0x1754321441387c2 0x153e0368b9289ef 0x8745748a331bc1 0xbb40bc8cc906aa) (w 0x3cc6ab82050fd2 0x1d44422875b0d9a 0x1f442ef87591122 0x1f822acc7e30f82))) (q (q (w 0x1d6444887e91cd2 0x15643f187d10bae 0x4d410b81f68ab3 0x4dc40f800d00d6) (w 0x6bc2df88b90a42 0x79c04e80c103fe 0x4de2e580f30286 0x13dc2ea82430f82)) (q (w 0x33dc3f041ff8ab2 0x1dc3f182178fd2 0x15640ff87d10f82 0x2ba418e89be83ff) (w 0x1e5c5198c530bda 0x1d6c35786cd02f2 0x1d644488751108a 0x1f8c3e882438bbe)))) (q (q (q (w 0x3c0c1d044f783fe 0x2ba423e8cc50ab3 0x1fa445d8a331992 0x1d6436688910f2e) (w 0x1f4403b85df0eb6 0x7fc3e084f70fc6 0xfce0e183f283ff 0xdc2104c2091bf5)) (q (w 0xbb461b4371802e 0x1d6c35d84be89ef 0x22242ee87591122 0x7fc27b87d0897f) (w 0x6dc29044f78fc6 0x22f20fac1ed03ea 0x7d40e18cdb08ca 0x954229878300da))) (q (q (w 0x12dc1268253049e 0x302461b8cc91176 0x1aec36685d502f2 0x177c3ac88910eb6) (w 0x7fc27b87e907fa 0x99c0f641f58fa2 0x7d60fa87e284ab 0xcd618c80d30669)) (q (w 0x62c60483190df5 0x1d6c36687970fd2 0x1f440fa81ff0bbe 0x307c5aa843889ef) (w 0x172c31086230b5e 0x1f5419a879a8873 0x4e42eb875b0d9a 0x7fc0fa84f70faa))))) (q (q (q (q (w 0x9cc03681f683eb 0x45408883e883ff 0x16fc41880c1080a 0x2ba44df41118b9a) (w 0x367c519834f0452 0x3cc6ab820505da 0x30dc3e0411582f2 0x1d6c36682ed022a)) (q (w 0x4562eb87591122 0x22e453e8db9154d 0x3040d781c30b42 0x79c03b890b0fca) (w 0x172c08880f30286 0x73c07c81f68183 0x236445c830104be 0x6dc2df89e70a36))) (q (q (w 0xb5415984b08287 0x73e3ac88911b72 0x1b9c1a7851313ed 0x1b341d0869d0492) (w 0x175c3a8871d0eb6 0x2b4c56889ca84bf 0x2d459c825f08be 0x73c0a187e5098e)) (q (w 0x1c743ad86cd1466 0x1d3c3928751108a 0x5e42eb87591122 0x224408a80c10f82) (w 0x175c3a787590e4a 0x1782060c7e703ea 0x36442938b450e66 0xdfc2f68a330a9a)))) (q (q (q (w 0x21143ad86af0d9a 0x22443a787250ea2 0x4560bc85d70eb2 0xa143f282831449) (w 0x1f0212fc5cd0222 0x1d3c08a825f1be2 0x182c06087e10bae 0x3063f381f50ad2)) (q (w 0x11dc0648b0906c1 0x19d45ae8c0f00ba 0x177c3ac88910eb6 0x1a4c42b843e822b) (w 0x87411482590d42 0xbb46298d9f0bda 0x1d6c35786cd0316 0x1d3c3928751108a))) (q (q (w 0x97e2ef87591122 0x26fc17885130dcd 0x2ba43f284c7016a 0x1b3404e84371062) (w 0x1c943a8871d0eb6 0x1d644488a330e9e 0xcd43e042b38bbe 0x4ec08a825f0566)) (q (w 0x7d42b48a33039e 0x1e5c0c585d508a2 0x1d64448875b0d9a 0x97e3f380c10bbe) (w 0x36c44e984ab1e71 0x1ba41cc82490d9e 0x28cc2938b450742 0xdfc66b854d1b22)))))) (q (q (q (q (q (w 0x1b8c448825f0fc2 0x1d3c3ac88390e4a 0x3043cb85df0316 0x7d42b4860b0fce) (w 0x7d61f686f48183 0x1f4212fc4bf095d 0xcd2060c7e30182 0x1d6c36682b382e2)) (q (w 0x342c07c812a8603 0xcd622388d90326 0x2b84129805b07c1 0x5c43a586e715b2) (w 0xf84660869687d3 0x16dc0b283c6880b 0x111c07989ab1b16 0x48c0b28c1a878f))) (q (q (w 0x1f0438c80a3166a 0x29cc22389fb078e 0x1d6c35d85cb093e 0x2bc20241238bb2) (w 0xc4c18e85ed014e 0x1abc366817107d2 0x17643a888450eb6 0x1b3461487e9078f)) (q (w 0x48c3cb85d90eb6 0x221c3e0440585da 0x9d419a81370f5a 0x101424f85d514e6) (w 0x1f9209bc0c10fa2 0x1a144188d930816 0x94c1f48dc50146 0x1d4403b874b06aa)))) (q (q (q (w 0xfa62ef875b0d9a 0x1b341f48c2b0f81 0x4dc3cb85df0eb6 0x3043e884050fd2) (w 0x29cc19a82d4826f 0x369c14f4335893e 0x27444784370fca 0x1d4438e82f302ea)) (q (w 0xb7419a87970bbe 0x1f440608405026e 0x35da09bc7e70fd2 0x164c20b8b53170e) (w 0x21141d783130b1e 0x1c941bf8d290ea2 0x337a19ac5d70e9e 0x164c6c68b530ada))) (q (q (w 0x1b341d783350b1e 0x1c943a888450eb6 0x1f9c3f085d70e9e 0xfca19ac2ed0fd2) (w 0xc3c30a82bf0192 0x173403b82850e96 0x1d3c392837f0fa2 0x3bcc3e043e98bae)) (q (w 0x1f4419a87e707d2 0xf5a1f4c1370fc2 0x131c29285431322 0xfce1bf8ce1176e) (w 0x3c8c3cb88db053d 0x1f940db888f0f82 0xbcc17182dd07e6 0x211441c872507d2))))) (q (q (q (q (w 0x1d443a786bb0e3a 0x1f8419a85d70eb6 0x1f443f387e9026e 0x64c69883a8826f) (w 0x18bc2238275031a 0x27fc1c94275893e 0x26ac640818d0b6e 0x172c24f862f088e)) (q (w 0x29b4606886e831b 0x1cc42f8853d0a62 0xc3c52786210c46 0x2ba46cf874b0452) (w 0x10da19ac2ed02e2 0x244c06482591e3a 0xc7431085570d3e 0x1d2c1aa830f149e))) (q (q (w 0xe4e0b885cb0ad2 0xbcc1f4c437053d 0x2740d7839305ba 0x19d44228725066a) (w 0x1d6c3a8874f0d9a 0x8140c687970bae 0x18bc2b487c104d6 0x30424f87e7026e)) (q (w 0x1d243d6418d8b96 0x1e0c187827505aa 0x18bc2238cd30872 0xacc3cb426b893e) (w 0x177c3ad86cd04d6 0x3060608137031a 0x2d120c6c2330391 0x2894599848d0926)))) (q (q (q (w 0xa1408887e5098e 0x44639285cd0c16 0x8cc10080e50d1d 0x337c27680170386) (w 0x164c20c81e5052e 0x44417683af0b2e 0x1d3c357871d0e4a 0x1f042eb875b0ea2)) (q (w 0x1f841bf85690c16 0xe62072c7e11de6 0x343c4b78d910926 0xdfc06a81711b36) (w 0x20e466b87590dc6 0x3943cb85d70e9e 0x182c3f380c10fc2 0x3063e881370ad2))) (q (q (w 0x3cc00689fb1b09 0x644297839101cb 0x38c0e3883a8223 0x9944f941378706) (w 0x148414f81f70cae 0x3d40da8ded039a 0x1ab42668a43111e 0x172c2ea828510da)) (q (w 0x21b41ea41c98a5e 0x6641828e1e83cb 0x17fc45642018c66 0x2fca135c62106d2) (w 0x25545a74275861e 0x1eb46dc81c305ee 0x1f0419b81111b2e 0x1d6444887e30b96))))))) (q (q (q (w 0x2b0a088c7e70bae 0x96c69c89850a7a 0xa5e1b1824d04ca 0x2a9400980111161) (w 0x27ec0f640118032 0x2cc4eb80910386 0x22745ed81a50376 0x4e07e82dd06be)) (q (w 0x192c05981b10d2d 0x254410280dd038a 0x66187882910b6 0xa5c13784770cb9) (w 0x4dc009801906c6 0x224435d813b0322 0x4407e87570e82 0x1b8c3f480c10222))) (w 0x175c3ad86af0eb2 0x9c7e70fc6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6287846589451531618079919199920147),(2,6287762397439232959580875475959812),(3,633902377990592743962234593433),(5,16711688345),(8,812181757523940812705887592453),(9,42706621973320093949712986753404444725),(12,3457034776021350526746948307228419833586565124),(14,7464206535796475983658221635428361),(16,12953264180),(18,1022593785491953438311590846534),(19,98417364869254),(20,9003056068993060470933),(21,7231862353554964619397),(22,2040039),(23,1148550411634532545),(24,99143944944950097314693188),(25,1121528812796387383),(27,36574175471424533738987549),(29,7674638256168252833927),(30,14020912671778255814701),(32,69520577224711166858862737),(33,113262516691087),(34,13825794191),(35,1697926886628008001),(36,1148524020133584948),(39,9408960995957830828192),(41,292766415063351318),(42,1477242804882251783),(44,1080995317645107374),(47,7261949488229886841417075192430608),(48,3763356488860174434308),(49,1148518514655920161),(51,9408875429215654650009),(52,479133691420899604187727744184777600811014),(56,633902377990552206066352316566),(58,9408879926766491590809),(59,100609676443681),(60,8892253987565024190600),(61,100064081944663),(62,7647099842843056255253486848368665),(63,66524816007197),(64,4686022490508392587311),(65,136905372737751),(66,940931147427753928962427232288),(67,77380661398322226495422679),(68,16711606425),(70,628946386297930151885222052014),(73,391848905400557597),(76,633902378396466153429483135184),(77,127008962437172),(78,118209782014004),(79,10469515325),(80,7748474770410060284051),(82,19647295278696244109811718),(85,77380661398322226696749271),(89,1033125766064871882756),(90,108210667235642776568061984),(92,84122639949876),(93,86321663205428),(94,1261037034668236817),(95,9187446908949172985908),(96,140203169153145),(97,391848905400557593),(98,26296424243129542303227924),(99,544992185599803414),(102,1396149973036507155),(107,435603970127299843849701376510081590894624),(111,9445602264932655825053),(112,1878051626175340580),(114,64986515033279558147260550),(116,1540282755446136839),(119,1148524020133732487),(124,84122438541446),(127,67103352950426297189957684),(129,7140255030608345825821808380272665),(136,5172583969057026100682780408463413),(137,9445746381771072979101),(138,7969961780289374199825),(139,633898146196754211055391187097),(140,34156139355750087683940357),(141,38387564200851427920617501),(142,136903627317395),(143,77378373691252078984003616),(145,631417430045686332052541505589),(153,1040449723704950937),(154,103364361756724),(155,207264854499335),(156,123155503390753),(158,38387859321727310914551837),(160,11806335077677747380245),(161,1085493414815014964),(166,12281905176),(167,66498963579883003948712076),(168,77379554359468629979152541),(169,136903694753904),(173,31243054278167437134596807916368224186284795641860),(175,33854018585813373099032620),(180,933445177148479586952867667990),(186,100063678832665),(193,66526963277841),(195,4501442447133477412889),(198,4095438422831675006982),(203,4169401045559495942176),(205,4685981958111478022221),(206,8302007694811181654068),(211,549494686453506093),(215,11611185204),(216,169328750534676),(218,11074052148),(219,15369281588),(220,1044961019443855493),(222,136904567357655),(223,1085494519158644788),(224,6287846577361904478036156840345621),(228,5172608729671311317275850606321716),(229,4685981958109330374681),(231,13909709808473874112544),(235,136904567349401),(236,8560329705974398378119),(237,8449478081103512387636),(239,1098981673440272436),(240,8377269068686499480202566817071126),(241,31133049881308641494245398),(242,77380661402831871490318388),(243,9076766458802043297844),(244,123153826127937),(245,1099006412451815476),(250,193520556802127),(253,216057927548972),(255,1085495064552218769),(256,1148541612990898228),(260,1657386790648520749),(262,269901155030468521481835331633),(264,11363685274753373151252),(265,1603336997245001773),(266,3320765255824190119982),(267,1080981566434058272),(269,138001326964788),(270,1711421190822133792),(271,544988884916969492),(275,1148554810285105371),(280,1052357243690982082456530075695),(282,1387138925356941332),(284,436884901674262553),(285,9445881507352281227316),(286,4685981958109330317337),(287,8191322751510859112615),(288,72543961901067450408968244),(289,684613670323888181),(291,1148544363515281623),(292,224854490456110),(293,16040190086),(298,779214006007242888),(302,9408924972660920164535),(303,106389936675052951844610101),(304,1153027619761135761),(305,77380661420850671200747726),(309,633902378211913122856239071392),(310,933444874917029186896677748761),(314,1396220891536728089),(315,9372026958920956649616),(321,15033163863),(322,12282388532),(323,12550823988),(324,9187487424850460147799),(325,72846340889406145347920008),(327,14094924830806597050415),(328,1121523864993734708),(330,4685981958108659228697),(334,1878060422603907092),(335,103365100077108),(336,1098981675118133300),(337,1098981675118002228),(338,1098976176620339252),(339,9002857882567748780084),(340,77077581330138584218648710),(346,77380661308242536896782496),(347,554004883889045550),(348,9445746381770938777753),(350,104465886920854),(354,29319919473846178935898120),(355,136904500232375),(356,14906369893170615550005),(357,572023680713736300),(358,1396149423549374486),(359,130870721258093759498174490),(361,5172633488774476053746941877870742),(362,12886179901),(364,1860056472005304399),(365,633902378359595161836838142124),(368,1819489987679600669),(372,11806425149670294986797),(375,1720444883154165807),(381,19345063877848428137775132),(382,12102523340762456309809),(383,140202833617053),(384,1697923584334684185),(385,106115557072948),(386,106115556941876),(388,5192918373956085552022920720220375),(390,851282595698409525),(405,15237582629110666403887),(407,69827109437487),(408,4685909895566684586013),(409,11806488230851605094425),(415,119996218012141597053075477),(417,193520556793888),(418,1085495066498482312),(420,13245334264205454123073),(424,68626588210679803741819435063169400854),(425,16711360566),(427,218254736023561),(428,544992186539368486),(429,9445881516148173234351),(430,486434393851076628),(432,544988885923536904),(434,77380661164111953040408628),(435,860291444220592181),(438,9445881516150925041857),(440,30225543850852327656562709),(445,436896997912608790),(450,1121528813937500375),(451,463918594066161671),(452,1585336894333091919),(454,4685887361625763520544),(456,1148524020133732499),(459,136904298946775),(460,54500903688123730711714246886806462482),(463,544997683829071889),(464,224306412503116),(465,1148554810553671912),(466,284381915163660229882096405497756779292740780235628550),(467,1396149973036736519),(469,8377269068686499480228956170018886),(470,12102523333613012975620),(472,14021110830164813267021),(474,13577312605486631723077),(476,14647975820014911668242),(477,93097618525725993520513029),(478,8523364136589280223366),(480,968374537145335961),(482,4464548962834013659165),(483,36574175300271805315850265),(484,210015244394575),(485,230280424164576413541132713988),(486,9445881489757880590388),(487,33854018585800178959499308),(488,123710025162956),(490,9445881516148374601911),(491,7220805244477473225539284913045550),(493,1085493419378843841),(494,1657386792527913039),(495,846844682422695425171765239833),(496,2398360480549699772420),(498,500914421400403486155852015649017989136400),(499,69521204589639059039060022),(500,846766898892144668),(508,1837530776884428881),(509,1585320400316006417),(515,38387564200849228897681488),(517,1878063173798952996),(518,15238051037011849756759),(520,4868332964280174423327107244474504),(521,435580206322729554350711811637375020351492),(525,1787978535861379090),(526,8523219990612730953815),(528,1121531563320582337),(530,15237519568273341603919),(531,224308895670348),(532,1540298698364862486),(534,1040401341031833653),(535,13909885463704762040407),(536,572023680713547829),(537,1315106069726666773),(538,34155954874775461760983065),(539,81922609283100),(540,77380661330763833635692734),(541,999917878962077846),(542,38387564200849227957854240),(543,14500528005600076218412),(544,1261090912348643353),(554,13135468944695325073413),(555,1711429986982141981),(556,767588112254842187864619802677),(557,1697926885352677429),(560,12987079838376621506589),(563,1585320400316006429),(566,572023680713678944),(567,123709890871453),(568,118210252169351),(569,8523395679932774555780),(570,3210026233041367859229),(588,1387137824704372755),(589,27252176056876435226867050288893141009),(590,2398346975800010735636),(592,1148550411231813822),(593,47189460025189667559203125477257748500),(595,1540284404982276118),(601,140204444524760),(604,4169428084752130777110),(608,9408960974515474677812),(609,1085495064552153224),(612,213861857525859),(616,1261037034399776773),(618,14130777974245820211287),(619,572023680511959065),(621,1062977070777794724),(623,1873559574171623441),(626,1022603762376907489940922572903),(631,1612345296145489967),(633,15238334719805694337078),(634,4686022485558174384160),(636,1022603762376758858507896021054),(637,13909417049207180025878),(638,1031422181471461428),(639,8560325178182092259462),(640,9076843019995104592008),(642,1022576859644931522527595429942),(643,572023679975170101),(644,140204444623077),(645,1085494516071661704),(647,66524816007193),(651,846782120031860974053604139017),(659,436899197473046560),(663,1148536115432972423),(665,74357498046830842310082724),(667,1720444883556638767),(669,14648255082228632199177),(672,7748766872050261691181383717175340),(674,1044931882184392756),(675,119996218012141597053042693),(676,1108018014988288175),(678,1585320400987480096),(679,62870636653085369849553041),(681,572004985794371609),(682,9187455935386055524416),(683,5192928280801130306443336580513926),(684,34155475169369098644045873),(687,34155954870293305093259286),(690,7895909094915056517173),(691,4021822604766240948252),(696,544988885588361276),(702,2089328375840684191920400229367816),(703,136903762042976),(704,9408924972660719100111),(707,8892402629996791210129),(708,77077913376038258994585776),(716,1121500773102043188),(723,1148548762098712766),(724,2398346975800010784797),(732,508963389520125997),(734,16712114228),(735,16443547700),(754,940927521830981269289055756294),(755,1585329197751205917),(757,9445746394409080692769),(758,940931155286197499954991570976),(759,140754200363224),(764,7464206541237490776196839589232684),(765,210015244501051),(769,95118292983860),(774,14093884496543895789647),(776,13909417044809133572149),(778,1107989974219931700),(782,100617327681673),(785,1153061708313116862),(786,126457864577158),(802,213856219611140),(803,1396185707164516377),(804,1769943792292634630),(805,218254266122244),(807,213858904293420),(808,222652312633348),(809,1098981675453677620),(810,224851335888900),(811,86321663098932),(812,7707630120313309832032058803175470),(813,1878051626175340564),(815,9076770979996205047831),(816,1445717610041311280),(817,119996218012141597053083656),(818,84628017354219986402648089),(819,1121499673590530100),(820,14093884491596093464631),(823,3449113),(825,3514649),(826,3547417),(827,3350811),(828,3547421),(831,3547423),(834,3252517),(836,3350821),(837,103915527053364),(838,162184005533772),(840,3350823),(843,217707194990636),(844,1121496923536261172),(845,224854020571180),(846,222657145061452),(853,1153058409375260724),(854,1148524020133707828),(855,3547445),(856,1396151622304178214),(858,1042364253457843256099583762454),(861,3547447),(862,218259904036963),(863,208913383784507),(870,3547457),(871,3252549),(872,3252551),(873,3318085),(874,1463717709329129476),(875,508960090045816887),(879,3449161),(880,3481929),(881,3514697),(882,1878068121400131634),(883,544971293066657824),(884,217709342736460),(885,762589200042650530362150666244),(886,1396163717603188786),(887,8560329707622524969126),(888,1044962122311188663),(889,8523538487),(894,3514711),(895,69824827285557),(896,105565801275548),(897,14056914439506230026321),(899,1697926882198462509),(904,1107986125392363572),(908,544968543952085012),(909,1932166842198655008),(910,3416421),(911,3449189),(912,4169428086949341995044),(913,9076667379610174193814),(914,3383655),(917,3481959),(919,1031422181135917108),(928,3481969),(931,124807187562548),(933,544971293200973856),(934,572023677492101152),(937,69827109421148),(938,1657386792057839633),(943,105011884269662),(945,1715933586945458268),(946,1720444884026351671),(951,207266465456183),(952,139650191073343),(955,140204444623064),(962,19647258425753687946395672),(965,131951059804241),(968,73751227189444172354920472),(979,208914457829467),(990,2039910),(1033,3579060193707361017881),(1034,544996581498593327),(1035,1540287703718486098),(1036,1121499673254731828),(1037,1873559573903409184),(1039,968358592548855860),(1040,1031422181739896884),(1041,210015244501054),(1042,210015244501047),(1044,140200686117036),(1046,84122639843380),(1047,28412966809694823700963348),(1048,125906363514932),(1049,1540284404713701401),(1050,84629271732816998652125189),(1051,84628017399257081986621460),(1052,3383639),(1055,69827109331009),(1056,18740379584583234373206036),(1058,3416445),(1060,7969961801733610037300),(1062,762601289559132622183368638470),(1063,1071984270166614182),(1065,9445881502405955821775),(1066,1031424930250530868),(1068,1540282755446104086),(1069,1396149973036736534),(1070,1396163717401862197),(1073,3383679),(1074,76775866442592142153121844),(1075,77378373619194486019907685),(1077,1387137825643929625),(1078,1107991623890296884),(1082,38387859389289551729508412),(1083,1396163717603188789),(1084,3137889),(1085,1724931989905735712),(1086,7969714102104837128244),(1087,1855536379099480096),(1089,14020912664082144206868),(1090,945901049773382146248086618167),(1092,544988887400448032),(1093,572023676820955161),(1094,29319919527919614859722784),(1095,125906699345972),(1096,3514721),(1097,9187491980683735875782),(1098,210015244632158),(1099,1022576859977026962898790039556),(1102,544968543952085028),(1103,210015244632126),(1104,4686017983609290891319),(1105,1720444882952658999),(1107,544971293200875552),(1108,38387453479834795660148768),(1109,2398346975799809384470),(1112,544965795038658580),(1114,38387896287285699708321854),(1115,3578961114515558858776),(1116,783716505653289012),(1117,544997683829129248),(1118,3320765255823988736044),(1119,1153058410180911319),(1120,2398346975799809409046),(1121,9187347844052431306804),(1122,1098981673708707892),(1124,4686022496006085287961),(1126,544988884782784537),(1127,1148522370866495638),(1128,1112516666678607924),(1129,572019281996005463),(1130,572023680713629721),(1131,436900846472011805),(1132,86321931657268),(1133,84122639171612),(1134,14093884491596093440062),(1135,14020912666833674739757),(1138,3416373),(1139,3800277004653611393031),(1142,140200551833772),(1145,15237402456538739040278),(1148,8191327264456335212694),(1149,1121520016703365172),(1150,222105241501740),(1152,32643395485580735895830550),(1153,72846562326919316090921136),(1155,819740898182479925),(1160,100615582834820),(1161,137999716352052),(1164,169882734526524),(1165,9076694401206528942132),(1166,1711437683899146269),(1168,9187586566722411831348),(1169,1855518784765788192),(1171,983142),(1172,141303955308608),(1174,4685887361626233339936),(1175,7969714102104837128325),(1178,33854018585810625662386222),(1179,3579082725450534092808),(1180,3579091732649788833800),(1181,6287802010311564384735479185162244),(1182,1144046262788145329),(1183,2140029502323630850052),(1184,8227797349361487675424),(1185,194069976997948),(1187,4501442453731889610784),(1188,1387141674270367780),(1189,115457101710104355632791596),(1190,945824577209174881343627485228),(1191,13209264929289064030255),(1192,1396149973036736550),(1193,14362337335),(1194,1585389670891225117),(1195,648584868942520342),(1196,9039940546092263465166),(1197,2810167),(1198,2951794321361308139528),(1200,38387490413872933992087596),(1201,4685981958109330333749),(1202,1878054374484451348),(1203,124832438024648248009474102),(1204,208915732856892),(1205,1107986123713929267),(1206,117659958190103),(1207,15237506057473788264470),(1209,8855504620653464682548),(1210,549492485215731741),(1211,9445881489759759761553),(1212,4464548950739721256985),(1213,1585329197751697440),(1214,4501442454832206544928),(1216,3468379737512246435893),(1218,140204578291884),(1219,4501491978483175751712),(1220,210015244525627),(1221,3800421130838347137049),(1222,1697926886091169821),(1223,13909417050858997866561),(1226,1711434936194211932),(1227,12987016787982039588881),(1228,7969961814378463568007),(1229,1711434936193818669),(1230,208915397189701),(1231,218254736023556),(1232,1121528813736173721),(1233,11363464595622852960301),(1234,508957339790188576),(1236,105563585749045),(1240,10134659209),(1241,106115557081140),(1243,34156213124709237045723168),(1244,96718751479049958212427805),(1245,34155954870293305429254226),(1247,106389051136743127631888416),(1248,24181099080591836279111688),(1249,29319845686869884097691656),(1252,436893148682518557),(1254,1396146124410372121),(1256,210023768047710),(1258,1396163717603188774),(1259,1396146124611698710),(1262,1121528813736173783),(1264,4685981958109665935398),(1267,1098968479300739124),(1270,1121530462735098049),(1271,124807187431476),(1274,968374535333134468),(1275,1819489987813892140),(1276,106115557081245),(1277,10268852361),(1278,9445746381770133455005),(1280,9371765730346661560348),(1282,7121168376112654065756),(1284,38387490413869084560539692),(1288,210015244443703),(1289,1148550409083945012),(1290,9445602261084499345565),(1291,544983388030165045),(1294,1711434936194211900),(1297,508962289740161053),(1299,972865490711134341),(1303,1153027619224346784),(1305,193520556679200),(1306,69827109290044),(1307,13209409044479287418887),(1309,544987237797380151),(1310,544992186069606422),(1312,9445602263833748177041),(1313,1148524020133937318),(1314,69827109306430),(1316,131956831412335),(1317,1080981565830127687),(1318,9076843046387410083975),(1324,69827109421116),(1325,84122438541444),(1327,1121528813735911607),(1329,1144019871287713966),(1334,1612349146651205670),(1340,9445881489758954430617),(1343,1612345298226176038),(1346,544965793629282311),(1348,12987016787981905698841),(1353,210015244443713),(1354,572023677492002848),(1355,819740898450972726),(1356,572023680377724957),(1357,1035913683047817277),(1358,767600205018338591858888204310),(1361,572023676820955181),(1362,1477242806694608904),(1365,1787959290313760772),(1367,76775645023141755545460919),(1368,4685909895569302077472),(1372,544971292731154468),(1373,1396149973036711961),(1374,1603343596663906372),(1375,1711437684973281340),(1376,1711493211250106428),(1377,9408965508355497582782),(1378,118209782145156),(1379,1720444884831576111),(1380,421967250070337419940936769761190739091460),(1381,12214018071),(1382,9408924967160811806772),(1383,1396146124343336982),(1386,544997684097597508),(1387,1612345298024915023),(1388,544953148775759880),(1389,544953148775776264),(1390,277313379838514087694780465161),(1391,1603340847884836932),(1392,544953148775776276),(1394,1711563578248929325),(1395,1441221704109482016),(1396,175926223003680),(1404,33854018585804027250196524),(1407,19647332235236435579551764),(1409,9408947495606255362220),(1410,75264524615086170844102863),(1413,572010482681421849),(1418,1824027674583752780),(1419,1657386792057962544),(1420,940872816646150947976446853148),(1421,1148550411634614491),(1427,1387137825576951828),(1430,9408961008055680303320),(1432,544988887534764064),(1433,195719848542285),(1435,1396151622304153625),(1437,11437445232199360462895),(1439,66524144672785),(1442,7261414632850921361004237825884236),(1443,1585320400517718048),(1444,1107989974220161199),(1445,218254735982601),(1446,12986944727637142274071),(1449,1711434935858372661),(1451,1148554809278390455),(1454,1585320401456799761),(1456,1085491219885859022),(1457,4685981960860659843152),(1459,4685981958111746310204),(1461,114861087454132540591841333),(1463,572023680042459161),(1464,29319919527919614859411478),(1471,7969961822626344386713),(1472,1148554810352271576),(1475,1612350795918622799),(1478,972865490711117959),(1480,3984933619668022165536),(1482,572023680713629728),(1483,572023680713629725),(1484,1860043277261791270),(1485,6752080354657738432599),(1491,5192928283521803673868612792672434),(1492,5192928283521803673868612993999026),(1496,30829932937645752548663300),(1497,7895909108660562206752),(1498,9445854489604888641688),(1503,136905372664001),(1508,1603340847884836900),(1510,508960089374687264),(1511,69827109437502),(1512,12617964804669589348377),(1514,544971293200875537),(1515,544969643463688217),(1517,1387141674270367764),(1518,972865490979594373),(1519,1585320400517308441),(1520,544965793629282324),(1521,1842001386330562566),(1522,10330613566177009647636),(1523,1585336895406874641),(1524,27203708975707365537128454),(1526,9445881521099398504670),(1527,3539065),(1529,1396149973036736537),(1532,1585336894333091865),(1535,1013428673683046545),(1536,1396185707164639257),(1537,572023679639543833),(1538,115457101795693092269465655),(1539,1585336894332993561),(1541,1121530463808921815),(1543,1261061223655587857),(1545,14093884482798926438455),(1546,1720444884228038750),(1548,69827109330999),(1550,1387138925356883988),(1552,15385134050509878386741),(1553,69827109306423),(1554,572023680713678910),(1555,572023680713678903),(1557,1441187618913443865),(1560,4464404832802060869649),(1563,544988885588344887),(1565,11437553318590417379350),(1567,29319956358351315886194692),(1569,9408924967162288283820),(1570,118209782268051),(1571,1387138925356883993),(1573,14020966714974589665325),(1575,16711606296),(1577,11806353092076257058841),(1578,69827109167174),(1580,210015244501039),(1583,762601289559132622183368695814),(1584,69827109249089),(1589,1040435979809603750),(1590,9408911461862038323398),(1592,9408924972660920205478),(1594,118487938654916726814588934),(1595,127008962560183),(1597,63144577084027513129232366251744051206),(1600,8302034750497363517593),(1604,14462751817976295047214),(1609,4169401060404446363656),(1611,1148554810553540761),(1613,66524816064541),(1614,1148541614736023735),(1615,1878063173933506628),(1616,38387859321731161084297241),(1619,1153061699789250623),(1621,140204444647665),(1622,1148554810553540823),(1623,9445746381771072995481),(1624,1148554810553598177),(1625,1720444884026662999),(1630,1914161240856166480),(1631,1085494518219284663),(1634,792310944914534286517384642585),(1636,193520556695584),(1642,1540278906014343187),(1643,1540287703248216083),(1646,4169419077553211539488),(1647,1612349146651181143),(1649,36573769570976976991363092),(1653,4169419077553211342880),(1654,118207768879236),(1655,31133566489222998084861974),(1662,69827109249079),(1665,1657386790648406055),(1666,1148544911525994674),(1667,12819341489),(1669,67103352950413652806238343),(1670,14094852773213029195801),(1671,188022595969049),(1675,1711437684973281372),(1676,1585320401457225760),(1680,572024229395660865),(1682,136903760986136),(1683,3763342978061292322820),(1684,1612345296145604655),(1686,8781695141205171814550),(1687,1396185707164614681),(1692,1657386792662081584),(1693,136904567357623),(1694,3320765255821304053764),(1695,999917878961954963),(1697,85765463941141),(1701,1878070870380658733),(1703,13909417055807471452239),(1705,1783478785128718412),(1706,69825498677313),(1708,3579082731498989207584),(1709,9408965508355497320620),(1710,11437373172956055117849),(1711,1540300897388216345),(1712,279805582297433744277508579360),(1713,130857387729079),(1714,1585329197751181337),(1715,544983387828838453),(1716,1148550411634647206),(1719,1720444884228038718),(1720,671102871441448982),(1723,4169455102501000265774),(1724,1585320401457242144),(1726,1477237308465479748),(1728,96725429056282854917668884),(1731,1540282755446136851),(1732,7896134314484615553175),(1733,7969961814378463568008),(1739,968378385771577497),(1740,9663881225),(1741,1540282755446259737),(1743,544971292596895776),(1744,34156250045217882449068076),(1746,14020912674527034843156),(1748,69825498456117),(1749,8560325178182897877156),(1754,66522131382289),(1756,10469777501),(1757,10367565622014466637846),(1759,4685981958111746375745),(1762,217707664891948),(1763,1441221704109432857),(1764,63473212966839713197272094643673579564),(1765,1540300898462031959),(1770,208914457518133),(1773,1441214007528112173),(1774,1657386792661942317),(1778,3763397025106856566790),(1780,1441256888481579040),(1783,104465886683271),(1785,544988887064780855),(1786,1860038328989442086),(1788,13691822217),(1791,1711434935388610605),(1792,208914457526331),(1796,106115691372716),(1797,9076667379610442629270),(1799,572023679639527453),(1800,1010270297401675909507230244912),(1801,188022327492615),(1809,16174760113),(1810,1153045212618481821),(1812,1711427238203236405),(1815,1819489987679658030),(1818,933484170281935459728065224729),(1822,1261055727976554521),(1826,11363649248705133297709),(1830,4464621008333423632416),(1831,1044962120432017587),(1833,1387144423049437204),(1839,1085491218207924381),(1855,1261043631469543441),(1858,7121298999746992775313),(1859,1121528813937500376),(1860,136905372737752),(1866,544953148775759889),(1867,572019281996030039),(1868,115465993148859566883962927),(1871,13208377720165357772847),(1874,136905372737689),(1876,9445881521099398504543),(1877,631422266376491898638158921885),(1880,103374594981762691779411975),(1882,1720444884832100399),(1888,1103503968993730758),(1890,1396207697397194774),(1891,69826572509271),(1892,136905708314840),(1893,2398360480549229871108),(1897,140754200477925),(1911,1076464776828543126),(1918,26296350433634148407255060),(1922,1657386790648389669),(1926,1396151622304178201),(1927,3763419539254957621252),(1928,1540300897656692758),(1929,18135916674775919785852948),(1931,572004986129932341),(1933,139650796011693),(1941,1540353673946251286),(1942,8486204919017993150497),(1944,1153027620231053345),(1945,1720444884026638383),(1946,881516675298186882426222067716),(1950,1261023840260243464),(1955,72544035543912610829885504),(1956,106691504051670804697653257),(1957,255045270354429102495323389977),(1960,702640713217089569),(1962,69827109437534),(1966,9408884439714182652111),(1967,762605220375858815798784180230),(1968,1261025489527685125),(1971,1837521980522872908),(1972,999917878962077875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722807 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ee3d68db9006d 0x4dc12d801901bd 0x4ec0c8801314f2 0x3f408880110376) (w 0x1abc35d87e30182 0x175c3ac86e30eb6 0x53a009c7e90fce 0x654039899f1ae2)) (q (w 0x28cc00787830dd2 0x34fc6dc800d022a 0x332423b847d08ba 0x14bc0b988bb12f6) (w 0x1d6444887e30182 0x114412387e90bae 0x6600987970baa 0x332451980a7187d))) (q (q (w 0x5cc10f81371176 0x1d6437180111122 0x37e2eb875b0d5e 0x117c23286010bf1) (w 0x6406f87c08223 0x1f8c3f480130f2e 0x28143cb40138fce 0x27e43d68db9119a)) (q (w 0xcdc1ea835b06d6 0x34f200cc63104e2 0x307410e80b10152 0x4dc664846705ee) (w 0x1abc53c87ad02da 0x22443a888450eb6 0x18c413885d70eb2 0x1e425283a881bf)))) (q (q (q (w 0xc3c6a180510872 0x2aec10f878315b6 0x91c0b98b3f01a6 0x9ec06f84510f2e) (w 0x4c31880190f82 0x17542eb875b0d76 0x4e3f187e70182 0x6bc7608f690541)) (q (w 0xf3441486190082 0x9bc182819506c6 0x36e40bf897a8033 0x4543c180190f5a) (w 0x175c3ac88910fd2 0x8422887e30f2e 0x10606085d50026 0x2c0a03cc63103c9))) (q (q (w 0xc0c3d68db912aa 0x28c3c183650032 0x1e43e08be1167e 0x9c43188a1302ca) (w 0x175c3ac88910082 0x4c01084510f2e 0x172c06085d50fc6 0x6622087ac8027)) (q (w 0x18cc19b82ff00e2 0x287462f4041893e 0x2a74135899b05ba 0x2fcc0698137061e) (w 0x21143ad86af0d76 0x1eb40cc827b0ea2 0x1fa402087c1188e 0x19d424f86330b96))))) (q (q (q (q (w 0x1062eb875b0d5e 0x14bc72f80190aad 0x1e5c24f8633066e 0x9d40a8401980ce) (w 0x643e08c470f5a 0x1041388c4303fa 0x1d6c35d86750d5e 0x1f9c03387970bae)) (q (w 0x304009849f0c66 0x327456681c88033 0x8ec3c18b3f0f82 0x127c00c80210f2e) (w 0x4e06080130c66 0x1eb200cc191125d 0x6445d804182da 0xe44077800d0506))) (q (q (w 0xe7c02f40678fc6 0x20e407e80670f82 0xe74028874f0e4a 0x1b8c1bf87e307fa) (w 0x2c9a02fc5d70eb2 0x13bc4bd8257020a 0x1a8c6a98e110766 0x14ec02b84790caa)) (q (w 0x1e5c0818cd500ba 0x35f41ce801500be 0x1f8c1a383fd084a 0x20e43ad86af06fe) (w 0x2244371874f0e4a 0x175c3ab87410eb2 0x346420b868c802b 0x332440b8a3b12ce)))) (q (q (q (w 0x29e43d6828302da 0x17e41c837f0fc6 0x18c402f88330f2d 0x224400a87e904e2) (w 0x175c3a787591072 0x1f9c3f087e306fe 0x4c06085d5089a 0x1c8c4c283aa802b)) (q (w 0xcdc1b5826504b6 0x20a4089405f8b9a 0x18cc53c826504b6 0xf2c7af83dc80cf) (w 0xdc05880a908d6 0x19c3d68c1d05ee 0x17c3e08a3704f6 0xdfc31980fd033e))) (q (q (w 0xde39288390fc2 0xbfc02f81651765 0xdc3cb8e350f82 0x1f841bf86330fd2) (w 0x1d043ad86af0e9e 0x359c3e040378eae 0x67c657805f061e 0xf6c1d4405f8c66)) (q (w 0xcdc64e87e50942 0x1e5c71a87c104da 0xdc2b4827100be 0x1f9c1bf85d70e9e) (w 0x182c00a86330fc2 0x1f9200ac0130182 0x290c44781c306b2 0xde2e6828510da)))))) (q (q (q (q (q (w 0x35f41ce899d0a2d 0x20e41bf83fd084a 0x17c1e9839880bf 0x335c25384290856) (w 0x211441c896f0dc6 0x7143a8874f0eb2 0x1f0406d898b0bbe 0x1f8c3cb837f006e)) (q (w 0x4c30587e70fc2 0x17e06080150042 0x366406d817b15b5 0xdc11d87c10f06) (w 0x1f9c10087ad0f2e 0x8402f86330fc2 0x4e0608013002a 0x73a00ac3f1168d))) (q (q (w 0xde3e887ad030a 0x1e5a02fc19310f9 0x73c2ef40718a1e 0x1e63e887ad030a) (w 0x30615d8d0703d9 0x1360f9804d09fd 0x20a406fc26f1d09 0x96c08940ef835e)) (q (w 0x87a081c19906d6 0x1d6c35d8bd71592 0x87a082c27b0bae 0x1e5c182829f0146) (w 0xef428041138042 0x132c0ec81d501e6 0x12c28041158a22 0x144437782a9149a)))) (q (q (q (w 0x4de0ea85c90996 0x53e22380f311f1 0xcec4fd8e230a15 0x213c6968c6b01d6) (w 0x6ee2a8851503aa 0x16b404c8f5d16c1 0x2c6c317849f17da 0x73e7278d048393)) (q (w 0xaf40e7804b0551 0x34142da81d5066e 0x18cc1b680068097 0x4ce1428132800f) (w 0x137401483bf12e5 0x14440db85bf09b2 0xa1c15241cf8996 0x16fc2a480290406))) (q (q (w 0x145426581bf036e 0x6d42998652837f 0x274281800d0b3e 0x79614281d5188a) (w 0x27ba100c2dd186d 0x31c463681d10d16 0x34120e8c5150aa2 0x3241694205850a)) (q (w 0x1aec15682b1061e 0x16dc0e185db0eb6 0xa9c0f882790b62 0x86411183770046) (w 0x137401483bf0a72 0x14440db85bf09b2 0x6fa011c0130996 0x11942ac41f18b92))))) (q (q (q (q (w 0x1b9c1898453090e 0xff42b888bb1112 0x1f4417687e902f2 0x365c03a42198fc6) (w 0x22f203ac33703aa 0x2c5c46f8dd504a2 0x1b4401883750a4a 0x28cc22f86e90d9e)) (q (w 0x21140bb825f002a 0x1d5c3a088910ea2 0x1d64371801107fa 0x91e2ed875b0d5e) (w 0x237c2b9822d04ad 0xc41ba8525162e 0x1a7436786d10d4a 0x37a128c3fd0dd2))) (q (q (w 0x28c16e81210086 0x7b40d288b1113a 0x9441e18411008a 0x11943c1826f00da) (w 0x64412f824708be 0x1d44422834709c2 0x108c3ab87411122 0x1d64371801107fa)) (q (w 0x1d6c35787e90fc6 0x86403a87c10bb6 0x36e412f40438026 0x1fa43f183fd0086) (w 0x1f042ed87591122 0x10e009821900ea 0xca40748d871a4d 0x20e442e84831bea)))) (q (q (q (w 0x1aec3a784e10022 0x1d64371875b0d5e 0x4c03a87c10bb6 0x1fa43f180430fc2) (w 0x117c12840438432 0x544bd8a33181e 0x211437188910e82 0x1d643ab86750d5e)) (q (w 0x13842ef875b0ea2 0x3c0b98423068e 0x5606487e9158a 0x27e423b855d1ab5) (w 0x1f9406f8f35060e 0x12c60785110f06 0xaf40648d050b62 0xeec3f081d5066e))) (q (q (w 0x19d4357871d1072 0x176c3ad87510e9e 0x32446687ad002a 0x75468282bd04f2) (w 0x1e5c3f48013066e 0x2b6c0538bb0802b 0x2fcc06989cd1ec2 0x1aec13d8173043e)) (q (w 0x1162ed875b0cea 0x543e0801309c2 0x1f8c02187970432 0x1f8c0dd8242802b) (w 0x4c00a802f0fa2 0x3f418c81c08087 0x1abc7298ab90d76 0x176c3ad80370276))))))) (q (q (q (q (q (q (w 0x1f443f180430f82 0x12e0098015005e 0x1a5c0f78aab1d89 0x17b418b8311049a) (w 0x1e5c0c58c5312f2 0x394c0d280170096 0x1abc42282ed1572 0x1d6c3a886cd0d76)) (q (w 0x1f4402187c10bb6 0x5428a87e3005e 0x36479540178026 0x17b418783a50b4e) (w 0x211441c8891069e 0x367c17686cd0d5e 0x1d6c3a8874f0eb2 0x176c3f283790316))) (q (q (w 0x35a463885030f2e 0x9740ea81bb0fa2 0x15442b487e30b92 0x1f8400980150a2a) (w 0x1bb43f04043802e 0x1d6c35d827b002e 0x12e02187c10bb6 0x18c453c83c50f59)) (q (w 0x1f8c02587d104e2 0x1f0400b87e1002a 0x3ac4787404b8086 0x11dc05780a713ae) (w 0x1f467180db1aba 0x1aec41c804b0f2e 0x9ec2ed875b0e9e 0x5c3f080430f82)))) (q (q (q (w 0x4c00a851509c2 0x5e24f814e802b 0x1b401589110241 0xa743c181a50146) (w 0x14943aa840b06de 0xbb4422871d16d6 0x384c765402b8326 0x1eb4054814108aa)) (q (w 0xac14e8e290b1e 0x1f9429288df143a 0x5c3f082ed026e 0x1c7442288390e82) (w 0x1d3c3ab86cd0d5e 0x1f442eb875b0ea2 0x7543f4801500ea 0xf1c3a540178026))) (q (q (w 0x1fa4015c2ed02e2 0x1eb2021c0170f2e 0x290c081827910d6 0x10c3e88633066e) (w 0x1e5c2ed875b0d5e 0x5400981d5002e 0x1f441768122802f 0x1e00a8013000e)) (q (w 0x1e0a021ca170fc1 0x32bc01c805504de 0x275c18783291a4e 0x1d6c35d80e710ba) (w 0x2c42ed87590dc6 0x19c3d68c1d0152 0x1f8402187d10c66 0x5400984e1000e))))) (q (q (q (q (w 0x176c3ad86af0fd2 0x542003c0170f82 0xc3c13786230aba 0x4c59f8bf30f06) (w 0x3c343e880150c66 0x1eb435d8015093e 0x1abc0038797188e 0x5c3e085db0eb6)) (q (w 0x275c117815a8087 0x338c06d80af014e 0x1e5c02187e11aba 0x1d3c35d8839000e) (w 0x5c3e085db0eb6 0xea2003c01309c2 0x16042d6817101ae 0x6ec6b485030f2e))) (q (q (w 0x1aec43b87c103aa 0x2c6c2a885c90d9a 0x1f4428a81c90fc2 0x54003862f06da) (w 0x1e2003cbef0026 0xb0c4768ac50c06 0x172414281d518d6 0x26fa00ac0070026)) (q (w 0x39345748a3305e2 0x1d6c3668179186e 0x1fa42eb87591122 0x1f8c1a380150f82) (w 0xc140778112802b 0x28c0e789570482 0x19d40b980d30212 0x1f043f185db0eb6)))) (q (q (q (w 0x843cb8013040a 0x5600380150fa2 0x8143e88063042d 0x543f180070026) (w 0x10e6f987e0802f 0x5c3e080150fc6 0x7ec1668e008097 0x2b3c57282570d42)) (q (w 0x303c3f28525162e 0x1e5c3f481cf07fa 0x21143a087d10042 0x1d5c35d86750e3a) (w 0x36c2ed875b0ea2 0x12c3e880210f2e 0x543f080170f82 0x5600380130fc6))) (q (q (w 0x1440368adb0f2d 0x1d543c1826703da 0x6bc2eb87570e82 0x1f4447680c900c6) (w 0x81463582c30fca 0x172414281d50136 0x5e3f480070026 0x12e223819d08e5)) (q (w 0x1e0c02583010f2d 0x17643ab87410eaa 0x1f0401187e50fd2 0x1c00a849f002e) (w 0x2b543f240238026 0x340c45c8395036e 0xa0401c8de5044a 0x376c47987ad0b2a)))))) (q (q (q (q (q (w 0xc6403f86ed13aa 0x1c00984e101ce 0x1aec36680230fc2 0x1d5c3a0874f0eb6) (w 0x1fa400b87c10bb6 0x8c0ba87968047 0x2cfc3e04023802e 0x1e0c0108797002e)) (q (w 0x1f4400a86330476 0x80a00ac0070046 0x152420f80ed0142 0xa7c4f7800d035e) (w 0xe3c10088d9026a 0xbc3e888d903a2 0x7943e081c90fc6 0x1c00a85150aa2))) (q (q (w 0xdc03880130b92 0x7943e087d10bb6 0x14540e487e3005e 0x172400380150aa2) (w 0x388c2a240178026 0x754635833b11da 0x10a011c515050a 0x5401187c1002e)) (q (w 0xbe3f18013000e 0xabc04c8ea910b1 0xc6420486bb1072 0xea43ad874f01ce) (w 0x18bc0f885810bb6 0x1f8428a802f1636 0x5401187c1002e 0x1f2017c013000e)))) (q (q (q (w 0x1f8c2ed87590e36 0x16241b6816507d6 0x9c431887971426 0x145401787d10042) (w 0x8c3e080170fc2 0x1e0098007002a 0x7f419e8eef1ab5 0x2b0c02c823e8027)) (q (w 0x16c400982bd119e 0x563a380288027 0x1e4a00bca33137d 0x1852011c7bf0042) (w 0xb9435f402f81e6 0xe602e8adc806f 0x1812021c94f05c1 0x1d04088404b841a))) (q (q (w 0x194471786ea80ab 0x2b6406880cb00b6 0x1abc3668d8115c2 0x104a02cc5df0eb6) (w 0x1b346c08ae10196 0x16c2ef875b0d5e 0x19d4570810f01a2 0xd82031c5df0eb6)) (q (w 0x4c160406780ba 0x33743ce40138b96 0x275a038c79b0f42 0xe456d40759556) (w 0x17b405780a707c2 0x1b34357884500b2 0x1d2c3ad87510452 0xe617685db1b3e))))) (q (q (q (q (w 0x1a202cc0d31e79 0x43c08680a701a2 0x5c401c406982e6 0x1e624487ec8073) (w 0x58c0b080950261 0x1fe00387ec80fb 0x27ea04ac7e9172a 0x14540ea828b188a)) (q (w 0x37c0a581208133 0x1f44411830f19da 0x9cc0478073008e 0xffc3c1806d031e) (w 0x1e5c24484b507d6 0x1d3c3ac88631122 0x11e04a807f0bae 0xf2039c00700f1))) (q (q (w 0x1a400b8b4b04fe 0x208c22f82370dd2 0x34644c485f3112a 0x1cc25a83ed0962) (w 0x211443188910fda 0x1d3c3ac86750d5e 0x11c2ef875b0ea2 0x383c3f6403d800e)) (q (w 0xf601e87ad000e 0x11c4160828d01c9 0x12b441140478ba6 0xfac2a74069861e) (w 0x12240bb84af0f06 0x5e43e88e0904ca 0x594079804700d2 0x11c60c87c0808f)))) (q (q (q (w 0x1d3c431803d0f2e 0x1fb42eb87591122 0x10401e8173000e 0x3ccc45e403d807a) (w 0x37432540419412 0x8ac33f807c808f 0x152c02088a90ef6 0xbb43c2406983f2)) (q (w 0x1e606988c080e7 0xcfc57f407d84f6 0x32c2a3899e811f 0x224466486e9011e) (w 0x314c36386cb0cde 0xbf2047c18b05da 0x37141be83dd0d9e 0x1d041aa82530ab2))) (q (q (w 0x1c3438786cd0dbe 0x23c25a83130e2a 0x1f0204ac3fd05da 0x3312039c14d00e6) (w 0xc4c2ac8d770cc2 0x2540478487063a 0x4ec039809587fa 0x249c22f84651b72)) (q (w 0x2e9a039c7e902f2 0x16742d1808f061e 0x147c2e28cab0bde 0x1f43e040a98c52) (w 0x117c23282ed0152 0x2e02065c7ed02f2 0x108c3f680cb1a4a 0x36a43f580730a3e)))))))) (q (q (q (q (q (q (q (w 0x32e1cb8b6080e7 0x34628f83850fc5 0x12f4429830904c5 0x35e3158227093e) (w 0x1e5c222823d0fda 0xb449387e90fc6 0xb406b40df81a2 0x2c1406540d7888a)) (q (w 0x18ac24f80d7097a 0x117406f40cb888a 0x3a943f440d780e6 0x1f044b187ec81bf) (w 0x32c06f89270112 0x1cc22e80d70fc6 0x2efc3e840738fd6 0x26242a0408980e6))) (q (q (w 0x2d74384872510c6 0x12243e082610f06 0x117c26381a70066 0x1f942f98db908ca) (w 0x108c69289270fc6 0x1f442e284210c6e 0x22d2044c08900e6 0x1cc3e840d78a7e)) (q (w 0x3962f988c881bf 0x1e5c3f4802d0fce 0x22604487e301d3 0x3be23b81730589) (w 0x44e1be838317d1 0x3aac1ea80330f81 0x171428f82710842 0x4863f6862d1b72)))) (q (q (q (w 0x3bc3388cbd0c45 0x32400940ef821e 0x44c49c895d08ee 0x100c0168d9901de) (w 0x117c0b985250f06 0xb43f387e508ca 0x98419b87e90fda 0x18b476981211b72)) (q (w 0x19c2009c5c50fda 0x3c4c08482e500aa 0x23f41918bf280ab 0x15405386510592) (w 0x14941fe811911ce 0x10d406981730b72 0x1f043f2827b098e 0x4843f48ed30026))) (q (q (w 0x1f443f387ed0c5a 0x1cc3cb85c5005a 0x4e3f587e30112 0x1561f6887b0c19) (w 0xe2c006893d0371 0x1bc40ec8c450a06 0x14442e984cb03aa 0x12f41ec89588113)) (q (w 0x1684222802d1126 0x1f9408d87ac81df 0x4663f689270fd2 0x249c3f488670fc9) (w 0x11dc08c81990fda 0x18e445f8ed301de 0x4c3f580cb0b8a 0x11140de40ef88ba))))) (q (q (q (q (w 0x1cc07787d08233 0x1fa414a87c080e7 0x1ca077c7ed124e 0x4c3f584451d12) (w 0x111c31d81168027 0x1fac00580de80e7 0x2c3e840138026 0x45e4b2881a81bf)) (q (w 0x2f6a08dc7a70bf1 0xbd434b41219232 0x21425b412385ca 0x211436587150962) (w 0x21633686730cea 0x1b143858b4d18a5 0x214176865b0212 0x5741dc41318316))) (q (q (w 0x7d41a1808f0dd2 0x62c04284b11466 0x23e23e8112810b 0xec045824b0b0d) (w 0xdac70482210446 0x18ec20781a11482 0x22e43186688077 0x37405885f7127d)) (q (w 0x12744ba81c7032e 0x61418c85a91156 0x7b2058c27b05d6 0x9dc1c78127004e) (w 0x3c6c1b3402793f6 0x67c138836b0572 0x4b44a541138c76 0x2dc4fd41378642)))) (q (q (q (w 0x6205bc129024a 0x2dc0768ced13f6 0x183443c83888033 0x11e071804681db) (w 0x1fa2071c2f7030d 0x3963cb87e701ca 0x11143f180e90fd5 0x25da074c7ed0fd6)) (q (w 0xbb43e88929032a 0x259432d87ad05ba 0x25ec4e1870b1b32 0x1fa40b983fd0c16) (w 0x3a43f58013024b 0x33ac1498cdc8283 0x53e3168ed28297 0x16345c3820d06a9))) (q (q (w 0x38a45e68947043a 0x1f940a787d105da 0x211439280370296 0x1c5438587090d9a) (w 0xff401687e712f6 0x5043f4803782e6 0x3a43f585c50026 0x1f8c3f584231a4a)) (q (w 0x1fb2074c7eb088a 0x3963f5802d01ca 0x4c09285c5006d 0x46a01bc0e50fd6) (w 0x1c7442287411666 0x1c2c38782e505ea 0x131c1fe897b19ba 0xdc3f440e58a4a)))))) (q (q (q (q (q (w 0x3841b8834e806f 0x1c5438586cd0cb6 0x38617689a5096e 0x38a201bc0370f2d) (w 0x1db459d8b87056e 0x1abc2c686b30e4e 0x9ec72981210cb6 0x1c0c5b1411b85da)) (q (w 0x14fc090c5251a2e 0x1f5c3ef87d9024b 0x14fc09087e48283 0xb476487e70fda) (w 0x1fac07480130b8a 0x59403e41218fd2 0x46c6a1846f056a 0x1f9c3e887c105da))) (q (q (w 0x18ac05589ed16ae 0x1e5c01687e30196 0x1fac00981210fd2 0x22da01bc03701d2) (w 0x3f43f285b90162 0xb43e887e706a6 0x1f8c3f4800b03ae 0x139203ec0370fd6)) (q (w 0x25a43e3876101e6 0x1f9c3f6812512c6 0xe32058c14105da 0x32e61d88a302b2) (w 0x28c3db81370289 0x362c09381650326 0x2ccc06587cb01e6 0x1aec33c88630e3e)))) (q (q (q (w 0x69c3b687610ece 0x17cc17684c70c0e 0x202440787db1006 0x75c005802d0162) (w 0x2c6224811d13f6 0x127c3158087192d 0xb4009807d0162 0xde01b87eb0892)) (q (w 0x11ec58a83f90335 0x136c0468df880fb 0x9a429a81b303ee 0x5cc08f408783fa) (w 0x2efc31b87ed1a4a 0xdc3e8842304e2 0x2efa046c0130fd6 0x3a1c3ea40b18afe))) (q (q (w 0x108c04680b10aaa 0x2363f580370a3e 0x168c0198ba90f81 0x17145df83a30b3a) (w 0xce3e886290a3e 0x232055c0ab1659 0xce01b87eb0066 0x1f8c046cda90fd9)) (q (w 0x11ec45e40b193ba 0x69c18a831f07ea 0x24b4076894712fa 0x1f9426382ed0be6) (w 0x2c43f6818b0f7a 0x1fac009879701a2 0x1f02058c033006e 0x87405440cb8472))))) (q (q (q (q (w 0x1c2c38e88451666 0xbb409880a7010a 0x1f9c0c587e5098e 0x2c428480cb005a) (w 0x4c3f580370066 0xb422280aa8027 0x4c28f87e30c52 0x1e5c3f580370162)) (q (w 0xce04680de8027 0x1ddc0198ea50fc5 0x1fac01b80130892 0xdfc29f80248027) (w 0x1cf41da8d7c804b 0xfdc39687250dc6 0x2d2c1c0895c8067 0x3bf41d080a717c6))) (q (q (w 0xff4256837b1aa6 0x11e4232821501b6 0x5cc2af403788fe 0x2f8c2be408581b6) (w 0x11fc6a983a11696 0x2361bf818b0a4e 0x2a621283f110fd 0x17cc4b485670c09)) (q (w 0x11a43b1891c8157 0x12bc4a189ba8163 0x187428040cb87fa 0x174428a81d50586) (w 0xff451180e081a3 0x2232074c469030a 0x46e0c2846911ae 0x251a075c0eb13f5)))) (q (q (q (w 0x1eea08fc2f708d2 0x4863db87b51d2e 0x1fcc3fa80b10f5d 0x2034065880e8163) (w 0x48417b84690662 0x1fac01680130162 0x1ebc1fe811e8263 0x2c424085f30fe6)) (q (w 0x120409840b18fea 0x358209bc0130162 0x17dc15b8529041a 0x149c08f8b9108fe) (w 0xbac511813108d2 0x203c3ef837f07fa 0xb40908137101a 0x36c6dd41318fd6))) (q (q (w 0x5fc05841418cca 0x3d22058c7af0f32 0x25ec0a5cc930b1a 0x204c1bf83fd030e) (w 0x203440782f708d2 0x2c409081370f4a 0x4de3f5802d0026 0x3cb43d08e970f49)) (q (w 0x2c4090813702fe 0x2c63f5802d0026 0x1fec3ff82890fdd 0x2c63f580130162) (w 0x4c209bcf470fbd 0x1f8c0908137030a 0x4c058800b0fc2 0x1f82058c7eb005a))))))) (q (q (q (q (q (q (w 0x204c3cf41218026 0x20bc65388408263 0x4de05680db0282 0xbdc234814f00e1) (w 0xdfc2e0862d026e 0x1e52038c02d0262 0x1c6038881301d2 0x1c43f5847501bd)) (q (w 0x484058816d0fd6 0x1f6c0c2847480e3 0x1c440987a10016 0x38a038c7eb0242) (w 0xff40bf8bdf0296 0x15da071c46906fe 0x14a410687411b42 0x2e4438785f70a56))) (q (q (w 0x61451184b7023e 0x38c3c9800b0f7e 0x11a4065847908fe 0x1f2c3e4890707fa) (w 0x1fac016812100e2 0x2b4234811680e3 0x3d2a071c02d0f3e 0x340c27440e9898e)) (q (w 0x35dc6d087250e82 0x14a4384870f08fe 0x32c2c685f70a56 0x47c2938b91096e) (w 0x38c1bf82f708d2 0x11dc02740e387fa 0xbdc23483370196 0x5fc0c28f2d0f2a)))) (q (q (q (w 0x13e01680e302ca 0x11a449b8f4917bd 0x1bf441940e382fe 0xfd41f68b450e5a) (w 0x53c40184c701c6 0x20246ac85c10c16 0xaac0bf8469005a 0x1e8401688091496)) (q (w 0x1c2c233808c81c7 0x46c4b280cf01b2 0x292c07187db03c6 0x1fac01688090026) (w 0x13c3d0817f015a 0x48403887eb0162 0x1fac03882ab06a6 0x3840a787aa809f))) (q (q (w 0x157c01b80e50f66 0x71406d83fd0b82 0xb43da837f1316 0x3a43d9403782e6) (w 0x1ed41fe85c1029e 0x25201bc037005a 0xdc3d589a9179a 0xb43da837f0a4e)) (q (w 0x5cc3f580130f5e 0x1b5c3d540378f6e 0x72038c78f0016 0x1c243878b990e82) (w 0x149c0548939096a 0x11940bc837f07fa 0x26a403884830196 0xdc3c7800b0f56))))) (q (q (q (q (w 0x13c3d787b70f6a 0x2c43f5802d0026 0x37c3cb401d8fc6 0x19b4472886a806f) (w 0x4843e08e3d04f6 0x1c676982c6809f 0x1fac2e380130c72 0x2563158ed2811b)) (q (w 0x74027808d0fa1 0x2e0058796809f 0x13e3e8804f0fd6 0xbac009849d0f85) (w 0x78a046c17d015a 0x1f22054c01312da 0xb404680a91dfa 0x5f405682eb0fd6))) (q (q (w 0x25ac435408d809e 0xbac36186a7069e 0x2543f640a982fa 0x3240548025058e) (w 0x171c00987bd03c6 0x2343f481210fd6 0x1f0200ec04f003a 0x4c3f0804f0126)) (q (w 0x763d6801d029a 0x13e2278d3b058d 0x124401287610155 0x18e4081408d8916) (w 0x25674b87e28127 0x2163f182830109 0x4c042804f0f81 0xb409087e701fa)))) (q (q (q (w 0x1fac01b80858fd6 0x313c36b87c08153 0x1f843f180a90fd6 0x53a042c013010a) (w 0x2143f440a98b82 0xce413289fc810b 0x389407780ab9052 0x1fac31c801d0126)) (q (w 0x1fac01b87d1010a 0x1fb404688d28163 0xb1c2dd851d1962 0x4c3f380c30f82) (w 0x7409d87eb005a 0x2c417680850952 0xd44353408d8242 0x3ea061ce5306ba))) (q (q (w 0x28c0598b8d0122 0x1c840e381a90186 0x1f942ce852519de 0x170431584b3192e) (w 0x9ec4b180c90fda 0x1f042258193016e 0x4c3f38c4f0f2e 0x7409d87eb005a)) (q (w 0x48405882ed010a 0xd4c3cb401d811a 0x18e40558092810b 0x7600e87e8811b) (w 0x3c5a02ac48500a9 0x113c5df409186fe 0xc3c79840938fa2 0x24a055c0c51dfa)))))) (q (q (q (q (q (w 0x1fac00e80fd0026 0xb404887e68127 0xb1a048c7eb0242 0xbdc05540b194be) (w 0x1fb40468d430f5a 0x9c405887c10122 0x1fac31a81210026 0x23604987d1003a)) (q (w 0x962048c1210aa6 0x39fc4268a7f038a 0x19ac353872b0696 0x357447986b70d86) (w 0x239c1bf80db13ee 0x268c1a5409384f6 0xc6447986c30d4e 0x192432886a10126))) (q (q (w 0x239c78980af014e 0xbb406d827b0ad2 0x743f3817106fe 0x4843f5802d011a) (w 0x171c038408d8f82 0x1c63f58013011a 0x1c431480910fd9 0x13b2038c01d0fd6)) (q (w 0xa0c4c0408d8466 0xdc3de837f010a 0x4c03887e10fd6 0x3a943cb40138952) (w 0x743f580130fc6 0x30043ff401380e2 0x740228012803b 0x4c2ed875b0d76)))) (q (q (q (w 0x1a5c6f28074803b 0x1c64458012808b 0x1e6c2ed876f0f49 0x41200ec01d0026) (w 0x1abc3ac86e30022 0x1d600985db0eb6 0x1aec40a894f1a71 0x1d043a787250eb6)) (q (w 0x24600985db0eae 0x1abc4a48f0500e9 0x176c3ab87410eb6 0x1d604883fd0026) (w 0x24403a82090209 0x2c2c40783fd0022 0x1d64371875b0d5e 0x4c2ed87570e82))) (q (q (w 0x4403887fe8023 0x1f460a4011803a 0x37743b288fd0d36 0x1e941fe853f0122) (w 0x7400887a10f36 0x1d3c3ab88630e82 0x2a92008c0130bb6 0x4a00ec05b0036)) (q (w 0x1e2c603407591aa 0x247431e87b704c2 0x22443a888450baa 0x1f2c00985db0eb2) (w 0x4403ac0750fb6 0x2260448aae80fb 0x1f2018c3b30061 0x59400b407d9b52))))) (q (q (q (q (w 0x15cc126822d142a 0x2c5c31e87bb1baa 0x201c46688df0a4a 0x1f3c40685d50112) (w 0x1abc40783fd0022 0x22443a888450eb6 0x177c3ab87410eb2 0x1f7a00bc01300fa)) (q (w 0x203c00b80918056 0x1d200bc01300fa 0x3a5203ac013107e 0x6241fd8067011e) (w 0x1eec130878d132e 0x22442ea88cd0c7a 0x203c00985d70eb2 0x1d440787cf0122))) (q (q (w 0x5e0098011002e 0x1740b786631b69 0x1ec409182610f0e 0x263455f85251d32) (w 0x2243fb863d0be6 0x1d6c33a87ff0baa 0x1d3c4318751108a 0x1fec2eb87570e82)) (q (w 0x267c56d405d8026 0x29c34b80679696 0xba416f824f015e 0xc843a68a9500c6) (w 0x4c2eb875b0d9a 0x1fec02e87d50ffe 0x4e400b80110f8a 0x1f143fc805d0faa)))) (q (q (q (w 0x4a02ec0170022 0x1743fd806388da 0x98200bc0170ffe 0x2e5c3be878f0c7a) (w 0x1e842ea879517ce 0x175c3ac88910f36 0x5c3c980130f4a 0x1e943cd883f0022)) (q (w 0x4c0038013002e 0xcac2f280448023 0x1aec3a78a85106a 0x266c3ad86af0cea) (w 0x175c3a888450be6 0xd5c34b40178026 0x19d40d8810f0212 0x123c3af40458d5e))) (q (q (w 0x2b04033812280bb 0x29c3f387c10112 0x1f4475a8045015e 0x1d3c431875b002e) (w 0x1d4442285f31336 0x4c01580130bae 0x1741b140178fda 0x345c16e82e507ca)) (q (w 0x22413787e51582 0x3ad43f387c10f06 0x218c3e8816f02ce 0x5943ab87410e9e) (w 0x44254801700e2 0x1d4442285f31336 0x5c0b880130bae 0x55416740178fda))))))))) (q (q (q (q (q (q (q (q (w 0xb9413e85fb064e 0x17cc3a788630eb6 0x12a403187ec8057 0x4a008c0170022) (w 0x4a008c011000e 0x1b541d640178862 0x1ed405e878880bb 0x176080805c80c7)) (q (w 0x2912008c0110fd1 0x1032033c15702b2 0x19c0854075892a 0x443cb4067821e) (w 0x15d41f785588023 0xf43f0407d8ae6 0x1f3a044c0130fc6 0x1c406408f800e))) (q (q (w 0x24e26888968123 0x117c1e482371269 0x301c1d888951046 0x21142f9848917f2) (w 0x22443a788630ea2 0x29e00985db0eb2 0x442b480710f8a 0x29e2b480a68157)) (q (w 0x1fbc65f845b0fa9 0x4405580a70ff2 0x1f02053c0130bb6 0xec03140ab80e2) (w 0x1f441388e5f197e 0x1d6c33a80110fc2 0x2ac05380130bb6 0x176c3ad86cd1b8e)))) (q (q (q (w 0x125404940638026 0x1d6c33a874f01aa 0x15a403180130bb6 0x1c3ef40638022) (w 0x29e03f80128127 0xc3c4a5406380c6 0x6b41b184c71666 0x194434282dd0932)) (q (w 0x1c7447e86970dd6 0x36940d8874f10c6 0x15c3578751108a 0x1d6c33a806700b6) (w 0xcba055c0130bae 0x59402240b18a96 0x1d6c3578da50156 0x2c42eb8751108a))) (q (q (w 0x1eb2022c2710026 0x11405687c11cbe 0x18c008808900e2 0xe4009807f0fa2) (w 0xe600980110ad2 0xeb2022cb6f0025 0x1a1c32286d300ae 0xd40c640578d02)) (q (w 0x165c66f84ed018e 0xdfc0d682990b2a 0x83c49d40358026 0x36c11a8bdb09a2) (w 0x20e466b86750d76 0x1d6c35781b10e9e 0x13b2038c0130bae 0xbd42ca8cdf031a))))) (q (q (q (q (w 0xe6c00d829b0532 0x1d64371800100b6 0x6c43a7872506fe 0x4c2eb875b0d5e) (w 0xbd410888828003 0x9b40008057006a 0x1d6c35781b100e2 0x1b8c3928751108a)) (q (w 0x20e466b837f0eb2 0x15a400985d70e9e 0x2b5c1cc4001808a 0x28f44b78d29082e) (w 0x36c6ae83df17a2 0x1b8c392875b0d76 0x20e466b837f0eb2 0x6e00985d70e9e))) (q (q (w 0x105c1e9808d0731 0x28f4063896f0b26 0xdfc3ac86e30e4a 0x175c3a7883919ae) (w 0x192463a40358026 0x6c01a80d900ba 0x15a40228001015e 0x1d64371874f0e4a)) (q (w 0xe4009837f0bae 0x1a72000c0630022 0x119c2308b151af2 0x600087968023) (w 0x382a008c1850021 0x6e2e980f5051a 0x4c44e84330e31 0xe60038806806b)))) (q (q (q (w 0x3d9a022c007101d 0x14b456f405788ca 0x149454c405b933a 0x9c4481405d8026) (w 0x1fcc6c480d080c7 0x358c63b811507c6 0x1842038c0010ba2 0x125c644408d8ee2)) (q (w 0xcb4412889f087e 0x1d3c35788630656 0x17cc2ed8aa30eb6 0x1c04640ab8026) (w 0x176400980010132 0x1841a6408d8026 0x6a43b886b1074e 0xbb472989490006))) (q (q (w 0x4c13d8e45000e 0x1abc0468039011e 0x17643ad86cd0d76 0xe00980010132) (w 0x4c00380730225 0x216a01cc0010132 0x111c19688250cbe 0xe43e840618002)) (q (w 0x141c02240038006 0xef46c5408d8026 0x1aec22c408f9332 0x176423b875b08e6) (w 0x23c3e5832d1846 0x11404687db033e 0x422380130006 0x141c00940038fc2)))))) (q (q (q (q (q (w 0x2360098091008b 0xe04480030fcd 0x405b8bdd1221 0x2dfc01382bc8123) (w 0x3cc6228bff0782 0x111c009800703aa 0x67c04740278002 0x9e0008447004e)) (q (w 0x3722047c5690f82 0x14a41968463059e 0x307454c8607027e 0x1d6c357805d05ee) (w 0x17cc4cd874f10c6 0x4c2ec8751108a 0x3c023405d84f6 0xcb4239812310b6))) (q (q (w 0x28043d98477157e 0x4223800700ba 0x1d6c35d8569004e 0x17cc1958751108a) (w 0x3e00985d90e9e 0x3c0c980190fa1 0x1140008447011e 0xb2a007c0030fc2)) (q (w 0x149400985691492 0x1fb4001800f1002 0xe3f18013000e 0x3e26780ab0f7d) (w 0x3c01c80ab0f95 0xc2678071008a 0x21c186400f8fc2 0x67c1b582b905a2)))) (q (q (q (w 0x146c03982710c76 0x4404808d0fb2 0x4c3f080070006 0x6400787ec8033) (w 0xd2007c013000e 0x132435e86810246 0x1d4403084151842 0x1c1c431875b0d76)) (q (w 0x17643a785f30656 0x9c3e085cf0026 0x3c00184cf0ad2 0x1c3f687e70fc2) (w 0x1e0a001c7e30026 0xc84126827317aa 0x344488806b0a16 0x4c00087e90f82))) (q (q (w 0x3440758344801f 0x1f043e8851503aa 0x1bfc000800f0fd2 0x5c001400f8006) (w 0x1f9c009807f001e 0x4c2708c19001f 0x6645087d0802f 0x4a00bc017014d)) (q (w 0x141c3e94027885a 0x9e01380a6806b 0x29c00984e1006a 0x40c88090806b) (w 0x9c3e1844d0aca 0x12a42ea8035014e 0x5c00984e1001e 0x4c270800f007a))))) (q (q (q (q (w 0x29c03d8012801f 0x9e00787e6802f 0x20e416c8dcb0a09 0xdfc2eb8c550e9e) (w 0x9c05380170556 0x1a6a00bc7e10026 0x1d34213802b1896 0xbb400985f30642)) (q (w 0x1d44422875b0d9a 0x28d41db8321148a 0x4c2f982ed16a6 0x5a013c751108a) (w 0x9a015c013007a 0x17643a788630a6e 0x5c21180030026 0x1c3f6802b0fa2))) (q (q (w 0x106c09140278026 0x138c06e86e518f6 0xabc1d38497091e 0xcb46118bcf12a2) (w 0x1d4442286af0846 0x9ec3a787250462 0x17643ab875b0d76 0xc00980170be6)) (q (w 0xac3f680170846 0xe3e08013000e 0x28416081cd0681 0x174c146841f188a) (w 0xd1c15583e68027 0xc00b8001001e 0x222001c02b004e 0x5c00184470846)))) (q (q (q (w 0x14fc26b40018002 0x13ec06484f88007 0x177c29f831b0e9e 0x5e1248056801f) (w 0x162013c0e70971 0x2a14693402b80a2 0x191c75a8f61019a 0x1aec069832d02ce)) (q (w 0x1d3c431875b0cea 0x18cc11d40358bae 0x22440888a888073 0x1adc35c82f10e82) (w 0x62c1fe8b3700f2 0x1164798922807b 0x1a5c002895b0a75 0xbc40868f610212))) (q (q (w 0x14c47980450cd6 0xe2002c37f01b6 0x13cc49a40398002 0xbbc02b845f0d22) (w 0x32cc1d884b10a9a 0x218c3a888450902 0x17cc3ac88910e9e 0x7cc6838dee808f)) (q (w 0x13d2028c1d303de 0x1a412440598912 0x117c02b82e30cee 0xc84690805908ca) (w 0x36aa02cc5f30912 0x17638089c9049a 0xa42d989410885 0xa1c15082a505ba))))))) (q (q (q (q (q (q (w 0x1341398e231ea2 0x16fc03280f103ee 0x6dc46881bf1b72 0x42f981430a36) (w 0x3403584fe809b 0x18402687ec80c3 0x16fc4f388d1037e 0x1e5c000851b036e)) (q (w 0x1c3f5404d8fc2 0x1e92026c04d00d3 0x1c63d18007107e 0x26e40088043114d) (w 0x1b3440487b7030a 0x1d3c392875b0d76 0xc6c2eb87591122 0x1f0444287e88023))) (q (q (w 0x236414f82dd0fda 0x1d44422875b0d9a 0x42eb874f10c6 0x2a6c60280108087) (w 0x218c2f98a35152e 0x36e43f685d70e9e 0x6dc0e787eb0086 0x1c40348001009a)) (q (w 0x19426187808023 0x279c3d580610306 0x6fc2df80210286 0x428d81b711a2) (w 0x843d240438f2e 0x1f42026c0010126 0x44034c0010042 0x1e7c045874e80e3)))) (q (q (q (w 0x13401181cf0bae 0x4402187a1000e 0x1f72021c00100e2 0x4402187a30042) (w 0x22843e040118002 0x1fac00880070fda 0x10e03487968023 0x300c3f640118022)) (q (w 0xc141f4404d800e 0x1c60008db908d2 0x463e0804d0021 0xc1400ac015053d) (w 0x428d81b70b7e 0x4600887ea809b 0x1eb2039c1730879 0xdfc24081430236))) (q (q (w 0x175449380370fda 0x142428c82910fc2 0x1fa43cb80110002 0x3554234805880f3) (w 0x32ac3f685f300aa 0x1754493818b0b7e 0x17145da407b8002 0x1f4400089210c6e)) (q (w 0x12a400880fd0a32 0x1fa4008807900f6 0x75c01387e080f3 0x1e401b85d5124e) (w 0x5203dc0110f2e 0x6dc28e80010b7e 0x6541e640158002 0x1ec3e040878002))))) (q (q (q (q (w 0x1b1c29586b480f7 0x34c18c8c2b1202 0xb740c5868b044a 0x1eb2044c001002a) (w 0xb41fe808900ba 0x6dc03d834700f2 0x400880150a3a 0x61c3d6405d8f82)) (q (w 0x541fe82dd060a 0x405487ed0be6 0x4403c805d0fa2 0x50c3cb401180f6) (w 0x30c43c140158002 0xb540fb824d04e6 0x146c4f3806100ca 0x1f4427085bf036e))) (q (q (w 0x543d687970042 0x26843cb40158002 0x6040ff878280bb 0xb5429185f3130e) (w 0x6dc0a184d90f5a 0x1e5c01087d10b7e 0x1f8c02e87eb00fe 0x132c28680010022)) (q (w 0x1fc00a831b0fce 0x843e8805d0fd6 0x443cb87e90fc6 0x415040158002) (w 0x18600082a480bb 0xa7a03cc0010545 0x405c407b8002 0x22e00081aa8113)))) (q (q (q (w 0x16fa046c0010b79 0x4142408f8002 0x24e00082868123 0x199a04cc00111b5) (w 0x42cc40a18002 0x2a6000868a814f 0x26ca055c0010d31 0x435540ad8002)) (q (w 0x2c600086ac815f 0x1cba059c0010e21 0x440c40b78002 0x2f6000881e8173) (w 0x2122061c0011041 0x442a40c58002 0x32e0008864818f 0x2342066c00105f5))) (q (q (w 0x446240cf8002 0x356000829081a3 0x230a06cc00111f5 0x402440dd8002) (w 0x37e0008ca08093 0x244a04dc0010135 0x458c40e18002 0x396000891a81c7)) (q (w 0x10da073c0011241 0x409e40e98002 0x2ee00080ba81d7 0x2fa077c0011059) (w 0x446c40bf8002 0x3ee000830481eb 0x76a080c0010cad 0x407f41038002)))))) (q (q (q (q (q (w 0x41600081b681ff 0x77a010c0010041 0x410d41098002 0x43600081b48217) (w 0x6ba03bc00100ed 0x40f3410f8002 0x44e00089e68223 0x223a08ac00103d5)) (q (w 0x441841178002 0x47e00081348237 0x130202fc00100bd 0x404e41218002) (w 0x48e000886c813b 0x73a098c00109f9 0x401141358002 0x4de00081be8047))) (q (q (w 0xba099c0010265 0x33c76940018002 0xbc40af402f8c6a 0x21d45228bcf05c6) (w 0x202c2e78136819f 0x4e62878014826f 0xcca008c0110fc5 0x4f62ed875b0d9a)) (q (w 0xbe28d8105005d 0x4409c813f8fd6 0x36ac12281ee8273 0x1eb2031c27100c6) (w 0x9c402681f70056 0x19d428d81050fa2 0x4e400a85db0eb6 0x3da400f80b68057)))) (q (q (q (w 0x103c312806f0976 0xf44031803f145e 0x13840f781f71b56 0x4dc31d827107b6) (w 0x41428d802b0fba 0x277409c801501fa 0x254c3f640158022 0x4400a813f000e)) (q (w 0x1f9a003c7c10fd2 0x1c0088447001e 0x32007c1d70fd6 0x10ec7b480f10262) (w 0x11dc2c684e706f2 0x218c29f88dd0c1e 0xc6c61240158e4a 0x1d3c1968014803f))) (q (q (w 0x44c00787d90bae 0x440478021088e 0x1e7a007c007020a 0x3e003800f184e) (w 0x3c3d181d70fd5 0x15a409a80110232 0xc003400f800e 0x143c0074003801e)) (q (w 0x9e407d805c802b 0x17cc01a8abb0f6a 0xc00a87d9065a 0x23c2ef875b0d76) (w 0x1fac0078105000e 0x15a409a80110232 0x3643f54003800e 0xc4a940078fa2))))) (q (q (q (q (w 0x3e03f87ea8007 0x32c43f640158006 0x23c00a851d0022 0x142001c7c10006) (w 0x1fa43cb80ef0a36 0xc08d8117020a 0x1b346f482c08023 0x176c570875b0192)) (q (w 0x28c08b82dd0122 0x3200ac0770236 0x41404780c70226 0x36e451a402b8006) (w 0x5201ac07f0fc6 0x355200ac0030ba6 0x1f8c3f6803f9b72 0x543f581190a12))) (q (q (w 0x146c02880e90276 0xc08b811b020a 0xb64573804a802b 0x1d443a786cd108a) (w 0x1b9c23584630eb6 0x1fc2f98a350bb6 0x1f9c3f08077099e 0x29a025c0030136)) (q (w 0x235c1878b710192 0x1fb46dc84811562 0x1fac01785090fc6 0x4ec00a87e10096) (w 0x1fa428d805101d2 0x45c16e811b020a 0x46008800300ee 0x24406180bb0019)))) (q (q (q (w 0x7ba00ac0030236 0x146c13880ad039a 0x45c08287e90fa2 0xd2008c0110006) (w 0x27400a811705ba 0xdf42ac402f8006 0x14a46d08d3909d6 0x115c304812f025a)) (q (w 0x21143928741028a 0x1c2c384870f0cf2 0x13146dc85e70e2a 0x147429980290386) (w 0x3a43f1802f0fd6 0x26c048808f0fce 0x28c08b82dd020a 0x174c03b80110236))) (q (q (w 0x56001809d002a 0x2cc15f89b10181 0x45c0828091039a 0x3a017c0030236) (w 0x26c3f387970396 0xac008811705ba 0x5408c8003013a 0x5404a87e0802b)) (q (w 0x1f9c01785c7001e 0xae00880030136 0x1fac00784811661 0x13a017c7e30fc2) (w 0x2a46dc802f06a6 0x45c15587e30056 0xae001801500ee 0x1fac007898f0bad)))))))) (q (q (q (q (q (w 0x26c3f380150fc2 0x1f2017c0110006 0xc7c18a80331aee 0x13c439e84910916) (w 0x70c262853f13c2 0x1fb41bf802511a6 0x147465885330052 0x1f84015802f0b8e)) (q (w 0x26c048808f0fce 0xc08d8117020a 0x40a008c0150022 0x96c0e681ed1362) (w 0x45c08287d1015a 0xe00880030236 0x1faa008c0210f2d 0x29b200ac7d103d2))) (q (q (w 0x4cc3f38a490692 0x15a407982c30386 0xc3f285d30122 0xb5c0878202804b) (w 0x3404480bd00f6 0x1ea014ca63023e 0xae080800d021a 0x43c086801b0019)) (q (w 0x1c406f401b813a 0x300c3e0809d0036 0x1f8c00a80110912 0xb9c34d40158fc2) (w 0x543f5402f85f2 0x147c06a8796802b 0xd600187e48067 0x249c02c85f300a9)))) (q (q (q (w 0x540b985d50fa2 0xce00a80330276 0x2ac065810d13e9 0x1714046809d0202) (w 0xce01987e08097 0xce019803f0fa1 0x2d9c0408055002d 0x175449387e9024a)) (q (w 0x62c01a831b0be6 0x17a43e08d250fa2 0x23430585c50096 0x4943ed40178fc2) (w 0x36e401f87d70fb2 0x19040018017005a 0x1f8c00a860b0066 0x40888028802f))) (q (q (w 0x1fa428f80e68003 0x1cc3cb40298b8a 0xff43e089270042 0xa42ea860b0096) (w 0xa3a019c015002e 0x26dc017872510c6 0x35940bf81870e12 0x66c23d83a10f66)) (q (w 0x14fc20380ed024a 0x1f9c00185f307fa 0xb40198db90016 0x1f8c00a80170052) (w 0x22843eb400b8fc2 0x304a00ac003100a 0x38a00bc00b09aa 0xc944228d4b12c2))))) (q (q (w 0x3ac7aa80810ea2 0x12043ee85d7148a 0x5c2f984c70016 0x2a00ac00b002a) (w 0x5600a89270032 0x1f0403b80470bad 0x2e6c20e87d8802f 0x1fac24080170f7e)) (w 0x2a00ac0150016 0xb1c3e040178de6 0x5c001800b0846 0x15802a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76775866311992702976336006),(1,229),(2,17115575176317255045615893086040432646),(3,123709487513664),(5,15033426006),(7,2031742),(8,1581080),(9,628938526804151435324902506643),(10,1008911878171000929),(13,118210453495973),(14,12101573072440155906053),(15,4686017992406457655351),(16,1581209),(17,100059853537304),(18,7932924194548079272001),(19,4169428084752130777143),(21,103364630298758),(22,2040039),(24,812187196989062725698027372621),(26,100),(27,16710631448),(28,140202833617041),(29,8892344059559316684945),(30,279805582297312134993411457049),(32,7748194936498224836867085530775596),(33,524312),(34,215422725435855409591183736854),(36,140200686051463),(37,1144051208979669149),(41,292766415063351318),(43,224306882388046),(45,14021128844563725459533),(47,1013428673951506568),(48,134152365310100),(51,10330748704952156323848),(52,1253440),(58,1860113651978985559),(59,12281454625),(60,134153036513428),(61,12617810068),(65,136905372737751),(66,16710549528),(67,1153061705292685457),(69,160531650748420),(70,2040053),(72,1499315),(73,1532083),(76,10268876828),(78,14429905031),(79,10469515325),(80,136901815623844),(82,19647295278696244109811718),(84,12685000861),(87,140754200363191),(88,140200686051478),(90,108210667235642776568061984),(92,136901815582853),(95,1121514515252584593),(98,972895727750684819),(102,2361457992901016780828),(103,38387859389289551729508398),(104,134153036341395),(106,136904768675993),(107,38387896287284599861149758),(110,1121502422369681556),(112,16845668500),(114,1107994922022281365),(116,10000318492),(119,10268876934),(122,10537345173),(124,84122438541446),(125,12953559197),(127,8191327264456335106196),(128,10537312390),(132,134153036308627),(133,16845865108),(134,1351813),(135,1417381),(137,134151425695891),(138,134156056207497),(142,136903627317395),(143,12617719941),(144,1148554806459408530),(145,135252883775671),(158,572023677492060185),(169,136903694753904),(180,933445177148479586952867667990),(229,4685981958109330374681),(240,8377269068686499480202566817071126),(265,1603336997245001773),(292,224854490456110),(298,779214006007242888),(355,136904500232375),(357,572023680713736300),(358,1396149423549374486),(362,12886179901),(364,1860056472005304399),(365,633902378359595161836838142124),(383,140202833617053),(420,13245334264205454123073),(451,463918594066161671),(487,33854018585800178959499308),(491,7220805244477473225539284913045550),(517,1878063173798952996),(531,224308895670348),(535,13909885463704762040407),(569,8523395679932774555780),(589,27252176056876435226867050288893141009),(593,47189460025189667559203125477257748500),(604,4169428084752130777110),(619,572023680511959065),(623,1873559574171623441),(757,9445746394409080692769),(765,210015244501051),(803,1396185707164516377),(807,213858904293420),(812,7707630120313309832032058803175470),(825,3514649),(826,3547417),(828,3547421),(836,3350821),(858,1042364253457843256099583762454),(861,3547447),(870,3547457),(880,3481929),(881,3514697),(889,8523538487),(896,105565801275548),(910,3416421),(911,3449189),(914,3383655),(928,3481969),(933,544971293200973856),(934,572023677492101152),(937,69827109421148),(968,73751227189444172354920472),(979,208914457829467),(1051,84628017399257081986621460),(1052,3383639),(1058,3416445),(1073,3383679),(1105,1720444882952658999),(1118,3320765255823988736044),(1145,15237402456538739040278),(1152,32643395485580735895830550),(1171,983142),(1190,945824577209174881343627485228),(1206,117659958190103),(1213,1585329197751697440),(1219,4501491978483175751712),(1221,3800421130838347137049),(1222,1697926886091169821),(1226,1711434936194211932),(1230,208915397189701),(1248,24181099080591836279111688),(1256,210023768047710),(1270,1121530462735098049),(1288,210015244443703),(1299,972865490711134341),(1306,69827109290044),(1314,69827109306430),(1324,69827109421116),(1325,84122438541444),(1334,1612349146651205670),(1353,210015244443713),(1354,572023677492002848),(1357,1035913683047817277),(1374,1603343596663906372),(1378,118209782145156),(1379,1720444884831576111),(1381,12214018071),(1395,1441221704109482016),(1404,33854018585804027250196524),(1419,1657386792057962544),(1433,195719848542285),(1444,1107989974220161199),(1451,1148554809278390455),(1459,4685981958111746310204),(1475,1612350795918622799),(1485,6752080354657738432599),(1508,1603340847884836900),(1511,69827109437502),(1522,10330613566177009647636),(1541,1121530463808921815),(1553,69827109306423),(1554,572023680713678910),(1580,210015244501039),(1584,69827109249089),(1600,8302034750497363517593),(1611,1148554810553540761),(1613,66524816064541),(1615,1878063173933506628),(1621,140204444647665),(1622,1148554810553540823),(1646,4169419077553211539488),(1662,69827109249079),(1669,67103352950413652806238343),(1670,14094852773213029195801),(1671,188022595969049),(1682,136903760986136),(1687,1396185707164614681),(1701,1878070870380658733),(1703,13909417055807471452239),(1711,1540300897388216345),(1719,1720444884228038718),(1740,9663881225),(1741,1540282755446259737),(1756,10469777501),(1759,4685981958111746375745),(1791,1711434935388610605),(1867,572019281996030039),(1868,115465993148859566883962927),(1871,13208377720165357772847),(1882,1720444884832100399),(1891,69826572509271),(1922,1657386790648389669),(1928,1540300897656692758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722807 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1f9a00bccfd0fd5 0x2e6c24085d7085e 0x2c00b87eb0f82 0x108c2278152802f) (w 0x2c00a80170042 0x665088022802b 0x249c0058e970029 0x20da005c0170baa)) (q (w 0xe1c33581c5014a 0xdfc479898b008a 0x2c3f1401581b6 0x4a45138a5a8017) (w 0x342c06280f8802f 0x264011c19300be 0x8a014c4470f5a 0xa2011c44701ea))) (q (q (w 0xc6c52284771936 0x39407f40298016 0x8c3d485d31902 0xc8464d8a4508ee) (w 0xa6014800b088e 0x33c017c05b1179 0x291456383d3091e 0x1c741908a95179e)) (q (w 0x1b34573874f10c6 0x1d444228dff0eb6 0xce01a85f30bb2 0xa43f0403f80ee) (w 0xabc02d894c8053 0x1aec019815902d2 0x21146ff871d0eb6 0x228c18d85f30ea2)))) (q (q (q (w 0xd42ec874f10c6 0x11401f8792808b 0x302c3f440298052 0x1f8400587eb011a) (w 0xa63cb80690052 0xce01481710065 0xa046a5802f15f1 0x125c24782330b2a)) (q (w 0x135c61186471a5e 0x211438e875b0d76 0x17cc01a85d90ea2 0x28c033402f8052) (w 0xec0918d9900f6 0x9c43e085d30036 0x1d6c33a800b0fa2 0xbc01980290bb2))) (q (q (w 0x20c3f587e90fc2 0x4c00640298016 0x4e04e8101158a 0xa63f480290fc1) (w 0x8404e85d30001 0x10c63080288003 0x1bcc01440218fd6 0x343c2fd8040805f)) (q (w 0x1d3c4318839092a 0xb646a580290bb6 0x211438e84c700b6 0x176c3a785f30ea2) (w 0xf3a019c029006a 0x34346cd85fb18b2 0x352a01dc029092a 0xcc6af803b0b26))))) (q (q (q (q (w 0x1d3c43188390ea2 0x8401a80290bb6 0x2bc3e040218fd6 0x8431a851f005e) (w 0x1d2a010c7e90016 0x2c5228a350bd6 0x47c2398a9a8053 0xb7400584470046)) (q (w 0x7c0148a4508ee 0x2c223831b0042 0x842b4863f0fd6 0x1e5c3f0860b068e) (w 0x94010401f8f82 0x7e00f87e10f2e 0x2d9c4c3816b0f69 0x8429285f3013e))) (q (q (w 0x45402f80350642 0x1114046802d01aa 0x8e005801f0fc2 0x35c3b98395193d) (w 0x17cc2928dbf1ade 0x1e743c9879f0636 0x7c01680210046 0x182c00040238006)) (q (w 0x3dc3c88b668003 0x70c15f82c3061e 0x1e7c29f834914da 0x8c04880010f3a) (w 0xb404687e10b8a 0x60018021003e 0x200fc6b50ee9 0x8e3f587c1027a)))) (q (q (q (w 0x1b6421380310ea5 0x92424b856f0ada 0x3ad46128a45179e 0x218c190874d152a) (w 0x17643ac86e30e9e 0x8c03b80210be6 0x4c004802a804b 0x261c16e82f30f72)) (q (w 0xd1c305809d0642 0x201429285f300ee 0x8c01280030042 0x3a7c178801e8013) (w 0x131c1a481cb1ade 0x1f0449387e501a6 0xc19081710042 0x600480010baa))) (q (q (w 0x17cc1a382d5130d 0xd419080210a4a 0x403b860b0096 0x22a000c7e10012) (w 0x1f42004c64f0d02 0x16541eb40138002 0x34c697848f059a 0x1aec6a7860b13a2)) (q (w 0x3a643a8871d0eb6 0x218c2f987570e82 0x442928a590e9e 0x4c01a80210bb2) (w 0x1c00540118f82 0x4600880078002 0x1f4400d80e900f5 0x149452c82dd013a)))))) (q (q (q (q (q (w 0xd42ec898d0042 0x1c00880210002 0x218c54980018fc2 0x2003c5d90e9e) (w 0x463a788630032 0x1964066899d0425 0x353c00584a9131a 0x3a643a888450e3a)) (q (w 0x14942f987570e82 0xb343a788630042 0x296400380db1e22 0x20e43ad86bb0a4a) (w 0x401085d90e9e 0xd42ec80110f82 0x1d43f34007800e 0x17643a782cb0a7e))) (q (q (w 0x401080350a4a 0x3b1c0104007800e 0x1c3f540018002 0xb400087e6800f) (w 0x1e0078001800e 0x7141c380150009 0xc640b8837f1316 0x24419e8b48800b)) (q (w 0x43f6400b8b9a 0x15e410584a28003 0x51c74f8b871666 0x19e4392871f0e82) (w 0x1db43b087670ed2 0x36e426385250c12 0x1f8c3f282d507fa 0x3d43f480990fce)))) (q (q (q (w 0x49c0b280a30f82 0x1f84692811d002e 0x325c655802d068e 0xc003808d0002) (w 0x1f9c01387e8801f 0xb400787e3010a 0x2340008c971956 0x126c3c1400f800e)) (q (w 0xb43f380bf0292 0x952008c0030fca 0x1c040d1830b03ba 0x4ac03080930022) (w 0x34077811f021a 0x1f84692811d01e2 0x1fa464b802d068e 0x2340008cab001e))) (q (q (w 0x12e43f14011800e 0xb400887e70fd2 0x40468c971956 0x3e00780c9000e) (w 0x1f943c1840b09bd 0xb740d280030fd2 0x1b400681090226 0x32ac007806b00ca)) (q (w 0x1e5c003808d0002 0xb7413c8078801f 0xc640298901007a 0x3c292818b01a6) (w 0x465587e90fca 0x1c01687e7011a 0x3a008c0030f82 0x81c00440139596))))) (q (q (q (q (w 0x134c05a8b1706e6 0x1c943a086cb157a 0x19ac33886730e3a 0x4c0298be50cda) (w 0x62c1fe80110146 0x1f0401687e7098e 0x1fa43f28525001e 0x1c04680011956)) (q (w 0x143f040098006 0x1f0400487e3195a 0x23401680010fce 0x482002c00f000e) (w 0x23405480a101a2 0x26002800b000e 0x1f9416a8db919b9 0x465580090fd2))) (q (q (w 0x1dc003808d068e 0xb1a004c003000a 0x1c00087e316ae 0x160018009000a) (w 0x1f42004c10f05b5 0x24c004400f800a 0x23403c807b0216 0x1c007862d0b82)) (q (w 0x465587e88013 0x22a008c007011a 0x1a245e4801d1e0a 0x15c38e86e10e82) (w 0x41c1be866d0ce2 0x246cc80a31382 0x18b46dc80fb010e 0x1f94292802d0fce)))) (q (q (q (w 0x3c1fe80d302e6 0x1401b80010fc6 0xc00887c1000e 0x3a7c2fb83d68013) (w 0x1c943d38995170e 0x1c2c384871d108a 0x5cc0048cdd12f6 0x1f943f184c70a4a)) (q (w 0x4401b87e70f82 0xc003802d000a 0x37404b800c8013 0x2c402481230172) (w 0x170400780910016 0x4004800b800e 0x1c00280368013 0x2f240d280e0800b))) (q (q (w 0x1b6c051871d03c2 0x14941ce89c10dba 0x1eb40bd840106fe 0x25b43f387e50fc2) (w 0xe417f8d990f06 0x4400085c10016 0x18e404689ed005a 0x1400780070012)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h52 h58 h59 h62 h64 h79 h92 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u84 := (R (R (R Z4023 u20 20) u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2722807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4141,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),(R u36 Z2030 36),(R u62 Z3178 62)⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1248 57),Z2388,Z3488⟩,⟨Z567,Z1532,Z2641,Z3742⟩,⟨Z791,(R u36 Z1774 36),Z2906,Z3903⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1110 85),(R (R Z2112 u97 97) u106 106),Z3260⟩,⟨Z455,(R Z1336 u92 92),Z2416,Z3546⟩,⟨(R Z612 u92 92),(R u15 Z1563 15),(R Z2694 u100 100),Z3780⟩,⟨Z823,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2933 121),Z3936⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),Z2221,(R Z3314 u126 126)⟩,⟨Z499,(R Z1390 u92 92),Z2486,Z3613⟩,⟨Z684,(R Z1603 u79 79),Z2812,Z3829⟩,⟨(R Z934 u81 81),(R u101 Z1940 101),(R u121 Z3026 121),(R (R Z4054 u42 42) u106 106)⟩⟩,⟨⟨Z172,Z1216,Z2333,Z3339⟩,⟨Z528,Z1503,Z2594,Z3656⟩,⟨(R u15 Z748 15),Z1648,Z2852,Z3873⟩,⟨(R u84 Z1019 84),(R u101 Z1995 101),Z3090,(R (R Z4114 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4150,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),Z2051,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z402,(R u121 Z1271 121),(R u15 Z2392 15),Z3496⟩,⟨(R (R Z588 u28 28) u44 44),Z1543,Z2645,Z3758⟩,⟨Z795,(R Z1791 u33 33),Z2910,Z3911⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),(R (R Z2194 u44 44) u59 59),Z3295⟩,⟨Z465,(R Z1340 u92 92),Z2435,Z3564⟩,⟨(R Z616 u92 92),(R u15 Z1570 15),(R u62 Z2767 62),Z3787⟩,⟨Z903,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2937 121),Z3945⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2259,Z3319⟩,⟨Z512,Z1447,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3617⟩,⟨Z711,Z1608,Z2823,Z3835⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1961 37),(R u121 Z3036 121),Z4058⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1221 84),(R u62 Z2345 62),Z3417⟩,⟨Z532,Z1511,(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨(R u15 Z779 15),Z1656,Z2859,Z3877⟩,⟨(R u84 Z1028 84),(R u101 Z2000 101),(R Z3101 u92 92),(R (R Z4120 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R Z2058 u100 100),(R (R Z3234 u59 59) u64 64)⟩,⟨Z406,Z1288,Z2399,Z3506⟩,⟨Z592,Z1554,(R u84 Z2677 84),Z3762⟩,⟨Z815,(R (R Z1813 u97 97) u100 100),(R u57 Z2925 57),Z3923⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1141 21),Z2201,Z3299⟩,⟨Z476,(R (R Z1365 u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3572⟩,⟨(R Z643 u5 5),Z1580,(R Z2776 u53 53),Z3810⟩,⟨(R u84 Z921 84),(R u37 Z1908 37),(R u121 Z2941 121),Z3952⟩⟩,⟨⟨Z141,Z1192,(R (R Z2275 u100 100) u106 106),Z3325⟩,⟨(R u15 Z517 15),(R u85 Z1475 85),(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨Z720,(R Z1630 u64 64),Z2837,Z3859⟩,⟨(R u84 Z969 84),(R u37 Z1971 37),(R u121 Z3040 121),(R (R Z4068 u42 42) u106 106)⟩⟩,⟨⟨Z258,(R u84 Z1226 84),Z2370,Z3436⟩,⟨Z547,(R u62 Z1515 62),(R Z2620 u59 59),Z3680⟩,⟨(R u15 Z783 15),(R u36 Z1724 36),Z2875,Z3881⟩,⟨(R u84 Z1038 84),Z2019,Z3105,Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1106 85),(R u57 Z2080 57),Z3247⟩,⟨(R u65 Z440 65),(R (R Z1312 u28 28) u58 58),Z2409,Z3524⟩,⟨Z598,(R u15 Z1559 15),Z2684,Z3769⟩,⟨Z819,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3930⟩⟩,⟨⟨(R u1 Z104 1),Z1154,Z2217,Z3309⟩,⟨Z488,Z1381,Z2471,Z3578⟩,⟨(R (R Z670 u69 69) u79 79),Z1588,(R (R Z2803 u117 117) u126 126),Z3823⟩,⟨(R u84 Z925 84),(R u101 Z1932 101),(R u121 Z2945 121),Z3958⟩⟩,⟨⟨(R u36 Z154 36),(R Z1205 u20 20),(R u101 Z2317 101),Z3330⟩,⟨Z521,(R u85 Z1488 85),Z2589,Z3651⟩,⟨(R u15 Z731 15),Z1636,Z2841,Z3863⟩,⟨Z980,(R u101 Z1985 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4072⟩⟩,⟨⟨Z288,Z1235,Z2383,Z3458⟩,⟨(R Z560 u79 79),(R u62 Z1520 62),Z2632,Z3719⟩,⟨(R u15 Z787 15),Z1765,(R (R Z2885 u52 52) u64 64),Z3885⟩,⟨(R u21 Z1044 21),Z2025,(R u57 Z3117 57),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4144,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2031,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z360,(R u57 Z1251 57),(R u15 Z2389 15),Z3489⟩,⟨Z570,Z1537,Z2642,Z3746⟩,⟨Z792,(R u36 Z1775 36),Z2907,(R (R Z3907 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1111 85),Z2170,Z3261⟩,⟨Z459,(R Z1337 u92 92),Z2420,Z3547⟩,⟨Z613,(R u15 Z1565 15),Z2753,Z3783⟩,⟨(R Z827 u79 79),(R u101 Z1889 101),(R u121 Z2934 121),Z3937⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1167 85),Z2222,(R Z3316 u126 126)⟩,⟨Z502,(R Z1391 u92 92),Z2487,Z3614⟩,⟨Z690,(R Z1604 u79 79),Z2813,Z3830⟩,⟨Z936,Z1958,(R u121 Z3027 121),Z4055⟩⟩,⟨⟨(R u84 Z173 84),Z1217,(R u62 Z2339 62),Z3341⟩,⟨(R u15 Z529 15),(R u62 Z1504 62),Z2607,Z3658⟩,⟨(R u15 Z749 15),(R Z1653 u92 92),(R Z2855 u117 117),Z3874⟩,⟨(R u84 Z1022 84),(R u101 Z1996 101),Z3095,(R (R Z4115 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1079 21),Z2052,Z3211⟩,⟨Z403,(R u121 Z1274 121),Z2394,Z3500⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1550 u126 126),Z2646,Z3759⟩,⟨Z796,Z1808,Z2911,Z3914⟩⟩,⟨⟨Z87,(R u21 Z1132 21),(R (R Z2195 u44 44) u59 59),Z3296⟩,⟨Z470,Z1341,Z2437,Z3566⟩,⟨(R Z617 u92 92),Z1571,(R u62 Z2768 62),Z3789⟩,⟨(R (R Z904 u17 17) u20 20),Z1905,(R u121 Z2938 121),Z3946⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),Z2268,Z3321⟩,⟨(R u15 Z513 15),(R u21 Z1449 21),(R u121 Z2516 121),Z3618⟩,⟨Z714,(R Z1627 u28 28),Z2824,Z3837⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1962 37),(R u121 Z3037 121),Z4061⟩⟩,⟨⟨(R u84 Z181 84),Z1222,(R u62 Z2349 62),Z3432⟩,⟨Z541,Z1512,(R Z2617 u52 52),Z3666⟩,⟨(R u15 Z780 15),(R Z1657 u92 92),Z2862,Z3878⟩,⟨(R u84 Z1031 84),Z2011,(R Z3102 u92 92),(R (R Z4121 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1085 21),(R Z2060 u100 100),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z408 1),Z1305,(R u15 Z2400 15),Z3517⟩,⟨Z593,(R u15 Z1556 15),Z2678,Z3763⟩,⟨Z816,(R (R Z1814 u97 97) u100 100),(R u57 Z2926 57),Z3924⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1142 21),Z2203,Z3300⟩,⟨(R Z481 u42 42),(R (R Z1366 u28 28) u59 59),(R Z2459 u64 64),Z3574⟩,⟨Z650,Z1583,Z2791,Z3816⟩,⟨(R u84 Z922 84),(R u37 Z1910 37),(R u121 Z2942 121),Z3953⟩⟩,⟨⟨Z146,Z1197,(R u37 Z2278 37),Z3326⟩,⟨(R u15 Z518 15),(R u85 Z1481 85),(R (R Z2563 u52 52) u58 58),Z3639⟩,⟨Z723,(R (R Z1631 u28 28) u64 64),Z2838,Z3860⟩,⟨(R u84 Z970 84),(R u37 Z1972 37),(R u121 Z3041 121),Z4069⟩⟩,⟨⟨Z284,(R u84 Z1227 84),(R (R Z2376 u106 106) u126 126),Z3437⟩,⟨Z548,(R u62 Z1516 62),Z2626,Z3701⟩,⟨(R u15 Z784 15),(R u36 Z1728 36),(R (R Z2880 u52 52) u64 64),Z3882⟩,⟨(R (R u84 Z1039 84) u92 92),Z2020,(R u62 (R u57 Z3106 57) 62),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1107 85),(R (R Z2086 u33 33) u42 42),Z3253⟩,⟨(R u65 Z441 65),(R (R Z1314 u28 28) u58 58),Z2411,Z3525⟩,⟨Z600,Z1560,(R u84 Z2686 84),Z3775⟩,⟨Z820,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2930 121),Z3931⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1156 85),Z2218,Z3310⟩,⟨Z491,Z1384,Z2479,Z3579⟩,⟨Z671,Z1592,(R (R Z2804 u117 117) u126 126),Z3825⟩,⟨Z926,(R u101 Z1933 101),(R u121 Z2974 121),Z3960⟩⟩,⟨⟨(R u36 Z156 36),(R u84 Z1213 84),(R u101 Z2322 101),Z3331⟩,⟨Z522,Z1496,Z2590,Z3652⟩,⟨(R u15 Z734 15),Z1641,Z2849,Z3864⟩,⟨Z982,(R u101 Z1986 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4075⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1239 57),Z2385,Z3462⟩,⟨(R Z564 u79 79),Z1521,Z2633,Z3721⟩,⟨Z788,(R u36 Z1770 36),Z2889,Z3886⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2026,(R u57 Z3118 57),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4145,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1076,Z2045,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z400,(R u121 Z1265 121),Z2390,Z3491⟩,⟨Z576,Z1538,Z2643,Z3749⟩,⟨Z793,Z1782,Z2908,Z3908⟩⟩,⟨⟨(R u65 Z67 65),Z1129,(R (R Z2191 u44 44) u59 59),Z3262⟩,⟨Z460,(R Z1338 u92 92),Z2425,Z3550⟩,⟨(R Z614 u92 92),Z1566,(R u62 Z2764 62),Z3784⟩,⟨Z883,(R u101 Z1891 101),(R u121 Z2935 121),Z3939⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1168 85),Z2255,Z3317⟩,⟨(R Z507 u106 106),(R Z1392 u92 92),Z2488,Z3615⟩,⟨Z694,(R Z1605 u79 79),Z2814,Z3832⟩,⟨Z954,(R u37 Z1959 37),(R u121 Z3028 121),Z4056⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1219 84),(R u62 Z2343 62),Z3352⟩,⟨(R u15 Z530 15),(R u62 Z1507 62),Z2610,Z3661⟩,⟨Z777,(R Z1654 u92 92),(R Z2856 u117 117),Z3875⟩,⟨(R u84 Z1025 84),(R u101 Z1997 101),Z3099,(R (R Z4116 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4153,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1080 21),Z2053,(R (R Z3232 u59 59) u64 64)⟩,⟨Z404,(R u121 Z1277 121),(R u15 Z2395 15),Z3501⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1551 u126 126),Z2674,Z3760⟩,⟨Z797,Z1809,(R u57 Z2923 57),Z3917⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R Z2196 u59 59),Z3297⟩,⟨Z471,(R (R Z1363 u28 28) u59 59),Z2439,Z3569⟩,⟨(R u15 Z621 15),(R u15 Z1572 15),(R u62 Z2770 62),Z3791⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z1906 37),(R u121 Z2939 121),(R (R Z3950 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R (R Z2270 u100 100) u106 106),Z3322⟩,⟨Z515,(R u21 Z1452 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3619⟩,⟨Z718,(R (R Z1628 u28 28) u64 64),(R Z2829 u53 53),Z3854⟩,⟨(R u84 Z967 84),(R u37 Z1969 37),(R u121 Z3038 121),Z4062⟩⟩,⟨⟨(R u84 Z184 84),Z1223,(R Z2351 u42 42),Z3433⟩,⟨Z542,(R u62 Z1513 62),(R (R Z2618 u52 52) u59 59),Z3668⟩,⟨(R u15 Z781 15),(R Z1658 u92 92),Z2863,Z3879⟩,⟨(R (R u84 Z1036 84) u92 92),(R u36 Z2016 36),(R Z3103 u92 92),(R (R Z4123 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1103 85),Z2064,Z3245⟩,⟨(R u1 Z417 1),(R (R Z1310 u28 28) u58 58),(R u15 Z2401 15),Z3519⟩,⟨Z595,Z1557,(R u84 Z2680 84),Z3764⟩,⟨Z817,(R u36 Z1819 36),(R u57 Z2927 57),Z3925⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1143 21),Z2204,Z3307⟩,⟨(R Z484 u42 42),(R Z1367 u59 59),(R (R Z2460 u44 44) u64 64),Z3575⟩,⟨(R (R Z666 u69 69) u79 79),Z1584,Z2792,Z3820⟩,⟨(R u84 Z923 84),(R u37 Z1911 37),(R u121 Z2943 121),Z3954⟩⟩,⟨⟨(R u36 Z148 36),Z1202,Z2299,Z3327⟩,⟨(R u15 Z519 15),(R u85 Z1482 85),(R (R Z2565 u52 52) u58 58),Z3641⟩,⟨(R u15 Z728 15),(R (R Z1632 u28 28) u64 64),Z2839,Z3861⟩,⟨(R u84 Z971 84),(R u37 Z1974 37),Z3052,Z4070⟩⟩,⟨⟨Z285,Z1228,(R (R Z2380 u106 106) u126 126),Z3439⟩,⟨Z554,(R u62 Z1518 62),Z2627,Z3716⟩,⟨(R u15 Z785 15),(R (R Z1737 u33 33) u42 42),(R (R Z2881 u52 52) u64 64),Z3883⟩,⟨(R (R u84 Z1040 84) u92 92),(R u36 Z2022 36),(R u62 (R u57 Z3111 57) 62),Z4132⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1108 85),(R u121 Z2102 121),Z3258⟩,⟨(R u65 Z443 65),Z1331,Z2413,Z3540⟩,⟨Z604,(R u15 Z1561 15),(R u84 Z2688 84),Z3776⟩,⟨Z821,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2931 121),Z3932⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),Z2219,(R Z3311 u126 126)⟩,⟨Z496,(R Z1388 u92 92),Z2482,Z3596⟩,⟨Z674,Z1597,Z2806,Z3826⟩,⟨Z927,(R u101 Z1934 101),(R u121 Z2976 121),(R (R Z4039 u42 42) u106 106)⟩⟩,⟨⟨(R u36 Z159 36),(R u84 Z1214 84),Z2329,Z3333⟩,⟨(R u15 Z524 15),Z1500,Z2591,Z3653⟩,⟨(R u15 Z743 15),Z1642,Z2850,Z3866⟩,⟨(R Z988 u81 81),(R u101 Z1987 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4076⟩⟩,⟨⟨(R u15 Z308 15),(R u57 Z1242 57),(R u15 Z2386 15),Z3463⟩,⟨Z565,Z1527,Z2636,Z3722⟩,⟨Z789,(R u36 Z1771 36),Z2894,Z3895⟩,⟨(R u85 Z1060 85),(R u36 Z2028 36),(R u121 Z3143 121),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4147,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),Z2046,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z401,(R u121 Z1268 121),(R u15 Z2391 15),Z3495⟩,⟨(R Z587 u44 44),Z1540,Z2644,Z3756⟩,⟨Z794,Z1785,Z2909,Z3909⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),Z3263⟩,⟨Z462,Z1339,(R Z2430 u79 79),Z3563⟩,⟨(R Z615 u92 92),(R u15 Z1569 15),Z2765,Z3786⟩,⟨Z901,(R u101 Z1895 101),(R u121 Z2936 121),Z3944⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1169 85),Z2256,Z3318⟩,⟨(R Z510 u106 106),Z1393,(R u57 Z2490 57),Z3616⟩,⟨Z697,Z1606,Z2815,Z3833⟩,⟨Z956,(R u37 Z1960 37),(R u121 Z3029 121),Z4057⟩⟩,⟨⟨Z178,(R u84 Z1220 84),Z2344,Z3412⟩,⟨(R u15 Z531 15),(R u62 Z1510 62),(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨(R u15 Z778 15),(R Z1655 u92 92),(R Z2858 u117 117),Z3876⟩,⟨(R u84 Z1027 84),(R u101 Z1998 101),(R Z3100 u92 92),(R (R Z4117 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4164,Z35,Z35⟩,(R u21 Z1081 21),Z2057,(R (R Z3233 u59 59) u64 64)⟩,⟨Z405,(R u121 Z1280 121),(R u15 Z2398 15),Z3505⟩,⟨(R (R Z591 u28 28) u44 44),Z1553,Z2675,Z3761⟩,⟨Z814,Z1811,(R u57 Z2924 57),Z3918⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1140 21),Z2198,Z3298⟩,⟨Z473,(R (R Z1364 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3570⟩,⟨(R u15 Z622 15),(R u15 Z1573 15),(R u62 Z2771 62),Z3792⟩,⟨(R u84 Z920 84),(R u37 Z1907 37),(R u121 Z2940 121),Z3951⟩⟩,⟨⟨Z139,Z1191,(R (R Z2271 u100 100) u106 106),Z3323⟩,⟨Z516,Z1470,Z2541,Z3620⟩,⟨Z719,(R (R Z1629 u28 28) u64 64),(R Z2830 u53 53),Z3858⟩,⟨(R u84 Z968 84),(R u37 Z1970 37),(R u121 Z3039 121),Z4064⟩⟩,⟨⟨(R Z189 u100 100),(R u84 Z1225 84),Z2359,Z3434⟩,⟨Z546,Z1514,(R (R Z2619 u52 52) u59 59),Z3670⟩,⟨(R u15 Z782 15),Z1712,Z2869,Z3880⟩,⟨(R (R u84 Z1037 84) u92 92),(R u36 Z2017 36),(R Z3104 u92 92),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1104 85),(R u57 Z2076 57),Z3246⟩,⟨(R u65 Z434 65),(R (R Z1311 u28 28) u58 58),(R u15 Z2402 15),Z3521⟩,⟨Z596,Z1558,(R u84 Z2682 84),Z3765⟩,⟨Z818,(R u36 Z1831 36),(R u57 Z2928 57),(R (R Z3929 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),Z2205,Z3308⟩,⟨Z486,Z1378,(R (R Z2461 u44 44) u64 64),Z3577⟩,⟨(R (R Z668 u69 69) u79 79),Z1586,Z2795,Z3821⟩,⟨(R u84 Z924 84),(R u37 Z1913 37),(R u121 Z2944 121),Z3957⟩⟩,⟨⟨(R u36 Z150 36),(R Z1203 u20 20),(R u101 Z2311 101),Z3328⟩,⟨Z520,(R u85 Z1487 85),(R (R Z2567 u52 52) u58 58),Z3645⟩,⟨(R u15 Z730 15),Z1635,Z2840,Z3862⟩,⟨(R u84 Z972 84),Z1983,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4071⟩⟩,⟨⟨Z287,Z1232,Z2382,Z3449⟩,⟨Z558,(R u62 Z1519 62),Z2630,Z3718⟩,⟨(R u15 Z786 15),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R Z2884 u52 52) u64 64),Z3884⟩,⟨(R (R u84 Z1041 84) u92 92),(R u36 Z2023 36),(R u62 (R u57 Z3112 57) 62),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1109 85),(R u121 Z2106 121),Z3259⟩,⟨(R u65 Z447 65),(R Z1335 u92 92),Z2414,Z3545⟩,⟨Z609,Z1562,(R u84 Z2691 84),Z3778⟩,⟨Z822,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2932 121),Z3933⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),Z2220,(R Z3312 u126 126)⟩,⟨Z497,(R Z1389 u92 92),Z2484,Z3598⟩,⟨Z678,(R Z1602 u79 79),Z2811,Z3827⟩,⟨Z929,(R u101 Z1937 101),(R u121 Z2981 121),Z4050⟩⟩,⟨⟨(R Z162 u20 20),(R u84 Z1215 84),(R u62 Z2332 62),Z3337⟩,⟨(R u15 Z525 15),Z1501,Z2593,Z3654⟩,⟨(R u15 Z747 15),Z1647,Z2851,Z3868⟩,⟨(R u84 Z1016 84),(R u101 Z1988 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4078⟩⟩,⟨⟨(R u15 Z309 15),(R u57 Z1245 57),Z2387,Z3467⟩,⟨Z566,Z1529,Z2639,Z3737⟩,⟨Z790,(R u36 Z1773 36),Z2900,Z3896⟩,⟨(R u85 Z1062 85),(R u36 Z2029 36),(R u121 Z3144 121),Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
