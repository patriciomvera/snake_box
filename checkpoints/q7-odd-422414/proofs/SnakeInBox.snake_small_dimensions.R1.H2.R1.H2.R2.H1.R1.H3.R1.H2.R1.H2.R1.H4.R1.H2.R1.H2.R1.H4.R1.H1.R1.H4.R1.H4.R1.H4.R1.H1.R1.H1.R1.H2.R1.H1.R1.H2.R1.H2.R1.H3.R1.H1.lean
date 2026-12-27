import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 499771) (lf 3547567) (lf 141838208024582)) (node (lf 14698373275) (lf 6375956495) (lf 3359091) (lf 14698373275)) (node (lf 10994736874783114616842) (lf 121510733455517) (lf 119861129461846) (lf 10994736874783114616842)) (node (lf 133603213598867) (lf 1974385) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624270987) (lf 4094042145) (lf 3277107) (lf 13624270987)) (node (lf 1310874) (lf 120410819158163) (lf 3359103) (lf 1310874)) (node (lf 12684992683) (lf 16242229475) (lf 136355146301546) (lf 12684992683)) (node (lf 1499191) (lf 1666395090623021106) (lf 1499191) (lf 1499191))) (node (node (lf 11745222791) (lf 127008023060679) (lf 3473729) (lf 11745222791)) (node (lf 1482925) (lf 14564368533) (lf 100065759117336) (lf 1482925)) (node (lf 96768768688270) (lf 66527500755017) (lf 96768768688270) (lf 96768768688270)) (node (lf 8120639543) (lf 136355885252788) (lf 8120639543) (lf 8120639543))) (node (node (lf 119309428007061) (lf 129207314784459) (lf 3162467) (lf 119309428007061)) (node (lf 819750800968704134) (lf 119311441666201) (lf 1425454) (lf 819750800968704134)) (node (lf 132503030849681) (lf 129758144512202) (lf 132503030849681) (lf 132503030849681)) (node (lf 11584834534455804051498) (lf 208914994659388) (lf 11584834534455804051498) (lf 11584834534455804051498)))) (node (node (node (lf 9799024774) (lf 499757) (lf 3227941) (lf 9799024774)) (node (lf 1286173) (lf 1504253957957533710) (lf 3506547) (lf 1286173)) (node (lf 102815948431499) (lf 121510666272924) (lf 1785946) (lf 102815948431499)) (node (lf 1482805) (lf 1657386792527724592) (lf 1482805) (lf 1482805))) (node (node (lf 7453250302387237781643) (lf 1441185969645944864) (lf 3473719) (lf 7453250302387237781643)) (node (lf 1318945) (lf 133605092909203) (lf 3473791) (lf 1318945)) (node (lf 15906349229) (lf 1612345848116297766) (lf 15906349229) (lf 15906349229)) (node (lf 11437260579666835947542) (lf 134156727894194) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 3422773267) (lf 5436416071) (lf 3342661) (lf 3422773267)) (node (lf 30239724199943) (lf 12617996333166656897094) (lf 136349643374616) (lf 30239724199943)) (node (lf 3288719405) (lf 136905372803303) (lf 3288719405) (lf 3288719405)) (node (lf 8120639529) (lf 1693419988130267192) (lf 8120639529) (lf 8120639529))) (node (node (lf 50031738724379) (lf 128656552321162) (lf 3457383) (lf 50031738724379)) (node (lf 7046897705) (lf 12765570287955625001034) (lf 136351119769646) (lf 7046897705)) (node (lf 63225878454323) (lf 129207784521898) (lf 63225878454323) (lf 63225878454323)) (node (lf 103916399648939) (lf 2040049) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 11208351879) (lf 103915929829532) (lf 3244331) (lf 11208351879)) (node (lf 103914654638229) (lf 114912656949392) (lf 3252619) (lf 103914654638229)) (node (lf 129204361715851) (lf 778327) (lf 1884262) (lf 129204361715851)) (node (lf 12416622771) (lf 1085497268139327664) (lf 12416622771) (lf 12416622771))) (node (node (lf 3154255887) (lf 1679561) (lf 3440955) (lf 3154255887)) (node (lf 1297054836503805968) (lf 1089990970819895442) (lf 100065222246416) (lf 1297054836503805968)) (node (lf 25841409253391) (lf 127008828350631) (lf 25841409253391) (lf 25841409253391)) (node (lf 101167352135846) (lf 8121131123) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 945853788618653843) (lf 14564270279) (lf 3424599) (lf 945853788618653843)) (node (lf 127005338443943) (lf 14497276102) (lf 1277980) (lf 127005338443943)) (node (lf 62125695688721) (lf 136904835915945) (lf 62125695688721) (lf 62125695688721)) (node (lf 101717107875993) (lf 136905641107641) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 14698127515) (lf 7315628109) (lf 3359083) (lf 14698127515)) (node (lf 12416589993) (lf 120410684874907) (lf 131953610063926) (lf 12416589993)) (node (lf 11289920815357093109778) (lf 7584194637) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103366643826858) (lf 3285391) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 5033385995) (lf 4228341815) (lf 3457327) (lf 5033385995)) (node (lf 8117414155484147122316) (lf 63227757748243) (lf 3187075) (lf 8117414155484147122316)) (node (lf 1417261) (lf 194621209362531) (lf 2031736) (lf 1417261)) (node (lf 16443187381) (lf 63228563054643) (lf 16443187381) (lf 16443187381))) (node (node (lf 9731956871) (lf 1630279) (lf 3350935) (lf 9731956871)) (node (lf 88521156264080) (lf 14832804051) (lf 128652524994576) (lf 88521156264080)) (node (lf 11142112669538808283150) (lf 127008761233574) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1515577) (lf 13724918087124272185396) (lf 1515577) (lf 1515577))) (node (node (lf 47832447000599) (lf 15638143177) (lf 3473755) (lf 47832447000599)) (node (lf 100617059360903) (lf 66526426882073) (lf 100067235512366) (lf 100617059360903)) (node (lf 7583703057) (lf 1630362445917274154) (lf 7583703057) (lf 7583703057)) (node (lf 1116994424494424216) (lf 1121530463204868280) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 12550627475) (lf 15906611405) (lf 3375473) (lf 12550627475)) (node (lf 32438747504683) (lf 120410617757850) (lf 126456320278586) (lf 32438747504683)) (node (lf 133603213615283) (lf 132507057873069) (lf 133603213615283) (lf 133603213615283)) (node (lf 102816283967642) (lf 3416479) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1138823) (lf 4094124085) (lf 3383707) (lf 1138823)) (node (lf 120409073868947) (lf 6375923727) (lf 3391859) (lf 120409073868947)) (node (lf 102816082665643) (lf 121510733389981) (lf 1753174) (lf 102816082665643)) (node (lf 837769598330101906) (lf 62129722695729) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 11476885643) (lf 3825606689) (lf 3359031) (lf 11476885643)) (node (lf 10738679950) (lf 133604958691475) (lf 3383707) (lf 10738679950)) (node (lf 15906218155) (lf 16242262243) (lf 136355548954736) (lf 15906218155)) (node (lf 31339772796967) (lf 134706483716307) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 783705509597364358) (lf 127008023044231) (lf 3522881) (lf 783705509597364358)) (node (lf 12081004712) (lf 16443482325) (lf 102264782405656) (lf 12081004712)) (node (lf 96768768655502) (lf 66527500754985) (lf 96768768655502) (lf 96768768655502)) (node (lf 31339772715033) (lf 2039929) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 119309428072601) (lf 129207314768011) (lf 3342691) (lf 119309428072601)) (node (lf 1035923583082487942) (lf 136903762043033) (lf 128654538260526) (lf 1035923583082487942)) (node (lf 1080961228892078224) (lf 129758144512170) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 11584834534455804051482) (lf 208914457788476) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 1105927) (lf 499741) (lf 3260709) (lf 1105927)) (node (lf 121506840682651) (lf 1504253957554880526) (lf 3539315) (lf 121506840682651)) (node (lf 129205167038635) (lf 121510263619740) (lf 126458467762266) (lf 129205167038635)) (node (lf 3825639475) (lf 1657386792259289136) (lf 3825639475) (lf 3825639475))) (node (node (lf 112711552966797) (lf 1441185969377509408) (lf 3522871) (lf 112711552966797)) (node (lf 2214830105) (lf 133605361344659) (lf 3506559) (lf 2214830105)) (node (lf 15906218125) (lf 1612345848116068390) (lf 15906218125) (lf 15906218125)) (node (lf 11437260579666835849238) (lf 134156727763122) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 12013756563) (lf 5973286983) (lf 3162439) (lf 12013756563)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 95667980976156) (lf 56628540203047)) (node (lf 3288719401) (lf 132506789404873) (lf 3288719401) (lf 3288719401)) (node (lf 8120639513) (lf 1693419988130136120) (lf 8120639513) (lf 8120639513))) (node (node (lf 10537361555) (lf 1679437) (lf 3539303) (lf 10537361555)) (node (lf 11879653543) (lf 12765570287955625000986) (lf 119858981978166) (lf 11879653543)) (node (lf 32439284424723) (lf 1941613) (lf 32439284424723) (lf 32439284424723)) (node (lf 103916399583387) (lf 2031856) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 13355835527) (lf 516155) (lf 3359023) (lf 13355835527)) (node (lf 121508719763613) (lf 1728595) (lf 3375481) (lf 121508719763613)) (node (lf 129205167022219) (lf 1859683) (lf 1917034) (lf 129205167022219)) (node (lf 12685058227) (lf 1990771) (lf 12685058227) (lf 12685058227))) (node (node (lf 3154239499) (lf 1745097) (lf 3473723) (lf 3154239499)) (node (lf 10805813401) (lf 6241820755) (lf 102264245534736) (lf 10805813401)) (node (lf 11142112670088899674150) (lf 127558852821190) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 12349530290) (lf 7852679253) (lf 12349530290) (lf 12349530290))) (node (node (lf 99516339658901) (lf 15638012103) (lf 3490135) (lf 99516339658901)) (node (lf 100616656707719) (lf 14430126278) (lf 128653330300956) (lf 100616656707719)) (node (lf 3288702993) (lf 1925227) (lf 3288702993) (lf 3288702993)) (node (lf 136901614297257) (lf 16712016089) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 102814874558611) (lf 14832738507) (lf 3391851) (lf 102814874558611)) (node (lf 15637815465) (lf 120960977617098) (lf 136351656640566) (lf 15637815465)) (node (lf 102816619602099) (lf 7584194605) (lf 102816619602099) (lf 102816619602099)) (node (lf 103366643826842) (lf 3293443) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 13624254603) (lf 4228309039) (lf 3506479) (lf 13624254603)) (node (lf 8117414157133615890572) (lf 120410953392339) (lf 3375485) (lf 8117414157133615890572)) (node (lf 3288703019) (lf 194621209395299) (lf 128658296356966) (lf 3288703019)) (node (lf 12685058197) (lf 1666395641519816786) (lf 12685058197) (lf 12685058197))) (node (node (lf 96216999387271) (lf 6912811079) (lf 3375425) (lf 96216999387271)) (node (lf 160532187676712) (lf 16443416787) (lf 131951059927056) (lf 160532187676712)) (node (lf 96218744414351) (lf 1908841) (lf 96218744414351) (lf 96218744414351)) (node (lf 3825655861) (lf 136905641320661) (lf 3825655861) (lf 3825655861))) (node (node (lf 47832446984211) (lf 1663051) (lf 3490139) (lf 47832446984211)) (node (lf 127005875364007) (lf 136903762043093) (lf 102266258800686) (lf 127005875364007)) (node (lf 132503030849709) (lf 1630361895557480490) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531963) (lf 7852630077) (lf 1531963) (lf 1531963))) (node (node (lf 14698111123) (lf 14832738445) (lf 3408241) (lf 14698111123)) (node (lf 58827831877675) (lf 1810525) (lf 128655343566906) (lf 58827831877675)) (node (lf 102816619585683) (lf 130307900154029) (lf 102816619585683) (lf 102816619585683)) (node (lf 1548349) (lf 3449251) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1204359) (lf 4094124061) (lf 3244321) (lf 1204359)) (node (lf 120409073868939) (lf 1504253957957566534) (lf 3424627) (lf 120409073868939)) (node (lf 96218878664843) (lf 121510666338508) (lf 128657222615126) (lf 96218878664843)) (node (lf 1089971177462849682) (lf 1657386792527921232) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 13624369291) (lf 1441185969646010416) (lf 3408183) (lf 13624369291)) (node (lf 1310862) (lf 133605361377491) (lf 3408255) (lf 1310862)) (node (lf 12685025453) (lf 1892455) (lf 12685025453) (lf 12685025453)) (node (lf 30239992635415) (lf 133605898215603) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 1187857) (lf 117661167575174) (lf 3547567) (lf 1187857)) (node (lf 1368103) (lf 14832803989) (lf 1245208) (lf 1368103)) (node (lf 96218677297294) (lf 13282160193960348811304) (lf 96218677297294) (lf 96218677297294)) (node (lf 66524279136281) (lf 66528306077785) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 828750302635262088) (lf 128657491853515) (lf 3408231) (lf 828750302635262088)) (node (lf 1035927981128999046) (lf 1117012018828214424) (lf 131953073193006) (lf 1035927981128999046)) (node (lf 1466419) (lf 129758144315562) (lf 1466419) (lf 1466419)) (node (lf 11584834534455803985946) (lf 778303) (lf 11584834534455803985946) (lf 11584834534455803985946)))) (node (node (node (lf 4764917767) (lf 103916399665309) (lf 3309861) (lf 4764917767)) (node (lf 121506572230805) (lf 1712209) (lf 3309941) (lf 121506572230805)) (node (lf 102816082649227) (lf 6376087639) (lf 131956025983066) (lf 102816082649227)) (node (lf 4094107701) (lf 16175177905) (lf 4094107701) (lf 4094107701))) (node (node (lf 918828891648401546) (lf 1441184869865881632) (lf 3359035) (lf 918828891648401546)) (node (lf 2214830097) (lf 981902380739747986) (lf 3539327) (lf 2214830097)) (node (lf 1433647) (lf 1612345298024710182) (lf 1433647) (lf 1433647)) (node (lf 11437260579116744491030) (lf 133605831098546) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 14161240211) (lf 7047094345) (lf 3440975) (lf 14161240211)) (node (lf 100617059377319) (lf 12617996332616565440534) (lf 102265050841116) (lf 100617059377319)) (node (lf 3288719377) (lf 132506789404841) (lf 3288719377) (lf 3288719377)) (node (lf 101717107974297) (lf 1693419987324829752) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10537361547) (lf 6241755211) (lf 3228009) (lf 10537361547)) (node (lf 12416524455) (lf 12765570287955624935450) (lf 1490998) (lf 12416524455)) (node (lf 63225878470707) (lf 7584194667) (lf 63225878470707) (lf 63225878470707)) (node (lf 102816351084699) (lf 3162371) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13356032135) (lf 516151) (lf 3408175) (lf 13356032135)) (node (lf 6936696433977169445004) (lf 63227757764691) (lf 3424633) (lf 6936696433977169445004)) (node (lf 837765199746654346) (lf 63229100089443) (lf 1966192) (lf 837765199746654346)) (node (lf 16443154611) (lf 64329148555315) (lf 16443154611) (lf 16443154611))) (node (node (lf 9731956875) (lf 1745101) (lf 3506491) (lf 9731956875)) (node (lf 10805813393) (lf 7852499029) (lf 119856431841296) (lf 10805813393)) (node (lf 11142112670088899674126) (lf 127558852821158) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 12349530278) (lf 7852679221) (lf 12349530278) (lf 12349530278))) (node (node (lf 954862087250813074) (lf 14564335817) (lf 3359067) (lf 954862087250813074)) (node (lf 127005875314855) (lf 1777753) (lf 131951865233436) (lf 127005875314855)) (node (lf 7583703085) (lf 1630362445917470794) (lf 7583703085) (lf 7583703085)) (node (lf 136901614297241) (lf 16712016057) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 102814874558603) (lf 15906480331) (lf 3457387) (lf 102814874558603)) (node (lf 15637881001) (lf 120960977617050) (lf 119859250413626) (lf 15637881001)) (node (lf 133602945179827) (lf 13429734148749316948012) (lf 133602945179827) (lf 133602945179827)) (node (lf 103366643761306) (lf 3326211) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 10403045515) (lf 4094107697) (lf 3522863) (lf 10403045515)) (node (lf 10805797007) (lf 133605092925651) (lf 3391869) (lf 10805797007)) (node (lf 7315365933) (lf 133606435250403) (lf 131956831289446) (lf 7315365933)) (node (lf 16443220149) (lf 1666395641519816754) (lf 16443220149) (lf 16443220149))) (node (node (lf 11745239183) (lf 6912925767) (lf 3408193) (lf 11745239183)) (node (lf 1417385) (lf 14832836821) (lf 136349106503696) (lf 1417385)) (node (lf 792729753094504590) (lf 66528037642343) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 3825655849) (lf 136905641320629) (lf 3825655849) (lf 3825655849))) (node (node (lf 47832446984199) (lf 7181279307) (lf 3318163) (lf 47832446984199)) (node (lf 127005338427527) (lf 119311441764505) (lf 117659421818926) (lf 127005338427527)) (node (lf 97318524493969) (lf 130307900334251) (lf 97318524493969) (lf 97318524493969)) (node (lf 33539064422427) (lf 208914994790492) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 12550627467) (lf 15906480269) (lf 3457393) (lf 12550627467)) (node (lf 32438747488267) (lf 6241869853) (lf 133053390143546) (lf 32438747488267)) (node (lf 133603213631667) (lf 130307833036972) (lf 133603213631667) (lf 133603213631667)) (node (lf 4094124085) (lf 3482023) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 1204363) (lf 499765) (lf 3178789) (lf 1204363)) (node (lf 8043618171440365453450) (lf 1504253957957566478) (lf 3473779) (lf 8043618171440365453450)) (node (lf 129204361732267) (lf 121510666338460) (lf 136353804124246) (lf 129204361732267)) (node (lf 1089973376486105234) (lf 1657386792527921200) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 13624500363) (lf 1441185969646010400) (lf 3424567) (lf 13624500363)) (node (lf 1261710) (lf 120410953375891) (lf 3441023) (lf 1261710)) (node (lf 15906250925) (lf 1612345848116297798) (lf 15906250925) (lf 15906250925)) (node (lf 11437260579666835947558) (lf 134156727894226) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 3422740499) (lf 126457260597382) (lf 3293509) (lf 3422740499)) (node (lf 30239724216359) (lf 47834326425623) (lf 128653061865496) (lf 30239724216359)) (node (lf 1450033) (lf 13282196222757367775272) (lf 1450033) (lf 1450033)) (node (lf 8120639541) (lf 1693419988130267224) (lf 8120639541) (lf 8120639541))) (node (node (lf 1269787) (lf 119860459298954) (lf 3424615) (lf 1269787)) (node (lf 3825606697) (lf 1794139) (lf 133052584837166) (lf 3825606697)) (node (lf 32439284441139) (lf 1062978719843958954) (lf 32439284441139) (lf 32439284441139)) (node (lf 11584834533905444192282) (lf 25636356158) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 9597689991) (lf 103916399599773) (lf 3326245) (lf 9597689991)) (node (lf 121508719730843) (lf 7583965201) (lf 3342709) (lf 121508719730843)) (node (lf 129205167055019) (lf 778331) (lf 136354072559706) (lf 129205167055019)) (node (lf 7852204085) (lf 16175145137) (lf 7852204085) (lf 7852204085))) (node (node (lf 1171471) (lf 178126521466952) (lf 3391803) (lf 1171471)) (node (lf 2214797329) (lf 1089988771796639890) (lf 95667175669776) (lf 2214797329)) (node (lf 26941189349415) (lf 128108608643239) (lf 26941189349415) (lf 26941189349415)) (node (lf 101717107957927) (lf 2007157) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 14161436819) (lf 14027399367) (lf 3490127) (lf 14161436819)) (node (lf 96218610196615) (lf 14497276114) (lf 119857237147676) (lf 96218610196615)) (node (lf 7583703087) (lf 136904835915977) (lf 7583703087) (lf 7583703087)) (node (lf 136901614297269) (lf 16712114393) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12550643867) (lf 6241787981) (lf 3342697) (lf 12550643867)) (node (lf 15637749927) (lf 12765570287405265141786) (lf 128655075131446) (lf 15637749927)) (node (lf 11289920813158069854226) (lf 7315742765) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 846779546229620890) (lf 3187075) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 2885902347) (lf 516143) (lf 3440943) (lf 2885902347)) (node (lf 8117414157133615939724) (lf 63228026216531) (lf 3449251) (lf 8117414157133615939724)) (node (lf 1053937981860438154) (lf 194620672491619) (lf 1982578) (lf 1053937981860438154)) (node (lf 12685090997) (lf 64329148424243) (lf 12685090997) (lf 12685090997))) (node (node (lf 96216999387275) (lf 14228750536) (lf 3522875) (lf 96216999387275)) (node (lf 10805780625) (lf 14564368595) (lf 1179664) (lf 10805780625)) (node (lf 11142112670088899641358) (lf 127558852591782) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12282380454) (lf 8121131061) (lf 12282380454) (lf 12282380454))) (node (node (lf 954862087519273109) (lf 15638077641) (lf 3391835) (lf 954862087519273109)) (node (lf 127004935774343) (lf 66526426882121) (lf 136349911810076) (lf 127004935774343)) (node (lf 7583703081) (lf 1630362445917470762) (lf 7583703081) (lf 7583703081)) (node (lf 833265998702641304) (lf 16711884985) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 120409073885339) (lf 13758980237) (lf 3244397) (lf 120409073885339)) (node (lf 1400875) (lf 120960977551514) (lf 1523770) (lf 1400875)) (node (lf 102816485367955) (lf 132507057873101) (lf 102816485367955) (lf 102816485367955)) (node (lf 846779546229620890) (lf 3350935) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 11476787339) (lf 4094107681) (lf 3162419) (lf 11476787339)) (node (lf 10738679950) (lf 133605361361107) (lf 3416479) (lf 10738679950)) (node (lf 11879686315) (lf 15705358563) (lf 136354877866086) (lf 11879686315)) (node (lf 9002857885867424759956) (lf 1666395641519685682) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 11745222795) (lf 12027736550504451858438) (lf 3440961) (lf 11745222795)) (node (lf 1482921) (lf 16443449557) (lf 95667712540696) (lf 1482921)) (node (lf 96768768688294) (lf 62129454243913) (lf 96768768688294) (lf 96768768688294)) (node (lf 3825655833) (lf 134706416484532) (lf 3825655833) (lf 3825655833))) (node (node (lf 119307817394325) (lf 7181393995) (lf 3514795) (lf 119307817394325)) (node (lf 127005875298439) (lf 136903762043081) (lf 119858445107246) (lf 127005875298439)) (node (lf 132503030849705) (lf 129207851638955) (lf 132503030849705) (lf 132503030849705)) (node (lf 32439015923739) (lf 208914994790460) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 14698111115) (lf 6375956551) (lf 3482023) (lf 14698111115)) (node (lf 58827831894059) (lf 6241755165) (lf 136351925076026) (lf 58827831894059)) (node (lf 133602945163411) (lf 131957301805228) (lf 133602945163411) (lf 133602945163411)) (node (lf 4094124061) (lf 3514795) (lf 4094124061) (lf 4094124061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12be0ac814f095d 0x1496288833d0a31 0x110a293c4a30875 0x125c24a44438802) (w 0xb9221fc43f092b 0xc74199425584aa 0xb8617082368a53 0x1362209c4a30825)) (q (w 0xf9a295c217042a 0x1282201c4030942 0x128c216452d8946 0x14be1fe8468885b) (w 0x14b42494531865a 0x14ce0dc81b28a5b 0x14d625084a308f1 0x51229bc17f0365))) (q (q (w 0x5f40d94539821e 0x14f60be81f08a77 0xf9a29fc14f0455 0x1e40f945418956) (w 0x1ec17a45438302 0x151e07f81348a8b 0x136e10b821309b5 0x222a4c0dd066d)) (q (w 0x126420f454b8302 0x2ec0b78407083f 0x15360e081a682df 0xa7416782bf074d) (w 0x154610082248a9f 0xd920ccc1990781 0x10ea2a9c1410042 0xfc0044555885a)))) (q (q (q (w 0x84c11444d989b2 0x113e22f844e8aaf 0xfec213441b8836 0x127424f843c884f) (w 0x115625184548ab3 0x10ba1ffc3ff0869 0xffc22d4435893e 0x115622a849a87ff)) (q (w 0x103c11783f70891 0x129e25383e68893 0x106216ec2dd05c1 0xc4428142e187fa) (w 0x108e25184228ab7 0x10ea21fc43f0795 0x125c228455d8846 0x106423f84a888a3))) (q (q (w 0x157e09b841987ce 0x113220ec4010839 0x36c0db444d88a2 0x158e24f849c8ac3) (w 0x13b42b2c1c10a31 0x5c41f884208acf 0xfdc20743f18816 0x740a243f78176)) (q (w 0x7c402581af0012 0x28a205c10303ea 0x1e4050440f807e 0x1f403c80088843) (w 0x15ae01f80a68ad3 0x43c1b2456d80fa 0x15c610a84ec8adf 0xd8a2b9c4350849))))) (q (q (q (q (w 0x1ec0504575863a 0x115e24f84568aef 0x15e6068834d066d 0x12822bdc0db0289) (w 0x12861f382290a4e 0x82c265457d8416 0x160619e832a8aff 0x12aa2c1c3150a25)) (q (w 0x5ec0d944ab88be 0x11f61fe847c8b0b 0x161e26882fd0a11 0x1626090812906c9) (w 0x11c22c5c3b10795 0x534115458d8946 0x164614982f88b1f 0x125c242459384b6))) (q (q (w 0x16561878508890b 0x282240c4a30901 0x149c23844a38166 0x149e049821088e3) (w 0x10922c6c58d0935 0x282212c483093e 0x124c1e6459780d6 0x6440cb81f28b33)) (q (w 0x16762aa81e28b37 0x12641f6459f844e 0x168605d8001080e 0x124a241c49f0905) (w 0xfb400045a38902 0x158c23d43ed87de 0x11ee1d8839e87df 0x1696217849f0829)))) (q (q (q (w 0x13222d3c0930615 0x792264c1bf0382 0x20417a45a98aaa 0xf940b681e68b57) (w 0x16be06581388b5b 0xcb2200c401086d 0xff421444378196 0x8c012836887fb)) (q (w 0x16c61b583628853 0x10960d38425073d 0x16ce00f802106d1 0x167a2dac1c10455) (w 0x69a2cfc3e503fe 0x5b42cf45738ae6 0x16be1f285ae8b6f 0xbd22aec55d0351))) (q (q (w 0x11fc23a45b98106 0x48409281408b77 0x16fe07581408b7b 0xcb40d383fd08d1) (w 0x5b40f143fd87ca 0x170624f847288d3 0x69a2e1c40103c1 0x16426245c58196)) (q (w 0x13940a684ba8b8f 0x1726096814f09cb 0xf8a257c4af09c9 0x9fc19644e586da) (w 0xfec239846706b6 0x4e420a841707f2 0x9fe1f2831501fe 0xe221fcc2a505f1)))))) (q (q (q (q (q (w 0x125c23343fb86da 0x11ce00a82d288cf 0x29a24bc27305e9 0x2f40ec45cb80f6) (w 0xf2c2d1839e8b9b 0xb641e545cf8762 0x174e08881448ba3 0x38a2eac5bb06b1)) (q (w 0x175e0db81b301da 0x16822ecc0a10096 0x28a2edc16702d6 0x5f40db45dd806a) (w 0x17860be81f88bbf 0x912224c4490175 0x8d418445e384a2 0xb741684307860e))) (q (q (w 0xc2616183a685bb 0x155a2f2c29f05ea 0x2ea2cec1ff0b3a 0x125c17c43f187e2) (w 0x179e0be83ac892f 0xf2a198c3310641 0x1292296c3e70a5a 0xf9c17485e988ae)) (q (w 0x95c12783368bd7 0x95e21f8226849f 0x116221fc36d06a9 0xd6c174847508fe) (w 0x2408280c288b3 0x51223ac0dd01a2 0x72c1e6447f8b7e 0x16fe05b80a4879b)))) (q (q (q (w 0xcd22f6c17d0751 0x114a2f7c0d5069a 0xf9a255c3e70956 0x7440da45f1894a) (w 0x127c25245f381a6 0xf7424ec3e7093a 0x17d624d83de894b 0x114a2fbc0a90141)) (q (w 0x1004256445388be 0x10aa0f3c3e703ce 0x6a4256842b888a 0x1640e281a987ce) (w 0x17e610281e2888b 0xb222fdc0150369 0x14d41f342c9847a 0x17f607881b48a6b))) (q (q (w 0x9122ffc0d50669 0x17c2300c335002a 0x794217c42f093e 0x7c01180a6893f) (w 0x6740f9460386d2 0x181e2ef84da8c0b 0x8ba1e8c3d10365 0x6541e0422f888e)) (q (w 0x116a223c3a7075a 0x21417c445b88be 0x12a625483e688bf 0xd8c1b0802704cd) (w 0x10be21781e28c13 0x17a61f385e905d5 0x182e0f481210229 0x6da12bc1cb04ad))))) (q (q (q (q (w 0x6fc115460d802a 0x174e01f85d28c1f 0x15322a8c2130aa1 0xfcc000454d842a) (w 0x61fa800087e7 0x2ea1fac4070175 0x103405d44078812 0xf9e25683e68177)) (q (w 0x112a204c49908c1 0x1244236440d8932 0x101e24884068897 0x8ba1f9c45d07e5) (w 0x10e4000422f88ba 0x10e611c82d08003 0xbba22ec0690bf1 0x7fc113446184be))) (q (q (w 0x124622b85f088db 0x112224cc25f0bd5 0x175a256c3410686 0x48408b45eb800a) (w 0x18460fc81f30bf3 0x10ea309c007009a 0x14d41c446158806 0x1136226828a8c2f)) (q (w 0xeb2184c2b90611 0x7ca15dc3a90576 0x14d41c2461980de 0x14d602782ac870b) (w 0x45a30dc0df0369 0x1854115461d803e 0x188614983aa8c3f 0x1122311c005010d)))) (q (q (q (w 0x594299462581f6 0x185e1b686168a67 0x89a313c24305a5 0x115417546298886) (w 0x18ae03380a088ab 0x814034845507c1 0x11741cb82ea88ab 0x1bc050439787c2)) (q (w 0x18b6091837e88bb 0x292317c0110011 0x20417b46318072 0x115617e84548c67) (w 0xdc61b983710891 0xdce17e8069072d 0x17aa1cbc23d064d 0x4c1694449809e))) (q (q (w 0xdd623b83748bd7 0x111a23bc24305a1 0xc741b04635863a 0x18e613182f68c6f) (w 0xdde1bb826106c1 0x9b6138826d06a9 0xb421aac3f708dd 0x94c19a446f8482)) (q (w 0x6640d9463b8672 0x18fe0ce83c08c7b 0xc7431b82730c11 0x7d40c981848c6f) (w 0x1d40fa464183f2 0x8aa322c1130c87 0x13415746478876 0x12c0d9464985ee))))))) (q (q (q (q (q (q (w 0x193610083de8c97 0x193e10086150aad 0xbda309c04f0c25 0xbc04f465184d2) (w 0x19560dc82268ca7 0xc061818301046d 0x18b232bc0710141 0x18b61b0836904f2)) (q (w 0x40620384110201 0x382208c0b50141 0x196619a8333002a 0x6dc0da8191030d) (w 0x8da32ec0df0cb7 0x45216fc2df05b6 0xd841b4837b0046 0x19861a783328cbf))) (q (q (w 0x89a324c64905e5 0x8042ab46638402 0x7d402581848ccb 0x12141cd466783e2) (w 0x5ec0db4669894e 0x19b60bd80088cd7 0x12ac164c2970591 0xf461e883a88957)) (q (w 0x7ca337c2ab0759 0x5e41d5467182fa 0x14d41d44673877a 0x8141b94535874e) (w 0x48e091811486e7 0xfda33ac3b107c1 0x5ba33bc15502ae 0x12341dc416f8316)))) (q (q (q (w 0xcec19b418b845e 0x19e615482ce891b 0x7e21ddc3bb074d 0xadc158467b8302) (w 0x19fe2a581f28cfb 0xb21ffc3ff03c9 0x4340fa402d84ee 0x1a060e584f284ef)) (q (w 0x7e2341c12d0085 0xc741b44685821e 0x1a2612f82ec8d0f 0xe42345c11303f1) (w 0x81c113468d86fa 0x52c1fa41c7838e 0x16a4332468f8292 0x2ea348c2010b53))) (q (q (w 0x7e2349c1490296 0xe9a34ac1f50326 0x50a15fc2bf056e 0x43c0fa403b8076) (w 0xafe18e82be8d2f 0xbca34cc15b0281 0x50a179c2f7009a 0x34419a469b82c2)) (q (w 0x8f422682c88d3b 0xd8c13a82668593 0x7ca34fc369089b 0xef41d446a18302) (w 0x4c16846a382f2 0x4fa353c0a50d4b 0x12c0f846a981a2 0xf5c16846ab83ea))))) (q (q (q (q (w 0xb8c26246ad836a 0xbd2357c1bf0ace 0x12c16786b1857a 0x168e2d1839a8d67) (w 0x1ac624b86b1046d 0x1ad616982cf04a2 0x242ca82a700f6 0x1ade01f80410ab6)) (q (w 0x5140a380f70d21 0x19c1f284730286 0x294054808109ee 0x16542e5807f0012) (w 0x16a2348c6b70ab6 0x5140a380f703fe 0x16a605483e50286 0x2a41f281470b39))) (q (q (w 0xb8c0df84c48b3b 0x10c421381a70aca 0x16740a080f70b5a 0x36416884ed02da) (w 0x145c2d480c5002a 0x240528691054a 0x1c403f84f709a2 0x172c1f280670102)) (q (w 0x167635b85950ab6 0x29a2d4c1930421 0x60a2cec6b70b3a 0x16b61d683a7032a) (w 0xb3c348c251048d 0x1ae615386b785a6 0x5b428b82a50759 0x6541d646bb82ca)))) (q (q (q (w 0xeb20cac2a5074e 0x65615281950306 0x2235ec10d0c81 0x165435fc07f00f6) (w 0x14642b2858a8d83 0x1b0e06d81b48b17 0xccc19c80ef01c1 0x7fc056855681c3)) (q (w 0xcce35784ec81df 0x1abe34980fd07e5 0x110c200822503ca 0xff4235816b02ce) (w 0xff606583e5065a 0xc4c35d857303c5 0xccc28880cb07fa 0xb4c16782390486))) (q (q (w 0x156c2ce84e107ca 0x13b2235c00b09da 0x15ce0b2816d036e 0x145c21d842d03c6) (w 0xb4c0a682a501de 0x4400981ff096e 0x1b0427b84d10072 0xf94033808100e2)) (q (w 0x2842ad859d09c2 0x782077c595014a 0x48c1b045a58b4a 0xff4288412386d2) (w 0xb4c18982390486 0x16dc28b82a5032a 0x6560ff84ed0016 0x2fc07681870365)))))) (q (q (q (q (q (w 0x1382071c65b01c6 0xd920c3c59d029e 0x4ca1fec25b06d6 0x5b40d345b7883a) (w 0x183e0a7860e8d77 0x94e12c825305a1 0x5b428b82a508d5 0x8a421d842d03c6)) (q (w 0x3bc05483e503fe 0x20427b86c100ce 0x6842ca807109a2 0x6520c3c0a7030e) (w 0x61c28a83e90aca 0x138407780a90342 0x13dc36080670b3a 0x29c03884d10102))) (q (q (w 0x170423241878b2a 0xa0c140832d06b6 0xa9428b827f062a 0x13842ca80c508e6) (w 0x6e42cf41958b3a 0x2a40db81b502ca 0x1674091427f81de 0x37c23982a50642)) (q (w 0xa062ca84f704fe 0xa0428980ff0329 0x37c239851105e2 0x13440c384ed04fe) (w 0x19c2ce84e109ee 0x1fc03880810d82 0x16542e58595014e 0xb3c1eb8518830f)))) (q (q (q (w 0x31414983b1036a 0x121409c83a1073a 0x784219843105c2 0x3fc0c3802f07ca) (w 0x656100859d09c2 0x5942b980110bad 0xc540c3859d032a 0x5b42d241958a22)) (q (w 0x8040ca84ed0b5e 0x61c01783e501fe 0x656288859d09c2 0x120c1ad85930741) (w 0xc542d784150b82 0x1acc24b85a684ff 0x64c0c282a70b72 0x9fc07b81f903ea))) (q (q (w 0x61c04e802f09da 0x145c2ce84e101de 0x4c348427f8b2a 0x1452140c2d3059e) (w 0x139428c828387d2 0x8417b82fb0cea 0x61c077809d0012 0x6d2178c1fb0b2a)) (q (w 0x7ec17880110caa 0xf940fc81f502f6 0x13dc13f809d0152 0x126c2458443032a) (w 0xa0414983a10902 0x144418a818701de 0xf9411342f18a2e 0xcb60dc80ef0152))))) (q (q (q (q (w 0xf6c1e586ad0a31 0xb440dc82d5065a 0x240628013036a 0x3dc00f813906ae) (w 0x10742dd849305e2 0x122c24384810886 0xbc1f2827f0742 0xa9c149859d09c2)) (q (w 0x144418a81870502 0x165428b819509ee 0x7cc00f85f884ff 0x13dc13f816503f2) (w 0x2742ce8517032a 0x6561a980ef030e 0x98413fc62d05ed 0x12542c582df07d2))) (q (q (w 0xb54178c5af082e 0x4c0db82d109da 0x3dc00f80090022 0x274017816503f2) (w 0xa9c288859d09c2 0x65428983210a2e 0x61c0778281054a 0x8ec195432d8b2a)) (q (w 0xbec1f18371067e 0x145426282f70386 0xb7c1f482e304c2 0x162c0d383b3076a) (w 0x12542138467073e 0x105420b84830ac6 0x7ec27680cb0b5e 0xbc1f281f3036e)))) (q (q (q (w 0x14442ce84e1013a 0x65428985170526 0x4407b832d054a 0x2400982d105aa) (w 0x165414082a7003e 0x13b20e1c0ef030e 0x138404e802f05e2 0xc8428b85110b3a)) (q (w 0xa0415281950a26 0xb542ca818701de 0x74c2e785188477 0x6d40b981b90186) (w 0xb4416a81c30476 0x42c00480110026 0xa9c14980f7003e 0xa940ca85130a2e))) (q (q (w 0xcb42ca81870502 0x126c2d883de8387 0xa4c1d8839f0902 0x7ec19683210a2e) (w 0x65428981c303ea 0x2742ca8281054a 0xd9a11dc0ef030e 0xbc613082f704f2)) (q (w 0xd8c195c12906fd 0x8ec28c83e905e2 0xc8404e81c303ea 0xa0415281950a26) (w 0x70e2ca818701de 0x4c1b480210011 0xbc415382df05a2 0xa9419081950a26)))))))) (q (q (q (q (q (q (q (w 0x61c2ca8281013a 0x1594212419581de 0x13841f280cb02da 0x4432d423b8b3a) (w 0xec411d40e381c6 0x169409c423b8a32 0x5b411d819501ee 0x80407184ed0196)) (q (w 0xbc1f281c309ee 0xa4c288859d09c2 0xa041528517054e 0x10e20cac595030e) (w 0x4c19c41c385aa 0x7d427b423b8022 0xf9411481fb0cca 0x7c077809d0152))) (q (q (w 0x138401a84b7029a 0x59423d42f18b3a 0x117c0fc85190526 0x3fc19a84f70692) (w 0x120409b8135018a 0x534178843b0826 0xfe428b8323096e 0xf9401a8021003e)) (q (w 0x1674270809d005e 0x3bc0c38595032a 0xa94191432d8a26 0xcfe009823b05a6) (w 0xb4c16782410d61 0x241b8c2a706cf 0x65404e832d067e 0xcb607781870b2a)))) (q (q (q (w 0xc4c19d85a3078d 0x11dc11d833705aa 0x241d880110026 0xa4c15282a70a2e) (w 0x14640ca809d06ce 0x3bc0c3859507d2 0x158c1d883dc867f 0x10f428b82fb06d6)) (q (w 0xbc41fc82f706ca 0x146419f8021003e 0x61c04e832d07d2 0xe1a196c59501de) (w 0xc8c1b683350676 0xb7c237433f8a26 0xcfc1b28279046e 0x104c23e8137018a))) (q (q (w 0xfac178843b0882 0x7c0ca802f07ca 0xd425b815107f2 0x1674270832d0a2a) (w 0x27417c829b05ee 0x3bc0c385950042 0xcdc1e983ea82a3 0x11dc0098011065a)) (q (w 0x2741b382a70012 0x61c0ca81510b2a 0x804114409d81de 0x2742ad40ef829a) (w 0x54615c82ae813b 0xcd20c3c0cb0a21 0x80c0f041958692 0xda210cc21902ce))))) (q (q (q (q (w 0xa22178c36304ea 0xa3c1c5432d847a 0x61e0c384ec867f 0x13421a4c28f096d) (w 0x171427043678416 0xe7e1bc83628717 0xbc41b1832b03e9 0xf2e2e183e68657)) (q (w 0x10405243d78402 0x4fc00e862e87b7 0x1f40fa43dd8282 0x7d435583dc87cb) (w 0x102e092840a87f3 0x16f2209c0d9036d 0x1e405344158082 0x10960208008882f))) (q (q (w 0x414212442d807e 0x10c60ad813f0286 0x10ce0fc812103e5 0x28221cc63b0489) (w 0xce221ec1b70096 0xc7419a4441863a 0x11ae0cb81f088cb 0x120e07880ed027d)) (q (w 0x9a2243c0b70c61 0x13da134c2f9092e 0x6dc0bd84958426 0x156e02180a6892f) (w 0x73426d84330185 0x10ce24b81af03a2 0x12540fc813b082d 0x10ce24b81af0866)))) (q (q (q (w 0x7d224bc041014d 0x29a2b2c1030b7a 0x10ce2198573885a 0x10cc2c5c21709c1) (w 0x64423544338ae2 0x3c4076813c88d7 0x164e06c8144827b 0x15a427b45958ae2)) (q (w 0x10cc10985950b3b 0x1654020859c8b2b 0x16562c582130866 0x165406181030b15) (w 0x167e2b881cd03a2 0x136c06c80410285 0x744061811f0b3e 0x16742ca8571039a))) (q (q (w 0x10a219c2130866 0x16722cac28101b6 0x8d4148459f8426 0x168e21980b88523) (w 0x5122d2c2a90d6d 0x3640f6c1b703da 0x1f42b880090b4f 0x16be24a842d014e)) (q (w 0x5ec0db813b03f1 0x16c410a84b08b63 0x16bc03c80a7007a 0x1142d145af892a) (w 0x19ac2b845a38b5e 0x125c053813b0012 0x125408685a300de 0x10410a84d88b47)))))) (q (q (q (q (q (w 0x109405244d9825a 0x4342d184210b63 0x11ac0eb45a3892a 0x12542d184d9027a) (w 0x1042c9413d8866 0x168c2b6813d0012 0x854275413d892a 0x142ca866a83af)) (q (w 0x15b42d780450ae2 0x4f424a8079014e 0x11402781f8808b 0x12542d1813d00f2) (w 0xe400440458b16 0x2040fa413d806a 0x164e2cd80c289b3 0xda22d1c10f0d3d))) (q (q (w 0xebc31045af821e 0x120e24180c28b7b 0x20c17c804f03e5 0x8ec06e81428b87) (w 0xd8c01383608b8b 0xa4611982908b97 0x97c2a0844f050d 0xdb41c245cf861e)) (q (w 0x9641288528870b 0x175e1a8833484b3 0xfd22fcc41b026d 0x14c4254441f883e) (w 0xb642624531862a 0x140c317c5190c43 0x1a4612382d08cab 0x29a2a9c1110aa5)))) (q (q (q (w 0x6c016469f8ad2 0xb631085028037 0x12aa310c0050cb9 0x85c07744ab861e) (w 0x183e10a860e81df 0xf5a327c2130c9d 0x442ca43d78426 0x197600386bc8b2b)) (q (w 0xb2224cc30f0931 0xf041d442c98622 0x36432d43c18576 0x14a418e86008d5b) (w 0x188e00186228c03 0x6da0c9c1930365 0x192c05046b182fe 0xfc03680a28d67))) (q (q (w 0x1b061d283208d7b 0xd8c1b080270229 0x4561aa8346804f 0xd1e0da80d90011) (w 0xd561b182f106fd 0x6ca21cc4390671 0x41c09f46c5808a 0x1b2633681b28d8f)) (q (w 0x143a365c1730185 0x135e26b86cd85fa 0xfea367c20b09c9 0x1b2a1f7c4e507de) (w 0x1b460fc81f5041e 0x6ca369c07303dd 0xcda36ac0d30d96 0x6d236bc31f0486))))) (q (q (q (q (w 0x5ec0f846d98022 0xd5409383628db7 0x1b7e12d82f88dbb 0x6cc0da80d50d95) (w 0x127624e86748dc3 0x126c17585bd07c1 0x16f62a0840308b6 0x20c1ee46e3861e)) (q (w 0x120e235848287bb 0x1b960e781d30185 0xa2a302c6050bd9 0x1422373c541089e) (w 0x84c35d46e984be 0x118618784608d77 0x106e09a841b050d 0x1ad22dbc5b707cd))) (q (q (w 0x84c25446b5854a 0x10be109842e8dd7 0x44c1b486c103f1 0x14f222fc45f010a) (w 0x53c11446c18216 0xd8c1c686dc8ddb 0x5ae0b581ac871b 0x146a13ec27d06fd)) (q (w 0xa24143823d04be 0x187e0e0861e8a37 0x183a36ec17d0755 0x17322aec1bf0aba) (w 0xffc17645cd8182 0x33e067814287ff 0x292307c09d0805 0x4a41fc46ef807a)))) (q (q (q (w 0x43c1b18355071a 0x1bce33b848e8de3 0xf9a337c1810cdd 0x1bcc1dc46f5813a) (w 0x98c1b446f3831e 0x1be60dc81b48def 0x28a37dc1070dc9 0xf40a146fd807a)) (q (w 0x1c0608881408dff 0x18ec19c823b0489 0x117e131845e8e07 0x1c1636c80d90285) (w 0x177a2eec06d0bb9 0x4ec34f47078022 0x175e06885d68e13 0x101c1ba470b863a))) (q (q (w 0xcfe0ac833e86eb 0x1c361d682bb0559 0x193a234c21308d1 0x3fc1e5470f829e) (w 0x10ec11243cb8426 0x47c09383648e23 0x784024816e824f 0xe82024c21303ca)) (q (w 0x3d42ff416f862a 0x17c42e0835a81eb 0x84c20145c1862a 0x190e08686428bff) (w 0x7cc0fc81210421 0xdee1bd83648e27 0xdea21bc23d086d 0xd4419b437b8216))))))) (q (q (q (q (q (q (w 0x132434084c08e2b 0x13260a784a08983 0x18ea2afc0cb0abd 0x704258468181ae) (w 0x8a4113814d097a 0x1c5e10584d48963 0x17e606585f90659 0x1be238cc165085d)) (q (w 0x1be609b822b018a 0x1c5e113853f0e2d 0x4e2029c05300c9 0x5d40d940658832) (w 0x9340c54175839a 0x10660b6842e8317 0x1c6e0b682970741 0x148208fc11f0185))) (q (q (w 0x2238ec4ff01fe 0xb1402a471f84c6 0xb9204ac095012e 0x100c2cc4097846a) (w 0xb4c12882e4858b 0xcf41624251859e 0x9843168648867b 0x1b640044599846a)) (q (w 0x284052806d0e43 0x1fc05147238a6e 0x186c0044725806a 0x4f609e80a48c37) (w 0x9f2393c06d0141 0x2cc2cb412b8256 0x78e10981e284fb 0x7820f2c21303c9)))) (q (q (q (w 0x84c2a341e18426 0xc46188832c8a8f 0x1812196c0b50bb9 0x85c2c745dd82e6) (w 0x64e0cb81928b1f 0x8920cbc21307fd 0x86c2af43ff8426 0x79e10981e68abf)) (q (w 0x146a2aec21b0ab9 0x85430f430d861a 0x127e109849e8a37 0x1b9a1b9c21306e5) (w 0xc741d34605861e 0x14fe10b853e874f 0x17e2187c30f0d11 0xddc2cc45f98436))) (q (q (w 0xae411a86508b33 0x1c82157c269055e 0x284052801d0d66 0x19461b685128c3f) (w 0xb2628486e90591 0x2230dc6b30c35 0x161c24e4689865a 0x142a373c5190a2e)) (q (w 0xa3c1884721847a 0x36401f869e8e53 0x5ec395c1b5068e 0x151a396c6c5008a) (w 0x40c0614547883a 0x1c0601b87008e5f 0x1082099c14f0265 0xf42df4731816e))))) (q (q (q (q (w 0x6dc027865a8b7f 0x1cd601e80b88e67 0x7ca39bc035014d 0x44437b47398cda) (w 0x43c0bd81f88def 0x1cf62d980a68e77 0x163e10b86150b1d 0xac411982b70d21)) (q (w 0x16cc1c68140856f 0x5be14b816e871b 0x1ada348c73b0011 0x4441c642b7856e) (w 0x112622486b6871b 0x1cfe201843b0cc5 0x3360af80cd027d 0x29a13bc2770e71))) (q (q (w 0x13c0d9401f803e 0xeac16181988e83 0xeb20bfc17f0a6e 0xb3a025c04b009a) (w 0xc241824199857a 0x14de00f84d88587 0x13320f2c55503c9 0x10a405345558416)) (q (w 0x9d432447438b66 0xa9c2dc4275846a 0x1d1615585448b73 0x18e21f7c15907dd) (w 0xa74167463980fe 0x130c05584cc8e8f 0x9961398264899b 0x29c16886a5048d)))) (q (q (q (w 0x8041a483ee8e93 0xfbe28a8513096e 0xcca331c2130cc5 0x124230fc1b90c3e) (w 0x1392248c30f013a 0x126c1ac830f03ba 0x150420185bb08b6 0x2741b682130dd6)) (q (w 0xc420d41dd84be 0x84c38c85bc86b3 0x274327441b813a 0x8c411983048b7b) (w 0x10e35280428e33 0x1cfa3a5c4870011 0x1cfe04e82130982 0x223a6c08b0ae5))) (q (q (w 0xc1c1ed80a100da 0xc1c3a6874f8cf2 0x2cc3a7474d8cf2 0x18ac0cb474f860e) (w 0x274100825f01fe 0x53425b80b50a26 0xbec3a684e10b7a 0x12da0cbc509060e)) (q (w 0x1bbc057c4c5015e 0x10a3a6c0a90e9e 0x1d4605080a500da 0x106c28447538152) (w 0x8040cb85f700ce 0xe94209419785f6 0x9cc31b8361048e 0xb4415c830504f2)))))) (q (q (q (q (q (w 0x1d3c39f8719059e 0x1d4605987508e9f 0xd8412383a50c19 0xc1413c82730c6e) (w 0x1c6416782d10572 0x1d3c3a8873e8c1b 0x22306c60d060e 0x2d439fc32d0d4e)) (q (w 0x19e418383e90c1a 0x1cfc3a94197832e 0xc1c0cb80a90e9a 0x32c03241978cf2) (w 0x9e41614065813a 0x106a161c637063a 0x774269460d8402 0x56425c41dd89aa))) (q (q (w 0x91c04586a689a7 0x814034841a848f 0x135603387488837 0x18de04f80350011) (w 0xfbc33c80b508ee 0x183420d806703ba 0x65e161819705f6 0xb3c14984d505d5)) (q (w 0x27410985f108ae 0x65e0cb871905f6 0x7763a4824705a1 0x18320cbc1970a11) (w 0xc1c17d80b30c56 0x65c38c82bd05ca 0x194428a42478a12 0x17c42b183e305d7)))) (q (q (q (w 0x84c17d8201013a 0x1221f7c24707d2 0x55c0aa8663037e 0xf9c32784350886) (w 0x27410082130be2 0x13141c9836501ee 0x165c09e404985c6 0x187c30a83fe827b)) (q (w 0x2bc37784e1029e 0xfa428a80490152 0x27417182130402 0x9e4139824707de) (w 0x1260cb82bd060a 0x14820aac25f087d 0x144a0abc50f061e 0x142417d81978932))) (q (q (w 0xc3e04e84a0848f 0x18f21f7c4db0931 0x1bb21ffc5ed02fa 0x13562ac84a1842e) (w 0x22014c03f0051 0x13dc0fa8559803e 0xb922f6c67908ee 0x17b438c82bd07d2)) (q (w 0x22c04980490166 0x5e4397408b860e 0x17b6321867e857b 0x7ca306c04909ed) (w 0xea15ec1f5057a 0x1174306403b81ba 0x1842045c3070116 0x37c2ef46158a96))))) (q (q (q (q (w 0x18f603980088c3f 0x193e29e86710046 0xaf4020815f019d 0x1bc22e80930bda) (w 0x12418384f7019f 0xfbe1f784fa8ca3 0xffc2958293048d 0x111c149865107de)) (q (w 0xc7c184804905f6 0x5f41e842478116 0x5941c541dd83ba 0xb3c1d684270666) (w 0x13b40cb8293094e 0x65e04e831f0a22 0x107a123c3e9048d 0xf840b88343023a))) (q (q (w 0xebc0c483c9094a 0x59402383a90782 0x124c213854d0356 0x129c0e080cb0ac6) (w 0x85c27585f10806 0x143c06784df07fe 0x13d4184839305f6 0x128a067c09d0a16)) (q (w 0xfa4067411d80de 0x124045831f048e 0x103c004408b860e 0x17b2067c06f08ee) (w 0xfaa0b8c6430c7a 0x24c0b841898116 0x33e33c8477019e 0x14540aa858d09c9)))) (q (q (q (w 0x67c06142478a26 0x23408183d506a2 0x7cc0f882430a92 0x2361d183a502e2) (w 0x11d41a886d70011 0x83c0fc80c3021a 0xe94046808f041a 0x33c27b408d8552)) (q (w 0x67e1218548819f 0x7a4014c06f0051 0x6040cf81710012 0xf3c1e9827b0756) (w 0x13dc04680cf05be 0x33e0688714811b 0x67e12180dd0671 0x5c410785d70185))) (q (q (w 0x13dc04686a3033e 0xc1c0c482650092 0x554238853e811b 0x2a428985150666) (w 0xc4c0048075012a 0x55403986a082ab 0xb8c339864f09c2 0xb3c31382df04f6)) (q (w 0xc1c0c4808d09ee 0x1862039c0490116 0xc1c27b8073074a 0xc4c12340738092) (w 0x22c03981fb05f6 0x55626a84e480e7 0xd620f4c61f0c9d 0x145425b825f0692))))))))) (q (q (q (q (q (q (q (q (w 0x172407b809d0a26 0x284123c0b503ea 0x13dc199c4e100de 0x7a627b81e90a56) (w 0x144c28a875302a9 0x18740fc854b065a 0x83c0fd84e10146 0x7a4047809308ee)) (q (w 0xcca051c2fb09ee 0x2520aac64f0a56 0x14ac270806f048e 0x9ec0aa80050c3e) (w 0x28204ac2e30d46 0x25404781558126 0xc2418284f70146 0x1240c4808d00e6))) (q (q (w 0x1ce284808b060e 0x125a045c06f014d 0x434004408d80de 0xa60868028811f) (w 0xa404984210011 0x9ec132808d02e2 0x13dc18f8309060a 0xa618380730092)) (q (w 0xbec014852b032d 0x62427b81dd00e6 0xc7c38c8049060e 0x662014c50900e6) (w 0x7ec1fc40498572 0x15ba039c227028e 0x22a04ac27904e6 0xb3c15480090d4a)))) (q (q (q (w 0x28c08e82e48147 0x9cc1b281130092 0xc1c024830504f2 0x28e01487190c1a) (w 0x556037815503e9 0x53c28e80cb09e1 0x22c0178139026a 0x1074270815501ee)) (q (w 0xfa4295809d07ce 0x28c183860d012a 0xa41618049060a 0xdec372853a8117) (w 0x12418282730c1a 0xa604580290146 0x17a2024c0730455 0x1cd40534073813a))) (q (q (w 0x8c29e408b8142 0x27417640958ce2 0x4e604e82e88147 0xb320aac09d0595) (w 0x2741774171813a 0x65e04e82868313 0xa120ccc09d0511 0x27414541dd813a)) (q (w 0x8ae04e857c83d3 0x11120d4c09d0351 0x27422a4247813a 0x9ce04e852c84cb) (w 0x17c213dc09d094d 0x2742a04285813a 0xa2604e84a8850f 0xdca0f3c09d03cd))))) (q (q (q (q (w 0x2742ff428b813a 0xb0e04e84588573 0xe12165c09d07ad 0x27429842cd813a) (w 0xbb604e866885d3 0x10ba177c09d0939 0x27428d4305813a 0xc2604e86ea860f)) (q (w 0x185a199c09d0795 0x2743874343813a 0xdce04e85c086b3 0x157a1bdc09d0b6d) (w 0x2742fc4385813a 0xe8e04e849e8717 0x10621d5c09d0991 0x27419e43cb813a))) (q (q (w 0xf4604e86e6867b 0x163a162c09d0589 0x504270409d813a 0xf5e229815487ab) (w 0xef629a83bd0185 0x14121f3c14309c1 0x4e2186c25f061a 0x8e40cc43ef84b6)) (q (w 0xffe36184e087f3 0x100e25082270372 0x1b4a20cc2fb09c9 0x1dc368441f82f6) (w 0x109e002844880ef 0x1be2074c0e90229 0x89208ac443083a 0xfcc05d81bb03fa)))) (q (q (q (w 0x31c06480f901fa 0x110c20e8137026a 0xfc34c40c7842a 0x89603e868a83fb) (w 0xa1201ac0350149 0x183c38843f38ac6 0x1116087847e885f 0x12821d5c2170755)) (q (w 0xfa41aa44498416 0x11662c2872a88ab 0x1062238c2930db9 0x83c20f441983f6) (w 0x11d623f80c2883f 0x6ca24ec10d0aca 0x36c19c449f83a6 0x128606e869e8673))) (q (q (w 0xcaa252c3b10ba1 0x622253c36306f2 0x183c3234189852e 0x13dc23684d08953) (w 0x106e17e841a8993 0x65a26ac14f0951 0x18a437a430d861a 0x13961f984e489bf)) (q (w 0xa22278c5d50511 0x183c2fa44f58b76 0xfe419b44fb86da 0x1aa40a280f3005e) (w 0x13c0c243f981a2 0x11e02383f0830b 0x13c21f8c44f050d 0x83406144f184be)))))) (q (q (q (q (q (w 0x1182285c20f0a0b 0x118627584ef052e 0x3921f9c3f307c5 0x992072c14508fe) (w 0xf5c14342658762 0x8041f943d7847a 0x11fe06c856887e7 0xd6a28dc23b0af5)) (q (w 0x9c41ba44f589ea 0x14761d8839c84e3 0x79626481ff03c9 0x1aa20f3c16d03cd) (w 0xad41dc452b82be 0x126c10083f307be 0x184c13443b98c1e 0x168a296c0070106))) (q (q (w 0x57401b86a90642 0x157201bc445021e 0x44c1f2453180b2 0x51c0a783e687cb) (w 0x14ee0ad80c28a6b 0x14f60b980cd027e 0xfea29fc5830a21 0x42c1b243fb829e)) (q (w 0x152610b82868a83 0xd8a1a4c3490a29 0x9340744363821e 0x3b42c940e9870e) (w 0x55602c815481db 0x177a2aec45104f5 0x4840764015802a 0x6cc0db86710bc2)))) (q (q (q (w 0x4b429640ed82fa 0x14b604084968243 0x34e06981d30369 0x10421cfc10b073d) (w 0x1435c441180d6 0x41608281fc8abf 0x11b20fec27904e9 0x85c09942758426)) (q (w 0x11b600285d88267 0x14da1f9c21307e5 0x1f424e453780fa 0x12c610b84b0893b) (w 0x4522b7c2170e2d 0x86c0324115842e 0x127601f849c80cb 0xdf2253c10f094d))) (q (q (w 0x1c4251437d8252 0x1a603484d08afb 0xc340cc87210a01 0xc601884ba861b) (w 0x13dc284841b09a1 0xfc61f887288977 0x12da280c44f032d 0x6fc26f4583829a)) (q (w 0x163e1bf86088b1b 0x13c22c9c0eb0bf9 0x16de284851305d6 0x14ea2aac2010aa9) (w 0x2d4318453b82be 0xbdc0a882f88b83 0xe840b2856082a3 0xbe61c983130642))))) (q (q (q (q (w 0x2b626880ad096d 0x402257c4af061d 0x78c0f080170236 0x13bc2da85208203) (w 0x13be12f81968237 0x16922dac0ff0745 0xcc03245a5800a 0x16c0b5403381fa)) (q (w 0x174618e804a82d7 0xdec21d81a30aa1 0x80407f860f0666 0x175605584d086f7) (w 0x5c22ecc44f03d1 0x152c342455d8aba 0xafc12c82368bd3 0x62411584ce84b3))) (q (q (w 0x6c09583608313 0x13dc1ac85148037 0xafe00286ac8257 0x3b2029c1cd00a5) (w 0x5f42f3870d009a 0x95e0168256839b 0xd6634285a90d2d 0xcd2267c6950939)) (q (w 0x37411d8143071e 0xaac2f28446871f 0x166c38944478096 0x3640f680a68bcf) (w 0x2a425441ed8082 0x1b403580088bdb 0xe9e1e783a68be3 0x1d1a1e7c2e3059d)))) (q (q (q (w 0xbc0cc42db85b6 0x10e40f686208333 0x177c25d45f581b6 0x17e606d82e70646) (w 0x10409f840b0905 0x13f40da8539021e 0x84c06d85f9063a 0x11c4161440b8ae2)) (q (w 0x178438980f7033a 0x97c0be809500fa 0x2403c8614812b 0x138c30380df012a) (w 0x136c27382fd063a 0x85c189840b0996 0x1b140e640958ae2 0x85c26d84e702fa))) (q (q (w 0xb0e02286c2833b 0x50c2b08191023d 0x17ec28d801301ea 0x36c19c82c30872) (w 0xb9c2b88095033a 0x3d616185f4812b 0x89400480790bcd 0xe4c07a858a833b)) (q (w 0x19f41694225812a 0x16140da833105a2 0x116c1f74045808a 0xe841f284890b12) (w 0x1b8406f81650d92 0x67219cc1b50366 0x67626d80df035e 0x13a41b585410dc9))))))) (q (q (q (q (q (q (w 0x4e425283e304b6 0x120422d84930936 0x6dc0b283a10912 0x6e421984bf033a) (w 0xbf42bf83130672 0x137414b83230996 0xe4c11284db008a 0x11604a821705ce)) (q (w 0x51c27f86fb027d 0x110c249822d094a 0xa5c17c848b0902 0x155428184cd0986) (w 0xc8c21981b90426 0x19ac21241398726 0x174c0da81390a72 0xc8c02280db0586))) (q (q (w 0x13b404a8393044a 0xc8c07a4045842a 0x174c2128538812b 0x177c04a40f58e76) (w 0x25606d806f01ea 0x1142b8858b09ee 0x1bc2b540458426 0x4ec20f80c28273)) (q (w 0x19ac32a849f039e 0x145c164817b0b0a 0xbc00485130a06 0x29c19085a30082) (w 0x11409c872d01da 0x125403784a305ce 0x67638481f88273 0x15c409c80450a21)))) (q (q (q (w 0x4e623f81b6808b 0x6c4112c13b014d 0x19b40fc87130b36 0x8b43368138845b) (w 0x1042d34045808a 0x11402080a7008a 0x125410a84ed0ada 0x10a404340458b16)) (q (w 0x144a09cc31d0ba2 0x123c1dc422d8922 0xb2c33b83950587 0x16ec1b6821906ae) (w 0x13ec37a84010612 0xb0a164c2130402 0xe1a161c2130cee 0xb2c16483950316))) (q (q (w 0x16ec23e821906ae 0xad437a84010612 0x9bc109820109f6 0x18920c5c36d07e6) (w 0x6f4137818b049a 0x11f42a88343070e 0xad437a84430612 0xfcc109820109f6)) (q (w 0x1040a2418b86da 0x7ec26f424d81ba 0xb260e281aa84df 0x552173c1cb0cc5) (w 0x6442b0415585b2 0xbe60e084de8323 0x3ae07980eb066d 0x1bc40878331027d))))) (q (q (q (q (w 0xbdc20c81f485fb 0x10fc1ab825b01ee 0x814177430986da 0xcc620d8516840b) (w 0x18c219cc4410a2d 0x4bc0f043438152 0x13b2097c16d0d76 0x170c0a843878b8e)) (q (w 0xa0405343958102 0xeb61d685168773 0xeb21f7c5db03c1 0xe6614983130732) (w 0x143a1f9c07f081d 0x11d2205c5210b9e 0x133c2a58041082a 0x103e0fc869503ea))) (q (q (w 0x105624b86ab0011 0x13c0b786b70a0d 0x145c28f84970012 0x59413d8485081e) (w 0x1064134850e8833 0x125c004804f0a42 0x16e417d83e28833 0xbc0f4823d0a0e)) (q (w 0xdac09480c3088a 0x16bc2d1836304b6 0x183c227849b0832 0x103c190851f050e) (w 0x7ec24b800902ee 0x5ec2798215082a 0x7e426784970012 0x83c26b83e082ef)))) (q (q (q (w 0x1a540fa80c303f6 0x9ac124822e86c7 0x99c1d981e9032e 0x16242a9851704b6) (w 0x65e09481250aea 0xb1c124800d047d 0x102c12f849903d2 0x2ec20681970a42)) (q (w 0xd8c0c781bd07ea 0x10ac24d81ad034e 0xa1c37a860f089e 0x143c0228119064a) (w 0x159401781f902ca 0x13cc062820f09ae 0x7d4092813f01b6 0xfe2006c1770186))) (q (q (w 0x148c1478287089e 0xdc29584bd0177 0x1a54287800d008a 0x2ea006c10f02ee) (w 0xde08781770a56 0xfac18582910721 0x36c19781850b56 0x4a41078261027e)) (q (w 0x7d40618589024a 0xc74006869503f2 0x13ca006c10f02ee 0xdc2d48215012a) (w 0x7d425e800d017a 0x36087817703f2 0x30a01bc03d014d 0x43c34a84450aca)))))) (q (q (q (q (q (w 0x129c01e800c812b 0x25408786950186 0x17dc10a830e801b 0x7d40fd80f509e6) (w 0x5dc35480d1028e 0x15a2006c10f001a 0x145a006c00d0082 0x169428b40bb8cf6)) (q (w 0xaec31f86a081eb 0x12e0c0804b0752 0x39c0b681bb0201 0x4960ad86c681cf) (w 0x145a094c5750a2d 0x5e428b418f854a 0x65e1d4851682f3 0xefa0f4c31d0a2d))) (q (q (w 0xe4c191423f8726 0x9ae1d285168493 0x145a147c3930561 0xa7c28b429d853a) (w 0xa8e1518516853f 0x145a152c2ab0a2d 0x5f428b42a98552 0x6060c0851682fb)) (q (w 0xc82155c5430a2d 0x179428b42b18726 0xb1e2ef85168577 0x145a185c6350a2d) (w 0xe4c310431d8a52 0xc8e1c986488643 0x145a197c3930cb5 0xe4c32e43638d46)))) (q (q (q (w 0x38e1c980e2874b 0x145a1d4c6a10a2d 0x180428b43b38782 0xf062d68516877f) (w 0x145a1fcc6e30a2d 0x1b0428b440b8bba 0x103e35a8516881b 0x145a20ac66f0a2d)) (q (w 0x1a1c28b44198e1a 0x109638585168837 0xf420bac1750a2d 0x1c8c28b43d18726) (w 0x10fe1c985988867 0x7f20bfc17f0a2d 0xe4c39941fd8726 0xade1c982b68883))) (q (q (w 0x145a014c0290a2d 0x185428b42bd857a 0x11d63a2851688e3 0xaba23fc5e10a2d) (w 0xe4c33342af8726 0xef61de85168903 0x145a232c4650a2d 0xe4c32040ed81da)) (q (w 0x122e1c9867c8913 0x145a247c4bb0a2d 0x5428b44918e0e 0xeee1dd8516802b) (w 0x145a0a8c39302a1 0x96428b44998ba2 0x4e609c851684b3 0x17d215fc393057d))))) (q (q (q (q (w 0x17a428b449f8726 0x12ee2a78516894b 0x145a0c2c3930309 0x73428b42db85b6) (w 0x111e2238516839b 0x145a1d3c3a70a2d 0xe4c17e44bd8d62 0xe4e1c9839485fb)) (q (w 0xcfa025c04b0a2d 0xfc4141433f8a4a 0x13dc2ca82130a06 0x16140da87410a22) (w 0x2401784b70d86 0x13da141c041007e 0xe5600282130d3e 0x6e41ca85ed0149))) (q (q (w 0x13421f8c0a70c96 0x1ac07b81b903ca 0x19c03c864b0b3a 0x29405381410152) (w 0xe5400283f1028e 0x40c20f808a8283 0x22e00284f70b3a 0x84c0dc820109bd)) (q (w 0x73c05780c30116 0xf414181d503a6 0x1ac056408b8282 0x224145848e8283) (w 0x158c22b843509ee 0x13442848045050a 0x75e02281d683cb 0x16da109c0450a11)))) (q (q (q (w 0x51429c80f703ae 0x2040f6804107d2 0x1cc2844283892e 0x11cc14981d700e7) (w 0x19c04685870506 0x75e0f684970102 0x19c149821500e5 0x20423981ed09da)) (q (w 0x2040468587092e 0xc1c3664073892e 0x116c0ab428389a2 0xa0c0338287060e) (w 0x50c29c8147042a 0x23427681d700e6 0x29405484970102 0xf42039c1ed0082))) (q (q (w 0x23c0fa408d8426 0x11427541578752 0x75e0398008808b 0xb4a141c07900fa) (w 0x51c00683e905fa 0x29c26f82290382 0x854307843b0506 0x1aac0fd84210152)) (q (w 0x6840fc818503ae 0x131a006c2830d2a 0x7040df8521079e 0x7ec0c2800d09be) (w 0x684355869503f2 0x10840548283042a 0x43c289400d83ae 0x244108400d801a)))))))) (q (q (q (q (q (q (q (w 0xaa408180510336 0x3405d81810752 0x3614181d70842 0xb04048819b00ad) (w 0x146167805100be 0xd2416684ef0a19 0x14641f485b680af 0x3dc0fd84df0382)) (q (w 0xa9c02781f903e6 0x7ca02fc353042a 0x142c05c405180a2 0x10ec024409185c6) (w 0x14642a681c10846 0x31409d86ab0122 0x60412483350d3a 0xa04167805102ca))) (q (q (w 0x1084054821500be 0x29c0068353007a 0xbe2024c28303ae 0x113c02b4051842a) (w 0x14428c83e9050e 0xa9c02781f303f6 0xbc21080a9042a 0xcec14180a7007a)) (q (w 0x14640e082c4809f 0x85416782d507a6 0x34024804f0676 0x9bc0f7400d83ae) (w 0x5ec33581b90276 0x2a427685850e5a 0x340048421014e 0x362b6828300e6)))) (q (q (q (w 0x392024c07b06e1 0x13e001803f0222 0x1a2202bc0e90711 0x8c404b405f8c62) (w 0x3440ae86fe80e7 0x2460f486f080f7 0x142204bc5670991 0x1754262406980d2)) (q (w 0x2b4243859c81cb 0x3a605480a100de 0x44614a82b505d9 0x1120aec2130b6d) (w 0x1f41d240458436 0x30c06e84308303 0x14e412440dd800a 0x12dc0df809c8337))) (q (q (w 0x75e05784c509da 0x220f7c3e90691 0x8943554213849a 0x92421c421b80f2) (w 0x8fc1ec4225821e 0x178c12283eb0466 0x30c29d80f301d6 0x2403c84830d2a)) (q (w 0x89409f803f0082 0x15a434a40eb8082 0x3ac068813b0186 0x12840a140eb8082) (w 0xc3c07484c081e7 0x84a074c1db085e 0x4fe03c807d03d6 0x7ec079814701d1))))) (q (q (q (q (w 0x86c10940e98ae2 0x3ce087853907ca 0xc1c0c4825f0a1d 0x1bc05484610236) (w 0x29c05280670102 0x1bd4221828508ae 0x51c07985710a06 0x3ac07484a10286)) (q (w 0x29c04085b681d3 0x15c40a2819501ee 0x1a5208dc4a10492 0x111407980c3027e) (w 0x3ac074811b021e 0x36c0cd849e81d3 0x3a627080eb01d2 0x195a075c3210011))) (q (q (w 0xa3c01440f38152 0xc8a08dc2350606 0xb2209fc23504c2 0xad4379418980b2) (w 0x13ec27284df061e 0x73c36a81b4832b 0x57c0a1419b8182 0x7ae05a86fc839f)) (q (w 0x22109c6450e71 0x36437b86910106 0x66c06980c28437 0x8cc156830a81a7) (w 0x896226841a8337 0xaf20e7c0d1039d 0x3dc17842338a0a 0x97e01c80a6847f)))) (q (q (q (w 0x4f2137c2a90011 0x1640d440b5816a 0x10442ad4059898a 0x1ae0358007000a) (w 0x9d2140c1e90765 0x96423740ab8156 0x11dc1374275846e 0xb1428c426f859e)) (q (w 0xc7419d80450ace 0x37c0c783d309c2 0xb5418e833905a6 0x7a423b8243033e) (w 0xaa425d830a808b 0xa74167418f83d2 0x1cf2121c25904ea 0x1140c780090046))) (q (q (w 0x8e0f4824305e2 0xe9a0c7c1e90e85 0x63c004826f0552 0xf1a011c0450046) (w 0x1161a083270496 0x162a006c00d09c1 0x12520c7c49508b2 0x13842cf824383da)) (q (w 0x19ac004424b842e 0x162c24a810d0486 0x5ec2b6800884b3 0x92c24a825903f2) (w 0x67212cc58b0486 0x63c12c81af0486 0x85c270824b092a 0x65a0c7c21509da)))))) (q (q (q (q (q (w 0xa1a0cbc165075e 0x63c37a419d831e 0x7a4012832a835f 0x5c2012c1130836) (w 0x44e0c782e9034a 0x8da0b8c18f0b19 0xc0417a813f0542 0xae421d8662827f)) (q (w 0x8560c7860e834b 0x165a10bc0db0979 0x14cc18242438152 0x9660c782728497) (w 0x4d209bc18f026d 0x63c1144135831e 0x6ae0c781aa8453 0x69a113c18f044d))) (q (q (w 0x63c0d641a7831e 0x8ae0c7822a835b 0x91a0d4c18f0351 0x63c13d4247831e) (w 0x9ce0c7828484df 0x12aa13ac18f0511 0x63c0e3427b831e 0xa0e0c782e8838f)) (q (w 0xbba142c18f05d9 0x63c1fc4287831e 0xa2e0c786048513 0xdca147c18f061d) (w 0x63c19e4295831e 0xa860c782c4853b 0x12a2153c18f0805 0x63c26442a9831e)))) (q (q (q (w 0xb060c783d6856b 0x13c2162c18f09e9 0x63c25742c9831e 0xba60c784de859b) (w 0x8b20b5c18f02d5 0x63c26a422d831e 0x95e0c7825685db 0x812177c18f06f5)) (q (w 0x63c2ae4205831e 0xbd60c7842e85e3 0x622088c18f0221 0x63c0ca4189831e) (w 0x25e0c78096832b 0x6aa02cc18f00b1 0x50a0c7c1af0856 0x16f217cc4e1028e))) (q (q (w 0x70c2c042fd829a 0x7ec17441c3853a 0xc060dc82e8853b 0xc0e0f0801703c5) (w 0xb22187c1e90781 0x17640ce42c986da 0x644361431d847a 0x10842ce86368323)) (q (w 0x1682191c63103b6 0x176a19ac0f901fa 0x78c1d180f901fa 0x196207ec1af0802) (w 0x90411b41e383d2 0x13dc2a381ae8483 0xb8c352433d8a26 0x7ec2c182f48683))))) (q (q (q (q (w 0x6e4030802b0136 0x17cc02981b50186 0xb74008800f0152 0x12ca007c013015a) (w 0x5340a5822101fa 0xe142a884f88057 0xa8419d83370056 0x13b410a843b0382)) (q (w 0xb5408d811d001e 0xb742f580ad0a32 0x14050806705a2 0x2a41ed84e10016) (w 0x4c0088039005e 0x122c169400b8682 0x2c052400f85a2 0xd0c057400b8152))) (q (q (w 0x3c408f400b8016 0x17da015c143028a 0x144a01cc00b0d7e 0x3d424c80538b6a) (w 0xb3c171808d00ce 0x21c02684d103fe 0x16fc27084f70072 0x2a405080e5015a)) (q (w 0xd605480ad006a 0x1c9c00582430011 0xbba005c0350152 0x53c17a4035829e) (w 0xec432640398402 0x1860b084e0809b 0x2c05483230159 0x47409e80ae810f)))) (q (q (q (w 0x2e054800b010e 0x5e00b80190589 0x138200cc15b09c1 0x33c27040878206) (w 0x6b40b283988137 0x1382067c0cb086e 0x83c15e4095812a 0x24427040f18466)) (q (w 0x40e10082a68123 0x16f4331821d01cd 0x9cc21a82150876 0x46e14b826481cf) (w 0x652015c02b0d85 0x1454289811f8402 0x50e1188244827b 0x62a0a2c3970a21))) (q (q (w 0x4231415b8586 0x64401540018636 0x72c055402b81b6 0x13cc10084688157) (w 0xae01584e082c3 0xc3a0c5c56705d1 0x7a415d829f0932 0x8761168508841f)) (q (w 0x1d0406281b90385 0xafc35b82b70882 0x3ec1b783568387 0x28c1fe83e281f7) (w 0xb4414d82408147 0x1234150422d859e 0xddc11b4233818a 0xcca120c1e9041e))))))) (q (q (q (q (q (q (w 0x5420b4c1690406 0x546003807f04c6 0x402e80cf05e1 0x8f421b803302d6) (w 0x6bc21583530196 0x292000c26f08ce 0xc5c1d040338476 0xa4c36f82c4819f)) (q (w 0x5ae13784850742 0x15dc27083f30b61 0x41e08384e08407 0x1382087c10f09c1) (w 0x10427040d981b2 0x57e0af84e08083 0x138208bc12d022d 0x36c270410d821a))) (q (q (w 0xfe01f84e081b7 0x138201ec03d09c1 0x344270413b8276 0x90e2e984e081a3) (w 0x1962132c12d0c15 0x4b432f4273825a 0xa9e2bc84e0853f 0x1382091c12d0245)) (q (w 0x4b407042c5874a 0x38e09680e281c3 0x1382169c3db09c1 0x104c27042d58b46) (w 0xb8e21684e085bb 0x1382178c34709c1 0xf7427043178af6 0xcde38284e08647)))) (q (q (q (w 0x1382013c12d004d 0x4b42364341884a 0x33606684e08687 0x13821a3c56b09c1) (w 0xe34270427784ee 0xdbe38084e086af 0x138215ec2bd09c1 0x4b430843718bae)) (q (w 0xdee096847086e7 0x13820cfc19f09c1 0x1bf4270403b8076 0xe260968426870b) (w 0x13821c6c69709c1 0x129c27043958d0a 0xe6624e84e0872f 0x1382082c10509c1))) (q (q (w 0x14b427043a38b7e 0xe9e29e84e0874b 0xb321d4c49709c1 0x14ec27042cd825a) (w 0xf062e284e0875f 0x13821e3c49f09c1 0x129427043cf8d36 0xf4e35e84e087a3)) (q (w 0x13821acc35909c1 0xe3c27041ed83da 0x5de0bb84e0871f 0x138201bc03709c1) (w 0x4b40214125824a 0x23e04784e08087 0x13821ebc57309c1 0x55c270407b80f6))))) (q (q (q (q (w 0x13e02784e082af 0x138206ec0dd09c1 0x22c270424d849a 0x6060c084e08117) (w 0x138210dc21b09c1 0x3c427041cf839e 0x1ae096806a81e3 0x138210bc21709c1)) (q (w 0x64427041eb83d6 0x4b609681e28323 0x13820e1c1c309c1 0x2c28141e3857e) (w 0x15dc392874a857f 0xc4c38d81e887b3 0x3840a1826687b7 0x8e411940e18246))) (q (q (w 0x8ce19a81e08287 0x1aec15480c505f1 0xa3a17cc1af0856 0x69427b433583f6) (w 0x2dc1ec41a58382 0x27c017806487b3 0x19607e806703be 0x32c2a681ab00ba)) (q (w 0xbd40a581af0856 0x165c056409f8382 0xb4c1d1800901fb 0xb416041df8152) (w 0x68402781df0b8e 0x27c28882bf0016 0xafc27b85110402 0x192016c1a50152)))) (q (q (q (w 0xbd40d3805d0296 0x1960d7842b0356 0x69a016c02d0a31 0x2a4101409f832e) (w 0x13dc1a980e6832f 0xf2a160c12b0407 0x2a427b82010c56 0x33a1eec2c10797)) (q (w 0xfd41f684630532 0xb4c00440cf87ee 0x14421f1c27d0166 0xe0c231831b0652) (w 0x9bc23382c30cee 0x4040d185150b7a 0x16f433181bd0376 0x10ec20084f70402))) (q (q (w 0xf0c1a98215035e 0x68e09583dd005a 0x15440d580c50a69 0x171c05781bf007a) (w 0x14540f283e3098a 0x68402784f7032e 0x85421d81a3057e 0x13da18dc1af0856)) (q (w 0x68c15f831b0002 0xb41f4851107ba 0x12dc0ac82a88003 0x6842b38515005b) (w 0xae421d80968347 0x58204bc1a109ee 0x7ac17c80670382 0x6bc0d18401007a)))))) (q (q (q (q (q (w 0x25e04b81a109ee 0x90c1d181410011 0x131406285f705a6 0xafc05482470a9a) (w 0x14640b681af0856 0x28204bc09709ee 0x2ce05982d30be2 0x1841c2803b0be1)) (q (w 0x2a41e981df015e 0x2b41d180e48077 0x25c00082030076 0x88409880c68077) (w 0x17dc033830503ce 0x6a4215805b0d76 0x16e0b682bf035e 0x10ac200812f0aa1))) (q (q (w 0x146204bc2010886 0x3240d640c7834a 0x3e4067412f80ba 0xb2c0de81bb0606) (w 0x1214097805b0402 0x6bc137842b0802 0x5b415f835301f3 0x31c192803b09ee)) (q (w 0x25c0d7403b8002 0x29c09d8224812f 0x8c24c84470872 0xfac0f4838f0012) (w 0xa02098c1e906ae 0xa9413980bf0306 0x83c120830b0696 0x27a09dc13103d2)))) (q (q (q (w 0x27e0d782590856 0xa84062833b08c9 0x145204fc1e9013e 0x4c40e084f70072) (w 0xe628c80010076 0x101c1a283b70791 0x52c05884050896 0xbd4249814d0292)) (q (w 0xb5c10082150662 0xe0419282bf05b2 0x704284809f09ee 0xe409d80c70262) (w 0x14640d080010076 0xee16f822c8073 0x2411c8661027d 0x58c1a483c103ba))) (q (q (w 0x784033855503d6 0x3dc27b816d03ce 0x41f4835506e2 0x67422781af0802) (w 0xec1b0825b0072 0xfa41bf80270b96 0x2204fc0010072 0xbcc214829f033e)) (q (w 0x98421f827f0c5a 0x27e000809f06ee 0x79c1d080670b21 0x2c6137848502da) (w 0xee000803b0071 0xc4c07b835f0161 0x65c07384f68163 0x1abc16540e786a6))))) (q (q (q (q (w 0x85421d83b50cca 0xe740d7842b025e 0x12140b683a10532 0x6f4119413b84de) (w 0x100402d821f0376 0xa6409d816d035e 0x13dc0b6812f0742 0x9bc215848501ce)) (q (w 0x140c04f8313035e 0x2c427b403b8076 0xec130809f06ca 0x412686be8163) (w 0x2c413c835d05ee 0x27e01d8261013e 0x2c40fe800b0255 0xe41f4803b013e))) (q (q (w 0x18241ed85088077 0x9bc24282bf0002 0x80c27b837f0076 0xf6c11f82ca813f) (w 0xafc13784850a12 0x80c27b80b182da 0xee01d8001013e 0x13dc0b680f9057d)) (q (w 0xd4c01d812b013f 0xe41f48001064a 0xe41f482c08077 0x4bc18180ce81cf) (w 0x121410f81bb037a 0x9bc04b842b0802 0xafc1a98197035e 0x46419284f702da)))) (q (q (q (w 0x33e00080e70076 0x121413383db06d1 0x79413780b107a6 0x408384f70a12) (w 0x39c15f80a90076 0xc941a9809f019e 0xeea01dc0e70002 0xa941d6409f8546)) (q (w 0xf04080800902ca 0x198c0a381bb037a 0xd5c1a982010b7a 0x100410a843b03d2) (w 0x41c09440b1835e 0x27c16183bd06d6 0xf0400480230a2a 0x16f433181470376))) (q (q (w 0xf0c10a843b0162 0x13dc0f483570682 0x4ac01d80010072 0x9e1bf8026813f) (w 0xcc00484990141 0xec00081e906ae 0x9fa058c09f0152 0x9a067c26300fe)) (q (w 0x8dc1a7812d017a 0x83c067812304c2 0x3042c7402783d2 0x10641568183046a) (w 0x382067c1e9061e 0x7a40678005000e 0x27c00580b1004e 0xec0d080010072)))))))))) (q (q (q (q (q (w 0xb2a000c03907d2 0xe8c25b402781fe 0x2a407e82e28073 0xf425b403b807a) (w 0x51c0ac80f707aa 0x14540b685bd0596 0x15a04fc3cb09ee 0x144a02bc36d0412)) (q (w 0x5b404f8001004e 0xec052402789ee 0xd428a403b8152 0x13dc013813c806b) (w 0x27e1f583c30002 0x154402c81590071 0xbac0ad81bb02ce 0x144c10a843b0a2a))) (q (q (w 0x3240d54039857e 0x144c01a803880b3 0x41f583c3013e 0x552013c4f7004e) (w 0x17402c40358286 0x5b410f83328073 0xfa4063405980b6 0x52c023405b804e)) (q (w 0xaa40d381ab040e 0x10ac10a843b044e 0xec02d4047835e 0x2a4065806480bb) (w 0xbbc1118511057e 0x144c27b805d0402 0x31a02dc05b0002 0xd40c4405d8076)))) (q (q (q (w 0x114c0d7842b038a 0xe41f74035833a 0x118c00bc319002e 0x5240a585b507ee) (w 0x25c17782010432 0xc940e084f701fe 0x6bc200842b00b6 0x4289805d057e)) (q (w 0x102400b4039818e 0x88c0a4814b0b6a 0x80410c80590d1e 0xe427f871d05de) (w 0x10ac02d83250a26 0xafc00081af0802 0x9c1f4805d018e 0x142408d84d08003))) (q (q (w 0x170431140178a32 0xcb4268402784be 0x9c201cc0af0012 0x13414381c90292) (w 0x8043318665038e 0x1662c1833c809b 0x16e152817f08e9 0x13b202bc18d00ad)) (q (w 0x1afc1eb405d8002 0xcbc06d82b70abe 0x314197406583c6 0x157c0e140978506) (w 0x27e00084ed0a22 0xac0dc803d0059 0x9bc233809f07fe 0x13b4032808b0a32))))) (q (q (w 0xf34262402d8002 0x149425b83a30c5e 0x13b40818519067e 0x11e421d84f70002) (w 0xb428182150926 0xdbc178409f8a2a 0x51c0ac81b9096e 0x2c604585bd0cc6)) (w 0x13b4288823d012d 0x4bc5130002 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1523767),(5,1761313),(6,14429937710),(7,981902929555505267),(10,896319142465953906),(11,9150566931048329568315),(12,132503030833198),(13,8855495625549374685325),(15,11476877451),(17,129208120172658),(18,8855495628299160346738),(19,119859250864263),(20,121510666362994),(21,127005875093550),(22,7932937684455300382752),(24,1080943082922696719),(25,127008760922247),(26,8522940745993075220505),(27,10335952942),(28,684627416702001180),(29,376865),(30,9731956782),(31,9597706286),(32,9597673518),(33,7969961792936845852719),(34,113652235457531251960594505),(35,282267860447734174876485074976),(36,127008291610771),(37,1117016964952383602),(38,7708107967587026703416813001498656),(39,1058472368484212782),(40,66524480462880),(41,1053875302113337370),(43,911160140858074423098671046704),(44,1053944577050140686),(45,1117013116393250930),(46,1523894),(47,87971467509905),(48,132503030603822),(50,7932937721840910884910),(52,119857236893723),(53,10537295919),(57,136354006147224),(59,8080516178031825715357),(61,127004935594030),(67,102815948431406),(69,136901479784494),(70,1117012564825235516),(71,842267148361449518),(72,8855495628299160141870),(74,1058448727105191982),(75,8634112156674745589847),(77,1121523314097201198),(78,30789479956497),(79,9150666026732805799968),(81,940939010611021051510731014170),(85,1441218405171699737),(86,10470162465),(87,10201727009),(88,792356889445708322103229792288),(89,10537345070),(90,1286289),(93,842266599142613106),(102,1085468126920122414),(104,127004935774254),(105,1121499123834781831),(108,100616522227758),(109,127005875298350),(110,8892371074009248358446),(113,69520097640875603253944367),(114,10470228001),(116,8523359635189950996526),(117,8523233532199616725107),(118,102816619380850),(119,1441184319505956881),(120,6899838974626769027118),(121,14698127393),(122,126458266804338),(125,1630361895557357613),(130,132502762119214),(134,102815813951534),(135,129205167022126),(136,517967839459205205),(137,6936868843000473018281953585455155),(138,15975704552955713945614),(139,1053936882281431087),(142,12550643865),(143,4427732050177400725536),(144,1053962721878499375),(145,8670987639222432776239),(146,1085496714423746606),(147,129206173704365),(149,131953877966880),(150,71032952232041246001872943),(152,1117021915707228206),(153,1360149213027319846),(154,1360113478899417102),(155,1360113478899384334),(156,71032915280008501645238386),(162,1612415117415956567),(168,1058466323317743731),(171,6936818029516498550830),(174,131957100593194),(175,132503030800430),(180,517972784979550255),(181,66194370739048437453832234),(183,111829881547431942942285874),(184,32989040082969),(186,100617461899378),(187,74961887160647514367918126),(188,102816485367922),(190,102816619585650),(192,842273195205484590),(194,950359589014364275),(195,126456051392551),(197,136351656149024),(199,30790016876566),(200,127005875413038),(201,12685074613),(202,4427732050177400733728),(204,183628039061574),(205,614089292400828640247793467506),(206,428),(215,432),(227,175929981050912),(230,8338910223695779127410),(231,1085494515131858990),(235,100065759854639),(244,129208120270962),(245,86321998733358),(246,102816619225134),(247,16711286865),(258,544998783004925981),(265,71031328720404924974973062),(266,413),(267,1040432129102463022),(269,71032730817071915744944174),(270,128657490935834),(274,71032915316054891789631602),(276,175925887369248),(277,3221487645),(279,222656742391880),(285,127008760782983),(292,15705333875),(293,824191721117523994),(294,127005002620974),(295,127007620407462),(296,1117010919316668568),(297,15638126793),(298,1117012018828288152),(299,64683139704580399163506713),(303,10335953031),(306,851278747340455983),(308,1053962723422060682),(309,124808731189362),(310,1630361895557636173),(311,420),(314,424),(315,6936818045460759494702),(317,517970588104065111),(318,10537345171),(319,8855495625552529277082),(322,63779392733266),(323,66528171753532),(324,6567554351181762887706),(325,50032745693198),(327,4026925088),(328,14295900304),(330,517972787932512298),(334,12684034080),(339,1085494517078237230),(340,3758489632),(341,103366643572850),(343,70730241085215083955568755),(344,15436898419),(346,1441254145809383456),(349,1017933926604423282),(350,6936818037214422122542),(351,704545),(354,6899902023371278147630),(355,102816619479154),(356,62129588363306),(358,1080943079433035808),(361,10738524206),(362,8670987648018592907310),(365,136903627808882),(366,100617260425262),(368,3481903),(369,9799065646),(371,1441218405171724313),(372,4026990624),(374,62126165450784),(376,828762946549137454),(382,32438747398161),(384,12415631392),(387,66524144861216),(388,940943845724080294948726726754),(390,100953940049995807582715918),(392,1504258906229702670),(395,1040432130646196270),(398,56630687907854),(400,1040433780785995891),(401,8080516174183534911534),(405,8855495625550381531290),(410,12683968544),(411,828762948562378798),(412,1058472919313989746),(415,1657461017750151185),(417,1035928530347778095),(419,10335903790),(420,16107307089),(428,8670811982342277775406),(433,1121520564580032626),(435,1278013),(441,8633918497493259206703),(442,33853944816841031007174696),(443,1085496717980950733),(445,70729060223369592003510319),(446,130307833036989),(450,87971266175022),(451,100065759387671),(452,1035946124077326383),(453,31133049948863736691679246),(454,1058449279075696686),(457,8080637785668333297779),(458,1058448728715903022),(459,8670987630975223283758),(460,102816417931310),(463,1085496717980688557),(465,10268844078),(466,120409073705006),(467,72844680538322124657705006),(468,10335871022),(469,62126433886240),(471,132503232192558),(473,1117016964482875506),(476,126458267320474),(479,8671014676764995158130),(483,8523413693229624614958),(487,1085458779393343534),(488,71031291678273249297186862),(490,96768432914478),(491,10335961134),(492,14698094737),(499,96768164479022),(509,1657386792460615727),(511,127005942538286),(517,8338770595064497520754),(518,8670816494190054449266),(519,120410952908914),(520,10537296017),(522,1017933924859535474),(523,12550561934),(524,8338910223695174844530),(526,3547439),(528,12550668435),(532,129207784136843),(537,828762947488817266),(540,1040455773099180166),(542,100616455323795),(544,950361788238839923),(545,3547457),(548,1441214006319906845),(551,3514703),(552,3449175),(553,3514711),(554,1121525514999529642),(557,3514715),(558,12550668445),(559,1058472370967634059),(565,102816753819818),(573,1666398390298755122),(574,3481969),(575,842273747041992818),(576,6936818044912748806259),(578,3449203),(579,10268844167),(580,6899902032168378056819),(584,842273745229897842),(593,10537353369),(598,36573880323514957748928556),(600,96723215973965194959642656),(608,136351656902713),(617,1053921485226065969),(620,120409141239978),(640,235850613473294),(645,103916399558813),(654,1666398390298886194),(659,995399433578709153),(663,3481959),(664,34155364385307570097881113),(667,120409141239947),(671,128658296430691),(674,120960977617043),(676,3506223),(682,12483526717),(683,1441184870067208224),(684,94018580136070),(687,126458535796883),(691,16644489273),(692,12550627462),(695,11806997156850347401248),(699,14698152083),(702,14698127513),(705,9664077871),(706,102816686727315),(707,14631010397),(708,129206173802669),(711,8855495625552462184620),(713,12282372265),(715,10738704531),(717,102816753819802),(729,129207784038539),(733,3481963),(734,3959816224),(740,131951059410991),(742,136351858401432),(759,1085494518957400233),(760,10537361542),(761,100616656593031),(763,1261601),(769,129207784521867),(781,1040432681274572938),(792,10738606215),(793,120960977551547),(796,129207382007947),(797,127008761258150),(809,10738679823),(810,136353804386393),(822,842273747645841542),(826,1711434386572542012),(832,1040455772226789511),(833,648596970684858415),(836,86321461862534),(838,72846414752957380297097388),(841,222104838873135),(842,102816485294234),(857,101167351988371),(863,14698111110),(869,842273747646120104),(871,1711429987989159965),(876,101167351849095),(877,846779546565165203),(884,14630608971),(897,1040455773099180175),(905,842272098311438490),(911,1058466322579603590),(920,102814606057617),(923,10335953035),(924,6936818045460759527558),(928,116010826260627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2c404b8249078d 0x85421d809f0116 0x13dc28a802d0a06 0xb6095800109da) (w 0x1cda015c2e30055 0x2ac262407f80fe 0x12dc05a83a309a2 0x6bc23e8443067e)) (q (w 0x22e27b851904ea 0x47c22180b10a25 0x22c1e184f7035e 0x145400084ed005a) (w 0x85c015408b8256 0x22c016800109da 0x157c032402b8256 0x22e0208008805b))) (q (q (w 0x2204bc4110d11 0x28405286b3003a 0x104401c409f83aa 0x18c404f80e50112) (w 0x186c07140398152 0x75405282f10866 0x2bc2cb84a300da 0x13b40548039015a)) (q (w 0xae01583eb0002 0xda044c5f103d5 0x1841f380d90d7e 0x1554046802b007a) (w 0xf9c02e80d90112 0x186015803d00c2 0x7240a9837507bd 0x81417f83b1038e)))) (q (q (q (w 0x134415a84b70aae 0x10ec24d84f70a32 0x15540158381042a 0x155404640898afa) (w 0x224063c0b30163 0x8041d882568113 0x32627b8519098a 0x13dc28c82e70989)) (q (w 0x854067c43b0197 0x18603083530112 0x9b408884ad064d 0x71c11e867501f6) (w 0x144429f85130402 0xb428184f70a32 0x85424d843b00ba 0xb613a85bb0a5e))) (q (q (w 0x85401680c7019d 0x13428c402d80c2 0x10ec015838109ee 0xb41a982150936) (w 0x1a4c159822e809b 0x8041f0839b008a 0x9740b483b10b7a 0x14fc28980ff06b6)) (q (w 0x124c27b85190a22 0x16ec29782150936 0x134137848504ea 0x38c052402d805a) (w 0x13603181d8808b 0xf41e780db09d9 0x912030c02b0002 0xe44148824f04a2))))) (q (q (q (q (w 0xd340e885ef06ba 0x30c1d780cd054e 0x4941ff81910882 0x22606d83210056) (w 0xb3c0c8804d0879 0xf1c03283ff0882 0x36c04482490bde 0xac016806100ba)) (q (w 0x1fc2bb8008809b 0x1fc0044061816e 0xc8403080c90092 0x12da032c05d005a) (w 0x19403fc4f705fa 0x25c0584065809a 0xb402e832100ca 0xec016c04d00fe))) (q (q (w 0x1ac0548044809b 0x2ba022c00109da 0x13b202fc0a900be 0x1b4022800101d6) (w 0x134035805f0946 0x18400b4045805a 0x3940568631057e 0x11401684f70152)) (q (w 0x32a00bc02b07d2 0x85421d80710946 0xbc435f8346805b 0xba40a381b9066e) (w 0x5c02e805b051e 0x1312022c02d0aaa 0x134425b80ab07b2 0xa3c0a6851909ee)))) (q (q (q (w 0x85421d8555008a 0x7fc125402d805a 0x11626882b500d2 0x33a026c027012d) (w 0x13425b80ef0166 0x13dc10a843b005a 0x85421d84f7008a 0x3cc016c02d00ba)) (q (w 0x2b41ec80e4808b 0x512022c02d008a 0x49c18983910676 0xc4412d828d0246) (w 0xce41bc8511063a 0x152422782bf0056 0x4c02c82750a5e 0x242f980110186))) (q (q (w 0x5d4052806d005e 0x13403580af0946 0x13b400b80450152 0x46016803b0002) (w 0xd0c09c855500a5 0x294033801d0012 0x2b427b80270142 0x114054803b0022)) (q (w 0x401684ed002e 0x76c000c02b07d2 0xb140c282688023 0x5e000869503f2) (w 0x200ec1730001 0x834000402782f2 0xb608580008057 0x2022c10f0001)))))) (q (q (q (q (q (w 0x20c000404d810a 0x166040800080a7 0x202dc07d0001 0x1bc000405d80ea) (w 0x18603c800080bf 0x2032c1f10001 0x7dc000406983ea 0x1be0f9800080db)) (q (w 0x2038c1f90001 0x21c000407582fa 0x1f6086800080f3 0x203fc17b0001) (w 0x108400040818212 0x2162b480008107 0x2043c2c70001 0xcac00040898176))) (q (q (w 0x2ae1b18000812f 0x2058c2c50001 0x105c00040b389b2 0x31e16a80008177) (w 0x2064c59b0001 0x1b2c00040cb88d6 0x38622f8000819f 0x2071c40b0001)) (q (w 0x1b6c00040e7881a 0x3be20a800081d7 0x2079c3230001 0x9dc00040f98b0a) (w 0x3f6398800081f7 0x207fc7390001 0x1c4c0004101857a 0x41e22e80008207)))) (q (q (q (w 0x2084c11d0001 0xdec000410b86e6 0x43e23f8000821b 0x2088c4810001) (w 0xe540004119871a 0x4761cb80008237 0x208fc3990001 0x18cc000407780ee)) (q (w 0x49628580008247 0x2090c1210001 0xe9c0004127874a 0x3b607680008253) (w 0x2095c4890001 0x1244000412f873e 0x5600a80008273 0x209dc3d10001))) (q (q (w 0x7b4000413d86b2 0x5060e68000827f 0x20a1c3090001 0x5dc000404b8096) (w 0x52634a8000828b 0x20a5c3930001 0x23c00041538a6e 0x5560ab8000811f)) (q (w 0x2006c00d0001 0x3a400041578302 0x246048800081d3 0x20adc21b0001) (w 0x34c00041618cda 0x3c6078800081a7 0x204ac0950001 0x9400041638426))))) (q (q (q (q (w 0x61558000804b 0x56a008c011008d 0x46c08781290562 0x3640d84047808a) (w 0x19410880cb0012 0x14c0798019019e 0x33403b8047009a 0x11ec28c4019808a)) (q (w 0x157c04782dd02ca 0xa4c1f4826f090a 0x11e00c807d04d2 0x3ec0fd83010e81) (w 0x9a402382af000a 0x1472023c01900fa 0x51403881650a7e 0xfa41378485008e))) (q (q (w 0x38c1d940478032 0x1ba026c3e900ea 0x11c0264053866a 0x57200cc019063e) (w 0x31a023c0f7008a 0x2c4063404d8852 0x23a026c2b1009a 0x4f2032c07901a6)) (q (w 0x6142a280a10126 0x46c08c812b0292 0x1de02c8045023a 0x2cc12d80f70529) (w 0x144c0c581fb0296 0xac400680770a22 0x2a42bb82ae80fb 0x1640ab807700fa)))) (q (q (q (w 0x44a03bc00d0562 0x144c11e816f052e 0x121427685110a12 0x134281826f08a2) (w 0x25203bc00d00ee 0x13e027813b0082 0x62c0fd83a902a9 0xd9c02f807700fb)) (q (w 0xfaa03bc03b0316 0x6603b80590032 0x46c020803f02c1 0xf14142403f812a) (w 0x14bc14b827b064e 0x144c13a8141062a 0x144411e8509063e 0x4fc04240418a06))) (q (q (w 0x6428c8041007e 0x6601d8077001a 0x13c158811d08a9 0xee02c8019008a) (w 0x5ac13482930225 0x5c29f815701ee 0x8f428984ed00b2 0x67422985110a06)) (q (w 0x7ec0ca4045801a 0x1141f481550a2a 0x144c02c80190786 0x13a01dc1270076) (w 0x7bc1864045809a 0x1140ce844f0032 0xf4017800d0076 0xd9c0514045814e))))))) (q (q (q (q (q (q (w 0x19c02f8587043a 0x85422d849b008a 0x14241f48047033a 0x17dc01dc0190076) (w 0x1141698084808b 0xf5a01dc03b0152 0x11617481b901f2 0x1a407d807901a5)) (q (w 0xec00c804503f6 0x13607c82f0808b 0xaa40a3808b07a9 0x1940dc806100b6) (w 0x11402d8061009a 0x2ba022c0190076 0x2a401c82d3013e 0x6600c803b008a))) (q (q (w 0x50c26982c90969 0x4c15340398972 0xdf41c8403b839e 0x1360928068808b) (w 0x2b2027c3670119 0x22032c0a9070a 0x6403c8077849a 0x672045c06100b6)) (q (w 0xbc01e83490a02 0x4442c4809504b6 0x3407480c100f2 0x145436784d0807b) (w 0x5c02685870a26 0x2f401e82150936 0x3407480790116 0x6641f340178032)))) (q (q (q (w 0x674147844f028e 0x9f4057834903f6 0xea404781550422 0x26c03d80d10472) (w 0x6400b83eb0186 0x56401c403d80f2 0x9d42dd82150936 0xa3a01bc0370a2a)) (q (w 0x3c40fd803700ca 0x2fc05581010626 0x2441f580f7007a 0x2201bc019002e) (w 0x9340a48089023e 0x5e00b8019006e 0x1dc00b8059008d 0x6400b805b00c2))) (q (q (w 0x7ec02884ec802f 0x3a403c851900d2 0x2a40414037801a 0xfa406e8009006e) (w 0x30405e81050116 0x5c006801901d2 0x93c0228000806f 0xec122808f0462)) (q (w 0x3441a6815f054e 0x4c400680790186 0x5c00c803707d2 0x2403080888003) (w 0x6408f8001049a 0xfa403e4001806e 0xac0328017006e 0x405f80370202))))) (q (q (q (q (w 0x17c2c3821c8003 0x4c4000806700b2 0x6400b803707d2 0xfc12487028003) (w 0x3a403c808b062e 0x6400080db001a 0x6400080db010e 0x9d417081348003)) (q (w 0x35401680c2801b 0x6cc0db80710192 0xeac23c8056802f 0x1a200cc21505da) (w 0x3ac268800900ba 0x6d4062813301ee 0xeac22481b903f6 0x40a015c00105da))) (q (q (w 0x1a0c05340378326 0xbc00640398002 0x8aa006c0a701ee 0x2d4268403b829e) (w 0xee00085150076 0x36002800d0255 0xe4003801f0255 0xec2e4800d0076)) (q (w 0xd9c1d5400d8002 0x3400fc05f0a2a 0x204067400d8002 0x8a40fd806900de) (w 0x6bc22187370b92 0x6cc0dc856e8073 0x45201ec07f00d6 0x97c05385c9005e)))) (q (q (q (w 0x3140188136807f 0x74c2e481b50056 0x107400480390e6e 0x340d78443007a) (w 0x40d7803f0002 0x36000801f001a 0x2b407284870109 0x2a4050802b80be)) (q (w 0x159c176400d801a 0x3f434180ba8063 0x341f54039800e 0x4aa01ec3e9001b) (w 0x2d41b3403f8ab2 0x2d41b382e8808b 0x130400380a70d06 0x401e803f0072))) (q (q (w 0x14640a68306807f 0x412f83e9096e 0xfe01f84ed001a 0x98c31c85890a4d) (w 0x5c004801d02a6 0x2200bc0a10092 0x400b838901c2 0x3fc0358036802f)) (q (w 0xde000800902c2 0x5e01b801702a1 0x13440e584a30989 0x12dc0a6822b013a) (w 0x1464000801704be 0x5e01f800d07d2 0x7ec25b825f02c5 0x13140e582e9013a)))))) (q (q (q (q (q (w 0x146400b804f0946 0xfc006800107d2 0xfa41438518802f 0x54c09181fb05f6) (w 0x48405380090042 0x94c2c9868c8043 0x95417281d90b9a 0x1b6403183e900e6)) (q (w 0x284021829b003a 0x9a4157810b014e 0x484010800304be 0x5c01f800d0002) (w 0x7602085188007 0x144c28486e90515 0x86017800f0472 0x45c061819300d9))) (q (q (w 0xe2407c85cd0bde 0x84003807f0072 0x92400080a7007a 0x3401f80170006) (w 0x3142c18136800f 0x6bc20e82490872 0x2d40274021803a 0xf4053802f0042)) (q (w 0x5c0018001000e 0x8ec00e4007807e 0x29c009800f07d2 0x9240018007000a) (w 0xe006803f002e 0x16402f83e9009d 0x17dc001c00d0006 0x42001c0030056)))) (q (q (q (w 0x8a002c1710412 0x17c2fb40078006 0x3b2007c0e5001b 0x103a008c00300b2) (w 0x6c04c401380b2 0x97c01682650172 0x16cc02a8009012e 0xee4029826b004e)) (q (w 0xb6c00580a1014e 0xa40008515029e 0xc00380f50026 0x4e0058001003e) (w 0x2411b86810185 0x3bc15d8261005a 0x9413f80970156 0x13b200bc00303d2))) (q (q (w 0x14c0b284c50a62 0x2a42818001029e 0x4c28a80590142 0x8c41a883be8037) (w 0x2ac016858f0186 0x7a4012822503d2 0x61c0df818e803b 0xe1c00084c509da)) (q (w 0x140c00d801d003f 0x4e1f580030026 0x13b426281bf05d9 0x6e000800b0a2a) (w 0x660a780190a25 0x145400c8325003d 0x400983c3001e 0x1452009c01b0a06))))) (q (q (q (q (w 0x4c260800f05da 0x6fc00240138002 0x426284ed030e 0xfa400940058006) (w 0xba402281d68027 0x400984c10016 0x2438f86028017 0xd2c31d812d01ae)) (q (w 0x16415d8377046e 0xc0f4804b0002 0xd340cd83be8037 0x6c20c80270186) (w 0xc0f4812f0096 0x146401a84c48037 0x195400784ed000a 0x16009800b0a06))) (q (q (w 0x134410582890a11 0x3b4033805f0b0e 0x1400180750022 0x2e14e80e6800b) (w 0x3e1f48059002d 0x7a404180330011 0x6a008c003004a 0x4e00183eb0046)) (q (w 0xc003800f0039 0x121c04280a0800f 0xf0c1928018801f 0x1e28a8001000e) (w 0x1c00080310a29 0x5e05b800e800f 0x10ec00b820b0961 0x13440028001042a)))) (q (q (q (w 0x661f480050212 0x1cdc0864007800e 0xc0008487010a 0xfec28a401b800a) (w 0x85423c801b0692 0x2a400885130002 0x2b2008c3e9000e 0x44009801b020e)) (q (w 0xb32003c0070152 0xec002810906ce 0x2a400740118002 0x194a007c0050022) (w 0x2b41a4838b00be 0x13b400785110b92 0x400880a9057e 0x5c0024001800e))) (q (q (w 0x600c8000800f 0x1c000800d0159 0x504005831e8003 0x294056806305a2) (w 0x4e400a848701be 0x6e40e880090186 0x16c02c805f00c2 0x21c07681b302ea)) (w 0x14001800100ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h39 h48 h55 h59 h61 h62 h75 h79 h95 h96 h112 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u62 (R u32 Z1504 32) 62),Z3339,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z660 79),(R u39 Z1973 39),Z3833,(R u79 Z660 79)⟩,⟨(R Z1046 u17 17),Z2362,Z4114,(R Z1046 u17 17)⟩,⟨Z1280,Z2859,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1620 32),Z3559,(R u65 Z233 65)⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z2097,Z3880,(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4160,(R u82 Z1107 82)⟩,⟨Z1341,(R (R Z2938 u59 59) u61 61),Z1341,Z1341⟩⟩,⟨⟨(R u79 Z343 79),Z1780,Z3617,(R u79 Z343 79)⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3923,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2655,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1401 32),(R (R Z3017 u114 114) u126 126),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z607,Z1886,Z3765,Z607⟩,⟨(R Z964 u81 81),Z2258,(R (R Z4025 u48 48) u112 112),(R Z964 u81 81)⟩,⟨Z1218,(R (R Z2747 u119 119) u125 125),Z1218,Z1218⟩,⟨(R Z1469 u61 61),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u62 (R u32 Z1515 32) 62),Z3491,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z671,(R (R u39 Z1983 39) u55 55),Z3840,Z671⟩,⟨Z1057,(R (R Z2379 u112 112) u126 126),(R (R Z4124 u48 48) u112 112),Z1057⟩,⟨Z1288,(R (R Z2883 u55 55) u64 64),Z1288,Z1288⟩⟩,⟨⟨Z244,(R (R u32 Z1630 32) u64 64),Z3577,Z244⟩,⟨Z777,Z2106,Z3884,Z777⟩,⟨(R u82 Z1120 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1364 u59 59),(R (R Z2960 u123 123) u125 125),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1800 34),Z3641,(R u1 Z423 1)⟩,⟨Z934,(R Z2191 u59 59),Z3938,Z934⟩,⟨(R u32 Z1184 32),Z2678,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u32 Z1412 32),(R (R Z3093 u59 59) u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨Z628,(R (R Z1901 u97 97) u103 103),Z3789,Z628⟩,⟨(R u18 Z985 18),(R Z2297 u61 61),Z4032,(R u18 Z985 18)⟩,⟨Z1242,(R (R Z2752 u119 119) u125 125),Z1242,Z1242⟩,⟨Z1478,(R u128 (R u127 Z3295 127) 128),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1552 u96 96) u126 126),Z3521,(R u65 Z126 65)⟩,⟨Z709,(R (R Z2059 u103 103) u112 112),Z3854,Z709⟩,⟨Z1065,(R u63 (R u39 Z2399 39) 63),(R (R Z4135 u48 48) u112 112),Z1065⟩,⟨(R u82 Z1316 82),(R Z2908 u119 119),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1735 98),Z3593,(R u39 Z310 39)⟩,⟨(R (R Z799 u15 15) u48 48),(R Z2115 u97 97),Z3901,(R (R Z799 u15 15) u48 48)⟩,⟨Z1141,Z2636,Z1141,Z1141⟩,⟨(R (R Z1388 u75 75) u95 95),(R u62 Z2966 62),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨(R Z455 u75 75),(R u98 Z1827 98),Z3719,(R Z455 u75 75)⟩,⟨Z950,(R (R (R Z2221 u75 75) u111 111) u123 123),(R (R Z3952 u48 48) u112 112),Z950⟩,⟨Z1192,Z2682,Z1192,Z1192⟩,⟨Z1428,Z3113,Z1428,Z1428⟩⟩,⟨⟨(R u79 Z648 79),(R u34 Z1922 34),Z3801,(R u79 Z648 79)⟩,⟨(R u82 Z1007 82),Z2320,Z4046,(R u82 Z1007 82)⟩,⟨(R Z1260 u17 17),(R u62 Z2767 62),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3324,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u63 Z1566 63),Z3540,(R u1 Z212 1)⟩,⟨Z722,Z2080,Z3866,Z722⟩,⟨Z1076,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z4139 u48 48) u112 112),Z1076⟩,⟨(R u82 Z1329 82),Z2932,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1746,Z3613,(R u79 Z331 79)⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z2148 98),Z3913,(R (R Z829 u96 96) u112 112)⟩,⟨(R Z1155 u55 55),(R (R Z2646 u119 119) u123 123),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨Z1394,(R Z2989 u50 50),Z1394,Z1394⟩⟩,⟨⟨Z522,(R u98 Z1839 98),Z3738,Z522⟩,⟨Z960,Z2233,Z4017,Z960⟩,⟨(R u32 Z1202 32),(R (R Z2724 u55 55) u61 61),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1446 u96 96),(R Z3121 u123 123),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u79 Z656 79),(R u98 Z1948 98),Z3826,(R u79 Z656 79)⟩,⟨Z1025,(R (R Z2328 u111 111) u125 125),Z4059,Z1025⟩,⟨Z1268,Z2783,Z1268,Z1268⟩,⟨(R (R Z1499 u95 95) u125 125),Z3331,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 Z1507 62),Z3341,(R u65 Z24 65)⟩,⟨Z663,(R u39 Z1976 39),Z3835,Z663⟩,⟨Z1051,Z2364,(R (R Z4115 u48 48) u112 112),Z1051⟩,⟨(R Z1282 u81 81),Z2872,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1623 32),Z3572,(R u65 Z237 65)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2100,Z3881,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4163,(R u82 Z1109 82)⟩,⟨Z1343,Z2946,Z1343,Z1343⟩⟩,⟨⟨(R Z349 u103 103),Z1792,Z3619,(R Z349 u103 103)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),Z3924,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2656,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1402,Z3071,Z1402,Z1402⟩⟩,⟨⟨Z610,Z1898,Z3774,Z610⟩,⟨(R Z966 u81 81),Z2259,Z4029,(R Z966 u81 81)⟩,⟨(R Z1234 u96 96),(R (R Z2748 u119 119) u125 125),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z1470 u61 61),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨Z88,(R u62 (R u32 Z1516 32) 62),Z3493,Z88⟩,⟨Z701,(R (R u39 Z1984 39) u55 55),Z3841,Z701⟩,⟨Z1058,(R (R Z2381 u112 112) u126 126),Z4127,Z1058⟩,⟨(R u18 Z1290 18),(R (R Z2884 u55 55) u64 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z293,(R (R u32 Z1631 32) u64 64),Z3579,Z293⟩,⟨(R u32 Z789 32),Z2109,Z3885,(R u32 Z789 32)⟩,⟨(R u82 Z1121 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1366 u59 59),(R (R Z2961 u123 123) u125 125),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1801 34),Z3642,(R u65 Z449 65)⟩,⟨Z935,(R Z2195 u59 59),Z3943,Z935⟩,⟨(R u32 Z1187 32),Z2679,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u32 Z1413 32),(R (R Z3094 u59 59) u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u79 Z645 79),Z1905,Z3792,(R u79 Z645 79)⟩,⟨(R u82 Z997 82),(R Z2299 u61 61),Z4040,(R u82 Z997 82)⟩,⟨Z1247,Z2753,Z1247,Z1247⟩,⟨Z1481,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 (R u32 Z1557 32) 63),Z3536,(R u65 Z127 65)⟩,⟨Z713,Z2064,Z3858,Z713⟩,⟨Z1069,Z2488,(R (R Z4136 u48 48) u112 112),Z1069⟩,⟨(R u82 Z1319 82),Z2912,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1736 98),Z3594,(R u39 Z316 39)⟩,⟨(R u79 Z804 79),(R u34 Z2122 34),Z3902,(R u79 Z804 79)⟩,⟨(R Z1151 u55 55),(R (R Z2641 u119 119) u123 123),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R u62 Z2971 62),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z497,(R u98 Z1828 98),Z3722,Z497⟩,⟨Z951,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3956,Z951⟩,⟨(R u32 Z1196 32),Z2700,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1429,(R u128 Z3114 128),Z1429,Z1429⟩⟩,⟨⟨Z650,(R u98 Z1936 98),Z3803,Z650⟩,⟨(R u82 Z1009 82),(R (R Z2323 u111 111) u125 125),Z4048,(R u82 Z1009 82)⟩,⟨Z1262,(R u62 Z2768 62),Z1262,Z1262⟩,⟨(R (R Z1496 u95 95) u125 125),Z3325,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u63 Z1571 63),Z3542,(R u65 Z227 65)⟩,⟨Z723,Z2091,Z3873,Z723⟩,⟨(R u18 Z1077 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4153,(R u18 Z1077 18)⟩,⟨(R u82 Z1331 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z332,(R u39 Z1752 39),Z3614,Z332⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2151 98),Z3914,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1167,Z2647,Z1167,Z1167⟩,⟨(R u32 Z1395 32),Z2994,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z528,Z1852,Z3739,Z528⟩,⟨Z961,Z2252,Z4018,Z961⟩,⟨Z1212,(R (R Z2726 u55 55) u61 61),Z1212,Z1212⟩,⟨Z1447,(R u62 Z3195 62),Z1447,Z1447⟩⟩,⟨⟨(R u79 Z657 79),(R u98 Z1949 98),Z3827,(R u79 Z657 79)⟩,⟨Z1032,Z2329,Z4060,Z1032⟩,⟨Z1273,Z2789,Z1273,Z1273⟩,⟨Z1500,Z3333,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z1510 62),Z3471,(R u65 Z25 65)⟩,⟨Z664,(R (R u39 Z1979 39) u55 55),Z3837,Z664⟩,⟨Z1052,(R (R Z2376 u112 112) u126 126),Z4119,Z1052⟩,⟨(R Z1285 u81 81),(R (R Z2880 u55 55) u64 64),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u32 Z1628 32) u64 64),Z3574,(R u65 Z238 65)⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),Z2102,Z3882,(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2594,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1355,Z2958,Z1355,Z1355⟩⟩,⟨⟨Z353,(R (R Z1794 u97 97) u103 103),Z3620,Z353⟩,⟨Z917,(R u98 Z2161 98),(R (R Z3931 u48 48) u112 112),Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2670 u50 50),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1404,Z3085,Z1404,Z1404⟩⟩,⟨⟨(R Z612 u75 75),(R (R Z1899 u97 97) u103 103),Z3786,(R Z612 u75 75)⟩,⟨(R Z967 u81 81),(R Z2275 u112 112),Z4030,(R Z967 u81 81)⟩,⟨Z1235,(R (R Z2750 u119 119) u125 125),Z1235,Z1235⟩,⟨(R Z1471 u61 61),(R u63 Z3246 63),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1532,Z3495,(R u1 Z103 1)⟩,⟨Z704,Z2011,Z3848,Z704⟩,⟨Z1063,(R u63 Z2394 63),Z4129,Z1063⟩,⟨(R u18 Z1299 18),(R u128 Z2900 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z296 u66 66),(R (R u32 Z1632 32) u64 64),Z3589,(R Z296 u66 66)⟩,⟨(R u32 Z791 32),(R Z2112 u97 97),Z3886,(R u32 Z791 32)⟩,⟨Z1129,(R (R Z2620 u55 55) u59 59),Z1129,Z1129⟩,⟨(R Z1367 u59 59),(R (R Z2964 u123 123) u125 125),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1811 34),Z3683,(R u65 Z450 65)⟩,⟨Z948,(R Z2196 u59 59),Z3945,Z948⟩,⟨(R u32 Z1190 32),Z2680,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1423,(R (R Z3096 u59 59) u64 64),Z1423,Z1423⟩⟩,⟨⟨(R u79 Z646 79),(R u34 Z1910 34),Z3795,(R u79 Z646 79)⟩,⟨(R u82 Z998 82),(R Z2300 u61 61),(R (R Z4041 u48 48) u112 112),(R u82 Z998 82)⟩,⟨Z1248,(R u62 Z2755 62),Z1248,Z1248⟩,⟨Z1490,Z3317,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 (R u32 Z1560 32) 63),Z3538,(R u65 Z130 65)⟩,⟨Z718,Z2067,Z3860,Z718⟩,⟨(R Z1070 u81 81),Z2499,(R (R Z4137 u48 48) u112 112),(R Z1070 u81 81)⟩,⟨(R u82 Z1323 82),Z2921,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1739 98),Z3595,(R u79 Z328 79)⟩,⟨(R u79 Z805 79),(R u34 Z2134 34),Z3908,(R u79 Z805 79)⟩,⟨(R Z1153 u55 55),(R (R Z2642 u119 119) u123 123),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R u62 Z2972 62),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1836 98),Z3733,(R Z509 u66 66)⟩,⟨Z952,Z2223,Z3957,Z952⟩,⟨(R u32 Z1197 32),(R (R Z2721 u55 55) u61 61),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1430,(R u128 Z3115 128),Z1430,Z1430⟩⟩,⟨⟨Z652,(R u98 Z1937 98),Z3806,Z652⟩,⟨(R u82 Z1011 82),(R (R Z2325 u111 111) u125 125),Z4055,(R u82 Z1011 82)⟩,⟨Z1265,(R Z2776 u50 50),Z1265,Z1265⟩,⟨(R (R Z1497 u95 95) u125 125),Z3327,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u32 Z1617 32),Z3543,(R u65 Z231 65)⟩,⟨(R u79 Z752 79),Z2093,Z3874,(R u79 Z752 79)⟩,⟨(R u18 Z1094 18),Z2525,Z4154,(R u18 Z1094 18)⟩,⟨(R u82 Z1332 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z334 79),(R u39 Z1763 39),Z3615,(R u79 Z334 79)⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3916,(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),Z2652,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u32 Z1399 32),Z2995,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z532,(R u39 Z1855 39),Z3756,Z532⟩,⟨Z962,Z2253,Z4023,Z962⟩,⟨Z1214,Z2733,Z1214,Z1214⟩,⟨Z1455,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1455,Z1455⟩⟩,⟨⟨(R u79 Z658 79),(R u98 Z1950 98),Z3829,(R u79 Z658 79)⟩,⟨Z1037,(R u62 Z2339 62),Z4062,Z1037⟩,⟨Z1274,(R (R Z2804 u114 114) u126 126),Z1274,Z1274⟩,⟨(R u32 Z1501 32),Z3335,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 (R u32 Z1513 32) 62),Z3488,(R u65 Z28 65)⟩,⟨Z669,(R (R u39 Z1982 39) u55 55),Z3839,Z669⟩,⟨Z1053,(R (R Z2378 u112 112) u126 126),Z4122,Z1053⟩,⟨(R Z1286 u81 81),(R (R Z2881 u55 55) u64 64),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u32 Z1629 32) u64 64),Z3575,(R u65 Z239 65)⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z2103,Z3883,(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1363 u59 59),(R (R Z2959 u123 123) u125 125),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1795 u97 97) u103 103),Z3639,(R u1 Z420 1)⟩,⟨Z922,Z2185,Z3935,Z922⟩,⟨Z1182,(R Z2671 u50 50),Z1182,Z1182⟩,⟨(R u32 Z1407 32),(R (R Z3092 u59 59) u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨Z618,(R (R Z1900 u97 97) u103 103),Z3787,Z618⟩,⟨(R u18 Z981 18),Z2276,Z4031,(R u18 Z981 18)⟩,⟨Z1236,(R Z2751 u125 125),Z1236,Z1236⟩,⟨(R Z1473 u61 61),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1534,Z3496,(R u65 Z115 65)⟩,⟨Z707,(R u39 Z2021 39),Z3849,Z707⟩,⟨Z1064,(R u63 (R u39 Z2396 39) 63),Z4131,Z1064⟩,⟨(R u18 Z1303 18),(R u128 Z2903 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z300,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3591,Z300⟩,⟨(R u32 Z794 32),(R Z2114 u97 97),Z3900,(R u32 Z794 32)⟩,⟨Z1130,Z2624,Z1130,Z1130⟩,⟨Z1369,Z2965,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1826 98),Z3686,(R u65 Z452 65)⟩,⟨Z949,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3951,Z949⟩,⟨(R u32 Z1191 32),Z2681,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1424,(R u128 Z3109 128),Z1424,Z1424⟩⟩,⟨⟨(R u79 Z647 79),(R u34 Z1916 34),Z3800,(R u79 Z647 79)⟩,⟨(R u82 Z1000 82),(R Z2302 u61 61),Z4045,(R u82 Z1000 82)⟩,⟨(R Z1259 u17 17),(R u62 Z2762 62),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z1494 u95 95),Z3318,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u63 (R u32 Z1562 32) 63),Z3539,(R u1 Z211 1)⟩,⟨Z721,Z2076,Z3861,Z721⟩,⟨(R Z1072 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4138 u48 48) u112 112),(R Z1072 u81 81)⟩,⟨(R u82 Z1325 82),Z2922,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z329,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3596,Z329⟩,⟨(R u79 Z808 79),(R u98 Z2145 98),(R (R Z3909 u48 48) u112 112),(R u79 Z808 79)⟩,⟨(R Z1154 u55 55),(R (R Z2645 u119 119) u123 123),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R u62 Z2978 62),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R Z511 u66 66),(R u98 Z1837 98),Z3735,(R Z511 u66 66)⟩,⟨Z953,Z2231,Z3959,Z953⟩,⟨(R u32 Z1200 32),(R (R Z2722 u55 55) u61 61),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z1441 u96 96),(R u128 Z3116 128),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z654,(R u98 Z1938 98),Z3813,Z654⟩,⟨Z1023,(R (R Z2326 u111 111) u125 125),(R (R Z4056 u48 48) u112 112),Z1023⟩,⟨Z1267,Z2782,Z1267,Z1267⟩,⟨(R Z1498 u125 125),Z3328,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u32 Z1618 32),Z3553,(R u65 Z232 65)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),Z2096,Z3875,(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,⟨(R u82 Z1103 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4156,(R u82 Z1103 82)⟩,⟨Z1337,(R (R Z2935 u59 59) u61 61),Z1337,Z1337⟩⟩,⟨⟨(R u79 Z340 79),(R Z1770 u33 33),Z3616,(R u79 Z340 79)⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3922,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2653,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1400 32),(R (R Z3016 u114 114) u126 126),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z604,(R u39 Z1866 39),Z3763,Z604⟩,⟨Z963,Z2257,Z4024,Z963⟩,⟨Z1215,Z2745,Z1215,Z1215⟩,⟨Z1464,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1464,Z1464⟩⟩,⟨⟨(R u79 Z659 79),(R u39 Z1969 39),Z3830,(R u79 Z659 79)⟩,⟨Z1038,(R u62 Z2349 62),Z4063,Z1038⟩,⟨Z1277,(R (R Z2805 u114 114) u126 126),Z1277,Z1277⟩,⟨(R u32 Z1503 32),Z3337,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
