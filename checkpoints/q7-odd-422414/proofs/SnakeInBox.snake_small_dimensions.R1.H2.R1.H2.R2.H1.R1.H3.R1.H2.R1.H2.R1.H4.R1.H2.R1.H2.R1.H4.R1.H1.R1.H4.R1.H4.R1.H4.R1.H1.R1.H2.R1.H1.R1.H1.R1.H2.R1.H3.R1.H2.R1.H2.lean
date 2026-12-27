import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241680498) (lf 155655) (lf 155655)) (lf 32438747504683) (lf 132505178579089) (lf 136905641320661)) (node (node (lf 87420906365063) (lf 15369764960) (lf 87420906365063) (lf 87420906365063)) (lf 797232803100295312) (lf 16711950551) (lf 3359031)) (node (lf 7896026205551422750854) (lf 1414163272303001642) (lf 778271) (lf 3391851)) (node (lf 253977) (lf 14027399367) (lf 130307900334283) (lf 102264782405656))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 63227757748243) (lf 208914994790460)) (node (node (lf 936845489248256136) (lf 128658296356966) (lf 936845489248256136) (lf 936845489248256136)) (lf 133603213615283) (lf 1794139) (lf 3473729)) (node (lf 50029859659787) (lf 4094124061) (lf 860261) (lf 3424627)) (node (lf 1400995) (lf 58829979607051) (lf 132507057873101) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 981902380739747986) (lf 3547567)) (node (lf 14161436819) (lf 12148170901) (lf 120410617757850) (lf 3162451)) (node (lf 120407194820755) (lf 21475328048) (lf 127558852821190) (lf 3359103)) (node (lf 56628540153895) (lf 14027432139) (lf 132506990739664) (lf 100066161770526))) (node (node (node (lf 95117487743115) (lf 14362124374) (lf 95117487743115) (lf 95117487743115)) (lf 3288719405) (lf 16443416725) (lf 3162407)) (node (lf 47832447049751) (lf 12282290327) (lf 121510733389981) (lf 3408225)) (node (lf 8117414155484147122316) (lf 6912811079) (lf 132506789404873) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 1504253957957566478) (lf 134706483716275) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 11677491246) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 132506252353681) (lf 1117027413064843444)) (node (node (lf 783705509597364358) (lf 133055940280416) (lf 783705509597364358) (lf 783705509597364358)) (lf 1466419) (lf 16711868569) (lf 3506487)) (node (lf 10268893321) (lf 12550824107) (lf 15101305041) (lf 3539307)) (node (lf 1946361873) (lf 1712329) (lf 129758144512170) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 12214640694) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 102158438020455122562727954) (lf 3162371)) (node (node (lf 3422740499) (lf 131957099724906) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 12765570287955625001034) (lf 3227973)) (node (lf 85231410240267290920763402) (lf 103916399665309) (lf 1908965) (lf 3408249)) (node (lf 10773348927599370633250) (lf 129206375243915) (lf 1080994218402152620) (lf 119857237147676))) (node (node (node (lf 9597722763) (lf 133053390143546) (lf 9597722763) (lf 9597722763)) (lf 1433647) (lf 6241820755) (lf 3277079)) (node (lf 99516339658901) (lf 12685058197) (lf 6510321755) (lf 3359063)) (node (lf 120409073868939) (lf 811075) (lf 127008761233574) (lf 3473791)) (node (lf 56628540137479) (lf 14832771277) (lf 132506722107568) (lf 119857371365406))) (node (node (node (lf 918828891648401546) (lf 131955757547606) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703087) (lf 1540282755446358038) (lf 3309867)) (node (lf 87421443301523) (lf 101717107875993) (lf 1008927827197329564) (lf 3228003)) (node (lf 2080595983) (lf 6912794631) (lf 136905372803273) (lf 15369109520)) (node (lf 7046832169) (lf 6510223437) (lf 134156727763122) (lf 14362632278)))) (node (node (node (node (lf 89070240874630) (lf 11677769774) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 1080987069898653840) (lf 25233924212)) (node (node (lf 114908697059469) (lf 15704342629) (lf 114908697059469) (lf 114908697059469)) (lf 32439284424723) (lf 16711950537) (lf 3440955)) (node (lf 828746454143238280) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 204817) (lf 1646729) (lf 129207784521898) (lf 128653061865496))) (node (node (node (lf 84122371432583) (lf 131953610063926) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 133605361361107) (lf 3260675)) (node (node (lf 10403094675) (lf 136355683172466) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 121510733439179) (lf 3162439)) (node (lf 87421711769739) (lf 1532087) (lf 57731273482279) (lf 3506553)) (node (lf 1876137) (lf 128656552321162) (lf 62129722695761) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 15033172035) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 14832804051) (lf 3490079)) (node (lf 30238247673875) (lf 30239992635415) (lf 6510321749) (lf 3490135)) (node (lf 8043618172539877081226) (lf 1745097) (lf 62129454243881) (lf 85771570872336)) (node (lf 127005338443943) (lf 14832738445) (lf 64329148555315) (lf 126454441230366))) (node (node (node (lf 3154255887) (lf 14630559834) (lf 3154255887) (lf 3154255887)) (lf 7583703057) (lf 14430134423) (lf 3457327)) (node (lf 100615985504407) (lf 136901614182553) (lf 6510338139) (lf 3424615)) (node (lf 10671579287) (lf 118210990497927) (lf 9150634525732254580904) (lf 133050571571216)) (node (lf 15637749927) (lf 7584096337) (lf 8121131123) (lf 15033720928)))) (node (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 129204227498123) (lf 63227757764691) (lf 7852630109)) (node (node (lf 792713258540826760) (lf 16241279077) (lf 792713258540826760) (lf 792713258540826760)) (lf 92487031301390908245950482) (lf 1117015867253227720) (lf 3350935)) (node (lf 50031738724379) (lf 4094124061) (lf 1053968771944571042) (lf 3506545)) (node (lf 352291) (lf 7181279307) (lf 7315742765) (lf 86871887822876))) (node (node (node (lf 900812294652502150) (lf 117660227125306) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 120410953375891) (lf 3350935)) (node (lf 12013723795) (lf 7852171315) (lf 990912328639266970) (lf 3440975)) (node (lf 102814874558603) (lf 1499295) (lf 1612345848116068390) (lf 3375485)) (node (lf 1026919682631073954) (lf 6241755211) (lf 1657386792527921200) (lf 136349911810076))) (node (node (node (lf 13624369291) (lf 16241279043) (lf 13624369291) (lf 13624369291)) (lf 11879702699) (lf 2007253) (lf 3227941)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 123709890978005) (lf 3473755)) (node (lf 846763051944411276) (lf 1876181) (lf 66528037642281) (lf 95667175669776)) (node (lf 127005338427527) (lf 5436432399) (lf 1666395641519816754) (lf 136350046027806))) (node (node (node (lf 3154239495) (lf 131956025983066) (lf 3154239495) (lf 3154239495)) (lf 132503030849705) (lf 15101255893) (lf 3162419)) (node (lf 118209782161559) (lf 33539064487979) (lf 778331) (lf 3211625)) (node (lf 2080612369) (lf 126457260597382) (lf 1630362445917470794) (lf 10200834072)) (node (lf 15637881001) (lf 62128917192721) (lf 7852679221) (lf 15704809578))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981347) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026571307) (lf 132506252353737) (lf 136905641320629)) (node (node (lf 96216999387271) (lf 126458870415456) (lf 96216999387271) (lf 96216999387271)) (lf 1080961229026328744) (lf 15101255833) (lf 3408183)) (node (lf 1253401) (lf 1414163272303001626) (lf 1843297) (lf 3441003)) (node (lf 6509813785) (lf 1646791) (lf 130307900334251) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 6862972516324592599178) (lf 63228026183699) (lf 208914994659388)) (node (node (lf 936845489248239752) (lf 131956831289446) (lf 936845489248239752) (lf 936845489248239752)) (lf 133602810945683) (lf 51133398278219) (lf 3522881)) (node (lf 50031738740763) (lf 499765) (lf 893029) (lf 3342709)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 132507057873069) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 1089988771796639890) (lf 3383707)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 1810525) (lf 3277139)) (node (lf 102815008776331) (lf 581699) (lf 127558852821158) (lf 3383707)) (node (lf 30239724199943) (lf 14832738507) (lf 132506990739632) (lf 102265185058846))) (node (node (node (lf 95118293082253) (lf 15369683030) (lf 95118293082253) (lf 95118293082253)) (lf 3288719401) (lf 1761367) (lf 3211559)) (node (lf 47832446984199) (lf 828762948696850582) (lf 123709890928797) (lf 3490145)) (node (lf 990895282651824268) (lf 56630687899719) (lf 132506789404841) (lf 119856431841296)) (node (lf 1384489) (lf 1504253957957533710) (lf 133605898215603) (lf 12482723875)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (lf 58827026554891) (lf 1080987069898653896) (lf 2039929)) (node (node (lf 783713206178758790) (lf 136354475212896) (lf 783713206178758790) (lf 783713206178758790)) (lf 32439284441139) (lf 16711950549) (lf 3522871)) (node (lf 12416393367) (lf 12550824091) (lf 15101296848) (lf 3244397)) (node (lf 237593) (lf 15638077641) (lf 1062978719843958954) (lf 10201374744))) (node (node (node (lf 13355901063) (lf 15369420854) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 120410953392339) (lf 3187075)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3260741)) (node (lf 85232590831888008332066826) (lf 103916399599773) (lf 1941733) (lf 3424633)) (node (lf 1417379) (lf 129207314768011) (lf 1067481769849749676) (lf 123155772080156))) (node (node (node (lf 10403029131) (lf 136351925076026) (lf 10403029131) (lf 10403029131)) (lf 26941189349415) (lf 7852433491) (lf 3162395)) (node (lf 117108525703317) (lf 16443220149) (lf 6241869909) (lf 3408215)) (node (lf 8043618172539944263826) (lf 630857) (lf 1908841) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 1085497268139327664) (lf 123155906297886))) (node (node (node (lf 918828892453707914) (lf 133055269191766) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 1540282755446259734) (lf 3359023)) (node (lf 100615582834835) (lf 136901614297257) (lf 1008927827197264028) (lf 3309923)) (node (lf 2080563215) (lf 56630687883271) (lf 136905372803241) (lf 126453501706256)) (node (lf 11879653543) (lf 7583965261) (lf 1099011914909499570) (lf 14630469667)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 1080987069898621072) (lf 25233924200)) (node (node (lf 97316511015049) (lf 15705350250) (lf 97316511015049) (lf 97316511015049)) (lf 63225878470707) (lf 15101141145) (lf 3473723)) (node (lf 1269787) (lf 1548349) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 794649) (lf 15638012041) (lf 1941613) (lf 131951596797976))) (node (node (node (lf 92918464454791) (lf 133053121708086) (lf 92918464454791) (lf 92918464454791)) (lf 11879686315) (lf 120410819158163) (lf 3285391)) (node (lf 12013707411) (lf 8929061901273685835922) (lf 121510733439131) (lf 3293515)) (node (lf 120407194837147) (lf 1532079) (lf 57731273252903) (lf 3539321)) (node (lf 1482925) (lf 128657491845258) (lf 62129722695729) (lf 128653330300956))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 16443416787) (lf 3522847)) (node (lf 47830433718291) (lf 170427993702438) (lf 6510321741) (lf 3359067)) (node (lf 1286173) (lf 1876169) (lf 66527500755017) (lf 86871082516496)) (node (lf 127005875314855) (lf 15906480269) (lf 64329148424243) (lf 128653464518686))) (node (node (node (lf 2080497675) (lf 15369715802) (lf 2080497675) (lf 2080497675)) (lf 91882494582086001678942224) (lf 14430036119) (lf 3506479)) (node (lf 118208171548823) (lf 833265998702641304) (lf 6510338135) (lf 3457383)) (node (lf 10671546511) (lf 127007083520135) (lf 9150666052578913616040) (lf 136349106503696)) (node (lf 12416589993) (lf 6510223377) (lf 66528306159701) (lf 15435874339)))) (node (node (node (node (lf 4764917767) (lf 133052584837166) (lf 4764917767) (lf 4764917767)) (lf 102816082649227) (lf 63228026200147) (lf 7852630077)) (node (node (lf 936828446616682632) (lf 16242221170) (lf 936828446616682632) (lf 936828446616682632)) (lf 92487031319405306755432466) (lf 1008923978503880856) (lf 3375425)) (node (lf 32437673615379) (lf 499771) (lf 1089997568963535010) (lf 3539313)) (node (lf 417827) (lf 7181393995) (lf 7584194637) (lf 10469269532))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 133605092909203) (lf 3449251)) (node (lf 14161207443) (lf 7852236853) (lf 120960977617050) (lf 3457359)) (node (lf 120407060603019) (lf 1433759) (lf 1612345298024710182) (lf 3391869)) (node (lf 1368103) (lf 6241787981) (lf 1657386792527724592) (lf 10603487262))) (node (node (node (lf 13624500363) (lf 16643981379) (lf 13624500363) (lf 13624500363)) (lf 11745452199) (lf 1745045) (lf 3260709)) (node (lf 47830836371475) (lf 12416639155) (lf 123709890977997) (lf 3490139)) (node (lf 990878240020267148) (lf 125358554317000) (lf 108807456308923179341512744) (lf 100065222246416)) (node (lf 127005875298439) (lf 5033746447) (lf 1666395641519685682) (lf 11677319203))) (node (node (node (lf 3154370575) (lf 133055537627226) (lf 3154370575) (lf 3154370575)) (lf 132503030849681) (lf 16711868629) (lf 3277107)) (node (lf 118208171532435) (lf 33539064487963) (lf 6376087583) (lf 3309929)) (node (lf 253981) (lf 1646665) (lf 1630362445917470762) (lf 10939990040)) (node (lf 15637749897) (lf 101553901350691461164236816) (lf 8121131093) (lf 16107044899))))) (node (node (node (node (node (lf 1138823) (lf 100067235512366) (lf 1138823) (lf 1138823)) (lf 58827831877675) (lf 123709085524113) (lf 134706483601589)) (node (node (lf 96217938927759) (lf 128657893703776) (lf 96217938927759) (lf 96217938927759)) (lf 1080961229026328720) (lf 16711868617) (lf 3424567)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 6510321745) (lf 3457387)) (node (lf 253969) (lf 15638012103) (lf 130307900137643) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 119858981978166) (lf 11208351879) (lf 11208351879)) (lf 8633913991695816810658) (lf 102157552558725185994768402) (lf 208914457788476)) (node (node (lf 1204243) (lf 133056342933606) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 51133398278171) (lf 3547567)) (node (lf 50031738707987) (lf 499757) (lf 958565) (lf 3252619)) (node (lf 1859747) (lf 129207314784459) (lf 130307900154029) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 128655343566906) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 1089990970819895442) (lf 3162391)) (node (lf 86321931657363) (lf 12685090997) (lf 53332555817045) (lf 3293523)) (node (lf 120407194820747) (lf 614467) (lf 1044962122311188646) (lf 3408255)) (node (lf 56628540203047) (lf 15906480331) (lf 1085497268139327664) (lf 10603749406))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688745) (lf 47834326425623) (lf 3309863)) (node (lf 84022336846697872777953286) (lf 101717107974297) (lf 123709890863261) (lf 3514795)) (node (lf 1302559) (lf 6912925767) (lf 136904835915977) (lf 123154966773776)) (node (lf 3288670247) (lf 1504253957554880526) (lf 134156727894226) (lf 12483584058)))) (node (node (node (node (lf 1335435) (lf 119858445107246) (lf 1335435) (lf 1335435)) (lf 58827831861259) (lf 1008921229187940496) (lf 206716307144808)) (node (node (lf 3288473615) (lf 15435874405) (lf 3288473615) (lf 3288473615)) (lf 63225610018867) (lf 15101239449) (lf 3359035)) (node (lf 10268876937) (lf 12550758555) (lf 1859683) (lf 3309933)) (node (lf 237585) (lf 14027399305) (lf 129758144315562) (lf 15369175064))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 133605092925651) (lf 3195139)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 8929061901273753084066) (lf 12765570287955624935450) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 103916332548268) (lf 2007269) (lf 3449251)) (node (lf 1417385) (lf 128657491853515) (lf 1080994217999302828) (lf 10469810204))) (node (node (node (lf 11476770955) (lf 14362001475) (lf 11476770955) (lf 11476770955)) (lf 25841409253391) (lf 7852499029) (lf 3244315)) (node (lf 954862087250813074) (lf 16443154581) (lf 6241869901) (lf 3424599)) (node (lf 8043618172539944263818) (lf 11953940565911115726914) (lf 66528037642343) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 1990771) (lf 10604027934))) (node (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 7583703085) (lf 12617996332616565440534) (lf 3408175)) (node (lf 118207768879251) (lf 136901614297241) (lf 995415378645057692) (lf 3342691)) (node (lf 17044242358287) (lf 98531217821732469624815622) (lf 132506789159081) (lf 128652524994576)) (node (lf 12416524455) (lf 6510223433) (lf 133605831098546) (lf 14631067738)))) (node (node (node (node (lf 1543626759) (lf 126455514972206) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 1728595) (lf 16712114409)) (node (node (lf 114908697059465) (lf 16107044965) (lf 114908697059465) (lf 114908697059465)) (lf 63225610002451) (lf 16711950489) (lf 3506491)) (node (lf 32437673631771) (lf 4094124085) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 794641) (lf 1663051) (lf 7584194667) (lf 133051108442136))) (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 133604958691475) (lf 3293443)) (node (lf 14161191059) (lf 1482805) (lf 120410684874907) (lf 3342667)) (node (lf 102814874558611) (lf 1532063) (lf 1612345848116297798) (lf 3187075)) (node (lf 1876141) (lf 1679437) (lf 62129454063665) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 15704342595) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 14295916693) (lf 3178789)) (node (lf 30238650343447) (lf 170427993702422) (lf 53332555702301) (lf 3391835)) (node (lf 86322065875085) (lf 1745101) (lf 66527500754985) (lf 9663963152)) (node (lf 127004935774343) (lf 8707854109071898132620) (lf 63228563054643) (lf 131951999451166))) (node (node (node (lf 3154239499) (lf 126458467762266) (lf 3154239499) (lf 3154239499)) (lf 97318524526737) (lf 118211661586583) (lf 3522863)) (node (lf 100615582834823) (lf 1116994424628740264) (lf 794719) (lf 3506535)) (node (lf 87421510402190) (lf 127008023044231) (lf 1925227) (lf 85772107743256)) (node (lf 11879653513) (lf 7583965201) (lf 66528306159669) (lf 15436374118)))) (node (node (node (node (lf 9597689991) (lf 136351119769646) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 63228026216531) (lf 7852499005)) (node (node (lf 7674638247921714299016) (lf 16643981413) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617462112403) (lf 1117010369560772760) (lf 3408193)) (node (lf 50029859659795) (lf 4094124085) (lf 1089999767986790562) (lf 3359091)) (node (lf 811043) (lf 6107521035) (lf 7584194605) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 123157785346106) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 133605361344659) (lf 3482023)) (node (lf 12013756563) (lf 12416622771) (lf 120960977551514) (lf 3490127)) (node (lf 120409073885339) (lf 102266796621982) (lf 128108608643271) (lf 3416479)) (node (lf 30239724216359) (lf 7315529805) (lf 1657386792259289136) (lf 10940039198))) (node (node (node (lf 7453250302387237781643) (lf 119861129461846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 792729753094504590) (lf 16443482325) (lf 3309861)) (node (lf 47832446984211) (lf 12282388647) (lf 123709890977949) (lf 3318163)) (node (lf 990895282651873428) (lf 1630279) (lf 108807751456828358694338600) (lf 102264245534736)) (node (lf 6715398561535624495238) (lf 6375923727) (lf 1666395090623021106) (lf 11678277678))) (node (node (node (lf 87420906365067) (lf 136354072559706) (lf 87420906365067) (lf 87420906365067)) (lf 132503030833297) (lf 14430150809) (lf 3309875)) (node (lf 118208171532423) (lf 33539064422427) (lf 778327) (lf 3342697)) (node (lf 6509813789) (lf 7047028807) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 8121131061) (lf 16107462768))))) (node (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (lf 32438747488267) (lf 132505178546321) (lf 1103514964915290292)) (node (node (lf 96217938911367) (lf 131956428636256) (lf 96217938911367) (lf 96217938911367)) (lf 1080961229026295952) (lf 14430052505) (lf 3473719)) (node (lf 10268893333) (lf 1414162721943142426) (lf 1585320401457348688) (lf 3506539)) (node (lf 794655) (lf 13490512009) (lf 129758144512202) (lf 119856968712216))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 102158438002440724053245970) (lf 3129438)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 50033349713947) (lf 3178821)) (node (lf 50031738707979) (lf 499741) (lf 1876195) (lf 3375481)) (node (lf 434217) (lf 120410282221707) (lf 132507057627309) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 131953878499386) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 1744981) (lf 3211543)) (node (lf 117108525670547) (lf 16443187381) (lf 53332555817037) (lf 3342675)) (node (lf 120409073901723) (lf 680003) (lf 127558852591782) (lf 3441023)) (node (lf 56628003266567) (lf 13758980237) (lf 132506990543024) (lf 117658348077086))) (node (node (node (lf 112711552966797) (lf 128657222615126) (lf 112711552966797) (lf 112711552966797)) (lf 3288719377) (lf 1540282755446358086) (lf 3244331)) (node (lf 84023517438318590189256710) (lf 136901614297269) (lf 1008927827197329612) (lf 3162467)) (node (lf 2080595991) (lf 5839052807) (lf 136904835915945) (lf 9664503824)) (node (lf 7046766631) (lf 1712209) (lf 134156727894194) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 123156980039726) (lf 1335443) (lf 1335443)) (lf 90067113590792198824411146) (lf 1080978823225868432) (lf 206716307144808)) (node (node (lf 79724190736521) (lf 15436914790) (lf 79724190736521) (lf 79724190736521)) (lf 63225878454323) (lf 16711852185) (lf 3391803)) (node (lf 12416393365) (lf 102816351084699) (lf 63229100089443) (lf 3285391)) (node (lf 794653) (lf 1908937) (lf 1062978719843958954) (lf 126454038577176))) (node (node (node (lf 7305658333200028598407) (lf 128655075131446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 118211795902611) (lf 3227907)) (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 8929043885775664726162) (lf 12765570287405265141786) (lf 3342661)) (node (lf 87421711769747) (lf 103915929829532) (lf 1892455) (lf 3473785)) (node (lf 1482921) (lf 119860459298954) (lf 1974385) (lf 15369207836))) (node (node (node (lf 13624254603) (lf 14630469699) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 1745107) (lf 3277083)) (node (lf 1237015) (lf 1499191) (lf 6241869853) (lf 3473751)) (node (lf 8043618171440365453450) (lf 1679561) (lf 62129454243913) (lf 83572547584016)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 64329148555347) (lf 15369224222))) (node (node (node (lf 2080514063) (lf 123159932829786) (lf 2080514063) (lf 2080514063)) (lf 7583703081) (lf 14430134471) (lf 3440943)) (node (lf 87421443301511) (lf 136901614280857) (lf 1008927826794610844) (lf 3359079)) (node (lf 10551960965571011592206) (lf 127008023060679) (lf 8855486620552901755048) (lf 131951059927056)) (node (lf 11342766217) (lf 7583965257) (lf 2007157) (lf 15033172003)))) (node (node (node (node (lf 2617368583) (lf 128654538260526) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 114910844559501) (lf 16108003440) (lf 114910844559501) (lf 114910844559501)) (lf 63225878437907) (lf 16711753881) (lf 3522875)) (node (lf 50029859676187) (lf 4094124077) (lf 133606435250403) (lf 3482023)) (node (lf 319523) (lf 6107537483) (lf 7315742797) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 133605361377491) (lf 3326211)) (node (lf 10403111059) (lf 4094074931) (lf 120960977617098) (lf 3359055)) (node (lf 120407060603027) (lf 1499311) (lf 1612345848116297766) (lf 3219847)) (node (lf 1876149) (lf 5436448843) (lf 1657386792527921232) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 16107044931) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 1810645) (lf 3195173)) (node (lf 47830836387863) (lf 170427993604118) (lf 6510321693) (lf 3440987)) (node (lf 121508719730843) (lf 1876173) (lf 66528037642313) (lf 10939924496)) (node (lf 127005875364007) (lf 5436432455) (lf 1666395641519816786) (lf 133051511095326))) (node (node (node (lf 2080497671) (lf 128657491050586) (lf 2080497671) (lf 2080497671)) (lf 97318524493969) (lf 118211594469526) (lf 3211569)) (node (lf 118207768879239) (lf 1531963) (lf 6376087639) (lf 3539303)) (node (lf 2080612377) (lf 117661167575174) (lf 58830516477995) (lf 86871619387416)) (node (lf 15637815465) (lf 62128917192781) (lf 7852679253) (lf 15704342563)))) (node (node (node (node (lf 11208302727) (lf 102266795671606) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 50033618214931) (lf 208914994790492)) (node (node (lf 936845489248256140) (lf 16644874360) (lf 936845489248256140) (lf 936845489248256140)) (lf 133602945179827) (lf 1117015867118911640) (lf 3440961)) (node (lf 32437673615371) (lf 4094124077) (lf 827491) (lf 3391859)) (node (lf 1368227) (lf 7181262859) (lf 110016382146554406048989228) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 1089990970954121427) (lf 3514795)) (node (lf 14161240211) (lf 12685058227) (lf 990912328639266970) (lf 3342673)) (node (lf 102815008776339) (lf 499761) (lf 128108608643239) (lf 3506557)) (node (lf 56628003282983) (lf 7315628109) (lf 132507057856689) (lf 95668115193886))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 1450033) (lf 14832803989) (lf 3326245)) (node (lf 47830836371463) (lf 100617327796375) (lf 121510733455517) (lf 3375457)) (node (lf 990895282651873420) (lf 5839069255) (lf 136905372803303) (lf 9664225296)) (node (lf 8486322024707362447522) (lf 1504253957957566534) (lf 134706483716307) (lf 12214255651))) (node (node (node (lf 96216999387275) (lf 15033213024) (lf 96216999387275) (lf 96216999387275)) (lf 132503030800529) (lf 15101255881) (lf 3326259)) (node (lf 7896026202252887867526) (lf 32439015923739) (lf 6376054815) (lf 3359083)) (node (lf 2080579601) (lf 7047094345) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 1400875) (lf 123709085556881) (lf 112434528969722038816768052) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ce13882690eb1 0x22d61f884f507bd 0x1bba45bc38906b5 0x1cb433746ef8e86) (w 0x22e63a1869a8cdf 0x1caa351c6410d45 0x22ee34f872b8e5a 0x150245ec1231079)) (q (w 0x121c1ad48bf8a2e 0x230e3a1866a9183 0x189a462c54d0c19 0x1d02463c6430e82) (w 0x1d0c34648c98e86 0x233631e86f29197 0x232439348cf8a76 0x183a468c6271193))) (q (q (w 0x22e433548d38e4e 0x22e60f885728cd7 0x1c4245bc3c1116d 0x190432948d58e86) (w 0x235e0e2824e8ca7 0x189a46cc8c30e21 0xc643da48db8e96 0x1efc10e87c291bb)) (q (w 0x2386104825091bf 0x238e0c381850ec9 0x23960d182a90021 0x195433cc7350cf1) (w 0xd02473c1a90532 0xb1c30448e98636 0x93c33588e891d7 0x1882477c26911db)))) (q (q (q (w 0x170a478c5fd063a 0x16e2479c5c90796 0xe2132c2650ab2 0xaf415548f5803e) (w 0x142c22788b691ef 0x1b8a47cc4bd0976 0x1c5c35d48fb8dca 0x1af247fc74911fb)) (q (w 0x19ce33986bd8dca 0x1a7231dc63b0d09 0x1f22480c73b0e7a 0x1d0c369490389ee) (w 0x241e31f8694920b 0x1b6a347c73d0d1d 0x1fb40084907920e 0x242648287388fdb))) (q (q (w 0x423f8c7f10021 0x18e435747e58fca 0x189a485c65f069a 0x11f4460490d8e8e) (w 0x13e427e885c9183 0x244631e8670921f 0x217a489c6a104a6 0x52a48ac4f509fa)) (q (w 0x1f1a0a5c14d0016 0x1a020a6c50109fa 0xa2418146818e86 0x246639686cc922f) (w 0x40248dc7430d91 0x1f84008491d816e 0x19c438b87488fc3 0x247e12986718c4e))))) (q (q (q (q (w 0x1b7a33ac6410ce9 0x1cf439d49219236 0x18fe31f86509247 0x196c14d86330cf5) (w 0x218c3f481b88c67 0x196e353834c8ca3 0x18e60d486390cbd 0x197e293852d0bcd)) (q (w 0x163233dc335103d 0x1a3c34147e9843a 0x249e02b8010924b 0x1b52494c5170b11) (w 0x157c432492b8e7a 0x19bc342492d90d2 0x1a1628087be8cdf 0x2172481c9030f8d))) (q (q (w 0x240e48184ff09f6 0x24be42183190f61 0x14e2498c3270f3d 0x14043ec49338a9a) (w 0x24de3ee8010926b 0x56a49cc50f0fa5 0x14b42f2493b89c2 0x67c0f0493d8a4e)) (q (w 0x7ac0f885c883c3 0x1d2e372874a927f 0x2506294852d0c2d 0x250e1c4838f0b91) (w 0x14724a2c63d0e29 0x21ba4a3c0590b1a 0x16324a4c7ab099e 0x16b24a5c2350486)))) (q (q (q (w 0x1bfa4a6c52b0796 0x82418246ff8e86 0x1054260494f8642 0x254e28087ca92a3) (w 0x1c824aac8d90b71 0x13e443749578e5a 0x134029809892b3 0x1c763a1871c92b7)) (q (w 0x6cc17a495d8d36 0x1c9c309495f835a 0x3ec00849618c86 0x14ac2d5496381fa) (w 0x19be337825492cb 0x19544b3c7350c51 0x82c4b4c1a90006 0x17cc308496b8406))) (q (q (w 0x25b627a88848be7 0x1c7a4b7c5f10fb1 0x13d44a9471f8e7a 0x25c638e872692a7) (w 0xa4b9c20904a9 0x1c4a314c62b0c52 0x17bc310462b9246 0x25d62f885da8e27)) (q (w 0x19b24bbc1410fe1 0x67c0ef466d8e7a 0x212c104881c83bf 0x25ee27a888892f3) (w 0x25624bec4f5104d 0x190434b495989ea 0x25fe2c986248c83 0x14ea4c0c50d0b0d)))))) (q (q (q (q (q (w 0x149c28d4983838a 0x18f4343451b834a 0x15c02c85908c7b 0x14c02a8590930b) (w 0x235646a86b6930f 0x1772492c92505a5 0x1c5c38249898526 0x1bca349c6930e0b)) (q (w 0x18f629d82d30c7a 0x15f24c5c2930605 0x1a4c182498d8412 0x1cf438046938afa) (w 0x264627a87f0931f 0x1c86390872d0e05 0x9424c9c6410601 0x19b438048d991b2))) (q (q (w 0x1c0627a88828cdb 0x17024cac1c505a5 0x1cd436049978b26 0x1dba4ccc6a70d83) (w 0x924134881904ce 0x26762ca86249337 0x130248dc91b0e21 0x16542dd499f886e)) (q (w 0x268e39686f09343 0xd6a4aac95504a5 0x115c1ad49a589b6 0x26a61e48389134f) (w 0x12ea4d5c38306f1 0x7dc2b849ad8786 0xd6a2b8c5c10b8e 0xd6a4d7c47908fe)))) (q (q (q (w 0xe0c1ad49b18922 0x18444b885da9367 0x13644d249b58be2 0xa1c0d68284934b) (w 0xa1e1d584c0850b 0x424dbc7050af9 0x13e4439477b8ef6 0x26ee39c86249373)) (q (w 0x259c35346438c86 0x25a24b3c34d0006 0xd6a4dec28b0522 0x13e43c349bf8806) (w 0x270e27e88629383 0x142a485c90b0351 0x13f440549c58712 0x27263208302938f))) (q (q (w 0x272e40584f71019 0x203a28cc5270a31 0xe0c1bb49cd89ea 0x13a41aa84ea939f) (w 0x13ae372871889d3 0x12ec38cc45d0bc9 0xd9440a49d18862 0x137425d49d38a2e)) (q (w 0x275e1c1847693ab 0x1302319c6330351 0xc8418249ad935a 0x189c464861093b3) (w 0x1d124edc5f11193 0x189c25489dd9256 0x278627884c913bf 0x278e1cb839d12cd))))) (q (q (q (q (w 0x12ec25b80590761 0x16ae1e785aa93cb 0x12a44f3c6430da5 0x152c2f7860c93d3) (w 0x15e24f5c5410bca 0xe1c01c49ed8b2a 0x157c2e443878042 0x27c620b896693df)) (q (w 0x27ce235846701b6 0x72a4f8c41f13e1 0x72e29d85350aa2 0x1c5c4fac7490c4d) (w 0x72c379c6f313ef 0xc31a86dd0cca 0xe741b2850101be 0x153c4f8846d01b6))) (q (q (w 0x14ec29a83e3002e 0x1c5c36686f10d76 0x14043a387490e5a 0x72e1cb839d06ca) (w 0x27e6249848d06b5 0x27ee12f854b0b91 0x26fa4d8c48b1361 0x45c25649bf87fa)) (q (w 0x8fc2d549fd8736 0xd6a4ffc5c90b82 0x28064a185c30b4e 0x22dc1ad83cb0b15) (w 0x7401c4a038712 0x12b200ec0a3013e 0x13ac3714a058992 0x281e13785b889d7)))) (q (q (q (w 0x16ea504c2a50bcd 0x15645034a0b87e2 0x283602f805c940f 0x782507c5630a85) (w 0x60c3be4a1183d6 0xc4c0b0879e9427 0x285630f8621099e 0x1d2e313874b0da1)) (q (w 0x1d143134a1788d6 0x1cec39e87449433 0x187c50ec6271437 0x1abe357834c943f) (w 0x1882510c0310221 0x7545074a238e72 0x150a507c1b90b5a 0x1bcc29a4a25805a))) (q (q (w 0x289e40c854d0de7 0x201a480c9010c49 0x1b943684a298636 0x28b60708a169457) (w 0x201c3a0831b0c85 0x190e3df83350c4e 0x286e3138a1b0c49 0x1d32517c22111c9)) (q (w 0x190c252831b1392 0xcd423388070c4e 0x1efc46d86e50da2 0x11642f48289145a) (w 0xd9427c8593100a 0x289c40a4a31902a 0x48c18d89c8944f 0xce431387bf0e9a))))))) (q (q (q (q (q (q (w 0x28ce320874c9393 0x1efa51ac627060e 0x11642f24a37866a 0x1a2a51dc5811473) (w 0xb543a6868b8d4a 0x28fe06c8a3d8c4e 0x190a520c3210f3d 0x203c3be84c90306)) (q (w 0x164c40989af08fa 0x26bc40784f106aa 0x201a521c3551026 0x291e1528a459392) (w 0x272c22c85e90512 0x202c518880d1486 0x28a2518c80d1486 0xc0a514c7bf066a))) (q (q (w 0x115c25b4a438642 0x141a518ca3b1462 0x88a275c5b709d6 0x145c51c430f861e) (w 0x1502518ca311477 0xfc42834a4986ee 0x97c04f87589497 0x292a046c06d011a)) (q (w 0x293639d873d0dc2 0x1d043a186df0a0d 0xfc4528c627149f 0x1324278881914a7) (w 0x28c41ad85a114ab 0x36450b4a579026 0x189c4b0874094b3 0x231252dc54d12c3)))) (q (q (q (w 0xf3c28548d191a2 0x204c518835b0796 0x285a52bca57101e 0x285e24a877d01ae) (w 0x2032187c057061d 0xf3c1e28a57096e 0x28c64098a3106b6 0x1c5252bc44f06b5)) (q (w 0x27de2db871593ee 0x119a52eca55101d 0x295a48dc5b71236 0x204c52e8a5f8b42) (w 0xd942334a5d9462 0x16ec04683e294c3 0x1d0c39687110d72 0x13cc23386c90d9a))) (q (q (w 0xf4c40c836507e2 0x10dc40588150796 0x16842c98415101e 0x2974406843106b6) (w 0x119a046c8131462 0x29761b286b98e96 0x202c20a8a63938e 0x2054518808d0902)) (q (w 0x299627c8960811b 0x20642a68437101a 0x1cd43534a67902a 0x17ec28a834d0dce) (w 0x16dc462853507de 0x1b9438887270dea 0x119c36486d10e86 0x202c4e383650a9a))))) (q (q (q (q (w 0x1f6c40483b514ce 0x164c2ba85cd1022 0x207440c8a31082a 0x295a046c815011a) (w 0x28c404686a79026 0x236518881314be 0x6e2368c54d0a69 0x114c301835b0b4a)) (q (w 0x297e111859094af 0x299e2b381d30a85 0x29a6301829f0bcd 0x141c1fc80a30eb1) (w 0x187c39d873d0dc2 0x12f21fcc4f10992 0xfe4406843d124e 0x16440ea81ef03d6))) (q (q (w 0xf3c1e583d30a86 0x295c1ad8567078a 0x204c3ee85ef08a6 0x23428b8a310b26) (w 0x1b86237854087f3 0x11041f884eb0a96 0xfe42f380c10b26 0x13ae518808d0a2e)) (q (w 0x1b4c3a186df1495 0x8e42c883950952 0x132427583550b5a 0x105440984a109e2) (w 0x206404685171462 0x164418784bc89d7 0xd6c1e283cf0b4a 0x2034187c5170862)))) (q (q (q (w 0x145c1fc84eb0bce 0x204c5188819011a 0x1c52443f98fba 0x114c52b84410ace) (w 0x128404685170fba 0x13ae4098a310902 0x304369c44f0881 0x145c25084eb0bce)) (q (w 0xfe44078481011a 0xc3411143f99462 0x16942c884bd00ae 0x10c41ad83c5079e) (w 0x204c3ee83f9101a 0xfe604685171462 0xdda275c6a90699 0x1504354c543005a))) (q (q (w 0x29260d68573124f 0x22e62a088b90a91 0x2d42f385ef1429 0xf3c1e980bf0182) (w 0x164c409835b0882 0x128404685171462 0x292e2378a30942b 0x1cec39e86cb08cd)) (q (w 0xd745188415142a 0x292c25089cb1016 0x23440985171172 0x29242d646cb87f2) (w 0x22e452586cb06aa 0xfe404688130a2e 0x442b98a248d97 0x12f43048057035e)))))) (q (q (q (q (q (w 0xf141e785e70b22 0x10c421e835b061e 0xfe445c86cb101a 0x145c51888130fba) (w 0xebc52f430f811a 0xddc0ee854887f3 0xa7c15083f9000a 0x145c49385630372)) (q (w 0x10c421684530bce 0xc3c2d185a106b6 0x145c51888130fba 0x48c514408d811a) (w 0xfe61808307061f 0x3b4365ca130f7d 0x1cee3ee801112c6 0x258e0ff83950b19))) (q (q (w 0x7fc18689d9100d 0x1b8c37286950b1a 0x1e7c4e683f10a0e 0x44c25b84c309c2) (w 0x295440689ad074a 0x204c1ad808d0a06 0x120440749d99032 0x13cc52749d993b2)) (q (w 0x1324509c62707e2 0x285640584f31032 0xe9425b84c31425 0xd6c2798a15101a) (w 0x202c40c8a139026 0x16c450b8642942b 0xf0c2c3850d0a6a 0xd941f3850b0986)))) (q (q (q (w 0x189c3a3872d0de2 0x16c60468819102a 0x1efc1fc8335100d 0x27c423680e105a2) (w 0x14d429d854f0392 0x161c2c6850d03fe 0x16c41ef8395073a 0x1a5c36686f10d76)) (q (w 0x1d24352872d0e2e 0x2024313874d0e8e 0xd6c1da88110fb6 0x203c1b289c7100a) (w 0x27644058813142a 0x1a5e40a808d1032 0x1a961d284db096d 0x203c34b86f1901a))) (q (q (w 0x2764409835b142a 0x28560f8856e8d2f 0x20644ec8a131015 0x278c09084ac9427) (w 0x107c20b80df13e6 0x1cf436a846708d6 0x1d1c39686cd0e8a 0x1b561f3850a8d9b)) (q (w 0x1cb6301829f0bd1 0x17b41ef850d0395 0x272438b82890d76 0x189c3df88070e92) (w 0x202419c83310b62 0xb3c1ad88110fb6 0x203c1b289c70d2e 0x276440588131426))))) (q (q (q (q (w 0x203c37888151032 0x72e409835b1426 0x141a2d8c1230959 0xd3234bc46b1242) (w 0x1cc430946ad8d5a 0x153428386e30dca 0xe9425b473187e2 0x1cc426184c9101a)) (q (w 0xd6c40a880f139a 0x72c40e88191026 0x1cf628685e48e63 0x17942f682c30c11) (w 0x20742a68a648e8b 0x1cc437888151032 0x72e0e5881306b6 0x1224378c1930ef9))) (q (q (w 0xcd447488068e63 0x171c366825f0f7e 0x202428383e707da 0x132427c88110fb6) (w 0x1d043a186df0d36 0x1cc440583650c4e 0x72c27c8815076a 0x1b36409808d06b6)) (q (w 0xc241d482330445 0x1d062f685870b12 0xd943a0850d0de5 0x171c2a584811016) (w 0x1b3440783fd0b82 0x205404687dd09f2 0x1b360e5881306b6 0x13242b883e714a1)))) (q (q (q (w 0x72c046880f09e2 0x15c2379c8130d9a 0x1b34379874187fa 0x72c409835b011a) (w 0x107c20b89e28d9b 0xf7c23385530032 0x1adc36485350a76 0x1b7c37287430dea)) (q (w 0xd9428386970dc6 0x88c11985c68d2f 0x12dc18680570792 0xe942c687dd135a) (w 0x1b264cc834c8d6f 0x72c36686b71019 0x72e046881306b6 0x201a35bc48f0de1))) (q (q (w 0xa240ff830907f2 0x1b3637286da87f3 0x204c4d886b7101d 0x201a35bc1cb06aa) (w 0x28cc31346e3946e 0x1bd62a585348de7 0x20623a3c0e105a9 0x72a3eec81511a2)) (q (w 0x1bc4407492188b2 0xd5440984791182 0xcc452246f18396 0x1a5a4ccca3f100a) (w 0x12341f3880f0992 0x2664513877d0ae2 0x204c40887db1012 0x1a5e40a8365103a)))))))) (q (q (q (q (q (q (q (w 0x1c5c1f386bb07bd 0x189c51387490ae2 0x1a5c40684b7072a 0x115c378880b06ca) (w 0x20740e5808d1026 0x179428688150d6e 0x1a5e49085e90512 0x1ade08b81190dc5)) (q (w 0x271a35dc6f30605 0x1a5c4e686e388f2 0x16c1d741cb8396 0x12aa34bc5890b0e) (w 0x142a378c62713ba 0xd941ef46f388ae 0x1d261b288b48e2f 0x24862408615124d))) (q (q (w 0x17944098a390e8a 0x28124ccc1cb0a2e 0x1ce436d8623061e 0x1a3434a87430dca) (w 0x13c418483f9100e 0x28ec0e5430f8992 0xe94187880c87f3 0x266440783f906b6)) (q (w 0xe542f285ef1026 0x24a428b85ed0b0e 0x17020e5c08d0396 0x23fc313430f8abe) (w 0x1a36498862287f3 0x23d234ac6a70395 0x69428c46a783de 0xac60d182b08a33)))) (q (q (q (w 0x181a0eec19f03b9 0x69428e46078a5a 0xabe0d182ae8a3b 0x892111c1a10445) (w 0x68c15942258342 0xab60d182ac8567 0x23aa155c1a30555 0x14b430446db8a5a)) (q (w 0x15be294856e8c13 0x16b22b9c5290ae5 0x14ac2d445ad8a56 0x1b960d188f68b53) (w 0xdb22adc5210ab5 0xd141d1436d8686 0x8460cc82108747 0x17fa2aec5210ab9))) (q (q (w 0x66c14d45ff8a4a 0xa660cd82988537 0x10a22cfc5230b3d 0xd1c2124429868e) (w 0x109e1a38426884b 0x73a107c199041d 0x65c0e641cf832e 0x144e0ce8512839b)) (q (w 0x1452288c19d0a21 0x13c45024515833a 0x239e0cd88e68e87 0x25aa475c1a5128d) (w 0xd144f148f58332 0x23fe1a389f091ef 0xa4a3c009141d 0x18dc00146358c6a))))) (q (q (q (q (w 0x18b631680028c6f 0xa317c62f0005 0x19540d440038c62 0x195632b81a88c63) (w 0x6a232bc6590351 0x1aac1a641a98cba 0x189e3a68626869b 0x1ac232cc7350dcd)) (q (w 0x1cd4322465d8e6a 0x192e39a864a8c8b 0x18b2330c7350cc1 0x1cdc32a462d8e6e) (w 0x1aae39286e88cab 0x195a317c7250c5d 0x1c9427546578e4a 0xe387800289d7))) (q (q (w 0x1aca1a6c70f0699 0x1b7436246b18dba 0x18d636e86348d67 0x19fa356c6dd0d59) (w 0x1a6431b467f8d32 0x67e0cf80108c6f 0x420d2c1a50021 0x68c00841a18342)) (q (w 0x6ae0d580108347 0x4234cc7bd0021 0x200400846c58fea 0x1b9e3fe80108dbb) (w 0x42374c79d0021 0x1d5c008470f8ff2 0x2600481b88023 0x6e2006c00d0371)))) (q (q (q (w 0xd24289400f801e 0x14461a485108373 0x6e2289c3490a29 0x147c28841b98a3e) (w 0x144e28f85128a23 0x23aa28ac5270a39 0x13fc516451d80ae 0x1cd629589468e4b)) (q (w 0xd940e584150d71 0x1ae640a89cb1016 0x184c2a687411031 0x120440e890d0e56) (w 0x1a5404688151026 0x12042b8473789f2 0x203439b86b88e83 0x11b40b683e48d73))) (q (q (w 0x24ac48c88fd095e 0x5b650c890d13ea 0xf8c3ac806f1451 0x23f41f383ff060a) (w 0x28644fa83d50d1e 0xc344038223046e 0x12f40ff80570226 0x271c1d2858d09b6)) (q (w 0xe94405858713a6 0x72c04686b9086e 0x10c41d7430d8d2a 0xaaa34ac05b06b6) (w 0xf0428546b983b6 0x24a434a83c30e6f 0x145c2c388130396 0x1102186c30d011a)))))) (q (q (q (q (q (w 0x1a5606081a306ea 0x16da38bc39b0e2d 0x205c2a6874d8b2a 0xf9c38b4757861a) (w 0x1ef608c8a428f3b 0x1fd618685190bc9 0x113c409835b08b2 0x7823fcc81306b6)) (q (w 0x240d147fd803e 0x1d5c40c4801801a 0x139428583e707fa 0x251434787bd0f3e) (w 0x28da3abc9f51432 0x2032475ca3d01aa 0x23ac402494789f2 0x201a475c289054a))) (q (q (w 0x1df44a388eb0eae 0x1104144880d0906 0x12ba3abc3550182 0x1d5c2f348eb8736) (w 0x20543fc830d0a32 0x142a3abc81d0fea 0x1ef43cf84e50f3a 0x27d450c88fd0d1e)) (q (w 0x25ae1cd89de8f3b 0x266622080c10bcd 0x14643ab87f50902 0x1d5e18687f906aa) (w 0x1d123fac3cf0b8d 0x1fe41aa85191026 0x155448549c9861a 0xc9c31149cd8aa6)))) (q (q (q (w 0xa9451f880493a7 0x272c3be879d100e 0xa2424084951016 0x1fe440a85190bda) (w 0x27241868817101a 0x272652086228f3b 0x15f24ecc8c70d35 0x232440e49dd85fa)) (q (w 0x1d5c2f7880d09f2 0x1efc19c88048eaf 0x278e06b80d913bf 0x1df446d8a2b08d2) (w 0x125440589cb13e3 0x1e7420a87570902 0x1e7631a867c8eaf 0x12da4e5c31b0605))) (q (q (w 0x202a39bc4db0e6e 0x1cdc20a843714c6 0x1cde3fc8757102a 0x1c623abc03d11fd) (w 0x114c2f6471988a2 0x1adc25644538bce 0x130c1cd88db0d9a 0x1e7c27c8817101a)) (q (w 0x1ade26c84e3101a 0x1df451f8a471009 0xa2423c848d1016 0x279440684590bd2) (w 0xc34409835b0d6e 0x172411f89648ff3 0x1c144fa49f38b82 0x281640b881913da))))) (q (q (q (q (w 0x204c1ad844f0ff1 0x10b44f2880c8ff3 0x1adc3fc89c709f2 0x1ade409835b061a) (w 0x12b23fcc3250c71 0x133c08c86251212 0xd7c4b34a0f8642 0x133c4fe4a1386ce)) (q (w 0x1cf620a873c942f 0x27f2512c3270c49 0x1e7c49884cf13ce 0x279e05d84409263) (w 0x142a4fec50d0bd9 0x1efa516c4e507fe 0x283c40383351262 0xd02498c39b02a6))) (q (q (w 0x22cc2dd871b0d46 0xfe41f0806f1452 0x139436a8a2d0eb2 0x1adc1cd89310f3e) (w 0xc3440b88190b2a 0x142c272879e87f3 0x24c63df83fd02f6 0x97c30988bb11d1)) (q (w 0xf3c4ff85c70a96 0x24c419a88070a16 0xff41868813103a 0x27fc28549318d6e) (w 0xc3440989310abe 0xfe435b83fd0e6e 0x24c620a85e887f3 0xd742a581bb0a8d)))) (q (q (q (w 0x28ce1af88fe9463 0x16ea51bc0cf02e9 0x10544fe4a3987ea 0x165450d49fd8512) (w 0x27fa50dc8171032 0x1c444d04a3b8abe 0x205c4598a41918e 0xffc1fe8819061a)) (q (w 0x24da186c6b707ce 0x142a459c47706ea 0x1adc1fc880d09b6 0x4cc3df430d861a) (w 0xfe60c581810f3e 0x290e08984150975 0x11da522c3c1096d 0x24dc07e8a4786ea))) (q (q (w 0x12dc1d386850282 0x136c4e38437135a 0x1cdc35b830d128e 0x1ade21889e4861b) (w 0x23da39bc5930d2d 0x287431149478846 0x16541cd89e8938f 0x1ef42e984aa93d3)) (q (w 0x164c2c347bd8c46 0x292e11c85ac9493 0x276c40d4a4f8b22 0x23da528c81d061a) (w 0x295e1b38a5586be 0x1c3237dc6ad0df5 0x156a386c59f0d5a 0x12ea37cc6550df2))))))) (q (q (q (q (q (q (w 0x1b8c52843f987f2 0x242a371c81306b6 0x24da485c59d0b36 0x1b8a52fc1450282) (w 0x298e409835b0916 0x1ef2532c395096d 0x12aa3dec4cf0232 0x332535c117099e)) (q (w 0x29b60b1815f0162 0x1702537c02708ed 0x109a538c60d0a96 0xf5c2834a738d92) (w 0x24ac47d84670952 0x243450c88db1232 0x29de47d850694eb 0x12a253cc41d14e9))) (q (q (w 0xe542544a7b882a 0x72c28b84150b0e 0x187a53ec8130ae2 0x13245294a7f8b2a) (w 0x2a0e385859e9503 0xdbc542c5610a81 0x187c2a58996950f 0x243439585f10c1a)) (q (w 0x141c1f38a191246 0x206440e88db11f6 0x10542554a819502 0x2a062648a809513) (w 0x109a543c517150d 0xe042e04a8b815e 0xe2c2e14a8d870a 0xc940d44a8f8b8e)))) (q (q (q (w 0x2a4e543808c9523 0x6e421386b30dd5 0x1d0c54584a8884f 0x14d42aa8a909517) (w 0x1bac545851307ae 0xfa41a686ad0d86 0x189428385fd0bf6 0x24ac49188fb0c3e)) (q (w 0x243450c88db1346 0x2a4c046881506f6 0x1f6c40488110aea 0x2a2e2c984631036) (w 0x2a462c9844b0c3d 0x2bc1f683e914e6 0x248c47d84ad0a0e 0x25ac50c88db1256))) (q (q (w 0x204454588170736 0x29f2545c4631012 0x24ac47d850707ce 0x20745458a1911b6) (w 0x294c40c8a811036 0x2a4e1c785c094fb 0x236c47d850707ce 0x294c40c8a8b14fa)) (q (w 0x29c253ec81d1502 0xfb41f48a730896 0x12b428380af07ce 0x236c395892b11f6) (w 0xe6c4b5890d1432 0x118c5458a7d102e 0x2a0440e88091022 0x1d12538ca531032))))) (q (q (q (q (w 0xf41f24a7d8a2e 0x6447b8629095a 0x1bac289846b0a76 0x141c1f486ad0cb6) (w 0x268c49586bd11f6 0x243450c88db1232 0xd9453a8417083e 0x29f4545c8150033)) (q (w 0x15d4046835106f6 0x1f6c40488111026 0x29d420a8a811036 0xf9254aca711016) (w 0x2a5e1b3846b002a 0x10c1f683e911fe 0x23ec256857d0a0e 0x2464495898f0d7a))) (q (q (w 0xe6c4868a1911b6 0x20442c98a95102e 0x29c44058a750fb6 0x6428b8814952b) (w 0x72c1a7837b0d2e 0x1f6c40488110aea 0x29d420a881b0942 0x15fc1b281b88033)) (q (w 0xf40218a9987ca 0x196c3758a970c52 0x141c1f683e90d5a 0x263c35e88fb095a) (w 0x286446d89191256 0x6440b839b121a 0x29d420f8417152a 0x20244088a711016)))) (q (q (q (w 0x161a00cca810fb6 0x132400c4a718a2e 0xd342a986128033 0x2a0639588091022) (w 0x2a0436189db0851 0x11ac055844909a6 0xd94486891908ce 0xeec1dc83de9503)) (q (w 0x10400a8636952b 0x207254dc3e307be 0x2a0640580191502 0x10a254ec54b0c25) (w 0x2a7e233846b0156 0x2a8606e80db13bd 0x143440a8a9d0a81 0x1efc09981749547))) (q (q (w 0x2a6c3634aa582d6 0x119c23580ab0852 0x205c53285788853 0x1cac20a89eb0a2e) (w 0x203450c898f121a 0x22fa4f5c35d1036 0x15e2532c08d0ac2 0x18dc5328817073e)) (q (w 0x6e44f584691542 0xd9c35686af0dd6 0x206c214835d06be 0x20543ed88091022) (w 0x28644c7890d1232 0x276c2c988db0d7a 0x207428284d309a2 0x2a0440584c30032)))))) (q (q (q (q (q (w 0x29942bc88169537 0x6e454f835d07ae 0x1ab432d86eb0d82 0x2054404881107da) (w 0x10a2532c81b0b26 0x2a92553c3ed06be 0x18da552c0cf00da 0x29c440b839f1542)) (q (w 0x11a455283e1072a 0x1414464861913d6 0x6e454f879f06ce 0x196c37586c109ae) (w 0x130c40886ad0d5e 0x2a9c406881b102a 0x243448c88db0d7a 0x11a2360c8090fb6))) (q (q (w 0xd745528aa313d6 0xee454a879f07c2 0x1b0426a83bf0776 0x246440a84c3101a) (w 0x236c35e890d0e56 0x202c00c881d13b6 0x13562688a9b1502 0x4ec360c3ab0979)) (q (w 0x1b263648a9e93d7 0x1b0c0e5837b0699 0x20442338a9f082a 0x72a361c81b1012) (w 0x2a06409835b0862 0x2a562db86190c19 0x206c361835d117d 0x2054486891913b6)))) (q (q (q (w 0x6a4478820e8d87 0x28142bd839f0452 0x16542dd89db0372 0x1f6c40886c3102e) (w 0x251450c8923131e 0x1534375881913ea 0x155c27586ad0cce 0x134454a854b0ab2)) (q (w 0x1cac404881109a6 0xfc44fa8945121a 0x207440584d51032 0x10542f2420f8032) (w 0x175c28685408453 0x10dc54381ca89ab 0x12dc1d288c089d7 0xe942c346679026))) (q (q (w 0x3dc23b46c38b42 0xf7c02083a2950f 0xf1c04d404187c6 0xd74543877c952b) (w 0x24dc28283df0306 0x4cc02c81370f7e 0x10dc25b84bb072a 0x24de26b879f0986)) (q (w 0x206c54dc9db1039 0x236c35e89371543 0x83e00c880d041e 0x1cec07e80f70d95) (w 0xefc1dc85788d97 0xefe31c86fc8773 0x17ec5328a9d0b81 0x202c00c881d1192))))) (q (q (q (q (w 0x246454d8a531032 0x28644c7890d0e56 0x23ec28383e907ce 0x1b2239dc20f11b6) (w 0x1cec1b288c90bf6 0x6440e88091022 0x243448c8a9b1016 0x23ec28383e907da)) (q (w 0x22ca39dc20f11b6 0x12ec1d380bd0d96 0x26a459c9e5096e 0x4244d683d100a2) (w 0x14f423b88c10d96 0x64c3be88b313fe 0x13ae21b881309d6 0x199c4cf813b09dd))) (q (q (w 0x64c365877d0756 0x72c1a7835113ae 0x17942f484eb0a32 0x17bc2f8881b086e) (w 0x141c1f385031192 0xfcc3ac88db11f6 0x206446d88fb0a0e 0x1cec107881d14a6)) (q (w 0x72a00cc019101a 0x83e4098a7d06a2 0x29fa275c2350445 0x4ec4cf44ef8be2) (w 0x1b2e01a81fc8ccf 0x23411c834f0b59 0x1cee28b8a710b22 0x3bc099808102e9)))) (q (q (q (w 0x6543be879f0eb2 0x1d663df8193031e 0x22ce2a483850a85 0x1a5a49bc2cb0c11) (w 0x29fe28b8a710786 0x110a54dc0c50185 0x1a94551c4bd017e 0x2a961aa84db074a)) (q (w 0x204c1fc89f90ef9 0x271a554c019101e 0x130c26e879f0642 0x64407881d0be2) (w 0x203c40988f89557 0x2ab622180bf0032 0x1b8c1a88aab1552 0x206c00c880f154a))) (q (q (w 0x64528880e9553 0x2aae4df850a94a3 0x6440789c514a1 0x12ac17d8622955f) (w 0x255c49589230bb6 0x2abc261890d1432 0x202c554880d083a 0x2aa640e881b0be2)) (q (w 0x203c40983551555 0xd445564aaf8032 0x203c55786e313ca 0xc6c31046e38032) (w 0x1b8c40c8595155b 0x248c40e881b0be2 0x2722371c8171432 0x203c37184c309ba))))))))) (q (q (q (q (q (q (q (q (w 0x207440d85f10032 0x277a371ca191246 0x176c25782930246 0x1b8c406841d0736) (w 0x243450c89571256 0x17c44058aa9102e 0x1b8e403881d1036 0x12ec2f48113122d)) (q (w 0x277e13788e89393 0x203c554c9c50619 0x164c5494aaf8032 0xc8450c89230c4a) (w 0xc341a88813137e 0x2abc26e879f0986 0x201c00c880f0dc6 0x20541b28a269527))) (q (q (w 0x17ec4ef890a944f 0x248c31286230bfa 0x20643138a190d46 0x13743cf83211526) (w 0x20244088aaf0986 0xdec403881d0fb6 0x6440786e3061a 0xd444098aaa9527)) (q (w 0xe0c45f4aaf861a 0x2ace18685611563 0x170406b85930c85 0x124c1c7846b0efa) (w 0x20541b2890d1232 0x202c55784c31566 0xc341a88813137e 0x190e3718019101e)))) (q (q (q (w 0x26fc1a7838f13e5 0x2abe18683511026 0x190c00c880f0dc6 0x83c1ca8a7a8c87) (w 0x79431c420f8e76 0x16b447885b9044e 0x14e437686970b26 0xd942a6850d0a26)) (q (w 0x15d41078815144e 0x202c40e87db1022 0xc341a785cd100e 0x203400c880f0dc6) (w 0x24ac48689a31526 0x27d44a28a191246 0x12b239dc6431032 0x286c1cd859513ba))) (q (q (w 0x2034403873b102e 0x28644c7892b1526 0x1102321c6431032 0x271239dc3af0016) (w 0x1b8c18686430986 0x172a321c019101e 0xd9452c46e38b26 0x286e20a846693bb)) (q (w 0x2acc3be89dd1029 0x2014186880b0926 0x203c55086430662 0x2abc40746438032) (w 0x190e55086430032 0x1a3626184dd0d19 0x1df426a841507f1 0x124c1c1838f0fba))))) (q (q (q (q (w 0x1a342f8890d12ae 0x206c2f88a191246 0x187c39b881687f3 0x14344e284c309de) (w 0xfe4406841d0bae 0x644078a51069e 0x248c48689571016 0x17c432188191432)) (q (w 0x2aa41fcc81d1036 0x1e7a26ac019101e 0xc34249877d0316 0x203c26a84dd07f2) (w 0x19640dc468d8032 0xc941cd8631140a 0x242c1078625102e 0x15642fe85fb102a))) (q (q (w 0x204430988c90a9a 0x1cac40e87db1012 0x2864491892b121a 0xc341bd85cd1032) (w 0x130c3218019101e 0x1a3440683f909aa 0x242c1378340841f 0x189431185fd0bf6)) (q (w 0x161c10b85ac87f3 0x11e455544d58b22 0x1a362a586e28c87 0x83c550847f0619) (w 0x27ca00cc019101e 0x16f2107c34f0ac2 0xd6a39bc3f504e2 0x12f41d287dd891e)))) (q (q (q (w 0x1d643be8a5f092e 0x1efc00c88130326 0x125c1ad481d901e 0x1df43cf84e109be) (w 0x1e7e4098193031e 0x277627084df06b5 0x292a3cfc79f0031 0x28162c38591079e)) (q (w 0x2076407879f1039 0x2032513c7310031 0x25942e1481d903a 0x6b40f5893f0782) (w 0xb452f81dd097a 0x157c2a085430672 0x1bee37d855c9497 0xa4c1818a430bb9))) (q (q (w 0xcd419c8807100a 0x1a3c403c7bf1452 0x143c4868a1912ae 0x20645258a43902a) (w 0x205c3df801907e2 0x17440dd82d294a3 0x201c2a18621100a 0x152c3df8a290672)) (q (w 0x1a3c49189450b6e 0x28644fa863b12ae 0x205c40c8595121a 0x29443df80191496) (w 0x203440d88171486 0x201e40e8515101e 0x150c2a0802d03b9 0x203c3cf8806903b)))))) (q (q (q (q (q (w 0x10042e0479f901a 0x61c40748078b42 0x108406d846c9453 0x292e2b4835a9487) (w 0x11ee242847b06b5 0x88a242ca290f3d 0x161c2c885a500ae 0x28a626885068f3f)) (q (w 0x29462a08383124d 0x17023eec4970fb9 0x2a8c25b4a598b42 0x29ee0f486fa94bf) (w 0x1702549c1370975 0x198c0e64aa1916e 0x24344ab85d69547 0x297c45b850a9553))) (q (q (w 0x204c4d884db0916 0x121400c8481101a 0x29261ca8a48890b 0x163a140c2330501) (w 0x106c4a3458f872a 0x29e4398880a8837 0x1214264881b0032 0x10745304731901e)) (q (w 0x107424a89f0928f 0x6439884811016 0x2962242c4851036 0x1d2c4a34731937e) (w 0x294423781ca928f 0x27c645f85170706 0x17b252cc3e70b8d 0xe241074a79887a)))) (q (q (q (w 0xf3c1e284b6955f 0x2ad61e4835a9567 0x1d5a513ca27101d 0x1d0c1f283ed07d2) (w 0xd941cd8507152e 0x1b7c35e8a2b0d9a 0x231c46d8815102e 0x20441c7855f0396)) (q (w 0x206424280190fb6 0x202c53a841514a6 0x1d5e40784c9144e 0x72c4f8837b1515) (w 0x1f6c40488110aea 0x29d420a84850b9a 0x1bac54c4a8b901e 0x23fc3568043007a))) (q (q (w 0x2a5c3a183ed07d2 0x28ac366898f0a0e 0x236c50c86df0d7a 0x2a2c40b839b118e) (w 0x202c53a84170eae 0x202440884c9144e 0x203c24285cd0fb6 0x23344c085348eaf)) (q (w 0x20541b284670d9e 0x2a0420a83a514e2 0x23640681cb011a 0x1792367c3f10e99) (w 0x205428c83651436 0x28ac36788190abe 0x205c46388db0e22 0x152c1c78615011a))))) (q (q (q (q (w 0x12143ab880f0032 0x10a2046ca271016 0x294c35e8a2b09a2 0x1d361f8836511b6) (w 0x72c24b89e30ef9 0x1d2c233846b082a 0x644f8881506ca 0x234513880b090a)) (q (w 0x134c5538a7a8397 0x1d345298a290b76 0x1b7c1f885950d9e 0x28ac35e88c70e22) (w 0x2acc550474b91b6 0x1d364f284b706aa 0x20140ee80e10eb1 0x11a430b82ed05e2))) (q (q (w 0x64c20a85df0efa 0x10a41ae85470e9a 0x204c2838a290986 0x20342e687db1012) (w 0xf5c54884668bbf 0x164c532857909a2 0x177c1f383e90b82 0x173440a8a510a1a)) (q (w 0x10a22efc8171016 0x265c30f474d9452 0x1d661f388c70e72 0xfa43ac84d10d91) (w 0x17942f7874d07da 0xd9428c8467082a 0x1d2c40c85df0a5e 0x1ce435e8a2b131e)))) (q (q (q (w 0x231c46d8a190dbe 0x202c04681cb102e 0x20244088757144e 0x12142e6860b0fb6) (w 0x14d2046c80f0032 0x26642f241cb919a 0x234248830c8bbf 0x1ef200cc019090a)) (q (w 0x16841ad408d8642 0x121611c8222861b 0x9ce13986550ced 0x188a33bc9dd0979) (w 0x9bc31c46c98be2 0x70429b474b84da 0xf0c4d3474d8aaa 0x1d6630085e48eaf))) (q (q (w 0xf142e047bd885a 0xd3c1aa84988fb7 0x20460f28aa28933 0x17a23edc7db13e5) (w 0xa242ee48138bde 0x205e14485e6902b 0x111240cc43d1525 0xe3c45c4981889e)) (q (w 0x107423449978a82 0x278e09781749333 0xc124f8c41d08cd 0x1af438349f3920e) (w 0x289e32083049437 0x1702532c68b05ad 0x181a53ac35b079e 0xfc42de4a7b88b2))))))) (q (q (q (q (q (q (w 0xe3c0fb85729503 0x17f42fd890a9517 0x2a4e28b88b89523 0x2a6601480bb033d) (w 0x20ca550c12f0fc1 0x145c2c84aa38bd2 0x27664ec88e8954f 0x12b255bc3210c49)) (q (w 0x15644854ab98736 0x4c4550490b8aae 0x17bc2f88aa29543 0x98413186309547) (w 0x47409086349577 0x1394271835a957b 0x98413181a8957f 0x3c00687e09583))) (q (q (w 0x1792561c0091056 0x145c562c459089e 0x12f405f84b6958f 0x122c39889b09593) (w 0x29662c98a589597 0x15fa4f3c44f13cd 0xf141d74acd8736 0x20ac5614acf8b12)) (q (w 0x27c0fa83869587 0x2c40b143878136 0xe4c00e40b182be 0x293a00ec0a303f6) (w 0xd6a527ca710a2e 0x2b1c5288ad1871e 0x180c2f34ad38a2e 0x1cf44f64ad58542)))) (q (q (q (w 0x2b5e13582508e7b 0x1e624a7c119129d 0x6ec2a44ad98642 0x2b7614985d895b7) (w 0x236256fc67504a1 0x103246cc9a10412 0x115c25d4ae18782 0xc843d54ae386b6)) (q (w 0x2b964ac888113ba 0x68a573c0fd0fe1 0x114455a4ae98172 0xaaa55ac4c1097a) (w 0x2bae2f685e50586 0x11da576c5990c41 0x2bc621c8aef9356 0x2224579c4370bd9))) (q (q (w 0x17b257ac2890526 0x2bde21b85e50586 0x17b257cc22b12d1 0x2bde21b8af70556) (w 0x264257dc33b12a5 0x25644a981450282 0x2b8e4d68ae295fb 0x2bfe07e80fb0fd9)) (q (w 0x15042a481f103b9 0x2c0e0c987869603 0x28da4bbc14512ed 0x28de12982d700da) (w 0x2b8a582c8c30d02 0x1fc421c8b0793ae 0x2454440808100fa 0x2622584c95302e6))))) (q (q (q (q (w 0x16444bd84150a1a 0x2c2e48a899f0982 0x2c24586c1910ec9 0x14342a48882961f) (w 0x1c7458285dd038a 0x2c1657d880f12a6 0xa4c582869b11d1 0x11dc20a843712f6)) (q (w 0x25f448a8025004e 0x5cc19a883d0672 0x2c243b2826712a6 0x5ce4ac8afb101e) (w 0x6343d5848713b9 0x15425e89151102 0x2c3c3c481730112 0x2bec4ac8b090eca))) (q (q (w 0x7fc18d830082e7 0x143c44283ab1616 0x17742868b010e02 0xb54341868f0e3e) (w 0x10dc23a897b0526 0xcd441e8afb082a 0x3f407d8991019e 0x254c19c897d122a)) (q (w 0x220c1b78b0088eb 0x15fc180850f15ca 0x1a1c34187050d1e 0x25ec28a829305aa) (w 0x82419c897d122a 0x20f457d880f12da 0xd02341c953066a 0x18d456081a9062e)))) (q (q (q (w 0x6f40e182910516 0x1a8c34582d705aa 0x2bdc286857f0e12 0xeac4b682090d06) (w 0x11d426084bb072a 0x3f407d89910076 0x25640b98175019e 0x203c3f7887f10a2)) (q (w 0xce44be891515f6 0x5ce4a98335107a 0xc1456082070c69 0xa2c35186410682) (w 0x14ec31e86f70522 0x24941814475838a 0x71423a850d15ea 0x11dc1ae83750e02))) (q (q (w 0x203c3f7887f10a2 0x4c4be891515f6 0x220c1ba854888eb 0x143416981bb038a) (w 0x1a4431d89570bba 0x10dc4bd82930606 0x1eac18c8475082a 0x44c0998afd02e2)) (q (w 0xcd44be883d02e6 0x203c4ac89530672 0x16b20b8c91515f6 0x12142c34173879e) (w 0x19b42be44758b22 0x5c627a8170890b 0x18f63c280fb0ef5 0x19b60e381bf12d1)))))) (q (q (q (q (q (w 0x1632341c50f0bad 0x1a461ca86878b26 0x93a380c71f0bb5 0xa4c169480f8cea) (w 0x1a6c34082d2922b 0x254e1258300924b 0x256623b80271355 0x25b601280270a91)) (q (w 0x25ee23b836f15c5 0x1a1a4bec94306b5 0x2c07f468783fe 0x114422140ff800a) (w 0x26ae0e288829323 0xc02571c55f0a85 0xc32572c28b063a 0x2bd62e3830d9286))) (q (q (w 0x185a57dc50f0bb1 0xaac37281b715a2 0x7cc2e485ac95a3 0xe3c30b82f3035a) (w 0x14ac3ee835b116e 0xc2456a85890b22 0x179c2f280c115a2 0xf142c84ad1958a)) (q (w 0x142c24d4afd8b12 0x88c0ec854906ea 0xc2415581b30342 0x11bc1bb449b8182) (w 0x2c16002821f1602 0xb0437281110935 0x7642a480210056 0xaac0d982230342)))) (q (q (q (w 0x15bc58280c10612 0xd3c1e783cb0b42 0x2bf418482ab035e 0x15242b7449b8182) (w 0x11bc12c825b0b8e 0xea41e085df0446 0x185c24d8587074a 0xaac37281af0366)) (q (w 0x2b441a78afd0612 0x2b142f385e50182 0x1c403d87528937 0x5c4240814c95a3) (w 0x2c261fa85bc960b 0x1d924d5c9ab104d 0x265400c4b0b87ea 0x2c3e2d18588932b))) (q (q (w 0xebc00283771601 0x2c4e1f883e09623 0x2c56451836507c9 0xc6c4c9c9930c4d) (w 0x3400486dc962f 0x243f24b199136 0x2c6e0078841001a 0x111258ec3650fa1)) (q (w 0x1a62259c4b308a2 0x3c3e78009001a 0x114c36d4b1f8f9e 0xf2c4b246db8bce) (w 0x2c8e2e185c91643 0x1522592c8b306ed 0x145c2a14b278a2e 0x2cae1ae85489653))))) (q (q (q (q (w 0xec2596c4510881 0x1032597c4c1135a 0x26fc2e44b3186aa 0x2cd637681b89667) (w 0xe6c1ef4b378c72 0x2cee21d8aee9673 0x1ea22edc71d0bb5 0x23fa26bc4c909ae)) (q (w 0x24c259ec39d072e 0xd4427649318bde 0x135c4a44b3f869e 0x252659f89c489af) (w 0xd0259fc5950fa5 0x10141ad4925924a 0x8e458f440587fe 0x2d0e1098b0e9683))) (q (q (w 0x29ec30b838f1429 0x2d1609d84bc942b 0x104a598c3511661 0x179a208c411069e) (w 0x16e215ec2c7057a 0x104e13482c78a9a 0x150c2a08381127d 0x9fc58f4b478ada)) (q (w 0x26fc1074b4984fa 0x1974318420f86a2 0x2d2e2af85c28cbb 0x2ae25a6c9570bb9) (w 0xd6a5a7ca191256 0x4f425d4b51880e 0x27de2ca89f696a7 0x304369c47b0da5)))) (q (q (q (w 0x16062c083c50bce 0x19f40e781a70531 0x5c05686350cca 0x93c1288301060a) (w 0xd0434d88c31196 0xf418241a78412 0x199646188cb04a2 0x8241a081a70d36)) (q (w 0x19961048664834f 0x1f225aac2090af5 0xe3c5584b578992 0x2b1c3e787449563) (w 0x2c23a4b598a2e 0x2d6e0e981d10556 0x5825aec5670a85 0x150a5afc7990626))) (q (q (w 0x28bc58f856316b6 0x29c42c88a4f0472 0x5843cc4b5b8a2e 0x16b450782450486) (w 0x3045ac4b618b26 0x6b419b822296b3 0xd5434a874496c7 0x145c02d87cf075e)) (q (w 0xc040b08ad88d2b 0x286451a868f0226 0x2d8c58f8237046a 0x179430284610556) (w 0xe941ad87190862 0xdd41b9814d0d2a 0x1f3c3e18b590d32 0xa2402d81ff0a2e)))))))) (q (q (q (q (q (q (q (w 0x1c22046958612 0x10ec34c4ad986ee 0xe9456c4b5986ea 0x10f434c4b6386b6) (w 0x2d8c1a783730d2e 0x1a542f6845316b2 0x145c3e7858500b6 0x10f41d586988d2b)) (q (w 0x94a39dc73b16cb 0x1cec3a24b678ce6 0x1f3c1a8836f06e6 0x2da628b869515fa) (w 0x2f405c897b06ed 0x2c3c2b9497b800e 0xdd439a8927035a 0x1794302897b0d32))) (q (q (w 0x114c2c483ab0862 0x1a5457e8b6906b6 0x2d7a4bdc5170f9e 0x1ce430f8621099e) (w 0x17942f78461118e 0x13c02c8377085a 0x1f241d784f9000a 0x2da41ad871912f6)) (q (w 0x1a542c48afd0b26 0x2d6a230c5170f9e 0x114c21685e50c0a 0x1d1234ac51706aa) (w 0x141bb869508de 0x25ee28b84610f9e 0xdd45ac86950e89 0x1a5623085170f9e)))) (q (q (q (w 0x2b1c28b8ad90e89 0x25ee3e7897b0d2a 0x10c42f286050e69 0xfd448d473586aa) (w 0x7dc20a809d0ea6 0xf2c3ea85730e8a 0x1cd41ad86c307a6 0xddc2a5896d0042)) (q (w 0x1f3c3e3814d124e 0x29c411c859306ba 0x25ec28b84610b22 0x267c02b869487a7) (w 0x11842c8897b07a6 0x97c04e43d38a2e 0x118612a824f15a2 0xf8c1fa85c90fa9))) (q (q (w 0x1a5604e875315a2 0x2d021e9c38307a5 0x249c57e8a710ace 0x2d641c1835b16c6) (w 0x180c30085170f9e 0x28bc111473587a6 0x159c2a1802d03a2 0x246e1e98517163e)) (q (w 0x207401682a70d31 0x6b410986150a86 0x1f3c1ad8afd1236 0x17b41e986030c02) (w 0xb639a83830a2e 0x1cd62f3829f0935 0x2b1c5b1491b8a2e 0x304155833708ea))))) (q (q (q (q (w 0x25ee28b85e50bce 0x246c4bd82a50935 0x2d64060869906e6 0x1f3c01685e50bce) (w 0x1792016c3d30a2e 0x16441d587cf0b02 0xf4c01682190b12 0x18044d943738a2e)) (q (w 0x2c7c10c8afd06e6 0xb43e7829f14ce 0x26ca1b9c51707a6 0x180c1558a2f15fa) (w 0x1428b87cf0c02 0xdcc1e9802d0016 0xf4c28b83730936 0x1a54339846086e7))) (q (q (w 0x25343df81eb03de 0x8e410f804d163e 0x1cea230c1bb03fe 0x164457e835b06de) (w 0x17b401680050f9e 0x160628b837308a6 0x11841a7892102e1 0x29c44c3835d149e)) (q (w 0x2c7c2b3854300b6 0x180c01685810432 0x145c1e983730bce 0x159c2a181eb061a) (w 0x16c10c8a71163e 0x179c22986030b02 0x1f3c1e9802d06e6 0x15841ad402d8a2e)))) (q (q (q (w 0xd3c52743738b42 0x180c1e9c3730ae6 0x2c7c14f85e708a6 0x87c10c8a711602) (w 0x7c43e7800500b6 0xb445f85170a92 0x3040ec869888c3 0x2b542f285e70446)) (q (w 0x76411145818c06 0x179c06082a10d32 0x18141e946958bca 0x161458f85810d2a) (w 0x15240f887cf0472 0x118401688bf0a2e 0x1cee33c863087a7 0x246e0eb83310445))) (q (q (w 0xa6c33c8abb049d 0x1a2c16b82d30152 0x1eec30787330cea 0x1efc11182f70f9a) (w 0x6ec45f854b0b9a 0x1f642f782b503fe 0x160434a891b0f82 0xb42a484610366)) (q (w 0x5743cc46798a2e 0x12bc25481190986 0x1b5c395860e9243 0x2fc3e489031242) (w 0x237c34c8b650876 0x105433c824903b2 0x181416582cd0e8a 0x160434a87d90bde)))))) (q (q (q (q (q (w 0x145c2a487cf0366 0x118401688bf0a96 0xb361e98a71072a 0x3041e9c6b90d31) (w 0x114c30a86088b03 0x85c23085810bce 0x15240f882cd163e 0x160601688bf0a2e)) (q (w 0xf4c00382a71601 0x16042f643d38a92 0x2c7c109821707a6 0x15240f88461059a) (w 0x84e01688bf0a2e 0x75c166c3330555 0x9ac4aa41d78366 0x261c04e875315a2))) (q (q (w 0x6ec45f854b07a6 0x16242c9802d0a92 0x11863df85170426 0x1c6c2c0c68b05a5) (w 0x2743a9826b0b72 0xa943e08b0112da 0xa240eb87bf08c2 0xe2c1c986090bce)) (q (w 0x6ec2a5857306a2 0xb445f854903e2 0x8fc0d987d50b26 0x162457e85ad048a) (w 0x126a04ec5170426 0x22fc2b2835b0c02 0x145c1098afd005a 0x1645b044618f9e)))) (q (q (q (w 0x118415287c307a6 0x10c422a890f0f92 0x114c3de85e503ae 0x15941ad86010e32) (w 0x1f3c2d681b3013a 0x16240168549117e 0x84c2c8839515fa 0x1640b0409d8a2e)) (q (w 0x2c440ec8699009e 0x1f244818a0f0f32 0x17943e1842d0862 0xa7c15082bf0582) (w 0x2c7c38c84530c0a 0x2742b08b0f06e6 0x22fc2a481f10f9e 0x16441ca8afd005a))) (q (q (w 0x145c10985890b26 0x2c7c1518452813b 0x7c43e78b0f06e6 0x162401688bf0a92) (w 0x75e04e85170426 0xa861a886011525 0xa843a2856506b5 0x22fc3e780c10bca)) (q (w 0x145c1098afd005a 0x16b204ec1d7013a 0xd6c2b286090366 0x75c04e85e708a6) (w 0x22fc109858915fa 0xb63e78517005a 0x27628788cf13e9 0x103a060c3650a71))))) (q (q (q (q (w 0x16da0ebc35106aa 0xd3c4fc42138e22 0xf4e01687d68543 0x2c8c30b84590619) (w 0x11562b58b22861b 0x14841a1835f0df5 0xcc419c87c288c3 0x1d4c0ca87ca8a73)) (q (w 0x139428545b791c6 0x1ae027806a8c0b 0x19e646387111501 0x163234ac4dd11f1) (w 0x269235cc3c10796 0x3bc3f046d788fe 0x11c44f346fb81d2 0x12ce05f84b288e3))) (q (q (w 0x1bea2d5c52b0b55 0x13ec2d840f181e2 0x1bee00788008b63 0x14723dec4f71331) (w 0x13e438b451d8a4e 0x1efe27d8a6a8e2f 0x28a2400c4f9142d 0x13fc52144f389e6)) (q (w 0xdce295837289ff 0x29ca3a2c93d0e89 0x13e44a348cf868e 0x11560d6845491bf) (w 0x1f72230c36508c1 0x6d450048e3836e 0x248627e8a969207 0x2a42485c5211215)))) (q (q (q (w 0x65c33649478a46 0x253629089cc8cdb 0x5b248dc91b05c5 0x13dc4f8416d8a02) (w 0x25ee27a8b1292ab 0x25aa4ccc4f514a5 0x210458d496b89f2 0x114c30485e69367)) (q (w 0x279e0118a6e939b 0x1aa645f85170d51 0x144a29bc50f0a6d 0xf041d749f18dda) (w 0x285e29586969403 0x28a6294852b0b85 0x28be2a188b30ae5 0x88a521c3f11105))) (q (q (w 0x294e2c4858700b6 0x185a1dfc3bf0ab9 0x2bf42d642cb8596 0x1534458455d8b12) (w 0x15344554a6b914a 0x2c942a44a6f9142 0x2a062f8886a94e7 0x170a1c9c3930071)) (q (w 0x10742eb45838b06 0x2a4627289ae8baf 0x24006800f0349 0x3c0cf4a978a4e) (w 0x2c462f888ac961f 0x20d21d8c3c10761 0x10dc2f24b138be2 0x2c9609e84bc9637))))))) (q (q (q (q (q (q (w 0x2d060508035163d 0x191e316864701c9 0x18ae4ce862b1341 0x2d6623b8383134d) (w 0x1b225adc26b0ea5 0x24c43114a1d943a 0x1b3439c89318956 0x14ea5afc8db118e)) (q (w 0xd942144b6186ca 0xb601687d28853 0x29ec30b4b638fae 0x242e485860c96cb) (w 0x2a5a5b4c29305a9 0x772175c2e705d6 0x2c041bb8a73168e 0x236c35e83e4968f))) (q (q (w 0x15c02d899e96d7 0x1e143c686d696db 0x2dbe0b889c109fa 0x18f623180fd0c79) (w 0xd02489c9130681 0x682335c2510cd6 0x1d725b8c00f0012 0x1ea25b9c20900e2)) (q (w 0x12144704115822a 0x1c842ec44858412 0x2072390c50f16aa 0x8243494b758abe) (w 0x2dde1cd886e8d27 0x1e1208ac1230229 0x10325bcc0e101aa 0x48c3cc440d8792)))) (q (q (q (w 0x13e459c4b7b8232 0x23ae27c88ea9673 0x2de43bf80d71045 0x2de6006801081af) (w 0x3400780090d89 0x3c58c4b7d911e 0x94433983e09633 0x203e40786268ce7)) (q (w 0x7144534b7f838a 0x10dc5834b81906a 0x267c1c787569707 0xf925c2c4370976) (w 0xb5a5c3c36500f6 0xfc57c4b8981c2 0x1f2a57cc253049e 0x7fc1274b8b80f6))) (q (q (w 0x2e3e14882d8971b 0xa642ff867f0e45 0x71445042998572 0x19fe12988e1105e) (w 0xa0a480c90111d1 0x16545aa4b9183e6 0x2e5600582aa9727 0x27c04d81f50505)) (q (w 0x1e3c0c087d0972f 0xa9615285e89733 0x12b25cdc36507c5 0x8fc04f49f393e6) (w 0x130c0af4b9d848a 0x1ab626886ac973f 0xd02191c3230ff1 0x233a3fcc6131176))))) (q (q (q (q (w 0x17bc40b48bb8bf6 0x1ab626986ac902f 0x233e2f885fd166d 0x2cde2a08381124d) (w 0x93c1288017039d 0x183c30d85b8802f 0x18c433080169743 0x21ac5408adc802f)) (q (w 0x2e8e382857a9503 0x18a25d2c1eb1039 0x157c30b411f823e 0x145c0e88b5c974f) (w 0x195e32b8a8296bb 0x27d2541c54b0a85 0x171a5d4c5951746 0x289c3134bab8812))) (q (q (w 0x2eb612f88e8944f 0x27e25d7c5a30ca1 0x1d843d38bb1945a 0x6043c2818502f6) (w 0x2ece431818710be 0x114c2204bb58f8e 0xcec5da4bb78bda 0x248c49589309773)) (q (w 0x2eee37685109263 0x58a5dec48b1555 0x12342024bbf88b6 0x11644814bc18a16) (w 0x24b45a58ba7061a 0xc36432886310d2 0x24a424d85930e25 0x14ec10485128e27)))) (q (q (q (w 0x39c00a801b04aa 0xa4455d86590c8a 0xb4c16b89150516 0x276c4354645838a) (w 0x4cc4f0885c9207 0x2bac0ba8395082a 0x1c04080ef08ea 0x2ee428b8b47000a)) (q (w 0x1d8413488691206 0x63c3d3878504ce 0x217c0c9864510ca 0x19d4345890d1346) (w 0x5940b889d90c4e 0x2ed443688610fce 0x20e44118bb91016 0x21761cd812a8f4f))) (q (q (w 0x192c0dc857f008a 0xa4c1488abb0cb2 0x82458b8ae5060a 0x63c32287a710ce) (w 0x19044d1898f0326 0x28644ec86750d16 0x1f9c4308627121a 0xc6c5dc880b1046)) (q (w 0x5c45da81651072 0x19144ec47a790be 0x5943f388610326 0x268c313868b0cea) (w 0x23a2322c865121a 0x1004187490384d2 0xbbc5d7492d8b42 0x21a41868b4b05e2)))))) (q (q (w 0x1e144ec825f04d2 0xc36322852f0326 0x2d2c0dc859316a9 0x9a455d88690cb2) (w 0x2b9414989d904be 0xc344338209162e 0x189c50c8641131e 0x191429787e710c2)) (w 0x20e40b8885f0f4e 0x2ed45dc880b1046 0x61b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,411078048925814595148352666896638757109794),(12,11677712430),(14,8597119583838369095820),(22,1094501713648107550),(32,827043686533885362014318592070),(53,918845935957803149),(70,940939013525358918276846411805),(78,4243233078744483151910),(88,990895282651816076),(96,1612345848116207654),(107,963870386016215063),(120,716156463526002742),(127,963870386017198219),(138,981870484633411611),(143,963137300016918435382201303046),(165,981886983952629915),(166,14362591327),(182,3357699279667662995487),(184,1835103),(185,131957301944492),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,18943669410322359421730861338883121186),(212,14905419600110310195234),(213,95117554827398),(220,194621209362531),(229,1914087023150121030),(230,10847144907794660253702),(231,10847144912192706764806),(235,131955691233424),(238,819750800968704134),(239,1035927981531660455),(240,1035923583082487942),(263,8892384612849704247497),(264,10994736881380184383498),(265,1855545176132223056),(273,837765199746654346),(274,1053944579064430763),(276,134156727894099),(306,13577348635934796931113),(313,2271877479334687806636249575604240),(320,797232803033186448),(322,131953275027600),(323,1058466323049431179),(332,36272091640008663909163026),(333,11289920815357093109778),(336,125359426707609),(338,1099011913835569335),(341,837769598330101906),(342,1089973376620331187),(343,1089971177462849682),(344,1089973376486105234),(345,1089973376620322962),(350,133605830893749),(355,13577348635934797389872),(357,1121523863249158325),(358,819754100241850514),(373,1121521114201645228),(390,1008923976758902870),(391,1121528814205984976),(401,1842027227269890082),(422,14794739153262386675778),(438,12027736550504451858438),(441,8892398125847945208020),(451,7674741834561635860620),(457,1049431082355728518),(465,12175328519691929477130),(472,128656887865482),(476,1630361895557636173),(479,2434149150677748454006948261855266),(489,1058472916629209118),(508,63144820470472317848695823777978089506),(514,1026944424327389329),(518,1008927826593251472),(520,131956429430928),(521,13577348635934797389871),(525,284756435538809090376894529542),(530,12470404365078758055954),(531,34458149440711615975153682),(532,465561775529117577133050980314447247589410),(553,133605831123122),(554,1121528814071316649),(560,36271648796553706417479720),(568,14631461015),(570,8670987639222433071242),(573,136904500240588),(578,32644945066125572801159182),(588,136354475983053),(589,9187577560622870315190),(601,133055739748507),(618,8855495625551522644155),(619,123159933321309),(628,123160135155868),(629,851282595832750218),(631,14020070494803673833564),(633,1585320400987529296),(639,12618090908207934595091),(648,194620672491619),(649,194621209395299),(650,16242262243),(652,15705358563),(653,16242229475),(654,1090000867430719627),(667,13208386729564038815782),(668,12281397278),(685,13282160193960348811304),(686,1080993118353195178),(695,1080992019110232232),(696,74962293209726508034818248),(697,1117024664621220008),(704,238047958810662),(705,8892389116999019921579),(711,1062978719843696715),(719,13429734148749316948012),(724,131957302050988),(725,130307833176236),(726,131957301805228),(728,12765561280205473407007),(731,15033680016),(747,13651113095330339184727),(749,1860050425496617010),(751,9003105606939157643476),(761,206716307136597),(767,13724918087124272185396),(770,123709018448029),(771,134706416484532),(772,136355885252788),(787,3539038),(788,14351864145614343323654),(789,4169446096401391386672),(790,14499438098204019736582),(791,14647012050793696149510),(792,14315123789751604543522),(793,2312442300355490579888528234397714),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,3449143),(798,7932816107608877383704),(799,3514655),(800,3547451),(801,1085492869623152855),(803,1338772741642229448518014897045510),(805,3186971),(808,963869287847886934),(809,3547423),(810,14499591230488700059682),(811,2271899778577775211286597128749090),(812,3187043),(813,14315123807345938333762),(814,12064621012759039246370),(815,16309330098),(816,3186983),(818,124825538748690652589318155),(819,8966104026352293486731),(821,270242369075757070),(822,2089335797133173826439968242941962),(823,1400645325454360590),(824,2482270),(825,28412708573288342992797710),(826,3547439),(827,8412701696994047139994),(828,508963939007840304),(829,100066228912182),(831,747786514375139103323181146126),(832,3383607),(833,13651113095330943262802),(834,95668115595310),(835,129206173147179),(837,3547447),(838,1085481871217631337),(839,3416379),(840,129204025663563),(841,32644945066126123295170586),(842,1026944424796725402),(843,1062978719844090060),(844,711649014735487006),(849,3547457),(850,1058469622188753101),(851,109962371203209),(852,8966176093294126874824),(853,3252579),(854,14942313113000029519938),(855,15052993570294320398402),(856,3318091),(857,3318099),(859,8966171583096624423116),(860,129206643695786),(861,423371354281492506),(862,3514703),(864,1058466873409224843),(865,1085496717980950733),(866,1035908187906162790),(868,1711434386572542012),(869,70124486732194071539032209),(870,3514715),(871,1657386792460812385),(872,13208413754460270772294),(873,9187505489283326247058),(874,15101296721),(875,1026944424931451095),(877,1117026313418776754),(878,1089951383434608754),(880,1044962122311327955),(881,1085495067505197165),(882,837771247731761298),(883,1080944184179867760),(884,702641815480746012),(887,3383655),(888,423388948615282714),(889,15101239504),(890,1612416766616289350),(892,2271889873848535090615370251567138),(893,1026919683100868776),(895,3383659),(896,1878064824006098994),(898,3481963),(902,2271899778577775247328590166507564),(903,1053922586415644778),(905,7707932216978113432235992056938556),(906,3022942),(907,12322906983029065572432),(908,133605831188693),(910,3383667),(911,3416435),(912,287236849716500806075570077743),(914,47833453879327),(917,3449209),(918,1121529911972389045),(920,72846451646456524242059469),(922,9187577560622870315189),(923,202317723664401),(925,11326751249810657181730),(926,109416789780668749611425866),(928,596758434045439773953607991496),(929,1558298803491651610),(930,1117026313418997970),(931,1396163716932059167),(932,12322934004627232448586),(933,15089945614031377539106),(934,13208413748962376736809),(939,125359158288584),(940,1121529913046376658),(957,684627416971264024),(974,11326598117525976858630),(975,71032730754029767500349595),(990,1540294300586926102),(991,1558295504352436253),(1005,1085496168627699915),(1006,136904500150425),(1008,819735405792378934),(1010,837749804301860922),(1012,1062978718233223343),(1014,981864992377716826),(1016,1008886590141939808),(1018,1085489020191482032),(1020,66527433293872),(1022,1035923583082487945),(1024,1558304301049438237),(1027,1085496718383489169),(1031,423364756406353958),(1032,14462706747891402465286),(1033,133604757094517),(1034,1666430276136091730),(1035,133605830336563),(1036,1094495670428213395),(1038,8560329705972183711912),(1070,698230523689775900813758185482),(1113,127008761258150),(1114,1504264404458881094),(1115,125358554357963),(1116,74962256293719262832951494),(1117,2454461274469120495468819977404434),(1118,8264979067335235330075),(1119,1094503917638443206),(1120,125358755643545),(1121,3383599),(1122,1693419988130340967),(1123,3383390),(1124,8121122910),(1125,3383611),(1126,3481959),(1127,299616854350871959857212489762),(1128,544999334170386526),(1129,226507516444776),(1130,3023183),(1131,11142297321521979711530),(1132,34156102367665457033764878),(1133,3506270),(1134,1080949679992578107),(1135,63228831555671),(1136,11142315338119512449038),(1137,136902889349273),(1138,1094477525801844870),(1139,282280554095039643588122443794),(1140,21475319856),(1141,1558304301049856026),(1142,265738769448386598),(1143,508939196640346150),(1144,1711434386102509621),(1145,132506722082992),(1146,2170465435547780508135207559380998),(1147,247615514018863101733507317766),(1148,1026944424864342170),(1149,3514721),(1150,3481935),(1151,2028466291749516060052333485178886),(1152,486439341317906480),(1153,175929444229167),(1154,3383643),(1155,2842939),(1156,3121499),(1157,7626485627525553365354139798110242),(1158,3440734),(1159,14631485535),(1160,3481903),(1161,270242369075724302),(1162,1396179110363324454),(1163,1414228693312036890),(1164,3449175),(1165,571983915489858026226276548746),(1166,7896026205551691227270),(1167,423364756406321166),(1168,1540414696841625607),(1169,3416445),(1170,270246217567830054),(1171,1044962122311319752),(1172,1094504467595583658),(1173,3416411),(1174,9187564045425673085073),(1175,1035930179346415677),(1176,1032515441575013017177448480794),(1177,13208413754460270542886),(1178,136350046027871),(1179,136355885252797),(1180,8633787858466026315806),(1181,8080597228530393317516),(1182,16309330130),(1183,132505111175335),(1184,16711983288),(1185,16174882992),(1186,3481969),(1187,299616854756740847033538379810),(1188,123709689503900),(1189,129206173802669),(1190,2454431560583041301546289728946210),(1191,11585037213481465929757),(1192,120410080493651),(1193,94902890714777104454901799),(1194,1540294300586926150),(1195,3449203),(1196,1035946125889290383),(1197,792727552393306248),(1198,3039553),(1199,136351858475181),(1200,8121024606),(1201,129758143275051),(1202,130307833036972),(1203,2028448957264014187361744988487686),(1204,2028404384168011861222355525255174),(1205,58830046847058),(1206,127008760782983),(1207,1116979576859156510),(1208,3088755),(1209,11142315338119445266446),(1210,1666398390298755122),(1211,8265127720761850642528),(1212,9150422825756194070571),(1213,1504264404458881038),(1214,1085492868750606512),(1215,208923114831932),(1216,133055538421906),(1217,13208332681418425950255),(1218,129207784136843),(1219,129207784038539),(1220,13651108582383788974135),(1221,11585073225236054728730),(1222,13355929156954310008879),(1223,3416427),(1224,1089992620221554834),(1225,423371354281492522),(1226,11437765008666241982514),(1227,9150666051479402201286),(1228,7584096348),(1229,131951059410991),(1230,1711429987989159996),(1231,1094495120404332698),(1232,1657386792460615728),(1233,3449191),(1234,1026944424931451080),(1235,125359158296776),(1236,15302631633),(1237,8486511180284925698087),(1238,120410617782426),(1239,125359426822348),(1240,136904500322508),(1241,837768498281513018),(1242,66528171671602),(1243,1914089222441615402),(1244,15369715807),(1245,226506643832892),(1246,16616688732438838669006218255830958086),(1247,1085492869623087313),(1248,119856968753176),(1249,15369683039),(1250,15101296841),(1251,63777983397948),(1252,777500098112323837167787278395),(1253,172627285393434),(1254,1117026313418735794),(1255,14362927238),(1256,1094498968963555482),(1257,208914994659357),(1258,1013430326775750810),(1259,118211594494102),(1260,6308716592),(1261,8121114718),(1262,1026942225773822109),(1263,175929444229161),(1264,53332421525578),(1265,716158662482223246),(1266,1053963273782313164),(1267,118211594018951),(1268,34156102430733996644778044),(1269,1058466873409249419),(1270,1630365194696540234),(1271,1121528813870252208),(1272,224308023345251),(1273,232760536037143348928926007322),(1274,3473502),(1275,508965588745044048),(1276,125359426732185),(1277,132505110650929),(1278,133597307232307),(1279,8892384613399460028624),(1280,119860794843274),(1281,8670996659617572462762),(1282,1080993118353596618),(1283,1657391190910009385),(1284,1099011914909311159),(1285,1657386792527863856),(1286,61057026490673648194666635),(1287,3984920108318981578781),(1288,1035925232752582790),(1289,2028456387322249135360833805762570),(1290,616567288431679170616388649127),(1291,1058471821681836236),(1292,3407966),(1293,2974031),(1294,544998783139414076),(1295,63778922938460),(1296,6789090952341408063623),(1297,226507180834876),(1298,208914457788445),(1299,423371354281426970),(1300,16175112368),(1301,3514711),(1302,123708816728209),(1303,9150666051479267508390),(1304,127000640020519),(1305,2028466291749516060051783729364998),(1306,423370803921633306),(1307,767614104123074874962191179814),(1308,1657386792527462417),(1309,75264524655623515829674192),(1310,51680737902614),(1311,423386197420032025),(1312,508965588073840688),(1313,1035951067181662289),(1314,990912328639324365),(1315,1040449725516660871),(1316,129207783759947),(1317,9187564044325960188108),(1318,1715933586945458268),(1319,8966198612941531087050),(1320,127558852821206),(1321,8707921672960638042284),(1322,2028466291749552949036331521163270),(1323,247615514129584100224161562642),(1324,132502963200081),(1325,66528037625950),(1326,56631157776466),(1327,8929215044004330766538),(1328,1540287703718486098),(1329,1013422079767593006),(1330,238047958712342),(1331,1121523315976364201),(1332,1121529913046130869),(1333,9150675058121249792105),(1334,66498742345067553988214924),(1335,9150639029324163661929),(1336,1094504467595583690),(1337,1040455773099180166),(1338,72846340947973834312122568),(1339,1932097572764876880),(1340,1094498968963268755),(1341,16443654324),(1342,74962366992199753001500882),(1343,8966180598543021744346),(1344,916148776979019541474863177783),(1345,127008760971369),(1346,1085494518957547718),(1347,968389381894381703),(1348,12766097210211606159386),(1349,136355549880497),(1350,132506990485703),(1351,132506990485680),(1352,1026944424931418269),(1353,614091710584585833374241325254),(1354,7674768884196946591880),(1355,124806650757288),(1356,116009685147786),(1357,63475173277808086433841299),(1358,25234841721),(1359,846853145309238580850876645446),(1360,6715331001493094449206),(1361,7748452263954849112118),(1362,8929282601297611768013),(1363,1094503917571096746),(1364,522480785271013458),(1365,1085492869623152852),(1366,208914994790459),(1367,132506856513737),(1368,133606435250377),(1369,130306826453197),(1370,8412701700842472407194),(1371,1711427238203187229),(1372,12765628835850359627802),(1373,14315123789751940145186),(1374,122407096840658888262115334),(1375,1026944424931295389),(1376,14905419600110645796898),(1377,819754099772031030),(1378,16309305557),(1379,133606435250389),(1380,120960977551507),(1381,9187564045425740382433),(1382,1630361895557619754),(1383,8670987648019666911370),(1384,86871082655759),(1385,8966176092744169734348),(1386,1121529913046163637),(1387,11142342353119804006414),(1388,8043744303020015943879),(1389,127008761233447),(1390,13651113095330338922551),(1391,1950085030084952078),(1392,1008921229120831632),(1393,1121528813870399654),(1394,1414162722278776874),(1395,67707778714526292569571424),(1396,98416425255046),(1397,8966135548799832473746),(1398,1711431637256339501),(1399,1035946125889290374),(1400,8486488680432355401862),(1401,1094498968963571890),(1402,8892389114798990295216),(1403,73450582456316567458594962),(1404,3367548648892260790728930442054176270729756678),(1405,13651113095330943262770),(1406,129207784546474),(1407,8043748777478558138458),(1408,8523413684433464967302),(1409,119856968769626),(1410,16711401567),(1411,8412701704141543784598),(1412,1657386792259026961),(1413,1008885488952279121),(1414,123154966773785),(1415,68915413320611904489603206),(1416,1090003059340124272),(1417,1116992770998689846),(1418,827016490277817630130642173966),(1419,51681006338090),(1420,8929251051358054056050),(1421,1099011914909573335),(1422,1035914781552861214),(1423,810742502202261534),(1424,130307833077932),(1425,1085496168627437740),(1426,990912328102273181),(1427,1094503917571063974),(1428,1094503917638443174),(1429,127008760971335),(1430,995415378779332754),(1431,1053962723422060682),(1432,123159598211216),(1433,8892375604000980631728),(1434,224308023312483),(1435,1044962122311319761),(1436,1504261105521393734),(1437,8966153565944704819334),(1438,247615514129579596624601300998),(1439,1053929181807484958),(1440,4219186909172772639737895221051422),(1441,1085496717980590253),(1442,990912328102027403),(1444,8892141388778314014750),(1445,1121528814205984944),(1446,1896078671618916402),(1447,481936843349909530),(1448,8892357580805304320145),(1449,990912328639144093),(1450,13355929156955920621615),(1451,981871586695684126),(1452,8412710711340798935190),(1453,5829819707764255350814),(1454,9187573052624927580329),(1455,73448811005867911578877978),(1456,1612345298024849446),(1457,1040418382992457758),(1458,1121529363692978356),(1459,1508732266602610702),(1460,1396179110363324438),(1461,51682013134862),(1462,1094495120404078731),(1463,121506236194840),(1464,8412526040113959207050),(1465,6862837372593321107471),(1466,75264524642109965081100456),(1467,1008926170479853643),(1468,564555065922452710034360025104),(1469,711654509138894875),(1470,1035926881885814886),(1471,3800452647788931833898),(1472,9150620988537844391975),(1473,8966144560948835467414),(1474,8966167083895043580058),(1475,100949106390486918950674463),(1476,1396163716931960863),(1477,1008893184392421391),(1478,1360181098931675174),(1479,11437247068317056942099),(1480,1080965627274182828),(1481,13355951674954057474095),(1482,837769598330101899),(1483,72543223806133316550246540),(1484,126454441640038),(1485,12322888963682485272590),(1486,1067467472507117710),(1487,846763051944345693),(1488,113652604392411076950990896),(1489,1914089222441812010),(1490,70126220951324129169359015),(1491,1121530463808970936),(1492,508965588342390826),(1493,1085497267669303441),(1494,21476286523),(1496,1026944420635943057),(1497,14362001439),(1499,8966135553199758000274),(1500,14362730582),(1501,224307486441571),(1502,1121528813669064924),(1503,990909028627619980),(1504,1026944424863801489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c437585130e99 0x80400a86290c6a 0x1bbc12782d7040e 0xa2c14888c30d02) (w 0x2494489869b0526 0x19160e2831b11d2 0x1d8420486f315e9 0x97c134826710d2)) (q (w 0x1b0c569474d90c6 0x217e43187a78a2e 0x29c37682070c6d 0x262c28883010386) (w 0x2a04149891516d2 0x2a063f3884d10d6 0x21944ec885f121d 0x1a04465871d1502))) (q (q (w 0x1d3432288e90d36 0x213443087e7061a 0x202c18d886d0aea 0x217e41c88231772) (w 0xa2451781af1399 0x2bd612783010376 0x6b42dc854b1039 0x7fc494855d0b26)) (q (w 0x145c42f886915ea 0x232c38e89451502 0x1a8443288c30d02 0x1d3447486450d36) (w 0x1f9c430884d0aea 0xc6c186880b1046 0x191643688391772 0x184c31285971299)))) (q (q (q (w 0x1c9c39c828b0bf6 0xc6c4638b171192 0x217e1e7835a8d43 0x16aa461c5c71286) (w 0xe442e580a3048a 0x1a8448789a5071e 0x10243798aab0986 0x97c13382610ec2)) (q (w 0x714477886911da 0x8243f38863109a 0x6e45aa424590ce 0x18d431886eb0b32) (w 0x2b9414982910c52 0x232c37f86650602 0x23b434d81c3037a 0x1996104831b11d2))) (q (q (w 0x171c379885f1555 0x21a43b0820f0812 0x199412f826904ce 0x1914433824510ca) (w 0x218c430884d10da 0xc3440588230fce 0x14ea122c8391772 0x18d4375851307ba)) (q (w 0x1a0437782d7002a 0x1a6c10382930522 0x23a447689251226 0x21340e2831b13b2) (w 0xf763a685750fce 0x89c30185670ca1 0x145c0d4849b0a86 0xa4c148886b0c6a))))) (q (q (q (q (w 0xf40dd81c3037a 0x23b41808ae5060a 0x1f9c430884d0cd6 0x1a6c465831b1046) (w 0x145c389403d91d2 0x14442fc85d88c8b 0x18dc31a86ed0352 0x2da40e181bd014e)) (q (w 0x21ac4c58293122a 0x7fc10382010c8a 0x232c38e8923007a 0x23a434d869d0d02) (w 0x208c3f38861109a 0xf7443285750636 0x172a01ec8230e9a 0x12541e783d1003a))) (q (q (w 0x1d84204850b1362 0x97c134826710d2 0x714332401d90c6 0x219c104801d11da) (w 0x21341868245007a 0x202c41187e710c2 0xb4a00ec8391772 0x46c08f403d837a)) (q (w 0x70c0de89bc814f 0x264a08dc201040e 0x6f44b4411f8412 0x13944d842458386) (w 0x804127430d8a16 0x17e6204850a87bb 0x1f1a322cab106b5 0x115c461466581ae)))) (q (q (q (w 0x132409189308cd7 0x1a8619c87c68d03 0x1a02389c51714e5 0x93a340c123122e) (w 0x1c76473866d04c6 0x1d36119823f0b19 0x171c2e485a71495 0x1d862008b508b4f)) (q (w 0x82418045a78b4e 0x202e031809e8fcf 0x1722411c50f0bb9 0x151a41cc561080e) (w 0x263c2bf485f8706 0x532432c50f1432 0xa9c53c48678672 0x21b61cd898c90d7))) (q (q (w 0x1a8600e8bb30d41 0x230e27189bf0619 0x151a3cec79d0535 0x193409648ed86ba) (w 0xd1c236412d8c5e 0x2b43ce48ef8686 0x1324311479d8336 0x16962d2858c9227)) (q (w 0x2d2a492c3651305 0x1dba4b4c2430476 0x271a1f9c3f307e2 0x6ec476498d8992) (w 0x35c06c877691db 0x345b8499388c6 0x1c5638a85bc938f 0x226a48fc1c5123d)))))) (q (q (q (q (q (w 0x9a44434a4b927a 0x7141b2809c94f3 0x2bd644d8b189503 0x172258cc0710ee1) (w 0x9a4505456d8ada 0x2d1e1cd87429417 0x21525a8c4c90ec5 0x2dc61a3884f12d6)) (q (w 0x12b425480af0c51 0x2ebe03c807507b2 0x2d9e0e28b671735 0x18325dac2890d75) (w 0x259a5dcc5250a42 0x9f44054bc3823a 0x240078b789017 0x1bee16186fa96f3))) (q (q (w 0x56a5e2c06502b5 0x4425e3c4df0196 0x25e44554bc98192 0x2f2e0f580a092f3) (w 0x26a337c66f05b1 0x14345954bcd80be 0x2f3e14986ba9657 0x4a6317864d0251)) (q (w 0x18be0c781950ea1 0x141a326c50d0a75 0x106c2554bd187da 0x714060441b895a) (w 0x2f4e4d4815a8183 0x34004800f0dcd 0xa4c20e85dc97ab 0x7be0f787fc97af)))) (q (q (q (w 0x56a3fec4c910ed 0x23fa5ecc32d0482 0x191a5edc3e907da 0x191e23584670156) (w 0x10743de81670955 0x4841d084ae97bb 0x7dc11989c68743 0x14de0e2853697bf)) (q (w 0x210c42388c51095 0x212c10488aa97c3 0x2f960ee8a2e97c7 0x25aa5adcb5b0fa9) (w 0x8244544be7882a 0x23643b74be9908e 0x267246cc75d0eda 0x64c3c94beb8e72))) (q (q (w 0x61c0c9877697db 0x2f5644b8bd497df 0x1d8a5bcc76916f1 0x151c4214bf180e2) (w 0x13042f18a0497e7 0xd5424f4bf5897a 0x2fe64ed88ac97ef 0x22ba2a0c5290a81)) (q (w 0x8842c84bf997f2 0x340048b0e97f7 0x2ff62a58960961f 0xe0e23b8383093d) (w 0x266446386190425 0x84e1f8854d11a2 0x273a30cc3f10fa9 0x1c52015c02b08e6))))) (q (q (q (q (w 0x2c4457d44738a9a 0x287a38ac8ad1152 0x281452f4afb8b2a 0x21e25ffc355074a) (w 0x24f45c14c01933a 0xe2601c437028a 0xe3604c809f071a 0x18f20fdc1fb0725)) (q (w 0x14a45c2439381e6 0x264e16789928c7b 0x2e6a107c353041d 0x13ec1d04b8589fa) (w 0x13ee1ab87308743 0xefa398c4fd170d 0x148c38643bf8a42 0x233e0ce88ce8e1b))) (q (q (w 0x46a32bc5230cad 0x66c4de411b8336 0x169e0da85a6937b 0x2852540c4fd1501) (w 0x13e45b54a159282 0x13de27b8bdc96d7 0x1a025c3c4f9175d 0xd4c150468189e2)) (q (w 0x13d627a8bd08543 0x233a55cc4f91571 0xc6c48048cf8a4a 0x19ae514866a9203) (w 0x26322d3c27d0b4d 0x1b0c5ff44f189e2 0x106e27c841a931b 0x228a214c4fd0851)))) (q (q (q (w 0x279a38ac8af0e2a 0x8e44e34b9b9302 0x2f4608c87b2975f 0x25325eec5951109) (w 0x165c2cc8419051e 0x143c5aa8aa90bb2 0x255c4fa87050be2 0x1bcc24e4597921a)) (q (w 0x1f540bb87b4893b 0x1bce2468aaa82ef 0x1572477c8ef1099 0x46443a4bff8486) (w 0x276c5354c058f62 0x1e4a535cbf912c2 0x1a944d7417782ee 0x10dc25b4c07886e))) (q (q (w 0xffe1ff89ae9813 0x1d12605c39b0909 0x40e74c0d8e32 0x66c32a88e70cc6) (w 0x2dec08a87c88003 0x303e0d0855c839f 0x93a608c3f11709 0x64c3c0424f84d2)) (q (w 0x305619c87d49827 0xce43e84c17830e 0x19e62a686789833 0x6413481871832) (w 0x44260bcc17066e 0x9a433c4c19818a 0x63c0c387988cf3 0x30760c387d09837))))))) (q (q (q (q (q (q (w 0x4d460fc1870d31 0x2a245774c219836 0x61c19c87d89513 0x6742ee4c17982e) (w 0x10744114c238336 0x30964c08aee9047 0x782613c3c3075d 0xcec00c41e1927e)) (q (w 0x7860f082e2927f 0x30a605e80bf0bd9 0x30ae0ca81930e9d 0x13c2616cab90fa5) (w 0x1f5c3e1896f0636 0xce419881870f92 0x306c09c8c20985f 0x16644a689609843))) (q (q (w 0x71c13083dc9863 0xd9427a86470e1a 0x17f42fd83bd1862 0x141c18d84f10c4a) (w 0x231c39c86df16ae 0x189c33a890d1232 0x1eec3e287c90076 0xb3c35081870f86)) (q (w 0x30745f781030b5e 0x2a262648a8887bb 0x82408f85990e39 0x19342c3471d8636) (w 0x23dc1ca81c706d2 0x2bbc20a84f50952 0x17ec2c9871d0fa6 0x13c431281250bfa)))) (q (q (q (w 0x17345ab831b1512 0x268c46387390dbe 0x24ac3138675121a 0x1f343e4803b1432) (w 0x61c3e187bb0f8a 0xb3c60f83dd01f2 0x49660e8bef182e 0x298435043dd8672)) (q (w 0x31406184150876 0x24641ee82a701d6 0x306c60e8331121a 0x30bc19c801917de) (w 0x496610812487bb 0x2f405f88130c21 0x644638727024a 0x49661783dd0672))) (q (q (w 0x19da1eec18f0dd1 0x193624388c1074e 0x71c29d85cf0c21 0xec1b284670c8e) (w 0x191e0c387bb0f8a 0x268c323864d0d41 0x231c48687271232 0xcc40c387cf0fae)) (q (w 0x40c60d82cf183e 0xce400c8c1d17de 0x89c5294647824a 0x134426985930e1a) (w 0x165c50e86210fa6 0x25bc306831b0aa6 0x1c9c3dd87c50b5e 0x1f0c00c88c70e72))))) (q (q (q (q (w 0x134457886a089a3 0x3ac19881870fae 0x2fbc60b851b0c8e 0x13460928339183a) (w 0x13041d585190e89 0x10dc52e86a089a7 0x17c5e384d3082a 0x306c28185b717de)) (q (w 0x3ac54d44d3983a 0x134c60f843d054e 0x306c5f784d10662 0x307a268c1250672) (w 0x306c268813b026e 0x139a092c1250672 0xcdc09244d18e32 0x134e0c387ce824b))) (q (q (w 0x154e347831b0d01 0x1a822cbc48102e1 0x14043e4464789fa 0x1a0619c864d89f2) (w 0x1f3a38ec9af02e1 0x14043e848138a02 0x298628087d494bb 0x1c72544c5010eed)) (q (w 0x5c421b86a5127a 0x16343a682228e3b 0x2bc60038b9a9537 0x25d25cdc4f90ec5) (w 0x140434c495d92ba 0x1c9c5d08340982f 0x1bdc37786a30e22 0xa9c21d85ec8ddf)))) (q (q (q (w 0x1bde28087d2854f 0x2312610c5010fad 0x24d42f8868312e2 0x5c2341c1710902) (w 0x30be40989718dae 0x30c61aa83c514bd 0x30ce294852b0b81 0x5261d381490979)) (q (w 0x1f0a2a0c541132d 0x142c0b849978a02 0x30de13485b8986b 0x5c440986d71869) (w 0x1a06340833910ce 0x1d4a27cc4f90f51 0x10140c888678a02 0x5c424184791512))) (q (q (w 0xce4409814d0d02 0x1a0428087c08d03 0x1c9c20a85da8a03 0x5c44d786110d4a) (w 0x12dc20a89b48bb7 0x120423c8935116e 0x3084409814d02e2 0x26d652289e48d4b)) (q (w 0x1a0c237854114b9 0x10540a681710902 0x145437b8c2114c2 0x5344da842b137e) (w 0x1a0e0b88c351026 0x1a1433a8ad115ad 0x18440ff821d0e66 0x2984433858d132e)))))) (q (q (q (q (q (w 0x10141e582930be2 0x1a9445b8935137e 0x5c42408479135e 0x14046108813029a) (w 0x23a210ec683186a 0x1a0e138829312ba 0x291a10ec21d0c99 0x2f416a8c17019e)) (q (w 0x18442f785e90512 0x1c24381868b0e56 0x190c53045018a02 0x24f40b8850113da) (w 0x12ec25b8059072a 0x143428c821d086e 0x24d44f283550e8a 0x53410e84370dee))) (q (q (w 0x19964c986648a03 0x872280cb050a01 0x19340a685010e3a 0x536326814d185e) (w 0x1eba10ec18d0e9d 0x13744d285018316 0x5c42418b6f02e2 0x120c0c58b6e8c9b)) (q (w 0x26e44d784e509f2 0x13e661a864d02e2 0x142a326c3550d6d 0x270c4878685934a) (w 0x7227cc17109f2 0x6443a8401d89fa 0x8743ba46a58316 0x1dbc0c88792843b)))) (q (q (q (w 0x6940d58c0e8d6f 0x1b060a286c08357 0x13e627c847f02e1 0x53237bc3350039) (w 0x1a0437b4703866a 0x28e227cc4f9029a 0xc9c4ce46f784e2 0x13f627e87848e3b)) (q (w 0x6dc0d882f31281 0x204e2af8a508e67 0x157c2a181eb08a9 0x14240b8445596ea) (w 0xffc5cd486789f2 0x243c27c81710322 0x120c4e049359372 0x243e4878171126a))) (q (q (w 0x1b9a4a0c48302e1 0x26d209fc13f0286 0x5c41c48437134a 0x190a0a1c90f09f2) (w 0x13e40b88403134a 0x11e420286b68807 0x13e40b884030906 0x6443c64403921e)) (q (w 0x225c20487691282 0x100e27c81710806 0x1ade3b881910f29 0x268418d82710eb9) (w 0x1cbc49189450c42 0xf9c2f886110e52 0x243a394c59509f2 0x250435b472f92e2))))) (q (q (q (q (w 0x1db434188448d6f 0x1a0e3948681105e 0x1ca648788f902e1 0x1a0c3b9818d0f71) (w 0x1adc39481470266 0x26d420a842b080a 0x13e40a681710e5e 0x50e2018143121e)) (q (w 0x223a341c3891349 0x298c1498721103a 0x165419a833b1082 0x224c58d8af50be2) (w 0xd5c294889f1056 0xd4c0d8852d036a 0x100c0a181b70a4e 0x243c0a6868102e2))) (q (q (w 0x1a0400e81710902 0x100e4d2864c8287 0x191a0a1c7030285 0x24d44e045978b2e) (w 0xe9449e89ae8d6f 0x50c0b88c09086e 0x1a0443386b7003a 0x11e420286a4803b)) (q (w 0x5340b888f90266 0x191c43386b709f2 0x12ec05a80cc82e3 0xcb4280813302ba) (w 0x5c40db81b506b2 0x5c643386b7029a 0x17c43c685db0285 0x1a043bf82930f2e)))) (q (q (q (w 0x5c427e87810f2a 0xcd42cb86b7003a 0x1c0c3238941029a 0x50e352821c803b) (w 0x5363c0818b0f45 0x1d420b8cc0110ed 0x1e3210ec18502f6 0x1f4a06ac82b01aa)) (q (w 0x247a27cc7c912d6 0x20bc45084fd80f6 0x2212280c01d0fa6 0x6543b14597830e) (w 0x191e0ca876c8bb7 0xc6c2d889091339 0x21bc4428b770f96 0x61c3e445b1910e))) (q (q (w 0x1a962cb87d28d03 0x1ea2242c2690909 0x1eca35bc7c902f6 0x6043ba470382f6) (w 0x46419089f28e43 0x25843dc4729803a 0xe6c394472f803a 0x2ae417e899c8ea3)) (q (w 0x1c1436687390afa 0x16544fa88db118e 0x64c3c8457d803a 0x5c618d817090cf) (w 0x5c239fca770e7d 0x5c600e8879149a 0x1f541f8873f1339 0x1a9400e831b030e)))))))) (q (q (q (q (q (q (q (w 0x2ed45af473f8a06 0x1c64276488f803a 0x242653f8517079e 0x223a487c119111d) (w 0x250618d893596f6 0x24c24aec527142d 0xd442734917922e 0x27f42544931869e)) (q (w 0xe6c10487e70afe 0x7437f89051196 0x191e323888492e3 0x264e6158b0d0f11) (w 0x9524cbc123111d 0x19c600e81c50ce2 0x13424dac68110dd 0x134653f8517079e))) (q (q (w 0x1a6c34e88cb122d 0x1fd61e487f48d3b 0x2212465c50d1819 0x15c248bc01d169e) (w 0x26e627383c9079e 0x27a22bec39b0af9 0xad430449c1803a 0xc0c40b86228c13)) (q (w 0x22ac27a83f8902f 0x148c44287f71152 0xc8448749c38c4a 0x1a7600e869c921f) (w 0x21d435883610081 0x16742fe8a7f0352 0x188c1a583ef0b26 0x1af44ef83f90c4a)))) (q (q (q (w 0x286446d86a31246 0x213c2ba84c30c4e 0x7418d87eb10e2 0x1d42020c87d10f2) (w 0xbdc45487b517d2 0x26744b8873886c3 0x1ac659f87d48b3b 0x1cbc47481190d39)) (q (w 0x19ac2a5825f0636 0xd5c48484c313fe 0x2f42397c45709da 0x23a4480869d0b2a) (w 0x1cbc1b0831b04d2 0x1424261833b0032 0x250400e89090902 0x62c3d443618986))) (q (q (w 0x120c1b0869d8f0e 0x14a4370893c86c3 0xd861b08a910a4e 0x1ed2370c47f0e81) (w 0x2762397c7930316 0x1d0619d801904d2 0x120c3978751803a 0x1c860bd87209213)) (q (w 0x1b8418d89091269 0x13b41ab83cf0d3a 0x120c28484570986 0x2574449436186c2) (w 0x21cc49e841512d6 0x130c1b08a9109ca 0x13b600e89d886c3 0xf24335850984be))))) (q (q (q (q (w 0x1a7622b836109ce 0x98c45788cf0afd 0x16542cc839b0412 0x188c31289c311d2) (w 0x263c49188fb0d46 0x236c3138b710636 0xcec00c852f1432 0x1cfc2d846e1803a)) (q (w 0x130c34e86e10b63 0x1f6234ec36109a2 0x1702370c88b030e 0x5c400e887d17fa) (w 0xf24261869d10de 0x134422b84e7079e 0x2f74443469d86c2 0x221c2ce88848e7f))) (q (q (w 0x25c45f58bec8b3b 0x167618d859d10ce 0x24fa0b8c17110dd 0x28ec2d881710b3a) (w 0x130c268869d0912 0x115c27383c906ae 0x22120b8c01d06c2 0x22822bec8870afa)) (q (w 0x25ac00e88a90426 0xc6c4e0457d8afa 0x15c42be88af1156 0x1f404081a28afb) (w 0x44c2f781750bce 0x1a042ed88170c46 0xc6c50c868f1246 0x11c421d857d10de)))) (q (q (q (w 0x7428c8745082a 0x220c52d88868347 0x88c2c6457d803a 0x1c3419d807d044e) (w 0x189427a81750ede 0x23ec08981950bf6 0x223c27888571246 0xbdc4cc8a1911b6)) (q (w 0xc6c2be801d0aea 0x22bc4cc888a8afb 0x3cc2b8857d0b3b 0x15f622b849f0986) (w 0x16c618d89970f95 0x84c50c85530fa9 0x1b842b885b1183a 0xd5c261857d003a))) (q (q (w 0xf0c1e783c9076a 0x84c2b880408427 0xd5c49884c30346 0x115c27383cf0792) (w 0x1f9a020c17106c2 0x105414484a9120e 0x188c2f785e50bce 0xc6c1cd89710e72)) (q (w 0x25aa0d1c01d110a 0x13c43c885ef0452 0x14640d1831b0326 0x5c400e833b0032) (w 0x130c1b080410912 0x1e1c0c9886e8347 0x10424483610346 0x1f2c0c087888347)))))) (q (q (q (q (q (w 0x68c114cbef0427 0x68e020848906c2 0x7fc12f8b7f104d 0x163433583390032) (w 0x221a278c01d0676 0x7444184f10e82 0x7fc5bf877e89e3 0x19ac2c6833904be)) (q (w 0x2fb22a9c01d0f1e 0xcec00c85531332 0x7424484c30326 0x5c402081a309e2) (w 0x139c1e483cf0786 0x84a0b8c45706c2 0x12240b88bef0912 0x21b2020c3610082))) (q (q (w 0x60c3ea41718b2a 0x27b20d1c9990f26 0x7446343618736 0x6c4294881c89e3) (w 0x219c44245538a4e 0x1eac0bd87ca8afb 0x9ec41c45b19836 0x1a760c787a88bb7)) (q (w 0x307a386c2690681 0x2dec181474180fe 0x24f45f388928fcf 0x26640c787b4902f) (w 0x219e28683609073 0x1c843bb818b0f31 0x263c2f7873c8e43 0xe6c50c8afb12d6)))) (q (q (q (w 0x13a4241814c8e7b 0x120c390486d8082 0x13a44368335111f 0x1cf600e873c89d3) (w 0xe6c3d987bf0fa5 0x19c23dfc01d0952 0x7143ad486d80f6 0xd5c51d49078ed6)) (q (w 0x24c422b849f09ce 0x24d6199883a9213 0x83c1ad83331081 0x1f0a49ec4e309ca) (w 0x20f449fc1870676 0x104274893d1283 0x25c66198a3a927b 0x2afa49ec3331279))) (q (q (w 0xcc42a94997841e 0x138c272820f06b6 0x9f413f89b29387 0x139c1e4890893b3) (w 0x265a484c4570912 0x27fa4cbc9c31082 0x210442589a917fa 0x115c30449c3803a)) (q (w 0xa240e185e90f3a 0x59c0908a3d05ae 0x105455c83350f96 0x24344b5892b0c76) (w 0x214444288271432 0x265c4e185cd0986 0x22ea304c01d0032 0x2bc46088c9076a))))) (q (q (q (q (w 0x24ac36f8ab909ea 0x1f3450c88c712d6 0x118c0c387d30fb2 0xcd427ac01d17de) (w 0x173426185530c12 0x13a449e80411386 0x182602089c30662 0x20ec43783350d01)) (q (w 0x265c48486091177 0x18262748041127a 0x2212484c96b1089 0x25ac2cb493d92d6) (w 0x13a440b8a908b2f 0x165c27c48178986 0x10544848817066a 0x1c6402084c30e8a))) (q (q (w 0x1d722cbc6090a32 0x20f43fa827b032a 0x1c64020848109ce 0xccc2cb86090a32) (w 0x20f42448c12902f 0x165c0208481132f 0x26524f2c3351387 0x24342f6863b0512)) (q (w 0x220c413893d082a 0x1f2a49ec01d0a32 0x74441882709fa 0x24f42448bee89fb) (w 0x165c24088170986 0x270c19889e50c12 0x1554118873a8b2f 0x183c50f86230536)))) (q (q (q (w 0x179c4e685ef056a 0xb4c16b82890152 0x71449187270c76 0x209450c88c7121a) (w 0x21f4199880d0662 0x1fac43885cd0986 0xad600e88751076 0x165c15a84811175)) (q (w 0xad602086090a32 0xd8430f8a07119d 0x24144a287050e72 0x270425483250db2) (w 0x165e00e85950736 0x741f88a770e0d 0x182446583608c13 0x165c20a8a91107a))) (q (q (w 0x210442288471096 0x227a304c52f0986 0x165e44988970b2e 0x2a42307c5271521) (w 0x105429784c30b2e 0x138e271860f0e8a 0x13d4442873d110d 0x1734261833509eb)) (q (w 0x13a415a860909c6 0x22a22cbc5270082 0x173427a460f87e2 0x1c642738357066a) (w 0x130c30484e30b2e 0x138e15a84e90082 0x13d61ba81d90a91 0xf941f1839b0c1d))))))) (q (q (q (q (q (q (w 0xcd41144597803a 0x138c24089970912 0x21cc54844e38082 0x18244cc886e8c13) (w 0x13a427188790986 0x130c48444e3856a 0x1d1420a83330c13 0x10427185190e32)) (q (w 0x140413488a88c1f 0x183c198801912d6 0x105430483350986 0x138c28c87190e8a) (w 0x140600e8041056a 0x1ec134891f1049 0xccc3e4880d0662 0x7443a8879066a))) (q (q (w 0xad402085011076 0x130c39e450189c6 0x1402304c847108a 0xccc304460f8902) (w 0x68a30fc2b50082 0x187c49e83350912 0x10428086090986 0xcc415a84e30c1e)) (q (w 0x140602082b50c12 0x1f22304c041126a 0x209419a891f00f6 0x20ec134801d0662) (w 0x182440688750082 0xad4271850110f2 0x138e4208a90856b 0x2502280c1870f85)))) (q (q (q (w 0x10427484e30082 0x182654884e889c7 0x26e2307c0411082 0x24c4420861f88ae) (w 0x10415a860f09a2 0x1b6433c88468db3 0x183c268883d1086 0x138c00c884b056a)) (q (w 0x1fa2271c01d0082 0x138a307c3cf0786 0x6143e846798666 0xad44ae86088db3) (w 0x187a274c4e909ca 0xad427484d11262 0x187e60e88828c13 0x1f02383c01d132a))) (q (q (w 0x1e7239dc827030e 0x6ac1a280450026 0x105421d84a90956 0x17342f782b90bd2) (w 0x16744648707003a 0x1cec2c682210612 0x286449583350986 0xf0c00e890d0c76)) (q (w 0x10422b84e7079e 0x182415a84d109c6 0x139a255c67909d2 0xa921abc35706b2) (w 0x12aa152c45108ba 0x138c27483570662 0x2e3222ec48106af 0xf3c3fa858d04be))))) (q (q (q (q (w 0x266442344ab8786 0x24fc00c81c50956 0x74421883d0986 0x10440f86270cea) (w 0xad4268845709ce 0x13f2255c01d08ba 0x97c19a848917de 0x139c30780190fea)) (q (w 0x71441844e3803a 0x68c10944fd9146 0x138c26183350912 0x134422b84ab06ae) (w 0x1f520d1c2b508ba 0x84e451883110da 0x1cb4002847103c1 0xbac4d98223053e))) (q (q (w 0x161c2c6874d0ad6 0xf3c1e187f50b82 0x115c19b84e70792 0x117426883570082) (w 0x26620f0c2b50346 0x20f40f088470986 0x68c198845d0082 0x10427488ba8347)) (q (w 0x7448640418346 0x1e640c687528347 0x1ed40c7888683c3 0xbae355870a856b) (w 0x17021abc01d0de1 0x8740f0445d8ad6 0x87600e846683c3 0x12b20b7c01d02dd)))) (q (q (q (w 0x742544467803a 0x12a600e850688e3 0x11b2235c01d08d5 0x74234446d803a) (w 0x12ae00e84ae88d3 0xf8a1f0c01d07c1 0x741ef43e3803a 0xf9600e83e487bf)) (q (w 0x28f2256c01d13b5 0x7451f44af803a 0x138e00e88c889a3 0x2862274c01d0c4d) (w 0x7446d4507803a 0x167600e89f48ad7 0x2a7a304c01d1469 0x740464627803a))) (q (q (w 0x19e600e8a0e811b 0x2c5200cc01d0031 0x744ca46ab803a 0x1c1e00e8b168de3) (w 0x272385c01d13ed 0x74554409d803a 0x1cf600e88d08e5b 0x2872339c01d0ce5)) (q (w 0x7435d479d803a 0x1fae00e8ba88d77 0x290208fc01d023d 0x74432480d803a) (w 0x203e00e880e902f 0x2d9a432c01d123d 0x74513486d803a 0x231e00e8bce9177)))))) (q (q (q (q (q (w 0x29aa464c01d14b5 0x745fc48cb803a 0x236e00e8afa91a3 0x23ba482c01d12c1) (w 0x7409248ef803a 0x7600e8472824b 0x2004239c6cd0ad5 0x243619b80189003)) (q (w 0x28ac235491f80f6 0x35c33287c0926b 0xb6e16d86e481af 0x1ca2332c527137d) (w 0xcec00c4729899e 0x24fe24889a4927b 0x1f5a4a0c36516f9 0xcd4424495d8676))) (q (q (w 0x265602f815a92c3 0xf8a4cbc3330031 0xf8a4d9c2531462 0x102a476c25311da) (w 0x2bc4b349b98782 0x15a42e449678892 0x158c17486ca8ad3 0x8fc4f746cb83a6)) (q (w 0x168c5a549c3861e 0x6a418a83408b47 0x70c10082070c6a 0x19d41298251037a) (w 0xb1460c49db8d46 0x574031808f065a 0x269a4f2c0c502b6 0x22b44a189e50fea)))) (q (q (q (w 0x13a44ed825f04d2 0x294097817500da 0x1ffc42c88991136 0xcd442483391066) (w 0x6543b8833b1036 0x64c3ca818f0f6e 0x1b723fac1870fae 0x1b7a4a1c08100fa)) (q (w 0xf9c4f2c4a909e2 0x17043958a9c93d3 0x1f742c9869f1162 0x97c032890111d2) (w 0x226c4f480a10136 0x1d8404d469f9092 0x1a7e264869e9203 0x22b44f4c26909d9))) (q (q (w 0x1b7443d80310d3e 0x250c0ba81310266 0xcec424881b0fea 0x1edc0ca8771066a) (w 0x1f5c0c98795031e 0xa44122469f830e 0xb5416b8315062e 0x13a4351868b0682)) (q (w 0x33c3ff88591132 0x3a407786dd0076 0x61c3eb81930f2a 0x91640d88ad04d2) (w 0x1fd608280cb1201 0x1d843ffc1090135 0x1fd40ad84571136 0xcd419d8849048a))))) (q (q (q (q (w 0x250c36e805f0262 0x20cc34f80e901de 0x1e543db87710672 0x64c0c781950fae) (w 0x5ba122c89b030e 0x18fc2b5469f80f6 0x26a405146dd82de 0x25e04b81628feb)) (q (w 0x6ec29985471149 0x2c641298b0907c6 0x27e2299c77104d6 0x6343db883389ca) (w 0x1dc412288891136 0x21244f4881a90b3 0x5ec3eb83350676 0x222444d8bb10f6e))) (q (q (w 0x1fe2424c859048a 0x171c2e0825f0a96 0x125445889f9079e 0x2ec43db8409064e) (w 0x9144448849115a 0x141a3dbc8591136 0x43405147f99246 0x2f02424c06502b6)) (q (w 0x1edc12288891136 0x21ee35184e890b3 0xf8c2a5835d0a65 0x1c4448888fd0e6e) (w 0x22b458c84f10b3a 0x142c1f389f907fa 0x1edc12288891136 0x6143eb833b1036)))) (q (q (q (w 0x25721fec8590ee2 0x14ce1fe87950302 0x22b4204866b0bf1 0x97c299881b04d2) (w 0x6443b882451112 0x2582122c3fd0f2a 0x1f5c278869b11d2 0x9141fe87950302)) (q (w 0x17c098815a848b 0x14ce0d7857287fb 0x182239bc3910071 0x18ec5c447718412) (w 0x1ede49584aa8f2b 0xd5a40dc8d507c1 0x10742554859883a 0x8ec12080a29113))) (q (q (w 0x8c411683049137 0x8c6202850a845b 0x222452c3391061 0xeba456c1750676) (w 0x14642ef48b18016 0x24064df85c091ab 0x19fc4218865103d 0x250e20e846c8cff)) (q (w 0x25762c383c10d2d 0x243a4b0c9450b39 0x28ac236490f899e 0x5bc23283e493e7) (w 0x1c0428349f58d7a 0x12ac1d08bc28e03 0xd7c49584cd0996 0x5b4283896b06ce))))))))) (q (q (q (q (q (q (q (q (w 0x147c39643a18736 0x6742bf44cd8a4a 0xd0c1d049f78332 0x27dc20e816d099a) (w 0x5b61cd8507131e 0x12ac0b783db08d9 0x133619a87c68743 0x27de04180310141)) (q (w 0x13365d984cd0d41 0x2f124dbc9b70b39 0x2afc37949fd89ca 0x27dc00c4a078542) (w 0x283e0488bd293ef 0x285e03284010145 0xb2a50cc0c502b5 0x6cc14142cb858a))) (q (q (w 0x1c142ce4a1d835e 0x16542788a22943f 0x289e1f8880c9447 0x1be251ac5931415) (w 0x13c446946f983d2 0x28e635e856a91a7 0x2c924dbc39b136d 0xa241694a3b874a)) (q (w 0x16062c084e8947b 0x1c5a51fc7f90c49 0xfac35747179472 0x24d42b54a4187de) (w 0xc6c51f4a4586ca 0x293647f821c947f 0x296e28981c70a75 0x1ee250fca1f0afd)))) (q (q (q (w 0x90c2d54a5d82f6 0x29862f885d88b57 0x2152531c2930c11 0x29ae1a283490af2) (w 0x28fc310844d0bfd 0x17fe27887390636 0x2a5240dc81b0b75 0x9a42de4a778782)) (q (w 0x2a561a788c09513 0x269e0888391134d 0x19aa54ec07b07c9 0x2c243a94a9f9352) (w 0x9a44d04aa98faa 0x2b5e51689b09343 0x2bd63ea86b10b71 0x1aa4a1c3651285))) (q (q (w 0x1cfc61b406b878e 0x16321e3c6cf110e 0x2d5c3e546cf8752 0x16dc09c899495f7) (w 0x1ec3e84b058b62 0x134e26988809613 0xfce1f98b0b110d 0x16da1c5c38b1371)) (q (w 0x1841c648818132 0x123c1794061800a 0x6cc2d38601174e 0x180c5d342f3835a) (w 0x36423542e785ce 0x26e605e81a0871b 0x872585c9190345 0x7644594b0d882a))))) (q (q (q (q (w 0x2c5613d85c883b3 0x2eba586c3651619 0xd5427d4b178a56 0x1b2e13f86ca89f7) (w 0x2a7a58cc3cf1861 0x6b40304a9f9452 0x27fe61989fe80c3 0x1be259fcc330ae1)) (q (w 0xd1c4b346f98a42 0x496305812492cf 0x232a1a9c3531529 0xbcc59048cb8c16) (w 0x1be2179cb4b13de 0xdd40d249ef84c2 0x300c5c184770282 0xc7c5764a95886e))) (q (q (w 0x2bb608c87aa863f 0x1f543e88b1d1265 0x2e7a590c7c70fb2 0x2d3e25584710226) (w 0x20f25afc3c10759 0x16b434b4b679826 0x171c5ef85c096df 0x2dc657e85a112ba)) (q (w 0x5440a5804b02c5 0x2dfe5ec815c8297 0x88a475c12311d5 0xaa42f64b8d972a) (w 0x1440a842a98876 0x221439f89b6972b 0x57c2d84b9b90de 0x1f4446287d8973f)))) (q (q (q (w 0x2ebe5bd88ba9753 0x1e3c3bf81c50b01 0x15e450d83e08b03 0x2ece07680c29437) (w 0x2ed618d83270f45 0x8720a5c14b02b9 0x26442604bc386ca 0x2c5c2c84991897a)) (q (w 0x11fc59f4bc58b0e 0x20b407087d0979f 0x13ae275858c97a3 0x29d622b89a914e9) (w 0x1d925e9c41508d1 0x18be31787ab031a 0x211a333c3ab0ccd 0x168422e4bd987e2))) (q (q (w 0x1cd6301873488bb 0x4f434a4bdd978a 0x1a16249868497bf 0x26ba5f3c5050f95) (w 0x1fe438e4beb945a 0x2afc3cc84c30faa 0x157c53a471d8f9e 0x2fe624a872094eb)) (q (w 0x7825fec3270f39 0xd042c9825f1756 0x13c4491869b0c4a 0x130c193871d0a0e) (w 0xb43e78abf0f32 0x13e42e78360805b 0x141c4c787d30f92 0x269426187d311b6)))))) (q (q (q (q (q (w 0x1f3c3ea802d0fae 0x130c5fe87d88b9f 0x2afc3cc802d0fae 0xc9c3cc48db8f9e) (w 0x625d5c7cf157e 0xe543f48c018e1a 0x2343e1869b08e2 0x26943e485071256)) (q (w 0x2afc3cc84e90c82 0x2eac31285930fae 0xb42e784f10e72 0x23626187cf0faa) (w 0x23420e84810999 0x1f5c4d287c911b6 0x1f5a046c7cf005a 0x29d43ec84c30f3a))) (q (q (w 0xc9c3e7808d005a 0xb63e78abf0f32 0x2afc3cc84c317f9 0x2363eb87cf0fb2) (w 0x11c22e7c7f90c45 0x1ce449586251492 0x1074278850709f2 0x1f2426184810f8e)) (q (w 0xb428d87d7134a 0x2afc3cc8327011a 0x72c2ce408d8f9e 0x152c58e850d0397) (w 0xf0c46a84fb0b0e 0x1f444d28355079e 0x1f3c24087c7011a 0xf0e3e789b1005a)))) (q (q (q (w 0xf0c2f783270b9d 0x1f3c55f87990986 0x2ebc3438ab6864f 0x6419987c30642) (w 0x1d4c3e98071072a 0x102438b8b8507be 0x28921e1c79907ce 0xf0c3cc85710b26)) (q (w 0x1ce42ce88fd163a 0xc9c02087c709e2 0x1f2401687d1011a 0x130c3e78abf134a) (w 0xf0e48787c2864f 0x1e6426185ef13a5 0x1f3c2788739157e 0x1f3c4d280408b9f))) (q (q (w 0x143424d4687811a 0x1f5e499853b0fb2 0x14e23f4c2cf038a 0x1fa43e083c305ee) (w 0x2afc3cc89a50f92 0x1674466802d0fa2 0x173c19387cf0faa 0xa941ad43c3811a)) (q (w 0x1f3c48787c30c1e 0x119c02389bc854b 0x2ebc3f38ab7045a 0xccc3e1832116f6) (w 0x1f043eb81c10392 0x2c741e18019054a 0x1f343e286870f8e 0x1e644d287c90986))))) (q (q (q (q (w 0x1f442b586cd157e 0x19042788739005a 0x1f542ce88cd09d2 0x173c04683270f9e) (w 0xb438e87d2805b 0x21b43b5402d864e 0x9ac436408d8eb6 0xe6c1f041c180e2)) (q (w 0x45c5bd87a284d7 0x27d208ac1151076 0x82445d41178c7e 0xc9e0c28762854b) (w 0x1ec21e1c1850edd 0x14e63da87b90e7a 0x1f643ea88c50fa1 0x68c395853902f6))) (q (q (w 0x173e1b3846a8a73 0x183e3ea817b0f69 0x141c2b581170f6d 0x16ea08bc07b0736) (w 0x26c142468784d2 0x267c0204285847a 0x222c0ca87728e3b 0x1ede0038b3a8f33)) (q (w 0x1f5e10380750ce1 0x15e23f3c0dd171d 0x1d3a1dec3b7077a 0x1da42db818113f2) (w 0x145c61447e98ea6 0x23563618b70918b 0x1e2246dc8e916cd 0x1eaa4e9c775031e)))) (q (q (q (w 0x27d64e981930316 0x2896422850f1085 0xf92524cabf0a15 0x268c4924ab78d7a) (w 0xf9433881a30aee 0x279a59dc3651472 0x124c4d24b71886e 0x2d2c0f58b7496f7)) (q (w 0x46c45d4b7595c6 0x6143ea411b8d76 0x1da45034b8f8ede 0x1da60c081850e9e) (w 0x2792322cac70c89 0x3bc0ba4bab8992 0xb240af40ef8102 0x336005805f019a))) (q (q (w 0x16f25d7c1230955 0x175c43045bd92c2 0x149428f88711132 0xc9e19387c88baf) (w 0x1f4a430c96f1751 0x21c63e887c91046 0x22663cb81810fb1 0x1f544b0c187110d)) (q (w 0x226e44d832c9753 0x2f225feca2b08d1 0xf3c0af42e585ca 0x1eba033c067048e) (w 0x223c2d8424782f6 0x91e12387ce8f5f 0x104c1f781bf128d 0x1ed41b28b851266))))))) (q (q (q (q (q (q (w 0x29c42b887b10a72 0x23344a287a50f36 0x248451941bf8b3a 0x2ae41cd8121153a) (w 0x9140df87b30f7e 0x1af451586cd09ee 0x1eb4123807b0ad6 0x125452e84930f36)) (q (w 0x138a0dfc5b10e42 0xd0419186af0bf6 0x16e42ab84f10d36 0x18821f7c4f10e22) (w 0x1ee2209c3410b66 0x2ffc2c44539895a 0x5040a38af68ae3 0x5d20a3cb83152a))) (q (q (w 0x19923dfc13100fa 0x2a5c57146658916 0x2e942a1488f961e 0x14f405c84769267) (w 0x28ce30a85e50bd2 0x1bac2fb85110e59 0xe741cd863511ee 0x67456687f68bef)) (q (w 0x1c8c2ff48f78332 0x1c1c3a585d10bff 0x1c142ca8ae50af6 0x288c27486410b3a) (w 0x1d2c2ff45d18636 0x1aec0b382d48bff 0xc6c274868b0516 0x1af42bb83de8e47)))) (q (q (q (w 0xf8c00a846a952b 0x128c05784250c6a 0xdf454a85dd13da 0x227442d88030d5e) (w 0x1c142b58a2b0d7a 0x1134283871f0b3a 0x165451f831b1446 0x2be363884b041a)) (q (w 0xd2c1dc850f077d 0x167438285b5015e 0x16542ff874b147e 0x200c13681a91096) (w 0x1c2a057c89d04de 0xa4c4c580af1482 0x13b42e8874b0bfe 0x190444e885b1006))) (q (q (w 0xc6c511844d09d2 0x212c4558595147e 0x25e419d87d8815f 0x19040578ae50e46) (w 0x15ea057c84b09d2 0x25aa1a5c199033a 0x1bca1dfc4cb082e 0x2ef2212c2a1134a)) (q (w 0x19ac28545b5927e 0x19ae25183de8ba3 0xe8620f80db0741 0x7de0fb81eb0a8d) (w 0xcb2363c12302dd 0x23243cb46f392d2 0x1cf2385c78f0902 0x16845e747238be2))))) (q (q (q (q (w 0x12043858793137e 0x1c2e23c878d135e 0x234a455c78d0c85 0x269402082450be2) (w 0x11fc27d854b1156 0x12043cb878d135e 0x1506286854089f7 0x12043cb84ad0489)) (q (w 0x2a4c2378a7c91a7 0x11fc240878d11a6 0x13ee27d870b08f2 0x26dc10188cf09c5) (w 0x1c442ca826506c2 0xd862ce870509e2 0x10dc597830b0bd1 0x2fac3b441498292))) (q (q (w 0x20041b087750f26 0xccc3be852f0f1a 0x12043cb83350eee 0x522185c4fb0f22) (w 0x17bc1858787134a 0x11fc256824509c6 0x12043cb878d135e 0x10dc4e4414989f6)) (q (w 0x1e4c2c989008617 0x183451186210a96 0xc2c12243618f1a 0x11e41b085ef0be2) (w 0x26943c084810f2e 0x13a4320847f0f1a 0x52427887390e4e 0x1e0418d84fb0f22)))) (q (q (q (w 0x23f459c430b8292 0xfd445c859d06ba 0xc843ce43618b5e 0x2afc0208775048a) (w 0x11fc3c688ab0986 0x5243c084810f2e 0x1c14433470b8616 0x2fac3a7859d06c2)) (q (w 0x1e4c2ca86790eea 0xc2c3c3839b0e16 0x11fc3c681490f02 0x52627d87910902) (w 0x1e4a185c5f11445 0x1e3c24087971192 0x112431143618292 0x1764147894d0636))) (q (q (w 0x1ce44ab860d063e 0x13c40d1872d0e4e 0x1de4122850f0be2 0x1e5c3c783b50f06) (w 0x18842c98bce8cf3 0xd8423c89bf0636 0x1e0427887390f1a 0x190a385c4810292)) (q (w 0x1c2c2f78b1b0082 0xd843c086790a32 0x26bc27d87910292 0x1e5a1b0c4810f1a) (w 0x1df233cc48109c6 0x179c19982890b02 0x17bc2f882451412 0x52428c83610cf2)))))) (q (q (q (q (q (w 0x526240879709f6 0x1021b0ca391671 0x129438044fb8d06 0x17c4149879d118e) (w 0x16065938244894b 0x157c3c983f11511 0x151c2a586130f2e 0xf7c28284668cf3)) (q (w 0x22ec19f880e8d07 0x1314263865a8e17 0x19ae33584a8898b 0xf941cd8a5b1679) (w 0x141432d8659170e 0x233433583ed07d2 0x15ac2ce86cd11f6 0x1dd61b28417083a))) (q (q (w 0x1e5e3c4833b17dd 0x1df42b586bd0ee9 0x1e2c3c187790f2e 0x106c12247758f12) (w 0x14341f6850515d6 0x7141ae853b0cd6 0x5d43bf811308ee 0x3f40408339066a)) (q (w 0x10543c58779000e 0x1e5e0e282d68837 0xce4577877f019e 0x13a4345852f082a) (w 0x1e1420d878917de 0x23ec36686bd0eea 0x2fbc2ce88cd0ad6 0x163220dc7891326)))) (q (q (q (w 0xcfc0ff879112fe 0x9541ca839b0946 0x71c1b483e504a6 0x19d439c841b00f2) (w 0x15ac27484f10d7a 0x71c19d877c838f 0x26f20e3c78917de 0x22ec30481bd062e)) (q (w 0x1e402e81ff0e16 0xf7c1f18395094e 0x95601d856b0d7a 0x9521b4c0cd07f9) (w 0x1e0c1ae838707ce 0x1df419a8b670f16 0x4c419c877f0676 0x17c3c48bef00fa))) (q (q (w 0x33212ac9d31326 0x106e09883fd08b6 0x26c04f81f70e6d 0x17c12a841b1352) (w 0x1e3c3c6800500fa 0x2fbc4c989d3038e 0x129c35d42558f12 0x1af44ed83e5067e)) (q (w 0x1cde149856b09d2 0xe6c3c8851708e9 0x15ac35e83e5072a 0x1b439b82450eeb) (w 0x1dec052812f02ea 0xe4c23b835d06ea 0x2d9c3be877f04aa 0x1de419a833b0672))))) (q (q (q (q (w 0x2fbc4e9878b0f06 0x71c3c784150f12 0x3fe07f87be84ab 0x1e403a8bdb0cd5) (w 0x9143c587790eea 0x1af427886df083a 0xb5a335c77d0ad6 0xd7423286790376)) (q (w 0xcd419d877d0cd6 0x13a434581c70f1e 0x1dfc27887270e22 0x274c12a80ff0f0a) (w 0x71e4c9878917de 0x49c4ed833f1175 0x12a212ac075040e 0x12a2263c4c707d2))) (q (q (w 0x18a4262847107ae 0x11a410e801b06be 0x95436f8a2b0d9a 0x95627484f10ad6) (w 0x9a413082630cad 0x16340ff84ed15ca 0xe541cb87910b26 0x27844b58a3f0c82)) (q (w 0x1df4264877909d2 0x71c19a833b16ce 0x1e245f783390efe 0x19ae0328386838f) (w 0xd741b286790f1d 0x33c20a8a9908da 0x164c5d685c68cf3 0x130c4ee8a3f080e)))) (q (q (q (w 0x1c9c51586790976 0x13c42b586a30e22 0xcec3be878d09d2 0x2452203cbef0266) (w 0x28fa33cc29312a6 0x277454787378b26 0x19e412288190986 0x2944ed825f067e)) (q (w 0x5d403680810ef6 0x13a4203868b0c82 0x1e343c587830ef2 0x1dfc099833b0efa) (w 0x236a203cbef0672 0x1e4c13484e90d46 0x1df419a8b67080e 0x3fc0e387870676))) (q (q (w 0x2fbc4e983390f0a 0x1dea07fc9930f12 0x2c1c0ba84390102 0x1c1a203c78d0726) (w 0x17412281ff0526 0x2c8a333c6670756 0x18404c879303f6 0x14276825f04d2)) (q (w 0x101c03e805f0cce 0x1df407f833516ce 0x71c3c381330676 0x2fbc4e983390efe) (w 0x91207fc7891326 0x36441841fb95e6 0x14b437d44078f26 0x17b62f682448ccf)))))))) (q (q (q (q (q (q (q (w 0xc02201c4030489 0x17542f646fb937a 0x9122eac4150a1a 0x1ec363477594fe) (w 0x1dee2b2885e8d8f 0x836106839f0afd 0x9120e0c3f50381 0x9ec2e843f58f6e)) (q (w 0x1df65fc85b08aff 0x91c3c2c02d1781 0x16c43c4c49303c2 0x155c48247b78e42) (w 0x156430d83ee9003 0x1cac19f8ba109c6 0x186e27887110346 0xd043a585fd09c5))) (q (q (w 0x186c1fc84cb0d5e 0x13c434d87391002 0x183c3cd87a50f5a 0xed434286b702f6) (w 0x1edc52e89f9080a 0x1c840f08247091a 0xd0230dc77d0b62 0x1e12342c6af0e96)) (q (w 0x1e24390477d8542 0x9ec0df80188f0b 0x27e41da83cf0b8e 0xa845e084c30eae) (w 0x109424186b7099a 0x1c8412387b702f6 0x7842d8861b0812 0xfb409388fe837f)))) (q (q (q (w 0x21145138846824f 0x186e0c2876a8543 0x195a3abc8e90f85 0x8ec536422f845e) (w 0x6043a74657847a 0x6143bb474f8ea6 0x19ba3a7c74f0322 0x19be0cc819b032e)) (q (w 0x1ede20e85f10e59 0x12aa42fc1231395 0xe82433c121073a 0x295c1f0411d823a) (w 0x22ae03f8a0c8743 0x912469c071120d 0x145c39a48db9252 0x10de21b824491ff))) (q (q (w 0x912158c5cd0561 0xa8c122429f853e 0x180e30182448547 0x9122f3c5e70489) (w 0x17a412245e58bca 0x17ae2f582448bd3 0x181a28bc5170489 0x239412246078b9a)) (q (w 0x14562e6851491cb 0x9122f0c5e10489 0x173415745e38bc6 0x11162e68444855f) (w 0x912216c42d0489 0x10d412244318862 0x10fe2e6843e886b 0x912221c5cd0885))))) (q (q (q (q (w 0x10ec122443d887a 0xace2e682b28877 0x912156c5cd0559 0x173428e46018c02) (w 0x24064cf82448a3b 0x91228dc5cd0a35 0x1d14122492993a2 0x24fe53e82448e8b)) (q (w 0x91245fc8bf0489 0x114c12247198e32 0x2536538824488a7 0x9124a9c5cd14bd) (w 0x173455245df8bbe 0x267e549824492ff 0x9124e4cac50489 0x206412249cb958e))) (q (q (w 0x274657b82449033 0x91224dc49b0489 0x2b541224a09949e 0x29065698244941b) (w 0x2852259c5cd0965 0xaf41224a158b9a 0x1b6e36d8244857b 0x9124e6c9cd0489)) (q (w 0x173458846a98d52 0x295e5758244949f 0x91252dcb6d0489 0x2e0c122463d8c7a) (w 0x29c62e68a7a94bf 0x912534ca690489 0x2a9c1224a7b976e 0x29fe5ae824494fb)))) (q (q (q (w 0x2342465c5cd1195 0x301c12248d18b9a 0x2a3e5fa82449513 0x263238ac5cd0e29) (w 0xa9c122498d8b9a 0x21ae4358244854f 0x2bc2549c5cd1631 0x17346124a958b9a)) (q (w 0x2a9661482449533 0x912020c0410489 0x3024122464d8c9a 0x243e4878244954f) (w 0x912562cb290489 0xbcc12242e785ce 0x2b1e2e68b6485e7 0x9124c0c5cd1301))) (q (q (w 0x1d64122465f8cbe 0x26462e689908eb3 0x91238ec71d0489 0xaa412247358e6a) (w 0x2b4e5ee82448553 0x912558cab10489 0x23141224147828e 0x19163228244918b)) (q (w 0x9122e6c5cd0bad 0x2dc412245d79466 0x1c4e38982449467 0x91227dc4fb0489) (w 0x23fc12247a78f4e 0x23fe5bd8bc0848b 0xba46ec8dd108d 0xe0c24f846f0722)))))) (q (q (q (q (q (w 0x127e2878acc8707 0x9d613b82750019 0x2e8a13bc14913a5 0x210a4e9c59d0a1e) (w 0x57a56ac845013a 0x1d8a571c0b102a2 0x64443787a915ae 0x1e1c4398b030316)) (q (w 0x210c29b881e8f53 0x64c0e34537908a 0x2bae14984ae838f 0xa4c3b84af19062) (w 0x17a42f784e28ee3 0x1de03b816e95e7 0x20d20b7c11910b1 0xd3c5fb4af7895a))) (q (q (w 0xd541d289529623 0x12dc22789529633 0x1e840c7882692a7 0x1dfc0c587a09637) (w 0x2c6e57b8b1b092a 0x1dfc56b817f0eb5 0x20ac2568835092a 0xd32593c7c11636)) (q (w 0x17dc32484710996 0x25d400d80a901ca 0x20a420e87bd12aa 0x40c0b288210fbe) (w 0x27e41da8483099a 0x255c2b586cd1456 0x18342ab873d0346 0x20c427887271626)))) (q (q (q (w 0x20ac5938b1b140e 0x110a1a6c495106a 0x4cc25c815b016a 0xf041e6834d104a) (w 0x27e42468abf1492 0x2c9c41584830926 0x4cc34a434d9636 0x12404880688783)) (q (w 0x56c0ae81750482 0x44c52a888880d3 0x6c06780d300d2 0x28ac366821d08d2) (w 0x116c266856b083a 0x20a41aa844708f2 0xf04412877f0fbe 0x2c6c285882b069a))) (q (q (w 0x2c2c3de401b964e 0x1d6c0c8877e80d3 0x20ac1a6801b0462 0x34e0c8875a8037) (w 0x6c4d4830d15ed 0x26a00dcb1b1056 0x61c413434d821a 0x3c222dc7c10036)) (q (w 0x11c60ba809b00be 0xd02249c94d1059 0x17de12f84cb90f6 0x117e1aa845f134d) (w 0xcd440f801b121d 0x62c3bf88ff104a 0x6343ad817b0f82 0x20ac3d0818f104e))))) (q (q (q (q (w 0x444078873a8f43 0x554238873a905b 0x19402f89f9105a 0x11c63d0882b0136) (w 0x3143f080ef0e75 0x20b43d0805f02aa 0xf344fc87a100be 0xff407841559056)) (q (w 0x20ac08889a90e76 0xcd419643fd8f42 0x26a40af482d8476 0x2a6a43dc7a11056) (w 0x18ac1ad882f0796 0x280419d84c90712 0x21ec0988133104a 0x20b419a881f0636))) (q (q (w 0x3243b088310e76 0x2ec441383fd0196 0xf9c0aa809904be 0x5563d0882b08e2) (w 0xff603e80810fc1 0x2dc39d89fd13f1 0x1e8441580f10fc2 0x2de0aa81110046)) (q (w 0x4040ad845b0e39 0x1f402f805500a2 0x44401180b70016 0x1cea011c1550f42) (w 0x1e8441580b79762 0x55401180c507fa 0x1d845c840238f42 0x56a078c0990136)))) (q (q (q (w 0xb1444d41018082 0x4bc0ba8159141e 0x446087810b066a 0x8c3d0882b016e) (w 0x7cc1628ac2816f 0x13944af80a302c6 0x1e844158ad7080a 0x8ec04b415586aa)) (q (w 0x26404d80f11352 0x55439d833b07fa 0x1e844158355016e 0x2a8a04bc023021e) (w 0x1b9407884e3089e 0xcec19a811107fa 0x1f7439d883512be 0x1e84415809713f2))) (q (q (w 0x1b9455140978046 0x57415f80c2816f 0x113c05b812f16fe 0x42c19a810f08ae) (w 0x97c418897d0f42 0x138c34d83410e1a 0x201440f831b09e2 0x1cec41a833b066a)) (q (w 0x25c03289f90fba 0x8e01187a11056 0xf5204bc23b0659 0x90c1ad87e1074e) (w 0x57c41280cb018a 0x20ac26184c902b6 0x31408040b78f42 0x1cec07983fd14be))))))) (q (q (q (q (q (w 0x1e8441583130f3a 0x1f84029806681e3 0x56406580c506b6 0x1262033c7a11056) (w 0x56c078c9a701e2 0x1cec1fe80e9018a 0x6cc05b806705ea 0x20d441387a11056)) (q (w 0xff407480f080cf 0x56c16284c30e76 0x19c56180c902b2 0x19e41a87a11056) (w 0x1e840338aa10e75 0x25401a8031006e 0x19e011808f0126 0x20c42ca839b0909))) (q (q (w 0x90c4a585c7105e 0x25344e0882e816f 0x10fc20a88310ade 0x12240618a9f079e) (w 0xb2c15f89a708be 0x209405b8ac305de 0xc6c26189dd184e 0x201433d815902b6)) (q (w 0x1f455080e9018a 0x19c39d83fd010a 0xc401b87a11056 0x24c04a806d006a) (w 0x20ac5d88023011e 0xb1417a40678f42 0x20ac5d887a0810b 0x2de03289f88127)))) (q (q (q (w 0x1cec550810902e9 0x19c01180310f42 0x153424940238126 0x20d440685bd105e) (w 0x12541f382710796 0x6c4fc848d116e 0x209c503850b1062 0x1d6c3d0882b032a)) (q (w 0xe6c40d401b8046 0x23a433d40678b2a 0x65441988268127 0x8c3ad87a11056) (w 0x19d4274401b8036 0x3c614485e88047 0x15644a386871279 0x13c448284e30e22))) (q (q (w 0x1f7c0c087c11002 0xf9c00d877f1042 0x2b5c41a84091062 0x40628587a11056) (w 0x1dfc0c080930f81 0x1b8c41840938036 0x97c19f83f90c4a 0x20843ef88290126)) (q (w 0x13c434d8739106a 0x26a41bd838f0922 0x20ac08084c3157e 0x6c3bf80d30f42) (w 0x24c0c988268127 0x15a200dc01b0efe 0x63c41e409384f6 0x2a3454240d38f46))))) (q (q (q (q (w 0x2e2448a87c28203 0x44618c88c68217 0x28a0aacaed10dd 0x13a2138c27d00c6) (w 0xce400d42f58d16 0xfe61c8809a871f 0x19e21fec0fb15cd 0x116e4ed843f867e)) (q (w 0x117e441818f0f61 0x7ec55280b914bd 0x17bc07840b993a2 0x1064226872c81e3) (w 0xdfc1b185348833 0x11c60ca8b5086c7 0x68a156c2bf0559 0x6543f8448592ae))) (q (q (w 0x2cac2ee40118022 0x1444175859e891b 0x5040a287e485d7 0x216430e87008923) (w 0x124e149841d118e 0x274a272c7f91339 0x10245bc45698b2a 0x6dc12f82670b96)) (q (w 0x14ac29481b50362 0x16222cfc269112e 0x2432295c52b0a4e 0x7fc29588930412) (w 0x2104091831b1176 0x6d419c8b1f10e6 0x14ae19881b70362 0x2c7c0c084830f19)))) (q (q (q (w 0x19ee0db81b50362 0x20ac16b848301a9 0x1a1e24a873281ab 0xbd45c480d510c5) (w 0x250206ac52b1056 0x1074236835d0a8a 0x6d40d88527036e 0x177c48c81bb0a52)) (q (w 0x21cc1ac852d0a4e 0x6dc0da865101c2 0x14ac41581a30362 0x3560b2867b01aa) (w 0xc6c265859f1279 0x3543e783351082 0xbd626e8b5281ab 0x197c525843d0599))) (q (w 0x1a1c44f84ad036e 0xb5a166c0d5066e 0x2df40e2886502d6 0x210419a8b1f0aa6) (w 0x68c265863b0636 0xb3400c859f1056 0x149e0da81b70362 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1008886590544625798),(11,411078048925814595148352666896638757109794),(12,1425454),(13,1490998),(14,544997684231667760),(17,303),(21,1630359),(22,1013431425616298014),(30,1396146124410445865),(32,121510666362994),(48,6494033120253912924299),(51,4169446095851635474446),(52,63228026216470),(53,111611974221965),(59,1288046537603203079),(66,1116996623853338792),(70,4665404862538723675837768451358734),(73,9187564030580252598417),(75,103916332548273),(78,517972787932479526),(83,117570471193471488694116358),(87,9150639005135377670199),(88,990895282651816076),(91,8412728693849645523085),(92,68917110632761708053446770),(96,13208337187767973240879),(102,544757696146978173362172469387),(105,123157785837626),(106,15369773274),(107,963870386419859479),(119,716157013416091783),(120,115456573587507),(127,15033630744),(128,1085497268072366281),(133,93698613920561149874987046),(136,517946396431851546),(138,8043618172539943247899),(139,3948013107171844939802),(141,247607957346974727824092749850),(142,104584702257691367991140371),(143,481918149437308975),(146,1035928528602734689),(147,136129065503738978077645938229851376017414),(148,1338782645162543749576811622776838),(150,1825580289944514897476308764278790),(159,8855279415932480438384),(161,10470228112),(163,571997215002205999137251573874),(164,123709487775768),(165,544759510679549846363074363538),(166,102265051611194),(170,8265123215508995792923),(182,517972787127312415),(183,4243165518152532975645),(184,13355951674953587712047),(185,131957301944492),(187,1080950782457741424),(207,91819019944070),(208,94018043199622),(209,420),(210,124804368777350),(211,18943669410322359421730861338883121186),(212,14905419600110310195234),(213,1080993112984207494),(220,194621209362531),(223,1294492),(224,4169428079252425007121),(227,123155503652955),(229,57181517660230),(230,10847144907794660253702),(231,981871590654828571),(235,131955691233424),(236,1040455772226838663),(238,819750800968704134),(239,1035927981531660455),(240,10604478608),(247,126455515504777),(251,127006882013353),(253,1017933926738837618),(262,1630361895557357579),(263,1085496168560730313),(264,10994736881380184383498),(265,72544035498893657992716330),(270,188022327492678),(273,837765199746654346),(274,1053944579064430763),(276,15033680024),(278,1414190210337841178),(279,277331515939561726011110653986),(280,1026944424864284817),(290,1121525515335147634),(291,15369224348),(295,1360149213027319846),(298,136129065503738977774861004440590979710994),(306,13577348635934796931113),(309,1504261105521393678),(312,8892267487368790024328),(313,2271877479334687806636249575604240),(314,8412526042863006523531),(315,118207970213912),(320,797232803033186448),(322,72543223819645216823033992),(323,1058466323049431179),(332,36272091640008663909163026),(333,11289920815357093109778),(335,100617462112370),(336,8855491099954480889904),(337,99517816004722),(338,481918149437284378),(339,1017931725567844466),(340,1017931725836279922),(341,837769598330101906),(342,851282596369686643),(343,819754100241612915),(344,837768498751094899),(345,837769598262722675),(346,131956428996720),(350,124257230561394),(355,13577348635934797389872),(357,136904768463029),(358,15369773231),(365,102266997989522),(370,6752323568832181616776),(371,9187564043223428407410),(373,33853944816855327812714540),(377,616566985978867816384903127154),(378,1013430326775996573),(389,544998784414605372),(390,1121521666642018461),(391,1121528814205984976),(399,1711431637256331309),(401,1842027227269890082),(403,119857371807834),(421,199018853261347),(422,7674534667329509376140),(425,14430052505),(427,50583642456090),(432,58829979648070),(433,13208332681419567013961),(436,544757696220778661555605741707),(438,12027736550504451858438),(441,8892398125847945208020),(449,5030592243830799086956755211632775),(451,7674741834561635860620),(453,1080992018707652811),(454,1540278906014588953),(455,1302582),(457,968361341193633816),(464,55497297290311987246705499096362401806),(465,12175328519691929477130),(472,128656887865482),(476,1630361895557636173),(478,1630361895557537869),(479,58829979705429),(480,1026944424796741789),(481,131951059927071),(483,911196413097301855018427416623),(489,1058472916629209118),(494,702641815480746081),(495,183623811153990),(496,183623811153934),(497,183623811121166),(498,183623408467982),(503,2454451369135417437959333020500002),(505,131956428898385),(506,1035946121862733938),(508,936859233143603340),(510,8265109706363072757856),(511,1026944424528715921),(513,70730573176183745253277810),(514,1026944424327389329),(515,8855256894083166822423),(518,1008927826593251472),(520,131956429430928),(521,14020966711679276359740),(524,517967839459205205),(525,8117283551094819135627),(530,1085492869623144601),(531,34458149440711615975153682),(532,56831271426894235342286922207321407522),(534,118211795902578),(536,120410819158130),(538,117112149532786),(539,120410953375858),(541,118211661160562),(542,120410684416114),(543,94912114339020486568452143),(545,963886882650996851),(546,981901281160478835),(553,124259109585010),(554,75264524655623515695136942),(557,4828538781644650170230460331719802965924659214),(558,9187564045424129581225),(559,126458870857830),(560,36271648796553706417479720),(563,1558296054712582170),(564,188022327492630),(565,188022327394326),(566,1540278906820018198),(568,119856431898717),(569,347),(570,8670987639222433071242),(573,136904500240588),(578,371),(582,111834161457776018038775858),(584,8080511661237051899962),(585,4243161012352003268634),(588,136354475983053),(589,9187577556224219463794),(590,9150598488137800417432),(591,13355960682153648021546),(594,4464630029826665177143),(596,193520556802128),(597,1558295504352788506),(598,991347),(599,3691397142),(601,121510196109427),(610,117269494288334069109948482),(611,193520556793933),(613,491568),(614,1753174),(616,47832447205401),(617,15369765022),(618,8855495625551522644155),(619,123159933321309),(625,991348),(626,62129588371516),(628,432),(629,71335294236808805858263178),(630,483376),(631,14020070494803673833564),(632,413),(633,1585320400987529296),(634,1040455773166362759),(635,104584701487576381735493663),(636,8634058098082430205982),(637,8412728729038178885746),(638,8855473083357954695207),(639,12618090908207934595091),(640,102265185378362),(643,416),(644,1450043),(648,194620672491619),(649,194621209395299),(650,15705333875),(651,129208120270962),(652,15705358563),(653,15436898419),(654,1062974317032202355),(659,15369773238),(665,1117024664621220021),(667,7261682063565781206096727329161263),(668,136349911769116),(672,1117024664486985827),(685,13282160193960348811304),(686,1080993118353195178),(692,517976086736068650),(693,428),(694,1085481872895901865),(695,1080992019110232232),(696,1080993118353334442),(697,1117024664621220008),(702,128657894080618),(703,1085491219214491793),(704,1058472919313989746),(705,8892389116999019921579),(711,1062978719843696715),(715,100954161428872561898864654),(718,424),(719,125909181276207),(721,9187564045425672847533),(722,1058458625931321514),(723,1121528812594897041),(724,131957302050988),(725,130307833176253),(726,131957301805228),(728,15033680028),(730,1121528813669064923),(731,15033680016),(734,62129386946608),(742,1666451723256750181),(743,188022327001095),(744,132506252345520),(746,97863179329587),(747,75264229494198740293148786),(749,1085494517279613073),(751,9003029041347177382002),(752,134705409581170),(753,124808731189362),(754,134155586912370),(755,134155586650226),(756,134154512908402),(757,1099002567986659442),(758,124258908258418),(761,206716307136597),(763,1450044),(764,132506252443793),(767,2434171436923296868801944423374882),(768,136905641074802),(769,136905640812658),(770,123709018448029),(771,134704402956403),(772,32438948806682),(775,131951999811696),(780,1080950778497736734),(781,126453501706271),(783,126458870874214),(787,103375628089504463476916294),(788,14351864145614343323654),(789,4169446096401391386672),(790,14499438098204019736582),(791,15033663632),(792,14315123789751604543522),(793,2312442300355490579888528234397714),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,3449143),(798,1049459124130234482),(799,3514655),(800,3547451),(801,1085492869623152855),(802,1058472921327566962),(803,128657894015082),(805,3186971),(806,1053963273782337650),(808,963869287847886934),(809,3547423),(810,14499591230488700059682),(811,66498742309037108775592088),(812,3187043),(813,14315123807345938333762),(814,12064621012759039246370),(815,15369388146),(816,3186983),(818,1121528813601956049),(819,134702188298408),(821,62871706681333585712128142),(822,2089335797133173826439968242941962),(823,247723820377620494),(824,463901001343385614),(825,2951812344557387202574),(826,3547439),(827,8412701696994047139994),(828,777520040665260331767813251119),(831,747786514375157185341655736334),(832,119857371422810),(833,104584406258605858193195034),(834,53171411991295245658427545308035973154),(837,3547447),(838,1085481871217631337),(839,3416379),(840,129204025663563),(841,32644945066126123295170586),(842,1026944424796725402),(843,1062978719844090060),(844,711649014735487006),(846,119857237205082),(847,1288055334031802390),(848,14362820694),(849,3547457),(850,128657894129770),(851,109962371203209),(852,8671014676764995158130),(853,100954161410866409458188302),(854,14942313113000029519938),(855,15052993570294320398402),(856,1080992564033462302),(857,3318099),(859,119857371906138),(860,129206643695786),(861,32989308665882),(862,3514703),(864,1058466873409265803),(865,1085496717980950733),(866,1035908187906162790),(867,10551947470166701629462),(868,1711434386572542012),(869,8892371075658583056529),(870,3514715),(871,1062978718434410635),(872,13208413754460270772294),(873,9187505489283326247058),(874,15101296721),(875,1026944424931451095),(876,126454441230353),(877,1117016964818419826),(878,17044175241230),(880,136354475524216),(883,1080944184179867760),(884,702641815480746012),(887,1616858794263642160),(888,1396211548909133874),(889,9187564043223831101620),(890,1612416766616289350),(891,202317723697169),(892,277330306866150144393750085666),(893,427411269541433626037819477481425268195334),(895,3383659),(896,63779392602162),(897,128653330300959),(898,3481963),(899,3959832618),(901,265738219356995610),(902,175929444237359),(903,1053922586415644778),(905,8671010163816297185394),(906,916150591327488634579128811570),(907,481941791085092944),(908,124259646742642),(910,995413728706117746),(911,3416435),(912,10604478616),(913,66528171925607),(914,47833453879327),(916,409868251980709917),(917,3449209),(918,63779392733266),(919,131951865561200),(920,12322888959833321889823),(922,1121525514999603314),(923,15905554491),(926,66528239034471),(927,1080992568462647392),(928,52896334436872588398477409),(929,1558298803491651610),(930,1117016966630621298),(931,1396163716932059167),(932,12322934004627232448586),(933,15089945614031377539106),(934,129206173704365),(935,10604445840),(936,10671235131),(939,1441254145943535646),(940,1121520566325100658),(944,1085492868750647441),(948,1085491215791685663),(952,4243233054552609906714),(954,8707921675711766282354),(957,136904701452454),(958,8412728694399401336862),(962,123705662603294),(964,1013396788047192094),(970,1896063275570085919),(971,1396172513025056790),(972,136354475409528),(974,66528171753532),(975,71032730754029767500349595),(979,72846451641952924212052082),(980,136903828635738),(983,14429700252),(987,544998783407841367),(990,1540294300586926102),(991,716158662482206859),(1003,463903200903553035),(1005,1085496168627699915),(1006,136904500150425),(1008,819735405792378934),(1010,837749804301860922),(1011,11437373171306787553299),(1012,112160790413328),(1013,62129588420650),(1014,981864992377716826),(1016,1008886590141939808),(1018,8412710689895959593096),(1022,1053962166686457949),(1023,7674534668429021003916),(1024,8121098313),(1027,1085496718383489169),(1029,8892267487368790024334),(1030,62129588273200),(1031,26391433527334),(1032,14462706747891402465286),(1033,1121528813870399702),(1034,1666430276136091730),(1035,517972787932512298),(1036,990912325082046578),(1038,8560329705972183711912),(1041,111829881547431942942285874),(1052,131951865110620),(1060,544756488992145071750031548561),(1068,517964540790104090),(1070,698230523689775900813758185482),(1071,1414180314733232159),(1072,113648177664750485792235550),(1074,463901001410535438),(1075,1558295504352436235),(1077,1017933924591100018),(1078,31133049948863736691679246),(1080,7505070978810781734718419558088734),(1088,8264934065427245531272),(1095,75264524642111064458494120),(1100,136350046290040),(1106,131952066560054),(1109,61057211016662830317445259),(1110,5866758252255289360518),(1112,119860459298963),(1113,127008761258150),(1114,1504264404458881094),(1115,125358554357963),(1116,74962256293719262832951494),(1117,32989308600346),(1118,8264979067335235330075),(1119,1058473471284658290),(1120,125358755643545),(1121,9187564041576979865757),(1122,1058472916428152946),(1123,517946946456313882),(1124,8121098343),(1125,131956831363187),(1126,3481959),(1127,4464639043075850993704),(1128,136355548913776),(1129,8486322008206566809615),(1130,8892389114799929794740),(1131,11142297321521979711530),(1132,4868357717035150094403839696437262),(1133,1062978720179241074),(1134,1080966175620202557),(1135,63228831555671),(1136,11142315338119512449038),(1137,136902889349273),(1138,842271545871089778),(1139,282280554095039643588122443794),(1140,21475319856),(1141,12765628834200420835359),(1142,827035228702344553834146553870),(1143,188030850195478),(1144,1711434386102509621),(1145,132506722082992),(1146,2170465435547780508135207559380998),(1147,199027308847139),(1148,1026944424864342170),(1149,3514721),(1150,3481935),(1151,1026944424796692625),(1152,986406529451376754),(1153,175929444229167),(1154,991336),(1155,8486322008206566809616),(1156,8633913946610403524666),(1157,7626485627525553365354139798110242),(1158,1499182),(1159,62678270173213),(1160,3481903),(1161,1711431636585504828),(1162,1396179110363324454),(1163,8634085085595334041626),(1164,3449175),(1165,571983915489858026226276548746),(1166,7896026205551691227270),(1167,12281176079),(1168,1540414696841625607),(1169,3416445),(1170,13208332681419566800943),(1171,1044962122311319752),(1172,1017933926604423282),(1173,3416411),(1174,9187564045425673085073),(1175,1035930179346415677),(1176,123160135155913),(1177,8560329705972183736494),(1178,235851083202582),(1179,136355885252797),(1180,8633787858466026315806),(1181,8080597228530393317516),(1182,1302574),(1183,74962071826278524797993074),(1185,12618090917005437362198),(1186,3481969),(1188,123709689503900),(1190,1062978720179503218),(1191,11585037213481465929757),(1192,120410080493651),(1193,990912328907702387),(1194,1540294300586926150),(1195,3449203),(1196,1035946125889290383),(1197,792727552393306248),(1198,1062978719844090065),(1200,131956428636191),(1201,129758143275051),(1202,130307833036972),(1203,2028471242300489109506482273075206),(1204,1121528813870096557),(1205,58830046847058),(1206,127008760782983),(1207,1116979576859156510),(1208,9187564044875917402320),(1209,11142315338119445266446),(1211,8265127720761850642528),(1212,9150639005139001606187),(1213,1504264404458881038),(1214,1085492868750606512),(1215,8670983144970533838963),(1216,119860928594035),(1217,13208332681418425950255),(1218,129207784136843),(1219,129207784038539),(1220,13651108582383788974135),(1221,11585073225236054728730),(1222,8670987648570161209459),(1223,3416427),(1224,8080637785666051260531),(1225,15033630864),(1226,8117274542246028517515),(1227,1531950),(1228,7584096348),(1229,131951059410991),(1230,1711429987989159996),(1231,614090803705735665615608791154),(1232,1657386792460615727),(1233,3449191),(1234,1026944424931451080),(1236,15302631633),(1237,8486511180284925698087),(1238,120410617782426),(1239,125359426822348),(1240,136904500322508),(1241,827035228664883612133678768142),(1242,123159933337690),(1243,59380809293866),(1244,806238351946498182),(1245,226506643832892),(1246,2028404386284037923462673126735878),(1247,1085492869623087313),(1248,4169446096402129764412),(1249,1121528813870252205),(1250,15101296841),(1251,1026919682631098536),(1252,15168348274),(1253,129208120156274),(1254,1117016964482875506),(1255,14362927238),(1258,1013430326775750810),(1259,118211594494102),(1260,8892168412026620747834),(1261,71946493676244855658828510660783128590),(1262,1026942225773822109),(1263,175929444229161),(1264,53332421525578),(1265,716158662482223246),(1266,6510313552),(1267,118211594018951),(1268,7583785007),(1269,1058466873409249419),(1270,1630365194696540234),(1271,277330306866150144393750110242),(1272,224308023345251),(1273,1932092074401251350),(1274,15033663640),(1275,7674638252319962095662),(1276,125359426732185),(1277,132505110650929),(1279,1085496168627806416),(1280,119860794843274),(1281,8670996659617572462762),(1282,1080993118353596618),(1283,1085492869622636697),(1284,8855495628300301713522),(1285,1657386792527863855),(1286,1121520564580032626),(1287,68916483164206487376633999),(1288,1035925232752582790),(1289,2028456387322249135360833805762570),(1290,75264487744095128156168307),(1291,8892253978219175354504),(1292,8117274542246364078220),(1293,3984978658962830868494),(1294,131953543487662),(1295,58830449360938),(1296,6789090952341408063623),(1297,63779258589244),(1298,8634112156672665083962),(1299,62129588412464),(1300,16175112368),(1301,3514711),(1302,123708816728209),(1303,9150666051479267508390),(1304,127000640020519),(1305,986406525491798130),(1306,1657454962584330287),(1307,767614104123074874962191179814),(1308,335),(1309,8670960626971792859293),(1310,170436315242534),(1311,7248511035),(1312,8671010171516100378738),(1313,1035951067181662289),(1314,6912925718),(1315,1040449725516660871),(1316,1026944424058880157),(1318,56826525286096902824425371630515077126),(1319,1080930438875078768),(1320,127558852821206),(1321,8707921672960638042284),(1323,8338874179505261527154),(1324,132502963200081),(1325,986406527370879090),(1326,136349911810079),(1327,8412701704137785655410),(1328,1666398390298886194),(1329,517946396431958042),(1330,238047958712342),(1331,1121523315976364201),(1332,1121520564311597170),(1333,199027308986435),(1334,66498742345067553988214924),(1335,9150639029324163661929),(1336,16443146355),(1337,1040455773099180166),(1338,9187564043226448634056),(1339,923349533773119624),(1340,1080987062314082351),(1341,8338910223695174844530),(1342,1058472919582457970),(1343,9187537021625127215218),(1344,4243233078744013266991),(1345,127008760971369),(1347,968389381894381703),(1348,8670996659068286460018),(1349,136355549880497),(1351,72544220132991775053922418),(1352,1026944424931418269),(1353,1067473522573025395),(1354,981902925864427635),(1355,124806650757288),(1356,69521278376613707965841523),(1358,1504242962169978911),(1363,990912328974811250),(1364,111230030553349177599197214),(1365,1085492869623152852),(1366,208914994790459),(1367,132506856513737),(1368,129208120057970),(1369,130306826453197),(1370,8412701700842472407194),(1371,235850210787342),(1372,1558304301117038618),(1373,14315123789751940145186),(1374,122407096840658888262115334),(1375,1026944424931295389),(1376,14905419600110645796898),(1378,1058473471284396146),(1379,1121523862913581171),(1380,120960977551507),(1381,9187564045425740382433),(1382,1630361895557619754),(1383,8670987648019666911370),(1384,86871082655759),(1385,9187537018878160076914),(1386,70730646787462470421659686),(1387,1121521666641600657),(1388,8043744303020015943879),(1389,127008761233447),(1390,13651113095330338922551),(1391,1950085030084952078),(1392,1008921229120831632),(1393,544759510679549846363074297994),(1394,1414162722278776874),(1396,98416425255046),(1397,63225878470678),(1399,1035946125889290374),(1400,8855256873742201479190),(1401,115460667285618),(1402,111230030895630445860749342),(1404,3367548648892260790728930442054176270729756678),(1405,1008926173902381086),(1406,129207784546474),(1407,8043748777478558138458),(1408,8523413684433464967302),(1409,119856968769626),(1410,8265132239754842243211),(1411,8412701704141543784598),(1412,1035914782559297551),(1413,343),(1414,188030649163863),(1415,1026919682631073959),(1416,136354475909272),(1418,1085495067505189009),(1419,130304208887976),(1420,8670960626972396986483),(1422,1035914781552861214),(1423,810742502202261534),(1424,886440030384621484789832400926),(1425,1085496168627437740),(1426,990912328102273181),(1429,127004733890631),(1430,995415378779332754),(1431,1053962723422060682),(1432,123159598211216),(1433,8892375604000980631728),(1434,224308023312483),(1435,1044962122311319761),(1437,3948067150367910387726),(1438,247615514129579596624601300998),(1439,9150670557827942711496),(1440,4219186909172772639737895221051422),(1441,1085496717980590253),(1442,990912328102027403),(1443,1558304301452582938),(1444,8892141388778314014750),(1445,1121528814205984944),(1446,1896078671618916402),(1447,104579020079579251822182474),(1448,981863890114289680),(1450,13355929156955920621615),(1451,981871586695684126),(1452,8412710711340798935190),(1453,8855148803289835233310),(1455,128657491894475),(1456,1612345298024849446),(1457,1040418382992457758),(1459,123157785804858),(1460,1396179110363324438),(1461,50032745693198),(1463,8855495625552462184620),(1465,6862837372593321107471),(1466,75264524664630714949877934),(1467,1008926170479853643),(1471,8117405160929477476500),(1472,9150620988537844391975),(1474,1504258906229702670),(1476,1396163716931960863),(1477,1008893184392421391),(1478,56221766037669437796352171),(1479,131951999713392),(1481,13355951674954057474095),(1482,8043618172539877081231),(1483,72543223806133316550246540),(1484,126454441640038),(1485,8855491120853322301482),(1486,1067467472507117710),(1487,8265132240304598106252),(1491,1121530463808970936),(1492,131956429013104),(1493,6510305360),(1494,21476286523),(1495,12765556771658043711519),(1496,1026944420635943057),(1497,64987511238522682488291475),(1498,12483526717),(1500,25233924197),(1501,224307486441571),(1502,1121528813669064924),(1503,990909028627619980),(1504,1026944424863801489),(1505,188023401275474),(1506,1058470170803470504),(1507,8080633257327412322444),(1508,6789217056979600720008),(1509,7674606734819151954056),(1510,7674552679528794251400),(1512,8486322015906839584791),(1513,188030649032726),(1514,1080962878159519856),(1515,111829881506892948957519927),(1516,1080966171660525626),(1519,1026944424796971165),(1520,113648177709826069249294394),(1521,9150639005135377129515),(1522,614090803558139169737283010694),(1523,1008893184191373342),(1524,8855491099955487432747),(1525,1026944424528289937),(1526,131951596798049),(1527,10604445793),(1528,981863889644150799),(1529,8560181065193173598266),(1532,136904298447004),(1533,1058470170803527819),(1534,235851083300886),(1536,175933538312252),(1538,8486484144393913065499),(1541,32644945142686766466457614),(1544,12322934004627232448526),(1546,131953677172766),(1548,6789108968389319221384),(1549,10604478561),(1550,126454441230433),(1551,711649014735487073),(1553,203417369329699),(1555,121510666264714),(1558,104580717184511244448808986),(1563,1657386792527921199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c0b382890d75 0x120c328844308d2 0x21045bf831b016a 0xd640c0878d0662) (w 0x246429381b70362 0x1ac25d84150346 0x1ae0da80d5097a 0x149c03583390f9d)) (q (w 0xcc4196815e80d7 0x6dc0da8339048e 0x2102035c52700d6 0x6c62cf813d11d2) (w 0x6c40dac339048d 0x149c166801901aa 0x137403584f10d36 0x1ae06a8527036a))) (q (q (w 0x356035833509a5 0x35442085091451 0x1ac19d84d28363 0x225c278869b1802) (w 0x354420831b0362 0x35612f886480d7 0x11a20d8cc1f0fe1 0x56a0dac7c71616)) (q (w 0x15aa027c04f00b2 0x13c2d841b793e6 0x68c1498b4c809f 0x1c3c36287e50a1e) (w 0x2cb2166cb01048f 0xb342f343598962 0xb360d287e1066a 0x2faa221c4450081)))) (q (q (q (w 0x1ac23d44d380d6 0xd54270844288f7 0x149e03588d48887 0x203c27488d315bd) (w 0xd6e035835a8a53 0x2302295c06b116d 0x1ac47c452d80d6 0x167e03589a88aa7)) (q (w 0x280a328c06b135d 0x1ac45c465f80d6 0x1a1e03589be8cf7 0x27e2362c06b1361) (w 0x1ac49f46e380d6 0x3e035800e8dcb 0x22006c06b0019 0x1ac321400980d6))) (q (q (w 0x1cce0358aaa8c87 0x1f7239dc06b13b9 0x1ac565475b80d6 0x1e36035899e8eff) (w 0x2ad23d0c06b160d 0x1ac52047cf80d6 0x101603584048fbb 0x2cca369c06b0da5)) (q (w 0x1ac5ac47df80d6 0x1fe60358a5e8fc3 0xc32402c06b1781 0x1ac5d8430d80d6) (w 0x209603589c69037 0x2a221ffc06b07fd 0x1ac33b482980d6 0x20ae03589a48cef))))) (q (q (q (q (w 0x2afa416c06b1521 0x1ac3b0483380d6 0x1fd603587f48ec3 0x281a118c06b0461) (w 0x1ac507483580d6 0x218e0358b0e9083 0x2f7a34ac06b0d29 0x1ac56b487380d6)) (q (w 0x22260358a7490f7 0x19120a3c06b028d 0x1ac447464580d6 0x224e0358a48911f) (w 0x16d2212c06b0849 0x1ac5de45b580d6 0x226e03588fe912f 0x25f2201c06b0805))) (q (q (w 0x1ac3be489f80d6 0x13ee03584fa8efb 0x1e9a45bc06b1185 0x1ac13a47a780d6) (w 0xf0603583c084eb 0x2e205bc06b016d 0x1ac36b40b980d6 0xd3c419873280d7)) (q (w 0x36416b46d786aa 0x22e6071846a8e67 0xd5c2338b3d07ae 0x1b34515850507da) (w 0xe841f143d78ad6 0x213407088ee8743 0x641048a1e87db 0x230641b8349068a)))) (q (q (q (w 0x263c1ef8a5914d5 0xd0c2b585070d7a 0x2ada461c575068a 0xcec3e2856b00de) (w 0x9ec3af83450686 0xcd43e248c39186 0x230435e8a9d11a7 0x641a283430ad6)) (q (w 0x4dc0ae48c39186 0xccc41b48d58e76 0x15fe204857e91df 0x1e0c2bf817f0ebd) (w 0x15fc3af417f906a 0x5fe0bf87a502f2 0x15fe1a383491311 0x5fe0bf818710a1))) (q (q (w 0xd141a18a391539 0x5fc47cc8090f07 0xd1c1a28bae82ff 0x234e0bf88d291ff) (w 0x58442787290f49 0x2cc05e87191252 0x149c4e6835b0556 0x7fc0d98235046e)) (q (w 0x236c0808b7514a6 0x20dc28b82cf068a 0x230c42a833b11a6 0x1912059c17f0f8a) (w 0x230c42a80b30b42 0x406242857e8167 0xcd441b40b38166 0x2ce0bf87c50166)))))) (q (q (q (q (q (w 0x1f120b0cb150ebd 0xf9c0b0417f8676 0x23f41f283df00de 0x1f141a283430b3a) (w 0x1672037c54b0676 0x1bc0e54161919a 0x2cc42983490686 0xd240b0853a80df)) (q (w 0x20240b0c1c50686 0x1be059885300de 0xcd440487830f89 0xf7c36a88508167) (w 0x1042ce88fd116a 0x214a0e5c3450686 0x72c05c851702c2 0x1bc42b8809059e))) (q (q (w 0x40405988c110aa 0x872059c0b3106e 0xd1c1a181a31232 0x5fa059c0b3109a) (w 0x1204059816187da 0x1b4445a885b10a2 0x167448c89a311fa 0xd241a283430346)) (q (w 0x72e037885710a6 0x406059810111dd 0x5820bfc8ff02fd 0x28ac0bf884f0172) (w 0x20dc28b856b0d9a 0x2cc0e581010666 0x1c144f640b3859e 0xd1405988550b3a)))) (q (q (q (w 0x1be03788570692 0x1d62059c7371299 0xce441041018862 0x1b6c48d416180de) (w 0x23e20bfc1b3053e 0x20840b087c5066e 0xf2c26a406f80de 0x2f120b0c517129a)) (q (w 0x295c1618309159e 0x22fc0f885e50bda 0x76c28b8007000a 0x190c3c641cb8b02) (w 0x272c22080411562 0x126a0e5c0070396 0x145c0e582378c2a 0x72e2c081db117e))) (q (q (w 0x96c161cafd0c89 0x72c28b8b010b02 0xb0e28b82c28397 0xdcc2b9834f1411) (w 0x2f1414f8a6908a6 0x145c161805b129a 0x72c2c088bf03e2 0xb7430a85e683e3)) (q (w 0x5fc4e643098a2e 0x145c18482e105ba 0x7c40e588bf0b02 0x5fc5678a7c82ff) (w 0x1aa20bfc51703e2 0x72e2d681ad0ae6 0x1aa20f8c46f15b1 0x179437284810c2a))))) (q (q (q (q (w 0xb760bf851703e2 0xc2628b8697069e 0x145c18483550d2d 0x6bc14f881c8613) (w 0x74c15543438a2e 0x145c5628343178a 0xb764e582dc8687 0x29ec198800b0445)) (q (w 0x7ac12b8667103a 0xdbc50487df0bbe 0x145c1a788b3070a 0xc2411c858502fe) (w 0x5fe16e89cb0586 0x171a0f5c9cf1601 0x164c4db42398ec2 0xb0e1d2835a84af))) (q (q (w 0x1d3a16ec4390f41 0xd16390830989a6 0x11443f043478452 0x145c4e6434989ce) (w 0xe16482888a86e7 0x257453b82810b8d 0x2bf43c685a1129a 0x75421b82370a2e)) (q (w 0x160423b81db003e 0x13d45588645117e 0x75628b837512da 0x145c21d89c90dc9) (w 0xaac2998342846f 0x27340d78be48503 0x2bf41e2821f0502 0x6ac28b8645069e)))) (q (q (q (w 0xf145fd81d5046e 0x191428b85a10356 0x2e7a140c1d5046e 0x2e7a1a1c17f065a) (w 0xd0c14f85e7126e 0x13438e82810672 0x16c10c8221129a 0x75411b81a100ae)) (q (w 0x145c3228afd06aa 0x29a4006404d82fe 0x295a02dc51714ce 0x88402d8b0108de) (w 0x754005821f0432 0x13428b864515fa 0x7740d68b8c80b7 0x17b456282a304b6))) (q (q (w 0x10ec15482a70bae 0x754026805b0342 0x13628b864515fa 0x296c3fc89b903f5) (w 0x7543228afd009a 0x1d4314404d8a2e 0x1f5202dc06f00f2 0x2d843f9421f866a)) (q (w 0x284a11bc197033a 0xdd42c0428180de 0x22ba014c1d50052 0x1dba0eac481120a) (w 0x5e4443829f9136 0x1ed43ea817702fa 0x5e60a0813702ef 0x60c0bec4dd110d))))))) (q (q (q (q (q (q (w 0x3b43c987d502ee 0x5e425d87f901f6 0x26b43624183887a 0x2fb2151c43d02f2) (w 0x26b415188870eb6 0x5da151c43d02f2 0x12ec3ea896109ba 0x1e4a153c43d02f2)) (q (w 0xad40c5818d053e 0x23f4355429f8f6a 0x1d1459785170b3a 0x2fb4074817500da) (w 0xa7c26f84dd110e 0x13041ca84bb0016 0x21a41538179087a 0x156a0c1c2a30306))) (q (q (w 0x1940ac429f8dfa 0x61c17a88868547 0x1f52153c7d502ee 0x8c47042a9830e) (w 0x22bc52786108047 0xd0e07687e085eb 0x572153c335054d 0xcd40bb82a902fa)) (q (w 0x5f60bc82a7016a 0xcbc60c82f105e9 0xd40d681af0306 0xf0c27887270176) (w 0x1f540be81810f26 0xca40bb42a7854e 0xcac0bb42f182fa 0x5f415382f117aa)))) (q (q (q (w 0x6043c94177866a 0x2dc0ad417d8faa 0x183c06284dd0786 0x25843ea817902fa) (w 0x10cc1ad40b78faa 0x5f639d84bb1632 0xcec036845b0031 0x294153c06f02ea)) (q (w 0x211c27488950ff6 0x68c31d85070d1e 0x2dc074818302ee 0xbc605b88a502f2) (w 0x21a205bc339016d 0x2bc4067840705ba 0x211c0bc82f1016e 0x211a05bc18302ee))) (q (q (w 0x5e65788177866a 0x2dc43c890f0f69 0x2220c1c335108e 0xbc600580071036) (w 0x228a0f5c51703d5 0x143458042f5948a 0x2fa42cb8acd06ba 0x1c1417a81eb1152)) (q (w 0x221c2b5859d0d7a 0x1b419d801905e2 0x1c19a818302ea 0x21a407480b710f2) (w 0x4644c5417982f2 0x21e43da88dd0306 0x4664238831016e 0xe84263812707ad))))) (q (q (q (q (w 0x1af40718255082e 0x206c443806f0ad6 0x224283868f0232 0xcd40ba884700da) (w 0x1c00c84f10dbe 0x22543fd80a50016 0x21a407480b710f2 0x46619d81791062)) (q (w 0x31429688411091 0x120c15382b50082 0x1a3c31d89db04be 0x22428381a309d2) (w 0xcd40ba884700da 0x1fec052800b000e 0x20c407480b7112a 0x1bc19d80190232))) (q (q (w 0x128c5e141198672 0x2dc2678878824f 0x5e608c812f0f6a 0x188c28685ef0bd5) (w 0xcec00c89250642 0x2ae445488c51146 0x167439c86cd119a 0x21a40b784f10ad6)) (q (w 0x2f408988790906 0x1c09f8847017e 0x46409787b5016e 0x2de0bc83391062) (w 0x5e405b8839110d 0x13205bc119025e 0x2bcc457411981f6 0x1dbc4f1887b0176)))) (q (q (q (w 0x64c0c88289110e 0x21a42038af1095e 0x2dc3c983391062 0x2ec07d81748177) (w 0x2dc39740bb825e 0xd7c14586f8827f 0x11ac52284d10c26 0x21ec43488af080e)) (q (w 0x20c43c987fb09a6 0x15ac51584f10e4e 0x5bc5f6888682df 0x22427489db04c2) (w 0x6409f80bb00da 0x1c19c833b1062 0x22543fd80a50016 0x1cca05bc06f016e))) (q (q (w 0x2dc0bb40bb838a 0x4fe21d8bb2816f 0xa0b7c06f11e9 0x1bc31a400380de) (w 0x5e6037863682ef 0x1aba0c1c06f0cb5 0x1bc31441eb80de 0xbc6037862c84ab)) (q (w 0x19b217ac06f1579 0x1bc0d3432180de 0xcbe037890a834f 0x2be21afc06f0d59) (w 0x1bc21443c380de 0xfb603789bc878b 0x4b2053c06f014d 0x1bc094412d80de)))))) (q (q (q (q (q (w 0x101e03789da8253 0xfba08dc06f0235 0x1bc37d43ef80de 0x10a603784c4882f) (w 0x13a2037c06f0d09 0x20c400c84fd14ca 0x221c0c3821e8867 0x138c07884ae843f)) (q (w 0x4560b2811481e3 0x195a0e3c503038d 0x22dc44b44518366 0x16dc3b481e088a7) (w 0x11be21b84ba88b7 0x19da242c03114ed 0x174c5fe44a38276 0x36427184af0ad6))) (q (q (w 0x18442e982d48983 0x24144fd88e885ab 0x1316278869b0fb2 0x131e18080430605) (w 0x604443881b0f25 0x1f543078b8f030e 0x135628b8a56899f 0x1d02299c0e913c5)) (q (w 0x1cec25f455b8106 0x2cda25fc351026e 0x9e4050825d0b06 0x2b1212ec56303a2) (w 0x1b840e88563095a 0x306c01a8a170eb6 0x140c5f785b704f2 0x17f43dd822e83a3)))) (q (q (q (w 0xc6c2658a3f07d2 0x13245d584e30e4a 0xccc25f85010d02 0xba4256801b086a) (w 0x78c2ba85af03fa 0xd450b875b0dc2 0x156c5f782791836 0x133428185b706ca)) (q (w 0x2dfa0e8c1d1183a 0x115c075891d0666 0x7420fec0cb1832 0x156c0fe81ed03f2) (w 0x2fbc01a81af0106 0x74628185b71836 0x28ac3dd84ad0789 0x2eac2b587250d7a))) (q (q (w 0xf9c00d81ed86ca 0x1b8422380a1066e 0xd460d8a170eb6 0x9e45f785030b6e) (w 0x2354199832c83fb 0x8be1a881ad035e 0x156c11783af03a1 0xd450b80cb00fe)) (q (w 0x2fbc2db82791836 0x7f460e41d18a06 0xd426681d104ba 0x11f45f785030b6e) (w 0x15b41ad41d197de 0xd450b81d10ec2 0x9e42db8bef1836 0x2adc2b541d18a06))))) (q (q (q (q (w 0x149431841fd86ca 0x80410385d904aa 0x1e8a117c1990526 0xfb212ac75d0312) (w 0xc0c45d8201040e 0x142a100c4e90c82 0x6243b9425d8082 0x6243d942798f72)) (q (w 0x145c40e41898eda 0xc0e07b8a2085d3 0x19da1a8c2a51109 0x8c41e43e9874e) (w 0x28cc0204023910a 0x19741b640898112 0x132c1be82bb0456 0x65c0de890509c6))) (q (q (w 0xf8c5dc825304a2 0x13a435e87270cea 0x4c432856b09e2 0x8043ae42bb80da) (w 0xdb61338263067e 0x151c2e085a10cfd 0xaec2a583e707e6 0x1b4009836d120a)) (q (w 0x13a433a8027004a 0x6c27887271772 0x152c5f942bb8f32 0x944265890505fa) (w 0x9c012806d10ca 0x23ca17ec4e90cea 0x97c4cd89050a96 0x1e6423182bb05fa)))) (q (q (q (w 0xcd429684830036 0x6404084890672 0x260423b42bb8676 0x10d6256879885fb) (w 0x2f2415544bf8912 0x138c3cc42db85b6 0x156e2f484890bde 0x1c41ab8b510ec9)) (q (w 0x7c42ad407197e2 0x18bc003802105b6 0x19fa0f8c35308fa 0x172403885a104be) (w 0xd6c1f383f3167e 0xf8a16dc4e90cea 0x24142a582db00e2 0xb6e3cc856b0d7a))) (q (q (w 0xdb44078b7304a5 0x1342a386470376 0x4c482854b05b6 0x19d423b84150036) (w 0x13c43938bb909d2 0x1c412942db8f32 0x24142a585470376 0x19d423b841506da)) (q (w 0x13c43938bb909d2 0x1dac0ca888280e3 0xdb61b688648ab7 0xdb45f883db0955) (w 0x2ee416d80710ab6 0x15ac27886cd0e4e 0x11dc24484150f32 0x4cc25f847d03e2)))))))) (q (q (q (q (q (q (q (w 0xcec00c80130c5e 0x44c19a83390036 0x3f415d835302ea 0x1945d6809880e3) (w 0x13c434d845f1086 0xc32480e683e3 0x118c37882d70152 0x66401f8019038a)) (q (w 0x1a2c33a886511ae 0xb6e00c801b09d2 0x26605083cd0131 0x97c00982db03e1) (w 0x40c0b2852d0132 0xc419a83390676 0x7c615d848300e2 0xadc05485590785))) (q (q (w 0x24145f482d70996 0x25e43b08bb905a6 0x1c9c33a868b0332 0x13c4274880f0136) (w 0x51c026814f00ca 0x640098007000a 0x122423e81750676 0xbc0dd83390036)) (q (w 0xc404c825f06ea 0x7c4296848300e2 0xbe07e82bb066a 0x34c038cbb5118d) (w 0xdd401782fd0266 0xcd4089848303e2 0xaec19c81750036 0x9e2017c0fd000e)))) (q (q (q (w 0x9dc2408231095a 0x5d4259813313ea 0x6443b94147889e 0x524240854b120a) (w 0x20401289930a8e 0xbf423b802f028e 0x51e00380fd06ea 0x644265831b0eb9)) (q (w 0x134c32181f19336 0x1c0a7802f0292 0x640208005066a 0xdd423b84370676) (w 0x12aa13bc0fd028e 0x64c4378b7708e6 0x9dc13cc0ff0afa 0x13420a802f0226))) (q (q (w 0x3f41ba8477086e 0x16f40ea4277828e 0x142c2a5899b07ce 0x644c985470c86) (w 0xcec04080250112 0x140a3827702ea 0x2261ba802f01fa 0x51e32884db1529)) (q (w 0x9440ff86b90a15 0x19d40a386431336 0x264c328806d09d2 0x1b419c867e828f) (w 0x266c19a80870032 0x19d423f882b0c86 0x21c00c814709d2 0x22401780811326))))) (q (q (q (q (w 0x26845374087952a 0x12044cd88d10b7a 0x20cc449864307ce 0x51e27887111326) (w 0x7565b387710af9 0xffc0a7806b0a15 0x9de003800509a6 0x6260c4877104a9)) (q (w 0x4cc0a3837105f9 0x7540a482770312 0xce400d802f000e 0x640ba8113066a) (w 0x22407e80870676 0x28041b88892828f 0x1c002813305fa 0xbc4c9814301fa))) (q (q (w 0x140a3847502ea 0xcd419d80890a36 0xeba0c4c0fd010e 0x4cc17e8a010cd6) (w 0x11d40c4827713ea 0x5d419d8335028e 0x1c002851b010e 0x21e044802f01fa)) (q (w 0xe0c20a84ab0f51 0x29dc1c386a708ee 0xebc1a7835500ca 0x44c00283951402) (w 0x27d4099856b0d9a 0xcd40ba8277005e 0x185a0a3c0fd0102 0x16842df8519057a)))) (q (q (q (w 0x114400482830c06 0x26c04f83d50066 0x77a019c0651622 0xd6c1c183911796) (w 0x22400380330da6 0x4cc020833b0672 0xbc19a827713ea 0x113c0a3808102ea)) (q (w 0xce07e808708ee 0x88c11a81b314d9 0x1941e582790b1a 0xcc3b083890816) (w 0x1423b8415089e 0x4cc02081130676 0xbc19a827713ea 0x21c07e808102ea))) (q (q (w 0xa942be4033828e 0x88c536858d0626 0xf2c04c8451143a 0x64205835500ca) (w 0x101a0c4cb6713ea 0x934125888d01a2 0xb4c37884af0332 0x11642f482890c12)) (q (w 0x13a43458019085a 0x26c3b0818881a3 0xdc4068835b00ca 0x1040a380330042) (w 0x3fc4fa8b670266 0x5d400d82770226 0x20419c833b066a 0x22401780fd000a)))))) (q (q (q (q (q (w 0xbe43ae4021810e 0x9340c8834105a6 0x94c0c889068067 0x1a6c00d85290066) (w 0x13a4345867509e2 0xcd404483390067 0x190c00c899b0292 0xbc4c9808709f6)) (q (w 0x21c12e40818042 0x20401780211326 0x14643a240818676 0x10dc414848108f2) (w 0x21c01089930102 0x1942010c02f0112 0xbe01081bf0c0a 0x8a42db84850a59))) (q (q (w 0x28cc0108aa7005e 0x1cec2438228805f 0x6fc017882d0103 0xd4c39d402f8042) (w 0x8411485b1010f 0x346285808980d6 0x164c2dd82c71485 0x279c2a384b507aa)) (q (w 0x2207ec027004a 0x11d413f867f05ca 0x151c07e851b099e 0x9c01280f7000a) (w 0xf5411f84f10e22 0x13a433a89e7096a 0x4f401784890dc2 0x1b412f80830032)))) (q (q (q (w 0x19405180890136 0x8a401885b10a5a 0x3f601080d10b6e 0xf5407e85bf1515) (w 0x122404489e7096a 0x14b4032809b0146 0x16dc11480310b62 0x1a9207ec02101a2)) (q (w 0x16c451d821f0616 0x9fc04b83130042 0x57c064823b0012 0x19405180fd1276) (w 0xbc244852d0dc2 0x16dc01885b10112 0xbe01080d10452 0x57c0f9823b0011))) (q (q (w 0x2140b140898146 0x2406482e50606 0x122407b827104fe 0x14b403280310146) (w 0x8424185b70b62 0x8c08f85008013 0xa242f18afd0d4a 0xc4c11d82e30446)) (q (w 0xcc40a88ae30112 0x940368007000a 0x28c50e801904be 0x16c4032809b0106) (w 0x1b443240858b6e 0x346280883c8113 0xecc1ea823f0b51 0x6c044861f009a))))) (q (q (q (q (w 0x2a542218009010a 0xbc003800513ce 0x64051825f01ee 0x194018809b0106) (w 0x120c2db85b10a5a 0x2601083470042 0x1d3c017c4830b6d 0x134c39040838042)) (q (w 0x8404180310452 0x120c01083448107 0x187c12f801c810b 0xf9c01383750132) (w 0x14b424486e10106 0x8a423e8761099e 0x8400480850b6e 0x2145438228803b))) (q (q (w 0x232437040278042 0x1d8426784890113 0x2142db822908fa 0x1a0207ec0210012) (w 0x143450d8b770736 0x1b401285730a8a 0x25c1968099035a 0x56c35280c90b2a)) (q (w 0xf9c2228151009a 0x12241c485b10106 0x11f43b084cf079a 0x3f430f80050b6e) (w 0x9c00380090b3e 0x8a407b852d003a 0x1cb2041c021010a 0x20c55385f10a82)))) (q (q (q (w 0x9c20a80fd0c3e 0x1224370859f003a 0x8a423e87610a56 0x8404280090b6e) (w 0x64134880c803b 0x187c0b083330d4a 0x122437083e71192 0x14ac2db8761099e)) (q (w 0x74114800908fa 0x291a013c021010a 0x2324013861f1302 0x16c4003801d164a) (w 0x1224370859f01ee 0x11f43b084cf0a56 0x2404285b70452 0x1b345a7401d8042))) (q (q (w 0x584352839b0ad6 0xdd423b8415088a 0x2c944da88c90c3e 0x122437080f7000e) (w 0x11f43b084cf0a56 0xf342cf801d0b6e 0x8a42d880090a5a 0x2a9a013c021010a)) (q (w 0x740138ae3095a 0x14b4370852b079a 0x16c42cf848908fa 0x8400480850452) (w 0x4dc25c4009800a 0x2d140d8401d8872 0x2042d88009003a 0xe9c296401d8b62))))))) (q (q (q (q (q (q (w 0x57c06480968043 0x8a2013c05f132a 0xafc5bf40218042 0x10e45d9808702ba) (w 0x2401081b1018a 0x6c2010c5b10452 0x74010813b026e 0x120c00ec0090b62)) (q (w 0x782010c01d0612 0x84040c7211136 0x50416e401d803a 0x8c40a1402181f6) (w 0x275423c806b80d6 0x2e2041c7a101e6 0x694374801b0222 0x51409983390922))) (q (q (w 0x8400480830226 0x1ba4088801a8107 0x51409983390922 0x10dc01080090226) (w 0x120c03540858106 0x20c21580850d2a 0x14b436182cc80d7 0xf944bd835d0dce)) (q (w 0x91a041c339034a 0xe5433b84751166 0x1c0435e85ef0106 0x1b420a819f0ad6) (w 0xa4c19d81750f42 0x6c15980ff0726 0x1f9419c81930172 0x8400487f1034a)))) (q (q (q (w 0x19da041c01d00d6 0x3cc0ba8055090e 0x1efc0678aea810b 0xe241fc40879326) (w 0x6c043846f0e76 0x2d9c19c807d00be 0x1ac04180851326 0xf743f84083803a)) (q (w 0x18bc079817500fa 0x84004808313ea 0x25da041c01d00d6 0x20c0a2813307ba) (w 0x2400e802100d6 0x860c787b2803b 0x1ae34e83e50736 0x6c0c780f10f71))) (q (q (w 0x1d4001864901ce 0x231447b806b00f2 0xd7434e80bf014a 0x1674382856b0d7a) (w 0x242318aef00e2 0x44c08180d3003a 0x2fc23b89f50036 0x640b283390912)) (q (w 0x53c4fa80f30676 0x23141a84083803a 0xe3a042c11307ea 0x1eac18c8085118e) (w 0x74089814f0106 0x3cc19d801901a6 0x1341fa408393ea 0xc6415288c7110a))))) (q (q (q (q (w 0x243f887ab02aa 0x27d4079833b0032 0x4641ae806a810b 0x1ae21d83f508ee) (w 0x63c3cd87ad054d 0x1af403586410d16 0xf74052856b09d2 0x5d400d806d010a)) (q (w 0x7400480830672 0x1ae4fa80f301a6 0x143411784230bb9 0x24544c281bd0386) (w 0x255c0c783150f66 0x298c27481a30d16 0x44c3b88293118e 0x2ed426b89ba8107))) (q (q (w 0xd6c1ea859309e2 0x82042c09b006e 0xf2c2c68bb5054a 0x104042838906b6) (w 0x7434e808308fa 0x6c19d801901a6 0x12c02c81130672 0x1ac03e817500ae)) (q (w 0x864fa80f30c5e 0xd6c1e5858d06a1 0x231c02080850712 0x6c19d8019003a) (w 0x12c02c81130672 0x1ac03e817500ae 0xc644fa80f30c5e 0x11f406980210f56)))) (q (q (q (w 0x278c3f8402193ea 0x10420d404b87fa 0x1efc06780f315d6 0x15e41e83390036) (w 0x57406182ad0231 0x10bc063845712b2 0xff43f8804b025e 0x7419c800900ae)) (q (w 0x8cc030404b8042 0x17c079805d044a 0x15e09887bf00fa 0x30c1898289023d) (w 0x10bc063845702ba 0x15c1fe87f1025e 0x640258885075a 0x74004883d0676))) (q (q (w 0x2bfa025c3550042 0x2c0a02bc0f3038e 0x7423e8059838e 0x7d401c404b8096) (w 0xda201cc09b013e 0xf2401c40618262 0x17c03084e71262 0x24079805700fa)) (q (w 0x1ae00e805880af 0x95a041c12f1431 0xecc38783d50412 0x6940d087e515fa) (w 0x7400480830fda 0xcec00c80650f7e 0xc6c08f870e810b 0x6843f2858b0526)))))) (q (q (q (q (q (w 0x19041534087834a 0x224404cc4e90d16 0x2e6149811f0fee 0x13ac05c89091075) (w 0xc4c1568bb3082a 0x29409780c502b2 0x309c02083cf010e 0xcec00c80850986)) (q (w 0xce400d800900d6 0x7402580570f7e 0x2d9a035c02100ca 0x1b9a042c7e50106) (w 0x21e3df80090ea2 0x214043808300b1 0x19403583c90ec2 0x12c02b87bf0012))) (q (q (w 0x2d3202cc021003a 0x2e423a81a30a1a 0x2d4149815d0626 0x275c00c84150876) (w 0x294097835b0676 0x741d783390036 0x14b40e3406b8f7e 0x74004806b0fda)) (q (w 0x14b45b340858f7e 0x740258057010a 0x16427380590042 0x1aa02bc04b003a) (w 0x20f400e835b1262 0x243df87f10096 0x13b202cc02100ae 0xb24379806b94f2)))) (q (q (q (w 0x20c058815b1622 0x19404c804107ea 0x1fc4052812f00b2 0x6c00e80090f7e) (w 0x20f443f87ef0672 0x8402b833b0032 0x184575804080b3 0x16406780f307fa)) (q (w 0x6c0258057107a 0x12e010801d0672 0x44004812f1159 0x464c980f30012) (w 0xf3c1f9830f0869 0x103435e834907c6 0xbf41ae836f0ad6 0x4c40ba806d1532))) (q (q (w 0x2402080110016 0xcb202bc99301e6 0x56c0af82c90486 0x264c07981750092) (w 0x44098801d00ae 0x12a202cc0210096 0x1b7c244838508e2 0x170c2a5899309e2)) (q (w 0x56c0af82c9012e 0x1641ea841107ce 0x4c40ba804900aa 0x15c008899301e6) (w 0x14b4025801d0042 0x7c2008c04b1326 0x120c0a481430dae 0x194419d80190022))))) (q (q (q (q (w 0x6443ae40218022 0x12e18d879c8093 0x2ed40c5879d0f71 0x120428584c3105a) (w 0xffc241814904ba 0x840088057803a 0x860e788c68023 0x1663d1817b0f85)) (q (w 0x4402b84830e9d 0x2d8c0c2876c80af 0xf3450c844480c3 0xd82042c3550792) (w 0xd7400e89b507ce 0x132043c01100ae 0x1b8404386a5095a 0x15c11480f90912))) (q (q (w 0xe0400483790022 0x1a94252804c810f 0x122401586e106c2 0xde41ae822907ce) (w 0x1112015c3810012 0xaa042c085017e 0x26d4043801b0636 0x4402b80d1003a)) (q (w 0x1a941a5806e8057 0x17ec2d9869b0e0a 0x200402685250bfa 0x241426584f10b3a) (w 0x122437084a509c6 0x2432037c31b0452 0x270457d81230d26 0x134352839b0b2a)))) (q (q (q (w 0x1bc00d8415136a 0xc6c26788c90c3e 0x8a424486e1136a 0x1d842d88477010a) (w 0x14b41da847d0b6e 0x97c440406f8452 0x56c1898b950996 0x42407681070296)) (q (w 0x3442d8801d00de 0x14b41e6859f0056 0xae00880570452 0xd1a037c0cd02b5) (w 0x17c455640858022 0x6419b801a810f 0x17641048293012f 0x263c352850f093e))) (q (q (w 0x1b842f885070e3e 0x9ec13e8a528133 0x1cf42a584cf0b96 0x16dc28d802b0c1a) (w 0x21c04c85930be2 0x13c439386e10e72 0x34400e89b50c3e 0xfd202bc01100ae)) (q (w 0x2324267409981da 0xea41ea85a10163 0x17dc42440b58dc2 0x2d3c25583130226) (w 0x14b405a86a50736 0x17c30f856b0d9a 0xac57784150b6e 0x6c400e89b50082))))))))) (q (q (q (q (q (q (q (q (w 0x6fc00480850132 0x6205ac01100ae 0x97c13a806d10ca 0x32408280a30136) (w 0x2e543ff40b980be 0x3e400d80b902b6 0x187c0d8805f016a 0x6fc01580090b6e)) (q (w 0x26400e80410022 0x214241808500ae 0x1204244822880af 0x1b8202bc0570022) (w 0x34402084890096 0x130c008801d1066 0x15e42248426810b 0x1b344c784670956))) (q (q (w 0xf542c9856b0a0e 0x231435283b30736 0x44c052800b0a5e 0x248c0434099936a) (w 0x2e2a05ac5930a0e 0x2dac35e86cd0d06 0x231c00d40b98ad6 0xe5405c8019066e)) (q (w 0xd7404c80b507aa 0x3444da86e108ee 0x122408980bf0626 0x1940ad81630906) (w 0x118c243835b010a 0x3b40158011003a 0xbc062805708fa 0xbe00887af0022)))) (q (q (q (w 0x1a4c042c27b0031 0x58c5ca834c8133 0x2e62db85b1173e 0x2e4261804b0081) (w 0x1b8400e80d10056 0xbc0d8805f0912 0x120c2db85b10012 0x130c364404b8022)) (q (w 0x2e401388488173 0x16dc2d885071246 0x164c12f8c0a804f 0x29f41ea88490d4a) (w 0x2e5400c80270082 0x1b402a805300fe 0x26d406880570056 0x11f4243835b003a))) (q (q (w 0x6c402f84890dc2 0x16dc2d88009005e 0x12c18980110906 0x164c04c85a880ff) (w 0x1a9408983d50736 0x1040268995009e 0x16dc2d8805f136a 0x17c02783d48133)) (q (w 0x9a027c5b70b62 0x26405a804f02ae 0x27c084810d0476 0x12c189807f0136) (w 0x6c41ad86e100be 0x12242d885b701a2 0xbc241847d090e 0xac008801d0012))))) (q (q (q (q (w 0x144037402780ae 0xf5412185a8805f 0x2b8c256817f0766 0x19436b8039005e) (w 0x226423c847f105a 0x1c843a784810ca2 0xac02b80270452 0x46004801d0022)) (q (w 0xdc1c480551799 0x26b41a1873b0362 0x4f421b846f1202 0x16dc2d882290012) (w 0x1040af401d8022 0x4409c805f004f 0x4d4062813e8057 0x4400481b111ca))) (q (q (w 0x8a2004c5b10452 0x354051402f8a5a 0x29f41e5806d0c3e 0xbc1d4858d00ba) (w 0x88402f83330032 0xd409c83310036 0xac1958329001a 0x442d8801d0012)) (q (w 0x14b2015c5b70452 0x17c00e804107aa 0x16dc11485b10012 0xf9c1348066805f) (w 0x26d410f85a9005e 0x22ac00c802b0d4a 0x1045cf832b00da 0x17c09c801d00ba)))) (q (q (q (w 0x16c400885b70012 0x1d8413f80a2805f 0x32c0068035005e 0x2e7c582832b0652) (w 0x4e400e82290082 0x16c4004805f0022 0xca40ac402f8b6e 0x2bec31540398192)) (q (w 0x19cc5cf807b0626 0xf9c10f80410736 0x256c04d825f04fe 0x14c00c800d006a) (w 0x26d40ff82150436 0xe401586a5003a 0x2409c85b700be 0x10600882290b62))) (q (q (w 0x12e01a8b5f0135 0x12c006832b004d 0xe4020802f00aa 0x2409c805f0056) (w 0x16c41148011003a 0x12b437040098b6e 0x8a40048489001b 0x76209860c8013)) (q (w 0xcd40048483068d 0xafc0ac40098022 0xf5c3fe84a88023 0x21dc41788910fee) (w 0x133419c856b11f6 0x9e00485030d4a 0x1ecc07781330226 0x15f43528647031e)))))) (q (q (q (q (q (w 0x9841f6402b8a06 0xbec0de81c30682 0x13c434d84af05ae 0x224401384e90d16) (w 0xcec00c8339105e 0x33c01d8335108a 0x191c0c787b30f7e 0xac38785030d4a)) (q (w 0xbe5e984ba804f 0x28ac09887bf019e 0xac38780270ad6 0x1334323818f0f66) (w 0xe600485030d4a 0x1cec01b83890135 0x17c03e80270072 0x63c3d9802b0e1e))) (q (q (w 0x140c352857d0c8e 0xf4422b889e804f 0x4bc062815902ba 0xb140fc800e8057) (w 0x23c0488c190b92 0x2542e3400f8482 0x3c04187f50b56 0x97c13488a90056)) (q (w 0x14cc03684e9080e 0x211401380a501d2 0xcec19a882f0032 0x191c0c787b30672) (w 0x22443fb86a50afa 0x11450f400f8a06 0x16c55d40278086 0xde28686f48057)))) (q (q (q (w 0x249416c82890ba9 0x1ef443e4039838a 0x12e5228b988083 0x2cf40bc89f106c5) (w 0x246416a8468809f 0x2932029c72b0c76 0x237c3e440558502 0x2efa02bc7c70fa2)) (q (w 0x18c2d3896908ae 0x19e45e886e80bb 0x10648c80530081 0x1be149833f0601) (w 0x1f657d831b09c9 0x8e203fc34f06ed 0x17fc276408384f6 0x246070801a811f))) (q (q (w 0x25628981790dd9 0xbaa04ccbb91139 0xe5c04387b7045a 0x107409188eb0956) (w 0x13344da80d10dc2 0x1a3c2d7852f0012 0x59428389231256 0x1bb428887b6810f)) (q (w 0x2d606f80a382f2 0x2e641e8b471089 0x2fe3a183d91755 0xc6c265881105ad) (w 0x1cc05f87ef05e2 0x6c07086dd00ee 0x474274868b0246 0x28ac31f85071256))))) (q (q (q (q (w 0x2fe00484cd0ad6 0x30e2978249066e 0x29ec53e8afd1161 0x217c45d828903fe) (w 0x1a9428b831b018b 0x1a3c0618019022e 0x133406881230a0e 0x21e04381650012)) (q (w 0x21e04381651369 0x13da061c4ad1095 0x142c4958a2b0986 0x116c20485070ad6) (w 0x21c0b28009099a 0x142c5578832818f 0x5fc22d81bf0812 0x31e0438165018e))) (q (q (w 0x1adc0c088350f0d 0x21c06380cb82ca 0x31e11a8ae2810f 0x3360b280cb1369) (w 0x21c06ac165099d 0x5e45dd85dc81cf 0x1c3412880df05f2 0x645c582690d3e)) (q (w 0x13342978165066e 0x19d435181870fde 0x3a600484e90ca6 0x6c076c0e115d5) (w 0x23ac43380e901e3 0x28ac366871f023a 0x13a42b585070ca6 0x3444da8067083a)))) (q (q (q (w 0x240c384cd02ca 0xd9c4aa40e981ce 0x219c28886eb02ee 0x1b340b687b7023a) (w 0x13a42b586531456 0x3ce20e87e31096 0xcdc00c80b50d8d 0x1dcc08e88eb10ce)) (q (w 0x28ac27486530a5e 0x1b34283871f1846 0x24266841d0ad6 0x297440d8898816b) (w 0x194c34f40f782ca 0x11c05140f989d2 0x37c06d825111c2 0x6413480f902d6))) (q (q (w 0x308c05a80f7066e 0x19d4366871f0956 0x1074274856b0a0e 0x39c07480f30246) (w 0x14bc00484cd030a 0xc9c40d87868147 0x59405186b7016b 0x3ca051c0e90302)) (q (w 0x2426680e115d6 0x39c575883a81cf 0x14bc051801b01c2 0x19f2051c009099a) (w 0x206c3c040e782ee 0x6fc06880e98eba 0x3ce0c0818502ca 0x29f457e8005075d))))))) (q (q (q (q (q (q (w 0x9440dd81ff0e26 0x1ec274867504a6 0xcdc443801904d2 0x61c004817f0a2e) (w 0x3de0648994800b 0x59435281171219 0x3e60918009099a 0x3ee44c881b0ee5)) (q (w 0x6fc030881b0f21 0x45c07ec18102ca 0x1407c83370032 0x133404380f30246) (w 0x26d2002c0a30012 0x6fc00280b5816a 0x1c4a002c18102ca 0x2e2453d81bb000e))) (q (q (w 0x13a4257868b0512 0x6c07080a30a2e 0x2fa079c009099a 0x6c07080d10d8e) (w 0x5942748653099a 0x3a40df40bf8012 0x594074c181030a 0x3e62978005017e)) (q (w 0x1b34475841515e5 0x2bc25782890ad6 0x2fc07c80d501fa 0x6c07080a30a5e) (w 0x140798009099a 0x5940df80b5010e 0x2f1c3b040058302 0x19a2031c0631016)))) (q (q (q (w 0x261431e408782ee 0x7ec16f8ae9158a 0xa628b804d0052 0x93a026c0e100a5) (w 0xd6437240538376 0x28e28b84d9140a 0x28bc0e581ad14a5 0x6ac1d281db1166)) (q (w 0x145c435802908ea 0x231426a4029866e 0x2be28b89290862 0x2ca006c1650019) (w 0x130c26f86e50962 0x76433d40b38b62 0x10540db835d067a 0x1e9c014809109aa))) (q (q (w 0x2cc4f588190fe2 0x16c406884cd000a 0x145c004818702ca 0x17e422d400d801a) (w 0x6143f440b382ca 0x14004897f02ca 0x20143c040b5801a 0xcba06ac4dd017f)) (q (w 0x17c42ec8419051e 0x68c4ab84f10e4e 0x7fc134825081e7 0xcdc2c48019123e) (w 0x18842c980f30a1a 0x13c427487390cea 0x1de418d85f10f3a 0x60426688990f26))))) (q (q (q (q (w 0x3404084dd0166 0x3ce0048165000a 0x35407984dd1009 0x5940408181016a) (w 0x1d7205ac00d000a 0x2fa06ac01b15d6 0x6c07080d50302 0x137405a8009099a)) (q (w 0x614002800d0102 0x6c0708aeb02ca 0x2d600484cd016a 0x18ec1ae8adb1711) (w 0x6c28b81a3036e 0x105400484cd0122 0x27ac059802909aa 0x3404084dd1032))) (q (q (w 0x3605a800502ca 0x25cc0dd8a830c25 0x145419b801900f6 0x13a433a84f10e4e) (w 0x34407884cc8053 0x1a94014800902ca 0x340b280d10dc2 0x24603283d48053)) (q (w 0x138a05ac1650dc1 0x98408f80010572 0x8c4b9833f04c6 0x14bc19b80191716) (w 0x13a433a887f059e 0x59406886a5030e 0x605a8029001a 0x17bc2bd850d0bcd)))) (q (q (q (w 0x2fe102831f0b32 0x18c408d81c3014d 0x23a40f280bf04e6 0x1fbc0c285af0636) (w 0x1ce434d818710fe 0xa24283898f09e2 0x2e2407084af0516 0x59406881a30c76)) (q (w 0x29e00d8009099a 0x1cc1f685590c25 0xc5c17d86dd00ee 0x15ac31f84f10e4e) (w 0x1c340e64073895e 0x9bc31886610b9e 0x13c434d84cb04da 0x1cc03bc56b1456))) (q (q (w 0xa2c5c480a7110e 0x21fc0d184af0c76 0x61c00d80e10fde 0x2426680d10d4a) (w 0x3429781650002 0x1fea000c0b50052 0xec2014c197049e 0x142c34a89530276)) (q (w 0x240bd853909ba 0x1ce000800d000a 0xf9c2028ad111b1 0x29e267850b04d2) (w 0x268413283eb07dd 0x2114423859504d2 0x13c4388883f1096 0xcdc0538018816b)))))) (q (q (q (q (q (w 0x137432680b3030a 0x140008073037e 0x1e02053c00d02ca 0x1da05fc75d1136) (w 0x13345c787670636 0x2fc14582310012 0x12bc31d819b1712 0x384297864d0346)) (q (w 0x13740598181030a 0x6c0398165037e 0x140008009099a 0x21ba000c00d014e) (w 0x44c45d4005922e 0x1de14b832080e7 0x29e10285990af5 0x2ce3d888350f1d))) (q (q (w 0x220a05fc8c910f1 0x232442340b38166 0x20e041801881ab 0x3c629285230c41) (w 0x59400088df0c3d 0x5944da8009099a 0x229c46f887c81e7 0x2e6207cc009099a)) (q (w 0x186c3d880fd9036 0x40b280f302f6 0x32c3918878820b 0x24266810511be) (w 0x3ce00080f301f2 0x3e623386910c49 0x13340fe816b1489 0x28ac09381058012)))) (q (q (q (w 0x41e00484cd0ad6 0x7fc08380f90009 0x5944da831b1176 0x15ac36684f10e72) (w 0xe6c0824005830e 0x4002861e820b 0x61c0338165107a 0x762fe801c800b)) (q (w 0x407ec0fd0c35 0x41e0028165037e 0x5940df818501f5 0x129c23640fb800a) (w 0x59c0b4836503fa 0x15ac5158107099a 0x13c5c241098012 0x29141ce816b01be))) (q (q (w 0x15ac35e8237020a 0x133420f81a31346 0xd5c23380990012 0x59422d85f90986) (w 0x15ac36684f10e4e 0x13c0b280b0809f 0x1408380fb0212 0x2fa027c00101e6)) (q (w 0x14027887d0196 0x29142664005820e 0x59430f81670012 0xfec2bb8362809f) (w 0x5e435a86bf0746 0x2e140fe83b7008e 0x24d40b580df01b6 0x2426683651192))))) (q (q (q (q (w 0x268c2b586bd030a 0x1fbc0b2861f0346 0x13c18d88bb030e 0x61c0b2883d0dc2) (w 0x11e00080050942 0x202027c6950101 0x11c0b2809981fa 0xba058c001000a)) (q (w 0x24266811302ce 0x2c3425b402f89ba 0x11ac0b581fd072a 0x28ac00484cd06ca) (w 0x20405884dd0ad6 0x16002804702ca 0x145c023c5270c89 0xbbc30b40b1848a))) (q (q (w 0xb8c19e40bf8c06 0x281425e40db8bc2 0x2f141d2864481bf 0x3ce28b8a6714d2) (w 0x1c1a07dc13b07d1 0x15941ad40fd8412 0x6743f587f6820b 0x1aa417941078332)) (q (w 0x4262af827b0bb6 0x4362ec85f110f9 0x8a088c4990c89 0x1e02011c8e1001e) (w 0x271420741198982 0x10243ae411b8a16 0x3c44241278ba2 0x4be1d287dc801f)))) (q (q (q (w 0x145c05786c306b5 0x2560ce80948263 0x4d6147831d023d 0xa342b4836b02dd) (w 0xb6456a8551052a 0x210c41f81c50a6e 0x268c31d8845103e 0x250c41d41378346)) (q (w 0x4fe58581399086 0x50642181c10eb9 0x3e20a1c41d13c1 0x24bc602830503fe) (w 0x264207cc8751086 0x51e00581450756 0x4361498bd70219 0x2540718039036d))) (q (q (w 0xd9449287d70fce 0x13a43458575038a 0x212a0a4c1a31346 0x2b44432414b8c26) (w 0x1534060414f96b6 0x54642388431096 0x2b720aac8df1075 0x1f0c3e8893912de)) (q (w 0x5662c9858e82af 0x225c2da89490059 0x464425402d88a6 0x9240ee41198d42) (w 0x576124822282b7 0x620afc2490679 0x924045416184b6 0x59e12c80188117)))))))) (q (q (q (q (q (w 0x1e7a0b5c2491039 0x92423a41798492 0x6461248b008313 0x2e5a0cecb430031) (w 0x924529419f8492 0x6ae53f8018834b 0x7ba0e0c2491421 0x92422a41c78492)) (q (w 0x73e27a80188397 0xa120eac5db0031 0x92449941d98492 0x24e049801883bb) (w 0xba20efc2490865 0x74400c41e58492 0x36e12480da83a3 0x133200cc1090031))) (q (q (w 0x243c3d841098012 0x14441498a6083df 0x6e20f8c52f16c6 0x6a4053831f12de) (w 0x1bac0f8859511e2 0x156439c895706be 0x13c40d187050aae 0x14bc4cc859d120a)) (q (w 0x1f643ea87cd0f76 0x14345eb851683e3 0x64403f83ae83e7 0x28c4399407f8312) (w 0x52e3c0814b071a 0x17bc23484150bd1 0x134430880d90512 0x28ac2788727099a)))) (q (q (q (w 0x171206cc7910ad6 0x7b41f385050e6e 0x2f0c2a584e30896 0x28ac084825f0c26) (w 0x13c42b584cb0e4e 0x1f4418d88c90faa 0x143e187cb0fb2 0x212c06a88428323)) (q (w 0x7b649e819081ab 0x268c3f380951249 0x7d627481a30d16 0x1f9c3eb80e302ed) (w 0x228c27e81df0352 0x1c3413082630ff6 0x24f418d88e90bfa 0x42416784e31772))) (q (q (w 0x1c9c34d819101aa 0x356274868b09e2 0x3544258751115d 0x1b433840d58322) (w 0x5d608982ff02ea 0x6a619282610995 0xb4c16b80a90c66 0x138c34585550bfa)) (q (w 0x7142748905095a 0x77e3f1883f1086 0x38c0fcc1750401 0x71416982d7019e) (w 0x132c13184e90d16 0x1acc5d5862683f7 0x1be4560837d06fe 0x17f413081fb0fe6))))) (q (q (q (q (w 0x132c51585210bf6 0x15ac48284ad09c6 0x4242d781df0636 0x8060c880d5127a) (w 0x220c18d81fb1279 0x424100883d10fe 0x98c0fc42018322 0x132c16980cf01c6)) (q (w 0x7e6274868b05ae 0x7b45c082058212 0x212c44e88a70636 0x64616781910402) (w 0x1d3a0f6c8c90fa1 0x17440df8409106a 0x80618d84cb04be 0x1f0c0c881ed0faa))) (q (q (w 0x86e49e8215800a 0x245408685311209 0x68c345895702aa 0x17c45f0410d89d2) (w 0x1c2c10381f4843f 0x38c0a8817582ea 0x71416982d7019e 0x268c274868b042a)) (q (w 0x86c2ba88cb0346 0x240c45141518212 0x13c434d81511086 0x109408641518436) (w 0x5440c889150f02 0x13a434580bb038a 0x77a05dc1090436 0x33c07180bb02ea)))) (q (q (q (w 0x13a434582d305ae 0x42410a8575038a 0x10243b540bb8436 0x132c12f82670ba2) (w 0x2ec421810d8636 0x2ee0c881510436 0x2ec002893d0fb1 0x2e0418d820482a3)) (q (w 0x1f6442582cf02a2 0x2ec453889d000a 0x3b607681088177 0x7fc2c9806f0b75) (w 0x1d241ca85910b0e 0x146c07687cb0c32 0x141c34780d10212 0x15ac35e84f10e22))) (q (w 0x1762037c61f099e 0x42a0a8c5250a3e 0x5d6084861f038a 0x8ac10880a9010d) (w 0xb5c01f80150332 0x219446b891505a6 0x9a43868015838a 0x10f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,1805962143481282566),(2,16644522015),(4,215),(6,1117021915707818015),(7,15705309290),(8,6678527585338155761804),(10,6288294727676274688678202582630447),(11,411078048925814595148352666896638757109794),(12,616566985868110790746899890222),(13,1490998),(14,114861826256151609975734325),(16,65892287042749350055206967),(17,747786514153796188837176008718),(19,58830448975883),(20,1360219032015683619),(21,30225064172451617707278351),(22,1121528813467189278),(23,12618586376740551254043),(25,69520097636370897739046937),(27,1612416774937829446),(28,886458763679773548573985464342),(30,1396146124410445865),(32,127248593081348227099713558),(35,8892389116449197031538),(36,102264245534745),(37,1035914785915068438),(38,15532703508846111809567),(39,123709756260506),(41,1360178904270495786),(42,465522895143705830355691866586227329286150),(43,8486484176283508826142),(44,102265185861690),(45,1751926095852224527),(46,9187564043222757122193),(48,8634116644881075945578),(49,596753294007457792766359249038),(51,8265123232001669980187),(52,63228026216470),(53,1080987062314164271),(55,594282251735396073903703875639),(56,6862891420187701469210),(57,85216178167850),(59,19109741775203183226652356906829799434),(62,67707889390466241860689950),(63,39050758172415139412622378898407079983),(64,123709756260508),(65,1085497266796634158),(66,132503030603822),(67,6491138687271034112440052677533743),(68,1117015863494320231),(69,711647365468045359),(70,4665404862538723675837768451358734),(71,297140067983800887304924856354),(72,71334740861516989502562449),(73,9187564030580252352558),(74,4206335084793312657414),(75,442414),(76,8486515704229679382559),(78,517972787932479526),(81,41210936229538910693161489344259833970),(83,1630361895557357613),(87,71032915284526946693070962),(88,1121528814138876018),(89,8892366527523834789912),(90,74962256307206960695336994),(91,131952066846832),(92,104580717481800496901996570),(93,1117021915640709175),(95,1121523862712033394),(96,13208337187767973240879),(97,136351925035066),(98,3501536899980256258043173314592711440985219098),(99,4462669910881929874800419665969290),(101,1085491219884883999),(102,132505781616671),(104,123157785854010),(105,123157785837626),(106,9150666050929377624119),(107,963870386419859479),(108,70730056338533025873477687),(109,4969752433894334578095672135663663),(111,8855495625552529277082),(115,1382623778508455942),(116,1013412181343420447),(118,63225878470687),(119,716157013416091783),(120,25502195772),(121,9187537021628080119922),(123,66497598507309101627875467),(124,63145348291003744990502854103137042524),(125,986401031759044747),(126,58827831918639),(127,15033630744),(128,1121520566727778418),(130,1121524415823773900),(131,15704399907),(132,86),(133,93698613920561149874987046),(134,8892366595144202805295),(136,9150643533480996814962),(138,981886983817388059),(139,3948013107171844939802),(140,74961296860323657812492343),(141,1080987620392665232),(142,104584702257691367991140371),(143,481918149437308975),(146,1035928528602734689),(147,8892344055710555258896),(148,143611321533501596293037899782),(150,222846737750257574251306500102),(151,8671010166568298045554),(152,596758131850837812301245366386),(154,517972784979550255),(155,38884584291486334148847883814657450006),(156,846820508149446098104359534614),(159,69521278245990073358565398),(160,569508638435058254529113284655),(161,517967289569173578),(163,8670956120620299018355),(164,71028598223926864126599215),(165,62480653153573281178749314392631230519),(166,102265051611194),(167,72541378996580017582235678),(168,203417369485362),(170,8043618148896886939706),(171,7505105642341250392962945882972190),(172,1058470168655405131),(173,819747502366441519),(174,837764100167647279),(175,102266796490799),(176,11476983854),(179,11879669806),(181,8560329705972183662639),(182,517972787127312415),(183,264949393471234821048244518918),(184,13355951674953587712047),(185,131957301944492),(186,767592345856542713036709224495),(187,1823976541990764550),(188,71032730754029767500193839),(190,581898015048859899945064489075),(191,1058472921126355058),(193,1747451636638908488),(196,8670987639222432776239),(200,1117019166458986551),(206,1085496717980573742),(207,72543223797111273687187503),(208,94018043199622),(209,420),(210,8707921672960638025775),(211,2312459644814519774912772210810914),(212,385069),(213,9187537021624724111406),(216,1008893187748610182),(218,963857187179053078),(219,47834259308566),(220,194621209362531),(223,1294492),(224,1035925232282550319),(227,126455045496879),(229,75264524655623515695136815),(230,10847144907794660253702),(231,1040455773166034990),(232,8892389082359772487726),(234,1085494517279367214),(235,131955691233424),(236,72543223819644664986796079),(238,8560329705972183736367),(239,8486340009961430900783),(240,10604478608),(242,71032952232041246001872943),(245,1837523629186318408),(246,1035914783834906654),(247,8486204898127272173627),(248,614090803557832878225659191326),(249,916146661986501892092209881143),(251,127006882013353),(252,3225158172855063879827213930324006),(253,393696066022346665017970450479),(254,56630687907854),(256,132506251935803),(262,1630361895557357579),(263,1085496168560730313),(265,72544035498893657992716330),(270,188022327492678),(271,931005871798895159290555686970),(276,15033680024),(283,196828017123363),(290,1121525515335147634),(295,1360149213027319846),(306,13577348635934796931113),(309,1504261105521393678),(313,2271877479334687806636249575604240),(320,247614305093047990154204168202),(323,1058466323049431179),(332,36272091640008663909163026),(333,11289920815357093109778),(335,15053047625036465766440),(336,8855491099954480889904),(337,7564011833272860573841),(338,481918149437284378),(339,4828538781645542729975934756489438383936126994),(340,131951999451233),(341,837769598330101906),(343,819754100241612915),(344,837768498751094899),(346,131956428996720),(353,1058466323184050376),(357,136904768463029),(370,6752323568832181616776),(371,9187564043223428407410),(376,1769933346462318598),(377,616566985978867816384903127154),(378,14942272545964605792262),(390,136904298856605),(401,1842027227269890082),(403,119857371807834),(429,14228750536),(441,9150643533478043730034),(453,1080992018707652811),(455,1302582),(464,6774572423133787505701352387002382),(476,1630361895557636173),(478,1630361895557537869),(479,58829979705429),(480,123709756268701),(482,6937411062853300212681509058510882),(483,911196413097301855018427416623),(489,1058472916629209118),(495,183623811153990),(496,183623811153934),(498,183623408467982),(502,247605841542286926641138581510),(503,299615645646413261468437119010),(513,8634089656823047585906),(514,123709286916241),(515,8782530964222715566986650928168974),(523,52174227224088951577941800193437548550),(530,132506252435609),(532,14315123814493904920648),(542,120410684416114),(543,94912114339020486568452143),(553,136905372737693),(557,132501755527199),(558,9187564045424129581225),(559,126458870857830),(560,36271648796553706417479720),(566,1540278906820018198),(573,16711868620),(582,111834161457776018038775858),(585,4243161012352003268634),(589,9187577556224219463794),(590,9150598488137800417432),(591,13355960682153648021546),(593,986399382491603083),(596,193520556802128),(598,991347),(599,3691397142),(610,9150670542429946863646),(611,1414163272303001611),(613,491568),(615,16107421808),(616,47832447205401),(618,71032915243979706371031154),(625,991348),(626,62129588371516),(628,432),(630,483376),(631,14020070494803673833564),(632,413),(633,1585320400987529296),(636,8634058098082430205982),(638,8855473083357954695207),(639,12618090908207934595091),(643,416),(644,1450043),(650,15705333875),(651,129208120270962),(652,15705358563),(653,15436898419),(654,1062974317032202355),(659,1085496717980836020),(665,716158662683549838),(667,7261682063565781206096727329161263),(668,136349911769116),(681,123709823869082),(685,126458870759526),(686,1080993118353195178),(693,428),(695,1080992019110232232),(696,1080993118353334442),(718,424),(721,9187564045425672847533),(722,1058458625931321514),(723,1121528812594897041),(726,131957301805228),(728,15033680028),(730,136905372737755),(731,15033680016),(734,62129386946608),(742,1666451723256750181),(744,132506252345520),(751,9003029041347177382002),(761,206716307136597),(767,2434171436923296868801944423374882),(768,136905641074802),(771,134704402956403),(780,1080950778497736734),(781,126453501706271),(783,126458870874214),(787,103375628089504463476916294),(791,15033663632),(793,2312442300355490579888528234397714),(796,15089887040847405711394),(797,3449143),(799,3514655),(800,3547451),(802,129208120082546),(805,3186971),(810,14499591230488700059682),(812,3187043),(815,1058470171474796714),(818,1121528813601956049),(823,247723820377620494),(824,463901001343385614),(826,3547439),(827,986399382491603098),(828,777520040665260331767813251119),(835,132506252378321),(837,3547447),(838,1085481871217631337),(839,3416379),(844,711649014735487006),(847,1288055334031802390),(849,3547457),(850,128657894129770),(852,8671014676764995158130),(856,1080992564033462302),(857,3318099),(859,119857371906138),(860,129206643695786),(861,32989308665882),(862,3514703),(864,1058466873409265803),(865,1085496717980950733),(866,16711950540),(867,10551947470166701629462),(869,8892371075658583056529),(870,3514715),(871,1062978718434410635),(876,126454441230353),(878,17044175241230),(880,136354475524216),(881,15101165721),(882,9150643533480191475826),(883,1080944184179867760),(887,1616858794263642160),(891,202317723697169),(892,277330306866150144393750085666),(895,3383659),(897,128653330300959),(898,3481963),(899,3959832618),(902,175929444237359),(906,916150591327488634579128811570),(907,481941791085092944),(912,10604478616),(914,47833453879327),(918,63779392733266),(920,12322888959833321889823),(922,1121525514999603314),(927,1080992568462647392),(931,1396163716932059167),(932,12322934004627232448586),(933,15089945614031377539106),(934,129206173704365),(935,10604445840),(939,1441254145943535646),(941,16711778457),(944,132505379938449),(952,4243233054552609906714),(954,8707921675711766282354),(957,136904701452454),(958,1013396787845799966),(959,1121528814138884321),(962,123705662603294),(964,1013396788047192094),(970,1896063275570085919),(971,1396172513025056790),(991,716158662482206859),(999,986403230916870298),(1005,1085496168627699915),(1010,837749804301860922),(1024,8121098313),(1027,1085496718383489169),(1030,62129588273200),(1031,26391433527334),(1033,1121528813870399702),(1034,1666430276136091730),(1035,517972787932512298),(1037,123705595469969),(1041,111829881547431942942285874),(1042,98967590625448),(1050,132506251927705),(1068,517964540790104090),(1070,698230523689775900813758185482),(1071,1414180314733232159),(1072,113648177664750485792235550),(1073,98967590600871),(1074,463901001410535438),(1077,1017933924591100018),(1078,31133049948863736691679246),(1080,7505070978810781734718419558088734),(1081,123709756498077),(1085,136904298438801),(1088,8264934065427245531272),(1092,1121528813870358728),(1095,9187564043223227007144),(1099,136905372737756),(1100,136350046290040),(1101,123709756219537),(1114,1504264404458881094),(1116,1540278906014588935),(1117,32989308600346),(1123,517946946456313882),(1124,8121098343),(1126,3481959),(1127,4464639043075850993704),(1131,11142297321521979711530),(1135,63228831555671),(1137,136902889349273),(1139,282280554095039643588122443794),(1140,21475319856),(1142,827035228702344553834146553870),(1149,3514721),(1150,3481935),(1153,175929444229167),(1154,991336),(1155,8486322008206566809616),(1158,1499182),(1160,3481903),(1161,1711431636585504828),(1162,1396179110363324454),(1164,3449175),(1168,1540414696841625607),(1169,3416445),(1170,13208332681419566800943),(1171,1044962122311319752),(1173,3416411),(1174,9187564045425673085073),(1178,235851083202582),(1180,8633787858466026315806),(1182,1302574),(1185,12618090917005437362198),(1186,3481969),(1191,11585037213481465929757),(1192,120410080493651),(1195,3449203),(1201,129758143275051),(1202,130307833036972),(1203,2028471242300489109506482273075206),(1204,1121528813870096557),(1205,58830046847058),(1206,127008760782983),(1208,9187564044875917402320),(1215,8670983144970533838963),(1217,13208332681418425950255),(1218,129207784136843),(1219,129207784038539),(1222,8670987648570161209459),(1223,3416427),(1224,8080637785666051260531),(1225,15033630864),(1227,1531950),(1228,7584096348),(1229,131951059410991),(1230,1711429987989159996),(1232,1657386792460615727),(1233,3449191),(1237,8486511180284925698087),(1241,827035228664883612133678768142),(1242,123159933337690),(1249,1121528813870252205),(1255,14362927238),(1260,8892168412026620747834),(1263,175929444229161),(1264,53332421525578),(1266,6510313552),(1268,7583785007),(1270,1630365194696540234),(1271,277330306866150144393750110242),(1275,7674638252319962095662),(1279,1085496168627806416),(1282,1080993118353596618),(1285,1657386792527863855),(1286,1121520564580032626),(1290,75264487744095128156168307),(1291,8892253978219175354504),(1295,58830449360938),(1297,63779258589244),(1298,8634112156672665083962),(1299,62129588412464),(1301,3514711),(1302,123708816728209),(1306,1657454962584330287),(1307,767614104123074874962191179814),(1309,8670960626971792859293),(1310,170436315242534),(1311,7248511035),(1314,6912925718),(1320,127558852821206),(1329,517946396431958042),(1331,1121523315976364201),(1332,1121520564311597170),(1336,16443146355),(1337,1040455773099180166),(1339,923349533773119624),(1341,8338910223695174844530),(1342,1058472919582457970),(1344,4243233078744013266991),(1351,72544220132991775053922418),(1353,1067473522573025395),(1355,124806650757288),(1358,1504242962169978911),(1364,111230030553349177599197214),(1369,130306826453197),(1373,14315123789751940145186),(1376,14905419600110645796898),(1379,1121523862913581171),(1380,120960977551507),(1384,86871082655759),(1385,9187537018878160076914),(1386,70730646787462470421659686),(1392,1008921229120831632),(1394,1414162722278776874),(1397,63225878470678),(1401,115460667285618),(1402,111230030895630445860749342),(1405,1008926173902381086),(1406,129207784546474),(1412,1035914782559297551),(1419,130304208887976),(1420,8670960626972396986483),(1422,1035914781552861214),(1423,810742502202261534),(1424,886440030384621484789832400926),(1425,1085496168627437740),(1429,127004733890631),(1432,123159598211216),(1434,224308023312483),(1435,1044962122311319761),(1437,3948067150367910387726),(1440,4219186909172772639737895221051422),(1444,8892141388778314014750),(1445,1121528814205984944),(1450,13355929156955920621615),(1451,981871586695684126),(1457,1040418382992457758),(1459,123157785804858),(1460,1396179110363324438),(1463,8855495625552462184620),(1467,1008926170479853643),(1474,1504258906229702670),(1476,1396163716931960863),(1477,1008893184392421391),(1479,131951999713392),(1481,13355951674954057474095),(1484,126454441640038),(1485,8855491120853322301482),(1486,1067467472507117710),(1491,1121530463808970936),(1492,131956429013104),(1493,6510305360),(1498,12483526717),(1505,188023401275474),(1512,8486322015906839584791),(1513,188030649032726),(1515,111829881506892948957519927),(1516,1080966171660525626),(1521,9150639005135377129515),(1523,1008893184191373342),(1524,8855491099955487432747),(1532,136904298447004),(1538,8486484144393913065499),(1544,12322934004627232448526),(1546,131953677172766),(1548,6789108968389319221384),(1550,126454441230433),(1558,104580717184511244448808986),(1563,1657386792527921199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b143a78a2d0e41 0x7fc0ac41f5892a 0x2bec38389e1147e 0x107424981230f96) (w 0x48e1498109136a 0x211a0acc93d00dd 0x15d4102c843010e 0x1a2c33a84f10d36)) (q (w 0xa9a0acc15909d2 0x1a2c08480cf01ba 0x44c25782118c82 0xc6c38388c70332) (w 0x56410ac29302a2 0x13a40d1895700de 0x61443d875c80df 0x1b1202cc7c300b2))) (q (q (w 0x197a0acc00912fe 0x75e43d830d03ae 0xc6c383802103fe 0x146c02c829302b2) (w 0x24f4037c0bb00de 0x88e24a87808437 0x19d4278869b0409 0x1e3a102c4e90d16)) (q (w 0x8541024225892a 0x13a40d1895700de 0xf12037c5750436 0x4240c3861909e6) (w 0x85639287ca840b 0x13c436f84a1040a 0xd942b58a2b0d7a 0x68c4d182370c3e)))) (q (q (q (w 0x2d5c4cc42058212 0x81410a81870552 0x424037861f06ca 0x164c4b14205927a) (w 0x7145058749049e 0x1c4441e8843108e 0x1af4274867509e2 0x86e10281090ad6)) (q (w 0x1bc08482050292 0x8ac38688a28457 0x13c434d821b0636 0x5240844205840a) (w 0x8ae0a488828437 0x532116c4950e9d 0x8be43d814d892a 0x24f408488470282))) (q (q (w 0x50605d820503ea 0x86c3d8818b0449 0x1e3a112c93d0782 0x266c01984950292) (w 0x7d449e814110f6 0x1bc0848205059e 0x7bc43a40338176 0x50411280330436)) (q (w 0x81403781f5127a 0x71448a40338176 0x146c09180d080df 0x20f40a1883a8283) (w 0xf7c0b48be68287 0x164c1ca8a3f03fa 0x231c0ff85890b22 0x15ac35e831b0e0e))))) (q (q (q (q (w 0x187c06883650526 0x52649e851b0212 0x193a0b4c6c30eb5 0x374071812b0006) (w 0x190425786bb098e 0x67458f412b89d2 0x1d6a0cec93d0e6a 0x8162a581ef900e)) (q (w 0x7440ce850d0a6a 0x268c10a893d030e 0x16dc11483650346 0x52449e81090c3e) (w 0x14ca0a4c0bb0066 0xe543f283e500da 0xd94099818901de 0x210c069875d028e))) (q (q (w 0x424004851b01a2 0x13a43458174833b 0x141412683e082eb 0x164c1088a3f05b2) (w 0x7fc46385890226 0xe54383831b0332 0x5440ba81470312 0x13a4345819d0526)) (q (w 0x68c4ab856b0d7a 0x64c07f81950012 0x21620bac1490a36 0xe7407180dd0252) (w 0x20ec0a181390992 0x8445b441398fc6 0xc6c0cc88c70226 0x173409c82930e0e)))) (q (q (q (w 0x63c0c381750282 0x15ac51584e90d16 0x42400481a312ae 0x20f44d589148273) (w 0x13a434582cf0272 0x249442141398292 0x27643b085c88283 0x152c24d87350c02)) (q (w 0x654060850d0eba 0xcc41e88430282 0xb3c05d81a31346 0x50e0a481390212) (w 0xe9427084010121 0x12a2048c75b0b42 0x164c12f85c707ce 0x21d42648a3f0996))) (q (q (w 0x86c2ad845f0122 0xc6c36f819301fe 0x4240a1822b09e2 0xcc05d81490272) (w 0x2ec49e80588123 0x24f401041398122 0x2442da8139176a 0x24422980bb0066)) (q (w 0x210a09cc0330176 0x71416c414382aa 0x1a2c0108c050422 0x68c4ab85cd09d2) (w 0x231c08982930012 0xc6c383819908a6 0x42409c81430526 0x2ec01980910b6a)))))) (q (q (q (q (q (w 0x188c2f7849a8273 0x2ed408481410a1a 0x13c439c88970986 0x6fc49e81a31346) (w 0x24401982cf08a6 0x3e20a1c0bb0272 0x190436681430436 0x13c4274856b0e72)) (q (w 0x225c0df84c3127a 0x2442da813908a6 0x131a019c0bb0066 0x198c1788655062e) (w 0x15642fa810b039a 0x1a3c34580e301ba 0x13a4257890509c6 0x1eec08482930a0e))) (q (q (w 0x1f62048c7c30f9a 0x75424e40bb895a 0x3e6004874f0812 0x2ea085c8350f11) (w 0x4e649e8033001a 0x298c19f824d080d 0x65c15381130d76 0x33c06e891502a2)) (q (w 0x12bc345864112ae 0xa4c08484e90346 0x190433c88e88287 0x52618d86a30d16) (w 0x30c25681430fb1 0x4e6019800d0272 0xdca0aac14909d1 0x10f40b581af0556)))) (q (q (q (w 0x2bc09886e50ac2 0x341e9893d0a2e 0x4e400481108263 0x12d42a941758066) (w 0x10f405186c10312 0x5fc05781310dca 0x145c004893d02ea 0xb3c006813907a6)) (q (w 0x159c528400d8066 0x4c63ad82288147 0x16dc11489f714e5 0x59c2a1838b0012) (w 0x6942c3893d02c2 0x4e6019855d0b5a 0x3409c847b1025 0x73c0d041398066))) (q (q (w 0x2814564898502f2 0xe9457e898d01be 0x4e601981390d86 0x298c2ee811312a1) (w 0x5860d189570526 0x59e006893d0261 0x50c006875b16cd 0x59e167816702be)) (q (w 0x2c64270893d0b61 0x2a4a0bac1670012 0x128c06941798012 0x16340ff815d02c2) (w 0xe941a781390a1a 0x59c0bc817502ce 0x57649e80d08273 0x42409181f31369))))) (q (q (q (q (w 0xcc0d18957127a 0x5860ae81390247 0x12a2091c12302b9 0x20f441d8bd90992) (w 0x59e27886df02aa 0x1d7209cc13902c2 0x2d9c0ca875b125a 0x4e40b08155107a)) (q (w 0x5f209cc00d0066 0x3bc0ad87e50ef6 0x6540a381330eba 0x3445b380d302ba) (w 0x51e00481ad107a 0x5863dd831b0255 0x63c2508109127a 0x5d61498155030e))) (q (q (w 0x5e649e87470f95 0x1a2c38682930212 0xc6c27884e90d36 0xb3c0a38175110e) (w 0x51e0198139001a 0xe2413e8ae10e99 0x340a389c30b46 0x48c0a3c1390066)) (q (w 0x2e9a091c14702ce 0x2cc40b18607021e 0x8f444489930c5e 0x168c4b4838904fa) (w 0x4e40d981231386 0x1dfa087c033001a 0x21ec19341238abe 0x7fc01081d703e6)))) (q (q (q (w 0x68c38389570636 0x1640ac82930066 0x86084800d021e 0x53443d80490445) (w 0x55449e80208093 0x48c006810f0092 0x86019800d021e 0x1ca024c5ad0349)) (q (w 0x4bc53e80df03fe 0xcc01080090a2e 0x26d403380c480b3 0xc6c274864100b2) (w 0x145c2ba8b63030e 0x57401980210012 0x21ec08d4059927a 0x2b4c0df83a509ba))) (q (q (w 0x6ac02c817f127a 0xcc00680210a2e 0xeac0a280de80b3 0x7940d6804880cf) (w 0x6241d2835b0aca 0x12628b80af00ce 0xaac1aa81b316dd 0x145c26a8a7b0882)) (q (w 0x1c005807e80cf 0x57a033c51700ce 0x2402c80670092 0x841678033001a) (w 0x12412280468093 0xcc00680210a2e 0x8642f886e801b 0x143c5eb80ed02c1))))))) (q (q (q (q (q (q (w 0x42414981a312ae 0x5742d881530067 0x11e00686a50c3e 0x126089813300e1) (w 0x1eca023c93d008d 0x2b5202cc7910316 0x4fc1b2882305a2 0x3442188451076)) (q (w 0x1449e887080cf 0x340d189570212 0x87c42540718526 0x1bdc117875c80e7) (w 0x2114423859500e6 0x3427887270e22 0x140ab4073808e 0x2da4024821080ff))) (q (q (w 0x1438a8157020e 0xa4c0a884e90d16 0x3403981a312ae 0x61443d876c8093) (w 0xca057c7d30e06 0x153c4b340c582f6 0x231c4ce83990392 0xc6c4f6809d0a6a)) (q (w 0x17740628b1d041a 0x268c27887390a1e 0x5440848507131e 0x133c0d189570526) (w 0x31404c87d0818b 0x24f42678107015e 0x3403980470092 0x5b401988748093)))) (q (q (q (w 0x42443880af02f6 0x255c023829300e2 0x3402480730346 0xae43964033927a) (w 0x93c232816f0bba 0x260c2a880e301ba 0x21144238137038a 0x20fc4218a250a6e)) (q (w 0x268c2748675059e 0xcc00681a312ae 0x22a404388a08093 0x1a2c33a84f10d36) (w 0x1c6019800d09d2 0xa4089821117a1 0x8243b8806f15d6 0x124149815100e2))) (q (q (w 0x1a2c33a82cf0212 0xcc0d1895709d2 0x12614980fc8067 0x133c00080910fb1) (w 0x1be07487c28003 0x128403e407182ba 0x1a2c08487470256 0xc6c2d8815309d2)) (q (w 0x2ea414987070332 0x1ce038800d001e 0x6019852f0001 0x125424584050e9d) (w 0xc6c4ce84c30a16 0x1cc00080af099e 0x34278873900e2 0x6640144001927a))))) (q (q (q (q (w 0xce150883c8053 0x211c006800104d2 0x1f6186814c80e7 0x13bc13283bb07dd) (w 0xf9c039807d1096 0x211c13489a10b2a 0x1ce4388883f108a 0x13a433a802909e2)) (q (w 0x13b4039c001001a 0x1a2c3208073087e 0x1c2000c00109d2 0xfdc1f74071927a) (w 0x9a4006803280e7 0x2d2019c84700e2 0xcc40683e700fa 0x2114423807104d2))) (q (q (w 0x1f62019c00d0fc6 0x24f43ea40719192 0x24f404487d08123 0x2260028091000a) (w 0x22449e81f10f95 0x27a4044c0050066 0xdf445c40918066 0x233c37c802702ee)) (q (w 0x98c1528ac10522 0x1c1c309861104c2 0x22bc276831b15ca 0x8240848091112a) (w 0x1904393856b1456 0x13c406a852f0052 0x13a433a8033001e 0x4aa044c089001a)))) (q (q (q (w 0x132440685ff0516 0x41c2ca84e50a0a 0xc6c078818f030e 0x24608484f10e72) (w 0x3c048893d0551 0x23c14581788133 0x1fbc43f88870e7e 0x424274868b0132)) (q (w 0x2d60e182d68133 0xec3df8417019e 0x44c05b80ef0dce 0x98413182b50552) (w 0x24415280f11336 0x64c07f831b09da 0x13c439c800f0412 0x26427486410d16))) (q (q (w 0x401980890c16 0x182c04c806b001a 0xcc000800d0112 0x1db40c687b28077) (w 0xee440081ea80d7 0x288c3a5844d119e 0x744ce852f04da 0x7b43ab89df0636)) (q (w 0x1f543e987bb0f9a 0x263c01980050fb2 0x1c9c34d85071246 0x35a00ec00d09e2) (w 0x23c14584af092a 0x2bc18d859501e2 0x7430584cf020e 0x416785071246)))))) (q (q (q (q (q (w 0x34004803b0066 0x240c0194089927a 0x23e04484f10d36 0xfb4048c0e30169) (w 0x2aec32c81b9004e 0x7ec152826104c6 0xc6c2768ae50e0e 0x23c44a88a917d2)) (q (w 0x1a2c0198001003a 0x13a433a80290c82 0x6044800d0212 0x253c3c9889b10f1) (w 0x266c43d87b50316 0x404788a909da 0xec04484e90c82 0x502000c00d0066))) (q (q (w 0x98446b401d944a 0x740ae40338406 0x340d189a30212 0x740248046803b) (w 0x1fa00ec00d001e 0x109408c403b801a 0x2400080670b6a 0x740d189570212)) (q (w 0x21ec2da86b6808f 0xec016845b10be 0x13a4320801d0002 0x11c14981a312ae) (w 0x524023401d927a 0x1c5a00ec4e9003a 0x77c425403b87ce 0x126148802a808f)))) (q (q (q (w 0x12f2033c1fb0211 0x4cc3b089ff0fb6 0x2ac094407f8202 0x132452280b912d6) (w 0x1e42a5807f1076 0x1d7459d80c100ea 0x34c0c38195031e 0x574421883d01a2)) (q (w 0x7428c80010fc6 0x68c4d1856b0d9a 0x644006800f0212 0x3ec21e81b080ff) (w 0x24c4fb89651566 0x4043b080830b4e 0x16dc0428229037e 0x27c03289648107))) (q (q (w 0x7f42e3806d173a 0x26d438b839b07ce 0x16dc30f80850106 0x3c0848519037e) (w 0x3400e8001127a 0x66c02440838322 0x13b43838ae50ce2 0x1ce430f831b01e2)) (q (w 0x824274864109e2 0x9c42e8a1e8093 0x192c44181b9031e 0xa4455d80670cb2) (w 0x1c1c57282a50336 0x59418d80f109da 0x1fc04182090092 0x13c439c801d001e))))) (q (q (q (q (w 0x7600684e90c82 0x7403782010001 0x102404285d08093 0x1f401d883a80df) (w 0xee08488451086 0x11c03ec93d0091 0xc6c07881f8808f 0x1ce40868109038a)) (q (w 0x74000804709e2 0x162023c04900fa 0x301202cc453092a 0x16415280f100ce) (w 0x114c2da8bb50076 0x3427887390002 0x7403e80470092 0x9cc1138b22803b))) (q (q (w 0x152c0f486110bfa 0x1c9c2d781950c26 0x78201dc25f09e2 0x1f2c03780f9106a) (w 0x1eec3e687570076 0x1a6c002801d0fb2 0xee006800109e2 0x24035883501b1)) (q (w 0xee49e803a808f 0x6f448281e9101d 0x1acc1be86268093 0x1661308ac10df2) (w 0x28da033c323053d 0x27941bf8067037a 0x4cc02c84cb0c3a 0x13a434586750942)))) (q (q (q (w 0x17f4309856b1456 0x13c439386110bf6 0x3741de805480d7 0xb5c105850d01c6) (w 0x78c0de804902d6 0xdfc4f784cb00ce 0x17ec035883b1756 0x30c308854b0bfa)) (q (w 0x34441e80d30c26 0x16bc16787e3107e 0x13c4393801d0a5e 0x15ac51584e90d16) (w 0x4240008507131e 0x156006800f0076 0x6e40138091082d 0x66c31c86ed00d7))) (q (q (w 0x98413182a501e2 0x13b418d870715ca 0x14bc02a820902aa 0x1a2c2788739003a) (w 0xec08484e90c82 0x1aa02ac00d001e 0x98413182a50cb2 0xc6c57281431576)) (q (w 0x1f644018be309da 0x3c02a884b113a 0x1a2c002801d0a5e 0x42400684e90c82) (w 0x97c09340558076 0x2ed43d184cb031a 0x1c9c00e814b106a 0x28ac274868b09e2)))))))) (q (q (q (q (q (q (q (w 0x15408480010ad6 0x2b401583a080d7 0xa9408f876315ca 0x1d5422384030412) (w 0xf9c2048687008e 0x3c412f82670ba2 0x1ac0aa831b11d2 0x190427887390d36)) (q (w 0x4242b586bd09d2 0x7402a820f0076 0x1dca015c001001a 0x97c13385d10812) (w 0x154015884b09da 0x16da015c0010076 0x204a00cc019127a 0x7400685150012))) (q (q (w 0x6201dc0010056 0x74167803b0012 0xbca00cc02b0002 0x65405f875d13b2) (w 0x14542af883d16ce 0x7400080190396 0xee006802b059e 0x2d542c985091695)) (q (w 0x3c283898f0076 0xb3c00c81cb0a1a 0xac00e800d0002 0x25c43328b36801f) (w 0x157c0078009112e 0x400e800d0056 0x1448687c08003 0x404b400d8002)))) (q (q (q (w 0x3c1348756801f 0xce400284f10d36 0x1460a80010036 0x220200cc0010036) (w 0xa1a00ec1c70382 0x250c0db89b5082a 0x4242b58a2b06ca 0xac416080108057)) (q (w 0x7401580cf05c6 0x187c2d88985130e 0x400d822905da 0x2642008c1b10a36) (w 0x205c4da83950276 0x443528209093e 0x16c400481b100be 0x187c2ce870501a2))) (q (q (w 0xac450a82e28023 0x4407a803105ca 0x6c11482ed0b62 0x2b1a008c0190002) (w 0xd4171856f053a 0x3ac60c8497038e 0x8a417685b10022 0x3c00c80010036)) (q (w 0x1cc43a487ca8023 0x1a9451a858a803b 0x7fc104850d1716 0x344127853b04a6) (w 0xae134810906ca 0x304454780210f95 0x1c1c35d824d0226 0xe54283868f0512))))) (q (q (q (q (w 0xc6c2ce88fd003a 0xb8c0678a448043 0x8601081088077 0xa2401080fd0d49) (w 0xe5401581bb0076 0x23340078011003a 0x16744a2891111fa 0x8a4068861f05da)) (q (w 0x64000801b0212 0x7643d8bf88023 0x16da008c0190022 0xae00c8021845a) (w 0x29cc171850d1029 0x218c02880f6808f 0x1ae42d28173033e 0x74c12781ff0d9e))) (q (q (w 0x26d420e80470376 0x123c1ad83a901f6 0x244400782ed0012 0x4240d189570b3a) (w 0x44000801b092e 0x17c1148019099e 0x19da028c02b0b62 0x1f2c36389b50756)) (q (w 0x16f42c983f10a3a 0x151c134854b0b72 0x14406782e114e6 0x1c4400785b10362) (w 0x15ac31f80d109e2 0x400d849706ee 0xac00c84cf0022 0x26d2028c0090452)))) (q (q (q (w 0x11c05e841d02fa 0xbb42d8800905c6 0x400d80eb0212 0x6cc53840478452) (w 0x1ae429f819f0c2e 0x6ec12781ff15fa 0x123c1ad8065008e 0x16c4028800b0116)) (q (w 0x1674488800f05da 0x6c24b81a312ae 0x6426780110002 0xac2005c2290056) (w 0x3d401882e305ca 0x400d800703b6 0x8240298548800f 0xddc00586a50a2a))) (q (q (w 0x16744888497000e 0x16c401580110012 0x8a417684cf01a2 0x3c00c80010036) (w 0x1dd410c80c6800f 0x2bf45338b17104a 0x6c0798517048a 0x152c1e3400b8002)) (q (w 0x1c4412781bb0a8e 0x82438486ff0cea 0x6c2023c0d10d4a 0x14344da886b01f6) (w 0xddc0238b9302e2 0x16c4000801b0012 0xc1a028c6a501a2 0x16e4089871b0c82)))))) (q (q (q (q (q (w 0x26c53b825f0f9e 0x249c4b6854b1102 0x16c403280d10012 0x3d417182890062) (w 0x6c0ed822905da 0x14f402340538002 0x143406d8b550c2e 0x6c11482ed01a2)) (q (w 0x133c35285950002 0x14c30a85de808f 0x76c07a8047124e 0x1a94104859500a2) (w 0x123c1ad80650016 0x3440078007092e 0x6c00482290b62 0x6426780110002))) (q (q (w 0x64015801d0056 0x2e000838e800f 0x11445d4007800e 0x1d412881fd067e) (w 0x3943248003040e 0x28ac33a8bc30156 0x42b584e9148a 0x1f2c09280130212)) (q (w 0x1f0c00087c10fb2 0x143e8800d0f76 0x14003810b0206 0x1d3c20484c48007) (w 0x1f0c00380030452 0x1405d4003800a 0x98413188e68023 0xa940d382b9015a)))) (q (q (q (w 0x79c4074013823e 0xc5c18a833f002e 0x19d427189050026 0x445b1820909d2) (w 0x1eec3e187d90002 0x34002852f0f9a 0x83403b40038006 0x97c3468534800b)) (q (w 0x1a94011850f16aa 0xa006c0d1000e 0x26d2008c00702d2 0xf9c006801111be) (w 0x8a430f8365170a 0x263c2b586bd0a36 0x19d42ce88cd0a0e 0x3c03d810909d2))) (q (q (w 0x45442c80ca801b 0x225c43d85b50986 0xc003845b001a 0x146c008400d8212) (w 0x2402b40118452 0x29c002811e8027 0x1a9449c809d026a 0x1f0c18d80130022)) (q (w 0x263c58e87d10f9a 0x3c084800d0a0e 0x58a002c00303ea 0x1d6c16580c900ca) (w 0xbb424b8ac71112 0x400d82290b62 0xc00380050abe 0x2440985150efe))))) (q (q (q (q (w 0x1c00280030abe 0x2b4c01b8806800b 0x22a006c40108ba 0x285c04f84a30062) (w 0x8c1cd825f136a 0x1cc41ca800d0d4a 0x23f4466890d00f6 0xd94274859d0cea)) (q (w 0xd3c06881090c3e 0x8a43ad840100ca 0x400d81bf08a6 0xc0108007000a) (w 0x174365888e801b 0xdc0d2400f85ce 0x24342d085a7100e 0x23341b2848f0eb6))) (q (q (w 0x8a4007861f0b3a 0x6fc22980010036 0x1c0018021000a 0x9405040118212) (w 0xec0d88b49003e 0x42407d886b14d2 0x400d822905da 0x1c20081bf069e)) (q (w 0xefc14c40138042 0x2b400989b51226 0x1464152811f0512 0xc6c39c80110d4a) (w 0x243400687cb09e2 0x3443ad800f0c3e 0x140df84530452 0x182c084801b0042)))) (q (q (q (w 0x2c00380010006 0x2001c2f70003 0x85c00040058652 0x2e1108000800f) (w 0x2006c13d0001 0xc14d400f8622 0x4e19880008023 0x200bc9970001)) (q (w 0xcac0004019866a 0x7e5068000803b 0x4a2010c0030259 0xc31940238006) (w 0x9643980008007 0x1bba000ca3b0001 0x206c025402b8a9a 0x291430d40378212))) (q (q (w 0x6c08480e1006e 0x940404037837e 0xee3a38826804b 0x1163ea84fd1711) (w 0x9a412888d71611 0x1674488801b0426 0x1f42023c1ff002e 0x1ec432404b810e)) (q (w 0x14e144800e80a3 0x38426584af0626 0x2184134801b0212 0x18ec084801b008a) (w 0x11c27881a30e4e 0x15c40074045802e 0x21ec3d8405583fe 0x5c0e289071356))))))) (q (q (q (q (q (q (w 0x93c144805480bf 0x5ec0c2805f05b2 0x42428d80e1030e 0x18ec2ce89110036) (w 0x15d402580170346 0x13c434d84cf0036 0x68c31d859d1222 0x17c5c4404b802e)) (q (w 0x4240c3817b030a 0x1560d1863b0036 0x1f4c0e28b1d0139 0x12c02a805f8fa2) (w 0x11400d8109002e 0x12e0ff8052808b 0x30740bd81810165 0x6c070879680a7))) (q (q (w 0x5c0d1863b0212 0x114037c05300d7 0x149c016813080ef 0x1f4a016c51b0176) (w 0x1f44016807d9502 0x5c084801b00ee 0x6cc2ae402d808a 0x16744888250808b)) (q (w 0x1fe51e800e80ef 0x14600b805100a5 0x244431d80150995 0x1443e8859d0346) (w 0x562ba801b002e 0x5c084805100bd 0x68a00ac01b002a 0xa8c3ad40518f2a)))) (q (q (q (w 0x12b400280c90fb2 0xb5c06b877d0b62 0x99c0d187530c76 0x5c03787d1038a) (w 0x5400d8009005a 0x146c0238044800b 0x14e2002c005005a 0x5ec5cc80551036)) (q (w 0x563e8861f0c36 0x540e280510211 0x1f4016c0170036 0x5c00280150212) (w 0xe423640058036 0xeac005858c802b 0x148c61b88948017 0x123427f40398a42))) (q (q (w 0x70c01082950842 0x1dc12980430376 0x18fc0708b8b0d3e 0x13a433a856b1456) (w 0x10e08481a312ae 0x3840fa80691369 0x10c00d40458212 0x133c13480250942)) (q (w 0x19d4014817b030e 0x102012c01709d2 0x3840d18025008a 0x1452012c1090036) (w 0x1062af881303de 0x8a4020804d0dc1 0x42400d845b0012 0x68c36e8113009e))))) (q (q (q (q (w 0x1ec084801b01c2 0x332021c017004a 0x384012804300d2 0x4c01681090036) (w 0x1c00e800e804b 0x16c1bd8182801f 0x7600680a502fa 0x7740ec81f7152d)) (q (w 0x78c431402d8142 0xd742308547001e 0x29dc47188b5055e 0x1a644c88031072a) (w 0x182c476806d003a 0x1f343dd81090012 0x152c0068017004a 0x164c2cd800b0176))) (q (q (w 0x19d438884f31416 0x16f43e986bd11f6 0x289c2b584e909e2 0x16c42db87cb0212) (w 0x5c01282690452 0x151c1ae821c8017 0x15ac515841d02b6 0x5c4e7802c801f)) (q (w 0x2bec42c401d8012 0x14342ee82950046 0x10743dd8009166e 0x68c4ab80250f92) (w 0xd400e402d8212 0x8a42db800f035e 0x1e4016806d0f92 0x13a433a88ed00ea)))) (q (q (q (w 0x16f42a5856b0d7a 0x186400582690212 0x63c00b87d50036 0x1d6a007c0250f96) (w 0x3c018809b00ca 0x8a42d885b7005a 0x1d4036801b031e 0x13a433a88ed00f2)) (q (w 0x16f42a5856b0d7a 0x9a43e586190016 0x3e00b80250faa 0x374214805b0741) (w 0x6d440089e50be6 0x1af4393800f0fb2 0x1f2420e856b09e2 0x424004801b0016))) (q (q (w 0x5c3ea87cd0f76 0x4c01287cb0c32 0x2400680568017 0x3c0098004801f) (w 0x2c01280058b62 0x2402080ba8017 0x2c11485b7004a 0x26ca002c025000a)) (q (w 0xc345688aa907ce 0x9a4002878510f6 0x13a433a856b0d7a 0x5c3ea84f10e22) (w 0x9405d400b804a 0x53c00d400b8016 0x5c3c2887b0026 0x1f443ea800500e2)))))) (q (q (q (q (q (w 0x2ea005c0250016 0x14005878508a6 0x72c00b4005804a 0x3e1b280148017) (w 0xb0a002c0190009 0x28c0f28ad30aca 0x13740008644802b 0x8a4002817f037e)) (q (w 0xb5c49a8688803b 0x35c5cc81c506ca 0x7400481090036 0xef200ec013002e) (w 0x9637582810372 0xbd4135812107ca 0x1e1c0e183bf0736 0x263c056802f1712))) (q (q (w 0x12bc35e8a2b0d16 0x13a42838b3b0dba 0x6043c587910ad6 0x6c06b807b0cde) (w 0x140048109037e 0x761148017003a 0xa245158bd315e5 0x21ec44c84d10ad6)) (q (w 0x4240df874f01ae 0x743bb87c10012 0x6400980050452 0xd3c2b386a8803b) (w 0x7c0038b6f104a 0x19c26540078a2e 0x3e0078016805b 0x54017c4890039)))) (q (q (q (w 0x145c00980170202 0x13840004015800a 0x2bf408281e48003 0xbc00b80070146) (w 0x1428b849b0c02 0xbe00280b0800f 0xc6002801502fd 0xaa01ac4950039)) (q (w 0x1a015cb2104d2 0x24088802f002a 0x1ac30f4007800a 0x37404a4007800e) (w 0x5c007892500f2 0x93c432803f000a 0x5c0e2810904d2 0x5c10280c0802b))) (q (q (w 0x141e987d1003a 0x268c48880150faa 0x68c2ce863b1232 0x42400d85b70aea) (w 0x1400383d30fa2 0x2a40d48002802b 0x15542fe82d305ae 0x68c48284e30c76)) (q (w 0x1f440e280150dc2 0x1c3dd87cd07a6 0x1e00280170036 0xf9c046886d0db1) (w 0x21ec1868ad11336 0x6c08480170062 0x740098007106a 0x43714015837e))))) (q (q (q (q (w 0x6fc00e8013000e 0x40bf80368003 0x60028013000e 0x1f543ec81c50055) (w 0x5400083d30fa2 0x4c00d8007106a 0x1400b8009037e 0x9fc54b4001803a)) (q (w 0x2fc00582f300ba 0x1e00e80050abe 0x12ba004c00f0c3d 0x82c0e18021015a) (w 0x2e2c34f807704a6 0x24440c387ef01c2 0x4242b5863f0b3a 0x16dc0038ba904d2))) (q (q (w 0x435281bf02a6 0x2425080170036 0x268c48c863b01c2 0x26084801b0346) (w 0xfac54e820b0501 0x2ddc5cd83bf023a 0x24ac3f7887f0d4a 0x23f40d189190a0e)) (q (w 0x4242b5863f0b3a 0x2ea44d08ba9136a 0x13c438885b7000e 0x5c0df81870d4a) (w 0x2e22004c0090002 0x68c31d80091356 0x42400d8017030e 0x2ea430c89a08013)))) (q (q (q (w 0x1f2c2db81bf000e 0x1a9400484f10e22 0x1fa003c0170002 0x14140ff84e50626) (w 0x13c438889a1049e 0x18c5a0400b802e 0x1d845a48b3b00da 0x4040e2800b0faa)) (q (w 0x1c28c861f003e 0x140df801d001a 0x18ec3e585b70d4a 0x242ce89110346) (w 0x400b81090036 0x248403a80228017 0x30b41cd8b3b083e 0x6fc0a986a509f2))) (q (q (w 0x2464283892b0f76 0x4242ce88fd0346 0x2d5c4da8001002e 0x2c003861f0f96) (w 0xef2003c01b0012 0x261f78323166a 0xe7c0138b2b1539 0x23f434f80ad0042)) (q (w 0x6ec0e189ab0b3a 0x61c3f7803b1712 0x6fc0a986a50942 0x18fc0d1863b01c2) (w 0x6c00080170ad6 0xbd4012400b8212 0x4741358a9d0242 0x2e2c5bb8117077e))))))))) (q (q (q (q (w 0x24ac3528109000a 0x68c48c8507131e 0x15ac31f859d11fa 0x21fc4da8001002e) (w 0x2e240e181c50fde 0x68c31d800b030e 0x2e084801b002e 0x9a44d0855900e5)) (q (w 0x1f343dd8ba90d62 0x13c438887cb120a 0x12c024400f8d4a 0x27941bf8067007a) (w 0x16426583130c3a 0x1400b84a1001a 0x68c48c863b120a 0x3627185fd0bf6))) (q (q (w 0x4410580e301cd 0xf402482d70152 0x18ec0028017037a 0x27bc01640118346) (w 0x344da8bab06fe 0x16bc48287cd037e 0x138c2fe8011001e 0x1b8400587bb0f96)) (q (w 0x1a9400b801b000e 0xa006c1090002 0xcc16982d70152 0x17f4008800d038a) (w 0x1674271863b1222 0x2c3dd87cd0346 0x1400d80070dc2 0x400b86a50212)))) (q (q (q (w 0x1e01a80038026 0xc00e881b037d 0xfbc1da86e28017 0x1dcc5c48595037a) (w 0x2c5c7899b00c2 0x244401481850072 0x68c2ce87110c76 0x6fc41a800709e2)) (q (w 0x5c001801d000a 0xdc084801b0002 0x2426540078006 0xc343ec854d04ca) (w 0x263c38883e715ea 0x9a428384f1101a 0x1f343e987d50d62 0x6fc41a80070f76))) (w 0x400e8005002e 0xc80130006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h28 h32 h39 h55 h59 h61 h62 h95 h96 h97 h108 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1025,Z2053,Z2994⟩,⟨⟨Z331,Z4134,Z331,Z331⟩,(R Z1229 u96 96),(R u108 Z2255 108),Z3572⟩,⟨Z564,(R (R Z1469 u31 31) u61 61),(R u63 (R u39 Z2402 39) 63),Z3803⟩,⟨(R u32 (R u16 Z783 16) 32),(R u98 Z1826 98),Z2732,Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,Z2080,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4153,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1268,Z2276,Z3617⟩,⟨Z633,(R u62 Z1510 62),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z2782,Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R Z2112 u97 97),Z3339⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3697⟩,⟨Z657,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨Z926,(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z3964⟩⟩,⟨⟨⟨Z276,Z4116,Z276,Z276⟩,(R u32 Z1184 32),(R u98 Z2163 98),Z3498⟩,⟨Z531,(R u95 Z1384 95),Z2364,Z3759⟩,⟨Z722,(R u39 Z1752 39),Z2679,Z3907⟩,⟨Z966,(R (R u39 Z1982 39) u55 55),Z2947,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,Z2057,(R Z3017 u126 126)⟩,⟨⟨(R Z349 u103 103),Z4138,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1235,(R u108 Z2259 108),Z3578⟩,⟨(R u108 Z600 108),(R u95 Z1484 95),(R u108 Z2472 108),Z3809⟩,⟨(R u16 Z788 16),(R u108 (R u98 Z1836 98) 108),(R (R Z2748 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),Z2089,Z3317⟩,⟨⟨(R u1 Z420 1),Z4158,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,(R Z2297 u61 61),Z3635⟩,⟨Z639,Z1532,(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨(R u18 (R Z900 u2 2) 18),Z1888,(R Z2801 u126 126),Z3951⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1129,(R u34 Z2122 34),Z3427⟩,⟨Z497,(R u82 Z1331 82),(R u62 Z2332 62),Z3716⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨Z937,(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z3971⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4120,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1191 32),(R (R Z2193 u44 44) u59 59),Z3524⟩,⟨Z539,Z1428,(R Z2378 u126 126),Z3769⟩,⟨(R u16 Z726 16),(R u39 Z1765 39),Z2690,Z3911⟩,⟨(R u18 Z983 18),(R u39 Z2013 39),(R (R Z2961 u123 123) u125 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4026,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,(R Z2061 u103 103),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z383,Z4143,Z383,Z383⟩,Z1247,(R u108 Z2266 108),Z3593⟩,⟨(R Z612 u80 80),(R Z1498 u125 125),Z2511,Z3826⟩,⟨(R u32 (R u16 Z794 16) 32),(R u108 (R u98 Z1840 98) 108),(R (R Z2752 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨Z172,Z4046,Z172,Z172⟩,(R u18 Z1094 18),Z2096,Z3323⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,Z2307,Z3642⟩,⟨Z646,(R u127 (R u95 Z1592 95) 127),Z2598,Z3863⟩,⟨(R u82 Z909 82),(R (R Z1901 u97 97) u103 103),Z2871,Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4085,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3465⟩,⟨Z515,Z1355,(R u62 Z2341 62),Z3722⟩,⟨Z670,(R u98 Z1736 98),Z2654,Z3896⟩,⟨Z950,(R u98 Z1949 98),Z2921,Z3975⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4125,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u32 Z1202 32),(R u108 Z2200 108),Z3540⟩,⟨Z544,Z1440,(R u63 Z2385 63),Z3787⟩,⟨(R u95 Z762 95),Z1781,Z2697,Z3915⟩,⟨(R u82 Z1000 82),(R u39 Z2019 39),(R u62 Z2966 62),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1059,Z2067,(R u62 Z3194 62)⟩,⟨⟨(R Z400 u80 80),Z4147,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1259,(R u108 Z2270 108),Z3613⟩,⟨Z628,(R u32 Z1503 32),(R Z2537 u97 97),Z3831⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1855 39),(R u62 Z2762 62),Z3940⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4054,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),Z2103,Z3328⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),(R Z2324 u111 111),Z3683⟩,⟨Z652,(R u127 (R u95 Z1598 95) 127),(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4097,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1157 95),(R u108 (R u98 Z2157 98) 108),Z3491⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),Z2356,Z3738⟩,⟨(R Z718 u80 80),(R u98 Z1742 98),Z2665,Z3900⟩,⟨Z962,(R u39 Z1962 39),(R (R Z2934 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4129,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1215,(R u108 Z2250 108),Z3553⟩,⟨Z548,Z1452,(R u63 (R u39 Z2396 39) 63),Z3794⟩,⟨(R u16 Z779 16),(R (R Z1795 u97 97) u103 103),(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨(R u82 Z1011 82),Z2031,(R u62 Z2972 62),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4013,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1027,Z2054,Z2995⟩,⟨⟨Z332,Z4135,Z332,Z332⟩,(R Z1230 u96 96),(R u108 Z2256 108),Z3574⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2435,Z3805⟩,⟨(R u16 Z784 16),(R u108 (R u98 Z1827 98) 108),Z2733,Z3926⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1070,Z2083,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4154,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1271,Z2281,Z3619⟩,⟨Z634,(R u62 (R u32 Z1513 32) 62),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,Z2783,Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R Z2114 u97 97),Z3341⟩,⟨Z455,(R u82 Z1323 82),Z2329,Z3703⟩,⟨Z658,(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨Z934,(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z3965⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R u32 Z1187 32),Z2170,Z3500⟩,⟨Z532,(R Z1391 u123 123),Z2368,Z3762⟩,⟨(R Z723 u80 80),Z1754,Z2680,Z3908⟩,⟨Z970,(R (R u39 Z1983 39) u55 55),Z2958,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4023,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1039,(R Z2058 u103 103),Z3071⟩,⟨⟨(R Z352 u103 103),Z4139,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1236,(R u108 Z2261 108),Z3579⟩,⟨(R u108 Z601 108),(R u95 Z1485 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3813⟩,⟨(R u32 (R u16 Z789 16) 32),(R u98 Z1837 98),(R Z2749 u119 119),Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),Z2091,Z3318⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,(R Z2299 u61 61),Z3637⟩,⟨Z640,Z1534,(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R u82 Z902 82),Z1898,(R Z2804 u126 126),Z3952⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4063,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1130,(R u34 Z2125 34),Z3441⟩,⟨Z498,(R u82 Z1332 82),(R u62 Z2335 62),Z3718⟩,⟨Z667,(R u34 Z1719 34),Z2647,Z3885⟩,⟨Z938,(R u98 Z1943 98),(R Z2911 u128 128),Z3972⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4121,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,(R (R Z2195 u44 44) u59 59),Z3536⟩,⟨Z541,Z1429,(R Z2379 u126 126),Z3773⟩,⟨(R u16 Z729 16),Z1766,Z2691,Z3912⟩,⟨(R u82 Z997 82),(R u39 Z2014 39),(R Z2963 u125 125),Z3997⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z1053,(R Z2062 u103 103),(R (R (R (R Z3096 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z385,Z4144,Z385,Z385⟩,Z1248,(R u108 Z2267 108),Z3594⟩,⟨Z618,Z1500,Z2512,Z3827⟩,⟨(R u32 (R u16 Z796 16) 32),(R u98 Z1841 98),Z2753,Z3936⟩⟩,⟨⟨⟨Z173,Z4047,Z173,Z173⟩,(R u82 Z1103 82),Z2097,Z3324⟩,⟨(R u65 Z440 65),Z1287,Z2309,Z3668⟩,⟨Z648,(R u127 (R u95 Z1594 95) 127),Z2604,Z3864⟩,⟨(R u82 Z910 82),(R (R Z1904 u97 97) u103 103),Z2872,Z3956⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3467⟩,⟨Z516,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u62 Z2343 62),Z3733⟩,⟨Z671,(R u98 Z1737 98),Z2655,Z3897⟩,⟨Z952,(R u98 Z1950 98),Z2922,Z3976⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4126,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1205,(R u108 Z2205 108),Z3542⟩,⟨Z545,(R Z1441 u96 96),(R u63 Z2388 63),Z3789⟩,⟨(R u95 Z767 95),Z1782,Z2699,Z3916⟩,⟨(R u82 Z1007 82),(R u39 Z2020 39),Z2968,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1063,Z2070,(R u62 Z3195 62)⟩,⟨⟨(R Z401 u80 80),Z4148,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1260,(R u108 Z2271 108),Z3614⟩,⟨Z630,(R u62 (R u32 Z1504 32) 62),(R Z2538 u97 97),Z3832⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1866 39),(R u62 Z2767 62),Z3941⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,(R u82 Z1113 82),Z2106,Z3333⟩,⟨(R u65 Z447 65),(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3684⟩,⟨Z653,(R u127 (R u95 Z1599 95) 127),(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨Z917,(R u34 Z1916 34),(R (R Z2883 u55 55) u64 64),Z3961⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4099,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1166 95),(R u108 (R u98 Z2158 98) 108),Z3493⟩,⟨Z525,(R u95 Z1368 95),Z2357,Z3739⟩,⟨(R Z719 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z3901⟩,⟨Z963,(R u39 Z1971 39),(R (R Z2935 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4130,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1218,(R u108 Z2252 108),Z3559⟩,⟨Z551,Z1453,(R u63 Z2398 63),Z3799⟩,⟨(R u32 (R u16 Z780 16) 32),Z1799,(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨(R u82 Z1012 82),Z2037,(R u62 Z2977 62),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4017,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1032,Z2055,Z3001⟩,⟨⟨Z334,Z4136,Z334,Z334⟩,(R Z1232 u96 96),(R u108 Z2257 108),Z3575⟩,⟨Z593,(R (R Z1471 u31 31) u61 61),(R u16 Z2450 16),Z3806⟩,⟨(R u32 (R u16 Z785 16) 32),(R u98 Z1828 98),Z2736,Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1071,Z2086,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,Z1274,Z2283,Z3620⟩,⟨Z637,(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z2789,Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4060,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R Z2115 u97 97),Z3422⟩,⟨Z486,(R u82 Z1325 82),Z2330,Z3704⟩,⟨Z659,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3882⟩,⟨Z935,(R u98 Z1937 98),(R Z2908 u119 119),Z3967⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,Z1189,Z2185,Z3505⟩,⟨Z533,Z1423,Z2370,Z3763⟩,⟨Z724,(R u39 Z1763 39),Z2681,Z3909⟩,⟨(R u18 Z971 18),(R (R u39 Z1984 39) u55 55),(R (R Z2959 u123 123) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4024,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1043,(R Z2059 u103 103),(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R u16 Z361 16),Z4141,(R u16 Z361 16),(R u16 Z361 16)⟩,Z1239,(R u108 Z2262 108),Z3589⟩,⟨(R u108 Z606 108),(R u95 Z1487 95),Z2488,Z3816⟩,⟨(R u32 (R u16 Z791 16) 32),(R u98 Z1838 98),(R (R Z2750 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),Z2093,Z3319⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1283,(R Z2300 u61 61),Z3639⟩,⟨Z643,(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R u82 Z906 82),(R (R Z1899 u97 97) u103 103),(R Z2805 u126 126),Z3953⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4081,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1141,(R u34 Z2134 34),Z3445⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),(R u62 Z2337 62),Z3719⟩,⟨Z668,(R u34 (R Z1729 u2 2) 34),Z2652,Z3886⟩,⟨Z940,(R u98 Z1944 98),Z2912,Z3973⟩⟩,⟨⟨⟨Z300,Z4122,Z300,Z300⟩,(R u32 Z1197 32),(R Z2196 u59 59),Z3538⟩,⟨Z542,Z1430,(R Z2380 u126 126),Z3774⟩,⟨Z735,Z1770,Z2692,Z3913⟩,⟨(R u82 Z998 82),(R u39 Z2016 39),(R (R Z2964 u123 123) u125 125),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4028,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,Z2064,(R u108 Z3111 108)⟩,⟨⟨Z386,Z4145,Z386,Z386⟩,Z1251,(R u108 Z2268 108),Z3595⟩,⟨Z621,(R u32 Z1501 32),Z2513,Z3829⟩,⟨(R u32 (R u16 Z797 16) 32),Z1852,(R u62 Z2755 62),Z3937⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,(R u82 Z1107 82),Z2100,Z3325⟩,⟨(R u65 Z441 65),Z1288,Z2320,Z3670⟩,⟨Z650,(R u127 (R u95 Z1595 95) 127),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R u82 Z912 82),Z1905,Z2878,Z3957⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4093,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3488⟩,⟨Z518,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2344,Z3735⟩,⟨Z702,(R u98 Z1739 98),Z2656,Z3898⟩,⟨Z953,Z1955,Z2932,Z3977⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4127,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1211,Z2211,Z3543⟩,⟨Z546,(R Z1442 u96 96),(R u63 (R u39 Z2390 39) 63),Z3791⟩,⟨(R (R Z772 u80 80) u111 111),Z1792,Z2700,Z3918⟩,⟨(R u82 Z1008 82),(R u39 Z2021 39),Z2969,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,Z2076,(R u62 Z3196 62)⟩,⟨⟨Z402,Z4149,Z402,Z402⟩,Z1264,(R u108 Z2273 108),Z3615⟩,⟨Z631,(R u62 Z1507 62),(R Z2539 u97 97),Z3833⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1867 39),(R u62 Z2768 62),Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4056,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),Z2109,Z3335⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3686⟩,⟨Z654,(R (R u95 Z1600 95) u96 96),Z2623,Z3875⟩,⟨Z922,(R u34 Z1917 34),(R (R Z2884 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨Z244,Z4114,Z244,Z244⟩,(R Z1178 u119 119),(R u98 Z2160 98),Z3495⟩,⟨Z528,(R u95 Z1378 95),Z2359,Z3756⟩,⟨(R Z720 u80 80),Z1746,Z2671,Z3902⟩,⟨Z964,(R u39 Z1976 39),(R (R Z2938 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨Z328,Z4131,Z328,Z328⟩,Z1224,(R u108 Z2253 108),Z3560⟩,⟨Z556,Z1455,(R u63 (R u39 Z2399 39) 63),Z3800⟩,⟨(R u16 Z781 16),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨Z1021,Z2051,(R u62 Z2978 62),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z2056,(R Z3016 u126 126)⟩,⟨⟨Z343,Z4137,Z343,Z343⟩,(R Z1233 u96 96),(R u108 Z2258 108),Z3577⟩,⟨(R u108 Z595 108),(R (R Z1473 u31 31) u61 61),(R (R Z2456 u44 44) u64 64),Z3808⟩,⟨(R u32 (R u16 Z787 16) 32),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2088,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,Z2294,Z3632⟩,⟨Z638,(R u62 (R u32 Z1516 32) 62),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u18 Z891 18),Z1887,Z2795,Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4061,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,Z2117,Z3424⟩,⟨Z492,(R u82 Z1329 82),Z2331,Z3706⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨Z936,(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,(R u32 Z1190 32),(R (R Z2191 u44 44) u59 59),Z3521⟩,⟨Z534,Z1424,(R Z2376 u126 126),Z3765⟩,⟨(R u16 Z725 16),(R u39 Z1764 39),Z2682,Z3910⟩,⟨(R u18 Z974 18),Z2011,(R (R Z2960 u123 123) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1044,(R Z2060 u103 103),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨Z380,Z4142,Z380,Z380⟩,Z1242,(R u108 Z2265 108),Z3591⟩,⟨(R u108 Z607 108),Z1490,Z2499,Z3823⟩,⟨(R u32 (R u16 Z793 16) 32),(R u108 (R u98 Z1839 98) 108),(R Z2751 u125 125),Z3934⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u18 Z1089 18),Z2094,Z3321⟩,⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1285,(R Z2302 u61 61),Z3641⟩,⟨Z645,(R (R Z1552 u96 96) u126 126),Z2594,Z3862⟩,⟨(R u82 Z907 82),(R (R Z1900 u97 97) u103 103),Z2859,Z3954⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u108 (R u98 Z2145 98) 108),Z3446⟩,⟨Z512,Z1341,(R u62 Z2339 62),Z3721⟩,⟨Z669,(R u98 Z1735 98),Z2653,Z3895⟩,⟨Z941,(R u98 Z1948 98),Z2920,Z3974⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4124,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u32 Z1200 32),(R u108 Z2198 108),Z3539⟩,⟨Z543,Z1436,(R Z2381 u126 126),Z3784⟩,⟨(R Z750 u31 31),Z1780,Z2696,Z3914⟩,⟨(R u82 Z999 82),(R u39 Z2017 39),Z2965,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4029,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,Z2065,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z395,Z4146,Z395,Z395⟩,Z1254,(R u108 Z2269 108),Z3596⟩,⟨Z622,(R u32 Z1502 32),Z2525,Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1854 39),(R u62 Z2761 62),Z3938⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,(R u82 Z1108 82),Z2102,Z3327⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨Z651,(R u127 (R u95 Z1597 95) 127),(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4095,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R u108 (R u98 Z2154 98) 108),Z3489⟩,⟨Z519,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u62 Z2345 62),Z3737⟩,⟨Z707,(R u98 Z1740 98),Z2664,Z3899⟩,⟨Z961,(R u39 Z1959 39),(R (R Z2933 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4128,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1214,(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨Z547,Z1447,(R u63 Z2394 63),Z3792⟩,⟨(R u16 Z778 16),(R (R Z1794 u97 97) u103 103),Z2719,Z3919⟩,⟨(R u82 Z1009 82),Z2025,(R u62 Z2971 62),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,Z2077,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R Z403 u80 80),Z4150,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1265,(R u108 Z2275 108),Z3616⟩,⟨Z632,(R u62 Z1509 62),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1868 39),Z2776,Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),(R Z2111 u97 97),Z3337⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),(R Z2327 u125 125),Z3696⟩,⟨Z656,(R u32 (R u16 Z1620 16) 32),Z2624,Z3878⟩,⟨Z924,(R u34 Z1922 34),Z2898,Z3963⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,Z1182,(R u98 Z2161 98),Z3496⟩,⟨Z530,Z1381,Z2362,Z3758⟩,⟨(R Z721 u80 80),(R u39 Z1751 39),Z2678,Z3904⟩,⟨Z965,(R (R u39 Z1979 39) u55 55),Z2946,Z3983⟩⟩,⟨⟨⟨Z329,Z4133,Z329,Z329⟩,Z1227,(R u108 Z2254 108),Z3561⟩,⟨Z562,Z1464,(R u63 Z2401 63),Z3801⟩,⟨(R u16 Z782 16),(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z1023,Z2052,Z2989,Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
