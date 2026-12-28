import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 155659) (lf 12685107381) (lf 16443662563) (lf 119859250413626)) (node (lf 5973155865) (lf 7315497035) (lf 3350935) (lf 16241279077)) (node (lf 15637815465) (lf 5973401625) (lf 3514795) (lf 15637815465)) (node (lf 133603213615283) (lf 1612345848116068390) (lf 12482723868) (lf 133603213615283))) (node (node (lf 11208351879) (lf 1630403) (lf 139104664330421) (lf 15435874371)) (node (lf 51129237069845) (lf 794703) (lf 3457327) (lf 51129237069845)) (node (lf 129204361715851) (lf 120960977617098) (lf 3375473) (lf 129204361715851)) (node (lf 12685090997) (lf 1049465172316979368) (lf 1597603) (lf 12685090997))) (node (node (lf 11745222791) (lf 12027664488512300269574) (lf 1693423836420964408) (lf 131955220676686)) (node (lf 1384611) (lf 120410953375891) (lf 3178821) (lf 1384611)) (node (lf 8707709976289488486540) (lf 139103053766861) (lf 3187075) (lf 8707709976289488486540)) (node (lf 12282388631) (lf 1941613) (lf 102266258800686) (lf 12282388631))) (node (node (lf 14161240211) (lf 58829040082955) (lf 1139544861982818492) (lf 128657491050586)) (node (lf 56628003266567) (lf 52232775720983) (lf 3408215) (lf 56628003266567)) (node (lf 11879702701) (lf 8929260084949279064226) (lf 12482723864) (lf 11879702701)) (node (lf 1414163272302936090) (lf 9298240007367613317292) (lf 13087719478) (lf 1414163272302936090)))) (node (node (node (lf 1335431) (lf 139100906021037) (lf 134706483585203) (lf 128655343566906)) (node (lf 32437539397643) (lf 15906480331) (lf 3514795) (lf 131956831289446)) (node (lf 32438747504683) (lf 119311374647496) (lf 3359079) (lf 32438747504683)) (node (lf 6863008549520194945170) (lf 15638257831) (lf 14630469660) (lf 6863008549520194945170))) (node (node (lf 13356032135) (lf 1459221260487196738) (lf 1135041811574325428) (lf 16107044931)) (node (lf 1269903) (lf 925793) (lf 3424567) (lf 1269903)) (node (lf 8633859947400709554314) (lf 1810525) (lf 3482023) (lf 8633859947400709554314)) (node (lf 9002857885867424759956) (lf 59930564976683) (lf 14362632278) (lf 9002857885867424759956))) (node (node (lf 927837190347636870) (lf 113812943986823) (lf 68727329366077) (lf 14362083414)) (node (lf 1482921) (lf 8929188018558074372242) (lf 3162439) (lf 1482921)) (node (lf 20267261994) (lf 6510338135) (lf 3441021) (lf 20267261994)) (node (lf 3825655861) (lf 68726792478765) (lf 117659421818926) (lf 3825655861))) (node (node (lf 1237015) (lf 99740291179273090748661770) (lf 1056893) (lf 827488)) (node (lf 100616656707719) (lf 12617996333166656897094) (lf 3539287) (lf 100616656707719)) (node (lf 16174686383) (lf 893029) (lf 14362001432) (lf 16174686383)) (node (lf 103916399583387) (lf 132507057856689) (lf 12214599734) (lf 103916399583387)))) (node (node (node (lf 1597579) (lf 1548473) (lf 1099011914909499570) (lf 13825065027)) (node (lf 14698111123) (lf 52232104534087) (lf 3375385) (lf 133056611369066)) (node (lf 58827831894059) (lf 52233044189211) (lf 3539303) (lf 58827831894059)) (node (lf 1482805) (lf 15503777959) (lf 15704342556) (lf 1482805))) (node (node (lf 11476787339) (lf 1679561) (lf 1892567) (lf 16913031292)) (node (lf 352291) (lf 63227757748243) (lf 3359035) (lf 352291)) (node (lf 7315365933) (lf 53332555816989) (lf 3506547) (lf 7315365933)) (node (lf 1396146674501828630) (lf 1630361895557480490) (lf 15436374118) (lf 1396146674501828630))) (node (node (lf 3422773267) (lf 127007486173319) (lf 14020102025498287898684) (lf 128657222615126)) (node (lf 1876149) (lf 14832804051) (lf 3162443) (lf 1876149)) (node (lf 97318524510351) (lf 6376054863) (lf 3441023) (lf 97318524510351)) (node (lf 3825541145) (lf 139104127639757) (lf 15369355310) (lf 3825541145))) (node (node (lf 47832447000599) (lf 129207314800843) (lf 1056865) (lf 16107044960)) (node (lf 8486285992611741450374) (lf 14430134423) (lf 3473755) (lf 8486285992611741450374)) (node (lf 1466419) (lf 1941733) (lf 15704342552) (lf 1466419)) (node (lf 103366643761306) (lf 16175136944) (lf 128655075131446) (lf 103366643761306)))) (node (node (node (lf 1105927) (lf 581699) (lf 7852679221) (lf 14631329882)) (node (lf 120409073868947) (lf 13893189774) (lf 3326245) (lf 138554706460786)) (node (lf 102815948431499) (lf 121510733439179) (lf 3457387) (lf 102815948431499)) (node (lf 7852171285) (lf 7047274537) (lf 11678277678) (lf 7852171285))) (node (node (lf 13624500363) (lf 1876181) (lf 8658002025) (lf 13825253454)) (node (lf 1400995) (lf 120410953392339) (lf 3506491) (lf 1400995)) (node (lf 15906218155) (lf 68725987057693) (lf 3408249) (lf 15906218155)) (node (lf 101717107957911) (lf 129758144512202) (lf 16107462768) (lf 101717107957911))) (node (node (lf 10403111059) (lf 15638012103) (lf 139104597410012) (lf 14630518874)) (node (lf 56628003282983) (lf 16443482325) (lf 3162451) (lf 56628003282983)) (node (lf 96768768688294) (lf 63229100089443) (lf 229400) (lf 96768768688294)) (node (lf 1531963) (lf 139104127393965) (lf 133052584837166) (lf 1531963))) (node (node (lf 12282159239) (lf 8043708269824413548682) (lf 3219847) (lf 15704342629)) (node (lf 11879653543) (lf 53332287348821) (lf 3408225) (lf 11879653543)) (node (lf 63225610002451) (lf 57731273482279) (lf 286748) (lf 63225610002451)) (node (lf 68723570860085) (lf 1666395641519816786) (lf 12482797626) (lf 68723570860085))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685107373) (lf 16443662547) (lf 12483035194)) (node (lf 10330573028832560988180) (lf 761933) (lf 3416479) (lf 16242221170)) (node (lf 15637881001) (lf 6510288981) (lf 3539297) (lf 15637881001)) (node (lf 102816619585683) (lf 1612345298024710182) (lf 1597468) (lf 102816619585683))) (node (node (lf 13355835527) (lf 1663171) (lf 1135041812513980596) (lf 15436636262)) (node (lf 51131384569883) (lf 925775) (lf 3522863) (lf 51131384569883)) (node (lf 129205167022219) (lf 120960977617050) (lf 3408241) (lf 129205167022219)) (node (lf 12416622741) (lf 1925227) (lf 13825064995) (lf 12416622741))) (node (node (lf 13892706439) (lf 12027736546106338197510) (lf 1693423836420833336) (lf 133054732320846)) (node (lf 1417379) (lf 133605092909203) (lf 3260741) (lf 1417379)) (node (lf 1433647) (lf 121510666338508) (lf 3375485) (lf 1433647)) (node (lf 12282290327) (lf 68727060930667) (lf 11677491246) (lf 12282290327))) (node (node (lf 14161436819) (lf 58829979639883) (lf 1139544861982818492) (lf 131956025983066)) (node (lf 100617059377319) (lf 48934106488855) (lf 3424599) (lf 100617059377319)) (node (lf 132503030849709) (lf 8929278099347788546210) (lf 548888) (lf 132503030849709)) (node (lf 1414162721943142426) (lf 1974385) (lf 113261912113206) (lf 1414162721943142426)))) (node (node (node (lf 1597575) (lf 16980091061) (lf 16309313747) (lf 131953878499386)) (node (lf 50031738724379) (lf 15906611405) (lf 3547567) (lf 133056342933606)) (node (lf 58827026571307) (lf 14564376788) (lf 3408231) (lf 58827026571307)) (node (lf 8929061901273753084066) (lf 128108608413863) (lf 786460) (lf 8929061901273753084066))) (node (node (lf 891803995751956615) (lf 1646787) (lf 1990887) (lf 16107724912)) (node (lf 1237135) (lf 1728595) (lf 3473719) (lf 1237135)) (node (lf 8633913990596238000266) (lf 53332555817045) (lf 3359091) (lf 8633913990596238000266)) (node (lf 1499191) (lf 1630362445917470794) (lf 14631067738) (lf 1499191))) (node (node (lf 1204243) (lf 118210990497927) (lf 14020102025498824900700) (lf 14362124374)) (node (lf 1876137) (lf 8929206032956583854226) (lf 3211591) (lf 1876137)) (node (lf 20267261990) (lf 6510338127) (lf 3359103) (lf 20267261990)) (node (lf 3825655849) (lf 110016382146554406048989228) (lf 119858445107246) (lf 3825655849))) (node (node (lf 30238247673875) (lf 120410416455883) (lf 8658067569) (lf 1876064)) (node (lf 100617059360903) (lf 12617996333166656897046) (lf 3359067) (lf 100617059360903)) (node (lf 16174686381) (lf 958565) (lf 14630469656) (lf 16174686381)) (node (lf 102816351084699) (lf 16175169768) (lf 12214640694) (lf 102816351084699)))) (node (node (node (lf 1335443) (lf 1548465) (lf 2007157) (lf 13826023502)) (node (lf 12550627467) (lf 1504253957890457670) (lf 3490073) (lf 138554169589866)) (node (lf 58827026554891) (lf 12765570287955625001034) (lf 3359083) (lf 58827026554891)) (node (lf 7852171315) (lf 1044962122311188646) (lf 16107044892) (lf 7852171315))) (node (node (lf 13624270987) (lf 1745097) (lf 1892535) (lf 117661569302606)) (node (lf 417827) (lf 63228026183699) (lf 3391803) (lf 417827)) (node (lf 11879686315) (lf 68725718605853) (lf 3539315) (lf 11879686315)) (node (lf 1396146674501730326) (lf 130307900334283) (lf 15704342563) (lf 1396146674501730326))) (node (node (lf 5570453523) (lf 8486430125394151096454) (lf 139104664527037) (lf 131955757547606)) (node (lf 1026919682631073954) (lf 16443416787) (lf 3408207) (lf 1026919682631073954)) (node (lf 97318524477583) (lf 53332690051161) (lf 3473791) (lf 97318524477583)) (node (lf 12416639157) (lf 139104127639725) (lf 126455514972206) (lf 12416639157))) (node (node (lf 10256777027746147745798) (lf 120410416439435) (lf 3162371) (lf 16241279072)) (node (lf 8486322021408760414342) (lf 14430036119) (lf 3490139) (lf 8486322021408760414342)) (node (lf 32439284441139) (lf 2007269) (lf 16107044888) (lf 32439284441139)) (node (lf 102816283967642) (lf 132506990739632) (lf 131953610063926) (lf 102816283967642)))) (node (node (node (lf 581639) (lf 614467) (lf 112434676543674628493180980) (lf 786499)) (node (lf 120409073868939) (lf 13893157006) (lf 3359023) (lf 120409073868939)) (node (lf 129205167038635) (lf 121510733439131) (lf 3539307) (lf 129205167038635)) (node (lf 12416622771) (lf 132506789404873) (lf 12214255651) (lf 12416622771))) (node (node (lf 11745222795) (lf 1026937276964864194) (lf 8658002009) (lf 15369617486)) (node (lf 1466531) (lf 133605361361107) (lf 3522875) (lf 1466531)) (node (lf 12685025453) (lf 68725718556701) (lf 3424633) (lf 12685025453)) (node (lf 12416639155) (lf 129758144512170) (lf 16241680498) (lf 12416639155))) (node (node (lf 12013723795) (lf 15638143177) (lf 139104597409980) (lf 14630559834)) (node (lf 56628540153895) (lf 1761367) (lf 3277139) (lf 56628540153895)) (node (lf 96768768688270) (lf 106993846205060452603936802) (lf 1335320) (lf 96768768688270)) (node (lf 33539064487979) (lf 9298240007368016167116) (lf 138550143057966) (lf 33539064487979))) (node (node (lf 14429642887) (lf 8634004080183119200394) (lf 3285391) (lf 15705350250)) (node (lf 12416524455) (lf 5973401685) (lf 3440993) (lf 12416524455)) (node (lf 102816619602099) (lf 57731273252903) (lf 1335324) (lf 102816619602099)) (node (lf 33539064438813) (lf 1666395641519816754) (lf 13087752250) (lf 33539064438813))))) (node (node (node (node (lf 1138823) (lf 16980091067) (lf 16443662515) (lf 15369453626)) (node (lf 1269787) (lf 893005) (lf 3449251) (lf 16913309820)) (node (lf 1044936280432255142) (lf 53332287332377) (lf 3309923) (lf 1044936280432255142)) (node (lf 133603213631667) (lf 15638257891) (lf 13825064988) (lf 133603213631667))) (node (node (lf 11208417415) (lf 1728707) (lf 1103514964915290292) (lf 15704342595)) (node (lf 51131384569877) (lf 794701) (lf 3359031) (lf 51131384569877)) (node (lf 6862972516324592599178) (lf 120960977551514) (lf 3441009) (lf 6862972516324592599178)) (node (lf 16443187381) (lf 59930565173323) (lf 13825761358) (lf 16443187381))) (node (node (lf 113811198697607) (lf 118211393167559) (lf 1693423835615526968) (lf 138552290541646)) (node (lf 1482915) (lf 133605361344659) (lf 3293509) (lf 1482915)) (node (lf 166029410254886) (lf 138553297895628) (lf 3391869) (lf 166029410254886)) (node (lf 828762948696850582) (lf 62129722712141) (lf 13087653934) (lf 828762948696850582))) (node (node (lf 7748434236364146507923) (lf 58829174300683) (lf 1056863) (lf 133055537627226)) (node (lf 96218610196615) (lf 52232641470535) (lf 3473751) (lf 96218610196615)) (node (lf 11879702697) (lf 827491) (lf 1597464) (lf 11879702697)) (node (lf 103916399648939) (lf 7584194665) (lf 117659958689846) (lf 103916399648939)))) (node (node (node (lf 1204363) (lf 16980091053) (lf 16309313715) (lf 133053390143546)) (node (lf 50031738707979) (lf 1695823) (lf 3383707) (lf 138553901154406)) (node (lf 58827831877675) (lf 14564376776) (lf 3424615) (lf 58827831877675)) (node (lf 8929043885775664726162) (lf 15504007367) (lf 1875996) (lf 8929043885775664726162))) (node (node (lf 5033385995) (lf 1679555) (lf 1990871) (lf 16241942642)) (node (lf 10335993998) (lf 63227757764691) (lf 3506487) (lf 10335993998)) (node (lf 8633913991695749628042) (lf 53332555817037) (lf 3391859) (lf 8633913991695749628042)) (node (lf 31339772796951) (lf 1630362445917470762) (lf 786467) (lf 31339772796951))) (node (node (lf 1812127763) (lf 127008023109831) (lf 14020102025498824900668) (lf 15369683030)) (node (lf 1482925) (lf 5973385299) (lf 3260743) (lf 1482925)) (node (lf 166029410254886) (lf 6376087639) (lf 3383707) (lf 166029410254886)) (node (lf 3825655833) (lf 139104396091627) (lf 11677728814) (lf 3825655833))) (node (node (lf 30238247673863) (lf 129206509478091) (lf 8658067553) (lf 15435874400)) (node (lf 127005338427527) (lf 12617996333166656798742) (lf 3391835) (lf 127005338427527)) (node (lf 16174686377) (lf 1876195) (lf 786456) (lf 16174686377)) (node (lf 103366643826858) (lf 132506990739632) (lf 15369420854) (lf 103366643826858)))) (node (node (node (lf 1597587) (lf 1515697) (lf 8389566579) (lf 14362001475)) (node (lf 14698111115) (lf 113813078204559) (lf 3178789) (lf 133057014022256)) (node (lf 58827831861259) (lf 12765570287955625000986) (lf 3391851) (lf 58827831861259)) (node (lf 4094107701) (lf 1908841) (lf 16241279004) (lf 4094107701))) (node (node (lf 11476885643) (lf 1745101) (lf 1761463) (lf 119860592590926)) (node (lf 811043) (lf 102157552558725185994768402) (lf 3440955) (lf 811043)) (node (lf 12684992683) (lf 53332555767837) (lf 3309941) (lf 12684992683)) (node (lf 1396146124410372118) (lf 130307900334251) (lf 15704809578) (lf 1396146124410372118))) (node (node (lf 10403094675) (lf 8486466154191170060422) (lf 139104664395965) (lf 133055269191766)) (node (lf 1368103) (lf 14832836821) (lf 3457359) (lf 1368103)) (node (lf 96218744414351) (lf 12987084341976450695256) (lf 3506559) (lf 96218744414351)) (node (lf 12416639145) (lf 139104396091597) (lf 128654538260526) (lf 12416639145))) (node (node (lf 12282159251) (lf 129206509461643) (lf 3187075) (lf 16912449632)) (node (lf 7046897705) (lf 972895731106496662) (lf 3318163) (lf 7046897705)) (node (lf 63225878454323) (lf 1892455) (lf 16241279000) (lf 63225878454323)) (node (lf 1548349) (lf 1990771) (lf 133053121708086) (lf 1548349)))) (node (node (node (lf 4764917767) (lf 680003) (lf 139104664576213) (lf 1597536)) (node (lf 981886983751221386) (lf 113813011087502) (lf 3408175) (lf 981886983751221386)) (node (lf 102816082649227) (lf 121510733373595) (lf 3309933) (lf 102816082649227)) (node (lf 12685058227) (lf 132506789404841) (lf 12215148598) (lf 12685058227))) (node (node (lf 13892706443) (lf 1630279) (lf 8657903705) (lf 126457662455886)) (node (lf 1859747) (lf 120410819158163) (lf 3350935) (lf 1859747)) (node (lf 15906250925) (lf 68725718491165) (lf 3449251) (lf 15906250925)) (node (lf 12416639143) (lf 129758144315562) (lf 16912769148) (lf 12416639143))) (node (node (lf 14161207443) (lf 127557845983430) (lf 139104597278908) (lf 15369715802)) (node (lf 30239724199943) (lf 52232775721043) (lf 3293523) (lf 30239724199943)) (node (lf 96768768655502) (lf 106994141370980030466244642) (lf 11677319192) (lf 96768768655502)) (node (lf 1414163272303001642) (lf 8855504637150434525356) (lf 102266795671606) (lf 1414163272303001642))) (node (node (lf 14429905047) (lf 8634058123378647646346) (lf 3293443) (lf 16107044965)) (node (lf 15637749927) (lf 6510288983) (lf 3473761) (lf 15637749927)) (node (lf 100617462112403) (lf 1612345848116297798) (lf 11677319196) (lf 100617462112403)) (node (lf 68723570860061) (lf 1666395641519685682) (lf 113262180548666) (lf 68723570860061))))) (node (node (node (node (lf 1204359) (lf 139100906021045) (lf 134706483716275) (lf 126456320278586)) (node (lf 32437539397651) (lf 14832738507) (lf 3482023) (lf 128658296356966)) (node (lf 1400875) (lf 6510288921) (lf 3342691) (lf 1400875)) (node (lf 133603213598867) (lf 15638257863) (lf 14362001436) (lf 133603213598867))) (node (node (lf 13355901063) (lf 1859779) (lf 9298262528114529304756) (lf 15705071722)) (node (lf 1269911) (lf 925773) (lf 3408183) (lf 1269911)) (node (lf 8633913991695816810658) (lf 120410617757850) (lf 3457393) (lf 8633913991695816810658)) (node (lf 16443220149) (lf 59930565173291) (lf 14362001443) (lf 16443220149))) (node (node (lf 13892968591) (lf 127007486189767) (lf 2072701) (lf 119861129461846)) (node (lf 1417385) (lf 8043744303020015894674) (lf 3342661) (lf 1417385)) (node (lf 166029410254886) (lf 6510338139) (lf 3416479) (lf 166029410254886)) (node (lf 1515577) (lf 62129722712109) (lf 113261375242286) (lf 1515577))) (node (node (lf 15944596496403) (lf 99739700883462732043010058) (lf 25636634718) (lf 138553095848026)) (node (lf 127005338443943) (lf 52232641470487) (lf 3490135) (lf 127005338443943)) (node (lf 132503030849705) (lf 860261) (lf 13825064984) (lf 132503030849705)) (node (lf 103916399648923) (lf 1657395039200706664) (lf 119858981978166) (lf 103916399648923)))) (node (node (node (lf 1335435) (lf 1135011022429913260) (lf 16309182643) (lf 138550948364346)) (node (lf 12550627475) (lf 5302214727) (lf 3277079) (lf 131957099724906)) (node (lf 32438747488267) (lf 14564360392) (lf 3457383) (lf 32438747488267)) (node (lf 8929061900174174208146) (lf 15504007335) (lf 15435874332) (lf 8929061900174174208146))) (node (node (lf 10403045515) (lf 1745091) (lf 1990839) (lf 16912449603)) (node (lf 319523) (lf 63228026216531) (lf 3522871) (lf 319523)) (node (lf 1417261) (lf 68725987057755) (lf 3424627) (lf 1417261)) (node (lf 1396146674501828646) (lf 1630362445917274154) (lf 1335392) (lf 1396146674501828646))) (node (node (lf 5570224147) (lf 118211393151111) (lf 14020102025498824769596) (lf 126458199326806)) (node (lf 1876141) (lf 14564368595) (lf 3342663) (lf 1876141)) (node (lf 97318524510375) (lf 6376087631) (lf 3408255) (lf 97318524510375)) (node (lf 3825639449) (lf 132507057873101) (lf 11677769774) (lf 3825639449))) (node (node (lf 47830433718279) (lf 129207314784459) (lf 1056881) (lf 15704342624)) (node (lf 6715398561535624495238) (lf 14430134471) (lf 3440987) (lf 6715398561535624495238)) (node (lf 1080961229026328744) (lf 1908965) (lf 15435874328) (lf 1080961229026328744)) (node (lf 103366643826842) (lf 16175169712) (lf 126456051843126) (lf 103366643826842)))) (node (node (node (lf 873787397950750854) (lf 12617973936) (lf 7852679253) (lf 14362894422)) (node (lf 14698373275) (lf 13893189830) (lf 3309861) (lf 138554572243056)) (node (lf 102816082665643) (lf 12765570287955624935450) (lf 3441003) (lf 102816082665643)) (node (lf 7852204085) (lf 7584161895) (lf 16912449564) (lf 7852204085))) (node (node (lf 13624369291) (lf 1876173) (lf 133056343752886) (lf 13825212494)) (node (lf 1368227) (lf 102158438002440724053245970) (lf 3473723) (lf 1368227)) (node (lf 11611234445) (lf 53332555702301) (lf 3375481) (lf 11611234445)) (node (lf 101717107957927) (lf 130307900137643) (lf 16107044899) (lf 101717107957927))) (node (node (lf 14161191059) (lf 14564270279) (lf 139104127525053) (lf 138552827412566)) (node (lf 30239724216359) (lf 16443449557) (lf 3490127) (lf 30239724216359)) (node (lf 792729753094504590) (lf 1859683) (lf 3539327) (lf 792729753094504590)) (node (lf 101717040857256) (lf 139104396091565) (lf 131953073193006) (lf 101717040857256))) (node (node (lf 14429642899) (lf 129207314768011) (lf 3195139) (lf 15436914790)) (node (lf 860201) (lf 1777753) (lf 3375457) (lf 860201)) (node (lf 63225878470707) (lf 57731273482311) (lf 16912449560) (lf 63225878470707)) (node (lf 33539064504349) (lf 64329148424243) (lf 138550679928886) (lf 33539064504349)))) (node (node (node (lf 10134610055) (lf 811075) (lf 139104664576181) (lf 1876163)) (node (lf 33537051025429) (lf 7584096335) (lf 3440943) (lf 33537051025429)) (node (lf 129205167055019) (lf 120410684874907) (lf 3285391) (lf 129205167055019)) (node (lf 16443154611) (lf 132506789159081) (lf 12483584058) (lf 16443154611))) (node (node (lf 113811198697611) (lf 56630687948871) (lf 1693423836420964440) (lf 128656685744206)) (node (lf 10773348927599370633250) (lf 133605361377491) (lf 3547567) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 139103053766869) (lf 3473785) (lf 15906349229)) (node (lf 12416639127) (lf 129207784521898) (lf 100067235512366) (lf 12416639127))) (node (node (lf 12013756563) (lf 1663051) (lf 139104060407996) (lf 126458467762266)) (node (lf 56628540203047) (lf 48934106587159) (lf 3359063) (lf 56628540203047)) (node (lf 96218677297294) (lf 8634112179769926238370) (lf 12214255640) (lf 96218677297294)) (node (lf 1414163272303001626) (lf 9298226494919463764140) (lf 12214362166) (lf 1414163272303001626))) (node (node (lf 963870385950048390) (lf 630859) (lf 3326211) (lf 16108003440)) (node (lf 12416589993) (lf 53332287348761) (lf 3490145) (lf 12416589993)) (node (lf 102816485367955) (lf 1612345848116297766) (lf 12214255644) (lf 102816485367955)) (node (lf 68723570745373) (lf 1666395090623021106) (lf 117660227125306) (lf 68723570745373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6234dc53d093d 0xe5c336469d8062 0x1a86183856e8d3f 0xc1c2b946a3872e) (w 0x1a8433646a58ce2 0x1a9e29e853a8d43 0x1aa629d853d0a49 0x1aae29b854d0935)) (q (w 0x14ec356c53d09f5 0x1ac61cb843e8d5f 0x1ace246854b08cd 0x110a35ac54d0a6d) (w 0x152a35bc4850a76 0x119c27b854b8a9a 0x1aee2a684b08d73 0x143a35ec2a90d11))) (q (q (w 0x1b061c186bf890e 0x119c2a5c54b0a6d 0x1102362c6b10d87 0x1ad425246c78a6e) (w 0x1b2e13883208d93 0xa5a366c23d052d 0xbc14c46cf849a 0x1b4e08f815e8da3)) (q (w 0x7c236ac0df0289 0xaa433146d7820e 0x6160c281ec8db3 0x1b6e33183310b25) (w 0x155423346dd8552 0x1b86154860a8dbf 0x191a371c0df0295 0x1962372c3470692)))) (q (q (q (w 0x1b963728649069a 0x5a373c1110291 0xe82374c0bb030e 0xf9a375c2590716) (w 0xe5c376c4450d52 0x116a377c4690786 0xfaa378c1350272 0xf341dc46f3879a)) (q (w 0x15142a384f88deb 0x185c2d480168def 0x16fc02385e28df3 0x1bf624685428df7) (w 0x135227fc50109fd 0x140426b44d58a52 0x1bfe24284a889af 0x13dc275c54d09d5))) (q (q (w 0x12e624484b88e03 0x13ca381c5470965 0x16ac00b44b98972 0x18c400b47058c32) (w 0x187400b47078b7a 0x167c00b47098b5e 0x1204263470b8bf6 0x5a386c4990452)) (q (w 0x1544233470f8582 0xd0413583248aa3 0x172c02386348e23 0x1c1401e86348e27) (w 0x1c5e24384a08e2b 0xf431b47198296 0xf400b471b8e12 0xd2430b85a90c66))))) (q (q (q (q (w 0xd44324471d8e36 0x1c7638e871f8696 0x1c86246849b0295 0x1c8e31b80470b99) (w 0x1722387c70f064d 0x1c8c1a48633008e 0x24404a80168e4b 0x88c11283208e4f)) (q (w 0x19ac1a3865c8e53 0x19d41a386668e57 0x1cbe2a684a48e5b 0x17a422186c90365) (w 0x122624484ac8e63 0x1cce1b8837308b1 0x137a39ac53d09c5 0x1cde29b84df8a9a))) (q (q (w 0x1ce62f0859d002d 0x119c25085290aa5 0x128a39dc14b0943 0x1cf60a584a38916) (w 0x151239fc3410475 0x11c05647418a8e 0x1d160b080d28e87 0x34a3a3c04702b5)) (q (w 0x8a23a4c64d0b52 0xdcc22d474b8982 0x16f4069474d86e2 0x120424c474f8d0a) (w 0x1741914481817e 0x1d160b287448933 0x80c10b813303d9 0x1d4e10281ee8ea3)))) (q (q (q (w 0x17fa3aac0970159 0x171a3abc6030692 0x1c123acc03d0076 0x1d6e04b8093011e) (w 0x2b23aec11f02b1 0x5a3afc0930076 0x85a3b0c093011e 0x1c0c253476382d2)) (q (w 0x13b62a384ec8ecb 0xa6a3b3c31509c2 0x11c42f4424d849a 0x1dae35f84e48ed3) (w 0x52c34dc69b0951 0x1dbe11082548edb 0x1dc61f7813902b1 0x5a3b9c3970701))) (q (q (w 0x5a3bac5990b8a 0x19ba3bbc6130b4a 0x11c4336477986b2 0x1df608e815a8ef7) (w 0x5723bfc0b701e1 0x15523c0c0e302ca 0x11c433845558a02 0x7b23c2c46f0f07)) (q (w 0xfc23c3c20102f6 0x121c293478984b6 0x1e2e17e85c88a4f 0x162c33a83330cb1) (w 0x1e3e1cd825c8f1b 0x1e4614d80270e11 0xd243c9c3010ad9 0x1e5e128829a8f2b)))))) (q (q (q (q (q (w 0x1e661c8821502b9 0x1e640e386ef0cd9 0x18dc02387950536 0xfc23cac3510692) (w 0x14dc2228799872a 0x6cc252848d0f37 0x3540de85e900e2 0x15b4180816902ba)) (q (w 0x1e5433881c708ca 0x18dc02386750cde 0x7823cac34906a2 0x180c2c581fd0222) (w 0x7ba3cec085012e 0x5dc301879f8422 0x5c4336842b0ce6 0x17a40d981b101be))) (q (q (w 0x1e740568069037e 0x1e860e384a50962 0x1e8e06380cd03ad 0x19c43d2c21507e1) (w 0x1054339842b0d3e 0x14dc2228443072a 0x15b418087a1091a 0xb6c37281c708ca)) (q (w 0x1e542e6866f0cea 0x104c39847a18692 0x19b41af80df0822 0x16bc30e84650856) (w 0x180a3d3c5e90cd6 0x8440b8817703de 0x17a40e380710362 0x14dc24684a50ada)))) (q (q (q (w 0x1e4c22147a98692 0x119420a87a90f57 0x7723d4c349038e 0x120c0fe81110966) (w 0x5c437484a70c06 0xc0403887a70366 0x19b406f856d0b16 0x1ea4339842b058a)) (q (w 0x19bc30e81c70bd2 0xb6c37280910692 0x97c15583268f53 0x144c29583b107f2) (w 0x44429b848d0f5b 0x7bc18086030886 0x71c23282110ada 0xd640dd82db0dca))) (q (q (w 0x10bc33984330cda 0x10bc33984150692 0x1c7401e80910f52 0x1e542e687a10086) (w 0x1b9431b86750cde 0x1e5616d83510692 0x12d43d0c53d0a5d 0x1a7c1f886708f53)) (q (w 0x123429b8441072a 0xd6423283fb0a56 0x19d420a866f0cda 0xa414d86368f5f) (w 0x19640ae834f0f63 0x4a404b87610152 0x8542d7861d0f46 0x180c0f781ed006a))))) (q (q (q (q (w 0x8443d7817102ee 0x17a421881c7042a 0x19242168673086a 0x5a42e647b38f2a) (w 0x6bc34f80df0ce2 0x120c29b84a70882 0x1ebc295852d091a 0x19b41ac846507f6)) (q (w 0x1ebe33a84150cde 0xf0c3dac3ed0ce1 0x153429547b78782 0x1ee608183f08a9b) (w 0x18d43ddc24f0535 0x186404b87610e26 0x50c1a58347012e 0x1ef605c80350252))) (q (q (w 0xc9c3dfc28704f5 0x1c4c02387c18646 0x89417a47c38286 0x88c14b47c58442) (w 0x10c00b47c78442 0x179c06f865e8f93 0x14b42a384a68f97 0x41c0b881ec8f9b)) (q (w 0x113c0a681af03ea 0x120c2a1849d094e 0x1194295852d091a 0xa5c17783268f9f) (w 0x113c37e852a8fa3 0x11940bb81fd07f6 0x1f56127829c8fa7 0xd1439447d7802e)))) (q (q (q (w 0x1f4a3ecc22d045e 0x3140eb47db8672 0x1c543ec80170182 0xf43d9834b068e) (w 0xbd23eec4350086 0x9ac14a834505aa 0x24416083270646 0x4a40f647df80ee)) (q (w 0xfec3d1821102e2 0xce43e986010f9e 0x162406f841506b2 0x1c4c2f3865f0cca) (w 0xd1c0e387df0cc2 0x11c01e87b30696 0x4c2168431086a 0x14dc22247cf8fba))) (q (q (w 0x1f8615486528fbb 0x193413583df07de 0x77435d85368fc7 0x10540bb84430fcb) (w 0x1f8c19382c50caa 0x7c43ab811103fa 0x11942f287a30252 0x19442d48047038e)) (q (w 0x15a4183834b0e4a 0x84410a85870f66 0x1f3c37c86e50122 0x1f8e01e80430f2a) (w 0x14ec22784850a91 0x10543ab844303fa 0x6ec32a81ef0a77 0xce410887e3085e))))))) (q (q (q (q (q (q (w 0x2442b483070b0e 0x10c3e786e50df2 0x1e540e38465007a 0xc43df47cf8f66) (w 0x25c0f983270646 0x5c40bb82ab0bfa 0x1efe30983fb07f2 0x110c3f1c3070acd)) (q (w 0x1efc295848d0a6e 0x18f4321841506b2 0x10d4218842d0bc6 0x1f3c31986350c7e) (w 0xd1c3ca81c708ca 0x1e7a3dfc7b30696 0x5c40bb85fd012e 0x14dc246852b07f6))) (q (q (w 0xd642b383070886 0x178c31e8643082a 0x18fc21a8431085a 0x71c23286330c6a) (w 0x5a3cfc34b068e 0x9cc3e7c07b00ee 0x5a3f3c327015a 0x1fa604880950f76)) (q (w 0x10dc1fc82ab0fce 0x1fae1fa837506b2 0x112c1e083ef0d79 0x1fb6232858f0672) (w 0xf041e183ef0ca5 0x11942c383390896 0x10c43f587ec8fdf 0xfbc34747eb8fde)))) (q (q (q (w 0xce422583c10552 0x1a523f6c4650b22 0x112c1e083c307de 0x1fac21685950672) (w 0x14ac2a287ed0fde 0x14dc29c848d0906 0x1a523f5c4650886 0xe823f6c653085a)) (q (w 0xfc41b78259070e 0xa6c15487ed0f72 0x1fb61b883de870f 0x1fbe218842d0d15) (w 0x1fbc327842b0ca9 0xfbc11883de8fdf 0x1fc61f8836f0742 0x10541c347f38f72))) (q (q (w 0x14ea1c3c1c70fd6 0x161c32a80970672 0x10bc0df8435015a 0x71c2328215070e) (w 0x1e543d987bf0f3e 0x9c14d41bf8fb2 0x1ecc18381be870f 0x16a421a81d68a77)) (q (w 0x7ba3cfc0c1018a 0x14e23dfc19b0342 0xf0c220844b0e82 0x1fcc1a986a50d46) (w 0x15d420a8215037e 0x10d4218842d0f46 0x1e7c29d85690ae2 0x1e543d981c708ca))))) (q (q (q (q (w 0x7bc3de81ec837f 0x5c40bb86010422 0x14dc246852b07f6 0x15ac3d183070886) (w 0x197c3328359082a 0x10d4218842d0bce 0x11940df86e50cc2 0x6fe3d98347038e)) (q (w 0x35406f815d0bb5 0x14dc246850906fe 0x1fcc34b8397088a 0x1e8c2bb8215060e) (w 0x10d42fb81c708ca 0x1a64218868d06b2 0x1c1a1a9c693085a 0xd4c01e80430fbe))) (q (q (w 0x6fc39686450cae 0x6fe3d9834b0f2a 0x10c1a9c7df002d 0xbc43f3453b807a) (w 0x1e563f486a3815a 0x17323cfc3ed0fc1 0x1ece06a80df02ba 0x4440b881f30bfd)) (q (w 0x12940a681af020e 0x1a6c0d747bd8936 0x5c43f4c14d0fcf 0x5323f5c1ef020e) (w 0x4443f4469b8d36 0x4d409447e982ee 0x1fd60f781f30fe7 0x1b9431b8097007a)))) (q (q (q (w 0x1fde2d782db06a2 0xf402187610fe9 0x7cc01887f28ff3 0xd3c32c47f383de) (w 0x1fe404b87fb8c6e 0x1ff62d787f30c3a 0x12543ffc54108e5 0x44c400c0bf0006)) (q (w 0x1ff4301410b8216 0x5c40a186730fd2 0x201620b84429007 0xec41308229060a) (w 0x123c00180730226 0x11e423d84c108ee 0x132426584cd08ea 0xd9c10c801d0482))) (q (q (w 0x14340d9837f0706 0x121429b85150952 0x127424f848d0906 0xd241a584650936) (w 0x2cc0bc814b06b2 0x18b429d865480e7 0x1cc2dd86430cca 0x200c1a3834b0692)) (q (w 0x18fc3fc860880e7 0x16d4348834b02ee 0x50c039866f0c4e 0xc1c221407382e2) (w 0x15a420985370167 0xb143de8411091a 0xf402180170122 0x19342d4863306be)))))) (q (q (q (q (q (w 0x1c7c23283490ca2 0x6ca089c42d0dca 0x14dc254844305c2 0x127c209848d090a) (w 0xb140a684110936 0x10c30187090222 0x18dc3fe835f007a 0x16bc335866f0c92)) (q (w 0x1c7c37287d90226 0x11940b88073085a 0x1c6a039c14306ea 0x18dc3fe81870086) (w 0x6ba089c42d0e3e 0x1ce03982618eda 0x1f02182c5470a59 0x196438480910582))) (q (q (w 0xd3c38f803b0082 0x187439185cd051a 0x24416087c288ef 0x1c4c2e380410eee) (w 0x16641a944798eb2 0x1f6423c80470086 0xd2c39287130eb2 0x1cc1a9c477068e)) (q (w 0xfec3e681b080e7 0x1cc06f835288f7 0x110c17081b080e7 0x12342418537094e) (w 0xd4e232852b0a5a 0xb740d886c90885 0x11941a983fd05ce 0x5dc3fb860285bb)))) (q (q (q (w 0x105402382dd02e2 0x19cc38f86490c6e 0x19d4336842b0862 0x11c3fc42e780e6) (w 0x185c31985ff06a7 0x123e1a4834b0b52 0x16c431183530c0d 0x5dc24784310c7a)) (q (w 0xd243f7834b02e2 0x188c29d865e86a7 0x132e218863d0b62 0x522266c34b068e) (w 0xc8c194844b074e 0x15141fd83fd0556 0x1234241849b0a56 0x119422185370a72))) (q (q (w 0xf402186f90122 0x1db61a4834b0c66 0x1db43e0c3070ad1 0x1b941a4834b0e4a) (w 0x1fbc26686510cae 0x1cc17383530692 0x133620a865686a7 0x1054346476d8fde)) (q (w 0x1fbc1a9876d0862 0x1ce03982e70692 0xb9e246852b07f5 0x14ec2f1435382e2) (w 0x10d42f0859d0bce 0xd2c1a380730f87 0x14dc3e084428ffb 0x532401c34908ca))))) (q (q (q (q (w 0x123c06a88078222 0x14ac1fd8171038a 0xd64401848d0936 0x19543278075082a) (w 0x10c21784330df2 0x18cc39285e5007a 0xd243fe86510cae 0x1ff603981bf0696)) (q (w 0xb940e280d50705 0x14ac1fd83f902e2 0x14dc3d542e58a12 0x1c2403a82e5091a) (w 0xd6431b803d0086 0x19b438f8649082a 0x10bc21984350ce6 0x1ff433a866f0bd2))) (q (q (w 0x1ce0df846500e6 0xfaa3d5c1830ff1 0x7f422687f98782 0x19c41ca87ab0c06) (w 0x162c18086b1087e 0x123429b85430ada 0xd6421b807505ca 0x16bc30e846507ea)) (q (w 0x1c940a186490cde 0x18dc01e80430e12 0x15b23fec3750e3e 0x20262f48803839a) (w 0x1ff4339880b885e 0xfec3e681b48ffb 0x14b42a3850a901b 0x19cc20a87fc901f)))) (q (q (q (w 0x10cc40447fd9016 0x5323fec7fd0cda 0x7d4226480b893a 0x204e21a88089023) (w 0x1cc0df86750ffa 0x11e630984788ffb 0x1f7e2b387df0ad5 0x1f643bb855b0a75)) (q (w 0x205401e8566902b 0x159a40ac7df0e2a 0xd2c1a388150086 0x10dc03981cd0ffa) (w 0x205e1fa81ab06ea 0x18c42de853b0cad 0x15a2318c72d0c8a 0x1cc0e688170996))) (q (q (w 0x1ff41a4834b068e 0x18c620a86308997 0x190c332862d0a75 0x7342b4842d0b76) (w 0xd2c1a380730996 0x1952039c7fd0692 0x17d2265c5e5085e 0x132e2658435085a)) (q (w 0x14ee06a81710389 0x126c258814d03ba 0x7f42278543091a 0x1d5c08885870672) (w 0x1be403a87ab082a 0x17940238043007a 0x185c32b86330e4a 0x132c3e186510b52)))))))) (q (q (q (q (q (q (q (w 0xd1c1a5834900e6 0x1ce0df84650ffa 0x11ce23a84730005 0x5a3e1c2730531) (w 0x15223fec07900ea 0x113c0e683070d6e 0x1ade32b84650eda 0x17fc0f881330251)) (q (w 0x16a40fa81fd042e 0x80c0998216902f 0x1fa40cc12d0252 0x206e0f9805b070e) (w 0x6ca40ec7030a15 0x208634d881f839a 0x206440d87570222 0x50c40b86b701be))) (q (q (w 0x195c19c8651037e 0x1a432485690b0e 0x18cc3e187fd0bca 0x16a403980ad0e3e) (w 0x3ca40bc6e50fb2 0xfb40ae802501fa 0xf041e1865302d2 0x584095481b8b52)) (q (w 0x354411c15d02be 0x150c24684a5103e 0x1adc1ba881b08a2 0x1944232875703fa) (w 0x195c2c383390ad2 0x1ff42f280690c92 0x2b438f86330f86 0x1b943ec85a900e6)))) (q (q (q (w 0x1f82412c8170b92 0x144c1d7482782d2 0x150c193848d04be 0x5c414c45100ba) (w 0x85c012810703ea 0x206c413815d02b6 0x206e2d4846506ea 0x5c424684a50361)) (q (w 0x7d422181ef0a6e 0x1db435b81cd060e 0x205c2e488251036 0x1a43e187fd0bca) (w 0x19440df8465015a 0x16a42b4871f0c66 0x1b942c383390fb2 0x205e324865700e6))) (q (q (w 0x202e25984831015 0x206e08880df03c2 0x56c10b81350255 0x206c2e48827104b) (w 0x15a419c86510d6e 0x25c04a80850b52 0x1ade2c3865703fa 0x172440dc16907e1)) (q (w 0x10fc0888653072a 0x12c429c81e10d62 0x150c2a2848d0906 0x193c20a8307089e) (w 0x1adc26585e50866 0x21404b875703fa 0x15a42c38339102e 0x119432486510cae))))) (q (q (q (q (w 0x1ade03986e5037e 0x3f438487b71051 0x80405680d3004a 0x4d43e1812b012e) (w 0x5740ad8217020e 0x19ac2d786e508ca 0x1ede38f86370cde 0x41c0af83910d3d)) (q (w 0xa6414d825f075e 0x120c289852307ce 0x11442a18545091a 0x1edc0b486710786) (w 0x1c7c31b866f08ca 0x1e460bf87908a47 0x25c0f780ad0f86 0x7f410b86030e8a))) (q (q (w 0x162c33a866b03ea 0x1e4405647b78b5e 0x4ac04b820103de 0xa6a3c8c5af0f86) (w 0x1c7c3d848178052 0x126405647b18692 0x5843c844998122 0x940ae815f0e8a)) (q (w 0x1f0c384866b015a 0x57a414c4990b5e 0x1d140b087910f62 0xca424c87090cd6) (w 0x1c7c31b87c30a46 0x20941a485af0dca 0x148c1948829012e 0x1f0c33a81bf0f6e)))) (q (q (q (w 0x1adc1a486370b5e 0x148e03986e50e3e 0x5dc20a81cd05b9 0x19b43c8c42b0ce6) (w 0x3540e285e901be 0x674241849d028a 0x180c10784b30222 0x1b9404b879d014e)) (q (w 0xff23d8c3490cea 0xd243c847b7882a 0x1ec41c380ac8f23 0x148c2e6856d0cde) (w 0x18dc3e184990e12 0x85c03986e50e3e 0x1ec635b8349037e 0x73418086ef0ce1))) (q (q (w 0xd243c8866d07de 0x1ac435a82e48ddf 0x1054180867106b2 0x1e41f786730cda) (w 0x1bbc2f4842f0866 0x1ec4101813f0c06 0x19d40df8465042e 0x1264384856d0cde)) (q (w 0x1b9438f86370f86 0x1ad635b834900e6 0x14bc0a2853b07f5 0x4442418485093a) (w 0x1e7430184b3096a 0x2b420a8359012e 0x10cc03c86730cda 0x202a29dc6e5085e)))))) (q (q (q (q (q (w 0x7c2377c1dd01be 0x20823cec0970426 0x1e463c8866d01be 0x1c43ce86030222) (w 0x1c2435a853b0bd2 0x15b433786750932 0x1f0c29188190b9a 0x1cc372871f0c6e)) (q (w 0x6fc35b83490b5e 0xd2403887908d6b 0x24438447918222 0x1ff429d80ad0f63) (w 0x1e7430187910bd2 0x18dc2d787c30ada 0x14ee372871f0692 0xd6422786fd05c9))) (q (q (w 0x1ff4339866d082a 0x16bc232842f0866 0x1b2422242e58692 0x1ecc1ca86fd8366) (w 0x19b408281cd0602 0x634384842b004a 0x804056805b01a6 0x180c04b81f30406)) (q (w 0xb942f480710f22 0xca429d821703ea 0x148c2e688190d6a 0x19bc31b856d0f86) (w 0xd242d7866b0cea 0x1cc0df84650d6e 0x6fe37287d90e3e 0x12cc172c5470939)))) (q (q (q (w 0x14ee3e187fc8a47 0xd1235ac18f0389 0x37c2e446b785a2 0x2e40af47918fde) (w 0x1ece411879d816e 0x6fc039879d0f29 0x10543ed47958fb2 0x16ec2bd859f06b2)) (q (w 0x5c2da859d0b62 0x85a3edc7070e12 0x31c064816d041e 0x2443dd87da8ffb) (w 0x10d40398095012e 0x1f640df842d0862 0x167c0bb880c8fb7 0x7cc06f8359082a))) (q (q (w 0x16742d885bb0b32 0x2e405d85bd0b6a 0x1f6c05686a300d2 0x10c421a80730f2a) (w 0x16f63ec81bf085a 0x1e56339834b0c85 0x1f6e2f4834b0bc5 0x202e322834b0ce9)) (q (w 0x171a406c0970645 0x35406f803902be 0xbc40d98777064e 0x1294034807b00ee) (w 0x14dc04b848d015a 0xc1c3e984430bfa 0x159c1ac8339039a 0xd2c31f863d0b0a))))) (q (q (q (q (w 0x1f4e20a843108ca 0x1c24410c039064d 0x2b403d807705e2 0x5dc301809703e6) (w 0x15b40e687af02e2 0x1e543ed880b0fa6 0x10c421a80730b7a 0x18d22dec1bf085a)) (q (w 0x1ebe3fd83470696 0x7bc14d824f0eb5 0x162419c844f03ea 0xfec0b881770c02) (w 0x1234241852b0a8a 0xc1c22185370a72 0x179c232856b039a 0xd1c3328415086a))) (q (q (w 0x197c3328359085a 0x10b421883470cc2 0x1fee0fe858a8fa7 0x1fec227831103bd) (w 0x12342428543096a 0x5dc1fd852b0a5e 0x200c23d431188ca 0x10d42f480ad00d2)) (q (w 0x1d82411c42d0ce6 0x187441188258f76 0x105418886030b5e 0x10c4336866f06b2) (w 0x17a421686730cb2 0x1cb43d787d3086a 0x208e03981bf0b7a 0x1dc14e80390e11)))) (q (q (q (w 0x2b40f982f300f6 0x180c4118171104a 0x19641ac84150622 0x19bc2f4866d0ce6) (w 0x1ebc3e9861d0b5e 0x10d403985bd0e5a 0x1ce0df842d0862 0x110a0dfc1f50dad)) (q (w 0x78a188c2f71006 0x122c25d45bd82ee 0xee41e084508917 0x161c1b0833903fa) (w 0x93c128864d0cae 0x12ee1a48465053a 0x7f436bc415089d 0x12ec40585850672))) (q (q (w 0x11943ec8091002e 0x12ee1fa834b00e6 0x11343e9c1fd0b11 0xd841dc84150782) (w 0x1cac39686190862 0x1cc23284bb0dca 0x113a25dc3f5068e 0x208e232833903fa)) (q (w 0xd1c39684150b12 0x20a6258848d0a86 0x1614415c4151045 0x12ec41482711016) (w 0x2e41a58073006a 0x12ee258848d0a86 0x20a62c286a30b0d 0x20ac32286a30cad))))))) (q (q (q (q (q (q (w 0xd241a587d91052 0x20b60e6856a9057 0x2b403481b11056 0x5dc05c83470976) (w 0x129c258848d0a86 0x197a25dc4b30906 0x2052415c7130daa 0x171c0e688158082)) (q (w 0xff4155832704e2 0xd2c1a380730c62 0x20542e346318692 0x1c3a40ac34b068e) (w 0x2ca387c2710086 0x1c3c4058815082a 0x2e403984650c62 0x12c4246853702ee))) (q (q (w 0xc425a84850a5e 0x12ec218882b0fb2 0x41c2598483093a 0x171a318c3470696) (w 0x24400b80410086 0x1f6401880b90c62 0x127425d84311056 0xd2c08384b30906)) (q (w 0x9c41dc4631868e 0x19dc31e813906c2 0x50c0a680df024a 0x10c441587d90c62) (w 0x2e41a5834700e6 0x12740ec83f5020e 0x12ec01884b30906 0xfec1ab83b88c63)))) (q (q (q (w 0x9c4092876d0272 0x18cc0a1814d01be 0xd2c03986e50e4a 0x76408380b90692) (w 0x12cc241849d02ee 0xc425a84850a5e 0x73405944bb8976 0x12ee31884ba8167)) (q (w 0x1c3c40581fd0b09 0x2e41a580730062 0x208400b46318fb2 0x1ec03b881585e2) (w 0x2e43ec8631015a 0x18c43e9872c8c63 0x7f42c34631868e 0x77404286310cae))) (q (q (w 0xd240bb84bb0b7a 0xe341b044bb820e 0xd1414583b9052e 0x25c193832505a2) (w 0x185c31985ff04e2 0xd2c03986e50c9a 0x47c02446318692 0x1dc056870f0bfa)) (q (w 0xd2c0398007001a 0x2e41fa84bb0c62 0x2cc2b347d38fb2 0x126c24685371043) (w 0x10542e380df029a 0x5c405863d0082 0x119405680310e1e 0x10c4083834b00e6))))) (q (q (q (q (w 0x2e41fa84bb0c62 0x2052417c7d30fb2 0x18c43e9882f00f6 0x1f6405c83f50976) (w 0x9c402187d48fa7 0xd404885fd002e 0x1cc3ec87d3012e 0xfd425d86310696)) (q (w 0x10c3dd47d38172 0x20be1a3875b102b 0x6cc418c0690159 0x123424d84a51056) (w 0x15ac0e680b30a6e 0x47c2e580df105e 0x1ebc32f8601082a 0x18c421887d30e5a))) (q (q (w 0xd1c03984650976 0xfd408380b90696 0x1b9421a85e68977 0x1f5602387d48fa7) (w 0xd40488125002e 0xee409c87d1012e 0x178c417c36104e2 0x2e421a84310bda)) (q (w 0x20d602382989067 0x18c40ec8035024a 0x10cc1b083b90272 0x9c432680b90bca) (w 0xfd43ec88330c66 0x12ec3e983490696 0x49241bc073068e 0xb2400680750e86)))) (q (q (q (w 0x20dc193832505a2 0x10cc1b083b90272 0x18c42f2827103b2 0x1f64419864d0c66) (w 0x1cc1fa84bb0fa6 0x2e41a4834b068e 0xa64021871c8977 0x1cc1388327058a)) (q (w 0x20de02182989067 0x20cc01a80910df2 0x1cc319865504e2 0x20e61a484bb0696) (w 0x10b43218683105d 0xd2c03987d91072 0x12ec3f783750172 0x10b4332482f8692))) (q (q (w 0x12ec41788398dca 0xd841df44bb868e 0x190c34185bb04e2 0x20ee06f8382905f) (w 0x12340af85090b92 0xa742a1823d0052 0x1be40fe804308a2 0x25419487570b0e)) (q (w 0xc9c19080970122 0xef41ab840b0782 0x195c3198271077e 0x20e43ec882f085a) (w 0x11943f784cb06ea 0xd241a5834700e6 0xca4225440b8976 0x24424683250a86)))))) (q (q (q (q (q (w 0x10c1fd871d0a56 0x1db42f2829d02ee 0xf041ba8433071a 0xefc1de835706c2) (w 0x195c319863104e2 0x1cc232864d0b52 0xfd425d83490696 0xd82284c7d90816)) (q (w 0x1f7a318c0bd06da 0x151424185390166 0xb0419183290896 0xeec1e0834708ca) (w 0xd2c20a84350fb6 0x18c41df82711016 0xfd43ec85090862 0x1db620580730976))) (q (q (w 0x1612390c7210a85 0x37c390844b0672 0x1db400b80410b8e 0x9dc1dd83c108ca) (w 0x18f42d284350fb6 0x9c4405834b082a 0x14242188631077e 0x1cc25d83f50fb2)) (q (w 0x16943e780ad0816 0xefc13b834b04e2 0x102c1fa84310c62 0x1f6428480730976) (w 0x77c35d85428e43 0x5dc0fe88230d77 0x21404b85fd0b0a 0x1f6c40584150e42)))) (q (q (q (w 0x10c431883bf04e2 0x1cc3ec8509086a 0x102c1fa84bb0696 0x151419c844a8a13) (w 0x2cc29c84830b12 0xeec20a83c10ad6 0x16ac3e9843106c2 0x1b94395872d0c32)) (q (w 0x12ec20583f50a12 0x102e0398465068e 0x1f9a25dc4870955 0x1fac301450982e2) (w 0xf040fa81fd0776 0x1cc232844b089e 0x19d420a861d0c62 0x19b406f842d0ce6))) (q (q (w 0x102c21a85e90862 0x5dc0f986028c33 0x6bc083872182e2 0x123424d84a5029a) (w 0x1e342c586190a86 0x2b4391880301be 0x10d42f487af051a 0x10b433984310cda)) (q (w 0xa7230cc40b0dca 0x1dc3e7871b04ea 0x16bc30e82f300f6 0xdc1df472d851a) (w 0x1aec227476d806a 0x5dc3c6858b03fa 0x187423287610c06 0x1aee04286750b5e))))) (q (q (q (q (w 0x1cc39686190f76 0x10b43398675082a 0x1ebc20584350bd2 0x186435d80430dca) (w 0x17a433984150e5a 0x1b943d78435085a 0x1866205867500e6 0x11942208379035d)) (q (w 0x1c7c218866d1006 0xaac19082710c6e 0x113c1fe83fb0652 0x14dc2a184a70a5e) (w 0x12d42468483090a 0x5dc0ef84b10966 0x102c33a807308ca 0x41c0f046bb8c32))) (q (q (w 0x1734246815f0962 0x1cc422180df0a6e 0x6ac23280710602 0xa7401488030ada) (w 0x19b431b82710086 0x10b4215871f0c92 0x102c03986bb0ce6 0x9c441b46bb8c32)) (q (w 0x10d438f86370fbf 0x1fae30c840b00e6 0xa62405c2710539 0x1c7c31b882384e2) (w 0x20be205861900e6 0x20f621684150ce5 0x1c7c31b8043105d 0x1fac2f486bb107a)))) (q (q (q (w 0x180c2c5870903fa 0x19d404b8091012a 0x1aee04286190816 0xd123e8c2710fa1) (w 0xee415c87eb8516 0x10b43188327064a 0x187430c86bb0862 0xd12417c40b00e6)) (q (w 0xbd401182530466 0x151424185390622 0x119419483190896 0x1f3c33a883d0862) (w 0x1f4421a85e90b5e 0x9bc205861d0d76 0x8e30c8073105e 0x19cc21a87210bd1))) (q (q (w 0x1f341fe4253885a 0x173406f8253035e 0xaac16087090082 0xf041db80230646) (w 0x10c43368675107a 0x17a4401842d0ce6 0x1cc30c86bb086a 0xfb2011c82f0816)) (q (w 0x1a7c2e6867102a2 0x127c220814d072a 0x12a424684850a6e 0xc460838465094a) (w 0xe5434f82130f69 0x126c24685370882 0x47c0f785cd029a 0x6bc0b881770c06))))))))) (q (q (q (q (q (q (q (q (w 0x19d441e84650622 0x10d42f488030ce6 0x8c1dd81070d76 0x1874216863100e6) (w 0x19c2188c4310816 0x5441f787218546 0xc4406f85cd0f6b 0x10d42f480230776)) (q (w 0x10c421686310cda 0x186435d87d10c6e 0x8e20580730c3a 0xc460188033077d) (w 0x10c421686310046 0x8e205861d00e6 0xee43e6c38d052d 0xaf419283450516))) (q (q (w 0x18640398271064e 0x1c7c31b80430e3a 0x20be01186bb0816 0x20bc31887eb0771) (w 0xc9c19282c5057a 0x18dc02182710e3a 0x187403980230e3e 0x8e35d86190816)) (q (w 0x1c7c16488330c6d 0x187405682f100ba 0xc9416880230816 0x1fae30c86bb064e) (w 0x9c43e7871f0c6d 0x8c05687eb04ee 0x18742d786190d76 0x18ca011c0730816)))) (q (q (q (w 0x9c4039c6370692 0x1902205c71f0dca 0xeec1e686198552 0xfbc30c46bb8696) (w 0x1f723f5c34b02a2 0x1fac02447dd872e 0x116c20980b28fd7 0x20ce1098567105f)) (q (w 0x73432083970889 0x20cc2b383ef060e 0x53424d848d0a6e 0x1fac02085c701be) (w 0x2b435d8107076e 0xd2c2d2863d0f9e 0x88c318802308ca 0x10d43ed82770862))) (q (q (w 0x1aee205842d04e2 0x5c40bb87530c05 0x20ce1e683ba8fd7 0x20fe2e680df04c1) (w 0x1ed2420c3cd0e41 0x10c4336883f076e 0x102c21a87db0c6e 0x1ed442083ba8f6b)) (q (w 0x1e5431880230fd6 0x2b42188637085a 0x9dc2d787cf1006 0x10d413887db0446) (w 0x20fa13bc6bb0816 0x11c40186bb8fd6 0x19b4339872d015a 0x10b421a80230bd2))))) (q (q (q (q (w 0x9dc3d7840b0862 0x5dc3a986008e5b 0x1c4c06f826102e2 0x1f3c2b580ad039a) (w 0x1f4c41c85ab0cbe 0xa3413a872d068e 0x88c01182770f5e 0x20fa13bc40b0862)) (q (w 0x10c433680411006 0x5dc01b80910e12 0x17a413b80970c06 0x102c2168673086a) (w 0x1ed620984588e5b 0x119429b88410886 0x41c0af47eb8046 0x12c40d781e301aa))) (q (q (w 0xa40ae44b1894a 0xbdc22f82f50426 0x12c424687eb1082 0x19b40428023107e) (w 0xc7418f87cf0862 0x24438482710c6e 0x25c3018177006e 0x200c216867304ee)) (q (w 0x17a411185af0e5a 0xd0a396c40b086a 0x6a43f5c45f05b2 0x84c10a8745076e) (w 0x16f23a2c15d02be 0x56c24181070966 0x3cc0d78165094e 0x10c4011874501aa)))) (q (q (q (w 0x17a433585af010a 0x102c2168673086a 0x1c05487af04da 0xdc04e805500be) (w 0x20fc13b81d90e5a 0x10c433684350bd2 0x47c0ad40558816 0x102c11188248e8b)) (q (w 0x2a439687af0b5e 0x5dc02a472d84ee 0x10d42f4872d0c06 0x156205842d0ce6) (w 0x12c40d780df0b99 0x116a258c4a502ee 0x200c02a472d8fd6 0x15620584350bd2))) (q (q (w 0x1804130c17704c1 0x104c0fa845c8fd7 0x14dc25980b303be 0x1294253848d0906) (w 0xedc22f482588ca 0x171c0ae815f0426 0x20940d780d501be 0x25c2fe81770ace)) (q (w 0x1f6c3ca863d063a 0x10c421a80230f5e 0xd2c042840b085a 0x209613b80a900aa) (w 0x57436cc1690db1 0xd1c06a80df0b96 0x1b661a386d8907f 0x5dc2de8765035d)))))) (q (q (q (q (q (w 0x1d140ad8601020e 0x1faa36cc3470db2 0x1b642e587bb0eb6 0xd1c218865f107e) (w 0x1f4c41c80850152 0x1541a3840b04ee 0x116213bc82504e2 0x20b43e946d9879a)) (q (w 0x1f6c0e685668ecb 0xd2c13b876504e2 0x102c21a8055068e 0x1a8c01e870e80ab) (w 0xf34154857284ef 0x7342b286310772 0x1f5a205c42d0862 0x200a2b2c0910152))) (q (q (w 0x102e02a80230816 0xd24387c1cd0ad1 0x1592205c40b1006 0x16742f18277012a) (w 0x3c22b2c5e10bca 0x2b40e2804701f2 0x85c003805d00c6 0xc9419f84570592)) (q (w 0x10d4219842f064e 0x3c4054829881e3 0x1c7c1dc86370faf 0x10bc219843506c2) (w 0x18742d7866b0bd2 0xee23f5c0550046 0x185c31983610fae 0x10cc21a864d0b52)))) (q (q (q (w 0xd2426583f50aca 0x15401187eb0696 0xffa205c40b038e 0x10cc1b0456582ee) (w 0xd1c3b247d7885e 0x102e20586e51026 0x1fae05e822706c1 0xa6405480470d75)) (q (w 0x102c2f4866d0ce6 0x10c421684350f5e 0x1aee01180550dca 0xc1c41586ab0889) (w 0x198c1cb856b0532 0x1aec1a387d30cbe 0xefc1dc8107079a 0x10c4216828d0fd6))) (q (q (w 0x1194372872b0f5e 0x102e20580550046 0x9dc31880b9077d 0xc9c1128431085a) (w 0x1aae3e6863084ef 0x1541938225077e 0x89435546bb8816 0x1aae2058055064e)) (q (w 0xf4c22b81ef0249 0x18c35d86ab0772 0x9dc38e8013058a 0x10c0238327064a) (w 0x15401180a9007a 0xcfc39f42778816 0xa62355c3210817 0xc9a13bc05504ee))))) (q (q (q (q (w 0x92e177824b0e4e 0x210235dc6190c6d 0xf3413b86bb0696 0x10c431880230772) (w 0x2b202ac055085a 0x184a38ec31b05e2 0x15439fc61d0696 0x1c7c039405584ee)) (q (w 0x15613b805500e7 0x9de04c82c1064d 0x9c37c83490e11 0x91414b47cd85e6) (w 0x33421286f08fd7 0x209616b84249027 0x1fa2415c20503e1 0x67c22e482d81be))) (q (q (w 0x2106172852c907f 0x1ed61fc83c10f69 0x632421c8130251 0x1fcc0f88845840e) (w 0x2126209845c908f 0x264191484b8652 0x7c419f8842909b 0x914205484f8646)) (q (w 0x91614e83210442 0x12dc428c5290a31 0x4442de83b110a7 0x116242ac6730c06) (w 0x56a42bc45f034e 0x56a42cc139027a 0x117c42dc1350276 0x3e40ad485d90b2)))) (q (q (q (w 0x3e401280f290bf 0x16aa430c15b02be 0x57a2d5c5af068e 0x143a431c7b3006a) (w 0x12ee1c181af0976 0x37c432c8630b99 0x92c11d486781aa 0x8842d7866b0497)) (q (w 0x169431d824a90d3 0xcfc1a088690696 0x8c14c87af0642 0x1092125c2ef0442) (w 0xa2422f8459034e 0x18ec18e82350b4b 0x15401187af04f6 0x169231dc037085a))) (q (q (w 0x1cac13e8235050e 0x169621680550046 0x4441c1881d0b79 0x16642cf835901be) (w 0x16742d885bb0f3a 0x93c3ad80170b6a 0x1541a3834b0c76 0x8f42168431086a)) (q (w 0xdc2d28091010a 0xbcc05682210496 0xa442a88648e57 0x19b4339870906b2) (w 0x1cac04b866f0bd2 0x97c01b85a50122 0xbcc05680850496 0x10c421a80550442))))))) (q (q (q (q (q (q (w 0x82c22e424b885a 0x39422180d30826 0x1234431885d0a6e 0x215425882f70b9a) (w 0x1f3c1ac880305ea 0x19b433986030e12 0x11942d7866f0bd2 0x10b4218843500aa)) (q (w 0x24404b80850496 0x77a258c0230e66 0x214c0f0472b82ee 0xd2c14d863a903b) (w 0x169418e831f0962 0x12c612f824b006e 0x1a8c2d2c3470fa5 0x10d42ce87db0bd2))) (q (q (w 0x92c14d87ae8c77 0x3dc00d810a8fa7 0xec41c1819900ce 0x143c04180b3088a) (w 0x121c24885370a2a 0x129c255848d0906 0x73406f81b3094a 0x159c2e38359060e)) (q (w 0x168c30886390c7a 0x1a8c41487950c7e 0x154232834b0fa6 0x1a412f842d05b6) (w 0x5c01c88610c76 0x12c4056807b00ee 0x7ca00dc4350862 0x44422d8603108a)))) (q (q (q (w 0x14541d583b10782 0x11ec25384130906 0x200c2e683590362 0x19bc336867304a6) (w 0x5c01c88610036 0x10c421a80550046 0x1dc034825f085a 0x12c431d80ad00f6)) (q (w 0x19e2a385148037 0x44440f83b1094e 0xd643ba859f01be 0x16ec3ce855b03e6) (w 0x2e405d85b50b62 0x1ec31d801b001e 0x12c4056806900ee 0x10b4218805504be))) (q (q (w 0x2b417883268037 0x1c241a5877681ef 0xe6408680be8333 0x11142de84950832) (w 0x14dc25984750166 0x90424684830992 0x6bc25d84a5094e 0x159c0e6802b01aa)) (q (w 0xb6c23282f505ee 0x18e430885a30032 0x10c41a5863d06b2 0x208200cc177053a) (w 0x77c0fa845d0826 0x12342428537096a 0x1c741ff852b0a5e 0xd640bb80190556))))) (q (q (q (q (w 0xd2c31f863d0bfa 0x10c402a802308ca 0x10b43ca84350fb6 0x66403d8097010a) (w 0x1ebc07b80950122 0x66125801b053a 0xf04015c41308b5 0x77c1d583fb03ea)) (q (w 0x120c25985150a5a 0x6bc25d84a70522 0x180c1ac817710ce 0x19bc33688030c6e) (w 0x3dc04280970032 0xa743d787db0f2a 0x10d402a80230036 0x66125842d0862))) (q (q (w 0x64111829d0e7d 0xa6403940198496 0x1e940e2401b8032 0xe5434f81710ce2) (w 0x142c25b837d03c6 0x145428c8483090e 0xd6442a83b10bd2 0x19b400d825f07ea)) (q (w 0x218c2e68111010a 0x25c3ab80550cde 0x3de00c86e5015a 0x1174208819d0311) (w 0x3dc339842f083a 0xd7c11d8097063e 0xa41288249015a 0x154011823d0f9a)))) (q (q (q (w 0x126400b866b04d6 0x1b9403982730b5e 0x3de00d82230032 0xb72120c1d5042d) (w 0x3dc14d424b82ee 0x3de1a4801900e6 0x1e9c06a87b30b99 0x10142b683010e62)) (q (w 0x9cc02a8465086e 0x200c20980690632 0x16bc056853b0bd2 0x3dc18e80730446) (w 0xd2400c86e50036 0x10ac125867284a7 0x14ec2f4880304a6 0x16bc07b831d015a))) (q (q (w 0x1cc372801b0446 0x104c00c87570692 0x94e3e6829a8497 0x2b4139829180b6) (w 0x1b9400d80f7063a 0x104220ec01900e6 0xa6a23ac42b06be 0x11d421b847b848e)) (q (w 0xc6402a824b083a 0x14ec011866b0816 0x16bc07b831d015a 0x1cc372801b0446) (w 0x7ba125c3490032 0x9cc22b82918522 0xc74056802300e6 0x64372801b01ee)))))) (q (q (q (q (q (w 0x81422d441d8496 0x107412580230923 0x16c0cf818c883b 0x107422a81ef080a) (w 0xc74056853b0496 0x8c1a485af01ee 0x88c00c80730dca 0x9cc14840f78036)) (q (w 0x1b9400d8097015a 0x8c102801900e6 0x5dc3d987908497 0xa4640f81b101aa) (w 0x1b94039827304a5 0x20ba129c0190036 0x14dc23283af0782 0x120c28a84a5091a))) (q (q (w 0x11ec430441d894e 0x107408381110b92 0x8c12984990816 0x154328864904be) (w 0x179412587570c9a 0x1cc2d485690a76 0x3dc00d82230dca 0x1b9c2e442538032)) (q (w 0x84c106812b02b6 0x12a4242849f04a6 0x15432880230522 0x1794034824b0eae) (w 0x9cc2d485690a76 0x6c11186e500e6 0x17940e680f70032 0x1cc2d485690a76)))) (q (q (q (w 0x3dc00d82230dca 0xf0422f42538032 0x12cc0f083af03ea 0x205c43142918a2a) (w 0x107632881110b92 0x218c42e80e50e91 0x126606a814488f7 0x132c2f283f50d69)) (q (w 0x8442b484990166 0x2b404885a908ca 0x104c0d3847b0b92 0x14641d783c108b2) (w 0x7d40f084b7090e 0x120c29c849d0c92 0x24400b841d0522 0x1cc11182730b52))) (q (q (w 0x2b404286e5063a 0x1944125875704a6 0x97c02a801901ee 0x71223dc0230036) (w 0x110c2f281c7102e 0x5c42b483070166 0x146424384b703c6 0x11741e08413075e)) (q (w 0x120c29c847b08be 0xc7400b841d0522 0x94c05680850122 0x19442d4824b0eae) (w 0x97c13980f70c92 0x1b94039801b0446 0x15401184650032 0x14bc29e85168033))))) (q (q (q (q (w 0xf041fc83ab0037 0xc8c22f825f0556 0x6c1d840f7864a 0x122c0ee401b87f2) (w 0x2cc0bb87e48497 0xd6432784330bca 0x195424781110036 0x97c15582c500c6)) (q (w 0x1c9423283250646 0x15432886490e3e 0x16a402180170122 0x185c00c8073007a) (w 0xe6c1f5401b8dca 0x1e7c1cf87e084a7 0x84c106820b0e92 0x102c22b86490046))) (q (q (w 0x193401181f50036 0xe4a00dc6e50c2e 0x10ac123839b06c6 0x1ef406a80df0c9e) (w 0x14dc154848d0ca6 0x1c9423280b3039a 0x24402a86510e3e 0xf42d48043002e)) (q (w 0x102c00c80730c92 0x8c37286170c9a 0x3c414a825c8167 0x71c1ca865307d6) (w 0x14dc221843f0d62 0xd6408887ad091a 0x10cc3d5864f0eae 0xc2c05984cb0bca)))) (q (q (q (w 0x8c232833f0816 0x50c32680550ca2 0x5c048871f0e4a 0x185c01e85a90086) (w 0xc1c00c80730dca 0x1e3c32740b38c92 0x33407b83dd06b2 0x109432a823b0616)) (q (w 0x117414a82c5057a 0x2cc192832308be 0x193402a86510036 0x10c00b80910e22) (w 0x185c00c803d0b52 0x6e03986e50046 0xe6c059c0d50725 0x123c11d83dd0fd2))) (q (q (w 0x116403182bd027e 0x1c9402a832308ba 0x244388871f0032 0x3c603986e50046) (w 0x102c185878f0fc1 0x194401180f1067e 0x1b9401e8043002e 0x1fbc209801900e6)) (q (w 0x10ac1b186490036 0x16a430b80550c9a 0x193c21985e5039a 0x91c205832481e3) (w 0x8c32780f1052a 0x10c00b80910c9a 0x64039803d0b52 0x34a078c6e50c2e)))))))) (q (q (q (q (w 0xf5c10a816d0352 0x194c1f583f108ae 0x6c20982590552 0xc94326840b00ae) (w 0x24419380630046 0x16a402180170dca 0x192430b8073007a 0x15e03982970032)) (q (w 0x52407bc2e50a29 0x20ac2ff41a98762 0x1c9401181070222 0x24402a86510e3e) (w 0xf42d48043002e 0x1b9430b801900e6 0x121425481ae84bb 0x1b5428484748523))) (q (q (w 0x132c16281cd01be 0x1c9437283590caa 0x193402a86510e3e 0xf42d48043002e) (w 0x104c30b801900e6 0x6a412e80f10036 0x194402b825f04ba 0x6438f872500aa)) (q (w 0x1d6c415401b8ad2 0x8c3368607068e 0x8a02bc0070862 0x1b8c02b40f19056) (w 0x1d84415425d8036 0x4c00a825d0bba 0x6c21a8023000e 0x1f6c01e87c884bb)))) (q (q (q (w 0x211a172c5e10b3a 0x180a20ec42d086a 0xf420e85fd0696 0x1540118017005e) (w 0x25c0f9447b8032 0x2ec2d5859f090f 0x1c6c1a38714891f 0x12963d7828d0086)) (q (w 0x11ec1a580430bf9 0x123c00c85fb0c06 0x11ec04b841c88f7 0x6402a8023094a) (w 0xf041d5441d891e 0xc9c305825f07d6 0x18041ca83970582 0x37c1a3835906fe))) (q (q (w 0x3c42ee86030c1a 0x145402b842d086a 0x1214286849d0906 0x50c20e825d093e) (w 0xd1c30140578036 0x976048808f0c02 0x6c088841d00ae 0x98223dc1070286)) (q (w 0x3c42b88609039a 0xf402180170122 0xd2c06f86610c7e 0x17c43438691068e) (w 0x11ec33786270b6a 0x10d400c8055020e 0x98600d842d0862 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(12,1163359),(13,14362075222),(17,2064479),(21,139104060145781),(42,1925215),(43,51385029412733835169710127),(51,3416427),(57,14362984543),(89,1044962122311188519),(120,102815746965599),(123,2973999),(133,17780452848007417922643620327522975750),(137,73450877460084015860809823),(194,1094478076094898346),(204,927821796849270879),(212,481939041164845098),(223,102814672461867),(288,103366375375017),(290,626466576730762746629197480078),(293,1950091627960090666),(294,127008023109774),(297,132506990731465),(302,85222016933946),(304,52232574066731),(315,986406529451647123),(328,1896046233139953702),(366,35063091947850996377903154),(370,819735406127603766),(371,1860050425496748082),(386,3416435),(392,129207784038539),(425,1860085060180271202),(451,113809588076679),(517,9335079443522806939842),(526,7932883671498556694586),(569,14351864145614343323654),(570,604188190048910325545988145314),(571,1053920934329311278),(572,70730093475227646187651118),(576,15089887040847405711394),(579,120409074057386),(580,3498295),(581,3547451),(584,139104597409979),(588,166037463359530),(592,20335034462),(593,3547439),(594,119856566493279),(604,2842939),(613,7651115062),(614,1135024761694216278),(618,3481935),(619,3514703),(623,3383639),(629,3383643),(630,3416411),(639,3514721),(657,2580783),(659,3481969),(677,3137913),(678,3383667),(680,28186771550),(682,3498367),(690,13651108582383788974135),(722,119853277765686),(734,11585073224686030372890),(780,131955220553806),(792,133056343859394),(845,170977212579878),(846,113813010866315),(847,126451421356128),(848,15435874393),(850,16107044953),(851,3449209),(852,3088753),(853,76472970792326687528386754),(854,3432801),(855,3088737),(856,13872528067961144795224),(857,27717009502),(859,138553297887436),(860,23690477662),(861,16107814990),(862,131956831207521),(863,3481959),(864,1914086473058533414),(865,25301090398),(866,4722888962555740143704),(867,1855553423006302264),(868,3088695),(869,1058466873409683663),(870,13893189703),(871,127008023109834),(872,113813010735243),(873,1058448728514674830),(874,1360143716006092842),(875,14020102025498757660732),(876,1139544862318485724),(877,1080983764853334109),(878,131956025860189),(879,28723642462),(880,131953878376506),(882,14631485535),(883,166033436925999),(884,8965991420966902775942),(885,1049464070858932391),(886,4722875449008146022456),(887,31132053730108164335329322),(888,139104596893867),(889,139104396075240),(890,1139543212648317130),(891,3121505),(892,963850593868234838),(893,819733752497750062),(894,38689463546783022402813974),(895,3449143),(896,2892123),(897,3416379),(898,981864992377716826),(899,1134987379708313724),(900,80273610948704),(901,837749804301860922),(902,1319609672038711362),(903,117653516001335),(904,1139531116141191322),(905,981863339888590894),(907,3481903),(908,28521652262),(909,657604169670852686),(912,16106913871),(913,78621524475950),(914,963848941714653230),(915,986394981894938758),(916,14765744323),(917,11585073225236054728730),(918,1139540462728216764),(919,3383607),(921,16980418780),(922,3449175),(923,3088727),(924,819735405792378934),(925,70375052795942),(926,29058523174),(928,3416445),(929,113811198787734),(930,1058448728581857422),(931,113811266068650),(932,963869287847886934),(933,1747451636638908482),(934,16980418748),(935,1135006073687965820),(936,102816686686381),(937,139100771729562),(938,120409073827982),(939,117660227199034),(940,78624410157102),(941,102814740168794),(942,1058448728581857446),(943,102816082477195),(945,132503769120943),(946,119853143507001),(947,12654889823513367691290),(948,12214870070),(949,2941271),(950,129207784136843),(951,1035945575462789254),(952,1085464278965002406),(953,1612350795918393382),(954,783706608773414958),(955,927821796849270862),(956,1053905541636317280),(957,15436095590),(958,842269899086741643),(959,1035923583082487942),(960,100617059377294),(961,16107184240),(962,1966209),(963,102816619602090),(964,132505715417264),(965,963865984279191598),(966,138553095618653),(967,1085494518286459078),(969,6443180119),(970,133054732320863),(971,127007485706375),(972,16174678121),(973,15201202581012480720952),(976,3449203),(977,12416630957),(980,3039547),(981,4746596413070557184484947577168015),(984,986373539807412320),(985,8633913992245169733770),(986,111834973357709642949214290),(987,1666400589322010674),(988,132503567728809),(989,118211392684167),(991,102816753819802),(992,117654254461014),(993,120410415939723),(994,118761685803158),(995,1695939),(997,8486484158686758821927),(999,968380583385424010),(1000,1058466323385409690),(1002,968387732895555719),(1003,1026945522630844578),(1004,16913227971),(1006,15200693639618293858360),(1007,129207314800775),(1008,131955757424726),(1009,113256207949902),(1011,1364621477110235174),(1012,34760565182895530648657958),(1013,118211393175753),(1014,1135037413930401964),(1015,7651246166),(1016,76171219020333934464827560),(1017,70729060331475776149078159),(1018,70729060331475776149078154),(1019,579412462235449547763995107415),(1020,16175136877),(1021,68725919686715),(1022,1135039609732268201),(1023,3186947),(1024,2028404384168011861222355525255174),(1025,6442917943),(1026,13872528067409711112248),(1027,1360145915297783846),(1028,12214599737),(1029,1058466322848465038),(1030,120960977617083),(1031,3039591),(1032,14020376746725965987948),(1033,9335142497765410840747),(1034,14430101639),(1035,113810661818503),(1036,8633904984496494887050),(1037,16175136943),(1038,1634839654044090394),(1039,1396146123604959254),(1041,129207314800782),(1042,1103514964915331252),(1043,963867638781190230),(1045,139100771664026),(1046,34760565381055563587575855),(1048,10335928343),(1049,1139543212648317098),(1050,13893189807),(1051,13893189767),(1052,119854418616410),(1053,13208332681418425950255),(1054,118205889552480),(1055,1139531664621740211),(1056,3039535),(1057,5132048863433459858923914018439306),(1060,139102986403957),(1061,139100838338653),(1062,990912328639144083),(1063,2821373699829847104216535520747397119611191434),(1064,3481963),(1067,139104060407989),(1068,130303873360014),(1069,103915594293390),(1071,788223404620963982),(1073,8633913992245169840270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c424f81cd0521 0x1a4436a80df02ee 0x10c421a85f10d0e 0x1a52148c055085a) (w 0xf041f5847b8552 0x14541d883af06b2 0x1274187848304b6 0x97c130842d0daa)) (q (w 0xa5417a8023067e 0x54191828704f6 0xc9c00c800d00aa 0x123e00d82c100ee) (w 0x14541d787f90d79 0x96c0a4849d0906 0x12c601186770816 0x123c26583590351))) (q (q (w 0x97c13084310962 0xa1c13d829505ea 0x3402a80150646 0xb0403b83270032) (w 0x200c416448f8036 0x17a433684b18ce6 0x10c421a8291091e 0xa46130801b085a)) (q (w 0xd1c41c87651059 0x197a247c42d0962 0x17a2258c66d068e 0xd1c33044b58b4a) (w 0x12c425a848f0cde 0x10c421a80550522 0xd1c41c42918036 0x120c25985bd0ce6)))) (q (q (q (w 0x12c425a86d5093a 0x10d414880850122 0x98400d842d0862 0x15c07886088523) (w 0x15e148825d00aa 0x204c078c2d908bd 0x33c09a86f10272 0x3400980570252)) (q (w 0x6c21680550046 0x3340c640578286 0x4b409480970fe6 0x10b421a80b90062) (w 0x5c021863e819f 0x4b633786270696 0x9761118225064d 0xa46336834b0c79))) (q (q (w 0x66600b87c70331 0x200c0e6834b0acd 0x123c4168290891f 0x4b40cc80430f2a) (w 0x10d4172842d0862 0x6425280cf083a 0x1f9a096c14300aa 0x123c14886d501be)) (q (w 0x6401e879502ee 0x156a0ccc42d0862 0x16c42dd882d039a 0x10740cc812d0b6a) (w 0x15c17284a5019e 0x6402a814304c2 0x6c2168431086a 0x13042a084d880af))))) (q (q (q (q (w 0xa9411482b5019f 0x14dc297880507fe 0x144c28b848d090a 0x17040bb834708ca) (w 0x84c1e081f10756 0xaa42eb878907d6 0xc1c17a884304b6 0xa5419f840b039a)) (q (w 0xc9c191855d04be 0x12c04882c106b2 0x17442e185cf0f9e 0x17642e987750baa) (w 0x10c02385990b8a 0x11e438987590df6 0x15c23b83470696 0x6c21a8431085a))) (q (q (w 0x6e00c80550046 0xb8423a84130885 0x12a40d781b302e2 0x127c24684850a6e) (w 0x1d5c08886d50936 0x10dc4018113058a 0x154337866b08ca 0x10c2d780170286)) (q (w 0x1cc01e83490c3a 0x37c0d583750dca 0xd4400c82db0e4a 0x97c0d4404b8036) (w 0x1b9404882ab064e 0x444217867306b2 0x12c2f487ab0eae 0xf402180170286)))) (q (q (q (w 0x19bc30e85af00e6 0xb6c39280550692 0x15e00d83510032 0x44e241849d0291) (w 0x17a43d586e70ead 0x10c00b81430096 0x18742d78073007a 0x1c9402a83490cde)) (q (w 0x6c1a8801905b6 0x6662a084d0825b 0x22411482670982 0x116c0fa858b03c2) (w 0xf041408413082e 0x14b41d883ad07f2 0x127424184b30a2a 0xd640888057025a))) (q (q (w 0x10bc3d586730eae 0xd34011804b0bd2 0x15433786690c36 0x5c1a887250286) (w 0xd2430e80430b5e 0xb6c00c8073007a 0x814427404b8036 0x15401187f700c6)) (q (w 0xd4439281430cd6 0x16bc00b80910856 0x1cc01e861d0086 0x19b416d86e50032) (w 0x15e00d83490096 0x102c1ca82470725 0x7d4170845d088a 0x7740d880d50826)))))) (q (q (q (q (q (w 0x1d5c0bb87e905ba 0x121429b84a900ae 0x119424d849f091a 0x19bc1a887250046) (w 0x15421583630ce6 0x18742d788030cd6 0xb6c372801900e6 0x12c33684330bd2)) (q (w 0x1c940a4801b0692 0x6c16d801906a2 0x15c3ab40238966 0x1c9402a866f0222) (w 0xd2416d801906a2 0x44c011404b8036 0xb6c1a887250096 0x1dd200cc0190036))) (q (q (w 0xc9a00dc043008e 0x2e43fa402384e2 0x81422e404b83e6 0x15e12c810480ab) (w 0xc9a039c0d50365 0x14f42864113857e 0x6a604880ac825b 0xfac1f781010741)) (q (w 0xa06143832284c3 0xa4620a83010885 0x57a15fc7b50755 0x21441d742dd8242) (w 0xb96023829c85c3 0x8a400187ff0981 0x11540d384288697 0x306060801686a3)))) (q (q (q (w 0x116220ec70d017d 0xb3c190442985ae 0x11d634d81b488cb 0x15c12a447781be) (w 0xd7e1b6835e80af 0xc9a23cc271052d 0x152c22142818502 0x121620a848388ce)) (q (w 0x153a246c6b906a9 0x119c189848f89da 0x126e1a3846d065e 0xd86216843106c1) (w 0xc8c190803704f5 0x67c2048424894b 0xf7e14583de8813 0x10fa254c09703dd))) (q (q (w 0xfb2258c3950826 0x14a427844b382da 0x12d61d883130a32 0x12ee0cf81a703d9) (w 0x57a260c32f062d 0xdc36844d190be 0xc54380835489b3 0xfe428085308a13)) (q (w 0xf441dc450b89e6 0x6c424484e68a1b 0x138c35683548913 0x131e263822889c7) (w 0x1dfa287c3290919 0x1554273451381f2 0x13e41aa451588ce 0x119a28cc5450a8e))))) (q (q (q (q (w 0xce424645298a9e 0x14b6198857c8a57 0x153a297c32f0919 0x14c623385450a8e) (w 0xf405645398896 0x14f615485d68a77 0x155a273c50109cd 0x119c0f185458916)) (q (w 0x12be25f84ae8a8f 0x12fe23381b10aae 0x1c9a2a5c071039a 0x77a2a7c5c50b32) (w 0x1ee410b455583fa 0x85a2b4c16d0ab7 0x20dc12a459982da 0xe5c1be4255852e))) (q (q (w 0x13ec39a82ea8b3b 0x131626282288b3f 0x8a22a9c55308cd 0x140427940cf819e) (w 0x168e04d832689e7 0x77e0ef854508cd 0x123e233848f0629 0xfb22a2c103042d)) (q (w 0x4d409245a5872a 0x89c31845a983ca 0xd7e05e835e8b57 0x3ba0c7c0bb031d) (w 0x89416340ef816e 0x10961b98424858f 0xd8a213c373084d 0x2ec0c64363817a)))) (q (q (q (w 0xb2e11282ca831b 0x49a092c0b90249 0x2e409541278172 0x4a605c81288257) (w 0xb2213cc22304f1 0x2dc07942c9844a 0x16be1b786ea81e7 0x62a211c3730845)) (q (w 0x2ec0c4418b8176 0x9f6111827c8313 0x9ea1eec37107b9 0xdc41f0427b8446) (w 0xf6e1b883da87c3 0x6a1d0c36f0741 0xdcc412401b807a 0x170605e87d68b7b))) (q (q (w 0xd42204c3730811 0x2f41b0435185b2 0x16a605d85a886c3 0x106a2e7c46f0d61) (w 0x86c134441b86d6 0x99e10d826684d3 0xad21e5c3690795 0x87415b42b5843a)) (q (w 0x90e10c8242856f 0xd721adc0b506b5 0x91c3c740b5816a 0x13061a384c086bb) (w 0x1f0a2fdc0b91031 0x88402b4607807a 0x2c6058810a80af 0x1422085c3470a5d))))))) (q (q (q (q (q (q (w 0x4c3d54509868e 0x11f623e80028a5f 0x2fa001c47f0005 0x125c05f447f892a) (w 0x8a62618228817f 0x124a233c55708cd 0x150426444938a02 0x8a628f8228892b)) (q (w 0x11f224bc4f509b9 0x13d4262447d89ea 0xe25e80028987 0x5a05bc0b7002d) (w 0x2f400b40c5818a 0x2e605c8016817b 0x5a05dc0bb002d 0x16c400b40c38186))) (q (q (w 0x13162dd8016897b 0x5a264c5b9002d 0x16d400b44dd8af6 0x2600480d2802f) (w 0x34a007c00f01a5 0x168406940138026 0xd6e10f835a81a7 0xd6a05ac21f0169)) (q (w 0xd9405a435b86ca 0x13d6113835e816b 0x16ba1b1c36d06c5 0x89c2e0450181fa) (w 0x102616984088a3f 0xd821a8c37306a1 0x89c05e4361844e 0x34e30f80d2817b)))) (q (q (q (w 0x131225ec6230979 0x18ac26444c58c5a 0x13762c184dc8993 0x42a00bc627002d) (w 0x11c297410b88da 0x15063b5837c8a5f 0xfc22abc2fb0985 0x1fb409e80c70742)) (q (w 0x155604585548af7 0x160e00780090175 0x10722d0c4ed0a51 0xd409443998732) (w 0x34030804a883b 0x110c39b82ea8b5f 0x16d613582548b63 0xa6c14b803304f9))) (q (q (w 0xfc409e87ec8b73 0x4fc1ee45bb87d6 0xc409445c188ba 0x4c00487748c23) (w 0x734241461f801e 0x276003809c8c47 0x117a258c4b107d5 0xa2422f4627840a)) (q (w 0x21415583228c57 0x16c603885b08c5b 0xc4c1fc83a50895 0x1dbc14d43a58e82) (w 0x18c613e8033000a 0xf8231cc2d308b9 0xee41df863b8272 0x193603882ea8c7f))))) (q (q (q (q (w 0x16c2343c021016d 0xc141fc45b1839a 0x1a8e42884e48d37 0xc7c26c88370ee9) (w 0xc2678242863f 0x17062e08458899f 0x117a31fc2710c7d 0x69c21246ad834e)) (q (w 0x142e28583128d63 0x1ac622c86b108bd 0xada30fc5d10c3d 0xb5421440cf819e) (w 0x112a214c6b1056f 0xf0c22546b58e82 0x113c09883ca8d73 0xe543fc41318896))) (q (q (w 0x1b4612c83ea8797 0x10fc22281970835 0x1b8e144827a832f 0x1b9622c82d30d61) (w 0xfec1fc80530569 0xf3c13783b880a7 0x113e28c844e8dd7 0x4c6261851d0261)) (q (w 0xd5228cc19f0849 0xce41aa451d8b3e 0x1bee12f82928b3f 0x7c4380c19d0319) (w 0x1bca389c1f30e1b 0x184164425b84b6 0xa842e64715864a 0x1c7e11f82e88e3b)))) (q (q (q (w 0xf822d7c0630b5d 0x1c961df83b90236 0x1c9e101811b03e1 0xc92358c3d50d61) (w 0xb24006806104f6 0xa2c31d4731894a 0xafa31dc3b9077e 0xc8c19282ab04be)) (q (w 0xf3e1e783b8857f 0x143238ac7150641 0x82422f450d84de 0x17c0c6473787a6) (w 0x109a39fc1ed03e2 0xabc38f41a7834e 0x1c7e09f845c884f 0x7c23abc3c108b5))) (q (q (w 0xa3c1be4759812e 0x1d861eb845a851f 0x1b323b2c203042d 0xba4189876b84be) (w 0x1c523c7c4df09d6 0x18fe31f863b046a 0x1b2a3c8c48d0b99 0x9ac38a4795859e)) (q (w 0xb402684ce8f3b 0xba41898315003a 0x4e4092404d85d6 0x1ad61e086b4899f) (w 0x1e7e3a5819904d1 0x19323d2c3d308b5 0x8d43ce464d85fe 0x18fe138863e8f3b)))))) (q (q (q (q (q (w 0xbac174801d0485 0x136157804c803b 0x4c622582850261 0x9d4121c69d077d) (w 0x96c15b830884eb 0xb543ca4309879a 0xf3e13683ce8f2b 0xc9418fc061063d)) (q (w 0xd523d3c2710d96 0xc1c2ae46af8d5e 0x7b23c8c5cd0f22 0xfdc0d847ab840a) (w 0x1e3e157878e8f5b 0xc5a3d7c3850de5 0xc9a3dac6df09e6 0xfaa3dec2c50132))) (q (q (w 0xadc11d47c38512 0x15ea12dc3cd04b6 0x6740c442b78512 0x15ee3e185ba8313) (w 0x12ca15bc2b704c1 0x61c0f947c3873a 0x137c275804c8f93 0x1e9a026c35509ee)) (q (w 0x1c742e387910652 0x1f3615e83228f4f 0x15f23e7c01b0535 0x1e442e685db0672) (w 0x173429685ca8afb 0x8d4358452d8f22 0x176e3d3852c8b97 0x153a358c0910035)))) (q (q (q (w 0xaac19186b10f2e 0x1c742e387910652 0x3e4077454f8a5a 0xe6c1c983f10fa7) (w 0x6c02182bd0476 0x17442e286b10646 0x14f414b826b0536 0x1e4419485cd0866)) (q (w 0xd8c38e85c70a5a 0xba200dc5db0b8a 0x172400d823d0a2a 0x10c43c5854f0862) (w 0xfac2eb401b8b9a 0x8f41be839507ca 0x1ac41d5829b0782 0x14a42a88067025a))) (q (q (w 0x1b2c12f85d506b2 0x1e4419483210646 0x174c296871d0b8e 0xafa1f2c5d90036) (w 0x14a40338305063e 0xf942ed85d506b2 0x14b42be87910652 0x6c2e9871d0b8e)) (q (w 0x8d41ee401b8bb2 0x1456216801a87cb 0x9ac388831f0641 0x14f6215801a84d7) (w 0x104402f81e70311 0x9243e741898646 0x8ec19282730eea 0x62415d82c5063e))))) (q (q (q (q (w 0x9ac2e885c5085e 0xca422e871d0b8e 0x1e9c2e2835f0f22 0x14f4296857d0036) (w 0x16fc311855c8313 0x6c0c48413085e 0x626124829a8037 0x173428a878b0035)) (q (w 0x92615782ea8037 0x1f72135c2af05d1 0x12e40f042bb8d66 0x12e63618444863f) (w 0x116a28ac41f08b9 0x1a6c270452d883e 0x1734238801a8a7b 0x153e09e845a8037))) (q (q (w 0x5ba227c339089d 0xc522aec0c9019a 0x17405b457d8116 0xa842f145bf804a) (w 0x171e15485e88b8b 0x17a22e8c1070291 0xa7c2f945d38542 0x1756183855e853f)) (q (w 0x178a2ebc11f03e5 0xa742e245db8536 0x1a6e09181f28c47 0x7ca358c097064d) (w 0x1ce2361c1f1033a 0x1b2e2f68013001e 0x54e01081530fa5 0x142238ec16902b1)))) (q (q (q (w 0x2436547758662 0xe261c481588d97 0x10fa3c5c11f03e1 0x3cc0af4791882a) (w 0xabc3b347a789a2 0x184190476784d6 0x117c2fb4321864a 0x1f4e09581588f9f)) (q (w 0xb3e16a82cf0645 0x10da3ebc0470535 0x7b23edc35f0822 0xa43eb47dd8302) (w 0x24c04787388fcb 0xeec14482788fcf 0x1f940af47e9877e 0xc323f9c0470f4e))) (q (q (w 0x1b2a185c30b0466 0x61c0f7430d8bda 0x1fd61c880f28d97 0xbce01382f300fd) (w 0x5623fbc0fd01e5 0x80418647f981ce 0x17c0f647ff8406 0x128c0a4480583e2)) (q (w 0x100c16984249027 0x20860b483ee9033 0xfe2412c40b0645 0x67c0c6480f901e) (w 0x20b60b183ee9053 0xeb407bc0f70289 0xe0c39e8510905f 0x50c15187228a23)))))))) (q (q (q (q (q (q (q (w 0x6a603b81a88e7b 0x2b241cc05b0175 0xa8c31b484389b2 0x57a423c671108b) (w 0xb92427c0b9016e 0x1eea172c2210446 0x2543d84853808e 0x215629181dc8f63)) (q (w 0x133e1df84cf0771 0x200242ec271077d 0xd0a06cc0e101b2 0x38622e845b0516) (w 0x6ba400c30507f9 0x5ac3b2485f82ee 0x21860fe85928ecb 0xf820d3c455034d))) (q (q (w 0x21540a64455827e 0x219615484c890ab 0x2b2288c23d0a21 0xc92433c09100ba) (w 0x168e2d182c905a2 0x21a6002800d00fd 0x19b2435c2d10591 0x96414d486d81be)) (q (w 0x18e441242598b76 0x18e612e8233067e 0x5ce0b981f903b9 0xeb20fcc0430f2d) (w 0x1984412c11106b2 0x21be1ac83fa8cc3 0x21c61dd8289077d 0x1cea250c4a10289)))) (q (q (q (w 0x21b42f4473b81be 0xeec22a81f090db 0x92c233445590e2 0x3c00484c48497) (w 0x58400448738d06 0x24385487582ca 0x56243bc605001e 0x3c00480b9016e)) (q (w 0xbc343487981a6 0x178a343c15b02b2 0xabc284429f853e 0x17f615085fc8a13) (w 0x1f3a43bc01310ed 0x1a1a3e7c3290666 0x4c43c487b900a 0x21ee43d81f090f3))) (q (q (w 0xb2e18d82d10595 0x21f622d82d90849 0x23c056487f88be 0xec02080c49103) (w 0x110e35784429107 0x7b2357c063064d 0x3ec0ac41a18342 0x21f439b488581fe)) (q (w 0x1cfa39bc20907a6 0xb44163487d8412 0xa04023827a858f 0x3c42124887864e) (w 0x2226378813901e3 0x19fa22cc71f08b1 0xa84322471f8552 0x223615086429117))))) (q (q (q (q (w 0x2b2447c3d71059 0x216c0f848918082 0x66c0d0485b822e 0x3c607884228343) (w 0x165a211c2a10c31 0x17f230cc32f0662 0x23c2fe48938126 0x22541508776912b)) (q (w 0x23c38448939126 0x156244ac6030126 0xc1c2b54897860e 0x180c19885809133) (w 0x22761e683ec9137 0x9ee193828104f5 0x6a2448c07b1121 0x224405c82c1110e))) (q (q (w 0x47c08e809704ba 0x227e4458674910f 0x228630982a10c39 0x1aee35d84230e41) (w 0x2b2390c18d03dd 0x229641c88a38092 0x1c8231ac2a10c69 0xce433347218f7e)) (q (w 0x92230cc6190b12 0xd642f744e389c6 0x22a614583dc914f 0x22ae22e845b023e) (w 0x1fa2456c2a10acd 0x47c1df48af823e 0x22ce21587da9163 0x1e3245ac2a10c65)))) (q (q (q (w 0x10ac1af478d8c32 0x1844028411023e 0x11721afc0150d96 0xb1a454c45b1152) (w 0x104421682c78636 0x7c012815c8637 0x574018812a916f 0x3fc07d80c7110a)) (q (w 0xf9e1cb83e681ff 0x1b6245cc205042d 0x1efa356c3cd0d5a 0x5b445c48bb883a) (w 0x22fe1e6845a917b 0xdf2460c263062d 0x4441d6480f901e 0x16c618085b09187))) (q (q (w 0x231623484710ce9 0x1b061ac86c10aa5 0x157a3dac08b0f69 0xbf43c948c78602) (w 0x1f063e086488f27 0x23260488095016d 0x18ca3e0c7930f81 0x85a465c56705fe)) (q (w 0x562466c161041a 0x572467c15d0062 0x213a080c10101fa 0x8c412c48d180ee) (w 0x8c413e829884b3 0x1df601d877c91a7 0x1c2405681d91125 0x220644080b705ca)))))) (q (q (q (q (q (w 0x220644080930159 0x2de05b82e50eed 0x7bc0f8811d1071 0xca4191878c9127) (w 0x235e08f84ba91ab 0x23660b6816b0619 0xd8a46dc4210475 0xdb428f4363844e)) (q (w 0xd861b683608a3f 0x69a2dfc2250b7d 0x18416541a785b2 0xf7e1b883de8597) (w 0x160a3fac0290fe9 0x11a436b45838026 0x9261a682488daf 0x1cda213c34f084d))) (q (q (w 0x11bc1f34737819a 0x14be00a852e87cf 0x33a252c7290949 0x86c3cf40cf843a) (w 0x18e611c86388f3f 0x1212362c46f0d89 0x8c42da448588d2 0x113e236844e8b6b)) (q (w 0xe62057c0af01b1 0x1ca439840d986ce 0x1361a3804c8733 0xee41dd803904f1) (w 0x160e06985828e63 0x9aa326c3490c99 0x61c1af426b869a 0xd7e1a68766830f)))) (q (q (q (w 0xf721a6c34d0f1d 0x10342d547678272 0x101428c438f871e 0xdc18e827c8a33) (w 0x181630288768f1f 0x142243bc3290645 0xdfa46ec3310116 0x1404e48df86b2)) (q (w 0x85a470c0ad013b 0xe2c3fb48e38f46 0x82c10b438b8052 0x239e43c88e583a6) (w 0x4aa2c2c2a10b09 0xedc01c88e98272 0x11c41a815b11d7 0x56446788e891db))) (q (q (w 0x23be0e9821691d3 0x8fc1c048f190f2 0x7540e9861e91e7 0xdbc1b883ec8c3f) (w 0x1dbe469876e91eb 0x1a1a47bc0390531 0x105422748f9806a 0xee401c812491f7)) (q (w 0x10c0c441258776 0x5f60be81c48313 0x23f603a8079109d 0xe1a47fc18f0389) (w 0x21c41f04901808a 0x4c42748718776 0x34c43a800f1207 0x71243ac16102ca))))) (q (q (q (q (w 0x1922482c0eb00f2 0x241e33986590492 0xec2266c4cd0ca9 0xf5c1f7490984c6) (w 0x574280829a9217 0x80c10088788a03 0x16602c81ee921b 0x1e1c20ec41d03dd)) (q (w 0x712487c201019a 0xf3431349118efe 0x9060b682409227 0xfe248ac3cd07dd) (w 0x3c43b04917855e 0x7fc05f476187ae 0x1a0c20a868483ff 0x1c1c20a88728d0b))) (q (q (w 0x1a14004800f0026 0x55c0db81ec8d0b 0x6de08f83ba82af 0x2400780130179) (w 0x5ec2c1491986da 0x1a5c20a86949237 0x1e1c0a78216923b 0x10542fa491f8402)) (q (w 0x248e0a882989243 0x1abe04c86af03dd 0x89c111822d0e49 0x249607481c48e4b) (w 0x102620482cb08b9 0x80c08d81850e6d 0x21fc1f284248237 0x4f443f41859152)))) (q (q (q (w 0x4f41dd43e5830a 0x97c193473790e2 0x21de1558876924f 0x14c623485310dad) (w 0x1bde1aa86f70dad 0x47c3fcc1650ff1 0xc0403886fc9253 0x5dc0d846fd839a)) (q (w 0x81e10381ee9257 0x44e01a80390225 0x5a280c0470a01 0x19ec009800f0012) (w 0x4c00480b88cf7 0x18f406f85e2925b 0x24be38b86e68c7b 0x21061fd88410289))) (q (q (w 0xfaa42ac11110a9 0x1962498c36f06e2 0x562499c63704c6 0x17c249ac0d5020e) (w 0x123249bc5dd0222 0x19cc2ba8471060e 0xcc438245758032 0x1c2249cc4dd0e12)) (q (w 0x24ee00780130012 0x14010812b02b5 0x24ea49fc0f3127b 0x4c439493b8cd6) (w 0x128606f84a090e7 0x5124a0c46b0aa5 0xc7c18b4943820e 0x2516072815c863f))))))) (q (q (q (q (q (q (w 0x194c4a3c2a90c91 0x72c0e484809293 0x252e26684408393 0xeb24a6c81308cd) (w 0x9c4190494f90a2 0x254e0e484c692a3 0x20d226cc4d90df1 0x11c411495584be)) (q (w 0x11441d4831692af 0x256606a81588753 0x1232413c8270c91 0xce400c895b8f82) (w 0x2576324858708da 0x194c31988ed07dd 0x209c32489470542 0x257e1cd83f091db))) (q (q (w 0x25860ce819b0ec5 0xfc24b1c45707dd 0x10ac32749658fee 0x1fde01087f692cf) (w 0x20fa2bec3310af9 0x2342a3483f833a 0x25a60bb81de811b 0x11fa49ec93d12c9)) (q (w 0x8343a441fb83f6 0x9c412184ce88ff 0x25ae40386508487 0xfbc3c4828b0475) (w 0x72c06b81ae8f13 0x2d605a837e92db 0x17940a580df0fdd 0x6423384a307ea)))) (q (q (q (w 0x172432b864908da 0x7f422747ef91da 0x192400c85870f82 0x195c2ff87ef099a) (w 0x92e088824a8fdf 0x2320edc1db0299 0x13c15a847d021e 0xc141fd83ff082e)) (q (w 0x11fa046c4970a52 0x1cec4b342b58416 0x10641fd447f88e2 0x125e28280bf06b6) (w 0x125c23e80870b0d 0x43c084814b01ba 0x1cac12581dd12da 0x12bc23f865502ee))) (q (q (w 0x119c38183050946 0x192c30a873b0a52 0x17242f285ff0b4e 0x1924238801911da) (w 0x194c0b6889c88ff 0x14b2282c395072e 0x194c15a8749079a 0x227215ac3970a0a)) (q (w 0xe5c15a865302d6 0x4240a242b5872a 0x161e06f81da8a0b 0xfd41d182b50169) (w 0x6bc0e4850712d6 0x12bc09685050b0e 0x11c423385510946 0x192400c85a70c96))))) (q (q (q (q (w 0x11fc3f785ff01be 0x2d647685c90bca 0x119c257870f10bd 0x37c05a865508e2) (w 0x23b42e485e50bfe 0x76a05ac6490032 0x11fc23884670946 0x23b42e480190c92)) (q (w 0x1c3c0d741c98bfe 0x119c25785e50392 0x72600c864908e2 0x12020edc4711299) (w 0xd6c1fe85070832 0xc1424b808d009e 0x1c3c25f404f8a52 0x42424b847d009e))) (q (q (w 0x5dc0ed8111021e 0x37406b89670caa 0x11c429483050392 0x17fc2d3864b0c2a) (w 0x6447685c90bca 0x1e22027c0b50c92 0x18418d408d85aa 0x4f41de40618822)) (q (w 0x4440ee40b58266 0x72646787d28213 0x19c1d841db81c6 0x165a15ac3590a52) (w 0x179a18dc595082a 0xaa434b435b8216 0x11f617e835487fb 0x222a23fc04502bd)))) (q (q (q (w 0x11f4240c5850672 0xd541978634892f 0xd6e1ad85f68a0b 0x141e069800f1259) (w 0x20122c3c3310099 0x165e0c6800d0252 0x21ca20ec41d03d9 0xedc37145a78d06)) (q (w 0xcbc33145ff8072 0xcd426346838d2e 0xd9c21f44c7866e 0x67c2c1436786d6) (w 0x9a601682688dc7 0x23ca3c4c39d07e1 0x6040f747d381be 0x190c17e87908fdf))) (q (q (w 0x2400984dc8f23 0x4c2644873801e 0xd2a44ec00f0012 0x1ea40f142ad855a) (w 0x5b42c1434b87fe 0x1ea6102874d030a 0x217a476c20d0ec1 0xbf424148f381aa)) (q (w 0x8341058918925b 0x33410588a8929b 0x222c295858492cf 0x182c088868e92d7) (w 0x2096412858e92db 0x25be066841f1151 0x85a4b8c16d1229 0x24382497382d6)))))) (q (q (q (q (q (w 0x1f0a382c013001e 0x19fc44e4975879a 0x22760b5890a8cff 0x1c123f1c2a10fc5) (w 0x1f8c1aa465d8cba 0x1f8e28387aa8e0b 0x15824bbc3070aed 0xcbc4454979860e)) (q (w 0xce42c9497b86aa 0xaa4341497d8d2e 0x1c1419789768d07 0x15dc17f865692ff) (w 0x25ee4bf897a9303 0x15ba4adc78d12b5 0x9c4267497f85fe 0x23b606688ec9307))) (q (q (w 0x16ac4c2c3cd0249 0x14124c3c43311da 0x14164bd86671132 0xc3a4c4c2a90d49) (w 0x444349498b846a 0x1054226498d8c1e 0x243e0bd890e931f 0xfca4b9c20d12e5)) (q (w 0x22f24c8c3d702d6 0x153c45448bd83aa 0x1e9610687a48a9f 0x1e924c9c83f031d) (w 0x1e9610683d301e2 0x1e22300c89b0c01 0x4f40b7489b82da 0x265e154867e932b)))) (q (q (q (w 0x1a54347891d10dd 0x26661ac82be923b 0x1acc27b84971169 0x22d605c83be892f) (w 0x25f22c6c58d10e5 0x2522439c48d0552 0xc9a4a4c87305fa 0x7a435bc3250d6e)) (q (w 0x1c524bec271077e 0x9be11a826f0c76 0x108a31dc86f0ced 0x90c24b499b84e2) (w 0x125e2d5814312b6 0x26762178433086a 0x267e4bb8339112d 0x1acc27b896b0e0a))) (q (q (w 0x1a3415a86989343 0xce412f898d0d26 0x10fc119831b0e2a 0x16d42dd83950742) (w 0x123429b87d90652 0x1f0435989a112b6 0x267421a87fd0637 0x108a2ddc42f0866)) (q (w 0x2624439495b8536 0x1b122ddc5bb10e7 0x1acc3cd4989882a 0x75424b831a8f37) (w 0x10d421985bb085e 0x3544a1431b90e6 0x16ee143878e892f 0x1e922bec3470af9))))) (q (q (q (q (w 0x8b42da478f819a 0x16602d8058845b 0x11f22dac0cd0ec1 0xd1c27143498692) (w 0xd3e1a788c0868f 0x23223ec1d3123d 0x1bac137408d91ea 0x137447d870684df)) (q (w 0xa744b544c5898a 0x141c02b84c50072 0x7d4109820111ea 0x70c0e081f303de) (w 0x2ac21787c10866 0x1d9403a8079014e 0x84c1f740578636 0x8440dc81ee89c7))) (q (q (w 0x15e18d80a700ae 0xca419282710901 0x10fc1bc86768373 0x1a1428383fb028e) (w 0x5c40bd81070b4e 0x85c0f781f102da 0x153428184a30eca 0x51e27d86a709ee)) (q (w 0x191233bc4511115 0x10fc15084cd0f22 0x2408283950c8b 0x25f447a80490042) (w 0xc440a382130402 0x10cc2d5826f0eca 0x6e41aa84fb0d4e 0x1f0404b8057015a)))) (q (q (q (w 0x4160a1831b085e 0xfba019c0330b45 0x9ec16482350fda 0x60c01980bb0086) (w 0x18440f881f30426 0x25c056825d020a 0x1d9402b8143085e 0x840e241058636)) (q (w 0x6e63f480490b52 0x60c0e2849703e5 0xc440dc8043098a 0x140c25185ab0286) (w 0x7d4056878d06aa 0x19141e085a48373 0x1d0427d86a70cee 0x125e3c6835509f2))) (q (q (w 0x125c021803d0989 0x6e430881f30306 0x2b40a381f50426 0xd543b280570866) (w 0x10bc3e081050f1a 0x71201ec1430636 0x41c0f581478932 0x140c25185ab0fd2)) (q (w 0x160a0dcc78d06aa 0x1e1c1dd81ed06e2 0x71440b877e86e3 0x5b40dc837103d6) (w 0x15c21985ab042e 0x10bc3e081050eca 0xf404980a90286 0x3a400441b98636))))))))) (q (q (q (q (q (q (q (q (w 0x125e26281c511ea 0x7d40f382130402 0x15c21787c10372 0xf404780930eca) (w 0x1a1431d41b98636 0x5c42c1867b0b4e 0x1d9410b81ed02da 0x79c10984968933)) (q (w 0x243c094849903ea 0xf4049808f0372 0x1e341aa84f70a9a 0x1f042198765020a) (w 0x15c0a1831b085e 0xc6c0dd81ee807b 0x123201ec03d0422 0x1f0401e80970f1a))) (q (q (w 0x108a01ec4350636 0x247434440578086 0x10d401e8948820b 0x2b402b8864807b) (w 0x246c091816d0382 0x4cc0bd81830f52 0x8143a6882b03de 0x1ea40f64057807a)) (q (w 0x243c43f813d0252 0xf9c33141b9840a 0x13ac29383170cbe 0x1b741aa84f709fa) (w 0xc6e36e848c83cf 0x7ac1df825f03cd 0x21fc07c83c1038a 0x2143e0855d02de)))) (q (q (q (w 0x10841a1416f8b56 0x141c1dc845b050e 0x20cc0b683cd1226 0x46c21985ab02de) (w 0x29c04b80930372 0x8143a6814300ae 0x141a02bc03d1172 0xf5c18d411b8272)) (q (w 0x46c0f687591236 0x7540e9887f0f82 0xf4102874d00ae 0x5be2c187e280af) (w 0x1dd20dcc55d07c9 0x237430241e78116 0x19743a485a70b1a 0xd0c1188260892f))) (q (q (w 0x34422f845b05b2 0x165441285908933 0x197c3308664898b 0x19c262c4c50662) (w 0xf0424686010a52 0x6e421984970932 0x143c22e44eb8286 0x143c22f44fb884a)) (q (w 0x140e03a817c89fb 0xb240c480751221 0xca4191883f0732 0x13f41ea823b091a) (w 0x18e412e84fb01a2 0x25cc219816d09d6 0x85c3e081430372 0x117227dc057007a))))) (q (q (q (q (w 0x123431c8329084a 0x1574287c31b09fb 0x50c10b84fb130e 0x13ee3e08057007a) (w 0x108c38883dd0dc9 0xc6c24683290646 0xfbc1e084c48b4b 0x1234294860100ce)) (q (w 0x193a262c4330f82 0xbac32a86511332 0xaf40c781c500d2 0xfc407e839f0476) (w 0x19c2e583230556 0x14a419487350f42 0x131412e848d0aa2 0x169410980cb0866))) (q (q (w 0x1f0427d820b041a 0x12f2065c03d00ae 0x4c007800906b2 0x1e840338733057e) (w 0x12342a885290652 0x125c2d3867b0866 0x82c3e080570196 0x4e01e84fb041a)) (q (w 0x1234194899b0649 0xf40a189870636 0x16d427e84968197 0x7540e982110a1e) (w 0x15c01e80cb0026 0x249406040138f82 0x2441948729031e 0x32418d848d012a)))) (q (q (q (w 0x1dfc014895a8197 0xca44c98433038a 0x32c18d848d0122 0x1f0402b803d0286) (w 0x32e00980a9014e 0x11743f084131259 0x1f0401e848d0652 0x32e0658211038e)) (q (w 0x12cc46484570e51 0x63c0e280fd01d2 0x5b426282170122 0x261c00980a70192) (w 0x50c02b803d0196 0x82c27588ee857f 0x50c4c387c1092e 0xf4065897300ae))) (q (q (w 0x1ccc0044497857e 0x714246877f0652 0x172c46d418f831e 0x346068840b08ba) (w 0x34421081890731 0x1ca422e85cb018a 0x63c105848d0652 0x125c04a80910866)) (q (w 0x261c00980a70f82 0x32c4b980570286 0x24b2009c2bf007a 0xca42da87491092) (w 0x7540e98211091a 0x1f040658013038e 0x15744774013807a 0x10bc009403d8416)))))) (q (q (q (q (q (w 0xf0c3374013886a 0x19643c6834c80af 0xf0c31b866f0c7e 0x14fc29383e70546) (w 0x1a7c336843f0a6e 0x19cc20a84330a3e 0x19c433a86490f26 0xba2065c42f0026)) (q (w 0x34019418f8a7a 0xce0c782ab04f6 0xa8e27683050749 0x1e3449982af0969) (w 0xe42d182990cb2 0x70438481f3020e 0x2ac053807900ea 0x10cc33683590c92))) (q (q (w 0x1b3449942bf8ce6 0xabc285818f04be 0x105432486590f1a 0x63e33983590cea) (w 0x181c29780430e11 0x18dc11f8032874b 0x63c04b8755074a 0x19243378359057e)) (q (w 0x19b433a8673082a 0x1a6c38440338866 0x29c03c80750382 0x10fc1bb83f8831f) (w 0x13bc35387a10383 0xafe157831506be 0x153435381c104d5 0xabc2a1854909be)))) (q (q (q (w 0x6ec2cc891a8383 0x70436b81f503de 0x1e3415f80850e4e 0x19d420a866b0cb2) (w 0x1c6a0ddc4330cda 0x9c4021897d0d5e 0x1ad426941c1851a 0x97c119829304c2)) (q (w 0x23541918327068a 0xc9426a86fa84d7 0xb2417482d109ca 0x8fc003826b0556) (w 0xc440e086370092 0x6ec04b875504de 0x1e4c3358033031e 0x19d433984150c92))) (q (q (w 0xce219866d0a3e 0x4bc1e481250cdd 0x10fc22680d90782 0x150c0e7833d0676) (w 0x1acc24285310a6e 0x19b4019860303fa 0x19cc20a84330a3e 0x15b430d858b0286)) (q (w 0x19d432487930b5a 0xce21780cb0026 0x24ea065c1d51171 0x8142da890f117a) (w 0x109c1a686368377 0x117419484df0cb2 0xb241db83268383 0x70404b86390eb2))))) (q (q (q (q (w 0x104c0c781c50306 0x173c0dc899501f2 0x14940e386a71172 0xf041f386ed0a42) (w 0x19243c9820510fe 0x1a7c01e866d0ce6 0x19ba01ec4330ce2 0x83405f8125078e)) (q (w 0xf04153845b0986 0x106420b81d107ce 0x1b1425c85210826 0x19c434f803d0d66) (w 0x19a42d6856d0c36 0x147c33986490f26 0x126201ec4330cda 0xf3443f817b0952))) (q (q (w 0x116a0c7c2050376 0xeb41e084b109c6 0x14dc1ac811100ce 0x261c359866f0a52) (w 0x19b401e818f0c06 0x1e4c0a186730866 0x10bc01980130c92 0x4e43d480ca8067)) (q (w 0x1d3441581ef0236 0xf9a01ec20510fe 0x1e3429840cb8a4e 0x169a0c7c6730cea) (w 0x12e20dcc2030402 0x21c20ddc7c10d3e 0x22c32f41c1827e 0x1aa42e741cf8b1e)))) (q (q (q (w 0x2ac0e241d187ce 0x19ca0f2c1e504d7 0x38c3ae42a788f6 0xf0c20a81d0857f) (w 0x19cc338866f0cda 0x10cc3e089490cea 0xc4608f83708593 0xd363e086830919)) (q (w 0x19cc33889890cd9 0xd363e0834d0cea 0x16ac1a6863f0d75 0x47c392887a869b) (w 0x10cc1a682c886bf 0x5a40e3879a8593 0xb243e0801b0ec6 0x7940ac434d8066))) (q (q (w 0x23d448680e30f02 0xcc00d82130422 0x5720f2c34d0592 0x1ec40c7426b84d6) (w 0x20d40e180ad12d6 0xcc00d8155076e 0x19d44c7867282ab 0x11c359896b0a86)) (q (w 0xcc00d815502b6 0x6c482826b0782 0x83c4b087f10066 0x84c0fa83ef027e) (w 0x1ff43e080330036 0xb241a6821103ca 0x6f43b841558866 0xcc00d41bd90f2))))))) (q (q (q (q (q (q (w 0x55621781548067 0x24ea0e1c9810ce9 0x10d40aa41e5932e 0xce21a803282ab) (w 0xf408d80a902ad 0x22e447781d510fe 0x71201ec2050e9a 0x246c103847d014e)) (q (w 0x8540b0816507ca 0xcc102874d007a 0x59415f403d82aa 0xf4102878f0622) (w 0xf60aa80330b56 0x9040b4888f11e1 0x46c217803c8237 0x554102874d0066))) (q (q (w 0x19bc34f88de807b 0x46e33886730cda 0x23f405680eb1191 0x108c30380470f66) (w 0x123418d83290e52 0x84c391815c81d7 0x104c2ce88a9047e 0x46c362835901aa)) (q (w 0x19c4339866d0cde 0x154409680eb0c92 0xcc46681430f82 0x108a08dc03d02aa) (w 0x1f0408d831b12ae 0x1d5c1f3411b8066 0x1cf43c041578426 0x55c10b820b1276)))) (q (q (q (w 0x1acc36285210826 0x233408d86710cda 0x46e01987c102aa 0x46a0abc10703b9) (w 0x6ec338411b885e 0x46c3e081c701d6 0x792075c03d0066 0x74c0aa80eb0f1e)) (q (w 0x3ae217811b03aa 0x19c208dc16503b5 0x3aa0ddc65305fa 0x245408d40eb886a) (w 0x223c47a88e510f2 0xf4075803302d2 0x233a019c43302aa 0xcc41a3403d81c6))) (q (q (w 0x556172884e81d7 0x14720e2c08f09b9 0xc9c19282ab0652 0x79601c869c83b7) (w 0x98201ec1670079 0xa5c11882370512 0x38c0ac420f8b72 0x4d44c240e382ce)) (q (w 0x8cc15b42119066 0x1ab440c42158472 0x1b4414b42338db2 0x9ae39488b48473) (w 0x2ba156c2b10559 0x9442d540af82ea 0x14138880b099e 0xac604a853a82eb))))) (q (q (q (q (w 0x168a0aac04702a9 0x1f3204dc00d0136 0xa2438a42bf8122 0x46c43c4235846a) (w 0xadc1b7857a8593 0xc46160884c856f 0x2b218dc8690159 0x31c3fa434d9072)) (q (w 0x1e9a1b7c7b30256 0x1cdc3a24371823a 0xf343984377823e 0xf1e00c85a0874b) (w 0x6404581fd063d 0xf9603d88388793 0x9821fcc0190941 0x4441fc44178516))) (q (q (w 0x72c06d81b28847 0x11f600c86b28397 0x123202bc0570ce1 0x226424644978032) (w 0x18da246c0190cb2 0x15141f9449988e2 0x12c6238893a8943 0x19ba259c16d02d6)) (q (w 0x6c08884b588e2 0x11c432c44c58032 0x1964238848c899f 0xd5600c8354891b) (w 0x12a269c1c70ec9 0x1cec2f444d58dd2 0x19d226ec0190cda 0x32c27844e580ae)))) (q (q (q (w 0x13ae08e80b88197 0x13be34480df0be5 0x2082247c019091d 0x6422144fb879a) (w 0xba600c82e88887 0xc5218bc019062d 0x6418943158032 0xbb600c82ec8627)) (q (w 0xa4a175c01905d5 0x6424242938032 0x12fe00c84be890b 0x120a27ec0190a95) (w 0x6423344838032 0x142e00c855088cf 0x1b7a287c0190a51 0x642a9451d8032))) (q (q (w 0x14a600c85b08a4b 0x6a297c0190a8d 0x6400e401b8032 0x113e00c844e803b) (w 0x1b0229fc0190f69 0x6436245478032 0x14e600c85388a93 0x77a298c0190a61)) (q (w 0x6418f41df8032 0x152e00c8940863f 0x92a1d4c0190751 0x6415a424b8032) (w 0x154600c873a856b 0x25ea2a9c0190e09 0x644b445998032 0x4e00c80128b43)))))) (q (q (q (q (q (w 0x63a15dc0190575 0x642cf418f8032 0x141600c85048b3f 0x14aa25cc0190971) (w 0x64151452b8032 0xce00c80328547 0x76a2d1c0190ded 0x150417440198032)) (q (w 0x122624482ea83b7 0x4221e4c3330791 0xc7a291c6e70a46 0x84079431f8116) (w 0x5643fb815a8043 0x1696101873e8a83 0x1a6a0a0c1170281 0x1d0428745a98126))) (q (q (w 0x16e600688f88b63 0xc922e7c1110a5d 0x17413d4605812e 0x216c007463b8132) (w 0x220231fc11d09a2 0x2a414d464581da 0x123e157848e8cbb 0x9e232fc1490035)) (q (w 0x244814279850e 0x248c0944009801e 0x3e09981e504fa 0x49c095803f11ed) (w 0x6860d0873e83cb 0x19ca330c05b0e01 0x57c00d466386b2 0x19ee279834e8cef)))) (q (q (q (w 0x26e09480390135 0x1a0e06f81771081 0x147e208851f1165 0x122234dc23d0525) (w 0x14f4174448982ee 0x1a76194834e8a7b 0x1aa61ea83cd0949 0xb6028802d015d)) (q (w 0x8fc407843d0a79 0x26c093405186b2 0x2be15783148137 0x49e11d840b057d) (w 0xc5215fc5b10899 0x200428743158652 0xb861708524887b 0xc6e09486110635))) (q (q (w 0x45c101816110f5 0x80410187488b63 0x1ad642885248d67 0x1b061e1846b057d) (w 0x860ad802102b1 0x632362c24708f1 0x22240d046d180c6 0x1b7640984668db3)) (q (w 0xcc418b46df820e 0x22a40cf81848dcb 0x1f043cc84b88dcf 0x8140b48217038e) (w 0x1bae02789470ca6 0x1bac376c4710c91 0x1b1e23e86c68dd7 0xe543598763038e))))) (q (q (q (q (w 0x1334413878907e2 0x251c329804f08d2 0x1bae21b86eb0cae 0xd8a37bc38507d5) (w 0x16ac4a386530f5e 0x7b41a985428df7 0xd5c1e083b50896 0x112e0e6848286a7)) (q (w 0x16ac4a386f70ca5 0xd4c3ac878c8907 0x19541da84cd08d2 0x13c37d865706c6) (w 0x11a415f43538906 0x1acc3e183c1099a 0x194c027835303ea 0x1bec32b85ab128e))) (q (q (w 0x2ce059864e857f 0x251c32985d11065 0xd4e37585c9057e 0x1acc10b81c71295) (w 0x85c26688108907 0x195c1ca84830206 0x1bac36f85c88907 0xf041f484828ba3)) (q (w 0x52c2a880b28907 0x97c2418293047a 0xd4c2e883bf0776 0x14dc2a184a309ae) (w 0x13c23e84670a3a 0xafc4a386530bca 0x2ce37585c90c66 0x1edc15987590c8d)))) (q (q (q (w 0x35c06e80b102f2 0x1acc08381910296 0x5ac0b681490e92 0x179430a864b009e) (w 0x128c32a89470ca6 0x172428587a108ce 0x120c1f740b18dd6 0x194c32b80b107e2)) (q (w 0x150c29b8651128e 0x2c602780b308fa 0x68408188bb03ad 0x81447683f11172) (w 0xca41a7864682f3 0x20ac02a8085012e 0x5243a481070976 0x2c4476817902da))) (q (q (w 0x19444a38653009e 0x147427984670946 0x1bac2e486330166 0x2ce40284d88163) (w 0xa6441b861103e2 0x13c2bd816d0d66 0xfac09e80b10dd6 0xe8c4a3865307e2)) (q (w 0xe4c0a9829a8323 0x3c059882a82a7 0x54c123825101a2 0x5b41028749086e) (w 0xfc409e82bf0c2e 0x194c1f583d5009e 0x2c41d18191128e 0x5fc04781ee8167)))))))) (q (q (q (q (q (q (q (w 0x10dc0a982510df2 0x7d40b6874904ea 0x195c2a184cd089a 0x2cc32886f308fa) (w 0xf0405882bf009e 0x194c1f883eb027a 0x133436340b1928e 0x1acc10b81c7072a)) (q (w 0x251c32980b1073a 0xf340bc40b3809e 0x194c02783ef0166 0x1102059c6eb128e) (w 0x5e623e85370e1e 0x5e420984910999 0x179402780b307d2 0x251c32980b1072a))) (q (q (w 0x17242a885e48163 0x1bb437580b10c9e 0x1d2410285688163 0x2ce4a38653009e) (w 0x5e64a3889d0ca5 0x4a428f8187058d 0x124402a8035079a 0x60420f87ab040e)) (q (w 0x185c10281790166 0x13c05889470ca6 0x13c4ae8656809f 0x9541438630809f) (w 0x2ce13f82668163 0x13d413083b304a9 0x5e61b0836d044e 0x1b4c2eb80251071)))) (q (q (q (w 0xbb411f85da804b 0xca41aa84f709be 0x10142f7876900aa 0xbfc01380690856) (w 0x13c41c801f0bd2 0x178410281ef07ca 0x25842a741878abe 0x15720c8c0cd0636)) (q (w 0x116c0c88025079a 0x1c840c688291172 0x20ac2f0818707ca 0x9610281ef00b6) (w 0xbcc01280390c45 0x81441581ef00b6 0x17c2012c5e90156 0x7bc091817110de))) (q (q (w 0x248436b81f503e2 0x10c421684cb0bde 0x9ea0c3c86905b6 0x646066831b0fae) (w 0xc9c0c882710b89 0xd1c17585e70556 0x6341f282f3009e 0x137c03485e100b6)) (q (w 0x153427c8741030e 0x157c183859f09ee 0x15fc2f4833908da 0x61e2fa80250bee) (w 0x61c0f781f50b45 0x11b42af83070672 0x17dc2fa857f0bd2 0x19840f84187804a))))) (q (q (q (q (w 0x176a0c3c18703e6 0x17bc176823f047a 0x61c1fa842b0996 0x11b42cf84f709be) (w 0x2ac03480250bee 0x157c2f483070afe 0xc1c3b48354804b 0x1f9c0128742830f)) (q (w 0x6464808742804b 0x208c02386d3013a 0x1eca04ec7e5008e 0x27402380050fca) (w 0xf0c15b85f284ab 0x17dc2788851075e 0x97c22f87cf062e 0x3c14c80b10512))) (q (q (w 0x11fc0ae810703d2 0x15fc12782510052 0x25c2f387d711a6 0x21404e85f104aa) (w 0x11c2f080050322 0x1e9c1c8815e801f 0xe41b7409d808e 0x11c14d8299013a)) (q (w 0x1f5a0c8c00f004a 0x1b9204ec00f013a 0x7d4396424f8116 0xcc41e4831f0bee) (w 0x17742f485e70afe 0x208c0078107004a 0xa641db826d04be 0x3e0c8809d008e)))) (q (q (q (w 0x1712012c2c504f5 0x1d2a007c5e9001e 0x1e0c019409d854a 0x95635a83b08323) (w 0x48e2d481230e19 0x15c3c680cb062d 0x189c13086750ce2 0x16ec13e82310512)) (q (w 0x97c3358085006e 0xde32c842b0cda 0x214422881bf075d 0x1e3423e85250a86) (w 0x98433a88c500ae 0x8c414382890c4e 0x10ac12f866b04fa 0x15b2065c0370cde))) (q (q (w 0x23140b881bf89fa 0x32c01c882b03e6 0x192421785e9006e 0xd441914037885a) (w 0x32e202840303de 0x99e09f845707bd 0xfbc46284e505c1 0x41c09981390de2)) (q (w 0x97c20287590cde 0xde01b84a9006e 0x152422082fb12a5 0x13941e2845b0826) (w 0x149429b8851075e 0x19c43c2869f08fa 0x4d4099813907de 0x16b430d812f020e)))))) (q (q (q (q (q (w 0x192421785e90cd2 0x19bc215866d085a 0x110401584e484eb 0x19b4338869f07ce) (w 0x108c2e6402b8856 0x4f4015882d0527 0x148421788090bd2 0x10ac336847d0a6e)) (q (w 0x84149402b8cde 0x17a4063802b0527 0x19b4301825f04ea 0xae217866f0856) (w 0xace462889d0f09 0x9d4015813b0525 0x17a412f80c70c06 0x19bc215866d085e))) (q (q (w 0x80c01b402b8566 0x256400d402b8056 0x954096811106fe 0x19c43c2869f0a16) (w 0xde336835907de 0x2312149c177037d 0x19242f48293041a 0x180c01b84310866)) (q (w 0x4ec09f81350406 0xac339825f0cde 0x23144768784856f 0x10c41498648857f) (w 0xadc39f8603057e 0x19cc21985e9019a 0x71c2fd42c78056 0x15c1f683950882)))) (q (q (q (w 0x149429b8851075e 0x15e083866f08fa 0x1fec0ee87030a1d 0x15c0a0860302ee) (w 0x3c43788675082a 0x41c01c8139026e 0x10cc2f482bf058e 0xac339825f019a)) (q (w 0x116c2724039856e 0xeac1e083ef01e2 0xd64066850f00ce 0xadc01c82bf0cda) (w 0xac337825f0ce6 0x15e019873e8073 0x44427281630035 0x19c33782550756))) (q (q (w 0xb7c3db41378a1e 0x5dc0a0c485097e 0x10cc32485e91012 0x4dc1ac866d0862) (w 0x180c12f850f060a 0x3c422d867500ae 0x4cc15f8673027a 0x19bc01582b70072)) (q (w 0x10541fd402b819a 0x21fc2878675060a 0x3340f68171057e 0x24bc292403987ea) (w 0xe430182bf00af 0xfd409d813d0266 0xacc26e41378cde 0x4dc339842b085e))))) (q (q (q (q (w 0x10bc331866c826f 0x50433a41638866 0x3c4324845b1012 0x19b4301843102ee) (w 0x3341fa83590e7e 0x143c18281630bd2 0xf9c0b5867081e3 0x10ac33686d5074e)) (q (w 0x149c38b80f10ce6 0x4cc09e813b0a4a 0x173409b81630bd2 0x3c60b082b30cde) (w 0x33410b803303ad 0xfd407882bf018e 0x192414985e8826f 0x78209ec4310866))) (q (q (w 0x1734088824b005a 0x1afc1bf80d502b2 0x143c292869f0e06 0xfbc01b83590ce2) (w 0x4bc15f813d0cda 0x3c433786690c36 0x4d409f81f507ea 0xfe42e6402d826e)) (q (w 0x4de3668636806f 0xfbc33884e507cd 0x19b4078813f0412 0x19c42da8674827b) (w 0xf041fd83e7082a 0x4f40f6803902e2 0x143c29283050a4e 0xfd40168603057e)))) (q (q (q (w 0xe6337866d06b2 0x33401c84330b49 0xe6016860307ea 0x1964157878d0545) (w 0x12a209ec675082a 0x192409e86af031a 0x143c33784310866 0xeb209ec3f510fe)) (q (w 0x19b41f7835909ca 0x21fc2878067027a 0xe408381350272 0xfd40168603057e) (w 0x3c4015866f019a 0x72c1718772805b 0x155c0b980bf01b6 0x1afc15d8703095e))) (q (q (w 0x2024287846704fe 0x45c30182750a96 0x186c0978107006e 0x17a415986690b5a) (w 0x19b42168649085e 0xde01686730856 0x1afc3e981370ee5 0xe62e680df0a4a)) (q (w 0xac06380370042 0x10bc2f482b301e2 0x1a7c336842d0c92 0xde01686730856) (w 0x1bc420988090d8d 0xdc33a80390042 0x3c401580c70d3e 0x192421785e90566))))))) (q (q (q (q (q (q (w 0x19cc215866d085a 0x134c0d7402b805a 0x180a01bc1ed02e2 0x119c25780370846) (w 0x4e401085cd01be 0xac33883ef027e 0x10bc159866d0bd2 0x31c01686730856)) (q (w 0x14ba010c0f10cde 0xed43d5402b82ee 0x100420684f50922 0x4cc48a402d8856) (w 0x223201bc833130a 0x16bc13d4039851a 0x169a04cc00d0132 0x1b4a05fc16b02da))) (q (q (w 0x36e08f815b01f2 0xbaa078c7790cd9 0x142c39a849710ee 0x187c238801281f3) (w 0x4be0ea81d31276 0x147209ac4710885 0x11c4301413789fe 0x184a09fc4c5027b)) (q (w 0x1efc28341418f8e 0x1c4176416381f6 0x6be1c583f082e7 0x9b414b838d02f1) (w 0x17ca0bcc231079e 0xa243b341cb8b8e 0x7bc14c85bb0c4e 0x22a40ae8875033e)))) (q (q (q (w 0x92e10285b1023e 0x9b611082230539 0xca13ac46f0cfd 0x2314019427f8f0a) (w 0xa4e21789868513 0x23fa151c4710065 0x32400380e900f2 0x1d430380c081d3)) (q (w 0x21404580ad0cb2 0xec428d848b03c2 0x1d630e829904be 0x83c1ea839f024d) (w 0xade14a83ef07e2 0x51a15fc9630641 0xd2c25b81710e2e 0x196404582af03c2))) (q (q (w 0x1c6c05582b7057e 0x10d432480e900ea 0x5b421981f501e2 0x19cc301866b0482) (w 0x19bc30e827f085e 0x2ac0be871a80eb 0xec4351890681d3 0xa643e0825f04e6)) (q (w 0x314421806900fa 0x187428980e90a06 0x1e406888e080fb 0x82c21780430312) (w 0x19cc078807c80f3 0x239403c84330cde 0x18742c580751276 0x10bc00d812f0546))))) (q (q (q (q (w 0xa240198293027e 0x9fc144889d04fe 0x18dc24c801280eb 0x6f2009c01b00ea) (w 0x5a447a81d303aa 0xa2446688e680eb 0x1d60b4807511ea 0xb2401989151189)) (q (w 0x23d403a80c9018e 0x4e13f801302d2 0xee416c831d0685 0x244c1e788bf079a) (w 0xd40e987630bf6 0x246c3d581ef0a0e 0x23b4120874d0b56 0x126414482050866))) (q (q (w 0x10bc019827f0026 0xd61a0879c8027 0x21f203ac1670f11 0xd042e54079819a) (w 0x1d9c03c83dc80fb 0x3a602180ac8193 0x25ba02cc0590159 0xca41aa412f8416)) (q (w 0x59e04981c4828f 0x16e20bec46d0b3d 0xa2c11a40118022 0x46e063811a8313) (w 0x18ea0dec4690521 0x3401241c5801a 0x8d64988260804b 0x105a130c50d04dd)))) (q (q (q (w 0x34c004426f8462 0x32606483da8013 0x18fa069c46d0a55 0x874156428b8126) (w 0x48e00681228523 0xaea104c2090db1 0x8dc137429988de 0x9be01d828a846f)) (q (w 0x51a104c0cd0411 0x32c208414789ee 0xa2e02289448197 0xa8e28f82270821) (w 0x7bc02a802d00c1 0x1e8c3a8402d840a 0x4d60e6813480c3 0x19b207bc0f7075d))) (q (q (w 0x1294155864900a2 0xcc219807d051a 0xe7c1f942ad8026 0x24ec2058213056f) (w 0xab422b866b0c3a 0xab6339820b11da 0xa14132806f0521 0x15b446183b105da)) (q (w 0x127424f80670e6a 0x1d8c00d813f0292 0x24ec11f81d30a7a 0x16b4324866d01e2) (w 0xab412086730cd2 0xcc219860311da 0x76a037c66f0026 0x3c402884390876)))))) (q (q (q (q (w 0x1924336823f0cde 0x24ea028c4710ce6 0xf5c22981d38482 0xaac217805083b7) (w 0xcc46282330026 0x22c2c540518866 0x22c40e89088467 0x180c2c5811b098a)) (q (w 0x7d410582051276 0x109a08dc66f0026 0x10d432487350f82 0x117c1e083ab0a2e) (w 0x3c433789330236 0x172c4768673074a 0xa3432c842f0b56 0x19b414480330026))) (q (q (w 0x10d41cc40f18866 0xf540ed82d3083e 0x117c22e83cd0d52 0x14208dc013051a) (w 0xa3403e84a5086a 0x245421787850026 0x1e14238811b0426 0x3c2028c2890066)) (q (w 0x144019878508e2 0x22e44b8812a80a3 0x21e40ea803d01c6 0xa240b4888f11ca) (w 0x81421785b4807b 0x10d43e0806e81c7 0x19641e0845b0826 0xd6403389091186)))) (q (q (q (w 0x10bc0a48673093a 0x764149813f0cde 0xa2410584330cda 0x19ac01e801b0026) (w 0x1be13f803308e2 0x16ac1dc831d0749 0x81c21783cd046e 0x1bc301817b121e)) (q (w 0xa240288013051a 0x11c4335803d0866 0x74a037c27f0066 0x11c4144820501c6) (w 0x38e037827f0066 0xf407182930041 0xcc238893b0cd6 0x1be13f828900de))) (q (q (w 0x3c632c8933063d 0x162c07882b70815 0x9040b681f504ce 0x180c09f866f00de) (w 0x187401e80e30526 0xcc14484710cd6 0xa34028832904fe 0x82c28a40138026)) (q (w 0x8143a6816e8067 0x1462408496807b 0x56a037c83f0b05 0x4dc2cc40e38e6e) (w 0x46e11f82e881e3 0x4de192886b064d 0x2da0b7c19503fd 0x2de369808f0052)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,8412526041763293757582),(7,12215246902),(8,96768768565387),(9,183),(11,1053922586415644778),(12,542278793643060787966204633110),(13,1425454),(14,103375185313602399407587406),(16,15704891488),(17,1058466323049865370),(18,8966171582545995710611),(21,4722884429266077171738),(22,1139544862452310194),(25,139104530170037),(26,9335142492817743012045),(27,9335137998015013798062),(28,133048558166095),(30,1139513522142937256),(37,8633918497494601515146),(38,174243681585005869207664093169994271572002),(39,14362787926),(40,1135020364385755224),(41,916177787583101432530488442964),(42,139104597278907),(43,70375925309487),(44,846779544618819726),(48,102816552468653),(51,3416427),(55,9335079442970366541992),(57,1396207697464320022),(58,132506654728361),(60,9335142475223409205418),(62,1139543762806726861),(70,1085489020795371696),(76,8634062628076712738963),(77,73148646149317538956542123),(78,1747451637511389250),(87,12765664863547799822362),(88,579425459774628592790361669826),(89,1486237360290619402),(90,129206173704365),(91,581891969423525055727873900622),(92,873792345753075846),(93,873796743799586950),(94,124804368777350),(95,1090003613055852658),(96,873791246241448070),(97,873793445264703622),(98,873797843311214726),(100,73148867591322213893497014),(101,73450582456313818746601626),(103,34458075595187426402336786),(104,626470808782806145974608036021),(105,68725987016733),(108,259998541189180248672323338274),(109,1058448728514699406),(112,1139544860774793404),(113,76171182131347187582713998),(116,113809789468807),(117,316947410253449497213042663446),(119,819750800968704134),(120,1135020364385755227),(121,1035927981128999046),(123,3984978645766476480550),(124,66194370797589734380724246),(127,1053944579802652841),(128,128104850071694),(130,916151800327122249307646722098),(132,11585037196439035723823),(133,68725987041368),(137,1094495120404078731),(141,12618036865563303231567),(145,8929282580404407320715),(146,8707921672960638042284),(147,76472970792323388859236499),(148,1053937981860438154),(149,1053944578930204810),(150,3449191),(151,1139544312495554741),(152,63140926257732844179407102635525439554),(154,4280081524847911821337),(155,8929210537655118545042),(158,12483305530),(159,1053944579064078379),(160,1597518),(163,1855604551102242904),(169,70126220951337874474057905),(170,932341339932147846),(171,1414224295265525810),(177,68915671633577930871070874),(179,102814740168732),(183,1000293334364073784938147889181),(185,12617969311017995788313),(186,599234011486632664189098901639),(188,132506923425997),(190,1585335794821431325),(194,76473487395749536770457772),(195,12987327536356194172953),(196,1090001416650145997),(197,1089973376620331187),(198,1089971177462849682),(199,1135040161634844732),(200,16107626608),(203,931043344366755119139971072084),(204,3187019),(208,8929070911222122463402),(211,134706416558269),(212,120410952851598),(215,1085476923818508455),(219,1062978719843836079),(220,1089975026223218802),(221,131955757547609),(222,13872514556610761654297),(223,576513534700478514),(224,76171182140359338062487722),(225,138552827412569),(226,8634062628076712550547),(228,8633913992795529773222),(229,16107618358),(231,1035947767908229147),(232,522479686430548056),(239,576493741612089370),(242,1053956124741828779),(243,38689205305894383349358621),(252,15503843463),(253,960671695881713977011655163933),(260,9335142475223610605741),(263,8892384612299277197510),(264,76473450479738993235148974),(266,9298244509318107537611),(276,1805998431794724930),(278,1035948325181448397),(281,52782665523227),(282,132506990723272),(284,1085497266461556937),(289,8670987648569691291822),(290,626466576730762746629197480078),(292,12618090910408166268950),(293,42041703709566067864962077983834947726),(294,127008023109774),(295,12765583798203610259485),(297,132506990731465),(298,576519582752784426),(300,9298244509316563935374),(301,76473450479740094625972418),(302,14698438810),(304,8929282601847367581901),(307,130307833176253),(308,12175328513094859710491),(309,581900130890490747562029564038),(310,13893132430),(311,1026923531458699403),(314,1080962878159519873),(315,986406529451647123),(316,995415378242396298),(317,8634062630277010899082),(318,1053962173263995018),(320,120410617782426),(325,932341891634372743),(327,13208337187768711635019),(332,62129319903288),(335,1080977172481187894),(337,9003105611336935686322),(339,16242311282),(344,120410416005259),(345,1417345),(346,4722884455657577725994),(357,133055739748507),(359,120411087610010),(366,1058442130840731787),(370,13893132463),(371,1860050425496748082),(372,1540279456911474758),(373,1540279456911474710),(374,1540279456911376406),(386,3416435),(388,1139543212648243414),(389,1777878),(390,819754099772031030),(392,990912328974688403),(393,1558296054712647754),(394,1558366973212639258),(395,1558296054712582170),(400,120960977551507),(420,1585337444088905815),(422,7158142929604531273862),(423,12765628834750780792858),(426,1585337444088905816),(429,9298140897930449190966),(430,1085494518286508233),(431,76171182131326297667141807),(432,1859799),(433,16242262243),(435,206716776783960),(440,69520134529876093897367686),(443,76171182131347188388061326),(451,113809588076679),(452,1049465718582927530),(455,15235178663),(464,128108541313192),(468,63145347830456800377835441619514777626),(483,2842752),(485,16174129257),(496,1135039063399170220),(508,576517380843626538),(510,138554572243041),(516,9335142488417951441051),(517,9335079443522806939842),(525,13724936101522781667380),(526,8633923006042299809964),(530,134706416484532),(532,1139543762471190745),(542,576524531696025650),(549,576524529883865113),(551,4612208489316382900253),(554,76171182131347188388020378),(556,139104597278893),(562,990912329109119178),(563,3539072),(569,14351864145614343323654),(570,2029367053930761338902),(571,3800277004654618165270),(572,129207314800838),(573,133057014022241),(574,3383424),(578,68727194976312),(579,120409074057386),(580,284752808613771781502900035606),(581,3547451),(582,14630486106),(583,4722884447410435317786),(584,139104597409979),(585,3514649),(586,3187015),(587,70375254491224),(588,13825482830),(589,563003285842837578),(592,1085497265186275497),(593,3547439),(594,8634067138824709456076),(596,120409141239986),(599,3547447),(600,98967590600833),(601,132503232192641),(602,15704531050),(604,70375724220472),(605,134702725243050),(606,1035908187906162790),(607,576491542320398358),(608,12765709902292852490266),(609,1824012830304206914),(611,15052993577442286780445),(612,1080944184179867760),(615,14630789210),(616,96218677321870),(618,601709588411321238805166506118),(619,3514703),(623,3383639),(625,16175169725),(626,1135039063197065312),(627,3514711),(629,7158178969948368552070),(630,3416411),(631,8855473083357954695207),(633,3514715),(634,15705358563),(637,139104396075183),(638,576508584750628889),(639,3514721),(640,128106997612719),(642,12987642854858214604897),(643,1026919682631098536),(644,316947410253454002462005059610),(645,3440768),(647,3408000),(648,896272957272612902),(652,16443408563),(654,3506304),(657,481918149437308975),(658,3473536),(660,4722888948260679376921),(662,1139544312226742453),(664,68727195009084),(668,576529479565672540),(669,113809789468811),(671,4722780864068108902429),(672,8597218666330316988586),(674,128105722544297),(675,4722884455657577693222),(680,70375656841263),(681,1585380327122804828),(682,11585118278274758623261),(685,132503769055401),(686,131953543487662),(690,13651108582383788974135),(692,16174776489),(698,16241279068),(702,12765583798204147130397),(705,1026919683100868776),(706,13825220636),(707,174243681585005868905321953293346485321757),(710,98967590600732),(715,4908922536848503224489126426689708),(718,1612350795918622790),(720,4722884429816101527578),(725,16242229475),(727,1053958323832209555),(728,106665178685613),(734,134706416525492),(735,116009685147786),(736,9335151511563212128460),(738,113261912268854),(743,4722848400468722704410),(745,12214460470),(746,100062068416566),(747,1058448728716075162),(766,113262180704314),(767,130305953980587),(768,119859250438202),(770,120960977551547),(771,14698537099),(780,138553095626845),(787,139104060407995),(789,1139531665762771132),(790,120960976576539),(794,119860592648282),(796,1139531116543705242),(798,8486430115490425069607),(802,8523238031402606968974),(806,12618009843415447429145),(814,13893157019),(815,20268302378),(827,93469629595694),(829,15827788350986566361114),(831,1080962878159519856),(833,287236849531992808752303956010),(834,9298248983227028275317),(835,7158129430352400441490),(845,183631797149770),(846,12766142253354638237722),(848,15435874393),(850,16107044953),(851,3449209),(852,76473450488742895968469198),(853,76472970792326687528386754),(854,1139543212648267957),(855,986399381686542483),(856,120410617757883),(859,1135027516312469658),(860,114852675792886373922201692),(861,1966286),(862,131956831207521),(863,3481959),(864,563013732679901244),(865,102816485294234),(866,1058472920723611849),(868,3088695),(869,1094478076094660755),(871,127008023109834),(872,1089987120515678387),(873,1058448728514674830),(874,1360143716006092842),(877,1080983764853334109),(878,8590319658),(880,131953878376506),(881,1103507265045233832),(883,76473487395749536770449580),(884,8965991420966902775942),(887,31132053730108164335329322),(888,139104596893867),(889,139104396075240),(890,1139543212648317130),(892,963850593868234838),(894,4722834905063338852377),(895,3449143),(897,3416379),(899,1134987379708313724),(900,80273610948704),(901,837749804301860922),(905,8929066404872709161106),(906,8929215044004330766538),(907,3481903),(908,28521652262),(910,132502896591014),(911,16108003425),(913,78621524475950),(915,129205167038618),(916,14765744323),(917,11585073225236054728730),(919,3383607),(921,16980418780),(922,3449175),(923,9298240006267967250602),(924,819735405792378934),(927,8929070911221921120426),(929,113811198787734),(930,1058448728581857422),(931,113811266068650),(933,1747451636638908482),(934,16980418748),(935,1135006073687965820),(937,139100771729562),(938,120409073827982),(940,120409141239978),(941,102814740168794),(943,102816082477195),(945,132503769120943),(948,12214870070),(949,13892149319),(950,129207784136843),(951,4746653365566915461945481910894726),(955,927821796849270862),(957,15436095590),(958,102816149790859),(962,1966209),(964,132506654736553),(965,1058449279075868826),(966,16913219677),(970,1058466323519676623),(971,127007485706375),(972,16174678121),(975,32040223946947669793529866),(976,3449203),(977,12416630957),(979,8486322025257252274310),(981,139100771729578),(982,93696068076206599713513494),(983,1139543212648358115),(985,8633913992245169733770),(988,132503567728809),(989,118211392684167),(990,1094495119531794579),(991,102816753819802),(992,1753177),(993,132506990731433),(994,118761685803158),(995,1695939),(996,1094477525197996179),(997,8486484158686758821927),(1000,1058466323385409690),(1001,108202698242195238399959087),(1002,968387732895555719),(1003,13893157039),(1004,16913227971),(1005,604185469818179189645885489330),(1006,1094478076094881962),(1007,129207314800775),(1012,8670987648019868237962),(1013,118211393175753),(1015,1094478076094881946),(1016,76171219020333934464827560),(1017,1035941725963935914),(1020,127005338452137),(1022,1135039609732268201),(1023,851283146125410358),(1025,6442917943),(1026,103366643761299),(1027,1360145915297783846),(1028,12214599737),(1029,1058466322848465038),(1030,120960977617083),(1034,14430101639),(1037,16175136943),(1039,1396146123604959254),(1040,16175169711),(1041,129207314800782),(1044,1103514961828012178),(1045,139100771664026),(1047,3984978658960616013862),(1048,10335928343),(1049,1139543212648317098),(1050,13893189807),(1052,873796744135131270),(1053,13208332681418425950255),(1054,118205889552480),(1055,139102986346675),(1058,13825351776),(1059,16107815008),(1061,139100838338653),(1062,990912328639144083),(1063,7158124910807975280774),(1064,3481963),(1065,118211392954503),(1066,3947873480190435123238),(1067,139104060407989),(1068,130303873360014),(1069,842269349196808334),(1070,1058470171944542378),(1071,11437499272096421175334),(1072,1080932637562347579),(1073,8633913992245169840270),(1075,120410684416142),(1076,117659959222411),(1078,1035927976296177703),(1080,9298240006267967209642),(1082,1026919682966675598),(1084,8412526042313250930856),(1085,7158183480145401471146),(1087,1139543762470928564),(1089,873797845257437327),(1090,101716571013289),(1091,986406528444915883),(1094,133054732320865),(1096,118209245298823),(1097,58639839069350577686372486),(1098,85221144526906),(1099,6510288924),(1100,119853277724761),(1101,16175128745),(1102,16980517037),(1103,16913121404),(1104,1687747),(1105,7600842269375960531078),(1106,62266837853094002950226054),(1107,8486321992267675230262),(1108,9335151511563211866284),(1109,626471413208682846405227020459),(1110,13825220632),(1111,71032730812578761746538634),(1112,1058470170803527855),(1115,96768768532615),(1116,139100771778736),(1119,1139544862318485692),(1122,2064513),(1123,100061531529270),(1125,963883576465236046),(1127,96768768655499),(1128,64986920929199874894807174),(1129,8634058125027780444298),(1130,138552559222877),(1131,1103511113872875695),(1132,1085467577835462710),(1137,103366308266157),(1140,8744810635517526139046),(1141,130305752514731),(1142,139104463233197),(1145,11437733490063571353655),(1146,16175112368),(1155,103372086783084842814472214),(1157,139104395591853),(1158,8412566580757278351528),(1161,1139543212648267963),(1162,139104396075184),(1163,13651113095330339184727),(1164,124806650757288),(1171,120410617364555),(1172,1058472918575866025),(1173,11437499272096421175318),(1176,1974501),(1178,96768767647783),(1179,8633913996085943459883),(1180,981864992377716829),(1181,98967590600800),(1182,4888640139938535766528438799007911),(1183,4746653355894328173782950527434919),(1190,139103456174248),(1191,1914089222441812010),(1192,1058466873409659027),(1194,13892968523),(1199,132506654941360),(1200,132503299317935),(1202,8892366571509669748870),(1203,1139544862251368629),(1206,8855491099955487432747),(1208,139104396075177),(1209,139104395657389),(1210,1139543212648358057),(1211,138546787393625),(1212,102261091672122),(1215,1035883995898519639),(1216,1135024762163830873),(1217,71032730817082911062605962),(1221,14564303048),(1224,139104396050605),(1226,1080994214576505000),(1231,138544975421529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ee06a80df0ced 0x15ba0cac013009d 0x46c17585ef00e2 0xabc218804e83a7) (w 0x76e1e3834e83ab 0x125c2c283310c69 0x1cbc3d682ea83ff 0x11b429c420789be)) (q (w 0x90645385f0846f 0xefa132c1110da9 0x1ba42eb427f86c2 0xa2610087ee850b) (w 0x192a148c2010fb9 0xd9432d8681122e 0x7c1c3429386d6 0xab627382ea803f))) (q (q (w 0xade002803f06e1 0xeea15dc2a90b15 0xabc24441c18382 0x936023824c857f) (w 0x16aa163c97f0cd9 0x5a443a80e30522 0x3c2071c11f0e8a 0x20f422040f1888e)) (q (w 0x142c25c86a70f82 0x140407885e91006 0xfc41ca8013118a 0x1bf42b640f1888e) (w 0x76c31b42c98bd2 0x1cdc1af41db8cde 0x57a0e0c11f0382 0x852169c0ed0082)))) (q (q (q (w 0xd1402482710f12 0x203435882810372 0x15d20dcc82b0eb2 0x1a643398665065e) (w 0x1c05f81b91056 0x16c056808f001a 0x4c368818d011e 0x19cc198857480b7)) (q (w 0x8043ac85950cca 0x11c436e405b80b6 0x176402d81070ce6 0xbf40be405b854e) (w 0x1a6410284a8817f 0x15d419883390cca 0x16e2ca805b0ce6 0x18320dcc4710ce5))) (q (q (w 0xcc42ca421580ae 0x199428e84ff0692 0x1e7a153c6730372 0x125c16680cf0002) (w 0xcc429f857d054a 0x147427986810b2a 0x1b54218868a8003 0x119c25180010222)) (q (w 0x199432a80130bea 0x16c30685d9054e 0x19cc01c86730372 0xe601c86728003) (w 0x90c2d5838d08f1 0x401c864300b6 0x19cc23882148003 0x176402d80010d22))))) (q (q (q (q (w 0xe612f84c08003 0x3c202dc16902b9 0x6bc14d40cf82d2 0xc040b940f182ba) (w 0x40b4847a82e7 0x6e6210845c835f 0x3f606380fd0391 0xfc210ac329092d)) (q (w 0x223415486950a02 0x1f52000c001035e 0xe241f841af84e2 0x60008672854f) (w 0x2166c3e90a81 0x105436042df8856 0x3f607e83f085c3 0x77a171c42d0001))) (q (q (w 0x7720efc46b03fa 0x12bc245885f126a 0xcb43a541dd82ee 0x18b421e42f38656) (w 0x61217dc1770056 0x1d610481d700ea 0x2a402086e90ea5 0xf420f802c8603)) (q (w 0x1d340b180fb03d6 0xc040ae4163840a 0x16c443d811d02c6 0x160a0f5c205042e) (w 0xc060f688850522 0x58c0ae80471141 0x81410b874d0602 0x4c3d1416383d6)))) (q (q (q (w 0x58e102821702c6 0xf4148841f1155 0x58c0b4816502c2 0x88c4584163840a) (w 0x2dc14d4227844e 0xc7413c80a9051a 0x8143c5876d1162 0xe3c16e429180aa)) (q (w 0x47c0f6878b005e 0x2a4369402f840a 0x16ac01780bb01da 0x7b440282270522) (w 0x814454878b023e 0x1aea017c16902c6 0x9b412542dd82d2 0x53c16e82050e9a))) (q (q (w 0xf401784bb02a2 0x125a017c16902ca 0x54630e814f88e2 0x23c0ae80ed109d) (w 0xca43e081510152 0x1d43df81a500aa 0x4c0d0811f023a 0x8140b1802f042e)) (q (w 0xbe0b18013086e 0x58c017811700f1 0x11c42b6402f8026 0x4c09988e280eb) (w 0x26544714079840a 0x31c10280130c4e 0x125c0df85e88267 0x4cc19487c10f0a)))))) (q (q (q (q (q (w 0xbc009804f12e6 0x81403c81ed02e2 0x229203cc0130f46 0x157445c41338046) (w 0x814009873f0342 0x107c0c0802c82a3 0x19c41cb82c8805b 0x58e3c2886d0cda)) (q (w 0x7ba0dfc405086d 0x152125c2050cba 0x92c10a8013037e 0x6c0b187850f82) (w 0x6fe009804f005e 0x92e15486db06a9 0x8f417684df09ee 0x58c3c287c1037e))) (q (q (w 0x4c027802f0036 0x9c41398128837f 0x6fc04b87590032 0x1e143e08079040a) (w 0x13c017801b02c6 0x18c01141bf8026 0xac407481290176 0x25c254875904ba)) (q (w 0x15cc03885f284db 0x58c0df82a90563 0x4c027802f0036 0x15a401e41638d76) (w 0x8140098437005a 0x26a0b1c16300f2 0x25c3ac801904e2 0x10ac00080eb0bce)))) (q (q (q (w 0x1e401782050afe 0x11c40b1804f118e 0x6fe00985e30026 0x17a2164c6e70839) (w 0x17a20dfc013037e 0x10ac00087690b0e 0x1a413685e70afe 0x1e410285e3037e)) (q (w 0x177c2cd816306ea 0x4c017804f118e 0x25c3578136837f 0x6fc00985d284db) (w 0x81c0a38054837f 0x11c40e6844b0826 0x1564075856a828f 0x244a075c14708e2))) (q (q (w 0x7bc20e8085062a 0x12bc27681b102e2 0x196427484e1055e 0x13c0758803120e) (w 0x4c03c802f040a 0xb400087c1037e 0x26c1db849081d7 0x12a43ac826d033e)) (q (w 0xbc102802d01d6 0x226c01e40eb80f2 0x3ae0b1807901d6 0x1d3420e821500dd) (w 0x214284856a828f 0xca40cf81ef0952 0x40a38913117e 0x11c444d803d005a))))) (q (q (q (q (w 0x1f0407580710ada 0x1e40178205009e 0xb60df81630026 0x3ae2b68071120d) (w 0x147427384ff0496 0x1f040df8013009e 0x116a0a3c02d0f0a 0x9b431c83b70a32)) (q (w 0x5440a380970952 0x1e401782050592 0xb60b1842b005a 0x17e02f84051051) (w 0x13a03cc2a909dd 0x50c09f414780e2 0x546218877a827f 0x6820b1c0130ed1))) (q (q (w 0x144417a41a1885a 0x1dec16a80df06b2 0x4204843101c2 0xf4037842d033e) (w 0x1e140b1816d02d6 0x1d643a687ab096a 0x20ac053802d040a 0xf609f8107118a)) (q (w 0xb401e81a11171 0x41c00988c5040a 0xd643bd403d827e 0x10b421883ad0002) (w 0x1274033845b0782 0x37c0a8406f828a 0x12d4462876900de 0x4fe0cf8013007a)))) (q (q (q (w 0x4c3b4807100e9 0x12c4009813f009e 0x78a09fc16d02d6 0x1c0c0418109013e) (w 0x6c425684a70926 0x200c2c580750f82 0x5c401684710c06 0x12d446280130ed2)) (q (w 0x1dec218813f007a 0x1da409f847501be 0x27e0b8803d0026 0x1e12084c3730dc5) (w 0x8242cb409f813e 0x4fe0cd80130316 0x8f41c984770ef5 0x139c1d682ed06ae))) (q (q (w 0x12ac25683c110a2 0x40c07d81b107da 0x1d40eb87c100e2 0x4c02781c70ed2) (w 0xf40a1813f085a 0x27c10b819b02e2 0x27e4628785096a 0x10ac3bd80df10a9)) (q (w 0x8140c58769027a 0x6740fa81710026 0x27e04f84b5118a 0x1b5207dc1770ddd) (w 0x10b402741038946 0x6e20a2c001027f 0xf54258823b0416 0x12c20a8c73307ae))))))) (q (q (q (q (q (q (w 0x117c1f788570276 0xfc41b181528277 0x12c41cd82470066 0x226c09d83d702a2) (w 0x20a8c7c70026 0xf0401983ad06b2 0x5b40b5813b0962 0xe043b580f68277)) (q (w 0xfc41f783950782 0x127c033812d0276 0x1dec06f814d093a 0x1da425a803d02a2) (w 0x3de24c8013118a 0x107209dc4710c39 0x73415f4151840a 0x1da403a87c100e2))) (q (q (w 0x12c20a9c013009e 0x1ba0b1c20d0416 0x37c1ac86830826 0x12d401e84310ef6) (w 0x4c462876902c6 0x66e1fa843680df 0xe4a0d0c01300de 0x7e41cd824701de)) (q (w 0xcfc01a874d0476 0x1bc0d08153099e 0x50c00983f506c6 0x58c07b813b0932) (w 0x40c274406f918a 0x107c3ed82ab05d6 0x1f0415980710962 0x10ac216877b009e)))) (q (q (q (w 0x4c3b4809f007a 0x3be46280750276 0x1bc09e80610839 0x50c00980ef0002) (w 0x1864628163013e 0xb2037c8ed0839 0x99c2ad40ef885a 0x40e0b683ef02da)) (q (w 0x54e06f8359105d 0x18607b810300c1 0x4fa07bc16d0941 0x1da424f812d0fa6) (w 0xfcc0a683950026 0x1f0c3bd80df02da 0xf403080130ed2 0x4c07d87688207))) (q (q (w 0x3ec081800081f7 0x4f40fa87c30ef6 0x231401e80f7040a 0x13c3cc87d281ef) (w 0x53424f812d085a 0x37c0b68061007a 0x1dea07dc0130ed2 0x1dea07dc0fb1136)) (q (w 0x3ec00081530f12 0xf40b680f70782 0x3de0098769096a 0x104415587c10235) (w 0xe544c884b1083e 0x4b4216804f0fa6 0x534000849f0e6a 0x13d43bd80df02a6))))) (q (q (q (q (w 0x12d4030809f007a 0x231407b80130ed2 0x3402e88a281f7 0x2141938137000e) (w 0x4f4000817703c6 0x10c4267802d0856 0x19c1d7825f04c6 0x50c0a4849d0e06)) (q (w 0x12d4030828d007a 0x3ec46280130ed2 0xca40ea831281f7 0x98c000801308be) (w 0x4ec29680d1099e 0x5ac25884b504a6 0x1a0c09e410382c6 0xd6422d8413083a))) (q (q (w 0x27c0a181030ef6 0x13b40098769096a 0x401e8149093a 0xf040b584b10a5a) (w 0x3dc0b1806101f6 0x3ec1e083ef118a 0x8341058274807b 0xf601e878480c3)) (q (w 0x1bd204fc4310059 0x1bcc11d8287070a 0x117c45f82d90276 0x25d40b183cd0e9a) (w 0x94c462803d0f0a 0x1e1401e88c5079a 0xc7418b84ce81ef 0x12743a984ed010a)))) (q (q (q (w 0x5b436a8109024a 0x245445f832902d6 0x4c3b4814308be 0x41c07b877b079a) (w 0x1e1437a825f1066 0x84207dc03d118a 0xf40a180fb040a 0x253207dc8c50f0a)) (q (w 0x1e1401e88c512e2 0x14b4259410381f6 0x3ec2d58103122a 0x1e1446283cd01ee) (w 0x20843c2403d807a 0x207bc03d0036 0xa8c038813d057e 0x1da4027802d0f82))) (q (q (w 0x133c21880750026 0x4ec11d840b05a2 0x5a40e388f5122a 0x1d8c0d2896107aa) (w 0xf400d83d70962 0x5a44af80f70f0a 0x11743c2803d0036 0xf5c2588763034a)) (q (w 0x1e1401e801b01ee 0x4c49f88e880eb 0xbd207dc03d0036 0x4c07988b70052) (w 0x40e01e801b02d2 0x23408180a900b5 0x3bc3a980550596 0x69403a80fb005e)))))) (q (q (q (q (q (w 0x1d8c09d84b112c2 0xf400d8169122a 0x1ee43c280f707ae 0x6c3c281690ec6) (w 0x41c13f402f807a 0x3be200800080eb 0x18207bc9150f09 0x3dc030c16902ca)) (q (w 0x3de017803d0036 0xbc01e80610035 0x1e1407e816280c3 0x3dc01e801b00c2) (w 0x1ff2017c02f040a 0xbc462403d8f72 0x1863e48000805f 0xc1c225884b092d))) (q (q (w 0x60400040f7805e 0x3f61fa842481f7 0xd8a081c6e90001 0x101c000411b87ea) (w 0x4de1fa818c824b 0x111209dc02f06a9 0xbc21f413d805e 0x5260178440827f)) (q (w 0x20a6c2c50001 0x103c00041538586 0x5ae017844c82c7 0x16aa0b6c3f50315) (w 0xfd42de418187ea 0x63601784be8317 0x11f20d0c02f09f9 0xbc23341b1805e)))) (q (q (q (w 0x6fe017850a8373 0x14720eac02f0a1d 0xbc29241e3805e 0x65e0178196840f) (w 0x1c52104c02f0a51 0x1ef4000420d87ea 0x8561fa84288423 0x1c4a026c02f0099)) (q (w 0xfd40d3424787ea 0x92e1fa82ca834f 0x2129c02f0a8d 0xfd434242638d96) (w 0x9b61fa887e84cf 0x20c2c3f50309 0xbc1d441138226 0xa1e01782b484eb))) (q (q (w 0x1542151c02f06cd 0xbc09842b3805e 0xad601783488263 0x1cfa15fc02f0aa5) (w 0xbc2d042c387ea 0x63e1fa818e858b 0x79a068c3f501a1 0xbc28241e7805e)) (q (w 0x4161fa81048593 0x982165c02f0971 0xbc00c426187ea 0x6261fa81888033) (w 0x5d203ec3f500f9 0xbc1fc417587ea 0xb5626a800085a3 0x26a175c02f091d))))) (q (q (q (q (w 0xbc015409b87ea 0x9601280008057 0x48a12ac02f04a9 0xbc07c412387ea) (w 0x3261fa80c881f3 0x14201ac3f50069 0xbc21e4051805e 0x32e065800085db)) (q (w 0x20ffc02f03fd 0xbc2e740338066 0xc4e01786b88603 0x218ac02f0895) (w 0xbc0ed42898512 0xa4e1fa829283b7 0x15a142c2850001 0xbc17d4057805e))) (q (q (w 0x7ae0f58000805f 0x1ba075c3f501d5 0x4bc000406f87ea 0x4be37f81be8003) (w 0x116a17dc1af0d75 0x104c33a88a910b2 0xc141fd81df03ea 0x7541ac8177058a)) (q (w 0x19c417d866f05c6 0x25c301858b010a 0x19b400985e91122 0xaa0efc0410862) (w 0x5a434382e3020e 0x187404b860303be 0x224404280130bd2 0x7460e885f283bf)))) (q (q (q (w 0x154125808d05e9 0x7ac43c88b9034a 0x22440b488f50fe2 0xa42d880e501da) (w 0x214c35d800b00f6 0x2c02d86ba8017 0xa42005c04110a6 0x7b41b0837700be)) (q (w 0x47c3a2821302d2 0x224402084350016 0x5a43d581c08017 0x24c34380bb017a) (w 0xa6113811f011e 0x9bc49481810509 0x89c2d8836d1232 0x17e08f80290d86))) (q (q (w 0x5a438e843112c9 0xa4415805f0382 0xa6009800b023e 0x17e117830f0f89) (w 0xb24046c1b109ed 0x221c171818f01cb 0x226c0808541008e 0x4c0fa890d07e2)) (q (w 0x75a080c16911ea 0x4043b187b90f7e 0x382080c1690026 0x1ee428340e181fa) (w 0x20ac45c890b0f7e 0x4060b488f50202 0x11c3a182b711a1 0x4c35d800b05ca)))))))) (q (q (q (q (q (q (q (w 0x78a080c4310202 0x3820d2c3330cf6 0x4c16180b9045e 0x29c02f40e1840a) (w 0x1c1c07080c50456 0x1d6c0b38085034a 0x1ddc0148017012e 0x23c005809302aa)) (q (w 0x782005c2e30202 0x22c19981fd04ea 0xec09087a68053 0x44c0af4005800a) (w 0x20c40d9892b01aa 0x17e0d4884f012a 0x2561038359129d 0x53a053c2fd0cb1))) (q (q (w 0x18040a740e18652 0x5dc0c641018c06 0x4860bb83008227 0xbdc2bf80d30bed) (w 0x17a417b80e082cf 0x25421885ee81c3 0x12ec46b81070be2 0x154313818b0782)) (q (w 0xcec261816e834b 0x3d418982e1067a 0x3d440d85f281eb 0x177c2cd85eb0be2) (w 0x5aa07ac3950bee 0xfb40b5c1f50782 0x7b20b7c1690ec6 0xfec49481710ffe)))) (q (q (q (w 0x5bc0e083570302 0x4fc1ca80f5023e 0x71c29b85430f42 0x105424281b1037e) (w 0x15fc17b81a50bee 0xbdc0a740f581c2 0x15fc17b80d2827f 0xf441ec815082df)) (q (w 0x107412d81d0834b 0x67c1e081a5019a 0x15431384130316 0x17b40b785f7040a) (w 0x17bc2f482f70bc2 0x38607080f50862 0x262a07ac10704a9 0x364147416f8462))) (q (q (w 0x45408684190166 0x90404a80530756 0x1e84096859b0bde 0x136c1038851037e) (w 0x17ac3a581990452 0xb6c21883a30bbe 0x96c23c829e80a7 0x17b412b80530be2)) (q (w 0xa7a029c5e70bc2 0x17842f6879504b6 0xeac44d8240812b 0xc3404a85f10b82) (w 0x1164355820b04be 0x8ec16b82b908ba 0x8541e0816f00a6 0xcc419b83350bce))))) (q (q (q (q (w 0x53c42885f70652 0x17842f6820701a6 0x17a407085dd05ee 0x5a415340538afe) (w 0xeac49b82410036 0x17c412f88eb075e 0x119410640958782 0xb41038851012a)) (q (w 0x17cc184821500a6 0x179c19480530552 0x17a409f857f0662 0x6fa029c5e902ce) (w 0x81a04ac2490e6a 0x8cc32c40b38d7e 0x386005802c81b3 0x5b200ec2af0039))) (q (q (w 0x3ac2f4410d833a 0x13c0df81ff0e6a 0x4fe15781e6822b 0x8220b3c1bd0ad9) (w 0x734242416f882a 0x1c404a86670317 0x12140d682ec833b 0x15dc1578095082a)) (q (w 0x24aa04ac55f0ad6 0x17a430181a580e2 0x7463d081be835b 0x18da0dac12f0369) (w 0x4ec07541e79196 0x1d7a075c4e709fe 0x113c49d41eb90d2 0x39c133874f0b1a)))) (q (q (q (w 0x7d4100821302ba 0x23c02380590f82 0x10cc0f581f902aa 0x55601682dd00b3) (w 0x4520f5c0590d75 0x19143e0807f038a 0x5540ae874501da 0x166009802d00b2)) (q (w 0x2a43c487bf10f1 0x3b60b488f50ec6 0x23d4076889b1219 0xb402c81eb02d2) (w 0x3b609781b280b3 0x1c7a08ac0590035 0xb420aac66b1262 0x7c03f41c5820e))) (q (q (w 0x7e178801300ba 0x21b203fc11105a1 0x37c129407980f2 0x5e39c84bd002e) (w 0x2540ce835b0bd1 0x6760aa823a812b 0x9120f5c1550815 0x554355420182aa)) (q (w 0x82e0aa88788413 0x141a106c15510e9 0x554004421582aa 0x49e0aa81268013) (w 0x6a071c15501c5 0x180c337816900ae 0x11cc0fb81fa82ab 0x5dc04480870a46)))))) (q (q (q (q (q (w 0x21e06b80dd0242 0x186c2d6886d05be 0x6c00985e90cd2 0x376038881e81af) (w 0x6c33780d7100d 0x35e2c581b90946 0x233c018883100e5 0x13a039c12b0022)) (q (w 0x217c06e806502a6 0x35444180ab0152 0x1bfc039815902b6 0x82c4b081a3037e) (w 0x71c07f856d0042 0x35c00985e90c3a 0x512032c1550c06 0x7d40ee81b300e2))) (q (q (w 0x6fc0dc86ff1006 0x4c2f4815901aa 0x35c032856d042e 0x3b2032c60302aa) (w 0xc441880d51006 0x1940958011119e 0x180c06b80130bd2 0x2112008c02102aa)) (q (w 0x93402740218e8e 0x57406a81b300e2 0x1bfc2b68847008e 0x19600985e9037e) (w 0x3cc0d987bb028d 0x2114023815d01aa 0x6fc37f856d00ca 0x4433880130bd2)))) (q (q (q (w 0x1cc0104065818e 0x17a40df86ff00ca 0x8600886710026 0x17a032c011108d) (w 0xa432c81a903be 0x17a430e800b0c06 0xeba014c0470026 0x3540af810712aa)) (q (w 0xa402780710366 0x1bfc245854300ce 0x6e40d881d509e6 0x19d427281e3037e) (w 0x15b42c580130bd2 0x2014c66f008e 0x44010820d0226 0x13c01680710c06))) (q (q (w 0x11c2b680130bd2 0x1bfc47988628003 0x5dc0c681bf1062 0x4171800b0c06) (w 0x602380130bd2 0x4014816901e1 0x2b2000c013008e 0x196404b827b0b7e)) (q (w 0x5a402d80cf0efa 0x19d435d80010022 0x435d40218002 0x53402c819a8053) (w 0x2c32c827b0b62 0x1c240148011019e 0x8401d80410152 0x4009861d0cea))))) (q (q (q (q (w 0x8407080648043 0x4c40440018002 0x11c07840018002 0x87c2b2402182d2) (w 0xb7c014c1d1043a 0xec04f85f88077 0x18bc0b785628077 0x87421886150076)) (q (w 0xe5440d403b85be 0xba426f8537027a 0x186c10e821905fa 0xa402dc2e30c2a) (w 0x6dc166881a8053 0x6ac01485f9023e 0xa601d805b0302 0x86410f80b30705))) (q (q (w 0x188401485c301be 0x7342b140298076 0xf2c1d540298052 0x81c096885106fa) (w 0x189410f8219037e 0x86c01d86210052 0x864059859c8053 0x18840148629043e)) (q (w 0x4c2ef40298076 0xb433a40298052 0xa7417782008077 0xae4104405b84e2) (w 0x20fc09b405f833a 0x216c361800880cb 0x3a2039c11f01b6 0xc1c0a7407b80f6)))) (q (q (q (w 0x2ce163864e8157 0x98c402835901e9 0xac40dd8018818f 0x1a2200cc67105b6) (w 0x23415a40cf8566 0x53404883230652 0x23617186710ca6 0xca433881bb0275)) (q (w 0x2440d884f70646 0x4ec33840d780c6 0x1a6c17a40ed85ee 0xc8c12f832901da) (w 0x135c0488641064e 0x35c0d881e309ee 0x1c00680151072 0x116c08240d780c6))) (q (q (w 0xeac21a83c1021a 0x2144182832704be 0x1a2410381d506b2 0x1a3c04681710862) (w 0x18c04880d70046 0x2340c8819a81db 0x259c430869681e3 0x3ce347860b0a46)) (q (w 0x3cc07ac7430035 0x5c4078843302da 0x1c00680151072 0x18c04880d70046) (w 0x14c206bc0ed011a 0x4a416180ed83ea 0x6842b940f18d2e 0x31c34484310ca6))))))) (q (q (q (q (q (q (w 0x23400680f10406 0x244011868f0be6 0xa542a2839281e3 0x39e0b280e702ba) (w 0x97c07380c70d11 0x19fc07680c78d1e 0x124434b80f10b62 0xa0400a81710192)) (q (w 0x97c0c1884d0652 0x46c06b817f064e 0x23403180910046 0x20ac2ff84908193) (w 0x21c40e2801a81cf 0x60439380e70382 0xc9c04684310d12 0x32413d81830be6))) (q (q (w 0x35c0488063001a 0x3400a813281cf 0x47c076c063000e 0x244031800d04f6) (w 0x3b604880ec81e3 0x3b41dd89290301 0x1c9c33f83e101e2 0x9ec140817f011a)) (q (w 0x3240488063001a 0x1c5c32f406381ae 0xb403140ed840e 0x452031c0e701ae) (w 0x2440a181f3022e 0x3f206bc063011a 0x39e064817f05b2 0xa5c11e81bb05d1)))) (q (q (q (w 0x194c04883270556 0x1d0c2d740f189ce 0x69c44940f380ba 0x5400380d70e86) (w 0x9c4079884d011a 0x12a06bc09101e2 0x3cc42680d701ce 0x24400680f104e2)) (q (w 0x122c0ab40d7811a 0x1a5c29983bd03fa 0x7ac1ff85930312 0x260c3628357033a) (w 0xaac046860b001a 0x39e00a8319057a 0x39c078c0570d1d 0x6c046860b02ee))) (q (q (w 0x201c043859281fb 0x16dc2f980d70c16 0x10c4347801b0cfa 0x23401182070e2e) (w 0x78c21980290122 0x1124231869681ff 0x104c12f83af0782 0xaac07e82ed064a)) (q (w 0x81c0fa885101fe 0x1a3c4b685230862 0x23430581770122 0x1b3c07340fd8036) (w 0x3f44a882710046 0x23430581770122 0x174048874281cf 0x9c4009801880bb))))) (q (q (q (q (w 0xb04329809101e6 0x6c07380ce8033 0x6a067c01900ba 0x10cc2f940e781e2) (w 0x39c4c180cf0302 0x64305805d001a 0x25b40764019811a 0x24400c80230036)) (q (w 0x1ecc06a81b480bb 0x343a1804700d2 0x17404880190046 0x176046860b02ee) (w 0x17602e80130be5 0x3240d380c70211 0x213404680230236 0x16c40488019064e))) (q (q (w 0x14c200ac05d002a 0x6442681f50652 0x7bc3a98697011a 0x5602e8091002a) (w 0x18e0d380630095 0x1a2414381070eb2 0x2134347800d01ae 0x78c02e832704be)) (q (w 0x24400c8023002a 0x3403140c7811a 0x8c0468015109a 0x7c400c809100ba) (w 0x1a241ac8255020e 0xc9c12f80c70862 0x64011868f00ba 0x1aec00ac08d0122)))) (q (q (q (w 0x8e36d813a8033 0x19c436d86a5029d 0x37c06e40198032 0xe014800280bb) (w 0x132031c0290985 0xa4263404d8052 0x31e0148130811b 0xbca04ec0290139)) (q (w 0xa404340c98052 0xfe01f84c88053 0x91a043c01311b1 0x4c0c340cf8026) (w 0x2de05b807281ab 0x162037c20500dd 0xb6c07540598016 0x181c4a8826a81af))) (q (q (w 0x37e1908607017a 0x6340f183f70559 0x39e0e68071062a 0x37a075c719040d) (w 0xaa06fc7df04e2 0x41c07640f1810a 0x3ce0a080b881db 0xac17182b50df1)) (q (w 0x78c27f80130e72 0x97439480850652 0x41c358870b0e12 0x3f605c8223044a) (w 0x158207fc37907f5 0x183a084c979026a 0xaec2c9410d8316 0x46e03481b28227)))))) (q (q (q (q (q (w 0x15e33780570c05 0x4c60b4893d0391 0x734099c7990595 0x1a3c2b880130be2) (w 0xc1c154868f02d2 0x43c0f041358ae2 0x3dc30481f50112 0x1a4c381800300aa)) (q (w 0x7542098329011a 0x16cc18a814f01a6 0xc1c09a801b0cf2 0x17c4035806d0b22) (w 0x632001c5710026 0x18c29a841b0326 0x15c40018055839a 0xcd433c80130be2))) (q (q (w 0xc542c88339066e 0x4c2f88571060e 0x1ae2b88307029e 0x1caa036c0ab0ae1) (w 0x1c0c04180a1014a 0x24ac25684a70926 0x182410280f68107 0x1b419c86930106)) (q (w 0xc1c2c8800300d6 0x4c2f88571039a 0x1ae08b801a8007 0x6a036c85b0035) (w 0x1cc00d408381b6 0x7424a80c880e7 0x760f1814f09ce 0xfa044c78d029d)))) (q (q (q (w 0x7ac06f403f808a 0x28619480de811b 0x17a052c1db0cb1 0xfc411405f8fd6) (w 0xc0c0634015802a 0x6c42a1832f0216 0xf3411c808c807f 0x400d408d84e2)) (q (w 0xe001866e818f 0xfa014c029100d 0x97c02f403f882a 0x90403e819b0762) (w 0x32608380f080bf 0xa60dc84a30051 0x1aa425282310469 0x3c64bc810081b7))) (q (q (w 0x66c121804700b5 0x20d4121405b8302 0x5402181748203 0x181c15480190992) (w 0x15844bc810c802b 0x1f44064827e8033 0x34c1fe40c984e2 0x9c4080410b8f82)) (q (w 0xac12f80748203 0x225c44c808b049e 0x1d60f184f30f82 0x3c2011c2a90045) (w 0x78c27f802300ea 0x15ac0e681a480eb 0x25dc2aa848c821b 0x45e21886a0821f))))) (q (q (q (q (w 0x1362c485790099 0x65200ac01500e9 0x4c02d84310342 0x121202dc60302ee) (w 0x60421888030f82 0x15b402d86750202 0x21b4391817a80b7 0x217c0ca84310cda)) (q (w 0x180c0bb88030342 0xac08381b9095e 0xa342b686030026 0x54301805b01b2) (w 0xae378812a802b 0x16e023820d0e8d 0xac02d82650035 0xd641fd841312ce))) (q (q (w 0x6fc3d081b90946 0x10c435e81770c0e 0xae00a86e10006 0x2440548797109d) (w 0x44419186bd0036 0xfec01782ab06b2 0x1ca42e0841305da 0xd43e0814f0652)) (q (w 0xc37081770056 0x181c00a81bf0f42 0xbe41a801a8057 0x22c127812104be) (w 0x13cc0788899112e 0x13fc015802303c6 0xae00a800303c6 0x5dc21882a90209)))) (q (q (q (w 0x1e8408980190216 0xae00a802b037e 0x162c00080290035 0xac33486030b5a) (w 0x5635d80150006 0x1f040a780a10045 0x540f184ff05c6 0x1a9406940238d76)) (q (w 0x1f0414c40298d2e 0x200c338866d05c6 0x8e00a802305be 0x8b2015c2e30f81) (w 0xca436d85c105c6 0xc540a786410826 0xaa42b986a50542 0x164a02dc023002a))) (q (q (w 0xa602d82a90052 0x56014801505bd 0x5400080570035 0x13ec01b40018046) (w 0x3bc27188be802b 0x8e1e680150302 0x32408740298002 0x5dc4bb88970672)) (q (w 0x1e3201bc1b90916 0x13fc09d832901be 0xdc3e0405783c6 0x267c15f403780ae) (w 0x13fc01b805b80a2 0x14201bc01903c6 0xdc17187c100ae 0x24407940298052))))))))) (q (q (q (q (q (q (q (w 0x1f44121885d035e 0x79a03ac28d0c0e 0x52028c0510542 0x213c121408b8f5e) (w 0x2a44058251071a 0x1f640bc86b70122 0x432048c2710c0e 0x13406b84ad027e)) (q (w 0x6421881950f82 0x186414682df06ea 0x4014808b0122 0x13dc0bb82e68033) (w 0xca420982bf0212 0x25341ab86ad117e 0x22744ba80151232 0x64000802905be))) (q (q (w 0x5601482df006e 0x734099821301ed 0x66000856112f2 0x952014c1690e8d) (w 0x1e841ff82ab124e 0x3dc2b74037837e 0x2140fa803706b2 0x6c08881210a46)) (q (w 0x2274303812b0052 0x4c010403782ee 0x48413281ce8043 0x6401b80210036) (w 0x400181b90946 0x1c402a4037802a 0x163c2b78335062a 0x14dc14182a300fe)))) (q (q (q (w 0x6c00c81b1029e 0x6540f287c10052 0x111c44e803705c6 0xa600080150006) (w 0x206c01e82590741 0x34a01bc169008e 0xf6307858112f2 0x34c346404d80fe)) (q (w 0x6c026858f0d42 0xa40008003006e 0x4c0984029802a 0xde00a8001113a) (w 0x148c13280a30b1d 0xc01b801b0242 0x13fc15f81b90946 0x542fe817703c6))) (q (q (w 0x74c2b340378052 0xaac06d404d8c9a 0x7fc1718195009a 0xafc19480370056) (w 0x4c0f184e709fe 0xae00080150052 0xde0f184ff00b5 0x1f02014c0290056)) (q (w 0x3442c4402b822e 0x28c00e835d0b1a 0x148c0ca830b03ea 0x8400d84310242) (w 0xa8c0a787c71136 0xdd4001828d0056 0x6c429b8015113a 0xa416f801902ee))))) (q (q (q (q (w 0x10c43e040198002 0x65432688ac803b 0x1f425284310556 0xafc194801d03fe) (w 0x78c27384ff0032 0x401482df002a 0x28c07385588033 0x10c40908523032a)) (q (w 0xb7c01081770036 0xc015803d029e 0x54014801906ea 0x5600c80370002) (w 0x1f0200cc0230021 0x604242818f00ea 0x162c301867503fa 0x3741bd82ca803b))) (q (q (w 0xb8c0ca87c102e6 0x6e427384af003a 0x200c336856d03c6 0x52200ec0190022) (w 0x5dc20a885f01fe 0x65411f81728043 0x15b4401802105c6 0x139c31b86750cda)) (q (w 0x14dc0dc84af03c6 0x740df87a10362 0x4200cc0190c06 0x1b240de40118116) (w 0x200c2188195035a 0x64008867505be 0x4c00080150ada 0x4608f801a8003)))) (q (q (q (w 0x6a00ac0450035 0x50c02440198082 0x860a18128803b 0x6a011c11d0035) (w 0x11c00d402982ca 0xf60b0801a806f 0x16ba020c4d10035 0x1f5c00d40458286)) (q (w 0x126343801a808f 0x6a026c8af0035 0x50c02540558ebe 0x1d60a182d48097) (w 0x6a03ec1430135 0x3c00d40098012 0x1fe0a18098801f 0x6a045c28b0035))) (q (q (w 0x1fcc00d4091816e 0x26e142801a8133 0x6a050c2b70035 0x50c03740a381c6) (w 0x2a60a1815080df 0x6a05bc4eb0035 0xb4c00d4005800a 0x2e005801a8193)) (q (w 0x6a02cc0590035 0x1fe400d40d181c2 0x3660a180ec8037 0x4c2f0808d0395) (w 0x17c42f485c50002 0x15a046c0010026 0x2342e285e9060e 0x4c2f8855f0bd2)))))) (q (q (q (q (q (w 0xcc4055408d8002 0x23406ec5e701b7 0x4c2bf85e90abe 0x21c1f8408d8002) (w 0x17c0cb8033072a 0xcd42f980630a6a 0x24dc1548329066e 0x17ac007830701aa)) (q (w 0x17842af857f0bd2 0x6c429b84f7088e 0x2341d181d500ce 0x17a406e80130002) (w 0x4c000855f0afe 0x1ce41ae8126801f 0xd415485f303f2 0x10c406d85e70c0e))) (q (q (w 0x17a400782df00a6 0x42f0855f0afe 0xce4055400f8026 0x157c2bf800f0bee) (w 0x171400980010bd2 0x600980010bd2 0x2007c76f0535 0x3ec000403383b2)) (q (w 0x460088000806b 0x2029c1030001 0x24c000405f812e 0x19e047800080c7) (w 0x2043c1ed0001 0x7bc000408d83e2 0x24e0f98000811f 0x2035c06b0001)))) (q (q (q (w 0x81400040238046 0x2ae1018000812f 0x206ac1190001 0x1d6c00040db83d2) (w 0x116022800081bb 0x206fc2110001 0x18400040e18eaa 0x38e22a800080c3)) (q (w 0x2067c0cf0001 0xcc44a40e79056 0x13602680008067 0x2036c06d0001) (w 0x15400040ed8f56 0x12e025800080ab 0x203ac0750001 0x203400040ef8586))) (q (q (w 0x3ce302800081e3 0x2041c0830001 0x48c000407f80fe 0x3ee188800081ef) (w 0x207fc2470001 0x24400040cb8196 0x40614480008123 0x204dc09b0001)) (q (w 0x28c00040a18142 0xb601680008147 0x2037c06f0001 0x121c00041038d86) (w 0x2a60548000820b 0x205bc0b70001 0x164000400b8016 0x41e08a800080b3))))) (q (q (q (q (w 0x2068c0d10001 0xec000409f813e 0x42613b80008077 0x22000c0730001) (w 0x32a004c06d0082 0x22c05b8053029a 0x1ac08082150052 0x2fc2bf40238046)) (q (w 0x5400440298bee 0x18408180930176 0x563b6804c8013 0x1061b58369046d) (w 0x11a026c00b0335 0x2029c0370122 0x6002809b0032 0x13d430380230011))) (q (q (w 0x26026805f0002 0x58c00c80fd0209 0x1a419180e100aa 0xbf40a780f90652) (w 0x4004805f004a 0x2c027804d00be 0x13400080c68013 0x14a004c05f0012)) (q (w 0x1182011c28d000a 0x24641e980b504f2 0x25340438035024a 0x2f400c80830146) (w 0x19c0248023002a 0x13400880050002 0x18ac13e40018012 0x234c005802f0162)))) (q (q (q (w 0xe40174005806e 0x53c27980a70386 0x13c3c6800b03c6 0x3d406d8005010a) (w 0x2c01b800f004e 0x40508099008e 0x1600080c70012 0x2400280d101c9)) (q (w 0x60098001018e 0xa42f4400585be 0x3e02c82de8013 0x85a008c00100d6) (w 0x41c01e80ab03ae 0x4008801b000a 0x16408040058016 0x160008005019a))) (q (q (w 0x403580c90185 0x14007806700c6 0x600084330002 0x1613681390309) (w 0x7141dd816b0119 0x2a40cf89668017 0x35403e400f819a 0x5605c80fe8023)) (q (w 0xd3200cc0d901fd 0x8200dc001003a 0x12c07f8137019a 0x5403b80ac8043) (w 0x8e07b8001003a 0x2012c86d01d5 0x7405640198032 0x52006c00d00ee))))))) (q (q (q (q (q (w 0x1c00c402781ee 0x13c3e08094800f 0x181c41c804a8033 0x4c01140298002) (w 0x2354298889e8047 0x74047886703ea 0x27c00c80f70036 0x400980270046)) (q (w 0x6e00980230336 0x400ec0d901cd 0x21b4401811a8047 0xc402d80ad0bd2) (w 0x78c27f80cf002a 0x400981b9095e 0x400684310046 0x33c0088014801b))) (q (q (w 0x62008c0130002 0x34008802d0026 0x1fc00c40118036 0x6c006802d0022) (w 0x4c00380130002 0x18c06c87e8800f 0x10c402f80010302 0x14077400d800e)) (q (w 0x1604b8013001e 0x1943e5869d0c79 0x214002806f0296 0x6e425181e309e6) (w 0xafc05240058026 0x3400180050f1a 0x421881e309fe 0x1c02f8067010a)))) (q (q (q (w 0x140168018800b 0x16009800700be 0x38a003c2710211 0x10401f400d81b2) (w 0x12341d1805712ee 0x20f4005400f8f1a 0x3c2f486750cda 0x60400981b10a86)) (q (w 0x604003800d07c6 0x4013801d0862 0x1e002807b0026 0xd1414a82cf05e9) (w 0x11407d81090502 0xa402580bb015a 0x2e03d80010c0e 0x6e425180790295))) (q (q (w 0x8f441d85d4801b 0x53c08b820f06b2 0x4c00181bf025a 0x2c3c6800d004a) (w 0x400384310046 0x8da001c0050026 0xeec133874f0782 0x30c49c80bd01da)) (q (w 0x2ec05c80c1018a 0x17c03380630066 0x1e0018005102a 0x24e400b876b062d) (w 0x19c031808501ba 0x10c402f81e309e6 0x40018007102a 0x602001c0050026))))) (q (q (q (q (w 0x1adc1308479071a 0x17a2003c02d04e2 0x1e340f1805701ae 0x13c1ba802b0017) (w 0xb400280070026 0x9a424d400d8006 0x27415780af0332 0xbfc17c82a50ad6)) (q (w 0xa4c0f184f31302 0x6ca007c1bf0f42 0x21b42b680710102 0x2c257800f0bd2) (w 0xe8c027828d0372 0x4003800d0f1a 0x140098003005a 0x4c434853a800f))) (q (q (w 0x1c01080008017 0x14001800b0026 0x200c0b3803a800b 0xdd40158009029e) (w 0x26009804f005a 0xbfc05982b30abd 0x94009804f029e 0xb402288d50012)) (q (w 0x40d8853709ee 0x140018013000e 0x15ac17f817c800b 0x13dc32c86670b12) (w 0x17c3c681b105d6 0xb40278005010a 0xb8c001c0130006 0x1e00182de800b)))) (q (q (q (w 0x10c05e80b910b9 0xc138882301be 0x36097805c8013 0x19b2004c00b0011) (w 0x142005c56d001a 0x17c004800d805a 0x1f04003800b0112 0x4002802d009e)) (q (w 0x3a403a40098026 0x17c006801f04e6 0xca43c680f101e6 0x1f04003800b029e) (w 0x24002802d009e 0x600180130002 0x13c2fb82ff01a5 0x157c2f48005005a))) (q (w 0x600980010afe 0x88c00040038442 0x64508000800b 0x140008003052d) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h55 h59 h60 h61 h79 h80 h95 h96 h123 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u15 := (R u79 Z724 79)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z1527 96),(R u123 Z2940 123),Z4055⟩,⟨(R u4 Z585 4),(R u34 Z1911 34),Z3328,Z4147⟩,⟨(R u82 Z1009 82),(R u60 Z2233 60),Z3763,(R u82 Z1009 82)⟩,⟨Z1268,(R (R Z2619 u55 55) u59 59),(R Z3945 u78 78),Z1268⟩⟩,⟨⟨(R u65 Z126 65),(R u98 (R u65 Z1689 65) 98),Z3010,Z4091⟩,⟨Z678,(R u40 (R u8 Z2020 8) 40),Z3540,Z678⟩,⟨Z1065,(R (R Z2323 u111 111) u125 125),Z3826,Z1065⟩,⟨(R u82 Z1325 82),(R Z2697 u124 124),Z3992,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1768 u36 36),(R u60 (R Z3093 u59 59) 60),Z4110⟩,⟨(R u82 Z901 82),Z2103,Z3632,(R u82 Z901 82)⟩,⟨Z1126,Z2363,Z3866,Z1126⟩,⟨(R u123 Z1383 123),Z2753,Z4018,(R u123 Z1383 123)⟩⟩,⟨⟨(R u65 Z450 65),Z1862,(R Z3228 u125 125),Z4128⟩,⟨Z936,Z2177,Z3718,Z936⟩,⟨(R u96 Z1210 96),Z2538,(R Z3924 u76 76),(R u96 Z1210 96)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2805,Z4037,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1535,Z2948,Z4060⟩,⟨Z626,(R u98 Z1937 98),Z3337,Z4154⟩,⟨Z1025,(R (R Z2270 u112 112) u124 124),Z3784,Z1025⟩,⟨Z1282,(R u123 Z2629 123),(R Z3951 u78 78),Z1282⟩⟩,⟨⟨(R u65 Z130 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z3017 u124 124),Z4095⟩,⟨(R u80 (R u79 Z752 79) 80),(R u40 (R u8 Z2031 8) 40),Z3575,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1072,Z2329,Z3830,Z1072⟩,⟨Z1337,Z2710,Z3996,Z1337⟩⟩,⟨⟨(R Z349 u72 72),Z1779,Z3195,(R Z4115 u112 112)⟩,⟨(R u82 Z907 82),Z2114,Z3642,(R u82 Z907 82)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u63 Z2388 63),Z3876,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u60 Z1398 60),Z2762,Z4023,(R u60 Z1398 60)⟩⟩,⟨⟨Z512,Z1875,(R u63 (R u60 Z3265 60) 63),(R Z4133 u112 112)⟩,⟨Z951,(R Z2191 u59 59),Z3724,Z951⟩,⟨(R u96 Z1217 96),(R u34 (R u18 Z2560 18) 34),(R Z3929 u76 76),(R u96 Z1217 96)⟩,⟨Z1481,Z2898,(R Z4041 u112 112),Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 (R u80 Z1644 80) 96),(R Z2963 u125 125),Z4079⟩,⟨(R u79 Z657 79),Z1969,Z3432,Z4159⟩,⟨Z1038,Z2280,Z3792,Z1038⟩,⟨Z1288,(R u123 Z2640 123),(R Z3956 u78 78),Z1288⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1735 98),(R u127 (R u123 Z3061 123) 127),Z4102⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,Z3589,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1094 18),Z2333,Z3840,(R u18 Z1094 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z4006,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),Z1791,(R Z3201 u61 61),Z4119⟩,⟨(R u82 Z914 82),(R u98 Z2148 98),Z3661,(R u82 Z914 82)⟩,⟨Z1158,(R u63 Z2399 63),Z3883,Z1158⟩,⟨(R u60 Z1414 60),Z2787,Z4027,(R u60 Z1414 60)⟩⟩,⟨⟨Z522,Z1892,(R u63 (R u60 Z3270 60) 63),(R Z4137 u112 112)⟩,⟨Z966,(R u123 Z2212 123),Z3738,Z966⟩,⟨Z1235,(R u98 (R u82 Z2586 82) 98),(R Z3935 u76 76),Z1235⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4045,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,(R u34 (R u1 Z1663 1) 34),(R u60 Z2969 60),Z4084⟩,⟨Z663,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3496,Z4166⟩,⟨Z1057,Z2307,Z3806,Z1057⟩,⟨(R u18 Z1308 18),(R u60 Z2656 60),Z3982,(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1742 98),(R u60 Z3082 60),Z4106⟩,⟨(R u82 (R u65 Z862 65) 82),Z2091,Z3595,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1109 82),Z2345,Z3859,(R u82 Z1109 82)⟩,⟨Z1370,(R (R Z2747 u119 119) u125 125),Z4010,Z1370⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),(R Z4124 u112 112)⟩,⟨Z924,(R u98 Z2160 98),Z3697,Z924⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,(R (R Z3918 u76 76) u78 78),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1447,Z2799,Z4031,Z1447⟩⟩,⟨⟨(R u79 Z555 79),Z1900,Z3320,Z4143⟩,⟨(R u82 Z997 82),Z2224,Z3759,(R u82 Z997 82)⟩,⟨Z1251,Z2598,(R Z3941 u78 78),Z1251⟩,⟨Z1507,(R (R Z2933 u59 59) u61 61),Z4051,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1528 96),(R u123 Z2941 123),(R Z4056 u112 112)⟩,⟨(R Z588 u16 16),(R u40 (R u34 Z1916 34) 40),Z3331,Z4148⟩,⟨(R u82 Z1011 82),(R u60 Z2235 60),Z3764,(R u82 Z1011 82)⟩,⟨Z1273,(R (R Z2620 u55 55) u59 59),(R Z3948 u78 78),Z1273⟩⟩,⟨⟨(R u65 Z127 65),(R u98 (R u65 Z1692 65) 98),(R Z3013 u124 124),Z4092⟩,⟨Z681,(R u40 (R u8 Z2021 8) 40),Z3543,Z681⟩,⟨Z1069,(R (R Z2325 u111 111) u125 125),Z3827,Z1069⟩,⟨(R u82 Z1328 82),Z2700,Z3993,(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1769 u36 36),(R u60 (R Z3094 u59 59) 60),Z4111⟩,⟨(R u82 Z902 82),Z2106,Z3637,(R u82 Z902 82)⟩,⟨Z1129,(R (R Z2377 u78 78) u112 112),Z3873,Z1129⟩,⟨(R u123 Z1387 123),Z2755,Z4020,(R u123 Z1387 123)⟩⟩,⟨⟨(R u65 Z452 65),Z1866,(R Z3229 u128 128),Z4129⟩,⟨Z948,Z2179,Z3719,Z948⟩,⟨Z1212,Z2539,(R Z3926 u76 76),Z1212⟩,⟨(R (R Z1473 u31 31) u61 61),Z2859,Z4038,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1539 96),(R u123 Z2952 123),Z4061⟩,⟨Z628,(R u98 Z1948 98),Z3339,Z4155⟩,⟨Z1027,(R (R (R Z2272 u76 76) u112 112) u124 124),Z3786,Z1027⟩,⟨Z1283,Z2630,(R (R Z3952 u78 78) u112 112),Z1283⟩⟩,⟨⟨(R Z139 u68 68),(R u98 Z1730 98),(R u127 (R u123 Z3055 123) 127),Z4096⟩,⟨(R u80 (R u79 Z755 79) 80),Z2064,Z3577,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1074,Z2330,Z3833,Z1074⟩,⟨Z1341,(R (R Z2721 u55 55) u61 61),Z3998,Z1341⟩⟩,⟨⟨Z406,Z1781,(R Z3198 u61 61),Z4116⟩,⟨(R u82 Z909 82),Z2115,Z3644,(R u82 Z909 82)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u63 Z2390 63),Z3880,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u60 Z1403 60),Z2776,Z4024,(R u60 Z1403 60)⟩⟩,⟨⟨Z515,Z1880,(R u63 Z3266 63),(R Z4134 u112 112)⟩,⟨Z960,(R Z2193 u59 59),Z3733,Z960⟩,⟨(R u96 Z1223 96),(R u34 (R u18 Z2561 18) 34),(R Z3930 u76 76),(R u96 Z1223 96)⟩,⟨Z1490,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4042,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u80 Z1646 80) 96),Z2965,Z4080⟩,⟨(R u79 Z658 79),(R (R Z1984 u7 7) u55 55),Z3437,Z4161⟩,⟨Z1039,(R Z2297 u61 61),Z3801,Z1039⟩,⟨(R u18 Z1297 18),(R Z2643 u119 119),(R Z3957 u78 78),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1736 98),(R u127 (R u123 Z3062 123) 127),Z4103⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,Z3591,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1103 82),Z2339,Z3841,(R u82 Z1103 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2732,Z4007,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),Z1795,Z3221,Z4120⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2151 98),Z3682,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1161,Z2436,Z3884,Z1161⟩,⟨(R u96 Z1421 96),Z2788,Z4028,(R u96 Z1421 96)⟩⟩,⟨⟨(R Z534 u15 15),Z1893,Z3317,(R Z4138 u112 112)⟩,⟨Z967,(R u123 Z2216 123),Z3739,Z967⟩,⟨Z1236,(R u98 (R u82 Z2587 82) 98),(R Z3936 u76 76),Z1236⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2911 u104 104) u128 128),Z4046,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u34 (R u1 Z1666 1) 34),Z2990,(R Z4085 u112 112)⟩,⟨Z664,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3536,Z664⟩,⟨Z1058,Z2309,Z3809,Z1058⟩,⟨(R u82 Z1316 82),Z2679,Z3983,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 (R Z1745 u66 66) 98),(R u60 Z3083 60),Z4107⟩,⟨(R u82 (R u65 Z864 65) 82),Z2096,Z3596,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1113 82),Z2348,Z3860,(R u82 Z1113 82)⟩,⟨(R u123 Z1371 123),(R (R Z2748 u119 119) u125 125),Z4012,(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),Z4125⟩,⟨Z926,Z2170,Z3703,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),Z2511,(R Z3921 u76 76),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1452,Z2800,Z4033,Z1452⟩⟩,⟨⟨(R u79 Z556 79),Z1901,Z3324,Z4144⟩,⟨(R u82 Z998 82),(R u60 Z2226 60),Z3760,(R u82 Z998 82)⟩,⟨Z1262,Z2604,(R Z3942 u78 78),Z1262⟩,⟨Z1508,(R (R Z2934 u59 59) u61 61),Z4052,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1530 96),(R u123 Z2942 123),Z4058⟩,⟨Z618,(R u40 (R u34 Z1917 34) 40),Z3333,Z4152⟩,⟨(R Z1021 u68 68),Z2236,Z3773,(R Z1021 u68 68)⟩,⟨Z1274,(R u123 Z2622 123),(R Z3949 u78 78),Z1274⟩⟩,⟨⟨(R u65 Z128 65),(R u98 (R u65 Z1694 65) 98),(R Z3015 u124 124),Z4093⟩,⟨Z690,(R u40 (R u8 Z2026 8) 40),Z3572,Z690⟩,⟨Z1070,(R (R Z2326 u111 111) u125 125),Z3828,Z1070⟩,⟨(R u82 Z1329 82),Z2706,Z3994,(R u82 Z1329 82)⟩⟩,⟨⟨Z345,Z1777,(R u60 (R Z3096 u59 59) 60),Z4113⟩,⟨(R u82 Z903 82),Z2109,Z3639,(R u82 Z903 82)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2381 u78 78) u112 112),Z3874,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R Z1388 u95 95),Z2756,Z4021,(R Z1388 u95 95)⟩⟩,⟨⟨Z455,Z1868,(R u63 Z3235 63),Z4130⟩,⟨Z949,Z2181,Z3721,Z949⟩,⟨(R u96 Z1213 96),(R u34 (R u18 Z2551 18) 34),(R Z3927 u76 76),(R u96 Z1213 96)⟩,⟨Z1478,(R u40 Z2871 40),Z4039,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1541 96),(R u123 Z2953 123),Z4062⟩,⟨Z638,Z1958,Z3341,Z4157⟩,⟨Z1032,(R (R (R Z2274 u76 76) u112 112) u124 124),Z3787,Z1032⟩,⟨Z1285,(R u123 Z2634 123),(R Z3954 u78 78),Z1285⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1731 98),(R u127 (R u123 Z3056 123) 127),Z4098⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2067,Z3578,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1075,Z2331,Z3835,Z1075⟩,⟨Z1344,(R (R Z2722 u55 55) u61 61),(R Z3999 u112 112),Z1344⟩⟩,⟨⟨(R u1 Z417 1),Z1789,(R Z3199 u61 61),Z4117⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),Z3647,(R u82 Z910 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u63 Z2394 63),Z3881,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u60 Z1404 60),Z2781,(R Z4025 u112 112),(R u60 Z1404 60)⟩⟩,⟨⟨Z520,Z1881,(R u63 Z3267 63),(R Z4135 u112 112)⟩,⟨Z962,(R Z2195 u59 59),Z3735,Z962⟩,⟨(R u96 Z1226 96),(R u98 (R u82 Z2577 82) 98),(R (R Z3931 u76 76) u112 112),(R u96 Z1226 96)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z4043,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u80 Z1649 80) 96),(R u60 Z2966 60),Z4081⟩,⟨(R u79 Z659 79),Z1997,Z3488,Z4162⟩,⟨Z1043,(R Z2299 u61 61),Z3803,Z1043⟩,⟨(R u18 Z1299 18),Z2647,(R Z3958 u78 78),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1739 98),(R u127 (R u123 Z3063 123) 127),Z4104⟩,⟨(R u18 (R u1 Z840 1) 18),Z2086,Z3593,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1107 82),Z2342,Z3848,(R u82 Z1107 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2733,Z4008,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),Z1796,Z3222,Z4121⟩,⟨Z917,(R u98 Z2154 98),Z3684,Z917⟩,⟨Z1167,(R Z2458 u16 16),Z3885,Z1167⟩,⟨(R u96 Z1425 96),Z2793,Z4029,(R u96 Z1425 96)⟩⟩,⟨⟨(R u79 Z550 79),Z1894,Z3318,(R Z4140 u112 112)⟩,⟨(R u18 Z985 18),(R Z2218 u111 111),Z3756,(R u18 Z985 18)⟩,⟨Z1242,Z2594,(R Z3937 u76 76),Z1242⟩,⟨Z1500,Z2912,Z4047,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 (R u1 Z1668 1) 34),Z2997,(R Z4086 u112 112)⟩,⟨(R Z669 u78 78),(R (R Z2010 u111 111) u119 119),Z3538,(R Z669 u78 78)⟩,⟨Z1063,Z2311,Z3816,Z1063⟩,⟨(R u82 Z1319 82),Z2680,Z3984,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z341 79),Z1746,(R u60 Z3088 60),Z4108⟩,⟨(R u82 (R u65 Z866 65) 82),Z2097,Z3613,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1115 82),Z2349,Z3861,(R u82 Z1115 82)⟩,⟨(R u123 Z1376 123),(R (R Z2750 u119 119) u125 125),Z4016,(R u123 Z1376 123)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1850 u68 68) u104 104),(R (R Z3226 u125 125) u128 128),Z4126⟩,⟨Z934,Z2171,Z3704,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),Z2513,(R Z3922 u76 76),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2802,Z4034,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u79 Z557 79),Z1903,Z3325,Z4145⟩,⟨(R u82 Z1000 82),(R u60 Z2229 60),Z3761,(R u82 Z1000 82)⟩,⟨Z1264,(R (R Z2615 u55 55) u59 59),(R Z3943 u78 78),Z1264⟩,⟨Z1510,(R (R Z2935 u59 59) u61 61),Z4053,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1533,Z2947,Z4059⟩,⟨Z624,(R u98 Z1936 98),Z3335,Z4153⟩,⟨Z1023,(R u60 Z2242 60),Z3774,Z1023⟩,⟨Z1280,(R u123 Z2628 123),(R Z3950 u78 78),Z1280⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1695 65) 98),Z3016,Z4094⟩,⟨(R u80 (R u79 Z751 79) 80),(R u40 (R u8 Z2027 8) 40),Z3574,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1071,(R (R Z2328 u111 111) u125 125),Z3829,Z1071⟩,⟨(R u82 Z1332 82),Z2707,Z3995,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z346 79),Z1778,Z3177,Z4114⟩,⟨(R u82 Z906 82),Z2112,Z3641,(R u82 Z906 82)⟩,⟨(R (R (R Z1152 u7 7) u24 24) u55 55),(R u63 Z2385 63),Z3875,(R (R (R Z1152 u7 7) u24 24) u55 55)⟩,⟨Z1394,Z2757,Z4022,Z1394⟩⟩,⟨⟨Z460,Z1874,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4132⟩,⟨Z950,Z2183,Z3722,Z950⟩,⟨Z1215,(R u34 (R u18 Z2557 18) 34),(R Z3928 u76 76),Z1215⟩,⟨Z1479,(R (R Z2881 u24 24) u55 55),Z4040,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1551 u78 78),(R u123 Z2954 123),Z4064⟩,⟨(R u79 Z656 79),(R u40 Z1959 40),Z3427,Z4158⟩,⟨Z1037,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3789,Z1037⟩,⟨Z1286,(R u123 Z2635 123),(R Z3955 u78 78),Z1286⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1732 98),(R u127 (R u123 Z3057 123) 127),Z4101⟩,⟨(R u18 (R u1 Z833 1) 18),Z2076,Z3579,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1076,Z2332,Z3837,Z1076⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),(R Z4000 u112 112),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),Z1790,(R Z3200 u61 61),Z4118⟩,⟨(R u82 Z912 82),(R u98 Z2145 98),Z3651,(R u82 Z912 82)⟩,⟨Z1156,(R u63 Z2396 63),Z3882,Z1156⟩,⟨(R u60 Z1410 60),Z2782,Z4026,(R u60 Z1410 60)⟩⟩,⟨⟨Z521,Z1886,(R u63 (R u60 Z3269 60) 63),(R Z4136 u112 112)⟩,⟨Z964,(R u123 Z2210 123),Z3737,Z964⟩,⟨(R Z1231 u72 72),(R u98 (R u82 Z2583 82) 98),(R Z3934 u76 76),(R Z1231 u72 72)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4044,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u60 Z2968 60),Z4082⟩,⟨(R u79 Z660 79),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3495,Z4164⟩,⟨Z1051,(R Z2300 u61 61),Z3805,Z1051⟩,⟨(R u18 Z1303 18),(R u60 Z2652 60),(R Z3960 u78 78),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1740 98),(R (R u123 Z3068 123) u124 124),(R Z4105 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2088,Z3594,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1108 82),Z2344,Z3858,(R u82 Z1108 82)⟩,⟨Z1369,Z2736,Z4009,Z1369⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1827 98),Z3223,Z4123⟩,⟨Z922,(R u98 Z2157 98),Z3686,Z922⟩,⟨(R Z1176 u95 95),Z2488,Z3886,(R Z1176 u95 95)⟩,⟨(R (R Z1444 u76 76) u124 124),Z2794,Z4030,(R (R Z1444 u76 76) u124 124)⟩⟩,⟨⟨(R u79 Z551 79),Z1898,Z3319,Z4142⟩,⟨(R u18 (R u4 Z986 4) 18),Z2223,Z3758,(R u18 (R u4 Z986 4) 18)⟩,⟨Z1248,Z2597,(R Z3939 u76 76),Z1248⟩,⟨Z1506,Z2922,Z4049,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1669 1) 34),Z2998,Z4090⟩,⟨Z677,(R u40 Z2019 40),Z3539,Z677⟩,⟨Z1064,Z2320,Z3823,Z1064⟩,⟨(R u82 Z1323 82),Z2692,Z3986,(R u82 Z1323 82)⟩⟩,⟨⟨Z342,Z1763,(R u60 (R Z3092 u59 59) 60),Z4109⟩,⟨(R u18 (R Z900 u2 2) 18),Z2102,Z3620,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),Z2361,Z3862,(R u82 Z1120 82)⟩,⟨(R u123 Z1377 123),(R (R Z2752 u119 119) u125 125),Z4017,(R u123 Z1377 123)⟩⟩,⟨⟨(R u65 Z449 65),Z1852,(R (R Z3227 u125 125) u128 128),Z4127⟩,⟨Z935,Z2174,Z3716,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),Z2537,(R Z3923 u76 76),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2804,Z4036,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R Z562 u76 76),(R u40 (R u34 Z1906 34) 40),Z3327,Z4146⟩,⟨(R u82 Z1007 82),Z2230,Z3762,(R u82 Z1007 82)⟩,⟨Z1267,(R (R Z2616 u55 55) u59 59),(R Z3944 u78 78),Z1267⟩,⟨Z1520,(R (R Z2938 u59 59) u61 61),Z4054,Z1520⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
