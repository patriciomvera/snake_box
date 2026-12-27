import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2088121 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133055940280416) (lf 141838208024582) (lf 141838208024582)) (lf 58827831861259) (lf 8707854109071898132620) (lf 139104127639757)) (node (lf 43433863553039) (lf 11289920813158069854226) (lf 7852499029) (lf 139104664330421)) (node (lf 47832446984211) (lf 102816351084699) (lf 9150593986187708924056) (lf 3350935)) (node (lf 53330676293661) (lf 56630151028807) (lf 16242262243) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 62127843434573) (lf 62129655578672)) (node (lf 26940249612303) (lf 3825639475) (lf 47834326425623) (lf 16712106216)) (node (lf 48932092846103) (lf 68723839311901) (lf 68725987057749) (lf 3309923)) (node (lf 1008894837687255184) (lf 1035941177416278150) (lf 127558852591782) (lf 2064508))) (node (node (lf 900812294115631238) (lf 26941189349415) (lf 132505178595473) (lf 63779392733234)) (node (lf 936836693155233928) (lf 30790016974870) (lf 66526426882133) (lf 139104597409980)) (node (lf 3959660571) (lf 139101174472877) (lf 1135030266232406172) (lf 100065222246416)) (node (lf 56628540137479) (lf 15638143177) (lf 136905372803241) (lf 123157785346106))) (node (node (lf 13624369291) (lf 62126769446959) (lf 7718215763) (lf 68727329415253)) (node (lf 12013756563) (lf 35737953542169) (lf 123709622509769) (lf 3326241)) (node (lf 86322065875085) (lf 35738154893344) (lf 15101305041) (lf 105563317338136)) (node (lf 1384489) (lf 1679437) (lf 129207851638955) (lf 123159127523406)))) (node (node (node (node (lf 9799024774) (lf 131956831289446) (lf 9799024774) (lf 9799024774)) (lf 96218878664843) (lf 43985767284750) (lf 139104396091565)) (node (lf 96216999387275) (lf 133602945179827) (lf 14295916693) (lf 1135043461982617780)) (node (lf 118207768879251) (lf 102816283967642) (lf 6174687258) (lf 3260741)) (node (lf 53330676293649) (lf 56630151012359) (lf 56631493189671) (lf 1425454))) (node (node (lf 13355901063) (lf 7315234859) (lf 53331750412305) (lf 132506990739664)) (node (lf 2951695242168969052168) (lf 12685058227) (lf 47834259308566) (lf 68727329366109)) (node (lf 88520954929289) (lf 106115557187765) (lf 68725987057693) (lf 3309933)) (node (lf 160532187676712) (lf 5436416071) (lf 62129454243881) (lf 102266795671606))) (node (node (lf 2885804043) (lf 26391433527310) (lf 132506252353737) (lf 134706483716275)) (node (lf 3422740499) (lf 100617260679318) (lf 53332287348761) (lf 3187075)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 1761487) (lf 117657408552976)) (node (lf 127005338443943) (lf 1663051) (lf 1080992019110232232) (lf 136351925076026))) (node (node (lf 95118293049483) (lf 35737416572945) (lf 7718199315) (lf 13724918087124272185396)) (node (lf 86321931657363) (lf 66524816023577) (lf 119311441666201) (lf 3260709)) (node (lf 121508719730829) (lf 12953551008) (lf 15101206689) (lf 126454038577176)) (node (lf 7046832169) (lf 7315529805) (lf 1062978719843958954) (lf 133054732320846)))) (node (node (node (node (lf 2617368583) (lf 131957099724906) (lf 2617368583) (lf 2617368583)) (lf 129204227498123) (lf 14027448519) (lf 1080994218401956012)) (node (lf 113811198713999) (lf 102816619585683) (lf 16443482325) (lf 66528305946681)) (node (lf 118209782145171) (lf 35738222026781) (lf 6510321749) (lf 3211591)) (node (lf 123705863938201) (lf 113812943986823) (lf 56631426072614) (lf 1687630))) (node (node (lf 84122371432583) (lf 12684992683) (lf 62128917192777) (lf 16175136976)) (node (lf 114909770817679) (lf 16443220149) (lf 14564384919) (lf 68727262249020)) (node (lf 720660063086346376) (lf 103916399665309) (lf 139103322218701) (lf 3342709)) (node (lf 12081004712) (lf 5973286921) (lf 13282196222757367775272) (lf 126456051843126))) (node (node (lf 9597722763) (lf 11745444006) (lf 8855446076609906966728) (lf 134156727894194)) (node (lf 5570453523) (lf 100617260679318) (lf 66526963769429) (lf 3293443)) (node (lf 102265051635850) (lf 9298010295745849426076) (lf 53332555800609) (lf 131951059927056)) (node (lf 100617059360903) (lf 5302214667) (lf 59930565173323) (lf 123158187999296))) (node (node (lf 112711552868493) (lf 1466419) (lf 133604958691475) (lf 136905641320661)) (node (lf 117108525703317) (lf 33539064422427) (lf 136903762026649) (lf 3244331)) (node (lf 8117414157133615939724) (lf 696393) (lf 1859683) (lf 136349643374616)) (node (lf 127554691580040) (lf 15906480331) (lf 68726792478797) (lf 128657222615126)))) (node (node (node (node (lf 9597689991) (lf 133057014022256) (lf 9597689991) (lf 9597689991)) (lf 129205167022219) (lf 13893165199) (lf 62129722695729)) (node (lf 927837190414786698) (lf 837769598330101906) (lf 1761367) (lf 66528238829624)) (node (lf 963870385950048390) (lf 35738221977629) (lf 8389369941) (lf 3211609)) (node (lf 106113677861009) (lf 127008023109831) (lf 127008828350631) (lf 1917034))) (node (node (lf 92919001391241) (lf 15906349229) (lf 114912858316945) (lf 64329148555315)) (node (lf 720655664502898824) (lf 31339772796967) (lf 14430036119) (lf 139104664527037)) (node (lf 972865490711134344) (lf 139100906021021) (lf 139103053652125) (lf 83572547584016)) (node (lf 56628540153895) (lf 13490512009) (lf 136904835915977) (lf 138550679928886))) (node (node (lf 10403045515) (lf 35737416622125) (lf 8855446076609906933904) (lf 133605831098546)) (node (lf 14161191059) (lf 35737953558553) (lf 66526963769369) (lf 3244303)) (node (lf 51129505521691) (lf 35738222010401) (lf 53332488683552) (lf 85772107743256)) (node (lf 819750800968704134) (lf 129206509461643) (lf 59380809154602) (lf 133053792796736))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 133055269986450) (lf 134706483601589)) (node (lf 1237015) (lf 32989308600346) (lf 136903761928345) (lf 3162419)) (node (lf 35736342732825) (lf 1745101) (lf 194621209395299) (lf 102265050841116)) (node (lf 58827831877675) (lf 14027432077) (lf 13429788191944845393964) (lf 138552827412566))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 10994520702001000833034) (lf 1695823) (lf 139104127639725)) (node (lf 43433863536651) (lf 11289920815357093109778) (lf 14564368595) (lf 1135043461982863540)) (node (lf 47832446984199) (lf 103366643826858) (lf 6241804315) (lf 3178821)) (node (lf 35736342700049) (lf 56630687899719) (lf 1892455) (lf 131951865233436))) (node (node (lf 11208351879) (lf 3288703019) (lf 53331750412361) (lf 62129655382064)) (node (lf 44532435656719) (lf 4094074931) (lf 48384350765126) (lf 16712106200)) (node (lf 48932092911641) (lf 68723570810909) (lf 53332555767837) (lf 3342691)) (node (lf 1008911880453062808) (lf 1035945575462789254) (lf 127008761233574) (lf 105564793733166))) (node (node (lf 900812294652502150) (lf 26941189316623) (lf 132506252353741) (lf 63779392602162)) (node (lf 936836693155217544) (lf 30790016876566) (lf 48934106603545) (lf 139104597278908)) (node (lf 3959644179) (lf 139101174472861) (lf 1135028616360984732) (lf 102264245534736)) (node (lf 10847144907794660253702) (lf 14564270217) (lf 132506789159081) (lf 126456320278586))) (node (node (lf 13624500363) (lf 62125695688721) (lf 7718232147) (lf 68727329415221)) (node (lf 14161240211) (lf 66524816023605) (lf 136904298930391) (lf 3178789)) (node (lf 103914654638229) (lf 35738154827808) (lf 15101304993) (lf 113259898847256)) (node (lf 3288670247) (lf 5436448843) (lf 129758144512202) (lf 126457662455886)))) (node (node (node (node (lf 1105927) (lf 133056342933606) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 43435675926542) (lf 132507057627309)) (node (lf 113809185431691) (lf 102816485367955) (lf 14832836821) (lf 2039929)) (node (lf 100615582834823) (lf 1548349) (lf 6174621722) (lf 3293509)) (node (lf 10625756950164750401552) (lf 12027736546106405347334) (lf 57181517660230) (lf 1490998))) (node (node (lf 13356032135) (lf 4094042157) (lf 62127843434513) (lf 16175169768)) (node (lf 114908697059469) (lf 12148170901) (lf 14564384979) (lf 68727329366077)) (node (lf 119307817394327) (lf 106115557187757) (lf 105181121531399715324264476) (lf 3285391)) (node (lf 1417385) (lf 5973286983) (lf 66527500755017) (lf 105565330604086))) (node (node (lf 5033287691) (lf 26391433494542) (lf 123709085524113) (lf 134706483585203)) (node (lf 5570224147) (lf 12282380454) (lf 66526426882121) (lf 3195139)) (node (lf 102814874558603) (lf 9298023808194401697964) (lf 15034138830) (lf 123154966773776)) (node (lf 100616656707719) (lf 5302231115) (lf 1117020816129196200) (lf 138550948364346))) (node (node (lf 112710479093899) (lf 62126769446953) (lf 12470512451469814947858) (lf 13724936101522781667380)) (node (lf 99516071190675) (lf 66524279021593) (lf 136903762043033) (lf 3309861)) (node (lf 6936696433977169445004) (lf 12953551008) (lf 123709890896033) (lf 128653061865496)) (node (lf 11342766217) (lf 7315628109) (lf 129207784521898) (lf 136353267253326)))) (node (node (node (node (lf 4764852231) (lf 133056611369066) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 14027448463) (lf 1135037413930401964)) (node (lf 113811198697611) (lf 133603213631667) (lf 14832803989) (lf 66527500640313)) (node (lf 118209782145159) (lf 68723839311931) (lf 6510321741) (lf 3342663)) (node (lf 106113677893777) (lf 127008023060679) (lf 128108608643271) (lf 1753174))) (node (node (lf 92918464454791) (lf 11611234445) (lf 53331750363153) (lf 132506990739664)) (node (lf 114908697043081) (lf 16443154581) (lf 14430134471) (lf 68727262117948)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 123709890863261) (lf 3252619)) (node (lf 1368103) (lf 14027399367) (lf 136905372803303) (lf 128655075131446))) (node (node (lf 10403029131) (lf 11745443982) (lf 8265082710607389065360) (lf 134156727763122)) (node (lf 10134659219) (lf 35737953558581) (lf 53332287332377) (lf 3326211)) (node (lf 102264984453258) (lf 9298023808193998979228) (lf 53332555735073) (lf 133050571571216)) (node (lf 127005875364007) (lf 7181262859) (lf 59930564976683) (lf 126456722931776))) (node (node (lf 112711552966797) (lf 32439284441139) (lf 133605092909203) (lf 136905641320629)) (node (lf 810733705035423890) (lf 32439015923739) (lf 136904298930377) (lf 3309867)) (node (lf 8117414155484147122316) (lf 178126521466952) (lf 63229100089443) (lf 138548666662936)) (node (lf 1400875) (lf 13758980237) (lf 68727060930637) (lf 131955757547606)))) (node (node (node (node (lf 10134560903) (lf 136355548954736) (lf 10134560903) (lf 10134560903)) (lf 837765199746654346) (lf 936862535504150670) (lf 62129722499121)) (node (lf 927837190414786694) (lf 1089971177462849682) (lf 48934106587207) (lf 66527433523256)) (node (lf 1253401) (lf 68723839311925) (lf 8389369933) (lf 3178845)) (node (lf 123705863905425) (lf 127007486173319) (lf 127558852821190) (lf 1966192))) (node (node (lf 110511187435657) (lf 15906218125) (lf 132505178595529) (lf 64329148424243)) (node (lf 7674566190327676371080) (lf 31339772796951) (lf 972895731106496662) (lf 139104664395965)) (node (lf 972865490711117960) (lf 106115557138589) (lf 1135030266232471756) (lf 85771570872336)) (node (lf 30239724199943) (lf 14564335817) (lf 136904835915945) (lf 105565599039546))) (node (node (lf 11476787339) (lf 35737416622121) (lf 8855446076609772716176) (lf 2007157)) (node (lf 10403111059) (lf 66524816023607) (lf 103972048106303450790821912) (lf 3162391)) (node (lf 3394471143134332141588) (lf 35738221944865) (lf 53332488618016) (lf 1245208)) (node (lf 1035927981531660455) (lf 113263389532298) (lf 58830449360938) (lf 136352327729216))) (node (node (lf 1171471) (lf 63225878470707) (lf 1744981) (lf 139104933028053)) (node (lf 47830433718291) (lf 32438948806682) (lf 9150593986187843240136) (lf 3277107)) (node (lf 53328528777241) (lf 14228750536) (lf 133606435250403) (lf 105563585773596)) (node (lf 32438747488267) (lf 15906611405) (lf 139104396091627) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 10994736874783114616842) (lf 43985767317574) (lf 130307900154029)) (node (lf 43433863536647) (lf 102816619602099) (lf 14832804051) (lf 1117027414004367540)) (node (lf 10256777027746147745798) (lf 103366643826842) (lf 6241738779) (lf 3195205)) (node (lf 53328528744465) (lf 56630687948871) (lf 57731273482279) (lf 136349911810076))) (node (node (lf 13355835527) (lf 4094009387) (lf 62127843434569) (lf 62129386946608)) (node (lf 44533509398543) (lf 7852204085) (lf 48384350765078) (lf 16712007896)) (node (lf 84122774184073) (lf 68723570745373) (lf 68725987057741) (lf 3342697)) (node (lf 1008911880453062800) (lf 1035945575865442438) (lf 1908841) (lf 131953073193006))) (node (node (lf 1138699) (lf 25841409253391) (lf 123709085556881) (lf 63228495937586)) (node (lf 1204243) (lf 30239925518358) (lf 53332287348809) (lf 139104060407996)) (node (lf 3959644171) (lf 139100905971869) (lf 1843415) (lf 105562780467216)) (node (lf 100617059377319) (lf 15638012041) (lf 136904835670185) (lf 128655343566906))) (node (node (lf 86321394720907) (lf 35737416605713) (lf 5839151123) (lf 68727597867093)) (node (lf 14161436819) (lf 35737953443865) (lf 123709622509721) (lf 3195173)) (node (lf 121508719763613) (lf 35737886392352) (lf 15101272273) (lf 117657945423896)) (node (lf 3825541159) (lf 6241755211) (lf 129758144512170) (lf 128656685744206)))) (node (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (lf 102815948431499) (lf 114912858300615) (lf 139104127393965)) (node (lf 96216999387271) (lf 133603213615283) (lf 16443449557) (lf 66528306077785)) (node (lf 118207768879239) (lf 35738222026805) (lf 5503533082) (lf 3342661)) (node (lf 88521223381137) (lf 12027736550504451858438) (lf 57181517660198) (lf 1523770))) (node (node (lf 7305658333200028598407) (lf 7315267629) (lf 62128917192781) (lf 132506990739664)) (node (lf 88520417992841) (lf 16443154611) (lf 119311441748119) (lf 68727329235005)) (node (lf 119307817394325) (lf 106115557187741) (lf 139103322218709) (lf 3277173)) (node (lf 1482921) (lf 5973352521) (lf 66528037642313) (lf 113261912113206))) (node (node (lf 2885902347) (lf 25841342136334) (lf 132505178546321) (lf 133605898215603)) (node (lf 3422773267) (lf 12282380438) (lf 48934106505241) (lf 3227907)) (node (lf 85772310036618) (lf 9298023808194401697948) (lf 1843297) (lf 126453501706256)) (node (lf 127005875314855) (lf 7181279307) (lf 1117024664621220008) (lf 113262583201856))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 133605092925651) (lf 13724936103172250435636)) (node (lf 117108257235091) (lf 1531963) (lf 136904298930389) (lf 3326245)) (node (lf 8117288054694580748428) (lf 1581216) (lf 123709622460577) (lf 131951596797976)) (node (lf 15637749927) (lf 14027432139) (lf 1941613) (lf 138552290541646)))) (node (node (node (node (lf 2617434119) (lf 136355146301546) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 113813078204559) (lf 1135039063399170220)) (node (lf 113811198697607) (lf 133602945163411) (lf 16443416725) (lf 66528238960728)) (node (lf 819738705199775878) (lf 68723570860085) (lf 8389402717) (lf 3162451)) (node (lf 123705863938193) (lf 118210990497927) (lf 128108608643239) (lf 1835104))) (node (node (lf 92919001325703) (lf 15906218155) (lf 62128917192721) (lf 1990771)) (node (lf 114909770817677) (lf 1098981675319574676) (lf 14430134423) (lf 68726725247036)) (node (lf 972865490711134356) (lf 103916399599773) (lf 139103322218653) (lf 3187075)) (node (lf 30239724216359) (lf 14564270279) (lf 132506789404873) (lf 131953610063926))) (node (node (lf 11476770955) (lf 11745411214) (lf 8855378520966094717072) (lf 1099011914909499570)) (node (lf 10403094675) (lf 66524279136309) (lf 66526963769417) (lf 3350935)) (node (lf 1286173) (lf 1581121) (lf 53332287299617) (lf 136349106503696)) (node (lf 127005338427527) (lf 129206509478091) (lf 59380809351242) (lf 128655746220096))) (node (node (lf 774704907479523466) (lf 63225610018867) (lf 117661972979858) (lf 139104664576213)) (node (lf 954862087250813074) (lf 32989308665898) (lf 123709622395033) (lf 3211569)) (node (lf 8117414157133615890572) (lf 1679561) (lf 194620672491619) (lf 1277980)) (node (lf 32438747504683) (lf 14832771277) (lf 68727060930605) (lf 133055269191766)))) (node (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (lf 1053937981860438154) (lf 1712209) (lf 62129454063665)) (node (lf 927837190347636870) (lf 1089973376486105234) (lf 48934106587159) (lf 136905641238745)) (node (lf 31338296188951) (lf 35738221912093) (lf 6241755165) (lf 3318163)) (node (lf 123708011454617) (lf 127008023044231) (lf 127558852821158) (lf 1982578))) (node (node (lf 110512261177481) (lf 1062952877763674252) (lf 114912858284177) (lf 63228563054643)) (node (lf 936828446616682632) (lf 30239992635415) (lf 1777753) (lf 139104127525053)) (node (lf 1269787) (lf 139101174472885) (lf 1008927826794610844) (lf 1179664)) (node (lf 56628540203047) (lf 15638077641) (lf 128108608430249) (lf 113262180548666))) (node (node (lf 13624270987) (lf 62125695688745) (lf 1728595) (lf 68727597867123)) (node (lf 12013723795) (lf 66524279136297) (lf 136903762043093) (lf 3244315)) (node (lf 88521223397525) (lf 35737953509409) (lf 53332220182560) (lf 100065759117336)) (node (lf 1035923583082487942) (lf 128656552321162) (lf 130307900334251) (lf 138551351017536))) (node (node (lf 43431850270731) (lf 63225610002451) (lf 5973385299) (lf 139104933028021)) (node (lf 47830433718279) (lf 103916399648939) (lf 8265118743802991411352) (lf 3309875)) (node (lf 35736342732817) (lf 1630279) (lf 15705358563) (lf 113260167282716)) (node (lf 58827831894059) (lf 14832738445) (lf 132507057873101) (lf 128657893703776))))) (node (node (node (node (node (lf 1204363) (lf 128658296356966) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 43985767317518) (lf 139104396091597)) (node (lf 9961593089371192508422) (lf 100617462112403) (lf 16443416787) (lf 1135041812513849524)) (node (lf 100615582834835) (lf 103366643761306) (lf 6174687306) (lf 3227973)) (node (lf 53330676293657) (lf 47834057990151) (lf 57731273252903) (lf 138548935098396))) (node (node (lf 11208417415) (lf 3020251149) (lf 62128917192783) (lf 132507057856721)) (node (lf 2951695242168969052172) (lf 7852236853) (lf 48384350666774) (lf 2072701)) (node (lf 119307280507029) (lf 95509714816837451367415836) (lf 53332555702301) (lf 3244397)) (node (lf 1008911880453030032) (lf 1646665) (lf 66528037642343) (lf 136351119769646))) (node (node (lf 1812062219) (lf 26391433527334) (lf 132505178579089) (lf 134706483716307)) (node (lf 1812127763) (lf 100617327796375) (lf 66526963769431) (lf 3162371)) (node (lf 10404224881745549475850) (lf 139100905906333) (lf 1843407) (lf 113259361976336)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 1117024664621465800) (lf 131953878499386))) (node (node (lf 95117487743115) (lf 62126769446957) (lf 63227757748243) (lf 68727597867061)) (node (lf 1220629) (lf 66524816023593) (lf 136903762043081) (lf 3227941)) (node (lf 121506572181645) (lf 1581244) (lf 15101272225) (lf 123155503644696)) (node (lf 3825606697) (lf 6241787981) (lf 129758144315562) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 14027448523) (lf 1135039063399416012)) (node (lf 113809185431687) (lf 133602810945683) (lf 14564368533) (lf 66528306077753)) (node (lf 118209782161559) (lf 35738222026797) (lf 1810525) (lf 3162439)) (node (lf 106113677893785) (lf 127007486189767) (lf 57181517430822) (lf 1572928))) (node (node (lf 9740205152083657170950) (lf 7315365933) (lf 53331750395921) (lf 16175169744)) (node (lf 114908697059465) (lf 12685058197) (lf 14564384967) (lf 68727262249052)) (node (lf 119307280490633) (lf 139101174472891) (lf 123709890928797) (lf 3309941)) (node (lf 1482925) (lf 7047159881) (lf 66528037642281) (lf 123157516910646))) (node (node (lf 5033517067) (lf 96218744414351) (lf 132506252353681) (lf 134156727894226)) (node (lf 5570256915) (lf 12282282134) (lf 66526426882073) (lf 3285391)) (node (lf 102265051635858) (lf 9298023808194401632412) (lf 53332555800657) (lf 128652524994576)) (node (lf 127004935774343) (lf 7181295691) (lf 1925227) (lf 117660629778496))) (node (node (lf 112710479126669) (lf 91882494582086001678942224) (lf 118211795902611) (lf 139104933028083)) (node (lf 99516339658901) (lf 33539064487963) (lf 123709622493337) (lf 3162407)) (node (lf 8117414157133615939732) (lf 12953551008) (lf 1013430876934635680) (lf 133051108442136)) (node (lf 15637749897) (lf 14832738507) (lf 68727060930667) (lf 123159664394326)))) (node (node (node (node (lf 4764917767) (lf 138554169589866) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 13893197967) (lf 1974385)) (node (lf 927820697673220230) (lf 133603213598867) (lf 9003002018649834406036) (lf 66528238960696)) (node (lf 963853893275631750) (lf 68723570860061) (lf 6510321693) (lf 3342675)) (node (lf 123708011454621) (lf 127007083520135) (lf 128108608413863) (lf 1884262))) (node (node (lf 110511187370119) (lf 12684992653) (lf 132505178595533) (lf 64329148555347)) (node (lf 114909770817673) (lf 1499191) (lf 118211661586583) (lf 139104664527069)) (node (lf 972861642219094152) (lf 139100906021037) (lf 139103053717661) (lf 3219847)) (node (lf 56628003282983) (lf 15638012103) (lf 132506789404841) (lf 136351656640566))) (node (node (lf 13624254603) (lf 96218677297294) (lf 8855446076609906966672) (lf 1099011914909499570)) (node (lf 12013707411) (lf 35737953558569) (lf 53332287234073) (lf 3293449)) (node (lf 33537319477275) (lf 35738222010417) (lf 53332488683600) (lf 138548129792016)) (node (lf 127005875298439) (lf 129206375243915) (lf 59380809351210) (lf 131954281152576))) (node (node (lf 918828891648401546) (lf 63225878454323) (lf 133055135768722) (lf 139104664576181)) (node (lf 954862087519248530) (lf 32989308665882) (lf 136904298930329) (lf 3244337)) (node (lf 1318945) (lf 1745097) (lf 194621209362531) (lf 100066027552796)) (node (lf 58827026571307) (lf 15906513101) (lf 13429734148749316948012) (lf 136353804124246)))) (node (node (node (node (lf 13355786375) (lf 138554706460786) (lf 13355786375) (lf 13355786375)) (lf 1053944578930204810) (lf 53331750412365) (lf 62129655578704)) (node (lf 1187857) (lf 1482805) (lf 48934106488855) (lf 136905574121688)) (node (lf 48930482233367) (lf 68723839311917) (lf 8389369885) (lf 3162467)) (node (lf 123708011454609) (lf 963883583378350214) (lf 1044962122311188646) (lf 2031736))) (node (node (lf 110512261243017) (lf 1433647) (lf 132506252353743) (lf 63779392733266)) (node (lf 936836693155233932) (lf 30790016974886) (lf 53332287348821) (lf 139104597410012)) (node (lf 1946378251) (lf 106115557073053) (lf 1135030266232471708) (lf 95667175669776)) (node (lf 56628003266567) (lf 14027399305) (lf 136905372803273) (lf 117660227125306))) (node (node (lf 11476885643) (lf 35737416622097) (lf 5839167571) (lf 66528306159669)) (node (lf 14161207443) (lf 66524279136281) (lf 119311441764505) (lf 3293473)) (node (lf 121506840682651) (lf 35738154893360) (lf 15101305049) (lf 102264782405656)) (node (lf 1035927981128999046) (lf 128656686538890) (lf 130307900137643) (lf 117661569302606))) (node (node (lf 43431850270727) (lf 63225878437907) (lf 7852466261) (lf 136905641074869)) (node (lf 47832447000599) (lf 103916399648923) (lf 9150562459341049888920) (lf 3277117)) (node (lf 53328528777233) (lf 47834058006599) (lf 16242229475) (lf 123155772080156)) (node (lf 58827026554891) (lf 15906480269) (lf 132507057873069) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8e131826d0f45 0x1e8c39f82610e89 0x1e8e21384048e7f 0x22411c3bb06f5) (w 0x169c4014825821a 0x13643b448278ff6 0x1ffc26c876c9053 0x864004482b9036)) (q (w 0x20be26c875a905b 0x20a43fd48318f3e 0x15ec2cd4829901a 0x20d623980089067) (w 0x1a5241bc4e906f5 0x10d439e48398b4e 0x1baa41ec79b1077 0xdcc0d4870b0e3a))) (q (q (w 0x210614a8008907f 0x1732421c3bd0b99 0xfb4411484583da 0x21261ba83dc908f) (w 0x212e21c843d06f5 0xb3a426c21504ad 0x2146085884f83a2 0xd92429c6470bc5)) (q (w 0x145c3c1485584c2 0x1e2410a878c90af 0x216e07c82cc90b3 0x1e243c681fd0491) (w 0x217e263855c90bb 0xd942ae86930c49 0x218e14b800890c3 0xa0437187350df1)))) (q (q (q (w 0xb6c15f42818352 0xedc2cb85ca8df3 0x219e189835e90cb 0x97612e85af0c41) (w 0x21a6015839303b9 0xecc1d0843706f5 0x94c02e85e690d7 0x21be10585ff10db)) (q (w 0x21c611882350d81 0x1a92439c5fb0c51 0x19bc329487589d6 0x21e62fd85e290ef) (w 0x21ee3ee832d0f95 0x21ec1a183390f75 0x21f62df869e90f7 0x1e8243fc1910f29))) (q (q (w 0x22440c78f0686 0xdea441c1490296 0xdaa442c5310a5a 0x137c41b48878682) (w 0x22260e98250906f 0x53e0a88007029d 0xb420a8c0db0231 0x131c3cf488b83a6)) (q (w 0x1a8a447c795111b 0x7b40d8489189d6 0x1f4416d88029127 0x1b3c37d48958f5e) (w 0xdca367c6e90506 0x1b5437646fb8e06 0x16412b46d58352 0x225e33786a28ddb))))) (q (q (q (q (w 0x224a44cc32b06cd 0x224e35186a50ce6 0x226e182805f0605 0x179a44ec21504a1) (w 0x19bc328489f842a 0x228e2bd85e49143 0x18ba452c66f0d3d 0x16dc2d048a78c0e)) (q (w 0x6741b648a98392 0x22b615482ca9157 0x95a457c1d30b41 0x118c40548b183a6) (w 0xc4c18887869017 0x22d619083629167 0x163a45bc4630f39 0x1bb418348b98b4e))) (q (q (w 0x15cc3cc46ed8426 0x1ff245ec79d1177 0xaac07b48bf8ae6 0x230e10982529183) (w 0xd1c0b948c58126 0x7b431848c78a72 0x18ac1de85ca9193 0x71412a48cb8c5e)) (q (w 0x41c14882cc919b 0xeec1e08630919f 0x1842f3858091a3 0x1dfc28f880491a7) (w 0x8c411c85e691ab 0x23661fb861491af 0xc5c46dc1fd05f1 0x237e12f836491bb)))) (q (q (q (w 0x238618380e10535 0xfdc30948e38606 0x239e318862b11cb 0xfdc474c5cb0c61) (w 0x23ae465861306ea 0x23c476c08b0011 0x23be317879a811f 0x23c60f982710605)) (q (w 0xc1418482310439 0x23d639a86c691e7 0x23de0d480010dc6 0x1a620fbc1f703fe) (w 0x19743cf48f989b2 0x23f624780f691f7 0x1e8247fc3c30081 0x1b1c00048fb91f6))) (q (q (w 0x196c35846c78d92 0x240632e86428d93 0x240e16c82db0ee1 0x1e9a482c35106cd) (w 0x1d6a3d3c7c903fa 0x17bc3cd490785be 0x242e21d837a9213 0x23e2486c5ed0d69)) (q (w 0x6f42c8490f85be 0x17c03085ea9223 0x24562f686b09227 0x245e02d805d0bd5) (w 0x1a6a48cc2db06c9 0xc2c361491b8b4e 0x17ec35f491d8cb6 0x248616d878e923f)))))) (q (q (q (q (q (w 0x1b0a491c48d0d09 0x249e28789258cb6 0x24a636282b10d7d 0x1a12495c23104a5) (w 0x24b636286bf0562 0xbda497c33d0d85 0x7f42ec493184f6 0x24d62f686be9267)) (q (w 0xc2c49bc5ed0d89 0x24ee1e181f09273 0xafa49ec5b50c51 0x6f415f493f84e2) (w 0x250e24886c49283 0x1c5638187350e29 0x1a6a4a2c65d0fd9 0x1b0a4a3c6310b4a))) (q (q (w 0xedc0f84949865e 0x133c48d494b8772 0x1e9412f8750929b 0x253e11f82610f4b) (w 0x1ad23d2c73f0f49 0xb7c3ed49518bde 0x25561c7859a92a7 0x1dea4abc5ef0c45)) (q (w 0x122c1bd4959862e 0x2576279837a92b7 0x1a624afc48506f5 0x196c34f4961899e) (w 0x25962d286a492c7 0xdcc00088f50e05 0x9cc13c88f691eb 0x25a6158868892cf)))) (q (q (q (w 0x11241bd496b8d76 0x25be2b8865092db 0xc224b8c29305a1 0xcac18349738526) (w 0x25de24686be92eb 0xe7a4bcc03d06f5 0xde42a0497b876a 0x10d42ae453f8a7e)) (q (w 0x25f6248864e8a83 0x25fe2e284e70d3d 0x2f2367c6cf0351 0x221fec3f507fa) (w 0x1a224c0c1110226 0xa4c32c4983891a 0x261e14382cc930b 0x141a4c4c65d0d31))) (q (q (w 0x118c284498b8a2a 0xf2c1e888f4931b 0xef41d985a0931f 0x264e11c81b09323) (w 0x184a4cac32106c1 0xbcc322499787f6 0x17bc2ea42f38bb6 0x266e2d986309333)) (q (w 0xdea4cec18f06d1 0x18c24cfc4f509de 0xba44a349a18b4a 0x2576276895c9347) (w 0x6c24b6c44312d9 0xdea4d2c0090412 0x269e468862b0c16 0x26a615682b10605))))) (q (q (q (q (w 0x26ae2d384d90d35 0x30c05f80190085 0x26be28a850a935b 0x1ad24d8c2930ca1) (w 0x180c34449b386b6 0x9c432949b58362 0x17fc0d849b78cb6 0x26ee213861e9373)) (q (w 0x16724dec21912e5 0x27060e689bf8b6e 0x15624e1c4230ab9 0x8d410d49c589b2) (w 0x27261d084ba938f 0xb3a4e5c5290ab1 0x14542ac49cd8396 0x2746196899c939f))) (q (q (w 0x2672386c70d06e5 0x73c4df49d38686 0xd824dfc1b10c2a 0x1a7a4eac313030e) (w 0x8d42f549d78c4e 0x3fc25349d98c2a 0x277610c886293b7 0x15624efc41d0c3d)) (q (w 0x19c44eb49e1830e 0x278e18b82f693af 0x188a4f2c19d06d1 0xe8c20d49e7884e) (w 0x277410d43a38a92 0x27ae01381dc93d3 0x27aa4f6c2cb059a 0x27ae16582cd035a)))) (q (q (q (w 0x1c0a4f7c2a50cd5 0x1c0e1b9871f0e6a 0xb324f8c5a70b15 0x16ec35249f381be) (w 0x16ec0e6859c93eb 0x19cc144865093ef 0x1c1e383837293f3 0x166c2ce802b073d)) (q (w 0x27f61cd85a293f7 0x21162cd88450b45 0x1a7a4ffc2fd0531 0x19bc35f4a018b66) (w 0x28161be84ba9407 0x1aca503c1ed0b91 0xa243294a098cb6 0x1c2c1b94a0b8ce6))) (q (q (w 0x28362b8864e8e17 0x193c32c82ad0d11 0x27ae4f58688941f 0xdca508c4470c5d) (w 0x16942c547158e2a 0x285607884969427 0x17942f1806307b5 0x19d429686be942f)) (q (w 0xdf407c84ba9433 0x287609e85089437 0x101250fc8850d7d 0x8c410d4a21870a) (w 0x169434a4a2385fa 0x289e06e8008944b 0x1022514c5b30c51 0xb641b24a2b86fa))))))) (q (q (q (q (q (q (w 0xb3401382ca945b 0x230606b88c0945f 0x25aa3d2c3550f49 0x1cc463496b8922) (w 0x273608589cc918f 0x2368c6d10001 0x1b2c00046d38da6 0x636680008d97)) (q (w 0x6a2366c6e30351 0x1b9c0d446e38dca 0x1b9e37481a88dcb 0xdca0d4c6eb0351) (w 0x1c241b946e98e0a 0x1bae39a871e86e7 0x1b6a382c7350e1d 0x1cd437746db8e6a))) (q (q (w 0x1b2e39b86ca8ddf 0x1ba2371c7370dc5 0x1ccc00046e98e6e 0x1b9639986e48003) (w 0x1b9a383c7330e0d 0x1cac1b946e78e56 0x1b5e38e86d686e7 0x1b4236fc71d0dbd)) (q (w 0x1c7438546d18e3a 0x1b8638086e08e13 0x2192369c7010da5 0x17c469470183da) (w 0x132c26087088e17 0x1c7633981b08e1f 0x11d238fc1d70531 0x1cae0728009073a)))) (q (q (q (w 0x23a2399c3cf1441 0x1cd631786130356 0x77239bc14113c5 0xc441b04865803a) (w 0x23a61fd862e91a7 0x5324f1c05f0439 0x28c61828a2180be 0x28ce00380e311e5)) (q (w 0x25f237ec6d10df9 0x121c32c497d890a 0x8e43084a358ca2 0x1540b64a378d86) (w 0x28ee18f86d49473 0x28f618b851f0d69 0x280251fc37d1089 0xdfc47a4a418ce2))) (q (q (w 0xcfc1b54a43870e 0x291e2d6883e948b 0x11d2506c45d1419 0x39423a4a4981be) (w 0x293634486529497 0x25ba527c45d0ca5 0x1654165496f84e2 0x1b12529c6a114a3)) (q (w 0x13b45204a55865e 0x1fc1c4840894af 0x11a6234898e94b3 0x142252dc3cf0a0d) (w 0x297635987370c76 0x1b0a52fc5ed0bc5 0x8d430a4a618672 0x2996011800894c7))))) (q (q (q (q (w 0x263a533c2df0d31 0x196c31f4a6986fe 0x29b62fd8a1694d7 0x1ca62fb87090e51) (w 0x20fa537c33b0361 0xdaa2fac5f50be6 0x17bc30f4a718656 0x28de51b86be94e7)) (q (w 0x1a8a53ac5b313f5 0x50452e4a778cb6 0xe142c54a5d8a3e 0x27ce07289f294f3) (w 0x3d253dc2b10d89 0x29f60ba817101aa 0x29fe50b83ef0bc5 0xe3238ac71508d5))) (q (q (w 0x109c2ab438d8026 0x14dc29c837a9503 0x19d42368a149507 0x25de2458976942b) (w 0x79c34b4a85925a 0x17da543c5af0c4a 0x16d42cd45f78e4e 0x15c43204a898726)) (q (w 0xe4c2cd4a8b84f6 0x18bc1de862a951b 0x101c1c68404951f 0x2a462bd8a0e871b) (w 0xe1c253800f0815 0x2a562bd85e29527 0x193a4f7c9ef0d35 0x1a5254bc67508da)))) (q (q (q (w 0x19dc32849ef93de 0x2a6e0e682ce9533 0xf961f383e50809 0x7c2392c6d50e49) (w 0x230409b4a9d8072 0x168c1db859c953f 0x17ec429891e9543 0x2a541f78a1690a7)) (q (w 0xaa414d4aa38af6 0x21ca552c309060e 0xc1a553c3bb0782 0x2aae10c8aa98296) (w 0x2ab608681090011 0x2abe13582e710cd 0x11d2558c31306c5 0x128a559c3db000e))) (q (q (w 0x1a443594ab5870a 0x28ce0728a32956f 0x17d4173826b06bd 0x1ad435986670cca) (w 0x178c10786149573 0x83c1834abb8bd6 0x2afe2f9861e957b 0x16d43184ac18842)) (q (w 0x2b1632d86989587 0x21cc50b85b50afd 0xa4c1654ac78bf6 0x4ec06980f69593) (w 0xcdc0d84acb8272 0x1a6448e8360959b 0x17ac1fd8a62923b 0x196c3504a638bc6)))))) (q (q (q (q (q (w 0x2b4620e855a959f 0x1bc41024ad39336 0x109c2ad42058dca 0x2b561ae82be8de3) (w 0x1afa56bc02b03b1 0x2b5c2cd4ad98c0e 0x12f43514ad78b3a 0x178a56ec55915b7)) (q (w 0x16fc1bd4adf8bfa 0x139c26e837a95c3 0x2b962dc859a95c7 0x27ea546c5b91519) (w 0xdea573c59b076a 0x1a92574c4f909e2 0xfd44114aeb8b66 0x16fc35248238916))) (q (q (w 0x2bbe2fe862895db 0xd82578c60106f5 0xcdc3624af38626 0xccc3614af58c06) (w 0xf2452f4af78cfa 0x2be614882d094bf 0xb3c24385970975 0x2bee08786a50d46)) (q (w 0x2bf619882850609 0x6c257fc2b10d0d 0xd1c3624b0193ea 0x17043524b038c06) (w 0x2c1e01c8138960b 0x2c262e481ad0d0d 0x285a585c5710bc9 0x17140d84b0d8ae2)))) (q (q (q (w 0x21ce4b68872961f 0x11a2588c3470361 0xa140d8446188c2 0xb3c16681cd08d3) (w 0x2c5620e86309627 0x166a58bc02912f5 0x118c55a4b19895e 0x2bbe4b68aee9637)) (q (w 0x2b5a58ec6730d45 0x8e43614b1f93ea 0x29be19f8a6e9643 0x29ca591c2930609) (w 0xa343294b25884e 0x1b405c4b278ce6 0x2cae30486c09653 0x2cb61bd86071405))) (q (q (w 0x292e3278a4b0ca1 0x2972597c29313d9 0x17f41bd4a5d862e 0x2cce1ea837a9663) (w 0x1a8a59ac31f11ed 0x1b8c37a4b378cfe 0x19ec35146e384de 0x17042d981dc8deb)) (q (w 0x2cee33d837a9673 0xc1259ec5ff0c5d 0xe2a59fc2ad0562 0xe2e25284a3002e) (w 0x2d061bd86011259 0x17ec553897709f5 0x2b7e1ea8ade9687 0x6c25a2c65d0d65))))) (q (q (q (q (w 0x14f25a3c341067a 0x6641b64b4986ee 0x99c13586d49697 0x2d3e1508280969b) (w 0xda25a8c47106f5 0xfbc4ad4b538326 0x2d5e20e855696ab 0x193a5acc5a50b41)) (q (w 0x242a5adc46d0ce2 0x25dc1bd490b886e 0x13ea5aec5fb154e 0x1025afc37506f2) (w 0xac41b44b61803a 0x16dc3154b638d12 0x25562da895496cb 0x194a5b3c2970611))) (q (q (w 0xfbc4af4b69851e 0x2dae384872e92bf 0x2db62cd83c11089 0x2dbe1bc86071259) (w 0xdea5b8c38f15c9 0xb8c36a4b7387ee 0x2dde1bc861096eb 0x157434d861d06c9)) (q (w 0x2de619f81b08c3b 0x128a5bdc4630949 0x169c3124b7d88c6 0x2e06431830496ff) (w 0xb2a5a0c8851681 0x19f43514b8384e2 0x2e1e33e86c2970b 0x1afa5c4c8230d3d)))) (q (q (q (w 0x19dc3614b8b8c02 0x2e3e33b86c0971b 0x2e461bd83fb0c51 0x18a213fc27f0d8d) (w 0x2e4e30386bf0d3a 0x1a8c1b4849115fd 0x2e5e19481b0972b 0x1a845ccc48d0d0d)) (q (w 0x2e7629486b29737 0x2e7e33386650be9 0x14225d0c3f300ed 0x16943124ba38282) (w 0x2e9e2bd8844974b 0x2ea601380df0011 0x1eda5d5c1f30491 0x8541844bad85d2))) (q (q (w 0x2ec626c89ce975f 0x94a5d9c3170d69 0x13643db4bb583e6 0x16b42d785f4976f) (w 0x2eee17483609773 0x2ef619a83310361 0x2efe171831b06c1 0xc6c1b082a50d65)) (q (w 0x96412d86cc9783 0x14cc297837a9787 0xc341708360978b 0x2f2622388a6978f) (w 0x2f2e12c825b0351 0x2f3624684830c9d 0x166a5e7c08d04a9 0x8541294bd18ae2)))))))) (q (q (q (q (q (q (q (w 0x2f562bd8bcc97a7 0x9525ebc1a50261 0x120c23a4bd98b2a 0x2f7615486c297b7) (w 0x2bbe2768aef12b9 0x29225efc1c90b39 0xfc41ed4a498906 0x27ba5f0c5eb0bca)) (q (w 0xcec1b449ef96d6 0x2f8e14b830496d7 0x2f9619c814902dd 0x2f9e0b880d502e9) (w 0x30c0f783c51359 0x2fae0f681de97d3 0x276654a857b13b1 0x19425f6c3c106f5))) (q (q (w 0x26625f7c28d0ce6 0x7241284bf1941a 0x2e5e1958b9697e7 0x2fd618380e10605) (w 0x5b40b7823700ed 0x2fe60a088dc97ef 0x1dd25fdc1b304ad 0x12443514bfd82fe)) (q (w 0x300618b877497ff 0x1e22601c6590f39 0x2c243514c0584aa 0x6cc1614b098d4a) (w 0x6ac4654c078b46 0x302e1f684529813 0x196432782ad0531 0x303e0e982ce981b)))) (q (q (q (w 0x762608c2350c55 0x304e2cd85a303da 0x3056188817d06c5 0x178a60bc3931825) (w 0x16824e3c5eb138e 0x6dc47b4c198782 0xfec29e41b7837e 0xbfc0dfc6c30d82)) (q (w 0x98c3a14c1b8ca2 0x307e13d8642983b 0x1882610c5ed0bcd 0xafa611c6a50b4a) (w 0xab43604c2584f6 0x30a612082f4984f 0x1852615c6bb15fd 0x942d14c2d8472))) (q (q (w 0x97c5584c2f8046 0x30860f98c209863 0xbd45c1c1b31705 0xe3c60c4c33848e) (w 0x30d630686c49833 0x772598c8d11661 0x16fc3144c378b2e 0x2fb65f686a09873)) (q (w 0xfbc15489ff0bd1 0x2fb430086bf0d82 0x19bc328864f01ca 0x17a633786a3179a) (w 0x27fe2f283f10bd5 0x2f3432784ab1495 0x30ee040873c97db 0x9843c74c3d8f22))))) (q (q (q (q (w 0x31061c28408987f 0x1dfa621c42b0c49 0x14543d04c458642 0x31260ea8254988f) (w 0x17fc2f24c4b985e 0x2fb65f686a2989b 0x1f32627c427080d 0x6043ba4c5184c2)) (q (w 0xc1a62ac78f18a7 0x30b64ff85e5185a 0x1bca62bc31305e9 0x22101c2030da2) (w 0x944011805917ea 0x81c379c30704a6 0x94402c8a6498b3 0x2e5c1b54a6584a6))) (q (q (w 0x317662c81b098b7 0x1a1262fc2070361 0x1b14630c6c10922 0x3196328879c98c7) (w 0x319e18482310609 0x31a62f685770ba9 0x1f3a635caa1073d 0x2bd2636c7d3070a)) (q (w 0x318619b860318c2 0x238a637c37d0b45 0x121423a4c71866e 0x250e4a1868498e7) (w 0x3022590cb210d7d 0x180c2f24c758c12 0x1a0a63cc20b18ef 0x10d43f346839286)))) (q (q (q (w 0x145c3c349438852 0x13643ac47878a2a 0x25b431847598f0a 0x1f0428b87788f0b) (w 0x31ee2fd862a8ef3 0x31f636a87230aed 0x101a63fc3cf0809 0x7441684c81879e)) (q (w 0x25164a287e89907 0x1e2642c66f0d81 0x321e05c80c107f2 0x23f609c88fd0261) (w 0x1842644c32906d1 0x8545f04c8b87f6 0x323e10a85ea991b 0x24ea527c65b149d))) (q (q (w 0xddc2a1493b8782 0x1e1c46a454386ea 0x2f8c071865291ab 0x324e2a287929923) (w 0x322e3608c8b0d85 0x11d264ac5470f21 0x15143ca4c978a8a 0x1dd264dc7931933)) (q (w 0x71c5e74c9d8a52 0x84c00481b1193f 0x2240044ca1840e 0x94c652c08d1947) (w 0x112c1bd4ca19942 0x9c12a4ca7888a 0x19f45884ca98042 0x145c3d087750d8a)))))) (q (q (q (q (q (w 0x8d40d84b118a2a 0x32b66548a269957 0x14f2657c2cf0596 0x124454183f5110a) (w 0x8d436288711963 0x8e462c4cb38462 0x32de1058c4c996b 0x1a8c65cc3c1140d)) (q (w 0x281c3524cbb8d42 0x32ec343848d06ee 0xec4006802e997b 0x3436b81a8801b) (w 0x3605380a9044e 0xbe22b837508b1 0x2f42053c37908a5 0x17c18240a986fa))) (q (q (w 0x89e15682b11352 0x87a1d8c23504a1 0x188222bc25500b6 0x15fa22cc2610b4e) (w 0xcbc1b346d78c92 0xddc4b68ac297a3 0x17ec53d891e997f 0x1b0465886c494f7)) (q (w 0x33062d9862a9963 0x3052661c609151d 0xcdc3c68cc584be 0x1e3c1a387750e7a) (w 0x18246618cb10682 0x33262ca8250998f 0x32c43158231189a 0x1afc4b6867b1812)))) (q (q (q (w 0x331c3c48cc3110a 0x1ec1294ccb8c12 0x107466587991902 0x331c3c487910462) (w 0x331e3048cc31962 0x1e54665c5170ab5 0x5f420e8cc7199b 0x1e3c1a387750e7a)) (q (w 0x18246618cb10682 0x331c21f8ccc998f 0x1dd420e873d02fa 0x32c41a0878f068e) (w 0x332a663c6091986 0x113c3ca8ccd8302 0xd043ba878f198e 0x10746618cb1068e))) (q (q (w 0xccc3604cc38c12 0x122c3514cc78cfa 0x5542a6853d199f 0x3344442879499a3) (w 0x18c42df8a830eea 0x331c57b83fb0cfa 0x33443138b8899a3 0x2e2633e8af7198e)) (q (w 0x208c35086b70c51 0x1a82668c5c1160a 0x10742ae4cd38b82 0xce43ba81810c66) (w 0x23441bd4cd58d8a 0x336645e864099af 0x12f466a860719ad 0x17046688cd30cf6))))) (q (q (q (q (w 0x334c5e8878e99a7 0x25742218b9299a7 0x1a946688cd30f2a 0x2e265c481b10b82) (w 0x1b025c9ccd90f39 0x2e140d84cd18bf6 0x221456c4cd3960a 0xe0c41f4cd592ba)) (q (w 0xd842c581f905ca 0x15742ac83e70bae 0x22f43ba878f02f2 0x2f341858345067a) (w 0x1e4c3ad847b0d86 0x181c5718ae906f6 0x169425e86bf0bda 0x16fc66a8795053e))) (q (q (w 0x1a7448f87990afa 0xd9a66bc5b30f2e 0x193c3ce4cd9867a 0x1e3c0c0855899b7) (w 0xdec30386c1067a 0x143c541848b0eea 0x6c466a879519ae 0x1e342e085bf0d3a)) (q (w 0x2e2666984bd1712 0x181c1bd867b0d41 0x334c31883bb0c56 0x32440a64b899712) (w 0x334e181830500be 0x1e5a32bc6570f39 0xf3c2854cd5917a 0x3376287855899af)))) (q (q (q (w 0x1b0a66fc44d06f5 0x2b8c5ed4ce1868a 0x33960fe85d699c7 0x339e1e083b51065) (w 0x1e8c3ad84e50f29 0xa543c5869905be 0x2a541e483d70012 0x12f43cf8a0f0c02)) (q (w 0x1964327865b17aa 0x1c4e344e58af6 0x33a60e681c90532 0x196433989dd0362) (w 0x2f6a675c57b0c9e 0x11742514ced81ca 0x27fc25e8ceb19df 0x2a5430287930af6))) (q (q (w 0x33c65ea837b07aa 0x33b63278ced0ca1 0x33b434e8cf10b39 0xe6c1cc837d0af6) (w 0x19cc5804ced871e 0x15ec1bc8a4a99e3 0xa244fb81b099e7 0xf6467989d90bd2)) (q (w 0x194450080e50012 0xe642bd8ced19e2 0xf545a84ced8736 0x8d41088a950012) (w 0x2d461c7839b19da 0xf641bd84710011 0x15ec5a885eb13fe 0x16725a8c38f0736))))))) (q (q (q (q (q (q (w 0x33ac0d88ced8b76 0x27fc1ea8a950c0a 0x193c338867306f6 0xe3c1cd857b16a2) (w 0x1dd428f86ae96a3 0x1a2415880e302e6 0x11d406c8a4b0cb6 0xffc30087a1141e)) (q (w 0xf5454a85ed07f6 0x5ca678c57b06f2 0xbd4679c7750616 0x1543c682fb0282) (w 0x17ac0f989dd00be 0x1224238800907b2 0x15ec51a827112fa 0x16dc674859c99eb))) (q (q (w 0x276411a89dd0362 0x33a62bd8a950bd6 0x8cc0b987370ee9 0x1e34138821b1446) (w 0x6c42db862c8e6f 0x18b62ef8737196e 0x6c439bc5b70c61 0x18b61ec862d189a)) (q (w 0x8ec11c81730ee9 0x1e842f68615147a 0x82c2e68ad69447 0x72412a4cf78356) (w 0x33dc0d8821b19f3 0x1e343168a231146 0x24431829501c2 0x33a420a840d07b2)))) (q (q (q (w 0x19e424a86750f42 0x25f451a8cf50c9e 0xe3c5a88cf106f6 0xe662bd83990736) (w 0x139409b89070d2d 0xe643c8837d07b6 0x1e7c2bd864f0cb6 0x16dc0f7839f0f36)) (q (w 0x7242ce8aa10b4a 0xe642bd81b10436 0xde4507440d80c6 0x8c455183db0d8a) (w 0x35c06e878b081a 0x14072828f052a 0x18c2ef83990af6 0x10561678298881b))) (q (q (w 0x1cac5078a4b0cee 0xa401583db06f2 0x18c2068009073a 0x3002206c57b0732) (w 0x1b1450744e582e6 0x2a8c1ed83790e56 0xe642bd840d05fa 0x11d2206c0630bbe)) (q (w 0x20d2316c39f000a 0xdd450b472b873a 0x196451a872b0c5a 0x15ec2ef8063081a) (w 0xc1c14c440d8732 0x7341ed800700c2 0xab430186b90362 0x2acc3278659141e))))) (q (q (q (q (w 0xe641bb83931542 0x15ec20689ff0bca 0x1ac428f8cf2906b 0x1e8432d84950d5e) (w 0xe7c2368a970c9e 0xf6c001805700c2 0x17b441a837b12fa 0x15ec20685e513fe)) (q (w 0x19e4674440d8732 0x28d42368a970c9e 0xb3241ac57b06f2 0x173456b89078512) (w 0x2a6c14c4a23835a 0x288c34481b10ca2 0x17f43008a0f096e 0x8641cf883506f6))) (q (q (w 0xe640018007042e 0x10342f58a95046a 0x2bc450744b78af6 0x15ec1ce872b106a) (w 0x283a41ac40d152a 0x15ec1bd862d0c02 0xa3412a821a9447 0x17ac54a8235137e)) (q (w 0x15ec51a8379185e 0x1d6c26784a2937f 0x193c22e8489026e 0x288c5ea89bf0cea) (w 0xe7c2cb801f0052 0x12dc41a879313f6 0x1e7c1cc837d0af6 0x187a25bc40d152a)))) (q (q (q (w 0x20d605e873d0856 0x26fe12680bd1879 0x10ac511c6310f35 0x2f439e8c3b0812) (w 0x1544df878896a3 0x17ac0f98917042e 0xe641dc83b3081a 0x15ec25b8aa10366)) (q (w 0x33a62678a669803 0x2ea406c81370eb6 0x1e2c4e382970cb2 0x19dc0d881cd0392) (w 0x15ec2f58a95046a 0xb343c54cf18cb6 0x4dc3ad84cf14ce 0x283c0728ba901b2))) (q (q (w 0x24525865b19e2 0xee455087931802 0xddc1da8393072e 0x15ec3cf840d096e) (w 0x17ac11a8b00881b 0xdd41da8ab3152a 0x19cc33883990af6 0xe64395862d081a)) (q (w 0x33aa25bc40d0ce2 0x6c42dd859d0056 0x10342bd8a95046a 0xac0e489e88c5b) (w 0x15ec0d885bb0b3a 0xac420472b881a 0x1e524f4c59d15ae 0xdf41cf85450f46)))))) (q (q (q (q (q (w 0xa420a4c018f22 0x27a42cb8c01000a 0x1cac0d5820f0416 0xfb41f88a290f36) (w 0xdec4ff862d0792 0x103433986710732 0x139220ac57b0cb2 0x8e435786b10a1e)) (q (w 0x82c2f285ed0476 0x2c042bd81ab13d2 0x218c07080d70f1a 0xed42dc83970012) (w 0x19cc25b8659082a 0x1e84206857b0cb6 0xe5e206857b17da 0x6c430188711145))) (q (q (w 0x17a4328828913ee 0xe7a20ac57b0cde 0x338c34f84b30b72 0x27fc00380030c9e) (w 0x103420a83970422 0x1a9225bc3990af6 0xdec1da84e58b72 0x8444ff84b70ce2)) (q (w 0xe5c14489f70362 0x12de2bd840d082a 0x27d458f8cb50361 0x27fc1bd83b50b72) (w 0x19cc14c89dd0bca 0x1c001857b0ce2 0x12dc2068415072e 0x12de206857b17da)))) (q (q (q (w 0x23643c481eb16a1 0x8d410b80550362 0xe4c559462d8f22 0xe642f589ff06f6) (w 0x15ec25b8a350cb2 0xe641be862c8e57 0x16740318a95122e 0x1cac10881b10b76)) (q (w 0x19443398415072e 0xe662bd840d096e 0x17f41bd88d113e9 0x84454a81b10732) (w 0x28d4339872b00c6 0x10541cb84b70ca2 0xdea1cbc57b081a 0x27621ccc5fd0b6a))) (q (q (w 0x19dc1cc85cd06ea 0x194451a8673081b 0x2a5460981b10512 0xc03182170422) (w 0x20cc2bd85a303da 0x75400444b7872e 0x193c328821b01ca 0x86a316c67317de)) (q (w 0x394146800903aa 0x1032395c64f0ca2 0x6c4316872b0cf2 0x168c0f682350bbe) (w 0x12dc1cb88330af6 0x1e2c16f8696881b 0x26fa4ecc79f03ae 0xdec56f83ed07e6))))) (q (q (q (q (w 0x4dc3ad49bf8b6a 0x744df8b6d13b2 0x16943c48c13185e 0x2a540f981b31066) (w 0xb34159865b081a 0x19dc33c8a0f1752 0x6bc316872b055a 0x15ec1cb85a3096e)) (q (w 0x1dd443f816e937f 0x141c0a0850f0a2a 0x1e4c674875b0a1a 0x2164004847301c6) (w 0x1e2c4df823f03aa 0x1e8422e8ba9059a 0xac41598677141e 0x1e7c32d8679055a))) (q (q (w 0x168c0d7862d0e56 0xf2425b83970af6 0x304a316c40d152a 0x192c23a8005059a) (w 0x18b40d8820b090e 0x168c5d4883303da 0x1cae25b857b072e 0x39438fc71f0011)) (q (w 0x1e54588850690ff 0x16e44af872b0a8a 0x21fc3288a350d12 0x2a541e484b708ba) (w 0x6c4353820f081a 0x15ec2d181ed0c5a 0x304a395c3971066 0x168c38f8005052a)))) (q (q (q (w 0x21fe28786c48e3f 0x103454a83c90a0e 0x1cac3d0845d0462 0x12dc105871f0cb2) (w 0x7b431681b1041e 0xe5c419857b0b46 0x12de661862e881b 0x4dc3ad82df057d)) (q (w 0x6cc11f8c13004e 0x1e42316c78b0b46 0x245c1ec8057106a 0x18b43c481d50012) (w 0x194413882890556 0x6c41de83c50cee 0x1e7c3cd85cd16da 0x169420a85fb0c06))) (q (q (w 0xe5c41985a303da 0x10342f285ed0bd6 0x32d414c44158af6 0x92a316c1af03a6) (w 0x2f439e8c3d04c6 0x6cc38f891707b2 0x10342f583970b46 0x188238fc7890af6)) (q (w 0x30bc05e873d04c6 0x1e2438f82931826 0xf1434486510c5a 0x16942e68377077a) (w 0xe5c41985a303da 0x8ec0d7879b0bda 0x179420a89ff0c2a 0x2fb2316c57b081a))))))))) (q (q (q (q (q (q (q (q (w 0x20cc2dc837b0ce2 0x15ec20689ff072e 0x3fc603462d8c5a 0x7409b875b05be) (w 0x1e2c2d18c13004e 0x1840b9471f8f26 0x1c7c0ea800900ae 0x1e342368a3d0eea)) (q (w 0xa3415482ab0c9e 0x2f5451a86790512 0xe643cf81b112fa 0x1e8431685b3189a) (w 0x20cc2d181ed082a 0x17942f685eb072e 0x28d220ac57b081a 0x31341cc81b1051e))) (q (q (w 0xe5c41985a303da 0x10542bd840d0bca 0xddc3388ba68c5b 0x283c2dc837a8e3f) (w 0x193c0d886030e3e 0x168c0f680e5051e 0x27fc2f283971066 0x18b420a857b081a)) (q (w 0x6bc33b8614882b 0x28d41bd85b9136a 0x27fc31684150ca2 0x168c0f6840d0bca) (w 0xe5e2bd83971066 0x54a206c91704a5 0x1a943cf441580c2 0x1c7e25e84c70c5b)))) (q (q (q (w 0xd361a681af069d 0x16421a7c1871459 0x504285472b8ae6 0x131c2678766906b) (w 0x1dc42648802936b 0x13643b24771936a 0x39414e47658fde 0x11524dac2ad0c96)) (q (w 0x19624dfc37706f2 0x1d943fb49d988ba 0xf3c40b47658ee2 0x1fde15682ca8ee3) (w 0x2f24f4c9b50599 0x4440044a3d878a 0x133c26c8c9a9567 0x2002580c75b0f3e))) (q (q (w 0xd9a588c76f0992 0x15243c84b1f8682 0x2e9e02d825096a3 0xb3c16580dd0539) (w 0x301e0e281b09803 0x326e3cf84c70f25 0x33ae01a810d0271 0x952436c21710d9)) (q (w 0xffc03b4ba7974e 0x5bc0ba86c500a6 0x10fc2278c3c99e3 0x33d61cb879c99e7) (w 0x12345984cf78f2e 0x2cc635288e70d42 0x239a67dc1ed04a9 0x9b43114cfd8b82))))) (q (q (q (q (w 0x34061c284a699ff 0x340e2be81c90361 0x1e52682c32d06d1 0x1aca683c73d0312) (w 0x14544e7869906b2 0x342e10a89a89a13 0x2a0428789370c45 0x18043624d0d884e)) (q (w 0x344633f837a9a1f 0x4ea689c01b0081 0x1a041bd4d1581de 0x34665748d149a2f) (w 0x172c1e083c50275 0xdd41bc84fc9a37 0x12b62568a489a3b 0x2e82524c4911855))) (q (q (w 0x341c3c74ba180ae 0x2dae0c78b6a9857 0x320a61cc43b1871 0x137c50a4c838226) (w 0x31860d78c60942b 0x33f268fc1811395 0x137457d4cfd8356 0x264001809a95f7)) (q (w 0x26e29b8a148133 0xd9a50ac2971921 0xdd45634c918552 0x2eee0c38bba958f) (w 0x1842690c31106c5 0x71c12a4d23846a 0x28d434486509a4b 0x34a619086b29a4f)))) (q (q (q (w 0x2faa695c5730b19 0x1d5a696c02b0b2e 0x87a697c7ed0852 0x34c61288ba7046a) (w 0xb32699ca6f06cd 0x163a69ac545022e 0xfb41ed4d37870a 0xd9c15482cc9a73)) (q (w 0xa7400281dc9a77 0x74c0e288ca9a7b 0x350601082ce9a7f 0xdb2657cba7195d) (w 0x74c65d4d438ad2 0xa2414a89a49a8b 0x351e6a282ce934b 0x17326a4c05f14c9))) (q (q (w 0x1cf26a5c59d1542 0x10ac6a6c795033e 0x8cc05f4d4f884e 0x354e4be8a4a9aa3) (w 0x86a6aac5170ee9 0x355e2f285e300c6 0x1a822d8c7250b61 0x10ac3f047258562)) (q (w 0xab41664d598e96 0x29bc1b44d5b8d42 0x357e350879e9abb 0x18526b0c545022d) (w 0x168a6b1c5e513fe 0x2dec3f74c6b98d6 0xf3c2ed4d659002 0x1cd620e87349acf)))))) (q (q (q (q (q (w 0x71412882fd0591 0xd9c44c83290362 0x35a62b4862e8593 0x1bca6b5cd270f39) (w 0x182425b4d6d842a 0x35be06d814c896f 0x6826b8c3c50085 0x1e26b9c441087e)) (q (w 0x24405e4d7587fe 0x1a842468afe9aef 0x2f442e083670d4a 0x226464882930362) (w 0x2bfe06d8304891b 0xd9a4f1c9e30609 0x36c1664d79865a 0xb326bec14d1af7))) (q (q (w 0x17743154d7f821e 0x360e30486c49b03 0x2b2469381cd0af9 0x7b44734d858526) (w 0x36262318c929b0f 0x362e30486831655 0x1fa26c6c2350605 0x1bfa6c7c7530856)) (q (w 0x23ec3ce46e78dce 0xc1c030814c8dff 0x159c3514d9197ea 0x36562d386969b27) (w 0x19626cbc28d0f39 0x43c09c4d9981c6 0x6041b6878e9b37 0xe40d84d9d82ee)))) (q (q (q (w 0x36860bb836c9b3f 0x1e3a6d1c6530f39 0x21440044da586ce 0x36a650486a29b4f) (w 0x36ae2348335060d 0xdb26d6c08904a5 0x36ac1844daf831e 0x36c614983029b57)) (q (w 0x36c1844db38f3a 0xb326dac291059a 0x36de1498ac9004e 0x72c6dcc4690599) (w 0x2d343864dbb804e 0x36fe2d986a09b7b 0x9426e0c32906cd 0x32a40044dc3840e))) (q (q (w 0x371e2678b7a9b8b 0x532559cc831565 0x2ddc3424dc98a6a 0x16825bbcc8b18c6) (w 0x333a6e5c57d073a 0x33543204dcd8cf6 0x35060118d4099ab 0x373e1de83bb0d49)) (q (w 0x25ea1c8c3910835 0x13dc08b4dd18962 0x1a1a6eac4e31ba7 0x24aa6ebc293050a) (w 0x95a6ecc30900b2 0x29941844ddb83a2 0x377e16382509bbb 0xc0a6edcd411bb5))))) (q (q (q (q (w 0x118c2864dd99bb2 0x378e1998acc9bc3 0x226f2c10f0eb5 0x98c39e4ddb9bb6) (w 0x2414883049bcf 0x7446a082549bd3 0x37b608882cc9bd7 0x31aa6f7c1d30595)) (q (w 0x12e42d14df1839a 0x142452786b29be7 0x2e4c48a85e49beb 0x2e4e5cd86a4922b) (w 0x36743ba4b9b8b82 0xe143c84d9d865a 0x1e842948ad09bef 0x36741968775065e))) (q (q (w 0x131c2ac4df98f2a 0x18ba6fec7931bf7 0xc2c6fc8dff921a 0x1dd419787a10a52) (w 0x36a26fcc795065a 0x37f2700c9cf097a 0x1e44700879f0a92 0x14a41858d9d0de2)) (q (w 0x1dd419787a10f2a 0x36766fc879b065a 0x1e746fcc3970f31 0x38162dd8b929c07) (w 0x17d45dc84cb0d29 0x381e19983049773 0xb3a704ca330ca5 0x81c5fa4e0b838a)))) (q (q (q (w 0x2b5e2d98ad69c1b 0x2e22567c5a5159d 0x1a82707c3670682 0xcbc1814e118cde) (w 0x5bc02980769c27 0x5043ba4e1582ea 0x38660de82469c2f 0x20363db81bd1019)) (q (w 0x25ba70dc4410c61 0x1a5c37c858d0cb6 0x387613886f892df 0x31da54cc28d1531) (w 0x9841b14c77841e 0x38866dd82ce9c3f 0x388e06382790589 0x6a2712c3ff0c29))) (q (q (w 0x220f2c1e5054a 0x9c158822715fe 0x389e15682cb059a 0x2b6a60fc463183d) (w 0x2bc0204e298cb6 0xf3c40340af877e 0x201e2048407070a 0x1cfe4a7873f0fad)) (q (w 0x194a4a7c0070531 0x74c1d84e2b8526 0x28ee18d8a3a9c5b 0x1bca55fc42d157d) (w 0x2344314e2f8472 0x1cc2718cba704aa 0x27cc23a4731969a 0x38d62a989509c67))))))) (q (q (q (q (q (q (w 0x148629285210e19 0x19a615287310cd1 0xb3a398c4d51385 0x30024e1c1d70216) (w 0x1c842bb4e378c6a 0x19743338c7c9c73 0x27f60ea89fc98fb 0xc1271dc5ad0e19)) (q (w 0x540e14e3d8516 0x10b411485f88387 0x1b522fcc6250c42 0x376216ac2dd05aa) (w 0xc7c2d842dd8426 0x37660a480088b63 0x1ac271fc0cf0e29 0x1882720c6210d1e))) (q (q (w 0x1632721c6970d56 0x2aac0044e45837a 0x392610b82529c8f 0x94a461c0891185) (w 0x30bc6354e4b8126 0xb5616a870c985f 0x1562726c09504a9 0x1b542908ab7956e)) (q (w 0x393e5df83610e62 0x1a8a55bcab706c1 0x7246764e5189ee 0x17da729c57b19db) (w 0x113c31745f78dca 0x395e1ea85e69cab 0x310a72cc03b06f5 0x28d423a4e5b84da)))) (q (q (q (w 0x10a42ad4e5d8cb2 0x1ad42e9850a9cbf 0x398652b896c8ba7 0x18c2731c45717e5) (w 0x29041bd4e658766 0x266c223844d15d2 0x39a62db8c7a9ccf 0x39ae3628a8f1505)) (q (w 0x17b443f4e6d8c12 0xf141df863090ff 0x4ec07481189cdf 0x10b46de4e718272) (w 0x39d60118bea9ce7 0x1a9273bc5171745 0x39ee2e08e7995d2 0x13dc33d8ca70add))) (q (q (w 0x39fe33786c29cfb 0x1b22740c5af11ed 0x1b264518bed0bda 0x9342c881fd0af1) (w 0x1b6c082800f002e 0x9cc13c8bc30dd6 0x6f415f82c3184a 0x9e471182f6801f)) (q (w 0x41615c8246802f 0xdea15ccc5710ce 0x1b6e31788d107f6 0x155a364c57b0d91) (w 0x14546fa4e2389aa 0x1aca741c2f704e2 0x7f417a4e858a2a 0x3a262bd85e89d0f))))) (q (q (q (q (w 0x18ba745c0e50531 0x122c36d4e8d8bf6 0x3a3e10585e68db7 0x136e374871909b5) (w 0x18bc318860b15c1 0x1ba62238cde8c17 0x3345a747198c16 0x2fa066c2f905ea)) (q (w 0x2e9c6564ae180da 0x2d3e0e98c0f0596 0x32b665d82ad1979 0x32c266fc5730c89) (w 0x22748c62f151e 0xf045414e93820e 0x3a5644b8e111cfe 0x163a49ec44d1279))) (q (q (w 0x11343184e978366 0x1b640434e998b6a 0x13e43524e9b8002 0x25943124e9d8b72) (w 0x9845584965897a 0x3a862e1837a9d3f 0x3002751c3cf1265 0x2cc43154ea5838a)) (q (w 0x3a9e4e787dc9663 0x2082141c6fd0505 0x7409b46fd8a2a 0x3aae10388e69d53) (w 0xb4c16b82650351 0x2462756c36106c6 0x118c3214eaf84be 0x2aa61098aa89d63)))) (q (q (q (w 0x2234759c9cf0f41 0x5ca75bc1771d6b 0x3ae619a8dab0466 0xc14184823106a5) (w 0x3af66db80089d77 0x272e26389cb0ee9 0x3afe11c8235060d 0x5dc3cf89cb0f41)) (q (w 0x3adc3ca49cb831a 0x1f4444a89949d6f 0x6c42e087b4932b 0x6cc1218c049d83) (w 0x17043184c0580f6 0x312604a8c489d87 0xd92762c37d0835 0x3ab2763c2d704d2))) (q (q (w 0x3b1c38687091476 0x156c26284bf085e 0x5dc217c515139e 0x1e2c0c68ead8e7a) (w 0xc9e37383269d93 0x11a2373cec90f41 0x4b416781ed1d72 0x3b2635186a10256)) (q (w 0x3ae64e68eb90361 0x3b2e183805502e5 0x1454766c98d0f39 0x4f40a580091b6e) (w 0x15fc48a4ecf919e 0xbf40d885bb0f2e 0x24765830b066a 0x2e6407886a51d72)))))) (q (q (q (q (q (w 0xa14764865b1bae 0x245646782710526 0x4ac0d881ed0d49 0xb341658331066a) (w 0x1b9c7678915060a 0x2302373c7a11d6e 0x245635181370ce2 0x2442302c6050bcd)) (q (w 0x17045984911870a 0xc8428f8e009d73 0x5dc3d08ec98eea 0x2fb2373c6e71d6e) (w 0x2e7275bc64b0c9a 0x38025cec6a10cb6 0x5dc768c7750642 0x3b5657486a29da7))) (q (q (w 0xdec76bc5c50d49 0x3b6e11c8cc09db3 0x1e3a764c1771d91 0x89c0d846e78dce) (w 0x3b7604a8256844f 0x38a62528e290c85 0xd9a373c6e70f29 0x12f42ac4edf9b3a)) (q (w 0x1d1c21387509dc3 0x15e472247479286 0x250e0f682ce8ea3 0x244de8d850361) (w 0x1e6c21a855a937b 0x1b9e76f86e69dc7 0x1e82772c5bb0b41 0x3b4a756c78f1d5a)))) (q (q (q (w 0x1b9c2878ead031a 0x3ab63c5878f0f42 0x3ab46fdcdfb0f3d 0x3ab6373850f02ee) (w 0x3b4e0b2815f0609 0x2b72773c4911bad 0x3b9c2878ee982ee 0x5dc6fd86e71d5a)) (q (w 0x272a756c6e70a1e 0x3ab476981a51d92 0x3b7c37387a10f1e 0xf0427e46e78f2a) (w 0x272e35186a10916 0x3b0a756c5c506f5 0x81c1294ec98882 0x28f66e78a3c9dd7))) (q (q (w 0x2eb64818bad0eb9 0x240e48189530ec1 0x31324a9c0ff0eb5 0x12743214eed841e) (w 0x2bdc73f829a9ddf 0x3bc619c814902be 0x38a2779ceb10ea5 0x225c14d4ef588c6)) (q (w 0x3bde3738b8501c2 0x8740b9860100ed 0xa6c11a800701d2 0x1e7277cce7f0d8a) (w 0x3bd6438866f1dea 0x3b8a77dc5c50e3d 0x2a0c77d81b1096e 0xc1c77c850f0e7a))))) (q (q (q (q (w 0x2e140bb8339031a 0x37409b4ee3897a 0x225c33d829b1182 0x3bee5c280390d46) (w 0x19bc77a8eef0f39 0xc1c0d888710cb6 0x3bc47714eef84e2 0xcdc77b8eee9dc7)) (q (w 0x3b8c0d28efb0362 0x3b8e25e86e7170a 0x19bc70885931835 0x106c1be8b7d0f3a) (w 0x22c57484390746 0x364427c84f10006 0x3bc477b814d034a 0x1b9c18082ff01c2))) (q (q (w 0x306e3378a4a8117 0x6c2777ca831df1 0x1b1277acb851df6 0x17140d8823519ba) (w 0x2e1477c8a830d4a 0x3bba77bc339060e 0x3bdc27c8a8315ee 0x5dc19c818d060e)) (q (w 0x3bde28b85589ddf 0x9843cd4efb8eea 0x22c7778efa9dfb 0x1e5477186e702ee) (w 0x18045748ed88117 0x8d433d821d0362 0x226c57b86c50d86 0x3b6619c8ed30606)))) (q (q (q (w 0x178a771c039026d 0x19bc7664b339666 0x35477181b110e2 0x226c09e814d01b6) (w 0x3bbe5c283050606 0x2e2477fce1f0f35 0x145c777830b066e 0x1e3c25e87890eea)) (q (w 0x3bec3ca4eef8f2a 0x3b640d28eef1df7 0x22e37381770116 0x9c476cceb10f39) (w 0x12f4351865b0526 0x10d47794eef8116 0x196c76c4ef38aba 0x3bcc3cd4f018d46))) (q (q (w 0x1b1436186070cb6 0x3c0427c8ae91506 0x9c41498eef0f2a 0x1b9c19c808b02ee) (w 0x226c0044eef831a 0xce47778ef3945e 0x3bbe04588cf0dce 0x3c02781cd910bcd)) (q (w 0x1e543ba85171dc2 0x22c0bb82710526 0x2b3444d4eef9dde 0x1a940f68009159b) (w 0xb2c517812b170a 0x22c4678eef059a 0x181c362408b8dce 0x19ec2df8a8306f6)))))))) (q (q (q (q (q (q (q (w 0x92a777c6a30d4a 0x22c3c94f05837a 0x3abc39e408b8a92 0x3abe3c7878b0f3e) (w 0x1e240458177031a 0x1dd42638ef69e0f 0x5dc7838f098f3e 0x24943214f078116)) (q (w 0x118c2ac89258a1e 0xce43cf879d098e 0xf642f34f0b82ee 0x3c3e1be8b7c9e1b) (w 0x3c1c1498f0b1e11 0x1b9c045817704e2 0x1d4c2a088189e17 0x363619b8d8c8a83))) (q (q (w 0x2dea786c2191e19 0x131c2a0885b90b6 0x17ec2ee8e5d0f3e 0x1b140a48235043a) (w 0xce418283031136 0x15060bb818d1da6 0x3c461998e270d81 0xb34749c10b1d25)) (q (w 0x15040bb8f089e27 0x22c2a48f0b1e0e 0x15243c987950dce 0x150677c83048117) (w 0x23860d7823511c1 0x3be60de83850e55 0x2af24f1c9e30605 0x109c2ae4abd866e)))) (q (q (q (w 0x12f4785c79b1e0f 0x279e13089e69e2b 0x169438f4f178f36 0x3c66045854a8e3f) (w 0x18045744f1b8932 0x16ec525857d1e3b 0x6c43518e1109e2 0x360a78fc66f051a)) (q (w 0xb6c3a04f21866e 0xd8412f8f238eaa 0xb6c1b04f2586c6 0x3ca642a879a9e4f) (w 0x249c2ac4f2b85b6 0x18c2797c6991e5b 0x2b143614f318b86 0x2c562d28b14958b))) (q (q (w 0x2cea587cb0f06f5 0x1a9435181b10b8a 0x388259dcae9170a 0x34043cb4e218216) (w 0x1e6428a8a5a9e67 0x3cd63ca87910f42 0x1a1c3258303041e 0x7c25d845d090e)) (q (w 0x6bc09b83c50082 0x13ac35188750356 0x5742a588250a96 0x69419a814b0292) (w 0xec38c85c8904b 0x2fd414d89150ce2 0x6340d581af0606 0x28f41d049158d46))))) (q (q (q (q (w 0x14519809d0976 0x245402f8233029a 0x245643a84eb031a 0x1f343f382611845) (w 0x3cde378879a9467 0x24542d98f398f22 0x3da48ac87502ee 0xddc01d813701aa)) (q (w 0x35424a80f69e77 0x1f9c2f78a329e7b 0x18bc79b87ed0fca 0x245411c8137016e) (w 0x1a8c79e878902ee 0x24560d7818d09d6 0x304c38c8a3d0b91 0x6bc14d86490ce2))) (q (q (w 0x2f2519c6a30356 0x534033805915a2 0x5dc48a81090252 0x19242f54067831a) (w 0xc0c5fa8d910536 0x17242c984ba8253 0x3cec09b80b70c5e 0x4240c681ab035e)) (q (w 0x1842f2814d01c6 0x83c09488d70472 0x4a60d7818d1e7a 0x1a8c09480670f29) (w 0x152c46a84eb10ea 0x19e0458825031a 0x4a63c4873f0491 0x12ea14dc5150ead)))) (q (q (q (w 0x1a1c3258aad1456 0x18bc20e845306f2 0x30f43c881290b7e 0x152c275878903e6) (w 0x152c27588750d46 0xc1c182820d046a 0x19c0d7808b066a 0x12544604129834a)) (q (w 0x42425c8a328eaf 0x2d40588137021a 0x1e4479b862f016e 0x1a8c3ab887502ee) (w 0x23543ca818d09d6 0x3aec75f818d0a96 0x22c0338129031a 0x1640a64067835e))) (q (q (w 0x4a676887a0816b 0x1e44412ce5f0e79 0x5dc515cc47122b 0x2722519c7950116) (w 0x534002810901c6 0x28f459f81b0947b 0x17042df85b3044e 0x13ac43a86a31e6e)) (q (w 0x1e542a588d50f22 0x5dc0338a33031a 0x5dc75740678116 0x1dd41908ab69467) (w 0x1e3c51ec7a10f3e 0x26543bf4ab791aa 0x28cc0c68ab7100a 0x19e3c4817700ce)))))) (q (q (q (q (q (w 0xc1a112c225064d 0x21d2193c3390a82 0x278c0d886011d5a 0x19ec1938ef11b1a) (w 0x209428786c30d8a 0x2e140d283390f22 0x22c0bb8f1909d6 0xb8c112432780ce)) (q (w 0x237c1b1824905ce 0xc9c5198788844b 0x150601f8136864f 0x3632193c3270f29) (w 0x354771499591c2 0xc140a681b10212 0x13ac5c28ef51136 0x143c4ca86c49467))) (q (q (w 0x265627588970de2 0x2ade31784470a79 0x3c8459586090cf6 0x2fd44ca879a97eb) (w 0x387c3c749959466 0x17045fac79b1467 0xc2c19b81b110ea 0x13ac5c28791132a)) (q (w 0x1e540c681770f26 0x149c291870c932b 0x3c842488ab68a47 0x1b52293cb2b0c12) (w 0x107c1b0870d0632 0x96412d84d109aa 0x145c48c8f2f0ab6 0x1e2c3cf877505b6)))) (q (q (q (w 0x1e7a18cc78f0f12 0x1e3c55bc78b1e4e 0xc646c8c30b1657 0x26543c887950633) (w 0x1e240338327031a 0x19e78d808b02ee 0x2bec0788ea903b9 0x43c16781ed09d6)) (q (w 0x1a8c6eb832790ea 0x1e4c6bf84eb034a 0x17224cac0671e36 0x12ec43485971dde) (w 0x7b4193833908ee 0x21d40d28293059e 0x152c6bf84eb021e 0x19c467808b132a))) (q (q (w 0x165c23b84ba932b 0x4dc01881dd15f6 0x1a8c16781ed0eae 0x13ac08788750526) (w 0x26540c68f191afe 0x1e524cac067119e 0x97c1124a2b9456 0x55461e82ed0e7a)) (q (w 0x28ac3cf87890d4e 0x22c0d2899502ee 0x28f43ca42258f1e 0xa4c6bf4a3d91aa) (w 0x232646482ce95f7 0x36e40d783371b15 0x1074213879b1192 0x1dd428b8afb0ab6))))) (q (q (q (q (w 0x5dc51e87910f2a 0x3c6408789950116 0x1e3c112818d00ce 0x22e337879c80cf) (w 0x3b1c124800d0495 0x97c1b1855d061a 0x1e6c25b8b88801b 0xd8c4cac261044b)) (q (w 0x2bee26389ce947b 0xbda754c0670f19 0xc4c7004ead84e2 0x21fa757c7a1188e) (w 0xd8c67f855b0616 0x30e4541487f886a 0x2e241a386090d8a 0x69439e887f0f36))) (q (q (w 0x225c3ce487f82ee 0x63469087749d77 0x5dc757899510fe 0x360e1a38d8290ff) (w 0x1e24754887f0a95 0x144441f487f8f2a 0xb9c18781a89d53 0x237c1b1870905c6)) (q (w 0x63439e825f0866 0xf9c28b85110eea 0x1e34263855d0ab2 0x1e4c3c481770f3e) (w 0xd82219c87f00ce 0x1564211852316ea 0x10cc3ca45238aba 0x2a3c60544338f1e)))) (q (q (q (w 0x21fe2fd85e71d1a 0x92c5bac1b3059d 0x3b1e2cb83a09817 0x36214811b0019) (w 0x12ec00288691d8d 0x225c0f689b5053a 0xb3c43a86a31afe 0x2e14006878b021e)) (q (w 0x1e4455887a109d6 0x1e343c4825f0a92 0x43c12f8c0a801b 0x343cf89190f16) (w 0x5dc39e8c3d04be 0x19c3c485490f2a 0x1bc4112400d8866 0x1e443ba85170252))) (q (q (w 0x3ab46bf41298a92 0x385c1888129156e 0x1e34006818d0eea 0x10cc03381770f2a) (w 0x36340d8400d8f1e 0x19c47081b080cf 0x4a610788e280cf 0x1b12112ce890362)) (q (w 0x892033ce7f00ce 0x142a112c9f5170a 0xf8e289855b07c6 0x3af2219c20d060d) (w 0x26f2434c1490296 0x6c416689cd020e 0x2bf41498305066a 0xc002814c91c3))))))) (q (q (q (q (q (q (w 0x6c42348e06937b 0xc1c119816a95fb 0xcd42194e89866a 0xc1455588628867) (w 0x19e57b80669d7b 0x4ea763c2ad0361 0x140a94ed18eae 0x11045704ee38006)) (q (w 0x3bc64e787b89ddf 0x2ba401d8d110d45 0x1bc0b64d199a32 0xdec57486f49deb) (w 0x54278cc43d0872 0x2ba409a813b0036 0x4ea0a8c06f02c2 0x5b401c806f15d2))) (q (q (w 0x4ea0b0c0e90362 0x1641d14f1b8082 0x10567718153082a 0xf144f682c70271) (w 0x1a8c33d837b1d3a 0x30d274ecae90d4a 0x300279bc3470a72 0x3cee352889703da)) (q (w 0x7b47084f3d8362 0x49c16682cf053a 0x2734004806b02da 0x3cf629c8f3d0362) (w 0x6c416781eb0261 0x3cf679e80e9020e 0x3cdc74e8e951801 0x3cfe0d781ab068e)))) (q (q (q (w 0x20527a0c1eb059d 0x23c412647a78f4e 0x39b429348f1857e 0x7461b84ba8a4f) (w 0xb3c09c89b503da 0x13ac43a8d7f0d46 0xa246bf4c37821e 0x3d1613089189e87)) (q (w 0xc1a7a3c5c31c35 0x2eae185835b1756 0x10565f381cd0829 0x3d2616681071cb9) (w 0x3d2e1238b8305f5 0x118c32189270a11 0x2e0e5c1824c924f 0xbd27a6c1fd1d0e))) (q (q (w 0x15ec6f84b839706 0x3d4622388369e9f 0x1a8a7a9c57118dd 0x375c6bf4f559bae) (w 0xc9e27583270d46 0x43c5838f511191 0xb4c08081f69193 0x2b9c57541f785ae)) (q (w 0x60445a4f518b66 0x40459a835e9eaf 0xb6c34c82c10cce 0x30ac217873c966b) (w 0xafc08181f6885f 0x7cc1818271058a 0xc6c2d841f7848e 0x17bc4a884310c42))))) (q (q (q (q (w 0x399c3cd45b192ae 0x6f40da87970b62 0x16c6345879903ee 0xb1408181011d35) (w 0x7cc024830304e2 0xe5c2d84049848e 0x40808e288b63 0x21c18286d904e2)) (q (w 0x262c284804b027a 0x1e5c2d8879d08c6 0x27c0248011037a 0x311c3d08789085e) (w 0x1e62008c4030f16 0x1aac1cb8c7d0bae 0x6d41af8797063e 0x1243ce8245037a))) (q (q (w 0xb6c0c48d091312 0x443cf8eb5098e 0x1e2c3d0854b0806 0x463c487930f1a) (w 0x600086dd028d 0x296c4d7804b819e 0x21e1e785151eae 0x7cc2318a1d060d)) (q (w 0x10bc2d882490f3a 0x1e2c78287970a2a 0x9c459a409f8f12 0x6d43cc830303fe) (w 0x92c1cb81f30376 0x1e5c4c4879d0492 0x1e7c26382db1e0a 0x1e243c9878b013e)))) (q (q (q (w 0x21a008c7a10022 0x443c6409f83fe 0x35c06e81308023 0x9162138624828f) (w 0x180c2ee8f1f0605 0x2e122d8cc850bd2 0x141a36cccc71e3a 0x143c31086450ba2)) (q (w 0x12a4033879b057a 0xdf42d285bb0b66 0x160423185a30b3a 0x19e0d987990f3a) (w 0x28042d286210f35 0x17b41fd8ae90d3e 0x19c3378c851cfe 0x1e640fb81bd0f2e))) (q (q (w 0x12f478785a080cf 0x6f43cb82250b76 0x83c12381b10366 0x1b643ce88e303e6) (w 0x19e3c980670b62 0xec60c838f078d 0x1e5c54185a5087a 0x6cc0de86c30d36)) (q (w 0xb6c34c81f70cb6 0xc0c0f9824683ef 0x1e5c0de838f9c3a 0x1e5a21ec799072e) (w 0x6cc0de85b18b42 0x174402488f08ba3 0x2df434d837d0b4a 0x1dd40fb843d0f3a)))))) (q (q (q (q (q (w 0xd940c081891a0e 0x19c3cf84c705b6 0x1263c9854b0806 0x1b0436185dd1aa5) (w 0x6266138c6280cf 0x1263c580490f11 0x143c2ea8a0d14b5 0x19bc6428e7f0bda)) (q (w 0x180476a41f7879e 0x17463378c85087b 0x4600880490f19 0x1540b581271e01) (w 0x6cc167810b0012 0x3b3c18381f3048e 0x9c41498f570eea 0x233c3c987a11de6))) (q (q (w 0x1b76149879c8093 0x23ec3ce886911c1 0x1e7c26387a11a12 0x347c3ba88e18f26) (w 0x1e4c024879f098e 0xfec36140498f42 0x2ba4321865b0d82 0x1e741388f0108c6)) (q (w 0x1e4c4678ef30526 0x604434877491e3 0x3634362850f0ab2 0x262e149830513c6) (w 0x249c506c2710599 0x28760d98246924f 0x4f418381f3059e 0x1e745bd80f9124e)))) (q (q (q (w 0x1e7c263898b124f 0x3c4a4c5c79311e2 0x36c41498b358432 0x309e7888c629833) (w 0x1e7c2638c19124d 0x1243c9898b11e2 0x92a024c00d0f12 0x23c6123809f010a)) (q (w 0x1e32493c0470491 0x26ba008c0110092 0x6ec04f8087124e 0x1e443d083cf11e2) (w 0x3542024c78b0a92 0x27d454681b11966 0x6f403d8c3d0f2e 0x238c0f982470492))) (q (q (w 0x13ac0fb8b850b02 0x1e642a487910f16 0x143c2a88ac4810f 0x20c0428000813f) (w 0x142c09e80cf1756 0xd7c0c0809f14b6 0x21c3cf82db1232 0x1e641e7878b0f1a)) (q (w 0x1e6402485490f22 0x16340f98b0a8093 0x1e6a043c1bd048e 0x21c3cb85b3048a) (w 0x169432d86af0bda 0x1e8462388750d46 0x7de27585490f22 0x91615f81bd0f2d))))) (q (q (q (q (w 0xe320fbc1f70f15 0x18fc26a855508c2 0x1e742ba865d1312 0x28ec1cb87230e26) (w 0x6ec0de81b50f2e 0xb6c48c835f071e 0x1e4424c81f70f3e 0x1e842e7878b0a92)) (q (w 0x1e5c0f98e18836b 0x174436c822511c6 0x388a0fbc78b09d6 0x118428442258846) (w 0x31c000438d8a16 0x2eac13880830582 0x8941c6813d060a 0xd7c3cb83970f3a))) (q (q (w 0x60404f81bb037a 0xb6c3c68919071e 0x1240da81f70f3e 0x15243c8878d0f16) (w 0x43c5ba88f08093 0x31e3d085490f22 0x1a8c09a87571afd 0x6d608784eb064e)) (q (w 0x7ac74e8f370361 0x35fc09c82cf0eae 0x13ac5c286a3026a 0x7cc50e41bb821e) (w 0x6c20fbcdb112e2 0x22f46c587971382 0x279c2ea82850f36 0x160461385ed059a)))) (q (q (q (w 0x31c0dd879903ee 0x1e443c68799079e 0xe32063c10f0a92 0x7cc0428307027a) (w 0xb3c0d982470496 0x23ec3cf8d0909aa 0x1e4462387a1036a 0x30643ce810f0a92)) (q (w 0x17b42fd8f1683ef 0x30640fb81bb184e 0x1e343c88049018e 0x343c480110a92) (w 0x22f449f86508023 0x1ad42c6865b06ae 0x15f42f681bd0d5e 0x266c31785a50f2e))) (q (q (w 0x1e442208e1b0a2a 0x97c39e82610f36 0x18ac27889d68093 0x6c42d287190c62) (w 0x6f41c28bef0b1e 0x31e73387970afa 0x160477c8ad70f2d 0x33f402480c70f3a)) (q (w 0x97c39e82610f36 0x31e3c587990f42 0x1a6c2d28e1b0a95 0x31c3cf82db098e) (w 0x97c39e82610f36 0x155a063c78b0f26 0x3cbc04f869b162a 0x7de16d84c70377)))))))))) (q (q (q (q (w 0x1e6c06389950f3e 0xc9e3c5879304c2 0x17f41bd8ae9166d 0x2cf431785bf0362) (w 0xe362208e1b1d92 0x152a1c7c5fd1421 0x14845ab4461871a 0x1e5c2d285ab0c62)) (q (w 0x199c1cb869b0daa 0x9644c486990f3a 0x1e84130879b04b6 0xb6c290c79f098e) (w 0x1e4c23085558f3e 0x97c39e83270f16 0x11863c482610f36 0x3a342fd844d1961))) (q (q (w 0x1e6c39e832708c2 0x4412f82610f1a 0x26cc2ad43278f12 0x18c4315841d0bda) (w 0x16ae0de8d3688c3 0x1b6616d84c70d35 0x32c2230c51508c1 0x31ec74685fb077a)) (q (w 0x3ad456d89ce8e27 0x1abc32d86b506b6 0x311c220862f0bda 0x9843cd87930a96) (w 0x1c8e3d0825f0e7a 0x393a478ca130d49 0x3ad2493c35d06ae 0x42470c8e118a6)))) (q (q (q (w 0x19124c5c7890e46 0x1e5c45e89b388c6 0x11a43ce85811382 0x275e4f182710526) (w 0x275c60c85fb184d 0x1e343cd8995096e 0xc9c4c582610f26 0x2b52193c0110f12)) (q (w 0x1074203855b180a 0x7cc2ec85ed0c5e 0x4f4182830704e2 0x1e443cc83cf135e) (w 0x311c3d0878b0a92 0x17b453b86ae9317 0x16342b88a1713af 0x16942d98797037a))) (q (w 0x1bac3a887969423 0x199c3ce8bc3072e 0x1e7c16d869711f6 0x20dc23085a51422) (w 0x311c4c585cf071e 0x1cf4130879b0f42 0x1d463c5854904be 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,1008911881325519001),(7,2089301134510100675844090339123224),(8,4543735177018993438919041351106608),(11,270248416926547987),(23,1080987069898670224),(36,5050899385030162376155488477126703),(37,3062420740409147867142),(51,76473561196237181991485611),(67,71335293795408754583666735),(69,139104933027954),(71,113809252556943),(76,113261375783055),(77,9335146994218279608473),(79,76471494611385897558933537),(83,8265100726655300206736),(84,127558851780679),(87,941344690694856838),(90,85772310036623),(99,2810212436533021294912715357444302248733974575),(102,282268465021333457680875208744),(130,2103176550423162380330),(148,73148682903179255057121453),(163,806232304498401416),(167,12483526811),(168,5050849884658108536040100818198669),(176,41376683944628713768269844565923618961),(196,9335169527061367193779),(212,222104838832168),(218,623997043365044894657701740697),(219,31131758528153741401669642),(221,76473450268012080213459000),(223,9335151502765642449052),(225,10847144907794660253719),(242,1819518574713471015),(251,626470504595554961108589092919),(257,17531121683048928624328710),(258,32038452888361113923944458),(274,544988887400439881),(275,1103484724587069579),(290,1035858704312188975),(302,544997684566941737),(319,14352084835742194417670),(320,34456378341592113233592338),(321,34456525915544701164929030),(333,1134986277444886544),(348,37781330205429361757511722),(356,869297544702058646),(362,36573105438660073663946796),(366,842270998598623371),(377,34760565358550211042435099),(396,5132063706018512905932138783301664),(403,4543789647590164418706210602623034),(422,1135012671898730652),(423,436884901674221593),(441,220457719136328),(453,98531217830747915955060808),(454,9187564045424062046353),(455,132506923409553),(456,7674777890850203615367),(459,16309379303),(460,8892398125847945208020),(465,69520909405732027682111622),(472,130303873360038),(497,53331481591834),(498,51132592922694),(510,995408227322675336),(518,1058470168991449227),(522,20097967072587596634092631304766217299530307821708),(535,554655171352417161869118677047),(537,842268248611438731),(542,9335174031760573685913),(555,8633913992245572624550),(556,4464621031976145002543),(560,8892375547367540662321),(564,842273747646120104),(582,9187564022332975931571),(598,14564352151),(603,16980517037),(621,36271058496239748084465688),(626,136904701575369),(656,5111781309407677458009726424326191),(657,20106541047879732387212491730385633309),(659,76473450430178506478821521),(671,138553499295900),(672,7969898756286629200020),(673,138553297805468),(682,5111781309407677458009726357217327),(725,3837386685927263756335),(728,127556637737062),(744,9335174031210683269273),(745,4612167954169078308890),(756,9335174031210683580598),(762,37783101318056363772248104),(763,33853944816841031007174696),(764,901257829469606493030952861739),(770,1058458625931321514),(773,1121528812595183789),(782,36574175444400737622622240),(790,15571026040),(811,1099002567986659442),(820,297140974715081595626671513649),(833,9150688575525389566132),(867,213856219643910),(868,75264598447103406402150460),(869,216055242899462),(870,213308745809960),(871,34456525915544702910005266),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,134705611301043),(876,4464580493531110973495),(877,132505983983824),(878,102816619585650),(879,3318049),(880,3350817),(881,33851841631294956146851856),(882,218256548134952),(883,9298167922281287983191),(884,132505379938449),(885,3187043),(886,846779546028261515),(887,3186983),(888,508960090381475872),(889,103366643802282),(890,139104932790485),(892,544971292731129894),(893,213310893555784),(894,1135043453593067613),(895,138555110080629),(896,136355079839911),(897,195168951697480),(898,3187015),(899,218258695880776),(900,222656742391880),(901,1090000867430719627),(902,224306009833544),(903,1824024375511933004),(905,139104396075196),(906,34457559077345613054541842),(908,1121528812594897041),(910,1121531013698519208),(911,57730870747223),(913,76170591740890310819323951),(914,136904768463029),(916,33853944816845430664527916),(917,517972787932479526),(920,544988886527975456),(921,481941790816600143),(922,623996742093032377856328007761),(923,132506654998697),(927,8855301942176215605295),(931,1080977169931051089),(936,41875043050811613874284985237786468399),(939,134702188167317),(940,9150287705671201398812),(946,1117015867252736089),(952,1135035757279961163),(956,1008908581582118970),(962,132506722246868),(963,138548934877277),(977,508960089509019718),(978,1080959577744744497),(979,9150639005139001606187),(1019,134702456807590),(1027,8634112102244490534926),(1029,1089997560506671187),(1030,9150620988537844391975),(1041,14832836817),(1042,648571678829961248),(1043,9150621011627119288416),(1044,9150621011629736509529),(1045,9150666047626010296409),(1046,1058448728246075526),(1047,83571004678233),(1048,136349643186265),(1049,1094503917638443206),(1050,50582501416989),(1051,119311441690777),(1052,544999334170386520),(1053,79172421296209),(1054,131951059804241),(1055,3099395317540793450536),(1056,1094475326778589318),(1057,1117024664621293736),(1058,9150666051479267770566),(1059,119311240405195),(1060,128656485195914),(1061,116562259992721),(1062,1058448728514674830),(1063,100617059221639),(1064,100617059246215),(1065,76473524293741835720483018),(1066,508942495779250208),(1067,1080949679992873053),(1068,129204092354606),(1069,824256596061913175),(1070,837765195383570446),(1071,544988887064903712),(1072,36574175444396339576045600),(1073,1094477525801844870),(1074,1035923583082487945),(1075,562985691509096496),(1076,1094477526070435995),(1077,8892366588004559020166),(1078,129758144094347),(1079,1085496714558021771),(1080,139104596893867),(1081,9335137998015416770772),(1082,136904768675993),(1083,1139547611231568050),(1084,1139543212648317130),(1085,851266649557827642),(1086,1121530463808848073),(1087,76473450479737894864240784),(1088,103914385932352),(1089,102814874558598),(1090,139103322218696),(1091,139101174341792),(1092,127005875364010),(1093,1040432131183337622),(1094,136345952133207),(1095,136354474958935),(1096,136905573982361),(1097,1121529912374952103),(1098,9150593972441799458873),(1099,139104933011672),(1100,12953542829),(1101,103366643826827),(1102,129205167055014),(1103,1062978718233223343),(1104,1139547611231699122),(1105,1094504467595583658),(1106,1139547611231748312),(1107,139104395854029),(1108,1085494517078286505),(1109,15101075609),(1110,103916131229862),(1111,1044962120432017583),(1112,1040432130981970062),(1113,1134992872366907451),(1114,562985690770702365),(1115,16241057875),(1116,544997684231585830),(1117,128650578813027),(1118,133056611278947),(1119,8634085096041432768608),(1120,116560246309013),(1121,102816082436235),(1122,113812004266123),(1123,9334975834338937225364),(1124,72845713555984754163261585),(1125,1117025214578606248),(1126,100617059377294),(1127,102816619372691),(1128,16175014089),(1129,292766415130460189),(1130,138553498763357),(1131,129206173802669),(1132,1135039063399211180),(1133,481918149437284378),(1134,4612167936026263920666),(1135,292764765259038737),(1136,5111781303064137751360136467374145),(1137,8929070911221921120426),(1138,1135037413930442924),(1139,1135039612953886892),(1140,132505983910093),(1141,76171477306278366437277864),(1142,932325396946477190),(1143,15839395952),(1144,1121515061384069190),(1145,8633918497494601515146),(1146,3099395317538511470598),(1147,1918659564040838266886),(1148,544999333096259609),(1149,138555109056627),(1150,54407565543407564495143048),(1151,977373487780929670),(1152,563016481592983602),(1153,1116998270905163831),(1154,9298028310144358908060),(1155,133602945179798),(1156,131949784834155),(1157,132505379938511),(1158,130300517253180),(1159,544999333096251417),(1160,3800470679781707800623),(1161,129207784136843),(1162,927820694585835552),(1163,129207784038539),(1164,544971292731113504),(1165,544997684231733304),(1166,76472675203001665288863776),(1167,1139544862318485724),(1168,105561236906039),(1169,1117027414004408500),(1170,9334899241255139164210),(1171,2535600811265331869003650743762984),(1172,139104060407989),(1173,103915594293390),(1174,9335169527061367455956),(1175,1139544860908855477),(1176,517946946456313882),(1177,486447588594638895),(1178,139104597278829),(1179,139102986403949),(1180,139102985756733),(1181,119310501879974),(1182,1085497268072161425),(1183,98410049232934),(1184,463901551636135983),(1185,128105386942614),(1186,9298248997517256466510),(1187,1085481867526471736),(1188,1139544860908855483),(1189,110514274640038),(1190,4464621029226292117529),(1191,837769598330101899),(1192,563012083009683516),(1193,83568722632727),(1194,1085494518957596873),(1195,563012083009585200),(1196,7084252354570109820987),(1197,121510599164104),(1198,136904298930380),(1199,121510196502728),(1200,544999332425170969),(1201,136904768684149),(1202,1121458435595567152),(1203,17833685210871661313736710),(1204,1135043461982617789),(1205,136355885326525),(1206,132506252378321),(1207,601675432936124829964601581606),(1208,1094477526070509718),(1209,1094477526070542490),(1210,869297544030929050),(1211,139104060383445),(1212,954875282531164297),(1213,977398780709625990),(1214,133605831188693),(1215,1121530462063894697),(1216,118209782145162),(1217,1135043461982658740),(1218,1094498968359362743),(1219,100617461874835),(1220,563016481593032760),(1222,63228093325338),(1223,3099408829990284967942),(1224,127007620407462),(1225,130304812941480),(1226,1139547599284871215),(1227,1135037413930541228),(1228,563012083009732682),(1229,136905372786896),(1230,106115489833113),(1231,123709622419609),(1232,16174940265),(1233,8892267458776856535065),(1234,73448995856160252103032966),(1235,1085495068109471917),(1236,134702725243050),(1237,4464621029226963206169),(1238,62871522074282909435568268),(1239,68725986902042),(1240,1099011914909311159),(1241,63228495978546),(1242,134704335896755),(1243,133604756594739),(1244,1085497818096238760),(1245,508966138500882511),(1246,10470252679),(1247,1080981022584717456),(1248,1085494518957400233),(1249,127005875183751),(1250,544988887400054809),(1251,8670987639222433071242),(1252,569517707998579937309006938246),(1253,9187577550176570228888),(1254,100616656593031),(1255,68725987016736),(1256,106115422724249),(1257,139101174210713),(1258,4612122903329330626585),(1259,1121526613839683676),(1260,133605830836307),(1261,396364600662482969),(1262,8966176068551625236614),(1263,114906549289064),(1264,436899747295928345),(1265,8633923006042299809964),(1266,123708011675801),(1267,4169450602749730758703),(1268,1103497919666249878),(1269,623996742240588306150480822446),(1270,1035928531555958952),(1271,307045703955143722258691358792),(1272,544997684231815238),(1273,14161469587),(1274,136904701575337),(1275,1121523315976364201),(1276,1121529913046130869),(1277,8560329705974331457736),(1278,1040455772629491847),(1279,129207784546474),(1280,1121530463808970968),(1281,1139547611231781084),(1282,972895731106103367),(1283,1080992019110232231),(1284,134698563764284),(1285,1121529911972389045),(1286,12282150963),(1287,9298276039463033012434),(1288,338961285213570932406237109576832532275247),(1289,128100017651782),(1290,1099011912359174291),(1291,1062978719843991756),(1292,1139544312227045589),(1293,972895731105456151),(1295,1139544861982859464),(1296,94018714427538),(1297,15570960496),(1298,128101225758808),(1299,98416425255046),(1300,1121528814205984976),(1301,1135030265225281568),(1302,292764215570333721),(1303,12282380423),(1304,6936818042713121456274),(1305,864753254889021472),(1306,133605831123122),(1307,9335151511563212128460),(1308,66497229585940075653529739),(1309,1842040971433844776),(1310,9335173933342403190816),(1311,9150666051479267770439),(1312,9187573055923462799573),(1313,26297235985448724523532298),(1314,106114483224733),(1315,299615645535660739432410349608),(1316,134706416558269),(1317,1099011914909532372),(1318,76171477315273469722001586),(1319,133602609111123),(1320,1049465722005545138),(1321,9187577554025263325362),(1322,1139540462862344379),(1323,9187573055923462873301),(1324,463914747386011655),(1325,58830046773327),(1326,68727194738717),(1327,129207783759947),(1328,1139544860908806301),(1329,9298240006267967611082),(1330,96218677207186),(1331,544999332492271641),(1332,26297235985448174767718406),(1333,134697892724818),(1334,9335137998015013961932),(1335,106115557032093),(1336,106115422855328),(1337,563012083009781840),(1338,75264524642109967228846280),(1339,16711876725),(1340,468430992672743503),(1341,1139543212648267957),(1342,544757697290793403921059741836),(1343,1062978719844114638),(1344,508960090381549647),(1345,139103053611165),(1346,9335169527061367455961),(1347,544999334170198057),(1348,1085494518957662409),(1349,1022380894805516343),(1350,1121523315976626377),(1351,16175169737),(1352,76171477315286115515269330),(1353,396364601266618375),(1354,1094504467595583690),(1355,1139544311555875029),(1356,1139544311555645621),(1357,127005875314838),(1358,1044928033423827089),(1359,65289816484907333759189128),(1360,127008761258150),(1361,8966180598543021744334),(1362,8929066404872709161106),(1363,1139543212648243401),(1364,846779546028187787),(1365,1058449279075721355),(1366,118207768879242),(1367,4612231016109069262889),(1368,562985691509030944),(1369,7932924208295196156042),(1370,463919145969926223),(1371,1116992767508578336),(1372,37783396483980339681173564),(1373,76171182131347189529133243),(1374,1139539910891774106),(1375,563012082808397901),(1376,563012082808250445),(1377,132506654998729),(1379,76473487400253687496032457),(1380,133603213631654),(1381,65289816489413132611166344),(1382,9334894773395344654475),(1383,16711065705),(1384,114905475416096),(1385,9187564043217656315936),(1388,1139544862318362829),(1389,16712106073),(1390,1121530454144155680),(1391,1085496717980852429),(1392,7674624745370176069774),(1393,136903762043084),(1394,1121523315976511686),(1395,8560329705974532849870),(1396,136903761952921),(1397,136905372786904),(1398,136905372664009),(1399,9187564045425740357849),(1400,1139541013624946888),(1401,562985691509096480),(1402,1139539913106481325),(1403,1139547609687875765),(1404,842273746773524627),(1405,563016480385064992),(1406,9334894775044209442970),(1407,846779546229465235),(1408,16644243545),(1409,1139539913106366621),(1410,136905372663977),(1411,7969754636150751019153),(1412,623997044361407791259610415304),(1414,1062978718501797987),(1415,9187528003982458257580),(1416,8929233021562488823895),(1417,1040434330542112918),(1418,16174096465),(1419,977398780709626007),(1420,1044962122311344343),(1421,517970587902730319),(1422,136905506881717),(1423,16980123821),(1424,139104597278893),(1425,1094478076094898330),(1426,4612194984016132972623),(1427,1121529911972421813),(1428,6383294111765278867592),(1429,1116998272918454304),(1430,76473745663681218024734920),(1431,8966153550553756844200),(1432,1135044011470160044),(1433,8707921672962383143112),(1434,8670811988391068262553),(1436,9187564044322335940742),(1437,1139547608614011033),(1438,132506923434157),(1439,134702725243034),(1440,76473708765686172778922184),(1441,76473708761182573084483798),(1442,563016481593065532),(1443,139101174472872),(1444,1008927826257715356),(1445,12953264273),(1446,1842034374364004401),(1447,15503646895),(1448,1761358),(1449,106115489833105),(1450,121510599155912),(1452,127006881923177),(1453,1121529913046393045),(1454,1139543212648243404),(1455,1117015867454570701),(1456,900812295659192457),(1457,9298276040561604960416),(1458,132506990731433),(1459,1094477525197996179),(1460,1099011913835520147),(1461,106115020071065),(1462,9150666051479267909830),(1463,9335169527061703000269),(1464,1121523315976560841),(1465,130306356682952),(1467,626472622208523650349258932396),(1468,869298644012302493),(1469,63227824889878),(1470,63227824889926),(1471,544997684231667760),(1472,8965964399367460831366),(1473,6751778579394085601294),(1474,139104932790453),(1475,1139547609687883957),(1476,139104932995244),(1477,1139544861915709645),(1478,1139544311153000629),(1479,1139544312226742453),(1480,8892375600151817486536),(1481,1135044011537268916),(1482,76171514204262965718818976),(1483,106115557187752),(1484,1135041812513890484),(1485,9298280542513910939817),(1486,9187523452546893447197),(1487,37783396502006285545832488),(1488,111611974123661),(1489,50583038287901),(1490,128100688592944),(1491,11745411211),(1492,116009685147786),(1494,1116992773347090489),(1495,1058448728716075162),(1496,563016480384614425),(1497,563009333223710749),(1498,11745214507),(1499,9150404769024406110233),(1500,2535600817008984088945030200721448),(1501,544988885588344857),(1502,103916399558813),(1503,563016478237302816),(1504,563000535318700064),(1505,1747432393037717551),(1506,123709890822301),(1507,292766414929133593),(1508,139104395829393),(1509,1819489987075645487),(1510,133605831155925),(1511,96218408689799),(1512,16980123835),(1513,129205167054990),(1514,1094503917571219669),(1515,554655171795265149568866713736),(1516,1049465722005479566),(1517,119311374639250),(1518,1139544860908757171),(1519,1044962122311000233),(1520,1058470171071824010),(1521,1094478076094660755),(1522,76472675500278829288685715),(1523,8117414157133615882380),(1524,8597119575042276073612),(1525,1049465169229701254),(1526,136905574211810),(1527,1121529913046163637),(1528,73753440677124285508771914),(1529,127005338452137),(1530,1080969467712102432),(1531,544755278406032920444406988938),(1532,563008781253206045),(1533,96218677100583),(1534,85768416796689),(1535,136904030486741),(1536,1089973376687440038),(1537,124258908258418),(1538,3288653839),(1539,824257699600760999),(1540,1117025214578606253),(1541,824241198402494478),(1542,8966135548799832473746),(1543,127005875363990),(1544,132506721820843),(1545,8523413684433464967302),(1546,292766414593564689),(1547,69823804979450584575099014),(1548,8966176069101918019737),(1549,9335174031210079502548),(1550,6862837375892594237487),(1551,522480784532529207),(1552,129206173147179),(1553,1121515062055239728),(1554,517946396499173414),(1556,2213875028714240466983),(1557,123158188392481),(1558,76171182131347188388020378),(1559,8523413693231168536719),(1560,4611978784841914384401),(1561,6751778579394152751146),(1562,1139531665762648237),(1563,75263565208732508915761305),(1564,1121528814205788361),(1565,79170139185167),(1566,113259361722383),(1567,105560699969583),(1568,463918595744325646),(1569,508963937799503889),(1570,8264843975289668640829),(1571,16912228445),(1572,127007485976711),(1573,127008761045127),(1574,1085496717980573866),(1575,508960089509019662),(1576,7600923311624432263215),(1578,105563586043937),(1579,562985691509047338),(1580,103366643802285),(1581,106115422814368),(1582,846779546363879592),(1583,842272098110234792),(1584,9335169527061300076717),(1586,134155586650226),(1587,102816283992218),(1588,13061362219977393619018),(1589,8523413693231168536710),(1590,8486466149785069477952),(1591,127008760971335),(1592,76473487157030168680571050),(1593,121510397894802),(1594,1139547061341700269),(1595,1139539913509134509),(1596,1139539913509036205),(1597,139104396075240),(1598,37783396502000237560561704),(1599,58829241442374),(1600,58829241442318),(1601,968374537145409671),(1602,1139547611231781052),(1603,51989713904173907562283144),(1604,106115422920864),(1605,9335151511563211866284),(1606,8670987641421523443850),(1607,1058470170803527855),(1608,12953493683),(1609,1843286),(1610,1843278),(1611,123709286932626),(1612,1761376),(1613,136353803935833),(1614,85770296369245),(1615,96218610016391),(1616,842272098110029969),(1617,788210208870621318),(1618,96217066512527),(1619,123709286916241),(1620,11745288327),(1621,130304208887976),(1622,76171514204273412018692263),(1623,12282355878),(1624,1139540462124204220),(1626,130304678682797),(1627,1085496717980590253),(1628,1080992019110371495),(1629,1121530463741853863),(1630,76171514204273412018700455),(1631,132506655137993),(1632,136905372827879),(1633,139104395862189),(1634,292766414526455825),(1636,1049465722005479594),(1637,53331682918429),(1638,53331683188765),(1639,136905574031573),(1640,1139544862318485692),(1641,9003105586046356045980),(1642,8929278100439850442802),(1643,58830046748698),(1644,16980123829),(1645,134155586912370),(1646,121502545149984),(1647,517972787932577842),(1648,1139544860908757149),(1649,1121515618388508818),(1650,486447590205251631),(1651,1094503917571219657),(1652,544999332425162777),(1653,7969961806681882173575),(1654,1121523315976298665),(1655,116004383023174),(1656,626464157735231702525732356240),(1657,1085491219280551951),(1658,15772475506),(1659,15771517030),(1660,127005338443918),(1661,128104850071694),(1662,1135044011470176425),(1663,508966136890007569),(1664,463919145969901590),(1665,8634098642579275219111),(1666,106115422748829),(1667,123154966519841),(1669,1103511113872875695),(1670,76471494575357100204613680),(1671,1139539913106628796),(1672,1121531011081502901),(1673,900812294585450633),(1674,7969808679346547925128),(1675,1139545409590984885),(1676,75263159357832243644145809),(1677,74961998034765641493454996),(1678,1008925627905581208),(1679,563003285641371677),(1680,292766414593589277),(1681,1080994218401956011),(1682,96218609991815),(1683,9298276039463032750258),(1684,563013731270271005),(1685,517972787999858726),(1686,128106460790951),(1687,9298086833846011830353),(1688,1067481767030939814),(1689,12953387165),(1690,8301859089767843643526),(1691,468430991934480422),(1692,114912791191690),(1693,106115154485398),(1694,599232499111751435999570624679),(1695,9150670557824788324519),(1696,12282093703),(1697,15101206721),(1698,9187577558970112794791),(1699,9187577558970112794774),(1700,96217670500491),(1701,9150666051479267508390),(1702,106113677393936),(1703,869283246352506959),(1705,1099011914909589718),(1706,10469777501),(1707,8707921672960638042284),(1708,8265069165717538734161),(1709,1121523862846480534),(1710,106114147680413),(1711,16376463480),(1712,1013393489176707206),(1713,9298240006267967209642),(1714,8929233055646141317142),(1715,58830449401898),(1716,132506990682273),(1717,9298276030114096889970),(1718,129205234262191),(1719,85772310077578),(1720,1049431082355728518),(1721,8892272009660383592600),(1722,1067447680156934282),(1723,7674777876003038527624),(1724,12953542813),(1725,100617260589203),(1726,824256598813925514),(1727,118209782366361),(1728,1085496718383669419),(1729,1139543211641249949),(1730,623996742166819330510256767145),(1731,9298244509314214863015),(1732,15100436563),(1734,1139541010403442861),(1735,8929151952371149840465),(1736,1116998273389215776),(1737,136905574064289),(1738,544999334170386488),(1739,102816485367922),(1740,1094498966211616915),(1741,7969961814378463568008),(1742,123158255870139),(1743,810742501195522185),(1744,1581089),(1745,134154512908402),(1746,1540160),(1747,824254949345083530),(1748,1121515062860415036),(1749,6899906535768945041562),(1750,96218677125259),(1751,12953297049),(1752,1094478076094898346),(1753,846779546565165170),(1754,102816619511955),(1755,133603213631623),(1756,842273747176325270),(1757,842273747176317063),(1758,34155253799430815851380785),(1759,136905574195431),(1760,12953542837),(1761,102816082665638),(1762,96217402065034),(1763,544998782669103126),(1764,9335065932719629418634),(1765,8634121186418619629703),(1766,139104932831445),(1767,16711819465),(1768,977394382192959622),(1769,75263934283242612441890950),(1770,9187491977930661314694),(1771,9298262511619103187123),(1772,842259452384067718),(1773,824254950485934218),(1774,842270998598598802),(1775,824257149844930711),(1776,63227757674522),(1777,139100906021032),(1778,118209782145048),(1779,79172420902959),(1780,6936818045460759527558),(1781,12282355847),(1782,118209782366355),(1783,127005875388591),(1784,69823804974949733793865862),(1785,1040455773166289047),(1786,8965919329282165276698),(1787,113256610586695),(1788,16309346410),(1789,1116946040076558368),(1790,963836847221080096),(1791,1085481867794939964),(1792,9187041551993266470944),(1793,15503081578),(1794,9298280542513239851177),(1795,1139513522210095258),(1796,73753441168057331587858579),(1797,100617059377302),(1798,846779546028318867),(1799,139104932995265),(1800,139104933011688),(1801,1139516821147631786),(1802,544755279439118145865691332752),(1803,10469466139),(1805,132506722099345),(1806,806210858115325990),(1807,508942496047685664),(1808,842273747176202375),(1810,1135039063398908045),(1811,134702725259445),(1812,9186996510498763456534),(1813,1099011913835569335),(1814,1067480117562171565),(1815,1067455927769473194),(1816,8965959891371196465297),(1817,117661972979895),(1818,37783101309056311947132961),(1819,837770148085809267),(1820,222109000056931),(1821,15053088161831360036940),(1822,846779546430816403),(1823,34457559077345613054541851),(1824,37783396483989134968823856),(1825,37783396483986936012668976),(1826,468430992672481327),(1827,8670816494188309397638),(1828,129204361478283),(1829,113811198918795),(1830,113811198886023),(1832,136905574064281),(1833,9187573052624927580329),(1834,132506990682257),(1835,1062978718568915114),(1836,954875281457422473),(1837,508963937799643153),(1838,1094498968627724434),(1839,436899746691678225),(1840,9187573055923462873297),(1841,70730683680983610035609766),(1842,132506722050247),(1844,1139543212648358057),(1845,1139543212715114653),(1846,1139543209493766301),(1847,16174882953),(1848,534854781217969166509856063622),(1849,279803768429039432424491483185),(1850,1049465169229701263),(1851,53331817357341),(1852,136904768585881),(1853,1121528812057993369),(1854,626472924550591456755938697361),(1855,1139547611231649980),(1856,299615645535516606649866469382),(1857,8965680623106604359706),(1858,68727262158908),(1859,481918149437308975),(1860,6899861494274374975636),(1861,950361788171845811),(1862,139104396075216),(1863,1062978718233125037),(1864,139104396083388),(1865,100615582834826),(1866,1139547611231387805),(1867,91816201084998),(1868,132506654941329),(1871,4612194960923368480800),(1872,1085495617529675945),(1873,486447588930183215),(1874,8929061901823508865193),(1875,9298023757610289201184),(1876,29319882562365625052004392),(1877,76171219020335034714677419),(1878,98410317701146),(1879,9298280462787505774624),(1880,63779392643122),(1881,138544975380512),(1882,1135043452049481760),(1883,136905506840755),(1884,1135044011469668521),(1885,139104932790386),(1886,73450914358082910672863366),(1887,130304678666394),(1888,75264229273503114548084790),(1889,136905372598441),(1890,936862535503691847),(1891,134702188298408),(1893,66497856896835771717288075),(1894,133047081689114),(1896,74054676251068184176828552),(1897,995398333932773533),(1899,136903694819497),(1900,133048692301874),(1901,1121528813870096557),(1902,932341341542989959),(1903,15033966779),(1904,119303521927200),(1905,12483518599),(1906,1121523314097201318),(1907,9298262516566905512115),(1908,1121530458439163996),(1909,102816082665614),(1910,1085496717980688557),(1911,72845418363038630533013646),(1912,9297978721614015414304),(1913,846779546565230738),(1914,66498483964537087903039633),(1915,53332219789341),(1917,123155772014624),(1918,131945757810735),(1919,1080899648723738656),(1921,8707921652069984190620),(1922,463901001410535438),(1923,508960090113040416),(1924,1116978476005122080),(1925,1080917242789093408),(1926,1062978718568767627),(1928,1139540460647669941),(1929,100617260572810),(1930,1080983214090739744),(1932,9335174012517106262161),(1933,534850549461091679044518412422),(1936,1139543211641364653),(1937,9150404794861318774800),(1938,74960116079503923604742176),(1939,544971293066715168),(1940,1080899648455303200),(1941,8854982126673315880992),(1942,9334899242354919276576),(1944,132505111437481),(1945,1035876298645954582),(1946,1135035763991887954),(1947,139101979648157),(1948,1080977166776893472),(1949,76473745542053789032677545),(1950,344407131703713068289683682030077200253081),(1951,5132066180085239640768242315927705),(1952,100616656568457),(1953,1094492919233421465),(1954,4464621008333423632416),(1955,1085481323140030609),(1956,8966135550998654369945),(1957,6751774069747144278042),(1958,6751990249127133175822),(1959,601709892007956818701038461062),(1960,9187564043226314358990),(1961,127004733890631),(1962,76171514087164425658622131),(1963,563003284097728541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088121,get4 s2088121 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088121 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c2058f530f2d 0x6cc1208243037a 0x278c1e78271057e 0x1e7c16d87130f32) (w 0x1e2c3a889950a4e 0x97c39e82610f36 0x1e72120c5490f22 0x196c47d85279c56)) (q (w 0x296c2d2845d0d2e 0x1e7c3d08461124e 0x1a5c60c86fe8ea3 0x249c3a885a50f32) (w 0x311c0da879f08c2 0x23246dc84b70f42 0x1cf43c88241021e 0xc9c2a4878d0f36))) (q (q (w 0x98412c825f04b6 0x4600687890022 0x9064ab8e351c3d 0x16ec2d280870f2d) (w 0xcc42f681b10d42 0x196c3ba86b5066a 0x1e646238e851eae 0x21e18587a10482)) (q (w 0x1a6c4c485a719ed 0x1e7a193c2db098e 0x9043cc8327010e 0x1e8418587890f36) (w 0x6c467e879e810f 0xd7c19a833105b6 0x1e841858f570eea 0x152c1c6842e864f)))) (q (q (q (w 0x2c140d8438d8f26 0xcd41988ae9085f 0x3d5c6838775071e 0xc9c3d0830b06c6) (w 0x21e3c9878b010e 0x21c3cf82db06bd 0x3802043c78b0616 0xc9e3ba8c9d0302)) (q (w 0x2ba45828bbd0f42 0x97c39e838f0616 0x1e24130879b018e 0x21c0638555010e) (w 0x1e243c9878d0f16 0x17bc3f340878022 0x208c0b640c78fca 0x1eb416d87ea8aab))) (q (q (w 0x1d46078813a8dff 0x6041b1492786f6 0xce4185898b8eea 0x1dd40c08ab6943b) (w 0x155c58a86d8958b 0x1446ba4ad5898e 0x2b5e31780c30182 0xce450e89951589)) (q (w 0x2a0250ec30b0f12 0x1f0a4b2c42712ca 0x28743c647c3870a 0x2242043c0870022) (w 0xc2c3d08e850cb6 0xdec41b8750943b 0x2ef454783e10072 0x2ae43ba87090f36))))) (q (q (q (q (w 0x604683835f1796 0xb6c3338665044a 0x17b450e879f156e 0x1e846238e850d6a) (w 0x15243c8878b0616 0x1dd40c08a3c943b 0x1dd40c08319147b 0x1e441858a1d0672)) (q (w 0x1e3400687890a92 0xc9a043c011010e 0xc663d0830b066a 0x1e642a5890d1e19) (w 0x3ae43cd82410a2a 0x243d0830b177a 0x1e2400883191c42 0x2b6a120c087119e))) (q (q (w 0x1dd41a98d1f1c4e 0x21c18c87a10482 0x2ce416542418022 0x1e6c75c8b3108d2) (w 0xc64710824104c2 0x90604380110f12 0x21c12088e10f25 0x110429187908483)) (q (w 0x1e6c39e803915ae 0x262c130825904be 0x60451e879f098e 0x1e4c0d8877503c2) (w 0xcdc19c83330616 0x4400687890482 0xa4c16642418f1a 0x2d14193c79d0633)))) (q (q (q (w 0x6d43d08c470f3e 0x4e20dac10f0616 0x145c16781eb1dc2 0xcdc3ba8db90302) (w 0x43c3c681b50672 0x21c008800d0482 0x163c38f84a68023 0x1b3436381030026)) (q (w 0x219c0fd82d705a6 0x6f400b8f05048e 0x9ec4d940178626 0x1bac3ce8575010f) (w 0x1e5c3cc86cd0d92 0x7cc0fe82d705a6 0x1e2c15c8867002e 0x100c02440178626))) (q (q (w 0x9843cd854b071a 0x5d2120c867036b 0x1c64036850f01e2 0xd743cd873d1c02) (w 0x90400b826104be 0xc4c3c587930442 0x7d400b42418f42 0x12200bc78b0572)) (q (w 0x6c42d58d19071e 0x16942d985c10f2e 0x97c3cd873d1662 0x1e843c5801704c2) (w 0x5c2024c7930482 0x239c287813d0476 0x2b540fe82f90c56 0x1b643cd87990b4a)))))) (q (q (q (q (q (w 0xb6c43382610a42 0x1e2c3c980490f3e 0x2ada024c7a10626 0x32743ba81811c02) (w 0x1263d083130092 0x1e7432d827b1db1 0x9065748e950d46 0x14e4361865b183d)) (q (w 0x1e2c74a82410f3a 0xae60c08d208483 0x265412082d78eea 0x1c3422f838a8483) (w 0x16bc36686d50e0a 0xc3c186838d8b4e 0xd7c36c8431085a 0x131c1b2809f0aae))) (q (q (w 0x100c2a5409f85b6 0xb6c0dd409f813e 0x27c3cd84c70f16 0x7dc3cd409f8f16) (w 0x1e2c3c9809f04c2 0x1e2402482410f3e 0x1260088793001a 0x3aa204fc1810ef9)) (q (w 0x2a042d785ad0a26 0x7f472b879883ef 0x1ec05f424183e6 0x1bc21c82411706) (w 0x1ad435185ed15d2 0xc4c74287750cb6 0x1e8462381811a0e 0x12421cc54b1d5e)))) (q (q (q (w 0x1b2600687890022 0xfa438484310bed 0x3a142ab86b50cca 0xfa60d487a1188e) (w 0x155c35a841f0bed 0x7f40fa83e88bef 0x219c17182e71866 0x1c8c3d08313098e)) (q (w 0x7dc31243e98f3e 0x10744a341f7884e 0x15642ab835d0e3f 0x1e2436483e88e47) (w 0x1b2602480110f26 0x6c479e84151801 0x1b1433e83ff07ee 0x152c1ba85390d86))) (q (q (w 0xb5c79f8e951676 0x1a6a16bc2ed132a 0xd64218842d071a 0xe3626385590aae) (w 0x17b434a825d148d 0x144436186c50cb6 0x131c1c6850f0a26 0x15641ac81ba84bb)) (q (w 0x17642828f4a871b 0x17b42fd879903fa 0x1e6c1c6850f0d8a 0xc3c263840304ba) (w 0xb5c3cf854b061a 0xe2c1cb88b684bb 0x17e42d385ad0f2e 0x18ba1c6c799098e))))) (q (q (q (q (w 0x1e6c2fd84158882 0x1e643538403071a 0x1b9438287270a96 0x30cc0fe81f50d9a) (w 0xd7c68382e305ce 0x1e7c12e838d86c6 0x268434a425d85ae 0x1b0c2ae865b083a)) (q (w 0x1c8c0dd850f06ba 0x131c12e82610f36 0x343c482d70f3e 0x1b2402480110f26) (w 0x6ee0f588648093 0x1e843c981b5002d 0x8e447340178f16 0x1694130879b0c56))) (q (q (w 0xb6c36c88670a42 0x1e4c3c580170f3e 0x10e41f440178f42 0x1e4c0068789002e) (w 0x205a00bc0490022 0x8dc0b641b58a2a 0x414743425d8696 0x5a40b0410583fa)) (q (w 0x304061808f02a2 0x1e4478c81b10072 0x1e720a8c347068a 0x280c6ab865b1516) (w 0x279c28785ed0d7e 0x4143cc815112ca 0xd7c1a38b890f36 0xae41b187751a0e)))) (q (q (q (w 0x1e2c4ca830b05da 0x1e2400b80110092 0x18041204151801a 0xd1c3cc8b3b0a96) (w 0xae4619877503fa 0x5c0a889950616 0x5463c480110092 0x9ec0b0ca350f39)) (q (w 0x3a1c1bd857104e2 0x17b43cc844d19ca 0x18ac5e48c7b0c62 0x1b6413085a50f36) (w 0xb6c55b8d0706be 0x1e7a120c79f0f16 0xb5e1858241071a 0x3a1c67286390199))) (q (q (w 0x17b434a869b03fa 0x3a3431785a50f32 0x221c6c4411c36 0x41c05c83e980ca) (w 0xe47a682cd00f6 0x9c41a281b1139a 0x148a21cc30b1d0e 0x2a3c49345218302)) (q (w 0x1e6401c85fb1686 0x1dd41a284390362 0x2f241c687910a42 0x96c3cd873d096e) (w 0xb5c130825904be 0x90415b879f098e 0x343c481510616 0x5c02480110f26))))))) (q (q (q (q (q (q (w 0x12635c843c802f 0x5462f282311aad 0x90613d8c291849 0xb5e3278e8b0ca1) (w 0x1e721c6c9cd1e9d 0x1e2c04d843d84f6 0x385c547843906f6 0x3a1c75182f90bda)) (q (w 0xc2c2a4879103fa 0x33da04dcbc9096e 0x3e16d800f0482 0x6c446585951159) (w 0x544007878b1192 0x26c3cc85fb18f6 0x1e6c39e879f096e 0x46c130825f132a))) (q (q (w 0x26e185849905da 0x7f40828c330f15 0x27d42bf8150820b 0x12627588970092) (w 0x1e6c0fa84bd03ed 0x43c4648c33160e 0x1e7c16d82e30f16 0x6c408287990092)) (q (w 0x1dd46838347068a 0x26c15c836306be 0x15243c882ed0616 0x1244541853c8093) (w 0x26e36086c5151e 0x17b42fd8ea30f31 0x1e6c39e8bc90136 0x1a5204dc26104be)))) (q (q (q (w 0x3214235879f09a2 0x22f42b985850e2e 0x2a8406787970da6 0x143c5418a5b0a16) (w 0x1b0436285710cb6 0x2142f685db0366 0x3a8c1e782470106 0xbb43cc81fd10ba)) (q (w 0x7de7368b88820b 0x196c29c8b0d0c81 0x279c2f686c10d8a 0x1e7413d81f70f36) (w 0xbb461b878b0ba2 0x39aa0fbc5490f22 0x345434142418bf6 0x1e5c54183970076))) (q (q (w 0x341c2d386c10d8a 0x218431285ed097a 0x1e6c21389e71a1a 0x4140fb879f0482) (w 0x12404d82b90eea 0x1262a487910932 0x18dc13885710cad 0x296c74385db08ba)) (q (w 0x26e32d81fd079e 0x152461b8a110f15 0x23244654105906e 0x3c3ce878b072e) (w 0x111c082879f11f6 0x1e6c39e84610c5e 0xbb408d826104be 0x1e6435a85ed0932))))) (q (q (q (q (w 0x1e841898e850136 0x3e2a48791188e 0x17dc3c581f51865 0x1a4416d82e71572) (w 0xa94448879f044a 0x196c04d800f10ce 0x1e8462383131d0a 0x5c2a487910092)) (q (w 0x36008800d0f12 0x1b02007c1450da1 0x17b4008c3030c92 0x16042ed85d503e6) (w 0x3d0409c40178ae2 0x26e11c85e48093 0x3a006c00d0f29 0x1804599400f8286))) (q (q (w 0x19cc350410586f6 0x9064ee89fe83ef 0x1e3a152c1b318dd 0x145c3bd400d801a) (w 0x89e11380088873 0x1e32230ccd70f31 0x145c41a446b984a 0x14861e787750f1a)) (q (w 0xdb40c787990f22 0x148e0068bd1001a 0x19422e8cde70f35 0x4d22fbc2a90562) (w 0x322fcc4b50956 0x7f4408463786da 0x235448a46578f8e 0x18dc0cc818f02ee)))) (q (q (q (w 0x148e3ca8523001a 0x1a0e0878a9f1afd 0x1f1a364cbfd0e79 0x327472f46e5983a) (w 0x1c5e36487a10e7a 0x207a391c4270f35 0x17b435a87b91262 0x142c0f983c90bce)) (q (w 0xbe2393ce1705f2 0xc2c3c6877d9c2e 0x1f1e43f836703e6 0x6640c787170f21) (w 0x18dc0c781990f8e 0x156a291c00d0a46 0x1d1c0c781771aaa 0x3431b81990a46))) (q (q (w 0x1d1c2ad45238f2a 0xda437387928c6f 0x3b7c29147179b3a 0x24543ca4523801a) (w 0x21765cb83668f8f 0x3ad41a882b11dd1 0x23540bb85490f26 0x2196291800d031e)) (q (w 0x8e443fcad10c5d 0x5dc0c788d510ca 0x345a3800d06da 0x20ec2ad48658f2a) (w 0x22de0bb81991077 0x1e343ba8e1711b9 0x29bc464c7a10f32 0xd9c0068789168e)))))) (q (q (q (q (q (w 0xd9c00648dd801a 0x2d1c006486590ca 0x2672470c00d06ce 0x3448acb6b16f2) (w 0x385c7418726924f 0x235446e878d0f42 0x1e5418588e1124e 0x1e6c45b83688e4f)) (q (w 0x249c393879511aa 0x1c9e006886511c2 0x322a432c00d17a2 0x1c9a45bc1af0cee) (w 0x219429185490e2e 0x145c41d4717801a 0x274c3cd86c90eea 0x1c9e0068e0f1696))) (q (q (w 0x15243c986c91e11 0x148c00689d31696 0xd42393c7950e4e 0xd9c0c788659b3a) (w 0x23760d581ad06da 0x1c5a41dc83b0f35 0x1c5e393800d11ba 0xd9c0c786e706a1)) (q (w 0x226c0a648dd86da 0x357436448e1860a 0x3ab44f6492782ee 0x385c18b8b9d0b66) (w 0x1b9c62d49658eea 0x152475a87928dcf 0x1b9c3c689651317 0x15243c98b4b124e)))) (q (q (q (w 0x1c5c48a87270f42 0x32373c523001a 0x2d2c41d47179b42 0x343738717188e) (w 0x23743c946e78e4e 0x1b9c0d581ad0a92 0x1e542918727001a 0x148e4e586c2801b)) (q (w 0x1b9e3b681870fad 0x27d20c3c1870eb5 0xd0c1b347179632 0x23760bb83688e4f) (w 0x7342dd8e111801 0xc1444d8d7c922b 0x35542648558924f 0x8fc00687930eb6))) (q (q (w 0x25962a687270a92 0x5ee3ad817b0ee9 0x8fc006872712ca 0x20224b2c78f0a9a) (w 0x13643f54995870a 0x3c2c3c8499d8ec6 0x1e7c26c8ef693bb 0x8fc00687750eb6)) (q (w 0x3c5479d4a118a9a 0xcf45a38a111c1e 0x15343c883671b3a 0x153411f800d02f6) (w 0x287626c87c89423 0x10a43aa84d90e71 0x1ce62ac855b133a 0x25943c787271421))))) (q (q (q (q (w 0x284606b80f492cb 0x28f624c898b0a95 0x2a2e3b984d91041 0x1ad250eca1d0ebd) (w 0xf3c23f81f50e52 0x3a1417c83ad084e 0xc5c2ad883507c6 0x15244ce8a1d1c2e)) (q (w 0x343b287591516 0x1ca62a688d5047e 0x14543fc85491a5d 0x153451e855d0ab2) (w 0x152428a87388eb3 0x343ac87651516 0x273a3acc54d047e 0x1e843ad87658992))) (q (q (w 0x145469748358f26 0x156a50ec55d0ab2 0x1bc251ec747188e 0x1e843c8879b193a) (w 0x1e4c264875a953f 0x1ce428a8a8a9543 0x1dcc26487f88e73 0x1ce639c8a1c958b)) (q (w 0x152a568cbb10f3d 0xac416686a30962 0x18bc54f4ad58552 0x8e43c3855b083a) (w 0x153456a81b1067e 0x1ca42ac4a9f86ce 0xd9c19d87298f0e 0x6c419f872895ab)))) (q (q (q (w 0x1ca61b38a9f15aa 0x36fc2ca8d631191 0x1c10d898b0d42 0xb344f68a2f022e) (w 0xcec15482b1115a 0x153411f800d035e 0x2a7e394854906ce 0x8fc0068aa10ab1)) (q (w 0x6c419f88d50a9a 0x1ca42a483670a9a 0x1ca61b38b97153e 0x343948a6f02f5) (w 0x1ca61b3854d047e 0x28f2537c19306d9 0x287425e86a50b82 0x29bc3ac872914de))) (q (q (w 0x28766fc87968eb3 0x153411f800d1069 0x20aa3acc7590a92 0x15642ad899d084e) (w 0x1d6443248358a9a 0x6ac0d683670a9a 0x6143ad47298e52 0x5ec53781858e7a)) (q (w 0x8fc00687290eb3 0x22b460047298a9a 0x1fb406386b4947b 0x2594394878e953f) (w 0x5c424980f48e53 0x24243cc496582d6 0x2f342e284fc9213 0x27ba56ace11112e)))))))) (q (q (q (q (q (q (q (w 0xcfc1b349ef8902 0x2b6e1fa853a95af 0x2e6a583c1931489 0x19bc65d4b0b835a) (w 0x2c56156829c961b 0x20e454086a90c3d 0x239a58cc4270b4e 0x27ba599c1ab0b6e)) (q (w 0x156441c842d0862 0x37424f7c5a70aba 0x41c4c34b378052 0x2ce665e8c00930f) (w 0x2cee4f68d3d1801 0x1ca25a1c5ef0d5d 0x13243f94b4786aa 0x10d43c14b578eda))) (q (q (w 0x13243df44358e76 0x124020473b8ebe 0x7bc6b847bf8272 0x2de611d8d7496eb) (w 0x3892057c019015d 0x8fc39f4b838476 0x10ce0a584328e7f 0x2bfa38bc5bb0e2d)) (q (w 0x6b47024aff81ba 0x2c2e7078b0a972f 0x36125cec2971c11 0x383c75c4bab835a) (w 0x5e2e780169763 0x3cea5fec57b0c9d 0x6b448a4c19835a 0x30761a38e6c922b)))) (q (q (q (w 0x29a613c429080d 0x20461340a786ee 0x1ff23a1c7430f7a 0x133c3ad4c298bde) (w 0x30de6fb87969867 0x7f432b82630e9d 0x1d3e2158c408caf 0x22723c0c1410f01)) (q (w 0xa440044c53838a 0x318e0e98d4a98b7 0x102637cb4f0f11 0x1b243ca4c9d9cde) (w 0x201426387f88d93 0x331e52281b09967 0xb341678285180d 0x33de0d68ea499cb))) (q (q (w 0x942684ccbf06f5 0x30cc3cf445788ae 0x343628b86f09867 0x1e6a68cc2911bd9) (w 0x347e3cb879f1072 0x1e3a697c0891c91 0x30fc1234d3d830e 0x355620e8ec49aa3)) (q (w 0x2bf26abca3b0e19 0x2b226aec307066e 0xcdc0d88d71838a 0x35d61098db10666) (w 0x2bf66ae820d15f9 0x357642a82e90eb5 0x35f6074818d0261 0x5aa6c2c46d0ca5))))) (q (q (q (q (w 0x301c57c4d8b831a 0x37a257cc98501be 0x23fc0984db98672 0x376462a48ff826a) (w 0x11f41508dbc9ba3 0x15641f182f70862 0x5046658e7706c2 0xae618885170572)) (q (w 0x4ca23ec49502e5 0x118c66f4ccb834a 0x1e4452d879899bf 0x229e453837a9b7b) (w 0x30220f2c70903c9 0xab45ee4de78bfe 0xed41dc813697bb 0x31b663687cc8773))) (q (q (w 0x37de2e18979078d 0x3662700c1a71c29 0x335c3c84d9981c2 0x38266238e058f32) (w 0x374270ac3131d09 0x14ea6e8cc550296 0x35240044e1992fa 0x276613889d89c43)) (q (w 0x1e6a711c1d11c99 0x180450f4d5d9aba 0x19d46c24a1f86ea 0x389623986589b0b) (w 0x94c3c44e35852a 0x39366e784549c93 0x1e321dbc3b70741 0x98431048b39166)))) (q (q (q (w 0x395e136873c9c9f 0x298a72fc9530f25 0x257e4be8a0f12be 0x1ed2733c32112a1) (w 0x1d063d687411cb6 0x39ae24284910ca9 0x335a736c9030f55 0x1dec3ea87cd0282)) (q (w 0x34c431747d58f76 0x39de22e8dbc9cdf 0x2b6a741c1830eb5 0x6143ca4e8b814e) (w 0x1e3c1898ab6830b 0xf3c70b850a9d37 0x335c17889509d3b 0x2178c5ef0bb2))) (q (q (w 0x10a46138a5900fa 0x3a967568df494b3 0x3aa61ba83770a75 0x14ec756c3f511d1) (w 0x3ad62be897d1d5f 0x37fa75cc1bd0499 0x17c438a4dff8a1e 0x36f40a185d5044a)) (q (w 0x29042b8879f1d4a 0xfd429d847b12fa 0x1e5431a850f1bfe 0x21022f8c799079e) (w 0x17c238ac2d1011a 0xc4c3c885450932 0x17c63c785451d6a 0x2a8c2bd83fb1c31)))))) (q (q (q (q (q (w 0x38665ff853a9bff 0x18c431785c11371 0x8b40f188f69373 0x162c1af858d0712) (w 0x285c34686910ae2 0x18bc20e83f50aae 0x50c33386b50bda 0x1e7c7528e85028a)) (q (w 0x1a363cb83130a1e 0x1a343ca8a771d09 0xc4c2f88dff0f2a 0x17c63c785450f22) (w 0x1a364cd8a4115b5 0x156c2148a6f0e79 0x17c429f850f1b42 0x17c63c885450f2a))) (q (q (w 0x2722348cead1c31 0x1e82520c00501ba 0xf3c17845f18be2 0x2b6e3cd879905e3) (w 0x386618b81411d49 0x17c42878adb0f21 0x3ad62f8879a95b7 0x1dec1898e171d49)) (q (w 0x17d23bdc50f1c32 0x1e3c5578bc5074e 0x1ad435986670cca 0xc4c3c74ec98a1e) (w 0x3ad43bd8ec91d9f 0x8945cf477b8f3e 0x1e3a75ac7910f2a 0x1acc3cd8eb5155e)))) (q (q (q (w 0x1aac5434eb58d6a 0x8944dd84d10bea 0x1f442d384271502 0xc543e687d70fa6) (w 0x37fc3cf8eb50626 0x2b6c2f8850f0ef6 0x5dc0c987c6862b 0x143c752830b06d2)) (q (w 0xe24369477b8a7e 0x2afc2b8870d13e2 0x8942d3895f09a2 0x1e543cb87911632) (w 0x1dec28781450286 0x37fc75483150f36 0x1e7c2f88adb0a8a 0x196c76786b2844b))) (q (q (w 0x896112850f0d46 0xdb428781770ab5 0x1e443cd8795084e 0x1e8411285f10a8a) (w 0xc5661487fe844b 0x1e442f8ca810f35 0x257e1e789988ef7 0x1e524ccc79b0f32)) (q (w 0x208c36d8abf8ef6 0x89425e850f0abe 0x283c22e8a5a844b 0x1e4470b846095b7) (w 0x2c664f0876288c3 0x1182614cc550f29 0x21c41284ea58a1e 0x318c0d882d10c92))))) (q (q (q (q (w 0x3d0c0878e0b03a6 0x2a0a75ac545001a 0x1074213879b1586 0x1e4475282250ab6) (w 0x3b2628785450f2a 0x193c54186b7151d 0x109c6de879b08ba 0x1e54764857d0ab6)) (q (w 0x1514112850f0f22 0x22405c4ec99d4a 0x424086800900ca 0xe4c6de845d0976) (w 0xec0068c2902ee 0x151461587951a7a 0x3a408481329dab 0x3b646cd8c0c9db3))) (q (q (w 0x3b542be8dbd08ba 0x1e5469e8a830076 0x5dc17682250a1e 0x15147648c291856) (w 0x2a3e2fd8a8e9b37 0x15ec1fd8a970a79 0xdd45a44ec99546 0x1c8e39187909693)) (q (w 0x3ce428785fb10fd 0x326443fc2250a1e 0x2e8c3bf4ed59b36 0x3b86130835e9747) (w 0xe5404681b30059 0x85c004858d155a 0xec50b85e70ae2 0x1adc68a82d69dd3)))) (q (q (q (w 0x3ad6551857b1d6a 0x3ba477bcd2f07b5 0x1e6c2d389bb0bda 0x2a3c75a87970f3e) (w 0x34f4006803b1db2 0x14e429b837b1932 0x15143c88c2b1852 0xbb46cd8ed502ee)) (q (w 0x34f43ca49bb844a 0x89444b89ba9b37 0x3ad64f887969377 0x21fa76acb4b0d91) (w 0x21fa774c79502f6 0x3ba42a287951daa 0x26ec2a2850f08c2 0x118611289bb0e4e))) (q (q (w 0x143c3ca88dd1069 0x1e245a387949377 0x3ba670b82f6968f 0x221277cc6370f29) (w 0x27c3e644e189c2 0x2c6658c87cc813f 0x2a043eb81810f05 0xbda04fc559013e)) (q (w 0xc4422e8839136e 0x1ffc5d187fb0282 0x1e0e40187d10efe 0x20dc3738a811631) (w 0x1e0a373c4bd0ab2 0x3a947648ead10fe 0x14f425e82250a1e 0x11842af8c290916))))))) (q (q (q (q (q (q (w 0x21fe45787888f07 0x1b9c36dc8230db5 0x157c3c185390f2a 0x1b9e287822508c2) (w 0x89423084e10f29 0x143c46e855889c3 0x13842308343097a 0x1b9e37382251d4a)) (q (w 0x143c29e8ead0ef5 0x1534230848b097a 0x2d743bd478389c2 0x138437387830a72) (w 0x118425e82250a1e 0x139c541878289c3 0x896112846109c2 0x1dd2230c57112bd))) (q (q (w 0x5e63c7875b02f2 0x2d0c52d865b17e1 0x151429f44e1879e 0x1dee112878c8dcf) (w 0x118622e84610c9d 0x1e643cd84e10f21 0x31e06386ae89c3 0x1e0e29785331a11)) (q (w 0x3aa4245899b0a01 0x2e8e1468c5e936f 0x57c0b28ed3060e 0x3a2c31885b70f1a) (w 0x2e065548b8082cb 0x26763f0899d1631 0xc1258cc55b0f29 0x1f1a5d1c3071746)))) (q (q (q (w 0x1f1e37387830a1e 0x36f470484d11c7d 0x7545e74bf18f3e 0x242398652979f) (w 0x7245f98ba705fa 0xcd4198896b0362 0x265c66088831702 0x2f3c4418b81066a)) (q (w 0x1b9c3bd87c718bf 0x1f1c62f8c2a8f8f 0x1f1e37387830ef6 0x1562479c86311e5) (w 0x2c6420f842317e2 0x102c22e8a0497e3 0x1e42502c3cf14b6 0x1e5431a849917e2))) (q (q (w 0x2fc628786e70f06 0x75c62fc11312e1 0x2c8c02f8dd89a13 0xfd44db4e099b62) (w 0x1a3424584eb0a76 0x1a36373878317e2 0x34f24dbc7830f29 0x1e0c4db8bf1801a)) (q (w 0x1a3637387c70d1a 0x15f44be85451d5d 0xfd4317468d8d1a 0x1f1e25682cc8f07) (w 0x6c458381651489 0x194c2be8c911666 0x14ec242849112fa 0x59611285451d5a))))) (q (q (q (q (w 0x15143e08a6f0e85 0x1ef43e28789079e 0x61441287948e87 0x274428787910f7b) (w 0x5943a1854514de 0x59634686e7044a 0x1a365548dd91701 0x7343a1c4b512e1)) (q (w 0x72477247c59c56 0xe740ea85a2936f 0x279e48489e6960f 0x20124ccc9990f41) (w 0x7341654315862a 0x6c26ecc2931703 0x13843d044338866 0xc620b2c50f02ca))) (q (q (w 0xc2c37944e1896a 0x3a9616d8e3f86c2 0x3aa61fd83ef113d 0x2fac0448e8b0c61) (w 0x94412981c70012 0xb025f5cde70362 0x1ebc44a89f11436 0x328461549f18ff6)) (q (w 0x1e7c4f887910de2 0xcb437949f18f36 0xa3414b8beb13e2 0x38ac329857104e2) (w 0x1214248897d0916 0x15146ff8ea90a76 0x594373850f042a 0xb6c4b749f18ef6)))) (q (q (q (w 0x1d745db89e092df 0x9165d682450f5e 0x1f4c3d58e6d1281 0x194c1388245848a) (w 0x3ab429d84850922 0x27c42878789001a 0x286e0b285451bfe 0xc1c74585dd0c5d)) (q (w 0x25f41b4815f0326 0x286c1968ead0a76 0x5942a2877b0dce 0x3441e8828282bf) (w 0x220c284850b0016 0xc2c18d8305027a 0x1ffa068c2710c6a 0xd7c1b082611a7a))) (q (q (w 0x1e843c78bad01a2 0x1e24006899d048a 0x1dec37382250a1e 0x5942a28dff13e2) (w 0x30f412440d182be 0x3419689ba8327 0x1dec373815f01a2 0x38aa068c54513e2)) (q (w 0x38aa0afc4850922 0x37fc0af89eb09c2 0x1514068829302ca 0x91a068c77b13e2) (w 0x2b8c5ff428384c2 0x208c47444e18a76 0x3442a2869115c6 0x1e540c386f091d3)))))) (q (q (q (q (q (w 0x343c8878f0f36 0x1e3447484e11d52 0x59406882250a1e 0x1b6c34848e98a8a) (w 0x1b5c769836c8d23 0x178c55f84bd0d46 0x1a4427083fb07de 0x1b9c28788e90ef6)) (q (w 0x5942a28dff01a2 0x36dc68c882c81a3 0x5961fd83ef0bce 0x90c00a80470405) (w 0x28146b38cd7063a 0x3e406583610df2 0xb6c52d89190582 0x122c2b882710f32))) (q (q (w 0x3ab429e897d1b0a 0x1e3c3cf87750a1e 0x15140688c29044a 0x2e9c43140158f22) (w 0x80e0f98d668197 0x117432785711d4a 0x3ce43ca422594b6 0x5418ecc290487)) (q (w 0x563c585450a1e 0x5f63ba817d0e79 0x18bc44f8ef7014d 0x17405c44e18bf6) (w 0x68c0f783db00ae 0xbf40068c7b0bce 0xcdc6c284e10362 0x32c429e80a70666)))) (q (q (q (w 0x2d242fd8ead0c5e 0x85475244e181a2 0x1bc440146918f3e 0x1e2436bc79b1e8a) (w 0x13843c5850f0d22 0x151400a877b0f22 0x563c785451852 0x6c410383b10021)) (q (w 0x372c2da85bd116e 0xce434681d5160e 0x1b5c74c87bc8023 0x1ebc4e2875c89c3) (w 0x344ce84e10f6e 0x12ea270c0110f12 0x234465486919cee 0x1a5a36bc3950a1e))) (q (q (w 0x1ffc41382250cb6 0x8963fe8803112a 0x20d4274810d0d21 0x1a3436b8225072a) (w 0xce454184e10f22 0x1dec00a80d10a6a 0x4343ae42258a1e 0x117425e84d90976)) (q (w 0x1ebc3d98a5b0ab2 0xe543c882250f6e 0x14d419c8a830d1a 0x143c068877b002a) (w 0x296c4ec8244844b 0x344ce857d0f32 0x143c27082250f12 0x543bd8a830a6a))))) (q (q (q (q (w 0x34940d8422581a2 0x2342be8eeb1532 0x4619c868d0022 0x34122c1870f29) (w 0x14d41128c2b0022 0x34400a877b1506 0x89619c8d6c8023 0x1ed2270cf2b0f3d)) (q (w 0x2a3c27087af0de2 0x1e2400682450f22 0x14d42878011044a 0x34400a877b1506) (w 0x28c470940118f1e 0xf3c3cc4015865e 0x1dec5e88010844b 0x32c4317401181a2))) (q (q (w 0x122c5ff44e18bf6 0x1b5e2e08e108d23 0x1b9e2be85bb1c21 0x6c435184ab0c9e) (w 0x1a440df8333066e 0x443bd85450cde 0x12ac43b469181a2 0xfbc2f382fd0d46)) (q (w 0x19bc0df853d0d7a 0x1dec3488ccf0a8a 0x6fe06880110cde 0x440df83391d29) (w 0x36c2008c0d10ef6 0x26c44b58b231442 0x26044b841bf9c6a 0x1f12348c1d31aea)))) (q (q (q (w 0xa4c44d8acd0d76 0xc64088814c8d7b 0x1a4478886bd11e6 0x151429e83fb1a12) (w 0x15f40df411182be 0x443bd80d10222 0xce46db8e088223 0x3443bd8111037f)) (q (w 0x59429e41118022 0x6fc2a2801102be 0x4406881110ef6 0x38ac3e388968223) (w 0x4443bd866f0526 0x1faa008c0d10022 0x2acc16840d1928a 0x1ec0408e488223))) (q (q (w 0x14f627b86a482cb 0x2cb2348ce5f0f15 0x1a8a35ec66f10fa 0x30dc63f477b8ce2) (w 0x1e4c3dec7990f22 0x195406b80f28f8b 0x3a743c64655892e 0x77a3e3c7910f32)) (q (w 0x189c50b48278046 0xac46c9482d8886 0x94473a825290fb 0x20b62bf882c91d3) (w 0x201e1e788070fe1 0x45c0d8832915fd 0x11a416682cb1b76 0x12a2479c8991616))))))))) (q (q (q (q (q (q (q (q (w 0x135c38645898b12 0x98c63744d389a6 0x135e70f8c6e84c7 0x37b24a2c7f70d45) (w 0x144c2ad4287850e 0x1524520441f883e 0x2cc43038ae292d7 0x6ac2e08b050c56)) (q (w 0xc003811692fb 0x26ee304862e933b 0x27660e685b71539 0x30a4f8c8230275) (w 0x298a502c1331046 0x1c6a44a1b8792 0x5b409780c29443 0x4b407a412f80de))) (q (q (w 0x5cc0b8848f0556 0x1c183830500aa 0xf0c0214a318296 0x29064cf856e8087) (w 0xc8470f4a9d8336 0x2afe20c82549567 0x2c2e2af8ed71109 0x168a5a4c0891dd5)) (q (w 0x1ca43e84bb783a6 0x2ffe32e896097d7 0x12a2667c8831d79 0x18ba152c2c5054a) (w 0x151c660862b105a 0xde422188a6905b 0x3a8443948a786ea 0x342611b80c290e7)))) (q (q (q (w 0xf6a68ccb890f3d 0x304412943ef87de 0x352649987889823 0x379e3b080ff0f55) (w 0x8a6117822905f1 0x1d52117cbad1cd9 0x18245c4475584be 0x37fe23184a89bdb)) (q (w 0x1dfa709c4630c7d 0x1dfe3e887c111a6 0x10e63bf83610871 0x237a3bfc5fb1961) (w 0xfb450b41838306 0xd943c74e5f8bc6 0x39d60e28cae9cdb 0x39de4fd83b30b35))) (q (q (w 0x188c307888718a1 0x1f9c2f683f70c22 0x67c1b64c51883a 0x14b435b8a4a9d17) (w 0x15ec2a285471546 0x18fc0548b7c9547 0x18942d2868f0d26 0xec56540a988c6)) (q (w 0x1bfc3e64e95910a 0x6cc61e824a8dff 0x386628f8e189d3b 0x37d2752c1f317c1) (w 0x82c1294eaf8a3e 0x6cc2b8859c9d7b 0x157c5c5895c9d93 0x143c7024b8b8d46))))) (q (q (q (q (w 0x1e8419b8d8d0d8a 0xa4c633813d0a8e 0x3b5e39f82469da7 0x37826bdcd7b18cd) (w 0x205c40f8ef7879e 0x4f464a85450ff2 0x372436247f998ce 0x1fe419b8acd1b1a)) (q (w 0x1fe66338ed31af6 0x1e7423189251b79 0x207e13888178f26 0x1fe42a38545066e) (w 0x6ac0d786a71da6 0x201e40384068ff3 0x151c2a28337102d 0xac41548652924b))) (q (q (w 0x26e105809a9af7 0x23340e28ba7012d 0x3b4e455854a9b93 0x2c5e1678b170d49) (w 0x3c0604680310181 0x3c162af8ef5133d 0x4ca77ac5331de9 0x2ac2aa4f0b8042)) (q (w 0x1bc22380c28aab 0x3c3624980f6888f 0x1e443ca8d0d0f35 0x941cf4d0d8eea) (w 0x3c4600684fc9e1f 0x11d22f7c5ef0d61 0xc1432c8a3501c6 0xb0278ac28d0bee)))) (q (q (q (w 0x209c1284f178d22 0x2ba444b482784a6 0xa8c06486ce9e33 0x99c1b082bf0586) (w 0x38fa064c36504d6 0x3a5473e4267842a 0x66c5c286a30cf6 0x1b3e0ea8edc8547)) (q (w 0x19f60d7867d1915 0x104638084110c61 0x9542cf83b31e1d 0x167e2db81c90e6e) (w 0x1c063158e2f11cd 0x38be6df8b9915d5 0x28541468c730ca5 0x3b761e785d89d2b))) (q (q (w 0x11d278ec6e90c61 0x3c7e18286591b32 0x3cae18182150af9 0x3c3a380ceab0e01) (w 0x340c45482551322 0x1d043d54eab8362 0x3c3e1e7850c8e83 0x1e443cc8ef70f39)) (q (w 0x93432b86e49def 0x131438646578496 0x108438646e5897e 0xc4c35a4421884a) (w 0x3cee32e86ae9e5f 0x1b3279ec57b17c1 0x23c2191c323064a 0xe142b98d01097a)))))) (q (q (q (q (q (w 0x23c6147879c864b 0x3cfe3d788950581 0xbea7a0c3671129 0x174412442fb84f6) (w 0x276e26789da8493 0x17aa1ddc3bb08b5 0x1e21ecc3d9042e 0x304061805180a2)) (q (w 0x3d160a6830688b7 0x3d2e36189a911c5 0x2d2062c0c50da5 0xf0c4ad40b581c2) (w 0x4d21e1c131026a 0x5aa056c137015a 0x13d45a0495b8292 0x15c1f744f589de))) (q (q (w 0x180c57a823d0bce 0x177c20d4f4d841e 0x3d3e0cc80c28bbf 0x313e4028c4f0fd9) (w 0x138e2718e51022d 0x17241bb83c11ea9 0x3d4e14282931726 0x3c426efc2131bbd)) (q (w 0x316a6e9c4b11ba6 0xf040f84f559bd6 0x92661e82489eaf 0x31dc7acccd50f39) (w 0x196c7ab81b11eb7 0x16843508b930afe 0xb1c14982710782 0xa1462d80290036)))) (q (q (q (w 0x6c42bf8f5a9eaf 0x196c6eb85c50b72 0x9c47ab86a30d4a 0x3d5e14283770526) (w 0x1e62492caf51249 0x1e743c98797064a 0x27de2c089f7064b 0xbf42f28ee50afd)) (q (w 0x19ec1bd86010d8a 0x6c464a89f71716 0xa141388885124a 0xa408982c701f2) (w 0x1cfc0c949f78526 0x3b9646c8e5e8327 0x6546eb837900f1 0x3b9406080bd1b26))) (q (q (w 0x15fc5f081f30326 0x151c0d585bb0b82 0x1e2414282931726 0x3d76709879c9eb7) (w 0x364c32d8f5f8f26 0x6c41078be10ae2 0x3504089801b1eb6 0xa4c1428f5713ee)) (q (w 0x3d862a38f5518b6 0x3d8e3cd8c430e79 0x3d9e2d28f658e7e 0x2e469c823b0bcd) (w 0x32547b38f610182 0x83c5f0857f1c5e 0x350400d8f5b0362 0x3d5c4fb8b930f12))))) (q (q (q (q (w 0x316c2a382851eaa 0x15fc55d4f5b8526 0xde40d883db0b76 0xdb46c98dd71132) (w 0x44c0858f5b11e6 0x3d5c4fb8b930a8e 0x23ce142829318b6 0x1f943f18cdf0fbd)) (q (w 0x168c19289f78fd2 0x9c42a388f30b02 0x44c16380f90526 0x366a479cc5b0052) (w 0x33527adc17706da 0x13f47b0c6a30cb6 0x107420d83dd06f2 0x3e41388d650aba))) (q (q (w 0x3d6c7ab80291a82 0x44c479854b0216 0x1fea7b3c29318b6 0x12f47b048bf917e) (w 0x1e7414982711ece 0x2c444e74f618526 0x10d23fac8010fea 0x35942ae85590a2e)) (q (w 0x68c5bc840f017e 0x12f417e83390bd6 0x247c4a486c30d7e 0x4146e6867b0d46) (w 0x3e43d0854b0afe 0x42c7ad8f571a82 0x316c08982931ec2 0x3bb40d8410591e6)))) (q (q (q (w 0x17d472744358b82 0x156c5e08b57075a 0xeb628a8729139e 0xeb425e847b1611) (w 0x19121d6c6a7139e 0x1f4423182830b12 0x1e5c1d687ef0ffe 0x358c0f982fd06ce)) (q (w 0x10d47a981ab03c2 0x1a9c5c985a50fea 0xa141388f61020a 0x23cc7ad8f5701f2) (w 0x316c089857f0216 0x4167aa87890526 0x2bd455e8a830299 0x1e4c5bd879c875b))) (q (q (w 0xc2c74245898526 0x26ba394c13d060e 0x156c20e841b0792 0x1ca656285150e52) (w 0x1ca44008e130fdd 0x162425e86a30cb6 0x350407c82930a96 0x42c7ad80290226)) (q (w 0x16040d8820f075a 0x168c2d085bb0ae2 0xa4c7ab88f3020a 0xa416382850522) (w 0x2c943d0410598b6 0x1e641d6c7910f36 0x1ca619287908b13 0x1fbe351865b1eb1))))))) (q (q (q (q (q (q (w 0x1e6c3d089090c3d 0x1e8448486208feb 0x2dec3e748f38f36 0xcdc61a47cf8fb2) (w 0x3d8c3c849af8a62 0x18943cd4b118e7e 0x119c2588792964b 0x196c33181b70d46)) (q (w 0x22f432086450b1a 0x1e24110879d189a 0x1e5c0d8820d04a2 0x1e842d285c10afe) (w 0xa141388b931c5e 0xa4c0828045058e 0x196c2f38cd4808b 0x2bf451486c100c2))) (q (q (w 0x182419b8cc3041a 0x1e740228b890356 0x116082829304e2 0x45a233c21304a1) (w 0x375a331cae315d2 0x129223ecee708fa 0x1e4c360cd011016 0x28a65ab87fe9017)) (q (w 0x2d5e3c48ddf0209 0x5e40878f4d102d 0x9c40d88afd0296 0xda408282850526) (w 0x7bc565481782ee 0x394427b867b0d4a 0x348a61ac17702f2 0x1b140b8830707fe)))) (q (q (q (w 0x30d455585350296 0x1140828285102e 0x15ba40bc17706d2 0x1ac03286631c9a) (w 0xc0a58bc502e2 0x394427b8ed080d7 0x17140f7806b02f2 0x187c40c4c3582ee)) (q (w 0x8f42b885ed0c82 0x107422a80b318d6 0x1d5c2b783790276 0x13dc32d8dd71dce) (w 0x1ac0bc810f1ca2 0x6c47a9820d0b72 0x205c5c985a5186a 0xa14148829304e2))) (q (q (w 0x1140828003058e 0x3d6a035c17706d2 0x8fc03580b3801a 0x3407a406b96ae) (w 0x1a942e28a8302e6 0x198c29c8a30902f 0x154645867b102e 0x52c57e83070356)) (q (w 0x374a40bc0031556 0xc331837506f2 0x28c64fa8f588cc7 0xa4c138860d0362) (w 0x30d6351865b050a 0x30d41bd85b91eb1 0x1a8c33d865b04e2 0x2d5c11f86630d4a))))) (q (q (q (q (w 0x30d61498291020a 0x30d457a8601161d 0x1a8c33d86a50d8a 0x2d5c11f82850cc6) (w 0x3c0a587c291020a 0x196c5184c358432 0x1bc43ca4a318d46 0x8f40d84c4d8f36)) (q (w 0x9c418380531462 0x198c35186b7186a 0x2d5c11f8817161e 0x4141488285008a) (w 0xff412448178526 0x2bf42e281ef06f6 0x205c0f9805b0602 0x1a8c352867b161e))) (q (q (w 0x8fc08282910cc6 0x1e5202dc04516ae 0x1ac2878ee715ba 0x123c07a43fd80b6) (w 0x5cc0b886a3025a 0x4b6142829108fa 0x52c0968055060d 0x4b602d810507fa)) (q (w 0x1ac09688d50485 0x31aa02dc05b008a 0x16243ca406b9be6 0xff65cc84e2825b) (w 0x16c23ec8ab1ac1 0x162614881050006 0x308c2f68c351211 0x1e6c3c787a104c2)))) (q (q (q (w 0x16c1fe804516ae 0xa4414281050006 0x3b2a2c4c5890526 0x3b9c2c484950296) (w 0xa4c1fe86a31bae 0x41400182850522 0x1626587814b80b6 0x171461a87f90361)) (q (w 0x13cc35186a50d6e 0x52c2c48535110a 0x16e082828500b6 0x4b635285a50259) (w 0x2fd20a5c3d70bcd 0x4b42c4c30b065e 0x16c11f800d1eb6 0x2faa096c04516ae))) (q (q (w 0x68c4d6873f06c6 0x27d40d8832b046e 0x11440968c2d0afe 0x16246eb837706f2) (w 0xc2c351800d1eb6 0x8fc02d82ff05fa 0xa4c142804516ae 0x11446a831c825b)) (q (w 0x3bea18ec05b1b3a 0x12f418e832f1852 0x90a096c05b025a 0xc763ca8243988e) (w 0x16c09683390166 0x2ce0228b57047e 0x1ac2b886410f39 0x45c09d81ef1ea6)))))) (q (q (q (q (q (w 0xb1c13881770a8a 0x125432d8b93008a 0x2cc1fe86a31bae 0xa4414281050006) (w 0x2d5c1858bf50526 0xc23e805b008a 0x1160598291020a 0x1a8a035c4ed0de9)) (q (w 0x1514192412d89c6 0x17141bd814b192a 0x1ae46ea86a513ea 0x11457e806b025a) (w 0x16c17e82ff0166 0xc07c82910526 0x311c3ca4045820a 0x1f9c70f87cc80b7))) (q (q (w 0x2ce62287d080d7 0x4b63a38d590ffd 0x1e543c789e70f41 0x30aa0a5c79b0f22) (w 0x45a17fc1770172 0x1bb4192c00d0a92 0x1142a382c70006 0xc921fec291020a)) (q (w 0xc1fe82fd1c96 0xa4408280450a8e 0x41639f88f2808b 0xc9610c89131859) (w 0xa4c1678e2f03b9 0x2e6c0018045050a 0x2c621fec293050a 0x114620e8c2911aa)))) (q (q (q (w 0x1144221895d0fdd 0x29944378ebf0c5e 0x339421981d31132 0x2e6c1fe821308ce) (w 0xa14148829304e2 0x74c65e4291808a 0xff61428293174e 0x32b2228c045059d)) (q (w 0x11414984511626 0x1e6c13088f288cf 0x2e4c2d2878f0f12 0xc9444c82850526) (w 0xa4c0ee8b930b2a 0x119c0d58003050a 0x114167829107fa 0xff610a85e48523))) (q (q (w 0x42233cdc1180d 0x39d40d8447d8a92 0xd9c1a0833d09c7 0x198e417855c8b13) (w 0x1e7c6fe8c911afd 0x1e7c41785588ddb 0x35ec3ce46ed8dda 0x368437684e2902f)) (q (w 0x1e242c48c470f12 0x1e4c2a487228ddb 0x20be2ac855b098e 0x1074317823906cd) (w 0x311c3cf882f0ab6 0x1e246d086ed0b12 0x107431787468b13 0x107431787228ddb))))) (q (q (q (q (w 0x14a411c855b105f 0x2b5c3ba8b1f0f42 0x18bc5048d448a53 0x1e84294841311aa) (w 0x8e44958da104a2 0x2c7c56b830b0462 0x8fc2c4452986ce 0x14a63ca852911e7)) (q (w 0x12c40958d730a95 0x32ec351836d0c5e 0x23ce479879493cf 0x279c2a586271aed) (w 0x26741bc80791976 0x4ac02184fd0342 0x1c9465d86a30b7e 0x34ec0d6852911e6))) (q (q (w 0xac4456833b1bd6 0x1a8c2c4404386ce 0xd9c15880430962 0x2d3c69d8795047e) (w 0x14a4271404386da 0x4ae5a380438086 0x68638c86711b7d 0x30219dce611335)) (q (w 0x71422b44e3832a 0xd0c1b445298362 0xb2a479c1970b13 0xa2458e81f71972) (w 0x279e64a812a83ef 0xb2402284670595 0x114416540459132 0x11461be8cee8593)))) (q (q (q (w 0x119e6fc89570f41 0x9163c7824517e9 0x31c2518ccdf0f31 0x3a843c24add835e) (w 0x348c56e86108f0b 0x2c3e0e582c895fb 0x193a58cc17d0f1d 0x11f46a94b578cde)) (q (w 0x2e660ca8ef49727 0x2be25cdccb507f9 0x13ac3414af9840e 0x396072896a8d07) (w 0x183a27ac4f709e9 0xddc6fb460f95fa 0x4be0c6812e92d7 0xa8a57ece6b1e3d))) (q (q (w 0x2aac61a42a389ee 0x6060c082b89847 0x25aa15cc1ab1761 0x66c73e444d889a) (w 0x2ec628a895092d7 0x30b626184cd0e19 0x239261ac5b31661 0x2396660899b0342)) (q (w 0x171a622c0951a49 0x16ec2be4c7186ea 0x32e661b84a6995b 0x321265dc1a50275) (w 0x378c1bd86c307f6 0x321633785bb0b72 0x1e3a490c9210f15 0x378c3614cc386c2)))))))) (q (q (q (q (q (q (w 0xd9c18586b499ab 0x1e8431785ed0a3e 0x15a40cb87751d1a 0xbac1914cef8256) (w 0x4fc34d86b50d8e 0x2a4c23285a50bda 0x36f4318862f19ae 0x65c3ba87a10a3e)) (q (w 0x15143c984cf0ad2 0x100c0ce875b0f3e 0x4ac6778799079e 0x24cc3c642eb93ce) (w 0x17b473a8bd10f12 0x336425b862f0362 0x1e6417589e7079e 0xbae095856919de))) (q (q (w 0x39d43c485d10c45 0x1e6c2f68b1f0362 0x9c45c045d199b2 0x6c441c82f70f2e) (w 0xc2c1a0865b0282 0x295436286bf0f1a 0x1dd40cf8cd90ba2 0x279c3cd8d4f032e)) (q (w 0x15143c984cf0ac6 0x6743ad879f05d6 0x2a43ce45d18256 0x2e7c3cb869908ce) (w 0x310c2d785a70b5a 0x1e843c9879f0c46 0x16be131879a8153 0x30dc3a78c051171)))) (q (q (q (w 0x174405485af0f2e 0x353c2a28793099e 0x35343ad82eb0f36 0x15344f384030f3e) (w 0x2e32054c12b033a 0x30dc45c42eb867a 0x1e4c3cf879b0f2e 0x2a6054836c8b5f)) (q (w 0x17463cf84631201 0x24063c68e190ee9 0x3364600866f1b25 0x159c1b649338152) (w 0x2e360d589049703 0xc2c5cfc6b30f41 0x6cc69b87969803 0x16944f38b39128a))) (q (q (w 0x271a59cc0a90d4a 0x35046a787bd04aa 0xa544ce811707b6 0x6cc2b882cb059e) (w 0x100c1c2858f0b16 0x1e5c24c88ab13ce 0x7dc5c685c906ea 0x16941b681971672)) (q (w 0x324c0548b810d4a 0x159c35241f78f36 0x2a459285a50f7b 0x10ac0fb836d04c6) (w 0x15346a689e70f36 0x83c5f041f786da 0x1ef60f687bc84c7 0xdb40fb82c910ba))))) (q (q (q (q (w 0x1ef40d841f78152 0x33645e883411266 0x2a40fb836706da 0x2d1a021c04303ef) (w 0x2a2021c04303ee 0x3b6c61a4045808a 0x1ef63bd896c83ef 0x6c411c862f0ada)) (q (w 0xd9c0958c91053a 0x2a4021836d008a 0x372404b80071a6a 0x22ac4f384031d16) (w 0x8c41298d410256 0x1234021404586ce 0x8e46b4448d8152 0xaa40cb848d06a2))) (q (q (w 0xdb405483671c1e 0x18c2246c0430256 0xdb402186a50ada 0x6c22b6c0a90256) (w 0x10c2b685c110fa 0x2a41b3812b06da 0x6ac02289ec8257 0xd9c24681f70256)) (q (w 0x10e05480431c1e 0x18bc221895d0f79 0x30c439e40458472 0x4f417b878c8153) (w 0x27b413881a702da 0xdec7568043001a 0x19c400680f50dd2 0x8e431782370616)))) (q (q (q (w 0x2cec14a8045069a 0x3b6c0d589ed035e 0x12ac788412b8086 0x1fea246c64f179a) (w 0x29e43f0456d8aba 0x34e22b6c56d0aba 0x15b40bb816d00c2 0x211c26e848f0f26)) (q (w 0x15c42be85e7081e 0x208c25e841d091a 0x18bc2d282370462 0x2cec022834d0472) (w 0x10c76d81ab035e 0x1162df812b0d46 0x1fec40088bf0b19 0x155c25e87ee8257))) (q (q (w 0x6cc095827111aa 0x3b6c19a8b2f0592 0x201c4fb412b8356 0x113c2a28789187a) (w 0x15fc21a812b087e 0x18bc20e8045165e 0x27b41388239035e 0x1162d28edb0356)) (q (w 0x11602282390c55 0x2cec44b86db1405 0x6ac0d78045066e 0x1f82022c2391db6) (w 0x30ac2ae87fb1882 0x15f432784ab0f26 0x10c42386e90bce 0x12f420e82311db6)))))) (q (q (q (q (q (w 0x18bc2b2862b0d3a 0x224420412b8472 0x4ac24180a70ca6 0x1ec31785650826) (w 0x4ae11c862b0d3a 0x4aa1a6c55d0f29 0x8c4129825103a2 0x242c317412b808a)) (q (w 0x10fe3748096886b 0x10fa246c2c70cb1 0x123e0e886a30ce2 0x27a2246c48d0975) (w 0x152c351848d096a 0x123c437896d0afa 0x1a8c338886b086a 0x9440e88edb0256))) (q (q (w 0x114317823104a6 0xb74004412b8472 0x74409582931b6a 0x116022823104a2) (w 0x4ae61e88070f21 0x15142a488d50f8d 0x1e542908798886b 0x12362a285490f22)) (q (w 0x1e7a247c5ed0c5d 0x280a290c795138a 0x1bc4290879b1bda 0x1dd428b87910f2a) (w 0x19c432a456d8f2a 0xd822c6c57d08da 0x1634305465585b2 0x2c144cd81b11372)))) (q (q (q (w 0x1bc42ad879b083a 0x2b443c88517163a 0x5ec23e856d0f42 0x15143ca87750a92) (w 0x1e844e784bd0eb6 0x1d6c3ca817b0ada 0x15b623e85450a92 0x6c22c6c91717a5)) (q (w 0x85c20647bd97ba 0x15ec2398b070012 0x163464647c797fa 0x228c1cc8d628b1b) (w 0x12cc0048833042e 0x19e433b8a9108e6 0xe662bd8b07035e 0x32dc0d885b717bd))) (q (q (w 0x3cf44a78d268fdf 0x318c1058b9b18f2 0x1fbe2bd87ef0362 0x21bc3178d390bcd) (w 0xdea400c5ff0416 0x2e9c30388631b0a 0x2ccc1c9839d1a62 0x16dc45481c90c56)) (q (w 0x21061928c8c9067 0x18ba423c615142d 0x15b242ec5fd1cbe 0x94c0b9886b801a) (w 0x8d45f089171226 0x11f430a8b830472 0x193c24a8545152e 0xde42a48a1708da))))) (q (q (q (q (w 0x1e3417489d48c2b 0x1d6c3ca87a10f3e 0x21f65f5800d10df 0x228e0218545047e) (w 0xa4c4518e750f11 0x6c451a8b5b152e 0xde450b86150bfe 0x5bc0bc46158a92)) (q (w 0x2b443d048a382ee 0x228c45fc75b0f2a 0x244c18349338602 0x5dc45f494f97c2) (w 0x344a7893306d6 0x45425d49338b1a 0xbf45f080030742 0x30342c6800d1266))) (q (q (w 0x15241cb80e50c2a 0x2f341bb847d0a8a 0x12545ad8a35152e 0x1ee230ac46d0c9e) (w 0x20144108773121e 0x12ec00f81369267 0x84c37949b9821a 0x21ec16d82c0938b)) (q (w 0x3cfc74288210f72 0x21ee18582ed065a 0xc2c43d88d5173d 0x2425d89c501f2) (w 0x152400689b90742 0x21ee2a280e504e2 0x24cc185805b0d65 0x156c39a88349267)))) (q (q (q (w 0x5dc1b48d3c8e6b 0x24cc02d87950e6a 0xde42a48c0d10f6 0x125432d854516b6) (w 0x2a5c30a846d0c9e 0x2f341bb8a3501ca 0x1f74174869881cb 0x1bf428a87731516)) (q (w 0x95239acd3d0e6a 0xe84015c0250056 0x1cd4006810f0976 0x152407280430f2a) (w 0x2f341bc83770a8a 0x11b4327865b16b6 0x22072ca970c2a 0x2c1c71a81d3174e))) (q (q (w 0x1cd60728545001a 0x21ee12a80ad012d 0x63405b86311a19 0x4dc09a804102ee) (w 0x12ec43d81c90b2e 0x1cd4606800701ba 0xddc2a4800d160e 0x12542a28a35179a)) (w 0x2de072846d0c9e 0x54c0a7805302e9 0x29f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(6,15033811097),(7,222655064268806),(8,133605495595214),(10,9334921798841399476370),(11,9335074921779089465418),(21,13356097671),(23,1080987069898670224),(33,1581239),(34,9187573055920643956909),(36,7969817691493806317718),(37,3062420740409147867142),(40,918828892453724301),(45,16913268829),(51,76473561196237181991485611),(53,72543150100170132253171744),(67,517967839056322615),(69,139104933027954),(71,113809252556943),(76,113261375783055),(77,1058470169931014317),(79,72543150100213015690051672),(83,1008923428546789520),(84,5313225278919859888160),(86,7969682573058819367055),(87,114910240563337),(89,8265006121920630620221),(90,98416760938639),(91,73450582438301069437468825),(98,224859992965126),(99,72544183180914497052966990),(100,282284483509808785101831847968),(101,8965959891371196465286),(102,282268465021333457680875208744),(104,9298276038911934242894),(114,8966153571996381388980),(130,76171182126824894176755759),(136,7932924208295196278922),(148,73148682903179255057121453),(149,70730646913613292733333551),(150,1080987069696835665),(151,544759209186050273497125691537),(163,806232304498401416),(165,76171182126842490524270639),(167,66497856892333821424468114),(168,8707921672960839467182),(175,1094496219781619895),(176,124259109585010),(178,93463790100495),(188,105563586494497),(189,85772108308513),(190,85771571175457),(192,508960088569372701),(193,292764765258981393),(194,123155504037921),(195,83569393803297),(196,9335169527061367193779),(201,8855365002466603425834),(208,9187573055923462447249),(212,222104838832168),(218,1135035756072149085),(219,31131758528153741401669642),(221,126455515504777),(223,1139544308938367133),(225,10847144907794660253719),(242,35364179619045444489150503),(251,1135044011470151869),(257,94015425626191),(258,32038452888361113923944458),(274,15704121419),(275,9039746863817274048646),(276,59927343505434),(279,1116998272919207993),(288,73450914529229594131062918),(289,9298240000219310465056),(290,8855446067260433072175),(292,1080977169930641450),(302,41875144472763757057525538908229812372),(305,8670987641421523427466),(307,8670811983985437507616),(319,14352084835742194417670),(320,34456378341592113233592338),(321,508942495175229478),(323,118209782390931),(328,9298280512273448853643),(333,1134986277444886544),(337,9335174021309776732305),(338,69823804402924402805981206),(348,136905372475561),(356,136901748514982),(362,36573105438660073663946796),(363,9003105606937009897652),(366,842270998598623371),(373,1139544311153041589),(376,4612194984015327518779),(377,34760565358550211042435099),(381,517946396431958042),(383,8265006114225056186401),(394,9298240005718076661856),(396,133603213631638),(398,1135039062526771232),(401,1747465378990456861),(402,9298240006267967332491),(403,102816619348082),(413,1121529914053157089),(422,123151208546336),(423,436884901674221593),(441,220457719136328),(453,98531217830747915955060808),(454,601709892007956818701038461081),(455,132506923409553),(456,7674777890850203615367),(459,16309379303),(460,614092315158176105130213417135),(465,69520909405732027682111622),(470,9298239990317062094945),(472,130303873360038),(475,1049465170840576134),(476,905332936777318548),(477,8855446081008154804368),(481,8154379702874804502676),(492,1058470171138973835),(497,53331481591834),(498,51132592922694),(500,707145415577936006),(503,121509860958346),(510,1062978719843836079),(518,1058470168991449227),(520,1117025212632195239),(522,132506990534801),(527,53331616178208),(528,1837530776011939919),(535,1121528812863389868),(537,842272097640358027),(538,1135035763387744412),(540,554655172902083273448334229536),(542,133044866834483),(543,72845602992634242041725062),(547,8892253969423082332296),(550,72845750544066088493457553),(552,116011832115287),(555,1053944579131539622),(556,4464621031976145002543),(557,62871669666249897889898632),(560,73753440677124285508771919),(563,9298253514860242010160),(564,842273747646120104),(565,837732756368056358),(574,16309264599),(582,128657290379420),(583,16174940269),(598,14564352151),(603,16980517037),(617,1837521980254421017),(619,8523219982912391184416),(621,36271058496239748084465688),(624,1139543212648104124),(625,8301971668213186019464),(626,136904701575369),(634,9335142501614574313625),(656,1117015859064471577),(657,76473745668175471400419480),(659,1098993770350174322),(660,8633913996644156039340),(670,136904768757913),(671,138553499295900),(672,7969898756286629200020),(673,138553297805468),(682,537329149327595157081480634511),(694,133605092458648),(708,139101174235293),(710,1058470171071963311),(719,72846304045474638944657577),(725,3837386685927263756335),(727,9150666050928706699302),(728,127556637737062),(744,1116961434782851122),(745,4612167954169078308890),(751,71637525718743957326094478),(756,9335174031210683580598),(759,563013732679901244),(760,1080917243057602639),(762,37783101318056363772248104),(763,133605830926517),(764,968389929100058772),(770,1058458625931321514),(773,1121528812595183789),(775,73148867591322213893497014),(778,8966176089994518241460),(782,36574175444400737622622240),(790,15571026040),(795,8855364976075170611232),(810,292766964819165209),(811,72544183090852945235066894),(817,684613670324011040),(820,297140974715081595626671513649),(830,9335174029561348718773),(833,75263565325826098019377288),(838,8965964399368870273158),(840,117659959230487),(862,76473745663681218024767700),(864,8929260007974068936726),(867,213856219643910),(868,123155772473377),(869,216055242899462),(870,213308745809960),(871,1040445325121503367),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,1139547611231821993),(876,4464580493531110973495),(877,16175046873),(878,102816619585650),(879,3318049),(880,3350817),(881,33851841631294956146851856),(882,1837521980254511180),(883,9335174031210616479913),(884,132505379938449),(885,3187043),(886,1062962771421569105),(887,3186983),(888,508960090381475872),(889,103366643802282),(890,139104932790485),(892,544971292731129894),(893,213310893555784),(894,1135043453593067613),(895,9150512907648506642489),(896,9298244509318241542319),(897,195168951697480),(898,3187015),(899,218258695880776),(900,222656742391880),(901,1090000867430719627),(902,224306009833544),(903,1824024375511933004),(905,139104396075196),(906,601694173906050288695307788426),(907,1121523315976626345),(908,1121528812594897041),(910,1121531013698519208),(911,1085434036556013624),(913,131955220553809),(914,136904768463029),(915,16980123805),(916,75264561549111112553316374),(917,517972787932479526),(920,544988886527975456),(921,481941790816600143),(923,132506654998697),(924,76171477148607293730594848),(925,7896044216647773003834),(927,1080969473349263407),(928,72543150100227312495427638),(929,8966086009753754329254),(931,1080977169931051089),(935,4169428079254035374094),(936,7969952794534623781000),(938,9150233644881339097135),(939,134702188167317),(940,106113073422369),(946,563003285573992473),(952,1135035757279961163),(956,1008908581582118970),(957,136905506881749),(958,85765933981738),(959,9335137998013873062076),(960,1035913683047768091),(961,132506990649549),(962,1085491219483164841),(963,138548934877277),(977,508960089509019718),(978,1080959577744744497),(979,9150639005139001606187),(990,1139531664017686696),(991,534850550014494001255939178630),(993,8486339991271142645818),(994,1053968771004874832),(995,9003105611887832391855),(999,8929188007554702639126),(1002,70729761370807568561832000),(1015,614091710400100364491519549608),(1018,1135039063197024336),(1019,134702456807590),(1020,9335106467317446795437),(1024,1085496716638412973),(1027,8634112172063478898702),(1029,8929260077243368595478),(1030,9150620988537844391975),(1035,115461405974642),(1039,76473487368716945097982131),(1041,14832836817),(1042,648571678829961248),(1043,1035927981598785704),(1044,9150621011629736509529),(1045,9150666047626010296409),(1046,9187568552324171129057),(1047,129756197298257),(1048,136349643186265),(1049,73451135926201571194822825),(1050,74962256181087482048905248),(1051,119311441690777),(1052,544999334170386520),(1053,1080943081916432416),(1054,131951059804241),(1055,3099395317540793450536),(1056,76171182131347189663228079),(1057,1117024664621293736),(1058,9150666051479267770566),(1059,76171182131347189663367340),(1060,128656485195914),(1061,116562259992721),(1062,1058448728514674830),(1063,100617059221639),(1064,100617059246215),(1065,76473524293741835720483018),(1066,508942495779250208),(1067,1080949679992873053),(1068,129204092354606),(1069,824256596061913175),(1070,1085496717980844237),(1071,544988887064903712),(1072,36574175444396339576045600),(1073,1094477525801844870),(1074,76170591646365303897948316),(1075,562985691509096496),(1076,1094477526070435995),(1077,1094497869183172764),(1078,129758144094347),(1079,9298276029014987702337),(1080,139104596893867),(1081,76473450479738445022986409),(1082,136904768675993),(1083,1139547611231568050),(1084,1139543212648317130),(1086,623996741465653903975188381743),(1087,1044962120432017454),(1088,103914385932352),(1089,102814874558598),(1090,139103322218696),(1091,139101174341792),(1092,127005875364010),(1093,1040432131183337622),(1094,136345952133207),(1095,136354474958935),(1096,136905573982361),(1097,1121529912374952103),(1098,9150593972441799458873),(1099,139104933011672),(1100,12953542829),(1101,103366643826827),(1102,129205167055014),(1103,1062978718233223343),(1104,1139547611231699122),(1105,66498004475290311619412001),(1106,1139547611231748312),(1107,139104395993293),(1108,1085494517078286505),(1109,15101075609),(1110,103916131229862),(1111,1044962120432017583),(1112,1040432130981970062),(1113,1135009371148263485),(1114,562985690770702365),(1115,9335147007963584495797),(1116,544997684231585830),(1117,128650578813027),(1118,133056611278947),(1119,1135043460572839968),(1120,116560246309013),(1121,102816082436235),(1122,113812004266123),(1123,9334975834338937225364),(1124,1135035761441341487),(1125,1117025214578606248),(1126,100617059377294),(1127,102816619372691),(1128,16175014089),(1129,292766415130460189),(1130,138553498763357),(1131,129206173802669),(1132,1135039063399211180),(1133,481918149437284378),(1134,12953550881),(1135,292764765259038737),(1136,846779546229506194),(1137,8929070911221921120426),(1138,76171514208777561670738065),(1139,1135039612953886892),(1140,1049465169229766826),(1141,76171477306278366437277864),(1142,932325396946477190),(1143,15839395952),(1144,99517816004722),(1145,139103321989277),(1146,3099395317538511470598),(1147,1918659564040838266886),(1148,544999333096259609),(1149,138555109056627),(1150,54407565543407564495143048),(1151,50780788071051228687237254),(1152,133603146301565),(1153,1116998270905163831),(1154,9298028310144358908060),(1155,133602945179798),(1156,131957099831405),(1157,132505379938511),(1158,130300517253180),(1159,544999333096251417),(1160,3800470679781707800623),(1161,129207784136843),(1162,9335174024610325127337),(1163,129207784038539),(1164,544971292731113504),(1165,544997684231733304),(1166,76472675203001665288863776),(1167,1139544862318485724),(1168,105565331071033),(1169,1117027414004408500),(1170,76473487328187845711339570),(1171,846779546565230748),(1172,139104060407989),(1173,103915594293390),(1174,9335169527061367455956),(1175,1139544860908855477),(1176,517946946456313882),(1178,139104597278829),(1179,139102986403949),(1180,139102985756733),(1181,119310501879974),(1182,1085497268072161425),(1183,98410049232934),(1184,463901551636135983),(1185,128105386942614),(1186,1121515066753458342),(1187,1085481867526471736),(1188,1139544860908855483),(1189,110514274640038),(1190,4464621029226292117529),(1191,8670987641421590651050),(1192,563012083009683516),(1193,83568722632727),(1194,1085494518957596873),(1195,563012083009585200),(1196,7084252354570109820987),(1197,56826413324833400558870668),(1198,136904298930380),(1199,563012083009732687),(1200,544999332425170969),(1201,136904768684149),(1202,465519862336850895076083253388),(1203,17833685210871661313736710),(1204,1135043461982617789),(1205,76473745672679621185970321),(1206,132506252378321),(1207,73446708122085550532780070),(1208,1094477526070509718),(1209,1094477526070542490),(1210,869297544030929050),(1211,139104060383445),(1212,954875282531164297),(1213,977398780709625990),(1214,136905372655785),(1215,1121530462063894697),(1216,118209782145162),(1217,1135043461982658740),(1218,1094498968359362743),(1219,100617461899411),(1220,563016481593032760),(1221,1135043459431538720),(1222,63228093325338),(1223,3099408829990284967942),(1224,127007620407462),(1225,130304812941480),(1226,8855473044873370263623),(1227,1135037413930541228),(1228,1135039063196975183),(1229,136905372786896),(1230,117657945956491),(1231,123709622419609),(1232,16174940265),(1233,8892267458776856535065),(1234,73448995856160252103032966),(1235,1085495068109471917),(1236,134702725243050),(1237,4464621029226963206169),(1238,62871522074282909435568268),(1239,1139534414541709485),(1240,1099011914909311159),(1241,63228495978546),(1242,134704335896755),(1243,1121523314097250473),(1244,7969961829221400739975),(1245,139104395853997),(1246,10470252679),(1247,1080981022584717456),(1248,1085494518957400233),(1249,127005875183751),(1250,103366643802251),(1252,569517707998579937309006938246),(1253,9187577550176570228888),(1254,100616656593031),(1255,68725987016736),(1256,106115422724249),(1257,139101174210713),(1258,4612122903329330626585),(1259,1121526613839683676),(1260,8892371075658583056529),(1261,544983388365709337),(1262,1080977166776860704),(1263,114906549289064),(1264,436899747295928345),(1265,8633923006042299809964),(1266,123708011675801),(1269,623996742240588306150480822446),(1271,307045703955184262902547415072),(1272,8154402220872941338760),(1273,14161469587),(1274,136904701575337),(1276,1121529913046130869),(1277,8560329705974331457736),(1278,1040455772629491847),(1279,129207784546474),(1280,1121530463808970968),(1281,1139547611231781084),(1282,547217860042301974545221910664),(1283,1080992019110232231),(1284,134698563764284),(1285,1121529911972389045),(1286,12282150963),(1287,9298276039463033012434),(1288,954862089062776981),(1289,128100017651782),(1290,1099011912359174291),(1291,1062978719843991756),(1292,1139544312227045589),(1293,9298240006267967610955),(1294,16308322406),(1295,1139544861915750605),(1296,11745321099),(1297,15570960496),(1298,128101225758808),(1299,98416425255046),(1300,8855446079355061403737),(1301,1135030265225281568),(1302,292764215570333721),(1303,12282380423),(1304,1053905541636218930),(1305,864753254889021472),(1306,133605831123122),(1307,9335151511563212128460),(1308,66497229585940075653529739),(1309,1842040971433844776),(1310,1089975026156232870),(1311,9150666051479267770439),(1312,8302025739450220544153),(1313,26297235985448724523532298),(1314,106114483224733),(1315,299615645535660739432410349608),(1316,134706416558269),(1317,1099011914909532372),(1318,76171477315273469722001586),(1319,133602609111123),(1320,1049465722005545138),(1321,9187577554025263325362),(1322,1139540462862344379),(1323,9187573055923462873301),(1324,2089328373422758734175905889009681),(1325,58830046773327),(1326,68727194738717),(1327,129207783759947),(1328,1139544860908806301),(1329,9298240006267967611082),(1330,96218677207186),(1331,544999332492271641),(1332,26297235985448174767718406),(1333,134697892724818),(1334,9335137998015013961932),(1335,12953297041),(1336,106115422855328),(1337,563012083009781840),(1338,75264524642109967228846280),(1339,16711876725),(1341,1139543212648267957),(1342,544757697290793403921059741836),(1343,1062978719844114638),(1344,508960090381549647),(1345,139103053611165),(1346,9335169527061367455961),(1347,544999334170198057),(1348,1085494518957662409),(1350,1121523315976626377),(1351,139104396075209),(1352,76171477315286115515269330),(1353,396364601266618375),(1354,1094504467595583690),(1355,1139544311555875029),(1356,1139544311555645621),(1357,127005875314838),(1358,8302025739450220486801),(1359,76171182126832587268276284),(1360,117657945514073),(1361,9335147005214604402909),(1362,8929066404872709161106),(1363,1139543212648243401),(1364,846779546028187787),(1365,1058449279075721355),(1366,118207768879242),(1367,4612231016109069262889),(1368,562985691509030944),(1369,4612194960922563051549),(1370,463919145969926223),(1371,1116992767508578336),(1372,37783396483980339681173564),(1373,76171182131347189529133243),(1374,1139539910891774106),(1375,113812809572518),(1376,563012082808250445),(1377,132506654998729),(1378,9298122867041077305433),(1379,76473487400253687496032457),(1380,133603213631654),(1381,65289816489413132611166344),(1382,9334894773395344654475),(1383,16711065705),(1385,9187564043217656315936),(1386,626472924476808986263375126680),(1387,12953428125),(1388,1139544862318362829),(1389,623996742166783315452032155727),(1390,9335142475223409205418),(1391,1085496717980852429),(1392,7674624745370176069774),(1393,136903762043084),(1394,1121523315976511686),(1395,8560329705974532849870),(1396,136903761952921),(1397,136905372786904),(1398,136905372664009),(1399,9187564045425740357849),(1400,1139541013624946888),(1401,562985691509096480),(1402,1139539913106481325),(1403,1139547609687875765),(1404,601707170301409581416318328979),(1405,563016480385064992),(1406,73450582465323217091780786),(1407,103366643605651),(1408,16644243545),(1409,1139539913106366621),(1410,136905372663977),(1411,1040455773166362759),(1412,623997044361407791259610415304),(1413,1139547610023698601),(1414,9335174031211019157671),(1415,1121499123834757255),(1416,8855365002466603892783),(1417,1040434330542112918),(1418,1103514962096447634),(1419,75264192524144450668519590),(1420,105563586428961),(1421,517970587902730319),(1422,136905506881717),(1423,16980123821),(1424,139104597278893),(1425,1094478076094898330),(1427,1121529911972421813),(1428,6383294111765278867592),(1429,1116998272918454304),(1430,76473745663681218024734920),(1432,1135044011470160044),(1433,1135039612953878697),(1434,8670811988391068262553),(1435,119310837670039),(1438,132506923434157),(1439,134702725243034),(1440,76473708765686172778922184),(1441,563013732679901276),(1442,563016481593065532),(1444,842269349196734603),(1445,12953264273),(1446,1842034374364004401),(1447,15503646895),(1448,1761358),(1449,106115489833105),(1450,121510599155912),(1451,1139547611231699154),(1452,127006881923177),(1453,1121529913046393045),(1454,1139543212648243404),(1455,1117015867454570701),(1456,900812295659192457),(1457,9298276040561604960416),(1458,132506990731433),(1459,1094477525197996179),(1460,1099011913835520147),(1461,106115020071065),(1462,9150666051479267909830),(1463,9335169527061703000269),(1464,1121523315976560841),(1465,130306356682952),(1466,128103306305670),(1467,626472622208523650349258932396),(1468,130302598029450),(1469,63227824889878),(1470,63227824889926),(1471,544997684231667760),(1473,138554573168781),(1474,139104932790453),(1475,1139547609687883957),(1476,139104932995244),(1477,1139547611298881761),(1479,1139544312226742453),(1480,8892375600151817486536),(1481,134156727894237),(1482,76171514204262965718818976),(1483,1135044011537260713),(1484,8301958157414907936913),(1485,1058470169796796589),(1486,9003105611335123452051),(1488,111611974123661),(1489,8965964399368870363290),(1490,128100688592944),(1491,11745411211),(1492,116009685147786),(1493,76171477315285562806427817),(1494,1116992773347090489),(1495,1058448728716075162),(1496,563012083009724476),(1497,563009333223710749),(1498,11745214507),(1499,1040455772025577647),(1500,2535600817008984088945030200721448),(1501,544988885588344857),(1502,103916399558813),(1503,563016478237302816),(1504,563000535318700064),(1505,1747432393037717551),(1506,123709890822301),(1507,292766414929133593),(1508,139104395829393),(1509,1819489987075645487),(1510,133605831155925),(1511,127005338247303),(1512,16980123835),(1513,129205167054990),(1514,1094503917571219669),(1515,554655171795265149568866713736),(1516,1049465722005479566),(1517,119311374639250),(1518,139102986346675),(1520,1058470171071824010),(1521,1094478076094660755),(1522,76472675500278829288685715),(1523,8117414157133615882380),(1524,8597119575042276073612),(1525,1008911881928704047),(1526,136905574211810),(1527,1121529913046163637),(1528,1008911881324994593),(1529,127005338452137),(1530,1080969467712102432),(1531,544755278406032920444406988938),(1532,563008781253206045),(1533,96218677100583),(1534,1099011915513651410),(1535,4612231017210057261081),(1536,138551149625436),(1537,124258908258418),(1538,3288653839),(1539,824257699600760999),(1540,1117025214578606253),(1541,824241198402494478),(1542,8966135548799832473746),(1543,127005875363990),(1544,1085495065290580110),(1545,8523413684433464967302),(1546,292766414593564689),(1547,69823804979450584575099014),(1548,9335174016363987919017),(1549,9335174031210079502548),(1550,139104395567261),(1551,522480784532529207),(1552,129206173147179),(1553,1062978717293699211),(1554,517946396499173414),(1555,436892599530430478),(1556,123158188490785),(1557,123158188392481),(1558,1837517582073692185),(1559,8523413693231168536719),(1560,4611978784841914384401),(1561,136349643120727),(1563,126457662332999),(1564,1121528814205788361),(1565,79170139185167),(1566,113259361722383),(1567,105560699969583),(1568,463918595744325646),(1570,113811198910599),(1571,16912228445),(1572,127007485976711),(1573,127008761045127),(1574,1080987062045892640),(1575,76170591704876360428765198),(1576,594282856345812290808807276591),(1577,1058448729051619497),(1578,105563586043937),(1579,562985691509047338),(1580,103366643802285),(1581,842273747645841542),(1582,846779546363879592),(1583,8966085996559346221191),(1584,9335169527061300076717),(1586,134155586650226),(1587,102816283992218),(1588,13061362219977393619018),(1589,8523413693231168536710),(1590,8486466157489234174016),(1591,15503646766),(1592,1117024664621465805),(1593,121510397894802),(1594,1139547061341700269),(1595,1139539913509134509),(1596,1139539913509036205),(1597,139104396075240),(1598,37783396502000237560561704),(1599,58829241442374),(1600,58829241442318),(1601,968374537145409671),(1602,76473745663676820716421307),(1603,51989713904173907562283144),(1604,106115422920864),(1605,9335151511563211866284),(1607,1058470170803527855),(1609,1843286),(1610,1843278),(1611,123709286932626),(1612,1761376),(1613,136353803935833),(1614,1085459878837821574),(1615,96218610016391),(1616,842272098110029969),(1617,788210208870621318),(1618,96217066512527),(1619,123709286916241),(1620,11745288327),(1621,130304208887976),(1622,1121524965713928361),(1623,12282355878),(1624,1139540462124204220),(1625,9298167937122211668057),(1626,130304678682797),(1627,1085496717980590253),(1628,1035941169899167766),(1629,554662426678361923099152220296),(1630,76171514204273412018700455),(1631,132506655137993),(1632,136905372827879),(1633,105557143257120),(1634,292766414526455825),(1635,869293695404605597),(1636,1049465722005479594),(1637,4543794599349140874029354768793736),(1638,53331683188765),(1639,8966176069101917806726),(1640,1139544862318485692),(1641,9003105586046356045980),(1642,1139544860908806312),(1645,134155586912370),(1646,121502545149984),(1647,517972787932618802),(1648,1139544860908757149),(1649,1121515618388508818),(1650,842273747377684630),(1651,1094503917571219657),(1652,544999332425162777),(1653,7969961806681882173575),(1654,1121523315976298665),(1656,626464157735231702525732356240),(1657,1085491219280551951),(1658,15772475506),(1659,1089973376687399081),(1660,127005338443918),(1661,128104850071694),(1662,1135044011470176425),(1663,508966136890007569),(1664,463919145969901590),(1665,8634098642579275219111),(1666,106115422748829),(1667,123154966519841),(1668,7674696810111240904840),(1669,1103511113872875695),(1670,1080987069696933920),(1671,1139539913106628796),(1672,1121531011081502901),(1673,900812294585450633),(1674,7969808679346547925128),(1675,1139545409590984885),(1676,139104395559032),(1677,74961998034765641493454996),(1678,1008925627905581208),(1679,1117024664419205208),(1680,292766414593589277),(1682,96218609991815),(1683,9298276039463032750258),(1684,563013731270271005),(1685,517972787999858726),(1686,128106460790951),(1687,129204361502859),(1688,1067481767030939814),(1689,12953387165),(1694,105563317608481),(1695,9150670557824788324519),(1696,12282093703),(1697,15101206721),(1699,9187577558970112794774),(1700,783685715971620923),(1701,9150666051479267508390),(1703,869283246352506959),(1704,864753254016565286),(1706,932356183070220359),(1707,37782031258274703375573032),(1709,1121523862846480534),(1710,8855121769048761032736),(1711,16376463480),(1713,9298240006267967209642),(1715,58830449401898),(1716,132506990682273),(1717,9298276030114096889970),(1718,129205234262191),(1719,85772310077578),(1720,1094477526070583465),(1722,9335146978823103701131),(1723,7674777876003038527624),(1724,12953542813),(1725,133604757184693),(1726,5792966772361025167496),(1727,118209782366361),(1728,1085496718383669419),(1729,1139543211641249949),(1730,1139544310817661106),(1731,9298244509314214863015),(1732,15100436563),(1733,56825306493165181198278796),(1734,1139541010403442861),(1735,8929151952371149840465),(1736,1116998273389215776),(1737,136905574064289),(1738,544999334170386488),(1739,102816485367922),(1740,133605830647955),(1741,123158188458017),(1743,810742501195522185),(1744,1581089),(1745,134154512908402),(1746,1540160),(1747,824254949345083530),(1748,1121515062860415036),(1749,6899906535768945041562),(1750,96218677125259),(1751,12953297049),(1752,1094478076094898346),(1753,846779546565165170),(1754,102816619511955),(1755,133603213631623),(1756,76471457997153916479946886),(1757,842273747176317063),(1758,128656685629522),(1759,136905574195431),(1761,102816082665638),(1762,96217402065034),(1763,544998782669103126),(1765,8634121186418619629703),(1767,16711819465),(1768,7084391982655930638369),(1772,1094501715594895529),(1773,824254950485934218),(1774,842270998598598802),(1776,63227757674522),(1778,118209782145048),(1779,7084369463005371957271),(1780,6936818045460759527558),(1781,12282355847),(1783,127005875388591),(1784,69823804974949733793865862),(1786,8965919329282165276698),(1788,16309346410),(1789,1116946040076558368),(1791,63227757641750),(1792,37222846517228019213326997614924824720),(1793,15503081578),(1794,128656685629466),(1795,1139513522210095258),(1796,8965964399369407144070),(1797,100617059377302),(1798,846779546028318867),(1799,139104932995265),(1800,139104933011688),(1802,563013731605815355),(1803,10469466139),(1804,133599051866141),(1805,132506722099345),(1806,806210858115325990),(1807,508942496047685664),(1808,96217670500486),(1809,113811735830663),(1810,1094498968694833299),(1811,134702725259445),(1812,9186996510498763456534),(1813,1099011913835569335),(1814,1067480117562171565),(1816,8965959891371196465297),(1817,117661972979895),(1818,1094498968694874259),(1819,837770148085809267),(1820,222109000056931),(1821,15053088161831360036940),(1822,846779546430816403),(1823,6899870506965013037088),(1824,37783396483989134968823856),(1825,37783396483986936012668976),(1826,468430992672481327),(1827,8670816494188309397638),(1828,11409670190),(1829,113811198918795),(1832,136905574064281),(1833,9187573052624927580329),(1834,132506990682257),(1835,79172421034033),(1836,954875281457422473),(1837,508963937799643153),(1838,1094498968627724434),(1839,1062978719844016334),(1840,9187573055923462873297),(1841,70730683680983610035609766),(1842,132506722050247),(1843,4612194984015327404061),(1844,1139543212648358057),(1846,105556874756128),(1847,8892384600202501546150),(1848,534854781217969166509856063622),(1849,279803768429039432424491483185),(1850,12282355881),(1851,8560329705974331482318),(1852,136904768585881),(1853,1121528812057993369),(1855,1139547611231649980),(1856,299615645535516606649866469382),(1857,83567246057489),(1858,68727262158908),(1859,481918149437308975),(1860,6899861494274374975636),(1861,15101075601),(1862,139104396075216),(1863,1062978718233125037),(1864,139104396083388),(1865,100615582834826),(1866,73753441109525380510212277),(1867,91816201084998),(1868,132506654941329),(1869,9150449851752339955744),(1870,927833342123311151),(1871,4612194960923368480800),(1873,486447588930183215),(1874,1058470171071561771),(1875,9298023757610289201184),(1876,1058467422225785007),(1877,40047740028864757748363037688393490604),(1878,16175046861),(1879,8965919329280017539098),(1880,63779392643122),(1881,138544975380512),(1882,1035894442332799046),(1883,136905506840755),(1884,463901001343385614),(1885,139104932790386),(1886,129204361732238),(1887,130304678666394),(1888,75264229273503114548084790),(1889,136905372598441),(1890,936862535503691847),(1891,134702188298408),(1892,127558851780647),(1894,133047081689114),(1895,105561505374267),(1897,117661570179225),(1898,1008912429873307681),(1899,8855301925677031571494),(1900,65289927079803932852248712),(1902,59380809195562),(1903,15033966779),(1904,508942496047759407),(1905,12483518599),(1906,76171182131347189864710316),(1908,85765933981746),(1909,102816082665614),(1911,72845418363038630533013646),(1912,9297978721614015414304),(1913,846779546565230738),(1915,1089999766509248538),(1916,8855446074956477857824),(1918,131945757810735),(1919,1080899648723738656),(1920,7674633752569162375303),(1922,557138607807800470738551603345),(1923,508960090113040416),(1924,1116978476005122080),(1925,65287897906425678936473735),(1926,995394484165582994),(1927,58829375660058),(1929,100617260572810),(1930,1094498968627798197),(1931,7896026202246511779890),(1932,1139547611231518873),(1933,534850549461091679044518412422),(1934,132506722140305),(1936,1139543211641364653),(1937,9150404794861318774800),(1938,74960116079503923604742176),(1939,544971293066715168),(1940,1080899648455303200),(1941,8486524694388450672815),(1942,9334899242354919276576),(1943,563009333223759931),(1944,132505111437481),(1945,1035876298645954582),(1946,1135035763991887954),(1947,139101979648157),(1948,1080977166776893472),(1949,563016481593196636),(1950,8966176092742692978826),(1952,9150593970242776203321),(1953,1094492919233421465),(1954,6936818038314068230282),(1955,1085481323140030609),(1956,8966135550998654369945),(1957,76473487305652255388516522),(1958,9335110960471780843693),(1959,7674714813513627435144),(1960,9187564043226314358990),(1964,1089999768120098866),(1965,15033630753),(1966,133048692392023),(1967,133055269208162),(1969,1080943082386087984),(1970,8855301925680857079855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088121 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fa12ec25d02dd 0x34f454b854516b6 0x29bc0c240b7816e 0x2ccc41a817b0e6b) (w 0x6c456b856c90f7 0x2d6c2a4805b10f6 0x2a5c07286150a8a 0x30041b5487b816e)) (q (w 0x18ac31b49338332 0x95412985971956 0x3449986c9012e 0x63c52246378356) (w 0x63c46a8636831f 0x6c410f8bf2831f 0x12ec43d800d031e 0x3034002800701ba))) (q (q (w 0x15142a480b70086 0x196c51a8a97179a 0x39430a846d0c9e 0x381205bc5450f2a) (w 0xc2c0c7c307027a 0x218c10985151d0a 0x196c58385490f42 0x39430a846d0c9e)) (q (w 0x326454b8a35016e 0x34f4682817a8c6f 0x9c25d487b82ee 0x762499c39d0b46) (w 0x10cc2b649c79666 0x271c2ce85b713cf 0x21ec4998863106a 0x326431b800d00b6)))) (q (q (q (w 0x185407280b70526 0x2f3454b8a3516b6 0x2de2a2854908da 0x168c60981c913cd) (w 0x2dc50788630966 0x72406540e58526 0x181c5b281b08197 0x163460b446d9e42)) (q (w 0x2dc2a4824106f6 0x2db425d42418526 0x28dc1bd864b0726 0x299c3c5439388fa) (w 0x18de3cf861589b2 0x1d8c3b683cf0f45 0xce434647638ed6 0x18de31b87628f47))) (q (q (w 0xdf4259864f0cb6 0x15241c98375108a 0x1d8e14b8293022a 0x1d8c544846d06f5) (w 0x39405b847d0482 0x193c34e84ba81cb 0x1c5c4f388628483 0x10466540e581ca)) (q (w 0x1d5c0208cba88db 0x3444c84331692 0xa5c32780090362 0x39438b84eb151a) (w 0x230423647638a8a 0x218c44c84331692 0x13ac0d88763096a 0x3405b8717151a))))) (q (q (q (q (w 0x3162236c54501ca 0x6942fc8a0f066e 0x10cc5a488991182 0x6c42a2800d016e) (w 0x32c23680e510c6 0x1e542a280e5001a 0xcd40b940cb8a8a 0x39fc02d40e580da)) (q (w 0x48408e879f0ab2 0x11b615f82c505be 0x1d6c2b6878b066a 0x6cc0e781b10f2a) (w 0x2c1c1ce800d0b46 0x151413882930196 0x3c3c6fc40cb88fa 0x145428447638f22))) (q (q (w 0x363436248358fda 0x4f43b14933866e 0x19642a4845d18ce 0x166c2d181ed0362) (w 0x32e06586590966 0x1e343d08ab10f1d 0x16941d68df88ec7 0x12cc2cd85b31142)) (q (w 0x15143ca85490cb2 0x144c28882d4875b 0x1e2c3cf8dbd0d2e 0x10e216ac5a5074e) (w 0x6942ad85f9045e 0xd0420e86e91852 0x3dc362830b1376 0xdec4228f370c1a)))) (q (q (q (w 0x6c43ca822105aa 0x12cc2d1859b03da 0xb342a4854508ba 0x54436242d5896a) (w 0x349c16a87ef0c06 0x168c0f681b1075a 0x11cc259865b0b36 0x11f42a486590ca2)) (q (w 0x1e2216ac0cb016e 0xeb6021854510fa 0xeb221cc54510d5 0x74c4da84ab0d46) (w 0x12cc23982990b46 0x6c459080cb05aa 0x26d414c85a3039a 0x32c23e84730966))) (q (q (w 0xb1c1c943ad85aa 0x182430686031a96 0x222421c47ef8356 0x1fbc36283470462) (w 0xb3a3f7c47d0cde 0x1a9243ec5a30972 0x166a2cbc4af0b2e 0xb1c2cb82418482)) (q (w 0x73443e48a190fa 0x228434487ef0362 0xeb432782d5016e 0x18de31b87948fdf) (w 0x16dc0f78137072e 0x1674337865b0362 0x352a43ec5a306fa 0x19bc43e81ab096e)))))) (q (q (q (q (q (w 0x15142a485a3095e 0x1fbc60680dd01ae 0xeb432782d50196 0x26ec21f892a90fb) (w 0x1b145b281b103b2 0x10fe544837b0c0e 0x86c1be8f3d0c6d 0x7b40e4859b001a)) (q (w 0x30a468646378356 0x183436283411143 0x76463c8393118e 0x21f421f86370362) (w 0x11f42a285490cde 0x14327865b016e 0x37406b8d99000e 0x32c1d687ef181a))) (q (q (w 0x5cc2b641d985aa 0x15b221fc2330727 0x2b420080b102da 0xec412a809700e2) (w 0x1c62a483df08fa 0x1e244648ad70295 0xe5c2a2854900e2 0x12bc2cb859d0b66)) (q (w 0x2a340d8837b0482 0x3740ec8a0f0e2e 0x140038d9901ae 0xb541d687ef181a) (w 0x34f2038c0b70196 0x3ce2058c17706da 0x15242a287951eb6 0x1bc5c18a168197)))) (q (q (q (w 0x32e02d80ca83b3 0x3132120c545001a 0xb562a28b5100b6 0xeb60d8820b104d) (w 0x3da065c5450195 0xc721efc7571c4a 0x32c556813902ee 0x7bc5d385490a8a)) (q (w 0x1a7412083ad03da 0x178a065cbed00e2 0x1e52120c3ff07e6 0x21d425e8f5b13ba) (w 0x32c2a485450d4a 0x1e5443d88be8197 0xb5c420831d801a 0x2dc2a480cb0d12))) (q (q (w 0x2c3c0d840cb8a8a 0x2f8400489eb041e 0xc9619282931362 0xd2c12089130725) (w 0x10c23e88470436 0xc942a2800d01ea 0x2dc03880cb1c6a 0x54c1c942418a92)) (q (w 0x90411882110466 0x151400680f508fa 0x1c40658e35064a 0xe4a108c549016e) (w 0x179448980570472 0x8446b18be10bd6 0x11f42a4800d01ea 0x32c71a8545016e))))) (q (q (q (q (w 0x90648981528423 0x5ca04dc09b0695 0x15b412e81a703b2 0x2dc23e854501ea) (w 0x210404d8e350482 0x32c02182110a92 0x7662068be08137 0x382c0d883258416)) (q (w 0x32c108809b021e 0x2b8c352409b8a92 0x17fc0d885c10197 0x152404d885d142e) (w 0x11cc14b86588423 0x113443d8738881b 0x283c1ca84ab0f2a 0x1034004821106f6))) (q (q (w 0x6c405b8be10436 0x152442e8a170bfe 0x84604d8545001a 0x11341a58e010ad9) (w 0x1a2425584b30572 0x6c423e82d7181a 0x21741bd8a170bfe 0x1c07a85490136)) (q (w 0x8642a2800d016e 0xd2c1c9421b8422 0x86402a821b0086 0x1c07a891308fa) (w 0x2dc1088545001a 0x152442e8a170bfe 0x61445f421b8136 0x9742b643938a8a)))) (q (q (q (w 0xae475b81a70612 0x12ac259844d0726 0x1c07a891308fa 0x2dc1bd8545001a) (w 0x217450b85ff0362 0x84410d809b0a92 0x8440658a0e8423 0x6c405b837b0b86)) (q (w 0x26c42e8a170bfe 0x234435242118a92 0xb5c1bd86890b86 0x6c4108858d016e) (w 0x26c42e8a170bfe 0x6c41088e750a92 0x152442e8a170bfe 0x250c473409b8136))) (q (q (w 0x6ac67e8a0f096a 0x86e0a587888423 0x15142a48ac90a52 0x26c10881ab0086) (w 0x53c4514393816e 0x15240a5439582ee 0x10c2cbc5450f12 0x2dc04d8211038a)) (q (w 0x16763a189848423 0x10d2108c2110725 0x11f42a281a704ba 0x1640a943938086) (w 0x95c38c821a8c6f 0x54c02f8637034e 0x86e021817302ea 0x1cc0d3815317ed))))))) (q (q (q (q (q (q (w 0x1e22034c06d00d2 0x1141188251048a 0x1524034821b0616 0x10c04d847d0a8a) (w 0x6c471a80f50b3a 0x2dc25a8a0f0422 0x43c2b682cf021e 0x12d432c4045859e)) (q (w 0x192c4e4421b858e 0x35fc2758875078a 0x2dc2a486890d06 0x340e8821b00e2) (w 0x36b2122c0450a8a 0x12ac09a81a5134a 0x914328864f0012 0x3dc2b6800d03a2))) (q (q (w 0x38d402180b70a8a 0x916022821b0422 0x1524327845d1e69 0x12ea12bc5450136) (w 0x13ac43a864b076e 0x74412b86891afe 0x2dc2a28549001a 0x95e022821b00e2)) (q (w 0x5d412e86371255 0x5cc10481528b3b 0x328c034892b04a6 0x1a40e8859d034e) (w 0x1c640a5459d8086 0x1e240ee8ee30726 0x11f42a481b10b3a 0x10c2a2809b00e2)))) (q (q (q (w 0x3d412280450422 0xe4e71a80b704ae 0x5cc11c88cb0295 0x16743c481dd1dc6) (w 0xe4c0d8804300d2 0x1524122825701ea 0x1c405b847d0a8a 0x1141088e350136)) (q (w 0x116022821b0632 0x1d1c034c05b0ab5 0xbfc05e87950423 0x24ac1b388270466) (w 0x1a9450383bd0a8a 0x1a240028c0d0956 0x8c2a48eeb05ae 0x6ac0ed81df003a))) (q (q (w 0x91605b8071008a 0x107412bc0690f29 0x91438c860b1856 0x3bac16b868906ce) (w 0x76c0ef80231256 0x11403880b70a8a 0x151412b41db8356 0xe4e6cc8636848b)) (q (w 0xd9a21ac09b0869 0x2b5c21a459d8462 0x1400380968d07 0x1c5e12e80f50d3b) (w 0x11cc0b980d70cb1 0x2341288ca30462 0x1ce61c9847d00da 0x91420e8e6f0259))))) (q (q (q (q (w 0x152412a87391856 0x10d40ed809b0a8a 0x35c71241db8d06 0x1bb4122473981ea) (w 0x9746cc814f0472 0x152461581a70f2a 0x1ce4341843508fa 0x2dc2a281db001a)) (q (w 0x91421388348ddb 0x2ec0bb87950f36 0x1a945ba85c9077a 0xe4c606845d0956) (w 0x152409e8ee31b32 0x76c00681ab00e2 0xb5c34487190a8a 0x1bb40368045016e))) (q (q (w 0x109c1224743886a 0xc2c3ca879b00d6 0x1d0c12e817302ee 0x1ce4376871900da) (w 0x1a0c0ed800d0f12 0x152416b8689086a 0x11405b847d0a8a 0x69c07281a280d7)) (q (w 0x25d4195843e81cb 0x1ac23e854501ca 0x15b2072c0b70e72 0x1ce403580e51d12) (w 0x16c70240e5816e 0x1524072813d0347 0x209a072c09b0a8a 0x39400681a7840e)))) (q (q (q (w 0x1c42a281ab00d6 0xc5476e406b808a 0x313a072c7e10ffa 0x76e3f6881d0ee2) (w 0x1d1c3c88c810f31 0x94403d81f301ca 0x3404d854904aa 0x5fc52c40e58a8a)) (q (w 0x1cf41e78a5b019e 0x1e5c02d80690346 0x3b0c56d417f8f32 0x107421481b10536) (w 0x9163c8879902fe 0x3d0452d86a90d2d 0x200c76e82fd08ba 0x16940f98d27141e))) (q (q (w 0x1ff4473825119fa 0x9143f081b1100a 0x1c405b854901ca 0xbb403580450136) (w 0x32072c545001a 0x103407285451942 0x102c1c4800081cb 0x7fc6de8155019e)) (q (w 0x16c2b681a3079e 0x152475c87910f32 0x55402540cf8a8a 0x68c04280831b7a) (w 0x15243c8805b0ada 0x1e2c3cb80cf0a8a 0x10341768ca10f12 0x1c404d804501ca)))))) (q (q (q (q (q (w 0x61412282108097 0x2dc2a285490096 0xbb4035809b00e2 0x12e2a2879501ca) (w 0x1bc45a588931055 0x15643a384bd153e 0xc2c0f688e70ab6 0xd9c19688d506ce)) (q (w 0xb6c16c84da8107 0x31fc28880c90702 0x1f747838427083e 0x14543f6880f0f72) (w 0x11fc6ab40c9836a 0x2a7c3e6842d0862 0x156c2ac87ed018e 0x20c3cd80c90de2))) (q (q (w 0x18d40f081ed11ce 0x20e0d881b305da 0x2fc2064cd870361 0x1c8c0bf8ca106da) (w 0x3240bb82ed0f22 0x10340258c990106 0x1c42a285490932 0x12e03580450136)) (q (w 0x6c40f688751eb5 0x33ac65140838a8a 0xe427582551db2 0x3d6c6158c29001a) (w 0x20c0bb854506da 0x145437880c68107 0x6c4041879b0f42 0xd9c3e840838a92)))) (q (q (q (w 0x1ffc2f7830b0626 0x20c40287fd0f82 0x33f40d840838a8a 0xb5c32d86890106) (w 0x26c022806b0096 0x4c3634045816e 0x153c37d8c7f080e 0x248434b8699075e)) (q (w 0x1e2c487875b13a6 0x385c0a181451a32 0x1e341e785130a22 0x4e1e78a5b0a1a) (w 0x94c4748f1d0d39 0x3a1c49c8ea28097 0x1ea448787c880d7 0x343c4806b0ebe))) (q (q (w 0x9c4003821f0096 0x4c22e8659181a 0x11f42a287990f22 0x2dc2a287950a92) (w 0x1c402282d70cde 0x1c416b866f18ea 0x280c4654013808a 0x1c423e81ab0c12)) (q (w 0x198c3cf404b808a 0x3437481850f2a 0x1d52035c62f083a 0x10743ca83630cc6) (w 0x170c2268631030a 0xdec0d884ab0966 0x3418586b90c9e 0x181c021878917d6))))) (q (q (q (q (w 0x2dc025852900d6 0x3cc2041c0450a8a 0x123204dc37b0dd2 0x34021847d1c02) (w 0x20c0d8809b0a8a 0x3439c806b0c0e 0x151402280b70a52 0x6c2009c0130096)) (q (w 0x4c3378b2d12fe 0x11405b847d0096 0x12ac35e80828027 0x196c32782d70d86) (w 0x11405b847d0026 0xd7c17487668027 0x387c1308d3d0f3e 0x206c5dd876c8097))) (q (q (w 0x10c5f5804b0ffe 0x1ae29487888097 0x382a025c1ab0096 0x20e2a2800d021e) (w 0x1e443cc8ea30f19 0x1b142f6806b0137 0x11423e804b0616 0x6ac2a280130a92)) (q (w 0x12ac60c404b8106 0x1140258b5700d7 0x39fc4c98a028097 0x15241a388a0818f) (w 0x3202064c0430a8a 0x1e443ca87990e46 0x5dc0b88c28819f 0x33e03d80ce81cb)))) (q (q (q (w 0x1ce477181730919 0x1514129800d03ba 0x8ec6558071016e 0x6c400980c90d8a) (w 0x5fe022804b08fa 0x15242a28013019d 0x7740bf82ce83bb 0x34c404d878882ff)) (q (w 0x1b142f6817f0436 0x11f402581b10192 0x12e0098549008a 0x206a04dc9210f3d) (w 0x3263da87d705b6 0x1e6c3cb8d950f3d 0x196c0eec09b02ff 0x12c16b866f00e2))) (q (q (w 0x3432025c013008a 0xd9c1a1836d02ee 0x4c02585490a8a 0x7cc3be4013808a) (w 0xd9c18586b90bca 0x1e34022801305ae 0x1c40ee80450e4e 0x29b2025c2d70cb6)) (q (w 0x20a478341dd90ba 0x26aa0ffc7e31012 0x1e3c3ad821185d2 0x1e5469e81ff0f36) (w 0x6c4041879f0086 0x15240ee8a170c06 0x44c70541ff8a8a 0x8c41eb81b10012)))))))) (q (q (q (q (q (q (q (w 0x180436285e302a2 0x12c71a81ff13fe 0x4c0ee807108fa 0x31a025c549008a) (w 0x12c5ab85e900d6 0x4e022847d0026 0x19bc5ab84ab0d45 0xe40d2404b808a)) (q (w 0x3dc2b68137026a 0x151436189490672 0x103402280b708fa 0x692035c4b50026) (w 0xd40168133011a 0x37741098009038e 0x4c20680b707be 0x1ac32584b3096a))) (q (q (w 0x1e62063c545001a 0x7cc3c881139dba 0xce436283030bda 0x1634022847d018e) (w 0x15240098545001a 0x52063c06b0c96 0x103402280c713a2 0x56035864b0026)) (q (w 0x1f6c3b089ab0fad 0x3802035c7d10fa6 0x6ac303837b089a 0x1e6c26c8f06818f) (w 0x1e443ca879f0eb6 0x54443d879482a3 0xd9c19c86c5018e 0x5439c856d0672)))) (q (q (q (w 0x11405b847d0a8a 0x12cc02580130a92 0x1ba41d98452802b 0x7fe31586310c0e) (w 0xdd43088219129d 0x3210dc0030742 0x218c0094245974e 0x2240d2425d8cb2)) (q (w 0xce419782531596 0x84c12289c503d6 0x1514006810d04ba 0x4c00a8045016e) (w 0xa6e19c856c848b 0x35bc0638c710c21 0x31e0d5821d060e 0x8764518f2900d5))) (q (q (w 0x31c0ee894f0602 0x8bc3c4829b0d8a 0x15145e8825503e2 0x19642a4804508fa) (w 0x1ce425c80710096 0x840138003016e 0x261412281150036 0x86009840d002a)) (q (w 0x86c43180251a49 0x7fa063c6c50356 0x456303837b0b86 0x151414d86c5018e) (w 0x19642a4804508fa 0x8425d80710026 0x1d72063c0b7002a 0x1eda0ffc7691282))))) (q (q (q (q (w 0x6f4236424591f2 0x8bc0ff82450f2e 0xa6c1b381ff8f2a 0x11f42a280c70f12) (w 0x196c32c8271008a 0x12c00989850c9e 0x218a063c01500e2 0x1b1408a821b0056)) (q (w 0x3403881ab08fa 0x8425d8545018e 0x11400980150cb2 0xe82015c0b70a92) (w 0xce41ef83b91372 0x8425d80c70056 0x1c405b80150c9e 0x560098549008a))) (q (q (w 0x94c0f5808917ad 0x71c12e402184a2 0xcbc25882510042 0xbf405b833907be) (w 0x5425586590c9e 0x342a280450026 0x1142a283390ada 0x27140a640218026)) (q (w 0x31e255825c8057 0x71c016808d17ad 0x12c42a280c7006a 0x2dc32783df095e) (w 0x12ac01583070426 0x4c010840d002a 0x20dc30380ce8057 0x31c01a81c7005a)))) (q (q (q (w 0x15141b3802b1552 0x1b1400a84af0962 0x163423e80450042 0x1842015c5490026) (w 0xac280837511a2 0x2dc2a285490b1a 0x540d5804b0026 0x11f402280210d8a)) (q (w 0x34117821c8057 0x253c18083670f12 0x6ac2a488d10c22 0x1b140388013130a) (w 0x196423e80450042 0x14041ba87390956 0x12c05b802b001a 0x6c200ac0150a8a))) (q (q (w 0x196c0ff40219266 0xcdc3c488990d86 0x8413882930362 0xa4c4134021801a) (w 0x840d88933040e 0x114009804b002a 0x4e23e854500e2 0x6c42a28c590639)) (q (w 0x11f4009864919aa 0xf3c02d850a802b 0xfb459e85c88043 0x1a8457184e70c0a) (w 0x540d8857b0d46 0x37e200ac0130c92 0x15242a287910042 0xc1c09e80150afa)))))) (q (q (q (q (q (w 0x11f4009864919aa 0x1e446b38df8802b 0x83c2be85490043 0x6c42b8801503e6) (w 0x2d2477c40158026 0x24ac12880230012 0xa5c2a4856d001a 0x192466a88d505fa)) (q (w 0xcac19a8c2908fa 0x4c2a281b1002a 0x18ac664886a8057 0x8e417e857d0056) (w 0x4c0d88015066a 0xeb4435402b8a8a 0x5419a802b0af6 0x4c0d885450526))) (q (q (w 0x12ec275856c802b 0x194c1d086890057 0x35bc239837506f2 0x26f4030800907b6) (w 0x15ec181833511ae 0x11f44998549041e 0x4c0d8801518ce 0x9442cc802a805b)) (q (w 0xb740048d6f08e6 0xb42be8439040e 0x6c400a8c67137a 0x269c352402b8026) (w 0x16cc4cd81a1014e 0xc0c1038596808b 0x1524022802b066a 0x6c400a89330a8a)))) (q (q (q (w 0x4c016857d08fa 0x3baa015c1b11132 0x34f4615800d011a 0x319c0bb8a711ba2) (w 0x194c4c184ba808b 0x35bc12884730b32 0xb741818335029a 0x11f44998013040e)) (q (w 0x3445f404b98ce 0x1514022802b0096 0x11f40d880151266 0x1e54009802d0afa) (w 0x137c52640158a8a 0x24043d0402b8956 0x16c412402d802a 0xb419f8b530f22))) (q (q (w 0xb60d885450a92 0x1e52022c57b0759 0x2c7c6d08545005a 0x8e4501402d8362) (w 0x18ac686404b9cfe 0x8e461482510b2a 0x1862be83470462 0xf1c09281731a19)) (q (w 0x299404480e5005e 0x75425d81090012 0xdec12985950b32 0xec43238675106e) (w 0x18243068cab0476 0x152403086c50d86 0x15f42a2800d005a 0x18623e80130362))))) (q (q (q (q (w 0x1b45f38e2102e1 0xc8455b4071831a 0x1dd43d0878f0342 0x28ac5e780711a1a) (w 0x2f3c03840a78afa 0x1c60538c2b1852 0x1c2053c3cf0ba9 0x34030857d08fa)) (q (w 0x151400981b1005a 0x16c35a40718a92 0x24240ed40b783b6 0x1ec2ca862b016e) (w 0x8c411c892b04a2 0x15f403080710616 0x3400981b10a92 0x151400680450a8a))) (q (q (w 0xb644ea40618026 0x1e843c6878f0eb6 0x54038c7950f16 0x2de2a2802d00c2) (w 0x1d6c3cf84d91239 0x8bc6cd87950f1e 0x18405b804b018f 0xb40d8847d0a8a)) (q (w 0x2de0fe8d6680c3 0x1e44067c78d1bf2 0x15f45a78789022b 0x15b2092c5710c06) (w 0x152409286c5068e 0x17b4417412588fa 0x63679781738ab6 0x1e8402d878d0f1e)))) (q (q (q (w 0x366c2a487950343 0x1e7a092c1250a8a 0x2ec45dd879b15a6 0x1e3c3ad8df90626) (w 0x1e543d0805b0f1a 0x39451541db9b36 0x241198231011a 0x18dc35f8ba704a2)) (q (w 0x222c12a8649052a 0x11f42a48e2d03a6 0x7fe0878545001a 0x18409282951afd) (w 0x4c0d88015005a 0x86e72b879a8427 0x9163b1821d8f1e 0x7fc2be88011856))) (q (q (w 0xb40308125001a 0x4c0d88545002a 0x34bc6ed425d8a92 0x15f4105829504ba) (w 0x4942a2800d03fe 0x4c03081b1005a 0x34bc12e429b802a 0xa6c64182130012)) (q (w 0x7fc2be8545001a 0x540168061024a 0xb320ffc0130362 0x43c0ff8b210c92) (w 0x540168061024a 0x56009847d0362 0x71446689810e29 0x252c1d0402d802a))))))) (q (q (q (q (q (q (w 0x12ec49d850080c3 0x1862a2854900c2 0x327c03080391af9 0x18408480c680c3) (w 0x280c35f83490cea 0x94410a85dd0d8a 0x15ec0d5847d0a8a 0x327c0048473005a)) (q (w 0x18600a8d2f0026 0x25ba092c1091af9 0x1e5c3cf879b0b4e 0x31ec0d9878b0f1e) (w 0x15ec03081ed1c22 0x54697802d0026 0x18c42ee88e880c3 0x20dc76c41ff8c5e))) (q (q (w 0x34f412ec0390427 0x13743bd429b82ee 0x1a414d8c288603 0x241c781ff083a) (w 0x15143ca8d2f193e 0x12f401c8ed88537 0x155c0bb8c291a7a 0x16c14d872300d2)) (q (w 0x327c00480610f2a 0x15142a48d2f005a 0xb6009857b002a 0x1863c7809b06c9) (w 0x280c180897f15e1 0x95c03080698cde 0x1cf4391879b04da 0x11f42a487950f1e)))) (q (q (q (w 0xa6e2a28c2b002a 0x1a600a847d00d1 0x5473a802d0535 0x12ec429805a8537) (w 0x11f42ae855b097a 0x943ca85451856 0x9542f080971952 0x15142a48251174e)) (q (w 0xc5663d82568603 0xa6c615830103da 0x15140168013002a 0xa6c73a81ff083a) (w 0xb6009857b002a 0x15140068d9b0629 0xc066cd82568537 0x330a18ac545001a))) (q (q (w 0x1384185822f1b36 0x5414d85c3062a 0xa6e0168545001a 0xb2c1a58649123d) (w 0xc560d581ed1592 0x25cc44181cb18bd 0x18ac1a9834b0bba 0x4c23e831518f6)) (q (w 0x21ba18ac0150356 0x31ec31585dd1b62 0x138445f431d97d6 0xa6c18a831d0b86) (w 0x366c3c48013002a 0x25f42a2802d001a 0x170445f429b802a 0x1514016800d1b36))))) (q (q (q (q (w 0x5414d841d1d1a 0xc766cd88be862b 0x18bc2fe83150196 0x3414d841d1d1a) (w 0x1e52065c545005a 0x15142a483010e46 0x18613080608537 0x1a4117806b0f36)) (q (w 0x1e24009857b0536 0x1514016800d1b36 0x8443cf406b8196 0x1e543cb879b0eb6) (w 0x34009857b00d2 0x15140358beb0196 0x32c16a802d0f12 0x1514016800d1b36))) (q (q (w 0xb454d857c805b 0x3bfa034c0150026 0x2fac0a586c30616 0x2e9c16587890c92) (w 0x12e44c085a10b6e 0x20c0e68d9b00d2 0x5423e85450a92 0x1a6009802d0afa)) (q (w 0x4c2be8571019d 0x1ae2a48791005a 0x16ec4db84af0d49 0x32c06380708197) (w 0x11f42a2806b0f12 0x4c016857d002a 0x135441f406b80d2 0xc3c18685130a22)))) (q (q (q (w 0x1e7c55b855b1e0e 0x1e54391879b0f1a 0x1c63c7879103c2 0xe45d381250011) (w 0x30ac61480cf979e 0x340e480cb00e2 0x542a2854900d6 0x1a4009802d0afa)) (q (w 0x30a40678d9a80d7 0x1c60e485451856 0x27e04f8f0710ad 0x27c44a891d1005) (w 0x1a643f5409f8f1e 0x12f4015809f0dfe 0x164c32984bb0cb6 0x240f88473024a))) (q (q (w 0x15245e780391c62 0x1ac034847d0a8a 0x7245d38aad00e2 0x4c016857d002a) (w 0x27e0d288fc8057 0x1d2a067c55d0fc1 0x15743e887ff1cb6 0xc12067c12d019e)) (q (w 0x4dc0ae864d02c6 0x33c25e8ceb0976 0x372c01a85a5013e 0xac04b869d073a) (w 0x15245d38255155a 0x1c40e4806b0a8a 0x4c00a802d0afa 0x15b45308a2a8057)))))) (q (q (q (q (q (w 0xe7465484bb0c8e 0x15245d38255012e 0x724035847d0a8a 0x54016857d00e2) (w 0x22fa0a5c02b0026 0x15145e7856d0f46 0xb42be807100d6 0xae0158013002a)) (q (w 0x12f42578b59019d 0x1524038802b0296 0x15f400a81c90a8a 0x82015c013005a) (w 0x32c015406b83e6 0x4c016857d002a 0x1e2c516875a8057 0x15146cd878f04c2))) (q (q (w 0xac00687890f36 0x278a015c54500d2 0xce453080718c92 0x6ac23e856d1666) (w 0x15f40158833001a 0x151400a802d0026 0x11f436b80c68197 0xac4198545001a)) (q (w 0x4c2be8069002a 0x3406581db005a 0x15f401588330a8a 0xae00a802d0026) (w 0x4544a4832f00e1 0x15f459988330f12 0x6ac2b8847d0a92 0xb60158013002a)))) (q (q (q (w 0x3a3454783430efd 0x1c66d088be80d3 0xb42a2856d00d2 0x1a601580150572) (w 0x12ec063c4bd0699 0x33ec5568097004a 0x247c63d886d0c8e 0x1b2423e85490bf6)) (q (w 0x7fc20e8daf1696 0x15ec0218545001a 0x540348013005a 0x1b2420e82570056) (w 0x345a58daf03fe 0x1514016857b00d2 0xb601580430026 0xd9c6d781ab10c9))) (q (q (w 0x1a60158545002a 0x6ac2be8d031cc5 0x16443c082f88197 0x1fea067c55b0ef2) (w 0x252c0d980cf0b22 0x20dc25d837b06fa 0x1afc20086470cea 0x17742f08aad00ea)) (q (w 0x15c423e81f3042e 0xbc6d786c90356 0xc2c2a48b4b025a 0x32c2bd802d06ce) (w 0x1514006806917a2 0x1d60158013002a 0x194c1e384b50771 0x1ae41bd80f7106e))))) (q (q (q (q (w 0xa644368d850c02 0x7ac0e3869d012e 0x1d4128825303da 0xd9c0348bd10196) (w 0x345a58daf005e 0x5400985450a92 0x4e016802b0086 0x54200ac3430ad9)) (q (w 0x5473f836902ee 0xac23e85450a92 0x95a00ac013005a 0x1e54391856d0e6a) (w 0xac009802d0a92 0x1e82009c545002a 0x56009847d125e 0x4c00a86770f41))) (q (q (w 0x4c1588366802b 0xb635380708057 0x5dc017c4bd139d 0x2c742558d7b06d2) (w 0x151464c8015005a 0xca4669402d8026 0x2dac4808069851a 0xac01680150026)) (q (w 0x12ac25a8136802b 0x4c4258813a8057 0x12ac25a8138805b 0xb415982ab0ca6) (w 0x6412a402d8026 0x32746864019803a 0x6b42a4802d0032 0x6940068c290026)))) (q (q (q (w 0x3432038c0150a8a 0xac01d837b15b2 0x1b0c6c28653055e 0x4c23e854917ba) (w 0x1c42a280151852 0x224035825280eb 0x1ae2be8bcf0012 0x209c2ee88cb0485)) (q (w 0x4c0d685490f8e 0x3400a8c291932 0x2da2067c54500ea 0x1aa096c01308e6) (w 0x15140068549019e 0x77a035c12d00e2 0x95401881f30042 0x12d4056802b04a6))) (q (q (w 0x194432782ab0956 0x4c0d6854900d6 0x862a28071001a 0xc40048d2f1b79) (w 0x193c155845d0056 0x152401085710ca2 0x2354038800d0026 0x2244096854500ea)) (q (w 0x1e840c6878c8043 0x952035c7d50057 0x15f425d80ad0b32 0x2384239840d0212) (w 0xab4038854900d6 0x156425e82b10566 0x8433b800d11aa 0x542a28c290026))))))))) (q (q (q (q (q (q (q (q (w 0x77c12a406b9932 0x2ab409b80ad0062 0x12f403583991a5e 0xacc33b88d50ab2) (w 0x3403880210ce6 0x30a464c8013035a 0x862b68545002a 0x5ba035c67719c1)) (q (w 0x16c0154071829e 0x1c40bb81a08057 0xa3415582a9051e 0x5464c85450a92) (w 0x11f4009802100d6 0x2c9c22e850880eb 0x3410a8e04819f 0xc0c09e80cf117e))) (q (q (w 0x16c0158331060a 0x32642a285490f1e 0x4c010806b002a 0xb2015c07508fa) (w 0x5d433c806f1cb2 0x5dc03a8d7b0ca6 0xac6cd80ef1856 0x4c0108545002a)) (q (w 0x366c07785f908fa 0x54010802b02ee 0xb3200ac0130a8a 0x4c00a8289096a) (w 0x282c33b831c8043 0xa247a180210ca6 0x151400980150086 0x6145b586c88027)))) (q (q (q (w 0x8653f856e802b 0x15fc32282711115 0x369a015c6350ae2 0x26543f3402d930e) (w 0x33e01f8aca80eb 0x4b624588231721 0x52e0bb836d1855 0x3a5a0a7c67317d9)) (q (w 0x1e941b141518b4a 0x2f0411686cc82bb 0xd8c1b081e70d6a 0x134111820482c7) (w 0x1e7a0c2c2f705ea 0x35fc0c6c75b05d2 0x163c23281b68343 0x34041c286930952))) (q (q (w 0x1e5c2bb8114836f 0xce40bc41db8c6a 0x12545084211865e 0x3282111c16f060a) (w 0x14d453082230292 0x8441b58d9b02f2 0x354098422382ee 0x90e01c80db045b)) (q (w 0x35b41828be3103d 0x102c6358c36851f 0x1ec12785db0ae2 0xa660f987930f22) (w 0xf3c14c8339190d 0x51c5d783090f32 0x32840038243051e 0x151c3c88545193e))))) (q (q (q (q (w 0x36f214cc0390356 0x3043c984630122 0x143c29c8823106e 0x1e8c5f281330f3a) (w 0x35b400280e915fe 0xe46148ca10672 0x2f440bb82230532 0x2d3471d869a8447)) (q (w 0x25441af85250aa2 0x1e642f786670cca 0x2eba14cc79b0f1e 0x2346508dd1028e) (w 0x5dc1b6803917a6 0x1e7c04d8298828f 0x34043cb89b70e6e 0x2cdc3c984bd0aaa))) (q (q (w 0x49409d80f91d26 0x1e5401c87a11afa 0x30a40748149000e 0x2443c8817706da) (w 0x1e7c04d891a8537 0x1c0457487970f36 0x33ec25e83f90392 0x233406080b904aa)) (q (w 0x3284074829b0276 0xc2c0a38c290072 0x88c0bb836d0f2a 0x1e6c39189568173) (w 0x1e8414d835b0c5e 0x1e540bb836d0f1e 0x22400480910f32 0x118c6de4147811a)))) (q (q (q (w 0x265c05581468537 0x24074816f02d6 0x6ac04680891ba2 0x5dc1b68c290f2a) (w 0x27c40b740ab9ada 0x304650814901d2 0x2e405581478072 0x5dc1b682231852)) (q (w 0x6ac0a38c868157 0x2e665080070072 0x3a457f8f050265 0xa6c3c941478292) (w 0x1e843ce85450a3e 0x2bfc116429b8eea 0x51c048829b17c6 0x328401c8d6d0172))) (q (q (w 0x3a4782813a8173 0x6ac05c83530292 0x2ac650836d0072 0x3c5a055c22302ee) (w 0x9c43c582d90a8a 0x1c3ad83051bd2 0xdac0bc81490f1e 0x1e7205cc00502ee)) (q (w 0xdac6cd41478d1a 0x366c196817a8447 0x147c4a8422d8f2a 0xb6449f8bae8537) (w 0x9443c588830366 0x2f4c42c8c53011a 0x1a4216ac2ed047e 0x1e2c16c82c30a8a)))))) (q (q (q (q (q (w 0x1e3c5de81b3038a 0x1e6a180c75b1d16 0x33b467e857112be 0x1682187c7990f42) (w 0x196c2d2865308a2 0x2ffc4b0869b0f3a 0x15143cf8793099e 0x1e84187879f05d2)) (q (w 0x1e6445e8d66861f 0x1a442678d00862b 0x103457c831d8f26 0xc560f9875b062a) (w 0x1e7c67e89091db9 0xc3c3cb857d062a 0x7cc17e80910f22 0xc04650825104aa))) (q (q (w 0xcc45de82d50f32 0x8b4745878f02f2 0xb563ad82110f42 0x151c37982030f21) (w 0x1e646508bef117a 0x246a101c57d0f2e 0xb7c161879b023e 0x744060878b089e)) (q (w 0x2340bb81b3003a 0x80c046879f04aa 0xdac6cd80b90012 0xb543ad81771552) (w 0x2e4111401d8f2e 0x745e788c30012 0xb546b682d502ee 0x741b58178803b)))) (q (q (q (w 0x11200ec17705aa 0x2d141fe879d1c56 0x2544344879f0f32 0x2b428f84ef09ee) (w 0x1e8407180db01aa 0x6c4775879b1942 0x2b427b879e808b 0x1e7406e80d7168a)) (q (w 0x11428f8b670612 0x3bac65087a1040e 0x8e41858e550362 0x30a43ba81b1066e) (w 0x1160bb801d06da 0x117409e8baf1b79 0x2d143ce86531d5e 0xc2c28f8e510f3e))) (q (q (w 0xac419985470f42 0x30a43ba80450552 0x1160bb801d06da 0x35b46588c590c21) (w 0x2b622784450896 0x2b43d083210535 0xdb43c7844f0f36 0x3952056cd6d0f32)) (q (w 0x25443cd80b9921a 0x35b43cc83210a3e 0x15c478a8ef681bb 0x7cc14785db027a) (w 0x317437987930012 0x3743d085451186 0x1e441b6878f079e 0x2b47808d6d0f32))))) (q (q (q (q (w 0x30a42a38775008a 0x1160bb801d06da 0x2ae00e81ad0155 0x112056ce5111f5) (w 0x154c3ca40458156 0xd6427b895712a2 0x3e4160809b06ba 0x240188d150262)) (q (w 0x9c4142828b0f16 0x376077878f02ee 0x175c45e89fd0f2d 0x1e642c08edd0f22) (w 0x1e4c2328e8083a3 0x14241ad831f1c86 0x16c49082990a92 0x151c3cf8db70f2a))) (q (q (w 0x17642b883d317de 0x1e3c76e87910bae 0xa7c3cc817706da 0x35b43d089090f36) (w 0x2c02280ab177a 0x4f40a4800903a2 0x374181830503e6 0x5dc1b6879b1212)) (q (w 0x2aa46b687990f42 0x7402280ab177a 0x113c22081a28017 0x37609e88831e02) (w 0x1bc1458dc50785 0x3740b5830502de 0x740bb80ef0016 0x1145de8aa91ada)))) (q (q (q (w 0x2ac5de8c5d0156 0x26c34c400b808a 0x4c432d84bd0216 0xc43cf82b50276) (w 0x3bc1568e071106 0x322c1b68d6d0cfa 0x345206ecd6d035e 0x68e54186db0076)) (q (w 0x1a0400486e91e01 0x3740d18a6117ca 0x3765de8aa901de 0x23604680311651) (w 0x3740d88e0d0012 0x1145de800b1552 0x2e0bb801d0156 0x1e1200ec31d0eb5))) (q (q (w 0x113c2238a9d0a5e 0x86c1b140458072 0x143c733879a8157 0x2f143ba88850f42) (w 0x4b435240dd8f1e 0x5e426b412d8b66 0x10c3c7832109ee 0x1e6c3d08bc50eea)) (q (w 0x36a20d1c885025a 0x1dd4021878f0642 0x1e845e2850f0346 0xc845a241a3910a) (w 0x1dd40e8c0430f1e 0x11d2101c79f0f42 0x38ac0af82930342 0x2fe432d878d173a))))))) (q (q (q (q (q (q (w 0xc845a787890d66 0xe5c3d087750f1e 0x68c101879d1bf2 0x10c2878885178a) (w 0x17b472a817c8447 0xc84147c6b506c2 0x3743d087750f1e 0x68c101879d1bf2)) (q (w 0x10c2878885178a 0x196c6df41a38446 0x374147809b0d66 0x1e8428783550642) (w 0x68c5e28775110a 0x265c31740dd9bf2 0x80e2b1856114e2 0xc5c70b85d30ef9))) (q (q (w 0x1e8428782030f1a 0x37e45e28775110a 0x37606e878f072e 0x151c3c884611b79) (w 0x3743cd8b430cb6 0x1e842878df9072e 0xc2c6d240dd910a 0x143c3cc89511cce)) (q (w 0x1e843cd8bc50eea 0x362431f4203910a 0x308c1f78a630ae2 0x2d1479d830b0bda) (w 0x1e34287879f11f6 0x1e842a3879d14ba 0x2f143ba80dd110a 0x158c1b542038406)))) (q (q (q (w 0x1e8418583210f1e 0x88e5e28775110a 0x1acc32d855f0d45 0x22143d082030446) (w 0x2d143ce42038a1e 0x374096879f0a1e 0x88e44287a10406 0x26c16f88ab0eb5)) (q (w 0x324a147c79f0f16 0xda40ce875b19d2 0x88c18583210f1e 0x80c096879f11f6) (w 0x68c3c580dd0f3a 0x2f143ba88850f42 0x15ac2478f3a81bb 0x22143cf87a10a1e))) (q (q (w 0xc2c5a2412d8f3a 0x143c096879f06d6 0x4b63ce88850f42 0x68e3ba8d290f1d) (w 0xb7c0d1812d02fd 0x1e845e2850f0eb6 0x221447d879f01ba 0x1e3a096c78b0f3a)) (q (w 0x2d14185832113ca 0x1e84287812d0f3a 0x22143cf8bc50eea 0x1e84287879f03a2) (w 0x1e745e28775110a 0x22142b18b94825b 0x141a096c55f025a 0x118c6de86b514be))))) (q (q (q (q (w 0x143c2a285470f26 0xc8406e857f0f3a 0x2f143ba812d0f1e 0x1e3a096c8850f42) (w 0x5fe185832106d6 0x2eca0d1c5711cbd 0x1e3418b877d1842 0x2041e4878917a6)) (q (w 0x101439e879900f6 0x107422787331882 0x5fc35a41d18eea 0x7443ba862f0bda) (w 0x1e440088793186e 0x1e8406e8797025a 0x5fe2878bc5110a 0x5fa0e8c57d1725))) (q (q (w 0x1e320bfc5630a8e 0x1bac19142039c32 0x24442d585790b52 0x18d43c880110f26) (w 0xc843c780430f16 0x1e3475487890a8e 0x1acc1bd8799062e 0x143c32d84911686)) (q (w 0x3743cb8bc50eea 0x5fc44287a10f36 0x11f40964223825a 0x1e7c2b88bec8533) (w 0x6f414dc8b90b22 0x38ac0af8e32856b 0x1dd415a878b0406 0x1e6c06e8797178a)))) (q (q (q (w 0x88c0bf88850f42 0x57c1bd4203825a 0x57e70c878d1d52 0x10841e880c51949) (w 0x1d3c204840b0e7a 0x21341bd807b08f6 0x13c4b340c59d52 0x3ba45d982290a16)) (q (w 0x1e3418b8e170efa 0x6cc0dc81c1018a 0x1e240af878b0536 0x151c3c88c370406) (w 0x1dd428782990f26 0x1e6c06e8797178a 0x4b40bf88850f42 0x4b406e81d10446))) (q (q (w 0x15c4531404f8446 0x316202858b0792 0x3762798dcf0add 0x1ccc2c581a30f31) (w 0x1a943c88c370b4a 0x4b620e87970a8e 0x118c5be81210951 0x1e742be8c1a82bf)) (q (w 0x13b44ae8b7d0c02 0x1e220bfc793097a 0x9843c681b984ce 0x1e744c683651c2e) (w 0x80e00e879e83a3 0x1f5c3e98b7f0fb5 0x1f5c3a287cd0856 0x33e06781b08447)))))) (q (q (q (q (q (w 0xa3445b80670605 0x3ac47040678666 0x8a6565813b1182 0x263409e8abd08b5) (w 0xa663ce84631b7a 0x238214dc1af1595 0xccc14682b595fe 0xa6414d80cf0272)) (q (w 0x14b429a850f0a8e 0x157c2b185610a62 0x33e02785450f26 0x3ac23a86531d99) (w 0x4ec56582b31182 0x33c3c681410f26 0x14d428785450eea 0x33e2af85630a5a))) (q (q (w 0x2d618380b50605 0x1e3c3ba8c150f19 0x2b2c1578228851b 0x39c09d42298276) (w 0x1e340a0831102b6 0x143c3ba878f0452 0x2c642af85630a5a 0x1e32067c535019e)) (q (w 0x39e3ba878f11a6 0x86a0adc03b009d 0xdc39e828d193a 0x33c29a803f0076) (w 0x2c62114c78f110a 0xf0a0adc53502b6 0x238446084690232 0x1fe2146c1af0666)))) (q (q (q (w 0x1a9408c8db118c2 0x3c341e2855f0786 0xa340d8820d066e 0x14c42b18037000e) (w 0x14d401f85450a5a 0x8360678229009e 0xa3670688df0f11 0xccc0758aff0785)) (q (w 0x6c419b828c8533 0x1a94467809b0532 0x14c439e820d0012 0x56c114855f0ac6) (w 0xdc01d83c5007e 0x3b4c3c780cf009e 0x30201bc5450a8e 0x158c1b6405180a2))) (q (q (w 0x50455e878c819f 0x118c6de898d027a 0x1e4c3ba81b10f3a 0x14d428785450a8e) (w 0xba4585879e82b7 0x36f4439879b03a2 0x1d6c3c7879d08c6 0x15142a3815b0f26)) (q (w 0x5e4298852d0a1e 0x56e29a8037019e 0x21cc6b88d5d0f11 0xba407385310a5a) (w 0x1d6c3c78b0b0f3e 0x14d4067803702f2 0x36f45278698841b 0xba40738293041a))))) (q (q (q (q (w 0x143c585879f099e 0x15143c9853502f2 0x33c3c780370eb6 0x1aec00b420d8a8e) (w 0x117413886590ca6 0x1e646de83cf0582 0x2292114c7910a1e 0x743cb428d8b8a)) (q (w 0x39c1148aa3003b 0x83449086910f16 0x5e42af828d0f3e 0x151429a8037019e) (w 0x83602785470f22 0x8a619b85471e99 0x1a6432d80171495 0xcdc1148799079e))) (q (q (w 0x14b426782e901ce 0x15143c9853502f2 0x1e3c01b875b0f22 0x1e7a00bc547019e) (w 0x8340d88017112e 0x19a00bc15b0abe 0x2b1c44240678cee 0x15842a38cd10cee)) (q (w 0xb640e8415b802e 0x1d6c3c7878b0f36 0x33c0bc850f0f26 0x56c0338535006e) (w 0x19e2a280170666 0x6cc3c480bf1dad 0x7cc10a8079013a 0xc0c44d89bd05a2)))) (q (q (q (w 0x19c1428e07056a 0x14c429a854702b6 0x6bc06785630ac2 0x1e4a033c0170666) (w 0x3b743d9415b9dee 0x62416085ed0f5a 0x7cc5c28271045e 0x3bdc09e8e07060e)) (q (w 0x6263c986910666 0x381c0adc13d02b5 0x15142a38189050a 0x5c01b80cf0abe) (w 0x19dc74a406780ce 0x5c2a2833300ce 0x5c2af8b8480cf 0x1e7c17480e6802f))) (q (q (w 0x5c0bc875b0f1e 0x14d401b80cf00ce 0xde27b8aea802f 0x2a72033c5710c7d) (w 0x113c54e40cf994e 0x626662873c81cf 0x9445c481d3156d 0xbe410d81f3096e)) (q (w 0x6243c483111a42 0x1e3470b8b190f1a 0x8120e8c7750f1e 0xb8c20583d1079e) (w 0x12dc1b081651a32 0x86c132826903e6 0x74461b8c1505f2 0x1e4c58c873d0312)))))))) (q (q (q (w 0x385c2a387910a8a 0x1e3c3ba878d0622 0x62626789a282cb 0x2f2468c80e70eb6) (w 0x15143c98017096e 0x7460b2844f0f1e 0x76c042827f0f39 0x6cc37581b70496)) (q (w 0xb3416586cd01f2 0xa8c3cf809b05ce 0x7ec0fa835f0542 0xbdc17c817904e2) (w 0x1e442a287931c3e 0x1e341888e170a8e 0x1e3c13081650eea 0xb0a042c1d10f36))) (q (q (w 0x1e2c04d840b0942 0x94c0d981d300f6 0x143422e887704a2 0x9420dbcdf9079e) (w 0xd220edc5af0366 0x12c501817f170a 0x6dc61b81db1cfe 0x7442a387910f26)) (w 0xbe40f982f704e2 0x1dd43c683111c2e 0x5c04287890f1e 0x1b78a8a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2139948428184489377798),(5,102816082436129),(6,15033811097),(7,222655064268806),(8,133605495595214),(9,1990871),(10,1008912431550955553),(11,16980386013),(12,11745173639),(14,8486466144292410695759),(16,584378731273543599210492444832),(21,8375646064413279936594),(22,824258249356419210),(23,119305401016352),(27,1121528813870391449),(33,1581239),(34,72846082427810885567455377),(36,7969817691493806317718),(37,1139547611231649965),(39,15101305032),(40,515044717905919163514049634440),(45,16913268829),(48,74960485185548572250464288),(51,124802355322962),(52,9003105588795135139996),(53,1139544311152943261),(56,66497856892333821558685842),(58,8855473096552094556231),(65,118209782292633),(66,9335065916778791272495),(67,517967839056322615),(69,139104933027954),(70,52896887902251792209158279),(71,113809252556943),(76,113261375783055),(77,136352328237113),(79,4543735174600477716932271952494728),(83,59380809351247),(84,5313225278919859888160),(85,1080943079768686624),(86,9298258015164019155059),(87,114910240563337),(88,10201341985),(89,8265006121920630620221),(90,846779545692635279),(91,481939041500487727),(92,8892344033167144615996),(98,5111761502371623761037694004224070),(99,123159865589792),(100,9150666030035837517881),(101,8634098645878145671337),(102,282268465021333457680875208744),(103,8302025741649243742353),(104,9298276038911934242894),(110,1121520017038975136),(114,67707963330606158870315041),(115,8892344074404132757649),(130,76171182126824894176755759),(136,7932924208295196278922),(137,128650108854314),(138,8966158064598945382447),(146,7932807100959110078600),(148,73148682903179255057121453),(149,70730646913613292733333551),(150,75264340170165080884387927),(151,544759209186050273497125691537),(163,6936818041062914310258),(165,15033565217),(167,136905506963637),(168,128104312660038),(173,1089999767047094427),(174,8855220860884947009568),(175,517961790601502745),(176,124259109585010),(177,14315236401733930811424),(178,9335065916778791272592),(185,927801453132349472),(188,105563586494497),(189,85772108308513),(190,85771571175457),(191,626472924255466072327327498310),(192,508960088569372701),(193,292764765258981393),(194,262461424392744853085664690216),(195,83569393803297),(196,8892267458776789426201),(198,136349642924089),(199,8634004071385952239708),(201,8855365002466603425834),(208,9150553435097082110009),(209,1062978718703140963),(211,8486344547104015622312),(212,222104838832168),(218,1135035756072149085),(219,9335146999714428698780),(220,8670811923511693918240),(221,126455515504777),(223,1139544308938367133),(225,10847144907794660253719),(232,9335137992515173957788),(236,1058470171071865002),(238,1139543212648317134),(242,35364179619045444489150503),(251,1135044011470151869),(255,72846451637448774090408111),(257,9150548930945954406479),(264,1139514622124163105),(265,64987289796530653948436616),(269,131951059542065),(270,131954281414705),(273,614090803521155615092860518448),(274,15704121419),(275,9039746863817274048646),(278,1008910232930418721),(279,1116998272919207993),(288,1058470169729523858),(289,6235720158076627738769),(290,9298239982625782628384),(292,1080977169930641450),(299,138553498140704),(302,532375878345234023470672797841),(305,8670987641421523427466),(307,8670811983985437507616),(320,34456378341592113233592338),(321,508942495175229478),(323,118209782390931),(327,136354542829625),(328,9298280512273448853643),(338,69823804402924402805981206),(346,846779546229506199),(348,136905372475561),(356,136901748514982),(363,9003105606937009897652),(366,842270998598623371),(373,1139544311153041589),(376,4612194984015327518779),(377,34760565358550211042435099),(381,517946396431958042),(383,8265006114225056186401),(396,133603213631638),(402,1058470171071865005),(403,102816619348082),(413,1121529914053157089),(422,123151208546336),(423,436884901674221593),(441,220457719136328),(453,98531217830747915955060808),(454,601709892007956818701038461081),(456,7674777890850203615367),(457,1094498966748487823),(458,544751652661722347974299893793),(459,16309379303),(465,69520909405732027682111622),(472,130303873360038),(475,1049465170840576134),(476,905332936777318548),(477,8855446081008154804368),(481,8154379702874804502676),(492,1058470171138973835),(497,53331481591834),(498,51132592922694),(500,707145415577936006),(503,121509860958346),(520,1117025212632195239),(522,132506990534801),(527,53331616178208),(535,1121528812863389868),(537,842272097640358027),(542,133044866834483),(555,1053944579131539622),(556,4464621031976145002543),(563,9298253514860242010160),(565,837732756368056358),(598,14564352151),(603,16980517037),(617,1837521980254421017),(619,8523219982912391184416),(625,8301971668213186019464),(626,136904701575369),(634,9335142501614574313625),(656,1117015859064471577),(657,76473745668175471400419480),(659,1098993770350174322),(660,8633913996644156039340),(670,136904768757913),(671,138553499295900),(672,7969898756286629200020),(673,138553297805468),(708,139101174235293),(710,1058470171071963311),(718,12953428139),(719,72846304045474638944657577),(725,3837386685927263756335),(727,9150666050928706699302),(728,127556637737062),(744,1116961434782851122),(751,71637525718743957326094478),(759,563013732679901244),(760,1080917243057602639),(762,37783101318056363772248104),(763,133605830926517),(770,1058458625931321514),(773,1121528812595183789),(775,73148867591322213893497014),(778,819721660420333593),(782,36574175444400737622622240),(790,15571026040),(795,102264984453263),(810,292766964819165209),(811,72544183090852945235066894),(820,297140974715081595626671513649),(838,8965964399368870273158),(840,117659959230487),(846,113259563843727),(864,8929260007974068936726),(867,213856219643910),(868,123155772473377),(869,216055242899462),(870,213308745809960),(871,1040445325121503367),(872,222652312666118),(873,224851335921670),(874,224853617901608),(876,4464580493531110973495),(877,16175046873),(878,102816619585650),(879,3318049),(880,3350817),(881,33851841631294956146851856),(882,1837521980254511180),(883,9335174031210616479913),(884,132505379938449),(885,3187043),(887,3186983),(890,139104932790485),(892,544971292731129894),(893,213310893555784),(894,1135043453593067613),(897,195168951697480),(898,3187015),(899,218258695880776),(900,222656742391880),(901,1090000867430719627),(902,224306009833544),(903,1824024375511933004),(905,139104396075196),(907,23021104158527237994784095648260819785136991240335),(908,1121528812594897041),(910,1121531013698519208),(911,1085434036556013624),(913,131955220553809),(914,136904768463029),(916,75264561549111112553316374),(917,517972787932479526),(920,544988886527975456),(921,481941790816600143),(922,1008912429940408353),(923,132506654998697),(925,7896044216647773003834),(927,1080969473349263407),(928,72543150100227312495427638),(935,4169428079254035374094),(936,7969952794534623781000),(939,134702188167317),(940,106113073422369),(946,563003285573992473),(956,1008908581582118970),(961,132506990649549),(962,1085491219483164841),(963,138548934877277),(977,9335146978822566682758),(978,1080959577744744497),(979,9150639005139001606187),(990,1139531664017686696),(991,534850550014494001255939178630),(993,8486339991271142645818),(994,1053968771004874832),(999,8929188007554702639126),(1018,1135039063197024336),(1019,134702456807590),(1024,1085496716638412973),(1027,8634112172063478898702),(1029,8929260077243368595478),(1030,9150620988537844391975),(1035,115461405974642),(1041,14832836817),(1043,1035927981598785704),(1046,9187568552324171129057),(1047,129756197298257),(1048,136349643186265),(1051,119311441690777),(1052,544999334170386520),(1053,1080943081916432416),(1054,131951059804241),(1057,1117024664621293736),(1058,9150666051479267770566),(1060,128656485195914),(1061,116562259992721),(1063,100617059221639),(1064,100617059246215),(1066,508942495779250208),(1068,129204092354606),(1069,824256596061913175),(1070,1085496717980844237),(1071,544988887064903712),(1072,36574175444396339576045600),(1073,1094477525801844870),(1074,76170591646365303897948316),(1075,562985691509096496),(1076,1094477526070435995),(1080,139104596893867),(1081,76473450479738445022986409),(1082,136904768675993),(1083,1139547611231568050),(1084,1139543212648317130),(1087,1044962120432017454),(1088,103914385932352),(1089,102814874558598),(1091,139101174341792),(1092,127005875364010),(1094,136345952133207),(1095,136354474958935),(1096,136905573982361),(1097,1121529912374952103),(1099,139104933011672),(1100,12953542829),(1102,129205167055014),(1103,1062978718233223343),(1106,1139547611231748312),(1107,139104395993293),(1108,1085494517078286505),(1109,15101075609),(1110,103916131229862),(1111,1044962120432017583),(1112,1040432130981970062),(1113,1135009371148263485),(1114,562985690770702365),(1115,9335147007963584495797),(1117,128650578813027),(1118,133056611278947),(1121,102816082436235),(1122,113812004266123),(1125,1117025214578606248),(1126,100617059377294),(1127,102816619372691),(1130,138553498763357),(1131,129206173802669),(1132,1135039063399211180),(1133,481918149437284378),(1134,12953550881),(1136,846779546229506194),(1137,8929070911221921120426),(1138,76171514208777561670738065),(1141,76171477306278366437277864),(1142,932325396946477190),(1143,15839395952),(1144,99517816004722),(1145,139103321989277),(1146,3099395317538511470598),(1147,1918659564040838266886),(1149,138555109056627),(1151,50780788071051228687237254),(1153,1116998270905163831),(1154,9298028310144358908060),(1155,133602945179798),(1156,131957099831405),(1157,132505379938511),(1160,3800470679781707800623),(1161,129207784136843),(1162,9335174024610325127337),(1163,129207784038539),(1164,544971292731113504),(1165,544997684231733304),(1166,76472675203001665288863776),(1167,1139544862318485724),(1168,105565331071033),(1169,1117027414004408500),(1170,76473487328187845711339570),(1171,846779546565230748),(1172,139104060407989),(1173,103915594293390),(1174,9335169527061367455956),(1176,517946946456313882),(1177,1139531664554606765),(1178,139104597278829),(1179,139102986403949),(1182,1085497268072161425),(1186,1121515066753458342),(1187,1085481867526471736),(1190,4464621029226292117529),(1191,8670987641421590651050),(1192,563012083009683516),(1193,83568722632727),(1194,1085494518957596873),(1195,563012083009585200),(1196,7084252354570109820987),(1197,56826413324833400558870668),(1198,136904298930380),(1199,563012083009732687),(1200,544999332425170969),(1201,136904768684149),(1202,465519862336850895076083253388),(1203,17833685210871661313736710),(1204,1135043461982617789),(1205,76473745672679621185970321),(1206,132506252378321),(1208,1094477526070509718),(1209,1094477526070542490),(1211,139104060383445),(1212,954875282531164297),(1213,977398780709625990),(1217,1135043461982658740),(1218,1094498968359362743),(1219,100617461899411),(1220,563016481593032760),(1221,1135043459431538720),(1222,63228093325338),(1223,3099408829990284967942),(1224,127007620407462),(1228,1135039063196975183),(1229,136905372786896),(1230,117657945956491),(1231,123709622419609),(1232,16174940265),(1236,134702725243050),(1238,62871522074282909435568268),(1239,1139534414541709485),(1240,1099011914909311159),(1241,63228495978546),(1243,1121523314097250473),(1246,10470252679),(1247,1080981022584717456),(1248,1085494518957400233),(1249,127005875183751),(1253,9187577550176570228888),(1254,100616656593031),(1255,68725987016736),(1257,139101174210713),(1259,1121526613839683676),(1260,8892371075658583056529),(1261,544983388365709337),(1263,114906549289064),(1264,436899747295928345),(1271,307045703955184262902547415072),(1273,14161469587),(1274,136904701575337),(1276,1121529913046130869),(1277,8560329705974331457736),(1278,1040455772629491847),(1279,129207784546474),(1280,1121530463808970968),(1281,1139547611231781084),(1282,547217860042301974545221910664),(1283,1080992019110232231),(1284,134698563764284),(1285,1121529911972389045),(1286,12282150963),(1289,128100017651782),(1290,1099011912359174291),(1291,1062978719843991756),(1292,1139544312227045589),(1293,9298240006267967610955),(1294,16308322406),(1295,1139544861915750605),(1296,11745321099),(1297,15570960496),(1298,128101225758808),(1299,98416425255046),(1300,8855446079355061403737),(1303,12282380423),(1304,1053905541636218930),(1305,864753254889021472),(1306,133605831123122),(1307,9335151511563212128460),(1308,66497229585940075653529739),(1309,1842040971433844776),(1310,1089975026156232870),(1311,9150666051479267770439),(1312,8302025739450220544153),(1313,26297235985448724523532298),(1315,299615645535660739432410349608),(1316,134706416558269),(1317,1099011914909532372),(1320,1049465722005545138),(1321,9187577554025263325362),(1322,1139540462862344379),(1323,9187573055923462873301),(1325,58830046773327),(1330,96218677207186),(1331,544999332492271641),(1332,26297235985448174767718406),(1333,134697892724818),(1334,9335137998015013961932),(1335,12953297041),(1337,563012083009781840),(1338,75264524642109967228846280),(1339,16711876725),(1341,1139543212648267957),(1342,544757697290793403921059741836),(1344,508960090381549647),(1345,139103053611165),(1346,9335169527061367455961),(1347,544999334170198057),(1352,76171477315286115515269330),(1353,396364601266618375),(1354,1094504467595583690),(1356,1139544311555645621),(1358,8302025739450220486801),(1360,117657945514073),(1362,8929066404872709161106),(1363,1139543212648243401),(1364,846779546028187787),(1365,1058449279075721355),(1367,4612231016109069262889),(1368,562985691509030944),(1369,4612194960922563051549),(1370,463919145969926223),(1371,1116992767508578336),(1372,37783396483980339681173564),(1373,76171182131347189529133243),(1375,113812809572518),(1376,563012082808250445),(1377,132506654998729),(1378,9298122867041077305433),(1380,133603213631654),(1382,9334894773395344654475),(1383,16711065705),(1386,626472924476808986263375126680),(1390,9335142475223409205418),(1391,1085496717980852429),(1392,7674624745370176069774),(1393,136903762043084),(1394,1121523315976511686),(1395,8560329705974532849870),(1396,136903761952921),(1397,136905372786904),(1398,136905372664009),(1399,9187564045425740357849),(1400,1139541013624946888),(1401,562985691509096480),(1402,1139539913106481325),(1403,1139547609687875765),(1405,563016480385064992),(1406,73450582465323217091780786),(1408,16644243545),(1409,1139539913106366621),(1410,136905372663977),(1412,623997044361407791259610415304),(1414,9335174031211019157671),(1416,8855365002466603892783),(1417,1040434330542112918),(1418,1103514962096447634),(1419,75264192524144450668519590),(1420,105563586428961),(1421,517970587902730319),(1422,136905506881717),(1424,139104597278893),(1425,1094478076094898330),(1427,1121529911972421813),(1429,1116998272918454304),(1432,1135044011470160044),(1434,8670811988391068262553),(1438,132506923434157),(1439,134702725243034),(1440,76473708765686172778922184),(1441,563013732679901276),(1442,563016481593065532),(1445,12953264273),(1446,1842034374364004401),(1447,15503646895),(1450,121510599155912),(1454,1139543212648243404),(1455,1117015867454570701),(1456,900812295659192457),(1457,9298276040561604960416),(1459,1094477525197996179),(1463,9335169527061703000269),(1464,1121523315976560841),(1465,130306356682952),(1467,626472622208523650349258932396),(1468,130302598029450),(1469,63227824889878),(1470,63227824889926),(1471,544997684231667760),(1474,139104932790453),(1475,1139547609687883957),(1476,139104932995244),(1477,1139547611298881761),(1479,1139544312226742453),(1481,134156727894237),(1483,1135044011537260713),(1484,8301958157414907936913),(1485,1058470169796796589),(1488,111611974123661),(1489,8965964399368870363290),(1490,128100688592944),(1491,11745411211),(1492,116009685147786),(1493,76171477315285562806427817),(1494,1116992773347090489),(1495,1058448728716075162),(1498,11745214507),(1499,1040455772025577647),(1500,2535600817008984088945030200721448),(1502,103916399558813),(1503,563016478237302816),(1505,1747432393037717551),(1506,123709890822301),(1507,292766414929133593),(1509,1819489987075645487),(1510,133605831155925),(1512,16980123835),(1513,129205167054990),(1514,1094503917571219669),(1516,1049465722005479566),(1517,119311374639250),(1518,139102986346675),(1520,1058470171071824010),(1521,1094478076094660755),(1523,8117414157133615882380),(1524,8597119575042276073612),(1525,1008911881928704047),(1529,127005338452137),(1530,1080969467712102432),(1533,96218677100583),(1534,1099011915513651410),(1535,4612231017210057261081),(1537,124258908258418),(1538,3288653839),(1539,824257699600760999),(1540,1117025214578606253),(1541,824241198402494478),(1542,8966135548799832473746),(1543,127005875363990),(1544,1085495065290580110),(1548,9335174016363987919017),(1549,9335174031210079502548),(1550,139104395567261),(1551,522480784532529207),(1554,517946396499173414),(1555,436892599530430478),(1556,123158188490785),(1557,123158188392481),(1558,1837517582073692185),(1559,8523413693231168536719),(1560,4611978784841914384401),(1561,136349643120727),(1563,126457662332999),(1564,1121528814205788361),(1565,79170139185167),(1566,113259361722383),(1567,105560699969583),(1568,463918595744325646),(1570,113811198910599),(1571,16912228445),(1572,127007485976711),(1573,127008761045127),(1576,594282856345812290808807276591),(1578,105563586043937),(1579,562985691509047338),(1581,842273747645841542),(1582,846779546363879592),(1586,134155586650226),(1587,102816283992218),(1588,13061362219977393619018),(1589,8523413693231168536710),(1590,8486466157489234174016),(1591,15503646766),(1593,121510397894802),(1594,1139547061341700269),(1595,1139539913509134509),(1598,37783396502000237560561704),(1599,58829241442374),(1600,58829241442318),(1602,76473745663676820716421307),(1603,51989713904173907562283144),(1604,106115422920864),(1607,1058470170803527855),(1610,1843278),(1611,123709286932626),(1612,1761376),(1613,136353803935833),(1615,96218610016391),(1616,842272098110029969),(1618,96217066512527),(1619,123709286916241),(1620,11745288327),(1622,1121524965713928361),(1623,12282355878),(1625,9298167937122211668057),(1626,130304678682797),(1627,1085496717980590253),(1628,1035941169899167766),(1630,76171514204273412018700455),(1631,132506655137993),(1632,136905372827879),(1635,869293695404605597),(1638,53331683188765),(1639,8966176069101917806726),(1642,1139544860908806312),(1645,134155586912370),(1646,121502545149984),(1647,517972787932618802),(1649,1121515618388508818),(1650,842273747377684630),(1651,1094503917571219657),(1654,1121523315976298665),(1656,626464157735231702525732356240),(1657,1085491219280551951),(1658,15772475506),(1659,1089973376687399081),(1660,127005338443918),(1661,128104850071694),(1662,1135044011470176425),(1663,508966136890007569),(1664,463919145969901590),(1667,123154966519841),(1668,7674696810111240904840),(1669,1103511113872875695),(1671,1139539913106628796),(1672,1121531011081502901),(1673,900812294585450633),(1674,7969808679346547925128),(1675,1139545409590984885),(1676,139104395559032),(1677,74961998034765641493454996),(1678,1008925627905581208),(1679,1117024664419205208),(1685,517972787999858726),(1686,128106460790951),(1687,129204361502859),(1688,1067481767030939814),(1689,12953387165),(1694,105563317608481),(1695,9150670557824788324519),(1696,12282093703),(1697,15101206721),(1699,9187577558970112794774),(1700,783685715971620923),(1701,9150666051479267508390),(1703,869283246352506959),(1704,864753254016565286),(1706,932356183070220359),(1709,1121523862846480534),(1711,16376463480),(1713,9298240006267967209642),(1715,58830449401898),(1716,132506990682273),(1717,9298276030114096889970),(1719,85772310077578),(1720,1094477526070583465),(1722,9335146978823103701131),(1723,7674777876003038527624),(1724,12953542813),(1726,5792966772361025167496),(1727,118209782366361),(1728,1085496718383669419),(1729,1139543211641249949),(1733,56825306493165181198278796),(1735,8929151952371149840465),(1736,1116998273389215776),(1737,136905574064289),(1739,102816485367922),(1740,133605830647955),(1741,123158188458017),(1743,810742501195522185),(1744,1581089),(1745,134154512908402),(1748,1121515062860415036),(1749,6899906535768945041562),(1751,12953297049),(1753,846779546565165170),(1754,102816619511955),(1755,133603213631623),(1756,76471457997153916479946886),(1757,842273747176317063),(1758,128656685629522),(1759,136905574195431),(1761,102816082665638),(1763,544998782669103126),(1767,16711819465),(1768,7084391982655930638369),(1772,1094501715594895529),(1774,842270998598598802),(1776,63227757674522),(1778,118209782145048),(1779,7084369463005371957271),(1781,12282355847),(1783,127005875388591),(1784,69823804974949733793865862),(1786,8965919329282165276698),(1788,16309346410),(1789,1116946040076558368),(1791,63227757641750),(1793,15503081578),(1794,128656685629466),(1795,1139513522210095258),(1796,8965964399369407144070),(1798,846779546028318867),(1799,139104932995265),(1800,139104933011688),(1802,563013731605815355),(1803,10469466139),(1804,133599051866141),(1805,132506722099345),(1806,806210858115325990),(1807,508942496047685664),(1809,113811735830663),(1811,134702725259445),(1812,9186996510498763456534),(1813,1099011913835569335),(1819,837770148085809267),(1820,222109000056931),(1822,846779546430816403),(1823,6899870506965013037088),(1824,37783396483989134968823856),(1826,468430992672481327),(1827,8670816494188309397638),(1828,11409670190),(1829,113811198918795),(1832,136905574064281),(1833,9187573052624927580329),(1837,508963937799643153),(1838,1094498968627724434),(1839,1062978719844016334),(1840,9187573055923462873297),(1842,132506722050247),(1844,1139543212648358057),(1846,105556874756128),(1847,8892384600202501546150),(1848,534854781217969166509856063622),(1849,279803768429039432424491483185),(1850,12282355881),(1851,8560329705974331482318),(1852,136904768585881),(1853,1121528812057993369),(1855,1139547611231649980),(1857,83567246057489),(1858,68727262158908),(1861,15101075601),(1862,139104396075216),(1863,1062978718233125037),(1864,139104396083388),(1865,100615582834826),(1866,73753441109525380510212277),(1868,132506654941329),(1869,9150449851752339955744),(1870,927833342123311151),(1871,4612194960923368480800),(1873,486447588930183215),(1874,1058470171071561771),(1875,9298023757610289201184),(1877,40047740028864757748363037688393490604),(1878,16175046861),(1880,63779392643122),(1881,138544975380512),(1882,1035894442332799046),(1884,463901001343385614),(1885,139104932790386),(1886,129204361732238),(1887,130304678666394),(1888,75264229273503114548084790),(1889,136905372598441),(1890,936862535503691847),(1891,134702188298408),(1892,127558851780647),(1895,105561505374267),(1898,1008912429873307681),(1902,59380809195562),(1903,15033966779),(1904,508942496047759407),(1905,12483518599),(1906,76171182131347189864710316),(1908,85765933981746),(1909,102816082665614),(1911,72845418363038630533013646),(1912,9297978721614015414304),(1913,846779546565230738),(1915,1089999766509248538),(1918,131945757810735),(1919,1080899648723738656),(1920,7674633752569162375303),(1923,508960090113040416),(1924,1116978476005122080),(1925,65287897906425678936473735),(1929,100617260572810),(1930,1094498968627798197),(1932,1139547611231518873),(1933,534850549461091679044518412422),(1936,1139543211641364653),(1937,9150404794861318774800),(1938,74960116079503923604742176),(1939,544971293066715168),(1941,8486524694388450672815),(1942,9334899242354919276576),(1943,563009333223759931),(1944,132505111437481),(1945,1035876298645954582),(1947,139101979648157),(1949,563016481593196636),(1954,6936818038314068230282),(1955,1085481323140030609),(1956,8966135550998654369945),(1957,76473487305652255388516522),(1959,7674714813513627435144),(1960,9187564043226314358990),(1964,1089999768120098866),(1966,133048692392023),(1967,133055269208162),(1969,1080943082386087984),(1970,8855301925680857079855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088121 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c40bc80891d25 0x17ac2bf802b09ae 0x24c4286878b0792 0x6dc3ce8ef708c6) (w 0xbe404281f30f12 0x1e4c2a381d10f36 0x1dd43c683111c2e 0xae2a281650f1e)) (q (w 0x10c45586910549 0x9ec2a2879308c6 0x2142b88086810b 0x1e343ce85450f26) (w 0x12a2042c0430f16 0x15143c984630d22 0x30dc3ce80431156 0x15143c9802b010a))) (q (q (w 0x25b474640858a8e 0x20e20b2c5fb1432 0x267c3cf8a1f0cb6 0x6742b784bd09ee) (w 0x1e6c1cb8797002e 0x12f4680416582ca 0x1a442a387910f26 0xe5c3cb8d4302ca)) (q (w 0x80a0cec5450086 0x350c0b2819d112e 0x151c3c880430a8a 0x35220b2c3970f2e) (w 0xb5c2f681b10196 0x1e3402186bf1642 0x2a4a0cec79905d6 0x6a44b3851d0e1e)))) (q (q (q (w 0x9cc10081f91c0a 0x6c40f082f705f2 0x1e343c9830b0682 0xf3c021878b0a8a) (w 0x1e7c2a387910f32 0xf3c0ce866f06ce 0x21417581650f32 0x1dd43c8878d1c2e)) (q (w 0xae01580170a8e 0x15d2042c95d112d 0x1204261863f1636 0x1b4438d87210a56) (w 0x14241e583d10d8e 0x3f407d84630a1a 0x15d4506864482cb 0x30b42318b1b033b))) (q (q (w 0xf941c2819c836f 0x1c840db83cb0a0e 0x5940a2800f0da6 0xac0aa854d0d4e) (w 0x3e423185470f22 0x1e4c3ad80fd01f6 0x2edc3c441658a8a 0xfac1be8ea3033b)) (q (w 0x283432141b787ca 0x1c6c0db852b0902 0x5142b986c70f2e 0x296c77b858105e6) (w 0x1a9c0b285cf079e 0x1e4401581550a9a 0x3e43ce84630a8e 0x1e4c3ad80fd01f6))))) (q (q (q (q (w 0x160457241658a8a 0x3cdc581867b06f6 0x24545c281b11642 0x1e7c25e837d186e) (w 0x5946e38b7b0952 0x1e2c3ad879d08c6 0x15143c980170a8e 0xba44b041658056)) (q (w 0x12c32d81b78f3e 0x19bc0db41d19642 0xba44a641b78cb6 0x1e5c3cd80850f3e) (w 0x5c1cb891f143e 0x14a4751878883b7 0x1afc2f681db0f32 0x10c3c781d1036e))) (q (q (w 0x151c3c8878b0eb6 0x59403585450f26 0x20520b2c0170056 0x1e24751876b12c2) (w 0x17b416181b30762 0x196c4818c950d8a 0x2c840258b03068e 0x1e4c0b28953002e)) (q (w 0x6de01588f30a8a 0x240c3ad89610f3d 0x28dc1f0837283a3 0x168433585b70e5a) (w 0x12941be83ab08fe 0x194c2be845d0952 0x6cc0e8865b05ae 0xb04161827104e6)))) (q (q (q (w 0x18d415b86a71206 0x1b9c16b41d192a6 0x74615b81d10cde 0x5c50186010109) (w 0x17ec50c8872810b 0x1e7c00e8c9483b7 0x6c415b81d1010a 0x23cc00b806b036e)) (q (w 0x15143c981650056 0x6dc0d881d1072e 0xac00b806b11e6 0x762a2879302ca) (w 0x240c042c43d0581 0x15143c9816512a6 0x6de01588f3003a 0x1e720e8c2d90edd))) (q (q (w 0x5942a28793183e 0x7420fac65b003a 0x12f404287cf16f6 0x6dc47981f50d46) (w 0x1e4c0b28953003a 0x763c6802b0a8a 0x4ca042c02b13a6 0x36c11d80771b3e)) (q (w 0x1c40b78175000e 0x1a14491837901e2 0x33c403780ce81b7 0x740c8801702ea) (w 0x6cc12541658056 0x10741de88070b42 0x15bc1d98c3d0e7e 0x267c1bd80cf0f12)))))) (q (q (q (q (q (w 0x32540b88be714ca 0x3cdc581823b046a 0x6442a285471b06 0x1b14042802b003a) (w 0x6de00b86c30cea 0x6cc3d38a250b41 0x3b8c1cf824b0326 0xffc2b78171097a)) (q (w 0x184439f837507ee 0x8fc32d81910a8a 0x29020e8c547187a 0x2140e8860712da) (w 0x64436186750d8a 0x7460158017003a 0x7443c481c91a61 0x30320e8c0170d8a))) (q (q (w 0x151c0e8857b071a 0x33c40748c970a8a 0x19d4015801d0322 0x195a0e8c0170d86) (w 0x49c30382cf0366 0x151c61e801d133e 0x25b44038c50824f 0x30f4093856f083a)) (q (w 0x15f460685290f12 0x33c40748c970a8e 0x6dc0d881d10cea 0x1b1436180db0a8a) (w 0x5c015801d0322 0x1dc02a85ea824f 0x7d612081711742 0xb2c0fdc1b30b5d)))) (q (q (q (w 0x3b8c03b81708403 0x80409c81190006 0x19244cf837b007e 0x49c2fd860103ea) (w 0x33c407486750a8e 0x36c0db81b103a2 0x740c886c50d86 0x1de2a280170056)) (q (w 0x2ec0b88be70c6d 0xe406783f707fe 0x19d40db81b100ee 0x5c36286c301b6) (w 0x1de015801d0322 0x64403784450185 0x36e00e80390056 0x36c067899f0ea1))) (q (q (w 0x740c880170072 0x10ac5bf40db8056 0x1e6c39e87970436 0x21fa093c78f0f3e) (w 0xdf404089210b4a 0x1014203835f1ec6 0x37e410d842b079e 0x1e3c3cf879b0e7a)) (q (w 0x6de0428c95024e 0x2adc050c0a106bd 0x2043c48e750136 0x310450e41d18f1e) (w 0x181c4cf41f59902 0x64400b856f0c5e 0x101a100c02b003a 0x1cf43cc83cf03a2))))) (q (q (q (q (w 0x110c0ed81d18f22 0x36c0db8201083a 0xc2c04285470362 0x36e0158077068e) (w 0x247c0ee865b00cd 0x151c3ce81d108c6 0x1dc1858085002e 0x39c2a2879301b6)) (q (w 0x36c00b8b6f003a 0x19c20e820080cf 0xac03b83470362 0x7340e78e7080cf) (w 0x15143a88b411322 0x64400b84f50ade 0x2d020dbc02b003a 0x151c1df8039137e))) (q (q (w 0x125c06f8478839f 0x49a0e8c0f10266 0x397c35c81d1194e 0x15bc0e781b70afe) (w 0x64400b854709ea 0x325403b802b003a 0x151406d808500ce 0x38406b816c810b)) (q (w 0x28fc25340d7853a 0x197c47b41278d82 0x3b740fc8c1f0206 0x1e643c58143028a) (w 0x1e343ce879f1dee 0x35c09380f9059a 0xfdc1ff856f097a 0x24b451b85ed06ea)))) (q (q (q (w 0x64400b85470d0a 0x19c64a802b003a 0x16040f085450f26 0x4ea042c0db010a) (w 0x15bc22a80d78072 0xddc1bc84ef01e2 0x64400b8547010a 0x6c4033802b003a)) (q (w 0x19e0158077068e 0x3bc361868102c9 0x7400b81af068a 0x3741bd40778056) (w 0x13dc2b786c507ee 0x19ec015801d0322 0x1dc03380170d86 0x36e35c86a2810b))) (q (q (w 0x13dc2b789f50259 0x19c27b80db0362 0x740c8801700ee 0x1e4c0158085068e) (w 0x396c3a6401d8a8a 0xae1c28c6d00ea 0x1f6440c8e5b0ea5 0xaf42c7879680cf)) (q (w 0x19c23186430952 0x1e4c4b587410056 0x196c2d281ed0592 0x1a8c5e886a5192a) (w 0x15142a389f5160a 0x3d8a015c017003a 0x654033c78f0436 0x32545b980758ade))))))) (q (q (q (q (q (q (w 0x1a942d285c10b8a 0x19ec19c88f30d8a 0x7457b81b10d46 0x2bc477b4077802e) (w 0xdec6878728810b 0xd8206dc67b0d72 0x1e743c78c3702be 0x36c362830b0eb6)) (q (w 0x7b416487930d22 0x15142a385bb0b8a 0x36e0bc801d002e 0x1e7406ecc371bfd) (w 0x1a8c06d86a4824f 0x2bdc44b81b10056 0xae03b8017003a 0x38445c58c850af9))) (q (q (w 0x742a2866f1836 0x1e4c34886c080ef 0x36e2dd81ed0592 0x151c3c98c3702fd) (w 0x18042c0415f8a8a 0x151c0af89fb12ba 0x13b403b80db09e6 0x151400e84bd09ee)) (q (w 0x5962b88f5e82bf 0x13dc06d84f313f6 0x17947ac417f897a 0x1a44166827105fa) (w 0x5fc2bf880b01f2 0x1a8432d815f0d8a 0x5c2a2854701b6 0x1dc27b84bd003a)))) (q (q (q (w 0x2f440158c9509da 0x7400b8af70362 0x16345f9857e8057 0x8445194077842a) (w 0x1e2402c83070616 0x36c6a0809c81b7 0xf242f38601153a 0x5c204840b083a)) (q (w 0x325403b809900f6 0x2a720afc547003a 0x168406d85a513be 0x15fc2f68601039a) (w 0x27402e89170bce 0x2640af837d1a82 0x151c00e8077002e 0x187c3ab893480bb))) (q (q (w 0x66c20e813b0ea2 0x13bc1bc8017153a 0xb2c5a0899d1622 0x16942de81ef1626) (w 0x1514015801d0a8e 0xc2c5194099839a 0x1a142b786c302ee 0xe7c4bd83770766)) (q (w 0x36e2a280170a8e 0x168404c8db50011 0x1cfa04cc01d039a 0x171c31083bd017a) (w 0xf1a0afc5a503de 0xf601e80bb0ace 0x1cfc58c83630445 0xf6225803c82ff))))) (q (q (q (q (w 0x2fc0798567092d 0x98463640f3953a 0x3cc20e8623080a 0x57c0bf803d1682) (w 0xc1c18583390d72 0x244c1e4805708f2 0x2f842f585ed000e 0x2642bf85e513fe)) (q (w 0x325403b878901b6 0x1742a2802b0a8e 0x15e00b801d0362 0x1e204ccc3f0c45) (w 0x57e05e80c1032a 0x57c6c789b30e91 0x7c01482cd04e2 0x107400185450a8e))) (q (q (w 0x18840af873e82ff 0x5fc2d085a503de 0x17b404c841d0856 0x72c64a83db0bce) (w 0xc5f0857f0ae2 0xde45a0417f8a8e 0x17402b817f06ea 0x740d880770f12)) (q (w 0x2a9202bc02b0a8e 0x3a7202ec005137a 0x16f401e85a10e7e 0x2c64519417f8a8e) (w 0x3cc20e8098836f 0x1ae40bf8b41036e 0x1c2c2bf85ed0c02 0x53402980591226)))) (q (q (q (w 0x36c1858479154a 0x15c7a5833900ba 0x5c0d880770f12 0xac2a3801d0a8a) (w 0x15942b380be80a7 0x1e42f386b9092e 0x5c2a3837907b6 0xf2079c01d0672)) (q (w 0x24b45a08b790b7a 0x35407181b701e6 0xac03b8789002e 0x15fc00e83390616) (w 0x3ce2a3800717c2 0xc2413889b30f39 0x2f8404e857101e6 0x17406d8053000e))) (q (q (w 0x15c3c98f4b0672 0x5c0d880770f12 0x15140158547003a 0xcbc7a540538f36) (w 0x7400b80530086 0x7c20e815e80a7 0x21146178c6b0132 0x1e5a00fc5450a8e)) (q (w 0x20343c7805788b2 0x1e3c02b879e80bb 0x64c6a881b3003e 0x1a141bb879b0a8e) (w 0x1b0c2f686010bba 0x1dc3c482190d8a 0x7cc00e80170362 0x7e2a3802b00a6)))))) (q (q (q (q (q (w 0x9841af82cb0135 0x1e6c6a881b30f1e 0x1e2400f830b05fa 0x7401581b100ee) (w 0x7e02981f30a8e 0xda43c4819f0491 0x14c0f9801f065e 0x742a381b100ee)) (q (w 0x14e5e8801c803f 0x6cc6a582cb00b9 0x14c3c4879b1aa2 0xc0c0f982150bba) (w 0x24a45ee83330bda 0x7400b801f035a 0x7cc089401f8056 0x1b0c5bb85ed1352))) (q (q (w 0xe406140538d8a 0x1de055878e80bb 0x13fc02e80999632 0x18441ba837907fe) (w 0x6c42b28567150a 0x14c18583390666 0x325400f8017003a 0x49a02ec5450056)) (q (w 0x1e3c3cd8ab709ae 0x2fd43c440ab8f26 0x3e406dc69119ca 0x151c0bb819b0156) (w 0x84406d40f38a8a 0x4ca06dc0f90616 0x36e07c80db0072 0x36c06b82110155)))) (q (q (q (w 0x329c2228a37092a 0x17404c80f30ade 0xc2c19983390362 0x151400e854700a6) (w 0x5c015801f192a 0x381c09e808480a7 0x2ddc1ba837917ba 0x295419787930c1e)) (q (w 0x151c00f80530086 0x1514015801d002e 0x151c0ad8304803f 0x204a029c545003a) (w 0x17676e87f11d62 0x2163ef8eb10fd1 0x7cc47189c11eb1 0x1ef45ee808500ba))) (q (q (w 0x742a3805304e2 0x196c36285ed0b02 0x151400f80170d86 0x5e40738b1880a7) (w 0x216602872a80bb 0x270461b87970816 0x1741e78ab706c6 0x16043ce878f0f32)) (q (w 0x1e4c2a387910616 0xcbc19c81b10a8a 0x2dbc00e80530666 0x14e0158017003e) (w 0x29ec0d88e690afd 0x7c5b7805314da 0x7e01580170a8e 0x1e1433a89b1156d))))) (q (q (q (q (w 0xccc0d8805d0616 0xcbc19c802b003e 0xcbc3c78017003a 0x37647924053803a) (w 0x1cdc2278eab0f12 0x174029878f0afa 0xac2a2854703b6 0x6c419c830b003e)) (q (w 0x7419780170666 0x3bfc3c44053914e 0x17614982cb038a 0x218c12782430611) (w 0x230c64f8c870012 0x387c79187890336 0xd8c064822f04da 0xc2c00f802b06c2))) (q (q (w 0x7ac029832f0672 0x26600e83330362 0x2ae1b08e1f0191 0x6c4029805d156d) (w 0xac00f830b0666 0x376404d405d803a 0x12f468f879f0d32 0x5dc58c8ca70ade)) (q (w 0xce400f802b00ba 0x7419783330362 0x1afc32d837900a6 0x74197878f002e) (w 0x15f40538df880bb 0x180435c8a4b0ae2 0x15141bc805d0bda 0x57202ecc95003e)))) (q (q (q (w 0x7ac09d81770336 0x26f424481171592 0x12b406f8973192e 0x35c41668e2b0bba) (w 0x29e2a282931362 0x1e7c064cc371d69 0x26412840d78f36 0x29c0558789042a)) (q (w 0x14c35c805d0c22 0xce419981b1065e 0x74015801f0616 0x4e45d48652814f) (w 0x230c64f825110c6 0x9843c48039042a 0x2a7420e879b0c46 0x5dc0bc8b19133e))) (q (q (w 0x17b435c8611014e 0xccc0d88339003e 0x14c00e832f002e 0x33c58c40a780ba) (w 0x267c2a040db82f2 0x37c06c89f3045e 0x3c4c04c81f081cf 0xccc0d8837b007e)) (q (w 0x7c0538a1901b6 0x74197833900ba 0x37645d64099802e 0x19642be85bd0132) (w 0xdec431800901ce 0xac19981b106c2 0x29c50c80db0616 0xcbc19c805d003e)))))))) (q (q (q (q (q (q (q (w 0xc6204cc017003a 0x462073cbad133a 0xfc0ae81371aea 0x3dc073899f019e) (w 0xd841bd8099000e 0x151401583330362 0x286406d830b00a6 0xce402e801f014e)) (q (w 0xfe00b801d065e 0x36c01f8db7156d 0xcbc053805d1432 0xc2c00e8339002e) (w 0x2aa01fc02b003e 0x26f45d787891b6e 0xd8c01e87a48133 0x1e404e8ac903da))) (q (q (w 0x151c6b882cd133a 0x8bc1b0403d8a8a 0x151404c83a5007a 0x1a746ee403d8a8e) (w 0x33c0ae821517a6 0x285c2bd8649007a 0x286406d837b007e 0xac2a380a70d7e)) (q (w 0x6c419c830b003e 0x7419780170666 0xcbc3c7805d00a6 0xfe1b3803d803a) (w 0x1e7c6fc80570f35 0x15e149892680a7 0x17ec10a80530f11 0x17b401f878f0b9e)))) (q (q (q (w 0xac00f803d0d8a 0x253a029c017003a 0x14c02ec3030c92 0xf4361801d0a8e) (w 0x1432029c01f002e 0xf3c34c82c1093a 0x1e4c3cf89210f16 0x151464a80998f32)) (q (w 0xc1c09e830304e2 0x5c01e86c30cb6 0x74015803f00a6 0xfe2158cfe8057) (w 0x1b1464a85ed0225 0xac0f98053002e 0x6fc02b402b807a 0x7400f803d0056))) (q (q (w 0x9c41498924803f 0x5c00e801f1266 0x39fc1b380988057 0x196c4d785450c1e) (w 0x2bd47908c951642 0x3afc09e893304e2 0x7c00b83370d8a 0x202200bc02b003a)) (q (w 0x1fcc40c881119be 0x33041fb899a803b 0xae0078e38803f 0x2eba01ec8270019) (w 0x127c161405390c6 0x25744e540578d36 0x2663378f19112e 0xdea053ca1b0a0d))))) (q (q (q (q (w 0x952055cbd519ce 0xabc0b840cf9a7e 0x1c03280f501b7 0x3ce021878e81cf) (w 0x1e5a089c0431b35 0x56e3c981179462 0x320aece830e79 0x3a7c402415f9c46)) (q (w 0x44a0bfc7c10ffe 0x37c18c411382be 0x57e14989851cba 0x3cba056c65b0159) (w 0x64e558855b0c36 0x358a0cdc51b0e19 0x29cc3cd419f9736 0x15d431f41b78f42))) (q (q (w 0x1b444c787210cc2 0x39720dfc3d1079e 0x7e463e41cf8512 0x146422f8a5a83a3) (w 0x67e10a819e83b7 0x157428884230e19 0x77620f84d30ab2 0x7c612d82e506c9)) (q (w 0xb0a0fcc1670275 0x26a4350420185be 0x7b422b4203842a 0x16dc6c042058356) (w 0x17aa106c59f17e6 0x2472108c253082e 0xd8210cc2e9099e 0x55c5a242238d1e)))) (q (q (q (w 0x814318415782b2 0x8a61898da882b3 0x190a120c1d30591 0x2d1449882438a06) (w 0x1bea124c65d04f6 0x1d9a12dc5110a26 0x3fc3da4187830e 0x18f460142658eda)) (q (w 0x1292134c45d0ae2 0x21dc3ce426d88ba 0x9fe5718b8484e7 0x175452d86a90c7d) (w 0x2d9c3ce4285879e 0xa66009879c851b 0xa6e3c7821b1cd9 0x147c6d4429d8136))) (q (q (w 0x1e3c00b87a10642 0x30a40bc84f70eea 0x18941ae869a8543 0x16b426582a3884a) (w 0x1e8428f83211572 0x1e6c3c8879f002e 0x15143c987750f1e 0xa861508c290a8e)) (q (w 0x3902151c5ad0545 0xd7c17182e70bea 0x2e2152c70d169a 0x5c3d083210a3e) (w 0x2c6461482a10eea 0x398455b40b98f1e 0x18bc3278e2b0afa 0x1acc3cd85ed0cb6)))))) (q (q (q (q (q (w 0x1e3422e89510d6a 0xc8428f8e1914b6 0x1dd43c887a10f32 0x5c2a3878f0172) (w 0x16941118d5e8543 0x1bac32d85790b16 0x1e5c61b81630d66 0x1e841cb83210a3e)) (q (w 0x2e431a87750f26 0x5c2a3878f0026 0xda2111c2a10b9e 0x15340068177045a) (w 0x3fc0c38de6845b 0x341168d9a830f 0x2c615422d8a9a 0x15340bb822d06da))) (q (q (w 0x15340068758845b 0xabe2a6800d1b36 0xa5462b8ca51769 0x3d24021878f04e2) (w 0x1e843c68b4f0afa 0x2c400982af045a 0x4e2a680431856 0x3cba058c54d0295)) (q (w 0x1e343d089090a2a 0x5dc1b6878f045a 0x194438c871c857b 0x7cc62b8271146a) (w 0x239467e857d104e 0x1e3c3d0878d057a 0x2c41b6822d0026 0x152a009c177055e)))) (q (q (q (w 0x329a058c00d0122 0x19fc728422d8ce2 0x10742a287c4855f 0x8cc0ba42bd8a8e) (w 0x4ea0bac2531256 0x5d40d84233815e 0x5d4095878882eb 0xaf2095c0f10466)) (q (w 0xddc2a2858114ea 0xa82119c547137e 0x15141198a570256 0x2c141578561083a) (w 0xdb42b28547137e 0x7d43c9412b8ad2 0x20b43388e508467 0xabc09581b10bfe))) (q (q (w 0x15942a389bf160a 0x1e84433878c8257 0x192452842af8f1e 0x196416385a285ab) (w 0x1efc0838c9705aa 0x15142a389c3073e 0xb1e1de85690aca 0x192461e8e5f100d)) (q (w 0x281c73a82cb0f12 0x151434382c70b92 0x3944095841d002e 0xef422a83f7192a) (w 0x3c6a163c5470a7a 0x6b415682b3145e 0xb544b682c685ab 0x15a429e8e51077a))))) (q (q (q (q (w 0x8ca163c12b0aca 0x4646548789187a 0x7bc09d813901d2 0x151c58485c90446) (w 0x15a41b6841d002e 0x1a944b68c951b9e 0x4ac2a282c70aca 0x32a408287888467)) (q (w 0x1e22082c0170b4a 0x41409c80191eca 0x32542d2856906da 0x4ac2b286a512da) (w 0x640208e708033 0x15a41b68223152a 0x25b422a83ed07ee 0x373c0958545058e))) (q (q (w 0x159411989f50a8e 0x4d4689813a8033 0x27d400c86870566 0x5c7288dcf0466) (w 0x6609585690aca 0x397c2f6861f0f35 0x10742a2854702ca 0x1a942d2865b089e)) (q (w 0x1fd400c85651ca2 0x64227841d002e 0x4162b286a50b4a 0x41400c822d1ca1) (w 0xcd419582228033 0x151c107805d020b 0x4ae19a8a7c80bb 0x1ec67981750f11)))) (q (q (q (w 0x20b440385690ac2 0x25b433f8671092a 0x10742a285470f22 0x17043138aeb0d46) (w 0xaf20b2c5650d4a 0x2bac0b28223105a 0x15a4352836d0c4e 0x3d403841658aca)) (q (w 0x17b472f40f58696 0x1e6c61f862482eb 0x2422116c5a50f12 0x17b43d08f5d0346) (w 0x5c2a3879b0c3e 0x196c35285a5083a 0x1e4c0b285650d46 0x1b422a41a38a8a))) (q (q (w 0x329c38b407380e6 0x94412985950726 0x29f40958231045a 0x151c2e481b100e6) (w 0x15a42b0841d002e 0x5946e786a50032 0x159435186710ce6 0x660d18d430446)) (q (w 0x5c0d588d90259 0x159435280190b76 0x662a2879302ca 0x1e7c10d84670191) (w 0x10742a3879b0f1e 0x292c4b685710f26 0x151400c80170d12 0x1e3410d8ab080e7))))))) (q (q (q (q (q (q (w 0x4ae3c780170f42 0x3bc1df8d130269 0x574096c1ad1a2a 0x1cc4b6812b0f1e) (w 0x1ce11185690aca 0x15c43cc81750d61 0x86c31f89570626 0x1e3c3d0878d0f36)) (q (w 0x10742a3846311f6 0x643ce80170f26 0x1ce039896d0a8a 0x1e6c064895f1bf1) (w 0x15c4064c79f0f42 0x15143c985471496 0x1cc5b1896d192a 0x4ae00b85690032))) (q (q (w 0x5963c68c1f0f15 0x10c095879d11f6 0x15143c9801900e6 0xdf40ce4073802e) (w 0x320463f879719e6 0x17b472f8799117a 0x10c3c783130d62 0x307c7ae878b0ae2)) (q (w 0x1e8420e863511f6 0x5c00c85470f22 0x30dc28284048257 0x17b40e982f91e5e) (w 0x94c067825503e6 0x1e84021878f0626 0x7d4679878900f6 0x643c6812b0f3a)))) (q (q (q (w 0x1e442a28793083a 0x5c2a38073137e 0xc4c0508af2819f 0x33c1b6878f0136) (w 0x1074095879d03ea 0x1cc4df87930ad2 0x1e4439e80170f42 0x151400c878d0a8e)) (q (w 0x4cc5b082d080e7 0x235c09440498092 0x30dc20240a1835e 0x147c00040cf9bf2) (w 0x3784283807f00fa 0x118c321827d080e 0x151c067879d11f6 0x1e8400c82ed083a))) (q (q (w 0x1e5a000c5cf002e 0x7cc73b8cf31d72 0x17ac77286270f12 0x3d742b88e5f191e) (w 0x151c3ce80a111f6 0x5c00c85450f26 0x2f4c3c4407d8f16 0x1e5c620807b187a)) (q (w 0x41e4807d1bf2 0x1cc20e85470b9e 0x1e2c39e85450f26 0x16942b88e768003) (w 0x151c3cd81b712be 0x5c3d0841d0a8a 0x16940d9805680fb 0x1e4c2a38e770b46))))) (q (q (q (q (w 0x1a3202bc37d0a8a 0x88c2d08bbd03aa 0x22a402b858117b2 0x1e2403e828f06da) (w 0xdf4203807b187a 0x8943998c7f0f2e 0x1e7c3c580010f32 0x1cc2b4841d0a8e)) (q (w 0x1e4400c85450f26 0x28e44b940018a8e 0x42c08380091106 0x11244b680f10092) (w 0x88c2b485650ac2 0x403982930086 0x25a464b8e2a8093 0x5c18c8b23020e))) (q (q (w 0x88c02489bf10d2 0x10c03980190a8e 0x1aac2ea40498002 0x1a641b083cf0ae2) (w 0x10c3c78df902be 0x60c0dc857c80af 0x2ffc3ce815f00ae 0x1d6c0c6815d099e)) (q (w 0x5c39e87a10f3e 0x10c3c785450f26 0xd8c12f878880af 0x3bcc093830b03a6) (w 0xb3446782cb01f2 0x9c4021878f0a8e 0x15143c984630c86 0x37c4093407d8f3a)))) (q (q (q (w 0x3c4c09680f90866 0x15942a38a2f059a 0x9c47ae85710ad2 0x5f43c984630c86) (w 0x5c3ce88fb00fa 0x151464a80570092 0x1e3c03980190e7a 0x49a000c0010086)) (q (w 0xb341cf80f9108a 0x1744138844b145e 0x23ec7ae85710f42 0x422780190f3a) (w 0x15143c980170a8e 0x146c1158a468093 0x3cec35886230c3e 0x1243c582751772))) (q (q (w 0x1e7447d85d1150e 0x1e4c3d0879f083a 0x113c653847b0f36 0x5c2a280190002) (w 0x17b472f89088093 0x1e84000844f0a8e 0x39dc2d74057802e 0x188c30f8c050b4a)) (q (w 0x3240fa857100ae 0x151c3c9879b0092 0x6420e80170a8a 0x6000844f192a) (w 0x66231865d0c7d 0x12628d85f30d5d 0x15e548867917f9 0x79c13d82d30309)))))) (q (q (q (q (q (w 0x1f62bd814e80e7 0x1fe26c8f2d14cd 0x1e72050c2890f39 0x19e43ce40c98ce6) (w 0x49e33b879c819f 0x1e72094c57b0f39 0x18d42c0412b90c6 0x4ce324879c825b)) (q (w 0x1e720a7c63508ed 0x19c43ce417588e2 0x60e14b879c82fb 0x1e720c2c2950f39) (w 0x18d42bf419d9126 0x6de4b8879c8347 0x1e720dcca0b0f39 0x2c743ce41f59496))) (q (q (w 0x8b65e6879c8437 0x32f2119c6351491 0x2f8c3ce42898c6a 0xa5650a879c8527) (w 0x1e7214bcdb70f39 0x2eac3ce42bd9592 0xb5631a8b96858f 0x1e72171ce110f39)) (q (w 0x2a643ce42ed964e 0xbf673f879c85e7 0x1e72180c9f90f39 0x394c3ce43079bea) (w 0xc3e7a4879c8613 0x1e7216bc2d70f39 0x22dc3ce43158bee 0xc665fe879c862f)))) (q (q (q (w 0x1e7218ec6351479 0x2c343ce432395aa 0xcae31a8cf68653 0x1e72196cd990f39) (w 0x38243ce40118022 0xcfe5d1879c865f 0x3421a0ce190f39 0x25cc3ce40d18c6a)) (q (w 0xd2e31a88e28693 0x1e721adcccf0f39 0x22943ce435d9836 0xdce78a879c86d7) (w 0x1e721bace950f39 0x18d477b437995fa 0xe265c9879c8703 0x1e7219dc33b0f39))) (q (q (w 0x18d456e438d990a 0x7631a801c871f 0x1e72025c04b0f39 0x1e8c3ce4115822a) (w 0xbae175879c8727 0x1e72035c06b0f39 0x35c43ce406980d2 0x26604c879c872f)) (q (w 0x1e720e7c1cf0f39 0x14c3ce40ab8156 0xe6631a8b1480a7 0x1e720afc15f0f39) (w 0x241c3ce439d971e 0xa86150879c873f 0x1e72111c2230f39 0x4143ce40138026))))) (q (q (q (q (w 0x17602e879c820b 0x1e7202bc0570f39 0x7dc1b3407d80fa 0xedc73241f79c1e) (w 0x345a1d0c4bb0742 0xeae36286c30c0e 0x5c21d6cae31401 0x34aa0a9cbe702a6)) (q (w 0x10c473941718b4e 0x156418685110767 0xede1b283610aba 0xef63e087790ab1) (w 0x15ba1dfc0011539 0x2ec037899f03f2 0x13dc10d40bb8072 0xf161388da283f3))) (q (q (w 0x336a1e4c1290711 0x68c55d43cb88ba 0xf463528aed0b72 0x156a1e9c129033d) (w 0xfc420d43d78a2a 0x386c20a8d2d0c26 0xf6e04882550882 0x221c00b83471851)) (q (w 0x182474843df82ee 0x82472543df87be 0x69e0d581a68413 0x70e16081c3057d) (w 0x2dea00ac0151855 0x35f43c984bd01f2 0x5dc1ce81251a2a 0x368a1cec3450076)))) (q (q (q (w 0x36f422e846311e2 0x143c1ce85fb0d6e 0x2a0c01d82130f26 0x14e46cd81771856) (w 0xed4058841a873b 0xf860588254876b 0xed468a43eb801a 0x17ec30483dd0362)) (q (w 0x84c29b86e9000e 0x2a0c7a385390076 0x18a461c8d1a876b 0x5dc7a383b5127a) (w 0x14dc61586e91506 0xe761ce8d9b01d2 0x6c21dac06d0185 0xec1ce83b51e62))) (q (q (w 0x30ac6cd8a830dd2 0x5dc2c4853702ee 0xdec01d8f4e873b 0x181c3c143b58dd2) (w 0x131c5bd8da287db 0x3e451381090f26 0x3b424284910786 0x34643ca817b076a)) (q (w 0x1b241ef83ed00f2 0x14003839d1852 0xcf46cf407982ee 0x122c249836f0276) (w 0xed401d805081db 0x5ec07686e906f6 0x5dc36483ed0f2a 0x1624028cc2907be))))))))) (q (q (q (q (q (q (q (q (w 0x2c6c0fa40ed82ee 0x15f43cb86b70f22 0x1e4c74c86331c36 0x12f455384e90782) (w 0x1ba429c837b1b36 0xdbe0288c2b0a6e 0x23c6528f0b0139 0x30c060816700ca)) (q (w 0x366c374803b06de 0xdec03c81771856 0x3b402885370a72 0x1e61a188dc80a3) (w 0x246a047c5b906d5 0x1e46cd40ed898e 0x59e0bc80798a6a 0x26321b5c12316f5))) (q (q (w 0x1e4c5e8878d0282 0x1e428787750a8a 0x5ec3ca414182ce 0x1e603c814102cf) (w 0x30a20a0c0170d91 0x1e40a080171696 0x3dc06c8c028283 0x36624a82b30eae)) (q (w 0xe2a07bc65b0789 0x96c382817b88c6 0x3c041f480be8567 0x7cc5fd82be86df) (w 0x9ec49882fb06b2 0xe2e07f8b7a86b3 0x167a1cec2150259 0x992106c20d025a)))) (q (q (q (w 0xb040c38de710aa 0x99637e8802830f 0xe76367839d13f9 0xed645989590fb9) (w 0x30aa1e1c51f1319 0x131c25243c591da 0x1a8c3ca87930f3e 0x151c5ed8475090e)) (q (w 0x152406f845d01f2 0xf7e659882081bf 0xed61da88b30f75 0xfa66238b430f41) (w 0x1863cd80610f1d 0x2172008c14f0021 0x3fc100414f95be 0xd8c24086688403))) (q (q (w 0xfb62f7895106c2 0x16c21c6c38d0af9 0x6cc1be85870b4a 0xb7c10089db0d36) (w 0xb7c3c542018eb6 0x1e7c25e8eba87e3 0x20f412b885f0aba 0x80212bc7930f2a)) (q (w 0x80634587931866 0x31721fbc00b1a0d 0x117417643f9977a 0x14321fec98d0a12) (w 0xbb21ffc13d08ba 0x1e4411283ff0702 0x16a1ffc13d0a8e 0xff41ff850f15ee))))) (q (q (q (q (w 0xc2c38943fd827a 0x2fcc0d843ff9e4e 0xf4c10a82f318ee 0x17fc74742f38252) (w 0x100611681f487a7 0x584202c1850011 0x1026196814c880f 0x15602f80551b15)) (q (w 0x152a02fc3311c79 0xa5c441440d8532 0xe8636d83a0852f 0x1852210c5210eb5) (w 0x1e3c03c804311f6 0x1d6c41889e10ab2 0xdea03cc50f0f3e 0x16fc5ed817582ea))) (q (q (w 0x32439288170d46 0x17045778b048847 0x15bc2e28bc4884b 0x88c27b84278d4a) (w 0x5760ae878e8857 0x30c01280650139 0x25e42e283c70182 0x15bc0be8533178a)) (q (w 0x962a380010d46 0x27402c80e71731 0x1bc06180bf0066 0x942af84ed12ba) (w 0x42a3822302ba 0x36846cd8da102ee 0x39d43488f32804b 0x1e4464f897b136e)))) (q (q (q (w 0x12f46cd854702ba 0x946d082990f26 0x33b40a380ca8067 0x30c1d281690612) (w 0x327c4bc85c5078e 0x15bc0ae8533178a 0xa6400085470446 0x1a8c0be81ad02ee)) (q (w 0x368401280331b36 0x2c41e28096804b 0x345d382551952 0xcc000842a8067) (w 0x7bc09d813901a6 0xa641b6819d0d4a 0xce01281770356 0xe4048884b0181))) (q (q (w 0x340bb840d0296 0x9401984f109ee 0x7d41c68204804b 0x3aec04582e309e2) (w 0x51c05940338532 0x26da02cc30b100a 0x35da04bc1c9157e 0x212c1d18ae907e6)) (q (w 0x27627c84f10122 0x327c0488cfb0d4a 0x95c00680970072 0x34012803319fa) (w 0x2412019c40d0532 0x9140d581ad1b5e 0x7ac0e3809d1662 0x9545e986a505c6)))))) (q (q (q (q (q (w 0x103401281ab19f6 0xce00680330612 0xa64058802504ad 0x103401984131d86) (w 0x88c0c8842a8067 0xce01980011156 0x25e07c82cf0d21 0x16942e28bc500e9)) (q (w 0x88c64a80010d4a 0x6140af80f480eb 0xa6407c8691059a 0x88c00b81ab035a) (w 0x159c2af8f33013b 0x1e4c03a84bd045a 0x325414c80330afa 0x73458b85a08167))) (q (q (w 0x15c44cc40c38b76 0x33f464a807515ce 0xa642a385bb002e 0x1d600b8cfd0166) (w 0x16943cd8d4f0fe9 0x1d41b685670d4a 0x1d600b8cfd192a 0x32e2059c001084d)) (q (w 0x2ce2a380b3097a 0x157c27681330139 0x25c0f6819d0d42 0x2cc07c8691059a) (w 0x33d411180330356 0x19a04bc29900ea 0x2c1464a86a50b4a 0x88c04b8567032a)))) (q (q (q (w 0x1cf2033c2990f26 0x30ec3cb879b0e9e 0x2760ce889c812f 0xd9c0cb856706a2) (w 0x5c0d581ad06da 0x3b0c04b8c948167 0x3a2c3c980b30f12 0x403a8cf500ce)) (q (w 0xa6412b40678532 0x6b4537886480eb 0xae401280750356 0x3ba203ac36700ce) (w 0x13f4241827304e2 0x12f42e2830b077a 0xb8c2918bd10686 0x9403a8ebb0116))) (q (q (w 0x1d614c803300ce 0x19c1918cad05c5 0xd7204bc2990066 0x1eaa059c299045a) (w 0x1eaa069c361030e 0x3b02073c7d31c8a 0x39c70f876d05b2 0x6ac0d6879301a6)) (q (w 0x3bfc5f540d38b4a 0xca4128878901a6 0x1774185827105c6 0x120c4bb82fd04e6) (w 0x15c403a80250916 0x25c5ae80ab0166 0xa6401980671a3a 0xf0417140979d76))))) (q (q (q (q (w 0xa6475d809709fa 0x100204bc0670066 0x3bc43d740ab8532 0x1e54012802e81a7) (w 0xbe04b87a100ce 0x5fa073c0970f41 0x3d63c48beb139e 0x9840bf8ab10e75)) (q (w 0x1e245f580f51452 0x67415e8e750f42 0x940d58299160a 0x25c03a80670066) (w 0xedc3ee40f5805e 0x1f2c40e8ac505b2 0x20143b987dd0f72 0x5a616c8af28297))) (q (q (w 0x1d9c3d787d10f82 0xa640a589cf02fb 0x132470a876082ff 0x5fc0be87930e76) (w 0x196c58282990296 0x1d943c9414b8d46 0x124372417d8532 0x1db42ac8e851476)) (q (w 0x196c0f0817d0ec2 0x145414c87930d46 0xcc03a802f160a 0x2720bec0e7004a) (w 0x327c14d409d8356 0x2743fe85ef00b2 0x2c143ff88550f12 0x1d9c3d787d105b2)))) (q (q (q (w 0x3d40a580e702fa 0x25c01786a30cb6 0x94019806700ea 0xf7c30e87dc804b) (w 0x34c16d881d100a 0x1e4c2638ea7139e 0x1632017c0250532 0xce6478bd3082e)) (q (w 0x1660ee81f10da9 0x15f41e08b550c09 0xb8c75d88710132 0x1d6045804b0712) (w 0x15e02b81270631 0x102c05180a506c9 0x23d2045c3cf18fe 0x141c286804707ca))) (q (q (w 0x132c260898f0816 0x1bd41ae404788c6 0x2665de832e812f 0x20041e9841704a5) (w 0x7b4164409d8416 0x15ba069c6a5014b 0x79c06640e78322 0x36e2066c36306c2)) (q (w 0x52e00380050292 0x25a0b1c6c702c5 0x15f414c80130166 0x25e14b83488027) (w 0x2ce34c80f70581 0x31ca07bc29906e5 0x6b406540118022 0x5f614c830e8197))))))) (q (q (q (q (q (q (w 0xb3a0bfc1ff0af9 0x30c43d0418783ae 0x1e240cec73d0f1a 0x1e845598774838f) (w 0x3cec3cf41cd8f1e 0x1e84114879e83bb 0x6e44f98bda83c3 0xc2c1b041e78436)) (q (w 0xb0431d84a483db 0x7be16f80ff14ce 0x7c60e9809104a9 0x1b40ca8d0912c9) (w 0x1e5c619891a832b 0x7fe3cd87930f3e 0x151408581fb059d 0x6340ff41fb8a8e))) (q (q (w 0x10c3c7854503f6 0x3b844e1818c83f7 0x1e6c18982550f12 0x75c07987a10f1a) (w 0x7ee6a0801703f6 0x7fe619818d128d 0x1e4c000879f1386 0x91607981fb0a8a)) (q (w 0x7d20ffc1ff0f3d 0xddc32d865d0ae2 0x16942e586b10b16 0x94646586310bda) (w 0x1e5c18981ff139a 0x1e843c78c370f3e 0x5c2a380010086 0x9140fd85450f26)))) (q (q (q (w 0xc7c17386cc83f7 0x9165df836306ca 0x4e20fdc1fb0f19 0xe640dd82230322) (w 0x13dc51782cf10a2 0x10c4e18e510216 0x2a2085c1fb000a 0x356c0d8819502ba)) (q (w 0x30dc3cb858f0b4a 0x3b8c00080050f42 0x72c0fd85450f26 0x151c00b80430366) (w 0x3a9417c40a98216 0xed470b81a30702 0x10c3c680030446 0x151c2a28793002e))) (q (q (w 0x1e340dd80a88397 0x61c16787890396 0xdac55840a9909e 0x1e843ad8115055e) (w 0x1e243c6879b04c2 0x1e4c00b85470086 0x15c407c810b0a8a 0xa42d085b30b46)) (q (w 0x9540fd80a9004e 0xa605480271a82 0x7ec0d88e3700cd 0x157c155816e830f) (w 0x1fdc4a28d93145e 0x5be0fd8ee3115a 0x61c0ca815d038d 0xa465481cb02de))))) (q (q (q (q (w 0x10c054801b004e 0x3b8c00b8001000a 0x6e021878f0216 0xb2a014c8fb1d61) (w 0xb2401440a983ae 0x75c00d80a904e2 0xaf42a28793002e 0x1e4a014c01b03ae)) (q (w 0x9c15e80f901ba 0x151c014801b0a8a 0x17746a888ee804f 0x25c0d9857d03e6) (w 0x10c0db815f0446 0xa400d85450002 0x9c16740a9804e 0x56a085c01b1b76))) (q (q (w 0x151401382d104e2 0x3d12013c0290152 0x56e05e84e3046e 0x91c12581f3187a) (w 0x6c00080050006 0x8ec6b4416f8a8e 0x1e3c05e80c11dfa 0x2f62a38001187a)) (q (w 0x4002800302b5 0x34ac3cc40c18036 0x1cfc31885a502b7 0x2f412681f30182) (w 0x6cc0dd802302de 0x40218797004e 0x42c01480a9047e 0x151c001810b04c6)))) (q (q (q (w 0xa405481a30036 0x6c6f587888037 0x2ad432d83ca8037 0x13417b40239072) (w 0x3a4c09a402785ea 0x1e7c3c5879309d6 0x5dc5a28931131a 0xbdc13883068053)) (q (w 0x315469e80f10052 0x1e3400387a10a2a 0xa63d0878d1d9e 0x315469e817706dd) (w 0x1362a68c2b194a 0x1e2a054c3850815 0x1b1402d40bd8222 0xd3c3c540c18a1e))) (q (q (w 0x3794672800c8217 0x2e2429084211242 0x33341b287231a32 0x145c1b183110f1a) (w 0x15141aa87950eea 0x4425d41118a92 0x2a0c29b84e90772 0x68408780ef0f7a)) (q (w 0xa1c0d68549031a 0x2e1c29c827e8023 0x4404d410f868a 0x4441b28355021e) (w 0x31e2a280c68023 0x31c35280a51831 0x1e542a48b890e46 0x1e448e40a58a8a)))))) (q (q (q (q (q (w 0x2943cf818d1062 0x1e542a4840d0106 0x1c8c5d240798a8a 0x1e7c68c88750f36) (w 0x1e2c08589190eb6 0x1e5400881b100f2 0x18b2008c5490a8a 0x189443084bd0b4a)) (q (w 0x1e6c39180839e0e 0x15243c88011096e 0x24da008c5450f2a 0x145c3ba86231102) (w 0x1e6c391855b0a1e 0x36bc3ba40a58d4e 0x156c2ae85171062 0x1fc3ad40c78f2a))) (q (q (w 0x6c41b6833d0332 0x17542b987970e6e 0x1cf42f68799044a 0x1074214882f1d1a) (w 0x1e2c3ca8791018e 0x2e2468c840d0086 0x1e3c05280c7896e 0x15143ca85490022)) (q (w 0x1dd444083668023 0x31c391855b0a2e 0x29635387950f1e 0xafc0e185850c81) (w 0x3282063c27505a6 0x90c17b410b8296 0x42c3c6830d04ee 0x2d3414f80c70f16)))) (q (q (q (w 0xebc12d870d0dde 0x1b0c2f6865b0c3e 0x143c28885130182 0x3c1c666855b0eea) (w 0x9843c4826b0f2a 0x1a942e78204818f 0x1e43c58ab700e6 0xd141b081b10f1a)) (q (w 0x1dd418583470672 0x3c1c66680c7097a 0x1c8c10e82610f12 0x1e543c8840d0f36) (w 0x151400880a506aa 0x134438340c78a92 0x9bc15386f70d32 0x8ac20f87310dc6))) (q (q (w 0x42e1aa8921156e 0x8942f686390ba9 0x1a5c74886f90f32 0xc2c0f481e307fe) (w 0x1e543c88ab70216 0x1e2c2068b890c2e 0x346405283551242 0x1ec613410b896e)) (q (w 0x7cc11f82530216 0x17b43ad8edd001a 0x3a4403f8799044a 0x1e2c55b830b07fe) (w 0x2e2405287950f22 0x1e5a03fc4b71a32 0x17540f985731112 0x22b4748410b9dba))))) (q (q (q (q (w 0x894085410f9a7e 0x43c2f685fb0f32 0x1d6a085c4b71712 0x1e24006825900b2) (w 0x1e40d8829f0216 0x12dc05287950f22 0x44063807f081a 0xeb2008c5490a8a)) (q (w 0x5cc79d401f803e 0x20bc25e89d680b3 0x1643cf83d70ab2 0x1e546238549081a) (w 0x4600887a10a8a 0x1661a28a830755 0x36aa03cc13d18cd 0x143c48e407f83e6))) (q (q (w 0xb841538360814b 0x2f2c63740c78cda 0xa2c6e883048217 0x43e00281771912) (w 0x3a44ad806f0425 0x6c46148c2b0072 0x5dc706810f06d2 0x15140068c990022)) (q (w 0x327c04681b0821f 0x5dc6148c2b0012 0x5dc1b4808d801a 0x43401881308223) (w 0x3224614800901de 0x440bb8111002a 0x30a200ac10f0a8a 0x4400a8aa91daa)))) (q (q (q (w 0x4e200ac545001a 0x4d2018c10d0062 0x12f401880090212 0x20dc09a410d9502) (w 0x7c5a2879e821f 0x11bc24881090742 0xc429d83130012 0x14436d8ead0f42)) (q (w 0x1e346158177081a 0x4446e878f002a 0x7e2a4850f0a8a 0x143c00f810d0f35) (w 0x3bc615879102ee 0x4464c88dd1852 0x43a00fc5450a92 0x54c038806f0212))) (q (q (w 0x540bb80ef003e 0x151446e8c2b1852 0x9740d8401f8022 0x30a40bb806d00de) (w 0x237400f808d1856 0x14ea018c5450022 0x2a0c6c5813d0052 0x3a40848a050076)) (q (w 0x5401881531856 0x30a400f808d02ee 0x15140088c9911ba 0x93c17d80bc8053) (w 0xfd411e80bf03e6 0xe40d8802907f6 0x54c502813d01c2 0x42407480311b16)))))))) (q (q (q (q (q (w 0x5dc206801f011a 0x1e346158c290a92 0x542a2800d11ba 0x3c41bd40158022) (w 0x5ac07283f50076 0x224510804d05fe 0x30ac00a800700ca 0x440bb88dd1852)) (q (w 0x562a2800d1932 0x2a0c3cf8b450f41 0xc2c17f803b0d46 0x103400a82330a1e) (w 0x22461480650a92 0x151400680111856 0xa60a0853e803f 0x7c044882306dd))) (q (q (w 0x1034014836d1856 0x3400881770a92 0x6c200fc0070a8a 0xbfc0b6803901de) (w 0x19404481771442 0x2244958c291856 0x151400680111856 0x5dc1b6801f002a)) (q (w 0x9243cf401f8022 0x22443d0878d0f16 0xac41a283311afe 0x3684614830b0552) (w 0x442a4840d002a 0x18bc2f840298a8a 0x8e43d080af0a2a 0x20dc0d88f371256)))) (q (q (q (w 0x49409a8039097a 0xa4046810901d2 0x1e4400f800d02ee 0x546d08c2b1852) (w 0x442a285491932 0x543ac8d9a802b 0x462a280111932 0x368a00ac91b0f35)) (q (w 0x1e5200fc8f10192 0x6cc16240298aae 0x1bc06d8b988063 0xee32d8b428073) (w 0x8ba026c04f0add 0x6c2028c2e901e6 0x1c7c2ae406585d6 0x1c6008879280df))) (q (q (w 0x1a8a044c29118b5 0x44550408d9c4e 0x2f6008854a815f 0x66a057c0af0f29) (w 0xb9417082290daa 0x15c450940db86c2 0xc4c26b879a81c3 0x1e3c06e878d0b66)) (q (w 0xb3407c808d0f42 0x6bc35286a31d8e 0x151c00b84bd035a 0x1c405780431602) (w 0x374384810a811b 0x2f1c11481210a36 0x1e3c3c68ab115e6 0x151c00b84bd0f42))))) (q (q (q (q (w 0x133405780431602 0xc0a072c0710986 0xf0c1078775177a 0x224633813d0702) (w 0x39406987a10362 0x151c00b84bd011a 0x2bc038801b1602 0x9ec714408d8eb6)) (q (w 0x2c043c6878b08c6 0x4404687930d22 0x39659f86a281a7 0x38a41c3827d14d1) (w 0x1e442318de10952 0x443c985470f16 0x319c16a81b081d3 0x3742318e2904e2))) (q (q (w 0x34c074813d01ca 0x151c00b84bd0986 0x2343c986911602 0x2363ad80af0022) (w 0x13a069cd0b0d45 0x151c08f80dd09ca 0x12f400081770ade 0x2bc008808d0f26)) (q (w 0x36a046c75b1602 0x1e3c0d883130442 0x1e8403380430436 0x1c0a06dc78d002e) (w 0x266417885770a36 0x266c67a8e030f36 0x331a074c7a10b06 0x5a43c7821b032e)))) (q (w 0x36c3c583410eea 0x5c25e87a10f1a 0x19c03884c3099a 0x36e057808d1602) (w 0x88c0d8888318cd 0x10c00d821b0dba 0xf180ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1843409),(5,102816082436129),(6,15033811097),(7,222655064268806),(8,215),(9,9187532517471649800225),(10,1080930437935333432),(11,2072801),(12,563016481593114711),(13,15100993671),(14,72544183289049816310349874),(15,1121511768084078706),(16,584378731273543599210492444832),(17,559585471969401838981364768847),(18,16711491698),(19,32989308665867),(20,123151477047376),(21,4206317070397554778118),(22,824258249356419210),(23,41875550200184899151939552789740134432),(24,91812912316438),(25,129207784399023),(27,1121528813870391449),(28,557139516162480238034152538257),(29,1103450635766685788),(30,8486511180289892745369),(31,508966136822898705),(33,1581239),(34,72846082427810885567455377),(35,299616249408288248837649350662),(36,68727262289997),(37,1139547609687761010),(38,1013428677374443680),(39,15101305032),(40,9150449835259397087257),(41,71031291772857637833588850),(42,56825823015510043947835531),(43,9150643533480057020530),(44,1139543210299138205),(45,16913268829),(46,9039963065737721258098),(47,842272646657949843),(48,9150666030035836985376),(50,9335043399329470808178),(51,136904298537074),(52,9002880405514828873842),(53,1139531664151781490),(55,8891875632415135694880),(56,86),(57,2332739567355529043142499535036462),(58,9335174024062448279666),(59,1080969473349353504),(60,102816283992091),(62,1121525515335147634),(63,6899906534668695191595),(65,34155733432794979099869216),(66,4243233078742872367119),(67,517967839056322615),(68,9298280512273448853638),(69,3947959054631675822097),(70,10201489497),(71,9335174024612338540658),(75,842273747042017394),(76,6899906534668695027826),(77,136352328237113),(78,132506923163821),(79,4543735174600477716932271952494728),(80,100617462112370),(82,76469022621574281231269920),(83,76171182131347190669082706),(84,463918595677175822),(85,134155586969714),(86,1135030811424104563),(87,15033630809),(88,1008923974544007311),(89,63473070155292609173970966),(90,846779545692635279),(91,481939041500487727),(92,12886179873),(93,557135888056761243597829972110),(94,1835214),(96,129757406003293),(97,9187518997882849386665),(98,5111761502371623761037694004224070),(99,921064870356476523059909754905),(100,136905640812658),(101,1053967119858131113),(102,282269976215510471314017435680),(103,134704470073458),(104,9298276019114752237646),(105,9187537013379595411631),(107,9150666050928168943703),(108,1103506163989913714),(109,837753099547574297),(110,1035941171711107094),(111,14161666199),(112,128108339191878),(114,1121515067021893786),(115,8302025743848535466137),(116,5111783784082925507947647411486779),(118,4464621029226963460152),(120,9187491977383321722994),(121,1499200),(122,136901479964786),(123,124257364779122),(130,1013413832557961330),(133,14906009643680916734001),(137,1008920128266493985),(138,8523323605839283765295),(139,1053968764360122418),(147,139104664068210),(148,129208120270962),(149,842271545871089778),(150,15705333875),(151,544759209186050273497125691537),(153,134705409581170),(163,6936818041062914310258),(167,132506923581645),(168,128104312660038),(171,4612231017206433161243),(172,8892384600202501546153),(173,1053905541703458854),(174,105563317993505),(175,1017931176080760946),(176,124259109585010),(177,309512817513543168349077323782),(178,837769594034610263),(179,123155772538913),(184,4464630041924447559718),(186,950371684984184946),(188,105563586494497),(189,98531697509144777277947976),(190,1017914133046304882),(191,8892366596250828980399),(192,508960088569372701),(193,102816350888050),(194,100617327632498),(196,8892267458776789426201),(198,136349642924089),(199,8634004071385952239708),(201,37783101264017565820608544),(206,9297996761849504587808),(207,9298240006267967332527),(209,15436898419),(211,1035930730847658157),(212,222104838832168),(218,1135035756072149085),(220,1121511768218574962),(223,2535585957496128462483372611092486),(227,9297996778347480752160),(230,9298023790047559802912),(231,8338892192254436458610),(232,2535600817310994151401200980156456),(236,1058470171071865002),(237,563008783132565583),(238,1116961434783023196),(240,9298131856645998256187),(242,35364179619045444489150503),(243,1121513967241830514),(246,103908211359776),(247,4464630028179209642009),(248,1040445325658415249),(250,1099002568255373426),(251,136905372786881),(252,1121520014421336178),(255,9150670542429544439873),(256,117657945710647),(257,9187537022175688433839),(260,113811198943371),(262,72846303991427043289276531),(264,1058470171138973866),(268,76472675203001115532853273),(269,136903694655602),(273,123707944304754),(274,15704121419),(275,9039746863817274048646),(276,9187451394952520015931),(278,124259378307186),(288,1121523313359118511),(290,14315236417676849315872),(296,337600155644428086393378467011493913739324),(306,1135043460572577885),(307,8670811983985437507616),(308,97863179329587),(310,116004383023126),(320,34456378341592113233592338),(321,508942495175229478),(322,4612203991214984937551),(324,76171514195260711850270835),(326,842266599142613106),(327,136354542829625),(329,846779544618819698),(330,1098981675721973874),(334,9150666030035837780000),(336,1053966020749000818),(337,36574175403863393710907425),(338,2535600816101219664450747850260532),(345,284757040223124869720102781000),(346,846779546229506199),(350,102816619479154),(355,76171477274727327368290418),(356,136901748514982),(363,9003029023752843591794),(366,842270998598623371),(374,1121511768487010418),(376,4612194984015327518779),(377,8855495628299160641650),(384,1121520564311597170),(394,124257498996850),(395,9335133493863080435826),(398,851282596436689011),(402,1058470171071865005),(403,102816619348082),(405,837770147750289523),(406,124255217016946),(407,6936818045460960821362),(413,1121528813870391410),(415,6936818041063652671602),(421,6936818044912748806259),(422,123151208546336),(428,433321934859523318918655778842),(429,8670816494188309299314),(439,515035952750991587235421364366),(442,73752629421246646180028530),(444,68312463232980814893826162),(448,1053955570220589082),(452,134155587002482),(453,517962341498150937),(455,9334894774494520754291),(456,7674777890850203615367),(457,9334894770645156020338),(458,544751652661722347974299893793),(459,842273747377660018),(460,1103484175300837491),(462,8523328109992760893555),(463,100617461874802),(472,130303873360038),(473,34155733450810477121011761),(477,8855446081008154804368),(479,1013430876128878737),(481,563013181178617882),(484,1099007517198622834),(488,5111783785292146880856301776625779),(492,1058470171138973835),(493,623994626214472011643174092945),(496,8265105211560545165457),(497,53331481591834),(500,1134970885355954273),(501,1008923975416488081),(502,309521281802300121991927529504),(503,121509860958346),(504,100063678767129),(507,1008909132612771873),(508,842272098110210205),(510,9187532493836646572119),(514,824257147361607794),(515,8338887688651923308658),(516,1017899288095703154),(518,15034073202),(520,1117025212632195239),(522,132506990534801),(528,1117015863091494944),(529,75264524565536677257715826),(530,1121528814138826921),(535,1121528812863389868),(537,842272097640358027),(555,1053944579131539622),(565,837732756368056358),(626,136904701575369),(659,1098993770350174322),(670,136904768757913),(673,138553297805468),(718,12953428139),(725,3837386685927263756335),(744,1116961434782851122),(751,71637525718743957326094478),(759,563013732679901244),(773,1121528812595183789),(782,36574175444400737622622240),(810,292766964819165209),(840,117659959230487),(869,216055242899462),(871,1040445325121503367),(872,222652312666118),(873,224851335921670),(876,4464580493531110973495),(878,102816619585650),(879,3318049),(880,3350817),(882,1837521980254511180),(885,3187043),(894,1135043453593067613),(900,222656742391880),(902,224306009833544),(903,1824024375511933004),(908,1121528812594897041),(913,131955220553809),(921,481941790816600143),(922,1008912429940408353),(963,138548934877277),(990,1139531664017686696),(993,8486339991271142645818),(1024,1085496716638412973),(1035,115461405974642),(1043,1035927981598785704),(1052,544999334170386520),(1053,1080943081916432416),(1057,1117024664621293736),(1060,128656485195914),(1061,116562259992721),(1064,100617059246215),(1068,129204092354606),(1069,824256596061913175),(1080,139104596893867),(1084,1139543212648317130),(1089,102814874558598),(1094,136345952133207),(1095,136354474958935),(1100,12953542829),(1102,129205167055014),(1103,1062978718233223343),(1108,1085494517078286505),(1109,15101075609),(1111,1044962120432017583),(1112,1040432130981970062),(1114,562985690770702365),(1117,128650578813027),(1122,113812004266123),(1126,100617059377294),(1127,102816619372691),(1130,138553498763357),(1131,129206173802669),(1133,481918149437284378),(1136,846779546229506194),(1141,76171477306278366437277864),(1149,138555109056627),(1151,50780788071051228687237254),(1156,131957099831405),(1157,132505379938511),(1160,3800470679781707800623),(1164,544971292731113504),(1165,544997684231733304),(1166,76472675203001665288863776),(1173,103915594293390),(1186,1121515066753458342),(1192,563012083009683516),(1194,1085494518957596873),(1198,136904298930380),(1201,136904768684149),(1217,1135043461982658740),(1219,100617461899411),(1220,563016481593032760),(1221,1135043459431538720),(1222,63228093325338),(1223,3099408829990284967942),(1228,1135039063196975183),(1229,136905372786896),(1231,123709622419609),(1232,16174940265),(1238,62871522074282909435568268),(1255,68725987016736),(1260,8892371075658583056529),(1271,307045703955184262902547415072),(1273,14161469587),(1274,136904701575337),(1277,8560329705974331457736),(1278,1040455772629491847),(1284,134698563764284),(1286,12282150963),(1291,1062978719843991756),(1297,15570960496),(1298,128101225758808),(1313,26297235985448724523532298),(1321,9187577554025263325362),(1325,58830046773327),(1333,134697892724818),(1339,16711876725),(1345,139103053611165),(1353,396364601266618375),(1364,846779546028187787),(1365,1058449279075721355),(1367,4612231016109069262889),(1368,562985691509030944),(1371,1116992767508578336),(1373,76171182131347189529133243),(1376,563012082808250445),(1377,132506654998729),(1382,9334894773395344654475),(1383,16711065705),(1391,1085496717980852429),(1392,7674624745370176069774),(1395,8560329705974532849870),(1396,136903761952921),(1397,136905372786904),(1398,136905372664009),(1401,562985691509096480),(1405,563016480385064992),(1408,16644243545),(1410,136905372663977),(1417,1040434330542112918),(1421,517970587902730319),(1424,139104597278893),(1429,1116998272918454304),(1434,8670811988391068262553),(1438,132506923434157),(1445,12953264273),(1447,15503646895),(1455,1117015867454570701),(1464,1121523315976560841),(1469,63227824889878),(1470,63227824889926),(1474,139104932790453),(1475,1139547609687883957),(1495,1058448728716075162),(1502,103916399558813),(1503,563016478237302816),(1505,1747432393037717551),(1506,123709890822301),(1507,292766414929133593),(1512,16980123835),(1513,129205167054990),(1517,119311374639250),(1524,8597119575042276073612),(1539,824257699600760999),(1540,1117025214578606253),(1541,824241198402494478),(1543,127005875363990),(1544,1085495065290580110),(1550,139104395567261),(1551,522480784532529207),(1554,517946396499173414),(1556,123158188490785),(1557,123158188392481),(1563,126457662332999),(1566,113259361722383),(1568,463918595744325646),(1570,113811198910599),(1572,127007485976711),(1573,127008761045127),(1579,562985691509047338),(1581,842273747645841542),(1582,846779546363879592),(1586,134155586650226),(1587,102816283992218),(1588,13061362219977393619018),(1589,8523413693231168536710),(1594,1139547061341700269),(1607,1058470170803527855),(1610,1843278),(1613,136353803935833),(1615,96218610016391),(1623,12282355878),(1626,130304678682797),(1627,1085496717980590253),(1628,1035941169899167766),(1631,132506655137993),(1642,1139544860908806312),(1645,134155586912370),(1646,121502545149984),(1647,517972787932618802),(1649,1121515618388508818),(1650,842273747377684630),(1658,15772475506),(1660,127005338443918),(1664,463919145969901590),(1669,1103511113872875695),(1672,1121531011081502901),(1676,139104395559032),(1678,1008925627905581208),(1685,517972787999858726),(1687,129204361502859),(1689,12953387165),(1699,9187577558970112794774),(1706,932356183070220359),(1709,1121523862846480534),(1715,58830449401898),(1717,9298276030114096889970),(1719,85772310077578),(1724,12953542813),(1736,1116998273389215776),(1739,102816485367922),(1741,123158188458017),(1744,1581089),(1745,134154512908402),(1751,12953297049),(1753,846779546565165170),(1758,128656685629522),(1759,136905574195431),(1761,102816082665638),(1763,544998782669103126),(1776,63227757674522),(1783,127005875388591),(1784,69823804974949733793865862),(1789,1116946040076558368),(1793,15503081578),(1798,846779546028318867),(1803,10469466139),(1806,806210858115325990),(1807,508942496047685664),(1809,113811735830663),(1812,9186996510498763456534),(1819,837770148085809267),(1823,6899870506965013037088),(1827,8670816494188309397638),(1828,11409670190),(1832,136905574064281),(1837,508963937799643153),(1847,8892384600202501546150),(1850,12282355881),(1852,136904768585881),(1853,1121528812057993369),(1865,100615582834826),(1869,9150449851752339955744),(1871,4612194960923368480800),(1880,63779392643122),(1881,138544975380512),(1886,129204361732238),(1890,936862535503691847),(1892,127558851780647),(1902,59380809195562),(1903,15033966779),(1909,102816082665614),(1911,72845418363038630533013646),(1913,846779546565230738),(1924,1116978476005122080),(1941,8486524694388450672815),(1943,563009333223759931),(1947,139101979648157),(1960,9187564043226314358990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088121 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c24082851b031d 0x7cc07b87210362 0x266476e85710aee 0x266c67a8e031212) (w 0x1e8403380010b06 0x4262a38791002e 0xb14086c27104d1 0x1e22087c1bd1222)) (q (w 0x6c4082810f18ba 0x30dc254845d05da 0x1e2c3c881090f2e 0x130c06d80f10d22) (w 0x2c040338071099a 0x2bc2a384bd0022 0x31206dc75b011a 0x186c30c8797186e))) (q (q (w 0x3cbc1af87991c06 0xc4c38c879b05e2 0x86c3c7815d0362 0x143c00887930086) (w 0x2c0404680670246 0x151c3c880170f42 0x15bc02783770f1a 0x12f400080db02ee)) (q (w 0xbbc50440c5815e 0x263c22e850b1b46 0x1e5c61b81c10952 0x9c413c80e90586) (w 0x1e34062878b0582 0x151c00b87a10f22 0x40bb856f0a1e 0x1334091811f097a)))) (q (q (q (w 0x4406d87930986 0x31604680af1602 0x1a943cb8c3701c1 0x9c45de810906f2) (w 0x1e2c02782c10a86 0x2c0403380c501e2 0x47c09184cd0986 0x1e4c0468547002e)) (q (w 0x36c0bb856f0022 0x1d6c25e80af0002 0x864287842080cf 0xba434c865d0f42) (w 0x1e4c03380f30f3e 0x1a445bd408d8022 0x2960528558815f 0x3163cf81ef0f15))) (q (q (w 0x44033808d0f26 0x366c02180c4811b 0x44033808d0f26 0x1a643568360811b) (w 0x1e82062c2e90ab2 0xba406280a5814a 0x10c3cf878f00ce 0x15c405b40c58f2a)) (q (w 0x2de457859b0f12 0x3160218d9b0189 0x129422e80b30f15 0x1e4c033869101b7) (w 0x31404683f10022 0x9b4059408d8f3e 0x2622059c79f05be 0x10c3d0878f031a))))) (q (q (q (q (w 0x23400b879f0f16 0x34043e940c580ce 0x34043d840e98f9a 0x3252078c5470f5a) (w 0x1e842538af30f86 0x3ce174801700ce 0x6c07981ed06b5 0x10c07482e90446)) (q (w 0x3c4033854719ea 0x52074ccf500ce 0x10c3c7818905d2 0x1e7c07486910f2e) (w 0x400880c519ea 0x56033808d00e2 0x2cc03380710716 0x19c038801501fe))) (q (q (w 0x371c08e8988802b 0x1e4c00b80670f42 0x2ce3cf808d0022 0x1a6c48d85a51445) (w 0x465c811d0f2e 0x1e4c0598cf50f3e 0x2342a38011002a 0x19c65c401580ce)) (q (w 0x4434887930a8e 0x1e3c17489888167 0x2ba062c79f0f42 0x5c00880c50086) (w 0x2be033808d00e2 0x1e32028c0510f3d 0xdf422e80b70a4e 0x169432d84a7094a)))) (q (q (q (w 0x1c43cc869b0d32 0x1e4465c805101b6 0x1c43cf80af0a8e 0x146033808d002a) (w 0x2bcc185832f0f19 0xa9205bc69106c2 0x1e6c79782a30a36 0x418981ff1212)) (q (w 0x199c3c8879903b6 0x6c17480b70d32 0x151c3d0878f0d22 0x1c43cf82a100a2) (w 0x5c00a80af00ce 0x1e3200ac011011a 0x3e43488015064e 0x56057801100a2))) (q (q (w 0x10c00882010f15 0x563ad879f002a 0x6e468e89f319c5 0x14600a80110436) (w 0x3d400881e70361 0xc040508a52811b 0x79a057c1b10192 0x301c16440c58022)) (q (w 0x323c20b8bd281b7 0x3d44101812c81d3 0x1e32078c0110b66 0x1e24589879b1d3e) (w 0x1e846ad8c0f0b66 0x2dec00b80f90d22 0x1e4c00a80670a96 0x3782079c1af0022)))))) (q (q (q (q (q (w 0xdfc08581bf001e 0x2ac407d869101fa 0x5c3d08b7d178e 0x1e342a5846316f6) (w 0x443c9858300ce 0x1e46f040f58f22 0x30c0df80890362 0x3f43d0837f0036)) (q (w 0x5c25180fb0d22 0x19c2a5846316f6 0x443c98583002a 0x3cc07a80798f22) (w 0x2df41d482b28113 0x1e54061c5590aba 0x224201854701e7 0x442c187930f1e))) (q (q (w 0x2c6c3c8408980ce 0x22407ac7930f2e 0x3ac207fc01100ce 0x1c2439780c7141a) (w 0x14442898b7d0706 0x273c2ac80f90d22 0x54345806716f6 0x1e3c00887930f2e)) (q (w 0x22407f85470f2a 0x9c416c82c08113 0x36cc181878b0d22 0xc2c18981f30f1a) (w 0x1e6c48483ed1dba 0x152c00b87a10676 0x33d4701878f0f22 0x54044868b0022)))) (q (q (q (w 0x19c66e804a818f 0x9c36840ff802a 0x2f1c17281a90502 0x3ec07e80b70626) (w 0x1e8404c8d010f1a 0x152c00b82230036 0x1e4c3c787970f22 0x88415b80c700ce)) (q (w 0x9400880c50362 0x3402013c089002a 0x19c3cb87910d22 0x1dda05bc0110f26) (w 0x2e1c035830b0caa 0x19c2ac850f0a2e 0x31c05b4105802a 0x4143d04027804e))) (q (q (w 0x1e540338051139e 0x273c3d080ff0362 0x942a3879500ce 0x9c3c780150112) (w 0xe403c878c804f 0x15bc521895d028a 0x4f4287851b0a32 0xdfc0df8de10a0e)) (q (w 0x151c3d0879116fa 0x3ec07e8001002e 0x2dec6cd817902ba 0x5dc00a806708c6) (w 0x9c2c180110f26 0xaac2af83948073 0x205c00f8da30d46 0x1a44252845d05da))))) (q (q (q (q (w 0x19c0d880af0192 0x5401280110f26 0x13cc4d6401f9b36 0x2f12028c06d0ade) (w 0x7c028855f09ca 0x366c0bc815d0002 0xe4012802702ee 0x366c013401f802a)) (q (w 0x2fa44b186b28073 0x144189850f0abe 0x2640d8878d00da 0x1e3c07a8025018a) (w 0x1e840bc815d0036 0x400b85470166 0x5dc00a80670072 0x7e00f80270022))) (q (q (w 0x1a443c9806716f5 0x192013c0430022 0x1e542ac850f0096 0x54013802500ce) (w 0xe40338eb28073 0x7a01cc795003e 0xc42d14027804e 0x1e2c4cc8571021a)) (q (w 0x12941be833b192a 0x1e4c0338cf5094e 0x10c0088691002e 0xe4013c027003e) (w 0xe42a380b7002a 0x59a018c01f0086 0xc6018801f0e6a 0x151c05b8015004e)))) (q (q (q (w 0x1d6c00f80430062 0x7e4478070802b 0x1c8c0378b4f0135 0x343cf8795069a) (w 0x32013c01f002a 0x3ca018c015181e 0x160c03880270806 0xf34283401f803e)) (q (w 0xe61ab8072804f 0x37bc16481070731 0x340e980310d46 0x1e1c4c64031802a) (w 0x6c409e8bbd066e 0x21640698baf0606 0x1e340088793047e 0x2419b8e0c80a3))) (q (q (w 0xfa45c28acd0362 0x16cc3cd86a30cb6 0x14409687990b36 0x9c413d878d073a) (w 0x118c2548e2906fa 0x1964fa80110f26 0x1c84384800f07c5 0x3ac2033c0870aea)) (q (w 0x19c028827114ee 0x443c985830b9e 0x29dc60f405193ea 0x443c9878d00cf) (w 0x1e4c1fe80e480df 0x25443d040738022 0xd2c1c7830b00b6 0x1e6c03981b1040e))))))) (q (q (q (q (q (q (w 0x1443cc806f15d6 0xc43c580650206 0x12f425f84c513ea 0x1e4c05e84030186) (w 0x5400680110f2a 0x3b2200fc01f0b06 0x1b640438c250b4a 0x1e7c0f8878b0136)) (q (w 0x1e5461580110f26 0x343c783f70f1a 0x3bc02a4031802a 0x303c71b831d1d26) (w 0x14600a81d31162 0x9e2a880270dc9 0x145423582d30cd9 0xea42d180290366))) (q (q (w 0x2df40bd837d06e2 0x1cbc3888575004e 0x3c36586d30e42 0x5142b88e290206) (w 0x21c60f827b0286 0x1a2c028878b06b2 0x1e541fb878d0062 0x100c04884630f1e)) (q (w 0x160c00a800d017a 0x7c3c98c2b1852 0x105c495400f8022 0x52402f401f91ae) (w 0x94c20885de804f 0x4422083eb082a 0xa600a800d0122 0xc60d881c51c6d)))) (q (q (q (w 0x39e435185bf1a21 0x5473d8ae90362 0x156016803080a3 0x17ec43c840f0c5d) (w 0x17e00781a3017a 0x14402f898b0179 0x68c65b80bd15be 0x1e5400a800d001e)) (q (w 0x196105821080bf 0x5401680e90061 0x18743cd403187b2 0x1be3c7879f0136) (w 0x1940188071111a 0x3c0d180bd00be 0x190a03cc015001a 0xc43c5827b14ee))) (q (q (w 0x2f4032807108c6 0x54006800f0346 0x16c0c987a08113 0x178c300878f0f36) (w 0x1e340448ae907aa 0x3c0d180bd00be 0x3a43ca8079002a 0x68c00a800d017a)) (q (w 0x5444a2405f801e 0x29ac35140798d4a 0x2be25e849b0113 0x326a059c00f0f2d) (w 0x1ef447540b78022 0x1e4c5bd80f9059a 0xcac05b85590a1e 0x440078015001a))))) (q (q (q (q (w 0x22ec05740c780be 0x443c984bd00f2 0x169469581b4815f 0xb3c6ad87bd0366) (w 0x156407c850f059a 0x6c406380af16f6 0xcac3cb80110f26 0x3c02f8015001a)) (q (w 0x34ac57d8814818f 0x104c3d086310b4a 0xec411a81b304a6 0x343c98c751812) (w 0x17c008800f002a 0x34ac567863e81a7 0x1e4c23187990ae6 0x6bc71b81b30022))) (q (q (w 0x2f4063805f01a6 0x1a8a059c7950166 0x131c3cf8b05044e 0x546728107097a) (w 0x388c67280f916f6 0x5400680bd00e2 0x104c65a862e818f 0x31c069c20704a6)) (q (w 0x1e5400a800d017a 0x56441340b38166 0x115a063c55d083a 0x12f405b8b0503be) (w 0x54006800f00be 0x2df2001c0b30006 0x18c001855d1aaa 0x54006809304a6)))) (q (q (q (w 0xe05e80110f26 0x1e4c351865b02c9 0x2cc25e80b70022 0x87c00780b3018e) (w 0x54006805f0006 0x1074060855a8007 0xf411a82310c5e 0x3c00a80030356)) (q (w 0x10ba001c7950166 0x12f4263879f00e6 0x3462031c0110f26 0x45c02d82bb123a) (w 0x1564287878f0f16 0x69c3c9806316f6 0xc0598015001a 0x1e5402f8011001e))) (q (q (w 0x310404280828007 0x1c8c3cd8799186e 0x1c43c8878f0f2e 0x18e007805f0006) (w 0x6c43cb80af016d 0x54006832b001e 0x5c40da408380be 0x6cc00e8d4704ca)) (q (w 0xb3c13882ad0f7a 0x156407c850f059a 0xcac0d8808316f6 0x1e4c3cb8015001a) (w 0x3c008805f0006 0x16940d9815a803b 0x12f464d86a51c6e 0x3c008805f0f2e)))))) (q (q (q (q (q (w 0x29aa041c01d035e 0x205459084630ae6 0x5c2042c50f0dfa 0x10c4076883903ca) (w 0xf9c3cd87990a22 0x3ac2057c5590aba 0x351c166865b04e2 0x3e405780850167)) (q (w 0x8840418b7b0ab2 0x343c98797003a 0x3c02f8003002a 0x1cc06d401d8022) (w 0x2dec25e84c70f3e 0x540068ce501f2 0x3ac41388ef280e7 0x233c144865b066e))) (q (q (w 0x131c3cf82c90d46 0x20e0d78015097a 0x30c05780b30f3d 0x8840418b7b01f2) (w 0x100c00e807100e6 0xc00a800d00c6 0x763ca805f001e 0x22ec3cf84630111)) (q (w 0x1e4c3cb84bd098e 0x18e007805f0022 0x9d415d83b306c9 0x1e2c3cd81170a22) (w 0x2dec2ac855d0f1e 0x17c007800300c6 0x1e54008801d0f26 0x2f403280308007)))) (q (q (q (w 0x3c0d18015001a 0xdbc003821e803b 0x5412984411dde 0x131c351879e800f) (w 0x216c0088793097a 0x15cc31f82710cb6 0x1e643cb846319be 0x443c9800f003a)) (q (w 0x144014401d8f2a 0x340488ebd15be 0x26c0764031802a 0xf5476240518f3e) (w 0x13c45748b7d1096 0x3a43c6405f897a 0x1e6c028805f00ce 0x30ac05e80910062))) (q (q (w 0x68c00a800d0f2e 0xc00e878b0f26 0x1e32018c011001e 0x30ac2b980870016) (w 0x1e4c00a800d0f2e 0xc43cc801d0f16 0x1e54008800f0006 0x54056863e8007)) (q (w 0x74c6358571002e 0x118c00885470036 0x1e3a005c00300e2 0x2aac749400f833a) (w 0x22d4605830b0eea 0x1e8439e825f06c6 0x5c00a800f0f1e 0x151c0058789187a))))) (q (q (q (q (w 0x2f0c122400f8006 0x118c31f85750dd6 0x1e3c3d088fb0f3e 0x6c414f8037003b) (w 0x540078b3d13b2 0x160c2e780170002 0x1c4001800b0f12 0x1e344678e46801f)) (q (w 0x387c74f81cd0616 0x3c3c787a10f36 0x5c00a800b0f12 0x1742005c0030036) (w 0xb3403c800f84e2 0x5c3d080110f26 0x109400782cc8063 0x53c50b85ff0362))) (q (q (w 0x1e8407c84bd0062 0x1e4c61b80dd01ea 0x68c2a380170f2e 0x3e00180110016) (w 0x67c192821700a9 0x151c00b801503b2 0xb345558c5a8063 0x3e40e6830b0f1a)) (q (w 0x1e843cd8e1f1d3e 0x1e243c7879301ba 0x2c0d1800f0062 0x6c2a380170022) (w 0x39c3ba400b8006 0x296c34a851f097a 0x13c47d879f08c6 0x32543c987a10f32)))) (q (q (q (w 0x32fc7a889fb0b4a 0x5c00080150022 0x2c09680030a8e 0x196c72880d0801f) (w 0x1f9423185730c7e 0x5c00a80110fbe 0x118c14240318a8e 0x1e4c45d87a10f32)) (q (w 0x3c3cb803100a3 0x2c00180170022 0x73403f878c801f 0x1e6c74f8283027a) (w 0x1e3c3c983810f42 0x37c40d981d30f12 0x151c00b801118d6 0x3c005812d0036))) (q (q (w 0x1443cb400f8006 0x440058c95001e 0x2bca005c003002e 0x99a007cab10072) (w 0x3c3c680f1051e 0x8fc10688010362 0x1e2c2e780110a8e 0x26a018c0170f42)) (q (w 0x266c00e4039806e 0x1e2401c83610636 0x173c3c787a10062 0xc00b8001002a) (w 0x160c008800b0f26 0xe447d8696803b 0x3d444fd879f0b4a 0x5400e812d197e)))))))) (q (q (q (q (q (q (q (w 0x440058547002e 0x4fc0b1401d8006 0x1dd41e1851f0642 0x2bb4027856f0322) (w 0x40c25e80470f3e 0x3d43c887a10202 0x1e3c3c58c3701ba 0x5c0008015003a)) (q (w 0x2c3c980030a8e 0x3a7c007401d8022 0x18fc32d8e50801f 0x67c13385710136) (w 0x118c3c78017002a 0xc600887930006 0x13c1f7853307a1 0x13dc0c88aab0ade))) (q (q (w 0x387c03081cd0616 0x3c3c680310f12 0x151c00080150b9e 0x1e84005878b0f1e) (w 0x74001879b002e 0xefc097856e8017 0xfc3ba873d0322 0x2424287851f027a)) (q (w 0x118c0058dbd0702 0x32543c787a10f36 0x540088793003a 0xc2a380170002) (w 0x3e0ab83c28017 0x1e24040825f0495 0x6c63581b303a6 0x1a5a00ec5470022)))) (q (q (q (w 0x62c00e809b1342 0x15d439086df001e 0x1e7c47d80190ae2 0x5408d8583006e) (w 0x2c3c980010a9a 0x151c3c8878f0022 0x173c00180170f42 0x17b457681dc8063)) (q (w 0x15bc010850f009e 0xc40d180f5097a 0x5dc2a380010022 0xc00b87a10016) (w 0x1c8436f818a8063 0x3c2b88575003a 0x153400a811b0032 0x151c3c880110f26))) (q (q (w 0x3e2c180170f42 0x5427b84e50099 0x1c3c4c4401d8002 0x1242ba809b0e42) (w 0x1e7c47d8019001e 0x1e4c0bb8583003a 0x1e843c780110016 0xc43cd85cf002e)) (q (w 0x143c053400f8006 0x68c07a84bd0ade 0x5c0008031001e 0xc23181770a8e) (w 0x3e008800b0f26 0x2b9c3cf88fb1449 0x1e5c2b7801d097a 0x4b46de80510a1e))))) (q (q (q (q (w 0x1e4c3c88463001e 0x4008800b02ee 0xe0018547002e 0x6c2005c8ab0029) (w 0x54021803d0b3a 0x385c28b8508801f 0x1e543c6877508c6 0xc6d780110f26)) (q (w 0x22ac0018edf002a 0xb2a001c0150006 0x6600181d30142 0x7600180c91b7d) (w 0x266c2d984131821 0x8242028d6a8063 0x27463a857d1c46 0xde0018e750362))) (q (q (w 0x240c281070599 0x388c12a80930073 0x3401ec1d30006 0x273c4f7403f802a) (w 0x25540ba8008808f 0x15c1ec8adf13fa 0xc5a024c0030252 0x1ac1a281270792)) (q (w 0x1064454404d8006 0x30740d8405199f2 0xc40d8405580a2 0x760018025003a) (w 0x2ac350859508ad 0x6bc10d80c900fa 0xc600a800d0006 0x3cdc5418ae9011d)))) (q (q (q (w 0x12e00180150096 0x73c0168d2f0af9 0xc00a8011130e 0x15f4203884a805b) (w 0x1b475e8209017e 0x233401f802d0362 0x5dc206800d0226 0x30ac05880030172)) (q (w 0x1a016c0150022 0x1e00a800d0052 0x1722014c31312a1 0x2ac350884b02fe) (w 0x86c06484f909e2 0xc0128015018a 0x1e3c1888b2a807f 0x16d421d863080af))) (q (q (w 0x1e8402b877500b2 0x3400c806f139e 0x1e543cf84c7002a 0x1dd401e80568033) (w 0xc2068015001a 0x545a7800c807b 0x273c02a87a080af 0x6401e805700de)) (q (w 0xc2068015001a 0x1e4c3cf84c70f1a 0x3aca00cc7950022 0x28406f8da3024e) (w 0x1e6a01ec003073e 0xf401b4047808e 0x1e4c2638797008e 0xde00180110f3e)))))) (q (q (q (q (q (w 0xdc04d89cf0149 0x103400a800d0032 0x1e7c263878f0006 0x663ca80110f26) (w 0xa63d0805b0051 0x21c40d840378f1e 0x13416b82530196 0x196c7018cf5006e)) (q (w 0x1e6c07686990f2e 0xb4058809b000e 0x640bb80b91856 0x54006879f098e) (w 0xc20680110f26 0xc4003c78d0f2a 0x1dd402580288033 0x1e6c00c81b10302))) (q (q (w 0x54006801d1c06 0x1e343ca878f081a 0x660018007004a 0x1a842e4890b02fd) (w 0x32427c84f10156 0x9400a80c50436 0x12f40f0401d8006 0x1d43d0805b139e)) (q (w 0x740d880110d16 0x34206878f0f2a 0x640018025002a 0x4a00ec0070f1a) (w 0x6401f81b11d7a 0x9400e8c2b0162 0x340088795000e 0x1e001840d002a)))) (q (q (q (w 0x543ca8daf1e11 0x1c6d080110f26 0xc5421b817e8027 0x7dc1b3800f0846) (w 0x1dd43ca85171076 0x4c5a580251a66 0x103400380431b42 0x5400680030022)) (q (w 0xc0e982bc800f 0x49c1ba8cd4801f 0x4e00180110666 0x81c19b80b504a5) (w 0x14400980198362 0xa66fd8792803b 0x13ec09a83db0349 0xa54067890b1586))) (q (q (w 0xcfc47082b501aa 0x6bc028800f0022 0x1c00e80491b2e 0x540068003081a) (w 0x1c05c800f1b22 0x6c200ec015001a 0x34028801d01a6 0xc2068007002a)) (q (w 0xa646a8028803b 0x1c00881ad0026 0xb60d288fe8027 0x540068019000d) (w 0x3400883e08033 0x3c14e4031802a 0x7400a800d000e 0x340e480310172))))) (q (q (q (q (w 0x64014401d802a 0x4405c8013003a 0xcc462481468033 0xc2068019000e) (w 0x1441fc8015001a 0x340038003081a 0x106a00ec019002a 0x168442185cd1092)) (q (w 0x51c1cd809503aa 0xbcc0d683311552 0x1b3c0a340298006 0x6c41038335006f) (w 0x1e7a014c0290006 0x30ac6228393005e 0x7401481c90062 0xc206800f0032))) (q (q (w 0x3e0038015001a 0x95400cc0910059 0x1a8400280eb0b2a 0x86c06480df17b6) (w 0x1c00882ed01ee 0x3c001840d004a 0x24aa00ec015001a 0x35bc0a680d50032)) (q (w 0x4cc63382dd0606 0x1b3c6e185950d42 0x103401281b1040e 0x54006801d0006) (w 0xa3200cc007001e 0x27a014c003065a 0x81c01481190082 0x3400180250362)))) (q (q (q (w 0xa60088007002a 0x2dc401480b11dd5 0x6c410386cf0032 0x904008840d003a) (w 0x9400a8007001a 0x86a00cc003001e 0x44176802717b6 0xdc206401d8006)) (q (w 0x540068335040e 0x1c00c801d0362 0x3e001800f004a 0x368c07188c50299) (w 0x365c2be8d0b175e 0x15f200cc00301ee 0x440af8db3003e 0x81c41382070006))) (q (q (w 0x7e00c801d8362 0x368a013c003072d 0x227c1a980e30d72 0x2d400480530256) (w 0x8545e98095082e 0x6ac00c80030afa 0x35aa014c01f118a 0x3194485862f0d72)) (q (w 0x240c1829302c2 0xb600188c5188a 0x13ec1ee83bb0721 0x36409d8b5f045a) (w 0x69404f80df19b6 0x2404a8c9f006a 0x1c019840d0022 0xbe00a800d0006))))))) (q (q (q (q (q (q (w 0xbc149830b156d 0x23140148409005a 0x1e3c00c801f004e 0x34001840d0172) (w 0x9e0078007002a 0x34001801f0819 0x9400fc007002a 0x9e0078003004e)) (q (w 0x3dc6cb83311e55 0x9c00e80298006 0x540068007001e 0x14a00ec003081a) (w 0x15f45e980951106 0x23146228008805b 0xc003840d003a 0x35aa017c015001a))) (q (q (w 0xbc00281830726 0x7401288c5005a 0x9c0148003081a 0x540068007001e) (w 0x32400940058f2a 0x3684003800300d2 0x14441d400f800a 0x226400781b11696)) (q (w 0xc2068015001a 0x145e888d51b42 0x146bc8795000e 0x260c09b400f800e) (w 0x38c06a81eb1b46 0x15f45d7889d1ade 0x3114004812b1ad6 0x231400f8019004a)))) (q (q (q (w 0x2f44001840d001e 0x3400380051af2 0x3a6c3c64005802a 0x34bc01c40078f42) (w 0x2600a88510006 0x1e0028017000d 0x964066400d969e 0x380c1898ab103fa)) (q (w 0x5c15b87a10f1a 0x1400687890f1e 0x1aba006c0070006 0x1a7c32d87a11212) (w 0x14bc299837b0b72 0x13dc2b7899b0a1e 0x5c0008cf5001a 0x5400182230322))) (q (q (w 0x714128400d800a 0x440048caf00ee 0xc4c3cb879f0002 0x143c780170f42) (w 0x1e6c02282508013 0x243c481c71d3e 0x1e5c61b87a10626 0x43c6878f0f3e)) (q (w 0x88c0c887930a8e 0x5c008800d002a 0x52004c003000a 0x3922007c00302fa) (w 0x2a40f981fd00f6 0x1e843cc822518ae 0x1e343c787970f22 0x242be800f04e2))))) (q (q (q (q (w 0x4400687930a8e 0x1e0038005002e 0x1e343c782290f41 0x1c27b856f0a1e) (w 0xc00a82230322 0x1e00280170002 0x1c004c00b0009 0x26404682c6800f)) (q (w 0x6c36e888318ce 0xc0028cf5002e 0x25c59a857c801b 0x54008815f0dba) (w 0x40bf400f8006 0x340074013800a 0x359c2b88c4a801b 0x38fc18581f3028e))) (q (q (w 0x1e3c3c8809b156e 0x151c0038223001a 0x3e00280031c06 0x15bc08483a7009d) (w 0x88c0c8800109ee 0xc70181db002a 0x1e8400385470f22 0x140088793002e)) (q (w 0x1bac634862e8033 0x2efc3c48bc300c2 0x643cf800f1232 0x160c67a8e03044a) (w 0x1e2c3c787910002 0x1c3d08223001a 0x142a38003002e 0x22c64f873c801f)))) (q (q (q (w 0xc2c3cc814718ba 0x1e4404d8ab704ce 0x1e4c61b800d0f1e 0x88c01485470022) (w 0x3c0038003000a 0x6401283f88033 0xc00382230052 0x35aa00cc00f000a)) (q (w 0x5c001879f1c3a 0x15c407b853d000a 0x16ac0de89110b4a 0x3c3cb80190f12) (w 0x88c3c7800d0f16 0x1e4c0018007002a 0x142a387910022 0x18ba003c0050016))) (q (q (w 0x144cf80010bfa 0x1a241c4400b802a 0x1400b80030a5e 0x15bc4c180aa801f) (w 0x400180f7001e 0x1c0bb8005002e 0x74c04d869a801f 0x1e7c3188e6f0b4a)) (q (w 0x2b0c027856f097a 0x14000800319ea 0x45200cc00702ee 0x643c488db0056) (w 0x13c2b784bd1526 0x1e4c0bb80011586 0x1e341898011000e 0x160c3c780170f42)))))) (q (q (q (q (q (w 0xc67a82251c06 0x6600285470f22 0x2abc2f781d11db9 0x643cd89991212) (w 0x1e442c18cf51c06 0xc4c2a380030f3e 0x1e3c00b87a10f1a 0x3843144019800a)) (q (w 0x143c79785ed0042 0x5dc000800b0ade 0x1e3400b878f0f42 0x1e4c00c8c370f2e) (w 0x142a38011000e 0x2ec57088ea8017 0x2a403d80a30e7a 0x2c3cc82250e66))) (q (q (w 0x1e4c0bb8001002a 0x443c88223000e 0x1e5c00b85470006 0x1c32005c0050032) (w 0x62c26084cb0dc2 0x15c45608e5b0046 0x2c3cd80d70b4e 0x5408d80190f2e)) (q (w 0x55400387930a9a 0x1e3c3d087910446 0x151c00180110f3e 0x1a6a005c005002e) (w 0x18a42b785a5097a 0x175456185ed009e 0x33d470182251332 0xc00381770002)))) (q (q (q (w 0x142a38791002e 0x244400987888033 0x15c400c879701ae 0x34007878b0136) (w 0x443c9879f0016 0x151c3c880030446 0x2424797400b800a 0x1e840018cf51336)) (q (w 0x15bc287878f002e 0x400a800b09ee 0x360038177000a 0x7d4007c0e10d3d) (w 0x1e5c61b86b30cb6 0x443c98313001a 0x1e3c00b87a10a8e 0x13dc2b7852f0a1e))) (q (q (w 0x5dc00080150016 0x140018223000e 0x380c0ed8108801b 0xe9c3d087910f26) (w 0x2c27b856f009e 0x1c0bb8001002a 0x5c008800d0f1a 0x4e00285470006)) (q (w 0x940fc860b0361 0x15bc00182230a5e 0x400a800b09ee 0x66002800702ee) (w 0x6c455d805d001d 0x9421983ef0a66 0x2c27b856f03f2 0x1e340bb8001002a))))) (q (q (w 0x5c0018223001a 0x1e4c0098c370f2e 0x142a38011000e 0xec1c4400d8032) (w 0x1e6c006857d0f32 0x15bc28780130032 0x543d0800b09ee 0x1400b80010006)) (w 0x4800702ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h64 h79 h88 h92 h95 h109 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2088121 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4138,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1043,Z1955,Z2787⟩,⟨Z310,(R Z1259 u17 17),(R u34 Z2134 34),Z3010⟩,⟨Z528,Z1490,Z2275,Z3613⟩,⟨Z793,Z1752,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2014,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨Z361,(R u18 Z1290 18),Z2185,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z575,Z1516,Z2341,Z3773⟩,⟨(R Z825 u79 79),(R Z1795 u97 97),(R (R Z2645 u119 119) u123 123),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R Z190 u66 66),Z1130,Z2047,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R Z404 u88 88),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2226,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u45 Z628 45),Z1541,(R Z2379 u109 109),Z3901⟩,⟨Z937,(R u98 Z1839 98),Z2691,Z4056⟩⟩,⟨⟨(R u65 Z238 65),Z1191,(R u45 Z2070 45),Z2971⟩,⟨(R u65 Z449 65),Z1406,Z2254,Z3475⟩,⟨Z702,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u111 Z2463 111),Z3925⟩,⟨Z970,Z1905,Z2745,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4154,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1052,(R (R (R Z1983 u47 47) u55 55) u167 167),Z2794⟩,⟨Z329,Z1265,(R u98 Z2152 98),(R Z3017 u114 114)⟩,⟨Z542,(R (R Z1499 u95 95) u125 125),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3637⟩,⟨Z797,Z1765,Z2610,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1083 18),Z2020,(R (R Z2906 u119 119) u128 128)⟩,⟨(R Z378 u136 136),(R u82 Z1319 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3194⟩,⟨Z596,Z1527,Z2345,Z3816⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),Z2654,Z4034⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2054,Z2947⟩,⟨(R u1 Z420 1),(R (R Z1388 u92 92) u95 95),Z2230,Z3318⟩,⟨Z650,Z1547,(R u127 (R u111 Z2425 111) 127),Z3907⟩,⟨Z950,Z1852,(R Z2696 u114 114),Z4063⟩⟩,⟨⟨Z281,Z1199,(R u45 Z2083 45),(R Z2989 u50 50)⟩,⟨Z486,Z1413,Z2258,Z3493⟩,⟨Z717,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u111 Z2470 111),Z3934⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R Z2751 u125 125),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4158,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1059,(R u111 Z1989 111),(R Z2802 u114 114)⟩,⟨Z336,Z1273,(R u98 Z2160 98),Z3087⟩,⟨Z554,Z1503,(R u45 Z2330 45),Z3644⟩,⟨Z816,Z1779,(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z172,(R u82 Z1107 82),Z2028,(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨Z388,(R u82 Z1332 82),(R u111 Z2203 111),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R Z612 u92 92),Z1532,Z2369,Z3849⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1814 34),(R Z2671 u50 50),Z4044⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2058,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2235,Z3325⟩,⟨(R (R Z668 u79 79) u109 109),Z1551,Z2448,Z3914⟩,⟨Z960,(R u45 Z1867 45),Z2706,Z4070⟩⟩,⟨⟨Z289,Z1235,Z2100,Z2994⟩,⟨Z498,Z1455,Z2265,Z3521⟩,⟨Z721,(R u34 Z1720 34),Z2488,Z3938⟩,⟨(R (R Z1021 u88 88) u92 92),(R u98 Z1937 98),Z2761,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1069,(R u111 Z2002 111),Z2872⟩,⟨(R Z350 u79 79),(R Z1282 u81 81),Z2170,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R Z564 u79 79),Z1512,(R u45 Z2335 45),Z3726⟩,⟨Z820,Z1789,Z2636,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z184,(R u82 Z1120 82),Z2041,Z2921⟩,⟨(R Z400 u88 88),Z1343,(R u111 Z2214 111),Z3221⟩,⟨(R Z616 u92 92),Z1536,Z2375,Z3895⟩,⟨Z926,(R u98 Z1829 98),Z2681,Z4049⟩⟩,⟨⟨(R u65 Z231 65),Z1184,Z2062,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z441 65),Z1400,Z2242,Z3385⟩,⟨Z675,Z1618,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3918⟩,⟨(R Z964 u81 81),Z1894,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4076⟩⟩,⟨⟨(R Z298 u66 66),Z1247,(R (R Z2116 u97 97) u109 109),Z3001⟩,⟨Z512,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2269,Z3553⟩,⟨Z789,(R u98 Z1739 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3945⟩,⟨Z1032,(R u98 Z1944 98),(R Z2778 u50 50),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1044 u17 17),Z1958,Z2788⟩,⟨Z316,(R Z1260 u17 17),(R u98 Z2145 98),(R Z3013 u114 114)⟩,⟨Z532,(R (R Z1495 u95 95) u125 125),(R u45 Z2283 45),Z3632⟩,⟨Z794,Z1754,Z2594,Z3957⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1077 18),Z2016,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨Z362,(R u18 Z1293 18),(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z584,Z1519,Z2342,Z3774⟩,⟨(R Z826 u79 79),(R Z1796 u97 97),(R (R Z2646 u119 119) u123 123),Z4019⟩⟩,⟨⟨(R Z191 u66 66),Z1135,Z2051,(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R Z405 u88 88),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2227,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u45 Z637 45),Z1542,(R Z2380 u109 109),Z3902⟩,⟨(R Z940 u17 17),(R u98 Z1840 98),Z2692,Z4059⟩⟩,⟨⟨(R u65 Z239 65),Z1192,(R u45 Z2076 45),Z2972⟩,⟨(R u65 Z450 65),Z1407,Z2255,Z3488⟩,⟨Z709,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u111 Z2465 111),Z3928⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),(R (R Z2747 u119 119) u125 125),Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,Z4155,Z88,Z88⟩,Z1053,(R (R (R Z1984 u47 47) u55 55) u167 167),Z2795⟩,⟨Z330,Z1267,(R u98 Z2154 98),Z3071⟩,⟨Z546,Z1500,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3639⟩,⟨(R Z799 u15 15),(R Z1769 u33 33),(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1087 18),Z2021,(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨Z383,(R u82 Z1322 82),(R u111 Z2197 111),Z3195⟩,⟨Z598,Z1528,Z2355,Z3823⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2655,Z4035⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2055,Z2948⟩,⟨(R u1 Z421 1),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2231,Z3319⟩,⟨Z652,Z1548,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3909⟩,⟨Z951,(R u45 Z1854 45),(R Z2697 u114 114),Z4064⟩⟩,⟨⟨Z282,Z1200,(R Z2088 u33 33),(R Z2990 u50 50)⟩,⟨Z488,Z1414,Z2259,Z3495⟩,⟨Z718,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2476,Z3935⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R (R Z2752 u119 119) u125 125),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,(R u111 Z1993 111),(R Z2804 u114 114)⟩,⟨Z342,Z1274,(R u98 Z2161 98),Z3091⟩,⟨Z558,Z1504,(R u45 Z2331 45),Z3651⟩,⟨Z817,Z1780,Z2623,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z173,(R u82 Z1108 82),Z2029,(R (R Z2911 u88 88) u128 128)⟩,⟨Z392,(R u82 Z1334 82),(R u111 Z2207 111),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z613,Z1533,Z2370,Z3854⟩,⟨Z917,(R u98 Z1826 98),Z2678,Z4045⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2059,(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z434 65),Z1395,Z2236,Z3327⟩,⟨(R (R Z670 u79 79) u109 109),Z1552,Z2450,Z3915⟩,⟨Z961,(R u45 Z1872 45),Z2710,Z4073⟩⟩,⟨⟨Z293,Z1236,Z2106,Z2995⟩,⟨(R Z506 u66 66),Z1464,Z2266,Z3524⟩,⟨Z722,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2499,Z3939⟩,⟨Z1023,(R u98 Z1938 98),Z2767,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1070 u81 81),(R Z2007 u119 119),Z2875⟩,⟨(R Z351 u79 79),(R Z1285 u81 81),Z2172,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z565,Z1513,(R u45 Z2337 45),Z3742⟩,⟨Z821,Z1791,(R (R Z2641 u119 119) u123 123),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z185,(R u82 Z1121 82),Z2043,Z2922⟩,⟨Z401,Z1344,(R Z2220 u123 123),Z3222⟩,⟨(R Z617 u92 92),Z1538,(R Z2376 u109 109),Z3896⟩,⟨Z934,(R u98 Z1836 98),Z2682,Z4050⟩⟩,⟨⟨(R u65 Z232 65),Z1187,Z2063,Z2965⟩,⟨(R u65 Z443 65),Z1401,Z2247,Z3422⟩,⟨(R Z694 u142 142),Z1620,(R (R (R Z2459 u47 47) u64 64) u176 176),(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z965 u81 81),(R (R Z1900 u97 97) u109 109),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4077⟩⟩,⟨⟨Z300,Z1248,Z2117,Z3003⟩,⟨Z516,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2270,Z3559⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2525,Z3946⟩,⟨Z1037,(R u98 Z1948 98),Z2781,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1046 u17 17),(R (R (R Z1979 u47 47) u55 55) u167 167),Z2789⟩,⟨Z319,Z1262,(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨(R Z534 u15 15),(R (R Z1496 u95 95) u125 125),(R u45 Z2285 45),Z3633⟩,⟨Z795,Z1763,Z2598,Z3959⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1081 18),Z2017,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨Z363,(R u18 Z1303 18),(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z593,Z1520,Z2343,Z3800⟩,⟨(R Z827 u79 79),(R Z1798 u97 97),Z2647,Z4030⟩⟩,⟨⟨Z194,Z1141,Z2052,(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z406,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2228,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u45 Z638 45),Z1545,(R u127 (R u111 Z2414 111) 127),Z3903⟩,⟨Z948,(R u98 Z1841 98),Z2693,Z4060⟩⟩,⟨⟨Z275,Z1196,(R u45 Z2077 45),Z2977⟩,⟨(R u65 Z452 65),Z1411,Z2256,Z3489⟩,⟨Z713,(R (R (R Z1631 u31 31) u64 64) u160 160),(R u111 Z2466 111),Z3929⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R (R Z2748 u119 119) u125 125),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1057,Z1985,Z2799⟩,⟨Z332,Z1268,(R u98 Z2157 98),Z3085⟩,⟨Z547,Z1501,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3641⟩,⟨Z814,(R Z1770 u33 33),(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z139,(R u18 Z1089 18),Z2025,(R (R Z2908 u88 88) u119 119)⟩,⟨Z384,(R u82 Z1323 82),Z2200,Z3196⟩,⟨Z604,Z1529,Z2367,Z3847⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2664,Z4038⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2056,Z2958⟩,⟨(R u1 Z423 1),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2232,Z3321⟩,⟨(R (R Z666 u79 79) u109 109),Z1549,Z2435,Z3912⟩,⟨Z952,(R u45 Z1860 45),(R Z2699 u114 114),Z4067⟩⟩,⟨⟨Z287,Z1202,Z2093,(R Z2991 u50 50)⟩,⟨Z489,Z1447,Z2261,Z3496⟩,⟨Z719,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),Z2479,Z3936⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2753,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,Z1997,(R Z2805 u114 114)⟩,⟨Z345,Z1277,(R u98 Z2163 98),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R Z559 u79 79),Z1507,(R u45 Z2332 45),Z3697⟩,⟨Z818,Z1781,Z2624,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z175,(R u82 Z1109 82),Z2031,Z2912⟩,⟨Z394,(R Z1337 u92 92),(R u111 Z2209 111),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R Z614 u92 92),Z1534,Z2371,Z3866⟩,⟨Z922,(R u98 Z1827 98),Z2679,Z4046⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2060,(R Z2962 u123 123)⟩,⟨(R u65 Z437 65),Z1398,Z2240,Z3328⟩,⟨Z671,Z1606,Z2453,Z3916⟩,⟨Z962,Z1881,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4074⟩⟩,⟨⟨(R Z294 u66 66),Z1239,(R (R Z2112 u97 97) u109 109),Z2997⟩,⟨(R Z509 u66 66),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2267,Z3546⟩,⟨Z723,(R u98 Z1735 98),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3940 u15 15) u79 79)⟩,⟨Z1025,(R u98 Z1942 98),Z2768,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1072 u81 81),Z2011,Z2878⟩,⟨(R Z352 u79 79),(R Z1286 u81 81),Z2174,Z3111⟩,⟨Z571,Z1514,(R u45 Z2338 45),Z3756⟩,⟨Z822,Z1792,(R (R Z2642 u119 119) u123 123),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z186,(R Z1126 u88 88),Z2044,Z2932⟩,⟨(R Z402 u88 88),Z1355,Z2223,Z3223⟩,⟨Z618,Z1539,(R Z2377 u109 109),(R (R Z3897 u15 15) u79 79)⟩,⟨Z935,(R u98 Z1837 98),Z2683,Z4053⟩⟩,⟨⟨(R u65 Z233 65),Z1189,Z2064,Z2966⟩,⟨(R u65 Z446 65),Z1403,Z2252,Z3445⟩,⟨Z698,Z1623,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3923⟩,⟨(R Z966 u81 81),(R (R Z1903 u97 97) u109 109),Z2733,Z4078⟩⟩,⟨⟨Z304,Z1251,(R u34 Z2119 34),Z3004⟩,⟨Z521,Z1478,Z2271,Z3560⟩,⟨Z791,Z1746,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3949⟩,⟨Z1038,(R u98 Z1949 98),Z2782,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4153,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R (R (R Z1982 u47 47) u55 55) u167 167),Z2793⟩,⟨(R Z322 u15 15),Z1264,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨Z541,(R (R Z1497 u95 95) u125 125),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3635⟩,⟨Z796,Z1764,Z2604,Z3960⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1082 18),Z2019,Z2897⟩,⟨(R Z377 u136 136),(R u18 Z1306 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3177⟩,⟨Z595,Z1525,Z2344,Z3813⟩,⟨(R Z828 u79 79),Z1799,Z2652,Z4032⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2053,Z2946⟩,⟨(R u1 Z417 1),Z1381,Z2229,Z3317⟩,⟨(R Z639 u15 15),Z1546,(R u127 (R u111 Z2416 111) 127),Z3906⟩,⟨Z949,Z1850,(R Z2694 u114 114),Z4061⟩⟩,⟨⟨Z276,Z1197,Z2080,Z2978⟩,⟨Z459,Z1412,Z2257,Z3491⟩,⟨Z715,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),(R u111 Z2468 111),Z3931⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),(R (R Z2750 u119 119) u125 125),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4157,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,(R u111 Z1986 111),(R Z2800 u114 114)⟩,⟨Z333,Z1271,(R u98 Z2158 98),Z3086⟩,⟨Z548,Z1502,Z2329,Z3642⟩,⟨Z815,Z1778,(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1094 18),Z2026,(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨Z386,(R u82 Z1331 82),(R u111 Z2201 111),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z606,Z1530,Z2368,Z3848⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2665,Z4041⟩⟩,⟨⟨(R u1 Z213 1),Z1167,Z2057,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z424 1),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2233,Z3324⟩,⟨(R (R Z667 u79 79) u109 109),Z1550,Z2446,Z3913⟩,⟨Z953,(R u45 Z1866 45),Z2700,Z4068⟩⟩,⟨⟨Z288,Z1205,Z2094,Z2992⟩,⟨Z497,Z1453,Z2262,Z3498⟩,⟨Z720,(R (R (R Z1658 u88 88) u92 92) u128 128),(R Z2487 u128 128),Z3937⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2755,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,(R u111 Z1999 111),Z2859⟩,⟨(R Z348 u79 79),Z1280,Z2166,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R Z560 u79 79),Z1510,(R u45 Z2333 45),Z3706⟩,⟨Z819,Z1782,Z2630,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z176,(R u82 Z1119 82),Z2040,Z2920⟩,⟨Z397,Z1341,Z2211,Z3220⟩,⟨(R Z615 u92 92),Z1535,Z2374,Z3868⟩,⟨Z924,(R u98 Z1828 98),Z2680,Z4048⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1181 u95 95) u119 119),Z2061,(R Z2963 u125 125)⟩,⟨(R u65 Z440 65),Z1399,Z2241,Z3357⟩,⟨Z674,Z1617,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3917⟩,⟨Z963,Z1888,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4075⟩⟩,⟨⟨(R Z296 u66 66),Z1242,(R (R Z2115 u97 97) u109 109),Z2998⟩,⟨(R Z510 u66 66),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2268,Z3547⟩,⟨Z777,(R u98 Z1736 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3944⟩,⟨Z1027,(R u98 Z1943 98),(R Z2776 u50 50),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1074 u81 81),Z2013,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨Z353,Z1288,Z2179,(R (R Z3118 u123 123) u128 128)⟩,⟨Z572,Z1515,(R u45 Z2339 45),Z3765⟩,⟨Z823,(R Z1794 u97 97),(R Z2643 u119 119),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z187,Z1129,Z2045,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R Z403 u88 88),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2224,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u45 Z627 45),Z1540,(R Z2378 u109 109),Z3900⟩,⟨Z936,(R u98 Z1838 98),Z2690,Z4054⟩⟩,⟨⟨(R u65 Z237 65),Z1190,(R u45 Z2065 45),Z2969⟩,⟨(R u65 Z447 65),Z1404,Z2253,Z3473⟩,⟨Z701,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u111 Z2462 111),Z3924⟩,⟨(R Z967 u81 81),(R (R Z1904 u97 97) u109 109),Z2736,Z4103⟩⟩,⟨⟨Z307,Z1254,(R u34 Z2131 34),Z3007⟩,⟨Z522,Z1479,Z2273,Z3602⟩,⟨Z792,Z1751,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3952⟩,⟨Z1039,(R u98 Z1950 98),Z2783,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
