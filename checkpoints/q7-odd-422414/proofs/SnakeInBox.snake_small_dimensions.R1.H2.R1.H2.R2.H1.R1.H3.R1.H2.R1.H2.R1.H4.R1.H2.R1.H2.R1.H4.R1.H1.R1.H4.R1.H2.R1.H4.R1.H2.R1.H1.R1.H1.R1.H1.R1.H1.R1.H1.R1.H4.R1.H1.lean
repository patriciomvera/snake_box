import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2049255 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737416572945) (lf 119311441748167) (lf 3195173)) (node (lf 79174434898054) (lf 101167352037526) (lf 9298167940976811344028) (lf 2064508)) (node (lf 10805813403) (lf 1630279) (lf 1117024664621465768) (lf 131956831289446)) (node (lf 15637749927) (lf 5369315398) (lf 134156727894226) (lf 15637749927))) (node (node (lf 11208417415) (lf 132504104607913) (lf 66526963769417) (lf 3342661)) (node (lf 5570256915) (lf 136902151184553) (lf 15101305041) (lf 136351119769646)) (node (lf 1318945) (lf 5436416071) (lf 129758144315562) (lf 1318945)) (node (lf 102815948431499) (lf 132505178546321) (lf 136905641320629) (lf 102815948431499))) (node (node (lf 5033517067) (lf 133602945179827) (lf 50583642456090) (lf 3309941)) (node (lf 3691175955) (lf 12953542813) (lf 1892455) (lf 128655343566906)) (node (lf 123158188531856) (lf 8560262142083443769480) (lf 130307900154029) (lf 123158188531856)) (node (lf 11879686315) (lf 133605092925651) (lf 66528238829624) (lf 11879686315))) (node (node (lf 112711552835723) (lf 16443154611) (lf 68725987057749) (lf 133050571571216)) (node (lf 6107144219) (lf 1135012671697354908) (lf 66527500754985) (lf 131955757547606)) (node (lf 100617059360903) (lf 6241787981) (lf 132506990739664) (lf 100617059360903)) (node (lf 97318524510375) (lf 14832836821) (lf 139104664527069) (lf 97318524510375)))) (node (node (node (lf 9799024774) (lf 97318524526737) (lf 119311441649815) (lf 3326245)) (node (lf 26939175854093) (lf 66524279136309) (lf 1843415) (lf 117658213859356)) (node (lf 14832378013) (lf 6912925767) (lf 1925227) (lf 131957099724906)) (node (lf 12416524425) (lf 1712209) (lf 2007157) (lf 12416524425))) (node (node (lf 92918464454791) (lf 8855301943827497320616) (lf 136904298930391) (lf 3277139)) (node (lf 12013723795) (lf 1116998273120780456) (lf 15101206689) (lf 123157516910646)) (node (lf 4362346513) (lf 7047094345) (lf 68727060930667) (lf 4362346513)) (node (lf 129205167055019) (lf 1080987069898653840) (lf 139104933028053) (lf 129205167055019))) (node (node (lf 13624254603) (lf 133603213631667) (lf 14832853195) (lf 1179664)) (node (lf 5838921751) (lf 12550774941) (lf 56631426072614) (lf 138550948364346)) (node (lf 1482921) (lf 7181393995) (lf 1080994218401956012) (lf 1482921)) (node (lf 1450157) (lf 981902380739747986) (lf 136905641107641) (lf 1450157))) (node (node (lf 112711552966797) (lf 1499191) (lf 68725987057693) (lf 1425454)) (node (lf 3959644171) (lf 1581121) (lf 13282196226605859799080) (lf 128657491050586)) (node (lf 819750800968704134) (lf 14832738507) (lf 1085497268139327664) (lf 819750800968704134)) (node (lf 96768768688270) (lf 16443416725) (lf 139104597410012) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 132503030849705) (lf 972895731106496662) (lf 3277107)) (node (lf 7674638247921714299016) (lf 66524816023605) (lf 53332555800657) (lf 128653330300956)) (node (lf 2214813719) (lf 127008023060679) (lf 59380809154602) (lf 133057014022256)) (node (lf 1400875) (lf 6510223377) (lf 68727329415221) (lf 1400875))) (node (node (lf 109960827576454) (lf 1466419) (lf 1008925627905638600) (lf 3342691)) (node (lf 14161436819) (lf 3959832602) (lf 63229100089443) (lf 133053121708086)) (node (lf 53330676293661) (lf 15638012103) (lf 68727060930605) (lf 53330676293661)) (node (lf 1053937981860438154) (lf 63227757764691) (lf 1135041812513849524) (lf 1053937981860438154))) (node (node (lf 11476885643) (lf 1089971177462849682) (lf 1810525) (lf 102264245534736)) (node (lf 100065692762246) (lf 16980123829) (lf 127558852821190) (lf 126456722931776)) (node (lf 56628540203047) (lf 129207314784459) (lf 62129722695729) (lf 56628540203047)) (node (lf 1941677) (lf 6241820755) (lf 136905573990584) (lf 1941677))) (node (node (lf 3154255887) (lf 30790016974870) (lf 123709890928797) (lf 1753174)) (node (lf 102814874558603) (lf 35737886392352) (lf 136904835915977) (lf 138553095848026)) (node (lf 1384489) (lf 14027432077) (lf 63779392733266) (lf 1384489)) (node (lf 35737416622125) (lf 48934106587159) (lf 3285391) (lf 35737416622125)))) (node (node (node (lf 13355786375) (lf 106114751766673) (lf 53332287348809) (lf 3195205)) (node (lf 1204243) (lf 106115288719529) (lf 53332488683552) (lf 138548935098396)) (node (lf 2147696662) (lf 117661167575174) (lf 130307900137643) (lf 138555109113976)) (node (lf 10994736874783114616842) (lf 123709085556881) (lf 13724936101522781667380) (lf 10994736874783114616842))) (node (node (lf 2885804043) (lf 63225878470707) (lf 51133398278171) (lf 3178861)) (node (lf 98966516703378) (lf 12550758555) (lf 133606435250403) (lf 117660227125306)) (node (lf 123708011454609) (lf 14027399305) (lf 132507057873101) (lf 123708011454609)) (node (lf 3288703019) (lf 63227757748243) (lf 66528305946681) (lf 3288703019))) (node (node (lf 9887797121270329483274) (lf 3825639445) (lf 53332555816989) (lf 123154966773776)) (node (lf 1269787) (lf 16980025501) (lf 127008761233574) (lf 136352327729216)) (node (lf 127005338443943) (lf 1679437) (lf 62129386946608) (lf 127005338443943)) (node (lf 26941189316623) (lf 5973385237) (lf 68727262249052) (lf 26941189316623))) (node (node (lf 122887) (lf 101717107957911) (lf 139103053717661) (lf 1917034)) (node (lf 981886983818403978) (lf 1679561) (lf 136905372803241) (lf 133055940280416)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 134706483716307) (lf 7046832169)) (node (lf 62126769446959) (lf 48384350765078) (lf 3244301) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 62126769446953) (lf 119311441748119) (lf 3227941)) (node (lf 95667176464522) (lf 100617260679318) (lf 9298167940976811278492) (lf 100066027552796)) (node (lf 10537361549) (lf 5839069255) (lf 1080992019110232232) (lf 133056342933606)) (node (lf 12416589993) (lf 5369315342) (lf 134156727894194) (lf 12416589993))) (node (node (lf 13355901063) (lf 132503030800529) (lf 12691900403601495457864) (lf 3342663)) (node (lf 10403094675) (lf 864792845495992488) (lf 15101304993) (lf 102266795671606)) (node (lf 2214830097) (lf 5973286983) (lf 1062978719843958954) (lf 2214830097)) (node (lf 129205167038635) (lf 132506252353681) (lf 139104664576213) (lf 129205167038635))) (node (node (lf 9597722763) (lf 133603213615283) (lf 50583642390554) (lf 3252619)) (node (lf 5838659603) (lf 16980123835) (lf 57181517660230) (lf 131953878499386)) (node (lf 434221) (lf 1663051) (lf 139104396091597) (lf 434221)) (node (lf 1417387) (lf 133605361361107) (lf 66527433523256) (lf 1417387))) (node (node (lf 95118293082253) (lf 1515701) (lf 53332555767837) (lf 136349106503696)) (node (lf 50031738724379) (lf 1135012671697289372) (lf 66528037642313) (lf 138552827412566)) (node (lf 127005875364007) (lf 5436448781) (lf 132506990739632) (lf 127005875364007)) (node (lf 96218744414351) (lf 16443449557) (lf 16980549869) (lf 96218744414351)))) (node (node (node (lf 1105927) (lf 132503030849709) (lf 14430134471) (lf 3309863)) (node (lf 114909770817679) (lf 35737953558569) (lf 1794263) (lf 119857237147676)) (node (lf 14832345237) (lf 5839052807) (lf 59930565173291) (lf 133056611369066)) (node (lf 15637881001) (lf 6510223437) (lf 68727597867123) (lf 15637881001))) (node (node (lf 110512261111943) (lf 8855234388183685070992) (lf 136903762043081) (lf 3211609)) (node (lf 14161207443) (lf 1116998273120764072) (lf 123709622460577) (lf 126456051843126)) (node (lf 6509830161) (lf 7047159881) (lf 62129722712141) (lf 6509830161)) (node (lf 129204361715851) (lf 1080987069898621072) (lf 139104933028021) (lf 129204361715851))) (node (node (lf 10403045515) (lf 133602945163411) (lf 14698569931) (lf 85771570872336)) (node (lf 10256777044238822162438) (lf 16980074669) (lf 128108608643239) (lf 117660629778496)) (node (lf 1482925) (lf 6107521035) (lf 1135037413930401964) (lf 1482925)) (node (lf 11879686285) (lf 1089990970954113170) (lf 136904835801273) (lf 11879686285))) (node (node (lf 918828891648401546) (lf 31339772796967) (lf 139103053766869) (lf 1490998)) (node (lf 6107127819) (lf 4362534960) (lf 136905372803303) (lf 131956025983066)) (node (lf 1035927981531660455) (lf 15906480331) (lf 1990771) (lf 1035927981531660455)) (node (lf 96768768655502) (lf 9003002018649834406036) (lf 3162371) (lf 96768768655502)))) (node (node (node (lf 9597689991) (lf 106114751783057) (lf 1777753) (lf 3309875)) (node (lf 7674638256168252850316) (lf 66524816023593) (lf 53332555800609) (lf 131951865233436)) (node (lf 2214813711) (lf 118210990497927) (lf 58830449360938) (lf 136355548954736)) (node (lf 58827831877675) (lf 7583965201) (lf 68727597867093) (lf 58827831877675))) (node (node (lf 109962438189190) (lf 32439284441139) (lf 1117012018962530504) (lf 3211625)) (node (lf 7748434236364146507923) (lf 3959767066) (lf 194620672491619) (lf 136351656640566)) (node (lf 106113677893777) (lf 13490512009) (lf 13429788191944845393964) (lf 106113677893777)) (node (lf 1053944578930204810) (lf 63228026200147) (lf 1135043461982617780) (lf 1053944578930204810))) (node (node (lf 13624369291) (lf 1089973376486105234) (lf 53332555817045) (lf 105562780467216)) (node (lf 117657878806662) (lf 12953428125) (lf 127558852821158) (lf 128655746220096)) (node (lf 10847144907794660253702) (lf 129206375243915) (lf 62129655578704) (lf 10847144907794660253702)) (node (lf 15906218125) (lf 7852433491) (lf 136904768684216) (lf 15906218125))) (node (node (lf 139279) (lf 30790016876566) (lf 139103322218701) (lf 1785946)) (node (lf 120409073885339) (lf 12953526449) (lf 136904835915945) (lf 126458870415456)) (node (lf 3825541159) (lf 15906611405) (lf 63779392733234) (lf 3825541159)) (node (lf 35737416622121) (lf 48934106488855) (lf 3293443) (lf 35737416622121)))) (node (node (node (lf 10134610055) (lf 132504104607917) (lf 66526963769431) (lf 3227973)) (node (lf 1812127763) (lf 136902151184567) (lf 53332488618016) (lf 105564793733166)) (node (lf 2147696654) (lf 126457260597382) (lf 129207851638955) (lf 2147696654)) (node (lf 102816082665643) (lf 132505178579089) (lf 13724936103172250435636) (lf 102816082665643))) (node (node (lf 5033287691) (lf 11289668611578937106450) (lf 51133398212635) (lf 3244397)) (node (lf 116560313360530) (lf 102816283967642) (lf 15705358563) (lf 119859250413626)) (node (lf 105563922071696) (lf 15638143177) (lf 132507057873069) (lf 105563922071696)) (node (lf 7315234859) (lf 63228026183699) (lf 66527500640313) (lf 7315234859))) (node (node (lf 86321394720907) (lf 7852204085) (lf 68725718605909) (lf 126453501706256)) (node (lf 1946378259) (lf 16979959965) (lf 1908841) (lf 138551351017536)) (node (lf 100616656707719) (lf 5436448843) (lf 132507057856721) (lf 100616656707719)) (node (lf 26391433527310) (lf 14564368595) (lf 8389558380) (lf 26391433527310))) (node (node (lf 385039) (lf 100617327796375) (lf 139103053652125) (lf 1966192)) (node (lf 981886983751221386) (lf 1745097) (lf 132506789159081) (lf 136354475212896)) (node (lf 11879653543) (lf 5436432399) (lf 134706483716275) (lf 11879653543)) (node (lf 62125695688721) (lf 48384350666774) (lf 3227925) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 62126769446929) (lf 14564384967) (lf 3260709)) (node (lf 95667176464518) (lf 1515577) (lf 9298154428528259072156) (lf 102265050841116)) (node (lf 14832345243) (lf 6912811079) (lf 1117020816129196200) (lf 136354877866086)) (node (lf 11879653513) (lf 5369282574) (lf 134156727763122) (lf 11879653513))) (node (node (lf 13356032135) (lf 132504104607889) (lf 136903762043093) (lf 3342667)) (node (lf 12013707411) (lf 1116998273120780468) (lf 15101272273) (lf 105565330604086)) (node (lf 4362346525) (lf 7047028807) (lf 129207784521898) (lf 4362346525)) (node (lf 129204227498123) (lf 1008921229187940496) (lf 139104664576181) (lf 129204227498123))) (node (node (lf 10403029131) (lf 133602810945683) (lf 50033282596890) (lf 3187075)) (node (lf 3691175943) (lf 12550840477) (lf 57181517660198) (lf 133053390143546)) (node (lf 160532187676712) (lf 6107537483) (lf 139104396091565) (lf 160532187676712)) (node (lf 11611234445) (lf 133605361377491) (lf 136905641238745) (lf 11611234445))) (node (node (lf 112710479126669) (lf 16443187381) (lf 68725987057741) (lf 138548129792016)) (node (lf 3959644179) (lf 1135009372759752860) (lf 66528037642281) (lf 123159932829786)) (node (lf 127005338427527) (lf 7315628109) (lf 132506990543024) (lf 127005338427527)) (node (lf 792729753094504590) (lf 14564368533) (lf 16980549853) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 106114751783081) (lf 14430134423) (lf 3244331)) (node (lf 6493974569610265067656) (lf 66524816023607) (lf 15034171606) (lf 123155772080156)) (node (lf 14832345229) (lf 6912794631) (lf 59380809351242) (lf 136355146301546)) (node (lf 15637749897) (lf 6510223433) (lf 66528306159669) (lf 15637749897))) (node (node (lf 110512261177481) (lf 8855301943827497320592) (lf 136904298930389) (lf 3318163)) (node (lf 12013756563) (lf 1531963) (lf 1013430876934635680) (lf 128655075131446)) (node (lf 6510092321) (lf 14027399367) (lf 68726792478797) (lf 6510092321)) (node (lf 129205167022219) (lf 1728595) (lf 136905641074869) (lf 129205167022219))) (node (node (lf 11476787339) (lf 133603213598867) (lf 14698504347) (lf 95667175669776)) (node (lf 118209782145171) (lf 16980074653) (lf 128108608413863) (lf 119859653066816)) (node (lf 12081004712) (lf 58829979607051) (lf 1135039063399170220) (lf 12081004712)) (node (lf 15906250925) (lf 1744981) (lf 136905574121688) (lf 15906250925))) (node (node (lf 918828892453707914) (lf 31339772698647) (lf 139103053766861) (lf 1523770)) (node (lf 6107389979) (lf 4362534944) (lf 132506789404873) (lf 133055537627226)) (node (lf 1035923583082487942) (lf 14832771277) (lf 64329148424243) (lf 1035923583082487942)) (node (lf 96218677297294) (lf 1761367) (lf 3187075) (lf 96218677297294)))) (node (node (node (lf 10134560903) (lf 132504104607919) (lf 53332287348821) (lf 3350935)) (node (lf 7674638256168252850312) (lf 106115288719541) (lf 53332555735073) (lf 133051376877596)) (node (lf 2214780943) (lf 127008023044231) (lf 130307900334283) (lf 138554572243056)) (node (lf 58827831894059) (lf 62128917192777) (lf 68727597867061) (lf 58827831894059))) (node (node (lf 1006739467) (lf 63225878454323) (lf 1117015867454554312) (lf 3309929)) (node (lf 1243039680132456466) (lf 12550824107) (lf 194621209362531) (lf 138550679928886)) (node (lf 123705863938193) (lf 14564335817) (lf 13429788193594314162220) (lf 123705863938193)) (node (lf 1053944579064422538) (lf 63228026216531) (lf 2039929) (lf 1053944579064422538))) (node (node (lf 13624500363) (lf 1482805) (lf 53332555817037) (lf 117657408552976)) (node (lf 117659959222418) (lf 16980123821) (lf 1044962122311188646) (lf 131954281152576)) (node (lf 100617059377319) (lf 119860459298954) (lf 62129655578672) (lf 100617059377319)) (node (lf 1433647) (lf 6241853525) (lf 2072701) (lf 1433647))) (node (node (lf 3154255887) (lf 30239925518358) (lf 123709890863261) (lf 1835104)) (node (lf 981870491076804746) (lf 106115221553312) (lf 128108608430249) (lf 128657893703776)) (node (lf 7046766631) (lf 14832738445) (lf 63779392602162) (lf 7046766631)) (node (lf 62125695688745) (lf 47834326425623) (lf 3326211) (lf 62125695688745)))) (node (node (node (lf 11208351879) (lf 132503030833297) (lf 66526426882121) (lf 3260741)) (node (lf 5570224147) (lf 136901614297257) (lf 53332220182560) (lf 126455514972206)) (node (lf 2147663886) (lf 126458200121478) (lf 129758144512202) (lf 2147663886)) (node (lf 96218878664843) (lf 132506252353737) (lf 139104933028083) (lf 96218878664843))) (node (node (lf 2885902347) (lf 11289920815357093109778) (lf 50033349713947) (lf 3285391)) (node (lf 116560313417877) (lf 12953542837) (lf 16242229475) (lf 123157785346106)) (node (lf 123156108116112) (lf 14564270217) (lf 139104127639757) (lf 123156108116112)) (node (lf 3288702989) (lf 12470512451469814947858) (lf 66528238960728) (lf 3288702989))) (node (node (lf 95117487743115) (lf 12416622771) (lf 68725718605901) (lf 128652524994576)) (node (lf 1946378251) (lf 864793395117523100) (lf 66528037642343) (lf 119861129461846)) (node (lf 127005875314855) (lf 6241755211) (lf 132507057856689) (lf 127005875314855)) (node (lf 26391433494542) (lf 14832804051) (lf 8389558364) (lf 26391433494542))) (node (node (lf 96216999387275) (lf 101167352135846) (lf 9298167940976811344076) (lf 1982578)) (node (lf 414348759850500116) (lf 1745101) (lf 136904835670185) (lf 138553498501216)) (node (lf 12416524455) (lf 5436399631) (lf 134706483585203) (lf 12416524455)) (node (lf 35737416605713) (lf 47834259308566) (lf 3277079) (lf 35737416605713))))) (node (node (node (node (lf 1204363) (lf 106114751783085) (lf 14564384919) (lf 3309861)) (node (lf 95667109314694) (lf 35737953558581) (lf 1843419) (lf 105563585773596)) (node (lf 10805813389) (lf 56630687899719) (lf 1117024664621220008) (lf 138553901154406)) (node (lf 15637815465) (lf 4966629390) (lf 133605831098546) (lf 15637815465))) (node (node (lf 7305658333200028598407) (lf 7084346957107568115856) (lf 123709622509769) (lf 3162451)) (node (lf 10403111059) (lf 1116994424628740264) (lf 15101272225) (lf 119858981978166)) (node (lf 6509830173) (lf 5973352521) (lf 1941613) (lf 6509830173)) (node (lf 102816082649227) (lf 1080978823225868432) (lf 134706483601589) (lf 102816082649227))) (node (node (lf 11476770955) (lf 102816619585683) (lf 14832853203) (lf 3219847)) (node (lf 5838659591) (lf 16980074677) (lf 57181517430822) (lf 136351925076026)) (node (lf 1417385) (lf 7181279307) (lf 132507057627309) (lf 1417385)) (node (lf 15906218155) (lf 133605092909203) (lf 136905641238713) (lf 15906218155))) (node (node (lf 112711552868493) (lf 2007221) (lf 53332555702301) (lf 1277980)) (node (lf 6107127827) (lf 1135012671294636188) (lf 13282160193960348811304) (lf 126458467762266)) (node (lf 127005875298439) (lf 14027432139) (lf 132506722107568) (lf 127005875298439)) (node (lf 96768768688294) (lf 16443482325) (lf 16980484317) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 14430036119) (lf 3309867)) (node (lf 7674566190327676371080) (lf 66524279136297) (lf 1843297) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 12027736550504451858438) (lf 59380809351210) (lf 138554169589866)) (node (lf 8560118009301034123400) (lf 7584096337) (lf 68727329415253) (lf 8560118009301034123400))) (node (node (lf 92368641532038) (lf 8855301943827497287824) (lf 136904298930377) (lf 3309923)) (node (lf 14161240211) (lf 3959832618) (lf 1859683) (lf 131953610063926)) (node (lf 35736342732817) (lf 14564270279) (lf 68727060930637) (lf 35736342732817)) (node (lf 837765199746654346) (lf 50033618231379) (lf 1117027414004367540) (lf 837765199746654346))) (node (node (lf 13624270987) (lf 837769598330101906) (lf 990912328639266970) (lf 100065222246416)) (node (lf 118209782145159) (lf 12953493661) (lf 127008828350631) (lf 123158187999296)) (node (lf 1368103) (lf 12175328519691929477130) (lf 1974385) (lf 1368103)) (node (lf 1417357) (lf 5973385299) (lf 136905574121656) (lf 1417357))) (node (node (lf 1171471) (lf 30790016974886) (lf 139103322218709) (lf 1572928)) (node (lf 102814874558611) (lf 4362469408) (lf 132506789404841) (lf 136354072559706)) (node (lf 1035927981128999046) (lf 15906513101) (lf 63228563054643) (lf 1035927981128999046)) (node (lf 1450033) (lf 48934106587207) (lf 3260675) (lf 1450033)))) (node (node (node (lf 11208302727) (lf 132503030849681) (lf 66526426882133) (lf 3178821)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 53332488683600) (lf 136349911810076)) (node (lf 1812127759) (lf 126458200129735) (lf 130307900334251) (lf 136355683172466)) (node (lf 10994520702001000833034) (lf 132506252353741) (lf 13724918087124272185396) (lf 10994520702001000833034))) (node (node (lf 1812062219) (lf 32439284424723) (lf 1794139) (lf 3342697)) (node (lf 117108525670547) (lf 12550824091) (lf 194621209395299) (lf 105565599039546)) (node (lf 123708011454621) (lf 15638077641) (lf 139104396091627) (lf 123708011454621)) (node (lf 1417261) (lf 50033618214931) (lf 66528306077753) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 68725987057755) (lf 119856431841296)) (node (lf 117659959222406) (lf 16980123805) (lf 127558852591782) (lf 133053792796736)) (node (lf 96218610196615) (lf 128656552321162) (lf 62129655382064) (lf 96218610196615)) (node (lf 26941189349415) (lf 7852466261) (lf 68727329366109) (lf 26941189349415))) (node (node (lf 122891) (lf 101717107957927) (lf 139103322218653) (lf 1884262)) (node (lf 981886983818403986) (lf 178126521466952) (lf 136905372803273) (lf 131956428636256)) (node (lf 3825606697) (lf 15906480269) (lf 63228495937586) (lf 3825606697)) (node (lf 35737416622097) (lf 48384350765126) (lf 3350935) (lf 35737416622097)))) (node (node (node (lf 13355835527) (lf 106114751733905) (lf 66526963769429) (lf 3293509)) (node (lf 3422773267) (lf 136902151184565) (lf 15101305049) (lf 131953073193006)) (node (lf 1745010702) (lf 1646665) (lf 129758144512170) (lf 1745010702)) (node (lf 129204361732267) (lf 123709085524113) (lf 136905641320661) (lf 129204361732267))) (node (node (lf 5033385995) (lf 102816619602099) (lf 50583642456138) (lf 3277173)) (node (lf 1237015) (lf 12953542829) (lf 16242262243) (lf 126456320278586)) (node (lf 123158188531868) (lf 15638012041) (lf 139104127639725) (lf 123158188531868)) (node (lf 7315267629) (lf 12470512453668838203410) (lf 66528238960696) (lf 7315267629))) (node (node (lf 95118293049483) (lf 1482931) (lf 68725718605853) (lf 131951059927056)) (node (lf 3959660571) (lf 1135012671697354924) (lf 66527500755017) (lf 128657222615126)) (node (lf 127004935774343) (lf 7315497035) (lf 132506789224625) (lf 127004935774343)) (node (lf 25841342136334) (lf 16443416787) (lf 8389492828) (lf 25841342136334))) (node (node (lf 96216999387271) (lf 101167352135830) (lf 8265136760400524181660) (lf 2031736)) (node (lf 414348759850500108) (lf 14228750536) (lf 1117024664621465800) (lf 128658296356966)) (node (lf 11342766217) (lf 5033746447) (lf 133605898215603) (lf 11342766217)) (node (lf 62126769446957) (lf 14564384979) (lf 3178789) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6e0fd82050d35 0x1a6c32681f90ca5 0x1a6e1c783808c9b 0x130a38dc33505fd) (w 0x1c40ed471d8602 0x1c8626e86768e3f 0x22391c0ed0231 0x12e42684725835a)) (q (w 0x1ca60be827e8e4f 0x92c004472b8506 0x1cbe142827e8e5b 0x141a398c3370a0d) (w 0xd9c38d47338302 0x1cde076811a8e6b 0x14cc30d86430c75 0x6a40f6453385ee))) (q (q (w 0x18ee2bc851c8c37 0x1a4a39cc1f905e1 0x9fa39dc6eb08b2 0x2fc13f473d8556) (w 0x1d0609687368e7f 0x19623a1c19503b5 0x15623a2c12d0252 0x93400447478b76)) (q (w 0x1d2e146826e8e93 0x1d3619884cd0a09 0x15523a7c2650b65 0xca0fac1f509ca) (w 0xcb418d4751802e 0x7a402785208ea7 0x67c105853b0eab 0x1d6612e824e8eaf)))) (q (q (q (w 0x5123adc12d05d9 0x1582302c5f10c0a 0x190c2fd475d8a6e 0x58c26945f98bf2) (w 0x1d7e2ce85848bf7 0x17c62f8861d05ed 0x187636d82c10d91 0x187416b82cd0d6d)) (q (w 0x1d8611082f48c3b 0x223b1c2d10299 0xb92077c0ef01e2 0x18823b2c2f50392) (w 0x1d9e30482f70bee 0x1da6239846f05fd 0x3da3b5c16303cd 0xac207bc0f9000e))) (q (q (w 0xdbc2f440f98462 0xbfa3b6c2ff0b5e 0x6040a6476f88da 0x1b3c14686fa8ee3) (w 0x8340a647738d52 0x5323bac2bf057a 0x185c17b4777840e 0x5142fb86088ef3)) (q (w 0xbdc12c86210bef 0x18262ce85d084b3 0x1dc23bbc20d0eed 0x1dc62e885d30b42) (w 0x79a300c6010289 0x6a4290477b8352 0x1dfe124867c8efb 0x223c0c59d0b05))))) (q (q (q (q (w 0x12e428f4783848e 0x1e1e0b181ea8f0b 0x15923c4c59d0b99 0x13bc26b478b8a86) (w 0xb540a6478d82b2 0x1d360c0874c8f1f 0x58c3bb825f04f9 0x1e4e0b181ec8f23)) (q (w 0x1e5638183b50dcd 0x1e5e36683b50dad 0x1b923ccc4b10de9 0x159a3cdc68d01c2) (w 0xcdc282479d8ea6 0x7aa3cfc5650ac6 0x159a3d0c155041a 0x12fa3d1c3350676))) (q (q (w 0x1b923d2c0530a42 0x1e9e34686fd08be 0x1ea60e181d10a41 0xaca3d5c36f0a99) (w 0x52415247ad832a 0x7dc17842a58552 0x11c026808c8553 0x158c1b7854a808f)) (q (w 0x1ec60c587af8ace 0xbe41b785050acd 0x5aa3d9c79f0a96 0x98c17247b582fa) (w 0x1ee60e0814c8f6f 0x7b40cd81830299 0x70c0d847bb83d6 0x19142f547bd8576)))) (q (q (q (w 0x51400085ff0f7f 0x17b42f580008f83 0x17b62c585748bd7 0x7b40f581c10365) (w 0x1f16146867e8f87 0x1a8636381950d41 0x177a3e3c25f04a1 0x162c2ee47c98a4e)) (q (w 0x14402985248f97 0x644293851e8f9b 0x13402785248f9f 0x1f4e29b851e8fa3) (w 0x1dba3eac5370bd1 0xb2c0a6476f88d6 0x7a23ecc2c70faf 0x16ba3edc1c30392))) (q (q (w 0xac23eec5e904ce 0x97c12747df8472 0x1f8e19e818e8fc3 0x15823f2c15104dd) (w 0x191431347e78a4e 0x63a322c6170c4f 0x197a199c3330662 0x7e434fc69f03ee)) (q (w 0x193434f47e983aa 0x1fae29485de8d3f 0x155a3f6c5b30b05 0xf8417f47ef8a52) (w 0x15940c385048fe3 0xcf417f45058ac2 0x72416e47f387c6 0x1fde21782fe8feb)))))) (q (q (q (q (q (w 0xbfa3fcc1470555 0x9942d847fb87ba 0x8b23fec5cd0ba6 0x140a116c22f028e) (w 0x8be2e685d10316 0x60c3ffc1870ba5 0x200e0e885489003 0x7443d548058bd2)) (q (w 0x9fc0be816c900f 0xbd2405c2831013 0x1efc30b480d84c6 0x1f0230bc2f70002) (w 0x16ca11bc233046e 0x203e2f287bf84ce 0x204616182c10909 0xa0a1cec39d05fd))) (q (q (w 0xe7c17f48138492 0x205e12482ba902b 0x17a23b3c7670289 0x16742f4481987c6) (w 0x20760a886769037 0xc6240fc02d05fd 0xbf42414821865e 0x5f40a644818902)) (q (w 0x208e1f385808907 0x2096025801d0011 0x209e27e842b0b99 0x20a62e6818b0ba1) (w 0x20ae06680cf0011 0x1702416c2490b0d 0x115c21f482f8b16 0xd141a586169063)))) (q (q (q (w 0xcdc19684d69067 0x20de0e8814c906b 0x158a41cc3730a95 0x14a4286483b8442) (w 0x20fe2758566907b 0x21061db83af0c2d 0xe723fbc42d0fed 0x384221439d872e)) (q (w 0x73441c48438692 0x532422c5670ac2 0x5640048847833a 0x37c08c484982ca) (w 0x192409186669097 0x24c0098032909b 0x115c221484f812e 0x214e124858290a3))) (q (q (w 0x1864323862b0845 0xa840a6442385ee 0x18ae1c785528c33 0x134a42ac1ad102d) (w 0x21660ae885789de 0x6ba42dc38d0939 0xc6c208485d838e 0x2186234849890bf)) (q (w 0xbda431c4570931 0x21961c586218c42 0x5342a6815f10ad 0x219e1c4849a90af) (w 0x1492434c55b0b99 0x21b62a6886b838e 0x1d22437c0c907f5 0x1c0d74871835a))))) (q (q (q (q (w 0xbd243ac24f10e7 0x840b648778316 0x21ee13e827f10f3 0x9f413f814910f1) (w 0x46243cc74f0b66 0xa740a6487d8192 0x220626e84c290ff 0x9fa441c1830501)) (q (w 0xd0c29248858156 0x13640118282910f 0x222e0be85d29113 0x160a446c4f309a6) (w 0xc62447c5a10482 0xc62448c3550006 0x1344449c4d3004a 0x134439984d8912b))) (q (q (w 0x225e15a824e8e67 0x9fa44cc4eb0b99 0xc04208489b8b92 0x227e0c08502913b) (w 0x1612450c5890bb9 0x43a451c5a10482 0x3b422148a58176 0xd3e01d834e914f)) (q (w 0x160230fc61f05ed 0x9842d948a9895e 0x1592455c5810b0e 0x19042cb48ad8736) (w 0x13240ba84e88b2f 0x1cc1c141758986 0xedc1d788328c83 0xbde32282f6915f)))) (q (q (q (w 0xd52235c46b0bd1 0x191628f851d00aa 0x168c458c46f0bd1 0x22d610d814c9167) (w 0x22de111821d0299 0x22e618080bf0821 0x17a245dc4570935 0xc241c048bd8ed2)) (q (w 0xad40e181ae917f 0x230e05480089183 0x46a462c4eb0ac1 0x8413e48c780e6) (w 0xa6c2e848c984fe 0x1d460bf87509197 0x203a34fc2e90d3d 0xbcc3c8480f87ce))) (q (q (w 0x17ce2f9800085e7 0x22fac5f50001 0x17fc0a240018bde 0x17fe30181448bdf) (w 0x18020a2c6070289 0x190c2ff46018c8e 0x631e80008bff 0x187a2f9c62d0be5)) (q (w 0x18542fa46038c5a 0x181e02887a48beb 0x11141fe8117070d 0x187e2d0814c8c2b) (w 0x22fa316c1c30299 0x38c158463d8692 0x191e13c87588c87 0x53200bc01702d9))))))) (q (q (q (q (q (q (w 0xdcc2b247918392 0x137c27087668f4b 0x14055880a89bf 0x202e2f9861289c3) (w 0x141245fc0e110f9 0xf7441148cd8a86 0x160c1ef85869047 0x159c0e6854a87bf)) (q (w 0x200c458454b8ac2 0x31c06185f49007 0x117c2ef48b1823a 0x23462cf8898919f) (w 0x234e18583030c2d 0x22a246ac45f1085 0x2ac1e448a9875a 0x236605883c891af))) (q (q (w 0x18c246dc2fd0865 0x1340d848dd8bea 0x23861d6858491bf 0x238e03983930705) (w 0x23962e784cb04f9 0x1cba422c4eb1089 0x7bc177472f8462 0x13ac474c56711cf)) (q (w 0x23b61d683f891d7 0x2342477c17b04f9 0x13bc0a648f1885a 0xeee1dd883291e7) (w 0x186247ac349087d 0x15b42204619853e 0x5322b6c5dd0c86 0x8c439f48f78432)))) (q (q (q (w 0x23e618188328e7f 0x14dc32248fb8616 0x180431984e691fb 0x180646e84b289cf) (w 0x1d9a319c2cf0299 0x1562298c5310a5e 0x72411548dd83de 0xc241c248ff85ea)) (q (w 0x4406188f89203 0x240e29485528023 0x17a2482c2630299 0x38c2b649078b52) (w 0xc24261456d88be 0x38422f84409213 0x138605884e09217 0x14d2486c3690a39))) (q (q (w 0x191229ac50d0376 0xbdc1de490f921a 0xc3a488c38b077b 0xe3c24b430f801e) (w 0x11e423d82fe9227 0x11ee1f0881888f3 0x5dc2df48198fba 0x1cca48ac4e50ab2)) (q (w 0x14a42ec49178816 0xc4427684d09233 0x247618884d09237 0x247e198832d0ac1) (w 0x24862b283370ac5 0xc3e1c1830f0701 0xe1a491c4b91155 0x249618583fb001a))))) (q (q (q (q (w 0x1602493c4b90a39 0xe02494c5a30782 0x17d21aec36106ba 0xe141c0803b001a) (w 0xfec04e83be86c3 0x18bc259492b87ee 0x14e41a8851c925b 0xe141a7838086a3)) (q (w 0x24be130814c869f 0x134a498c3430705 0x5a2499c4d90662 0x18ec3ea4935828e) (w 0x1dc30b463b8a6e 0x249c1b48644926f 0x1f1c15d49398972 0xcd419d875c8f8f))) (q (q (w 0x80c14982ea9277 0x24fe18483f6927b 0x15324a0c5b90bb9 0x250e292851d0346) (w 0x152e17c84ed0a95 0x9f2241c2630905 0x89417a49458492 0x23ae43388ea928f)) (q (w 0x6662ff860d0331 0x126a2ffc38f0935 0x8942b2460d88d2 0x134401281689293) (w 0x974129494b89a6 0xbfa4a6c2830502 0x109417f494f89ee 0x13c448e49518856)))) (q (q (q (w 0x13441978894923b 0xf841b6871a92a7 0x255629c85608e37 0x173a4abc53d05fd) (w 0x1ff24acc5ab052e 0x20ca4adc2fb066e 0xa5c2e8495d81ce 0x25861d6841092bf)) (q (w 0x13cc4b1c29d0ba5 0x42fe80ca92cb 0x17f60c185d28197 0x5324b3c39d0eb9) (w 0x25ae16c896985b6 0x5321d9c3b30775 0x25b60ae83bb847e 0x20824b7c2970299))) (q (q (w 0x101426849718046 0x25d61da893e92e7 0x160a4aac39d12a9 0xe242b2489b9136) (w 0x257e2d0895e92ef 0x10c24bcc8290299 0xbf4218497b85f2 0xe3c481497d85f2)) (q (w 0x1684121858492ff 0xbfc2a1881a9303 0x160446c85829307 0x2616124887a91b3) (w 0xbfa4c3c1870a05 0x8742b249898a72 0x241c17f498b8a76 0x37445849078ede)))))) (q (q (q (q (q (w 0x14f43ee498d8236 0x4f417a498f85fe 0x264e16a87629323 0x17da4cac2fb08fd) (w 0x4720ffc1ff0406 0x180c2cb49978192 0x1fc61b487f08b2f 0x14dc49d847b05fd)) (q (w 0x24ee0c1856688f7 0x20ea4ccc0c90e45 0x93415d483b89de 0x1fee1b487fa9337) (w 0x1cca308c6110475 0x1f724cec4d10676 0xfe24cfc2fd0a86 0xed41fb49a1876a))) (q (q (w 0x268e26e855887ef 0x263a219c2f90865 0x1c6c2e6498f8ed2 0x14f42f449a58bd2) (w 0x17a42e28560934f 0xaf40a649a98a86 0x26b61f185b09357 0x61c28349af8b9e)) (q (w 0x164c29849b18676 0x38c22045938b2a 0x26d625c87329367 0x6f41b183d904b1) (w 0x6f607f80fd02ee 0x149212cc1a90575 0x84c0f543638972 0x138c272853087b3)))) (q (q (q (w 0x26e6162814c936f 0x3a42fa49bb8592 0xa4417649bd81ca 0xbb412d85dc937f) (w 0x7c40f985ee84b7 0x39c07585f29383 0x11d423882fe9387 0x1e2e1cd878a938b)) (q (w 0x7c60f881f30289 0x16020f9c25f0575 0x7aa4e3c3e307b6 0x12bc26849c980fe) (w 0x2736169814c9397 0x7dc17749cf859e 0x274e25c89c693a3 0xf224eac20b03d1))) (q (q (w 0x5640a649d787b6 0x276e0ac84d293b3 0xd5246bc3db11ad 0x2776292851f06d6) (w 0x25c0c6833f109d 0x27860c0816e93bf 0x21b649384b910d9 0x254c4f1c33b05fd)) (q (w 0x160a4f2c4b913a6 0x20f24f3c2430b42 0x5640f348a99152 0x27ae15f89aa93d3) (w 0x1aa4f6c1c90ac9 0x46a4f7c10f039e 0x53c0ee49f181c2 0x51c105879e93e7))))) (q (q (q (q (w 0x27de1b383a493eb 0x7244fcc25f05cd 0x1604130824e93f7 0x71c0a649fd8b0e) (w 0x280610282ee93ff 0x158a501c1630501 0x6040b44a05838e 0xc44503c4d109b2)) (q (w 0x149442e851c9413 0x282e0fd865090bb 0x9ba506c2390ae9 0xbb43374a0f8472) (w 0x284e0e8854c9423 0x285600e801f09b1 0x262250bc4eb09a5 0x12c437449898f46))) (q (q (w 0x286e29485da9433 0x158250ec4b10ae5 0x278c2e74a1f89ee 0x225c29149e38eb2) (w 0x14f42f4836904be 0x112c15a85248a47 0xcec46c85cf0eb2 0x2c429182ff12a2)) (q (w 0x271c2ce85830b02 0x1d6412e87d68a47 0x2c429185d11052 0x148e2ce85830b02) (w 0xdae28f836b0a49 0x9a44bc1f90cdd 0xe4c2ac4a21862e 0x289621486749447)))) (q (q (q (w 0x772513c07b0239 0x7e41774a2982a2 0x28b61c7849c9457 0x46a517c0c907f1) (w 0x1d143374a3180de 0x19c4209893e9467 0x16041d683c50cee 0x28d622b8680878b)) (q (w 0x16041e283ff11b1 0x25ec43643c5938e 0xffc46c844b090e 0xf144e385810a46) (w 0x1e8c0c185ce878b 0x68c0a682ff09fa 0x112c4f1852513ce 0xf141ff88d906a2))) (q (q (w 0x160c2c080b1138e 0xf1629d851e86a3 0xa8a4bdc1d10a3d 0x9740a68759057e) (w 0x160405888290ba2 0xe0a1a8c3510b06 0xc241c349e3871e 0x147a51cc701146f)) (q (w 0x183a509c36b1426 0x6ca0cbc1970be6 0x79a307c1e70386 0x532412c1e9104a) (w 0xf7c3a74a3b8336 0x70c15d474f8b06 0x28fe4998318947b 0x1b2a520c4b909b1)))))))) (q (q (q (q (q (q (q (w 0x134a521c6d10612 0x5f40f34a458972 0x7442f44a478306 0x7b40cf87c29493) (w 0x29362a289f49497 0x67c527c53f0a3d 0x115c22c869894a3 0x295614a814c94a7)) (q (w 0x1a1252bc39d0acd 0x158a52cc6bd08b2 0x18c425a4a5b8a6e 0xd241c04a5d8bee) (w 0x29861a4838294bf 0xe1a531c2c90299 0x5841414a658602 0x295614c8a5494cf))) (q (q (w 0x294c34584690de1 0x29ae2c586ec94d3 0x1ee2536c2510575 0xdc40364a6f8306) (w 0x7aa538c08d012a 0x6a44ee4a7382fa 0x23862c488e094eb 0xaf453bca470299)) (q (w 0xcec3f14a79857e 0xbe417d84848fc7 0x1e9e53487a6890b 0x12b2534c2a105e9) (w 0x6a43d74a7b890a 0x12241e44a7d83ce 0x5940f54a7f890e 0x55c4e44a81942a)))) (q (q (q (w 0x69c004814d1507 0x1f40044a858336 0x2a140f4807f150f 0x2a2603f81e4950b) (w 0x7aa40ac3991029 0x230c545c01b0042 0x2a3e140827d151b 0x844548c20b0299)) (q (w 0x2a560cf83c49527 0x173c2e8833b113d 0xbec44f85d2952f 0x2a6654b85b107c6) (w 0xea61d482f90755 0x272a1d5c2fd0749 0x7340f349cb8602 0x1340d94a9b838e))) (q (q (w 0x51c5238a9d83d6 0x152a54fc18302fa 0x1f522a5c2fb073a 0x13ac2b14aa184ce) (w 0x2a960c185689547 0x110a553c4070501 0xe8417f4aa98692 0x275e4a889d69557)) (q (w 0x1c9a556c1950a1d 0x134a197c33b065e 0x141e44aaf89e6 0x13b417f4ab18632) (w 0x13c417f4ab38a72 0x2ade02980fa956b 0xb86170814b05c5 0x174a171c12105e9))))) (q (q (q (q (w 0x99c3c84ab98536 0x2af620d86749577 0xa6417a4abf8cfe 0x94a561c20d1583) (w 0x2b16130857d0162 0x2b1e17d82fd074d 0x1c3a55fcabf0ce1 0x98413e4ac98692)) (q (w 0x2b36562827e9597 0x79a567c0cd0011 0x2a4129404d809a 0x532568c28104fa) (w 0x6ac3aa4ad382aa 0x13602681ea8eab 0x1ebc2e783e31311 0x6040f543e38ba6))) (q (q (w 0x13e43d74989830e 0x104c2e98abe95ab 0x2b664ec84ba95af 0x19c2201c40311ad) (w 0x168c23548d7957a 0x299e0678a6688d7 0x21255ec14715a9 0x35a041c0830006)) (q (w 0x1fb2042c0d5000a 0x12e444940d587be 0x26240a640d78e4e 0x224e25884c48fdb) (w 0x278256ac52b0ecd 0x199256dc025099a 0x71c0d94add8722 0x131a56fc1e7009a)))) (q (q (q (w 0x18c425b4ae18612 0x2b961b3835495c7 0x2952573c25f04fd 0x140b64ae985a6) (w 0x6c1404aeb84a6 0x2bbe14b887e95db 0x22578c163152d 0x1444124af3833a)) (q (w 0x134c499850680a3 0x1c1c26e871895eb 0x147402a81ae95ef 0xe4c32c4af98a3e) (w 0x173c130827e95f7 0x2bfe120827c95fb 0x2c0628f836b0a99 0x2c0e37f84dd0e19))) (q (q (w 0x111251fca3f09b1 0xd242894b058692 0x2c260aa827c960f 0x1b2585c33f0065) (w 0x9243a7437786ee 0x3540ae84ba8e9f 0x2952586c249128a 0x99c0a64a55857e)) (q (w 0x2c461c98660961f 0x1aca295c52b0c2d 0x16fa359c6b10b16 0x36c2fa4b1389ba) (w 0x22842e840db81ba 0x228610b81e881bb 0x2c5615d82c90775 0x2c5e10c821f0775)))))) (q (q (q (q (q (w 0x9244a2802104fd 0x56c1dd827e9633 0x299c5674b1b8042 0x12ec18a84d6959f) (w 0x2bb600e8aec963b 0x2c7e19b83350ba5 0x2c86124823f0b61 0x2c8e15d804b0fb5)) (q (w 0x132592c16103d9 0x1f4430d4b278392 0x2c040e6851e9653 0x2cb6066827e9657) (w 0x25b613f896d0501 0x238622088e10bb9 0x13e44d7c9af1571 0x173c4d685d2965f))) (q (q (w 0x26dc20e85bc9663 0x8e41384b338a62 0x2cde0e88562966b 0x98c53b4b398436) (w 0x2cee294867894ef 0x1cda59ec2a30ba1 0x120c13f4b3f80e6 0x37c3454b418506)) (q (w 0x2d1608d87371687 0x4f25a3c0c90cd5 0xe7458f82ff0736 0x173c2f185a90ad2) (w 0x88427c8a6905ae 0x16742e74b499326 0x2d3625886e69697 0x2d0a5a7c3490dc9)))) (q (q (q (w 0x18645a44b4381da 0x53c0c881e68c33 0x2d4606486709693 0x18625a9c5c70ac5) (w 0x384342461985aa 0x2d465a8866a96ab 0xe1a5abca610d59 0x2d6e1848b5980f6)) (q (w 0x293a5aec0c904e5 0xa6c13e4a4f8346 0x2d8603d81dc96bf 0x1bfa506c3b51419) (w 0xe141c183090692 0x1fa432686d496c7 0x1ab40a886fe8c9b 0x8a23a1c1dd0e86))) (q (q (w 0x14a455647e98306 0x2d96003824e955b 0x24c04781850451 0x2d9e14682f08453) (w 0x1fe25b4c2490b09 0xe4c3f747f98296 0x2a6e0b18a9a96d7 0xf225b6c4610c05)) (q (w 0x83c0a644e189c2 0x18825b8c20916df 0x216a5b9c46508c2 0x11945b6485b8842) (w 0x2dd62b58ad096db 0x29762c5859514b9 0x2dde269898915e9 0x2de614782890bed))))) (q (q (q (q (w 0xbfa591c1a71645 0xd942994b7b9266 0x2df60d581e88a67 0x1a225bfca15147d) (w 0x5840f54b8188d2 0x2e1607485ea9707 0x2aba5c3c4eb0b9d 0x2fc08e4aaf82b2)) (q (w 0x2ace55985649713 0x288a5c5c0df0d11 0xf7c1e44b8d840a 0xe4424d4b8f8b0e) (w 0x2e4e0a782749723 0x7aa5cac8f10739 0x2a744f44b9780de 0x2e6e06285ea9733))) (q (q (w 0x27825cec4ef14b5 0xf4c2cd4b9f803a 0x62c52d8a9e87a7 0x2a7e22c849a8b37) (w 0x1314264832509d1 0x1e8c1b982fe864b 0x277c2b444c98aca 0x1e8e0728b8489d3)) (q (w 0x2e6a5c2c5290aa9 0x108424b4b9b8182 0x2e8e22b85dc9743 0x15da5d2c195055d) (w 0x93a1e9c57307a6 0x14dc2b24ba78162 0x12e42d18b7a9753 0x13261f084c896f7)))) (q (q (q (w 0x2eae22b80ed11c1 0x28fa5d6c0791379 0x3e45d54baf8972 0xd244534bab81da) (w 0x7040e685209763 0x159c2a3894e9767 0xe6c55545478aca 0x7a22a3c547129f)) (q (w 0x1345464847908e 0x2a360b18a0304fa 0x2aae54b82611531 0x2a3a2cdc2110b35) (w 0x12c42bb4a8f809a 0x2d2c19d8986976b 0xcec2e849878c12 0x25664ac85ab0a06))) (q (q (w 0x2dea5dbc14f098d 0xe842b34b7b8a7a 0x12c42894bb989da 0x97c131827c9777) (w 0x2efe0c58562977b 0xbfa5e0c07b0e6d 0x6444504bc389f6 0x2f1e03d81da978b)) (q (w 0x158a5d9c04f1765 0x85443d43e387c6 0x1a625e4c29b09d6 0x1a0a5e5c6950b16) (w 0x202c11e4bcd851a 0x1c6422b86ee847b 0x5164e181449017 0x2f3e15d81c305cd))))))) (q (q (q (q (q (q (w 0x19a25e8c5f303e1 0x53c0ec8bd383d6 0x8f20ecc1ef00de 0x13e42b3409f813e) (w 0x2f5625c836a847b 0xf8a2a0c5410a41 0x15fc1a84bd789f2 0x7245514bd98afa)) (q (w 0x10641fd4bdb83a2 0x68c2a04bdd8606 0x2f7e51386688a83 0x2f5a5f0c0710c95) (w 0xe3c32f4bd78442 0x6041404be38722 0x2f9e27984d697cb 0x12725f4c0730239))) (q (q (w 0xcec2184beb8722 0x2fb62e885cf07c2 0x2fbe27c82230acd 0x66c5f8c20903d1) (w 0x2fd63e2866a97e7 0xf125fbc7c50cdd 0x5540f54bf98346 0x220c0f54bfb841e)) (q (w 0x167446c4bfd82aa 0x30061f8844097ff 0x4624bcc59d12f1 0x158a600c4991802) (w 0x1c7a601c4f90446 0xa343274c0583ee 0xbb40fb8c078cc6 0x13ec2b34c0985de)))) (q (q (q (w 0x21461a488509817 0x303633284570cad 0x303e34980e10dd5 0x1882608c3911175) (w 0x1042231c46708c6 0x27cc140446794ca 0x30060768c0094cb 0x2992609cadd0935)) (q (w 0x89a60ac11d017e 0x5745684227830e 0x30660bd8562982f 0x14845d4892113ed) (w 0x13ac2e94c1b8a6e 0x1b7406486a6983b 0x30860738616983f 0x110a611c15d1289))) (q (q (w 0x309622a849b06b6 0x3d2613c3bb10f5 0x3ea614c003000a 0x1582615c003000a) (w 0x2b42113c565044e 0x30b62e986090302 0xc6a350c6a10e19 0x30be1aa84110006)) (q (w 0x134a618c1f916cd 0x2e82619c18b02fa 0xecc2204ba1871a 0x14e445643b38886) (w 0x30d622b8706915b 0x15da5e6cbcd0d2d 0x5fc00b4c37876a 0x1c3c22b86e8802f))))) (q (q (q (q (w 0xb7c0e7810e9873 0x147c0e18af89877 0x160c0588758987b 0x2e9c2c147598b02) (w 0x18743434ba78b02 0x310629388c4987f 0x113a621c5a10b9d 0x21c41b54c45875a)) (q (w 0x311e17c89b490e3 0x1a1a1d8c3b10c2d 0x11643434c49824e 0x268408884409897) (w 0xd342224c4d876a 0x61c3dc434d81d6 0x314606f811a989f 0x1c32471c34911c5))) (q (q (w 0x314e37f87091626 0x1afc3618b130d8d 0x49c095864a98ab 0x97c133858298af) (w 0x316e06f87ac98b3 0x12ea62ec6c70d2e 0x6543844c5f89ae 0x1cdc3644c618d86)) (q (w 0x5240a5822a98c7 0x282e50586c28457 0x288a632c1271095 0x15ec15d4a2383f6) (w 0x11a42ff4c679602 0x2e2e5c586b898d3 0x19b2635c12d0cdd 0x31be3398c6d9782)))) (q (q (q (w 0x30524b9c9731119 0x23dc3244c1580e2 0x2d2c56848f78256 0x199a638c15d09e6) (w 0x14dc41d4c73824e 0x19b403d8c5098eb 0xe2424e4c778cce 0x31ee1618c7698f3)) (q (w 0x27c263ec3090e01 0x199c3398c7f80f6 0x31ee6398c7a9903 0x320e24d83910c91) (w 0x31ee33782d718f5 0x249a642cbe30939 0x1942643c363038e 0x252433d4c8980e2))) (q (q (w 0x126c2ff85270712 0x1e9c34085df1906 0x19ca4a4c437091e 0x123c55f8c8b8916) (w 0x122c5c086e2991b 0x199a5c0c48f0f4e 0x1264647c68108d2 0x126422b8adc9923)) (q (w 0x11a43494add893a 0x28d46414c938e2a 0x325603d811a9907 0x15342278af906ad) (w 0xbf41ed8007014e 0x10c424680d317da 0x132c5c384f1080e 0x21ec46488cb0b9e)))))) (q (q (q (q (q (w 0x97c1338bbd04fe 0x31a433d43578296 0x219a5f6c6810cce 0xb4c5f68565191e) (w 0xd5c0a681d10392 0x32421abc48f03aa 0xb3c4a4c949191a 0x534169894898d3)) (q (w 0xd5e1ab894998d2 0xd5a634c4130931 0xa6c4a4435793d6 0x273c639435786ae) (w 0x88411e435786ae 0x87c0998a689293 0x32141c489489923 0x325e1ab8c91093a))) (q (q (w 0x1baa64cc931089d 0x2f8c64c86571446 0x9f40848101158a 0x61c0c084f914d2) (w 0x104c4658ab909b6 0x1ec1608299192e 0x1b2264bc3571922 0x126c22b8c0d167e)) (q (w 0x104c55c84f917c6 0x324464b843715ba 0x2e2256ec2c106ae 0x6041408c9780f6) (w 0xa6411085671933 0x323424e838906ae 0x4cc17a4c9b95ba 0x326c6424c9d843e)))) (q (q (q (w 0x32341ab8299193a 0xa6464e8c8315ba 0x25144d74add86ae 0xa640a4817b030e) (w 0xe244a48c929937 0x2b7424c849d071e 0x13e45f6494986ae 0xa64245894915ae)) (q (w 0x2526247835715ba 0x2f5c5f6c5ff0dd5 0x2b7414c89490f4e 0x25262478357028e) (w 0x12642098c991571 0x252456e8a530532 0x323424c494986ae 0x10dc56e8c8f1292))) (q (q (w 0x294c3d3849894a7 0x199a529c48f15ba 0x294c6468c8f98fe 0x19ea4a4cadd1292) (w 0x2b7624d8a53871e 0x3274649c12b0c91 0xd5c14c894918e6 0x1d8614c876086af)) (q (w 0x19ba4a4c9130cf5 0x251a1abcc7b06ae 0x14dc57c49478266 0x326600d881298f7) (w 0x1bc264fcc830ce5 0x3b43784c6398c6 0xdb423e4ca18d92 0x317662e870c9947))))) (q (q (q (q (w 0x309a60bc149182d 0x2cba613c29b057e 0x1492597c2990292 0x296435d4ca5835a) (w 0x175e2eb855294b3 0x884653c4ef0f5d 0x10244104ca9828e 0x38435d44098046)) (q (w 0x21ea656c6851957 0x2bac5684caf84be 0xba41ab4aeb90f6 0x212c391868a85d3) (w 0x32ce1608c729963 0x1baa65ac1fb03b5 0x5ec5684cb78fd6 0x2ce659c814c9973))) (q (q (w 0x23404983390065 0x1c5c2b686ee8673 0x1c5e36387190d2e 0xdda585c18d1615) (w 0x75432641d383a6 0x19361348b4686ef 0x2bf24b9c4f312e5 0x13e45e44afd852e)) (q (w 0x23de47b8c6a968f 0x2d02597c619165d 0xa746164b418386 0x274609489d09793) (w 0x26ba616c29d18e1 0x52458649af8536 0x2f5e30c8bd6961b 0x200a638c4b90b01)))) (q (q (q (w 0xcd44ad48038b46 0x2f260a48bc892b7 0x151a616c1491859 0x49c4f8421d843a) (w 0x32ee1c883828a8f 0x5321d5c2fb0755 0x32e264dc2bd1936 0x1d465d422b8456)) (q (w 0x7040d840758ca2 0x2b0610f8ac08383 0x19d265cc5290de9 0x37c33342e985d2) (w 0x31840fd865c9977 0x8ac47f4c61832a 0x117c342422b85ea 0x48c4f84cbd8d76))) (q (q (w 0x1a64660c071197f 0x1a52661c6650de2 0x330633086ed1982 0x26ba64dc1c91935) (w 0x173a4d7c149030e 0xa6c12f8267168e 0x268418486e6968f 0xe4c4804cc587f6)) (q (w 0x332603d8384998f 0x38c3734ccb8712 0x5543bd4ccd8d1e 0x33460b18af4999f) (w 0x1a02000c0010c21 0x2a3433446118f96 0x176c22f8bca99a7 0x29ae2ed8a6b0bbe))))))))) (q (q (q (q (q (q (q (q (w 0x8545e5c80d0299 0x34a66ac7610cd2 0x81c3194cd78156 0x2ba657482f5041a) (w 0x1343074cd998e6 0x9fa307c2f302c6 0x7ec5b54cdb9712 0x1c040fd865a99bb)) (q (w 0xa0411f8ad299bf 0xaca670c2bf04fe 0xba43344ce38322 0x33960cf81e885d3) (w 0x38c47082310c85 0x14c42ed464388be 0x305e14c8c168a63 0x47a38fc1fb0e3d))) (q (q (w 0x339e037866d1686 0x273a674c0d9023d 0x1344154ceb9582 0x1b1462d870a99db) (w 0x164411d46c58d2a 0x16460f789f28477 0x22aa2a5c54b05fd 0x4845134c5b9046)) (q (w 0x33c605f866919df 0x21ea679c4dd0c55 0x2d1433648ef91de 0x79a67bc07b19eb) (w 0x11643774a9d953a 0x211e3bb884699f3 0x2cb2425c84b0d1d 0x22ec3404b2d848e)))) (q (q (q (w 0x2df603e8b7c99f7 0x254048805b027d 0x254083809099fb 0x33fe03d81de820f) (w 0x19ca680ca2b0cdd 0x20244094d0388ae 0xf9c2c248098492 0x341e516867a9a0b)) (q (w 0xaec684c19103b5 0x3436037811c9a17 0xbb2687c4590bfd 0x2fc08c4d11850a) (w 0x34561e085849a27 0x3122625cc4b0d99 0xed43664c49825a 0x346609686d09a2f))) (q (q (w 0x1b3268dc1310ccd 0x1a0268ec6d3160a 0xa1460a4d1f90c6 0x2282154c1f70552) (w 0xed45da48a180fa 0x3056076866c976b 0x2d66184834916b1 0xbfa690c8f50cf1)) (q (w 0x7c417848cd919a 0xd6c2ee86030b72 0x115c4df88310936 0x19a20f8c421083e) (w 0x1f4a1adc66d1782 0x31ee63d8d238386 0x844692c15503cd 0x27d629d89f49a4f))))) (q (q (q (q (w 0x2212694c7db0299 0x207c1a048858162 0x31bc3344d2b89f6 0x30d661a86e69a5b) (w 0x34be05680af0b0d 0xec2698c82308f9 0x14f445e43b18772 0x168c68a48bd85f2)) (q (w 0x34ce1e385869a2b 0x1fe41404d358496 0x34e601783409a6f 0x236a69dc1e90cd1) (w 0x5443a548db85f2 0x199c09786488e97 0xd040c2802e825f 0x72c036402f8ace))) (q (q (w 0x1b0c3f586c8830b 0xa8c2e941cb8d82 0x226444684eb0b5a 0x34fe534814c9a7b) (w 0x1bc26a0cbf70d49 0x1ba26a1c70f1552 0x28a43524cb7996e 0x233a6a2c07b0da2)) (q (w 0x1b3436986db0a52 0x19a2467c6d50d0e 0xf66037807b07b2 0x1c8c08e80730cad) (w 0x352607684409a8f 0x195a6a5c3ab1945 0x324c33a4d4d9722 0x1bd409686d29927)))) (q (q (q (w 0x354609686cc9a9f 0x5326a9cc6b0ce9 0x2d3c4534d558316 0x4943454d578dea) (w 0x2ec65d886ea9ab3 0x11f26adc0f911c1 0x30126aec2f905f6 0x22620cac657032a)) (q (w 0xeb447a4c058b42 0x35861108a689abf 0x194a6adc0ed1ab5 0x356a6b1c6cf1722) (w 0x25043ad4d5b88a2 0x5440ef4d658932 0xa0c03f872c82a3 0x12e41b98d309acf))) (q (q (w 0x96c2cb4d319272 0x126c1eb838b071a 0x19d22cbcba310c6 0xdec4534ba3825a) (w 0xa1406e4d698e6e 0x1e926b5c75b01bb 0x12bc62d47a586da 0x21144688ca298b7)) (q (w 0xdb41b985049947 0x21de43b85629adb 0x217a6b7c2251019 0x13a242fc0050152) (w 0xdcc1b682250266 0x356c33944e986ea 0x35c627c89629ab7 0x19226adcd5b0d01)))))) (q (q (q (q (q (w 0x2a43234d738252 0x35d603d86688c8f 0x1ffe15087ff14d1 0x1bda6bbc1250ccd) (w 0x8345344cb99972 0x1f863f085849af3 0x20f25d8cbb10e11 0x31ac24c4d7b8692)) (q (w 0x35fe5e086e49afb 0x1a326afcd5f1155 0x1a3662486cf024a 0x110c24d837b1689) (w 0x11440768d5706f7 0x360610b81ea9893 0x1c8a624c4891891 0xc446c1c411017e))) (q (q (w 0x356c6a483ad08f2 0x360a6c2c4511892 0x160423c85e1123e 0xe3c6a48bb1075a) (w 0x355c6c284bb0936 0x31242448d5b08a2 0x247e10b89208bc3 0x31ac5d8c4890ce9)) (q (w 0x178633985e11893 0x11fa6abc4770ce9 0x24e425c83731252 0x1e414680ca9273) (w 0x1cdc176809d0696 0x3b408c8d49114e 0xfb424486fb0d9e 0x2652065c67308a2)))) (q (q (q (w 0xa442f7499585f2 0x1144076837a8bdf 0x2fc4b08d4886f7 0x35a424d49618e46) (w 0x312433980cb08a2 0x360e39186e48197 0x1d7a6c2c2ed0d9d 0x126a6c3c40d0c8e)) (q (w 0x1fec6174d8997c6 0x98c0a687a906d2 0x20a430489951272 0x1b923fdc4890b3a) (w 0x25845f64c2f92c2 0x13dc1988d53185e 0x361c2f087fb08f2 0x167430485cd0912))) (q (q (w 0x356c15684510196 0x178603d811e8197 0x31cc1bd47fb81da 0xb5c24486730cea) (w 0xac2065cd5b0196 0x109c3b4437b81da 0xf844ca8434884f 0x109e6ad80cb084e)) (q (w 0x25864ca89391ad9 0x2fb66ad8d57084d 0x2fb420984511af9 0xb5c2134bed8196) (w 0x3522213cbed1ab6 0x231425d8581075a 0xdb46ad859d08a2 0x10a41f0847f06e6))))) (q (q (q (q (w 0x104c4a480cb084e 0x11440658427144a 0x10ac6ad84790ce6 0x16125f6c0cb084e) (w 0x1ea40a6825f07fe 0x25242ce875d09f2 0xdb41b48413144a 0x10a41f0845108fe)) (q (w 0x2fb406584271ab6 0x32c213842b08f2 0x210c34340cb9ab6 0x35dc33744278da6) (w 0x28962578d7a88f3 0x22a25f6cbf505d9 0xd2448c88f50b12 0x30be065866c9153))) (q (q (w 0x199a5f6cbed0cdd 0x23543844d5793e2 0x35de03d81509ab7 0x1ec36881510d49) (w 0x1206244848082a3 0x11c623884750a95 0x152e3288b910d79 0x329a6c3c3910c81)) (q (w 0x4242404ca7828e 0x34161ee8d049b17 0xe2c1de80e71551 0x126c47a841f0842) (w 0x2fc2334d8d90c6 0x1cc47a8be9075a 0x119e37a86590692 0x304432e8d8d0cc5)))) (q (q (q (w 0x16540a28aa89b1b 0x17040fe8201018a 0x119c5b38be90826 0x1bd432c86a90ee6) (w 0xfb46b18d8d0df6 0x11c42b58451028b 0x69c53b4d638902 0x251406680090ff2)) (q (w 0x9240b18a670506 0x358c60986fc819b 0x30bc2388451019a 0x11c46a588450902) (w 0x35942cb4d638902 0x27260b289c88b2f 0xad400483c70b09 0x36360ac89e9009a))) (q (q (w 0xb24162880f029a 0xb2441c8aa31b1f 0x358c41cc2171392 0x28ca6b1c481185e) (w 0x11c46178d631072 0x11446a648398902 0x23ac6c74d4d8dca 0x35446a682171392)) (q (w 0x20e435d86e50d9a 0x1204065845108e2 0x1144238854a9073 0x342c06c88c68a97) (w 0x19640a281f70492 0x1ec2b586fd0d9e 0x304e0a28c129a9b 0x21143348c831a99))))))) (q (q (q (q (q (q (w 0x11442a584711a96 0x152e41c84810196 0x2116422871b1945 0x2f42641c7490f79) (w 0x28406280eb04b6 0x2d9c47a8a270236 0x1b3c37d86a900f6 0xeb444e4bd18dea)) (q (w 0x22761a488f5070e 0x1c340f8841f0779 0x2fc08d80e7113a 0x289c20983270716) (w 0x15ac1f684990936 0x18c0d841f180f6 0x7c43344ca380b6 0x11c43348bd108a2))) (q (q (w 0x19bc22884811072 0x274210891097a3 0x126424d8a27079e 0x1c3c37e871911ea) (w 0x15ac22883ed17a2 0x20e4240866908e2 0x2f4606788129223 0x2c3411181890119)) (q (w 0xb2415d814d11be 0x92408282c5021a 0x20e46c584811222 0x11c44228c2f0a96) (w 0x3594377454b8902 0x1b3423886e5108a 0x1204228854b0de2 0x31ac23886748a97)))) (q (q (q (w 0x34822a5c4810a96 0x114425d88ab075a 0x152c41cc4bb1046 0x85c6c3865091bf) (w 0x122423e86bd0f4a 0x208c06586c10692 0x1e92488c54b0976 0x279c244847d1526)) (q (w 0x152c25d88231222 0x239c6a2491191be 0xdcc1b6856503de 0x12ec411848908fa) (w 0x354c48886690a96 0x100c44d49118912 0x226c6b88a629137 0x279c4888249105a))) (q (q (w 0x12ec24088df185e 0x27322a5c6730a96 0x161425d825f1952 0x11f41ee83e71046) (w 0x226e10a84890f4a 0xef4257852d0a19 0x1e9423e83cd1046 0x2e8403a80a1044a)) (q (w 0x11c435e88311552 0x19a42b5845107da 0xd24240854b1136 0x1d606586c90d82) (w 0x1d425d88231abd 0x32c22886c10d8e 0x1d6240854b0582 0x1972112c4711089))))) (q (q (q (q (w 0x104c1c880bf113a 0x19d424c849b144e 0x1144334807b1926 0x208c244847d09d2) (w 0x1d444d82250976 0x1aea03ac54b0902 0x152c06580750582 0x4ac5c840758902)) (q (w 0xeb462d8d7a844b 0x1b0436486c311ea 0x2fd417544e988a2 0x211640788528a97) (w 0x119e5198c1308cd 0x119c10789c91b19 0xb14164880f029a 0x13a4066856b08a2))) (q (q (w 0x51460986fc88cf 0x26c44e441459466 0x363244dc165163a 0xb24407814d041e) (w 0x514233889b058a 0x11442b584e9019a 0x208c48b88aa819b 0x22a437b40cd819a)) (q (w 0x1b520a2c6fd0dea 0x119e36d86d31152 0x19a4274c377178d 0x17fc0f887149137) (w 0x19a40a2846718d6 0x7c62068812828b 0x512233cb6902ba 0x12246ae80cd08a2)))) (q (q (q (w 0x336065848100ea 0x1bf437a8d7b0ded 0x13cc51d81ec828b 0x59420884d70036) (w 0x2cc004489d862a 0x15ec523840f034e 0x13cc41485d309ae 0x42c164814d02b2)) (q (w 0x42e4c0889d020a 0x42c2bc88291375 0x22760ac8be68217 0xffc202898114c6) (w 0x42e22881cb0216 0x237e18a816509b1 0x279c1648aaf0299 0x32c22881cb0216))) (q (q (w 0x42e24080cd00ea 0x342a488ccb90df9 0xaec023837700f6 0x15ec3f481890f7a) (w 0x19a427988290ba6 0x1ef622880cb0396 0x51248bc17d09ad 0x4143de84131afa)) (q (w 0xb24162814d0212 0x120424484af0396 0x33422880cb00ea 0x3bc64141058216) (w 0x279c4b98a628213 0x32c06681050cda 0x19b2066c6730902 0x120406580cd0582)))))) (q (q (q (q (q (w 0x19ea066c6731072 0x252437a41059152 0x5161c788ba8217 0x1b520e5c7091a9e) (w 0x1ef645486f71ad6 0x72e3de81cb0de9 0x1bf43dec12d0bfd 0x42a41cc6db0e2a)) (q (w 0x20e40e58413020a 0x114403a80cd0912 0x1204065866d0582 0xa3417640758ce6) (w 0xdcc1b4877c819b 0x1f46a58566820b 0x7a40ab800913c2 0x27d40a6821103ce))) (q (q (w 0x72e09680cc8217 0x1c4c36a86f70d5e 0x220445c82708e27 0x20e637986a90ee6) (w 0x28cc26e88dd1509 0x20e41c785ff1a32 0x1b643de86fa9073 0x42c16087131072)) (q (w 0x12bc1188243049a 0x208c1f08b690b0a 0x41423e83dd07ce 0x11440d484891a62) (w 0x42e61780750902 0x2fd4335881d04dd 0x1a946a087e484df 0x1614118826f0da2)))) (q (q (q (w 0x35b423e83dd07ce 0x34c46ae810b0cd2 0x120416080750912 0x31ac37b426f985e) (w 0x2fd417582ed03f2 0x122408586690cde 0x30bc24082c104de 0xf741f38b6884df)) (q (w 0x14842068b408e27 0x2da423e836906e6 0x1d4698871310f2 0x42c244826f0492) (w 0x4a4463410b985e 0x1c046bb86ae84df 0x1af409685968fcb 0x298a096c6c90d6e))) (q (q (w 0xf741f389811052 0x165e082847d12a2 0xf9c4c088291679 0x13e44dc481d87ba) (w 0xda42a0836d0ac2 0x20e640e847d06e6 0x26041138c030299 0x1c6c1ff854106e6)) (q (w 0x165c41c87f112a2 0x12240968d5d0902 0x15ac06580750216 0xf9c117422788a2) (w 0xf9e6ae847d12a2 0x5443f287bd0ce9 0x41429086690322 0x89c1f3837306d2))))) (q (q (q (q (w 0x32c2b58451025a 0x122403a8d310216 0x32c1608c2e8197 0x2cb439240cb8902) (w 0x14842a08aef1632 0x1c4c23e837306d2 0x1d4244810b185e 0x1a1a03ac6730196)) (q (w 0x210c38640cb93e2 0x3042fa410b8d2e 0x4b6310807700f2 0x109c22880cd0215) (w 0x19cc244868d08a2 0x122449c410b8cd6 0x31fc347422780ea 0x30c42ff86fa87cf))) (q (q (w 0x1aa42ff86ae884f 0x124027808c88fb 0x148409f818d06aa 0x22dc0a682b514b6) (w 0xeac16382cb1a2a 0x14dc4b0850508fe 0x7a2240c075132a 0x1bc3318bf316de)) (q (w 0x1bec0708547118e 0x90c06686ef0d2e 0x6a4082847f1a2a 0x109c33d424380ea) (w 0x11f422882430cd2 0x89c61784510902 0x19d2085c4890216 0x19bc244810b1a36)))) (q (q (q (w 0x42c1668c2e8217 0x1d461782c300ea 0x89e1a48d868217 0x1962121c183130d) (w 0x1b9437a86f711c6 0x32e06586cc884f 0x362223ec3e11039 0x2a945a5448198ae)) (q (w 0x109a2a0c14d09f2 0x1fa40c480970902 0x227409f84f31696 0xffc20285810976) (w 0xdd40a685411052 0x179c16382cb06da 0x1674228847d08fe 0x1d40858c2f0912))) (q (q (w 0x11f61ff875e86eb 0x14840a682b51052 0x179c16382cb06d2 0x1206244859d08fe) (w 0xf844c088290fad 0x30bc1ba848107ba 0xb0c03a810b0b3a 0x30bc1668075185e)) (q (w 0x11e4513410b80ea 0x21121bac669017e 0x179423343dd8976 0x1d41ee82c70fae) (w 0x20221eec10b185e 0x534415881302b6 0x41429082c7035a 0x24e423f837306d2)))))))) (q (q (q (q (q (q (q (w 0x1d408582cb0e26 0xf7461782cd0912 0x100c13f410580ea 0x2da41658aef0c12) (w 0x414617859d0492 0xa0a03ac0750216 0x34445014105959e 0xdce131827e8217)) (q (w 0xa021eec14d0776 0xf861ee8155148e 0x1fda201c01b1649 0x1eec33444679352) (w 0x150630f88d88903 0x25e22cbcc050299 0x167c414461f84c6 0x1c9618e8d388e27))) (q (q (w 0x1d7e35d89f10d09 0x19123dec01d02dd 0x17423f8c3970ab6 0xed4339481d894e) (w 0x7a2422c3fd1073 0x1fc2454c1e7173e 0x15945518563097a 0xd245b186de9173)) (q (w 0x1b9c48086dc91bb 0x2d5249cc38311ba 0x26aa4a4c1190e46 0x331a4b0c2bf165e) (w 0x994151497980e6 0x26a62298532930f 0x16a4151818314ad 0x334a4d5c2650c32)))) (q (q (q (w 0x28ac176828503de 0x2b2c2e849b185de 0x8c18c49b9852e 0xa7444e842f1406) (w 0x115424d496592ca 0x67c0f349cd8716 0x17d24f0c14d040e 0x126c1c18b73007e)) (q (w 0x27d60798b1493cf 0x28ee001800701a5 0x2c524f6c54513d9 0x73441f4aa581b2) (w 0x106c24b48c5918a 0x1460038050892f 0x22557c33d0065 0x29c15d4acb9646))) (q (q (w 0x2b3e123827f048e 0x2c3659382771645 0xeec0f38bb303d9 0x1e0a592c1a704f6) (w 0x2cb6140827f02c2 0x120a59ec29d04fd 0x204c40b827f0386 0xd5c36744838492)) (q (w 0x2d061da844086af 0x22e2444c1671111 0x1ec24048b9890e 0x26ac2e9448180de) (w 0x26ae27c89630b9a 0x26ac24f84a508cd 0x26ae07682b288cf 0xe5c4aa84ef1199))))) (q (q (q (q (w 0x259a466c2f905fa 0xc0466449559786 0x3b40708c3e92cf 0x2d8e1da844496ab) (w 0x16ac5b7c2630ba1 0x7240e780969723 0x158c25285fc973f 0x19c22fec4f90ac2)) (q (w 0xda41aa4ba18912 0x82c50289d486d3 0x98c414862c940b 0x29244824bb38ba2) (w 0x3502482c8290ba2 0x1c1aa4be797ea 0x1c02a8a6c97eb 0x29ce539814c94db))) (q (q (w 0x1d0c35f8a290d45 0x300e1da83fc8e87 0x252665889490d75 0x19ba602c75b1895) (w 0xbb46254c138eb6 0x1d143674c2f9b0a 0xd9c3224c3198ae 0x5545474c3f8a3a)) (q (w 0x134262dc29d18af 0x186a63fc895065a 0x133c1968319003e 0x15c44e583f6899f) (w 0x156426d85b70b76 0x53c5b049cb876a 0x1d1e3a382f09907 0x2ca43ed8c5913b1)))) (q (q (q (w 0x12e41b189dd009e 0x134a4ecc1a9090e 0x32a657a8b7f1312 0x7aa5f8c19f17e1) (w 0x4842564cb18eee 0x127c4d387f69973 0x53c67f49a78ba2 0x47c1fa838699a7)) (q (w 0x346624386729a17 0x13c449982770ba5 0x11141a68c209a37 0xc2c181845d08b6) (w 0xd361a4861511ea 0x1856133825f0b09 0x202610c19f12f5 0x1e863d08155009a))) (q (q (w 0x199a1a6c3b50699 0xdfc1fe4d21859e 0x34821bfc445023e 0x122433883b51216) (w 0x199a690c67d029a 0xeb430a4d319216 0x48c4634d399a62 0xa044b885d29a83)) (q (w 0x85453c82f492e3 0x132c0f34a798352 0x13bc2b34d458abe 0xa7e14f8c429a97) (w 0x174a621c01f0631 0x79a4c3c5cd130e 0x139a3dec1e90f7a 0x9ac192417982f2)))))) (q (q (q (q (q (w 0x2e1c4d68c1c864b 0x26b61a4851089cf 0x31fa5c3c94f0acd 0x20d46214d4d8972) (w 0x53456c878d03d6 0x1e5e3cb8d1c9887 0x1ab468ec3b51609 0x282a358c6b10d4e)) (q (w 0x77e0ee81df18c2 0x2741e7803b0c2d 0x3461289b3114e 0xc9c06f81190236) (w 0x1f0230bc49b0932 0xacc01c800d0326 0x1882006c1190236 0xfea01cc4150832))) (q (q (w 0x162c2ec41938612 0x7f410085ee8f83 0x27720fec2ef05da 0x12c40ba42018972) (w 0x17be6ac86cc82eb 0x26ce363828d0d6d 0x282e37580ed0d85 0x30960a385450f3d)) (q (w 0x318614d8c9b05e9 0xfec1fe83cf077d 0x1dc11b82b0877f 0x31608c811b018a) (w 0x30406281430019 0x5dc176400d8232 0x25c021806c8183 0x5fc0464043812a)))) (q (q (q (w 0x2ea40c3875c818b 0x7a40bd861a8287 0x12f453a41778352 0x6a4107807d13d2) (w 0x13c572417f82ee 0xf3e38d84c8846f 0x79a264c1291401 0x1d7611f8d271522)) (q (w 0x100a548cb2f184d 0x612597c783056a 0x4fa0c2c08f059a 0x61610f8185059a) (w 0xb0c11685e3143d 0xbe4576818f030a 0x1f5c19d85cf163e 0x9ec124833b1662))) (q (q (w 0x1e0c13c8b2f002a 0x13f43eb4185847e 0x8b62e885d31642 0x8fc17d8279030a) (w 0x6143fb822c830b 0x9e411f82f905f6 0x8b61668478830b 0x2fc1618669144e)) (q (w 0x287e3d58c3e8677 0x4d459082fd00d9 0x287c04a8091103a 0x12f44ee819109d2) (w 0x51c0c384f309f2 0x8fc1248b31090e 0x2a9423c4ba98cd2 0x68c03d8a27023e))))) (q (q (q (q (w 0x2bb400a8ba9029a 0x8fc597833b0cd2 0x2a9605f878304f2 0xd5427984bd1285) (w 0x2c8415f82fd029a 0x2a944b08c61103a 0x2cbc19d8b31090e 0x250e11f82790492)) (q (w 0x1c0432d8cdf16d5 0x192a552c6ff0e0e 0x1baa5b5c65713e2 0x2ea638a86931ab6) (w 0x19a403d8b6b1446 0x318409081370272 0x1e524b0c48712c2 0x16241c485751202))) (q (q (w 0x331420985d1095a 0x1c2c5ac86ec9447 0x19c44e28a230e06 0x33bc513807b08f2) (w 0x12fc26c89610cd2 0xcec59884db1286 0x8fc1248231090e 0x8c067827b017e)) (q (w 0x61459782790f06 0x354c58b82f4830b 0x325c19dc1211926 0x2cbc0c2866904f2) (w 0x1c0e3cc86f2830b 0x1c2e27c8bf90299 0x300a3c1c33b144d 0x7140d847998612)))) (q (q (q (w 0x51c3ec41c58122 0x18642338a329287 0x198450e865a92c3 0x258408e80710cba) (w 0xe6c2b440718446 0xcf43f980310a86 0x1c43344031831e 0x173c2c480310422)) (q (w 0x250c0a684f91ae2 0x2fc11f82490462 0x9e40c2800304f6 0x1c60d3875c8063) (w 0x92425f8a170061 0x11ec60e403184f6 0x14dc29084bd06a6 0x92401881ad0fa6))) (q (q (w 0x2c52018c279030a 0x2a441ba418f81e2 0x13e40a681a1031e 0x8fc01884e71662) (w 0x61413c80710492 0x2874374403184f6 0x2874348418f8dda 0x63e0c780e10d2a)) (q (w 0xcf632d81930ca9 0xdd60c9879507f1 0x28b4213439b8ce2 0x61c10785d30826) (w 0xc433d81c9029a 0x69c0f2823f04f2 0x3434245827b030a 0x227425e4031817e))))))) (q (q (q (q (q (q (w 0x9245928b29081e 0xc20f2c18504f6 0x34c0f282790676 0x122412381850006) (w 0x91c0c2800301a6 0x31a42e840318cd2 0xcee20784d883cb 0x11ee38a81f90db5)) (q (w 0xc23aec3530a41 0xc605f82790f06 0x32e515807b0195 0xc4069c48901a5) (w 0xc612381850006 0x6165f18afb0ded 0x1e0e090808d1465 0x1e5636889d10cb5))) (q (q (w 0x19e434081f91709 0x6b450947f38cf6 0xc02e83389287 0xa04273816c80bb) (w 0xa7427c8b3089cf 0x285e176835692c3 0x74423c85650746 0xa140a68a63116e)) (q (w 0x2584273829b0cd2 0x92411f80310006 0x171c59b4a1d8106 0x121c25083cb07d6) (w 0xe5c1ce87f70912 0x18415b80569447 0x4fc02e83a513ee 0x28744ad81c91446)))) (q (q (q (w 0x298c05c814d0342 0x258427382470536 0x8fc12480310006 0x6860e88564827f) (w 0x25840a6813f0392 0x231a09fc249047e 0x1e9c24d86590f36 0x2c842e884310916)) (q (w 0x91e1c4868d0756 0xe0c0c788dd0dcd 0x174423c85890236 0xe5c3fb8489090e) (w 0x13dc2b28389048e 0x275459881d100de 0x9dc15f820b0eae 0x1c41f08a6302c6))) (q (q (w 0x258409f81a71142 0xc411f82490462 0x2c340b18a9880e3 0x9240d383e1164e) (w 0xa0209fc031047e 0x63e018823f10fe 0x9dc0d3c96d1555 0x63e0188249031e)) (q (w 0x91e365848906ad 0x1b3215bc7f30cd1 0xd5c123834d090e 0xadc36b86db0da6) (w 0x924598866909b6 0x132c4a182bf047e 0x92413b816d1662 0x63c0a38003047e))))) (q (q (q (q (w 0x284209fc071027e 0x139e23c82b7850a 0x4fc140829b0592 0x1c60188071031e) (w 0xa744b081a70501 0xc411f8249029a 0x5341068d24827f 0xafc15a82e9047e)) (q (w 0x69e0d4851e831f 0xbd23cdc2bd15a5 0xaf40a6817b19e2 0x9fc13e82bf0f36) (w 0x19b40c7ca55031e 0x1d624580748fe7 0x208c2c0844711b1 0x55414c8a8e90ff))) (q (q (w 0xb4446ec14d041a 0x1cdc646496185aa 0x33624fbc49d0cda 0x199a50ec6690242) (w 0x84c40681330c2e 0x237407688c70c92 0x258451a8669143a 0x4ce0c7866d0cd2)) (q (w 0x1fcc3ed806f0e6d 0x4ce3348a1d0266 0x2f8a30bc2d318e5 0x31423f9c3890aca) (w 0x199c33687db00de 0x19d40c7861705a6 0x258653086f48c2f 0x156250ec29515cd)))) (q (q (q (w 0x197a511c4dd17c6 0x196a511ca2317d2 0x19d433f8a2317d2 0x288e109821503de) (w 0x212e0c7884b0d7d 0x46252ac41b0325 0x48452a8a919716 0x212c33a818f0cfe)) (q (w 0x48450e80bf059e 0x104c0c98a909557 0x63c4258aab1196 0xb3c0908a1d017e) (w 0x1f2c376418f84ce 0x232c33f81330de2 0x10342038b810c2a 0x99c0c783ed0916))) (q (q (w 0x19d40ea82d1059e 0xbcc5464133943a 0x288a099c2950266 0xbcc50e8a97017e) (w 0xbd46398bbd04ce 0xa5409982cf19aa 0x4ce33a861703aa 0x4ce099861711b9)) (q (w 0x63e0bd824315a1 0x324a099c13305d1 0x1b4a121c1211ade 0x154c23d81f90a52) (w 0x11e450842e98ab2 0x185e104866885e7 0xe12425cb951189 0x4d404a48dd8726)))))) (q (q (q (q (q (w 0xc50a8a4a9423 0xbd250ec163147e 0x2a72511c1390426 0x23fa525c14d02aa) (w 0x43a47fc2f502f6 0x2f6c0a64a9181b2 0xbd45a388b4952f 0xac245ac29b0ec2)) (q (w 0x9f239fc1190e7e 0xafc67080310f36 0xc4140479b8536 0x2aae00e8c988063) (w 0x1b32569c7390cf5 0x1b4436586d7176a 0x2ed433c46d78da6 0x2c365e18a5695cf))) (q (q (w 0xa74018c03104f9 0x48c3294b1782b6 0x1602097c12f0d0e 0x1d443f4b218b3a) (w 0x200e17e880290ff 0x1720d3c1d1034d 0xa845eb405d828e 0x29b60298a6c964b)) (q (w 0x34aa42fc0b110bd 0x10244b14b2785f6 0x57414e828109aa 0x6a40f4440989e6) (w 0x2c960a38b2489ab 0x2c9a4acc29712b1 0x8343d043a18742 0x2c9e22b87ea8f43)))) (q (q (q (w 0x7aa3d6c0ed0f59 0xf8a594c009003e 0x13cc3ec4b2f89d6 0x2d1e0f78b96966f) (w 0x2cdc48bc9171695 0x2dae657876496b3 0x19a25c0c4870265 0x4dc3334b8598ee)) (q (w 0x19a25c5c12113e2 0x2e56037807b19ca 0x9f25e1c1430299 0x2e2c09949f393e6) (w 0x19225c5cb810ce6 0x4cc09c8b8b00e6 0x199469c8d208273 0xb3c16880730cae))) (q (q (w 0x19a45618b81029a 0x1f6c09c813300f6 0x2e2e037807b0cd2 0x1bc10987db1795) (w 0x35d409c8b8b1582 0x68610d81a09717 0xd0c1a487a90cf1 0x6841c483830ce6)) (q (w 0x2ef20d0cb8b1702 0xb9417a821b8b22 0x68466a8b8b0f6e 0x4e43b089eb0272) (w 0x4e40d087610ec6 0x68409c87610c66 0x3842f686968343 0x48c3454591876a))))) (q (q (q (q (w 0x19c408e85910cae 0x2fc6618cc1023e 0x9f414086690462 0xb0c16089450912) (w 0xa645608ac311fe 0x4cc15e82bf029a 0x6845c581391702 0x19c41da8d308b23)) (q (w 0x8aa2f6c1330912 0x8ae2c881a10272 0x8ac14c89cf0bd9 0x19f45c0867303aa) (w 0x1c7c25c87ce8bdb 0x268c33c86770aae 0x19ec1c981fb19ba 0x1b9a319c6490cfe))) (q (q (w 0x684319468b998e 0x4e457445ed8bda 0x183c25c8cd08c67 0x4e456185910342) (w 0x195c34586ea8ec3 0x48c328468b8dba 0x1ede34589f10c86 0x1a4c3258cc70d1d)) (q (w 0x1d843db86890c97 0x16440d084891716 0x17b433486331702 0x15b433046898266) (w 0x19c43258cbf0ca2 0x2ef44f0456d8d16 0x1a242b6860f02c6 0x17b43348ac30c66)))) (q (q (q (w 0x16445c581391702 0x15b60d081330912 0x1c5c6108b3b14d5 0x213a2f6c5d5097a) (w 0x1ea411b835505f2 0x19ec2f680d50976 0x79c03e816304ee 0xb940e781c30fb6)) (q (w 0x84c5118633101a 0x16442ea81a10266 0x4e42b68ac11702 0x4c02780868427) (w 0xe0c1c48b9f0126 0x8640e787a90686 0x164409c8b6a8bdb 0x4c5578a7a8c1f))) (q (q (w 0xe245cf8093109e 0x8642f68939039e 0x2e043078295029a 0x175409984891716) (w 0x84c09c856d1582 0x4e4675856c8127 0x4e410d880c852b 0x190c348421b9716)) (q (w 0x2ab2307c6e90d82 0x286c0fa8cbd14ba 0x317430785290fd6 0x5340db85ed0cf6) (w 0x2e2c04984c10436 0x15b45608b810342 0x164410986690272 0x286c33c4093852a)))))))))) (q (q (q (q (q (q (w 0x17b433d86c50b16 0x24c38b821b029a 0x2b041098669052a 0x4e45c085d50ada) (w 0x24e2c881a11716 0x2b0411541f58d02 0x7d2109c1390532 0x75410981f59326)) (q (w 0x47c1fa84448427 0x1eb435c868501c2 0x19cc1a483870692 0x12242c88b8b1702) (w 0x32aa115c6790266 0x2e2c091811b1686 0x221a14acb810b22 0x1c7c1c184b90322))) (q (q (w 0xe4c0fd89a30d1e 0x2e2c14a86970d26 0x68611582130342 0x684328884d1689) (w 0x6862c88b8b1702 0x2e2c2f6821b0299 0x68409c8ac103aa 0x2b0c0fa41a18456)) (q (w 0x4e609c81a10cd2 0x4e404982d70d01 0x24c14d818e8127 0x2d2c60b41398292) (w 0x63e049829b09e6 0x167440e41398272 0x24c168829b15a2 0x99c5788d748343)))) (q (q (q (w 0xbd40e4814d177a 0x19a40ee80930536 0x2ef40a7826715e2 0xbd40f781c9029a) (w 0x19da0fac0930536 0x19c420981fb8326 0x61c2e7857b0812 0xa0405f89af16be)) (q (w 0x10a414d82f502f6 0x7d604981f50ffe 0x24c14d8cbb0e7d 0x19b40fa81370242) (w 0x86e0d189dc8427 0x129c4b1422b9286 0xc44f582958302 0x24c14d81f50426))) (q (q (w 0x68414a814c83eb 0xbd416882c305aa 0x68604981f50536 0x24c09c89590f1d) (w 0x4e60fa81a10586 0xb0c16a818f0299 0x4cc0fa813905a2 0x1a0430686668273)) (q (w 0x6865a78640831f 0x2cba0fac79b0125 0x167c465421397b6 0x7442b284ab073a) (w 0x4cc12f8253029a 0x4e410a82f503ea 0x9fa0fac0930536 0x20400381f501a6))))) (q (q (q (q (w 0x2bb40998a230f42 0x24a069c0930536 0x33c20fac139116a 0x299409c81f5042a) (w 0x7bc10a866900f6 0xa5609c80930536 0x70c09c80d313a9 0x18641728b8501a7)) (q (w 0x4cc0fa81370242 0xa66049825f0272 0x4e430c82bf027d 0x159a09fc2990126) (w 0x7d409c8ab90956 0xa6604982950266 0x13e40a682671039 0x4cc0fa81390532))) (q (q (w 0x21ea099c0930536 0x84c099814701a6 0x4e430c8295027e 0xe72049c0930536) (w 0xe5c3fb85d10b3e 0x34e0e881c90aca 0x36415889d10ca1 0x21ec1188141021e)) (q (w 0x4ce334809306ae 0x1d1417781f70c91 0x15942cf8357129e 0x19a406981d10392) (w 0x2f6c0a3814b15d6 0xffc21841398126 0x1bca09fc581138e 0x2b920fac909093a)))) (q (q (q (w 0x4840878053089a 0x10941f2867103ea 0x12bc25d85210e6a 0x4fe2098389027e) (w 0x4fa0fac04b00b9 0x136c0e781c30e36 0xb840e881c90aca 0x51c0a58aeb01a6)) (q (w 0x4e42e8809317b6 0x1c0c26240d389ee 0x63a09cc6f30df2 0x53c04981390f06) (w 0x26140e781c90062 0x2f6c01880170592 0x1ec49c413f828e 0x4fc24484870cd2))) (q (q (w 0x5b425e8aed0e16 0xe240698031130a 0x7440e4814b0aca 0x34e26d8bdb028e) (w 0x34c0e881c90ac5 0x18241e7881a81a7 0x52c06982cb15d6 0x7445ed81c9028e)) (q (w 0x127448086f281a7 0x16041ff86711466 0x1cd44a785210976 0xe240e18bdb0126) (w 0x12942b185c50826 0x4fe0e881c90aca 0xeac2c2807d0e59 0x1594252813f07b6)))))) (q (q (q (q (w 0x7242b185c500de 0x68432c413f83a2 0x79c0b0813e8343 0x72406981c313aa) (w 0x84e4a78080827f 0x84a14ac27b0b0d 0xa660b085d10b3e 0x2b3214ac2950821)) (q (w 0xa562e88295081a 0x12342278ac519b5 0x28cc25d87a5052a 0x1d5c02782ff073a) (w 0x1d4c14c88a100a2 0x24c09f85d10b3e 0x79c0b0892117b6 0x15940e189d500de))) (q (q (w 0x1460e481d101a6 0x1441248acf1595 0x7240e181e702c2 0x11e408e405181a6) (w 0x275405f806f0126 0x34c0a389bb0386 0x9fc0388b2c827f 0x1c606982cb027e)) (q (w 0x174408785a9031d 0x127424d841308a2 0x874045813918d6 0x73c5ed80810746) (w 0x15941c4856309b6 0x53c4ea81d10392 0x34c0e181e702c2 0x29405680070392)))) (w 0x9fc038814b04a6 0x38c09300a2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,3947868974391113285658),(8,3357699280767241740311),(11,126455515504777),(23,596757224603021240072737521798),(24,1121499123901980838),(28,1837521980254511180),(33,515044718053547161499015979144),(35,6494024117452704669832),(38,96768768655499),(40,9187573055920308412589),(46,6494033124651959435403),(56,75264524655597674286129302),(58,16309264599),(65,11678122127),(66,14362787991),(73,1581239),(79,34456525915544701768908806),(96,35737416572960),(98,53198971814729705948561548),(101,8043645193035310293024),(102,66524816007200),(105,9187564017384905097389),(106,9298276039463032750258),(107,8966176093294126874824),(109,224852074258438),(110,1121515062860415033),(119,102814874558598),(123,119859250954395),(124,12012970010),(130,7932924208295196278922),(131,7674638254518985408648),(132,73450877460084016800678022),(133,8523220017002955939872),(150,3099395317540994605071),(151,105563586428961),(153,2564890627389325690028585734047307941492686988),(156,73148646198862627717513254),(161,1139543212648169641),(162,563012082338586656),(168,8486367065094702358570),(186,891353100303317835744857882694),(187,1058448728514699406),(188,33853797224871843798065196),(191,73148683038287243408384145),(194,131956428898385),(199,1134992874514546720),(201,56630755123222),(202,65891770313225160886804527),(203,17531121683048928624328710),(204,32038452888361113923944458),(208,8265123208912664526928),(211,1058470169796796589),(222,1866202061346350911767053068378138),(224,1053939631262097546),(226,4746598883509989897574609851596936),(229,66526963572791),(233,130302598029450),(236,3288653839),(239,72544183090852945235066894),(242,9187577528178015174688),(248,8966086009753754329254),(249,102816485294234),(250,6494033124652630548619),(253,126449743486998),(254,1747463180235571217),(255,1842034374364004401),(256,8966176092743498285194),(265,8892285521557569224838),(269,8670987648018593194122),(270,1121528812594897041),(274,6510313489),(275,58830382391313),(276,4868293345967603203088656224075916),(277,76171182131347190468534445),(278,139101107347489),(279,9187577558973267247304),(283,119860794843279),(285,757657087291571744494617780242),(286,1121528812326486185),(289,1085490668452093985),(291,864791739540963375),(300,1058448728716075162),(301,563000535318700064),(311,4362289169),(335,1121529913448865973),(338,136352328261814),(340,824194469091082257),(347,12886417440),(369,106115221553185),(372,623994323982949516053553217583),(377,12886179896),(379,186372858675272),(391,12027736550504988753992),(402,7301964596777753263759890567290920),(407,1094503917571219657),(409,7416487435123968778406),(412,53198934889708114599313542),(413,1040455773166289047),(414,8486466123397393989648),(422,563013182521303127),(423,12175328519692197920838),(424,9187577560622870315190),(427,1008911881928704047),(429,102266259071008),(430,6241755206),(432,1842016232757452818),(433,1094503917571096746),(436,121510666264714),(437,129207784546474),(441,100617462104214),(442,8929260079442391916566),(443,1080969473349263407),(445,6107390002),(447,409875400349663254),(461,8929260079450847641622),(462,132506252378321),(464,72845750544066088493457553),(468,131956429430928),(469,123159598211216),(472,34759827421229969580310534),(473,4243165518151526072326),(477,842273747646120104),(478,34457559077345613054541842),(479,102158438020456770957393938),(482,1085496717980573866),(489,112434676557185976996626482),(492,106114013339663),(494,842273747176325270),(495,133605831123122),(496,6899906538517992652950),(497,76171514199765411257778348),(499,8486204891529463848992),(507,517963990832963654),(513,824254950485975175),(529,4427619445341766123592),(531,8855491120853322694752),(537,1117012018962530509),(561,1837521980522823709),(563,1139547611097473193),(565,1139544312226996437),(568,76171219020334487509377181),(572,12886179873),(573,9298239982621621100591),(574,9335174031209475530930),(576,842274847224807439),(577,1094477526070411414),(578,1135028616763613340),(587,544988887400505424),(612,7583834129),(615,581901642305997168734142685359),(618,1058448728581857422),(623,36573880323514957748928556),(624,69521278372144197561409710),(627,12886417564),(628,1080969473349247018),(642,9150670557827942711496),(657,9335174031210683580598),(661,279807396055062014498382626822),(664,37783212016535204539039784),(665,37480722275694266527842348),(666,901257829432717505183217172523),(672,616567590146571189319584022696),(675,53332421091342),(677,136351656190000),(713,37783396502006285545832488),(715,75264598474125007253766312),(717,9335137971074227364009),(747,4612213001713177305168),(752,3154329622),(757,213856219643910),(759,981890282352754721),(760,220457719136328),(761,222652312666118),(762,224851335921670),(763,224853617901608),(764,2269453),(765,1044962122311065775),(766,1121528814205935785),(767,62128917282848),(768,3911169165215450349574),(769,222656742391880),(770,220455571390504),(771,1090000867430719627),(772,1139547611231617208),(774,563003285104230429),(776,138546586214492),(778,16309174453),(779,97318390079534),(781,1058448728514674830),(782,86319984803898),(783,9335174031209408176300),(784,224306009833544),(787,3187027),(789,62129655578721),(790,12080996520),(797,76473524293741835720483018),(798,481941791085092944),(800,5369315345),(801,1094443435035156509),(802,1062978719844090060),(803,102266997989527),(806,5838921751),(837,72544035661054033051467790),(838,123158188490785),(845,62128917135430),(847,1080959577744744497),(848,9150639005139001606187),(856,73148646144796341303689242),(857,9150675031733708955702),(875,599233709661055685143686545458),(905,1121529912375287977),(909,14832836817),(910,109408387129442),(911,62125561430033),(912,126451958292585),(913,50031738748950),(914,4706088545755149215794973704847494),(915,1094503917638443206),(916,824256599686439062),(917,100617260703894),(919,100615380738099),(920,1117024664621293736),(921,9150666051479267770566),(922,119311240405195),(923,50031738748942),(924,508942495779250208),(925,8855419025868775497821),(926,74960485190089013101658262),(927,828762940709797914),(928,436899195996561422),(929,70730646787499302584705038),(931,36574175408367542557081632),(932,1094477525801844870),(933,4464575972337149952047),(934,136355079839911),(935,76171477315281164759933111),(936,13423141001),(938,1062978716488294539),(939,1085496714558021771),(940,9003105606937009922230),(941,6510092344),(942,1062978718434410635),(943,8043618171433854959630),(945,139101174333608),(946,76169447916704787734986908),(947,3099395317540793450536),(948,139103322218696),(949,1040432131049119914),(950,626472622208433566263493066932),(951,139103053766856),(952,9187573042176412975271),(953,9150593972441799458873),(954,106115422888111),(955,106114953126063),(956,213310893555784),(957,1058448728581857446),(958,1062978718233223343),(959,102816619585650),(960,1139547611231699122),(962,1094504467595583658),(963,1040432131049119886),(964,1139547611231748312),(965,1139543210634641553),(966,1085494517078286505),(968,12081045672),(969,1040432130981970062),(970,1035933477075992623),(971,73148646144801838861910042),(972,517970588104056854),(974,8892375605098747134086),(975,9150670557827942449320),(977,213858971246598),(979,1135030266030686301),(980,15772237997),(981,1135039063399211180),(983,9298244509318241452204),(984,76171219020309195453202601),(985,623996742093032377854448730280),(986,1035929631336022183),(988,98967926169768),(989,6899915548466227757198),(990,8486322025807343861928),(991,138555110105300),(992,563016481593196636),(993,8633913992245169733770),(994,136343804387383),(995,8929066404872709161106),(996,15905824860),(997,68727597850716),(998,129207784136843),(1000,129207784038539),(1001,1139543212648317098),(1002,1139544862318485724),(1003,139100771745960),(1004,16980074664),(1005,11745468558),(1006,9335169527061367455956),(1007,63225878470682),(1008,9003105598140916875410),(1009,8006792252681929171110),(1010,8855473083357954695210),(1011,132506722107501),(1012,8855301948225745174700),(1014,1049437680969285774),(1015,563012083009585200),(1016,72846451650959024357851345),(1017,1062946278747152465),(1018,864793395117564060),(1019,136904298930380),(1020,136352328261805),(1021,50031738871830),(1022,9298280542513307254996),(1023,1121515067424448672),(1024,136903694622889),(1025,9335147007963584798933),(1026,9335151511563212128460),(1027,138554573168849),(1028,73450729886136376067539078),(1029,9298276025712023183453),(1030,106115020226720),(1031,16645005533),(1032,8154442781860312916155),(1033,1094477526070509718),(1034,123709286916241),(1035,1094477526070542490),(1036,9335169527061367455961),(1037,1139547611231781084),(1039,954875282531164297),(1040,119311374540934),(1041,133605831188693),(1042,792729753094414482),(1043,1121530462063894697),(1044,136905573990569),(1045,118209782145162),(1046,1094498968359362743),(1047,563016481593032760),(1048,563003285842837578),(1049,3357685765020355543046),(1050,127007620407462),(1051,15906275496),(1052,119854485659731),(1053,1085497268072095913),(1054,563012083009732682),(1055,1121528813870252208),(1056,27506272503542194532073478),(1057,58830046847005),(1058,981847946524409878),(1059,7121253956603356496011),(1060,8523206506205483950226),(1061,9187573055923462873261),(1062,10470162465),(1063,62871522110316105037914252),(1064,563008783803703322),(1065,1099011914909311159),(1066,8966176068551893532811),(1067,623993417178057513059625566343),(1068,1085494518957400233),(1069,66526963638304),(1070,8670987639222433071242),(1071,8486475169636828995731),(1072,563003285641101341),(1073,563003285842886688),(1074,1837521979918917704),(1075,114905475416096),(1076,9187577559523492823249),(1077,1067482319471329453),(1078,76171292834334579537576138),(1079,48384350666807),(1080,73450914529229594131062918),(1081,837765199746654355),(1082,56221766037669437796352171),(1083,8892393599154747941024),(1084,623996742240588306150480822446),(1086,47832447057946),(1087,134156727894237),(1088,544997684231815238),(1089,824256049930616982),(1090,116010826260627),(1092,1040455771018903687),(1093,1121523865060974759),(1094,1121523315976634537),(1095,1121529913046130869),(1096,8043744298621432561863),(1097,517972787999858726),(1098,1044962122311319752),(1099,105560699969583),(1100,1121530463808970968),(1101,1080969475363307562),(1102,1121523314097250473),(1103,1080992019110232231),(1105,1121529911972389045),(1106,544757696995555425099690688652),(1107,50583642390587),(1108,8597218666330316988586),(1109,9298276039463033012434),(1110,1085496716571312273),(1111,3357699280217485934598),(1112,1842020078497939466),(1113,1139544312227045589),(1115,132503232192657),(1116,75264561580639609889235120),(1117,563003285842821152),(1118,1139544861915750605),(1119,409875398537773085),(1120,98417969029258),(1121,98416425255046),(1122,1121528813870252205),(1123,2147696657),(1124,101167352135815),(1126,76473708761182573151494313),(1127,76171182126839191049568320),(1128,9187573055923462799573),(1129,3210111812980367835146),(1130,68726658129949),(1131,123159664599129),(1132,9003105606939157643476),(1133,136354006221005),(1134,62127104729102),(1135,1040455773166362759),(1136,8965919329282165530650),(1137,62129588363281),(1138,75264635322574957228515506),(1139,11878801440),(1140,1085495067504287776),(1141,75264524642039040540418080),(1142,116004383023126),(1143,8486331036855090684078),(1144,9187573055923462873301),(1145,1085495618804547756),(1146,58830046847058),(1147,810745250980831265),(1148,27506272508045244336586758),(1149,3357699280767241740306),(1150,9335137998015014060236),(1151,72542670448848202525573264),(1152,56630687957006),(1153,563012083009781840),(1154,1139547611298758872),(1155,9335174027361318961352),(1157,68725584314397),(1158,1062978719844114637),(1159,1062978719844114650),(1160,9298240005718076661856),(1161,62128917282904),(1162,544999334170198057),(1163,76473745663676270960492713),(1164,563013732679901276),(1165,1085494518957662409),(1166,1121523315976626377),(1167,1085497266058682513),(1168,132506990485680),(1169,76171477315286115515269330),(1170,48384350699527),(1171,1094504467595583690),(1172,1139544311555875029),(1173,102158438020457321854566470),(1174,222108463186019),(1175,134702188298408),(1176,13623754766),(1177,127008761258150),(1178,819750801304248454),(1179,3099395317538511511558),(1180,8634112174271494750222),(1181,1085495067505270953),(1182,66528037314601),(1183,56630755123282),(1184,563016480049537081),(1185,9298240006267967332491),(1186,1094477526137757862),(1187,1085473625417687185),(1188,981886983817396246),(1189,8560329705972183711912),(1190,8929061901822569136274),(1191,132505379938449),(1192,136903762043084),(1193,1044962122311344342),(1194,76473450479738445022986409),(1195,1139541013624946888),(1196,76473745650164369345388712),(1197,1135044011537080521),(1198,3357685765020355616774),(1199,1121529912375042229),(1200,8634085085595266842638),(1201,1121523865061089449),(1202,75264155680200296123195561),(1203,13355319343),(1204,139100301885597),(1205,16979919005),(1206,8523238036351483216022),(1207,1121498024323154088),(1208,75264192524140601371189414),(1209,1121523315976626345),(1210,517970588104065111),(1211,132506990280785),(1212,62129319895057),(1213,129207784284330),(1214,123159866687693),(1215,563012083009781857),(1216,1121529911972421813),(1217,76473745663681218024734920),(1218,73450729886136926427529384),(1219,9187523502581048852648),(1220,128104850071694),(1221,1085496716772614289),(1222,1842020078498062350),(1223,76473708765686172778922184),(1224,8265010640916843823248),(1225,16980123816),(1226,1008927827197239452),(1227,47832447057934),(1228,409875398806396960),(1229,1094477525197996179),(1230,9150666051479267909830),(1231,9335169527061703000269),(1232,517963990832963606),(1233,544997684231667760),(1234,9335174031760506552529),(1235,9335174031760439386296),(1236,307042076882505450743671619628),(1237,6107389994),(1238,59380809293866),(1240,1040432126820360224),(1241,9150449853946866901047),(1242,74962367014719950362837190),(1243,37783396483989687744757812),(1244,1121515066753458342),(1245,12550733981),(1246,224854087524358),(1247,66524815990816),(1248,1747432393037717551),(1249,222657211752454),(1250,123709890822301),(1251,133605831155925),(1252,1040428282691068039),(1253,4685536234693829617914987982299184),(1254,53332421484576),(1255,12953387165),(1257,1094503917571219669),(1258,1085463729074946190),(1259,9187460452737296728210),(1260,8966176092743968186543),(1261,1044962122311000233),(1262,1058470171877130378),(1263,8597119583838905966732),(1265,62128917135374),(1266,8966176092743431536844),(1267,2535541385005253034335967201312774),(1268,1040428282691272873),(1270,139104395853997),(1271,544755278406032920444406988938),(1272,50029926785038),(1273,6789226075716680278030),(1274,8080516178031825715357),(1275,9150422783422311432206),(1276,1135012671227527324),(1277,1135012671227568284),(1278,8966135548799832473746),(1279,130304208887976),(1280,62126769307665),(1281,1040432681274695830),(1282,1085495065290580110),(1283,8523413684433464967302),(1284,69823804979450584575099014),(1285,1080983769819512859),(1286,4280162589091381600311),(1287,517946396499173414),(1288,68009751991577410062631048),(1289,1135039063265132714),(1290,127008760782983),(1291,8265006136759406682144),(1292,8634058074443668545626),(1293,68727262290027),(1294,69823804974938738677637293),(1295,76171182131347190468714668),(1296,569517102982069618609310728327),(1298,1022385842474016859),(1299,3154378774),(1300,463901001410535438),(1301,62126769430560),(1302,62128917250080),(1303,48384350765111),(1304,9596829722),(1305,123158188392481),(1306,138544975421531),(1307,56630687907854),(1308,8855473044873370222606),(1309,14362534027),(1310,102816283992218),(1311,1040455773099180166),(1312,1094503917571063974),(1313,1035945574924869696),(1314,1094503917638443174),(1315,101716571013289),(1316,139104597278893),(1317,70729023460508926341406892),(1318,9335169526511208620205),(1319,1139539913509134509),(1320,1139539913509036205),(1321,16106922065),(1322,544992186270933014),(1323,1085495068646342832),(1324,8265123232005697019962),(1325,1139543212648366256),(1327,58829979648070),(1328,58829979648014),(1329,102816418168989),(1331,968374537145409671),(1332,1121502421899878560),(1334,8929138465216331677835),(1335,101716906614955),(1336,435806883542358030672054009992),(1337,6826106051974229491854),(1338,8670987648018593210506),(1339,101716571029674),(1340,8892389095555858817184),(1342,623994626140594960057253593254),(1343,123709286932626),(1344,1040455770549117063),(1345,792729753027223687),(1346,6899893028269067485329),(1347,788210208870621318),(1348,6494042137350181625991),(1349,96768768532615),(1350,1040432681274704047),(1351,828762948562706598),(1352,8117288054694178029595),(1353,132503232192687),(1354,1085496717980590253),(1355,1121528813870022824),(1356,623997044361407791257462669479),(1357,1067480117562171565),(1358,8633913992795529773222),(1359,436899197002973213),(1360,1139543212648267957),(1361,1121528814205984944),(1362,76171182126845784897667119),(1363,977399328988913830),(1364,58830046847002),(1365,1094477526070321287),(1368,8043744303020015943879),(1369,72846451650961772264423600),(1370,1121524415823773900),(1371,981896331680506002),(1373,16443121832),(1374,9298280541963685331113),(1375,136354475982937),(1378,134704335896755),(1379,131955691233424),(1380,1135035757280059467),(1383,842274297670353043),(1385,1080899648455303200),(1386,279807396055062014500664606760),(1387,1044958273215070297),(1388,8634098642579275219111),(1389,128106460790951),(1390,131947905646624),(1391,8744810635517526139046),(1392,57181517570086),(1393,224308023345251),(1394,119860794843274),(1395,8633594197084174213170),(1398,101167351849095),(1399,136901614297260),(1401,788225054022451334),(1402,9150666051479267508390),(1403,9298276032309361516649),(1404,8707921672960638042284),(1405,1008885488952279121),(1406,1121523862846480534),(1407,1094475876803190950),(1408,9298240006267967209642),(1409,9150639029324163661929),(1410,58829979664410),(1411,58830449500202),(1412,828762948696924329),(1413,15637487750),(1414,8892344070006086434985),(1415,16443080872),(1416,1089950282312196177),(1417,544999334170386488),(1418,6899906535768945041562),(1419,1121499123834757255),(1420,1094477526137757831),(1421,6899911046515666509959),(1422,8634121186418619629703),(1423,136903225057464),(1424,1139547611231699154),(1425,842270998598623371),(1426,136905372475561),(1427,563012083009724507),(1428,7342596871089227448458),(1429,9298240006267967250602),(1432,9298280542513306992820),(1433,2535600817008984088945030200721448),(1434,517946396499173398),(1435,1139547610560651451),(1436,1085495066498597032),(1438,1121496924475957398),(1439,50031738748945),(1440,517964540790104090),(1441,119857236893723),(1442,981870484633419790),(1443,96218407903247),(1444,96768767647783),(1445,1139547611231748280),(1446,8486484121854260568154),(1447,1008926170479853643),(1448,14362787863),(1449,9187582063123052830896),(1450,864759304283488283),(1451,8633895931661399801870),(1452,76473745663675718989996201),(1453,56630687907887),(1454,47832514355238),(1456,3221610534),(1457,517963990765748250),(1458,837769598330101899),(1459,544971292731113504),(1460,1099011913835569335),(1462,1824026575072108616),(1463,136905573990581),(1464,98967926202513),(1465,1837537373954220104),(1466,6863017558368784269427),(1467,74962256293718159898493070),(1468,1842038771873669164),(1469,76473598089726430331855014),(1470,1058442681200550027),(1471,1040455773099180175),(1473,824255500577259655),(1475,1085495067773632657),(1476,10133700622),(1478,62129386823697),(1479,8966135553199758000274),(1480,139104932790453),(1481,91812912316438),(1482,129204428840975),(1483,96768768655375),(1484,579425760714622238660811366566),(1485,213858702778378),(1486,9335137998015349260457),(1487,936843840987472008),(1488,1843286),(1489,15032918049),(1490,58827831918639),(1491,9003105606937009897652),(1492,9298240005717674393712),(1493,1094443435438071867),(1494,224854087524367),(1495,8966176092743229816966),(1496,1761376),(1497,136905573990571),(1498,4243233078744281964594),(1499,91816201084998),(1500,1085494517279621265),(1501,517972787932512298),(1502,12282405030),(1503,1085497264984948905),(1504,50031738871840),(1505,9335137998013805789356),(1506,1085463727195668523),(1507,3221610538),(1508,9335174016363987919017),(1510,9150404801458388541468),(1511,76169411027718040785748122),(1512,8966085996559346221191),(1513,96768164479022),(1514,1094503917571121322),(1516,9187573052623585460403),(1517,136905372786861),(1518,53332153016342),(1519,11677204502),(1520,702640709861343247),(1521,131951059804241),(1522,1049439880529387670),(1523,136352328237113),(1524,2147663889),(1525,53332219789329),(1526,136352328237088),(1527,1121528812326428817),(1528,1058442131310518414),(1529,842269349196734606),(1530,119860459298963),(1531,136352327213111),(1532,1085496717980688557),(1533,824254950418817166),(1534,824254950418858126),(1535,76473745663672971553325268),(1536,3579082731498989117472),(1538,8043645193034236928056),(1539,9150404794861318774800),(1540,9150404794861318692896),(1541,1085481872895901865),(1542,9298140877039728304144),(1543,1080983767806246939),(1544,563003285842427921),(1545,12885696568),(1546,12482994203),(1548,1085497268139008167),(1549,76473450479737892850974864),(1550,1121528813870317752),(1551,981902378725490711),(1552,129207784300717),(1553,8966158054153451397289),(1554,9335169526511208628397),(1556,119857237680263),(1557,119859250946183),(1558,9335174024610325127337),(1559,67707889543612267751735328),(1560,1008911880117420065),(1561,127008761127081),(1562,9298194960917522554973),(1563,517967839324987442),(1564,9298212975316300472413),(1565,5111711971772808855189187672096916),(1566,1062978719843827886),(1567,1062978719844090065),(1568,1121528813870252141),(1569,40047740028864757748363023394473894060),(1570,990912328102002771),(1571,74962367014719950362878150),(1572,14429978657),(1573,8043645193034236928064),(1574,4243165518152600313889),(1575,128105185681579),(1577,74962256307231153843945528),(1578,74962256289192566078259256),(1579,828762948562706601),(1580,16309305525),(1581,1121496924341788841),(1583,1053969871388852390),(1585,9298140900131283927054),(1586,53330273607702),(1587,5111773884190569820362239156502682),(1589,12885696545),(1590,102260688674848),(1591,119859250061344),(1592,1099011915513651410),(1593,10469777441),(1594,9335137998015349399721),(1596,114905475383328),(1597,9335137998015013798062),(1598,1080990361923018823),(1599,1044962122311319761),(1600,119857236795424),(1601,11207573551),(1602,1080943081916399648),(1603,1094503917571096749),(1604,837748699420811279),(1605,1761370),(1606,136345952141401),(1607,85768014258208),(1608,1121502421430018193),(1609,15033565217),(1610,3154378778),(1614,869295894494945425),(1615,1135026962529263648),(1616,1135026965348057115),(1617,8633859946850014077069),(1618,1058470170803527819),(1619,9298244509318174343337),(1620,74962256293718162515812518),(1622,981886983817609243),(1624,869293695874416782),(1625,106115422232609),(1626,508932599234830350),(1627,8855491117548546261082),(1628,1013430876934635553),(1632,8929206002165761327151),(1635,508963388580306958),(1636,5369282607),(1637,14026326063),(1638,8486484144393913065499),(1639,8670811988390934077609),(1640,74962256293718160435437736),(1641,11207565354),(1643,117661905379462),(1649,11476099098),(1651,981886983818305558),(1652,10402054158),(1654,7932924207195684651159),(1657,544997684567400545),(1658,981886983817396238),(1659,981886983817519136),(1660,9150566911255912357917),(1661,1134960438518874144),(1662,554660008826812761434901012616),(1663,3154460710),(1664,105560699953184),(1665,119855156830301),(1666,133605495578802),(1667,131947905613856),(1668,94011465785358),(1669,391858802280054798),(1670,9596829718),(1671,508960090313981981),(1672,12415672352),(1673,10133700634),(1674,1139544310817661106),(1675,8043645170493577388096),(1676,1843290),(1677,75264155684704996470218931),(1678,517972787127312410),(1679,1134960438518939680),(1681,1139543212648317101),(1683,1085468127255675049),(1684,98967791927438),(1686,119859251101728),(1687,133605830647955),(1689,1094498968694833299),(1690,1094498968694874259),(1691,9150449852305317871766),(1693,96768432914478),(1694,616566985868164852638690050230),(1695,9187347842403298279584),(1696,1946370065),(1697,9298212975317508390938),(1698,72846377854976078946623658),(1699,981863887563653142),(1700,50583642456123),(1701,1085494517749383337),(1702,8966176093294126874833),(1705,15033958433),(1706,128105521250476),(1707,85768014135310),(1711,623996742166783315452032155739),(1712,1121528811319795872),(1714,4612231007314788229152),(1715,601694173906050288695307788426),(1716,414381198933450784),(1720,1121528812863414441),(1721,9664208929),(1722,1425423),(1723,56628540203050),(1724,1121502421832769696),(1725,563012083009732699),(1727,8265123182521163833376),(1728,1085463728604979342),(1729,8265123182521163710486),(1730,1008911876090167328),(1731,6510166033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049255,get4 s2049255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e2045c14113dd 0x472056c3890912 0x2b409cc13918d6 0x2fc0f3814f00de) (w 0x159425e851f00e2 0x136c02881c313aa 0x7440e480d30ac6 0x4e2056c09317b6)) (q (w 0x1bc0f3814f090e 0x1c405f856309b6 0x72402884bd0a3e 0x70c0e880d313aa) (w 0x1c604980ad17b6 0x2b637481950d99 0x34e519807b0e6e 0x19a41ab8d5305d9))) (q (q (w 0x161413b81e7090e 0x24c1e284bd0786 0x171c5ed81c3050a 0x1c40e881c90ac6) (w 0x19c45ad86768273 0x10443238584827f 0x171c1a1813f0782 0xc18d85630b96)) (q (w 0xbec290856515ca 0x4fc25e8c3c827f 0x72409c81d500e2 0x4fe5ed81c303a2) (w 0x4fc40b84bd17f1 0x70c2908ae500a6 0x7440e4856517b6 0x24c33740538272)))) (q (q (q (w 0x27540298668827f 0x14842b28139046e 0x14e0e881c30392 0x1a3409cc48b19e9) (w 0x19d20cac0930912 0xa5667a825398e6 0x5da14cc8430cf1 0x97c0a6429b8fa2)) (q (w 0xa6e14d8a7485c3 0x2a540a684ef13b5 0x8045b280d48787 0x33440cf81a714a2) (w 0x69e25c83c3029a 0xf3e2b18517148d 0x82c2b28ae50a41 0xf6e29d819f0eae))) (q (q (w 0x150c3a48d1505fd 0xc4418a8adf009a 0x1e340ac8563194e 0x29d21f2c4ef0422) (w 0x153432244099286 0x1f4459581e88853 0x159462785608863 0x11361b58539187e)) (q (w 0x19d2227c01f0821 0x1a042ee84ab9a06 0xf042c085890912 0x1af2262c9290916) (w 0x350a2b6c6e506f6 0x1ec0ca45919942 0x1b222f6c6690b97 0xa52307c6f11782))))) (q (q (q (q (w 0x18ce24586198912 0x19ba323ccb318d5 0x192e340867f1aca 0x53453187a7057e) (w 0x102c26c8a0702b2 0x1314244848b1156 0x134a330c2490c8e 0x150c0a684ef1832)) (q (w 0xa6c50446898596 0x293c438814d05fe 0x1a5e12484c50916 0x15f4188899d0821) (w 0x1ae603a880505fe 0x19e433d83490d35 0x1ccc180869b8ce6 0x34424586b905f2))) (q (q (w 0xbfa35cc24d0492 0x1a5c35c891b0d12 0x1042330c661098a 0x1742344c5810b8a) (w 0xa8c34483ff0afa 0x25cc0a684d1057e 0x1a5e126824901a2 0x31cc5d487a70bfd)) (q (w 0xafc4c346b989d6 0x10142058b210d72 0xbfc53188710d2e 0x19844b9891d029a) (w 0x92426284890916 0x355a330c4890cea 0x19cc03d82c918e6 0x13640af814d0cea)))) (q (q (q (w 0x198446f8669062a 0x2c120afc48b0912 0x1baa330ca3d01b2 0x136c33086f112fe) (w 0x1ba461c84408cc3 0xeb451e80d90cc2 0x102c26884eb0916 0x802330c2cb0b0e)) (q (w 0x1e9a34bc7cd0346 0x1b9437a8aa90592 0xb2c2d986970cc2 0x6040a68a3d01b2) (w 0x160c20584d109b2 0x1224245815f0b0e 0xea41bc415f898a 0x1144128209039a))) (q (q (w 0x2adc07d8a07033a 0xbbc32946619856 0x28cc5f186410d2f 0x211c0f481ef0412) (w 0xde235cc343009e 0x15c03e83a903a2 0xc0308a070d72 0x13642688181029a)) (q (w 0x4840878c7280af 0x1ec0ef80670236 0x23d4360406189d6 0x328433980ed08ae) (w 0x22030c78100c2 0x198446f884900ae 0x10342c185c704fe 0x13ac262891d05fe)))))) (q (q (q (q (q (w 0x13642688181029a 0x57c2c383c70816 0x15e245848900ea 0x15c33480bb00c1) (w 0x9fc330814f075a 0xbfc20685830b8e 0x53427584c5123a 0x102c26c84d10302)) (q (w 0x1d40af8587078e 0x2f5202bc48b0912 0xbfc02b80618386 0x6040a684c5123a) (w 0x161c20584d909a2 0x19e5a7844480af 0x1af407680610dea 0x247417f80570dca))) (q (q (w 0x57c26284890916 0x13440c0814d075a 0x15e2c3840b09b2 0x19a030c0930e79) (w 0x1b9435e86f501da 0x1f60768b0480cf 0x18ac144841f15a9 0x16fc2de838f122a)) (q (w 0x1f437786a70dd6 0x35244d4862a83bf 0xde60ef86e90e12 0xe3c1878b790c45) (w 0x1a8c36183490b7e 0xde435d86c10d8e 0x136c260831f09da 0x126c5f38c2e861f)))) (q (q (q (w 0x27b416a83890d1a 0xfb4187873305b6 0x53403385d5036e 0x102c26c84d10302) (w 0x1842458489075a 0x102c26884d90302 0x14fc61e4061881a 0x15c06a8061034e)) (q (w 0x134426c8181029a 0x161c2c1840b0b12 0x1e1202bc15f0916 0x1b0a030c1a503a2) (w 0x1942033c6eb1782 0x19c2b2894f01a6 0x34e17781f903ee 0x48464981f51875))) (q (q (w 0x7240e880d303eb 0x2ec03083570bda 0x5340b38009098a 0x13640b1866902ba) (w 0x102c1e3824f0126 0x122403a815f00ae 0x5740a68a490916 0x102c562824f09b2)) (q (w 0x15c0af8075078e 0x7243b585ec80c3 0xa02069c2db0386 0x134c26c85c7081e) (w 0x101426685d283ef 0xde634484d0861f 0x7dc13d8277061e 0xcec14041f78b02))))) (q (q (q (q (w 0x34c0a68c3302ba 0x57c26281f70b66 0x34e030858100ae 0x19b20fbc69b0ce9) (w 0x2dec3c28191055e 0x8c40a684ef03ee 0xcee26c830109a6 0x1a340f38cf70cd1)) (q (w 0xb6c16a81c30392 0x57c244848b0676 0xcee030858100ae 0x5a44f682130fb5) (w 0x13bc60c4213829a 0x246c17f85430426 0xc0410081f68427 0x6040ac84d1035e))) (q (q (w 0x1a345f641f7828e 0x53416d82d50753 0x167419d821303ee 0x160426284890916) (w 0x34c4fe8007000a 0x18ca0fbc15f00c2 0x84e3ed82d300de 0x233a19dc1690546)) (q (w 0x802266c68d05da 0xcec18744d1833e 0xcee0e181e6861f 0x13b63e180810412) (w 0x41a311c07b0c65 0xb4c0a081c91996 0xcc3118069021e 0x12242768669010e)))) (q (q (q (w 0x70c100403380ea 0xde4180830f0066 0x25cc48e814d05fe 0x29405481f71156) (w 0x27f400280071a5e 0x57c02b806101a6 0x1912019c4c50916 0x51c28182f903a2)) (q (w 0x1862ee869880af 0x18408d80e10ce5 0x102c004802700de 0xad42c3840d078e) (w 0x1e9c12982e51286 0x63458085c50ee2 0xd442e38057029a 0x18624584890066))) (q (q (w 0x19d40908a6918d5 0x1bcc6bb86a88153 0x34c0548adc81a7 0x32d460641078912) (w 0x19cc22b847a82bf 0x57e0af8c9103b6 0xd0c28e85270c55 0x19ec0af810683b7)) (q (w 0x61c03080d300f6 0x15c580814d0322 0x1224019848b0cd2 0xe3c0ed838280af) (w 0x19d2030c67b0cea 0x1224030410795ba 0x5340cf87bc80c3 0x2caa0edc0a902bf))))))) (q (q (q (q (q (q (w 0x1d0436a41f7989e 0x182187c6eb0d86 0x7dc0af898900de 0x15e01984db00ae) (w 0x3212030ca6f1655 0x28cc2e986750826 0x1ee43bb820f00c2 0x19d20fbc4891656)) (q (w 0x174c20981db1a0e 0x1e9c24d41db8912 0x76c15082de86f3 0x10240fb815f028e) (w 0x1f920edc0330916 0xa8405481510e72 0x644244828500c2 0x21d2030c1471602))) (q (q (w 0x174c1ff8587056a 0xcc0a38b0100c2 0x25ea030c1db0cd2 0x15c030814d0c5a) (w 0x18646089dc80af 0x16cc5d389430812 0x1314245805701aa 0x76e58b814c80af)) (q (w 0x277400488790346 0x7de4a1824910a6 0x7dc276c09305bd 0x131401980571a6a) (w 0x7de50981c30916 0x1024316cc2105bd 0x15c04981f70916 0x7de21889dc80af)))) (q (q (q (w 0x2e9c218c0930c59 0x15c2c4848b0812 0x250c2768ba68813 0x10242c18b011182) (w 0x25ea319c0570b12 0x10240308633034a 0x122c02b85890b06 0x2458b85b280af)) (q (w 0x161a030cd3510a6 0x20c013840d1182 0xc4c2e983a10f6a 0xcc17f89510056) (w 0x13144ee81af00c2 0x191429d814d09f2 0xae2458057089a 0x6961e3824d0b0d))) (q (q (w 0x34c1d08647193d 0xbfc455831307fe 0x1840d280090056 0x13144ee81af0322) (w 0x191429d814d0066 0x19a4244848b089a 0x2c9416f402b80ae 0x14ec0a68ba70b66)) (q (w 0x131402b844d0c8a 0x13b4245802b035a 0x191429d802b035a 0x18602b848b089a) (w 0x1f34049885505bd 0x122c22686450a76 0xe0a069c02b00ae 0xbc1c4831380f6))))) (q (q (q (q (w 0x19a41ff840b0742 0x53426282ff09f6 0x122c22686450a76 0x184292834300ae) (w 0x1e72017c02b0006 0x25442e984110306 0x34c068802f1156 0xc00382ff09f6)) (q (w 0x53401984c50056 0x15c22686450a76 0x2c94316402b8916 0xa6c2628ba70b66) (w 0x191429d814d0056 0xbe2458057089a 0xac017829b0861 0x1134322853b029a))) (q (q (w 0x2a9a015c0570916 0x2af414e8d7102f6 0x15e0bd8882805f 0x15c3d7818b17c9) (w 0x51c01788ab081a 0x22ac0548a26805f 0x292c05f840d0cd2 0x51c24489450502)) (q (w 0xc3a030c4c50056 0xd5c635807b0e72 0x292c11886690ada 0xa1414e874f01aa) (w 0x1bda068c1470126 0x103440440d3861e 0x56c0aa84ed105a 0x20b2187c1470066)))) (q (q (q (w 0x61c03041f183e2 0x161c45582790ba6 0xc3c2628407081a 0x15c068828080c3) (w 0x122c017830f00c2 0xbe01584c50912 0x18603d8a2b01a5 0x182068c00903ea)) (q (w 0x30ac187cc3b0242 0x122c03a835701a2 0x131405d84890126 0x13459440d19a6a) (w 0x133420880d10cd2 0x1604455814d0b92 0xac26284890916 0x7c401780931a6a))) (q (q (w 0x652068c281050a 0x3ec037807f0116 0x122c02681eb0012 0x1fe04980750912) (w 0x18c04b812105d9 0x9c0378083032a 0x19a41ab8281050a 0x34a045c0930912)) (q (w 0x24c0fa807b0e72 0xd5c04580090b96 0x2ec0a6807f0cd2 0x8bc19f82f9066e) (w 0x131403a848b0b9a 0x24c69a84890066 0xffc1408285005e 0x7c40688ac50816)))))) (q (q (q (q (q (w 0xbc04982ab0506 0x30ec09c407f8502 0x1224519814100f6 0xbb2045c09300ea) (w 0x19a41ab821d1466 0x1fc0a682ab0676 0xbc0498489098a 0x3ea03fc281050a)) (q (w 0x1e4403f40d18096 0x3ec4f7407f805e 0x18c02f80690282 0x33f40fa8d0c80bf) (w 0x79c19b81331186 0x1440e481c30a06 0xcc03a848900be 0x2fc0f880930916))) (q (q (w 0xbc0a68d350176 0x161c13c85d31616 0x131420688ab080e 0x7b2028c07f019e) (w 0x1bc02fc7c3033a 0x53402885ed032a 0x146017802b03e2 0x1a613d840d0b0d)) (q (w 0x7a40f782ef119d 0x24c0b08af313aa 0x654037814d1aea 0x1440178d350056) (w 0x1224049868d0916 0x30ec06887da80ff 0x50454387da81f7 0x3ee049816101f6)))) (q (q (q (w 0x30ac045821d061d 0x3ec334816d06ae 0xcc03a848b029a 0x14401780930912) (w 0x34d426280bb00fe 0x7443cf80608117 0x3ec33483570392 0x15b4635814d0126)) (q (w 0x2ec04580d50462 0x131403a848900fe 0x24c69a848b0066 0x5b2030c051005e) (w 0x298c07a8c291646 0x1841248483029a 0x34d4017805100d2 0x1f6a017c0330916))) (q (q (w 0xbc0b5816f003a 0x108a028c1470066 0x30d4030c4c70646 0x136c24d849d07aa) (w 0x1fe0d086f480d3 0x1a62da821d00d2 0x19ec34089030cf1 0xbb2045c4db0056)) (q (w 0x115c35386cd04da 0x19a206acc63023a 0x17e037807b00be 0x1a207dc147139d) (w 0x17c07d835901aa 0xbfc03f849b0f4e 0xfb404584f7043a 0x122c01580330912))))) (q (q (q (q (w 0xbc5d385b300a2 0x127433a4069898a 0x35624484130117 0xa52068cd2f01a1) (w 0xac244848b00be 0x32c46ba405f80a2 0xb4c02f40fb80de 0x1400380808267)) (q (w 0x30ec0b5c0bb0273 0x2ec0528d3282db 0x261c3f9806882df 0x27f41ff81c903a2) (w 0x50433a8c3b1a5e 0x16cc0a380751466 0x4cc02f802f174e 0x506262848902de))) (q (q (w 0x19d433d838f00d1 0x140c19b808f0242 0x27f41ff89871616 0xcc6158d2f01a2) (w 0x122409981470916 0x13145d385b3043a 0x17c0a08063005e 0x1a406a8986832b)) (q (w 0x48433a867b071e 0x50410e81951876 0x16cc02f813302de 0x131403a8489174e) (w 0x1a0a02fc147005e 0x126c33a406981c2 0x15941c78ba881ab 0x27ec33a80d50712)))) (q (q (q (w 0xb243d38253057e 0xac2448a3d03a2 0x7b206ac05f0916 0x1bc03d86690336) (w 0x19d415f8c6b0236 0x36402f80510912 0x2b24378405181aa 0x1bd448889ac80bf)) (q (w 0x89432e40d58dca 0xc344f341339872 0xe1404d83230dce 0x231c5f48beb1176) (w 0xe0a04dc12b00e6 0x126c55483490226 0x4cc04d8c0d0cae 0x17c6c386648137))) (q (q (w 0x84411e8d5e8227 0xe440a68c0d0cae 0x4cc089809b0712 0x4ce1078a848227) (w 0xeb433d8abd1155 0x19e41a4883113c6 0x122c51481ef0ce6 0x27e12b809e8283)) (q (w 0x1a0433b807b0281 0x4cc334866b0283 0x1440a681a5098a 0x4ce019802b005e) (w 0x1a9c35a8c110c9d 0x2f8c04d868082df 0x5bc0a086690226 0x12240a681331926)))))))) (q (q (q (q (q (q (q (w 0x122c0158033098a 0x122433a8051005e 0x2a624480a88137 0x324c6358c9d18e5) (w 0x2a624480a90306 0x1a042ff8a1b1871 0x1bac07688508227 0x44c36187090e2a)) (q (w 0x2a6245814d0152 0x1bf437a8a1b0ded 0x1d0a054c4890152 0x7bc108866900f6) (w 0x16cc054814d157a 0x14404d8ba70b12 0xcc262802b005e 0xd2460a84448057))) (q (q (w 0x22a45c38138805f 0x19b2028c21103d2 0x6cc0288669174a 0x161c4fe8231000e) (w 0x19cc33c802f075a 0xcc262814d0916 0xbc0e48c24805f 0xac0198ba70b3a)) (q (w 0x72440d879e805f 0xcc03a81470a8a 0x1ec4fb40518056 0x19a44a78c9300fe) (w 0x1fa04dc5650712 0x324c03d838913ee 0x102c27d83a10ace 0x160417f814d07fe)))) (q (q (q (w 0x26c2a186690bc6 0x122426280511496 0x302a04dc02b0916 0xba054c2ff129e) (w 0xbbc1ab409b8136 0x84411186691926 0x5340f784890126 0xbe01780510136)) (q (w 0x16744c188270299 0x131403a8051005e 0x354c515402f8056 0x14604983570cf6) (w 0xbbc35b87230d99 0x7bc02b8c93017e 0x1443348a4b041e 0xbc24581470126))) (q (q (w 0xffc5e440518912 0x44e41b881a8137 0x17b40f4806f19e9 0xb6c0e481c30d1a) (w 0x53404984890916 0x16fa028c02b00a2 0x4ce33d867f0e42 0xcc0a0c58917ce)) (q (w 0xbc0158ba70b3a 0x2644fe419580a2 0x77c1d68099877a 0x15640df83650a66) (w 0x15ac2ff838f0c56 0x1c140ec8060833b 0x674191885b070a 0xe3c315855906ca))))) (q (q (q (q (w 0x1862ff8a2d07aa 0x1c8a0cec9b30d45 0x1aac4e68737025a 0x2c4c37d412d8dce) (w 0x124c55441a18de6 0x107c373812d01da 0x4b62e08b130842 0xf4418284550131)) (q (w 0x1f452f8aa9075a 0x4b438286ef01da 0x19ec2b581a1071e 0x127204ccc5318aa) (w 0x155c2dd81ef05c6 0x4b61c782850c56 0x4842ff806114b1 0x1860f7855105ea))) (q (q (w 0x137424e81270d1d 0x4b403085590b76 0xa142ea838f05ae 0xfb404c867b0cea) (w 0x122c24485890b3a 0x167401981950cfe 0xac0178051174e 0x19cc54f8666805f)) (q (w 0xb5c2458c7314a6 0x5045d340518056 0x122433a803300a2 0x18622688fc80a3) (w 0x1bc05f8bfd1ae9 0x1baa04cc7370e46 0x264336412799e6 0x19d46358677024e)))) (q (q (q (w 0x14fc0a6867f0126 0x122c03086450a4e 0x113c5fe40998912 0x299c06784350afa) (w 0x70c1a9814d0012 0x14f42f4851d187a 0x34d404c82f906d6 0x131403a848900a2)) (q (w 0xac01780610066 0x26c08940338916 0xbc0198b210a46 0x20a2017c02b00ea) (w 0x1674590811307fe 0x2fb2019c02b00ea 0xb34346803310a6 0x1224015802f0586))) (q (q (w 0x19d43ad815080a3 0xb0c1d4409997ce 0xcc017802b0912 0x26e4b086e48067) (w 0xce01582cd0065 0x1ca440940cf805e 0x1034028857d019e 0xcb41d24051805e)) (q (w 0x158c2b38543129e 0x49e6098674819f 0xca096cbe70912 0xce0178051105a) (w 0x1f5a028cbe7024d 0xae015802f0066 0xd2424d86411819 0xce67d8672805f)))))) (q (q (q (q (q (w 0x1a0424e88bb1919 0x2f9c569866e824f 0x1a343d381068283 0xb243ec848b0912) (w 0x142083c14d057e 0x92425d81071546 0xb243ec81d113f6 0x1224015814d057e)) (q (w 0x5463cf8adc820f 0x10ac39a85650a05 0x5442e885cf084a 0x12e43d482a30cea) (w 0x7443d3868d020e 0x1f6415f82c913f6 0x1224245857b0492 0x19a2083c02b029a))) (q (q (w 0x28f406c8151992a 0x1f6a0cac14d020e 0x3640ca81a19462 0x41e0a68107147a) (w 0x53408382bf18d5 0x53410981079762 0x57e25c815e832b 0x1d7a0d2cd7f0d79)) (q (w 0x2d120efc07b05a6 0x77e0ef807b05a6 0x7c633987370cd9 0x19a20fac48b18dd) (w 0x534245819503be 0xb4c1294195820e 0x6560a68489032a 0x206a0efc48904a5)))) (q (q (q (w 0x2804069421383a2 0x9b6519869700e6 0x28cc366802f0da5 0x1bc4017870e84f3) (w 0x2f8c1368278805f 0x7bc1058209084e 0x2a8c0e586ee84db 0x1b3432b8a010dd6)) (q (w 0x1fcc01788bb0d4e 0x1fc4bb8426805f 0x2444286402f805e 0x1bd41a483890aca) (w 0x1bc67181e880ff 0x1af4076807f0136 0x278c57d407f8dca 0xd0c03980d30706))) (q (q (w 0x73413686970a42 0x324c0a6820b0f72 0x12ec0e8802e8137 0x53404d802f82be) (w 0x324c0f8409b9926 0x122c04d866900f6 0x12240ca81070056 0x324c08381f48137)) (q (w 0xbc33441cb8912 0x324c04d81ef0396 0xac0a684890916 0x70c6a2402f832a) (w 0x82425d85630aca 0x72e02f89e28137 0x1fc0e581450ce5 0x122441b809b01a6))))) (q (q (q (q (w 0x57c0ca8107095e 0xac017814d0412 0x2c9c339409b8916 0x51435d40d38cf2) (w 0x1a04069867a83eb 0x132c0e38a0500fe 0x26c03781eb03d2 0x12ec08384af0912)) (q (w 0xbc0a6820902be 0x31ba017c02b0916 0xbc03fc6691aa6 0x6546a981070916) (w 0x3094099402f8912 0x14fc2f481c90b12 0x26e03a82130976 0x2d9c07680c10019))) (q (q (w 0x19cc335866d0cfe 0x26c25c86790cde 0x5341098d5317ce 0x41c0ca802f0056) (w 0xbe245848900ea 0x354c24582db1291 0x15ec13f80bf0912 0x1d410987f91492)) (q (w 0xbbc0f78b948137 0x19bc339866d0e82 0x185c32b40c18cea 0x34e03d8073172a) (w 0x122c2448d530181 0x2eac37740c18976 0x1e1c334415f91d6 0x1d040f7806f00f6)))) (q (q (q (w 0x57e0af8cb705de 0x58c1368b970235 0x91c366866901da 0xa143ad415f82be) (w 0x122c0b1826d151e 0x109446842478912 0x2b40338279843a 0x1b3412386691456)) (q (w 0xfb40af84571016 0x1942056c4890916 0x7d411386c304f2 0x2b435d86c10d8e) (w 0x1c52056c4b90916 0x7ac551806f0396 0x19a454d816304da 0x122c056860f0e32))) (q (q (w 0x2a32056c4b90912 0x16d43fc807f04da 0x122425c8d53015a 0x9b467640ad8916) (w 0x694334810b02c6 0x30425c80ad0d9e 0x12242458d530136 0x5340838195005e)) (q (w 0x20ac6b3402f8056 0x26e017815517f6 0xc6a056c20f1505 0x1f8c21a40c18666) (w 0x122415280c10822 0x472060c20f015a 0x168c06080bf1aa6 0x145c037881b0bd2))))))) (q (q (q (q (q (q (w 0x1d424481e703d6 0x241e3809b0972 0x83c5be802b015a 0x2d2c09640c1805e) (w 0x26c060818102fa 0x306017820f16fa 0x41e0d480ef1335 0x1b9435e8d530e6d)) (q (w 0x12246a981f08217 0x51c17381070916 0x83c5be80ad0012 0x28b2083c0c1005e) (w 0x2eac336412d8826 0x28b43408c8d02bf 0x354c33a812d0ee2 0xbc0be81470912))) (q (q (w 0x41c03784d503d6 0x19ec060802f041e 0x159c28b88a8820f 0x344c208412d8aca) (w 0x127445d84131942 0xbb42cf8be6832b 0x65420986cd07d6 0xf1c03a8c6b093a)) (q (w 0xaca05bc48b016e 0x42c076806f178a 0x122405b86e50d7a 0x83c05482fb0636) (w 0x2de245802f015a 0xde2085c4250e25 0x354c12c8675016e 0x122c42f8411014e)))) (q (q (q (w 0x30400483c70912 0xe2405682fb0636 0x41c45680a9025a 0x2df404d802b0972) (w 0x22a053c02f041e 0xe2405384131aa6 0x12e42448107025a 0x83c5be802b0136)) (q (w 0x209c4ab408b805e 0x1d42ce881b0216 0x2cfc35b409b805e 0xbb2053c6cd0ca6) (w 0xb3436140a9980e 0x1cc11287370e76 0x2a450086f70dd6 0x8941668c4a816f))) (q (q (w 0x2dc3678653014e 0x1224519848b0136 0x22ec36640b78116 0x1bda060c6cf0db6) (w 0x28cc67d86591402 0x30433984890116 0x1224519848b016e 0x60c4a240b78116)) (q (w 0x1922083c155199e 0x28cc2458673167e 0x2dc083866d0912 0x1224045802f030a) (w 0x2a3c28b8bbe816f 0x65610881551a4e 0x18ec0b780cd1015 0x127424d84130822))))) (q (q (q (q (w 0x122451980750916 0x1b9439b86bc834b 0x29c545801f034a 0x6a428d808100de) (w 0x122c0f3804d03d6 0xbb20e5c4891466 0x2fc13a41f58ee6 0x89e118857f0822)) (q (w 0x89c2c2840d0349 0xe9419a81f502de 0x3042d985150a72 0x55c52d85630f3a) (w 0x122c0e5814f0302 0x65409683ab1466 0x12e401780b70422 0x22e244808b0056))) (q (q (w 0x13e404d83cf07c5 0xbc10881470056 0x3041c4808a8183 0x2dc1088195025a) (w 0x22e01584b9005e 0x12246a9848b0065 0x26205bc4890cea 0x50a04ccc1b0322)) (q (w 0x1f542d18099129e 0x12e40178075016e 0x22c33484890056 0xb7c2bd87d48133) (w 0x6040c5894504fa 0x56c5e840b7828e 0xb7c28b881701de 0x2dc52d856305ce)))) (q (q (q (w 0xbc0a3802b00ea 0x1f5409340998132 0x12e447786750af6 0x19d205bc1831aa6) (w 0x19ba019cd530066 0x2640f780b70a96 0x1224015802f00ea 0x342429040998116)) (q (w 0x254429c85610e6a 0x7bc0c185d300f6 0x2de017810b09f2 0xcb42bc8b890821) (w 0x1ec4a882ff1052 0x2dc2b385630a72 0x22c6a986690056 0xbc08584f90912))) (q (q (w 0x61c2b040998132 0x354c51340b78aca 0x1c7420840c18912 0x1a0443184130cee) (w 0xf0406080bf0ce6 0x136c27d82ff0cea 0x19a425c84af0916 0x50c244808b1aa6)) (q (w 0xe2405b85390056 0x19d2060c02f0132 0x88c6a98157993e 0xe240a180c10ace) (w 0x1224017848b0132 0x30652986748133 0xce244848b0066 0x19a4019809b0281)))))) (q (q (q (q (q (w 0x264244808b1aa6 0x27cc1248c6c8067 0x7e43398739050a 0x354c245807b0cf6) (w 0xcc04c848906ae 0x285a019c08b0cd2 0xa045258669050a 0x5740a380571026)) (q (w 0x354c01580330976 0x19a045c489005e 0x251433483571456 0x13bc0c3818b009a) (w 0x22c207882b09ae 0x1224245815d1aa6 0xac01984bb005e 0x227420285d280cf))) (q (q (w 0x3b4006408b89e6 0x19ac33686730cf2 0x12242458d5302e2 0x360338033005e) (w 0x1b3c37b8b8d0cb1 0x1b3a04cc185093a 0x26e5f382f1024e 0x2f9c56e82f11895)) (q (w 0x7bc04d82cd084e 0x312400680670916 0x26e24481850066 0x199c33a85471919) (w 0x49c06a41418912 0x136c04c8141059a 0x6440378081163a 0x26c02689e903d6)))) (q (q (q (w 0x34244848b030a 0xcc25d8c4902b2 0x144a04cc02b005e 0x1d6c04dc6f5169e) (w 0x83c4f481910cde 0x12ec25784890916 0x2f9c015802f0066 0x46a04cc09900ce)) (q (w 0x13cc3c48bcf01b2 0x1eec03784891aa6 0x15ec00681590116 0x12ec44e84051052) (w 0xac04c802f0066 0x1b54593861c81ab 0x35417686cd0da6 0x12246a98285055a))) (q (q (w 0x264006808b0916 0xac01984bb005e 0x22c52381910136 0x12bc244848b0132) (w 0xac01984bb005e 0x12246a98d00801b 0x3600686690cf6 0x122c653822302ad)) (q (w 0x1d6a045c4891aa6 0x60c33a8b4b17ce 0x19c244808b09de 0xcc01584bb001a) (w 0x1d6c33a4099805e 0xeac0678b5917ce 0x22c27780990ace 0x12ec00680670912))))) (q (q (q (q (w 0x266015802f0066 0x1e2c17f810b00a1 0x19bc04c82231772 0x12ec00680670116) (w 0x122401780330056 0x341f2848900fe 0xcc01584bb005e 0xb5c639400d8916)) (q (w 0x2d3c28640339a5a 0xb0c29380330dea 0x12ec653883b07ca 0x88425784890916) (w 0xce006802b005e 0x122c34084ab0bbd 0x159a028c5270912 0x49c64e83890316))) (q (q (w 0x19e1108675193e 0x19c090805110ed 0x3459282210916 0x2da028c489005e) (w 0x49c1c486810f92 0x1440ef87a70cea 0xbc0068b250916 0x253c4c840518912)) (q (w 0x296c16b85a30316 0x122402881430faa 0x34017822100ea 0x2b645cc40338066) (w 0x2ca028c1470976 0x168c4a480bd017e 0x7a428b85e90af6 0x241e38cf500de)))) (q (q (q (w 0x4f407b8b7d015a 0x122c17a82d70242 0xb0c106848900ea 0x19e017800d0056) (w 0x7ac03782d70c31 0x834161806702fa 0x19e006802f0916 0x3433482d70c45)) (q (w 0x19e00682c300ce 0x14203ac2c30019 0x77c6964051841a 0x19c03a805105ae) (w 0x34017802b0916 0x2b74323815e801b 0x19cc340803308ae 0x122433a800d0916))) (q (q (w 0x97c23e8b90801b 0xb44340402b801a 0xaf40af402f801a 0x2ec4006848b0ce6) (w 0x192c5d8402f805e 0x122c3d3802f0d1a 0x2d5422040338912 0x30145f386730eb6)) (q (w 0x169412f8585075a 0x122c5f380330baa 0xce0178bb1001a 0x16842c283ff16dd) (w 0x792028c033001a 0x1a345d8805104ba 0x1e9c00685a1005e 0x122424580330056))))))))) (q (q (q (q (q (q (q (q (w 0xce12f800c8057 0x14600682c50055 0x3401582d91469 0x85c09640679762) (w 0x1b0450586510972 0x110447a85ff0722 0x160c2c283ad1a92 0x5e203ac49b0712)) (q (w 0x107c2df81bf09be 0x27342ff85d905de 0x1adc364819d0d8e 0x9542c485a11ad2) (w 0x1fe24c849b064e 0x19c03f807506b5 0xac16c80331916 0x122c0068bb1005e))) (q (q (w 0x12240178d5300a2 0x90420683728057 0x3430a802b001a 0x14744ff8524801b) (w 0xbe48784ac8057 0x174a019c0c90d55 0x223401540518fee 0x84411e40678972)) (q (w 0x1684447835080eb 0x22e26d8bb680ff 0x315a04cc3270379 0xb0c116409b8422) (w 0x2f65a889488167 0x238c35640cf88f2 0x1b6206ac6af0c9e 0x3de36a86d11346)))) (q (q (q (w 0x42e239846f1569 0x3da093c3e70cd1 0x3de36a86530726 0x4b618484b11101) (w 0x1a1209ec04f06d1 0x32b20a0c0e101da 0x207c02141439686 0x35043334043843e)) (q (w 0x204402181410c92 0x12841688673029a 0x11bc23984a305aa 0x11020a0c48708ee) (w 0x19f433383b501c2 0x19cc23b84511742 0x5041794157890e 0x174392415f88ee))) (q (q (w 0xda402785010006 0x1da43d487f513da 0x11dc29f802f0972 0x121c0a684a30942) (w 0xa1430487d70912 0x57c0a08157093e 0x19cc14c8666805f 0x1144243802f009f)) (q (w 0x121c027402f88ee 0x20a2027c47708a2 0x2ac409415f8b3a 0x13845b4815d0792) (w 0x122408385e516d2 0xbc0ab846f090e 0x51c23b82dd009e 0x2522083c141005e))))) (q (q (q (q (w 0x2d4423b8479090e 0x5be24481070282 0x6a42f3813d0a41 0x5bc513866902ee) (w 0xbc027810716a2 0x50423c84870912 0x13e163802f88ee 0x16141e484e71109)) (q (w 0x122406785a50482 0x5042378477090e 0xbe0ab804f005e 0xac405f872f16a1) (w 0x19b423c811905e6 0x13e24381430912 0x2202067c2850e7d 0x1b9c37781078612))) (q (q (w 0x1bc03d8d3a827b 0x324463864e8283 0xe7405b41578232 0x5be0ac8ca8816f) (w 0x10a0bcc4b915f2 0x213440a84ad0866 0x2d444a480438242 0x16742d182d5029a)) (q (w 0xb4404984870912 0x57a0c2c02f009e 0x24c05e415f8fee 0x2f60278489090e) (w 0x213410f8141023d 0x121c0a6814316a2 0x17a428b80930912 0x6145248093174e)))) (q (q (q (w 0x2f4017804f05a2 0x6961108d4a832b 0x65405e88030085 0x12240c28a49029a) (w 0x10e017804f05a2 0x10c0d283a31099 0x24c5d381950976 0xb440c28a49029a)) (q (w 0x10e05e802f009e 0x10c534821f1099 0x29240a680bd0242 0xbc02782d1030a) (w 0x19f43ef866a8087 0x50c02780930cda 0x2132021c043090e 0x50c4a4811f07b2))) (q (q (w 0x194c5fd8668809f 0x2f603786a500f6 0x19243348bfb12d5 0x47c094806f00f6) (w 0x19bc33980ed0e46 0x12cc2b841858126 0x25ac07c872a832b 0x19ac0768185017e)) (q (w 0x3e602184870ce6 0x21020c2c2db0085 0xfbc03b807906ba 0x170408f8aa90656) (w 0x19fc076807d0b7e 0x19345fb86790ce6 0x20141ac85f080fb 0x135c2cc84ef0c7e)))))) (q (q (q (q (q (w 0xfe4180832307ae 0x161425d83ad07fa 0x53c03e8589174e 0x9c413982310466) (w 0x15ac13485d517ee 0xc0448b407d8c9a 0x104c25d83fb09e6 0x1f42ce8829174e)) (q (w 0x57a03ec64d04d2 0x57e017881b0a7a 0x16240bc8bf70265 0x57c46688bd0a7a) (w 0xb5c16c8489029a 0x22cc4aa41a58086 0x41c33b41bd8a6e 0x16245d384af0cf6))) (q (q (w 0x6940de8bf70266 0x9a403e815f0cfe 0xbc16c8185029a 0x19c407c804305ae) (w 0x289a099c4870912 0x6043348c7f1972 0x5e45d38b7b02b2 0x6f409984b913ca)) (q (w 0x53403e815f034a 0x121c16c82d7030a 0x19341348043005e 0x1f6244867101f2) (w 0x4ce13882390cf9 0x19c4326807d17ee 0x10c16b80f90912 0x193414281328087)))) (q (q (q (w 0x283433e41338ce2 0x122433884870ce6 0x57e2c4807d01f2 0x104c33989a10cf9) (w 0x10c0af81330ba2 0x121c07c864d00fa 0x10e33684890ce2 0x1b4437381290e6d)) (q (w 0x1f60398cc70d7e 0x3e636681290cad 0x2fc064872b0d61 0x57e4c486688267) (w 0x290c63e8b8d0cb5 0xb3402141798612 0x57e037815e830b 0x2d440d2c11d144e))) (q (q (w 0x12240c581810062 0x4720e5c4790086 0x174c0be81df8902 0x11e40e5896316a2) (w 0x10c163814d0912 0x2cc0ef4185830a 0x122414e817d16a2 0x12ea0e5c043058e)) (q (w 0x2ffc5a589a7166e 0x10c24384890b3a 0x19c45a8837483cb 0x7d627981810062) (w 0x19cc33e89750ced 0x104c21681e50ce2 0x88e0e58489090e 0x22543fb853d097d))))) (q (q (q (q (w 0x7940fa842f0446 0x10c20981cb085a 0x202111c489090e 0x5fc44e875d003e) (w 0x2060d4815903da 0x19a2113c15d0061 0x1fdc25f80811902 0x104c0fa842f112a)) (q (w 0x28ac64786ea8103 0x55428f86690dae 0x2cf40188231056a 0x12f41cd80bf16a2) (w 0x88c16680b30102 0x104c02182c30912 0x121c21681cb03ca 0x534161818508ce))) (q (q (w 0x1922040c043058e 0x135c180867b11ba 0x1bc0ac89e9030e 0x5fc14d8177097a) (w 0x2cc15b417f8352 0x135a0c2ca3b12da 0x21c576801f0316 0x149425e815d030a)) (q (w 0x5fc03783870686 0x72e24380430912 0x27740c584d70979 0x7960018aed02b6) (w 0x21c3e881850979 0x5fc0e5830103ca 0x61624484870086 0x10c0c58a3b12d9)))) (q (q (q (w 0x48406541cb8912 0x208419684ad059a 0x121c021802f0632 0x2b3c00440cb8912) (w 0x57426b818b0396 0x2441bb41cb8086 0x63427f8555066e 0xd020f2c4db030e)) (q (w 0xb6016808f094e 0xddc09782ef01ed 0xb61cf802c811f 0x8a405c84a707d5) (w 0xe040fc8a428173 0x263c05c83890aae 0x178c0f2808f005a 0xd0c02483cb059a))) (q (q (w 0x27742928527000e 0x32c0e584bd0a3e 0x1224040817f0cd2 0xbc021814d030a) (w 0x259c26b408f890e 0x1b207bc55309b6 0x72e0488095026a 0x2c4432a8c370cad)) (q (w 0x1cac02b82310396 0x121c24480190046 0xdda00cc3890006 0x61c0c685550396) (w 0xe4c00c84d709b6 0x148429380f70712 0x12f4257815b06aa 0x66243800313ba))))))) (q (q (q (q (q (q (w 0x6417c82fd131d 0x5fc3348185011e 0x2042438043029a 0x1461487c68033) (w 0x135c1bb8c82811f 0x46a0c2c4f5005a 0x3120e5c07b025e 0x12a42ab80f703de)) (q (w 0x263c0e580b90712 0x12f429385e3030a 0x11402587cd0c0e 0xf2c3e380d901ea) (w 0x64166808f0196 0xbc0a6817f0cd2 0x20424380430912 0x12942538228808b))) (q (q (w 0x1b429085e307d6 0xbc24382fd06aa 0xb2025c043059a 0x1f744c781d309ea) (w 0x2bc0e5802d8096 0x19a401780d90146 0x10c166808102fe 0x121c00389dd097a)) (q (w 0x5fc017802c8097 0x12f402182cd0102 0x345a016c48713ba 0x330409785771456) (w 0x8c405880a5005a 0x21c257804b0576 0x32c022800713ba 0x6433882cd011e)))) (q (q (q (w 0x10c0a6817f0cd2 0x27c200cc489090e 0x6433d402d824a 0x2f1a00cc0430586) (w 0x1ec016404583f2 0x1bac36a8693005b 0x2d5423c811a8097 0x12c02286cd00f6)) (q (w 0x5fc2ea8669059a 0x6442438043029a 0xb1c02182c30032 0x2d3437440198086) (w 0x11636e86ed027a 0x4b4334816f0dcd 0x1bbc37485ef1456 0x12fc36e86ed0d9a))) (q (q (w 0x1b609981188097 0x1b4c34880e1024a 0x2c24334408f8dbe 0x303c0708a2b179a) (w 0x2d54176806d050a 0x12e02586ea8147 0x19c423c80a300d9 0xb1c0a6804b0baa)) (q (w 0x20400c8043059a 0x1522051c489090e 0x64017881911b6 0x2012052c4890102) (w 0x2b1c3b685af05f2 0x2c409d84ac8163 0x83c0a040b1805e 0x2e6647811d0cd2))))) (q (q (q (q (w 0x2d441f08c8f0cd1 0x31605f82cd0166 0x2c406280b30171 0x12c05182b5014a) (w 0x10c16382cd029a 0x20400c8489090e 0x323a00cc0430586 0x12e693866908f2)) (q (w 0x2f340f7814113e1 0x12c23c82ed05de 0x2d543cb404b856a 0x2eec42c81268147) (w 0x1a545e6809b0322 0x36407082850576 0xd2423c806d05da 0x12fc051804b011e))) (q (q (w 0x12243388489090e 0xb0c166814d0ce6 0x121c02185d5058e 0x19ba025c0810032) (w 0x2e740f7806d85de 0x53425e82cd08f2 0x12c16188fd1542 0xbc2438019133e)) (q (w 0x1a9a00cc0810086 0x2f340a0899713e2 0xf7c42982b50ce2 0x7bc1768b0d0b46) (w 0xb1c0a6847905de 0x122424380810032 0xbe02182c3059a 0x3244f888c70179)))) (q (q (q (w 0x1b345aa86870232 0x1754017804b8d96 0x121c163814d08f2 0x10c16182cd0912) (w 0x12e2ea804a805f 0x310c3348c231811 0xbb46a582850746 0x12c25d82ef03de)) (q (w 0x12240de8479005e 0x53416680190102 0x10c1618487058e 0xbf42a180b6805f) (w 0x10c163814d005e 0x28ac6078118805f 0x344413e81550cd2 0x121c124872b017e))) (q (q (w 0x2045f382ec811f 0x46a040c0430586 0x1a60648c1f00d2 0xb1c0a6808f0101) (w 0xbc0218019059a 0x19c40348a268033 0x11e400c402f80f6 0x6602182c3059a)) (q (w 0x122400c84790095 0x121c163814d059a 0x111200cc0430586 0xb2c00c404b9a16) (w 0x4b437340198086 0x10e37786e90dba 0x1bac384834d0dc1 0x1a623d81f90e22)))))) (q (q (q (q (q (w 0x158c2b28d450a3d 0x23e30f86088103 0x1afa051c7590ba1 0x23a052c6c10962) (w 0x243447e408f8426 0x4a432f40b18a6e 0x35cc33740b38daa 0x2e62c48918816f)) (q (w 0xbfa05ec3b51a91 0x1c1a062c9d3065e 0x32e2888bbb0a52 0x197207ac1c10389) (w 0xeea07bc65b176a 0x49614082830316 0x49e04982810ff2 0x120a096c69f05e1))) (q (q (w 0x20b45c780af0156 0x82c0f340ab8492 0x2cca097c1610336 0x962099c5db127a) (w 0x107c489413b93f2 0x5945bb415588c2 0x62c57a416f942a 0x634283417f89a6)) (q (w 0xa4c2984185867e 0x26dc2ed418d8522 0x5562de828902aa 0x174a0dec45d0c41) (w 0x6520e2c4f91276 0x17cc419862f0b1e 0x2e3a0cac34b0692 0xafc6aa41cb8482)))) (q (q (q (w 0x5020e9c2f5101a 0x7963f78a6103de 0x11120fac1a91425 0x2760738119013a) (w 0x2184306809905d9 0x30c1bf409988d2 0x4c454f420b876e 0x61c0bd84d68447)) (q (w 0x8b62cf88148453 0xb7a119c0ed023d 0x38c343423d97b6 0x95621d8382848f) (w 0x9663358a290ced 0x1e22136c7850cf9 0xbb2047c08f0216 0x12c46bd40dd81ba))) (q (q (w 0x1f7c21c85748217 0x9e62c582390f96 0x8e45078b49055d 0xa26520867c84f7) (w 0x1de2149ca3d0299 0xaba14ac45308aa 0x75e11c8a0f03ae 0x273a14cc9010ced)) (q (w 0x1cc327429b9922 0x47406f8c88854b 0xade08e8be10232 0x15bc15ec5870cf9) (w 0x2caa163c3ad095e 0x12e428142cd8972 0x1c3453086ee85a3 0x7cc0bb8d2885bb))))) (q (q (q (q (w 0x266c33e41f38352 0xb9e006867c85c7 0x21fa182c8c50b2d 0xe2425684510172) (w 0x26b4257819103ca 0x118a05cc5291af6 0x1e408b80db17ba 0x2d42fc8058822f)) (q (w 0xebc0df80350112 0x3fc07e85df04b6 0x27c422f890b05de 0xd607081190186) (w 0x38401a83450885 0x1ba4387803588be 0x1a0202cc6910dbe 0x64243867311aa))) (q (q (w 0x3433780590cce 0x16600c848708f2 0x7ac3dc829715fd 0x19a44b281630f26) (w 0x226006806f00f6 0xd600680350ce1 0x2d61248d1304fd 0x2f3c0a482631309)) (q (w 0x3f640b82490352 0x19bc23c80351a31 0x4ea07fc667006b 0x50c03786690fb6) (w 0x46408e8a2701b2 0x11e401a86830192 0x19c402c8019090e 0x22fc35a4035801a)))) (q (q (q (w 0x11e401a86990de2 0x343388019090e 0x36407e8142806b 0xd402c8019090e) (w 0x6a40d08a7681fb 0x54407e805908f2 0xd407e8479016a 0x33e06782ec816b)) (q (w 0x11e407f80b50d92 0x3f401a80190cde 0x5341208888806b 0x28745d78b7f1312) (w 0x325433481630bf6 0x3423c80ab0286 0x16401a84b9090e 0xbf42ae8644816b))) (q (q (w 0x29145ec83c902de 0x2a040b28b8f13fa 0x3f625c800d000a 0x1ccc322855d03d1) (w 0xbec17e81ab0fa2 0x98412288d90012 0x2b6c0ac84b9034e 0x7da07fc00d175e)) (q (w 0xd44275892f033e 0x2ebc0ac84b901fe 0x27fc0fb413b801a 0x191446c82610786) (w 0x4ec06b82f905f6 0x345d781590972 0x295c17c84288277 0x121c00c800d01ae)))))))) (q (q (q (q (q (w 0x311c21441518972 0x1fc4559416f8972 0x15040a88adb02de 0x1c10084d103c2) (w 0x56409d83df171e 0x325433480fd175e 0x121c00c800d0286 0x2fe447940fd8972)) (q (w 0xba09dc4b918b2 0x121c4ec8669001a 0x16401a80b501fa 0x1f6c69f400d88f2) (w 0xa6c649402f8eee 0x8ba01ac48f18e6 0xe7c1d18067045a 0x19e3ed866880b3))) (q (q (w 0x24e4037807b029a 0x2d624383890912 0x19a207ecb5d0549 0x7c0f581519992) (w 0x24e20cfc4d70602 0x121c03782370056 0x13a0d0c3890912 0xb4c15f8ba70996)) (q (w 0x8bc2e68b510546 0x20a40a683a3073e 0x69e25284870912 0x6ae33d801905d1) (w 0x2ecc3b586690126 0x173426d83890392 0xe8c1cf822f094a 0x20a40a681a7094a)))) (q (q (q (w 0x69e40a84a50b3e 0x20a411782cd0671 0xbfc00180550b3e 0x16457282370092) (w 0xe8c1cf8399034e 0x12942548019090e 0xafc42682b68093 0x14c5a882a305a6)) (q (w 0x12456383db0cd2 0x121c2448829029a 0xe741684053894a 0x20a419b805311b2) (w 0x129424484870b9a 0x1d54189866880a7 0x1ea40e8834315ca 0x1661c484870392))) (q (q (w 0x69e16482bf0019 0x19a403d89010f29 0x29141c481390c36 0x4e6244867102fa) (w 0xae4290839d0f55 0x642438ae513de 0x319a0f2c4a90942 0x640d680f114ae)) (q (w 0x4e405d81e4835b 0x3400c82df035a 0x5340c184a90ffe 0x167c2e3804900b2) (w 0x226a05dc4a500a6 0xdbc290877d0322 0x6b457280bb072e 0x1ffc0c1800d05be))))) (q (q (q (q (w 0x167c2e38059029a 0x12a400c848700a6 0x43a029c049094a 0x6c415c81eb02d6) (w 0x288202cc4a10952 0x20c0848489033e 0x5f41c48059148e 0x60c0c5800d0312)) (q (w 0xdc417c8489010a 0x1c07888a480b3 0x12a4250837100b2 0x120449c4059801a) (w 0x167c02c83a7106a 0x60c41489630f5e 0x5343ff818b02fa 0x129425483890912))) (q (q (w 0x6424380530092 0x29fc3f04059834e 0x35435340bb8126 0x70c0f3814f16ba) (w 0x21345138669040e 0x19c4243839d05a6 0x356049848916a2 0x167c47884bb0eb1)) (q (w 0xa1404980d5158e 0x35602c80530092 0x2982078c63d0cf1 0x9ba044c65b0112) (w 0x224336866f01da 0xa8c33c867301e2 0x1241c4814701aa 0x164338848700a6)))) (w 0x498912 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,133605763842204),(8,3357699280767241740311),(11,126455515504777),(12,2072801),(21,1058470170803470504),(22,50032141525021),(23,9187347842403231072398),(24,1121499123901980838),(25,1035927976699158551),(26,136902150463521),(28,1837521980254511180),(33,614088990132480248437309055066),(34,614091408131747475686530359386),(35,6494024117452704669832),(36,75264598402055316507623597),(37,409875399812792334),(38,96768768655499),(39,8043649713131169742870),(40,1121523865665241272),(43,100617193595030),(44,75264598402055316641882292),(46,6494033124651959435403),(47,1135035763588563019),(48,9335137998015014060212),(51,11610996782),(52,41875590804630882761886797407042543663),(54,12885295136),(56,1121528810715930797),(58,1121528812326477993),(62,69521278273050705530642449),(63,1121529913650462901),(64,72846488553457116522078378),(65,11678122127),(66,14362787991),(69,128104312660038),(71,9335174031210415136984),(73,1581239),(76,37782510824068377324265498),(77,1085468677548400809),(78,50032745381907),(79,34456525938062699905761286),(81,75264635376617605148655798),(82,8634112156672665083962),(83,8043645209530065223712),(84,9150404794861318570000),(85,8966135553199758074039),(86,96218610016391),(88,9335137998015014084826),(89,1080969473349779489),(90,8634112178119450722472),(91,12886081569),(92,601706869139762221002018087003),(93,73753441127538679843602578),(94,517964540790104123),(96,16107962449),(98,1094503917571219660),(101,76170812655971631136063530),(102,66524816007200),(103,824194469896388634),(104,8966135553197878763663),(105,1058465770810064911),(107,8966176093294126874824),(109,224852074258438),(110,9187451394952520015904),(119,102814874558598),(122,579418808948415062281202778248),(123,579425456933366067049452158992),(124,981890281547448353),(125,106114953035791),(126,6715263409009132355599),(127,41210997076768326332429966242919866502),(130,7932924208295196278922),(131,544997684231815255),(133,4612203994514123972699),(137,9335174031209676570792),(139,3579087232895700656143),(146,8597025012095827361942),(147,9150634502089734406294),(150,8855220860884946976800),(151,8892172917275381571719),(153,309521584107541990950218244148),(157,8966203116541292896443),(158,74961887300227762976669783),(159,1499200),(160,11812552719),(161,119859250954267),(162,563012082338586656),(168,11677597766),(170,309521584107541996448044752951),(171,819734302857363482),(175,128104446410767),(182,343041183926536317528518335496813043384463),(183,5111781311830805532668080894296236),(186,891353100303317835744857882694),(187,1058448728514699406),(188,594280739987681606977085694023),(191,9150666051479267647654),(194,136355549880457),(198,309521584107541989300145496121),(199,1134992874514546720),(201,56630755123222),(202,2535585957496460517387498265133062),(203,17531121683048928624328710),(204,32038452888361113923944458),(206,9150449853955188408377),(208,69521573569587321467371663),(210,128104446296086),(211,133605763801261),(213,72544183266519722807132207),(222,15053106165233813717064),(224,1053939631262097546),(226,1121528812863619241),(229,73450582451812417874075794),(233,1049444828600205472),(235,4243016880121228697647),(236,3288653839),(237,9187320822455069933703),(239,6899915548465622679574),(248,119859249938446),(249,1058448728514576526),(250,9298240006267967332527),(253,126449743486998),(254,1747463180235571217),(255,1842034374364004401),(261,50033617747987),(265,1139547611231649965),(269,8670987648018593194122),(270,1121528812594897041),(273,436899197003243549),(274,6510313489),(275,9187518983037966016681),(276,127006882013353),(277,76171182131347190468534445),(278,9187582064221826457745),(279,9187577558973267247304),(281,50031738667022),(283,119860794843279),(285,757657087291571744494617780242),(286,76171514199764862038917300),(289,1085490668452093985),(291,7084252335878412132379),(297,15033663521),(298,418884798493450254),(300,1035927973074952206),(310,1062978720179241074),(311,4362289169),(316,4612231017210325721143),(317,6494042107106430484535),(324,1058472919313989746),(329,842272098311536794),(330,1747449987975569480),(332,126449676320782),(335,1121529913448865973),(338,100065222246415),(340,824194469091082257),(350,124258908258418),(355,97863179329587),(366,9150639022727563444238),(368,12013895848),(369,842266599142613106),(371,1761394),(372,623994323982949516053553217583),(377,12886179896),(379,186372858675272),(386,75264598474125007254061224),(402,7301964596777753263759890567290920),(412,53198934889708114599313542),(414,8486466123397393989648),(422,563013182521303127),(423,12175328519692197920838),(424,9187577560622870315190),(430,6241755206),(432,1842016232757452818),(433,1094503917571096746),(437,129207784546474),(443,1080969473349263407),(445,6107390002),(462,132506252378321),(472,34759827421229969580310534),(473,4243165518151526072326),(479,102158438020456770957393938),(482,1085496717980573866),(489,112434676557185976996626482),(494,842273747176325270),(495,133605831123122),(507,517963990832963654),(513,824254950485975175),(529,4427619445341766123592),(532,76171182131347190468673708),(561,1837521980522823709),(565,1139544312226996437),(568,76171219020334487509377181),(572,12886179873),(577,1094477526070411414),(578,1135028616763613340),(587,544988887400505424),(612,7583834129),(615,581901642305997168734142685359),(616,73450914551754738288140426),(618,1058448728581857422),(628,1080969473349247018),(642,9150670557827942711496),(661,279807396055062014498382626822),(666,901257829432717505183217172523),(675,53332421091342),(712,9298212975321669402716),(713,37783396502006285545832488),(717,9335137971074227364009),(747,4612213001713177305168),(752,3154329622),(757,213856219643910),(760,220457719136328),(761,222652312666118),(762,224851335921670),(763,224853617901608),(765,1044962122311065775),(766,1121528814205935785),(767,62128917282848),(768,3911169165215450349574),(769,222656742391880),(770,220455571390504),(772,1139547611231617208),(776,138546586214492),(778,16309174453),(781,1058448728514674830),(784,224306009833544),(787,3187027),(798,481941791085092944),(801,1094443435035156509),(802,1062978719844090060),(837,72544035661054033051467790),(838,123158188490785),(847,1080959577744744497),(848,9150639005139001606187),(857,9150675031733708955702),(875,599233709661055685143686545458),(909,14832836817),(911,62125561430033),(913,50031738748950),(915,1094503917638443206),(917,100617260703894),(920,1117024664621293736),(921,9150666051479267770566),(923,50031738748942),(924,508942495779250208),(931,36574175408367542557081632),(933,4464575972337149952047),(934,136355079839911),(936,13423141001),(945,139101174333608),(946,76169447916704787734986908),(947,3099395317540793450536),(948,139103322218696),(949,1040432131049119914),(951,139103053766856),(952,9187573042176412975271),(953,9150593972441799458873),(954,106115422888111),(955,106114953126063),(956,213310893555784),(957,1058448728581857446),(958,1062978718233223343),(959,102816619585650),(968,12081045672),(972,517970588104056854),(977,213858971246598),(980,15772237997),(981,1135039063399211180),(983,9298244509318241452204),(984,76171219020309195453202601),(985,623996742093032377854448730280),(988,98967926169768),(989,6899915548466227757198),(991,138555110105300),(992,563016481593196636),(994,136343804387383),(1001,1139543212648317098),(1004,16980074664),(1005,11745468558),(1007,63225878470682),(1011,132506722107501),(1012,8855301948225745174700),(1014,1049437680969285774),(1015,563012083009585200),(1018,864793395117564060),(1019,136904298930380),(1020,136352328261805),(1021,50031738871830),(1022,9298280542513307254996),(1023,1121515067424448672),(1024,136903694622889),(1027,138554573168849),(1030,106115020226720),(1031,16645005533),(1033,1094477526070509718),(1034,123709286916241),(1035,1094477526070542490),(1039,954875282531164297),(1040,119311374540934),(1041,133605831188693),(1044,136905573990569),(1047,563016481593032760),(1049,3357685765020355543046),(1052,119854485659731),(1054,563012083009732682),(1055,1121528813870252208),(1056,27506272503542194532073478),(1058,981847946524409878),(1060,8523206506205483950226),(1061,9187573055923462873261),(1062,10470162465),(1063,62871522110316105037914252),(1067,623993417178057513059625566343),(1069,66526963638304),(1070,8670987639222433071242),(1073,563003285842886688),(1074,1837521979918917704),(1075,114905475416096),(1076,9187577559523492823249),(1077,1067482319471329453),(1078,76171292834334579537576138),(1079,48384350666807),(1081,837765199746654355),(1086,47832447057946),(1087,134156727894237),(1088,544997684231815238),(1090,116010826260627),(1093,1121523865060974759),(1094,1121523315976634537),(1095,1121529913046130869),(1096,8043744298621432561863),(1097,517972787999858726),(1098,1044962122311319752),(1099,105560699969583),(1100,1121530463808970968),(1102,1121523314097250473),(1103,1080992019110232231),(1105,1121529911972389045),(1107,50583642390587),(1109,9298276039463033012434),(1111,3357699280217485934598),(1112,1842020078497939466),(1115,132503232192657),(1116,75264561580639609889235120),(1117,563003285842821152),(1119,409875398537773085),(1120,98417969029258),(1122,1121528813870252205),(1123,2147696657),(1124,101167352135815),(1129,3210111812980367835146),(1130,68726658129949),(1131,123159664599129),(1132,9003105606939157643476),(1136,8965919329282165530650),(1138,75264635322574957228515506),(1139,11878801440),(1140,1085495067504287776),(1142,116004383023126),(1144,9187573055923462873301),(1147,810745250980831265),(1148,27506272508045244336586758),(1149,3357699280767241740306),(1151,72542670448848202525573264),(1152,56630687957006),(1153,563012083009781840),(1154,1139547611298758872),(1155,9335174027361318961352),(1157,68725584314397),(1162,544999334170198057),(1167,1085497266058682513),(1168,132506990485680),(1169,76171477315286115515269330),(1170,48384350699527),(1171,1094504467595583690),(1173,102158438020457321854566470),(1174,222108463186019),(1175,134702188298408),(1176,13623754766),(1177,127008761258150),(1178,819750801304248454),(1179,3099395317538511511558),(1180,8634112174271494750222),(1183,56630755123282),(1184,563016480049537081),(1186,1094477526137757862),(1187,1085473625417687185),(1188,981886983817396246),(1189,8560329705972183711912),(1190,8929061901822569136274),(1191,132505379938449),(1193,1044962122311344342),(1196,76473745650164369345388712),(1197,1135044011537080521),(1198,3357685765020355616774),(1199,1121529912375042229),(1201,1121523865061089449),(1203,13355319343),(1204,139100301885597),(1205,16979919005),(1207,1121498024323154088),(1208,75264192524140601371189414),(1210,517970588104065111),(1212,62129319895057),(1214,123159866687693),(1216,1121529911972421813),(1219,9187523502581048852648),(1221,1085496716772614289),(1222,1842020078498062350),(1225,16980123816),(1226,1008927827197239452),(1227,47832447057934),(1228,409875398806396960),(1232,517963990832963606),(1234,9335174031760506552529),(1237,6107389994),(1238,59380809293866),(1240,1040432126820360224),(1242,74962367014719950362837190),(1244,1121515066753458342),(1245,12550733981),(1246,224854087524358),(1247,66524815990816),(1248,1747432393037717551),(1249,222657211752454),(1250,123709890822301),(1251,133605831155925),(1252,1040428282691068039),(1253,4685536234693829617914987982299184),(1254,53332421484576),(1255,12953387165),(1259,9187460452737296728210),(1260,8966176092743968186543),(1262,1058470171877130378),(1263,8597119583838905966732),(1268,1040428282691272873),(1270,139104395853997),(1274,8080516178031825715357),(1278,8966135548799832473746),(1281,1040432681274695830),(1282,1085495065290580110),(1283,8523413684433464967302),(1288,68009751991577410062631048),(1289,1135039063265132714),(1290,127008760782983),(1292,8634058074443668545626),(1293,68727262290027),(1294,69823804974938738677637293),(1295,76171182131347190468714668),(1298,1022385842474016859),(1299,3154378774),(1300,463901001410535438),(1302,62128917250080),(1303,48384350765111),(1307,56630687907854),(1308,8855473044873370222606),(1310,102816283992218),(1311,1040455773099180166),(1313,1035945574924869696),(1316,139104597278893),(1318,9335169526511208620205),(1321,16106922065),(1322,544992186270933014),(1323,1085495068646342832),(1327,58829979648070),(1328,58829979648014),(1329,102816418168989),(1334,8929138465216331677835),(1335,101716906614955),(1336,435806883542358030672054009992),(1337,6826106051974229491854),(1338,8670987648018593210506),(1340,8892389095555858817184),(1342,623994626140594960057253593254),(1343,123709286932626),(1348,6494042137350181625991),(1350,1040432681274704047),(1352,8117288054694178029595),(1353,132503232192687),(1355,1121528813870022824),(1356,623997044361407791257462669479),(1358,8633913992795529773222),(1360,1139543212648267957),(1361,1121528814205984944),(1362,76171182126845784897667119),(1365,1094477526070321287),(1368,8043744303020015943879),(1369,72846451650961772264423600),(1373,16443121832),(1374,9298280541963685331113),(1375,136354475982937),(1379,131955691233424),(1387,1044958273215070297),(1390,131947905646624),(1392,57181517570086),(1393,224308023345251),(1394,119860794843274),(1395,8633594197084174213170),(1398,101167351849095),(1399,136901614297260),(1403,9298276032309361516649),(1406,1121523862846480534),(1409,9150639029324163661929),(1411,58830449500202),(1415,16443080872),(1417,544999334170386488),(1418,6899906535768945041562),(1419,1121499123834757255),(1420,1094477526137757831),(1421,6899911046515666509959),(1423,136903225057464),(1432,9298280542513306992820),(1433,2535600817008984088945030200721448),(1434,517946396499173398),(1436,1085495066498597032),(1438,1121496924475957398),(1439,50031738748945),(1440,517964540790104090),(1443,96218407903247),(1448,14362787863),(1449,9187582063123052830896),(1451,8633895931661399801870),(1454,47832514355238),(1456,3221610534),(1457,517963990765748250),(1460,1099011913835569335),(1462,1824026575072108616),(1463,136905573990581),(1464,98967926202513),(1465,1837537373954220104),(1466,6863017558368784269427),(1471,1040455773099180175),(1473,824255500577259655),(1479,8966135553199758000274),(1480,139104932790453),(1481,91812912316438),(1485,213858702778378),(1487,936843840987472008),(1488,1843286),(1489,15032918049),(1490,58827831918639),(1494,224854087524367),(1496,1761376),(1502,12282405030),(1504,50031738871840),(1505,9335137998013805789356),(1508,9335174016363987919017),(1510,9150404801458388541468),(1513,96768164479022),(1516,9187573052623585460403),(1517,136905372786861),(1519,11677204502),(1523,136352328237113),(1524,2147663889),(1527,1121528812326428817),(1528,1058442131310518414),(1529,842269349196734606),(1530,119860459298963),(1536,3579082731498989117472),(1539,9150404794861318774800),(1550,1121528813870317752),(1551,981902378725490711),(1554,9335169526511208628397),(1558,9335174024610325127337),(1560,1008911880117420065),(1561,127008761127081),(1566,1062978719843827886),(1567,1062978719844090065),(1568,1121528813870252141),(1570,990912328102002771),(1573,8043645193034236928064),(1574,4243165518152600313889),(1580,16309305525),(1581,1121496924341788841),(1583,1053969871388852390),(1586,53330273607702),(1592,1099011915513651410),(1594,9335137998015349399721),(1596,114905475383328),(1597,9335137998015013798062),(1598,1080990361923018823),(1599,1044962122311319761),(1603,1094503917571096749),(1608,1121502421430018193),(1609,15033565217),(1610,3154378778),(1614,869295894494945425),(1615,1135026962529263648),(1616,1135026965348057115),(1617,8633859946850014077069),(1618,1058470170803527819),(1620,74962256293718162515812518),(1636,5369282607),(1638,8486484144393913065499),(1641,11207565354),(1643,117661905379462),(1649,11476099098),(1651,981886983818305558),(1652,10402054158),(1660,9150566911255912357917),(1663,3154460710),(1666,133605495578802),(1667,131947905613856),(1670,9596829718),(1671,508960090313981981),(1672,12415672352),(1676,1843290),(1677,75264155684704996470218931),(1678,517972787127312410),(1679,1134960438518939680),(1681,1139543212648317101),(1687,133605830647955),(1691,9150449852305317871766),(1694,616566985868164852638690050230),(1699,981863887563653142),(1700,50583642456123),(1701,1085494517749383337),(1702,8966176093294126874833),(1705,15033958433),(1712,1121528811319795872),(1720,1121528812863414441),(1721,9664208929),(1722,1425423),(1724,1121502421832769696),(1725,563012083009732699),(1728,1085463728604979342),(1729,8265123182521163710486),(1730,1008911876090167328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1240a687ff05bd 0x1294254801900b2 0x19cc03d8a608093 0x30fc50e86790cd2) (w 0x14e2448389090e 0x53402987a9097d 0xa8c1d3836f06ce 0x16c40c5839d045e)) (q (w 0x644ad84a50ffa 0x22e405a40538092 0x2264434855f00b3 0x2b1c02484a50b9a) (w 0x35d2044c14700a6 0xe240d08939140a 0x12f40a38489090e 0x14ec61f40b58092))) (q (q (w 0x12424384bd016a 0x6404485c7047a 0x6416f8053158e 0x145c67482ba80a7) (w 0x245368ca48113 0x22469e8317004e 0x12245a8808504a2 0x2a4423c40278bfa)) (q (w 0x1c035811d023e 0x20c334807b004e 0xbf45638a7d157a 0x258c3fe83e916a2) (w 0x5f40c181891052 0x128424481470316 0x1244ad84a9094a 0xbca013c0530032)))) (q (q (q (w 0x9c0a6806b8592 0xba013c28500a6 0x213451386691a1a 0x24c5a884a905a6) (w 0x1ffc0a68489004e 0x9e25484a5004e 0xbe572823700b9 0x121c0468751009d)) (q (w 0x339c244809316a2 0xafc10c82d3039e 0x24c3ff8b51029a 0x121c25284a90912) (w 0x9c00c804912b6 0x19a426d81aa809f 0x12240d0876b18fe 0xe8c0a382a30712))) (q (q (w 0x2532029c1c30392 0x143a8801500d6 0x7240298339011a 0xa8c14284a9039e) (w 0x1244ad84bf028e 0x13e02780270032 0x12a40e4802f0f51 0xbe013804f090e)) (q (w 0xc0418c89c902a1 0x13e24484bd09ae 0x24e4037807b17a5 0x60c0278429111a) (w 0xbc0a6818b02fa 0x256c01383a30732 0x6424484870092 0x1baa013c4a50712))))) (q (q (q (q (w 0xbe3848715069a 0x162013c263004d 0x17441ce85ad0b3e 0x157c27c855b183a) (w 0x12601384a50ba6 0xd0c03482670055 0x1224243838303ba 0x30fa027c07b0032)) (q (w 0x1b542a982e90a4e 0x58c2658669009e 0xc40a78181113e 0x2c7c2e883890032) (w 0x129401385d309b6 0x287a027c4870092 0x15c436984af0456 0x1b6c36683b5069a))) (q (q (w 0x9c2e885890032 0x121c33e8049094a 0x11e2029c4890ce2 0x79c08e81811376) (w 0x7bc2448b510282 0x1760c08b0e80b3 0x7ac0378b7f1271 0x172035c489090e)) (q (w 0x30fc03580590336 0x7bc0fc85270cd2 0x17441c485590aa6 0x129401385d309b6) (w 0x19ec2438053009e 0x20e42b8404f8092 0x1224338804f095e 0x129401385d10b12)))) (q (q (q (w 0x1562027c4870cfa 0x136c334867b112e 0x10411a819880a7 0x3b415982b116c6) (w 0x19b434086731206 0x6fc02981d50cfa 0x156433782030aa6 0x129401385d309b6)) (q (w 0x19c400c867b0712 0x121c0248489009e 0xbd43ff8aba8083 0x9c2e884a90082) (w 0x1ffc3c84041894a 0x1042d084a905ea 0x13e25280270ba2 0x132c068881502d9))) (q (q (w 0x70c02981e703d2 0x140c0a681c90592 0x12841c48019090e 0x12458f85d30952) (w 0x9c2e8859f0b42 0x104027800d094a 0xe14664815e80a7 0x136c1c4848902f2)) (q (w 0x174c02984f3009e 0x19c402484a5004e 0x8b402040498912 0x12425280270ba2) (w 0x3b40ec811e804f 0x301c3288b5d05d6 0x122433880c90252 0x12600c82de8083)))))) (q (q (q (q (q (w 0x1b0c0598b3f0cbd 0x1c8c328404f8dd6 0x9fc05f8be90cae 0x2a2029c4870482) (w 0x13c33780530992 0x35343694053890e 0x1b6c32980b900fa 0x12a42528019090e)) (q (w 0x35cc02cc4890ce2 0x13c131805301f2 0x1240a4839d0e62 0x1b32024c027090e) (w 0x1baa029c48700b2 0x16636686570992 0x328425c87ef0d81 0x1cc463873700fa))) (q (q (w 0x13c0948671040a 0x6424480590712 0x14c36a405d890e 0x12e4083865a80a7) (w 0x197c33280b90cba 0x164029805d0cc6 0xe7446c8731095e 0x1240a581470b66)) (q (w 0x19c401384a9094a 0x12624380190912 0x2d0411a845b0265 0x19442c580ed0aea) (w 0x198c329865f0cca 0x272c3634053876a 0x81403e873705e2 0x122433880270712)))) (q (q (q (w 0x13c0948073090e 0x19c4243805900a6 0x19bc00c80270912 0x126024839d0cfa) (w 0xb3c5a8884d1291 0x12424484870126 0x14e26b8676809f 0x9c153818b02fa)) (q (w 0xff418083090126 0x1224024804f0ce2 0x25e425c803280b3 0x1abc32782a516ae) (w 0x8ca02ec0c9183e 0x9c435386a3054a 0x1641d685850462 0x24c338838900ba))) (q (q (w 0x1243df88d9073a 0x12242438019004e 0xc0462f4059850a 0x23fc0c38cc90a42) (w 0x7244e78669035e 0x16417a87650eee 0x2ec0038ae5009e 0x1224243838911b2)) (q (w 0x1243df839d100e 0x13e00c84a9004e 0x83411489670cd1 0x50c426815680b3) (w 0x72402c814d059e 0x19c4254838905ea 0x12240248093090e 0x211202cc04f097a))))) (q (q (q (q (w 0x5f45a884d70602 0x122404984870316 0x1a9c11986a280bb 0x34a035c27301fa) (w 0xc041fe8385076a 0x19c4035814f09ae 0x15c203ec4870912 0x307c35a83b50d66)) (q (w 0x534398807d0192 0x164142826300ba 0xe2425784bf097a 0x13c33e839d0ce2) (w 0x12240248093090e 0x2d5a02cc019004e 0x1760648c1f054a 0x53c0bf80fb1271))) (q (q (w 0x174142826300d6 0xe744038059187e 0x1240498019004e 0x121c24483890ce2) (w 0x2bdc1a68b0280d7 0x156426d8c7f008a 0xbc03582f503de 0x19c41c48059187e)) (q (w 0x201c0138489090e 0x642548049073a 0x29ca024c04f0cfa 0x7f2027c2f5101a) (w 0x1bbc6a380c70f46 0x19bc33888c701da 0x31c47c40598126 0x47c10583850706)))) (q (q (q (w 0x1cc02c80f901da 0xf3432480930ce2 0x12241c480270092 0x4408e4059890e) (w 0x1cc09483850706 0x16435d86510d6e 0x122433883890126 0x4602483cd090e)) (q (w 0x166076820b1065 0x1a8c064895d023d 0xc0c1858d1900b2 0x19c403983850706) (w 0x1241e683890912 0x1f6c02740598022 0x1bc3348653042a 0x266408f87fb0082))) (q (q (w 0x194432780ed0192 0x2b1c00880590cae 0x122424386710092 0x1eba008c0270952) (w 0xafc53c821503a6 0x3f40ec82ea8083 0x193c2448671051a 0xd3405c867c8093)) (q (w 0x122433884a9094a 0x19743ba84d4809f 0x194c020865f009e 0x1bc03d86690092) (w 0x9c33180110952 0x121c32b80190cca 0x20cc20b83f88083 0xc0c185843d01ce))))))) (q (q (q (q (q (q (w 0xe141c18049823e 0x9c33183890082 0x193c06484870cae 0xe0a020c4890ce2) (w 0xe741e6838511f2 0x13e1c480c3018e 0x39c41983cd0739 0x13c1858303023e)) (q (w 0xff41c486710706 0x13c08f8383087a 0x1224338804100e6 0x321c0b7404f8712) (w 0x1a4a02cc019090e 0x644274871f0582 0x1eac3be85210cd2 0x10400880190f52))) (q (q (w 0x13c1a1811d0246 0x1cc1c1804100e6 0x19f2035c3890082 0xfd41a1819500b2) (w 0xe141c183010606 0x32406380330d6a 0x2404027806b0186 0x19c4013804100e6)) (q (w 0xce00c83890912 0xe141c1805d0091 0xe24243803305ba 0x1cc01384890ce2) (w 0x472019cd190082 0x1cc019813f1ae6 0x135c26784be8083 0x122440981270bf6)))) (q (q (q (w 0xcc0b18011004e 0x4405f80408023 0x19c403983890532 0x4fc6b982a90cd2) (w 0x4632484890066 0x18bc2f989c30415 0x5040c889ad096e 0x287a019c07700f2)) (q (w 0x24e41a18c3f10d6 0x6424484870706 0x10600883a30712 0x287c380863d0e11) (w 0xcc0f782090aae 0x1ec3348389090e 0x6400883a30082 0x1c1c05c87008067))) (q (q (w 0x12941c480190c7a 0x12600883a30952 0xca027cb030e11 0x13c019cc3f0a4e) (w 0x121c26d8c7f0092 0x441d180270912 0x121c01940598ad6 0x76426340338ad6)) (q (w 0x1c2437f85590612 0x121c02480331272 0x441d183890912 0x32a40a8403380b2) (w 0x141c39981810602 0xe24244803318fe 0x441d1839f004e 0x51c50f86e88067))))) (q (q (q (q (w 0xe2426d85071206 0x64378839f004e 0x121c00883a30dd6 0x30fc293855280b3) (w 0x1b9c26e89030dd2 0x1bc4375805918fe 0x122424380330dde 0xe8c01383890032)) (q (w 0x50449840338022 0x51c0e381cd0056 0x121c61f8a1f0296 0x441d183890032) (w 0x2940c889aa80bb 0x19a45b88bf303d2 0x1040d0804500f6 0x52c0a3873118fe))) (q (q (w 0x17401780270912 0x441d180330cfa 0x1bfa035c4870032 0x32a039c04f15c2) (w 0x7642ac407d8692 0x11403e804f00e6 0x9c1c484890082 0xe8c33e805d005e)) (q (w 0x11624380190022 0x11c5388ca91945 0xc6400f8187011a 0x1ccc28381850e9a) (w 0x12240c8804518fe 0xe7c1d180270952 0xe12023c05d0022 0x141c18081870282)))) (q (q (q (w 0xe242448c7f0e66 0x441d1839f004e 0x15642858b02809f 0x1140a081ef0aae) (w 0x1ac023804f0082 0xcc33e805d005e 0x9c1c48019090e 0x122433880110746)) (q (w 0xed42c58570805f 0x1c14383867d0067 0x83c3988c7f0092 0x1ec0c886690282) (w 0x122431e8a61160e 0x441d180270712 0x19e400c8ba1005e 0x31fc09e404180ba))) (q (q (w 0x121c02086eb00b2 0x441d180270912 0x1b72017cba1005e 0xd7c2ec4041827a) (w 0x17d4312834f06ba 0xe041c2803b00f2 0x95c59985da8077 0xee401d83ef105e)) (q (w 0x162c2b88573122a 0x1bac02084b90cfa 0x12bc36e86ef0de2 0xe8c0178815079a) (w 0x12241c480270022 0xee28484870032 0x10622e852f0bb1 0x22bc42080770705)))))) (q (q (q (q (q (w 0x1112022c30b0606 0x82a023c0eb0696 0x14bc2ef404981ce 0x1dc2fa862108ba) (w 0x1c0402488330706 0x12bc019867d0972 0x13e18583030612 0x20cc2fa81bd087d)) (q (w 0x19f41da8049008e 0xc2c02787050972 0x1b1a027c3090606 0x1afa02cc0271356) (w 0x12e44d586c31102 0x12bc02c80330cfa 0x1eac29081910efa 0x1bc664866917e2))) (q (q (w 0x13c1c08343070a 0xbc40a83cd0076 0xe2401380110746 0x23ec1c1403b8032) (w 0x6401d8680809f 0x19e201dc4890ce2 0x12fc25484a50172 0x286a02cc02f0076)) (q (w 0x6e41a387670b2a 0x1394271850d0a1e 0x1ba448185290fde 0xf3425780590dde) (w 0x9c008802f102a 0x9e01d84870712 0xe0c024852d126d 0xd24181830b0a1a)))) (q (q (q (w 0x9c375870914be 0x20541e684af1742 0xe2400883a3005e 0x14aa013c03b090e) (w 0x2984024850d00ee 0x17c52f83030616 0x1b8c37887150e1e 0xf34257803b004e)) (q (w 0x441d1802f102a 0x121c00c84890712 0x248c2d38c708023 0xbe25c807e804f) (w 0x19f201dc2410cf9 0x168433e4059848a 0x17e2c0867c80bb 0x19f2035c5850cf9))) (q (q (w 0x15ac25f40738972 0x20e2bd867c80fb 0x19f2042c59d0cf9 0xf1c33e40898782) (w 0x2ce2cf867c8153 0x19f205ac24d0cf9 0x1dc433e40b98496 0x32e2b584bc8177)) (q (w 0x19f2068c56b0ff9 0x204c33e40d39156 0x3c6451867c81ab 0x19f207cc9230cf9) (w 0x1c9c33e40fb91e2 0x41e411867c81fb 0x19f2084c3df0cf9 0x249c33e410f88d6))))) (q (q (q (q (w 0x49e46c867c8247 0x19f2094c95f0cf9 0x271c33e4133936a 0x4f62b5894c8273) (w 0x19f20a0c3510cf9 0x15ac54c415190da 0x35e06b867c82af 0x19f20afcb190cf9)) (q (w 0x2da433e416b928a 0x5e64c0867c82db 0x19f20bfc9fd0cf9 0x182433e418591c2) (w 0x656447867c8317 0x19f20cccb8f0cf9 0x31c433e419f86c6 0x6ae697867c8343))) (q (q (w 0x19f20d6c6430cf9 0x205c33e41af97b2 0x6f662c867c8373 0x19f20dfc9d90cf9) (w 0x185433e41cd853e 0x7662b586d683a7 0x2cc20eec87f0cf9 0x212c33e41e58ad6)) (q (w 0x7a6241867c83cf 0x19f20fbcaab0cf9 0x134433e41fd8426 0x1fe03f867c8403) (w 0x1a2089c1130cf9 0x72c33e40698ad6 0x316062867c8397 0x19f2051c0a30cf9)))) (q (q (q (w 0x341433e40ab8156 0x23e047867c8407 0x19f2102c3050cf9 0x5bc33e40ff81fe) (w 0x4ee09d867c82df 0x19f2006c00d0cf9 0x9c33e41a7834e 0xbe017867c804f)) (q (w 0x524132892f04f9 0x35cc17842078296 0x84e67c86fa8417 0x256210ac1470f61) (w 0x1e408f42198292 0x2be0578a7e823f 0x252a115c23100d5 0x1f1417641f583ea))) (q (q (w 0xe744a78c310cde 0xb5416d810f13da 0x26942b4410f8a8a 0x724483822d89ee) (w 0x43c0fe808508da 0x8b43b7410f8a8a 0x8b62f281c90a8a 0x224c176826b0ae5)) (q (w 0x1afc35b86c1014a 0x15d406c8c44845f 0x8ba119c2390fbe 0x8741b382331862) (w 0xb542c482db13da 0x121c27b890709b6 0x2f6c0e180cb0fa6 0x16a408782cb0a8a)))))))) (q (q (q (q (q (q (q (w 0x7242b1822d1492 0x6435e422d8a8a 0x1a140ce82ed0262 0x1d2c37f41318d6e) (w 0xabc5d286a10da6 0x31ec33481310472 0xb5413480cb149a 0x43c11682db0596)) (q (w 0xa340eb82ea845f 0x8e415786690d42 0x43c0e4827a83af 0x8b416581d70f8a) (w 0x6434641d7821e 0x1a1c06f87de8467 0x43c16d82d503ae 0xb2c16a82690262))) (q (q (w 0x20206fc22d05b6 0x37c11785450386 0x32451340818392 0x8cc33880810cd2) (w 0x20616a82db0916 0x1a3206fc2d51aa5 0x43e16a801905b6 0xf4a098c3b50ae9)) (q (w 0x17dc31f8637064a 0x75e143828b0c0a 0x6dc2ea854f05da 0xb2c052422d821e) (w 0x32c69185b5045a 0x29416586b6814b 0xbb435b40a585aa 0x8b6165819d833a)))) (q (q (q (w 0x9a411680a50ced 0x1f7a052c2d5021e 0x28640eb422f999a 0xa3407181910fa6) (w 0x153c17687df055e 0x32c08781b70baa 0xb6c052822f0472 0x38e16a866f0102)) (q (w 0xa340eb84b10d21 0x1a1c0e182ed0fa6 0x32c052822f01c6 0x43c0db85d50a9e) (w 0x29604082d505b6 0xbbc5e681ef1545 0x1da46c240e385da 0x6dc3b48772836f))) (q (q (w 0x6de13484510936 0x16fc14682470d99 0x19fc0db8a490b12 0x158c490838909b6) (w 0x2f6c0e489ed0fbe 0x29416d810f0a8a 0xb2c0ce82d50102 0x43c13480a517b6)) (q (w 0xa342df40a585aa 0x11444338564833b 0x38a0ebc54503fa 0x126c625819d0426) (w 0xb6c087808104d2 0xe242b184db05aa 0x38e2a28c250aca 0x38c37d819d0d9d))))) (q (q (q (q (w 0xb542a2856309b6 0x1ea45fa824e81c7 0x28c23f84bb0406 0x2144f6871b06da) (w 0x9a40718aa303fa 0xb6c04085450296 0x28e0e482ad014a 0xb5408782690459)) (q (w 0x75c35e40e38146 0x28c07182cb0392 0x6da051c0a5021e 0x26540e485650712) (w 0x15142f482db0102 0x43c16a80a30b12 0x3614142818a8103 0x15142f489ed0e36))) (q (q (w 0x16240e4808103ae 0x29416a810f0146 0x6412940818032 0x11dc16b8d528147) (w 0x162411540a38146 0xca418384c2814b 0x27a40d4807c81c7 0x307203ec1831866)) (q (w 0xe2452988c512de 0x13c4068410f8826 0x99c3b240d185f6 0x2460e780908317) (w 0x65e28681bb032d 0x1eca096c12d0cdd 0x13c1c2419d842a 0xa5c58d8030809f)))) (q (q (q (w 0x104c06e41a98296 0xbc45a3811c836f 0x6a60d481da8377 0x98449781a7049d) (w 0xd5409d885c839f 0x49c17d82fd0266 0x1cc1738199039e 0x5940b380fd0302)) (q (w 0x4ce00180050512 0x50424481cf0331 0x3f40c080730266 0x4ce1448167000a) (w 0x5fc0cc81af01fd 0x2acc0b740ff80e6 0x78402c802f0212 0x1c10089dd029a))) (q (q (w 0x4400c81bf01fe 0x6040398a0705ce 0xbe099828901fa 0x21744ee85191879) (w 0x284a02cc2e70156 0xac0a68055078a 0x6402c80070396 0x3f40c0807305ce)) (q (w 0xbe144802f02c6 0x24bc028853f01f1 0x24cc136815d04ee 0x146039836b05fe) (w 0x3e4446820503e9 0xf24028817f0032 0xd5409380070332 0xbfc19683310622)))))) (q (q (q (q (q (w 0x1cc1b580c5033e 0x23c5094051805e 0x1441b580c501f6 0x141c06b405980e6) (w 0x2242047c54d028e 0xbc1b5819f0112 0x226039805105f6 0xf1442b82e70631)) (q (w 0xbec017836b04da 0x224013807300a2 0xb9c047402780b2 0xbec1b5826d004e) (w 0x6402c807300a2 0x1462008ab0804f 0x16613381c305bd 0x3e424485c501ad))) (q (q (w 0xbc039805100be 0xa0412740518032 0x1401280230b8e 0xc6406b81a7057a) (w 0x12240a681271562 0xbc039807f111a 0x2a4004402380a2 0x8c07c8ab1062a)) (q (w 0xbc039864505f2 0x9c09180550032 0x2417e86448013 0x7ac42e400980e6) (w 0x2854012855d0276 0xb9c18c80d70006 0xbf40a882fb005e 0x9c00485190032)))) (q (q (q (w 0xb9c558402580e6 0x64017802301f2 0x2ac4394023804a 0x784497894b0332) (w 0x54452b812702f6 0xbe449983310622 0x146400c802f00e6 0x940138009038e)) (q (w 0x2ac49a40098046 0x2232011c1b50362 0x9650381691042 0x9404980ab00b1) (w 0xf2413080d31092 0x49c00180070332 0x2ac0b181b4800f 0x9e4e2800c804b))) (q (q (w 0x6641e482b502fd 0x960048007004a 0x6ac0de80b50525 0xbc3ed81b2805f) (w 0x14011815903c6 0x1e0048007004a 0x2e417f84f1130d 0x1efc2e388948047)) (q (w 0xb9c00684850316 0x960ee84a3090e 0xb8c22885dd0b21 0x2bc0028a3f000e) (w 0x162417381070792 0x1e243800903ba 0x9416984750045 0xaf4130814d016a))))) (q (q (q (q (w 0x1c069888d03ba 0x532011c49f020e 0x9840bf8025834e 0x127c44681dd057a) (w 0x8c083800701a6 0x24c68d80268047 0x1c15e80d30046 0x46a003c107093e)) (q (w 0x1232011c07701d6 0x35cc176402785ce 0x60c0c4808d027e 0x7dc0af814d050a) (w 0x40c16282c901de 0x3474339402f8202 0x2a22028c6710cf2 0x9bc32d40558412))) (q (q (w 0x12646c186bc80b3 0x2d7401b809e80bf 0x1fe43e899704ea 0x135c51c83930679) (w 0xc2c1818833009e 0xfec1db83af0602 0x19a45a8807b07f2 0x35e4209817b030e)) (q (w 0x35843ff82f5043e 0x48433980930542 0x14a027c2e70ce2 0x19ac4378a290602) (w 0x104c03d82df0062 0x5ec0c18801030e 0x19c40a3814903de 0x7e412c40538032)))) (q (q (q (w 0x208433d803109ae 0xa40c4856705be 0x19404b89df0ea2 0x51c0a4842f0fee) (w 0xa633780110032 0x25c00f805b010d 0x207c27e8341012a 0x12b40598475138a)) (q (w 0xb9c03d80291052 0x2dc029800d0022 0x13c09082e70cd2 0x7ea014c04f1aa6) (w 0x208444e8c5b16a2 0x104c05b820f015a 0xa402782e70ce2 0x207c08680968053))) (q (q (w 0x12b440080b708ea 0x2cc0908011001a 0x222c0f540539052 0xa40298d5280b7) (w 0xa045a84029809e 0x174c0d2804f817e 0x14e17381470176 0xc2439c81bb0d39)) (q (w 0xeb41fe8a4318fa 0x19ac1388231057a 0xa1414e817d16a2 0x112032c2e70976) (w 0x1c04383837d0082 0x64c08e83f907f6 0x2d4405582de8083 0x640a3814905ce))))))) (q (q (q (q (q (q (w 0x49c2c48041008b 0x19402984130272 0xa433984bb0ce2 0x19ea020c2e70032) (w 0x19e41a48681107a 0x5744b884d680cb 0x192043c4f3053a 0x2af40298953095e)) (q (w 0x14e17384f30032 0x289c0ef8a9d0cd1 0x21c5a8805302fa 0x19cc0a381490082) (w 0x6455e82e70052 0x129c0d285d280a7 0x24c15082f516a2 0x14e173802900a6))) (q (q (w 0x35e40c98aa50cd1 0x640208671043e 0x104c173817b009e 0x60c0c385d3094e) (w 0x21bc335404180a6 0x21c26b86710602 0x104c0bd82e70082 0x14c0c181870ba6)) (q (w 0x1046b0806c8083 0x60c0c385d3094e 0x106014805303de 0x19c41fd82ef1485) (w 0x61c02785d30826 0xa40f7817b0306 0x14e020800905ce 0x7c0f580950259)))) (q (q (q (w 0x5f40c48341063a 0x271427e85d3050a 0x7e00881c5095a 0x64c03781770d7d) (w 0x289c334811d0e46 0x11200fc01f0826 0x13c0c085cf0106 0x2fc5a88b3d053a)) (q (w 0x24029800d003e 0xb9c33980290082 0xa7405d804e803f 0x1160a382e716a2) (w 0x1c8c5f481df0ca1 0x1140d285d302fa 0x52400f84a7026a 0x19c43398029001a))) (q (q (w 0x2ec3bd401f85ce 0x35e409b84a705ca 0x640a38149041a 0x24c5a88bdf0542) (w 0xa41738041003e 0x2a82014c027003f 0x159c33d40418162 0x8c5cd8294808b)) (q (w 0x258c0c0803080a7 0x1040304065853a 0xfec1be849c8083 0xc241ae849a80c3) (w 0x182c01c81530716 0x1e403085f30bea 0x289c08c811d01d2 0xd2429a8b0680c3))))) (q (q (q (q (w 0xbe01781b880db 0x20e2e080a504e1 0xfea044c12b17d1 0xd46a9408d86fa) (w 0xd240cb8b06811f 0x1bc05b81f0812f 0x27c09a8b9e813f 0x3400984870022)) (q (w 0x1400d801d027a 0xa0c12e82df0126 0x24c00e801b15da 0xdec33640138032) (w 0x19a2052c673013f 0xbac0f781f91706 0xa14049867b0cde 0xdec33940a98026))) (q (q (w 0x8c424380a4815b 0xdea052c0a91192 0x2be14180a98462 0x338c0f640b182ce) (w 0x2c405f85e10cd2 0x19b407681670026 0x2b8402c40b19a32 0x1662b3809509b6)) (q (w 0x16404ac1ef16c1 0x754008814f002e 0x2fc05740598242 0x3b464a80590ff6) (w 0x19c400980a50ce6 0x19bc24380b10912 0xbbc05340598126 0x7ac6c081ef016e)))) (q (q (q (w 0x24c02c866902c2 0x19b40528013090e 0x15dc1a686008027 0x1661da8049008e) (w 0x12cc2b8823b0aed 0x17d42f986310c26 0xed41a68049008e 0xab40058269008f)) (q (w 0x6434084c10026 0x121c33984890ce2 0x7dc5de87ba8017 0x2c009816702d6) (w 0x20fc34f820a814b 0x6c40e080f50ff2 0xbc00a8285014a 0x5ac0fb800d0012))) (q (q (w 0x59c09f800b01aa 0x4424380030126 0x1e64339400b8026 0x2ac052c6770ce2) (w 0x2fc05240a78976 0xbec53f806a814b 0x60c3dc8505040e 0x2be00880930fd2)) (q (w 0x284403d80b70239 0x68c28b81a9015e 0x1dfc055800d005e 0x6c05380a502d6) (w 0x24c05f80150042 0x12240088487000a 0x1600581d50026 0xbc0a7819119fd)))))) (q (q (q (q (q (w 0x4c04980d5001a 0x23041414015800a 0x334c00281d50006 0xc4ee80218322) (w 0x2c24380150196 0xbc40888050805f 0xa140ce81d900d2 0x1cac05382810462)) (q (w 0xbc1ee805702b6 0x1400980190126 0x121c00a800b0912 0x140498d37005f) (w 0x1a6008809080af 0x159c26d88930cf1 0x2545b0806906ee 0x15c0a78017003a))) (q (q (w 0x75400880930cee 0x86c017800b002a 0x4c2438003005e 0xbe00580150196) (w 0xbcc58a80d900a1 0x1414082850126 0x6a410d8b170912 0x2c00a80cb005e)) (q (w 0x8400184870026 0x131c1848670800b 0x1a41bb856709b6 0x5c00e809516c2) (w 0x6a433b8005029e 0x4404981d5005e 0x1600580130912 0x8c41c980f70ce1)))) (q (q (q (w 0x1bc141868b1272 0x19ec0f6840300aa 0x19a40b0812f0336 0x4c25d80ab000a) (w 0x56243800b0912 0x2fc141823115cd 0x1b7a00bc1610f32 0x10c00b86e30216)) (q (w 0x19dc00286690cf6 0x2c24484bb0156 0x540d48019090e 0x2ef40a640178026) (w 0x760b081eb0422 0xa0c0ce823f1525 0x5c00e801b15da 0x4c00c80150352))) (q (q (w 0x1433481610016 0x186c06581f6802b 0x19a40b0801514ea 0x121c009800b000a) (w 0x26417740038006 0x2e1c5849a800b 0x13ac0f2840715f9 0x9740824013983a)) (q (w 0x2dd420389b8802b 0x1c8c03c8000802f 0x89a00dc023023a 0xeca00ecc2d053a) (w 0x5a010c11b00f2 0x9c0b18a030062 0x9a00bc4890916 0x2b74244848b0026))))) (q (q (q (q (w 0x122c33985d508ae 0x151c4b586668027 0x7403d848b0ce6 0x5c33480130d02) (w 0xa7414b8a968027 0xa5c4b440178026 0x199a00ec013053a 0x5c33d801d1a1e)) (q (w 0x19ea00bc48b0ce6 0x5c340814517b6 0x4c14b829d029a 0x218a009c48b0ce6) (w 0x24c3378457036e 0x1e41868386802f 0x1b404e86390bd6 0x10433c83490962))) (q (q (w 0x1a0433980230cf6 0xbe0328bc8803b 0x88c209866712d2 0x153c1c78a2d0432) (w 0x273400b8681003a 0x24c339866f0cee 0x122c01380130196 0x218c00e40138912)) (q (w 0x19dc0658673145a 0xe2448f8504802f 0x1f0445d8c9f0a4e 0x19ec00e85d508ae) (w 0x32c339867f139a 0xa4458940418cee 0xe3c3a381ff0b1a 0x5c20f86210082)))) (q (q (q (w 0x19cc42d89cd0cee 0x1f42cd40418cfe 0xb6c16c814d0136 0x22ec11186810cce) (w 0x19bc02089b10cf6 0x9c00986730126 0xaaa021c4890916 0x2a346a5804d002a)) (q (w 0xe241c88649042e 0x58c4d8867b0086 0x122c24480270082 0x4e00980930cde) (w 0x49200ac2550935 0x15940e8814d0302 0xb1400a83890ace 0x2fc333866d0cf6))) (q (q (w 0x32545e081ef03f2 0x1ec1778a27005a 0x19cc33780130cd2 0x1762009c48b0126) (w 0x7421184910b1e 0x32c33b80170a4e 0x19cc4e6883f0aca 0xe3c33d838d0712)) (q (w 0x19bc06688e70cfe 0x38433686670582 0x56339866b01da 0x5408c80530041) (w 0x56339866b071a 0x5345b887ed00b5 0x216c33f82db1722 0x19a403786490ef2))))))))) (q (q (q (q (q (q (q (w 0x325408d88c71736 0xf5401189cd0232 0x5e22c86670826 0x3c19185eb0529) (w 0x39c21d83810706 0x126c24e8681002e 0x19cc01180151176 0x9c1f680130cd6)) (q (w 0x122433a84890916 0x19b413c86808027 0x94c01382c105ae 0x24c335848b0ce6) (w 0x12246a980350cfe 0x1aa009c0131762 0x7b200ac26504ba 0x177a00bc1eb14de))) (q (q (w 0x762c98553092a 0x741ca85d7092d 0x106c2e1828f0b7a 0xfec190849c803b) (w 0x862328b730072 0x9e01e803f0a25 0x199a016c54f0181 0xfcc1b0403985b6)) (q (w 0x45c08c403d8186 0xe4231803d131a 0x106401680df0936 0x4c33886750d02) (w 0x1fd45a98070805b 0x151433582db0596 0xb433d82d50102 0x4c3408abf0b56)))) (q (q (q (w 0x1846488d52805b 0xee463282750cce 0x8e40b886750aea 0x1d452940398cda) (w 0x289c24d86690712 0xe41618d53157e 0x19c433a80890c92 0x4c55f802f0cd6)) (q (w 0x5f400b40398826 0x694334806f15ae 0x5e0098a27023a 0xbc5a880390926) (w 0x2142d5802d029a 0x1a0455f84130b12 0x19c2016c6750026 0x19b2017c013017a))) (q (q (w 0x20a4340802f0fb2 0x19cc2098abf005a 0x13dc56e402f8026 0x1734051802f0ede) (w 0x1a04016890508a2 0x104c0098abf0cea 0x24142288c00805f 0x104c33a8681005a)) (q (w 0x4c338866d157e 0x20a44c98d528073 0x10401c86728083 0xb420988290fb2) (w 0xe60098abf0d02 0x13c40a687a90975 0x111c224876f002a 0x241401781dd0072))))) (q (q (q (q (w 0xb42e685d11052 0x4c55f84130d02 0xb6009848c802b 0x2dcc0748bad1161) (w 0x24c33780dd019e 0x182017c0130ce2 0x2cd413a80e502e6 0x19ac5a8823910fa)) (q (w 0xbe0098671005e 0xa5c01cc2670ba1 0xa740ab80308083 0xc600980871ae2) (w 0x19e431a830902e9 0x43c4c586030cee 0x19241c48a530716 0x235c112849b0bfe))) (q (q (w 0x1754018814d082a 0x54017866d0082 0x2afc33a86710832 0x19a2021c4130026) (w 0xf44fa8a270336 0x11a45b984910cce 0x104018814d0086 0xb4017866d0baa)) (q (w 0x2afc3388419002a 0xc600986750826 0x199c0c780db10c9 0xb1400b814c8087) (w 0x1e433487db0086 0x21f44cb8a2700de 0x19b4018866b16a2 0x105455f8413005e)))) (q (q (q (w 0x4c33886750832 0x19d2017c0150baa 0x2afc0178031811e 0x189c1df402f8026) (w 0x12443bc88d3007a 0x39406e846516e6 0x24c33780cf01d2 0x19d420c84150826)) (q (w 0xc421b80150ce2 0x4c55f802f005a 0x2c310403d8cda 0x47403c89bd16e6) (w 0x19b401e8b510232 0x19c433a8419082a 0x4c55f8031002a 0x3cc00286668017))) (q (q (w 0x163bf8a3d01b2 0x19bc00280650299 0x19d420980930252 0x2afc0168031002a) (w 0x16005802f0026 0x2b7201ec05d16dd 0x19d40448649043a 0x145a88abf0062)) (q (w 0xa8c2e880b30026 0x534164866708d2 0x2c0028413007a 0x540098abf005e) (w 0xf40a682bf0cea 0x4c55f802f0016 0x2d4401e80170826 0x2afc0188413000a)))))) (q (q (q (q (q (w 0x19a002c02f0026 0x2e08e8a2700de 0x4c400d80c70001 0x24c067866e8003) (w 0x1c8c0768b51002b 0x121c009866d0ce6 0x4c3384017800a 0x8c4df80008037)) (q (w 0x1a04337858b0092 0x24c00d867f0ce6 0x5c156801904d2 0x24b2000c005090e) (w 0x270c0198799069a 0x3c33f86730d02 0x2d4408e8119108a 0x121c00c80010ce2))) (q (q (w 0x52000c013000a 0x104531401581da 0x199c00a866d00ca 0x19cc34083b51216) (w 0x121c00c84130036 0xe2000c001000a 0x7cc33c401b84c6 0x19b403780d90cd2)) (q (w 0x47408c8a27069a 0x19cc340866b1332 0x4c000867116a2 0x600284870032) (w 0x114400c86110cfd 0x104c0088121095a 0x19da017c001000a 0x199c3cc89c501a2)))) (q (q (q (w 0xed45a0890b0222 0x6401786730d02 0x11440098671090e 0x440008121095a) (w 0x32000c413000a 0x7c049812914c6 0x6c0a6402f890e 0x8c4163400b8016)) (q (w 0x7bc0d280448037 0xbbc05f85b9031a 0x3bc4dd81e905da 0x24c001800d0cde) (w 0x107434080010022 0x19c433f8017082e 0xc600280190026 0x53c5f381bb0cdd))) (q (q (w 0x1e4334807f0582 0x22fc4cb8a270cce 0xab4018866b16a2 0x4c3388001002e) (w 0xc600284870ce6 0x5c0178b510015 0x104c0098031003e 0x2e0008005090e)) (q (w 0x352445783f1023d 0x5b200bc0ed114e 0x3bc40781e919ae 0x40498003001a) (w 0x19fc20e80170cda 0x12b422884870ce6 0x104c00280110242 0xc6009800b0ce2))))) (q (q (q (q (w 0x235433d84710ccd 0x1c33c84af1af6 0x48425680010012 0x1a0433984130022) (w 0x1400c84870016 0x80c3df806a8067 0xeb44a082710462 0xcc33b830907fa)) (q (w 0x19fc018866b16a2 0x114400986710002 0x440058121095a 0x1400c86810826) (w 0x199c18f89c48063 0x19c400081ad002e 0x48425684510026 0x19cc20980110016))) (q (q (w 0x1400c84870d02 0xeb40bc80248017 0xcc33b830907fa 0x2c336802f16a2) (w 0x43388031003e 0x4c2098005090e 0x1647680828003 0x2e24e808d0239)) (q (w 0x9fc118877f013d 0x4c5a880bf050a 0x19dc4d08008802f 0xbe33980258326) (w 0xc613f823100b1 0xc4019c285105d 0x19c433f800112ea 0xbb2018c6810026)))) (q (q (q (w 0x2b8c0714017802e 0x24041a588af0bea 0x24fc00b8115146e 0x31c01880090cee) (w 0xbc05f8b510186 0x4339802d0032 0x19bc28480130ce2 0x19c4000800a802f)) (q (w 0x121c5d186750026 0x2f0a016c66f002e 0x12741c4825f13da 0x19ec5a880bf04fe) (w 0x19d45d18001145a 0x2e8c6888013090e 0xb43378017090e 0x16f426d88e8805f))) (q (q (w 0x19ec018c49d0712 0x19fc000858b145a 0xaa01ccba30cea 0x1cc0ae81a10896) (w 0xac57086768057 0x19ec01885890b6e 0x9fc0a7803b145a 0x19fc0008285009e)) (q (w 0xe45d186750ce2 0x2fc0098b510d02 0xb401782ed090e 0x19bc00b84871746) (w 0x19ec63a8762802f 0x295433b82d5145a 0x19c433f800116a2 0x5c00c86750126))))))) (q (q (q (q (q (q (w 0xb5c129402b8026 0xaa017c019005b 0xae00b8019005a 0x45a880250919) (w 0x5c04980130ce2 0xcc4a340258ce6 0x2c1298c930cfe 0x121c33a809316a2)) (q (w 0x4c338802b0d02 0xb600b80250002 0xb433d8155105d 0x19ac33f80010b16) (w 0xac34080170126 0xb601284870cea 0x90c4a38c330299 0xc612982d31926))) (q (q (w 0x7400285b702a9 0x19dc03980310cf6 0x2d44016800b0326 0x401284870cea) (w 0x19ac00986710cfe 0xac34080170126 0x327416788f6802f 0x76090867505ea)) (q (w 0x159c2a2818105c1 0x192412f88b70aca 0xe241c8828104fe 0x19ec05f8b51050a) (w 0x28b400582ed093a 0x19d400986710002 0x9633780191746 0x19c4243834d0ce5)))) (q (q (q (w 0xe400b86790026 0xae33780250d02 0x234c25a80270235 0x24ac061830906fa) (w 0x17c431786290016 0xe2c1c6846116da 0x4431849d0932 0xac33c80130ce2)) (q (w 0x9e00b80250d02 0x64c39184b5012d 0xd244928023013a 0x19b407781e8805b) (w 0x2fc5a88003002a 0xbbc31889c1005a 0x24944df85eb0bea 0x19cc1a4809d0046))) (q (q (w 0x9c33a8487001a 0x4c338867f0002 0x5c015866f0cf2 0x1ac054866c8007) (w 0x1f9c33d402782da 0x16f426d8a1b0bb6 0x354c00886810002 0x9433f86790006)) (q (w 0x2f9c1384025802e 0x1ac01382310cd6 0xac00083f9075a 0xc6a984870ce6) (w 0x942c480130ce2 0x44408a804a804b 0x121c3398349004a 0x4c33880031aa6))))) (q (q (q (q (w 0x19d2001c0170cf2 0x5e33984870016 0x2d4433880011342 0x9600180930026) (w 0x324c34080330039 0x19cc243802f04a6 0x45a889a1004a 0x24c33f80130ce2)) (q (w 0xb04333401d8006 0x1c8c08c866d01c2 0x4c001809316a2 0x19c40008b51002e) (w 0x5e00980030126 0x192433d89790ced 0x53410f82210452 0xbd41d681c903a6))) (q (q (w 0x141808285145e 0x19c433f800110de 0x5c090801d0cd6 0x4c001809316a2) (w 0x25f444289d68007 0x4c09480f1052e 0xec47240058006 0x2bbc0a6805d032a)) (q (w 0x1b942fa8020802f 0xdc02f8ca10872 0x3c08c83f90142 0x50a007c11d07f6) (w 0x3e08c800f05b2 0x2fc027808b15f9 0xa5c00080130326 0x64c5a8801d8006)))) (q (q (q (w 0xe3417b892a8043 0x126424e835d08c2 0xfe41d681d2804b 0x40a6801716a2) (w 0xc01480130ce2 0x10bc0e4884e804f 0x1362015c063095a 0x6e257801b1726)) (q (w 0xa427581cd1671 0x2fc57e8b50805b 0x13ac00580030026 0xc0008a2d0cf6) (w 0x2312017c0130ce2 0x4043814d18f2 0x2a018c0130006 0x4018803396a2))) (q (q (w 0xbc68380130ce2 0xbe6a986750002 0x1dc08d803f146d 0xd741c6893f0762) (w 0x64c24c849d018e 0x401786770612 0x354c33a80130ce2 0x1f64600866c8063)) (q (w 0x4c33881fd08a2 0xa43398d530cea 0x468f80030062 0x5343398d530cea) (w 0x3c3ec8680806f 0xc0148d5310c6 0x19c433980010062 0x145a886750026)))))) (q (q (q (q (w 0xa401b80130062 0xca002c0030062 0x19c40018001002e 0x3e0a581490026) (w 0x3c33b83090041 0x3e00986710002 0x1a043248bef0225 0xe241c884510cf6)) (q (w 0x127424c8a2d004a 0x19dc18480030002 0x3c01780130ce2 0x354c0188005086e) (w 0x2c33840058cea 0xc01a809316a2 0x4c0008675000a 0x31c00a8046800b))) (q (q (w 0x1a044d08b510192 0x4c33889750032 0x1424386730002 0xfdc22d88f88017) (w 0x31c0888c4d088a 0xed44d0800b0186 0x19cc00986710002 0x1424380190d02)) (q (w 0x1434620867a8017 0x17d431884b51af6 0x404e8023124a 0x4400986710006) (w 0xd2426080190d02 0x19cc00580090cf2 0x19ea007c005090e 0xac0f38007144a)))) (q (q (q (w 0x3c09080b7004e 0x19cc00880090cf2 0x7c00680190d02 0xc00284870016) (w 0xac2288184800f 0x2b409080b70462 0x53433680ed002a 0x64c5a8801d1376)) (q (w 0x7c00386770612 0xc000800b001a 0x19cc00880130ce2 0x1424380190d02) (w 0x35ec016867a800f 0x19e41808a2f0036 0x19dc005800910de 0x24c3358b510326))) (q (w 0x643398681000e 0xc3388005090e 0x130002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h31 h39 h55 h59 h61 h64 h76 h79 h94 h95 h119 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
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
  have good : Claims4 f s2049255 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1199,Z2198,Z3489⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1392 u95 95) u123 123),Z2378,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u94 Z700 94),Z1746,(R Z2695 u114 114),Z4154⟩,⟨(R u82 Z1000 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z2959 u123 123) u125 125),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1226,Z2240,Z3641⟩,⟨(R u1 Z424 1),Z1438,(R u111 Z2463 111),Z4032⟩,⟨Z777,(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z777⟩,⟨Z1057,Z2056,Z2995,Z1057⟩⟩,⟨⟨(R u1 Z213 1),Z1265,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3848⟩,⟨(R u15 Z524 15),(R u94 Z1529 94),Z2594,Z4060⟩,⟨(R (R Z828 u76 76) u79 79),Z1850,Z2789,(R (R Z828 u76 76) u79 79)⟩,⟨(R u82 Z1103 82),Z2093,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 Z1103 82)⟩⟩,⟨⟨Z283,(R u82 Z1323 82),Z2341,Z3915⟩,⟨(R u15 Z622 15),(R u94 Z1549 94),Z2656,Z4120⟩,⟨Z960,(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),Z960⟩,⟨Z1156,(R u98 Z2154 98),Z3220,Z1156⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1211,Z2205,Z3496⟩,⟨Z356,Z1398,(R u127 (R u111 Z2414 111) 127),Z3950⟩,⟨(R u94 Z713 94),(R u39 Z1763 39),Z2700,Z4158⟩,⟨(R u82 Z1010 82),Z2011,Z2965,(R u82 Z1010 82)⟩⟩,⟨⟨Z173,Z1230,Z2255,Z3703⟩,⟨(R u65 Z446 65),(R Z1445 u76 76),(R u111 Z2470 111),Z4041⟩,⟨(R u15 Z785 15),(R u34 Z1811 34),Z2755,(R u15 Z785 15)⟩,⟨Z1064,(R Z2061 u103 103),Z3003,Z1064⟩⟩,⟨⟨(R u65 Z227 65),Z1274,(R u111 Z2304 111),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u15 Z531 15),(R u94 Z1534 94),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4064⟩,⟨(R u82 Z907 82),(R u39 Z1866 39),(R Z2802 u114 114),(R u82 Z907 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2112 u97 97),Z3113,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z293,Z1341,Z2345,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u15 Z632 15),Z1606,(R Z2673 u50 50),Z4128⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),(R Z2911 u128 128),(R Z964 u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),(R (R Z3224 u125 125) u128 128),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1215,(R Z2220 u123 123),Z3559⟩,⟨Z402,Z1407,Z2446,Z3956⟩,⟨(R u15 Z725 15),Z1780,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4162⟩,⟨Z1023,(R u39 Z2020 39),Z2972,Z1023⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1235,(R Z2271 u76 76),Z3774⟩,⟨(R u65 Z452 65),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z2499,Z4047⟩,⟨Z793,(R u98 Z1828 98),Z2768,Z793⟩,⟨(R Z1072 u81 81),Z2067,(R Z3016 u114 114),(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1285 u81 81),Z2329,Z3902⟩,⟨(R (R Z559 u76 76) u79 79),(R u94 Z1539 94),(R (R Z2641 u119 119) u123 123),Z4073⟩,⟨Z935,Z1886,Z2872,Z935⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u34 Z2122 34),(R (R Z3120 u123 123) u128 128),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2368,(R (R Z3929 u12 12) u76 76)⟩,⟨Z652,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2681,Z4132⟩,⟨Z970,(R u98 Z1944 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z970⟩,⟨Z1184,Z2174,Z3324,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1222,Z2228,Z3633⟩,⟨Z406,Z1425,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3960⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R Z1794 u97 97) u103 103),Z2736,Z4167⟩,⟨(R Z1046 u17 17),Z2052,(R Z2990 u50 50),(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),Z1248,Z2283,Z3810⟩,⟨(R (R Z506 u66 66) u76 76),(R u94 Z1481 94),Z2525,Z4054⟩,⟨Z823,(R u98 Z1838 98),Z2782,Z823⟩,⟨(R u18 Z1077 18),Z2080,Z3087,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1302 18),Z2333,Z3909⟩,⟨Z618,(R u94 Z1545 94),(R (R Z2646 u119 119) u123 123),Z4077⟩,⟨Z950,Z1905,(R (R (R Z2884 u55 55) u64 64) u184 184),Z950⟩,⟨Z1135,(R u34 Z2132 34),(R (R (R Z3198 u61 61) u64 64) u190 190),Z1135⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1370,Z2374,(R (R Z3935 u12 12) u76 76)⟩,⟨(R Z668 u79 79),(R u98 Z1735 98),Z2691,Z4138⟩,⟨(R u18 Z983 18),Z1955,Z2946,(R u18 Z983 18)⟩,⟨Z1191,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3375,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1200,Z2200,Z3491⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1393 u95 95) u123 123),Z2379,Z3944⟩,⟨(R u94 Z705 94),(R u39 Z1751 39),(R Z2696 u114 114),Z4155⟩,⟨(R u82 Z1007 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z2960 u123 123) u125 125),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,(R Z2247 u12 12),Z3651⟩,⟨(R u65 Z437 65),(R Z1441 u76 76),(R u111 Z2465 111),Z4034⟩,⟨(R u15 Z779 15),(R u34 Z1801 34),(R Z2751 u125 125),(R u15 Z779 15)⟩,⟨Z1058,Z2057,Z2997,Z1058⟩⟩,⟨⟨(R u65 Z221 65),Z1268,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3854⟩,⟨(R u15 Z525 15),(R u94 Z1530 94),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4061⟩,⟨(R u18 Z894 18),Z1852,Z2793,(R u18 Z894 18)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2096,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z287,(R u94 (R u82 Z1325 82) 94),Z2342,Z3916⟩,⟨Z628,(R u94 Z1550 94),Z2664,Z4123⟩,⟨Z961,(R u34 Z1918 34),(R (R Z2907 u119 119) u128 128),Z961⟩,⟨Z1167,(R u98 Z2157 98),(R u94 Z3221 94),Z1167⟩⟩⟩,⟨⟨⟨Z88,Z1212,(R u111 Z2207 111),Z3505⟩,⟨Z388,Z1399,(R u127 (R u111 Z2420 111) 127),Z3951⟩,⟨(R u94 Z716 94),(R u39 Z1764 39),Z2707,Z4159⟩,⟨(R u82 Z1011 82),(R u39 Z2013 39),Z2966,(R u82 Z1011 82)⟩⟩,⟨⟨Z177,Z1231,Z2257,Z3726⟩,⟨(R u65 Z447 65),(R Z1446 u76 76),Z2479,Z4044⟩,⟨(R u15 Z786 15),(R u34 Z1813 34),Z2756,(R u15 Z786 15)⟩,⟨Z1065,(R Z2062 u103 103),Z3004,Z1065⟩⟩,⟨⟨(R u65 Z231 65),Z1277,(R u111 Z2313 111),Z3896⟩,⟨(R Z536 u12 12),(R u94 Z1535 94),Z2624,Z4068⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),(R Z2804 u114 114),(R u82 Z910 82)⟩,⟨(R u82 Z1114 82),(R Z2116 u97 97),Z3117,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1343,Z2361,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u15 Z633 15),(R (R (R (R Z1628 u30 30) u31 31) u64 64) u160 160),Z2678,Z4129⟩,⟨(R Z965 u81 81),(R u98 Z1937 98),Z2912,(R Z965 u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2166,Z3317,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1216,Z2223,Z3560⟩,⟨Z403,Z1412,Z2448,Z3957⟩,⟨(R u15 Z726 15),Z1781,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4163⟩,⟨Z1032,(R u39 Z2021 39),Z2977,Z1032⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1236,(R Z2273 u76 76),Z3794⟩,⟨Z455,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4048⟩,⟨Z817,(R u98 Z1829 98),(R Z2778 u50 50),Z817⟩,⟨(R Z1074 u81 81),Z2070,(R Z3017 u114 114),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1286 u81 81),Z2330,Z3903⟩,⟨(R (R Z560 u76 76) u79 79),(R u94 Z1540 94),(R (R Z2642 u119 119) u123 123),Z4074⟩,⟨(R Z940 u17 17),Z1888,(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z940 u17 17)⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2369,(R (R Z3930 u12 12) u76 76)⟩,⟨Z654,(R u94 Z1643 94),Z2682,Z4135⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u18 Z972 18)⟩,⟨Z1187,Z2179,Z3325,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1223,Z2229,Z3635⟩,⟨(R u1 Z417 1),Z1427,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4019⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R Z1795 u97 97) u103 103),Z2745,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1051,Z2053,(R Z2991 u50 50),Z1051⟩⟩,⟨⟨(R u1 Z207 1),(R Z1256 u17 17),Z2285,Z3813⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1499 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4055⟩,⟨(R (R Z824 u76 76) u79 79),(R u98 Z1839 98),Z2783,(R (R Z824 u76 76) u79 79)⟩,⟨(R u18 Z1083 18),Z2083,Z3091,(R u18 Z1083 18)⟩⟩,⟨⟨Z275,(R u18 Z1303 18),Z2335,Z3912⟩,⟨(R u15 Z619 15),(R u94 Z1546 94),Z2647,Z4078⟩,⟨Z951,(R u34 Z1906 34),Z2897,Z951⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2145 98),(R (R (R (R Z3199 u30 30) u61 61) u64 64) u190 190),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1381,Z2375,(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),Z2692,Z4139⟩,⟨(R u82 Z997 82),(R u39 Z1962 39),Z2947,(R u82 Z997 82)⟩,⟨Z1192,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3415,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1202,(R u111 Z2201 111),Z3493⟩,⟨(R (R Z351 u79 79) u103 103),Z1394,Z2380,Z3945⟩,⟨(R u94 Z707 94),(R u39 Z1752 39),(R Z2697 u114 114),Z4156⟩,⟨(R u82 Z1008 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z2961 u123 123) u125 125),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1228,Z2252,Z3670⟩,⟨(R u65 Z440 65),(R Z1443 u76 76),(R u111 Z2466 111),Z4035⟩,⟨(R u15 Z780 15),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),(R u15 Z780 15)⟩,⟨Z1059,(R Z2059 u103 103),Z2998,Z1059⟩⟩,⟨⟨(R u65 Z225 65),Z1271,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3866⟩,⟨(R u15 Z529 15),(R u94 Z1532 94),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4062⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1854 39),Z2794,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1108 82),Z2102,Z3111,(R u82 Z1108 82)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),Z2343,Z3917⟩,⟨(R u15 Z630 15),(R u94 Z1551 94),Z2665,Z4124⟩,⟨Z962,(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),Z962⟩,⟨(R Z1176 u95 95),(R u98 Z2158 98),(R u94 Z3222 94),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1213,(R u111 Z2209 111),Z3521⟩,⟨Z400,Z1401,(R u111 (R (R Z2430 u79 79) u103 103) 111),Z3952⟩,⟨(R u94 Z717 94),(R u39 Z1765 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4160⟩,⟨(R u82 Z1012 82),(R u39 Z2016 39),Z2969,(R u82 Z1012 82)⟩⟩,⟨⟨Z186,Z1232,Z2261,Z3756⟩,⟨(R u65 Z449 65),Z1447,(R Z2487 u128 128),Z4045⟩,⟨(R u15 Z787 15),(R u98 Z1826 98),Z2761,(R u15 Z787 15)⟩,⟨Z1069,Z2064,Z3007,Z1069⟩⟩,⟨⟨(R u65 Z232 65),Z1280,(R u111 Z2317 111),Z3900⟩,⟨Z554,(R u94 Z1536 94),Z2630,Z4069⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1872,(R Z2805 u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1115 82),Z2117,(R (R Z3118 u123 123) u128 128),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1349,Z2363,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u15 Z634 15),(R (R (R (R Z1629 u30 30) u31 31) u64 64) u160 160),Z2679,Z4130⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),Z2922,(R Z966 u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2170,Z3318,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1217,Z2224,Z3613⟩,⟨Z404,Z1421,Z2450,Z3958⟩,⟨(R u15 Z729 15),Z1792,Z2732,Z4164⟩,⟨Z1038,Z2028,Z2978,Z1038⟩⟩,⟨⟨(R u1 Z195 1),Z1242,(R Z2275 u76 76),Z3799⟩,⟨(R (R Z483 u2 2) u12 12),(R u94 Z1478 94),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4049⟩,⟨Z818,(R u98 Z1836 98),(R Z2779 u50 50),Z818⟩,⟨(R Z1075 u81 81),Z2076,Z3071,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1288,Z2331,Z3907⟩,⟨(R (R Z561 u76 76) u79 79),(R u94 Z1541 94),(R Z2644 u123 123),Z4075⟩,⟨Z948,(R (R Z1900 u97 97) u103 103),(R (R (R Z2881 u55 55) u64 64) u184 184),Z948⟩,⟨Z1129,(R u34 Z2128 34),Z3177,Z1129⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2370,(R (R Z3931 u12 12) u76 76)⟩,⟨(R Z666 u79 79),(R (R Z1657 u95 95) u128 128),Z2683,Z4136⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u18 Z974 18)⟩,⟨Z1189,Z2185,Z3327,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1224,Z2231,Z3637⟩,⟨(R u1 Z421 1),Z1429,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4028⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R Z1798 u97 97) u103 103),(R (R Z2747 u119 119) u125 125),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1052,Z2054,Z2992,Z1052⟩⟩,⟨⟨(R u1 Z211 1),(R Z1260 u17 17),Z2294,Z3823⟩,⟨(R (R Z511 u66 66) u76 76),(R u94 Z1527 94),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4056⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z1840 98),Z2787,(R (R Z825 u76 76) u79 79)⟩,⟨(R u18 Z1088 18),(R Z2088 u33 33),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 Z1088 18)⟩⟩,⟨⟨Z276,(R u82 Z1316 82),Z2337,Z3913⟩,⟨(R u15 Z620 15),(R u94 Z1547 94),Z2652,Z4114⟩,⟨Z952,(R u34 Z1910 34),Z2898,Z952⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2148 98),(R (R (R (R Z3200 u30 30) u61 61) u64 64) u190 190),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z329,(R (R Z1389 u95 95) u123 123),Z2376,(R (R Z3937 u12 12) u76 76)⟩,⟨(R (R Z694 u30 30) u142 142),(R u98 Z1739 98),Z2693,Z4140⟩,⟨(R u82 Z998 82),(R u39 Z1965 39),Z2948,(R u82 Z998 82)⟩,⟨Z1196,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3427,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1210,(R u111 Z2203 111),Z3495⟩,⟨(R (R Z352 u79 79) u103 103),Z1395,(R u127 (R u111 Z2411 111) 127),Z3946⟩,⟨(R u94 Z711 94),Z1754,(R Z2699 u114 114),Z4157⟩,⟨(R u82 Z1009 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z2964 u123 123) u125 125),(R u82 Z1009 82)⟩⟩,⟨⟨Z139,Z1229,Z2254,Z3697⟩,⟨(R u65 Z443 65),(R Z1444 u76 76),(R u111 Z2468 111),Z4040⟩,⟨(R u15 Z781 15),(R u34 Z1810 34),Z2753,(R u15 Z781 15)⟩,⟨Z1063,(R Z2060 u103 103),Z3001,Z1063⟩⟩,⟨⟨(R u65 Z226 65),Z1273,(R u111 Z2303 111),Z3868⟩,⟨(R u15 Z530 15),(R u94 Z1533 94),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4063⟩,⟨(R u82 Z906 82),(R u39 Z1855 39),Z2795,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),Z2106,Z3112,(R u82 Z1109 82)⟩⟩,⟨⟨Z289,(R u94 (R u82 Z1332 82) 94),Z2344,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u15 Z631 15),(R u94 Z1552 94),(R Z2670 u50 50),Z4127⟩,⟨Z963,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z963⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),(R u94 Z3223 94),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,(R u111 Z2214 111),Z3524⟩,⟨Z401,Z1403,Z2435,Z3955⟩,⟨Z719,(R Z1770 u33 33),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4161⟩,⟨Z1021,(R u39 Z2019 39),Z2971,Z1021⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1233,Z2266,Z3773⟩,⟨(R u65 Z450 65),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z2488,Z4046⟩,⟨Z791,(R u98 Z1827 98),Z2767,Z791⟩,⟨(R Z1070 u81 81),Z2065,(R Z3015 u114 114),(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1282 u81 81),(R Z2327 u125 125),Z3901⟩,⟨Z558,(R u94 Z1538 94),Z2636,Z4070⟩,⟨Z917,(R Z1877 u33 33),Z2859,Z917⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u34 Z2119 34),(R (R Z3119 u123 123) u128 128),(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z300,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2367,(R (R Z3925 u12 12) u76 76)⟩,⟨Z650,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z2680,Z4131⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),Z2932,(R Z967 u81 81)⟩,⟨Z1182,Z2172,Z3323,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1218,Z2226,Z3632⟩,⟨Z405,Z1424,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3959⟩,⟨(R u15 Z735 15),(R (R Z1793 u97 97) u103 103),Z2733,Z4165⟩,⟨(R Z1044 u17 17),Z2051,(R Z2989 u50 50),(R Z1044 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),Z1247,Z2276,Z3800⟩,⟨Z492,(R u94 Z1479 94),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4050⟩,⟨Z819,(R u98 Z1837 98),Z2781,Z819⟩,⟨Z1076,Z2077,Z3086,Z1076⟩⟩,⟨⟨Z244,(R u18 Z1290 18),Z2332,Z3908⟩,⟨(R (R Z563 u76 76) u79 79),(R u94 Z1542 94),(R (R Z2645 u119 119) u123 123),Z4076⟩,⟨Z949,(R (R Z1901 u97 97) u103 103),(R (R (R Z2883 u55 55) u64 64) u184 184),Z949⟩,⟨Z1130,(R u34 Z2131 34),Z3194,Z1130⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1369,Z2371,(R (R Z3934 u12 12) u76 76)⟩,⟨(R Z667 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2690,Z4137⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u18 Z981 18)⟩,⟨Z1190,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3328,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1225,Z2235,Z3639⟩,⟨(R u1 Z423 1),Z1433,(R u111 Z2462 111),Z4030⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1799,(R (R Z2748 u119 119) u125 125),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1053,Z2055,Z2994,Z1053⟩⟩,⟨⟨(R u1 Z212 1),Z1262,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3847⟩,⟨Z512,(R u94 Z1528 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4059⟩,⟨(R (R Z826 u76 76) u79 79),(R u98 Z1841 98),Z2788,(R (R Z826 u76 76) u79 79)⟩,⟨(R u18 Z1089 18),(R Z2089 u33 33),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 Z1089 18)⟩⟩,⟨⟨Z281,(R u94 (R u82 Z1319 82) 94),Z2339,Z3914⟩,⟨(R u15 Z621 15),(R u94 Z1548 94),Z2655,Z4119⟩,⟨Z953,(R u34 Z1911 34),Z2904,Z953⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2151 98),(R (R (R (R Z3201 u30 30) u61 61) u64 64) u190 190),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z332,(R (R Z1390 u95 95) u123 123),Z2377,(R (R Z3938 u12 12) u76 76)⟩,⟨(R (R Z695 u30 30) u142 142),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2694 u114 114),Z4153⟩,⟨(R u82 Z999 82),(R u39 Z1971 39),Z2958,(R u82 Z999 82)⟩,⟨Z1197,(R u111 Z2197 111),Z3488,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
