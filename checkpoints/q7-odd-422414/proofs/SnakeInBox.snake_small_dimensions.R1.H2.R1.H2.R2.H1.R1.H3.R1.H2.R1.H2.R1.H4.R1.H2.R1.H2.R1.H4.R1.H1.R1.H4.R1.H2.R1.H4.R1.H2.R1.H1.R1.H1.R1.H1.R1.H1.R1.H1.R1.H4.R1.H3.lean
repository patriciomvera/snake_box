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
private def s1639685 : Store4 := (node (node (node (node (node (lf 155655) (lf 102816351084699) (lf 131407546245323) (lf 133053792796736)) (node (lf 98966516703378) (lf 119860459298954) (lf 136905641320661) (lf 98966516703378)) (node (lf 1035927981531660455) (lf 1761367) (lf 3424567) (lf 1035927981531660455)) (node (lf 132503030849681) (lf 9298167940976811278492) (lf 119856431841296) (lf 132503030849681))) (node (node (lf 13356032135) (lf 864793395117523100) (lf 139104396091565) (lf 138553095848026)) (node (lf 120409073868947) (lf 183623811153990) (lf 136905641238713) (lf 120409073868947)) (node (lf 8560118009301034123400) (lf 972895731106496662) (lf 3408207) (lf 8560118009301034123400)) (node (lf 63225878437907) (lf 1013431976714764448) (lf 1884262) (lf 63225878437907))) (node (node (lf 13624500363) (lf 6912811079) (lf 7584161841) (lf 133057014022256)) (node (lf 2214830097) (lf 1080987069898653896) (lf 1024113) (lf 2214830097)) (node (lf 1053937981860438154) (lf 1558296054712647706) (lf 3318163) (lf 1053937981860438154)) (node (lf 1515701) (lf 131407277777123) (lf 136349911810076) (lf 1515701))) (node (node (lf 95667176464518) (lf 15638012103) (lf 1666395641519816786) (lf 95667176464518)) (node (lf 1482921) (lf 133605092909203) (lf 3514795) (lf 1482921)) (node (lf 792729753094504590) (lf 123709890978005) (lf 3482023) (lf 792729753094504590)) (node (lf 1515577) (lf 132506789404873) (lf 105565599039546) (lf 1515577)))) (node (node (node (lf 1204363) (lf 12953542813) (lf 1071986469458493610) (lf 123159664394326)) (node (lf 118209782145171) (lf 7315497035) (lf 139104933028053) (lf 118209782145171)) (node (lf 7046766631) (lf 1540279456911376406) (lf 3391803) (lf 7046766631)) (node (lf 132504104607913) (lf 14967070935) (lf 131951059927056) (lf 132504104607913))) (node (node (lf 92368641532038) (lf 1581121) (lf 1080994218401956012) (lf 133055940280416)) (node (lf 981886983818403986) (lf 1712209) (lf 136905574121656) (lf 981886983818403986)) (node (lf 32438747488267) (lf 123709622509781) (lf 3539279) (lf 32438747488267)) (node (lf 133602810945683) (lf 1859683) (lf 2031736) (lf 133602810945683))) (node (node (lf 918828892453707914) (lf 12027736550504451858438) (lf 132507192074449) (lf 138554706460786)) (node (lf 6509830161) (lf 1080987069898621072) (lf 991329) (lf 6509830161)) (node (lf 11879686315) (lf 122610245066955) (lf 3424615) (lf 11879686315)) (node (lf 1396146674501828630) (lf 131407143526567) (lf 131953073193006) (lf 1396146674501828630))) (node (node (lf 7674638247921714299016) (lf 15638143177) (lf 134706483716307) (lf 7674638247921714299016)) (node (lf 30239724216359) (lf 1089988771796639890) (lf 3440927) (lf 30239724216359)) (node (lf 1071952929991475342) (lf 139103053766869) (lf 3506547) (lf 1071952929991475342)) (node (lf 136901614297257) (lf 136905372803273) (lf 126456320278586) (lf 136901614297257)))) (node (node (node (lf 9597689991) (lf 16980074669) (lf 13429788193594314162220) (lf 133055269191766)) (node (lf 117659959222418) (lf 15906480331) (lf 1135041812513849524) (lf 117659959222418)) (node (lf 11342766217) (lf 122610110881991) (lf 3522875) (lf 11342766217)) (node (lf 8855234388183685070992) (lf 123710025179345) (lf 1277980) (lf 8855234388183685070992))) (node (node (lf 80396297311661228071944203) (lf 106115288670369) (lf 16175194343) (lf 131956831289446)) (node (lf 14832378013) (lf 7583965201) (lf 139104664527069) (lf 14832378013)) (node (lf 129204361732267) (lf 136903762043081) (lf 3473751) (lf 129204361732267)) (node (lf 133603213598867) (lf 15705358563) (lf 105563585773596) (lf 133603213598867))) (node (node (lf 139279) (lf 126458200129735) (lf 132507057856689) (lf 139279)) (node (lf 123708011454621) (lf 63228026216531) (lf 794689) (lf 123708011454621)) (node (lf 15906250925) (lf 999919527894007962) (lf 3309929) (lf 15906250925)) (node (lf 101717107957911) (lf 1044962122311188646) (lf 117659958689846) (lf 101717107957911))) (node (node (lf 5570453523) (lf 1663051) (lf 134156727894226) (lf 5570453523)) (node (lf 127005338443943) (lf 7852433491) (lf 3178789) (lf 127005338443943)) (node (lf 106114751783085) (lf 139103322218701) (lf 3219847) (lf 106114751783085)) (node (lf 1116994424628740264) (lf 1080992019110232232) (lf 136351925076026) (lf 1116994424628740264)))) (node (node (node (lf 11208351879) (lf 12953428125) (lf 139104127639757) (lf 128657491050586)) (node (lf 6107144219) (lf 15906611405) (lf 8121131097) (lf 6107144219)) (node (lf 15637815465) (lf 122609976631447) (lf 3195205) (lf 15637815465)) (node (lf 63225878454323) (lf 123709890961569) (lf 1572928) (lf 63225878454323))) (node (node (lf 11476787339) (lf 1745097) (lf 16040911023) (lf 131957099724906)) (node (lf 157232310468622) (lf 132506252353737) (lf 139104597410012) (lf 157232310468622)) (node (lf 129204361715851) (lf 1117012018962530504) (lf 3440987) (lf 129204361715851)) (node (lf 7852171315) (lf 1612345848116297798) (lf 126454307012636) (lf 7852171315))) (node (node (lf 385039) (lf 7047028807) (lf 1085498367919390896) (lf 385039)) (node (lf 123158188531868) (lf 120410953392339) (lf 3350935) (lf 123158188531868)) (node (lf 1360113478899417126) (lf 51133398294557) (lf 3457387) (lf 1360113478899417126)) (node (lf 101167352135846) (lf 66527500755017) (lf 128655075131446) (lf 101167352135846))) (node (node (lf 14161207443) (lf 120410282221707) (lf 133605831098546) (lf 14161207443)) (node (lf 100617059360903) (lf 14832836821) (lf 3457327) (lf 100617059360903)) (node (lf 97318524493969) (lf 139103053652125) (lf 100065222246416) (lf 97318524493969)) (node (lf 172627285327898) (lf 1630362445917470762) (lf 123158187999296) (lf 172627285327898))))) (node (node (node (node (lf 141838208024582) (lf 102816283967642) (lf 130307900334251) (lf 136352327729216)) (node (lf 116560313360530) (lf 128656552321162) (lf 136905641320629) (lf 116560313360530)) (node (lf 1035923583082487942) (lf 47834326425623) (lf 3473719) (lf 1035923583082487942)) (node (lf 132504104607917) (lf 9298154428528259072156) (lf 123154966773776) (lf 132504104607917))) (node (node (lf 7305658333200028598407) (lf 1135012671697354924) (lf 132507057627309) (lf 126458870415456)) (node (lf 120409073868939) (lf 183623811153934) (lf 136905641107641) (lf 120409073868939)) (node (lf 1400875) (lf 999917878962077846) (lf 3440975) (lf 1400875)) (node (lf 102816619602099) (lf 1013431976714698912) (lf 1917034) (lf 102816619602099))) (node (node (lf 7453250302387237781643) (lf 6912925767) (lf 7583965233) (lf 136355548954736)) (node (lf 4362346525) (lf 1008921229187940496) (lf 1024097) (lf 4362346525)) (node (lf 1053944578930204810) (lf 1558296054712582170) (lf 3514795) (lf 1053944578930204810)) (node (lf 16443187381) (lf 128108608643271) (lf 138548935098396) (lf 16443187381))) (node (node (lf 95667109314694) (lf 14564335817) (lf 1666395641519816754) (lf 95667109314694)) (node (lf 1482925) (lf 133605361344659) (lf 3547567) (lf 1482925)) (node (lf 1071953480082866342) (lf 123709890977997) (lf 3391859) (lf 1071953480082866342)) (node (lf 136901614297269) (lf 132506789404841) (lf 117660227125306) (lf 136901614297269)))) (node (node (node (lf 9799024774) (lf 16980123835) (lf 1062978719843958954) (lf 126458199326806)) (node (lf 118209782145159) (lf 7315529805) (lf 139104933028021) (lf 118209782145159)) (node (lf 7046832169) (lf 1540278906820018198) (lf 3440955) (lf 7046832169)) (node (lf 132503030800529) (lf 123710025212121) (lf 133050571571216) (lf 132503030800529))) (node (node (lf 109962438189190) (lf 12953526449) (lf 1135037413930401964) (lf 136354475212896)) (node (lf 981886983818403978) (lf 5436416017) (lf 136905573990584) (lf 981886983818403978)) (node (lf 58827831894059) (lf 136903762043093) (lf 3162451) (lf 58827831894059)) (node (lf 102816619585683) (lf 63229100089443) (lf 2064508) (lf 102816619585683))) (node (node (lf 918828892453732493) (lf 127008023060679) (lf 132507192074417) (lf 138555109113976)) (node (lf 6510092321) (lf 1728595) (lf 991297) (lf 6510092321)) (node (lf 1417387) (lf 999920078253867210) (lf 3457383) (lf 1417387)) (node (lf 1396146674501730326) (lf 127008828350631) (lf 136351119769646) (lf 1396146674501730326))) (node (node (lf 7674638256168252850316) (lf 14564270217) (lf 134706483716275) (lf 7674638256168252850316)) (node (lf 30239724199943) (lf 1089990970819895442) (lf 3473695) (lf 30239724199943)) (node (lf 1450033) (lf 139103053766861) (lf 3539315) (lf 1450033)) (node (lf 136902151184565) (lf 136905372803241) (lf 128655343566906) (lf 136902151184565)))) (node (node (node (lf 11208302727) (lf 16980074653) (lf 139104396091627) (lf 138552827412566)) (node (lf 117659959222406) (lf 14832771277) (lf 1135043461982617780) (lf 117659959222406)) (node (lf 15637749927) (lf 122610110881943) (lf 3350935) (lf 15637749927)) (node (lf 1466419) (lf 123710025179297) (lf 1425454) (lf 1466419))) (node (node (lf 9597722763) (lf 106115221553312) (lf 16175194287) (lf 133056342933606)) (node (lf 8117288054694580748428) (lf 132506252353741) (lf 16980549869) (lf 8117288054694580748428)) (node (lf 129205167038635) (lf 136904298930389) (lf 3490135) (lf 129205167038635)) (node (lf 837769598330101906) (lf 16242229475) (lf 117658213859356) (lf 837769598330101906))) (node (node (lf 3154255887) (lf 117661167575174) (lf 132506789224625) (lf 3154255887)) (node (lf 123708011454609) (lf 50033618214931) (lf 3162371) (lf 123708011454609)) (node (lf 1417357) (lf 1810525) (lf 3342697) (lf 1417357)) (node (lf 101717107859607) (lf 1071984270166769830) (lf 119858981978166) (lf 101717107859607))) (node (node (lf 12013707411) (lf 7181279307) (lf 134156727894194) (lf 12013707411)) (node (lf 100616656707719) (lf 14564368595) (lf 3326245) (lf 100616656707719)) (node (lf 97318524526737) (lf 123709890863261) (lf 3416479) (lf 97318524526737)) (node (lf 1531963) (lf 1117020816129196200) (lf 138550948364346) (lf 1531963)))) (node (node (node (lf 13355835527) (lf 16980123821) (lf 139104127639725) (lf 131956025983066)) (node (lf 50031738724379) (lf 14832738445) (lf 66528305946681) (lf 50031738724379)) (node (lf 12416524425) (lf 122609976533143) (lf 3293509) (lf 12416524425)) (node (lf 32439284424723) (lf 123709890896033) (lf 1753174) (lf 32439284424723))) (node (node (lf 13624270987) (lf 1745101) (lf 1080995317913796782) (lf 133056611369066)) (node (lf 157232310435854) (lf 123709085524113) (lf 1958111) (lf 157232310435854)) (node (lf 129205167022219) (lf 1117015867454554312) (lf 3473755) (lf 129205167022219)) (node (lf 12416622771) (lf 1612345848116297766) (lf 128653330300956) (lf 12416622771))) (node (node (lf 96216999387275) (lf 7047159881) (lf 1085498367650955440) (lf 96216999387275)) (node (lf 123158188531856) (lf 133605092925651) (lf 3416479) (lf 123158188531856)) (node (lf 1360113478899417102) (lf 51133398229021) (lf 3506539) (lf 1360113478899417102)) (node (lf 101167352135830) (lf 66527500754985) (lf 131953610063926) (lf 101167352135830))) (node (node (lf 12013756563) (lf 129206375243915) (lf 2007157) (lf 12013756563)) (node (lf 127005875364007) (lf 16443449557) (lf 3506479) (lf 127005875364007)) (node (lf 132503030849705) (lf 9298167940976811344076) (lf 102264245534736) (lf 132503030849705)) (node (lf 1414162721943142426) (lf 1630362445917274154) (lf 126456722931776) (lf 1414162721943142426))))) (node (node (node (node (lf 1138823) (lf 12953542837) (lf 1071986469458690250) (lf 138551351017536)) (node (lf 1237015) (lf 1679437) (lf 139104664576213) (lf 1237015)) (node (lf 1035927981128999046) (lf 1540279456911474758) (lf 3506487) (lf 1035927981128999046)) (node (lf 132503030833297) (lf 15101321435) (lf 126453501706256) (lf 132503030833297))) (node (node (lf 110512261111943) (lf 1135009372759752860) (lf 139104127393965) (lf 128657893703776)) (node (lf 837755303000948874) (lf 183623811121166) (lf 136904835801273) (lf 837755303000948874)) (node (lf 32438747504683) (lf 999917328870719638) (lf 3457359) (lf 32438747504683)) (node (lf 133602945179827) (lf 1013431976446263456) (lf 1966192) (lf 133602945179827))) (node (node (lf 15944059559947) (lf 5839052807) (lf 132507192107241) (lf 138554572243056)) (node (lf 6509830173) (lf 1080978823225868432) (lf 1024065) (lf 6509830173)) (node (lf 3288703019) (lf 1558295504352788506) (lf 3162467) (lf 3288703019)) (node (lf 2007221) (lf 131407277777095) (lf 117659421818926) (lf 2007221))) (node (node (lf 1187857) (lf 15638077641) (lf 1666395641519685682) (lf 1187857)) (node (lf 12081004712) (lf 1089990970954121427) (lf 3457291) (lf 12081004712)) (node (lf 1071953480082866318) (lf 139103322218715) (lf 3424627) (lf 1071953480082866318)) (node (lf 106115288719529) (lf 136904835915977) (lf 119859250413626) (lf 106115288719529)))) (node (node (node (lf 1105927) (lf 16980074677) (lf 1071985919098699946) (lf 128657222615126)) (node (lf 100065692762246) (lf 14027432139) (lf 136905641074869) (lf 100065692762246)) (node (lf 11879653543) (lf 122610110882003) (lf 3473723) (lf 11879653543)) (node (lf 132504104607889) (lf 123710025212113) (lf 136349106503696) (lf 132504104607889))) (node (node (lf 109962438246537) (lf 12953526433) (lf 1135039063399170220) (lf 138553498501216)) (node (lf 1286173) (lf 7584096337) (lf 136904768684216) (lf 1286173)) (node (lf 58827026554891) (lf 123709622509769) (lf 3408215) (lf 58827026554891)) (node (lf 133603213631667) (lf 194621209362531) (lf 100066027552796) (lf 133603213631667))) (node (node (lf 1171471) (lf 118210990497927) (lf 132507191877809) (lf 1171471)) (node (lf 106113677893777) (lf 50033618231379) (lf 925793) (lf 106113677893777)) (node (lf 15906218155) (lf 999920078253867162) (lf 3506535) (lf 15906218155)) (node (lf 1396146124410372118) (lf 1071984270166999238) (lf 102266795671606) (lf 1396146124410372118))) (node (node (lf 7674638256168252850312) (lf 15638012041) (lf 134706483585203) (lf 7674638256168252850312)) (node (lf 56628540203047) (lf 1089990970954113170) (lf 3490079) (lf 56628540203047)) (node (lf 35737416622097) (lf 139103322218709) (lf 3449251) (lf 35737416622097)) (node (lf 136902151184553) (lf 132506789159081) (lf 131953878499386) (lf 136902151184553)))) (node (node (node (lf 13355786375) (lf 12953493661) (lf 132507057873101) (lf 123159932829786)) (node (lf 1269787) (lf 15906513101) (lf 2039929) (lf 1269787)) (node (lf 12416589993) (lf 119311441649815) (lf 3547567) (lf 12416589993)) (node (lf 32439284441139) (lf 123710025113761) (lf 1490998) (lf 32439284441139))) (node (node (lf 11476770955) (lf 178126521466952) (lf 16040943847) (lf 136354877866086)) (node (lf 1288047087359016974) (lf 123709085556881) (lf 16980549853) (lf 1288047087359016974)) (node (lf 102816082649227) (lf 136904298930377) (lf 3539287) (lf 102816082649227)) (node (lf 1089973376620331187) (lf 16242262243) (lf 119857237147676) (lf 1089973376620331187))) (node (node (lf 3154239499) (lf 126457260597382) (lf 1085498367919587536) (lf 3154239499)) (node (lf 105563922071696) (lf 63227757748243) (lf 3187075) (lf 105563922071696)) (node (lf 1941677) (lf 68725987057755) (lf 3391851) (lf 1941677)) (node (lf 100617327796375) (lf 1071983720075411622) (lf 123157516910646) (lf 100617327796375))) (node (node (lf 10403111059) (lf 7181393995) (lf 134156727763122) (lf 10403111059)) (node (lf 127005875314855) (lf 14832804051) (lf 3408175) (lf 127005875314855)) (node (lf 132503030849709) (lf 139103322218653) (lf 1179664) (lf 132503030849709)) (node (lf 172627285393450) (lf 1117024664621220008) (lf 117660629778496) (lf 172627285393450)))) (node (node (node (lf 11208417415) (lf 16980123805) (lf 130307900154029) (lf 133055537627226)) (node (lf 6107389979) (lf 8707854109071898132620) (lf 8121032793) (lf 6107389979)) (node (lf 15637881001) (lf 999917878962176198) (lf 3342661) (lf 15637881001)) (node (lf 63225878470707) (lf 123709622460577) (lf 1785946) (lf 63225878470707))) (node (node (lf 11476885643) (lf 14228750536) (lf 1974385) (lf 136355146301546)) (node (lf 157231907782670) (lf 132505178546321) (lf 1949918) (lf 157231907782670)) (node (lf 837765199746654346) (lf 1794139) (lf 3490139) (lf 837765199746654346)) (node (lf 1482931) (lf 1612345848116068390) (lf 131951865233436) (lf 1482931))) (node (node (lf 79174434898054) (lf 14027399367) (lf 1085497268139327664) (lf 79174434898054)) (node (lf 160532187676712) (lf 133605361361107) (lf 3449251) (lf 160532187676712)) (node (lf 1360113478899384334) (lf 68725718605853) (lf 3539307) (lf 1360113478899384334)) (node (lf 101167352037526) (lf 13282196226605859799080) (lf 136351656640566) (lf 101167352037526))) (node (node (lf 14161240211) (lf 129207314768011) (lf 66528306159701) (lf 14161240211)) (node (lf 127005338427527) (lf 16443482325) (lf 3522863) (lf 127005338427527)) (node (lf 106114751783057) (lf 8265136760400524181660) (lf 105562780467216) (lf 106114751783057)) (node (lf 12550824107) (lf 1630361895557480490) (lf 128655746220096) (lf 12550824107))))) (node (node (node (node (lf 1204359) (lf 12953542829) (lf 1071986469458690218) (lf 119861129461846)) (node (lf 5838921751) (lf 5436448843) (lf 139104664576181) (lf 5838921751)) (node (lf 1384489) (lf 1540279456911474710) (lf 3522871) (lf 1384489)) (node (lf 106114751733905) (lf 15101321431) (lf 128652524994576) (lf 106114751733905))) (node (node (lf 110512261177481) (lf 1135012671294636188) (lf 1135039063399415980) (lf 131956428636256)) (node (lf 981870491076804746) (lf 183623408467982) (lf 136905574121688) (lf 981870491076804746)) (node (lf 58827026571307) (lf 1777753) (lf 3490127) (lf 58827026571307)) (node (lf 133603213615283) (lf 1013430876934635680) (lf 1982578) (lf 133603213615283))) (node (node (lf 95118293082253) (lf 6912794631) (lf 132507192107217) (lf 136355683172466)) (node (lf 4362346513) (lf 1080987069898653840) (lf 991345) (lf 4362346513)) (node (lf 7315234859) (lf 121510733439179) (lf 3408231) (lf 7315234859)) (node (lf 1396146674501828646) (lf 128108608413863) (lf 123156980039726) (lf 1396146674501828646))) (node (node (lf 6493974569610265067656) (lf 14027399305) (lf 1666395090623021106) (lf 6493974569610265067656)) (node (lf 1368103) (lf 981902380739747986) (lf 3408159) (lf 1368103)) (node (lf 1071953480082833550) (lf 123709890977949) (lf 3473779) (lf 1071953480082833550)) (node (lf 136902151184567) (lf 136904835915945) (lf 123157785346106) (lf 136902151184567)))) (node (node (node (lf 2617368583) (lf 12550774941) (lf 1941613) (lf 131955757547606)) (node (lf 117657878806662) (lf 14832738507) (lf 1117027414004367540) (lf 117657878806662)) (node (lf 12416524455) (lf 119311441748119) (lf 3506491) (lf 12416524455)) (node (lf 8855301943827497320616) (lf 123710025212065) (lf 138548129792016) (lf 8855301943827497320616))) (node (node (lf 1138699) (lf 12953460897) (lf 16175194347) (lf 128658296356966)) (node (lf 10805813389) (lf 6510223377) (lf 2072701) (lf 10805813389)) (node (lf 96218878664843) (lf 136904298930391) (lf 3424599) (lf 96218878664843)) (node (lf 133602945163411) (lf 133606435250403) (lf 102265050841116) (lf 133602945163411))) (node (node (lf 3154255887) (lf 127008023044231) (lf 132507057856721) (lf 3154255887)) (node (lf 123705863938193) (lf 63228026200147) (lf 925761) (lf 123705863938193)) (node (lf 1450157) (lf 999920078253801626) (lf 3211625) (lf 1450157)) (node (lf 101717107957927) (lf 1071984270166999206) (lf 105565330604086) (lf 101717107957927))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 133605898215603) (lf 7674638256168252833928)) (node (lf 100617059377319) (lf 1744981) (lf 3522847) (lf 100617059377319)) (node (lf 62125695688721) (lf 123709890928797) (lf 3187075) (lf 62125695688721)) (node (lf 864792845495992488) (lf 136904835670185) (lf 133053390143546) (lf 864792845495992488)))) (node (node (node (lf 10134610055) (lf 16980123829) (lf 132507057873069) (lf 126458467762266)) (node (lf 3959660571) (lf 14027432077) (lf 8121131113) (lf 3959660571)) (node (lf 11879653513) (lf 122609976631495) (lf 3178821) (lf 11879653513)) (node (lf 63225610018867) (lf 123709890961617) (lf 1523770) (lf 63225610018867))) (node (node (lf 10403045515) (lf 1679561) (lf 16040943791) (lf 138553901154406)) (node (lf 157232310468630) (lf 132505178579089) (lf 16980484317) (lf 157232310468630)) (node (lf 129205167055019) (lf 1008925627905638600) (lf 3391835) (lf 129205167055019)) (node (lf 1089973376486105234) (lf 1892455) (lf 123155772080156) (lf 1089973376486105234))) (node (node (lf 3154239495) (lf 1646665) (lf 1085498367919587504) (lf 3154239495)) (node (lf 123156108116112) (lf 12470512451469814947858) (lf 3326211) (lf 123156108116112)) (node (lf 1433647) (lf 53332555816989) (lf 3441003) (lf 1433647)) (node (lf 828762948696850582) (lf 1908841) (lf 126456051843126) (lf 828762948696850582))) (node (node (lf 12013723795) (lf 129207314784459) (lf 1099011914909499570) (lf 12013723795)) (node (lf 127004935774343) (lf 16443416787) (lf 3440943) (lf 127004935774343)) (node (lf 106114751783081) (lf 139103053717661) (lf 85771570872336) (lf 106114751783081)) (node (lf 172627285393434) (lf 1630362445917470794) (lf 119859653066816) (lf 172627285393434)))) (node (node (node (lf 13355901063) (lf 16979959965) (lf 139104396091597) (lf 136354072559706)) (node (lf 102814874558603) (lf 5033746447) (lf 136905641238745) (lf 102814874558603)) (node (lf 15637749897) (lf 999917878962176150) (lf 3162439) (lf 15637749897)) (node (lf 63225610002451) (lf 1013431976714764496) (lf 1835104) (lf 63225610002451))) (node (node (lf 13624369291) (lf 1630279) (lf 7584194641) (lf 138554169589866)) (node (lf 1318945) (lf 132506252353681) (lf 1024121) (lf 1318945)) (node (lf 1053944579064430763) (lf 1558296054712647754) (lf 3539291) (lf 1053944579064430763)) (node (lf 16443154611) (lf 1612345298024710182) (lf 133051376877596) (lf 16443154611))) (node (node (lf 95667176464522) (lf 14564270279) (lf 1990771) (lf 95667176464522)) (node (lf 1417385) (lf 133605361377491) (lf 3482023) (lf 1417385)) (node (lf 1360112928808026126) (lf 68725987057693) (lf 3342701) (lf 1360112928808026126)) (node (lf 100617260679318) (lf 136905372803303) (lf 138550679928886) (lf 100617260679318))) (node (node (lf 14161436819) (lf 128657491853515) (lf 139104933028083) (lf 14161436819)) (node (lf 819750800968704134) (lf 9003002018649834406036) (lf 3408183) (lf 819750800968704134)) (node (lf 132504104607919) (lf 9298167940976811344028) (lf 117657408552976) (lf 132504104607919)) (node (lf 12550824091) (lf 131407546245347) (lf 131954281152576) (lf 12550824091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13da326c2630479 0x19462a4864f8ada 0xf32329c09d016d 0x137c2a54655875e) (w 0x195e08983f48a97 0x13ba32cc28d0c99 0x196e05c84ef89c6 0x56232ec13702d1)) (q (w 0x1584275465f81da 0x2140ed466189f2 0x199604e80b88cc7 0x160a333c12b02b5) (w 0x2a063c0cb018e 0x70c24946698362 0x19b6009802a8cd7 0x1022337c25d04a9))) (q (q (w 0x2e2338c1650076 0x6ec0d946738cc2 0x19de20984548ceb 0xe841d182f30cb1) (w 0x19e61c2834f069a 0x17ca33dc47f08e9 0x178233ec6050412 0x19f633e821d0426)) (q (w 0x149233fc3e9094d 0x62411945258ac2 0x1a0e15c83a48d03 0x1a162cc84d10b3d) (w 0x13ec293c5430a4d 0x1a2610b80e48d0f 0x143a26ec4dd0a01 0x15cc284468b89c2)))) (q (q (q (w 0x14f2347c4e70d1b 0x13442f3468b8d16 0x131431646918bc2 0x1a5626885f68d27) (w 0x53c11246978c2a 0x136428e46998466 0x8f228ec4f3046a 0x58a34dc37106da)) (q (w 0xb7c18e469d81f6 0x19e61b286788d3f 0x2a2350c4df09f1 0x7da054c0ab0012) (w 0x138428240ab8326 0xe8c32c834a8a0b 0x14ba351c38506ca 0x1a96274852f8ada))) (q (q (w 0x137427446a78612 0x13f627184fc8d53 0x8f2355c52f0a45 0x138427646ad86d6) (w 0x13b60bb80e489c3 0x8d2357c17101c9 0x136427946b18a2e 0x11fc25544d981ba)) (q (w 0x1abe0bb86ae89e7 0x13fa359c1370811 0x1ad60e681f70d1a 0x2a35bc47f08e5) (w 0xebc20346b98356 0x1af62b985368d77 0x1afe26284bf0c05 0x1a6c11e82b3073d))))) (q (q (q (q (w 0x12ac256848907d2 0x18dc1ef86448d83 0x1b1623f84a68d87 0x1b1e26384cf0c05) (w 0xa94364c52509d5 0x130c25f862a8d97 0x131c266862a8d9b 0x17e426486028d9f)) (q (w 0x1344265862a8c07 0xf8c1e946038c06 0x86c072462b81e2 0x1b4e2a585308da3) (w 0x193c28046d5877a 0x193e26085a48a03 0x13ac05d46d78b56 0x148a26fc4f909be))) (q (q (w 0xeac31244f98ada 0x137e26f815c8db3 0x1152337c66f08b5 0x9941f946db8846) (w 0x16e236ec45908ae 0x190a36fc5e9012e 0x1b3e36786270992 0x1b86131826908b5)) (q (w 0x16dc316835d0c29 0x52c0aa84088dc7 0x1b9e09581f88dcb 0x142c374c56d0ac9) (w 0x115c14a842a8dd7 0xa3c14146ed88b6 0x402377c34d06a2 0x3b430b46f1821e)))) (q (q (q (w 0x52407246f38ba6 0x1bde08a80e48deb 0x502280c50102bd 0x134a0a0c2030296) (w 0xc27886f98ade 0x49c09684f181ba 0x158a006c00d0df7 0x15cc2a346fd8ae6)) (q (w 0x134c00145478ac6 0x5240a144d389aa 0x1bfe2b984f489ab 0x13540b347018a12) (w 0x38411244d582d2 0x4ac2e5470381be 0x4ac2cb45cb8be2 0x138e27185108e0b))) (q (q (w 0x1032288c0ed077d 0x1032383c03d007e 0x101a384c0390076 0x104c25c470b8826) (w 0xda61b486ac8e1b 0x1bfc2b146ad8696 0x1c3e10880e48ac7 0x15842ac4711841a)) (q (w 0x1c560e284b88e27 0x1c5e0a5814f02c9 0x1c6625c81c5091d 0xfea38dc19d03ed) (w 0x15cc2aa471d8256 0x6ca390c4ff0e3f 0x14240fc4723837a 0x15b42ab44db89b6)))))) (q (q (q (q (q (w 0x11841fb85098aca 0x155637f85548acb 0x14aa37fc0ed038d 0x952295c5170ade) (w 0x1c96192831f04be 0x1522393c2df06a1 0xd8c11e456d8ada 0x1cae17c823c8e53)) (q (w 0xfca396c3b50799 0x1cbe22a84590232 0x1cc6194832d0479 0x8f2399c14f0441) (w 0xbd411e4735866a 0x12b40e184908e6f 0xd843944739894e 0x1cf608a81ee8e77))) (q (q (w 0xfc239fc1bb03dd 0x1d0625384ab023a 0x10a23a1c1190959 0x1d1625c842982aa) (w 0x1d1e0ed810f0205 0x704119474983be 0xc37c85168e97 0x10dc1d84517846a)) (q (w 0x66c27846f98872 0x7142494195832a 0x1be4239419b896a 0x1d3e15c823c8e9b) (w 0xe820efc1ad03bd 0xce43a8c3a50526 0x8f23a9c2370476 0x6b410147558576)))) (q (q (q (w 0x37628e80dc8eaf 0xec228ec14f0465 0xe823acc42f0862 0x12e23adc3a304c6) (w 0x111c11e875d85f6 0x11fc25c475f8566 0x9e013823c8ec3 0x1d8e26184d10c09)) (q (w 0xe023b2c25f04a5 0xc7a1bfc37f0476 0xbf4238438185be 0xfbc19884a68ecf) (w 0x129c08e84aa8ed3 0x1aee21a86ba8ed7 0x2243b6c08b0015 0xd44147834c8edf))) (q (q (w 0x1ec0ff80a48ee3 0x1dd60d684788ee7 0x190a2b9c57309cd 0x13442658627065e) (w 0x34c15a83a28eef 0x1dee197831e8ef3 0xd341a5803f0505 0x72435480ba8efb)) (q (w 0x6fc236848e8d53 0x1dfe14c842a891f 0x1bda3c0c18908ad 0x15cc29b46f78906) (w 0xb4c16685168a6f 0x15ce1998734859b 0xd0a39ac2b30e9d 0x1dfa3a7c2750132))))) (q (q (q (q (w 0x1e0e22d845502a2 0x15662ac85610a75 0x1e1613a83fd067e 0x2da3c3c12f01c9) (w 0x3042c84789812e 0x44015478b8aea 0x15a2008c06f00d6 0x15a629e84610a86)) (q (w 0x14ca3c6c1ad08e5 0x7b407245058a0a 0x1a9e35380b68f1f 0x76a3abc13b0ead) (w 0x9541904791811e 0x1e5622784a68f27 0x1e5e216814d0819 0x19a2299c5430a65))) (q (q (w 0x145428347998276 0xc7400f831e8a0f 0x1e6e0f082328a2b 0xc723cec11d0465) (w 0x1d023cfc51504aa 0xcbc1cf47a1865e 0x76c00e81028f47 0x21c05b47a583b2)) (q (w 0x1ea60f480e48f4f 0x76a3d5c1e503b1 0x43c25647ad80f2 0x94a3d7c3e7079e) (w 0x1ec61e683cf0042 0x195e1e6865707a9 0x129a3d9c1fd0365 0xbdc25347b587be)))) (q (q (q (w 0x1ee604e81fa8f6f 0xd0a3ddc11307e1 0x146c11a47bd813a 0x11e40df84928a37) (w 0x4241ee47bf88e2 0x1e7a084c3b9077e 0x52409e47c1865e 0x1f161f580e48f87)) (q (w 0x14f2295c52b0469 0x28c1a8453d8a86 0x1f1e217872e8a87 0xa023e4c3290f3d) (w 0x1f2e20384050082 0x12e227cc4f90a91 0x1f36242854986da 0x3923e7c18301c9))) (q (q (w 0x12e23e8c18b030a 0x52c09e47d38d36 0x1dc00547d583fa 0x1f661ef84548faf) (w 0x2e23edc0510171 0x12aa3eec0510d96 0x44433647df83ce 0x19b61c487268223)) (q (w 0x1dda0cdc2fd0335 0xe1c3d14727899e 0x1d7e1cb875e8eef 0xc2001c4d70005) (w 0x146411a403189ca 0xc62b08030846b 0x147a26bc56f0a89 0x15c411a44e58ade))))))) (q (q (q (q (q (q (w 0x14662a0851a846b 0x123a001c5130005 0xae43af448f85ee 0x146e36983b88a27) (w 0x148228fc48301c9 0x26c0fb45418d7a 0x15860e886748a8b 0x3722b7c29908b1)) (q (w 0x1d2206ec3d907b6 0x5021ecc00700f2 0x3921edc00900fa 0x14dc05c45718312) (w 0x1d2635582a68da7 0x1d9a3afc41f0e5d 0xbdc23c476785ea 0x1b2405c47a388e6))) (q (q (w 0x12f23f1c2a70fc3 0x54421547e58862 0x15223f3c45508b6 0x12043da44298852) (w 0x1fa61ae874e8a93 0xb9a3f5c07905cd 0xf9c07247ed80fe 0x1f863f082a28fdf)) (q (w 0x1e0a3f8c0510562 0x4340ec47f387be 0x1fde19985488feb 0x1e6a3c7c1eb0f1d) (w 0x64c331479b82d6 0xea423d84608cc7 0x146628c85508ff3 0x1182001c0030aa5)))) (q (q (q (w 0x104c3e545518dfa 0xfdc38985308aa7 0x9d412183ab060a 0x53c0c847fb85a2) (w 0x11243db41918466 0x122425c47b78efa 0x2641ae83408ffb 0xf6603f83d88fff)) (q (w 0x10122b4c569067d 0xb5a400c7cb051e 0xde411e42d78a56 0x13642af437786ee) (w 0x14ae17c875c89b3 0x1e4175455f8e32 0xf323aec323063a 0x200e125843107c2))) (q (q (w 0x1952402c24b0799 0xebc2024655886a 0x11c2404c435100f 0x11ca405c48505b6) (w 0x694072480d890e 0x105413b8404901f 0x19de21786769023 0xd3a409c24b0639)) (q (w 0xf3a40ac0a304fa 0x1f2a40bc3d504c2 0x20661d78807051e 0x19da40dc24f0645) (w 0xba240ec26304d2 0xe8a40fc34f00fa 0x90c18248218e6a 0xf6e03f83da9047))))) (q (q (q (q (w 0x4cc216482585d2 0xe82216c40d080a 0x209e1c388210652 0x20a611c825d0eb9) (w 0x8dc21883e10fcd 0x20ae40e86828fcf 0x1f4141c283069d 0x20b63be82e90012)) (q (w 0x19dc3e583e10765 0x762417c413085e 0x1b241514831835a 0x20d601080fe9067) (w 0xf3241bc41f0971 0x1fca41ac3cf106a 0x10d425e47f38862 0x20ee1f4823c9073))) (q (q (w 0x20f6198832b0479 0x206a402c3e51009 0x97c3d8481b8116 0x10bc25e483f879a) (w 0x1ed417e87389083 0xa4c326484387be 0xfa439c464d85f2 0x1cdc3cf48458472)) (q (w 0x212620a8454908f 0x8f240fc81f0695 0x78c254484b8832 0x10d41d9484d8916) (w 0x8e41328738909f 0x214e0e2849090a3 0xf9c42ac1e90959 0x216608a84ac90af)))) (q (q (q (w 0x104c21783eb08ae 0xa34147877690b7 0xfc4070849090bb 0x218639a867690bf) (w 0x392431c21f01c9 0x219e07a88658346 0x208a434c3110799 0x1cd4424486b85a2)) (q (w 0x21b63b580e49093 0x1d82171c2e308f1 0x98c3f3486f86d2 0x21ce21180e490e3) (w 0x21d614c82910695 0xcda43bc36b0ec1 0x21d441e4879846e 0x8f243dc2df0712))) (q (q (w 0x69c23a487d8526 0x21ec43b487f8906 0x107c3b04877907a 0x1fb4239487b847a) (w 0x4641f847ed88e2 0x220e20a823c9103 0x1d02246c48d0955 0x40a442c2390912)) (q (w 0x8f2443c3eb07be 0x22261b487fd8ffa 0x1a22445c0d70465 0x8e41be488d8436) (w 0x224604380ba911f 0x224e05080a30015 0x11c244ac28f0e55 0x21ca44bc2db0902)))))) (q (q (q (q (q (w 0x14ac11e4873822a 0x1e0240ec413103a 0xa3c39b478187c6 0x226636983408e6f) (w 0x195e1e682690cad 0x1c6611d841f0e31 0x7e244dc2d1060d 0x8dc19c489d8d16)) (q (w 0x228624584aa913f 0xe941d183350d35 0x2296293855a9147 0x14b2369c6d30fd1) (w 0x60c2b845518aa2 0x22a611884ac914f 0x12b2455c2f30ef9 0x127c22a48ad83da))) (q (q (w 0x214a457c41f0972 0x392458c4ab05fa 0xbec24848b3840a 0xd0245bc4a9116b) (w 0x81c3c748b98136 0xdcc1b7823c9177 0xbec1798470917b 0x230610c80e4917f)) (q (w 0x3c407248c3842a 0x1ca617c8728918b 0x231e1a7807d0695 0x232619988490ae5) (w 0x21aa3f5c2f30fd5 0xa02465c2430e92 0x233620684070522 0x1bc08f826d0021)))) (q (q (q (w 0x47e08981048023 0x9b640383af0f2d 0x11ca3cbc2690479 0x58a0d3c1a70906) (w 0x81c459480781e2 0x23460a78458919f 0xd32469c0990171 0x15b41dd48d586d2)) (q (w 0x1ce442f874091af 0x151e2a384608e73 0x1b7606f81750db9 0x21f242fc28d0585) (w 0x21f61a8834f05ea 0x11e423881bf0365 0x236e0a680e491b3 0x77246ec2df08f1))) (q (q (w 0x44c07f48df81f6 0x7e2470c3cd07aa 0x4ac31248e38e02 0x1c040fa48e58bce) (w 0x239e1f884a88e03 0x1192474c16f0af5 0x6740e348eb833a 0x9a4130832291db)) (q (w 0x70411681ee91df 0x214a478c4ab0ed6 0xa6420548f3896a 0x57a47ac277069e) (w 0x6c1ea47018e02 0xbd41a7401b8032 0xf5247bc54305d2 0x3b431148f9876a))))) (q (q (q (q (w 0x220e370888291f7 0x12a247ec3e908a9 0x102a3cbc6750f2e 0x12e414781bd0f66) (w 0x7f420548ff8832 0xd3a1a3c4b9068e 0x12f2480c40d0976 0x2402481c4010692)) (q (w 0x240c0fe84b703fe 0x1fb42548675068e 0x23fc11e883d04d2 0x11fc239847100fe) (w 0x6ec3874347917e 0xd1c255876b0cea 0x11fc239847100fe 0x101c148840c868f))) (q (q (w 0x240615887dc91ff 0x8a481c2430549 0x2416197809104a2 0x1eca483c32f0b3d) (w 0x1fc13483f101c2 0x189a3d9c47308e2 0x167a484c6450986 0x1752484c909099a)) (q (w 0x130431648fb91f6 0x1fb419789089217 0x12ec1a388f5121b 0x22fc134823d11fe) (w 0x243e043830691eb 0x2e4274852f0b36 0x2416482804d0b2a 0x23d2063c0c70b31)))) (q (q (q (w 0x1fc07081b303fe 0x9a43d983f108e6 0xd8c1a747b388e2 0x241247ac38504ee) (w 0x102c20e80e50236 0x25410080bf0016 0x9dc47a83a3102a 0x10dc37885730e52)) (q (w 0xb2c19a8385097a 0x12a433a81bb064e 0xb7c239807f0f66 0x244011427788e2) (w 0x14c429282a7009a 0x10761938243060a 0x140c29280590545 0x182407682ad038e))) (q (q (w 0x10742e885c50c1e 0x10dc37885a103c2 0xd2413e84bd0016 0x1fc165819304e2) (w 0xab637f859284fb 0xab42ed84cd0ba9 0x90c18285350a0e 0x10dc2d0859b064e)) (q (w 0x97c135827d085a 0xb7c13b8879066e 0x22fc1658193068e 0x1ecc254867503c2) (w 0x9ae239847100fe 0x9de26684c30c89 0x243213ec90b0c4d 0x9ae45f834704d6)))))))) (q (q (q (q (q (q (q (w 0x10762f680970b79 0xd241c2887904d9 0x20e421a830d0fda 0x9b645f8471068e) (w 0xd2420282950581 0x12ec18683910fda 0xd1e13188bf08e2 0x4f22e2c263066d)) (q (w 0xf410081b301c6 0x196414a834f0816 0xb7c2e283970ae6 0x22fc239847100fe) (w 0x9ac1a384bd086e 0x7f423940e384da 0xb0414a828d0816 0x22fc07187ed065e))) (q (q (w 0x38e136826b04c6 0x6cc33a80e111cd 0x9b4135826301c6 0x38e239847100fe) (w 0x1b84100c1150951 0x4cc072823d07de 0xd243cb840d034e 0x10bc18687ed1022)) (q (w 0x1fc45f80e31082 0x1aa2071c47308e2 0x133c3224133810e 0x9b60aa840684d7) (w 0x39433a820703dd 0x1fc3b584ab0376 0x38e071847308e2 0x5940b084390209)))) (q (q (q (w 0xd1e2a082a28583 0x19aa1a4c20701c9 0x58a2a0c4730f46 0x205c12945c58866) (w 0x17ec12185f48ba3 0x45408781628cd7 0x1bfe0aa84b88d53 0x1b7621084330db9)) (q (w 0xd561aa83570b85 0x12f23cbc73508b5 0xd5c2d747b38872 0x104c22b48158bce) (w 0xa8613a82a090f3 0x1c92473c2750545 0x83c07248f585c2 0x242e21b88cc920b))) (q (q (w 0x392486c43507a5 0x9d42d1491183d6 0x16d41af86209227 0x1d441c1435586aa) (w 0xeac2eb435f8742 0x242e09b890a8ea3 0xe0a32ec4370cb9 0x1b8a48ac2370472)) (q (w 0x7b4119435586aa 0xc7c28a808c8dc7 0xad615a8754922f 0x1d5600b801d02cd) (w 0x7740ec87d70976 0x246e0ba80e49233 0x12a425582690f75 0x8e43dd84ac923b))))) (q (q (q (q (w 0x247e48e849105f6 0xb1e16382370591 0x50a164c23b0585 0x1aa4490c1670072) (w 0x248e08a810f01be 0x1f9e11c87350fcd 0x115a492c1c50e19 0x1df2493c3df0862)) (q (w 0xfc0524929870a 0x117421883f2807f 0x45422e43f388b2 0x24b639a839e9257) (w 0x24be49684bb0f2d 0x24c624581c10951 0x8f2499c2750685 0x48c34e4935857a))) (q (q (w 0x1f061c387c0926f 0xee227cc4f90771 0x1c12a45478a8e 0xfe249cc2eb0eba) (w 0x97c32a493b8256 0x1a1c0ae425f84d2 0x18b4264864a8cab 0x1a4c2fc46878d9a)) (q (w 0x10cc25e46938ec6 0x1d8e0f384ac8d9b 0x5dc49ec1e50465 0x250603f81b6927f) (w 0xb124a1c1bf08da 0x76a4a2c2390476 0x9843cf49439286 0xe40b14947863a)))) (q (q (q (w 0x76403b81b68073 0x3bc072494983ba 0x253621b84bc9297 0x59a09cc1390ce1) (w 0xbec44140398072 0x19c625686ed0952 0x220e08c811302cd 0xec24a7c3eb0dd9)) (q (w 0x25c2d648c5918a 0x254e39883a492a3 0x23ca3f5c30f0fd5 0xe2434f48f385fa) (w 0x204621788108d3f 0x1f62359c4370d65 0x10c43c047d98862 0x18ae218862a8f03))) (q (q (w 0x21e2403c439100d 0x98c4144879885e 0x4e621b81389053 0x253a464c42f1191) (w 0x10bc424494f81be 0x17c00280609093 0x244003809280bf 0x24621a881880c3)) (q (w 0x292049c237105d 0x1e5a052c005000e 0xeac1dd41818302 0xe40a681429033) (w 0x15cc3ef414d82c6 0x232e13a88ca905f 0x40a4aac14d08ad 0x18da081c1b7000e)))))) (q (q (q (q (q (w 0x5c0ee49578486 0x1ea60f187a892b3 0x7744adc0fb1239 0xf3c40b83f492bb) (w 0xe8c39583a487eb 0xb141cf472b8ea6 0x257e11c823b05ea 0x101c20280410279)) (q (w 0x202402087c2880f 0x71425440418d76 0x12a40df81da8f87 0x17462e883d49013) (w 0xff24b0c2750689 0x9d4419496384ea 0xe141a740b5816a 0x259e1c384bc92cb))) (q (q (w 0xff24b4c1ad0a81 0xdcc39845598ab2 0x25b617b849092d7 0x1ce24b7c2b10b15) (w 0xb7c28a497185fa 0x80c107886492e7 0x1024427840a92eb 0x3cc43281da909f)) (q (w 0xcbc0474977803a 0x1dc3aa800a92f3 0x256600c89588eab 0x25ee13282630959) (w 0x12460d681a30921 0xe207cc0f902d1 0x1bf4231497d829e 0x260604481da92ff)))) (q (q (q (w 0x7724c1c0fb03b1 0x23a433c1db10ce 0x22dc3b143138626 0x12f24c3c3eb130b) (w 0x22d425649898712 0x7b41f3898b8952 0x263e0f684a8931b 0x115a0e4c19d0391)) (q (w 0x24424c8c18302aa 0x12aa488c4a9131e 0x19440ae499383de 0x265e04b85b4932b) (w 0x118a4ccc0b90cca 0x14261d5893b0a12 0xf7c41a499b833a 0x118c2b18158933b))) (q (q (w 0x4ac04b85ba8ac7 0x139c34681f503ee 0xadc06b499f9332 0x117439a897b047a) (w 0x87425484b30912 0x22340c483eb0dc6 0x268e23f84a89343 0x17a42f288cb0bc5)) (q (w 0x18522f7c5eb0bde 0x2744cb48cb84ea 0x24ec39081c6932f 0x1c860ce83ab01da) (w 0x146241ac4311069 0x42c1ee828905e2 0xff4233846304b2 0x1c840ac83bb077e))))) (q (q (q (q (w 0x152c35083ab0256 0x13fc37e85030e26 0x42e076819d038e 0x26820e3c42f0e15) (w 0x21c2cd42598f1e 0x96610d82588513 0x1400c814302c9 0xf7604c85ae85e3)) (q (w 0x1992144c2890b29 0xf3a27fc15b0cc2 0x98c34f45038862 0x164153451984ba) (w 0x72a390c2430e17 0x79c0ec49a1810e 0x269e1f388ac934b 0x1ffa4d4c05909bd))) (q (q (w 0xb4447549ab8a6e 0x90c13a862e91d7 0x63a4d6c2a50546 0x132c321418f822a) (w 0x6b423a49af899e 0xd0e44e83429363 0x27444ec04f0171 0x174600d85d09367)) (q (w 0x16ca4dac3df0951 0x1e8c17349b7812e 0x248440342e788f2 0x26e607381608f47) (w 0x7e44ddc68f0179 0x120c0f584aa937b 0x270619383a6937f 0x47a4e1c5370e9d)))) (q (q (q (w 0x107c2b9411f8032 0x271e1c2834c938b 0xe824e4c3e90f2d 0x129a4e5c8210666) (w 0x21e449149cd8962 0x1c6a491c11d0866 0xa6411e49cf89c6 0x1172370c4590dc2)) (q (w 0xd8c2b949d18022 0x3ac074819493a7 0x1a0a074c1250252 0xdcc2b940eb8ae6) (w 0x6ca094c3a3074a 0x10bc22c419580fe 0x275615f83738826 0xe82370c2f90dc1))) (q (q (w 0xed41e849d78d36 0x19840ad49d9921a 0x5240a8840893b7 0x116c211883a8293) (w 0xadc49a483b88b2 0x277609581f4926b 0x1d523c3c78702c9 0x3ec46f81d90072)) (q (w 0x24740df891e81f7 0x237e0bd89228eab 0x220248cc0391231 0x220627989a304d2) (w 0x122c1f882690955 0x694406484d909a 0x104626c8410901b 0x13660de81c103b1))))))) (q (q (q (q (q (q (w 0x8f248fc0590cc9 0x9d438e492387da 0x277e07789488e3b 0x13fa4f0c2bb0d35) (w 0x238c33349e380b2 0x19c422b48e38256 0xf7c0bf87a48ce3 0x52c11349e583ce)) (q (w 0x19840af49e78406 0x59c2c946618176 0x1446121851093d3 0x38a338c3eb0ce1) (w 0x12b2071c46d08de 0x249a4f5c23d07de 0xf3a4f6c155029e 0x62433849ef88d6))) (q (q (w 0x27c61f383d28ce3 0x189a4f9c8f30955 0x9a419b49f58982 0x27de25584a905f2) (w 0x59a4fcc0590175 0x1fb20b3c17901de 0x11fc436417988fe 0x27ee027858c90db)) (q (w 0x27f632184130c79 0x186a2bec0530af9 0x234a4ffc5bd0132 0x13442fa4a019386) (w 0x13bc4694a038c12 0x3b432a8902940b 0x281e07a89488cab 0x12b2504c10d08ad)))) (q (q (q (w 0x21943d24a0b87be 0x1400380a690cb 0x283e24484aa941b 0x9522e5c5cb0c79) (w 0x28461408321000a 0xf3a280c5010399 0x284e25d811d021e 0x23322e8c4bb0ba1)) (q (w 0x120c25548cd8976 0x88c0a980b2942b 0x11c40ca8472942f 0x221644289ea832b) (w 0x23fa4cac9950775 0x11ac25447998f32 0x286606285b093d7 0x1f623dcc12b0f71))) (q (q (w 0xd5c3a74a1b883e 0x4ac2ac87bc86af 0x1bd608c86f48ab3 0x2e250ec0ed1031) (w 0x281429f4a1f812e 0x18e412c863c940b 0x2643f84a218c7e 0x26cc2c347f184ea)) (q (w 0x4ac31c49b38bd6 0x13042c44a238bda 0x19942f94a258b1e 0x1fa650287e8944f) (w 0x17b2380c12b0e01 0x25c2bb48e991d2 0x28a620e816f0af6 0x18624dbc9b70bc5))))) (q (q (q (q (w 0xeac49d49b39366 0x28ae06585989277 0x28b62ce891f0b2d 0x21a625d88690f5d) (w 0x1e02062c0c50b21 0x2742f84a2f8826 0x78c4504a318c3e 0x28d6277891e9467)) (q (w 0x28de0c380cd0dc5 0x43408c88311309 0x234a418c1e501c2 0x15d251cc5c300b2) (w 0x79434040c98192 0x28ee26685a48d03 0x1fb251ec4d91291 0xfbc19b4a3f917e))) (q (q (w 0x29064d184f3117e 0x290e2178413080d 0x77419280210e49 0xc961e089ea8043) (w 0xec24f5ca270c41 0x77c0f389690792 0x18fa1e4c1ad03b6 0x281a4b4c5f30256)) (q (w 0x81c4324a0781c2 0x3844c3486583ce 0x1fac238498783ca 0x2472513c47f09e6) (w 0x20542f2491d88fe 0x29161f186ec902b 0x1d92523c0df0312 0x179200fc01f062a)))) (q (q (q (w 0x1d8a18ac5af0132 0x136c273476587be 0x292642085a489b7 0x40e3d281031291) (w 0x1e263c486530b69 0x56a525c3ab0b45 0x29360b786738ce6 0x12f2527c4c10c35)) (q (w 0x99c0154a518876 0x25ca015c06700d6 0xf9c43440678712 0x20260f1880884cf) (w 0x3ea434c0e11319 0xfac4f240fb8872 0x246625d891892e7 0x257a4c3c259130d))) (q (q (w 0x8e44e4495f85e6 0x1fc606087f0931b 0x19c24c2c1e71309 0x1214214467184b2) (w 0x214613188508853 0xa8a4cec4311339 0x8e416442af855e 0xbd411d82828593)) (q (w 0x392141c6ef05d2 0x24f2377c2051062 0x25040104831830e 0x90c2f4402183b6) (w 0x1d4c162872a927b 0x250604d85c28e57 0x207a1b0c3610e69 0x1bba32cc3a30cb2)))))) (q (q (q (q (q (w 0x25cc25446ef829e 0x27260f381bd038a 0xc2444d82430c2d 0x294e158890293cb) (w 0x10ea52ac0590549 0xd941d14a5782ae 0x296e366859294b3 0x76c0ee81a31295)) (q (w 0x26405a4a5d840e 0x297e0ff834e816b 0x29864a4810d0205 0x277a531c19311b9) (w 0x79450349df81c2 0x299604b81f6940f 0xa92533c04f0ce5 0x204c11e4a698a4a))) (q (q (w 0x7940bb80fa9027 0x29b6420862494d7 0x29be3d281bd0205 0x16bc2bd804f11a5) (w 0x7944ef457b8bca 0x1fd63fa87a493bf 0x58a538c1930f71 0x1abc3c349219242)) (q (w 0x29ce418888c8f0f 0x166253ac4c30b55 0x29e62d58a77898a 0x1d1e0d6874703bd) (w 0x286253dc2db08e9 0x6bc17140cb8196 0x286643585a085c7 0x39253ec75f0479)))) (q (q (q (w 0xf643924a7f87da 0x290c0a581c687b3 0x5ec0778162838f 0x1fc3d647258866) (w 0xfb4013826e8f5b 0x178449d86009487 0x11e249dc5fd0bf6 0x258a03ec07b00fa)) (q (w 0x18042fb85fd0756 0x8dc20c87d29503 0x2a0e1f788548fa7 0x1e8253dc48514f5) (w 0xb8423c47a18902 0x28c47b41af835e 0xa4440f4a858012 0x21441624a878476))) (q (q (w 0x2a263bf845890a3 0xd3a0e9c1d30959 0x1c6a051c2790146 0x25c43a046eb8dd6) (w 0x8ec16e877c92e3 0x9bc08b802885bb 0x1cfc239402988b6 0x173208bc4ab0ed6)) (q (w 0x20fa137c5d90dce 0x13042f9483f87be 0x4344a74a8b8bda 0x140e4ce83df0a06) (w 0xcbc2a482db0f81 0x2a3623f88f08a93 0xb7212ec25d0639 0x4ac2d14a8f8e76))))) (q (q (q (q (w 0x131c25f86449523 0x18fc49986209527 0x25064a08620952b 0x163a54bc28f04fd) (w 0x13043214a998fe2 0x2448b4643897e 0x5fc3a58786922f 0x1e1e02680590b26)) (q (w 0x163a54dc09d0681 0x14dc54d4a9d80a2 0xfa435f4a9f8ca6 0xe6c0688783117a) (w 0x2141658a9e9543 0x23bc310831d1547 0x2fc55088bd04c2 0xd4c39a83a50f06))) (q (q (w 0x634544478386de 0x3242cf4a898432 0x2a86515859e8193 0x2a9613a809d0685) (w 0x9d4553c09b0685 0xa643b383829553 0x1602555c091075e 0x2a92556c3a5057e)) (q (w 0x2662552ca5b0256 0x265c02c86e70d1e 0x2ac625f85c0955f 0x2ace13a812b154e) (w 0x2acc55ac4bf0c79 0xd0451a853e9567 0x1fcc05f879f0596 0x2acc2a4873506be)))) (q (q (q (w 0x164c1a98915013a 0x2ab251ac3870d9a 0x16d455780bf0182 0x1b342c98a350c32) (w 0x2a943104a35870e 0xe1c1a98a350c7e 0x1ef251ac3871082 0x1ef613a86650a6e)) (q (w 0x1643de84c50bf9 0x2a9626285f68f7b 0x5b427f47bd8f7a 0x188430289690b1e) (w 0x34406780590f7a 0x10cc1d28593017e 0x7cc1a987830e6a 0xe1c420836f070e))) (q (q (w 0x8e41bd40cf946a 0x120c3da416d846e 0xd0e13a834289ff 0x3943c1c1890dc5) (w 0x14de29b89328f7b 0x2a222b7c2930add 0x1f6c2c985830866 0x24cc29f84ef123e)) (q (w 0x28d604e83530c4a 0x2a2614982990f8d 0x60c1188a1501c9 0x130c067859e942b) (w 0x1c03b8792819f 0x63406689d08f27 0x33614d82990526 0x16aa556c3eb10a9))))))))) (q (q (q (q (q (q (q (q (w 0xaec1d240cf819e 0x2ace1c388388577 0xd0a55bc2e10365 0xd0e0f986391446) (w 0x10a55cc0770ac1 0x13142ff4abb80be 0xa6c0084abd8982 0xf0c2384abf8526)) (q (w 0x29c42394ac1894e 0x156429f83a909c6 0x156604e82751266 0x4a2538c0590b25) (w 0x1d0c3714ac381a2 0x33c327474383da 0x2b06560831c819f 0x2b161c382f505fa))) (q (q (w 0x192a067c0cf0b55 0x1f943214a939526 0x18f2563c0cf065e 0x2b262e585c11552) (w 0x190c25f86cd0f8e 0x2b1c14c859d03e6 0xcbc196896b0e62 0x25ae0678353072e)) (q (w 0x1a4a563c16d0675 0x10bc3704acb92d6 0x3340648a348dc3 0xdfc30a84c10c4e) (w 0x130c17c837b0526 0x28d656580cf12d6 0x278a566c96b0b3d 0x10240b585930246)))) (q (q (q (w 0x10bc37086cd0192 0xa3c14c8293019a 0xdec566859d1476 0x33c17c896b06fe) (w 0x2b1a4b5cacb146a 0x33c17c896b0716 0xec424f847093c7 0x27d251ac7f308aa)) (q (w 0xdec14c8a351476 0x12ec186864d05f2 0x33c4b5838b13c6 0x27d651d859e93c7) (w 0x33c4b5838b0d25 0x28ee48f8614946b 0x56c27d84e10986 0x5ac0bf859300b2))) (q (q (w 0x27d406686e10192 0x278c2048123146a 0xdec32688950532 0x12ec1c5837f02da) (w 0x16ac06782f912d6 0x33e399845c819b 0x2b220b6c4330301 0x17da0c0c1f30996)) (q (w 0x17fa1bdc61f0996 0x251a363c6c7135e 0x17f2370c8ef1546 0x164c0c0891f0a6e) (w 0x6040b680d48303 0x1f9405f809d0dc2 0x1a6c1bd86c70d06 0x3341a9836d06ea))))) (q (q (q (q (w 0x232c0958aa682db 0x16da0c0c6250b6e 0x30e06585f90186 0x1852065c16d0c05) (w 0x180a0b6c61f0992 0x32e0658733870e 0x1b8244ac3870b3d 0xdb4430869b07c2)) (q (w 0x3341a986030d8e 0x202c1be43e18196 0x1b8604883af0532 0xf862ce873307c1) (w 0x223a399c42f14f9 0xbd41be488f846e 0x247e34d879f1512 0x24448f882b111d))) (q (q (w 0x180c36383750826 0x33406583e1017e 0x2461f08a2b112a 0xec423981d1022d) (w 0x13cc34d83e511de 0x2a065c47f094e 0x206c3d98abf1576 0x52c14d80d903de)) (q (w 0xdf40e08221029e 0x1dac56082e105ea 0x11fc25384f3152e 0x33404880cb0152) (w 0x1644cf411783e6 0x11cc0c986cd0b26 0x11fc08b83b10e82 0x33404880cb111e)))) (q (q (q (w 0x33404880cb0186 0x11cc1708560822f 0xf9447783b1128e 0x13cc0f9811706ee) (w 0x334048847f094e 0x17dc267861a822f 0x228c04280bf153e 0x1a6c1f4826511de)) (q (w 0xf8623f84a706a6 0x70421786e50441 0xf8444787410e6e 0x13cc41c847f03e6) (w 0x13442ff43e18596 0x2a7c30a4561899a 0x1a540428a9e8bef 0x23bc55080850bee))) (q (q (w 0xb2c1f0837506ee 0xd4c08b8839128e 0x334048847f094e 0x17e42678626822f) (w 0xc6455c867a87c3 0xf862b083e08bef 0xe1c23f84a707be 0x3940a7856e8bff)) (q (w 0x202c239837d0376 0x223c2ff83b10e82 0x12ec23f876b09e6 0x156430a45ff870e) (w 0x6ec43146958c4a 0xddc1f283b108e6 0x129c279876b0bfe 0x45c066809108fe)))))) (q (q (q (q (q (w 0xa3c39b8a1087cb 0x1b840e080e50dca 0x11fc3b584f3111e 0xf822ffc3870976) (w 0xf942ff837707d2 0x129c08b83870bee 0x7cc048847f09e6 0x15645104091819a)) (q (w 0x1a54264861f0992 0x10f4257869b022f 0x33404886cd0b26 0x4ac0fd43e586a6) (w 0x14fc27784e31366 0xd060f9809d0682 0x265c4cc868f03f5 0x1641a086190256))) (q (q (w 0x223c34180bf01a6 0x11c40c982cb07ca 0x164c3f283b108e6 0x7ee04883530d9a) (w 0x3340fd869b0d9d 0x1566095878487cb 0x17de31e84c70c71 0x17fe30f84c70c35)) (q (w 0xec43a68ab708e1 0xec234ac7b3097a 0x8e411b84711026 0xea42ac85929027) (w 0x138c05584730e9a 0x17fc04e8a9b0a7e 0x12f42fb88130596 0x8741a981fb07ca)))) (q (q (q (w 0x15ba055c091019a 0x22620fdc431114e 0x18921f2c059013a 0x164c09585cb0992) (w 0x60c22e455983e6 0x2ae0cd80aa8e9b 0x205c191801d11c1 0x10d621a83af0496)) (q (w 0x18c215dc0d30575 0x1632409c635098e 0x206e2d284c70562 0x2f42758525054a) (w 0x21411f809d00b2 0x1992415c31f063a 0x2a6c29f84ef0f16 0xaec41582cb00b2))) (q (q (w 0x1b3c2ff83750d36 0x2ac4a685931082 0x2ae066809106a6 0xc841e183cb12a9) (w 0x29ec0de81b300ee 0x5fc2b7837d0ece 0xdf21e1c3870976 0x45c242848703f6)) (q (w 0xd4c1e181fb8b26 0x7cc21e8387095e 0x23643c984788787 0x223c0f983c30762) (w 0x5fc0fd43c3870e 0xdf4149856f14fa 0x12bc1a983c305ea 0x223c06684bb0122))))) (q (q (q (q (w 0x7ee21e80ab070e 0x29ec10b87930365 0x1b84544837d05ea 0x33404881f303f6) (w 0x1b3c0558387111e 0x24410e80ab070e 0x13242d441fb819a 0x29ac44643c38b3e)) (q (w 0x15bc1be87670762 0xf2e1c384bb02fe 0xf2c2c9819b022d 0xe1c06684af06a6) (w 0x13845164117887a 0x2740fb43cb83e6 0x164c1e5850f02da 0x79408980bf1232))) (q (q (w 0x22340c988790d02 0xdf41648a7b031a 0x1b8454484130f8e 0xe1c44780cd022e) (w 0x2ac1c380910d9e 0x334048821d03f6 0x11fc3b5888c8157 0x24606680910156)) (q (w 0xcea055c32d0d35 0x24405582f9111e 0xdd43014117819a 0x17f20b6c117019a) (w 0x87408b41fb89a2 0xd0208bc16d019a 0x44406180d900de 0x53c366859303ba)))) (q (q (q (w 0x33c11081b3094a 0x6f416587eb05c2 0xec435b84710326 0xcc40f983530fb2) (w 0xa6414980cd08fe 0xcbc17c837d0536 0x241c2b08091022e 0x1582067c091022e)) (q (w 0xc3423883b10fb2 0xdf414c8293019e 0xcbc23f82f9120e 0x33e0668091022e) (w 0x13342de809b0685 0xec4513895c8223 0x85c34a87b303ce 0x24420b6c47f04b2))) (q (q (w 0x3941d8822187ce 0x5b418684710677 0x85c10d81110b26 0xd4c48380cf04b2) (w 0x45c066847f03e6 0x3341bb859d0122 0x33e04881170662 0x6f423a830d1081)) (q (w 0x10bc1f586e501ca 0x241c2b0847f0cee 0x5b626685bc8223 0x4441a0c25913e9) (w 0xdf4149828f065e 0x45c066832f05f2 0xcc41bb80cf0122 0x2460668091022e))))))) (q (q (q (q (q (q (w 0x1afc32584cb0c09 0x33e3f2879e819b 0x170c31f89c31471 0x2a2439888468223) (w 0x2442cb4117870e 0xe1c17a87c88687 0xf2e50287fe86ef 0x44402c84bf0b82)) (q (w 0x117234ac0bf090f 0x16a235fc3f30f3a 0x1e2c2434793897e 0xb2c34a86bf031a) (w 0xe0c3df82930532 0x1f943ac859306ee 0x12f448a83530d9a 0x121e1bf8387019a))) (q (q (w 0x121c321c6431525 0x234c2c844878b3a 0x245408b86428d2b 0x121e2438aab06fe) (w 0x15ea35fcaa50c41 0x17942f985af1356 0x1d8c1f588648af7 0x9d43ff85ba8f3b)) (q (w 0x13bc34a47c7867e 0x4443e3853f0f93 0x1b342c980590b3a 0x1fcc05f87c10596) (w 0xd4c2a4873506be 0xdfc1978387122a 0x13042de47c7890e 0x164c55e81108fe7)))) (q (q (q (w 0x1f1c1c383530f66 0x44635f837f017e 0x5841f881d30581 0xc8c113814f01be) (w 0x29c12a8037007a 0xe1c54589e7141a 0x120c1c38a51065e 0xb84197874108da)) (q (w 0x245404881110f82 0xde3e3837f090e 0xf61978ac50f41 0x44631c89ff0da5) (w 0x4420e9ca4f0c41 0x13042de858900a2 0x18fc54c8644844f 0x34c0e982270b86))) (q (q (w 0xf41af80bf006e 0xcbc1c389150f8e 0x210401bc37f090e 0x15e201ec37f070e) (w 0x279a0e9c58501da 0x17ca053c13b014e 0x24405385e1098a 0x163c04c8a4c814f)) (q (w 0x169426086210b86 0x164c05380d300b2 0x101420584370246 0x1d04241846d08d2) (w 0xd7c14c80bf007a 0xddc17087370706 0xcbc01b8aab0f82 0x24541bf8387090e))))) (q (q (q (q (w 0x10c406f8a44806f 0x29e29b80b8807b 0x1a0a113c43312cd 0xe1c19788bd0162) (w 0xdc06686930583 0x17cc25f85f0819b 0x334104809106ef 0x29d42cf40cd806e)) (q (w 0xdc06682c10707 0xb060cd878c819b 0x26c407a831903bd 0x10e407889f087e3) (w 0x93c07e83d48817 0x43c1e944698872 0x2af41358604821f 0xdc2cb8209019a))) (q (q (w 0xa3c35940378122 0xbe43cf40cd8532 0xbf44d8426b85ea 0x1dac4c943d385ea) (w 0xbf617a82fd10fe 0x1f9212fc25f0869 0x28042fe4435870e 0x280431e44878b62)) (q (w 0x16424384cb0b82 0x1a0c05f859306f6 0x89c05583870d36 0x180c363803706a6) (w 0x1ecc12f823c844f 0x1b84405838706e2 0x218212fc037075e 0x45c106821114fe)))) (q (q (q (w 0x97c363803706da 0x45e3018343044e 0xdc08b82130685 0x176c4808578822f) (w 0xd0c1058116844f 0xcbc0654117806e 0xdee08a88808197 0x189431387f10b05)) (q (w 0x121e2b086150b6e 0x1bc008811b1345 0x39406c837b090e 0xdf410882930536) (w 0x1ecc1d8880b034e 0x45c06583430d9a 0xbe417e4011806e 0xfac49589a2834f))) (q (q (w 0x1bc24342fd81ca 0xf9c4d1818f0236 0x1c4452880d981b2 0x844149829b05fa) (w 0x69c1be84b7041a 0xdc08b80cb0686 0x102c06c40118022 0xc3418884710762)) (q (w 0xa6c07282fd0ed6 0x12dc10682110526 0xe1c23f81a706fa 0xdc08b83430022) (w 0x99447888a28023 0x11fc197869b094e 0x17e2065c037022e 0xfac22a40d98e4e)))))) (q (q (q (q (q (w 0x158406c418f885e 0xa4c072876b031e 0xdf425b820d0422 0xd0c065888f04d6) (w 0x45c008825f08fe 0xc3433d40cb806e 0x3940fe876b01b3 0x834108828f0812)) (q (w 0x12ec23f837d096e 0x1dac387418f870e 0x63c17a82f910fe 0x11fc1a180110196) (w 0xd0c1058037022e 0xdc1a18213006e 0x9d41a3833e8023 0xb043ac86c68197))) (q (q (w 0x45e1a18011097a 0xfc20c7c3b10581 0x63c106870f096a 0x441a18037022e) (w 0x77c0798746831f 0x83409d80e50ede 0xa6414780cd0812 0x8441e986e106fa)) (q (w 0xe1c25d80370022 0x63c1a181170426 0x82c1a140cd806e 0x76a066c037019a) (w 0x8443d484f30fd6 0xd0c23f81ad1362 0x4601b8011019a 0x443cf826b1271)))) (q (q (q (w 0x33600b80f8806f 0x192207cc4bb12f9 0x1334261864104b2 0x63e39d8036822f) (w 0x12320d3c3eb1159 0x22dc0d341df83d6 0x96407083eb03da 0x24bc4e2845c841b)) (q (w 0x45439f425f8e6a 0x26d422d89110f52 0x108c20a83b107be 0x13142d542658eb2) (w 0xcd443d8a7884d7 0xa7401a84088537 0x184011800b04f6 0x6940d4810100be))) (q (q (w 0x5fc0c1802d01ca 0xfac128829b031a 0x11643ec84550762 0x1cd42b9875904ca) (w 0xcd4197847508e2 0x6a612185a0806b 0x48c2048271054e 0x14c427e852502b6)) (q (w 0x166c02c83070a6a 0x5fc4b985930512 0x9960b5832f064e 0x9ee30984c50be9) (w 0x18dc14dc51b0609 0xa6c2fd42c192ae 0x9ec16084c50cd6 0x10541eb845904ca))))) (q (q (q (q (w 0xcbc19383b11192 0x15cc39a87590752 0x108c4888a7884cb 0x15cc13287d907be) (w 0xcd443d846f0e6a 0x20fa132c0350596 0x12f214dc32f0862 0x9943f682c1870a)) (q (w 0x108c22e42fd865e 0x2ea1a1c2310f1e 0x14d4026837d89de 0xa2403083070046) (w 0xd0c13d81ef0236 0x2fc2b980a30016 0x19d437887350746 0xe1419384a50376))) (q (q (w 0xd0e19a832f04a2 0xf4e2ef84c50b9d 0x6f407282070365 0x18dc26285fa87e3) (w 0x11be36a83048817 0x11bc4ab84c50cd5 0x9ec1e9840b01da 0x12a41eb83eb07e2)) (q (w 0x10cc19783270686 0x6a43a483048687 0x277434780b887e3 0xfc42f1860d136e) (w 0x1640a9829d04e2 0x111405f80d101ca 0x1cd42b9882107d6 0x69453c81e70952)))) (q (q (q (w 0x10cc2c983430f1a 0xe1414d82fd085e 0x11cc3f6819300fe 0xc9c01a82cb04ca) (w 0xd619a887b065e 0x1402132c17f0b25 0x6242cc429b81da 0x120c135c26b01ca)) (q (w 0x21ec01a849f0dda 0x15cc36d8431066a 0xd424f84310e6a 0x1154211826a85fb) (w 0x9ae39a85730f2e 0x168a1a1c4230e99 0x21d42c8859d0fd2 0x11b4072818908ba))) (q (q (w 0x108e1a185ab00b2 0xc1c04283c90511 0x25405c84e90a5e 0x8941ed82e7069e) (w 0x10cc25d845d0522 0x11e42b882cb0686 0x12ec1d884830846 0x3442cd834300b2)) (q (w 0x29e405f84330b26 0x12ec39a85731042 0xcbc19382fd04d6 0x127c241833510f6) (w 0xd424f88c9006a 0x9ae39a83a6806b 0xb9e4c683e91151 0x8f420a8a1508b1)))))))) (q (q (q (q (q (q (q (w 0x10bc135873505ce 0x60c41d426b834e 0xbf628f87ec85cf 0xbf41d884ff01c9) (w 0x24b43bb838505ce 0x128411942e78e6a 0xd0e0c183951322 0xd413581a705cd)) (q (w 0x9ac25d892c84d7 0x19fc43d426b806a 0x1bdc25642e788fe 0x23f41f48151094e) (w 0x21cc22a4151931a 0x54411e892f095a 0x26521e4c39f0976 0x1fd402c83d301da))) (q (q (w 0x20ec0b581750b26 0x12ec1d480e508d6 0x20ea1e9c40b0906 0x12841e982fd029e) (w 0xf241eb83eb07be 0x12ec1c282e70906 0x9ac39a8777073e 0x13e415343c9806a)) (q (w 0xb2c18543d38486 0x1ea40dd84750512 0x1641e943db81ca 0x5d40a4859304e2) (w 0xee42a6853307b6 0xec420a84590486 0x1fb420583d70752 0x1ed4253876b0956)))) (q (q (q (w 0x12ec0a8823d0792 0x1ddc13d839f070a 0xd413582e70e6a 0x10840e0886c806b) (w 0x8b453c41498ec2 0x120425583a70292 0x1e220a4c0350666 0xbfc165857b1066)) (q (w 0x4e43c380810b26 0x102413882810012 0x6543c5814b0762 0x39414482070432) (w 0xaa411d8385072a 0x77c3ef84bd057e 0x8e42a4876b0fee 0x1d8425384530892))) (q (q (w 0xccc24081490f2a 0x1e543b08a79006a 0xd419984810292 0x39c4f440358b4e) (w 0x240c1de804d00b2 0x90c15485250a96 0x4e6240876a8103 0xc2a0a4c73d08b9)) (q (w 0x1dfc22e426b8d4a 0x54213dc0df022a 0x1d6439a869b0ae6 0xdb41b883650fda) (w 0xfa434d415188fe 0x11fc0a8832f094e 0x182c09985d682a3 0xe1411686828267))))) (q (q (q (q (w 0x54453c83e9095a 0x2452173c5a7006a 0x120c0d382e71182 0x54453c83e9094e) (w 0x13e2173c5a7006a 0x16409989030486 0xe343c586cd0b26 0x105c22c82a9057e)) (q (w 0x166c1eb81e10326 0x12ac23a83a90762 0xbd43b387df094e 0x60c24087f706de) (w 0x69c4df80e50022 0xd42d3815114f2 0x3940c1856f047a 0x29e44df82e7034e))) (q (q (w 0x1cec2d3803502a2 0x16ba099c2e7006a 0xdbe2f285eb1402 0x7e41f2812b0c31) (w 0x139c23c868d0596 0x267c4cb89990326 0x2fc103805906de 0x4417e821906be)) (q (w 0x10cc3b385930e76 0x4cc25d842f0eb2 0x29e41a981a705ce 0x4ce2d3803502a2) (w 0x120c251851d01c9 0x12f43ac87830fda 0xccc2d3815114f2 0x4cc1c58399065e)))) (q (q (q (w 0x4cc19a8729006a 0x211439d4035806a 0xd422f825913a6 0xe7c11d87b68267) (w 0x5461c2842f125a 0xfc20d3c22f08b9 0x1c6c49e42e78606 0x184011889304de)) (q (w 0x2543b987a50202 0x14bc18382cb0ee2 0x2ec27384e90d1a 0x164c22f820d05ce) (w 0xc241be853480c3 0xb9e4328a6e84df 0xb9c144806104dd 0x12942cd845f041a))) (q (q (w 0x34402f8059034e 0x1de432c802d017e 0x9c414882790566 0xcd440f8251105a) (w 0x5441938333065e 0x10cc10685930266 0xd422f842f0862 0x2ea016c2c1070a)) (q (w 0x6408240618d92 0x18603089028267 0x5462cd82890b42 0x1f7c3d281bf0205) (w 0x1ec2081c1e70eca 0xed407e805d122e 0x105c1a185c502ca 0x1ed407288db05ee)))))) (q (q (q (q (q (w 0x1e5c15f857303be 0x21a4493845b052a 0x3f64c6825907be 0x5940a588cf05e1) (w 0x253c07e81050032 0x233c0a141a784b2 0x69c01c81630296 0x1f2a0d3c259129e)) (q (w 0x22e20efc2b3089e 0x12aa128c1f90d16 0x71442082c18726 0x96411980d1044a) (w 0xd422f81a7026e 0x64106810485cf 0x1e3c17385c502ca 0xb9e01a845f01fa))) (q (q (w 0x47e2e2811f02c9 0xb9c20b813108ae 0xd422f80fd034e 0x115c1d981de81fb) (w 0x105c0d3c459124e 0x77e016803508be 0x259c02c878b02a1 0x164c22c82bf0552)) (q (w 0x77c1da899d0432 0x37c07e803508be 0x9d44d6860c82a3 0x185c481860683bf) (w 0x542173c2a303be 0x27cc1cf415182aa 0x117c106834885e3 0xa24193810285fb)))) (q (q (q (w 0x14d2181c30b060a 0x15ec04e83030cb6 0x117c106825905a2 0x1640d4859d02ae) (w 0x1e4217ec2fd0b36 0x256402e8009036e 0x39410380fd0e2e 0x2fc17e859302fe)) (q (w 0x83401680d301a2 0xb0436641b788be 0x40c21981b7038a 0x79c01a845f0eca) (w 0x40e06882590e06 0x1f920dbc02d0b39 0xf72081c1030726 0xf3217ec0b70ca6))) (q (q (w 0xc9c11f87b50ff2 0x1bf4297889b0616 0xa2417e84e709d2 0xc0421883df0206) (w 0xd416880bf01a2 0x90c3ff85b88207 0x14bc18582d112ae 0xbf427384e90d7a)) (q (w 0xd412c82d10206 0x1512081c0bf01a2 0x1ffc0c9853f09c6 0x79c2c885ab03b6) (w 0x40c04282890b2e 0x34418081b705a2 0x166c081c259006a 0x79c4a187de836f))))) (q (q (q (q (w 0xc1e01b892c8607 0x12b425583df05ee 0xcbc12c8845070e 0xc1e1c383068687) (w 0x29a427586650af5 0x112407e859300b2 0xc1c17a87770552 0x8c44b687b5094e)) (q (w 0xb2c181834303d6 0xc8c18f8845047e 0x2fc0db8387065e 0xb412c80d301a2) (w 0x2da07ec03508be 0x5443c741b789b6 0x129c255844908a6 0xbd417b87770fbe))) (q (q (w 0x1fac03c82ed05d6 0x3f401a845f005a 0x21143f2825481fb 0x9641c38515063a) (w 0x40c2cd803508be 0x544197859a82a3 0xb42ce80fd0206 0x81c4c388b281fb)) (q (w 0x117c10688ce8207 0xf2a07ec0fd006a 0x186c2de860f05a2 0x14403041518982) (w 0x1844320863312de 0x14405d40618b16 0x8c61b28828841b 0x286a0e1c1c303dd)))) (q (q (q (w 0x82c37742558566 0xbb64ed80ba85d7 0xf6217ac42111a1 0x3a40ae4303800e) (w 0x132408b864681d3 0xc1e1a38344822f 0xd0e48186ab10d5 0xd1e513887709e5)) (q (w 0x69e1c284bb034d 0xd7e15e82b71111 0x12ec1f5820108b5 0x21241f1873286fb) (w 0xf2611b823b0566 0x29521e5c92310c1 0x70425543d3847e 0x1bac47543d98916))) (q (q (w 0x166426785a487b7 0xdf41c8876a87bb 0x115c1c8885886fb 0xf9625d83eb08aa) (w 0xf621f8c4cb0b51 0x12cc1be80e50ae6 0x16641f88155083e 0x1c54072437d8d0a)) (q (w 0xe2c1ec80e48813 0xae43fe44098812 0x102417a838d0566 0x16641f884bb07ca) (w 0x133c2d2837d0d0a 0x8321beca790b32 0x12f21f2c0510d96 0x42c2e7440986fa))))))) (q (q (q (q (q (q (w 0x102e2fd85fd0c02 0x1894314810b0ba9 0x1344205410b8c46 0x1c4453c410b8216) (w 0xfc61f885988817 0x16dc168809b04a1 0x102a128c4d10c52 0x13442fd442387d6)) (q (w 0x2a9c2d844498c46 0x7ec312425184a2 0xeac268862883f7 0x4ac22483f91276) (w 0x173a1fcc69103f6 0x1802227c5d509a2 0x2e2237c62909a2 0xdf43f24481818e))) (q (q (w 0x42e3d4810a890f 0x26c2ad853d1265 0x60426885b11502 0x29e441e809106f2) (w 0x4ac1a986970c06 0xb54001409183f6 0xc140848055001e 0x14bc2b6866702b2)) (q (w 0xfe42ae855709fa 0x10f430184950256 0x11bc1d581f307c2 0xe224824303f6) (w 0x1fec237847f147d 0x180c1938a790d2e 0x12c4416400f9406 0x7a433a405588fe)))) (q (q (q (w 0x11c40dd807f01ca 0x42c3018a790d6e 0x180c24a84a903c2 0x1d642178431087a) (w 0x1a441f084330b26 0x10bc25b882c8217 0x6061be8a7907c2 0x14d428382ad089d)) (q (w 0x1e340c982cb060a 0x7840c086b708e2 0x108402a84a90216 0x180c1938a7906fa) (w 0x90c2198759085e 0xf8421884491406 0x180c100840a80ab 0x11fc25a882c8303))) (q (q (w 0x180c53c837d0302 0x42a0ddc3e1085e 0xc23f8201829e 0x11740b581bb0d22) (w 0xcc4501800f00aa 0x8dc11c825704d2 0x1d64301832714f2 0x10bc0fd84310892)) (q (w 0xf8420484330b26 0x1bfc222810a8007 0xf8453c83690972 0x20f4048883680ab) (w 0x180c53c8055001e 0x7ec21884490eb2 0xf842198593085e 0x1fd422740558d22))))) (q (q (q (q (w 0x266c284845d0326 0x128c11e846f083e 0x11ec244847f093e 0x180c53c869100aa) (w 0x10bc0fd84310892 0xf8420484330b26 0x90428b40558006 0x5741df812d00ae)) (q (w 0xb3c27e856d02b2 0xfdc2b2855d0aae 0x19ca085c3ab04ea 0x30c0058059001a) (w 0x1c4404a80a1020e 0xda405181410426 0x67c0cb810b0d2e 0xa1421781fb06fa))) (q (q (w 0x1124076816b14f2 0xf8421985930862 0xefc14f83f6801b 0x13f42a5871302ba) (w 0x34231856b0ace 0x164c3fa844f01da 0x10c422483ab0866 0x5ac1f0842f03f6)) (q (w 0x1a5c1b48a5e801b 0x1c4c1fb827104ea 0x340c984630ace 0x11bc20f83ab08ba) (w 0x11fc24f84a3047a 0x29e41be847b0912 0x7ec21884490c06 0xc1f08409085e)))) (q (q (q (w 0x112c0c0400d80aa 0x108c22e40a187c2 0x22aa051c3e10c06 0x20f411e800f05f2) (w 0x3405080a3083e 0x29e41be800300aa 0x10c422487590c06 0xf84204842f03f6)) (q (w 0x280c0bc82508007 0x1a5c095809104ea 0xd4c1bc836b0d22 0x9a425c80a3047a) (w 0x1d64301845d093e 0x10bc0fd84310892 0x14ac1f084330b26 0x29e42048003081e))) (q (q (w 0x112c0508200801b 0x6742b1405587c2 0x2984227409181da 0x164c348812b0122) (w 0x112423783ab02d6 0x15f426885828123 0x13f40ad80a180a6 0x64c3e884630ad6)) (q (w 0x1ab2051c16b07c2 0x1a5c1658a030662 0x258c230851104e2 0x1c7c37e856d07fa) (w 0x3b40ac84f509ee 0xdf405187f5089e 0x11ec0b584330b26 0x11bc1d584a30916)))))) (q (q (q (q (q (w 0x29e4006805508fe 0x7ec21884490c06 0x28e1f08409085e 0x15c41e86551405) (w 0x104437d82850516 0x11842318071032e 0xeac0b5843d095e 0x164c093844908de)) (q (w 0x8440728107089e 0x11fc25180910146 0x10cc21781fb08f6 0x15424583e10862) (w 0x180c2048003001a 0x2840ae400394f2 0x62c001856b09fa 0x113c10880ed01ca))) (q (q (w 0x2440b585930892 0x180c245847f0946 0x3402a847b14f2 0x10c4219842f03f6) (w 0x27e2001c40907c2 0x39c0ee8085018e 0x13f427780a102ba 0x64c3e884630ad6)) (q (w 0x11bc1d580030fea 0x11ec245847f0946 0x164c006816b00aa 0x10bc219844903f6) (w 0x180c53c84090862 0x1134204400387c2 0x1a5a006c00307c2 0xd7c224846f0686)))) (q (q (q (w 0x180c53c89270ec2 0x112202ac2a907c2 0xea40078057907e 0xa8c290871f07ee) (w 0x7ec154869704ea 0x103c53c82b7103a 0xcac5018055088e 0x19340068603126a)) (q (w 0x1df400183e1064e 0x24d415b82f3103a 0x19341f08a7906fa 0x13bc240400f8006) (w 0x11ec1d584610ad6 0x12e40fd82cb012a 0xdf4408834b10fa 0x11bc161829510be))) (q (q (w 0x29e41f082c910f6 0x22941fe40558c06 0xeac13a812b0546 0x29e434881c703f6) (w 0x1202048c15707c2 0x48c0c98203012a 0x1c7c37e83fd08c6 0xa8c294852109de)) (q (w 0x21e40fd83ab04ea 0x24425c847b093e 0x11241d980550d2e 0x21ec14a846f124e) (w 0x3400782c90586 0xaa41f0860314f2 0x3600182630c9a 0x103c22387fb00ad))))) (q (q (q (q (w 0x7ec1958a03064e 0xadc40e877d0d2e 0x11c4237837d0c9a 0xc49a82f305f6) (w 0x14ac53c860307c2 0xf8453c8003126a 0x3c24383b0801f 0x284007c2b7103a)) (q (w 0xc1f08a79001a 0xc0078a78801b 0x24c4072400f87c2 0x29e4229817502f6) (w 0x20da02ac3e10c06 0xa5402a8457093e 0x164c219800f0586 0xc3268263001a))) (q (q (w 0xe53c860307c2 0x29e41be85130979 0xccc1f8400d8006 0xd94416400f8006) (w 0x15e1b8871880ab 0x246001857307e1 0x1bf42308a4b0b41 0x166c1688a190a5a)) (q (w 0xeac4bf852c8143 0x1dc4303861913ca 0x77441281ff010a 0x64c072810d147a) (w 0x9ba051c14f0fea 0x28c2c980590512 0x97c45180bf0142 0x20dc23d84a3093e)))) (q (w 0x1c5400688af0866 0x29e412a841f06e2 0x169c1f8832f0122 0xdf4193800f0006) (w 0xfc4197859b0486 0x24412a85a10006 0x3e00183f114f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15034163392),(6,132505715482816),(7,1090003616680059072),(8,133605495619799),(13,1071983720074961031),(15,14564253847),(16,4908912643605091443856000754811030),(19,954875282531164297),(20,4888650044064419881129710902706310),(21,53198934889708114599313542),(22,1121528813467689153),(24,128451098641342737766514699),(26,136905372737650),(27,69521425977625283500105928),(28,1071953480082833547),(30,9298244509318174343337),(31,914332989407846546),(32,73450951463264431780536494),(42,5132048863433349223520209932550348),(43,9335169527061703041229),(47,11678122127),(48,599235523049767054200797397014),(51,1094495120471548039),(62,133605830647955),(64,128457149925582521682944087),(73,76473487400253688167137481),(82,102265051635847),(83,3948017612969488891918),(84,119859250954395),(85,1139534415615697111),(90,32342123342418309883805710),(97,123158188490785),(98,10469777441),(100,15033565217),(101,3948017612972844777486),(102,8781474434036232544391),(103,8892330561406966055112),(108,76473745663671322218782898),(110,36573880323514957748928556),(113,9187573052623585460403),(116,747733617413580559899878055950),(117,75264524615086169770238112),(124,1004398935782244491),(125,1040432681274704047),(126,1121528813467476129),(129,9187568552321285054647),(132,891425031574052344718489616454),(135,8781695141206178603177),(136,39881586497183740525574657474623152142),(139,133053859905633),(143,596759038619039029267589882026),(148,9187491980683265704093),(153,1035927981128999055),(156,1121529912375287977),(164,596758434119136660111943450804),(166,71939831077705953421156518),(168,594277113210060623058353520654),(179,8781474434036165386382),(182,131951865110556),(199,69521536662594974652227784),(200,72542670448848202592682128),(202,9003105606937009897652),(205,16645005533),(211,616567288468599684212614488240),(212,15435751495),(215,1094498968694874259),(219,265735469906739222),(225,1103487474238668968),(227,9335137998015013798062),(228,11437499272096421175318),(233,8486322008206566809616),(239,827014676889547573699134709774),(262,157232310435857),(272,9187577554022981533865),(275,72542264440277413631623194),(280,626470808192523857961066045641),(282,216059672625224),(300,139104932995265),(302,8191327264458147504329),(306,132504104607790),(307,9187519004481060266153),(309,1292580927314640918),(310,1071985919098462378),(315,16913399905),(317,623994626214584623076549796009),(318,138554573062240),(321,599233709365912283561411625098),(324,14362787863),(333,31131869222130632009891854),(336,1504261105521393734),(343,1504255606821888014),(346,123709286916241),(349,8302034751047320739985),(352,9187577550726460014753),(355,131956429430928),(358,27506272503542194532073478),(363,34457559077345613054541842),(366,8966171584196203208917),(369,1094498968963309715),(371,100953940049995807582715918),(373,1121502422638190769),(374,1771099123350495215630),(376,75264561508574317994705080),(378,1139543212849496237),(382,10552375365460568571926),(385,69521425950584441463292051),(387,3357676760570014154766),(393,1004422024049868934),(394,981886983817609243),(402,75264598465117808737321139),(413,75264635336085756714582188),(416,139104932856001),(417,34760417753075723381899278),(419,76473745663672971351752855),(420,106115422912680),(426,1135030266030686301),(427,1558304301452582941),(432,1085491220087267537),(436,139103053766856),(439,579421831705618373486062075918),(441,1139543212648169648),(443,138555109621818),(445,76473745663680668939722921),(446,1827008),(447,1135030266232520860),(448,8966117539351138853014),(449,2064608),(481,2031840),(484,76473708761182573151494313),(485,76473450479738445022986409),(489,183631797157935),(492,139104932790453),(493,35063091929836598069747738),(494,1966272),(498,360326455244275729),(504,2031808),(505,74962293209714411527602344),(506,74962256325246109491724454),(515,71939794188743396533059756),(526,1080966175620202523),(532,76473524289237686672859340),(534,623994324130717185556325417147),(538,132506655138007),(564,1040455773166362759),(583,136355885244595),(584,9298262511619103187123),(617,213856219643910),(618,71939720181062681064751242),(619,3187043),(620,12282405030),(621,157783878352922),(622,3449143),(623,1771099121151471960078),(624,3514655),(626,3187015),(630,869293696008708268),(631,3547423),(632,1918659564040838266886),(633,1139547611231617208),(638,3547439),(640,16624574905800796888285198),(641,5111783787106347402141422176354478),(642,2810167),(643,3547447),(648,13208332681419566800943),(652,1094495120404390089),(654,106115221528736),(658,3481935),(659,3514703),(661,139104060383445),(663,3449175),(672,9298276039463032791218),(673,8191340772507713495179),(675,35063091988392191936053318),(677,3481959),(680,1544798451580813394),(681,76473450493254742402875596),(682,2973999),(684,9150639026029722034219),(687,9335169527061367455961),(690,35063092006408789468790858),(692,35063091961364546388115530),(694,3449191),(697,136904298930380),(701,5111707018198156017429247556968480),(738,1085464278964977830),(741,9150639005139001606187),(744,8523413698179507732623),(759,4908922549543368172693783256186894),(763,136355549888618),(767,136355549757530),(789,1085494517078286505),(801,16913465584),(807,1966205),(808,2941231),(810,31133049948863736691679246),(811,74962256325246109492125894),(814,1058448728514674830),(815,11142297321521979711530),(816,1734183115005916004366),(817,101167351095319),(820,1094477525801844870),(822,1094495120404332698),(823,72846562326922064265871494),(824,75264524673617020665036969),(827,1139543212648366288),(828,1139534415481012378),(830,86319984803898),(832,1085473625350676640),(833,8892344075504450085024),(834,1835200),(835,16913465568),(836,139101174333608),(838,3416379),(839,2580767),(842,1288115261442097166),(843,123159933616218),(844,76169447916704787734986908),(845,139103322218696),(846,8781690611216795689130),(847,1094495120471548102),(848,3481903),(849,76472860111866094232944800),(851,3247018808625516986390),(852,1071958427885191337),(853,2810191),(855,106114953126063),(856,213310893555784),(858,2176963526167573512214),(859,1139547611231699122),(860,842273747645841542),(861,1094504467595583658),(862,3416411),(864,76473745654665222811222200),(865,9298280537558256320614),(866,1139547611231748312),(868,2744607),(870,16175055023),(871,16644964576),(872,139101174399144),(875,2064624),(876,8634085096041432768608),(878,9335169526511208620205),(879,1035930179346415643),(881,1121502421899878560),(882,130857655943341),(883,1414189110826229786),(884,3449203),(886,76171219038350535755694252),(887,9298280515572252205233),(888,1035929631336022183),(889,8486484158686758821927),(890,128105185681579),(892,16040878255),(895,139104597278893),(896,3947868971642804027406),(898,102261762416683),(899,1071985919098314891),(900,1071985919098216587),(901,183623408468015),(902,1139544862318485724),(904,16980074664),(905,3481963),(907,130853629173902),(908,9335169527061703000269),(909,1414193508872806426),(910,13355929156955450859567),(911,3416427),(912,1504258906229653551),(913,102266796662930),(914,1085468127255675049),(917,614090803336760244048189718672),(918,8929296117045168758982),(919,74962293218737005958660296),(920,123709622509772),(922,132506252378321),(924,623997044361407791259610415304),(925,123709890977992),(929,1121515067424448672),(930,9335151511563212128460),(933,106115020226720),(935,1558304301117038621),(936,8486321992267675230262),(937,9150598492536249622688),(938,623997044361407791257462661287),(939,8966176068551893532811),(940,16175194339),(941,1013431976714641568),(942,73148203422957272563351750),(943,626472622171621152804904214728),(944,1139547611231781084),(945,1121523865061171383),(946,9187564043225643098295),(947,133605831188693),(948,1121530462063894697),(949,136905573990569),(950,968374535333232778),(952,999919527894032538),(954,1094498968359362743),(955,1121520017039089872),(956,8302034753246612430993),(957,9187491980683735875734),(958,8634076146574324023500),(959,1135037413930541228),(960,1085497268072095913),(961,1121528811319795872),(962,3948044635120968810538),(964,10552519480646496944150),(965,10470162465),(966,1099011914909311159),(967,136902151184556),(969,2031741),(970,9187577559523492823249),(971,8892402627797768110256),(972,601710798849949524908637053062),(973,106113609965617),(974,616566985831226315848868618414),(975,8486502191785355919560),(977,4827792911429812183138106617438374),(978,8486331036855090659496),(979,1288077325875019802),(981,869295345343209638),(982,116010826260627),(983,9187550532427432263849),(985,15503966383),(988,11585037213481465954351),(989,1080992019110232231),(990,9187564022332506079392),(991,9298276039463033012434),(993,136904768422069),(994,1121528814004240556),(996,1950144406665560078),(997,8781713157805590659276),(998,1139544312227045589),(999,1085473625149415592),(1001,1139544861915750605),(1002,98417969029258),(1003,98416425255046),(1005,157232310468625),(1006,360326455244308497),(1007,1121530462130938039),(1008,360328654267564046),(1009,333304857480085518),(1010,16175128798),(1011,9298244509318174744777),(1015,1121524415823511724),(1017,131951865339932),(1018,8486331036855090684078),(1023,1558314196654506013),(1024,8781713157805590683866),(1025,1085494518957662409),(1026,9187550532427432255689),(1027,1040428282691272873),(1028,1121523862846480534),(1029,1139544311555875029),(1030,1139544311555612853),(1031,1094475326778867880),(1033,136355549855846),(1034,8265123232005697019962),(1035,1071983720075436198),(1036,13208386729564038815782),(1037,136355549151313),(1038,1139543212648243404),(1039,73148203431966121018425546),(1040,8892344075504718610592),(1041,1540287703315832914),(1043,1085491220020125856),(1044,8929224050653896777929),(1046,599233709365916789913845137612),(1047,9187577550725185020087),(1048,869295344739156113),(1050,72846340961487379959759016),(1052,15772475614),(1054,136903762043084),(1056,16175161566),(1057,76171514204273961841959128),(1058,9298280542513911234761),(1061,1139541013624946888),(1062,626472924366146514227314466984),(1063,1090000867967975594),(1064,76171514204273410609610896),(1065,138554908754132),(1066,1121523865061089449),(1067,1121523315305275561),(1069,9335174030111171870889),(1070,1121520016703463627),(1074,75264118642582117221253288),(1075,8523238036351483216022),(1076,9298280542513239957673),(1079,9335174031210750632136),(1080,9298244509318174679241),(1084,1139543212648366256),(1089,1071984816164249742),(1090,626472924366146531820909822121),(1091,9187564044322335940742),(1092,9335174027361318961352),(1093,8265010640916843823248),(1094,16980123816),(1096,1288077325875019790),(1098,14967038048),(1099,1121529913046393045),(1101,12618090910408166268950),(1102,1288055334098911249),(1103,1117012018962530509),(1104,1139547609419415733),(1105,9335174021314206367904),(1106,2974031),(1107,132504104632497),(1112,9298280542512569057464),(1114,1135041812513890484),(1117,136902151200953),(1118,123709890822301),(1119,133605831155925),(1121,12953387165),(1122,8634098642579275219111),(1123,999920078253801619),(1125,1008926170479853643),(1126,8670987650769452613770),(1127,12953542824),(1129,1288079523354746894),(1130,9335052420824927109274),(1131,1896072624640639014),(1132,8966135548799832473746),(1134,1094498968963571890),(1135,9335137971074227364009),(1136,71939609680754869359984774),(1137,3947868970543292301326),(1138,8634085135073625366571),(1139,1504261105521393678),(1140,8855274904080005603375),(1141,111829918476942290041921591),(1142,11437499272096421175334),(1144,1121530462130847905),(1145,16443654365),(1146,73450730043779953600913542),(1147,4908892835657731691631724427624587),(1148,8929296117045101379750),(1149,8486511180284925698087),(1151,1071985919098724522),(1153,1504258906229702670),(1154,102816418168989),(1156,16913400032),(1157,8670987648018593210506),(1158,1058473471284658342),(1159,1540279456911474743),(1161,15704219723),(1164,8228076619823022727334),(1165,1085466478122492072),(1166,76473745663680668939780263),(1168,71939720181063231424790694),(1170,1139543212648267957),(1172,8634089657373206134988),(1174,8892344075504718643412),(1177,1558304301117038618),(1178,132505379938449),(1179,8781690611216795689003),(1180,4908912643605202259445476209877192),(1183,869295345141883040),(1184,9298140883638609731611),(1186,131955691233424),(1188,8929061902373466046630),(1189,824257699600760999),(1190,15772401839),(1192,819740898048262171),(1193,8302034750498034778272),(1195,1135033558256771143),(1196,101167351849095),(1197,75264635363083714307678375),(1199,8855450587356829737104),(1200,1558304301049856026),(1201,1630361895557619754),(1202,1013430877135913114),(1204,9298212957725321977899),(1206,1135041812513841332),(1208,623997044361407791259945992392),(1209,75264524651099022461124785),(1210,6899906535768945041562),(1211,6899911046515666509959),(1212,9187491977930661314694),(1213,136903225057464),(1216,968375087236792467),(1217,1040432681274720431),(1218,76171514204269011489185972),(1219,9187568552321285021865),(1220,15973703895),(1221,9298280542513306992820),(1223,1121530463204679849),(1227,119857236893723),(1228,10552519480646496944142),(1231,579421830598376856809151660046),(1232,1396163716999208998),(1233,1139547611231748280),(1234,1121502422369714342),(1235,1121523315305357481),(1236,216198623187435542),(1242,1121530463808970936),(1243,963872585308356635),(1244,792729753094307879),(1245,173174826385422),(1246,265735469504053262),(1248,1013430876397371481),(1251,1013430877135978650),(1252,9187564022332707479729),(1253,9187564039927511089312),(1254,9335174027911947329752),(1255,1950121864529895450),(1256,72846488431829688939323532),(1258,9335137998014946607249),(1259,9335065933273479315616),(1260,1089998668676251814),(1262,1414189110826254383),(1263,8929093428670369226921),(1264,1139534415615631505),(1269,86447494243346117275418638),(1270,136905372786861),(1271,74055672641000129959452838),(1275,9187577550176570228920),(1276,157233317150742),(1277,1116971880478531599),(1278,9335169524304802873450),(1283,8929264569304701395113),(1284,8892402629997260775591),(1285,1121528813870317752),(1287,1139547609419653304),(1289,1040455773703315625),(1291,5111711971772808855189187672096916),(1294,108203104088588605979025455),(1295,1288061931168702478),(1297,8855491099955487432747),(1298,138554572406800),(1300,72542412068313880431288347),(1303,9335137998015349399721),(1304,1117012566838542363),(1305,1139547609419407541),(1307,1121502421430018193),(1309,86446461225628507155324960),(1310,1089973376754573478),(1312,626472924476808986263375249577),(1313,4888595568657767060404891605606545),(1315,76171219038350535688724649),(1316,15772401776),(1321,12322934004626560786446),(1322,183623811121199),(1323,1080995317913796655),(1324,9335065933273680707744),(1325,16175054894),(1326,7121285486749557317782),(1329,1094498968963571763),(1330,172627285393437),(1331,1771099123350495248401),(1334,1085490670397636704),(1336,1425423),(1337,1139516820879048849),(1339,1572989),(1340,2064576),(1341,1139544310817661106),(1345,1121515067961434281),(1346,73148203427459771806474379),(1347,73148756843296081651089613),(1348,74962293205222907937661128),(1350,9335174031209408151713),(1351,73450877631247195081187528),(1352,128646820257835),(1354,104581381609640741120475162),(1357,1558296054712647739),(1358,138548129792015),(1364,3948017612971300962333),(1366,1121528812863414441),(1367,8043483036507066196000),(1368,136349911851036),(1369,129208120254679),(1370,136355146342506),(1372,102266997989527),(1377,9187491980683265974429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1639685,get4 s1639685 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1639685 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc24f869b0e19 0xcd40068a79001e 0xfc2006c00307e2 0xc006845f006a) (w 0x362a883048007 0xf72007c3c10761 0x12c40a440038006 0x28634189d68123)) (q (w 0x1cd449684a10121 0x122c001837d0d82 0x1df2048ca790912 0xb92051c41f0826) (w 0x153c08440c79272 0x9cc2b382350a96 0x1594230849d04b6 0xeac1218547001a))) (q (q (w 0x1a6c1cd8092801b 0x1b243ed410986ca 0x2543f0410b8546 0x49e1a588d504e2) (w 0xf741be805914b5 0x5264e6845c8283 0x5d653c83650d09 0xae424487951111)) (q (w 0x1a141cf892d0566 0xc53c837d02ea 0xed20bac3f107ba 0x1b1421887af10b6) (w 0x24b4342417987d6 0xf741be876b0912 0x60653c83f10006 0x12b441481150291)))) (q (q (q (w 0x5e41f586c5006e 0x77c0488696806f 0x2ec27585250546 0x45422e82890552) (w 0x216c3b584ad0962 0x5e455683eb0282 0xfc40ba8181006e 0xdf453c800307ba)) (q (w 0x2fc0508684806f 0xc53c837d006e 0x61406a403787ba 0x1a0c496814906ea) (w 0xdf411c83e90572 0x29e41f886850006 0x87c06a409187ba 0xf7415f83a114f2))) (q (q (w 0xc1be8685073e 0x1a1453c80910d36 0x3940e086c08123 0xfc401b86850122) (w 0xdf453c800307ba 0xe7c15482a28007 0x29c27583530a4a 0x179201bc2750172)) (q (w 0x1662048c78905fa 0xa343e540a789a2 0x2a0c11e40bb880a 0x7a407789188283) (w 0x5d606982328293 0xfd42e88883079d 0x61c0ba41798976 0x606103800282eb))))) (q (q (q (q (w 0x61625d813104d9 0x116a0c5c0d314e5 0xdba0cbc3e30862 0x7043e1419f902a) (w 0x129c0e184ac8377 0x70e45f81388383 0x4ce0b2813302c5 0x282a0efc78101c9)) (q (w 0x233a0fdc9b5116a 0x126c47542018f06 0x141c043890f0392 0x14e4374852f0a7e) (w 0x2ac2af41c985a2 0x42e028810a8157 0x8cc05f84db0171 0x2ce14b80b2846b))) (q (q (w 0x90606980510b11 0x1ac08d815301c9 0x5f4119806d0e96 0x14402c85890b92) (w 0x1ae0018241009a 0x134c1d6812d12c5 0x1474001412d89ae 0x9461d788cc8483)) (q (w 0xfe1a5803f0699 0x1dfa12ac731073d 0x1a1a12bc155096e 0x268212dc0030436) (w 0x1bbc119425f81da 0x25c4dd426383ce 0xecc0e3426d94ca 0x190401a8646838f)))) (q (q (q (w 0x122137c4c1097e 0xce036806f0066 0x1b61b981190ced 0x10dc0b2810d0cb9) (w 0x9ac4484137826e 0x20f40a0426b810e 0xb1c047803b053a 0x5c02e84270386)) (q (w 0x58c0b0894d0df2 0x2bc06880b10292 0x252451b893f0d5e 0x1dc39282250446) (w 0x2be07280ef03ba 0xd3c1a8830f12e1 0x2fc05a862111ee 0x261449f85c307de))) (q (q (w 0xac426786050cfa 0x1f5c02d803b0b1e 0x1dc042804d002e 0x7fc0d681f30c8a) (w 0x58421b863f0976 0x6b44c5811902c6 0x3bc0ee8725015e 0x34c02f403b81ca)) (q (w 0x193c01d405b9212 0x1d0c10581fd00b6 0x6b406f898710ae 0x68c1a481d10346) (w 0x16e0d183488077 0x261c10589791211 0x6ac00b803b00b6 0x25141784017835a)))))) (q (q (q (q (q (w 0x5c001403b8e72 0x1c9448d85c4802f 0x261c432405b8346 0x1ae40fe80cc815f) (w 0x82c00140b18976 0xf9c1d9842c816b 0x81c11d80e50502 0x40c13182c10922)) (q (w 0x262c1c284bb0006 0x68c0e881ad016a 0x18dc2608630819b 0x52626085aa8283) (w 0x16f4088c1110c35 0x164c02c81490c8a 0x40c13180bf01a2 0x2d40668003070a))) (q (q (w 0x2422058c0b1035a 0xc08180cd8416 0x7ce10582628387 0x2c40e1c1ad0385) (w 0x98e36c86228163 0x25b417482f30955 0x1abc0fe816084e7 0x130403581508503)) (q (w 0x2fc1ce85ab04de 0xee06982090076 0xfbc01d873b0699 0x261413981ff07ce) (w 0x81c105823301ca 0x68c0e8808b0206 0x1ae405881c30356 0xee00182eb035a)))) (q (q (q (w 0x16a035c2590005 0x20f4047405b826a 0x27e04f89748163 0x1ac0fd80af0005) (w 0x74402d81ad0346 0xa02dc1d50076 0x5c0ea81a30502 0xc3c2a140178b26)) (q (w 0x2be18d83d480d7 0x1ddc18e82a907a5 0x13ac292808f070e 0x12ac4b6808513f2) (w 0x2a12081c00512f2 0x1c4404f837f00d6 0x213c25e843b07ce 0x25e414782990626))) (q (q (w 0x23cc25584a90162 0x2d4484406b800a 0xe1c047409f80b6 0x7f403580bf0742) (w 0x25e402d801702ae 0x6ac01d8005013e 0x68c08181d1035a 0x55c0fe806b013e)) (q (w 0x74401d805b002e 0x283a00bc1ad0356 0x25e4255403b8666 0x5e05a801680b7) (w 0x1ae4fc86c90e15 0x27e0f483eb1315 0x27c0ee88670ea9 0x68c0d680e503d2))))) (q (q (q (q (w 0x82c343409f802e 0x40e102894a8163 0x4d625d89890021 0xe0a0a8c4ef0419) (w 0x19c448441a3842e 0x6ae0f380e50976 0x70e086837b1291 0x16aa0d5c3410355)) (q (w 0x6ac2cf84c30436 0x101a0d1c1a30786 0x13242f341ab8766 0x4420e8c5cb0ab2) (w 0x44632285bd00b2 0x7ee0f184831369 0x7f6069817d0465 0x7fe07280ef1241))) (q (q (w 0x8cc51e814f101d 0x8364d281e71062 0x646119810d0321 0x190a137c68d03ed) (w 0x16a2139c6cf0316 0xa162d28281898e 0xa3e3d289ed01c9 0x138414bca1f0b21)) (q (w 0x165a14ec15d09f6 0x25c5334297852e 0x8cc4e487ce853f 0x762156c1e70d02) (w 0x81c52e80170206 0x131c2d2410383ce 0xb0e1e387ba856f 0x269400bc01703b9)))) (q (q (q (w 0x1e4c2d542c783ce 0x1df417b882c8593 0x1cc449642cf8e32 0x5c0ec42d586ca) (w 0x3ce07981e9002f 0xa08bc1170005 0x11fc23842e58346 0x3f607e800285d7)) (q (w 0x10a2139c2730005 0x10c452342f18476 0xbe61b5871885ef 0xa17ec78f0005) (w 0xe1452c402d805a 0xa6614c8a868627 0x832198c35d1551 0x7b4338420d83e6))) (q (q (w 0xd063b2879c8667 0x47a1a8c2371511 0x47413d411f8866 0xd761c3895284f7) (w 0xb521afc2391485 0x1e2c14e42d5870e 0x49e1b48126853b 0x7741e8801f10a9)) (q (w 0x7a61f380f503d2 0xa17ec2fd0c85 0x37c1994369919e 0xdae21785528667) (w 0xd7a0f1c1e31099 0x10c428142bd857a 0x226044830286bf 0x63a02ac38500a9))))))) (q (q (q (q (q (q (w 0x274373418f870e 0x90c028826a8607 0xdd61f383b084d7 0x57a1bcc3851259) (w 0xe821bdc3fb0aaa 0x25c11a437d81a2 0x3411ac12b0b66 0x10f42d185970b42)) (q (w 0x169c165821d0fca 0x164207822d05de 0x12e422381ff0b26 0xb3c11782170436) (w 0x1df402a82f3073e 0x361b2849505f2 0xc1211ac2350bc5 0x168412180810a62))) (q (q (w 0x20411a860c8103 0x16400684970932 0x8bc22381ff0b26 0x12e41cf8217045a) (w 0x1f9402a82cf05e6 0x1df4165821d0436 0x3624a82f906ca 0x282040c2d905a9)) (q (w 0x154179820b001a 0xbe41b2877d0102 0x12fc2d5400d892a 0x16a41e1836500ab) (w 0x8d610582c88103 0x684123c24709e1 0x14940fb82a50332 0x139c27581250d1a)))) (q (q (q (w 0x27e44748a290cc2 0xaa401789a900b2 0xe7c00580e70b26 0xc3c0458a3d13be) (w 0x8440985a7010a 0x38405f8a0705d2 0xfc4af81e5020e 0xe14040823501a2)) (q (w 0x9ba045c3c301a6 0x165c14e84e71452 0x3bc2c98059052e 0x76c0ee819301ce) (w 0x8d406881e5017e 0x1d12092c3c301a6 0x123c25c82910802 0x7405281d912ca))) (q (q (w 0x12f416f8125011e 0x2041c2803f0116 0xf0c11a80d10592 0x110c2d2408b83ca) (w 0x7943d6408f8fc2 0x23c14e41258116 0x3bc2c980590b2e 0x1d403d81d701ce)) (q (w 0x9c4092834d012a 0xe140f2808b118e 0x8d406880bf0102 0x107203ac3c301a6) (w 0x131c2c4408b8502 0x1d4446408f8b1a 0xe1442040758592 0xb8c38c41258786))))) (q (q (q (q (w 0x16a201fc03f0efa 0xb2403a8125001a 0xc12006c3c3070a 0x1b9c2f141a98352) (w 0x14bc0d4860d136e 0xa5c27384e90d1a 0xde42c9832700b2 0x3416e82df0d9a)) (q (w 0x4941d8803f0596 0x34411a80750fca 0xf0c1c282c9017e 0x2074494400d8102) (w 0xe1441082b305e6 0x123c0ec403f8626 0x79449f84b90322 0x251407282950d46))) (q (q (w 0x1d6c01f8273058a 0xc4c10d83a1042e 0x2041e183850592 0x85c0ff400d801a) (w 0x1d60bf84330dba 0x234c040c0d10b21 0x12fc3104125817e 0x12fc2c641918c3e)) (q (w 0xc0c2f441a98b1e 0x75e273868d0c5e 0x18320ffc9130e41 0x75c0ff85e30f72) (w 0x11e43ba85930326 0x12f43ac84330862 0x13ac29284e70d1a 0x75e16585a711a6)))) (q (q (q (w 0x1af40eb89130689 0x167404c88d309ce 0x342ce41d78b22 0x164c132893683ff) (w 0x1684022812d0062 0x91416982cd0d62 0xd6c1ac82ab0486 0x1d3c08587e3068a)) (q (w 0x13ac2d1857504ea 0x264273871f0d7a 0x1ee42c94031817e 0xec43ba85e300ea) (w 0x40388249076e 0xb2c35882d709ca 0xd141ad83590556 0x9d43a7810b0fc6))) (q (q (w 0xc42bf86110c1a 0x1af434684bb0132 0x75c0ff812509ce 0x2fc06880d30592) (w 0x3442c883c3001a 0x626385a50786 0x85c372806d01c9 0xadc2178841072a)) (q (w 0xb241e182a304e2 0x206c11783728063 0xb241e180d30552 0xc43e48528808b) (w 0x1141e180d1017e 0x600680010b3a 0x11740c981130f55 0x86c117899f01ca)))))) (q (q (q (q (q (w 0x1cc420f820b0bca 0x202c2c98735125a 0x443ac8433101a 0x186c30e8841097a) (w 0xb2406880bf001a 0x165a018c3c3070e 0x44c3d58193133e 0xcb411783f308ba)) (q (w 0x34008839f0416 0x164c16480d1017e 0xf0c00083870866 0x2ac04c8036808b) (w 0x2fc022863b0b7e 0xf0c1c382c901a2 0x12f426380010062 0x11600083c3070e))) (q (q (w 0x16fc04c8731006d 0x952038c3870c76 0x11420f80710022 0xb2406880bf001a) (w 0x401883c3070e 0xb6c0674045898e 0xe6c159892d00e2 0x2fc02282b9073a)) (q (w 0xc41e1838701a2 0x131c2d28001098e 0xf0c00083871492 0x24940ef4001898e) (w 0x15c1b581090766 0xf0c10d82b70826 0x422f82c9001a 0x28f4089845a8063)))) (q (q (q (w 0x3940f281890416 0x12ec1ca821b042e 0x422f82c90786 0x1c654881f8808b) (w 0xe7c19385ef132e 0x44c51e407588be 0xaa403a84b708ba 0x13ac346852505ce)) (q (w 0x2fc006829709ce 0x1143f283c301a2 0x277c2c9818903ca 0x422f82c90416) (w 0x2243b640758062 0x4fc02180750042 0x82c05489df00be 0x1143f280e103ca))) (q (q (w 0x12c006803104fe 0x422f821b00ae 0xf0c06880d30592 0x6164821b0d12) (w 0x1692006c7050b45 0x137a000c4c70002 0x86042859302de 0x1f3a000c0010b51)) (q (w 0x15d2018c37300da 0xf0c069800100a2 0x10e10d82c88003 0x64404d8ab11281) (w 0x1a0434482c8808b 0x16e2000c0010086 0x10e2de857714a6 0x12e2e084c70b79))))) (q (q (q (q (w 0x15e2f684c70be1 0x522000c0010509 0xac42ba40758436 0x78c072408981a6) (w 0x165a054c3b70002 0x240c29484ef143e 0x40f381c28157 0xc9c18440cf81c2)) (q (w 0x7744a4808509e6 0x572084c00103ce 0x3bc1de85930882 0x2a4070810901ce) (w 0x13f4297856d0416 0x22448185290a46 0x226266859f0486 0x8cc10b80cf01c9))) (q (q (w 0x40f3808903e6 0x1d603a8149076e 0x574044c0ef0b25 0x281a054c0e701ca) (w 0x40f383e71346 0x39410585a10213 0x4240674125842e 0x4b610b80e5019f)) (q (w 0x4940a4413f8466 0x13042d5821b00ea 0x40c010832280eb 0x5c0738387065e) (w 0x184a010c00103ce 0x98416141c38416 0x70c19784ad0042 0x2fc260806501ae)))) (q (q (q (w 0x8600081e7002e 0x334069820b0b1d 0xef2010c4c10042 0x6640d0802f048e) (w 0x18a40058441028a 0x247400e80e70152 0x26040ed81d90c46 0x3940c981070212)) (q (w 0x85c10d81f703f2 0x179c484800103ce 0x1a342b686a1099a 0x25c27384e909d6) (w 0x13342f38609143e 0x2b403a8021017e 0x28cc08c86d0805f 0x40f3832f095a))) (q (q (w 0xbc03a859b0153 0x50c0b0843a81af 0x144ac84bd0fa6 0x11fc02d82c1105e) (w 0x26940ee894900ee 0x85c072810903ce 0xa7202dc0010436 0xcbc2bf85e302de)) (q (w 0x3bc089859310aa 0x86c072805b01ce 0x1d401080d7042e 0xbc0698001015a) (w 0x1f7a010c4c10b56 0x184c34c832f038a 0x40f981e70c5a 0xbe1198241025a)))))))) (q (q (q (q (q (q (q (w 0x79c03a802103e6 0x130426680ad0002 0x40f3802e8043 0x222017c4c1099a) (w 0x1d6067805b00b2 0x1be4044c34703b9 0x160c0b389df01de 0x182402c80510b8e)) (q (w 0x13400081e700ea 0x2a72067c21b0d12 0x33c06bc62d01a6 0xbe26084cd005e) (w 0x164c0f181bd1305 0x79c03a805901ca 0x29044ef40758002 0x3ec07280cf8762))) (q (q (w 0x160c4a6817d042e 0x79c02c80510b8e 0x42406740fb8002 0x3ea067c00103ce) (w 0x35c10d807505ca 0x40f3813e80eb 0x7144ad8a7081f7 0x90407d869909b2)) (q (w 0x79c017830100ea 0xbe26084cd0002 0xbc0f9820b01ad 0x426684c10042) (w 0x2240674021815a 0x4241d889df01de 0x79c10d894d01ca 0xd1c520402f8002)))) (q (q (q (w 0x21bc00889f680eb 0x10ec03a83ff0ec2 0x13cc4d184bd04d2 0x79c0ee894908fe) (w 0x169203ac1090002 0x1fcc2e140218042 0x3ec07282150113 0x7cc1198241021a)) (q (w 0x2b6010800103ce 0x167c05680210101 0x392040c5a5099a 0x4163821b00ea) (w 0x8540b685b680eb 0x2424172802100ea 0x10e447c40758102 0x22840f181a5003e))) (q (q (w 0x79c0ee89a501c2 0x1d44a6802f0002 0x20416382e51212 0x90c092402f8002) (w 0x16c05483e50b66 0x15dc07d82b1017e 0x87410d818b0b7a 0x77404282c70042)) (q (w 0xbc00081e70102 0x294c355830880b7 0x184c31b805312ae 0x7a42d284c10b1e) (w 0x164c193832f08d6 0x46449f87430952 0x8cc0ee8085134a 0x8544a480d1041a))))) (q (q (q (q (w 0xbc010805b0112 0x40f38081058e 0x1d412080e480eb 0x16c04480d1042a) (w 0x40f38021005e 0xbe481859a8043 0x21c421587f508b9 0x9640f3823712f6)) (q (w 0x11e202dc0010042 0x5ac37688530eb2 0x16c19b830f1352 0xd0444384a905f6) (w 0x68c420897702ae 0x7cc05f801701ce 0x81c04f81db010a 0x40f3802104b2))) (q (q (w 0x1d60818000802f 0x5e03a80170b25 0x198203ac8410041 0x18fc4b487010cc6) (w 0x9642f9805900ea 0x2fc00b80210346 0x20600081e70466 0xec419b830f08f1)) (q (w 0x261406f803d00b6 0x1d8c0dd82fb051e 0x76c00e88870952 0x40f3802104b2) (w 0x179c02c8700803b 0x55c00e81930c4a 0x5c07380810986 0x210200ec1a300ea)))) (q (q (q (w 0x1cb202dc0210346 0x10c43b281fb003e 0x79c0ed87f512e6 0x60c0c480e50002) (w 0x98c1dd401f8042 0x18a44da83d70c46 0x75440781bf1012 0x13dc2b6805b003e)) (q (w 0x79c2c1805302ba 0x6340b580e702ae 0x840c1818901ca 0x1b0a03ac001003a) (w 0x202408b83d71032 0x18fc00f81d5101e 0x13dc2b68157087a 0x394261805902ba))) (q (q (w 0x8412c81830312 0x2104073816b0002 0x840d1801d00ea 0x40f38a3c803b) (w 0x60c0c4880e803f 0x13844fc40758042 0x8cc05f89dd0a1e 0x18fc00f807580ea)) (q (w 0x96426185f300b6 0x26940c980170042 0x79c00e81dd010a 0x64c03a401f8002) (w 0x79c0ee8085134a 0x7400080170bce 0x5c0f38a3d003e 0x7c536801d0002)))))) (q (q (q (q (q (w 0x68c52d80210346 0xab400040178042 0x3f4000401d8042 0x60108017003a) (w 0x1c200bc93500b9 0x265c4cc84e70d1a 0xe1c0618389033e 0xb9200ec5930002)) (q (w 0x130c54a401f870e 0x2664273859f0d7a 0x167a010c99706aa 0x841b7405b818a) (w 0x1d61aa807180b6 0x2064858709026d 0x107c3348a7b0479 0x92c127814d0072))) (q (q (w 0x18ac0788457007a 0xe625d83e302f6 0x2ec22c86f508a9 0x1a1a04fc8ff082a) (w 0x2a64058387112e 0x762c980590039 0x1c61c4838700e1 0x3c40728207014d)) (q (w 0x1efc18b83d511c2 0x2b60d680a90976 0xf3a05dc4bb0f31 0x107c07283e31412) (w 0xc82067c4bb0422 0x8f4236824b0cae 0x35e09a84bb0e8a 0x8f2077c3870d9d)))) (q (q (q (w 0x2a40778803019e 0x127c19040ad815a 0x11b425540cf88e2 0x81c0f780cf061a) (w 0x99c07284bb079a 0x3ee0d881ad011a 0x3142c984cd0221 0x3e61ef83c701f2)) (q (w 0xbac07c82070381 0x2ec07d8311062e 0x394334823d120a 0x12ec0568267100a) (w 0x167c0d680a90712 0x11c03440ad870e 0x83c0628694808f 0xaa4023857480d3))) (q (q (w 0xd5c15182af0b22 0x48c12885a304ea 0x14940ae815f02d6 0x139c27586bd0d42) (w 0x142ce805900d2 0x3942cf80130036 0x93c1ea80e701ee 0x2b423485930976)) (q (w 0x9da009c389070e 0x11e418b83cd07be 0xf7c13e82110976 0x44c07282110926) (w 0x11cc18b83cd07aa 0xe1c25d801308f2 0xf7c48440138152 0xc5c1e683870d6e))))) (q (q (q (q (w 0x258200dc4bb08f2 0x96c0724047813a 0x12ec1ea83cd0226 0x11e400d8387062e) (w 0xb8417281b28037 0x1a61c380130036 0x106c1fa81d501ad 0x37c25d8421084a)) (q (w 0x1aec34e801c815b 0x2b410f814b029e 0x77200ec4bb08fe 0xf3c1ea84a10636) (w 0xf1c25640ad8976 0x33c1e640bb8622 0x7540e780bb019f 0x2b623884bb015a))) (q (q (w 0x284c07a80af03b9 0x2b4249801d01ca 0x6c00980a90976 0x266200ec06908e2) (w 0x1b3a056c99709b6 0xf3c23f80e507c6 0x1644cf819e815f 0x53c06181630b26)) (q (w 0xfd404f821b0296 0x64c05780df043e 0x12ec40b823d08fe 0x4c05483870712) (w 0x2be03484710036 0x3fc17a80170e2d 0xf8c504401781ca 0x200c11e841f002e)))) (q (q (q (w 0x12ec23f80af0d9e 0x1c23880a9070e 0x1a400e88d90012 0x12ec06740178026) (w 0x1341aa8070815f 0xe2425d87170432 0x3fc0f780c3870e 0x33c0988250819f)) (q (w 0x2ee1c480ff0176 0x1740b9814b02c5 0x1c2067c4bb09aa 0xe1c1c4835500b2) (w 0x1c410c800280e3 0x942038c0cf0b26 0x2bc05d80710296 0x5c3df826701ca))) (q (q (w 0x2364003800900ee 0x4c00d8069003a 0x2422009c0a90712 0x4c40994017870e) (w 0x88a00dc4bb01ca 0xc5405c401d8002 0x61411140699332 0x124a057c00100e3)) (q (w 0x6bc3c6800b01e6 0xc643ea84788173 0xaf4378805f0046 0x20f4012824d095a) (w 0x4f405c8013047a 0x3941f580a9119a 0x12ec04f87cb082e 0x11e2011c389002e))))))) (q (q (q (q (q (q (w 0x1a1a012c2e10362 0x4f4012800b0046 0x27c3e58417119a 0x5c1c383890976) (w 0x124c19982228017 0x1f2c20b80e5032a 0x2a425d8017013e 0x741c4800b0276)) (q (w 0x1f2c20b800b0276 0x5c1c484bb013e 0x43ab8222803b 0x27c3e584170e0e) (w 0x2c25d80170712 0x961c386868047 0x285c2bd89970fc1 0xccc07180db0406))) (q (q (w 0x32401482a9004a 0xc3418b82bd00b2 0x1c1c2c981350596 0xfb41c380090106) (w 0x105c07280a9047a 0x5c1c4809f0f96 0x12ec00e840d04e2 0x7600580050046)) (q (w 0x12b419081150cdd 0x23400e87bf107a 0x2411e83ed0046 0x4c054800b000a) (w 0x27c3e5841701ca 0x161c480170976 0x654249833300e1 0x39400280810152)))) (q (q (q (w 0x5c04f87cb082e 0x2ba005c4bb0712 0x394002800b0102 0xe2404f87cb082e) (w 0x5a2002c4bb002e 0x1c5a005c4d5025e 0x40425d81050032 0x4e06f8013003e)) (q (w 0x1642c984bb0015 0xe1c1c48075009a 0x1610c8013000a 0x2e003800900b9) (w 0x160c080050005 0xc48483330d0d 0x1407280138976 0xe1c1e14005870e))) (q (q (w 0x7c002819508fe 0x27f2002c005016a 0x13243f0861f04ea 0x6040724017887a) (w 0x7607280c30033 0x5c400e83af0035 0x6e000800501ca 0x7602c8219033d)) (q (w 0x7402c82190041 0x7e46b84e8803b 0x18dc2ef89eb01da 0x23ec00f8a3a8043) (w 0x8426186230bce 0x105c0c1845707ae 0x425d80591212 0x741d78389070e))))) (q (q (q (q (w 0xe1c1c4801b0b26 0x6400280e50752 0x6c10c805a8037 0x39410d80e5070e) (w 0x2294151401b8006 0x4e200fc3f7003b 0x1da442540218656 0x4d423f87610042)) (q (w 0x46422a40218036 0x5a011c4bb08b2 0x164c02c84c91462 0x5c10e80c4802f) (w 0x1894465801e802f 0x164c2078059002e 0xe40cb82a90416 0xe241d8803d0f02))) (q (q (w 0xccc0c483a9070e 0xc25d80050036 0xe1c009801a802f 0x47449a888a803f) (w 0x1c3443c821d090a 0x4d41c3801f00da 0x5c001801b0312 0xec446287a2802f)) (q (w 0x3ba00fc0df0976 0x7a010c021002e 0x11fc4c7401f82ee 0x841d886cf07ce) (w 0xc00d8005070e 0xe1c00d8013002e 0x6f406c83d8800b 0x22343254013800a)))) (q (q (q (w 0x5c00985aa802f 0x1324261800501c2 0xb2c3ff4005912a 0x1405388948027) (w 0x12ec40083a6800b 0xcb41cf4017874a 0x1414185401b8e5e 0x15cc2564021839a)) (q (w 0x5bc02c8654804b 0xe600085948053 0x240c294850704be 0xc5201ec1e100b2) (w 0x3042dd405b932e 0x9c019405d8b0e 0x8c1424027830e 0x85c0728743096e))) (q (q (w 0xe3c1c5821b071a 0x11fc3b540338006 0x1f3439a803080bf 0xc60198413124a) (w 0x17da011c7350045 0x1b62ff80570e3a 0x10c40d80ab1025 0x172a021c0590b36)) (q (w 0x10c0208a23098e 0xa5c17684eb0a4a 0x1640b582890f16 0x40bb81870b26) (w 0x14452985a48083 0x5e2021c8130aea 0x12ec1d7840701e2 0xad44e086a680e3)))))) (q (q (q (q (q (w 0x204c021824301a6 0x16c04884eb0a4a 0xe9c44f802680eb 0x20605f878b056a) (w 0x48c09588070b25 0x1a3402b85f703f2 0x24403a84e700e2 0x8c02082890102)) (q (w 0x121410d84b301ca 0x16c1c3859b08fe 0xc10b8001070a 0x8fc08740238066) (w 0xaa41ca8a550466 0x12ec0c4819707c6 0x104110806c8083 0x139c275871f0a4a))) (q (q (w 0x7c2c9805900d2 0x40ca8385075e 0x1062b9805e803f 0xa2435382431025) (w 0x17e2cd805b064e 0x6cc03982ff00e9 0x90c18582cb08ea 0x244274852f1026)) (q (w 0x90c113406d8002 0x17c144806c80e3 0xec401884190082 0x40ca859b003e) (w 0x1bfc07284b9081e 0x85c1c383850046 0x204a00fc0330006 0x5d43548593007a)))) (q (q (q (w 0x12ec1d382a90f16 0xe1c05f80e50b36 0x1bc0048048807b 0x5d423a811b0366) (w 0x2043c582f3030e 0xebc201803d0722 0x65425c80310832 0x8c37f80e50002)) (q (w 0xcc0018217070e 0x65a018c01f017e 0xbc4040403d8312 0x1bfc0728031003e) (w 0xc10b83870046 0xafc3c540418066 0xc41d88041007a 0x1bfc0728001032a))) (q (q (w 0xcc00182170046 0x61c3c54031803e 0x7c05f80310dc6 0x85c01186ff01ca) (w 0x1c6a00fc0330006 0x1e2a011c4e70d1a 0x11c04885a313aa 0x169c16880230392)) (q (w 0x166c2ce85950b52 0xa241c2801f00b6 0xc12c83870002 0x1c42eb40318b2e) (w 0xe4c04889a70046 0x166c37180bf01a6 0x4144838500b6 0x165c2d38285070e))))) (q (q (q (q (w 0xc600f80030062 0x17dc40d83d31219 0x1c6c2e940338086 0x276403040419136) (w 0xc9c3538041047e 0xe140958033095a 0x14bc273868d0b36 0x2f4275852509d2)) (q (w 0x1641c380010512 0xa243c582ed0b2e 0xe1c1c2805b0002 0x45408c859300b2) (w 0x5dc0c38189021a 0x7c001803102d6 0xa00fc003111a 0xf2a00fc01f043a))) (q (q (w 0x7a018c4130f9a 0x3f4044401f816a 0x10633680108067 0x10e003800511e9) (w 0x11e143828b07ed 0x1df2024c7510bb1 0x17e1c2834b10ba 0x1c8a002c0050979)) (q (w 0x9743cf406180ee 0xe843bc857280db 0x5540a989d080df 0x3ac39d407181ca) (w 0x1d61c289cb06c6 0x13ac35080e9053d 0x44c4904081943e 0x1d6c395408381be)))) (q (q (q (w 0x27e11b875e8123 0x6a053c32f0501 0x10bc39a8351082a 0xcbc1c380a70b4a) (w 0x6e55983290e62 0x29e260820b0b55 0xcbc25e84310509 0xcbc14240a9870e)) (q (w 0x15434d87188157 0xcbc16440af8b52 0x2b453187008173 0x3442ca805901da) (w 0x164c09580030002 0x27c4138433017e 0x165c05780b90d36 0xec42d18731065a))) (q (q (w 0xcbc05485a10036 0x2d419480ab0e6a 0x6e19785a900aa 0xe7c49682db00d9) (w 0x3f41d04055870e 0x27e164801b070e 0x102054c0bf02a1 0x9c4046875900fa)) (q (w 0x14a41538001097a 0x194054805101aa 0x21434f823f00ce 0xd9c1c3801b0702) (w 0x34c53b40418022 0x211434180410aea 0x6c1c3809f031e 0xe1c3f282c90b56))))))))) (q (q (q (q (q (q (q (q (w 0x1541b280108083 0x15600d8041086a 0x164c13a80bf00d5 0x28404284bd0866) (w 0x168c3ae823f0b3a 0x15439a869b0126 0x6c1c3892d06ca 0x11f406e40658082)) (q (w 0x16a402381470372 0xa841dc83f708ce 0x152c38986e9094e 0x14ec29c847b0a4a) (w 0xb2c19f85690f0a 0xeac13a8065063e 0x8fc13080930b46 0x1cd42d085a70eba))) (q (q (w 0xd942ce869b06a6 0x10400d8387125a 0x84c2cb404780aa 0xdc04c809d0b22) (w 0x2fc2ce836b0b46 0x8ec02a83b30142 0xe7c15f857500a2 0x104023836d070e)) (q (w 0xb6409340558036 0x28405f805100aa 0xafc2ba82a90472 0x104023836d073e) (w 0xe1c3f2801b070e 0x11e28c873a8083 0xa009c0130b39 0x10402ac5a5014e)))) (q (q (q (w 0x11e023801080cb 0x1af418e869f0025 0x1f6c3ee84e7047e 0x16442d58575012e) (w 0xdf454680bf01a6 0x6c1c380470742 0x1942cb80030002 0x29404640138552)) (q (w 0xc743ae807912ca 0x42c11f82710646 0x15d44a280970fba 0xdf405f80d30b22) (w 0x10400d83870742 0xc00080130552 0xb12023c0650b2e 0xa4c1c388510462))) (q (q (w 0xaec34d814880cf 0xe1c009804700ce 0x1042d280030036 0x16741b281488027) (w 0x1af418e82cb1536 0x287c3ee84e7047e 0x15d41588051012e 0xd4c05f80d30b22)) (q (w 0x4c1cf83a51586 0x1042d2801b070e 0xa0403285970006 0x1692009c0410b4a) (w 0x132426685a904b2 0x167c023c4c30b56 0x1ae00f84bc80cf 0x96451184cd11c9))))) (q (q (q (q (w 0x28203cc59303a2 0xfe1b2801f007e 0x1e42f384c312d1 0x168c09581570006) (w 0xc105800c80f3 0x46008882680fb 0x8ca042c2050005 0x214072818904f6)) (q (w 0xe5c0018643040e 0x24e4538002811b 0xc11980998dae 0x1f404c409f80fa) (w 0x95c22e82fc8133 0x27c2528099040e 0x1f404683970006 0xd0a046c003040a))) (q (q (w 0x266154863700a6 0x12fc4fd83430c69 0x24a42d381910132 0xafc17988bf0352) (w 0xe8c41087530552 0x4741d886ed0976 0x81c07282f70312 0xc2cd83270c86)) (q (w 0x2640f680188133 0xc00d808d010a 0x229c36b401980fa 0x64119807d010a) (w 0x14c06540198006 0x6443b385a705a2 0xd8439a83530352 0xe941d082a9057e)))) (q (q (q (w 0x8cc08e86ed0976 0x1e0c17b81890762 0x1f42d183690006 0x6e00c8003040e) (w 0x1a0c1b482f7031d 0x6c2cd83870742 0x6600c807d0006 0x42ef84c10bb5)) (q (w 0x6436b401b8006 0x662d1870500fa 0xc05882010005 0xc00c8079019a) (w 0x19603282888033 0x168c09580550b2d 0x6407e859e80ab 0x8d4001804700aa))) (q (q (w 0xa006c003001a 0x19c00140198072 0x197c3288a1c8073 0x177c25f85dc808f) (w 0x19e07e82c880ab 0xa7a03cc0130b35 0x5bc2d2407d8182 0x9b44744085811e)) (q (w 0x4c144408d85da 0x3440698033011a 0x190c0018001017e 0x22f4059823c8067) (w 0x23204fc12912f6 0x9a046ca250182 0xc15a83a306e2 0x29606080ac804f)))))) (q (q (q (q (q (w 0x23437188c30111 0x190c0c980030066 0x48400a8252811b 0xf9c19a83d1002b) (w 0xbf40728325134e 0xaa053c6430006 0x234003800900c6 0x81c0a987230066)) (q (w 0x39c05380df000f 0x42cd80870a02 0x6f40c981570006 0x129a015c0590036) (w 0x1dec191846d078a 0x81c0304033865e 0xcbc4d380e50066 0x190c0de80030002))) (q (q (w 0x21a41a4402b8056 0xc000802b036a 0x55c21d8643037a 0xbaa015c4bd001a) (w 0x2272019c9a306ea 0x23c030c1f50d1e 0x8b401980570116 0x64c00680bf01a6)) (q (w 0x1fc0de81b5043a 0xc000820b0e46 0x23c3c5806080c7 0x1b8c01380570116) (w 0x6d417880e500c6 0xac105821d0436 0x64c00680030002 0x1e2c14f402b837a)))) (q (q (q (w 0xcc0258057011e 0x6d403f80e5030e 0x4105821d0e46 0x8ac0b581bd001a) (w 0x186015814f0006 0x1cc04f823b0049 0x4391869900f6 0xbb2012c1bd0006)) (q (w 0x402780c10512 0xc3a1832f0006 0x8240448a250c86 0x3940c38119004a) (w 0x8ac0a780610c86 0xc015816b045e 0x12a2012c1bd001a 0x39408c886913de))) (q (q (w 0x6f4001822b029e 0x1b8c1c989a68057 0x18400380e480c3 0xa6c07381410056) (w 0x6c04380590a02 0xe1c00f859b0c86 0xc00080250976 0x6f40c9800d02ae)) (q (w 0x117c10081b4800f 0xc00080fd006a 0xa5a00dc007037a 0x402a40258f16) (w 0x6c164402b8006 0x1561b289c68037 0x17ac2f2852511cd 0x1e2c01280ad09d6))))) (q (q (q (q (w 0x9615f82a9001a 0x117402183ed0671 0x12d42598485073e 0x940cb83b108e2) (w 0x39402a8259003e 0x87403d80770126 0x82c0da872300fe 0x6c10d80070002)) (q (w 0xe402c81bd0006 0x197c3cd88ec800f 0x143428586a109ba 0x3b4001819d03ea) (w 0x6c2a085a68037 0xec4003800d0056 0xcc42e94025876e 0x177c46180750b5a))) (q (q (w 0xd40f685a30036 0xe40068001004a 0x165c00dc003045a 0xe403380030466) (w 0x9445d8232804b 0x156001803900ce 0x13dc26e80650395 0x6a4076805302be)) (q (w 0x8cc0f080550056 0xc0008067004a 0x18d2012c039001a 0xbdc02ac637097e) (w 0x1ef2030c00306d2 0x81c102806101fa 0x1d2c00140618006 0x1f1422e406381fa)))) (q (q (q (w 0x16e420782a90432 0x14c198871d11ce 0x1434292871300c6 0x1d40ce861703ea) (w 0x16142f485d70c5e 0x117c1da835f0c6e 0xc00080fd006a 0xe40128061001a)) (q (w 0x287a012c2c902ae 0x13c04b80c109b6 0xbdc00d863680c7 0x8a410c867d01ca) (w 0x9406982330e96 0xe9a032c0030072 0x9ec11288270132 0x7c4039c03901be))) (q (q (w 0x1c203bc0030002 0x8cc03280770f06 0xafc00180d30e96 0x1d2a032c039004a) (w 0x1c203bc00301a6 0x1dc15f800301a6 0x1ca038c039004a 0xc06982330f06)) (q (w 0xe40128077057e 0x6c2f8407380e2 0x34c11987830c6a 0x19425f8039004a) (w 0x1cc104807105ee 0x1f42dc401b8006 0x62407285e9042a 0x3400d816b0306))))))) (q (q (q (q (q (q (w 0xd422f83b506be 0x55c00180010072 0x6240728205004b 0xed41af81d30306) (w 0x401c803508be 0xc00d818d02ae 0x173403e85ac80cb 0x3b44538205042a)) (q (w 0x6340b581d300ca 0xed41af800d0036 0x401c803508be 0x174a032c1570006) (w 0x12403a83fd04ea 0xd400180010bb2 0xf5c0dd80e48093 0x92023c035008e))) (q (q (w 0x168c023858500c2 0x56427a871f0092 0x117c1da835f00ca 0x6240ab8001006a) (w 0xe40b580670306 0x34001801b031a 0x11e55a863e804b 0xc00d818906d1)) (q (w 0x169c008859a8093 0x258c15383ab0486 0xba008c33d04ea 0xbe1d188270552) (w 0xb2c1d584790b4d 0xc9c2cd88230a22 0xd841b183a506ba 0x440c88385005e)))) (q (q (q (w 0x14bc2b6852700a6 0x13d427b84fb0e3e 0x1c1d880550cbe 0x3401c816b00ce) (w 0x6c0c681a90056 0x4601280470006 0x22f40c880451265 0x2f2017c3530e76)) (q (w 0xae015809d010e 0x114c54783b51069 0x6441c283a31042 0xbc413859b0056) (w 0x13d427d86bd09c2 0x55c000805302b6 0x340b580670312 0xc00d818d0352))) (q (q (w 0x940248377008e 0x4601c80110fce 0xa00dc023016d 0x741fd4023911a) (w 0x13ec2708068803b 0xc4468010804b 0x1cd41f6845c8057 0xe41b682570d36)) (q (w 0xc008802b0312 0x3b401e85e8805f 0x9d400e837b0552 0x17ac2e685e500b2) (w 0xac00680030002 0xe8c05f80ac807b 0x11e02e80ac808b 0x9d42c080a50b69))))) (q (q (q (q (w 0xaa415f8047003a 0x3401e8059008a 0x8741058039003e 0xbc25c840f0006) (w 0x3b400c401d8022 0x18bc55785e8807b 0x2fc012815f007a 0x1643c0800d1042)) (q (w 0x82c10e801d0966 0x7c017802b0006 0x17aa017c0390022 0x1bcc02d80ad006e) (w 0x28405f802502be 0x1e0402c802f0a56 0x34000801d0966 0x82c0158039003e))) (q (q (w 0x760018011043a 0x433080410511 0x1b7a012c003017e 0xa242cb89bd0fca) (w 0x7c00080ed0082 0x16401280190006 0x82c10e801d007e 0x4401c800d0006)) (q (w 0x169200ec6d70023 0x9615183fb087e 0x3e35b800f1345 0x39c0b5801513b1) (w 0x254200ac15f02b6 0x40fc81f5033a 0x1a342cb85a70006 0xcbc19a801509ea)))) (q (q (q (w 0x340f689a7001e 0x7410e820b000e 0x86c07280390006 0x10ec001801d042e) (w 0x295a003c01102ae 0x86c00387ef0022 0x1e001801d042e 0xc0698063011d)) (q (w 0x3e00886cf001a 0x25404d86790bfd 0x21447140158d9e 0x12c00780150bee) (w 0x741058057043a 0xae00880070006 0xd2c1d082f3004d 0x9c413a85ff06ca))) (q (q (w 0x1494389802b004a 0x3c00a81f90a1a 0x17dc02b80e50096 0x86c10b80070d9e) (w 0xc00e820b043a 0x16425d8011001a 0x1e01c801f097a 0x34c45189e100dd)) (q (w 0x11fc19d400d803e 0x21c03c400f8d6e 0x4400386d6802b 0x39420b8016800f) (w 0x22c442181eb0766 0x964420838b071a 0x117c01680030f06 0x105c0d34011806a)))))) (q (q (q (q (q (w 0x11440d540178306 0x1d2c10281bb07be 0x10bc0ab801701ca 0x117c0018783000e) (w 0x444e54017806a 0x15d2008c007002e 0x342d082a90052 0x1b5c00f88391146)) (q (w 0x4c2cd80110b4a 0x1c00180010b2a 0x25c04081f6801b 0x82c27385970d1a) (w 0x166c027816f1122 0x15d42c885a50dae 0x2fc00085950026 0x3f400180d101a6))) (q (q (w 0x12d4478400d801a 0x4600180010732 0xb22009c00d0591 0xa1200bc00d0046) (w 0x1c0068003145e 0x71a00ec013002e 0xa141e480310416 0x3400b8013003a)) (q (w 0xe400381570006 0x3641e8884800f 0x1b32009c8df0509 0x5e0038593003e) (w 0x164c4a6801f0071 0x13b42c9401d800e 0xc10b821b000e 0x265c1ed859c804b)))) (q (q (q (w 0x6a014c003043a 0x26e4010402b817e 0x1dc4121800b0596 0xac04a86df0506) (w 0x207c41682790286 0x86c000859b0512 0x34c00e820b043a 0x1b8c00f80110872)) (q (w 0xec0038593004a 0xc01181ed00d6 0x273a010c5a7033a 0x11941a7856b012a) (w 0x1ddc00682cb051a 0x96400e802100be 0x1ac008843903da 0x9401186e3003e))) (q (q (w 0x11ec00180070b26 0x3623f85a7033a 0x1ddc036897b018d 0x34014859b065e) (w 0x10e423d847f0b4e 0x94371801f0022 0x1ac01d80070b26 0x36001802303da)) (q (w 0x169c14c89970055 0x96400e8745043a 0xcbc14480110972 0x94371800d0ed6) (w 0xc00f80230002 0x3c03f8722801b 0x8c0f6800d0066 0x82c10b821b0002))))) (q (q (q (q (w 0x23a006c01d0006 0x10cc007c81304d6 0x1c2c9800b02ca 0x2417081430b36) (w 0x3400e820b0436 0x7f4165801f0f66 0x1c2c98233017e 0xb9a004c003004a)) (q (w 0x166c3d384eb0a4a 0xaa41cd82dd132e 0x59422d8797009a 0x10cc00e821d023e) (w 0x2fc000859b001e 0xb2c0fe80250466 0x34001801f0f66 0x6da005c0070b26))) (q (q (w 0x1e5c1cd82dd132e 0x2c041812308b6 0x166c144800f0866 0x74105821d0002) (w 0xb2c00f87b3001a 0x164c11980bf03fa 0x2e0018025000e 0x14440d8275060d)) (q (w 0x265c2ff85f7011e 0x1c8c00588dd0d9a 0x82c10e80010012 0x7c3d983b1001a) (w 0x164c0fe82cb003a 0x82c0098003000e 0x1c2c9800d0046 0x10c04840098006)))) (q (q (q (w 0x2364013819b1572 0x237c178847108f2 0x87410d8001045a 0x164c3d983b10416) (w 0x74001801f000e 0x3e00682848017 0x39c4cb81930d69 0x12cc0a680a308ee)) (q (w 0x116c22b82890736 0x3c2198083000a 0xec4004800b0466 0x82c10e80010f66) (w 0x34011801f003a 0x9400180070b26 0x5404b801a800b 0x87405f80170096))) (q (q (w 0x142d38003001a 0x140098232800b 0x164c00680230416 0xe40128003000e) (w 0xc10585970032 0x1b5a004c2c9000b 0x27b4099400b800a 0x3f411987830f1e)) (q (w 0x40bf84330072 0x2400180070b26 0x1e3a000c0050dae 0x400482330296) (w 0x1c2c9800302fe 0x407e80388003 0x90016 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h31 h39 h55 h59 h61 h64 h76 h79 h94 h95 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s1639685 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1490,Z2729,Z4076⟩,⟨(R (R Z506 u66 66) u76 76),(R (R Z1900 u97 97) u103 103),Z2994,(R (R Z506 u66 66) u76 76)⟩,⟨(R Z965 u81 81),Z2170,Z3575,(R Z965 u81 81)⟩,⟨Z1218,Z2379,Z3908,Z1218⟩⟩,⟨⟨(R u65 Z130 65),(R u94 Z1547 94),Z2794,Z4132⟩,⟨Z663,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3112,Z663⟩,⟨Z1021,(R Z2220 u123 123),Z3682,Z1021⟩,⟨Z1254,(R Z2484 u128 128),(R (R Z3934 u12 12) u76 76),Z1254⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1752 39),(R u64 Z2877 64),Z4162⟩,⟨(R u15 Z779 15),(R Z2058 u103 103),(R u64 (R u63 Z3266 63) 64),(R u15 Z779 15)⟩,⟨(R Z1072 u81 81),(R (R Z2299 u47 47) u61 61),Z3756,(R Z1072 u81 81)⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2621,Z3959,(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),(R (R Z351 u79 79) u103 103)⟩,⟨(R u82 Z907 82),Z2106,Z3337,(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),Z2356,Z3830,(R Z1176 u95 95)⟩,⟨Z1394,Z2679,Z4050,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u94 Z1529 94),(R Z2750 u125 125),Z4115⟩,⟨Z554,(R u34 Z1911 34),Z3003,Z554⟩,⟨(R u18 Z974 18),(R (R Z2195 u47 47) u59 59),Z3591,(R u18 Z974 18)⟩,⟨Z1226,(R u127 Z2420 127),Z3914,Z1226⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1606,(R Z2802 u114 114),Z4138⟩,⟨(R Z667 u79 79),Z2011,(R (R Z3119 u123 123) u128 128),(R Z667 u79 79)⟩,⟨Z1037,Z2250,Z3688,Z1037⟩,⟨Z1271,Z2488,(R (R Z3938 u12 12) u76 76),Z1271⟩⟩,⟨⟨(R Z298 u66 66),(R Z1770 u33 33),Z2891,Z4166⟩,⟨(R u15 Z786 15),(R Z2062 u103 103),(R u64 (R u63 Z3270 63) 64),(R u15 Z786 15)⟩,⟨(R u82 Z1103 82),Z2313,Z3787,(R u82 Z1103 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2633,Z4030,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z402,(R u98 Z1839 98),Z2946,Z402⟩,⟨Z922,(R Z2114 u97 97),Z3463,Z922⟩,⟨(R Z1181 u95 95),Z2361,Z3840,(R Z1181 u95 95)⟩,⟨Z1429,Z2690,Z4059,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u94 Z1535 94),(R Z2779 u50 50),Z4121⟩,⟨(R (R Z561 u76 76) u79 79),(R u98 Z1937 98),(R Z3016 u114 114),(R (R Z561 u76 76) u79 79)⟩,⟨(R u82 Z999 82),Z2201,Z3596,(R u82 Z999 82)⟩,⟨Z1231,Z2466,(R (R Z3918 u12 12) u76 76),Z1231⟩⟩,⟨⟨Z218,Z1649,(R u127 Z2837 127),Z4154⟩,⟨(R u94 Z713 94),(R u39 Z2021 39),Z3220,(R u94 Z713 94)⟩,⟨Z1053,Z2257,Z3721,Z1053⟩,⟨Z1280,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3946,Z1280⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1793 u97 97) u103 103),Z2898,(R u39 (R u15 Z309 15) 39)⟩,⟨Z819,Z2076,(R u64 (R u63 Z3274 63) 64),Z819⟩,⟨(R u82 Z1115 82),(R Z2328 u125 125),Z3799,(R u82 Z1115 82)⟩,⟨Z1370,(R Z2644 u123 123),Z4039,Z1370⟩⟩,⟨⟨(R u1 Z426 1),Z1852,(R (R Z2959 u123 123) u125 125),(R u1 Z426 1)⟩,⟨Z950,(R u34 Z2125 34),Z3488,Z950⟩,⟨Z1210,Z2369,Z3868,Z1210⟩,⟨(R Z1444 u76 76),(R Z2696 u114 114),Z4063,(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 Z1540 94),Z2787,Z4128⟩,⟨(R u15 Z622 15),(R u98 Z1948 98),(R u64 Z3083 64),(R u15 Z622 15)⟩,⟨(R u82 Z1009 82),Z2209,Z3633,(R u82 Z1009 82)⟩,⟨Z1242,Z2474,(R (R Z3925 u12 12) u76 76),Z1242⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),(R u127 Z2850 127),Z4158⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2054,(R (R Z3224 u125 125) u128 128),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1065,(R Z2273 u76 76),Z3737,Z1065⟩,⟨(R u18 Z1297 18),(R (R Z2615 u55 55) u59 59),Z3955,(R u18 Z1297 18)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u34 Z1802 34),(R Z2909 u128 128),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R Z826 u76 76) u79 79),Z2091,Z3328,(R (R Z826 u76 76) u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2336,Z3806,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2655,Z4045,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1887,(R (R Z2964 u123 123) u125 125),(R u65 Z447 65)⟩,⟨Z960,(R u98 Z2154 98),Z3540,Z960⟩,⟨Z1214,Z2375,Z3901,Z1214⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z4070,(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1499 u95 95) u125 125),Z2733,Z4077⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1901 u97 97) u103 103),Z2995,(R (R Z509 u66 66) u76 76)⟩,⟨(R Z966 u81 81),Z2185,Z3577,(R Z966 u81 81)⟩,⟨Z1223,Z2380,Z3909,Z1223⟩⟩,⟨⟨Z139,(R u94 Z1548 94),Z2795,Z4135⟩,⟨Z664,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3113,Z664⟩,⟨Z1023,(R Z2221 u123 123),Z3683,Z1023⟩,⟨Z1262,(R Z2485 u128 128),(R (R Z3935 u12 12) u76 76),Z1262⟩⟩,⟨⟨Z244,(R u39 Z1763 39),(R u64 Z2879 64),Z4163⟩,⟨(R u15 Z780 15),(R Z2059 u103 103),(R u64 (R u63 Z3267 63) 64),(R u15 Z780 15)⟩,⟨(R Z1074 u81 81),(R (R Z2300 u47 47) u61 61),Z3763,(R Z1074 u81 81)⟩,⟨(R u82 Z1329 82),Z2623,Z3960,(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),(R (R Z352 u79 79) u103 103)⟩,⟨(R u82 Z910 82),Z2109,Z3339,(R u82 Z910 82)⟩,⟨(R Z1177 u95 95),Z2357,Z3835,(R Z1177 u95 95)⟩,⟨Z1424,Z2680,Z4054,Z1424⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u94 Z1530 94),(R Z2751 u125 125),Z4118⟩,⟨Z558,(R u34 Z1917 34),Z3004,Z558⟩,⟨(R u18 Z983 18),(R (R Z2196 u47 47) u59 59),Z3593,(R u18 Z983 18)⟩,⟨Z1227,Z2462,Z3915,Z1227⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u94 Z1643 94),(R Z2804 u114 114),Z4139⟩,⟨(R Z668 u79 79),(R u39 Z2018 39),(R (R Z3120 u123 123) u128 128),(R Z668 u79 79)⟩,⟨Z1038,Z2252,Z3697,Z1038⟩,⟨Z1273,Z2499,(R (R Z3939 u12 12) u76 76),Z1273⟩⟩,⟨⟨(R Z299 u66 66),Z1780,Z2892,Z4167⟩,⟨(R u15 Z787 15),Z2064,(R u64 (R u63 Z3271 63) 64),(R u15 Z787 15)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2323 u125 125),Z3789,(R u94 (R u82 Z1107 82) 94)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2636,Z4032,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z403,(R u98 Z1840 98),Z2947,Z403⟩,⟨Z934,(R Z2115 u97 97),Z3464,Z934⟩,⟨Z1182,Z2363,Z3841,Z1182⟩,⟨Z1433,Z2691,Z4060,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 Z1536 94),Z2781,Z4123⟩,⟨(R (R Z563 u76 76) u79 79),(R u98 Z1942 98),(R Z3017 u114 114),(R (R Z563 u76 76) u79 79)⟩,⟨(R u82 Z1000 82),Z2203,Z3613,(R u82 Z1000 82)⟩,⟨Z1235,Z2468,(R (R Z3922 u12 12) u76 76),Z1235⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1657 u95 95) u128 128),(R u127 Z2841 127),Z4155⟩,⟨Z719,Z2051,(R u94 Z3221 94),Z719⟩,⟨Z1058,Z2261,Z3722,Z1058⟩,⟨(R Z1282 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3950,(R Z1282 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1794 u97 97) u103 103),Z2904,(R u39 Z310 39)⟩,⟨Z823,Z2077,Z3317,Z823⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2329,Z3800,(R u94 (R u82 Z1119 82) 94)⟩,⟨Z1375,(R Z2645 u123 123),Z4040,Z1375⟩⟩,⟨⟨(R u65 Z440 65),(R u39 Z1855 39),(R (R Z2960 u123 123) u125 125),(R u65 Z440 65)⟩,⟨Z951,(R u98 Z2145 98),Z3496,Z951⟩,⟨Z1211,Z2370,Z3875,Z1211⟩,⟨Z1447,(R Z2697 u114 114),Z4064,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u94 Z1541 94),Z2788,Z4129⟩,⟨Z628,(R u98 Z1949 98),Z3087,Z628⟩,⟨(R u82 Z1010 82),Z2214,Z3639,(R u82 Z1010 82)⟩,⟨Z1247,Z2476,(R (R Z3929 u12 12) u76 76),Z1247⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1739 98),(R Z2855 u103 103),Z4159⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2055,(R u127 Z3260 127),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1069,(R Z2275 u76 76),Z3738,Z1069⟩,⟨(R u82 Z1316 82),(R (R Z2616 u55 55) u59 59),Z3956,(R u82 Z1316 82)⟩⟩,⟨⟨Z329,(R u34 Z1813 34),(R Z2910 u128 128),Z329⟩,⟨(R (R Z828 u76 76) u79 79),Z2093,Z3331,(R (R Z828 u76 76) u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2338,Z3808,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2656,Z4046,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),Z1888,Z2965,(R u65 Z449 65)⟩,⟨Z961,(R u98 Z2157 98),Z3542,Z961⟩,⟨Z1215,Z2376,Z3902,Z1215⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z4073,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z1527 94),(R Z2747 u125 125),Z4078⟩,⟨Z512,Z1905,Z2997,Z512⟩,⟨(R Z967 u81 81),(R (R Z2191 u47 47) u59 59),Z3578,(R Z967 u81 81)⟩,⟨Z1224,(R u127 Z2411 127),Z3912,Z1224⟩⟩,⟨⟨Z177,(R u94 Z1551 94),Z2799,Z4136⟩,⟨(R Z665 u79 79),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3117,(R Z665 u79 79)⟩,⟨Z1025,(R Z2222 u123 123),Z3684,Z1025⟩,⟨Z1265,(R Z2486 u128 128),(R (R Z3936 u12 12) u76 76),Z1265⟩⟩,⟨⟨Z249,(R u39 Z1764 39),Z2886,Z4164⟩,⟨(R u15 Z781 15),(R Z2060 u103 103),(R u64 (R u63 Z3268 63) 64),(R u15 Z781 15)⟩,⟨(R u18 Z1077 18),(R (R Z2302 u47 47) u61 61),Z3765,(R u18 Z1077 18)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2626,Z4023,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z353,(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z353⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2111 u97 97),Z3366,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1179 u95 95),Z2358,Z3837,(R Z1179 u95 95)⟩,⟨Z1425,Z2681,Z4055,Z1425⟩⟩⟩,⟨⟨⟨Z88,(R u94 Z1533 94),(R Z2752 u125 125),Z4119⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 Z1932 98),Z3007,(R (R Z559 u76 76) u79 79)⟩,⟨(R u82 Z997 82),Z2197,Z3594,(R u82 Z997 82)⟩,⟨Z1228,Z2463,Z3916,Z1228⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u94 Z1644 94),(R Z2805 u114 114),Z4140⟩,⟨Z671,(R u39 Z2019 39),(R (R Z3122 u123 123) u128 128),Z671⟩,⟨Z1039,Z2254,Z3718,Z1039⟩,⟨Z1274,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3944,Z1274⟩⟩,⟨⟨Z300,Z1781,Z2895,Z300⟩,⟨Z817,Z2065,(R u64 (R u63 Z3272 63) 64),Z817⟩,⟨(R u82 Z1109 82),(R Z2325 u125 125),Z3791,(R u82 Z1109 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2641 u123 123),Z4034,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z404,(R u98 Z1841 98),Z2948,Z404⟩,⟨Z935,(R Z2116 u97 97),Z3465,Z935⟩,⟨Z1190,Z2367,Z3861,Z1190⟩,⟨Z1438,Z2692,Z4061,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u94 Z1538 94),Z2782,Z4124⟩,⟨Z618,(R u98 Z1943 98),Z3071,Z618⟩,⟨(R u82 Z1007 82),Z2205,Z3620,(R u82 Z1007 82)⟩,⟨Z1236,Z2470,(R (R Z3923 u12 12) u76 76),Z1236⟩⟩,⟨⟨(R u65 Z226 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z2843 127),Z4156⟩,⟨(R (R u15 Z746 15) u47 47),Z2052,(R u94 Z3222 94),(R (R u15 Z746 15) u47 47)⟩,⟨Z1063,Z2266,Z3724,Z1063⟩,⟨(R Z1283 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3951,(R Z1283 u81 81)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1795 u97 97) u103 103),(R Z2906 u128 128),(R u39 Z316 39)⟩,⟨(R (R Z824 u76 76) u79 79),Z2080,Z3318,(R (R Z824 u76 76) u79 79)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2332,Z3803,(R u94 (R u82 Z1120 82) 94)⟩,⟨Z1381,(R Z2646 u123 123),Z4041,Z1381⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z1866 39),(R (R Z2961 u123 123) u125 125),(R u65 Z443 65)⟩,⟨Z952,(R u98 Z2148 98),Z3538,Z952⟩,⟨Z1212,Z2371,(R (R Z3895 u12 12) u76 76),Z1212⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2699 u114 114),Z4068,(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u94 Z1542 94),Z2789,Z4130⟩,⟨(R u15 Z634 15),Z1955,(R u64 Z3088 64),(R u15 Z634 15)⟩,⟨(R u82 Z1011 82),(R Z2217 u123 123),Z3641,(R u82 Z1011 82)⟩,⟨Z1248,Z2479,(R (R Z3930 u12 12) u76 76),Z1248⟩⟩,⟨⟨(R u65 Z237 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2859,Z4160⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2056,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1070 u81 81),Z2276,Z3739,(R Z1070 u81 81)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R Z2619 u55 55) u59 59),Z3957,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1826 98),(R Z2911 u128 128),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2096,Z3333,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2339,Z3809,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2673 u50 50),Z4048,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z1898,Z2968,(R u65 Z450 65)⟩,⟨Z962,(R u98 Z2160 98),Z3543,Z962⟩,⟨Z1216,Z2377,Z3903,Z1216⟩,⟨(R u94 Z1478 94),(R (R Z2726 u55 55) u61 61),Z4074,(R u94 Z1478 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 Z1528 94),(R Z2748 u125 125),Z4114⟩,⟨(R u15 Z531 15),(R u34 Z1906 34),Z2998,(R u15 Z531 15)⟩,⟨Z970,(R (R Z2193 u47 47) u59 59),Z3579,Z970⟩,⟨Z1225,(R u127 Z2414 127),Z3913,Z1225⟩⟩,⟨⟨Z186,(R u94 Z1552 94),(R Z2801 u114 114),Z4137⟩,⟨(R Z666 u79 79),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),(R Z666 u79 79)⟩,⟨Z1027,Z2223,Z3686,Z1027⟩,⟨Z1268,(R Z2487 u128 128),(R (R Z3937 u12 12) u76 76),Z1268⟩⟩,⟨⟨Z287,(R u39 Z1765 39),Z2888,Z4165⟩,⟨(R u15 Z785 15),(R Z2061 u103 103),(R u64 (R u63 Z3269 63) 64),(R u15 Z785 15)⟩,⟨(R u18 Z1083 18),Z2307,Z3786,(R u18 Z1083 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2630,Z4025,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z400,(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),Z400⟩,⟨Z917,(R Z2112 u97 97),Z3462,Z917⟩,⟨(R Z1180 u95 95),Z2359,Z3839,(R Z1180 u95 95)⟩,⟨Z1427,Z2682,Z4056,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 Z1534 94),Z2753,Z4120⟩,⟨(R (R Z560 u76 76) u79 79),(R u98 Z1936 98),(R Z3015 u114 114),(R (R Z560 u76 76) u79 79)⟩,⟨(R u82 Z998 82),Z2200,Z3595,(R u82 Z998 82)⟩,⟨Z1230,Z2465,Z3917,Z1230⟩⟩,⟨⟨Z194,(R u94 Z1646 94),(R u127 Z2834 127),Z4153⟩,⟨(R u94 Z711 94),(R u39 Z2020 39),Z3177,(R u94 Z711 94)⟩,⟨Z1052,Z2255,Z3719,Z1052⟩,⟨Z1277,Z2525,Z3945,Z1277⟩⟩,⟨⟨(R u15 Z308 15),Z1792,Z2897,(R u15 Z308 15)⟩,⟨Z818,Z2070,(R u64 (R u63 Z3273 63) 64),Z818⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2326 u125 125),Z3794,(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1369,(R Z2642 u123 123),Z4035,Z1369⟩⟩,⟨⟨Z405,Z1850,Z2958,Z405⟩,⟨Z948,Z2117,Z3467,Z948⟩,⟨Z1192,Z2368,Z3866,Z1192⟩,⟨(R Z1441 u76 76),Z2693,Z4062,(R Z1441 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u94 Z1539 94),Z2783,Z4127⟩,⟨(R u15 Z621 15),(R u98 Z1944 98),(R u64 Z3082 64),(R u15 Z621 15)⟩,⟨(R u82 Z1008 82),Z2207,Z3632,(R u82 Z1008 82)⟩,⟨Z1239,Z2472,(R (R Z3924 u12 12) u76 76),Z1239⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),(R u127 Z2847 127),Z4157⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2053,(R u94 Z3223 94),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1064,(R Z2271 u76 76),Z3735,Z1064⟩,⟨(R Z1286 u81 81),Z2594,Z3952,(R Z1286 u81 81)⟩⟩,⟨⟨(R u39 Z319 39),Z1799,(R Z2907 u128 128),(R u39 Z319 39)⟩,⟨(R (R Z825 u76 76) u79 79),(R Z2088 u33 33),Z3327,(R (R Z825 u76 76) u79 79)⟩,⟨Z1129,Z2333,Z3805,Z1129⟩,⟨(R Z1388 u95 95),Z2647,Z4044,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1886,(R Z2963 u125 125),(R u65 Z446 65)⟩,⟨Z953,(R u98 Z2151 98),Z3539,Z953⟩,⟨Z1213,Z2374,Z3896,Z1213⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4069,(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u94 Z1546 94),Z2793,Z4131⟩,⟨Z652,(R u39 Z1971 39),Z3111,Z652⟩,⟨(R u82 Z1012 82),(R Z2219 u123 123),Z3642,(R u82 Z1012 82)⟩,⟨Z1251,(R Z2482 u128 128),(R (R Z3931 u12 12) u76 76),Z1251⟩⟩,⟨⟨(R u65 Z238 65),Z1746,(R u64 Z2873 64),Z4161⟩,⟨Z777,Z2057,(R u64 (R u63 Z3265 63) 64),Z777⟩,⟨(R Z1071 u81 81),(R (R Z2297 u47 47) u61 61),Z3741,(R Z1071 u81 81)⟩,⟨(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3958,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1827 98),Z2912,(R (R Z350 u79 79) u103 103)⟩,⟨(R u82 Z906 82),Z2102,Z3335,(R u82 Z906 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2345,Z3817,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2678,Z4049,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1899 u97 97) u103 103),Z2992,(R u65 Z452 65)⟩,⟨(R Z964 u81 81),Z2166,Z3574,(R Z964 u81 81)⟩,⟨Z1217,Z2378,Z3907,Z1217⟩,⟨(R u94 Z1479 94),Z2727,Z4075,(R u94 Z1479 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
