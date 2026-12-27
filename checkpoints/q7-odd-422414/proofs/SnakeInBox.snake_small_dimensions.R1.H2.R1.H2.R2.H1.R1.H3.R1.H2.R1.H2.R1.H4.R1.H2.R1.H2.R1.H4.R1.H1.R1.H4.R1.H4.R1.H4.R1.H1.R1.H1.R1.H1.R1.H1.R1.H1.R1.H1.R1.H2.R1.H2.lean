import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569669 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138555109113976) (lf 141838208024582) (lf 141838208024582)) (lf 62126769446959) (lf 1744981) (lf 16980549869)) (node (lf 7674638247921714299016) (lf 1396146674501730326) (lf 120960977617098) (lf 3473723)) (node (lf 102814874558603) (lf 16980123829) (lf 62129454243913) (lf 3506545)) (node (lf 1035927981128999046) (lf 128656552321162) (lf 16174948529) (lf 1523770))) (node (node (lf 11208417415) (lf 132504104607913) (lf 9003002018649834406036) (lf 3187075)) (node (lf 12013756563) (lf 66524279136297) (lf 8389369885) (lf 3162443)) (node (lf 14832345243) (lf 12953526449) (lf 1117020816129196200) (lf 3359103)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 134156727894194) (lf 128655075131446))) (node (node (lf 5033385995) (lf 11289920815357093109778) (lf 118211594469526) (lf 3244315)) (node (lf 100615582834835) (lf 101717107875993) (lf 6241787937) (lf 3359067)) (node (lf 4362346513) (lf 127008023044231) (lf 62129722712109) (lf 128652524994576)) (node (lf 102816082649227) (lf 663569) (lf 136905641320661) (lf 128655746220096))) (node (node (lf 112710479126669) (lf 3825639445) (lf 119311441666201) (lf 3408175)) (node (lf 119307280507017) (lf 1414162721943142426) (lf 1892455) (lf 3211625)) (node (lf 56628540153895) (lf 15638143177) (lf 1974507) (lf 136349643374616)) (node (lf 26941189349415) (lf 63228026183699) (lf 13872528070709319761976) (lf 136354072559706)))) (node (node (node (lf 9799024774) (lf 62126769446929) (lf 6241853525) (lf 3129472)) (node (lf 1204243) (lf 828762948696850582) (lf 120410617757850) (lf 3375425)) (node (lf 120409073868939) (lf 16980025501) (lf 66528037642313) (lf 3277173)) (node (lf 7046832169) (lf 6241755211) (lf 64329148555347) (lf 1884262))) (node (node (lf 13745036271623) (lf 8855301943827497320616) (lf 48934106488855) (lf 3285391)) (node (lf 86321931657363) (lf 35737953443865) (lf 139103053766861) (lf 3408207)) (node (lf 10537312397) (lf 1745097) (lf 59930565173291) (lf 3473791)) (node (lf 58827831877675) (lf 5436432455) (lf 2007157) (lf 105565599039546))) (node (node (lf 13624254603) (lf 102816485367955) (lf 8120901719) (lf 3178789)) (node (lf 118209782161559) (lf 136902151184565) (lf 1585337443753328672) (lf 3244381)) (node (lf 106113677893777) (lf 5436416071) (lf 68727060930605) (lf 138548129792016)) (node (lf 1417261) (lf 7583965201) (lf 139104933028053) (lf 138551351017536))) (node (node (lf 3154255887) (lf 12148170901) (lf 977398781112287384) (lf 3309873)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 1612345848116068390) (lf 3391851)) (node (lf 56628540137479) (lf 1663051) (lf 1925295) (lf 102265050841116)) (node (lf 1360113478899417102) (lf 120410953392339) (lf 136905574121656) (lf 133056342933606)))) (node (node (node (lf 4764852231) (lf 106114751783081) (lf 14564368595) (lf 8658067521)) (node (lf 3422773267) (lf 101167352037526) (lf 8389369947) (lf 3547567)) (node (lf 981886983751221386) (lf 1135009372759752860) (lf 136905372803303) (lf 3375481)) (node (lf 11342766217) (lf 5436448781) (lf 1666395641519816754) (lf 2031736))) (node (node (lf 110511187435657) (lf 63225878454323) (lf 1540278906820018198) (lf 3449251)) (node (lf 954862087519248530) (lf 94298575369917379513745432) (lf 139103053652125) (lf 3162451)) (node (lf 8117288054694580748428) (lf 6912811079) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 58827831861259) (lf 183623811153990) (lf 68727329415253) (lf 128655343566906))) (node (node (lf 11476885643) (lf 133602945163411) (lf 5973385241) (lf 3309861)) (node (lf 963853893275631750) (lf 136902151184537) (lf 63229100089443) (lf 3490145)) (node (lf 160532187676712) (lf 7047094345) (lf 139104396091627) (lf 102264782405656)) (node (lf 7315267629) (lf 1728595) (lf 1135043461982617780) (lf 131955757547606))) (node (node (lf 96216999387271) (lf 16443187381) (lf 50033349713947) (lf 3326259)) (node (lf 1269787) (lf 12953542813) (lf 15638257863) (lf 3178861)) (node (lf 96218610196615) (lf 6107521035) (lf 62129722695729) (lf 126454307012636)) (node (lf 11745452199) (lf 133605361377491) (lf 1121530463204868280) (lf 133056611369066)))) (node (node (node (lf 11208302727) (lf 106114751766673) (lf 14832836821) (lf 1056881)) (node (lf 12013707411) (lf 66524279136309) (lf 8389369941) (lf 3260741)) (node (lf 10478164982626875817996) (lf 1441222253865271344) (lf 136905372803241) (lf 3219847)) (node (lf 15637815465) (lf 15906480331) (lf 134706483716275) (lf 136351119769646))) (node (node (lf 1138699) (lf 63225610002451) (lf 118761685926086) (lf 3383707)) (node (lf 47832446984211) (lf 136901614297269) (lf 1135028616763637916) (lf 3424599)) (node (lf 2214830097) (lf 6912794631) (lf 1062978719843958954) (lf 105562780467216)) (node (lf 102816082665643) (lf 1712209) (lf 13724918087124272185396) (lf 138550948364346))) (node (node (lf 86321394720907) (lf 1089973376486105234) (lf 103972048106303450790821912) (lf 3162411)) (node (lf 48932092846103) (lf 1531963) (lf 133606435250403) (lf 3309923)) (node (lf 12081004712) (lf 15638012103) (lf 139104396091565) (lf 126454038577176)) (node (lf 1417357) (lf 63227623530515) (lf 66527500640313) (lf 126458467762266))) (node (node (lf 82209907429036952849072136) (lf 31339772796967) (lf 1558295504352788506) (lf 3211577)) (node (lf 10404224881745549475850) (lf 12550774941) (lf 127008828350631) (lf 3375473)) (node (lf 100617059360903) (lf 120410282221707) (lf 13577380161132188991536) (lf 136349911810076)) (node (lf 62125695688749) (lf 1089990970954121427) (lf 1711438235534524524) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 5973385299) (lf 16980549853)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 120960977617050) (lf 3506491)) (node (lf 120407060603019) (lf 12953428125) (lf 62129454243881) (lf 3539313)) (node (lf 1384489) (lf 128657491845258) (lf 132507057856689) (lf 1572928))) (node (node (lf 13355901063) (lf 132503030800529) (lf 1761367) (lf 3195139)) (node (lf 14161240211) (lf 66524279136281) (lf 105181121517887267174711324) (lf 3195211)) (node (lf 121506840682645) (lf 106115221553312) (lf 1117024664621220008) (lf 3383707)) (node (lf 1400875) (lf 15906611405) (lf 134156727763122) (lf 131953610063926))) (node (node (lf 9597722763) (lf 102816619602099) (lf 1777753) (lf 3277083)) (node (lf 118207768879251) (lf 136901614297257) (lf 5973352481) (lf 3391835)) (node (lf 10625612834976674545680) (lf 117661167575174) (lf 68726792478797) (lf 131951059927056)) (node (lf 129205167022219) (lf 7583965201) (lf 136905641320629) (lf 131954281152576))) (node (node (lf 918828892453707914) (lf 7852204085) (lf 136903762043033) (lf 3457327)) (node (lf 119307280490633) (lf 12550824107) (lf 57731273482311) (lf 3309929)) (node (lf 30239724199943) (lf 14564270217) (lf 1974503) (lf 138548666662936)) (node (lf 26941189349391) (lf 12470404365078758055954) (lf 136905641238745) (lf 138553095848026)))) (node (node (node (lf 1105927) (lf 91880723694654925561987088) (lf 7852466261) (lf 8658067577)) (node (lf 1812127763) (lf 101167352135846) (lf 1810525) (lf 3473729)) (node (lf 837755303000948874) (lf 16979959965) (lf 66528037642281) (lf 3309941)) (node (lf 7046897705) (lf 7315497035) (lf 64329148555315) (lf 1917034))) (node (node (lf 84122371432583) (lf 1466419) (lf 1540279456911474758) (lf 3293443)) (node (lf 117108257235091) (lf 66524816023593) (lf 121510733389981) (lf 3440975)) (node (lf 121506572181645) (lf 1745101) (lf 58830516477995) (lf 3506559)) (node (lf 32438747488267) (lf 5436432399) (lf 68727597867123) (lf 117660227125306))) (node (node (lf 10403045515) (lf 133603213615283) (lf 5973401625) (lf 3195173)) (node (lf 118209782145171) (lf 136901614280857) (lf 1585337443753263136) (lf 3318163)) (node (lf 106113677861009) (lf 5973286983) (lf 68726792233005) (lf 85772107743256)) (node (lf 3288703019) (lf 132505178579089) (lf 139104933028021) (lf 119861129461846))) (node (node (lf 3154239499) (lf 16443154611) (lf 1117012018828214424) (lf 3162419)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 1612345298024710182) (lf 3457387)) (node (lf 10846928735012546469894) (lf 6107537483) (lf 1892527) (lf 105563585773596)) (node (lf 1360113478899384334) (lf 133605092925651) (lf 136905573990584) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 14832804051) (lf 8658034801)) (node (lf 5570256915) (lf 100617260679318) (lf 6241869853) (lf 3178821)) (node (lf 1286173) (lf 1135012671294636188) (lf 136904835915977) (lf 3424633)) (node (lf 15637749927) (lf 7315628109) (lf 1666395641519685682) (lf 2064508))) (node (node (lf 110512261177481) (lf 63225475784723) (lf 119311441748119) (lf 3482023)) (node (lf 1237015) (lf 94300641436780481642561560) (lf 1135028616763703500) (lf 3293523)) (node (lf 1318945) (lf 56630687899719) (lf 1630361895557480490) (lf 1179664)) (node (lf 10994520702001000833034) (lf 183623811153934) (lf 68727329415221) (lf 131953878499386))) (node (node (lf 13624369291) (lf 133603213598867) (lf 8120901705) (lf 3326245)) (node (lf 963870385950048390) (lf 136901614182553) (lf 194620672491619) (lf 3514795)) (node (lf 1417385) (lf 7047159881) (lf 132507057873101) (lf 105563317338136)) (node (lf 1417387) (lf 50033618231379) (lf 2039929) (lf 133055269191766))) (node (node (lf 79174434898054) (lf 1482901) (lf 1558296054712647754) (lf 3424567)) (node (lf 50031738724379) (lf 16980123835) (lf 15638257831) (lf 3244397)) (node (lf 100616656707719) (lf 7181262859) (lf 62129722499121) (lf 128653330300956)) (node (lf 792729753094504590) (lf 120410953375891) (lf 2072701) (lf 136355146301546)))) (node (node (node (lf 10134610055) (lf 132504104607917) (lf 16443449557) (lf 8657969217)) (node (lf 10403111059) (lf 35737953558569) (lf 6241820701) (lf 3293509)) (node (lf 10805813403) (lf 1441222253865271328) (lf 132506789159081) (lf 3375485)) (node (lf 12416524425) (lf 13758980237) (lf 134706483585203) (lf 102266795671606))) (node (node (lf 2885804043) (lf 63225878437907) (lf 118761685926038) (lf 3490065)) (node (lf 47832446984199) (lf 106115288719529) (lf 1135028616360984732) (lf 3473751)) (node (lf 4362346525) (lf 12027736550504451858438) (lf 1941613) (lf 117657408552976)) (node (lf 96218878664843) (lf 663629) (lf 13724936101522781667380) (lf 117660629778496))) (node (node (lf 95117487743115) (lf 1482805) (lf 136903762043093) (lf 3244331)) (node (lf 84122774184073) (lf 172627285393450) (lf 15705358563) (lf 3342691)) (node (lf 1368103) (lf 13490512009) (lf 1135039063399416012) (lf 128653061865496)) (node (lf 1941677) (lf 63228026216531) (lf 13872528070710125199448) (lf 128657491050586))) (node (node (lf 114910844559497) (lf 31339772796951) (lf 121510733439179) (lf 3277113)) (node (lf 10404368996933625331722) (lf 16980074669) (lf 1044962122311188646) (lf 3408241)) (node (lf 127005875364007) (lf 129206375243915) (lf 13577380161132188794928) (lf 138548935098396)) (node (lf 35737416622121) (lf 981902380739747986) (lf 1711438235534524508) (lf 138554572243056))))) (node (node (node (node (lf 1204359) (lf 62126769446957) (lf 6241820755) (lf 16980484317)) (node (lf 7674638256168252850312) (lf 101717107957911) (lf 120960977551514) (lf 3522875)) (node (lf 120409073885339) (lf 16980123821) (lf 66527500755017) (lf 3391859)) (node (lf 3825541159) (lf 1679437) (lf 1085497268139327664) (lf 1753174))) (node (node (lf 13356032135) (lf 132504104607889) (lf 48934106587207) (lf 3227907)) (node (lf 14161436819) (lf 35737953542169) (lf 139103053766869) (lf 3342667)) (node (lf 10805813389) (lf 178126521466952) (lf 1925227) (lf 3408255)) (node (lf 32438747504683) (lf 14832738445) (lf 1099011914909499570) (lf 136351656640566))) (node (node (lf 10403029131) (lf 100617462112403) (lf 5973401685) (lf 3490077)) (node (lf 100615582834823) (lf 136901614297241) (lf 1585337443753328720) (lf 3490139)) (node (lf 88521223381137) (lf 126457260597382) (lf 68726792478765) (lf 133050571571216)) (node (lf 1053937981860438154) (lf 7583965261) (lf 139104664576213) (lf 133053792796736))) (node (node (lf 1171471) (lf 12416622771) (lf 136903762026649) (lf 3506479)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 1612345848116297798) (lf 3342697)) (node (lf 56628540203047) (lf 15638012041) (lf 1974447) (lf 1277980)) (node (lf 26941189316623) (lf 12470512451469814947858) (lf 136905641107641) (lf 128658296356966)))) (node (node (node (lf 1543626759) (lf 106114751783085) (lf 5973385237) (lf 8658067569)) (node (lf 3422740499) (lf 101167352135830) (lf 6241869909) (lf 3506497)) (node (lf 981886983818403986) (lf 864793395117523100) (lf 13282160193960348811304) (lf 3342709)) (node (lf 11879653543) (lf 6241787981) (lf 63228563054643) (lf 1966192))) (node (node (lf 92919001325703) (lf 32439284441139) (lf 1540279456911474710) (lf 3326211)) (node (lf 99516339658901) (lf 66524816023577) (lf 139103053766813) (lf 3457359)) (node (lf 14832345237) (lf 14228750536) (lf 1630362445917470794) (lf 3539327)) (node (lf 58827831894059) (lf 5436399631) (lf 66528306159701) (lf 119859250413626))) (node (node (lf 11476787339) (lf 102816619585683) (lf 66526426882073) (lf 3227941)) (node (lf 118209782145159) (lf 106115288604825) (lf 1585337443484827680) (lf 3375457)) (node (lf 88521156264080) (lf 7047028807) (lf 13429788191944845393964) (lf 1245208)) (node (lf 7315234859) (lf 132505178546321) (lf 1117027414004367540) (lf 126458199326806))) (node (node (lf 3154239495) (lf 1515701) (lf 1794139) (lf 3277107)) (node (lf 7969822190145161576584) (lf 12953542837) (lf 15638257891) (lf 3506539)) (node (lf 10847144912192706764806) (lf 7181279307) (lf 131957100691630) (lf 117658213859356)) (node (lf 1360112928808026126) (lf 118211795902611) (lf 1121530463204868280) (lf 138553901154406)))) (node (node (node (lf 4764917767) (lf 106114751783057) (lf 16443416787) (lf 1056889)) (node (lf 5570453523) (lf 1515577) (lf 68725718605909) (lf 3195205)) (node (lf 51129505521691) (lf 1581121) (lf 136904835915945) (lf 3449251)) (node (lf 12416589993) (lf 14027432139) (lf 1666395090623021106) (lf 105564793733166))) (node (node (lf 110512261243017) (lf 32439284424723) (lf 119311441649815) (lf 3514795)) (node (lf 30238247673875) (lf 106115288719541) (lf 995415378645057692) (lf 3359063)) (node (lf 35736342732825) (lf 6912925767) (lf 15906726091) (lf 95667175669776)) (node (lf 10994736874783114616842) (lf 183623811121166) (lf 68727597867093) (lf 133053390143546))) (node (node (lf 13624500363) (lf 837769598330101906) (lf 5973286937) (lf 3162407)) (node (lf 1253401) (lf 7084382990303170461848) (lf 194621209362531) (lf 3539297)) (node (lf 1482921) (lf 14027399367) (lf 139104127639757) (lf 117657945423896)) (node (lf 1450157) (lf 63227757764691) (lf 66528306077785) (lf 136353804124246))) (node (node (lf 95667109314694) (lf 2007221) (lf 1558296054712647706) (lf 3473719)) (node (lf 50031738707987) (lf 12550840477) (lf 128108608413863) (lf 3342701)) (node (lf 127005875314855) (lf 58829979607051) (lf 62129454063665) (lf 131951865233436)) (node (lf 1450033) (lf 133605092909203) (lf 68727329366109) (lf 138554169589866)))) (node (node (node (lf 11208351879) (lf 132503030833297) (lf 16443482325) (lf 1056833)) (node (lf 12013723795) (lf 35737953558553) (lf 8389369933) (lf 3342661)) (node (lf 10537361557) (lf 1441222253865205792) (lf 136904835670185) (lf 3391869)) (node (lf 15637881001) (lf 14832771277) (lf 133605898215603) (lf 105565330604086))) (node (node (lf 5033287691) (lf 11289668611578937106450) (lf 972895731106496662) (lf 3211543)) (node (lf 10256632912558071889926) (lf 106115288719513) (lf 6241853521) (lf 3490135)) (node (lf 2214797329) (lf 127008023060679) (lf 68727060930667) (lf 119856431841296)) (node (lf 102815948431499) (lf 663625) (lf 13724936103172250435636) (lf 119859653066816))) (node (node (lf 112709673787531) (lf 3825639475) (lf 119311441764505) (lf 3309867)) (node (lf 119307280507029) (lf 172627285393434) (lf 16242229475) (lf 3424615)) (node (lf 30239724216359) (lf 14564335817) (lf 1135039063399415980) (lf 131951596797976)) (node (lf 15906218125) (lf 50033618214931) (lf 13872528070710125199416) (lf 131956025983066))) (node (node (lf 6493974569610265067656) (lf 1396146674501828646) (lf 121510733439131) (lf 3359035)) (node (lf 102814874558611) (lf 16980074653) (lf 1908841) (lf 3457393)) (node (lf 127005875298439) (lf 129207314768011) (lf 13577380161131920359472) (lf 1425454)) (node (lf 62125695688745) (lf 1089988771796639890) (lf 1711438235534458972) (lf 136355683172466))))) (node (node (node (node (lf 1204363) (lf 62126769446953) (lf 7852433491) (lf 139104597410012)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 990912328639266970) (lf 3350935)) (node (lf 120409073868947) (lf 16980123805) (lf 66527500754985) (lf 3424627)) (node (lf 3825606697) (lf 5436448843) (lf 1990771) (lf 1785946))) (node (node (lf 7305658333200028598407) (lf 7084346957107568115856) (lf 48934106587159) (lf 3260675)) (node (lf 7748434236364146507923) (lf 66524816023605) (lf 121510733455517) (lf 3359055)) (node (lf 14832378013) (lf 1679561) (lf 59930565173323) (lf 3441023)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 133605831098546) (lf 138550679928886))) (node (node (lf 11476770955) (lf 133602945179827) (lf 5973401673) (lf 3293473)) (node (lf 118207768879239) (lf 106115288703129) (lf 1585317652275527712) (lf 3539291)) (node (lf 106113677893785) (lf 1646665) (lf 68727060930637) (lf 136349106503696)) (node (lf 1053944578930204810) (lf 7583965257) (lf 139104664576181) (lf 136352327729216))) (node (node (lf 1140973575) (lf 1482931) (lf 136903761928345) (lf 3522863)) (node (lf 7969714099905612644488) (lf 12550758555) (lf 1612345848116297766) (lf 3359083)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 1925351) (lf 100066027552796)) (node (lf 1360113478899417126) (lf 12470512453668838203410) (lf 136905574121688) (lf 131956831289446)))) (node (node (node (lf 2617368583) (lf 97318524526737) (lf 7852499029) (lf 1056893)) (node (lf 5570224147) (lf 828762948696850582) (lf 6241869901) (lf 3522881)) (node (lf 981886983818403978) (lf 1135012671697354924) (lf 13282196226605859799080) (lf 3252619)) (node (lf 12416524455) (lf 7315529805) (lf 1666395641519816786) (lf 1982578))) (node (node (lf 92919001391241) (lf 63225610018867) (lf 1540279456911376406) (lf 3350935)) (node (lf 117108525703317) (lf 66524279021593) (lf 139103053717661) (lf 3490127)) (node (lf 14832345229) (lf 1630279) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 58827026554891) (lf 5033746447) (lf 66528306159669) (lf 126456320278586))) (node (node (lf 13624270987) (lf 133603213631667) (lf 8120901717) (lf 3260709)) (node (lf 819738705199775878) (lf 136902151184553) (lf 1859683) (lf 3408225)) (node (lf 105563922071704) (lf 5973352521) (lf 13429788193594314162220) (lf 100065759117336)) (node (lf 3288702989) (lf 131955422757064) (lf 1135041812513849524) (lf 128657222615126))) (node (node (lf 96216999387275) (lf 12416622741) (lf 51133398278219) (lf 3309875)) (node (lf 7969822190145161560200) (lf 12953542829) (lf 128108608643271) (lf 3539307)) (node (lf 100617059377319) (lf 7181393995) (lf 1974385) (lf 119857237147676)) (node (lf 11879702695) (lf 133605361361107) (lf 136904768684216) (lf 131957099724906)))) (node (node (node (lf 9597689991) (lf 132503030849681) (lf 14295916693) (lf 8658034753)) (node (lf 10403094675) (lf 35737953558581) (lf 68725718605853) (lf 3227973)) (node (lf 10478164982626875818004) (lf 35737953509409) (lf 136905372803273) (lf 3187075)) (node (lf 11879653513) (lf 14832738507) (lf 134706483716307) (lf 131953073193006))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 118211661586583) (lf 3547567)) (node (lf 47832447000599) (lf 101717107974297) (lf 1135028616763703452) (lf 3408215)) (node (lf 2214830105) (lf 5839052807) (lf 15772442795) (lf 102264245534736)) (node (lf 10994736881380184383498) (lf 183623408467982) (lf 68727597867061) (lf 136351925076026))) (node (node (lf 7453250302387237781643) (lf 1089971177462849682) (lf 8120901657) (lf 3309863)) (node (lf 31338296188951) (lf 9150449853405433594024) (lf 194621209395299) (lf 3162467)) (node (lf 1482925) (lf 14564270279) (lf 139104396091597) (lf 119856968712216)) (node (lf 15906250925) (lf 63228026200147) (lf 66528305946681) (lf 138552827412566))) (node (node (lf 1187857) (lf 1499191) (lf 1558296054712582170) (lf 3522871)) (node (lf 50031738707979) (lf 16980074677) (lf 15504007335) (lf 3285391)) (node (lf 127004935774343) (lf 12175328519691929477130) (lf 13577380161132188991568) (lf 133051376877596)) (node (lf 35737416622125) (lf 133605361344659) (lf 14020102025498824900700) (lf 133057014022256)))) (node (node (node (lf 13355835527) (lf 106114751733905) (lf 14832803989) (lf 3162371)) (node (lf 14161207443) (lf 66524816023607) (lf 6241755165) (lf 3211591)) (node (lf 10537361549) (lf 11806492703664302850080) (lf 1080992019110232232) (lf 3416479)) (node (lf 15637749897) (lf 15906513101) (lf 134156727894226) (lf 119858981978166))) (node (node (lf 2885902347) (lf 11289920813158069854226) (lf 118761685827734) (lf 3277079)) (node (lf 10256777027746147745798) (lf 136902151184567) (lf 6241853473) (lf 3211609)) (node (lf 4362346521) (lf 118210990497927) (lf 62129722712141) (lf 126453501706256)) (node (lf 129205167038635) (lf 925777) (lf 139104933028083) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 7852171315) (lf 136903762043081) (lf 3359023)) (node (lf 119307817394327) (lf 172627285327898) (lf 16242262243) (lf 3457383)) (node (lf 56628003282983) (lf 15638077641) (lf 1080994218401956012) (lf 133051108442136)) (node (lf 1433647) (lf 63227757748243) (lf 13872528070710125068344) (lf 133055537627226))) (node (node (lf 7674566190327676371080) (lf 1396146674501828630) (lf 120410684874907) (lf 3391803)) (node (lf 120407060603027) (lf 12953493661) (lf 66528037642343) (lf 3482023)) (node (lf 1035923583082487942) (lf 128657491853515) (lf 16175177937) (lf 1490998)) (node (lf 35737416622097) (lf 1089990970819895442) (lf 139104664527069) (lf 138554706460786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e52401c3f10871 0x1ce23cac2030412 0x1cd63ca87350402 0xcb23cac3bf0761) (w 0x115c3ac480586ba 0x1a22404c4ff100f 0x115c3ae480b8e46 0x18dc347480d8ff2)) (q (w 0x201e40387ea8d1f 0xcb2389c7150e25 0x1c8c32f480f88c2 0x204e27f85da9023) (w 0x205631c87210c11 0x1b3440bc7230e41 0x206e26688198c12 0x1cfa33ec7230cf9))) (q (q (w 0x1cca40ec7e70792 0x1b7a40fc78d0792 0x208e27588218c66 0x182440bc8170e21) (w 0x197e405865e904b 0x2012413c2950519 0x1c8c37c4829872a 0x18242be87211057)) (q (w 0x20be1d3832c905b 0x1bca418c6cd0999 0xc942a686970e1e 0x18ee369863a8a9b) (w 0x1be2419c16503cd 0x80418f48119022 0x1f742498774906b 0x20e63958608906f)))) (q (q (q (w 0x20ee30486370e59 0x7a241ec0c7087d 0x1df43c0883f835a 0x13342ec857c9083) (w 0x1a2436686f9063e 0x211612980089087 0x1924335c7170cd5 0x9f2423c151047e)) (q (w 0x16dc2fc4849853e 0x142c2bc484b8c16 0xd7421f484d83fa 0x99412a484f86aa) (w 0x214e23185ee90a3 0x56242ac5bf0b45 0x1c7c3674857858e 0xc1c3c948598e3a))) (q (q (w 0x1b4242ec78310b7 0x2186346885f8da6 0xc8a431c6ff0d59 0x18743c148658442) (w 0x1abe36986ae90cf 0x18c433946658cca 0x19ce08180088c63 0x404004486981fe)) (q (w 0x1c8c360486b81fa 0x1a0a437c6cd10db 0x1c7c33f46358c6a 0x18d631a86c48d07) (w 0x21c643588690f59 0x194c192862f0d39 0x1c9e393860890e7 0x215a41dc83b0ced))))) (q (q (q (q (w 0x11744074857859a 0x21d63198662901f 0x43608780070219 0x1ae2087c22b05b9) (w 0x1c8c35a46b98e2a 0x198c37f87288d6b 0x21de0f586638c12 0x1aaa333c6370ccd)) (q (w 0x5ec14946ab8d72 0x21ee254832c90f3 0x1c7243ec6b50d99 0x118c2f5487f8e3e) (w 0x220e0c981589103 0x54433c87190c95 0x221610681588cf3 0x193c12086290cd9))) (q (q (w 0x19b634983248c53 0x194a443c2cd02b1 0x1a74317c1510c5e 0x17aa130c32504c2) (w 0x84444246538b7e 0x17bc2e18882910b 0x218418e48838bd6 0x222e0e080089113)) (q (w 0x1682446c3f30875 0x1c8c353488f8b7e 0x1b0e38f86c29123 0x182c3e346b78d6e) (w 0x185c3c848938c22 0x16fc2f348958f06 0x184c30d87c6912f 0x226e30a87909133)))) (q (q (q (w 0x2c244ec30502b1 0x4b6139841f025a 0xa2a139c42f0f09 0x22140f7889f84ce) (w 0x228e08680569143 0x227e0bd889f1109 0x22963f483db0fb1 0x182418e880b0e41)) (q (w 0x202e27f84e88e43 0x1e3c453c4d10f15 0x2c613480b09153 0x10ea134c4ab0261) (w 0x1caa455c45d07da 0x18543fc472b8da6 0x93414648ad8c32 0x18cc37e48af8182))) (q (q (w 0x1b9e39186e69163 0x1f2383c7150e0d 0x89a023c047009a 0x6741b34227832a) (w 0x22ce38b861e8e47 0x22d60a880010c92 0x177a45bc1a7035e 0x16ac3c848b988ae)) (q (w 0x1c1638f87049177 0x1f0245ec1ad03d9 0x1e4a45fc7f3053e 0x197c18e48bb9176) (w 0x187c00048c183d2 0x21fc37d461f8c42 0x1bee2d585928c43 0x1d82461c71f0cc1)))))) (q (q (q (q (q (w 0xc42462c29d053e 0x1e62463c15302aa 0x1a12464c7b7035a 0xa8c45c46378c6e) (w 0x22e60b284ea8d0b 0x1a9a33ac6330ce9 0x18cc34546a79056 0x20ae2d486068c67)) (q (w 0x3b2319c6330df9 0x154430348cb832e 0x233e14f8782919b 0x20aa43dc4a510f5) (w 0x1baa468c58f0a76 0x1a0634086eb8dfe 0x173233ac6750dbd 0xb7236fc60704ea))) (q (q (w 0x6b429848d3846e 0x14c434082de91ab 0x235e38f86e88d03 0x14ca46cc41507f9) (w 0x18dc16d48db89a2 0x204640881e891bb 0x9f2374c8c30dd1 0x1c5c35848c382ca)) (q (w 0x139246fc6930d63 0x1c5c35048e189fa 0x1e5c0ff87428d43 0x17f23cbc1df0402) (w 0xa8c3e348e38a7a 0x239e1f8848891cb 0x1b72474c53d0af5 0x106419646dd8e2a)))) (q (q (q (w 0x23ae11582928e2b 0x179c2f782710b9d 0x1efc26887c084e3 0x2346468852c91db) (w 0x147a33ac6750501 0x23be2f385eb033a 0x5fa478c6eb0a61 0x23d614688f3831e)) (q (w 0x7d419148f78526 0x23ee136832291f3 0x18e631c871b0bf9 0xc9400088b30d25) (w 0x22ce13382548d27 0x23f62b5856909b5 0x180c47fc2750ba1 0x240e47e85a09203))) (q (q (w 0xbaa482c24f0525 0x21cc0a84907849e 0x24260ea832290e7 0x179a485c41b0c0d) (w 0xcc196490d8a3a 0x183c30e87c88067 0x244644484c8921f 0x12de25b832b0971)) (q (w 0x1c0225cc3c90999 0xfc421d47018da6 0x20f6407883c9227 0x17aa48ac41d0b3d) (w 0x54248bc5e7033a 0xe5c24146298c52 0x93c2d349198912 0x2476122828c9237))))) (q (q (q (q (w 0x205e30488170bbd 0x2064264491f8b56 0x248e36187249243 0x1244492c60908e6) (w 0xdc434949278c1e 0x14c1c0436b86d6 0xc6a1b8c4830902 0x166c2e649298c22)) (q (w 0x18e4360492b84d6 0x10d4210463988e6 0x14f42964421886e 0xf741e986928d83) (w 0x1ca63948608925b 0x5c01b46ff8dfe 0x1b4200bc0870106 0x93c2d046d18e02))) (q (q (w 0x14041e385768e03 0x24c61df857a925f 0x9fa499c3bf0995 0x1bfc356483b9076) (w 0x56249ac3b70d5b 0xefc2bb4937859e 0x24ee02c80569273 0x133249ec1c3120d)) (q (w 0x87c191493f877a 0x250e24589209283 0x18224a2c18d02fd 0x252638f89478e4a) (w 0x25362fc894b8e3a 0x1cae304872b0d79 0x24824a7c335085e 0x26c47b49518942)))) (q (q (q (w 0x2556160829092a7 0x1244490495782e6 0x1c7438f872492b3 0x256e4a585f68e4b) (w 0x39234ec69d0649 0x1b4c35e495d8056 0x182439285fc8d7b 0x257e0e188448e4b)) (q (w 0x19da4b0c3450871 0x8c21d46778d22 0x4fc49040238872 0x6760ce83228d23) (w 0xefc3ca86a70aed 0x258601189608d4f 0x1bf24b1c2c30bdd 0x1bfe2bb86fd8dfe))) (q (q (w 0x5fa4b2c8251025 0x259e145828d0042 0x17824b4c3350855 0x13fc2724825904a) (w 0x25b615d828a92d7 0xa324b7c72b0855 0x91c2d04971813e 0xefc26249738b86)) (q (w 0x1a5e34b832492eb 0x1c7438f86cf12e9 0x15dc31085f68e3b 0x19fe4a4867e8e3f) (w 0xb8c12a494985be 0x25de28885e692eb 0x181a4bcc8190989 0xcbc21e497b8b7e))))))) (q (q (q (q (q (q (w 0x25f6015807e887b 0x17bc4bfc1930a3d 0x260e2d485fa9303 0x167a34dc69b0649) (w 0x9ac2e84985899e 0x15324c3c59f0b4e 0x2064265498983a2 0xf741e9836a9317)) (q (w 0x237e46f8324931b 0x17aa4c7c45b12c1 0x1b4c362499188ca 0x264e08484888d8b) (w 0x11d233fc67f05b9 0x1e52491c6091246 0x2740044795866a 0x265e0ad84e6932b))) (q (q (w 0xa4a4b7c33512dd 0x84145499991e6 0xafc2f5499b851a 0x26604c80b0933b) (w 0x204a058c41d1201 0x30c45548138c26 0x1a1630a86849157 0x2132480c0c512ad)) (q (w 0x186425c484d8c26 0x227e190889e8973 0x2442353c6190d4d 0x184439049118c3a) (w 0x210e30b884292af 0x2315c62b0001 0x188c000462d8c5a 0x189631280008c47)))) (q (q (q (w 0x542000c6270001 0x192c0a846278c92 0x192e32681508c93 0x542326c64f02a1) (w 0x1a5419241518ca2 0xc9634c83248c9f 0x1912304c72d0c11 0x1c5c36b46458da6)) (q (w 0x195638b86548ca3 0x1a8a32cc7170cb1 0x1c6431146958e32 0x192638c86488c47) (w 0x1892327c7190c9d 0x1c3c32546258e1e 0x1a5e38786968c97 0x1932000c6f70001))) (q (q (w 0x1bdc192464d8dee 0x191e3658646864b 0x18aa34cc6cb0d65 0x1b2c34d462b8d96) (w 0x19c634386708d37 0x24aa316c6870c59 0x184418c4687882a 0xc8619088a08d47)) (q (w 0x2142359c60f12b1 0x640bf46cb850a 0x1b5e1b784788da7 0x168237bc36f1249) (w 0x21ca387c3fb014a 0x23da38bc5050a0e 0x71238cc005013e 0x1c05182eb03a6))))) (q (q (q (q (w 0x228640a86888e5b 0x249640a871b0bf5 0x15ea37ec6fd0af5 0x8840ac46338c66) (w 0x19be315866e9257 0xeda4acc21b1255 0x104c48a46ab8d56 0x168420a85a6922b)) (q (w 0x157e0ed855e933f 0xfea4c2c3d11309 0x133c2d349a1813e 0x5f60be82909347) (w 0xc724d2c62d0db5 0x228418f46338c66 0x26a61e885a2934f 0xf444d149ab8456))) (q (q (w 0x6a443949a38456 0x26be29e8724935b 0xdc237ec53d0df9 0xce41da49b187de) (w 0xdbc31c49b380ce 0xb2449b46398a7a 0x26d6450831a926f 0x10b24dbc3db1245)) (q (w 0x16a42c749b9816e 0x1b8e34d86e29377 0x26f632486e10a19 0x10ac29686eb0d75) (w 0xf6c1b7833509a2 0x26fe04d80088d77 0x21ca4e0c2ff02b1 0x15da4e1c5490a8e)))) (q (q (q (w 0x9b40ac49c58a7a 0x157e2af8606938f 0x1c624e4c5c90c0d 0xcbc2204719814a) (w 0x273600f84409397 0xf924e7c13b1221 0xefc4bc49d191be 0x14360c5850c93a7)) (q (w 0x275625784b10659 0x1bd24ebc8870645 0x5d44aa46f58c5e 0x242e20c890a92ab) (w 0x2766111821d02b1 0x17724edc13f0635 0x2776285857d030e 0xffa2fbc53d0bed))) (q (q (w 0x277e21f8439013e 0x1a6a4f0c3d108e9 0x1a6436c49e3870a 0x13921f2c4d507ca) (w 0x341db43a98752 0x16ea19bc337085e 0x167a4f2c5e104c6 0x176a2e2c5c507d6)) (q (w 0x32421f49e593ca 0x171e2e385a093cf 0x27a61c683890761 0xec401e800d0c59) (w 0x23c1f349eb876a 0x177a1f3c42b085e 0x562286c5db0a1a 0x1b2425149ed843e)))))) (q (q (q (q (q (w 0x2541f144a38d2e 0x19ca1f1c5910b1e 0x19ce240848507e6 0x524364c2250645) (w 0xec401e837693df 0xe6c03f49f1876a 0x27ce1f980088737 0x15dc2be83931311)) (q (w 0xcbc21f49f589fe 0xe4c1c4852c93ef 0x27ee31786e493f3 0x13224fec33d0871) (w 0x261a4ffc5fb10b2 0x16ac2fb4a01922a 0x4241be84849407 0x281e04c80ea940b))) (q (q (w 0x282617582fb0389 0x282e175826704ad 0x283606380c30011 0xff2507c0a9014d) (w 0x43a508c4850146 0x43e24185a301e2 0x284e10382ab0d45 0x261a50ac4db130d)) (q (w 0x14ec2c24a1787a2 0x286e1e8842a9433 0x1cb250ec5d70bf5 0x81c18c472d814a) (w 0x16dc2da89c30556 0x15da50fc5fd0bf6 0xcf44ef4a218a8e 0xf442c94a238652)))) (q (q (q (w 0x1b7a513c22b144b 0xe042424a298aae 0xff400380a31457 0x93c1454a2d86e2) (w 0x28c625084ca945f 0x28ce25584a70659 0x6d6325865b0369 0x19b2325c3bf1315)) (q (w 0x17f2350c9f10d42 0x216625084cb10b2 0x234251ac5570c0d 0x120c24283d106d2) (w 0xa44132825891a3 0xa5418f4a378526 0x117c22d832c9473 0x126422284c488b7))) (q (q (w 0x119c232832c9477 0x28fe1688322947b 0x2012520c41d04e1 0x9c2402c419073a) (w 0x562521c3290a2e 0x1202522c1d5032a 0xb4c0ac4a119422 0x10fc27a8290948f)) (q (w 0x292606485ef09eb 0x17a2525c0ff0905 0x1372526c5cb0572 0x1c1c2c74a4f8ace) (w 0x294e2688a518e4e 0x173a52ac24d0525 0xb0c0ac4a5784ea 0x258e28a896294b3))))) (q (q (q (q (w 0x14e252dc02f01d9 0xc2c0ac4a5d86d2 0x25a2530c30914bf 0x29963958a6387b6) (w 0x169a533c7070e4d 0x21ec4bd4a6987ee 0x29b610e858494d7 0xe661d183990901)) (q (w 0x5f2537c4a912f5 0x217c376417d818a 0xfc41cc845a94e3 0x27161df89c494e7) (w 0x168a50dca1b0b3d 0x29ba53ac5c30496 0x1f2537c45b14e6 0x155c4bd4a7380be))) (q (q (w 0x1c3c2cf4a77865a 0x29e612789668e1f 0x26e253dc1990a3d 0x272419649b98896) (w 0x28cc24249c990f6 0x16cc117859094fb 0x2a0605580a694ff 0x562541c5ab0bf5)) (q (w 0x2a1e1828a858602 0x18ba544c3290969 0x139a102c205040e 0x211a0b0c50702c2) (w 0xcbc2724a8b84ba 0x1a6c38585b8951b 0x2a461cb8714951f 0x2a4e1fa80cb0875)))) (q (q (q (w 0x122254ac5c10b3d 0xbaa54bc3f7020e 0x1a6c3854a9984a6 0x15dc36884cc9537) (w 0x2a7e22484cc953b 0x292a550c35109c9 0x10441ff4a4b87ee 0x28a61958a289547)) (q (w 0x2a9628a82d30bdd 0x2a9e28a82c30bd1 0x13342f08575063d 0x205442f87130d12) (w 0x15f22f0c8390e4e 0xf6c21646d18da2 0x2aae1ed842a9553 0xa0231ac63505bd))) (q (q (w 0x8ac1454aad816e 0x8f4338869c955f 0x17aa559c25f1563 0x20142f34ab58b96) (w 0x1abc3764ab78c0e 0x2ae620d85ce8ddb 0x4e44ff4abb8bd2 0x22c449849ff8942)) (q (w 0x56c26784e6957b 0x22c41df857c957f 0x14f438e85fc9583 0xd840cc85228e3b) (w 0x16dc2da89c29587 0x2b1607984749387 0x124c3d382fd0ecd 0x103413047678922)))))))) (q (q (q (q (q (q (q (w 0x45c0c381cf0722 0xab43d241178232 0x73e1b784768233 0x132a130c4570f49) (w 0x115c49043918782 0x1e9e0488846881b 0x189a563c2a70635 0x273a564c1f703f6)) (q (w 0xa9418d49cf8926 0x7dc0fd81509597 0x2b3e13382ea959b 0x2b4620d84110b3d) (w 0x10441fd4ad389b2 0x268620889a095ab 0x298a56bc36f0a65 0x2792355c3350d56))) (q (q (w 0xb3419149e59536 0xc0c4e04a9b843e 0x67c1b2801695b3 0x170c2d04017810e) (w 0x26143604adb8496 0x2b761768158930b 0x4e43b24adf85de 0x2b8e43d848295c3)) (q (w 0x2042520ca410bcd 0xc4a408c8e9035a 0xa1c1754ae584ce 0x167c135825495cf) (w 0x15142fc4ae98b4e 0x10ec1ab834495d7 0x2bbe1f98aed8882 0x169a578c3f10b4d)))) (q (q (q (w 0x2bce1f8859f04d6 0xfc457982550b4d 0x282e0e08a0a95eb 0xa32374c6e90a61) (w 0x5fc0aa818f04b2 0x57c45a4af7946e 0x19643134af982ce 0x2bf6382859295f7)) (q (w 0x9f257fc66703cd 0x197c0f34b01846e 0xd841ac843e8cbf 0x295e3018a569607) (w 0x2c1657b801d146d 0x1bea4fbc44313ed 0x104c24246fb8456 0x2aba583c99307fa))) (q (q (w 0x18dc0f382db02b6 0x8b416d4aaf8cce 0x23ae0ad88ea9613 0x17e2585c4d10fb5) (w 0x13442c84b0d8a7a 0x2c462df8700961f 0xe5c13389750a71 0x14e24bac5550c0e)) (q (w 0x2c4e303847b05c6 0x14d430282e50909 0x1c3c2f488511626 0x25d4196845b06c2) (w 0x16fc2d0859f014a 0xbec0ac497595a2 0x245c42882651627 0x167c05289750bd6))))) (q (q (q (q (w 0x1cca132c5bf0b42 0x8043c1497580d2 0x2c5e19a83b4962b 0x2a7258cc66303d9) (w 0x21da54ec619077e 0x230c3be487782ca 0x1e1c24887929637 0x1e2419a86a6963b)) (q (w 0x1fea353c7850f1a 0x18342bb4b1f8c36 0x2c8e1df83b29643 0x2c963c1813b0ec9) (w 0x182249cc6191271 0x18ac32e4b2791ba 0x74c0e34b298366 0x2cb619a87889657))) (q (q (w 0x2cbe0bc80c50525 0x2cc63df83350f75 0xe02599c41307f5 0x181a1c0c4891232) (w 0x1a1c23e8b3583b6 0x2cde224896888fb 0x2ce60ca818f03e5 0x2cee24884930ef5)) (q (w 0x2cf63bc84570e95 0x1d5e3f084570ead 0x135259fc8910765 0xec236dc62f0db6) (w 0xdbc1d94b4186de 0x2d161fa8aec9687 0x1f8a5a3c1790525 0x2cee59d876f0942)))) (q (q (q (w 0x1d125a4c5ab0fe1 0x136a5a5c7490b56 0x26a25a6c5610ac6 0xb3c19149a98b52) (w 0x2d4629e878a969f 0x33a5a9c4a10ec9 0x225aac43b0046 0x2d660388b5780de)) (q (w 0x5c45adc07103e5 0xd844bf4b5d8426 0x2d7e2f485eb12ff 0x173c20d83291301) (w 0x18342fc441b96be 0xdf408184849303 0x2d8e30e89a696c3 0x39a5b2c4ff0af1))) (q (q (w 0x15843c54b678062 0x2dae2b2877c96d3 0x1482085c0530215 0x17a2290c5850ac6) (w 0x18743484b6d84da 0x1aee35d87868d23 0x245a5b7c1950b09 0x19dc5564b718c06)) (q (w 0x1e2436a878502ca 0x158c264845b0efa 0x187409f85570aca 0x1e0c3a6877f0b0a) (w 0xb3c16982c3032a 0x110c2458519052a 0x187440d4aad900a 0x1ccc3c181410782)))))) (q (q (q (q (q (w 0x17fc2c289d90442 0x110c4028aad0bd2 0x1e1a556c51916e2 0x13241e8849306e2) (w 0x1a3435a885f1372 0x187409f831b0d12 0x1d343bf87650f0a 0xb0c17e845b0f06)) (q (w 0x155c14a82cf05a6 0x146430388cd0bd2 0x4fc4da46b58886 0x16141dc881a9373) (w 0x1d9409d831d03ea 0x1aea5b8c61d05fa 0x110c2b18789145a 0x1aee3c2878b0f1e))) (q (q (w 0x1aea516ca670b21 0x154435dc55708b6 0x2dc22a8caad0a76 0x187422185511142) (w 0x2ab435a85bf0b92 0xbcc3c145518a32 0x10e43c245518aa2 0x163c197833507a2)) (q (w 0x1c14454816509d6 0x251c3be87891042 0x1e3c2b285630e52 0xb0c3c1877f0c3a) (w 0x17bc2d485bf059e 0x15442c7c561122e 0x154617b81590a32 0x17aa2c7c5190b1d)))) (q (q (q (w 0x163c0ac85cb04da 0x187409d89208b1f 0xaa419988728d6b 0x14bc18d84e50352) (w 0xe3446b86891042 0x251c40a87291242 0x1e0c09a861d1036 0xc2418088a90eca)) (q (w 0x1e143a6840115a2 0x155c22d8a3d065a 0x13f422186070a76 0x1e2c26d851704b6) (w 0x14443c485e3119a 0xc0435a8782826b 0x4d424589d50eca 0x1e0428c851702b2))) (q (q (w 0x4d62c784430aa2 0x562466c5cb16d9 0x299e09a88cd155a 0xb3c3c1861d1371) (w 0x28f43a685e9052a 0x1aea167c6070aae 0x1aee2b085850a76 0x8ac11b828b0efd)) (q (w 0x7a4330868305b6 0x7d44ec818d12ea 0x15943be81ad0d76 0x17243c085610f16) (w 0xb3c2df878f0bca 0x1e1c1b786aa859f 0x17963c787851422 0x1e0c42e814d169d))))) (q (q (q (q (w 0x1d3409e881b0c3a 0x1ccc4ba85e508c6 0x25ec414832d0796 0x242c3be878b0f12) (w 0x15842b1857f0b02 0xb3c1dc835d0aca 0x110c2a885f302b2 0x233453381350b1e)) (q (w 0xdbc3c34135826a 0x15464548788859f 0x120a2c0c3cd0659 0x141a2458f820a) (w 0x1bfa2f2c3ff13be 0x14ba355c60d0a7a 0xdf400446bb835a 0x233633281ea8dff))) (q (q (w 0x1e42485c60b1299 0x110c22489b98bde 0x183c30a88009423 0x2ab615f828a94cf) (w 0x208e26888230e51 0x17ba0b5c16b09cd 0x112c3b04b6d857e 0x115c3aa47618892)) (q (w 0x2dc622b874c8eab 0x2dce10882bb0645 0x9ac2cd80a504b1 0x2dd619a84e88b37) (w 0x2dde1af85650a3d 0x1d863b087550fa9 0x15da5bcc26b0515 0xd644b04b7b8df2)))) (q (q (q (w 0x27412c4b7d8872 0x10fa5bfc2910516 0xf245184b81868a 0x52c0a387330eca) (w 0x3243c24a318266 0xb406380ec9707 0x110c2f78760970b 0x2e260a08732970f)) (q (w 0x3ba5c5c21913d9 0x10cc4d04b8d815a 0x295e20e8a569343 0x2a6a5c7cb890f05) (w 0x11243aa4b918296 0x2e4e308831c8eab 0x2a0a474c60d11d1 0x18344714a838c16))) (q (q (w 0x2d1e0668b46972b 0x24ca563c60b158d 0x18744ed49338c32 0x271630c89c493b7) (w 0x247a4b2c61312c9 0x183438f491f8c16 0x274e30c89d28e3f 0x27fa4eec61313b9)) (q (w 0x186451849ff8c1e 0x24be30c892e9463 0x280a51dc60f1475 0x1c5054a038c26) (w 0x216630788589417 0x20425cbc611164d 0x184c4fa48118c1a 0xf0403483b493eb))))))) (q (q (q (q (q (q (w 0x17442d04b99866a 0x6c4e64b9b933e 0x2e760bc8a36939b 0x139a595cb2b03e5) (w 0xf043a44b9f89a2 0x2e8e1e087309743 0x2e9615d82b502b1 0xa425d3c3350fd9)) (q (w 0x21fc5ca4ba98036 0x5ec5af4bab8d9e 0x2ebe05185a6975b 0x20025d6cbad0521) (w 0xf9a5d8c7ed09fe 0x2ece33686b1066a 0xa6014806700f1 0x17a2033c4f70b41))) (q (q (w 0x17a43c840798a22 0x1ff25dac4fd09fe 0x1f5a5dbc7e909fe 0xda5dcc7d30b56) (w 0x324146436586ca 0x2ef65c1874c9777 0x28bc5cd817509b5 0x5243b24bbf849e)) (q (w 0x29e40c68a2e9783 0x2f0e121815894f3 0x1fda5e2c4150b9d 0x1f825e3c7fb0b56) (w 0x17725e4c779092e 0xfc42cf4bcb89fe 0x2f3e1f88022979b 0x12125d5cbab1265)))) (q (q (q (w 0xbb44f64bd1820a 0x5624f6c32305de 0x2f560428bd3805e 0x4cc09c89ed0e65) (w 0x2f24f6c13b0f06 0x23a2311c6230c7a 0x2f0a310cb950c42 0x14e231ec2eb05f2)) (q (w 0x87c5e14a4f949e 0x110c5b64bd78432 0x28bc010828c97b3 0x2f0c1464bdb849e) (w 0x1a72010c02102e6 0xd5c38a4bdd840a 0x16425efc43b0882 0x745d445518aa2))) (q (q (w 0x93c12185ce9753 0x2f8e064874c97c3 0xa325f2c2030e65 0x252c5414be78196) (w 0x26a42fd494b8c16 0x2054362871b08ea 0x13fc27349a99072 0x1cac5544be99152)) (q (w 0x2aec5b6472b8f0e 0xb343a64abb8a32 0xbc43b2813713da 0x27b617782ed02b2) (w 0x1a6c3c885b702a1 0x15142d4840b122e 0xeec22185fd0bf6 0x262c490871b069e))))) (q (q (q (q (w 0x27b42b0878b102a 0xbbc17681590306 0xbcc3c984a10c1e 0x192a0c1c2f10eca) (w 0x1e4c25089ed0c1e 0x1e34178876505e6 0x159c3c541838306 0x17a455c85ee93db)) (q (w 0x9fe11b827e97d7 0x1c0252cc2b914b1 0x1544734bed84ea 0xb542f54bef80a2) (w 0x2fc60c7815885ab 0xa2a5f9c2bb02b1 0x1ba441f4245848a 0xc1409a46e9835a))) (q (q (w 0x2fde2df85e897eb 0x143a340c1ad0d01 0x18544c546e38dc6 0x1d7c30a840c97f3) (w 0x4e409b872e881b 0x2ff630a881a97f7 0x3cc3b24bff88ae 0x115c30a84c49803)) (q (w 0x7a433283b29807 0x2bfe57f86088ccb 0x1e963d281650fd5 0xfc448c8bdf0905) (w 0xd641b08802980b 0xd541ae8802980f 0x302e30687289813 0xa0a606c2010639)))) (q (q (q (w 0xae40674c0f846a 0x304600380030596 0x8fc2dc86710e19 0x1cd43e1423f84be) (w 0x5943f2425f8f2e 0x19c60f5883f0f42 0x1fe239ac1950451 0x1aea3cbc61b0c2e)) (q (w 0x65c11447a18a7a 0x269a0cbc08300fe 0x93c2d14c13853e 0x305e04e843a982b) (w 0x20a31ac63508ed 0x1a6a0eec1dd03ae 0xab44ed4c198932 0x2b06560872893b7))) (q (q (w 0x1c32510c3c51441 0x84c0ac4c1b840a 0x126434e4c1d841e 0x306c2dc4c1f893a) (w 0x114c49f4c1b84c6 0x306624e8c18927f 0x1352610c58716fd 0x142434e44d58db2)) (q (w 0x7a4007816c9847 0x306426a416d83ce 0x30961df884289ab 0x22613c16f02b1) (w 0x2af43454c2981fa 0x189c32a816c8d17 0x15361c9854c82db 0x195612889710b4d)))))) (q (q (q (q (q (w 0x132a4b8c6eb0a5d 0x28744904abd8922 0x18bc60f88150e36 0x1b34563831b127e) (w 0x287640a8689102a 0x302a615c3bf1035 0x139a616c53d12e2 0x267c1fd4c2f8e2e)) (q (w 0xf044c54c318b4e 0x30d63b684a11867 0x221a61bc30302b1 0xbfc19188878606) (w 0xbfc4424c39828e 0x7ca61ccc391877 0x12844c54c3d82b6 0x17aa620c3c9187f))) (q (q (w 0x2af2621c5c30592 0x310255ec60d0792 0x113c34e4c418c1a 0x311e20385bc988b) (w 0x19fa512c5a91449 0x124c4c54c49846e 0x17c628e85f09897 0x187a626c20112ad)) (q (w 0xd342874c4f80da 0x9f2628c4e709d6 0x1312629c2a102ba 0x12442fd4c5588a6) (w 0x2c9e0d68b2698af 0x311e2c88c470b29 0x18bc328870d09a6 0x6940f34c598c4e)))) (q (q (q (w 0x3176052825498b7 0x137e2b384df09f5 0x287231ac36f0c69 0x30645664c5f83ee) (w 0x193c35f845898c3 0x2be40fd81e688b3 0xf2c2c046bf908e 0x211e0d682da8b03)) (q (w 0x2a2a631c24712cd 0x2a2e16f82db0122 0xddc19883bd0761 0x20a1bbc6a50d3a) (w 0x9ac20d4c6580be 0x13442ca4c6796be 0x31ae060800898d3 0x194c5fb836114f5))) (q (q (w 0x147c1b085ea94f7 0x171a526ca4d0b96 0x1bd42a745c7848e 0x31b610087208deb) (w 0x20b2637c48b1265 0x119c2f74c7189fe 0x14ca639c2c50a26 0x134463ac94711ae)) (q (w 0x99c136828a98ef 0x31ee08d848298f3 0x2dfa46ac36f11a9 0x172c5bf4c7d82de) (w 0xc8c10f8a8698ff 0x1ddc2d5877a9903 0x1dee1e088308eef 0x562418c1010c79))))) (q (q (q (q (w 0xcd445c4c8385f2 0x30ca643c6dd190b 0x1e4c5a987330c1e 0x132422487469867) (w 0x2e8c54f43918722 0x2e8454f4ba38ef2 0xe445d184a11002 0x2a7e20e8be08723)) (q (w 0x17a420c836108d1 0x12444924ba18bd6 0x322622589209747 0x46646281190e9d) (w 0x231646288e50ea5 0x562472c0b70e99 0x562645c5bf122e 0x208a646c2fb05ee))) (q (q (w 0xc72647c165066a 0x1e32345c2010d16 0x2302648c4431856 0x26d2460c1ff00d2) (w 0x8044984c93853e 0x32561df87c29263 0x1bda64bc0210011 0x1b444994c998922)) (q (w 0x124439e46d1877e 0x218441a473d8e92 0xb2c52348359266 0x127c24d869c90c3) (w 0x291e64987908937 0x324e44a87830efe 0x11dc23980930c3d 0x24e036806b0756)))) (q (q (q (w 0xeae0b288cd162d 0x19fa466c15b16e9 0xc2c09a4c9b8456 0x327e0ba8b7e993b) (w 0x2522650c34907cd 0xa541484ca3835a 0x32960f5831f02b6 0x28ba653c5110bdd)) (q (w 0x874632417582ea 0x1b0c1c3847698cb 0x32a624789471316 0x17ba655c0610261) (w 0x4c2656c32d0a2e 0x392657c4a7015e 0x64c5bf4cb1815a 0x232646487f29967))) (q (q (w 0x296a65ac51910a5 0x91c5dd4a5b8582 0xd445474cb7856e 0x32e602c807e951f) (w 0x17aa636c61b18d9 0x190407c4be197c2 0xdbc3b940f98c4a 0x4ec0a087308c4b)) (q (w 0x32ee19a896a8c83 0x1e2265ec0c518d5 0x315265fc27d02ca 0x22c07c4c55877a) (w 0xb2c2e185ea8117 0x2dd60b28b749983 0xc62661c8e10bdd 0xbd40ac48a19142))))))))) (q (q (q (q (q (q (q (q (w 0xbec09a4cc585f2 0x332609d8720998f 0x1602665cc850fcd 0x2bc0744ccd995e) (w 0x111c1de881a999f 0x8dc1ed859499a3 0x332630e8cc899a7 0x1f6a369c1910da5)) (q (w 0x4c266ac7f50922 0x1e3a0ecc30f03b2 0x1640044cd7933e 0x1684052885099b3) (w 0x23543c548518b3e 0x28f402e807c99b7 0x19e4159405d81c2 0x170e2e185e88cf3))) (q (q (w 0x1a4a243c3d1090d 0x16642f44cdd87aa 0x10ac04786228b33 0x124c3b54623885e) (w 0xdd61ba847899bf 0x1e22338c6710f01 0x5945cf4ce1962e 0x339630c878c99c7)) (q (w 0x1e02673ca630fc9 0x1e4a674c1651602 0x2e2c1914ceb8c1e 0x1f5a5c5c14705fe) (w 0x205a61ac73b186a 0x2e6439b4ced8892 0x2f2c3f94cef8f5e 0x21025e5c7e50fde)))) (q (q (q (w 0x2f943c6484192ea 0x33c61e886f697cb 0x33ce30c860f0ff5 0x33d63d981ad0fdd) (w 0x2eea495c92b13ad 0x23724ebc0c9140e 0x52c36448dd835a 0x2b865708732940f)) (q (w 0x1e3267bc8e90f25 0x124c3b24cf9877e 0x33f64c58cfb8f0e 0x1cea67fc4a11295) (w 0x1f443b687d71882 0xa344cd8c6a9883 0x22b440f8cfc9337 0x33f606f829098d7))) (q (q (w 0x34063ae813f0f85 0x206a681c13f0e99 0x4dc3b24d058792 0xad444e4d078e9a) (w 0x110c6154d098576 0x2ad615c8ab49a17 0x2fec3a5813d0e61 0x1d8c22b880097f7)) (q (w 0x343e59d89209a1b 0x1dd2688c4a10ef1 0x1f5a689c7fb0942 0x200268ac7630896) (w 0x2d4c6444d119a22 0x322656c8d0696a7 0x345e10f8149169d 0x203268cc1490645))))) (q (q (q (q (w 0x346e26484cb077e 0x1ccc68ec13d0e99 0x1d7409b87749a3f 0x348663c8b7e826f) (w 0x1f5c3ea8bb90bf5 0x524364878c9a47 0xf041df87330eca 0x1d92364c4cd0942)) (q (w 0x128436482b5186e 0x248406a8c891032 0x34964e9878c8d93 0x1e4c06a8c890d91) (w 0x16fc59a8a848d93 0x349e2df8ba11913 0x2412694c40f13c9 0xfdc0684d2b8036))) (q (q (w 0x25b414685a702e6 0x945764d2d8576 0x169a697c2910882 0x166227bcaad09ee) (w 0x13c4401459989da 0x10d427d44f196da 0x2f3427885e3050e 0x10d61f884f70b32)) (q (w 0x1102278cad1130d 0x346446344f789f2 0xefc68944f9843e 0xf043a24599899a) (w 0x1fec48f87f68bc7 0x16662cc84c89a33 0x1dde3bb88130ee1 0x34c63dc81ad0fe9)))) (q (q (q (w 0x1c6451b802515ed 0x327e0aa8c9e9a67 0x204a68ccd190ff1 0x1d1c40e87431696) (w 0xaec0aa8aba8e87 0x1b341e08b3e9577 0x167c21a89a0967f 0x13cc2768d270522)) (q (w 0x16fc5fb86530a2a 0x194c4d0859e886b 0xd5c2354b4b8b7e 0x2d7a1abc43b0882) (w 0x13fc4124d278b7e 0x17ac2798c7e9a6b 0x962279c44316da 0x1412c4c7f84d6))) (q (q (w 0x2dfc0c9817f12ce 0x172e5b685eb0b96 0x13e269bc6b30f0d 0xf0436487330576) (w 0x2b6227cc819099a 0x20664f786c98576 0x13524f7cd1715b1 0x1aac4e98c2d0a12)) (q (w 0x159c3c581ad077e 0x20643c6879309c2 0x13562c389ef0f22 0x274c40a85f516f5) (w 0x2dee1df84ff12ca 0x1e445bd84d50f11 0x1e0440c878d13de 0x327c56c44d58f26)))))) (q (q (q (q (q (w 0x13543c7891f052a 0x27bc3c88b7b0f12 0x347439988190f1a 0x1e4c06a84f91a0e) (w 0x259c2cd896089ab 0x13e628c85170a22 0x17ac27c864b0f19 0x115c3c882bf16da)) (q (w 0x1354221844b0f0a 0x2f94416481983be 0x2064250876513de 0x1e341df84fd0f26) (w 0xafc5b685eb09f2 0x112c3c284570f22 0x13e60ef84d50886 0x341c68e89ef0e65))) (q (q (w 0x115c3c884f91033 0x56226ac0d509aa 0x10d227cc967048e 0x2f944204435857e) (w 0x2064615484183be 0x35426a8bf50f1a 0x135406a843509e6 0x300416e4435857e)) (q (w 0x29ac31b8787185b 0x2a74266853b0daa 0xc1c1158781077e 0x2ed42218361155a) (w 0x16fc5fb86531a4e 0xafc5fa878d1032 0x342c2e54d178f12 0x20643c684351a2e)))) (q (q (q (w 0x3540ef82bf17ea 0x2ffc3c8443589aa 0x158c3c683bf086a 0x342e1838d0697ff) (w 0x2ffe26a80d517fe 0x8ac3c38af11a59 0xc1c4a48b271802 0x2d3427c878b035a)) (q (w 0x1e040ef83050ac2 0xf141e38d289a2f 0x2ff449089650e22 0x17cc68ec4ff102a) (w 0x345c3c6858708ae 0x2ffc3c480d509aa 0x35468584350f22 0x345e26a8d0909aa))) (q (q (w 0x5541108cb30b09 0x22a435d853b150e 0x1e243c085610f16 0x6940fc8aae9967) (w 0x16bc157869b02a2 0x25941e388250b5a 0xe34659878d09fe 0x13545fe89210772)) (q (w 0x251c46b860908ae 0x1e243c08d170f1e 0x342c21a879117fe 0x135468484d501aa) (w 0xbc468342af8306 0x1356060891c886b 0x10ec07484170131 0x28fa20bc0c91776))))) (q (q (q (q (w 0x24760a38ad90332 0x15f25ffc41b16fd 0x32ce27f83c90406 0xa4401280a515ed) (w 0x3245dd843f0876 0x342e0648d2e9a13 0x275a68bc02502fd 0x10ec14883eb0322)) (q (w 0x15244974d298192 0xac433d864d064a 0x204c41285b50b6e 0x1be427f8a210e22) (w 0x318c18842b1902a 0x15261918909043e 0x204e39b8b270e81 0x118c685859b0bd5))) (q (q (w 0x2f1c587459b92ce 0x2d22497c7f70fde 0x16ac5864b0f8a7a 0x1f9c3f687e90fca) (w 0x1c0c1e488e8961b 0x87c557878d0e66 0xc8c56c81f512b2 0x1c0e0a381ad05fe)) (q (w 0x1e2c3c982af0e9a 0x18d25a4c7810ace 0x26bc3c64c639802 0x2d243b284a10ac6) (w 0x2d263c985670f16 0x2c5a685c94b0f21 0x302c1e4897510c6 0x1ccc11087850f1a)))) (q (q (q (w 0x24744f78a3f10a6 0x1e2a110c14715b2 0x1cca381c5610e06 0x1c0c3c68cb31716) (w 0x8843c888150df2 0x1e043c982af0e9a 0x166a110cb490f12 0x259a2cdc4631a52)) (q (w 0x2c9c508822b0a32 0x77c2cd87851242 0x2b842b0878b0f02 0x166e157874d140e) (w 0x11241158bbb0f09 0x166c3c88921164e 0x1584503878b15c2 0x166e3c082af0e9a))) (q (q (w 0x7542f4819909f1 0x28c42fd83230b52 0x128440a86cd0e36 0x152439947038eca) (w 0x1b3437c8a311966 0x1e343818791102a 0x8843b284a10b36 0x1e4c157874d03be)) (q (w 0x147a2a4cb490f12 0x13245708a07118e 0x26742f4844308ce 0x252c2fd87910b52) (w 0x1c6c11087650942 0x15243c788150d9a 0xabc3a687931692 0x88415e874c8443))))))) (q (q (q (q (q (q (w 0x15261838221855e 0x28fa157c2af0e99 0x194c53d8d2719fa 0x21ec644459b857a) (w 0x13b423284630e1e 0x16fc2cd85150a26 0x119615e8bf70ca6 0x39410f802b02fd)) (q (w 0x264635814b0646 0xa4469783eb07e2 0xaf40ef80c91776 0x166e26888d08133) (w 0x206a232cbf508c9 0x2fd43c683bf09e6 0x88415782bd08ca 0x112420b878489e7))) (q (q (w 0xefc0a58bfd0886 0x158c3c682bd1082 0x13cc3c886090cce 0x152415785670f16) (w 0x11246948784882f 0x13e41e08bfd0886 0xaf450383050e66 0x1e12279c4650f22)) (q (w 0x34743c884490132 0x11943c884f30f1a 0x8842f981df0b0e 0x105c3c482af0a92) (w 0x2fd464885ca8133 0x110c6844465857a 0xf045cc8bfd0f0a 0x281c399878903be)))) (q (q (q (w 0x1e4441c86af057a 0xabc20b809908ca 0x3202279c1df0442 0x32cc3c844f98296) (w 0x1e3440a84650df2 0x105c04c84f30f12 0xaf427c873315c2 0x77c1108549055e)) (q (w 0x205436685988133 0xabe29e895a8443 0x280a20bcd111265 0xe4461a44658942) (w 0x344a1c8c8150d9a 0x248440d87430792 0x3102279c8150e22 0x13ce2e984f30892))) (q (q (w 0x1f342d5844913fd 0x1fb43f487710e7e 0x2660c180988a93 0x16664488cef0f55) (w 0x172e3ae844b0fa1 0x254439883c90ee9 0x34143fd47039036 0x1db2381c7030e92)) (q (w 0x772398c74b0896 0x7762ae855b073e 0x27322adc5ab12c9 0x1a43a3474387e2) (w 0xd960cf83648e93 0x288212fc1df04bd 0x184c5b2474b8c1a 0x210630a8c548edb))))) (q (q (q (q (w 0x2e8a463cbf51575 0x187441a48d18c1e 0x24760aa8bbe906b 0x24fa4cec61b143d) (w 0x183c62b493f8c2a 0x1b4630c86d093ff 0x304a498c61b1261 0x183437e4a078c2e)) (q (w 0x17606f805c8dfb 0x2c1a508c3c10765 0x24bc3f34a1f809e 0xcac515492f8ff2) (w 0x28861c083fd0826 0x166639b85990ef5 0x28423bdc5ad10e5 0x2eca508c73700d2))) (q (q (w 0xe3439d873f19a2 0x20e435e89211036 0x1cfe27185da8e77 0x1c5a515c4fd0b09) (w 0x150c2a283d50462 0x134435d8a510b22 0x1c1c39486eb0b56 0x94408543d58e4e)) (q (w 0x2aee2d384830902 0x2ec25a4c8b10ed9 0x163a5b2c825123e 0x212c36d4b8b87a2) (w 0x1b6e29e87a1109a 0x2e921e1c3c31021 0x3cc3ec481185de 0x8443be484d8ee2)))) (q (q (q (w 0x2c5c2a487ea9747 0x1b3c448887f1a46 0x2cec40f84cb0d9a 0x3440a58073143e) (w 0xb940f980651752 0xa4412682f105c6 0x1df40b78b7f0516 0x2645d181550266)) (q (w 0x15ac3be40738576 0x1ce04c80730a93 0x1eaa367c24d0011 0x51c3aa47ab8892) (w 0x4cc40f83911036 0x20945b28bb68723 0x287e2b4877c9123 0x26062d5853d1301))) (q (q (w 0x1c443bb89510f25 0x4cc3b0878d102a 0x1ddc0a583908eef 0x105c3fc439195b2) (w 0x2b6420bc8150d9a 0x1df42b581330722 0x208a039c0730132 0xe463fa87ed174e)) (q (w 0x1cc3bbc09916d5 0x1ffc1c887d680e7 0x105c57084f28723 0x105e10a889f15c2) (w 0x20043f98d1111c5 0x205468c871b1122 0xaf42b587610ad2 0x105e20b8323052a)))))) (q (q (q (q (q (w 0x13ce10682111382 0x23ec191830317e5 0x2643be841709e6 0x224468c407380e6) (w 0x2645b58072882f 0x13ce1768b9a80e7 0x254440e81490ee1 0x5243a3481d9036)) (q (w 0x224649084b91a22 0x227e3dc89510ed1 0x1cea110c1330441 0x205436686b30972) (w 0x34742da82210292 0x8863b0813312ca 0x12e6099881d0fd9 0x1e3425c82211121))) (q (q (w 0x1b3409985870ec2 0x1c0a039c073102a 0x1b3451842218266 0x11243eb44b9902a) (w 0x52c11084b90e77 0x11243814221828e 0x52c09982210fa2 0x34445ca4221828e)) (q (w 0x88440087f90fe6 0x1cc0a388150e36 0x15ac04c877d0ad2 0xc8a039c0990efa) (w 0x1d8461542219876 0x1b2411044b98f1a 0x1cc04c877d1a0e 0xc8419144b98972)))) (q (q (q (w 0x1df403984b9057a 0xa2a039c7770132 0x2643be4321932e 0xa441218c268973) (w 0x1e22381c2ef051a 0xa2c0ad878d17d2 0x1b744428243103b 0x1bc0f948918e4e)) (q (w 0x32c0b780090382 0x5343818159019a 0xbc4176832305de 0x12e403987911122) (w 0x93c27947039022 0x12e42b484db0e06 0x12e41778c2689e7 0x2eec06482910486))) (q (q (w 0x13ce03984f3057a 0xa1c05289cb09d1 0x99c5bf825902b6 0x1b7427f881d0e07) (w 0x56c61748118e4e 0x8c4528828b080a 0x150c2a284d10456 0x24bc3d9894b0bf2)) (q (w 0x20443fb8bc70fde 0x1c6c38286dd161a 0x204640a89470e4e 0x1c9c36e87030641) (w 0x1fd43f68bb109a2 0x21ca190c7ff0ff6 0x56c27385030a02 0x16c44fc81a91a42))))) (q (q (q (q (w 0x17e42fe852f0b66 0x134438d88210dd6 0x1fcc40a8c0b0a7a 0x1ff43fc87eb0f6e) (w 0x1cc27983211022 0x16ac22b875e8643 0x205438885dd082e 0x16c445d87fe8b63)) (q (w 0x1c4415e84ff0bba 0x16c61908295102a 0x1c0e40a871b1619 0x105c38185b11019) (w 0x105e19082bd052a 0x27e420785b310e5 0x140c28085fd0bf2 0x1c6c0e484d10a7a))) (q (q (w 0x16c660586eb102a 0x14b42d883a90d55 0x14f426888210dd6 0x1fac3f981591816) (w 0x105c3fe88010ff2 0xc8619082b50576 0x1cf21d4cb3b1729 0x1aac1d481490792)) (q (w 0x16a45e68b9509fe 0x1db40fa83230bf2 0x1e4c3c580730a7a 0x136c40a86f90e36) (w 0x2f321d4c7890642 0x17e43ec84178b52 0x2aba2d8c5fd092e 0x1e32381c77d035a)))) (q (q (q (w 0x30dc59d43a98752 0x17742d48bcd172a 0x1cc40a87110e36 0xad414a832109b6) (w 0x1e2c27f83a90576 0x30dc3b8473d8f26 0x14f440a871b0b62 0x1cc39e87ed0fca)) (q (w 0xaec15a832109b6 0x2f2215ac78d0752 0xea62fe85f9082e 0x262c1f8848b18f5) (w 0x1d1c55e83c90fc2 0x1b343fc81330292 0x7d43814417902a 0x182420b83230442))) (q (q (w 0x1c6c1d486c90f6e 0x1fcc29e8073102a 0xc8415a88010ff2 0x12e2039c4f309b6) (w 0x2b12039c0730ad2 0x19f443682dd1356 0xad60aa8c7c8443 0x327a101c2030785)) (q (w 0xfc424043218576 0xf0e2b584b88753 0xdbc374407380e6 0x13ce4fe832c882f) (w 0x16c61f88a011575 0xad2039c77700e5 0xbcc03942bb8576 0x1ba62688cba8d93)))))))) (q (q (q (q (q (q (q (w 0x1cc18282b51509 0x1e2215ac6c90972 0x1d543c687911a6a 0xad414a82bd0f22) (w 0x1fe422487d0856b 0xcd42d48a1a8e07 0x136c3c8878912ca 0x1f3239ec8390d7a)) (q (w 0x17cc39e87d51a3a 0x1cf63c685870266 0x33823aac7ab0f6d 0x7cc0328785077e) (w 0x1abc31b82db0346 0x8ac3aa88390c12 0x564108816f12da 0x171c39e8703060a))) (q (q (w 0x1cc15a856909b6 0xc8a15ac4b90d92 0x2dcc0ac473d8422 0xc0425c83050f57) (w 0x1eaa15ac073056a 0x2a1a3d5c3050602 0x1cc25c86c90576 0x1f560998c2a8fa3)) (q (w 0x52441b83f11575 0x248440d848b103e 0x1b2409987d10faa 0x12e415a856909b6) (w 0x1f5603984b90f56 0xa44197815b1015 0x1ff606482bd087e 0xcbc2ca88eb09d5)))) (q (q (q (w 0x204621d843f07a2 0xaf40a38d291139 0x5aa3a8c751103b 0x2a2c10585291366) (w 0x195c33485dd13ba 0x1504303869b0b52 0x122c2be853b0a7e 0x1d6c68d83bf1272)) (q (w 0x1c4c36e88b10ffa 0x1ca4357885f0c6e 0x1d4441c86090e4e 0x9dc22b844f08a6) (w 0x110c2b481df062a 0x13fc03985870266 0x110c40e880682d7 0x5ae0b587908417))) (q (q (w 0x124c499886f039d 0x5ac105452981e6 0x136c36487d10b8e 0x1cc25c82b50ad2) (w 0x171c3fb416b8faa 0x56c0b7882302b2 0x10fc1828291065e 0x1fbc40680c9057a)) (q (w 0x82e22184db0fce 0x1f54105816b0f55 0x1cc25c82b50ad2 0x2042039c3c30eee) (w 0x32c446416b89a2 0xad61df8b168417 0x5fa15ecd030f05 0x494040417f8322))))) (q (q (q (q (w 0x2c540f34125810a 0x240c13a8b9a8323 0x2e6a1e1c24f11fa 0x93c49e84db17da) (w 0x93c47a89048bbb 0x1f0c4ed875c8caf 0x19a640a86891856 0x1b2612680cb11ed)) (q (w 0x19a23a8cd370f25 0x812334c073057a 0x1a7425f8957158e 0x1a2438d874b133a) (w 0x1d4c60588151162 0x114c686880d1012 0x1cc3348457089e 0x22bc4798a548cd3))) (q (q (w 0x156c3c947778182 0x156e3c687890f1e 0x1eae60c8acd0e41 0x289c47b47d19242) (w 0x16ac3eac0c90876 0x1ff63e487c50f76 0x110c3fe82011849 0x1c1440a877d0892)) (q (w 0x252c5d84809928e 0x2036100857d176e 0x1ff622484430ff9 0x202425f84c31019) (w 0x1ff440a86f90efa 0x202603989470e0a 0x2f1c3fb87d50e05 0x19a44a387051012)))) (q (q (q (w 0x1f023eac55b0886 0x20263e487c51302 0x1d2c3f48bdd0ed9 0x113c2ea85ab161e) (w 0x14f4485476d88a6 0x1fc240ec7cf101b 0x307c50147f1901a 0xa5418f8bcb040a)) (q (w 0x1fc42c9822b1776 0x2074064843b07a2 0x11242218ac70eda 0x1c4437c868908a6) (w 0x251c38288150e36 0x5ae064816a863f 0x1fb43ff873b0fea 0x1cc2b48809063e))) (q (q (w 0x1c1440a871b0886 0xc7e39386dd128e 0x1be42fd85b70ed9 0x20243c988150e36) (w 0x15a440a871b097e 0x294a18fc073063e 0x32421d87ef07a2 0x2f1c3fb87030ad2)) (q (w 0x110c3ea831f0fce 0x177218fc6690ab6 0x4ec00487650202 0x424687455b8f06) (w 0x112400485dd0202 0x195c3bb855b1706 0x19a4039831f0786 0x2cc06482728e07)))))) (q (q (q (q (q (w 0x1db62eb831a84e7 0x1f5614980a5146d 0x1fc63df8b7b0f91 0x1e243fbc4ff1581) (w 0x1cc3f888098402 0x61c5a447f18efa 0xac469a8c0b0a7a 0xac63df87c90f82)) (q (w 0x1e2469a83170fed 0x1fc42b482b11856 0x1cc33480d504ee 0x1fc60818a7c8563) (w 0x187a158c2b10f19 0x11d4336816701ea 0x2084362874b1016 0xe424888391162))) (q (q (w 0x243de84ff1816 0x1fde3df87c90f52 0x8042618c710f11 0x113c3be87f718da) (w 0xcbc1e88a9308a6 0x32421d83f1087e 0xac422184490f0a 0x1cc3348703063e)) (q (w 0x1ef464c87c08e07 0x81451c47f78f92 0x1d2c0ad869d0522 0x1d2e56384ff1016) (w 0x1f94406c4911729 0x1aac3c5481d8fb2 0x207427f874b0986 0x1a2437c871b0dba)))) (q (q (q (w 0x114c22788150e4e 0x324221843f065e 0x2d023a5c4490f0a 0x1f8c41c86af077e) (w 0x15a43fb874b0fea 0x10fc19783d10e06 0x1e14064843b07e2 0xc7c15884430892)) (q (w 0x21ca381c0730cd2 0x1a8c0e8838b02be 0x175c2db85fd09d2 0x1a2438d86dd0baa) (w 0x249c40a872711a2 0x1f9c229844f0efa 0x149c272474b8922 0x1c6c36e85d50bfa))) (q (q (w 0x249c40a872711a2 0x12443a585690fde 0x1f0c3fd87e70fba 0xf441f8832f0e06) (w 0x1e14064843b087e 0xc7c15884430892 0x1212158c0730cd2 0x1543808c310c06)) (q (w 0xc7e49e82eb09b6 0x5640b78b39145d 0xbac17b82fb0096 0xc7a334c24f0382) (w 0x1cc3c1431f849e 0xc7e003831e8e07 0x1cae3c7872b0f09 0x21ec160803513ad))))) (q (q (q (q (w 0x4043b24035991a 0x197e32f831c8e97 0x1cc3be88090f05 0x20260178a608fef) (w 0x2076054814501c9 0x112441bc43b0f09 0x5fc040486f8886 0x10b43c2488d928a)) (q (w 0x1fde3fb878c9123 0x56c14882950635 0x10fc19787891016 0x112422b878517c6) (w 0x20543448c2b0886 0x1cc3c187270dba 0xd144278082913b 0x23ae66f87bc91c7))) (q (q (w 0x962479c2fd1649 0x112439548f584ce 0x23ee46682888e57 0xf44485c4ad0905) (w 0x23ec059842d0e56 0x1e142248b2511ea 0x13144fc89f4925f 0x27942cf83c5099e)) (q (w 0x10b419983d1080e 0x112427f80b304e6 0x333a139c5870b52 0xcce2cf870f15aa) (w 0x24bc13988cd0521 0x1be436682bd0be6 0x20e435e88150e22 0x1c9c36e894711ae)))) (q (q (q (w 0x259469a829509fe 0x34d2466c7850892 0x56c14a84e913ee 0x13fc47a8a37051a) (w 0x297a497c7270dba 0x238a4b6cb2502de 0x130c21f857d03ea 0xa4414a8d350886)) (q (w 0x3244978cb712da 0x13fc40a86f9119a 0x16403782bd11e6 0x1e240998b8f164a) (w 0x202440e48cd8012 0x1e142248d35052a 0x13544b6829091c7 0x1f5226ac2bd0182))) (q (q (w 0x25b4221886f1526 0x135414a82b71a6a 0x3045928b8f11c6 0xbf43c48073057a) (w 0xac403988cd164a 0x2c9226ac89d0fee 0x9cc39547d58202 0x1b3415e85f30166)) (q (w 0x1af440a87110df2 0x25944a388d71072 0x23ea139c7850892 0x1cae3c2800711ea) (w 0x1cac1488abf0665 0x259414a85a904e6 0x4cc3c284491a6a 0x13fc59282bd000e))))))) (q (q (q (q (q (q (w 0x1e02139c7270dba 0xa545dd822b0cfe 0x30f42744333857a 0x10fc2be832f03ea) (w 0xccc69a84430986 0x1be436e82730192 0xaf427f88150e4e 0x1f5459281030f12)) (q (w 0x9ce078804b00a2 0x34d2199cc291649 0x28c4378789104e 0x9cc00480a10136) (w 0x1fdc158807309aa 0x1a244ed4273913a 0x9cc3c642b1902a 0x278457642738f22))) (q (q (w 0x13561288a688987 0x29922eec31f0bb9 0x1e1c3c2878f0892 0x17762ee872b8f12) (w 0xffc19484111701 0x20442b088a88fab 0x110c22b874d0192 0x1c9c49086dd0e0e)) (q (w 0x1fde3c7878904e6 0x124c58e82fd0ec9 0x1fde2ee87870fee 0x1a2406489db0e99) (w 0xbac0e088150cae 0x17743c187f7049e 0x1c6c69145dd80e6 0x1ff43a947f7902a)))) (q (q (q (w 0xbc04047fd88ae 0x248422487f6913b 0x241268a091676 0x1b263648008919b) (w 0x16541a485af1561 0xf6c215808914a2 0x1ffc3f6800909a2 0x12342478cd50fae)) (q (w 0x1af44908bfd0d66 0x238e39387071072 0x112439d84910fed 0x233417e827711c6) (w 0x15842ee86c905b2 0x1fde139856504e6 0x26d43e2891f0f91 0x15942b081c4919b))) (q (q (w 0x1fdc12782eb03a6 0x1f422eec5dd04e6 0x16ac56385db0a0a 0x205434487270e26) (w 0x17762ee87868e27 0x3243c182b10e99 0x1f563ea8aec8fef 0x298c3c748e397c6)) (q (w 0x1e2441c86bd11f7 0x1f52497c7850892 0x24bc003896d8fee 0x1acc3c9492f80e6) (w 0x11bc19b892c9303 0x1e14217842d0692 0x265e593878a925b 0x1c618822b0f02))))) (q (q (q (q (w 0x2b324cec77d09b6 0x1a6c4da8721054e 0x1df43d4893f1367 0x123c246883910be) (w 0x265a4e0c0731242 0x27043fb88f70456 0x1fde03985dd0efa 0x270637b84bd1681)) (q (w 0x272e41c86af0f62 0x272a4edc6f70f15 0xf44115832f132e 0x2f8c43788f7087e) (w 0x24bc4ce844308ae 0x26743fb85dd0efa 0x27023fbc5dd125e 0x10fc19788390d5e))) (q (q (w 0x15943fb492f8886 0x158413947f784e6 0x2aca3fbc7f7133b 0x2aac2ca8a510692) (w 0x1c1c41c86bd07b6 0x1c6457649c18e4e 0x1e144eec0cb1397 0x1334246848f1382)) (q (w 0x205436682770992 0x1ebc3d884d10112 0x1d545f188109383 0x1b744e0844308ae) (w 0x134400487270e0e 0x1d563da87af0f62 0x20e435e88fb0f09 0x187c07b83748f6b)))) (q (q (q (w 0x2aac00a83490cda 0x22943f280891552 0x1e143da80090fd2 0x1d5441c86c50d7a) (w 0x123c24684cd0fee 0x177440a86cd0992 0x3dc4ee800881ef 0x34cc43740f78fee)) (q (w 0x115c3c28be3087e 0x177407b84430892 0x94438c85a681ef 0x1fdc07b84db0012) (w 0x9ca07bc2730ac2 0x3de07b83758aca 0x1b7c2008cd11365 0x6b4268852f0a76))) (q (q (w 0x1f6c46b848b071a 0x15844a389211036 0x1eb43ec87130fc6 0x1c5a2eec4490fbe) (w 0x2b1c2ed85f903a2 0x1a2424c85ab12ae 0xe3440a871b0e22 0x2daa38bc81b1242)) (q (w 0x1cc3de87850bba 0x114c63045dd84e6 0x1c4c4ab8ac71296 0x1f523aac8150d12) (w 0x3dc3c347b58192 0x1f4434c8ca081ef 0x255c24c8ac7159a 0x1a24224881b1242)))))) (q (q (q (q (q (w 0x1f4641c86bd102a 0xa9c15581f70f4d 0x26d43908b2705be 0x18dc2b087db035a) (w 0x2dac2c387ad0c12 0x17ea16fc7bd04ee 0xc6c56685d71832 0x1c6c3448957158e)) (q (w 0x1f023d3c453102a 0x122c5c547e98ac2 0x25444908a510ed6 0x1f143df87c109a2) (w 0x3dc139856100e6 0x1fde03987c50b56 0x15843df8a530f81 0x1d4c064843b07a2))) (q (q (w 0x110c22484570f76 0x1f143e485ab0fee 0x1f5a3fbc27300e6 0x10b43e687d30e26) (w 0x1c840fd8c5e914b 0x1f5c5d3842a91f7 0xf4441c86bd11f6 0x1df4490848b0906)) (q (w 0x1fdc07b83750faf 0x1ffc63487f49367 0xbac11588fb0fda 0x120c24283d100aa) (w 0x2484393848b0e0e 0x1fdc07b86c90efa 0x158413985651366 0x1eac2fd48fb84e6)))) (q (q (q (w 0x112439d8bb9158e 0x205438d868908a6 0x1fd40b58d0c8f57 0x7ec50e87ed0ffe) (w 0x1c1c3d5872103ee 0x1fdc3be87270dba 0x20420b5c8fb0886 0x1eae26886dd0e0e)) (q (w 0x1584139856502d5 0x166c3e0416b84e6 0x1584245870711ae 0x1f144908727128e) (w 0x18bc1bb47f78f7e 0x1e243c7859509a2 0xe402a82eb0456 0xff420086af08da))) (q (q (w 0x22743af437787a2 0x1dec2c944018e8a 0xfa419683470802 0x7d40fb81ff06ee) (w 0x124175822b0e42 0x24646804f00aa 0x1cb415382ab055a 0x121451489b507a2)) (q (w 0xe341dc87070906 0x206c41c87270916 0x5ac3be87f71242 0x1584039827301ee) (w 0x1eac393437784e6 0x1eec3a987e90192 0x1d1622187bf0f8a 0xf8c26885610f9d))))) (q (q (q (q (w 0x175c1538ac90d62 0x1c9c34487070636 0x1f343e98721102a 0xf8e227844908da) (w 0x13441158bbb0eb5 0xa542eb8a510b26 0x1c1c40a86890636 0xc44eb46b18e4e)) (q (w 0x178c646887b0582 0x1036256848b081a 0x10343588035100d 0x104c24584ad1316) (w 0x110c244848507a2 0x100201ac56108ae 0x32342c986df0afe 0x100624183d107d2))) (q (q (w 0x262c5be83b90b09 0x1004245847b0c0a 0xc6c0fa81ff0bae 0x124175822b0e42) (w 0x1c1c01a804f00aa 0x1b2440a87270d12 0x115c3be874507c6 0x1cc1bb84430892)) (q (w 0x1594139816b01ee 0x27cc3c2403584e6 0x138c3e0842b06fa 0x12141e88a5109a2) (w 0x24842ed848b0906 0x1af440a87110b56 0x1f143e487fd1072 0x5ae3df87270e0e)))) (q (q (q (w 0x1af445280b315ed 0xdde1e8877d1072 0x1d8c3ac87550ebd 0xddc57b80c90562) (w 0x1df407b816b000e 0x1fd2158c073006a 0xdde3898d3118ee 0x1fb45c98ac718c1)) (q (w 0xddc3e887fe87c7 0x1e14215834907c6 0x1af4344881b1242 0xac44f988151072) (w 0x120c24283d106d2 0x1df423689210916 0x3dc039803502d6 0x12141f986fe8563))) (q (q (w 0xac43eb89430906 0xac603980f702d6 0x2a321bbc76d0bf5 0x324528843f0baa) (w 0x1ffc3fa876309a2 0xf4424583770fda 0x1a242218489090a 0x1c9c36e88150e36)) (q (w 0x34c446d87f486ef 0xda43d387ed0ffe 0x115c4a388d706ee 0xac42b084490f0a) (w 0x3dc01a816b0efa 0x9cc2b2807304e6 0x1d7c2cd875a82d7 0x32444842b18eb2)))))))))) (q (q (q (q (w 0x1c6457b43778166 0xf4415682b106ee 0x24842458483136a 0x20e435e80f70fee) (w 0x251c46b87270e0e 0xd4139816b0ac2 0x2f8c57b416b80e6 0x21ba158c4430416)) (q (w 0x11243c2845717c6 0x115c158878486ef 0x3dc01a816b0892 0x2cc201ac2730aca) (w 0xd243c2833507c6 0x206c34486bd0856 0x112440a88391242 0xfc41ba877d0f0a))) (q (q (w 0xd4039848307a2 0x2f8c21d416b81ee 0x112422b878507e2 0xd4158c9210886) (w 0x5ae0b5848b01ee 0x15845048bef063d 0x204a18fc24f120e 0x8ac4ba81eb03fe)) (q (w 0xa44146815b111a 0xa5430486670efa 0x13c0248b31136a 0x10b4059842b090a) (w 0xfc441c86bd0f0a 0x120c1e88073063e 0x206c2b083b90012 0xfdc1f887850892)))) (q (q (w 0x3dc01a816b0906 0x122c158416b84e6 0x159407b803502d6 0xcc1b3403584e6) (w 0x1acc1c840338a36 0x115c471878481ef 0x1c3a8816b8892 0xa240ad80f68563)) (q (w 0x26c05088cd052a 0xd403982b10012 0x1f7c38b87e281ef 0x2f9a18fc7bd0fb2) (w 0xc7c46680f7052a 0xd403980090142 0xf78562 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,70427603630808318149271692),(16,6899911046515666509959),(17,118761685926023),(20,82209907429036953385967623),(25,4888595568657767060404891605606545),(26,614087779472378416523692154912),(35,6494024117452704669832),(46,616559730283776518244101374091),(51,1099011915244781735),(57,136352395354240),(60,1121530463808970936),(69,2139948428184824922118),(73,117580801518802893183246351),(76,106115154051119),(88,16645005533),(123,2810231495336737612648527096739440542347886624),(124,2139948428184489377798),(133,914332989407846546),(134,119859250954395),(135,94909679945352030904270907),(139,47189460052425859838996917693020610586),(140,1116992773347090489),(146,7674638254518985408648),(150,14832279698),(154,139104932995244),(155,1080949682677350433),(168,222104838832168),(176,13208413748962376736809),(181,599232500292356549371237441625),(182,6125540256393235927987932551790632),(186,8966158054153451397289),(190,1040432681274515591),(191,1035923583015133318),(193,1581243),(200,11142698173774585741350),(203,4868293345967603203088656224075916),(206,1049444827861950624),(218,32038452888361113923944458),(231,1558304301117038618),(236,5111711971772808855189187672096916),(238,76171182140358783877128334),(257,37783101309035418944151566),(258,1842034374364004401),(261,986407080079843475),(272,1022612225890252600466632581146),(275,7084382987553988771984),(287,36272091640008663909163026),(290,828762948898177171),(303,1080969473349263407),(304,1116992769119141913),(306,9335174031210683580598),(308,66196252509633430609363084),(312,9298280542513307254996),(313,9150666050926625734784),(319,11437499272096421175318),(343,4722929496602325114972),(344,5111766452620513303380230270820384),(346,1504264404861640718),(349,8929093428670369226921),(350,12886147105),(359,14630608971),(362,616567892008974100318041473176),(367,40380188972481192122805637328606543904),(400,8929264569304701395113),(402,220457719136328),(409,7084391982656199376929),(411,12619077197077225750535),(427,9150553451042148909206),(434,128103306305670),(437,3357685765020355543046),(440,1053963273782313164),(443,115461002829913),(448,1053962723422060682),(460,130306826453197),(461,62871706699349633019265160),(468,1094495670428688586),(469,31133049948863736691679246),(481,9298276039460415529135),(490,21270183533375360497716019850662862895),(498,34458149440711615975153682),(499,846853145309220565352855535686),(523,32644945142686766466457614),(525,623997044361407791257462669479),(528,73752592532275843088703636),(538,106115422683169),(542,972895731106103367),(556,36271058496239748084465688),(557,136903762043084),(562,114852565094406983399596061),(574,76473708662090184122540187),(579,990912328102002771),(589,224306613780509),(593,37480131907821365445066780),(603,138553297944732),(604,106115154428032),(609,856724028352886556720406159386),(618,1094498968963309715),(623,1089998668676251814),(632,9298276039463033053394),(633,8523368657785053659340),(634,70428452361209932601024662),(635,8523418197380820164758),(636,1139516820946100369),(646,7627077366491404415415201427030088),(656,74962293209714411527602344),(660,4169446095850226057245),(676,1892398),(678,37480722275694266527842348),(680,111834567592453638510764082),(685,41875712506514935022449714145568800801),(687,9335151511563212128460),(704,132505379938449),(711,990912328639144093),(716,4665484103397062191148144303398944),(717,7505387898412236316570225952514151),(728,5111781311830288951767624748294300),(737,1121529913448792245),(738,1139544311555875029),(739,1139544311555612853),(741,1080981568514555993),(750,2765621836168703711987547639431985880288149536),(752,38690090848689112069111840),(754,599232500292505206097327055048),(760,9187577545777181294761),(763,114852675792886373922201692),(772,3539072),(783,213856219643910),(784,4612194984015327526960),(785,846777586449280380360647065606),(786,1053928080819183644),(787,213308745809960),(788,34456525915544702910005266),(789,222652312666118),(790,224851335921670),(791,224853617901608),(792,3449143),(793,38689795678261536532856864),(794,3948017612971300962330),(795,3547451),(796,38690238422652148918214738),(797,3514641),(798,6899906535768945041562),(800,85771571175457),(802,3514653),(803,3318049),(804,216057524879400),(805,70376328232992),(806,220455571390504),(807,216059672625224),(808,3187043),(809,1139547611231617208),(810,1094498966614499475),(811,73450729886136376067539078),(812,3186987),(815,38688024520596339288227872),(817,2482304),(818,2951812344557387202574),(819,3547439),(820,9335146978823103701131),(821,3186995),(822,213310893555784),(823,168776242905094),(824,747786514375157185341655736334),(825,8117553798961654112390),(826,1616823056242884630),(827,3547447),(828,36270136028414079079350296),(830,3383611),(831,70372704010266),(832,3984978645767281827866),(833,3416379),(834,1693419988129865753),(835,136355885244595),(837,4722875449005528440864),(839,3547457),(840,50583440990233),(841,3099395317538511470598),(842,3219787),(843,218258695880776),(844,3318099),(845,222656742391880),(846,224306009833544),(848,826975986097646090927729082438),(849,1441220604597829680),(851,8855473100949872771146),(853,563012083009781840),(854,2744448),(855,3514703),(857,68725584363552),(858,50583440990237),(859,2842967),(860,3449175),(861,13355929156955920621615),(862,3514711),(863,3367567710852568978379504140460612707462299658),(864,13356005721448725102666),(865,3416411),(866,3514715),(869,837771247530205330),(871,842273747645841542),(872,508963938671919136),(873,126455515504777),(875,1558304301049856026),(877,4237642543515028428393852329292736487647207468),(878,3449191),(879,9335169527061367455956),(881,36271907132035531643879464),(883,3383659),(884,108203325485551235583762519),(885,3481963),(886,2974031),(890,37480832969660159670714408),(891,576519582350270546),(893,13651396827605965365330),(894,563012083009585200),(896,1099011914909311159),(897,136351723814976),(898,3416435),(899,3449203),(903,9003105606939157643476),(906,121510599164104),(910,4722929494952654897240),(911,37783212016548400826384464),(912,70373106647072),(913,65289669010057027776749704),(914,70377133670492),(915,3440768),(916,3473536),(917,8929260079450847969401),(918,1053958323832209555),(920,963856092365529116),(922,8855301948225745174700),(925,1135024762164027481),(926,869295894897696928),(927,930969599633468174883711811655),(929,1094495120403849351),(932,1116971880478531599),(933,102814740209692),(939,1117012564556595289),(944,136353804386393),(947,842273192118280246),(955,69520134534379144507187334),(957,299616854830379204539733868584),(970,1504264404861640778),(971,136355549028417),(976,109412398870107956040917039),(978,9150620988537844391975),(979,38690238458671048520228896),(986,599232500292500684901553684614),(1002,73148498570861897797746822),(1012,132504036917312),(1016,986399382491603083),(1025,1094495120471548102),(1026,14832836817),(1027,1117019161626460249),(1028,1139497027656360073),(1029,13208413754460270542886),(1030,1711436585461702747),(1031,119311441690777),(1034,3383424),(1035,576527280542253112),(1036,136902150914081),(1037,70374650413088),(1038,55616380669045303061651592),(1039,16107307089),(1040,3481959),(1041,4722884455657577693222),(1042,576527279736946744),(1043,100617260548153),(1044,119311240405195),(1045,139104060407925),(1046,576522881690370096),(1047,71334740879533037279838348),(1048,6899906535768945041547),(1049,11142297321521979711530),(1050,4169378527561963135008),(1051,118761349890134),(1052,3506304),(1053,576491542320398358),(1054,968386083359498375),(1055,11142315338119512449038),(1056,193522167414857),(1057,124523824041323385426673696),(1058,1094477525801844870),(1059,1414189110826254383),(1060,11437526296992653131814),(1061,1711436585998581813),(1062,8486484144393913065499),(1063,118211527385238),(1064,9003105606937009922230),(1065,1121523864993988761),(1066,1139547611231568050),(1067,106115288629401),(1068,563009332418183197),(1069,12953297020),(1070,10537107520),(1071,3514721),(1072,136901614207129),(1073,3481935),(1074,1085473625417785504),(1075,1572993),(1076,120407060603014),(1077,102814874558598),(1078,3383643),(1079,115458788237401),(1080,707150362641645626),(1081,3099395317540793450536),(1082,3481903),(1083,4722830383871055749134),(1084,1040432131183337622),(1085,139103053766856),(1086,2892119),(1087,3416445),(1088,1121530462063755417),(1089,9187573042176412975271),(1090,106114953126063),(1091,869296444988956825),(1092,1589841041568432160),(1093,842269349062525062),(1094,569515288634114005683500318854),(1095,1139547611231699122),(1097,136352327803005),(1098,16644571265),(1099,1139547611231748312),(1100,136352327802993),(1101,2031745),(1103,76169189527148974479720480),(1104,70373106712624),(1105,539802914745270831757384581259),(1107,128650578813027),(1108,133056611278947),(1109,118211795427475),(1110,16644964481),(1111,842274297670213779),(1112,3481969),(1113,102266796662930),(1114,1918659564040838266886),(1115,32340684347767820887670790),(1116,13208332681418425950255),(1117,138555109056627),(1118,11142315338119445266446),(1119,9150639008432972570679),(1120,4722659242686766383121),(1121,11437445227251558137903),(1122,1116998270905163831),(1123,9187568552321285021865),(1124,9150639005139001606187),(1125,65288783458239154064924822),(1127,105561236906039),(1128,8389558363),(1129,1414193508872806426),(1130,13355929156955450859567),(1131,3416427),(1132,1103514963975757970),(1134,1950117466483343407),(1135,186372858675272),(1136,1612416766616289350),(1138,83568722632727),(1139,1094495120404332698),(1140,13577366650333239574576),(1141,981890282352779328),(1142,8634112159971199967296),(1143,9187577558973267247304),(1144,1914089222441615402),(1145,139101107347489),(1146,133053390676114),(1147,8486326530506415587462),(1148,106115221422129),(1150,1859759),(1151,138555110105300),(1152,100616656593031),(1153,134156727500975),(1154,1094477526070509718),(1155,1094477526070542490),(1156,106115221528736),(1157,1139531116342124698),(1158,1121530462131003561),(1159,16913006721),(1160,414379548592177184),(1161,1094495120471548054),(1162,133605831188693),(1163,136905573990569),(1164,120410617782426),(1165,1094498968359362743),(1166,623996742166819330510323900585),(1167,563016481593032760),(1168,70374918914080),(1169,576511335945879578),(1170,70377133736028),(1171,68725584314442),(1172,1441220604597829664),(1173,8892199937223676919961),(1174,56831271674479220921711930711719723018),(1175,64985297404028013289087058),(1176,1657386792527601711),(1177,193521630543904),(1178,70373710807054),(1179,136902151184556),(1180,202317723697256),(1181,61057026490673648194666635),(1182,8966176068551893532811),(1183,193522167259168),(1184,869295894494970001),(1186,1035925232752582790),(1187,3408000),(1188,70372703944730),(1189,68727597850716),(1190,70377133736044),(1191,576517383058546710),(1192,576529477686001693),(1193,69519986937908556828139654),(1194,1040432130579177622),(1195,68723839205408),(1196,132504104632497),(1197,576529479565672540),(1198,55616491349509745386070151),(1199,8966176068551625236614),(1200,1035946675981140168),(1201,1121523315305275561),(1202,544999334170386520),(1203,8486331036855090659496),(1204,1540287703315832914),(1205,13208413754460270772294),(1206,40213812366509389015141720925053911161),(1207,576517383058546770),(1208,1914089222441812010),(1209,1121529913046130869),(1210,9664061455),(1211,1121530463808970968),(1212,70374918914128),(1213,1139547611231781084),(1214,62870046267194771252543623),(1215,1080992019110371495),(1216,138544572727328),(1217,1711502557166149724),(1218,896342341883292443312474710090),(1219,9298276039463033012434),(1220,37480722275689318188646449),(1221,70374918848544),(1222,3357699280217485934598),(1223,9187514494833447813320),(1224,1121530461929537689),(1225,986403780672577675),(1226,98416425255046),(1227,1053912685508706351),(1228,69520060747405050101547142),(1229,828762948696744074),(1230,9150643532928488882304),(1231,133605831123122),(1232,119861331779735),(1233,133597307232307),(1234,195164521971718),(1235,576496490189815840),(1236,73448811159008440918695962),(1237,134156726722611),(1238,264944558653512676857186967592),(1239,576529479364337756),(1240,8966171583096624423116),(1242,70373106712608),(1243,4722884447410435317786),(1244,127557845844088),(1245,1666466560019808338),(1246,33853797224871843798024232),(1247,85222285721734),(1249,37783396502006285545832488),(1250,1657393389933256808),(1251,12416549032),(1252,9335174027361318961352),(1253,69521167552047272040751238),(1254,118211594018951),(1255,409875948964806685),(1256,34457559077345613054541842),(1257,7584055384),(1258,139103053611165),(1260,132503232192657),(1261,1053912687723634770),(1263,8929206035155875692742),(1265,222664862629960),(1267,972895730301067417),(1268,183624683593798),(1269,15090940898555117887506),(1270,1892458),(1271,136902150955153),(1272,100957481266341228285886534),(1274,61147003124512628533347499552801423432),(1276,1630361895557636173),(1277,198465338834984),(1279,208915598835803),(1282,1058466873409495179),(1283,544971292731113504),(1285,8929066404873044705419),(1286,118207768879242),(1287,63475173277808086433841299),(1288,12323262789938475122735),(1289,11806479223655571660841),(1290,76171477315285565692346578),(1291,9298276039463033012307),(1292,1085495067505197165),(1295,1925166),(1296,73148646149317537614151818),(1297,8929264583050610270409),(1298,1666466566462398514),(1300,9335169527061703000269),(1301,1085497266528452713),(1302,576524531696156722),(1303,1094477526137757862),(1304,12987377111140561559665),(1305,121510733349021),(1306,1139544862318362829),(1309,1585335794150318160),(1310,136903761952921),(1311,1121502421899804825),(1312,9298280542513307295960),(1313,9298280542513911234761),(1314,12416614577),(1315,1116963080694587424),(1316,75264155639668449299849369),(1317,1094495670428213395),(1318,626472924366146514227314466984),(1319,1090000867967975594),(1320,576524531696156754),(1323,16443654365),(1324,136901614297260),(1325,65288746528717261354746001),(1326,1062978719843696715),(1327,139100301885597),(1328,16979919005),(1330,4722884453457749278807),(1331,16913465473),(1333,9335174031210750632136),(1334,8892393620597372199057),(1335,9335174031209609765079),(1336,2974049),(1337,53199119357155448965939336),(1338,1121529911972421813),(1339,76473745663681218024734920),(1340,73450729886136926427553966),(1341,76473745663680668939780273),(1342,986399382491603098),(1343,13651153627726985224245),(1344,64383048328715367900954771),(1345,1711436585998639196),(1346,139101174333608),(1347,16980123816),(1348,995415378108162204),(1349,777460801234050365134383431720),(1351,297140974715045566830726447156),(1352,121510599155912),(1354,1121529913046376658),(1355,1094495119531794579),(1356,1094477525197996179),(1357,869287647553724561),(1358,508966138500808736),(1359,9298262516566905512115),(1360,13208332681419164295238),(1361,1089990971155439762),(1362,1121523315305160857),(1363,1121530463137489065),(1364,12618090910408166268950),(1366,1121502422369714342),(1370,1139547609419407541),(1371,9335174031760506552529),(1372,1135041812513890484),(1374,12987070839973459787793),(1377,1117024664621359281),(1378,12765561280206010277917),(1379,11806479223652350337056),(1380,1747432393037717551),(1381,11806492703664101392409),(1382,1819489987075645487),(1383,102816485294234),(1384,133605831155925),(1385,1094503917571219669),(1387,1630361895557619754),(1388,12953387165),(1389,1121529913046163637),(1390,106115422847144),(1391,12953542824),(1392,10470162465),(1393,1139531116342476954),(1394,1135012671227527324),(1395,6899906535768877908119),(1396,8966135548799832473746),(1397,14020102025498824892461),(1398,1035946125889290374),(1399,8486488680432355401862),(1400,1094498968963571890),(1401,1094498968963571893),(1402,73450582456316567458594962),(1403,599232499111764944048062873734),(1404,31131758528153741401669642),(1405,164380478373928),(1406,1878064824006098994),(1407,576487143736950822),(1408,11437499272096421175334),(1409,128107534688406),(1410,599232499111764944048062873743),(1411,599229175598864247485581377675),(1412,1414162722278776874),(1413,8634058074443668545626),(1416,9335174031210079281335),(1417,139100771745960),(1418,105560699969583),(1420,576486593645559822),(1421,11437765008663691845682),(1422,16913219677),(1423,1135039056150757441),(1424,13577366650333306880080),(1425,183626025746446),(1426,12886179873),(1427,576519580135342127),(1428,17531121683048928624328710),(1429,70729023428980979499384970),(1430,15435751495),(1431,824256600088977543),(1432,1035945574924869696),(1433,995415378779332754),(1434,139104597278893),(1435,1540297599927115858),(1437,138553096110173),(1438,1116978479696125980),(1439,194068768497678),(1440,1504261105521393734),(1441,1504261105521393678),(1442,8966153565944704819334),(1443,968374537145409671),(1445,76473745663672971553079447),(1446,1974499),(1447,1121502421899878560),(1448,128651249983597),(1449,5755960680474998997017),(1450,7969961829223346929810),(1451,788210208870621318),(1452,96217066512527),(1453,6494042137350181625991),(1454,788223404620783751),(1455,9187577558973266985127),(1456,1058466873409249419),(1457,35737886392352),(1459,65289410570967669760229521),(1460,1974378),(1461,1974318),(1462,1121523865061171383),(1463,8892393620597372297385),(1464,10201538649),(1465,869295345141883040),(1466,13208337187767973240879),(1467,1049465171041706152),(1468,1103483076057931942),(1469,4722929499351104151640),(1470,1049465171511795922),(1471,8929061902373466046630),(1474,65289927187896921448718471),(1475,1044952773643403353),(1476,9664208929),(1478,65288783476248604570755208),(1479,12886081569),(1480,106114214731921),(1481,1441220604597764128),(1482,1711436585461702748),(1483,562985691509047338),(1484,1504258906229432337),(1485,9298276039463032750258),(1486,73146875099735434166681735),(1487,13208386729564038815782),(1488,9187577548526832779416),(1492,101167351849095),(1493,563012083009683488),(1494,75264635363083714307678358),(1495,1094498966211616915),(1498,1098979471732318311),(1501,968375087236792473),(1502,100615448084504),(1504,106113677795356),(1505,842273747646120104),(1506,1135041812513841332),(1510,1099011914909573335),(1511,1094495120471548039),(1512,990912328102273181),(1513,810742501195522185),(1514,515037464498629473723766415502),(1515,7121285486199533084817),(1516,1121523863517585497),(1517,1094477526137757831),(1519,995413729243398294),(1520,623997043402050974995499638963),(1521,118209782145048),(1522,131951059410991),(1525,9298280542513306992820),(1528,101716906573991),(1530,139104932995265),(1531,1139547611231748280),(1532,66526628151328),(1533,85772108693537),(1535,5111783787408652625982233968566452),(1536,85768014356507),(1537,1585333595462565913),(1538,1094495120403939478),(1539,1094502817254269129),(1540,1094495120404390089),(1541,28455182449),(1542,11806492730053185888288),(1543,11437247068317056942099),(1544,1121498024188764299),(1546,1099011913835569335),(1547,972895731106341011),(1548,222659493994568),(1549,297140974715081595626671513649),(1550,98967926202513),(1551,224308761436232),(1552,6863017558368784269427),(1553,15053088161831360036940),(1555,824257699600760999),(1557,70376328200224),(1558,1414216051008692274),(1560,8966135553199758000274),(1561,138548935262240),(1564,106114617417881),(1567,576529477149130781),(1569,1121529912375124149),(1570,1837535174393954376),(1571,921139219441970303187357696050),(1572,576523978181894170),(1573,576510785451458589),(1574,563012080190742560),(1575,1751926094778458122),(1576,891425031574052344718489354278),(1577,11437526291494759424041),(1580,61479310120983581885907971940762877992),(1581,11142099159290017587238),(1582,950361788171845811),(1585,5755866086741151014954),(1586,72845455256526777952116878),(1587,623997044361407791257462661287),(1590,62126769430560),(1591,193528878473248),(1592,4722911480553876881456),(1593,1121523314298642585),(1594,576519582752784426),(1595,4722884455657577725994),(1596,12282405030),(1599,1103514962096447634),(1601,102816418168989),(1602,13208332681419566800943),(1603,15532622434706970304559),(1605,9335174031209408135340),(1606,16980074664),(1607,38689869460746877603864623),(1609,136352328237088),(1610,131954280898624),(1611,56524071293056340049674378),(1613,98414881103898),(1614,139104932995229),(1617,576519580135317530),(1618,53175245572228331539964286925090848782),(1619,1121528813870317752),(1620,576510785250131994),(1621,66498483964537087903039633),(1622,9187564034979037544632),(1623,66196547657538609962229900),(1624,55617266144289887205113992),(1626,9187564034427402395801),(1627,1094492919233421465),(1628,62870046285209169762017416),(1630,100615582834826),(1631,11438017184404234190895),(1632,1121529912375025817),(1633,108208048306936699987705926),(1634,12550733981),(1635,139104932995259),(1636,4362469405),(1637,886437612163515885524823236655),(1638,4888602995389537308849468972605580),(1641,111829881506892948957519927),(1643,124259109585010),(1644,707145415577936006),(1645,13356496611058255355951),(1646,284752506234715910802440798214),(1649,108203104088588605979025455),(1650,1966209),(1651,846821717517667809981486530647),(1652,93698613726899766747914287),(1653,2064513),(1654,576527280542244920),(1656,950329897300754523),(1657,16913399937),(1658,8855491099955487432747),(1659,13577938607485915627568),(1660,1966161),(1661,14631010397),(1663,68727597850653),(1664,1080969473886650401),(1665,10201079841),(1667,10470228001),(1669,136347831394396),(1674,1135024764043100249),(1675,1035937327380496551),(1677,106394622792095409355063328),(1678,316950131222090942203143323680),(1679,10201727009),(1680,1089973376754573478),(1682,16106881112),(1683,76473745663680668939780263),(1685,8965959893569615552647),(1688,9298212957725321977899),(1690,4722911480553876947000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569669,get4 s2569669 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569669 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244df80a310dd 0x3de01a82b101ee 0x41c158c1090011 0x34c44a88772863f) (w 0x2dac44f8949035a 0xe46078810306eb 0xe4400480ff06e9 0x1f021bac31f01e2)) (q (w 0x25221f1c7a91946 0xf8c3d387b91a62 0xdd403980f116d6 0xd413980f7063e) (w 0x248207bc2730ac2 0x24080837599f6 0x3f41ba43e3806a 0x5ac1bac03507c6))) (q (q (w 0x26c051883687c7 0x1124221803507c6 0xc7e01a831f06ea 0x1e3c1ed86d719cd) (w 0x3c43c285dd06eb 0x20e436286bd006a 0x1cc4b643e3863e 0x23da0b5c16b07c6)) (q (w 0x1af41ba43e38aca 0x3c43c388390d8a 0x5ac04d80a310de 0x28c5768785006a) (w 0x158401a816b0136 0xf441b8416b84e6 0xdd641c86bd085a 0xdd4059856515ed)))) (q (q (q (w 0x9cc490848b1452 0xc7c3c280f702d6 0x122c514837086eb 0xd41ba80a31242) (w 0x3de07b816b04e6 0x2ef43c182ad1369 0x108c0398af706eb 0x2844a944018aca)) (q (w 0x159418f80350802 0x2bda07bc27301ee 0x1e141058565177a 0x3dc221844908ae) (w 0x15840b5831f04e6 0x89c53c40f784e6 0xcb428d80330b0a 0x124c37b416b874e))) (q (q (w 0x115c3ab8b3d0eb6 0x10dc0b583b91036 0xf8c0ac80c91342 0x2e6c33482fb0c02) (w 0x11408082750162 0x28c1fd800900a6 0x246c380899f07a2 0xd41398073049e)) (q (w 0x16620b5c4db01ee 0x1df4148888d132e 0x2cc3c189b5052a 0x114025822b125a) (w 0x136c0048c310072 0x218c35c80f11952 0x248440d83b90e52 0x1e14224872705be))))) (q (q (q (q (w 0x16a44138cec808b 0x28404d80a30b4a 0x15943c284db008a 0x3dc01a827300e6) (w 0x5fc077404582d6 0x46c148874d101e 0xa541568557023a 0x1e0c34389b50c0e)) (q (w 0x4341ba88f715da 0x260413989210916 0xd40b584230f0e 0x1e2a086c04500e6) (w 0xddc5f183d1125e 0x43422b8787008a 0x2eba022c2730aca 0xac401a410d8142))) (q (q (w 0xe44004411d808a 0x11f4186416b8892 0xf4421680b307c6 0x2402981030902) (w 0x1c9c49086b90916 0x1140b585c70892 0x3dc0398273006a 0x47608e878509b6)) (q (w 0x115c59e8cc90ea5 0x161406481f51242 0x17fc5ef8c071812 0x16c424584a910f6) (w 0x2402981030902 0x4741f88bcd1236 0x114086827300e6 0x267401a80f709b6)))) (q (q (q (w 0x11620c8960806b 0x3de0a0813f0e5d 0x234208ec1cf0f15 0x1e3c09fc7931176) (w 0x1ed415e41418f0e 0xadc1608a5e82d7 0x5040648809103a 0x2e3c592872b02d6)) (q (w 0x50601a8073057a 0x5ae59281010665 0xaf43bb82fd0ab5 0x8ac593420b964a) (w 0x158426d878b1862 0x124426142278f02 0x2c9c2a286be8563 0x3d42db8b69035a))) (q (q (w 0x1e4c15888d10bfa 0x205438d8587163a 0x251c36186090cce 0x1cfa158c7870072) (w 0x130430383b10b52 0x14cc29d848b097e 0xf441b788d50dee 0x1c443c581ad15da)) (q (w 0x218c4a388d7102a 0xac42b087870e52 0x89c06487830f02 0xaf413982770012) (w 0x1cc01a82278f12 0xfd459b87848563 0x30405480a707a2 0x1c9c35c82b104a2)))))) (q (q (q (q (q (w 0xaf459287890416 0x50401a80730efa 0xd40b582268417 0x5fc072416b80e6) (w 0x26c04b8999051e 0xaf43be816b0142 0x4cc03981410416 0xde453e4097806a)) (q (w 0x506230880f0137 0x296c0ac81bd0c79 0x32447b82430282 0x122c4a587928283) (w 0x1e3c1fe858f05fa 0x2402c8caf0282 0x2c9409982bd171e 0x5ae06488f68283))) (q (q (w 0x13ac18b85890bbd 0x188c006816703d6 0x112419a842f0856 0x5ac3c2400d8072) (w 0x1ae436e8667001a 0x205439386090e22 0x50447a87030f1e 0xaf406a82770012)) (q (w 0xd404b877d0f12 0x1ddc15e400d80e6 0x176c1ea8b688283 0x205438888bb0f26) (w 0x5ae22487810efa 0x12b42b0859b0f15 0x2bbc3c2417f8f1e 0x1c1c46b817f02d6)))) (q (q (q (w 0x5043c78727128e 0xaf4139800d0182 0xd404b8789164a 0xdf450a400d80e6) (w 0x5062418489095a 0xfc43c2844912dd 0x164657814107a2 0x2c945c782bd0266)) (q (w 0x30450741418f12 0x50400483f704a2 0x25c59282bd001a 0x2c944348073006a) (w 0x3601a8073012e 0x3201ac4d115ad 0x1ce2006c2730aca 0x25e320876b0272))) (q (q (w 0x10fa09cc3df19b9 0x7041754025804a 0x1c0848b068283 0x5fe1bc848082d7) (w 0x82e1bc81090909 0xdc2113c3590689 0x23943c2417f82fe 0x80e03482028563)) (q (w 0x26c216fc1651091 0x23143ce430d8656 0x7c00d843e863f 0x182c30687f88667) (w 0xdd64ed878686b3 0x192c3ee439187a2 0xf7e30689ae87ab 0xf8e3c5871d0f19))))) (q (q (q (q (w 0x318a1fbcc9b1351 0x12ca1fdc78b035a 0x11ca200c3270652 0x6b442385331346) (w 0x1b9c436867d06de 0x1a459f84ca881b 0xf4449340698782 0xe461c88960886f)) (q (w 0x59458c447b8ac6 0x21042a189d088fb 0x1004245847a8987 0x16d426185fc88f7) (w 0x234443f885f01ea 0x251c41c837507ee 0x285a261c78b0b0e 0x138e26d8375122a))) (q (q (w 0x11ea28dc48b0ac6 0x5a23dc5610c1e 0x8940a48585147e 0x150e1d283a3073a) (w 0x1e2a23dc47b0f25 0x11ec245878d07be 0xfde07983f68ab7 0x1aaa2bfc3df0f19)) (q (w 0xefc4e982af0baa 0x166623d878c8b13 0x202a2cdc8411385 0x284c3c1416982d2) (w 0x17f42fd878d0b36 0x251c43f86090d1e 0x1e441ac883910be 0x9522cdc47b0916)))) (q (q (q (w 0xce40b4425587ea 0x2dec420844f06d6 0x3d43c687890efe 0x25841e8847508e6) (w 0x10042cd848b00e6 0x20e442f89470d86 0x156c2b387270dba 0x1e1c3c8847b06b2)) (q (w 0xd662b3855a82d3 0x10041b5c98311dd 0x122c1ac894710fe 0x18d20b4c16908f6) (w 0xd6616c87ef19ea 0x11ee30686110f85 0x16622adcb510f19 0x25f20b4c1690c1a))) (q (q (w 0x5a43c945998666 0x130e261879082d3 0x110c245856307c5 0xf8e0b48567121e) (w 0x108c3c3890f0985 0x1e245bd878c8987 0x110c48787910ac2 0xf8c0b4848b0986)) (q (w 0x130e15e892087c7 0x122c48783e308c6 0x2d3a1f1c1690886 0x183c28d459b8422) (w 0x274c2bf87ee8a37 0x5a4221851b0aff 0x14f446a451b8916 0x150c68f89208b4b))))))) (q (q (q (q (q (q (w 0x110c245857f0916 0x183c20c84b3096e 0xf8c0b4851b08c6 0x110c2b08d2487c7) (w 0x5a61f181690916 0x261a1f1c2cd0e79 0x5a43c9451b99e2 0x15fe600811c82d3)) (q (w 0x251c36185b18f0e 0x1b0c2bf45c78916 0x1e5c3e1457f928e 0xcfc41e45d79132) (w 0x177e44a857e8bbb 0x171425a83270721 0x5a4245856309b6 0x177c1ea45c5912a))) (q (q (w 0x225424585c5164a 0x2ba404e85a687ab 0xddc3c845c58876 0x136c1ba83d10b8a) (w 0xb6424589210ac6 0x3242e24377912a 0xdd42efc3d10876 0x122c15e856309b6)) (q (w 0xdde1bb889505b2 0x13cc06484db0b89 0x346c1ba83d10876 0x122c16c883910be) (w 0x17160b484af0962 0x122c27983d113b5 0x178e25784b1112a 0xb641ba85df0579)))) (q (q (q (w 0x122c2e285e309b6 0xddc1ea889502d2 0x30c07343778f0e 0xc9c54443d58152) (w 0x262c2b08cf88b8b 0x177e1bb88950916 0x113c49c89890af9 0x21041df89d309fe)) (q (w 0x2b143bc87750ee2 0x20e436686f90d8a 0x4ec3b745e3902a 0x12d41c285e30f7a) (w 0x17144b083d10826 0x17cc24585610ace 0xddc2ef88950a4a 0x80418c462382d2))) (q (q (w 0x1f41998b568c83 0x7d4100877d025e 0x205427f86f90afa 0x2e3c3c8878d19f2) (w 0x4cc15e83d50f12 0x2e3c15e80310f06 0x15844ea8567112a 0x5a41bb85df0c46)) (q (w 0x1e2c294878c825f 0x179c28887870eca 0xdde0b4812f0b7e 0x15943be83fb0f0d) (w 0x16fc245837711de 0x2c940b4812f0b8a 0x16841fa86ca86ef 0x144c58184db16fa))))) (q (q (q (q (w 0x194c16c837713aa 0x5a409785bf0bce 0x17142b088ee86ef 0x1f0a1fdc5670b7e) (w 0x287a288c6190c3a 0xa543c1878d106a 0xaf41658a5e8bbf 0xfec4ea85170bbe)) (q (w 0x245c329848b06ee 0x5a409785bf0bce 0x1e2c0d682e0825f 0x300423a86c70c6e) (w 0x8ac1e8878705c3 0x158c26d85a10b3e 0xdde24585650efa 0xdde1bb88ad0b8d))) (q (q (w 0x136c48182550b3d 0x13cc26d42558ad6 0xfee19483270b3e 0xf44245889b06e9) (w 0xddc0b489d507f6 0x185446443778162 0x22b42f143fb85b2 0x104c25a83850f0e)) (q (w 0x17142b3896107a2 0x14942f9848b0ac2 0x4bc183816906ee 0x2e440ac437782d2) (w 0x2b84279c301060a 0x15fe456857e8b8f 0xddc2df8917150d 0x2482097c169025e)))) (q (q (q (w 0x4bc44a8443164a 0x203c26143778916 0x225425884430916 0xdde1bb812f02d2) (w 0x1dcc3f78201139d 0x180c2cf44c38f82 0x136c245837507a2 0x18d22efc1690ac6)) (q (w 0xfec3bc87f301e6 0x122c2b285df0c2a 0x177e4e9877487f7 0xc1c24583fb0afd) (w 0x13121bbc37702d2 0x22b441c885f19f2 0x4bc221848b0ac2 0x1df21bbc78706ee))) (q (q (w 0x8ac1e8856505c2 0x158c26d888f0b3e 0xddc0b485bf0916 0xfee20686cc85c3) (w 0x132426283bf1a01 0xfec261440d8a22 0x30b44d584748987 0x21b436a86371802)) (q (w 0x1894239457f8d9a 0x136c2cf83d1158a 0x21b4261877d0ad6 0x110c170840d0d9a) (w 0x4bc1bb85bf08c6 0x882170c48b02d2 0xfec3b9822181e6 0xefc09b43fb8d9a)))))) (q (q (q (q (q (w 0xd6209bc4c9098a 0x4dc30c877501e6 0x2d2c5d6413787f6 0x9542b582bf09b6) (w 0x1df42df8bf50602 0x122c1708bf5026e 0x16fc231844305b2 0x1e1c097837702d2)) (q (w 0xddc22f816913aa 0x15fc2064137825e 0x118c2df84430ac2 0x88611085de84ab) (w 0x1b346838cf9098d 0x110c12a8bf50442 0x4dc3c384630b7e 0x4bc1bb848b02d2))) (q (q (w 0x4bc1bb845f13aa 0x185c3e4412f82d2 0x261209bc8931002 0xabc37b88d70b52) (w 0x1e020b4c36f128e 0x9432b4221825e 0x6742c24025920a 0x5a43c6419d8a42)) (q (w 0x1a212ac7930f16 0x305c5aa406986de 0x1f040348738855f 0xb861e8843c80d3) (w 0x71602c805f0389 0x122c2b1813709c5 0x24842218390826f 0x158c200848b121e)))) (q (q (q (w 0xaf4231839086b3 0x243c200848b06b2 0x146a09bc563026e 0x182c2b184db122a) (w 0x122c3d887b90f6e 0x12dc09b82f1025e 0x150c3568a1086b3 0x1df41b784b30c1e)) (q (w 0x245417887b10f72 0x4bc2b2856309b6 0xd6609b84b706b2 0x4bc1ac82f10f59) (w 0x1c0209bc4b7026e 0x80436843598162 0x132c444806886ef 0xe462218d2480d3))) (q (q (w 0x18343d8848b02d1 0x1f220b4c7b90f66 0x4dc12a847b163e 0x4bc0b482f10916) (w 0x4de3c38137096e 0x104c02241698ad2 0x9562b08136808b 0xfee3938631197d)) (q (w 0xfec3a782610d21 0xc7c46141198232 0x18c408c87bf0f3a 0x14dc5cd41198e4e) (w 0x22a130c2eb05ea 0x18c441d827d0026 0x484130408b8e4e 0x22e089808a84c3))))) (q (q (q (q (w 0xa545c2812301d5 0x564506802d0116 0x1040e181bf12be 0x167423984750a72) (w 0x1b0c245896107a2 0xb6125822b128e 0x1fe2045cb1b0f11 0x110c045829f13a6)) (q (w 0x4643938631005a 0x984245877d0456 0xe5c3c18a670efe 0x4bc02284b30746) (w 0x159c2008221096e 0xbc40b48255026e 0x12da016c4b70442 0x22e127813704c2))) (q (q (w 0x3ae209841d1829 0xb6110808b0059 0x23bc2d489250f25 0x5943d1408b921e) (w 0xe4404541198fce 0x159c01685610916 0xdaa045c1370802 0x274c4a3844310fe)) (q (w 0x1ee430785610f66 0x10042b3812f0916 0x22c1788137005a 0x245c16a402d896e) (w 0x22e209841d14ea 0x1e0a016c02d0f0d 0x1dfc5928895148e 0x48c17e82208247)))) (q (q (q (w 0xb411082f3005a 0x4be167878a8247 0xdd209bc19514f5 0x136c2cf83d10a22) (w 0x16fc24585650ad6 0x22a0b4c02d0246 0x1a43de408b8832 0x14445fd881f1222)) (q (w 0x2dbc5fb424b84be 0x92a12ac1590a32 0x110c39a819b010e 0x16fc28a891717ee) (w 0x32342b6814f0efa 0xbec1ce83a504aa 0x22c25a860505ee 0xb409182210916))) (q (q (w 0x2c4c110408b82d2 0x194c48b82cb005a 0x48c2df808b08c6 0x1b443e1408b805a) (w 0x110c12f8bfb1222 0x1e0a00bc4fd002e 0x66c043825f1222 0x158409b801717ee)) (q (w 0x110c2318b25029e 0xe741d28159122e 0x11425a82f705f6 0x122c2b4877d0b8a) (w 0x22c2b385bf0442 0x884179802d0246 0xb411082fd005a 0x22e5a68358802f)))))))) (q (q (q (q (q (q (q (w 0x97c12580690ead 0x22540a78087103e 0x6540cd82c1164a 0xbec0338159145e) (w 0x15ac3be860305ee 0xe74127802d0916 0x22c07584b5074a 0xd62033c0170442)) (q (w 0x5c110806709b6 0x19e016822105fa 0x11ac01280cd04e5 0xb040ac40258bae) (w 0x15a40128cb71776 0x3ac12785c50ace 0x19c016856105f6 0x88417e80170442))) (q (q (w 0xbcc1104025805a 0xa32012c02d004a 0xbec52c86531342 0x8842df824f182a) (w 0x5e0168017004a 0x5c4b080450bc9 0xb6158877e804b 0x2b72033c26d1915)) (q (w 0x4c2034c2ef118e 0x115434e408b80b2 0x6b433240eb88a2 0x2de42f5412386de) (w 0xe4c2bd414f8572 0xf1436686f90996 0x42457381f282d3 0x122c5ca42218382)))) (q (q (q (w 0x956082863c8497 0x272a12fc3bf0999 0x199c6524261800a 0xa5c18c42b18d1e) (w 0x6940d5862b02a2 0x7ac0f4815d02c6 0x25e20b1c68f0cce 0x21a0f4c6150892)) (q (w 0x293a165c0e7100a 0x38c04342d5873e 0xda18fc0610262 0x185c4da403786c6) (w 0xdae22b84c886b3 0xe4624982011221 0xe4e5a58a6f0ca5 0x1e421d2c2b70519))) (q (q (w 0x8dc3d943c5826a 0x100627684da87f7 0x25dc206cb7d0bcd 0xfe62f283f8887b) (w 0x10c21fbc49707ed 0x2bf44a344518d7a 0x1c4015808488bf 0x11ce478872888d7)) (q (w 0x39a23ac8671071 0xf2c043447b8036 0x159403a44b380c2 0x1e1c294878a896b) (w 0x130e3b287810f1a 0x8a60aa81570451 0x2532164c2c90b85 0x1bf2263c53d0c1a))))) (q (q (q (q (w 0x29412b44e3877e 0x144629d893084af 0x26f228dc49308ed 0x9e462845218312) (w 0x14de15188168a53 0x1e603c8ab9194d 0x1612239c36f08e5 0x12444c545438b02)) (q (w 0x1114223869c8aff 0x133443e8aa88b3b 0x183c61f45c38896 0x146e079851a8b8b) (w 0x13aa2ebc5ab12b5 0x120a0b3c4d702ce 0x330a240c4810216 0x1c9c4a786dd0886))) (q (q (w 0x251a2efc33509a2 0xa7c3d445e390ce 0x68c5cb45e58f6e 0x79e10081e68bcf) (w 0x16e2302c3610a3d 0x1c6c39285f9081e 0x10c03145b9902a 0xe6e1ca839a8087)) (q (w 0x1c083872d0701 0x188e0a28b668c2f 0x39407483630e29 0x18960a5808686c7) (w 0xd961b28b770101 0x2d5c5c7855b1539 0x53231ac4430036 0x2dcc17880df16ae)))) (q (q (q (w 0x1e342b484fd0c6a 0x64c148801b0a32 0xa14126879317d6 0x1a9a00dc24f0486) (w 0x156c3c3878b06de 0x14745e28a7d16fa 0x17ac3c98ae509fa 0x13c142824317d6)) (q (w 0x15a42b281830096 0x15ac00d8153049e 0xca41b08be08037 0x90c1278beb0a3e) (w 0x15ac2b28285029b 0x1344516401b8036 0x1df467280988327 0x178c38285508a3f))) (q (q (w 0x177c3c545518f1e 0x219c3c787850f12 0xaf45eb83228bbf 0x2e8231ac1331a3e) (w 0x27143c9464b953e 0x17aa32bc78b0f1a 0xff65e283fd0822 0x1d343c28b530f25)) (q (w 0xff42c7863519e6 0x192c127824d0486 0xa1436780c5019a 0x158403485de87fb) (w 0x2cc12783fd0ac6 0xff614286cf019a 0x121446c85350c0d 0x180c5d044118906)))))) (q (q (q (q (q (w 0x2882208c2e50822 0x93c1fe841105ca 0x3340628285049a 0x80447443fd8d9e) (w 0x1d4c2e187ba8823 0x15f410087c50f7a 0x13345c385cb09fa 0x177c2b08cf910ce)) (q (w 0x1ca441c88b110be 0x170c3c2453590ce 0x33e43c3878f0e9a 0x18d443385350ac6) (w 0x1b3c06683fd018a 0xff612780b3050a 0x7d429ac2e303e5 0x30ac5c384fd0afa))) (q (q (w 0x1e3439488b1077e 0x18d41fe877d0aca 0xa145d4828710ce 0xff636780cd018a) (w 0x147a29ac8850a69 0xff429a824f00d2 0xa1414386cf1752 0x156c38f40698486)) (q (w 0x1e343c98765092e 0xe5416a43fd8f0e 0xcc44f1815085ab 0xf440af843908b6) (w 0x177c1a284070b66 0x16442ca84e509ce 0x1c1441085611152 0x219c3be85e30e52)))) (q (q (q (w 0x5640e482ef0aca 0x13f428b85190f12 0x8ac5f580790f26 0x1a400180b30486) (w 0x331c127878f050a 0x116c51e80d080f3 0x125e27e8b8682bf 0x21ec30184331219)) (q (w 0x6c2428993191a 0x14660348109009e 0x17a40af8a570415 0x7540ac81990bde) (w 0x93412785190442 0xa1403480030486 0x110c4338c2a8443 0x7540ac81990bde))) (q (q (w 0xa1429a80790f1a 0x1a40e081f30486 0xefc6254287850e 0x219c17e87650f0e) (w 0x1a414381830036 0x18d411080790f1a 0x1a400180d1050a 0x10541ff401b849a)) (q (w 0x6e00d877c81a3 0x93c2b585690bbd 0x6c06482850166 0x264a00dc1830efa) (w 0x33e41fe42218866 0x12dc110816a850f 0x15b428a8c8d1062 0x57c1cb83a3149e))))) (q (q (q (q (w 0xc52b85eb0bd2 0x17ac6468bc482d7 0x120c2b6815f12c6 0x57e001820b140a) (w 0x34655180d10bd5 0x17bc27e85a9050d 0xb94171816b02be 0x1a403c801b03be)) (q (w 0x17ac127824d0486 0x60c1894221850a 0x8842b3814d02a6 0x536142824300f2) (w 0xcb4110c37b149d 0x18044b1851d0ada 0x93c0a68c8d0b92 0x6c0ef807900d2))) (q (q (w 0xa142f785eb05c6 0xa1e636878c829b 0xddc3c143fd8f06 0x2cec59283778f1a) (w 0xb94171816b02be 0x1a403c801b03be 0x93c5f584fd049a 0x10560c18243050a)) (q (w 0x1e0c3b283910f0d 0x10541798b250f1a 0x5ac0af814d0886 0x6c0ef82e505c6) (w 0x90c142806900f2 0xdda0a6c24f049a 0xb541e74377963a 0x2e3c02c80870ada)))) (q (q (q (w 0x67c0cc83770266 0x2fac28e84fd0a2a 0x53417882fd0c7a 0xb940b5824302be) (w 0x1e400d81df05c6 0x93c126828500d2 0x2e3c080808a8037 0x2e3a034c133164a)) (q (w 0x309a03cc13300fa 0x91c1d2414d85da 0x63409b8b7e82bf 0x4cc10c832282d7) (w 0x5d61618174833f 0x10ba0c7c18f138d 0x4c210cc44b016e 0x25fc556424381e2))) (q (q (w 0x9361238c430592 0x2ab400dc01b0521 0x746954285857e 0xb5637e87928593) (w 0xa4c48381d3031d 0x1f120c7c24f051a 0x219c3e087bf0326 0xa4e22484c88327)) (q (w 0x1d0200dc01b0515 0x8040ff87ef0a86 0x5cc160828886ef 0xb0c00d4289818a) (w 0x13dc26d417382e6 0x2c921c8caf107e2 0x16fc2cf43a59216 0x10ce2548a28882b))))))) (q (q (q (q (q (q (w 0x97a25bc61b1819 0x1854006425f8c32 0x13de19385dc801b 0x18e20b4c61902d1) (w 0xca402245198c1a 0x14d630e868a808b 0x31c22a1c60f12a1 0xca4019457d8c26)) (q (w 0xc7e0a2831e8067 0x1782194c61916f5 0x7d41bb459f8c3a 0x162630a858886ef) (w 0xc7618a88670639 0x34d2006c5d30019 0x182c2eb45c38c26 0x175e30887248b97))) (q (q (w 0x30aa2eec2b91499 0xf3401945df8c32 0x98606582608067 0x5022f0c463179d) (w 0x233c3bf41418212 0x182e0fb85208c03 0x1ce3c8861500e5 0x1e343c48b2d1015)) (q (w 0x1e22306c7850f22 0xafc0b5457d8afa 0x1df20b5c15500e6 0x2fdc190461182de) (w 0xc8603982bf0a2a 0xe4c234416b82d6 0x2b4414880df06c2 0x5bc26d865317ee)))) (q (q (q (w 0x15a40ac83210576 0x37e03982bf060a 0x1cc0aa856b0bb9 0xe4e18387648643) (w 0xc0417980df0a3d 0x37e03982bf0646 0x5ac182832102b1 0xbcc67284b901be)) (q (w 0x5ae2b4851e81bf 0x9ac0a786050bd1 0x37c15f8bff0576 0xa14556851f0ad6) (w 0x2214595414f80e6 0xa1415f8ba902d6 0x147c2b5814f049a 0xa4404e800900e6))) (q (q (w 0x53e03982bf155a 0x5ae03982bf0ca9 0x22126c53d10b1 0x136c0a7817902d6) (w 0x2d7a0b5c51f0ad6 0x5ac20d826b84ea 0x37c0a7851f0ad6 0x262a0a7c073057e)) (q (w 0x15a40a7416b963a 0x1714398414f8a3e 0x2f62142c81b1a2a 0x1cc355881b09fa) (w 0x37c672816a8577 0x1d945b0878a8643 0x262c2e282bb0916 0x33943c687930642))))) (q (q (q (q (w 0xaee40f814f01be 0x6c28f82ef0299 0x228a0a6c073057e 0x201441484690752) (w 0x2db401b808106ba 0x17040f8805b06ca 0x5bc13a8bff02b2 0x53400180df16be)) (q (w 0x52c0a4814f00de 0x1cc15f82150646 0x6ec18840378576 0x52401b8c7903e6) (w 0xafc10a806f0646 0xaec0a780df00e6 0xde67284b9029a 0x16e00181ef1289))) (q (q (w 0x16c63c88850971 0xafc01b81330646 0xde0a78ce500e6 0xde01b856b0a3d) (w 0x1cc01b8bf50f25 0x16c307809880b7 0xdfa01bc03716d6 0x2cb4215405b872a)) (q (w 0x226c1b5879080e7 0x26621a82bc8103 0x169a06fc17302b1 0x20ba0a6c3f504a6) (w 0x12c088414f86ce 0x5be02783828097 0x1e6a0ddc6010f21 0x201c2ef41ef8bca)))) (q (q (q (w 0x29c449941f18fce 0xaee0ed897a84a7 0xafe29686ed0765 0x1cca188c3590f21) (w 0x1e0c104c78d0412 0xd96061881c8643 0x29a1b3c80f07a9 0xbfc57040a78186)) (q (w 0x10ec4df848285ff 0xea41f8802306fa 0xec41c486a086d7 0x13341de8c1e86ff) (w 0x72c0da43958992 0x106e16e82db007e 0x10d63a682ad0f21 0x45a234c2951776))) (q (q (w 0x2f3c3c24117869e 0x23ca25cc4430892 0x308c41244c985e6 0xc6424e84bf040a) (w 0x16d443f8689172a 0x131c2f188150b6e 0x1e343c188670f16 0xb4c3c885650ad2)) (q (w 0x1e2228ac793052a 0x1e14221894f0ad6 0x20741b280ef0166 0x2a4433802f0a2a) (w 0x147e09983e3164a 0xf3c094835d01dd 0x2d64042807d0742 0x132428a85650a3e)))))) (q (q (q (q (q (w 0x30741f18b25005e 0x11344a741298266 0x2b7a1e7c785005a 0x122c685444d87c6) (w 0x2640aa81288993 0x2642268b248253 0xac53940998266 0x331404c444d80e2)) (q (w 0xf3c3a640998252 0x82610487208253 0x13d21e7c87f0bc5 0x26d227ac0c9058a) (w 0x2c8228ac31510ce 0x9bc073451f8a7a 0x10c042426f81da 0x179602783a68087))) (q (q (w 0x1e0a302c4b70f05 0x15ea104c8670412 0x1ba43ec46138402 0x18663f087db0f96) (w 0x2b120bec2c502f9 0x186e1ed8aa90d6e 0x2d1230ec8e7002d 0x161c5214635800a)) (q (w 0x2b2462d86268c73 0x11f231ec2970536 0x303a325c1ab00d6 0xe3c29646558172) (w 0x6142734387870e 0x19c32941858316 0xe3e26c810c80cf 0x13661f5845d0875)))) (q (q (q (w 0x2bfc34482790d45 0x19960d68815164e 0x1eba33ec8510bd5 0x206a343c7b109a2) (w 0x6b4419468b8892 0x1c9c2958c868d23 0xcd435683b708fa 0x19e15d80668a57)) (q (w 0x2b5c01f83390d25 0xe1c1a483e107ae 0x1bdc26881cf076e 0x1bac431836f1686) (w 0x73e41c86c50e52 0x206a1c3c49103d1 0x2e5209ec3c1027a 0x8042be43d78942))) (q (q (w 0x2e722bec78d0f22 0xadc6584693800a 0x28c04f818e856f 0x27e127891b1862) (w 0x175a0c7cd17087d 0x1a9e4ab898b0ae6 0x1e32011c4f10045 0x15fa278c7930d56)) (q (w 0x1c342dc457f8c1e 0x2e5c102858b0b73 0x1bac29e8b090a5e 0x131c30486371816) (w 0x16e610285b88c1f 0x183c2c58a8f0af1 0x22c4584852f172e 0x182431b8c0b0dd6))))) (q (q (q (q (w 0x175c1c684c7081e 0xd444d6458b8a7a 0x15e414d838d0b16 0x302c45886a30dfa) (w 0x131c20786090d1e 0x1bda1c6c53d0bae 0x2f4224ac49507a6 0xaa44d34579895a)) (q (w 0x112421742a983f6 0x191408b458b866a 0x20e42a185c5136a 0x176437141178942) (w 0x17122ecc18b06a6 0xb14146460f877e 0x11be23783b08c8b 0x7ca351c13b1895))) (q (q (w 0x98c4da46b18346 0x3235bc205098e 0xd620bdc17902f6 0xdc3c142ad855a) (w 0x1b1e079876a8d7f 0x1b041b4824b0909 0x8cc1ec85948497 0x1bc4379861f0d2e)) (q (w 0x6242b8854f0dea 0xd3401e801103a2 0x199c5cf81ed15fe 0x1c1439488210c12) (w 0x134463a838b128e 0x1e3c1f8810e83db 0x8ce2d584c6821f 0x11da1ecc6ad1681)))) (q (q (q (w 0x19b21d8c3b10982 0x1312246c48d091e 0x59c4c6446f88de 0x194404983b706de) (w 0xef41dd84c10cda 0x1b1442f882108de 0xf4c1ed84750e52 0x9943c74093866a)) (q (w 0x996578878e82cf 0x1e3a1dbc6150999 0x25040ac446f8b4e 0x133c2c6846e891f) (w 0x10045fb454f87a2 0x1e3a200c78f111e 0x2fd4675457190aa 0x163644d8ce510ce))) (q (q (w 0x6c60d883730a65 0x1e3a1b9c5a10f1d 0x16344a745a18cfa 0x1a5c55083d88b4f) (w 0x6cc594865b0672 0x1c9c36e836f18ea 0x2a643c746158b1a 0x18d631a878e8ca3)) (q (w 0x190232dc06f0ef9 0x163441646418b1a 0x19f62c688388cdb 0x61c11b82970835) (w 0x1ab6037893a8d2f 0x1e3a364cb710f21 0x161c12c43f187e2 0x91e123878e84b3))))))))) (q (q (q (q (q (q (q (q (w 0x17322d1c5a30f1d 0x161c2e745cd8b0e 0x1b2e422878e8b9f 0xc622cbc5970f1d) (w 0x161c1ff43198b1a 0x13362c684cc87ff 0x176a2dfc5bf0f1d 0xfac3c745db8b1a)) (q (w 0xfbe1f7878e87d7 0x15ea1fac3f50f1d 0x16342bb457b8b1a 0x17f62c685fc8aef) (w 0x132a2fcc58d0bf1 0x163426244cb8b1a 0x17ee2c685fa898b 0x1e3a127c24f0f1d))) (q (q (w 0x9443c745c18b82 0xc6e2c6831a84a3 0x1e3a367c8830f1d 0x161c26e46d191ce) (w 0x9c62c3827089bb 0x1e3a36ac58d1241 0x163441d46d7927a 0x1bb64bd878e8dc7)) (q (w 0x1b7a378c9050f1d 0x161c4ef46df8b0e 0x1bfe2c688148de7 0x1432381c58d102d) (w 0x1634304450d8b1a 0x1c362c687268c13 0x1ca2389c58d128d 0x163437b47158b1a)))) (q (q (q (w 0x1c5e48a878e8def 0x1e3a38cc5871445 0x29bc3c7471d9006 0x1c3e387878e8e3f) (w 0x2992392ca970f1d 0x2b4c3c747278b1a 0x1cae2c68aca8e53 0x1e3a396ca4b0f1d)) (q (w 0x2bcc3c7472f95ea 0x1cd6588878e8e63 0x1e3a39cc58d1035 0x161c505473d95b6) (w 0x1d062c38b048e7f 0x295a3a2c5871481 0x1634411474f8b0e 0x1d4e2c68a508ea3))) (q (q (w 0x1e3a3aac88f0f1d 0x2f343c74757979e 0x1d6e2c6898a8eb3 0x1e3a3afcbdb0f1d) (w 0x28bc3c747018e02 0x1db648e878e8ec7 0x1e3a3b7cae90f1d 0x163433f477594d6)) (q (w 0x1dde604878e8cff 0x24d23cbcc050f1d 0x163459347a78b1a 0x1c862c687208f57) (w 0x1e3a329c6530f1d 0x25cc3c747ad94f6 0x1ee62c38c668f6b 0x31da3ddc58d1895))))) (q (q (q (q (w 0x163457f47c58b1a 0x1f3665b878e8f97 0x25223e7c58d10ed 0x163446047d18b1a) (w 0x1f5e2c68c8e8fa7 0x34723edc58d1891 0x161c69047dd8b1a 0x1f8e693878e8fbf)) (q (w 0x9ca3fbc58d1049 0x13543c742738b1a 0x197e2c6865e89ab 0x1f52219c5870865) (w 0x19a43c747d58b0e 0x436086878e8cd3 0x11f200bc0170f1d 0xc343c7447d8b1a))) (q (q (w 0xea61d4878e861b 0xdd23fcc58d1245 0x16341fb43758b1a 0x4dc3c743f78f1e) (w 0x1ff62c689b6826f 0x1e3a26fc58709bd 0x161c51047ff920e 0xac62c682b09007)) (q (w 0xfe20b1c58d02c5 0x10543c743f98b0e 0x201e44b878e882b 0x198a404ca770f1d) (w 0x163463a46638b1a 0x11ce2c684729023 0x1e3a149c58d0525 0x161c068417582ea)))) (q (q (q (w 0x64e2c3819281a3 0x882142c58d0509 0x161c55142218b0e 0xe461c8878e9027) (w 0x15422f0c5e10f1d 0x163422f45518b0e 0xb26164878e88bf 0x1e3a40ac58d15d5)) (q (w 0xaec3c74817952a 0x206e645878e8577 0x1e3a1b5c36b0f1d 0x1634094461d8c3a) (w 0x18ce2c686328253 0x14da2fbc58d0bed 0x16341ca45378b1a 0x12e625c878e872b))) (q (q (w 0x1e3a0b5c58d02d5 0x1634325414d829a 0xaa62c682a88c97 0x1e3a40ec58d1945) (w 0x16340e7438f871e 0x1a9e2c686a6839f 0xe32295c58d0a55 0x161c349438d8b1a)) (q (w 0x19e033878e8d27 0x1e3a411c9130f1d 0x163430944d989b2 0x20962c688a08c27) (w 0x95a413c58718fd 0x8c3c742578b0e 0x161e2c686648047 0x16e209ec58d0279)))))) (q (q (q (q (q (w 0x163408b45b98b1a 0x27e04f878e822f 0x1e3a24ac58d0929 0x163435146658e86) (w 0x1ade2c686b68d47 0x1a2a1e1c3c30f1d 0x16340f6468b8b1a 0xf662c683d883db)) (q (w 0x1e3a049c58d0125 0x57c3c7458d9982 0x9a60a2826882bf 0x14523a1c3f10701) (w 0xfb4138478f853a 0x110c2f642718876 0x20be11b86e2905b 0x20c638a84d112e1))) (q (q (w 0x20d637f871b0bf1 0x1e243c588a70d75 0x5560aa85dc906f 0x1ec43d78ce30f35) (w 0x1e7411b81928bbb 0x1e6e3848c468327 0x271a395c72b0409 0x754187479d832a)) (q (w 0x20e613682d68f63 0x1e4241dc22b0b45 0x1b5241ec515053e 0x86c04b87910892) (w 0x86e256848b043a 0x1d241e081ff0755 0x208438a43ab8e8e 0x161427e8b750e8f)))) (q (q (q (w 0xc143e383ab079a 0x15943c287990fd6 0x13a21d5c5590ac6 0x7a436e83b91456) (w 0x59424583350e1a 0x1d262ac85650efa 0x1d243b886b50f7d 0x158c1d583050892)) (q (w 0x12b424587850436 0x2c43ac421b90f6 0x120a058cb4d0436 0x10aa10dc76f021a) (w 0x1e14381829f1662 0x1e14224870d0d72 0xc6c627863c8757 0x22f432586550276))) (q (q (w 0x1fac3d287c70f6e 0x1a3c13b87790fe6 0xeac30486770cce 0xfc42b2877d0f0a) (w 0x15845a6821b07a2 0x2cd42d483050616 0x158c058827705f6 0x145c55b85848163)) (q (w 0x12a40ea89c90437 0x156405882bb0b7e 0x156410d887a8163 0x29b210dc60303aa) (w 0xf4457143ab879a 0x8dc3ed859301e2 0x145c2b2877d0bba 0x1b742d4827709fa))))) (q (q (q (q (w 0x158c2b0870d0e0e 0x2c410d82fb166a 0xc743d58376879b 0x64e13b82370326) (w 0x1cdc0ffc1ff0e41 0x25c3be81930f52 0xf342c285810aca 0x17242b086090d1e)) (q (w 0x2cd42b181d50b52 0x156410d830b05f6 0x145204bc0b1060a 0x1ea43b481ef0276) (w 0x1f0416f87e48327 0x8dc16d87ab1192 0x182433b86370326 0x9dc2b285610efa))) (q (q (w 0x25c18582fb060a 0x2c9204bc5630162 0xeaa058c3050616 0x5943e541938a2e) (w 0x1b942948c468437 0xa6c326862f0e12 0x15bc28a82df852e 0x1b7405881c90be6)) (q (w 0x1a1a1bbc70d0e0e 0x15842e9837705f6 0xddc17d87a886ef 0x14543d44377860a) (w 0x1e220f7c2fb03de 0x2c413b81ef06ee 0x21343ed4377860a 0x158458582de8757)))) (q (q (q (w 0xc6c469829f01e6 0x2c40e485f30ade 0x1b7430486370d1e 0xddc1d5870d0e0e) (w 0x1f6a1e6c0970616 0xc141e687bd01e6 0x1dca079c377012e 0x158414f82df09a2)) (q (w 0xeac079876b0a2a 0xddc38686dd0e0e 0x2c40e485f30ade 0x3ce04b83050616) (w 0x3ca16fc6c70f79 0x110c2d040f38ac6 0x16fc1bbcb4d0daa 0x20f41d5c2bb0916))) (q (q (w 0x2c404b827705be 0xb6407983050616 0x1fa445f8514812f 0x15943be8561103a) (w 0x25e04b83050162 0x122c2df82d906ed 0x2c413b80970576 0x9dc0f7409781e6)) (q (w 0x25e04b83050162 0x9dc04b82fb0755 0x17f204bc0f30162 0xbfc5c740f38a96) (w 0x87402f808683df 0x88c25a8084843b 0xc4184821d02b2 0x2e3c15e89d50b02))))))) (q (q (q (q (q (q (w 0x12bc00380050266 0xd8e42b836285bf 0x189216fc30705bd 0x8942c0832d0062) (w 0x155c1ce819c86ef 0x6761128bf5064e 0x1e04224861b0b45 0x2654061878505e6)) (q (w 0x12941b187870166 0xddc0558413083a 0x18c1e287651a0e 0x2c9457080b1033a) (w 0x4cc002800705be 0xc045e940638916 0x106420f885701de 0xddc01880428157))) (q (q (w 0x341c0558581065a 0x4cc570819d044a 0x1432021cb250162 0x1a6c370870b0b76) (w 0xf6c1e980930c9e 0x1abc1ba87110776 0x96c23a86ff03d2 0x17cc10b89d90efa)) (q (w 0x2e3c1a387870ade 0x11843c285610886 0x1c9c3874093857a 0x161426d87890bfe) (w 0xd843c280930ac6 0x122c221856108c2 0x8741e284ad0f0e 0x12c419682bd0062)))) (q (q (q (w 0x10c5c784af0b02 0x11ec03a40938266 0x214095805916b2 0x9b45c640ab810e) (w 0xc404980ab13b2 0x4cc5c782bd0b02 0x12bc258832d00c6 0x10e02183070086)) (q (w 0xaf2031c4490b85 0x2c92049cd07060e 0x24e570809309e6 0x2ae3df813b0ee1) (w 0x994086809d0f2d 0x16a441d409d8e5e 0x11ac66c80828163 0x4ae14f831a821b))) (q (q (w 0x6da0cec53d1061 0x3343494225839a 0x124029813085bf 0x14e228867c8093) (w 0x2002045c1450115 0xf2427843618e76 0xd8e3c587330f1a 0x12609980491649)) (q (w 0x24221bbc3ff002d 0xb34432439d828e 0xcac25583768757 0xf3611b87aa8793) (w 0xf4e2d384970d55 0x1454390840f1835 0x15c21edc4c707be 0x1af4115842d07a2))))) (q (q (q (q (w 0x2de05b867d0dc6 0x103e221848b00cd 0x1e0220ec5c50f25 0x26435b441f8306) (w 0x307c0c187830642 0x1aac37e85890a12 0x33e43c687930f16 0xc8604c8b888307)) (q (w 0x6a08bc11712ad 0x860ab82b90042 0x55e49486971725 0x16fc0338a3508b5) (w 0x8406f442b802e 0x37e25d83708043 0x1f435f80f70a29 0xa5416081950336))) (q (q (w 0x21ac164875f02b2 0x46c08f82f505f2 0x46e1078b5a81ef 0x47e27282e10b29) (w 0x66e0e181bf192d 0x1d32107c3ed1501 0x10641ab40818102 0x7ec37a42e18876)) (q (w 0x187a1f6c1d10402 0x139a20cc06d00d6 0x11241db442d8e8e 0x11463458790876f) (w 0xf62235c44b0999 0x11ee25e848d0696 0x2a2a246c2451841 0x18dc18e831b030e)))) (q (q (q (w 0xa5428a44978d1e 0x1fbc331883e894b 0x30c5ef44a98efa 0xee40fa8086895f) (w 0x944003899a8963 0x12d6061843a84a3 0x1ffa1fac3f5014d 0x2c437140f781ee)) (q (w 0xdc45940b18e06 0xdde1bb8b32897b 0x1e2c5f2881f19ed 0x10743b244e78f1a) (w 0x120e1f88482883b 0xe6a0a6c14d0139 0x19d4405439b8056 0x1c74411832f0166))) (q (q (w 0x27ac4f4859c89e7 0x1df2214c0b90852 0xfc16e4509908e 0x28642fe403f85b6) (w 0x28f407742dd8772 0x4cc08640ef85a6 0x2e3c5ac8b25057a 0x20c2086cb8f0b02)) (q (w 0x12fc3fe41ed83da 0x143619a87a6897f 0x1d321fdc3fb0f45 0x10d41ac451790a6) (w 0xd4c22c44358f22 0x110c27e89b88a53 0x177c3368843052a 0xc722a5c6ff16c6)))))) (q (q (q (q (q (w 0xe243ad431d8d12 0x19f435783bb0766 0x15c624885ca8713 0x1626063802b04dd) (w 0x2172086c2170219 0xa8c6838315123e 0xc322c9c0370efe 0xd5c17087890e52)) (q (w 0x8ac15780b31636 0x1dfc1f885a30162 0x1e02058c6090cee 0x159c08780b10306) (w 0x16a43c4848b163a 0x14dc19489d30c6e 0x1e4415186c90c12 0x60e3c9878d0efe))) (q (q (w 0x2c601b85650161 0x2c458e82dd1805 0x1b3438d85a909fa 0x1bfc29b87f70306) (w 0xc1c42e8ad9043e 0x1e4436482a30b26 0x1dfc18a8d1f1a0e 0x35c14140b1806e)) (q (w 0x2c206bc2371602 0x2a6c058c74d1032 0x31c4ae41838266 0x60e0c18ad8843f) (w 0x170c3c3844309e5 0x27b43c4816507ee 0x1e342508cff07be 0x27447e8b4d0efa)))) (q (q (q (w 0x1e043bf83f70f0e 0xbbc3c98cff0eca 0xb440ac8791060a 0x2c401b8295059a) (w 0x1e5a151c1830eca 0x168c45980a10186 0x1e1c2fd83f10b52 0xabe37f83f70e36)) (q (w 0x123a0cfc2a3033d 0x67e151819f0266 0x1e442508cff055d 0x2c401b87650f02) (w 0xc0413a88810f26 0x60c058819f058e 0xbfc0c1c19f05da 0x2c4099892a833f))) (q (q (w 0x60c5708303033e 0x67c1ce81588547 0xabe0c180b115c2 0x1f3c163c5670f11) (w 0x1bfc37c84e712ea 0x1dfc19185f303ea 0xf8c3be8183006e 0xa8c09980b1055e)) (q (w 0x2b840cf80b1110e 0xc1c57040b18306 0x2c60c180b10f26 0x2fe000863f017d) (w 0x21604283a100f9 0xaf45c7839b101d 0x1d5c05881330752 0x118415e41838cca))))) (q (q (q (q (w 0x2c943ab81831466 0x13dc51941838162 0x67e05882bd164a 0xe9c29d83bf0af5) (w 0x562151c9cd08fe 0x15841118671056e 0x31c26f82a30f1a 0x1bfc37c801f003a)) (q (w 0x273423f83a703ae 0x4140c186090cce 0x1940fa80710efa 0x184043819f00fe) (w 0xac0998b25101e 0x60e0588b8f057a 0xe9c0c185831585 0x118c0cf89cd08fe))) (q (q (w 0x203c030807f010e 0xaf40158133164a 0x1e320c1c0b1171e 0x1abc53e83691646) (w 0x7540ac82230cfa 0x1940c18269015a 0x203c030807f010e 0xac592813308c2)) (q (w 0x60e05882bd171e 0x1c8a0cfca45010d 0x17c1968159067e 0xccc03f426980c2) (w 0x39c07680af04d2 0x31c01581830b12 0x4cc15e8b25171e 0x4cc2cc41838162)))) (q (q (q (w 0x2c415e80b1171e 0xabe05882bc8547 0x3b407380af04d1 0x31c5c7802b0b12) (w 0x2c409982a3055e 0x87a134c0b1164a 0x56405682b71072 0x118c063821d0446)) (q (w 0x184099802b010e 0x9a45c78b25101e 0x67c5d4421f8162 0x1fc03880870452) (w 0x2e3c59280610266 0x8a603287ce833f 0x157441f82fd0f01 0x18241d3866703ae))) (q (q (w 0x1e242b3878b0706 0x87c0cf877f0452 0x1400189cd0792 0x21c0fa80650306) (w 0xac03f80710efa 0x2c9440780610266 0xaf413480b1171e 0x2c45c740718162)) (q (w 0x60c01582bc8307 0x291407641838162 0x13dc19680850b12 0x31c07380af0666) (w 0x2e3c59282bd0306 0x1e0a073c1330162 0x84c3be819f8afa 0x4cc07280ad02b2)))))))) (q (q (q (q (q (q (q (w 0x1e745c78b25057a 0x7c1a0808503aa 0x31c0c183b90266 0x11742c0880f08c6) (w 0x1c45c782bd01ce 0xca43c9401f8162 0x1e3423187910886 0xaf4073845d0b02)) (q (w 0x3960588071171e 0x13ec26782cf057d 0x54c032801d0a46 0x14f43d8830f010a) (w 0x159c098878b015a 0x60c1dc81330222 0xe84231835d164a 0x2e3c22e85810f1a))) (q (q (w 0x3943c480030f26 0x1c4402839f0c0e 0x39c407801f000a 0x27b200fc0b1057a) (w 0x1e2400f83a90466 0x2014303879301ca 0xe7c41484630f22 0x11742c0878d101e)) (q (w 0x1c45c782bd01ce 0x1c442ed401f8162 0x5dc27d84fd0dfe 0x39c23187910886) (w 0x11042cb80b1057a 0x5644b287890682 0x9d447f85cd0616 0x31c592801f0b52)))) (q (q (q (w 0x1e3423187910886 0xaf4073845d0b02 0x7e0588071171e 0x1abc1008b430f79) (w 0x1df4032867d0dfa 0x5dc2b5878b004e 0xca43c483410ace 0x1e4422181830772)) (q (w 0x2e3c2c0878d08c6 0x1174414880517a2 0xbf43c9807101ce 0xbe40ac82bd018e) (w 0x2c4592801f05ea 0x2d84119878a803f 0x7c3394027964a 0x1e22038c0b1164a))) (q (q (w 0x1f3c41f808593da 0x21c3be806503ea 0x4cc2c0810d00fe 0x2c9400f800900b2) (w 0x2c45c782bd0062 0x1f3c2718084818f 0x1e0c2f38056810b 0x16458a808500ca)) (q (w 0x2160588b8f164a 0x1df435681a305b5 0x18dc063878d010a 0x1e0411b86090cce) (w 0x2e3c592801f0012 0x87413940858162 0x213c0ac833d058a 0xadc52d843f01da))))) (q (q (q (q (w 0x4cc042877f0192 0xc4255880f094e 0x18745c782bd1466 0x7c004810300e2) (w 0x188a042c0b1164a 0x30c0548a33101e 0xaf403884ab010a 0x1c60588b8f164a)) (q (w 0xfcc07f83a50f25 0x1212042c0b1164a 0x240818793095a 0x2c9400f8071010a) (w 0x137c2b640718162 0xd7c1aa8c1d031a 0xc403f807d0b02 0x2bc185832d02b2))) (q (q (w 0x13c1bc8483015a 0x164024810306fa 0x2143c98009095a 0x2c9415e801f0266) (w 0x21603880b1171e 0x31e04580ad0f61 0x16040fa86fd0f19 0xc403f807d0772)) (q (w 0xde4657878b065a 0x4cc02c837d009e 0x2c45c78b25057a 0x28cc018836681cb) (w 0x99c0ec40e78956 0x2a41f980a701ce 0x7c09980e50012 0x2c45c78b25057a)))) (q (q (q (w 0x1c404288690be6 0x1c600f80b1164a 0x199c1da84b103d5 0x21633e86090d5e) (w 0x29e3c0881d0f15 0xee419783d913d9 0xd5400f83450f0e 0x2c7428c40e580e2)) (q (w 0xf443c385670f16 0x1e3419487890f26 0x118c3c884430f26 0x1c0a073c0b1057a) (w 0x9ca07fc29f1056 0x2c415e8463003e 0x4344aa8a60821b 0x110407380ff0efe))) (q (q (w 0x118c3c88443164a 0x11745c78581100a 0x2c415e880f073e 0x20940fa807881cf) (w 0x1dfc098829f0096 0x38406480c301ba 0x2c94038813301ce 0x2014231879101ca)) (q (w 0x2c415e880f0742 0x39e1f5843881bb 0x10e420982430fb5 0x3fe05780e70266) (w 0xaf44f3877f0b02 0x2c45c78b2500b2 0x4460f9877c821b 0x144412864103ea)))))) (q (q (q (q (q (w 0x1bfc34481310096 0x5de0fa831882a7 0x1df43c585670af9 0x1f4032806f1686) (w 0x1e340a980db02ee 0x1643c382bd0266 0x1bfc3448b8f164a 0xa040ad867d0d5e)) (q (w 0x1dfc0598791053e 0x54e1dc86090cee 0x307403d8c111719 0xdbc4f6818080f7) (w 0x3c4028847903e6 0x1f401780db0262 0xaf4099806f00f6 0x1465c78b2500b2))) (q (q (w 0x13142a3840b0a51 0x24c446882010cda 0x1443be878d163a 0x54c2e980670f26) (w 0x19f436686f90d8a 0x1e1c1dc84230dfe 0x43415e89e701aa 0x10fc3c0801f0012)) (q (w 0x10e41bb86f307a2 0x1c407280b101ba 0x7c004805901fe 0x1dfc3c08b8f164a) (w 0xaf407280dd13ce 0x30c21f40518162 0xaf407280dd00a2 0x14605887830162)))) (q (q (q (w 0x17e203dc0b10f05 0x4fc3c3407d8b56 0x16bc3bd40dd80e2 0x1dfc11b81610b22) (w 0x25ac197833113ce 0x1b74268853f0a82 0x13441b7852d0e1a 0x1df41df819e81cb)) (q (w 0x3943c580b10ad2 0x1c1446b87910f0e 0x2c43c087890bc6 0x3963c68071055e) (w 0x1e2c01a81ad16d5 0x178c46b87870ac2 0x307404140ff8f12 0x1df41d3830902de))) (q (q (w 0xd429681ad0a76 0x4cc3c584d106de 0x2e3c03087870f02 0x155436f410d964a) (w 0x118440789d5021a 0x37407f80e508ba 0x1e043c485e311ae 0x14403880b1164a)) (q (w 0x30c31a40dd855e 0x1e4c194878c81cb 0xdec1d385550aa6 0x7d441240ff8f22) (w 0x3c4006831f0376 0x1e2c1b784790f06 0x7c221880f01fe 0x1e443c4867d0d8a))))) (q (q (q (q (w 0x3fe0588b8f00b2 0x12c0ac830b018d 0x21c03f826f032a 0x10fc1a2835b01da) (w 0x4cc57683d101fe 0x1c43c3801700a2 0xabc072800900b2 0x2e3c06e8b25003e)) (q (w 0x1f3c3be40ff8162 0x1fc0fa8c1d00ca 0x16405680db010e 0xf4458e87f8821b) (w 0x3844b0413f8f0e 0xbc0188a61027e 0x4c4078804b00fe 0x3fc064877f021a))) (q (q (w 0x2e3c3c4800900b2 0x2c94028801f0266 0x39403880170162 0x1dfa06ec2af01ba) (w 0x2cc0648295105e 0xd9c11387d50bde 0x11419380310de6 0x2c9400f8017004a)) (q (w 0x4cc15e8463171e 0x2df442940258162 0x1dfc417829501a2 0x7c3ea80b30192) (w 0x188c1fc404588c6 0x30c05488ab15da 0x2e3c592801f008a 0x11605882bd08c6)))) (q (q (q (w 0x10ec19680a31955 0x34606180a91156 0x1c406e80450f01 0x1ec40258082808b) (w 0x1dfa070c0590116 0x3fe09980c9021a 0x21c03f804b018d 0x10fc1a2835b027f)) (q (w 0x2402c80e101fe 0x114033858d01ca 0x2c94038801f004a 0x118c3c48781171e) (w 0x2c40998051057a 0x16409f402581ba 0x14e42778270808b 0x21e416b86f70f16))) (q (q (w 0x1ec40e9808300ea 0xf44052826d02b2 0x10ec21f80e9005e 0x14400f813307aa) (w 0x2a40618007004a 0x37605880710f0e 0x5c06e84631a15 0x1e4c03083a3072e)) (q (w 0x22ac03889d5065a 0x118431140dd8916 0x14b420283e481cb 0x1b1446b847708f2) (w 0xe9c29d867d0bc6 0xe3c3c5838306de 0x3c4044800709c2 0x155c0cb40898f0e))))))) (q (q (q (w 0x21e403e80750f26 0x1f6c2f1877f10fe 0x7c099853b03b6 0x1b141d840758162) (w 0xe9c1b4867d0d5e 0x1104197808900ea 0x2843c087870f22 0x4c423180f10146)) (q (w 0xcb406e806101a2 0x2c4099842301ca 0x30c003805100e2 0x2e3c05480251156) (w 0x1d60588b250162 0x16cc10082070369 0xf7c3368b97039a 0x1dfc11b85d711a2))) (q (w 0x122c3a284fd09ea 0x1e442b1878d19f2 0xe43c387811296 0x122c00f80750012) (w 0x5c38c89d50f26 0x2c4592802500e2 0x44c0b10f06 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,126456119214201),(11,121510666362994),(13,1121499123901980838),(15,14429511713),(16,1121499123834781831),(17,76171477238713925323776114),(18,126458267123745),(19,4462672388574142589199974333816865),(20,82209907429036953385967623),(22,117659959230487),(25,72845750544066088493457553),(26,13355960682153648021546),(27,1581239),(31,172627285393419),(33,139104395960353),(34,23021104166694347107885558955610239758879341764744),(35,6494024117452704669832),(36,8117481728719608438817),(37,981886983751221391),(40,118211527262241),(41,47834259308566),(45,128657491894475),(46,616559730283776518244101374091),(49,544997684231725112),(51,1139547609688113266),(52,8117432186374928293921),(56,120410953170977),(57,1540357522304196690),(58,968376184734900257),(60,7084342435913606955041),(61,14428930081),(62,1711436585998639212),(64,1585403418477559840),(66,396184641297983586949361090574),(68,8154433776309117329441),(69,66496713050082214595928203),(73,16979820577),(75,139104395567159),(76,102816082436129),(77,8080597252170094690443),(78,8338914727845095194738),(79,8338910223695779127410),(83,128655343083546),(85,1035933477881298977),(88,14429986849),(91,626472919716927443170583044121),(95,3172948079714691530758),(99,41875144472762850031015848519343939723),(107,93695994037013331371630617),(111,76170960698353014797861020),(112,188588885333560091507798548482867497490140972388065419),(115,972895731307823218),(117,224306345377817),(119,75263159303789047847223432),(121,1711436584052170797),(123,842273747042017394),(124,2139948428184489377798),(133,914332989407846546),(134,34563173464703816282564307340437020727),(135,94909679841768689449713723),(136,792727004046802990),(139,562985689696935962),(140,8855473083357954695207),(141,6457139642003507781767),(142,1558374120105402394),(143,61484056442545548688442607980019204146),(145,32342123342433154566053902),(146,7674638254518985408648),(148,963870386016952423),(149,1441218405574565920),(150,14832279698),(151,15705260107),(154,139104932995244),(155,76473745650164368942637170),(156,34759827421229969580310534),(158,5905784849),(160,986391134678147211),(166,8338914727844826472562),(167,39216931939441972540383522010923368584),(168,222104838832168),(170,9335174029561080242357),(171,53175488817531951890326901203159859232),(175,824258247879999602),(176,13208413748962376736809),(177,1072075721242671580855396352014),(179,9335174026812032729202),(180,1855545174051389472),(181,138553095487520),(182,6125540256393235927987932551790632),(185,1121499123834757255),(186,9187518983037898793074),(189,100617059360889),(190,1121523313090437255),(191,1053963273782313099),(194,1612345298024603689),(199,69521204589650608743833750),(200,11142698173774585741350),(201,9187564045973415370897),(205,71031291813405979613388946),(206,4612203994514123972650),(216,1630361895557357579),(221,136352328237113),(226,8633859946850014077069),(231,4243233078744349106190),(238,76171182140358783877128334),(243,11142342363015744405542),(244,66526628208720),(246,307043890308155370335036063782),(247,12147884065),(248,9150666050924545097760),(255,35737282281489),(257,4612194984013112664081),(258,1842034374364004401),(260,131954281414688),(261,990912328303599755),(263,64987621918987124745617555),(268,1540278906014588953),(269,463901001410535466),(270,72845455256526777952116872),(272,8707921661414691922035),(274,10994750418568285085706),(281,563016481593237611),(287,36272091640008663909163026),(290,828762948898177171),(291,100617462112370),(293,940943845723931660218104897634),(294,4612194984014521827357),(295,102816619585650),(296,828762947018973298),(297,199568944496672),(298,8080516178031825715357),(299,950359589014364275),(300,837768498751094899),(303,193521630511136),(304,1035946124077547667),(306,1017933926738837618),(309,9187559539074112331943),(313,1117024664419754118),(319,11437499272096421175318),(322,9298122869241979469856),(323,131945757794336),(324,824256599686324359),(329,1585333595462623264),(340,292759817054060569),(342,66524815818777),(344,1072111387911702669827462397966),(346,1504264404861640718),(347,55315034689386229911437448),(349,1139547609687761010),(350,12886147105),(355,1925222),(356,842273745229897842),(357,4482848325663525781442146834940040),(362,1134969235685638192),(367,7932937721842857205875),(392,136343804379168),(396,175926222979120),(397,175926222979104),(398,226503757791264),(399,4462667441652123926058495919726737),(400,102816081780769),(402,220457719136328),(404,563016481458937944),(411,12619077197077225750535),(428,66524816015392),(432,1135043459901522009),(433,1135039063197352040),(434,64986551913254707258335368),(435,64987289796530653948436616),(437,8670960626972531286130),(440,1053963273782313164),(441,134155586650226),(442,128657490935890),(447,826975986208353579167042306118),(448,1053962723422060682),(451,563016479982411856),(452,5167644686),(454,2535598340221989594370845293576240),(456,70730241089731879131857010),(457,16980123676),(458,1837662170402979872),(460,130306826453197),(468,990912328974811250),(469,1085473624411078809),(475,1585333595127021600),(481,9298276008673821450354),(482,139104395559032),(486,517972784979566639),(487,3121344),(489,35560581226985126551599508336954441750),(491,1711436585461702685),(493,37783359595007339110342688),(495,68727060914268),(499,846853145309220565352855535686),(502,37480722140570882396266543),(503,120410819158130),(504,120410953375858),(506,64986330538815023928729714),(509,8855274924974552252467),(510,131954280620064),(511,981901281160478835),(512,9335174026259458310258),(518,9187577553474769576146),(519,1139547602573566041),(520,111225787599529898595065903),(522,1139547610090717298),(523,32644945142686766466457614),(524,213858165866511),(525,777458383382388615679209488424),(526,138548934737952),(527,1581114),(528,73752592532275843088703636),(532,100948737433087447025508375),(533,9335174030110031011954),(534,57181517660198),(537,9335169526510470668403),(538,136349642924064),(539,116006866083914),(542,9187577559522083528914),(550,435807790716356108556700885127),(552,136345280970784),(556,36271058496239748084465688),(557,136903762043084),(559,63779392602162),(562,114852565094406983399596061),(564,9150553435097082110009),(565,1585314902959194137),(567,124258908258418),(569,59380809293866),(570,3506368),(573,1747455485533708377),(574,463901001343385614),(576,8117553796211801292946),(577,990912328974418034),(579,990912328102002771),(582,6863017558367844589683),(586,563008783401017429),(587,1072090530805340806644144357408),(589,224306613780509),(593,37480131907821365445066780),(594,12415672352),(596,72544183036792158325964814),(599,8154429269961918849171),(601,72845344589573134576918664),(602,972895731106128019),(603,1441214007527989280),(604,986362543550120025),(606,106115355795602),(607,4243161013453393764378),(609,8855491117552640426016),(611,68727262290027),(612,136354273927283),(613,193520221159456),(614,193519952724000),(618,1017933924591100018),(620,968391028141899890),(622,15436898419),(625,68727060914224),(627,13577938677313427341359),(632,1135039054674198608),(636,1139516820946100369),(644,1414225947687084082),(646,56630687907854),(648,1657454962584068143),(650,4362534944),(651,1121523864993988632),(653,1558295503815794717),(655,13577366650333239771216),(656,33853797224871843798065196),(661,3948067150367910387726),(666,508966135883227168),(673,68725382578205),(676,1892398),(677,508950742720446496),(678,37480722275694266527842348),(679,97863179329587),(680,8634112159971267207218),(685,131957099831405),(687,9335151511563212128460),(696,563016481593196635),(699,1657386792527921232),(700,1139531115805499549),(701,1657386792527724592),(702,9150666050919712956463),(703,68725584298016),(704,132505379938449),(707,37782879758955350617096239),(709,1540297599927115798),(710,1121515066619011186),(711,990912328639144093),(717,1121502421832769696),(718,224306345467980),(719,4464621020978478514208),(722,109412398870107955571154991),(723,56630755123222),(728,12766200861177051578427),(732,309521281802300122541683277873),(735,139104933027954),(736,136905641074802),(738,68724845707293),(739,1139516819067052065),(743,1135041810500321395),(748,4132543599405718667321),(749,1693419988130267224),(751,7584022560),(752,9187464955233519591538),(753,3408064),(754,71334740861516985543000203),(760,9187577545777181294761),(763,14020088509751939129436),(765,208915598835804),(766,208915598770268),(768,105565331071033),(770,1441257441458511904),(772,432),(773,277330306866150151540777033775),(774,13208985781440458965030),(775,68727060299805),(776,100616656707630),(777,13577312604387119996975),(778,145657968840508864789447987494046799118346),(779,1053962721878720659),(780,7261716727097430492021553269448794),(783,213856219643910),(784,4612194984015327526960),(785,65289410557456870878118033),(787,213308745809960),(788,34456525915544702910005266),(789,222652312666118),(790,224851335921670),(791,224853617901608),(792,3449143),(793,4169450593402942259232),(794,1035946121862733938),(795,3547451),(796,9298280541962477576307),(797,3514641),(798,960732746783178471124440047654),(800,1441214007528063023),(802,1121496924475826326),(803,3318049),(804,216057524879400),(805,463903200903553035),(806,220455571390504),(807,216059672625224),(808,842266599142613106),(809,1139547609419415666),(810,11437373171306787553299),(811,1657463217445486696),(812,3186987),(813,79724190720046),(815,2398292928205697630240),(819,3547439),(820,9334894775044410531954),(821,3186995),(822,62129386946608),(823,168776242905094),(827,3547447),(828,36270136028414079079350296),(830,428),(831,3959832602),(832,3984978645767281827866),(833,3416379),(834,1693419988129865753),(837,66526292607008),(839,3547457),(840,91277847448039477437923375),(842,3219787),(844,3318099),(845,222656742391880),(846,224306009833544),(848,826975986097646090927729082438),(849,50033148305437),(851,563012082002829344),(854,61057211016662830317445259),(855,3514703),(856,792729752825872427),(857,68725584363552),(859,123617277250579846629040160),(860,3449175),(861,13355929156955920621615),(862,3514711),(864,13356005721448725102666),(865,3416411),(866,3514715),(868,16644243545),(869,842271545871089778),(871,9187451427393482580082),(872,986406529451376754),(873,126455515504777),(874,6174736416),(875,8670811988389457387634),(877,4237642543515028428393852329292736487647207468),(878,3449191),(881,30790016974870),(883,3383659),(884,108203325485551235583762519),(885,3481963),(886,1139547610761887858),(888,842273746773524594),(890,37480832969660159670714408),(893,13651396827605965365330),(894,563012083009585200),(895,413),(896,1099002566443196530),(897,66528238829624),(898,3416435),(899,3449203),(902,420),(905,416),(906,424),(907,124259646742642),(910,986407080079966322),(911,9335174018015335997554),(912,4362469408),(914,986399381619105906),(915,517970588104065111),(917,123624471480745502536106009),(918,990912325082046578),(920,1017933926738862194),(922,9335174021861613166706),(924,5906235424),(926,1121520564580032626),(927,6899902034917157068915),(928,569508639874179046496250486899),(929,8634062633022300176498),(931,359),(933,102814740209692),(935,16443482227),(936,517972787932479526),(937,63779392733266),(938,1139547610090455154),(939,986407080079450226),(940,1099002568590942322),(941,6174670880),(943,842274297670066290),(944,136353804386393),(945,842274297670320242),(947,842273192118280246),(950,623996741834566266351730892914),(954,9335174027361318928498),(955,986406529921523826),(967,35737819152409),(970,1504264404861640778),(971,986406526230118514),(973,990463861641951598581708652594),(976,109412398870107956040917039),(979,4966629390),(981,58827831918639),(982,76473745650164369412464754),(984,1135012671697354929),(986,1121520564311597170),(988,623997044287575753677247668339),(989,50033148035101),(994,517972787932512298),(997,26391433527334),(998,968374537346556018),(999,463901001410535438),(1000,3959767066),(1001,292759817121169425),(1003,4243233078744013266991),(1005,63225878470682),(1006,37481165033591828967522336),(1007,837770698042949747),(1009,76473745650164369412382834),(1016,986399382491603083),(1019,66527433523256),(1023,842273747041992818),(1025,70730241085215083955568755),(1027,1139547610493419634),(1028,76473745654662473360932978),(1030,1711436585461702747),(1031,119311441690777),(1032,58830449360938),(1033,981904029939548275),(1034,1711436585663029293),(1035,1121520566325100658),(1037,9335174016363585175666),(1038,58827831894042),(1039,16107307089),(1040,3481959),(1041,986407080079573106),(1042,4362534960),(1043,1103484175300837491),(1046,1121530463204606041),(1048,517973337956999210),(1049,11142297321521979711530),(1050,8389558380),(1051,109416420787241579843117103),(1059,1414189110826254383),(1060,11437526296992653131814),(1061,1711436585998581813),(1069,12953297020),(1071,3514721),(1072,136901614207129),(1073,3481935),(1080,707150362641645626),(1081,3099395317540793450536),(1082,3481903),(1085,139103053766856),(1087,3416445),(1088,1121530462063755417),(1093,842269349062525062),(1107,128650578813027),(1111,842274297670213779),(1112,3481969),(1114,1918659564040838266886),(1115,32340684347767820887670790),(1116,13208332681418425950255),(1117,138555109056627),(1125,65288783458239154064924822),(1131,3416427),(1134,1950117466483343407),(1135,186372858675272),(1136,1612416766616289350),(1141,981890282352779328),(1142,8634112159971199967296),(1143,9187577558973267247304),(1148,106115221422129),(1150,1859759),(1151,138555110105300),(1152,100616656593031),(1163,136905573990569),(1164,120410617782426),(1171,68725584314442),(1172,1441220604597829664),(1176,1657386792527601711),(1177,193521630543904),(1179,136902151184556),(1180,202317723697256),(1183,193522167259168),(1186,1035925232752582790),(1189,68727597850716),(1195,68723839205408),(1196,132504104632497),(1200,1035946675981140168),(1203,8486331036855090659496),(1204,1540287703315832914),(1210,9664061455),(1223,9187514494833447813320),(1224,1121530461929537689),(1225,986403780672577675),(1234,195164521971718),(1245,1666466560019808338),(1249,37783396502006285545832488),(1250,1657393389933256808),(1256,34457559077345613054541842),(1257,7584055384),(1258,139103053611165),(1260,132503232192657),(1267,972895730301067417),(1268,183624683593798),(1270,1892458),(1271,136902150955153),(1272,100957481266341228285886534),(1274,61147003124512628533347499552801423432),(1276,1630361895557636173),(1277,198465338834984),(1279,208915598835803),(1283,544971292731113504),(1295,1925166),(1298,1666466566462398514),(1304,12987377111140561559665),(1305,121510733349021),(1309,1585335794150318160),(1310,136903761952921),(1311,1121502421899804825),(1316,75264155639668449299849369),(1325,65288746528717261354746001),(1326,1062978719843696715),(1328,16979919005),(1337,53199119357155448965939336),(1342,986399382491603098),(1343,13651153627726985224245),(1345,1711436585998639196),(1346,139101174333608),(1347,16980123816),(1352,121510599155912),(1362,1121523315305160857),(1363,1121530463137489065),(1370,1139547609419407541),(1374,12987070839973459787793),(1379,11806479223652350337056),(1380,1747432393037717551),(1382,1819489987075645487),(1383,102816485294234),(1388,12953387165),(1392,10470162465),(1404,31131758528153741401669642),(1405,164380478373928),(1408,11437499272096421175334),(1412,1414162722278776874),(1422,16913219677),(1426,12886179873),(1430,15435751495),(1431,824256600088977543),(1440,1504261105521393734),(1441,1504261105521393678),(1443,968374537145409671),(1447,1121502421899878560),(1452,96217066512527),(1454,788223404620783751),(1455,9187577558973266985127),(1457,35737886392352),(1461,1974318),(1466,13208337187767973240879),(1470,1049465171511795922),(1479,12886081569),(1483,562985691509047338),(1484,1504258906229432337),(1493,563012083009683488),(1498,1098979471732318311),(1501,968375087236792473),(1504,106113677795356),(1505,842273747646120104),(1514,515037464498629473723766415502),(1521,118209782145048),(1522,131951059410991),(1528,101716906573991),(1530,139104932995265),(1532,66526628151328),(1548,222659493994568),(1550,98967926202513),(1551,224308761436232),(1552,6863017558368784269427),(1561,138548935262240),(1564,106114617417881),(1570,1837535174393954376),(1574,563012080190742560),(1576,891425031574052344718489354278),(1577,11437526291494759424041),(1580,61479310120983581885907971940762877992),(1582,950361788171845811),(1586,72845455256526777952116878),(1590,62126769430560),(1591,193528878473248),(1593,1121523314298642585),(1601,102816418168989),(1602,13208332681419566800943),(1606,16980074664),(1609,136352328237088),(1610,131954280898624),(1614,139104932995229),(1622,9187564034979037544632),(1626,9187564034427402395801),(1628,62870046285209169762017416),(1630,100615582834826),(1634,12550733981),(1637,886437612163515885524823236655),(1638,4888602995389537308849468972605580),(1641,111829881506892948957519927),(1643,124259109585010),(1645,13356496611058255355951),(1649,108203104088588605979025455),(1652,93698613726899766747914287),(1660,1966161),(1665,10201079841),(1667,10470228001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569669 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ea050c2c51491 0x29841ff804501b6 0x1f6c078808b015e 0x4cc55280a10efe) (w 0x243c0805100e2 0x2e3c592801f00ea 0x28601280b10112 0x9fc07a8013017d)) (q (w 0x8dc14f87db1092 0x354211877f00f6 0x1d400480390f02 0x1e1c3048677003e) (w 0x2984070401380e2 0xffc05780e904da 0x4cc0648a5b0876 0x2e3c592805100e2))) (q (q (w 0x2c400f80750012 0x4c3c8407b8112 0x39a009c07b0142 0x85c3be407b8842) (w 0x14ec0ee80a18d02 0x3a403d832d074e 0x5641b7827504da 0xc40ea878b14c2)) (q (w 0x1fc0418567005e 0x4c402480f10096 0x1e1c3c080510266 0x2402c802500e2) (w 0x2e3c592801f00ea 0x4e00980890162 0x1e2c25483bf0245 0x29843be85670446)))) (q (q (q (w 0x1140fa8c1d00ca 0x4cc06d808700fe 0x1c43c3878100a2 0x1d40048059004a) (w 0x2b40448b8f003e 0x1160588b250026 0xbc043819501d9 0x76c2f2808280f7)) (q (w 0x1ec53081590f62 0x11421f833d065a 0x16401280510266 0x2e3c00f80750012) (w 0x4c05780ad0112 0x1e4a009c0b1164a 0x2c9424589d51506 0x14ec2aa8cda808b))) (q (q (w 0x1141d3831f018e 0x1e042f188d710fe 0x1165c78b2500b2 0x1e2c29d81f5082d) (w 0x5c2b383a7063e 0x1bc025877d008a 0x940288065009e 0xcb403887870f02)) (q (w 0x118c3c8845d08c2 0x7c03a800900b2 0x2c40098b8f164a 0x14ec050855c8097) (w 0x1e2c07883a706de 0x5c2b3808b0092 0x2e3c59280590f0e 0xf3c03e406f8162))))) (q (q (q (q (w 0xe9a03ec0b10a76 0x2e3c59280590092 0x15ac022877c8093 0x1f40248a910242) (w 0x754530879300de 0x1fc041802f01c6 0xcb43c880590096 0x2e3c3c087870012)) (q (w 0x11742308463164a 0x2c409980750026 0x940288071003e 0x32e2009c0b1057a) (w 0x240188777009e 0x1b4448c84af1466 0x4cc08283f10906 0x2e3c59282bd003e))) (q (q (w 0xfd2012c0130162 0x2436580fd0152 0x2c9415e8013003e 0x70c17540318162) (w 0x4c59280310202 0xc5c0a140458162 0x19dc32e827d0c8e 0x11f430481cb036e)) (q (w 0x1943c481650f9e 0x1ab402b85670efa 0x1dc08982bd01aa 0x2e3c59280590072) (w 0x10dc21c40398a4a 0x203c196807f06aa 0xe41b4837b009e 0x56401780450456)))) (q (q (q (w 0xbf417c82f50f26 0x1e1c15e82d90266 0x70c5c78059004a 0xc408086d70efe) (w 0xe600980b1164a 0xe4057801700d1 0xc40098025057a 0x1e2201cc0b1164a)) (q (w 0xcb43e7814f067a 0xe9c0fa8199101e 0x3dc3bf8133010e 0x2bc03286ad0efa) (w 0xbd40ac802f00d2 0x9402b801705f2 0x2c9401880590202 0x2c45c782bd0026))) (q (q (w 0x1aa443f880c808b 0x157402283b91686 0xe43c587870f1a 0xbf43c982f900ca) (w 0x164080802500ae 0x2c940098b8f0062 0x88c04340458162 0x56401780450b02)) (q (w 0x1a417c82f5015e 0x9415e8133002e 0x2c9401880590026 0x1e4a022c0b1171e) (w 0x1e3417e8b1d0c42 0x1fc0fa82230772 0x1340ac802f008e 0xe43c58025037a)))))) (q (q (q (q (q (w 0xc45c7805905ea 0x4c05882bd164a 0x16c03f40498266 0x1140278c83005e) (w 0x16401c82f50092 0x4c09980250062 0x2c45c78b25057a 0x2c9417c8012804b)) (q (w 0x88c25940318162 0x1e1c29d85708073 0x8cc3c5809b0442 0x203c3c880390f1a) (w 0x94099846108c6 0xc40ac802f0202 0xbf43c98b8f057a 0x1160588b250026))) (q (q (w 0x1e2c110853b1069 0x1e42024c5ab0466 0x1e340128049122e 0x56415e802f0072) (w 0x4cc5928b8f0062 0x32452d40398162 0xcac2e780388093 0x1a201cc0250f26)) (q (w 0xaf43a785cf015e 0x1322025cb2505fa 0xbc099806901de 0x1e22027cb8f057a) (w 0xd5419e807b021a 0x13c057832d0efe 0x11401c87930092 0x94018815905fa)))) (q (q (q (w 0xaf459282f5171e 0x12605881330026 0x9c4a584910f0d 0x9e058878d004a) (w 0x9c3c882d30be1 0x4b419680490066 0xe4025804f015e 0x2e3c17e8793008a)) (q (w 0xbd40ac8007004a 0x4c05882bd164a 0xbf416a40078062 0x7d411183b90f1a) (w 0x134023878b00fe 0x56401780070386 0xaf4009813305ea 0xc40588b8f164a))) (q (q (w 0xd940ca82ca800f 0xbd40988159005e 0x2407e80c30152 0x4c00f8133000e) (w 0x2c45c78b25057a 0x92410740078062 0x188c017832d02b2 0xd9c07e80c30152)) (q (w 0x1640308009101e 0x2c945c78031000e 0x7c0588133057a 0x155437640078026) (w 0x7e26085fc8027 0x15da012c9c30aee 0x941e381e90bea 0x1be438882a10bb6))))) (q (q (q (q (w 0x1c4c37f87f710fe 0x9e416d40258892 0x1064313863d034a 0xc5c14d829702c6) (w 0x3cc19240278cce 0xc615986790cf6 0xc601882630bf5 0x167421783490999)) (q (w 0x1d42019c49d183e 0x1df2007c00f0022 0x106456440118372 0x201c289887a8073) (w 0x133c470404580ce 0xa0c115854e808f 0x3212024c165190a 0xfbc40b404b8e8e))) (q (q (w 0x1e243938786809f 0x237c1f340518f0a 0x218c4f48499077a 0x1c5436a87390d72) (w 0xebc36040578e1a 0x6ec2cf878c80b3 0x121a02dc7830f22 0xf1c39c40618916)) (q (w 0x1e0c0ff873280d3 0x1c6564872080df 0x55a03ac6050f19 0x1c4c34186ff0d12) (w 0x1ee22487dc80ef 0x1ce2012c4ff0049 0x33e420e407d903e 0x1e0c0dd892880ff)))) (q (q (q (w 0xf6c3c140838f26 0x2260fb8496810f 0x1832045c9a509ad 0x2244ab40a182ca) (w 0x127426540898c12 0x3ac1ca40a38776 0x2a605182a50c5e 0x51402f8ccd18c9)) (q (w 0x2b60bf800880bf 0x2be1f884ad0e5a 0x16a429784cf06e5 0x2c60d488150a8a) (w 0x1df205fc2df0019 0x114c4fa40c38d62 0x27d2063c6f9089e 0x177c499893f089e))) (q (q (w 0x8ec57c40d1877e 0x2fe05f877c81b7 0x3760d485450a5d 0x32070c48b1295) (w 0x122c1b540e3819a 0x39612f89330886 0x1bfc2ef80c717f1 0xd4c28f89f0818f)) (q (w 0x39e34a864f0696 0x19a065c0cb0c69 0x112009c01308b6 0x40c04d40e98e3e) (w 0x3ae1f4898e8137 0x110c24587570159 0xfc42ef893301ca 0x16fc38f843c81e7))))))) (q (q (q (q (q (q (w 0x1c7c20640fd87e2 0x26ea07fc3f10b7e 0x4064b088ef07a2 0xf442af83990c0d) (w 0x4362c885950b52 0x562090c5c11321 0x84410a820d03de 0x24a091c1330646)) (q (w 0x16a422f4093895a 0x114c034413187a2 0x1c012878480d3 0x4fe11887aa804b) (w 0x50e3c985630ab5 0x53e40f87bb0725 0x1d5420a80a50979 0x1e3455e8792814b))) (q (q (w 0x15320a9c7870e66 0x19b42bd81cd06a6 0x24dc19181f505b6 0x17cc18280c70f22) (w 0x1d6c20486090c6e 0x232c56c41578bbe 0xa5406c83230e9a 0x5941418b010166)) (q (w 0x1e0411b85690efa 0x107422186090cee 0x33e42ef86f902ae 0x1e243c682370dfe) (w 0xdfa06cc5250f02 0x11141df8933066a 0x11242ef4157888e 0x159c2b080d882c7)))) (q (q (q (w 0x5be67c845081b3 0x12d20bbccf902d5 0x1504317418187e6 0x102449c869d0b5e) (w 0x1a40b089f90b22 0x229c2ef893309fe 0x1e243c68791046e 0x1be433e885f0f02)) (q (w 0x1c3438386dd0dfe 0x1e2c034c71311ae 0x4e20c6c0d90307 0x1e1415a8447001e) (w 0x16542d483d1081a 0x110c0d889f90b22 0x8dc2ef8933114e 0x1abc3c087890f1a))) (q (q (w 0x1c34383867d10be 0x63409cc71311ae 0x1a20c6c0d90f16 0x15ac28440698272) (w 0x65611b86090c6e 0x1e2c0c681978f02 0xc1c261418d81b2 0x8dc2b285088333)) (q (w 0x1e2c30486370f02 0x1e1a06cc18d01b2 0x217c248878501ca 0x19f43ad80c70d16) (w 0x1e3429289ed0f12 0x55c3c2418d99f2 0x5dc2bf819f81ca 0x110c24580670f26))))) (q (q (q (q (w 0x177c3ad86af10be 0x33e40c687910cfa 0x14944f687890f1a 0x6362b080d900cf) (w 0x4de5438137169d 0x22c05d804900a5 0xcd4642864b0caa 0x182433b852502ca)) (q (w 0x42a0d4c70d0dba 0x120c1d480af0302 0x1b2425c848b0f0a 0x177c3ad868b0886) (w 0x2dc3a640af8f22 0xa5416884430f0a 0x13b42f4804501d2 0x2bc05285bf026e))) (q (q (w 0x3640c6878d19f2 0x54205bc18d0332 0x175460c884b102a 0x24fc499853d0a16) (w 0x1e443c986570bbe 0x1be433e885f0f1a 0x2dc3c586ff0e36 0xf4c3c240e9831a)) (q (w 0x1e2404e8937005a 0x15ac47e83031872 0x27bc39982030efa 0x33e43c9824d0eca) (w 0x3a401b87810f1a 0x63405b878b01b2 0x2c745d58792805b 0x634016878b0f1a)))) (q (q (q (w 0xeac542402d816e 0xdc3c887890252 0xdc04e80b797ea 0x3a62b184db012e) (w 0x1e1c097851b0725 0x3a433e86c50f02 0x28fc2c6895881d3 0x110c224874d0f22)) (q (w 0x1e1459680570432 0x11b42b184db013a 0x42e33e86bd006e 0x27444f782930f21) (w 0xf0420180f50e66 0x16c41ba811d069e 0x1e1c58e857f0d66 0x1b1442f80a30216))) (q (q (w 0x3a43c087930cfa 0xb606c818d005a 0x3662ef840f0eb5 0x2c2443940af815e) (w 0x10241a981fd03f2 0x13c42718637093a 0x6b430485df0eb6 0x1e0405787930f1a)) (q (w 0x94c2d240af8f1a 0x130c1838793163a 0x1e3467c80af0f0e 0x1dfa057c7810f16) (w 0x15a016c037005a 0x12842fe40578d66 0x1e4406382c681d3 0x17cc2928cf90f1a)))))) (q (q (q (q (q (w 0x2204098848081eb 0x134c2ca410b8302 0x1a6c35086d9084a 0x42c3c28157088e) (w 0x127c3c380f505a2 0x110c0a387650f76 0x1c1c33e885f0d5e 0x1d6c204848b0e1a)) (q (w 0x14943c685df19f2 0x128c5f2816881eb 0x42e3c681130292 0x117c13f82630b79) (w 0x10e421f83d10166 0xc943508709065e 0x8dc0858765093e 0x19f435784430dfe))) (q (q (w 0x1d6c20486090cee 0x53a085c78d0bbe 0x1df408587bb1782 0x115422b87850ad2) (w 0x17cc07a874d0896 0x177c3c0823719f2 0xcea07ac5250f1a 0x2f944ba80290f9e)) (q (w 0x15a434f86a10efa 0x39c399844b08aa 0x15fc24e81490e9a 0x3d43c9841d1462) (w 0x1abc31d802d0a4a 0x1bfc37c867d10be 0x177c67c875b0812 0x65c03440298f1a)))) (q (q (q (w 0x19c014c0290f16 0x2740a384c280cf 0x1ec3ee87850d92 0xa401680370be6) (w 0x1e44033878d09b6 0xf5c5e040698f12 0x1c6c034879306c6 0x1e443c486ff09fe)) (q (w 0x19c3c5802d0f1a 0x1df403380ae80d3 0x1a601480690ad6 0x1ee3aa8c5d0829) (w 0x136c2b580af0ef9 0x19c01b830100f6 0x1e12034c02900d2 0x39e23580af813a))) (q (q (w 0x1d340a4881f02a6 0x1e4c1eb8a310eca 0x217c38d80370f1a 0x3d626d867d0dfe) (w 0x42e3c68cf90499 0x1e4c3c682030a91 0x42c3b281490e66 0x1a407a87810f26)) (q (w 0x19c3c58029005a 0x2daa033c5610053 0x1e1c04e8069879a 0xf0422887bb0f0a) (w 0x52c0a387330eca 0x136c3c5802d006e 0xa45fa80670f02 0x1e1c1e6810e813b))))) (q (q (q (q (w 0x1d942b284930efa 0x122c2d487330292 0x2040948685027a 0xf1404e874d0d92) (w 0xb401b809717ea 0x1e243c0878b0052 0x182431b867d10be 0x27603386ff0e22)) (q (w 0x3d60a581471865 0x39e01b80e702d5 0x128422580af0b61 0x1ccc0a487650a86) (w 0x1d3403480e70782 0x217c04e879301ea 0xdc3c0867d0d8a 0x136c3c58029005a))) (q (q (w 0xa6014856300ce 0xb65f289750f9d 0x1df2033c53b14b9 0x5c43be406982f2) (w 0x2be0e0877c813b 0x1df2073c2130ef9 0x77c3a040f58e7e 0x43e5ae877c8217)) (q (w 0x1df2094cb2f0ef9 0x77c4b34131968e 0x4f60ef8944826f 0x7120a3c1df0da5) (w 0x77c130414983be 0x53e0ef86168297 0x1df20a0c1410ef9 0x2d643be40998132)))) (q (q (q (w 0x55e226877c82a7 0x63a0b4cc1d0ef9 0xf0c3be417183be 0x636334877c82f3) (w 0x1df20bdc17b0ef9 0xc843be418f9116 0x46e08d877c832f 0x1df2091c1230ef9)) (q (w 0x1c3c241998b36 0x6de0128792836b 0x1b7414a80a10245 0x1c3c6870d00c6) (w 0xa40da87910f12 0xc1c2e38d068143 0x158405041b98052 0xc1449b8122837b))) (q (q (w 0xa5427c874c8383 0x1e0458080d7005a 0x10b2016c78902ca 0xc142678937176a) (w 0x59401685bf02ce 0x19dc3c480370382 0x1e340de80290c12 0x18b460f8030805b)) (q (w 0x2c0432a85030a02 0x48c0b28b7500da 0x28ec01e874d05a2 0x33e415a87950432) (w 0x174c3c48315165a 0x19dc37f871b0d9a 0x1c3436e86b90c12 0x1e340da867d0d5e)))))))) (q (q (q (q (q (q (q (w 0x6a450f40318f26 0x1e243c0802d0062 0x15840de8029036a 0x4cc04b80b6805b) (w 0xc601480a1000e 0x18b40e88c1f0bf9 0x2c242828507116a 0x6b43488b750c96)) (q (w 0x162c04780bb16d6 0x1e24018879300e6 0x199c37f871b0f16 0x1b7435c86090c6e) (w 0x11243c0802d0e1a 0x28401481b50f22 0x48c47c86908063 0x2cb410c874d05a2))) (q (q (w 0x1c3433386b90062 0x1e24016878b0c12 0xa40da81330f02 0xb2018c567005b) (w 0xf343c540a18a92 0x35e2f9885a816f 0x33e2053c115014d 0x1d9405381e90ac6)) (q (w 0x1e4401681b501ae 0x29e01480a10062 0x2c6058822b0f55 0x2c436d85630f19) (w 0x1e2c27080a70f26 0x235c37f871b0df2 0xc405b87910e26 0x29e01680a10f02)))) (q (q (q (w 0x1dd418384671a0d 0x11426786bb0a76 0x1e040168195014a 0xa438988d70f16) (w 0x158c4f784e68053 0x1e4c0a180e90eca 0x1bfc38d86f90052 0xb405380310142)) (q (w 0x6e40a184728053 0x1e2c0d680290f0e 0x28401687810062 0x31a014c0370efe) (w 0x1e3467c8063036a 0x6ec3c487910a4a 0x15842f982770052 0x1e0c0db8514805b))) (q (q (w 0x15843c640318052 0x6ec01680310143 0xa413b87910f12 0xc632a8026805b) (w 0x29613b80291925 0x17bc2f58a2516f9 0xc2c2c6881a814f 0x4c07f80168163)) (q (w 0x5e07884848027 0x10a414a80a70f09 0x24cc13e82830886 0x325411b81650bbe) (w 0xa43d487bf0f86 0x182433b86ff0d9a 0x1c34383867d0d5e 0x29a06bcc6d018f))))) (q (q (q (q (w 0x2ec30f40a788c6 0x1d7405387850caa 0x18f43258295053a 0x4641fd8b010506) (w 0x31c06b87e70f66 0x182433b866704ee 0x1efa063c70d0e0e 0x35e01487a90352)) (q (w 0x1e1406b8c6d1995 0x31c0b384cf0026 0x287c38686dd04ee 0x33a43c44013805a) (w 0xb6c0d28c58818f 0x3fe014878281d3 0x68c49880670f29 0x19e10084dd1066))) (q (q (w 0x190414d829701d1 0x149403387af046e 0x6d42f9802d0ba6 0x4640188b0080cf) (w 0x9dc07f80670f66 0x199c37f86f90d12 0x1abc30486370cee 0x287c38687070cfa)) (q (w 0x6d2018c013036a 0x119c4ea404b8096 0x340c29d80b10dda 0xa402580ab1262) (w 0x6d406b86ff0df2 0xb413b8167099e 0xc40b384cf1996 0x1c3436e8013036a)))) (q (q (q (w 0x4e0168277143e 0x1e4a016c02907f9 0x4c29280ff00ee 0x31343c940318f02) (w 0x4c025c0ff0f1a 0x9c07f40318062 0x1e0406381650caa 0x19dc01881b50f12)) (q (w 0x9e50f86090c6e 0x1fb43fd819f0bbd 0x1abc37f86cd0a4a 0x1e12018c46d0cfa) (w 0x81435380e50066 0xa5c20d827b0f1a 0xc44ab8929030e 0x1bfc36686890a4a))) (q (q (w 0x19f435e86090c6e 0x3fc013801302ee 0x4e009804b0f02 0x9c3c481a90f01) (w 0x4e50f8013036a 0x9e51e81211959 0x116c31c80eb0659 0x3ec00086428063)) (q (w 0x19fc01f80b90176 0xce30486370dc6 0x16a009c5610025 0x4a01fc7910892) (w 0x58c3e140138ace 0xd2c4f8404b8f8e 0x60a02dc6a50d3a 0x4e43c540678026)))))) (q (q (q (q (q (w 0x602033c0670026 0xc5c019407788c6 0x16cc3c1878d071a 0x13442c88cd30b56) (w 0x6d411b870d0e0e 0x1e4c049810c8157 0x44c66987870156 0x1e0459284d1046e)) (q (w 0x19c0da878b0f12 0x4c38687070052 0x1fcc06887e480cf 0x1bfc37c86cd0fde) (w 0x16541b480608127 0x1f0447686c11266 0x1bfc36687c90f86 0x1c4c46b870d0e0e))) (q (q (w 0xecc2b9872080c3 0x101c1f086150076 0x19f435785950b22 0x150401a870d0e0e) (w 0x235c1b7852d0a7e 0x8e43cd40ab8e26 0x19a058c8b70c9a 0xd4c60f40678a92)) (q (w 0x346100831c818f 0x19c3c08013016d 0x1d54133807a80cf 0x136a03dc06704ee) (w 0x1bb205bc07b0a92 0x1a3429d885f18de 0x18a06bc4b70a6a 0x6d43c487910376)))) (q (q (q (w 0x1e34052802904ee 0x6ec32040638a92 0x1bfc34482770f06 0x18e3c6802900c6) (w 0x2de0318013016d 0x35e3c180d70f19 0xdbc22180450f79 0x1f2a022c7c313a6)) (q (w 0x1141f6831904f2 0x1bb42458847045a 0x235c35d853b0716 0x1c4c40886890c6e) (w 0x1e2c0d686ff0c12 0x1ec26784db016e 0x4c01485f300c6 0x1e4c022c78100ce))) (q (q (w 0x15cc02d873880f7 0xf6c24c8491093a 0x174c35385b9040a 0x1e3433e86af12ae) (w 0x18c0338515052e 0xca02dc0ff00f6 0x1bf418b85b9045a 0x14f41ef84c10922)) (q (w 0x1e4c3c681b50276 0x11403185d30f16 0x3fc00980670f02 0xf6c3c5403380b6) (w 0xca022c7930f1a 0x5c097405b96d6 0x14ec298881d06d2 0x112438185a90c0e))))) (q (q (q (q (w 0x6ec05281b50086 0x1e040d6879104ee 0x16c3c585e311ae 0x5e00980290066) (w 0x20ca031c9fb0a1d 0x10aa033c1a703ee 0x25c09a407b81fa 0x5e00b8033014b)) (q (w 0x2c2423e82350071 0x1e4c3c48587172e 0x16c0d686090c6e 0x5c3c580ff0f02) (w 0x6243e540138026 0x5e150815d0fee 0x148434c834d07cd 0x4a01cc1f7159a))) (q (q (w 0x2982009c0330ac6 0x1dfa019c5bf154e 0x8042a5405b8026 0xb60168a1e816f) (w 0x5bc2a480bf0f09 0x1cac34e40bf8f22 0x27e4080834708b2 0x1e2c3c68789114e)) (q (w 0x1bfc34484230ba6 0x1c142a484090886 0x177c3ad854b11ae 0x1e341df80290bc6) (w 0xb402d80ff017e 0x1d440ad8c2081cb 0x1d343c48b2d058a 0x110c2258ab50a92)))) (q (q (q (w 0x1e3407287850bbe 0x16c01680bf0f16 0x13c435b80c6817f 0x1e343c983bf0bbe) (w 0x1e4c2ad8bab0c66 0x1e341df878b017e 0xefc05b802d01fe 0x1e1a05bc0ff0f1a)) (q (w 0x279c411832f1682 0x110c22b86c917c6 0xefc33e85df0d5e 0x1e4434587850f22) (w 0xb43c580b700b6 0x11202dc78d077e 0x174c3c683bf01b2 0xb4014878300b6))) (q (q (w 0x1d443c5402d816e 0x16e14a831a808b 0x55c50f81c70221 0xc0a9816902f6) (w 0x31401582b7000a 0x15f409980130efe 0x2c945c78cf904e6 0xb4009877f057a)) (q (w 0x2de01487910f06 0x142c0b682a71049 0x24c40d6866d0a82 0x22c443a85490402) (w 0x33e42b3878b0e2a 0x1e0c3c087910026 0x1e3405b84e10052 0x209c41685a6816f))))))) (q (q (q (q (q (q (w 0xa2c24684fd0166 0x13440ad84e50522 0xb1450f878b0ea2 0x1c544108335057a) (w 0x2dc0da80290f12 0x2fe009802d0efe 0x31e06280690521 0x194c3f1805d0521)) (q (w 0x4c3bf82c50f5a 0x2e5c0b480c281cb 0x196c145822b048e 0x1e4c26385a916be) (w 0x1e04004865b01ca 0x1e2c15e82c5018e 0xb4009877f143e 0x3fc05f82510052))) (q (q (w 0x1dfc01482bd058a 0x2fe05b8013005a 0x1e2061c15b0fbd 0x21203cc147027a) (w 0x56c0a3807900ca 0x6d43c483350266 0x11c4244878680f3 0x14c1e8867f01e2)) (q (w 0xa4414580b30456 0x6d419a82bd058a 0x144429c408586d2 0x68c0d684cf0f16) (w 0xcd43c0819109d6 0x11ba072c1b50052 0x110c1e885ef008e 0xa3c05985a700a6)))) (q (q (q (w 0x11e38a8821066a 0xda4072815b0109 0x208405f80ff0f2a 0x1c54458887510c6) (w 0x6d401487810f12 0x2dc009802d0efe 0x2160148b8e80a7 0x152402940b3805a)) (q (w 0x14a05fc0b30f1a 0x3963c680b30ace 0x1e2c0d680c30321 0xaf4162878101ca) (w 0x21d405f80130efe 0xa4016878d0e2a 0x237437740c3816e 0x1e043c584cf0d76))) (q (q (w 0x1be44e240e98456 0x13f43c385a50dce 0xd0c19684fb0136 0x240748c730242) (w 0x1c148828b0182 0x5f405f82c50f02 0x1e4c072878b0a7a 0x14c59280c30066)) (q (w 0x1dfc15e80b30f1a 0xb401480b70026 0x17b42d485f68183 0x121428984670916) (w 0x135400481030fe2 0x14c4267878706d2 0x235c43f87a10b4a 0x3040ad81910cc2))))) (q (q (q (q (w 0x3943c581ad0a7a 0x2fc162878102fa 0x2c9406180330f26 0xaf4059878d00a6) (w 0xa405b80130efe 0x42c539402d805a 0xb44ec828902b2 0x31415b800504b2)) (q (w 0x2dac009877f0056 0xb4009877f001a 0x13643c240338f22 0xb41dc85810d16) (w 0x874480815880a7 0x31415b803300a6 0x1e44016800d0056 0xb2015c0130efe))) (q (q (w 0x10d401580338ac6 0x1e0a015c0290f06 0xac0a28029086a 0x14e5b5802c8057) (w 0xac029802900dd 0x1b541dd8c448057 0x18bc49f849b17f2 0x217c15382ab03ee)) (q (w 0x1e4423a85150e42 0xac3b280290f06 0x1043e8402b80a6 0x40d5806b0a1a) (w 0x25a404780bd0c7e 0xa423a85a70d7a 0x112400581b50026 0x4c3bf8791001a)))) (q (q (q (w 0x14c01581b50f02 0xac15e80d50f12 0xa42000c0330052 0xb142318cb502e2) (w 0x1eac12e86f48017 0x14540c2853306da 0x1e2c4538837035a 0x17cc09a85610392)) (q (w 0x1e0c3c0802d0ade 0xa42f188d70f12 0x2a015c7151042 0x2a2005c74d17c6) (w 0x1064ab892903ee 0x1043c9802b00f5 0x1bfc154885f0d12 0x2c014878308ea))) (q (q (w 0x4009877f00a6 0x6c406d400b805a 0x4fc3d587510083 0x7dc2b0878b114e) (w 0xb4015879312ae 0x178c46b87830f02 0x459680530052 0xae00587850f12)) (q (w 0x64c2b0887b0b61 0xaec2ac830b0916 0x1e04000802d026a 0x11142ec84e880df) (w 0x15c49480a303c2 0x1bc3c989570112 0x14c5cc87330056 0x1e04016856f0026)))))) (q (q (q (q (q (w 0x1e1459687890f06 0x1b0c37f86cd0d12 0x208443180290bc6 0x2e019800b0e2a) (w 0x1eaa015c5610059 0x1d4409f80dd0082 0x1e4c015878b114e 0x1e040168b25193a)) (q (w 0x178c46b8b2d0f12 0x400581b50052 0xce016856300a6 0x492020c0431011) (w 0x244ec8019003a 0x26c26a87b5008e 0x1dfc15e82c5036a 0xf2c59283270026))) (q (q (w 0x660148085005a 0x1e1c4ff8495047d 0x1eac11580910032 0xac3c584db103a) (w 0x1e245b586ff0e36 0xc9c02087930ac6 0x1e0416280270242 0x6d43bf8033057a)) (q (w 0xa400085d30016 0x2b32000c02d0026 0xb64000400b8d36 0x6617980008027) (w 0x1e1200ec2fd0001 0x745924029807e 0xb617880008057 0xce3f5819d1001)))) (q (q (q (w 0x2b8201fc19d0f25 0xe02020c0010132 0x2b3c17580f504ae 0x4c20f40438002) (w 0x14e1768000808f 0x2037c2f70001 0x6fc000408585ea 0x23e0e180008113)) (q (w 0x2048c6cb0001 0x41c000409b8212 0x2ce08280008147 0x205bc2e90001) (w 0xbac00040bd85ca 0x3060098240817f 0x6ca061c0130479 0x93c00040c58026))) (q (q (w 0x46008800081ab 0x2057c0af0001 0xbec00040db85c6 0x39617c800081bb) (w 0x21c2074c2e70001 0x22bc00040eb8026 0x3ee378800081eb 0x207ec7250001)) (q (w 0x194400040ff8ece 0x40e39a80008203 0x2082c9930001 0x163c00041078e7a) (w 0x42e5e180008213 0x2086c7010001 0x1db400041158ec6 0x3e600980f88233))))) (q (q (q (q (w 0x2090ccc50001 0x1d2c00041238416 0x4e63ff8000824b 0x209dc2550001) (w 0x504000413d829e 0x5066468000827f 0x20a1c1750001 0x6c000414582e6)) (q (w 0x51e00986288037 0x20a7c2c90001 0x27c00040998132 0x54e5678000813f) (w 0x20abc1790001 0x1d7c0004163831a 0x5a60c7800082cf 0x20b6c0130449))) (q (q (w 0x84000416f832e 0x3de07b80008043 0x20b8c19b0001 0x4c05540018af2) (w 0x2ae50f878a8027 0x20441b480e90909 0x1e2449984d10916 0x2ac0d186ff0d9a)) (q (w 0x43c940ab8f1a 0x1e243e2819d06d2 0x2ac3c6878b164a 0x60238a1f0346) (w 0x72c2bd87211929 0x2ae37f86f90a82 0x1bc0ac810f0411 0x10c04d80a30012)))) (q (q (q (w 0x5ce00e80dd164a 0x5d63fa860f0ee5 0x5cc02180b300fd 0x10e50f80470002) (w 0x1e4c05984d10495 0x1e343c58b250f12 0x11c00081730086 0x1bfc38a871b0dd6)) (q (w 0x2dc3a14001943e 0x36c3aa404384ca 0x1e4c043878a80ff 0x8c00440878f1a) (w 0x3ca011c3f1029a 0x1e340a686ff0d9a 0x37440d40db89b6 0x1af41e880730886))) (q (q (w 0xa433e8107082a 0x136c06d87850032 0x5fa014c001143e 0xfc401185d10e2e) (w 0x3ba011c7310eb2 0x49c38e815906b6 0x37c22d832d01ca 0x246400180cf025a)) (q (w 0xfc43a187970906 0x1d5c22185de80e7 0x13c039809b0122 0x53413287310046) (w 0x450f84db0f1a 0x11c02540238052 0x1bfc34487910256 0x21a025c7850efe))))))))) (q (q (q (q (q (q (q (w 0x8c02585d3008e 0x8e0008a1f0052 0x2e3a014c1130081 0x943b840418132) (w 0xa43c687930ef2 0x1dfc0208019005a 0x2740d040258046 0x3f453e80090a3a)) (q (w 0x1c54375853106d2 0x2184073802f0a7a 0xaf45c7878d0166 0x1fc0cc8793164a) (w 0x68c00880af02b2 0xa6083878b0266 0x34c0918a3d01d9 0xbc087848b0122))) (q (q (w 0x3940ac83df05a6 0x743c980bf0202 0xaf45c7878d0166 0x41c0148047164a) (w 0x4cc003878b004a 0x287c26d80010046 0xb0426881f08003 0xa44115810b0b2a)) (q (w 0xe0409880cd07a2 0x1405780111006 0x1c34383827300d2 0x17cc04980e90047) (w 0x24c37d87f2804b 0xe04011813107a2 0x9cc00280af1006 0xca011c70d0e0e)))) (q (q (q (w 0x177c0ba836108ca 0x2dc05981310eca 0x1bfc38d80250046 0x8e13981a30f1a) (w 0xefc09487610e71 0x8c06a8043004b 0x2bc3c684db04e6 0x1f2011c001143e)) (q (w 0x4c4144810f0ec2 0xf5c1b0402984e6 0x5043b285df02ea 0x2fc09880b30052) (w 0x9cc37f871b0f1a 0xa5428a88ec8053 0x38c1e882910b2a 0xdc3c888030702))) (q (q (w 0x8ac05e870d0e0e 0xc00280690052 0x94139400384e6 0xc06a82650f1a) (w 0x287c00084db0046 0xb0c308801a8007 0xae41358244800b 0x44010816902b2)) (q (w 0x460008003000a 0x50408d881f0509 0x8403481310252 0x4fc05180050012) (w 0x44002813b017e 0x6a010c0010006 0x145414a80238f72 0x8ac01b80dd00c2))))) (q (q (q (q (w 0x287c05e80050216 0x8600080030042 0x754034814f0221 0x1ed409f83130012) (w 0x8406a810309aa 0xc00280110276 0x401b8a1f09b6 0x1e4c11981568007)) (q (w 0x1e44592878d003a 0x4001878b006e 0x31c0b44011943e 0x14162813b01ea) (w 0xc15e8b250022 0x65b58001006e 0x1e2c3c480350f0d 0x4ac07f879e8007))) (q (q (w 0x1a3c00e893311d6 0x4637f86cd0c12 0x1a3c3d1812b0f85 0x2c943c886090022) (w 0x46000801d0032 0x1e22010c00102ee 0x11243c9878d0652 0x443c88021036a)) (q (w 0x1dfc50387828023 0xec05580c48043 0x1bac01a86591686 0x1c5406c847b0d5e) (w 0x1e1c39c875b0cfa 0x1e343c48cf90f16 0x40088a1f0032 0x1e0a008c00102ee)))) (q (q (q (w 0xa60b78025808e 0x47a008cb6b0022 0x38c09884430456 0x18642ef84d109fe) (w 0x1c5441087e10fb2 0x9cc3c6870d0e0e 0x10fc4098440805f 0x8ac098403381c6)) (q (w 0x1e0c37480130f0a 0xbc3c48791114e 0x208401b85f30126 0x5dc3c682730e2a) (w 0x1e2437487908027 0x1e3400981b50f16 0x45b587151042 0x23fa009ca1f0022))) (q (q (w 0x4c4065800902c6 0x35404f810d19ae 0x450f84db0026 0x3943b240138022) (w 0x33e43c181590d46 0x140aa80370f0e 0x44009800102ee 0x1e2a000c02916d6)) (q (w 0x163c68789007e 0x324a008c0210f21 0x22ec2a840138032 0x62a480008043) (w 0x960008c6d0049 0xa60e68afb02d9 0x9f2012c0250f19 0x184a017c22f052e)))))) (q (q (q (q (q (w 0xa6c01d8029003e 0x80401781e703d6 0x1e4c3c181650c82 0x1e343bf85250f12) (w 0x1be434485e310fe 0x18c438a88750dfe 0x1d4200fc0010e1a 0x1e243c58165165a)) (q (w 0x6d4000802b003e 0x7e02380250efe 0x25c1e240258ac2 0x7c00985d30efe) (w 0x8bc14c827c8027 0x151401e88b48053 0x11f44188811001e 0xd419c88b6806b))) (q (q (w 0x22e42c880290472 0x1e4c453816502c2 0x1e2445d87910f16 0x1c1c31887151042) (w 0x943bf80010e1a 0x69c03140298026 0xd63e7847d0312 0x16141e5803102d5)) (q (w 0xeb43c2852d0a76 0x25d459689d9075e 0x13f41a68a7f006a 0x1e4c4538ce31172) (w 0x1bac38387890f16 0x9438a870d1042 0x174c009856f0002 0x4e3bf801f0052)))) (q (q (q (w 0x1e242b087d70f15 0x400981b50efe 0x7e0298013803e 0x410d81a302a5) (w 0x1e14053874c804b 0x9f405c80b5052a 0x11f420c82390506 0x9456481530346)) (q (w 0x18c40b2801304b6 0x43c4870d0e0e 0x7c041801f0f06 0x4c03786ff0d12) (w 0xa7428b401f8efe 0x2c92012cb63052a 0x7c0098053010a 0x7e02484308027))) (q (q (w 0x1bfc344804700e9 0x22da014c0010ac2 0x16ac0b085910472 0x1c1c53f847d006a) (w 0x5943a8834d0e1a 0xc638a882119c6 0x1f3c2ba8c190995 0x1d441a6867d10be)) (q (w 0x140d3815102ca 0x1c1c3c988a714fe 0x338c3c685030e1a 0xa438a88210f16) (w 0x1d92002c0010f12 0xc41d6802d0b8a 0x5943a883390ade 0x164002403d8002))))) (q (q (q (q (w 0x1c54375803d0f1a 0x1e2c3a88793114e 0x43c481650052 0x180400a8280800b) (w 0x29fc31880350062 0x1d441a6870d0e0e 0x1c544108ce302ca 0x78c01280108063)) (q (w 0x2cb41d787850a66 0x229c375856f0062 0x208467184fd0f26 0x5943c587510e2a) (w 0x1f3a008c7830f12 0x1e3410086c1075e 0x1d4400287830022 0x1e2c453879302ca))) (q (q (w 0xa438a86eb0f12 0x7b43a840058002 0x2d8c0c580b08023 0x1c1c00781e3140e) (w 0x69c38686dd19c6 0x19dc0b2802f0022 0x54315400f8c12 0xa7c42482810472)) (q (w 0x7ac1008acd006a 0x19dc333802f001e 0xd3400881af0c12 0x1d4438686dd19c6) (w 0x643c1400f82ca 0x1e2c453800f002b 0x400285f30f12 0x2002c77f0052)))) (q (q (q (w 0x1e3437f801501a2 0x3c2b18004801f 0x5667c83b6801f 0x1e0c67c802d0839) (w 0x4007878d18da 0xc6a002c0050ac6 0x31b4000400f854e 0x1e3400280370f06)) (q (w 0xc6a012c5630033 0x1b340fb81fb0152 0x16b400540298d12 0x158400c400b8b5e) (w 0x78c0f28010805b 0xbe06e81348023 0xe042448055017d 0x24a414a81368063))) (q (q (w 0xc404d8009028a 0x2601b8783027a 0x243c38b1d039d 0x15443a9822b07a2) (w 0x1e4c304868f0f16 0x943c488a7005e 0xdc00080190ac2 0x129400d4035800a)) (q (w 0x19243708c5102b6 0x1c3436e85d30b66 0xf639081fb03ee 0xf440f180090005) (w 0x15443a980350456 0xbc3c98721007a 0x1824389868f11ae 0x642b78561114e))))))) (q (q (q (q (q (q (w 0x400280370f06 0xac2001c0250f12 0x19ac0408ac9197a 0xdc4061809b0916) (w 0x8ac1e880950062 0x229c13b85510ea6 0x3c3c4867d10be 0x1e0c3c886090d1e)) (q (w 0xe240054009806e 0x1e4401b8783127e 0x10cc004867d10be 0x94001802d0032) (w 0x1e0c3908001000a 0xca004c005006e 0x143419787850296 0x14004812f0f4e))) (q (q (w 0x401680030f22 0x1c82004c0250f12 0x1e0c3c980090022 0xb43c58005006e) (w 0x2601287890002 0x254061866b00e1 0x16ac56380210ea6 0x229c34780090be6)) (q (w 0xc3c8802d0c12 0x43c180250f12 0xe002803704ee 0xb1400d40058056) (w 0x1e4c27189ec8013 0x1e3410080050f1a 0x142005c0010f06 0x3c40598787097e)))) (q (q (q (w 0x8a007c1b5000e 0x1e2c0b880bf003a 0x2407a815b0ea2 0x15f40098789058a) (w 0x6d467c8b2d001e 0xc15e8b250f06 0x158c005c00b0002 0x15840ad80448023)) (q (w 0x38408440198012 0x25a400283d10f26 0x643c8844900a2 0x1c596800f0026) (w 0x1af400582bd164a 0x6d400887890cfa 0x7a001c0470006 0xa540b34005866a))) (q (q (w 0x1dfc15e878e800f 0x35a005c74d0f06 0x3e001800100f6 0x35400784690621) (w 0x2c15e87830006 0x37415683c48017 0x2c3c2846b19f2 0x19f43c1874d10be)) (q (w 0xa4390400b857a 0x1d343c1800b0f26 0x2e15e80010dfe 0x2a007c2870001) (w 0x14000400b808e 0x42b083fc800b 0x1b405c808a8023 0xc0008005190a))))) (q (q (q (q (w 0x8040f387cf0076 0x2840008165036a 0x18c435c86dd10ea 0x1dfc292870d0e2a) (w 0x159c3c487830022 0x6665e800a8027 0x3ec146815f17e1 0x3dc04780890032)) (q (w 0x4c005800301aa 0x12ea008c011164a 0x2440568105072e 0x17841f8807704ca) (w 0x4e001804f0016 0x1dc00980eb00e5 0x41c236800b0bc2 0x4e00184db009e))) (q (q (w 0x158c007c00f0f05 0x167459680568033 0x1e4c00180130f0a 0x249a009c77f014a) (w 0x17f434d85270806 0x2c740b586b3069e 0x1b9462880130f0e 0x9c0a8862f070a)) (q (w 0xa5414d829700ce 0x145443f86dd10ea 0x1e4c2f1870d0e2a 0x594007856f014a) (w 0x1dfc3c580190f12 0xc00085d30f06 0x3e64980110016 0x35400582c50801)))) (q (q (q (w 0xe4407d40138006 0xc06a800b0192 0x2c02d8bba8033 0x1b3a00dc00301aa) (w 0x197c39981f500ba 0x68c02681d30fa6 0x56c000800b0006 0x3c408b8124803b)) (q (w 0x32f43c9801d0272 0x191416280090026 0xc00880d50016 0x1c00640098f06) (w 0x33e4003c56306b2 0xc00c87850d16 0x3740ac400d8f22 0x2c3e68bbb0582))) (q (q (w 0x52009c00301aa 0x1b340098785000e 0x1e3c880030dfe 0x1a24224801b0f09) (w 0x1e1c3c886ff0d66 0x2400680070f26 0x1e008800f0f06 0x33e420840098056)) (q (w 0x1be43c185630f1a 0x1e2c00487930dfe 0xf7a006c0010022 0x1bfc37c84110982) (w 0x17c5ea400f8002 0x16044ec852b00ca 0x41c027800f0f1a 0x2cc00684db0f12)))))) (q (q (q (q (w 0xc59281330016 0x1e4c3c18b8f0f16 0x1c0da877f0012 0x3e2007c0110002) (w 0xf74213833700d6 0x4741b780050a56 0x2c94089878b06ea 0x1ae431885e30d86)) (q (w 0x1c54431870d0dba 0x1e1c0088001036a 0x1e240048b1d000e 0x163bf800f001a) (w 0x1a243c186410f19 0xe4412400d8dfe 0x1fdc001800108da 0x16dc2da870d0d72))) (q (q (w 0x19ba007c4490e06 0x23406081af0176 0x57462980170502 0x1c3431880030002) (w 0xd4430588248027 0x1e0c0078787070e 0x16dc006856f0fee 0x112400487930e06)) (q (w 0x400287910376 0x51a006c007036a 0x19c4248281011a 0x16dc009800d02ca) (w 0x1c54381863110ea 0x112400487930e1a 0x143c887830376 0x1e2c0da80030efe)))) (q (q (w 0x160088001000e 0xc0a182c10231 0x1e408a400d8016 0x2c48082c1001a) (w 0x400280f70292 0x2e3c0018b250022 0x2c940908009000e 0x47000e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h94 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569669 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4167,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1191,Z2117,(R u94 Z3221 94)⟩,⟨Z402,(R (R Z1366 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3594⟩,⟨Z652,(R u94 Z1539 94),Z2653,Z3831⟩,⟨(R Z967 u81 81),(R (R Z1901 u97 97) u103 103),(R u119 Z2895 119),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1226,Z2166,Z3318⟩,⟨(R u65 Z449 65),Z1403,(R u48 Z2345 48),Z3661⟩,⟨(R u94 Z707 94),(R u94 Z1643 94),(R Z2697 u114 114),Z3880⟩,⟨Z1021,(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125),Z4045⟩⟩,⟨⟨(R u1 Z212 1),(R Z1260 u17 17),(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨Z541,Z1428,(R u48 Z2450 48),Z3733⟩,⟨(R u48 Z797 48),Z1792,Z2757,Z3913⟩,⟨Z1063,(R u48 (R u39 Z2020 39) 48),Z2994,Z4074⟩⟩,⟨⟨Z288,(R u18 Z1302 18),Z2258,Z3538⟩,⟨Z600,(R (R Z1473 u31 31) u61 61),Z2594,Z3794⟩,⟨Z926,(R u98 Z1839 98),(R u127 (R u119 Z2834 119) 127),Z3938⟩,⟨Z1130,Z2083,(R Z3096 u59 59),Z4131⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1202,(R u34 Z2128 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z406,(R Z1388 u95 95),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z664,(R u94 Z1545 94),Z2664,Z3847⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z2920,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z146,Z1230,Z2179,Z3324⟩,⟨Z486,Z1411,Z2363,Z3682⟩,⟨(R u94 Z714 94),(R u98 Z1736 98),Z2707,Z3884⟩,⟨Z1032,(R u39 Z1959 39),Z2965,Z4050⟩⟩,⟨⟨(R u65 Z227 65),Z1267,(R u48 Z2229 48),Z3488⟩,⟨Z548,Z1433,(R u48 (R Z2458 u47 47) 48),Z3745⟩,⟨Z817,(R u34 Z1800 34),Z2768,Z3917⟩,⟨Z1076,(R u48 Z2031 48),Z3003,Z4078⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1322 82),(R Z2271 u112 112),Z3550⟩,⟨Z614,Z1490,(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨Z937,Z1852,(R u127 (R u119 Z2847 119) 127),Z3945⟩,⟨(R (R Z1153 u31 31) u55 55),Z2091,(R (R Z3119 u123 123) u128 128),Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1213,(R u98 Z2145 98),(R u63 Z3268 63)⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R u48 Z2332 48),Z3620⟩,⟨(R Z670 u79 79),(R u94 Z1551 94),Z2678,Z3858⟩,⟨(R u82 Z999 82),(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z185,Z1242,(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨(R Z510 u66 66),Z1415,Z2375,Z3697⟩,⟨Z719,(R u39 Z1752 39),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨Z1043,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2971,Z4060⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R u48 Z2236 48),Z3495⟩,⟨(R Z560 u79 79),Z1439,Z2499,Z3762⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1811 34),Z2781,Z3924⟩,⟨(R u18 Z1089 18),Z2064,(R Z3017 u114 114),Z4120⟩⟩,⟨⟨Z332,(R u82 Z1329 82),Z2294,Z3561⟩,⟨Z618,(R u94 Z1529 94),(R u119 Z2626 119),Z3810⟩,⟨Z949,(R u39 Z1867 39),Z2872,Z3955⟩,⟨(R u119 Z1168 119),Z2102,(R Z3123 u128 128),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1222,(R u98 Z2154 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u65 Z440 65),Z1398,(R u48 Z2341 48),Z3637⟩,⟨(R Z695 u30 30),(R (R Z1628 u30 30) u31 31),Z2691,Z3868⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),Z2947,Z4032⟩⟩,⟨⟨Z194,Z1251,(R (R Z2217 u111 111) u123 123),Z3341⟩,⟨Z528,Z1424,(R Z2379 u112 112),Z3719⟩,⟨(R u48 Z792 48),(R u39 Z1765 39),(R Z2751 u125 125),Z3903⟩,⟨Z1051,Z2011,(R Z2989 u50 50),Z4064⟩⟩,⟨⟨Z275,(R Z1286 u81 81),Z2247,Z3517⟩,⟨Z575,Z1447,Z2525,Z3773⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),Z2794,Z3934⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2074,Z3091,Z4127⟩⟩,⟨⟨Z378,Z1343,(R (R Z2302 u47 47) u61 61),Z3582⟩,⟨(R Z639 u15 15),(R u94 Z1534 94),Z2636,Z3826⟩,⟨Z960,Z1887,(R Z2881 u55 55),Z3959⟩,⟨Z1186,(R Z2111 u97 97),(R (R Z3199 u30 30) u61 61),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,(R u34 Z2119 34),(R u94 Z3222 94)⟩,⟨Z403,(R (R Z1367 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z653,(R u94 Z1540 94),Z2654,Z3832⟩,⟨Z970,(R (R Z1904 u97 97) u103 103),Z2898,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2170,Z3319⟩,⟨(R u65 Z450 65),Z1404,Z2354,Z3663⟩,⟨Z710,(R (R Z1657 u95 95) u128 128),(R Z2699 u114 114),Z3881⟩,⟨Z1023,(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z4046⟩⟩,⟨⟨(R u65 Z221 65),Z1262,Z2223,Z3446⟩,⟨Z542,Z1429,(R u48 Z2453 48),Z3735⟩,⟨(R Z798 u15 15),(R (R Z1794 u97 97) u103 103),Z2761,Z3914⟩,⟨Z1069,(R u39 Z2021 39),Z2995,Z4075⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1303 18),Z2259,Z3540⟩,⟨Z606,(R u94 Z1478 94),Z2597,Z3799⟩,⟨Z934,(R u98 Z1840 98),(R u127 (R u119 Z2837 119) 127),Z3939⟩,⟨Z1132,(R Z2086 u33 33),Z3111,Z4132⟩⟩⟩,⟨⟨⟨Z88,Z1203,(R u34 Z2131 34),(R u63 Z3265 63)⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2329,Z3617⟩,⟨(R Z665 u79 79),(R u94 Z1546 94),Z2665,Z3848⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z2921,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z172,Z1235,(R (R Z2191 u47 47) u59 59),Z3325⟩,⟨Z489,Z1412,Z2364,Z3683⟩,⟨Z715,(R u98 Z1739 98),Z2719,Z3885⟩,⟨Z1037,(R u39 Z1962 39),Z2966,Z4054⟩⟩,⟨⟨(R u65 Z231 65),Z1268,(R u48 Z2230 48),Z3489⟩,⟨Z554,Z1436,(R u48 (R Z2459 u47 47) 48),Z3756⟩,⟨Z820,(R u34 Z1801 34),Z2773,Z3918⟩,⟨(R u18 Z1077 18),Z2053,Z3004,Z4114⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1323 82),(R Z2275 u112 112),Z3553⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨(R Z938 u17 17),(R u39 Z1854 39),(R u127 (R u119 Z2850 119) 127),Z3946⟩,⟨(R (R Z1154 u31 31) u55 55),Z2093,(R (R Z3120 u123 123) u128 128),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R u48 Z2333 48),Z3632⟩,⟨Z671,(R u94 Z1552 94),Z2681,Z3860⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z186,Z1245,Z2200,Z3335⟩,⟨Z512,Z1420,(R Z2376 u112 112),Z3704⟩,⟨Z777,Z1754,(R (R Z2726 u55 55) u61 61),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1044 u17 17),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2972,Z4061⟩⟩,⟨⟨(R u65 Z238 65),Z1280,(R u48 Z2240 48),Z3496⟩,⟨(R Z564 u79 79),Z1440,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2782,Z3925⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2065,Z3071,Z4121⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u94 (R u82 Z1331 82) 94),(R (R Z2297 u47 47) u61 61),Z3575⟩,⟨Z628,(R u94 Z1530 94),(R u119 Z2627 119),Z3813⟩,⟨Z951,(R u39 Z1868 39),Z2875,Z3956⟩,⟨(R Z1176 u95 95),Z2103,Z3177,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1223,(R u98 Z2157 98),(R u63 Z3273 63)⟩,⟨(R u65 Z443 65),Z1399,(R u48 Z2342 48),Z3639⟩,⟨(R u94 Z700 94),(R (R Z1629 u30 30) u31 31),Z2692,Z3873⟩,⟨(R u82 Z1010 82),(R u98 Z1938 98),Z2948,Z4034⟩⟩,⟨⟨(R u1 Z206 1),Z1254,(R (R Z2219 u111 111) u123 123),Z3397⟩,⟨Z532,Z1425,(R Z2381 u112 112),Z3721⟩,⟨(R u48 Z793 48),(R Z1770 u33 33),Z2753,Z3907⟩,⟨Z1052,(R u48 (R u39 Z2013 39) 48),(R Z2990 u50 50),Z4068⟩⟩,⟨⟨Z276,Z1288,Z2252,Z3521⟩,⟨Z593,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3774⟩,⟨Z917,(R u98 Z1829 98),(R Z2800 u114 114),Z3935⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2076,(R Z3092 u59 59),Z4128⟩⟩,⟨⟨Z398,Z1344,Z2307,Z3585⟩,⟨(R Z640 u15 15),(R u94 Z1535 94),(R Z2644 u123 123),Z3827⟩,⟨Z961,Z1888,(R Z2883 u55 55),Z3960⟩,⟨Z1187,(R Z2112 u97 97),(R (R Z3200 u30 30) u61 61),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1197,(R u34 Z2122 34),(R u94 Z3223 94)⟩,⟨Z404,Z1370,(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z654,(R u94 Z1541 94),Z2655,Z3835⟩,⟨(R u18 Z972 18),Z1905,(R Z2911 u128 128),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1228,Z2172,Z3321⟩,⟨(R u65 Z452 65),Z1406,Z2361,Z3670⟩,⟨(R u94 Z711 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2700,Z3882⟩,⟨Z1025,(R u98 Z1949 98),(R Z2962 u123 123),Z4048⟩⟩,⟨⟨(R u65 Z225 65),Z1264,(R u48 Z2224 48),Z3456⟩,⟨Z546,Z1430,(R u48 (R Z2456 u47 47) 48),Z3739⟩,⟨Z814,(R (R Z1795 u97 97) u103 103),Z2762,Z3915⟩,⟨(R Z1072 u81 81),(R u48 Z2025 48),Z2997,Z4076⟩⟩,⟨⟨Z300,(R u82 Z1316 82),Z2265,Z3542⟩,⟨Z612,(R u94 Z1479 94),(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨Z935,(R u98 Z1841 98),(R u127 (R u119 Z2841 119) 127),(R (R Z3940 u15 15) u79 79)⟩,⟨Z1135,(R Z2088 u33 33),Z3113,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1210,(R u34 Z2132 34),(R u63 Z3266 63)⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),(R u48 Z2330 48),Z3618⟩,⟨(R Z667 u79 79),(R u94 Z1547 94),(R Z2670 u50 50),Z3849⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),Z2932,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z175,Z1236,(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨Z497,Z1413,Z2365,Z3684⟩,⟨(R u94 Z716 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨Z1038,(R u39 Z1965 39),Z2968,Z4055⟩⟩,⟨⟨(R u65 Z232 65),Z1273,Z2233,Z3491⟩,⟨Z558,Z1437,(R u48 (R Z2460 u47 47) 48),Z3758⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1802 34),(R Z2778 u50 50),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u18 Z1083 18),Z2056,(R Z3015 u114 114),Z4118⟩⟩,⟨⟨(R u39 Z319 39),(R u94 (R u82 Z1325 82) 94),Z2276,Z3559⟩,⟨Z616,(R u94 Z1527 94),(R u119 Z2621 119),Z3808⟩,⟨(R Z941 u17 17),(R u39 Z1855 39),(R u119 (R Z2855 u103 103) 119),Z3950⟩,⟨(R (R Z1155 u31 31) u55 55),Z2094,(R Z3121 u123 123),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1216,(R u98 Z2151 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u1 Z426 1),Z1394,Z2335,Z3633⟩,⟨Z675,Z1606,Z2682,Z3861⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z4019⟩⟩,⟨⟨Z187,Z1247,Z2205,Z3337⟩,⟨Z515,Z1421,(R Z2377 u112 112),Z3716⟩,⟨Z789,(R u39 Z1763 39),(R u119 Z2729 119),Z3900⟩,⟨(R Z1046 u17 17),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2977,Z4062⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u81 81),(R u48 Z2241 48),Z3498⟩,⟨Z565,Z1441,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3764⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z2787,Z3929⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2067,Z3085,Z4122⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u94 (R u82 Z1332 82) 94),(R (R Z2299 u47 47) u61 61),Z3577⟩,⟨Z637,(R u94 Z1532 94),Z2630,Z3817⟩,⟨Z952,Z1872,Z2878,Z3957⟩,⟨Z1182,Z2106,Z3194,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1224,(R u98 Z2160 98),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z446 65),Z1400,(R u48 Z2343 48),Z3641⟩,⟨(R u94 Z703 94),(R (R Z1630 u30 30) u31 31),Z2693,Z3874⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),Z2958,Z4035⟩⟩,⟨⟨(R u1 Z207 1),(R Z1256 u17 17),(R Z2220 u123 123),Z3424⟩,⟨(R Z533 u15 15),Z1426,(R u48 Z2446 48),Z3722⟩,⟨(R u48 Z795 48),Z1780,Z2755,Z3908⟩,⟨Z1057,(R u48 (R u39 Z2016 39) 48),(R Z2991 u50 50),Z4069⟩⟩,⟨⟨Z277,(R u18 Z1290 18),Z2253,Z3524⟩,⟨Z595,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3787⟩,⟨Z922,(R u98 Z1836 98),(R Z2801 u114 114),Z3936⟩,⟨(R u82 Z1121 82),Z2077,(R Z3093 u59 59),Z4129⟩⟩,⟨⟨Z400,(R (R Z1363 u31 31) u59 59),Z2309,Z3589⟩,⟨Z650,(R u94 Z1536 94),Z2647,Z3829⟩,⟨Z963,Z1898,(R Z2884 u55 55),(R (R Z3963 u15 15) u79 79)⟩,⟨Z1189,(R Z2114 u97 97),(R (R Z3201 u30 30) u61 61),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1200,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z405,Z1381,(R Z2327 u125 125),Z3613⟩,⟨Z663,(R u94 Z1542 94),Z2656,Z3837⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z2912,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z139,Z1229,Z2174,Z3323⟩,⟨Z455,Z1407,Z2362,Z3680⟩,⟨(R u94 Z713 94),(R u98 Z1735 98),Z2706,Z3883⟩,⟨Z1027,Z1955,(R (R Z2964 u123 123) u125 125),Z4049⟩⟩,⟨⟨(R u65 Z226 65),Z1265,(R u48 Z2228 48),Z3473⟩,⟨Z547,Z1432,(R u48 (R Z2457 u47 47) 48),Z3741⟩,⟨Z815,Z1799,Z2767,Z3916⟩,⟨(R Z1074 u81 81),(R u48 Z2028 48),Z2998,Z4077⟩⟩,⟨⟨(R u39 Z307 39),(R u94 (R u82 Z1319 82) 94),Z2269,Z3543⟩,⟨Z613,(R u94 Z1481 94),(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨Z936,Z1850,(R u127 (R u119 Z2843 119) 127),Z3944⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2089 u33 33),(R (R Z3118 u123 123) u128 128),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1211,(R u34 Z2134 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u1 Z421 1),(R Z1391 u123 123),(R u48 Z2331 48),Z3619⟩,⟨(R Z668 u79 79),(R u94 Z1548 94),(R Z2673 u50 50),Z3854⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z184,Z1239,(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨Z498,Z1414,Z2374,Z3686⟩,⟨(R u94 Z717 94),Z1746,(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨Z1039,(R u39 Z1971 39),Z2969,Z4059⟩⟩,⟨⟨(R u65 Z233 65),Z1274,(R u48 Z2235 48),Z3493⟩,⟨(R Z559 u79 79),Z1438,Z2488,Z3759⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1810 34),(R Z2779 u50 50),Z3923⟩,⟨(R u18 Z1088 18),(R (R Z2058 u103 103) u112 112),(R Z3016 u114 114),Z4119⟩⟩,⟨⟨Z329,(R u82 Z1328 82),Z2281,Z3560⟩,⟨Z617,(R u94 Z1528 94),Z2623,Z3809⟩,⟨Z948,(R u39 Z1866 39),Z2859,Z3951⟩,⟨(R u119 Z1162 119),Z2096,(R (R Z3122 u123 123) u128 128),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1218,(R u98 Z2152 98),(R u63 Z3271 63)⟩,⟨(R u65 Z437 65),Z1395,Z2339,Z3635⟩,⟨(R Z694 u30 30),Z1623,Z2690,Z3866⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),Z2946,Z4030⟩⟩,⟨⟨(R Z191 u66 66),Z1248,Z2211,Z3339⟩,⟨Z522,Z1423,(R Z2378 u112 112),Z3718⟩,⟨(R u48 Z790 48),(R u39 Z1764 39),(R u119 Z2739 119),Z3902⟩,⟨(R Z1048 u17 17),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2978,Z4063⟩⟩,⟨⟨Z244,(R Z1285 u81 81),(R u48 Z2242 48),Z3505⟩,⟨Z571,Z1442,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3765⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z2793,Z3930⟩,⟨(R u82 Z1115 82),Z2070,Z3087,Z4123⟩⟩,⟨⟨Z353,Z1341,(R (R Z2300 u47 47) u61 61),Z3579⟩,⟨Z638,(R u94 Z1533 94),(R u119 Z2633 119),Z3823⟩,⟨Z953,(R Z1877 u33 33),(R Z2880 u55 55),Z3958⟩,⟨Z1184,Z2109,(R Z3198 u61 61),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1225,(R u98 Z2161 98),Z3317⟩,⟨(R u65 Z447 65),Z1401,(R u48 Z2344 48),Z3644⟩,⟨(R u94 Z705 94),(R Z1631 u31 31),(R Z2696 u114 114),Z3875⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z4040⟩⟩,⟨⟨(R u1 Z211 1),(R Z1259 u17 17),(R (R Z2221 u111 111) u123 123),Z3427⟩,⟨(R Z534 u15 15),Z1427,(R u48 Z2448 48),Z3726⟩,⟨(R u48 Z796 48),Z1781,Z2756,Z3912⟩,⟨Z1058,(R u48 (R u39 Z2019 39) 48),Z2992,Z4073⟩⟩,⟨⟨Z287,(R u18 Z1297 18),Z2257,Z3536⟩,⟨Z598,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3789⟩,⟨Z924,(R u98 Z1837 98),(R Z2802 u114 114),Z3937⟩,⟨Z1129,Z2080,(R Z3094 u59 59),Z4130⟩⟩,⟨⟨Z401,(R (R Z1364 u31 31) u59 59),Z2320,Z3591⟩,⟨Z651,(R u94 Z1538 94),Z2652,Z3830⟩,⟨(R Z966 u81 81),(R (R Z1899 u97 97) u103 103),(R u119 Z2888 119),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1190,(R Z2115 u97 97),Z3220,Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
