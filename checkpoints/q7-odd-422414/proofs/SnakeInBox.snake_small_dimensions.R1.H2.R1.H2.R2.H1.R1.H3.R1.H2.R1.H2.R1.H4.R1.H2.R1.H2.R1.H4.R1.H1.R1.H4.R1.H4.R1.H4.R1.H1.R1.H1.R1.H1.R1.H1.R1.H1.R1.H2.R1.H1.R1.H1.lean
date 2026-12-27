import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3424633) (lf 141838208024582) (lf 141838208024582)) (lf 32438747504683) (lf 6241755211) (lf 130307900137643)) (node (node (lf 95667176464522) (lf 1835104) (lf 95667176464522) (lf 95667176464522)) (lf 62125695688721) (lf 1089990970954121427) (lf 136355885498580)) (node (lf 118209782145159) (lf 1396146674501730326) (lf 123709622493337) (lf 3244315)) (node (lf 53330676293661) (lf 35738222010401) (lf 123709823844560) (lf 3342667))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 6375956551) (lf 131957302050988)) (node (node (lf 7674638247921714299016) (lf 136351656640566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 16443449557) (lf 16712007896)) (node (lf 7969714099905612644488) (lf 66524279136297) (lf 12765570287405265141786) (lf 3211559)) (node (lf 123708011454609) (lf 1745101) (lf 57731273252903) (lf 3359067))) (node (node (node (lf 2885804043) (lf 136349106503696) (lf 2885804043) (lf 2885804043)) (lf 11879686285) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 133053792796736) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 118761685926086) (lf 1711438234393477180)) (node (lf 102814874558603) (lf 103916399648939) (lf 6241820701) (lf 3359031)) (node (lf 30239724199943) (lf 5436416071) (lf 62129454243913) (lf 3408231))) (node (node (node (lf 42333143965709) (lf 102265050841116) (lf 42333143965709) (lf 42333143965709)) (lf 96218744414351) (lf 50033618231379) (lf 134706483716275)) (node (node (lf 954862087250813074) (lf 128657893703776) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639475) (lf 66526426865689) (lf 3227907)) (node (lf 121506840682645) (lf 4362575925) (lf 6376087639) (lf 3375425)) (node (lf 1035923583082487942) (lf 15638012041) (lf 136905372803241) (lf 3441009)))) (node (node (node (node (lf 9799024774) (lf 3187075) (lf 9799024774) (lf 9799024774)) (lf 58827831894059) (lf 14027432139) (lf 1941613)) (node (node (lf 44532435656719) (lf 1982578) (lf 44532435656719) (lf 44532435656719)) (lf 62126769446953) (lf 1089990970954113170) (lf 66528306077753)) (node (lf 1253401) (lf 12282380454) (lf 136904298930329) (lf 3522845)) (node (lf 53330676293649) (lf 11806492703664571351072) (lf 1013430876934635680) (lf 3457359))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 1053944578930204810) (lf 1504253957957533710) (lf 62129722499121)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 16443416725) (lf 1990843)) (node (lf 972865490711117960) (lf 66524279119897) (lf 1810525) (lf 3309867)) (node (lf 1008911880453030032) (lf 6912811079) (lf 1612345298024710182) (lf 3539291))) (node (node (node (lf 9597722763) (lf 102264782405656) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 123709085556881) (lf 1990771)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289668611578937106450) (lf 118761685827734) (lf 1056881)) (node (lf 120409073868939) (lf 12550758555) (lf 123709890977949) (lf 3506487)) (node (lf 10847144907794660253702) (lf 7047094345) (lf 66528037642313) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688270) (lf 63227757748243) (lf 1099011914909499570)) (node (node (lf 47830433718279) (lf 128658296356966) (lf 47830433718279) (lf 47830433718279)) (lf 12685058227) (lf 66526426767385) (lf 3350935)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 53332555800657) (lf 3506497)) (node (lf 7046766631) (lf 7181279307) (lf 1117020816129196200) (lf 3539313)))) (node (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 10994736874783114616842) (lf 15906513101) (lf 7315742765)) (node (node (lf 114908697059469) (lf 136351119769646) (lf 114908697059469) (lf 114908697059469)) (lf 91882494582086001678942224) (lf 6241853525) (lf 13872528070710125199416)) (node (lf 88520954929301) (lf 100617260679318) (lf 9150593986187708924056) (lf 3326241)) (node (lf 106113677893785) (lf 106115489988768) (lf 194621209362531) (lf 3342675))) (node (node (node (lf 110511187370119) (lf 105562780467216) (lf 110511187370119) (lf 110511187370119)) (lf 7315234859) (lf 7583965261) (lf 13577380161132188794928)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 132504104607889) (lf 12617996333166656897094) (lf 133056612221114)) (node (lf 32437539397643) (lf 94298575369917379513745432) (lf 53332555816989) (lf 3457327)) (node (lf 1417385) (lf 56630687883271) (lf 127558852821190) (lf 3473761))) (node (node (node (lf 10403045515) (lf 123155503644696) (lf 10403045515) (lf 10403045515)) (lf 26941189349391) (lf 132505178546321) (lf 1666395641519816786)) (node (node (lf 86321931657363) (lf 136353804124246) (lf 86321931657363) (lf 86321931657363)) (lf 133602945179827) (lf 66526426882133) (lf 8658034785)) (node (lf 981886983751221386) (lf 35738222026797) (lf 123709890863261) (lf 3309881)) (node (lf 127005338443943) (lf 14564270279) (lf 13282196226605859799080) (lf 3391851))) (node (node (node (lf 1171471) (lf 133051376877596) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 12470512453668838203410) (lf 7852679253)) (node (node (lf 10256632912558071889926) (lf 131957099724906) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16443220149) (lf 119311441764505) (lf 3514795)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 106390194929471084095537232) (lf 3195205)) (node (lf 11879653543) (lf 12175328519691929477130) (lf 59930564976683) (lf 3473779)))) (node (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (lf 129204361732267) (lf 15906480269) (lf 132507057873101)) (node (node (lf 114910844559497) (lf 123157516910646) (lf 114910844559497) (lf 114910844559497)) (lf 106114751783081) (lf 14832804051) (lf 136905574121688)) (node (lf 119307280507017) (lf 35737953558569) (lf 50033349713947) (lf 3260709)) (node (lf 123708011454621) (lf 12953452704) (lf 16242229475) (lf 3473751))) (node (node (node (lf 900812294115631238) (lf 126453501706256) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 6510223377) (lf 132507057660081)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 119311441748167) (lf 7852499005)) (node (lf 10404224881745549475850) (lf 1414163272303001642) (lf 53332555767837) (lf 3244337)) (node (lf 1368103) (lf 127008023044231) (lf 127558852591782) (lf 3162467))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 1080978823225868432) (lf 16443662563)) (node (node (lf 117108525670547) (lf 131956025983066) (lf 117108525670547) (lf 117108525670547)) (lf 133602945163411) (lf 66526426882121) (lf 8657838145)) (node (lf 85837127663781805736280084) (lf 4094124085) (lf 995415378645057692) (lf 3473723)) (node (lf 127005875364007) (lf 15638077641) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 3154239495) (lf 1523770) (lf 3154239495) (lf 3154239495)) (lf 26941189333009) (lf 133605361377491) (lf 13724918087124272185396)) (node (node (lf 100615582834823) (lf 136355548954736) (lf 100615582834823) (lf 100615582834823)) (lf 31339772796951) (lf 136903762043081) (lf 3490065)) (node (lf 35736342732825) (lf 851282596235411612) (lf 123709890961617) (lf 3342661)) (node (lf 15637815465) (lf 128656552321162) (lf 1630361895557480490) (lf 3342709))))) (node (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 6241787981) (lf 15772442827)) (node (node (lf 95667176464518) (lf 1884262) (lf 95667176464518) (lf 95667176464518)) (lf 35737416605713) (lf 981902380739747986) (lf 134706416484532)) (node (lf 819738705199775878) (lf 1396146124410372118) (lf 136903762026649) (lf 3277083)) (node (lf 35736342700049) (lf 35738221944865) (lf 123709823844512) (lf 3359055))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 5033746447) (lf 130307833036972)) (node (node (lf 7674638256168252850316) (lf 105565599039546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 14564368533) (lf 136905574121688)) (node (lf 972865490711134356) (lf 66524279136281) (lf 14832853203) (lf 3309863)) (node (lf 864779649611399312) (lf 14228750536) (lf 1612345848116297798) (lf 3391835))) (node (node (node (lf 5033287691) (lf 85772107743256) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 62127843385361) (lf 132506990543024)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 972895731106496662) (lf 1056863)) (node (lf 120407060603019) (lf 12685107379) (lf 6241755165) (lf 3408183)) (node (lf 56628540203047) (lf 5973286983) (lf 62129454243881) (lf 3424615))) (node (node (node (lf 86321394720907) (lf 105563585773596) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 63227757764691) (lf 134706483585203)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171315) (lf 66526963769417) (lf 3260675)) (node (lf 103914386137229) (lf 4362575917) (lf 778331) (lf 3408193)) (node (lf 1035927981128999046) (lf 8560262142083443769480) (lf 132506789159081) (lf 3457393)))) (node (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 14832738507) (lf 7584194667)) (node (node (lf 44533509398543) (lf 2031736) (lf 44533509398543) (lf 44533509398543)) (lf 62125695639569) (lf 1744981) (lf 66528305946681)) (node (lf 48929945346069) (lf 12282380438) (lf 136903761928345) (lf 3178785)) (node (lf 10625612834976674545680) (lf 11806492703664571285536) (lf 1859683) (lf 3490127))) (node (node (node (lf 13356032135) (lf 1179664) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 1504253957554880526) (lf 62129454063665)) (node (node (lf 3422740499) (lf 126456320278586) (lf 3422740499) (lf 3422740499)) (lf 106114751733905) (lf 9003002018649834406036) (lf 1925339)) (node (lf 1269787) (lf 66524816023593) (lf 53332555817045) (lf 3359023)) (node (lf 434217) (lf 6912925767) (lf 128108608643271) (lf 3318163))) (node (node (node (lf 10403029131) (lf 105563317338136) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 132505178579089) (lf 64329148555347)) (node (node (lf 1220629) (lf 128657222615126) (lf 1220629) (lf 1220629)) (lf 11289920813158069854226) (lf 118211594469526) (lf 1056865)) (node (lf 837755303000948874) (lf 846779546229620890) (lf 121510733455517) (lf 3522871)) (node (lf 10847144912192706764806) (lf 7047159881) (lf 66528037642281) (lf 3309929))) (node (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 96768768655502) (lf 63228026183699) (lf 2007157)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 103972048106303450790821912) (lf 3416479)) (node (lf 8117288054694580748428) (lf 106115557187757) (lf 53332555800609) (lf 3522881)) (node (lf 3825606697) (lf 7181393995) (lf 1117024664621220008) (lf 3359091)))) (node (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 10994736881380184383498) (lf 14027432077) (lf 7584194637)) (node (node (lf 114908697059465) (lf 102266795671606) (lf 114908697059465) (lf 114908697059465)) (lf 106114751783085) (lf 7852466261) (lf 13872528070710125068344)) (node (lf 84122774184073) (lf 35737953558581) (lf 1794139) (lf 3178789)) (node (lf 123705863938201) (lf 12953551024) (lf 194621209395299) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 117657408552976) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 6510223433) (lf 13577380161131920359472)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320616) (lf 12617996333166656897046) (lf 8657936445)) (node (lf 50031738724379) (lf 94300641436780481642561560) (lf 6241869909) (lf 3506479)) (node (lf 1482921) (lf 12027736550504451858438) (lf 127558852821158) (lf 3490145))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 25841409253391) (lf 132506252353681) (lf 1666395641519816754)) (node (node (lf 99516071190675) (lf 123159932829786) (lf 99516071190675) (lf 99516071190675)) (lf 102816485367955) (lf 53332287348809) (lf 8658034753)) (node (lf 1286173) (lf 35738222026781) (lf 1008927827197329612) (lf 3359035)) (node (lf 100616656707719) (lf 15638012103) (lf 136905372803303) (lf 3457387))) (node (node (node (lf 25839664226311) (lf 136349911810076) (lf 25839664226311) (lf 25839664226311)) (lf 26941189365777) (lf 120410953392339) (lf 7852679221)) (node (node (lf 10256777027746147745798) (lf 133056611369066) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1098981675319574676) (lf 123709622509769) (lf 3547567)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 106390194929471084095537184) (lf 3227973)) (node (lf 11342766217) (lf 120410282221707) (lf 1630362445917470794) (lf 3506547)))) (node (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 8707854109071898132620) (lf 132507057873069)) (node (node (lf 114910844690577) (lf 126456051843126) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 16443416787) (lf 16712106216)) (node (lf 119307817394325) (lf 35737953558553) (lf 12765570287955625001034) (lf 3309861)) (node (lf 106113677861009) (lf 178126521466952) (lf 16242262243) (lf 3490135))) (node (node (node (lf 900812294652502150) (lf 128652524994576) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 7583965201) (lf 132506789224625)) (node (node (lf 14161191059) (lf 126456722931776) (lf 14161191059) (lf 14161191059)) (lf 32439284441139) (lf 119311441748119) (lf 1711438234930479196)) (node (lf 10404368996933625331722) (lf 1414163272303001626) (lf 6510321741) (lf 3162419)) (node (lf 30239724216359) (lf 117661167575174) (lf 127008761233574) (lf 3309923))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 1360112928808026126) (lf 1080987069898653840) (lf 16443662547)) (node (node (lf 99516339658901) (lf 133055537627226) (lf 99516339658901) (lf 99516339658901)) (lf 1089971177462849682) (lf 66526426882073) (lf 3162371)) (node (lf 85837127663781805736280076) (lf 33539064438813) (lf 6510338139) (lf 3506491)) (node (lf 127005338427527) (lf 14027399305) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 96216999387275) (lf 1572928) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688745) (lf 120410953375891) (lf 136905641320661)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 30239992635415) (lf 119311441666201) (lf 3162391)) (node (lf 53328528777241) (lf 864795044384964764) (lf 123709890961569) (lf 3162439)) (node (lf 15637749897) (lf 128657491845258) (lf 15906726115) (lf 3252619))))) (node (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 7315529805) (lf 15772442795)) (node (node (lf 95667109314694) (lf 1917034) (lf 95667109314694) (lf 95667109314694)) (lf 62126769446957) (lf 1089988771796639890) (lf 2039929)) (node (lf 963853893275631750) (lf 100617327796375) (lf 136904298930377) (lf 3293467)) (node (lf 53328528744465) (lf 35737953509409) (lf 123709823778976) (lf 3408207))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430763) (lf 1504253957957566534) (lf 1974385)) (node (node (lf 7674638256168252850312) (lf 117660227125306) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 16443482325) (lf 1990891)) (node (lf 972861642219094152) (lf 35737953542169) (lf 14698569883) (lf 3162411)) (node (lf 1008894837687255184) (lf 1630279) (lf 1612345848116297766) (lf 3440987))) (node (node (node (lf 2885902347) (lf 1245208) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 62128917192721) (lf 132506722107568)) (node (node (lf 14161240211) (lf 119861129461846) (lf 14161240211) (lf 14161240211)) (lf 63225610002451) (lf 118761685926038) (lf 25636634718)) (node (lf 120409073885339) (lf 12685107371) (lf 123709890978005) (lf 3424567)) (node (lf 56628003266567) (lf 7047028807) (lf 66527500755017) (lf 3457383))) (node (node (node (lf 95118293049483) (lf 117658213859356) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688294) (lf 63228026200147) (lf 16309313715)) (node (node (lf 1237015) (lf 133055940280416) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 53332287234073) (lf 3293443)) (node (lf 121506572181645) (lf 4362575901) (lf 778327) (lf 3440961)) (node (lf 3288670247) (lf 1663051) (lf 136904835670185) (lf 3482023)))) (node (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (lf 58827831861259) (lf 15906480331) (lf 62129722712109)) (node (node (lf 44533509529617) (lf 105564793733166) (lf 44533509529617) (lf 44533509529617)) (lf 62126769446929) (lf 6241820755) (lf 66527500640313)) (node (lf 31338296188951) (lf 100617260679318) (lf 8265118743802991411352) (lf 3244321)) (node (lf 10625756950164750401552) (lf 11806492703664302850080) (lf 63229100089443) (lf 3162451))) (node (node (node (lf 13745036271623) (lf 95667175669776) (lf 13745036271623) (lf 13745036271623)) (lf 3288703019) (lf 1712209) (lf 13577380161132188991568)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 132504104607913) (lf 1761367) (lf 1925307)) (node (lf 32437539397651) (lf 66524816023577) (lf 53332555817037) (lf 3408175)) (node (lf 434221) (lf 5839052807) (lf 128108608643239) (lf 3375457))) (node (node (node (lf 11476770955) (lf 117657945423896) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 132506252353737) (lf 64329148555315)) (node (node (lf 15944596496403) (lf 131955757547606) (lf 15944596496403) (lf 15944596496403)) (lf 102816619602099) (lf 1777753) (lf 1056833)) (node (lf 981886983818403986) (lf 1548349) (lf 121510733389981) (lf 3211577)) (node (lf 100617059377319) (lf 99135754527527676485877768) (lf 13282160193960348811304) (lf 3342697))) (node (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (lf 96218677297294) (lf 12470404365078758055954) (lf 8121131123)) (node (node (lf 47832446984211) (lf 133056342933606) (lf 47832446984211) (lf 47832446984211)) (lf 16443154611) (lf 123709622509781) (lf 3449251)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 53332555735073) (lf 3547567)) (node (lf 7046832169) (lf 6107521035) (lf 1925227) (lf 3391859)))) (node (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 15906611405) (lf 7584194605)) (node (node (lf 97317584773263) (lf 105565330604086) (lf 97317584773263) (lf 97317584773263)) (lf 97318524526737) (lf 7852499029) (lf 13872528070709319761976)) (node (lf 119307280507029) (lf 31339772813337) (lf 52233044189267) (lf 3195173)) (node (lf 106113677893777) (lf 12953551008) (lf 133606435250403) (lf 3408215))) (node (node (node (lf 110511187435657) (lf 119856431841296) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 7583965257) (lf 132507057856721)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 12617996333166656798742) (lf 7852630109)) (node (lf 50031738707987) (lf 1531963) (lf 6241869853) (lf 3522863)) (node (lf 1482925) (lf 127008023060679) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 1080987069898653896) (lf 1666395641519685682)) (node (node (lf 117108257235091) (lf 126458467762266) (lf 117108257235091) (lf 117108257235091)) (lf 102816619585683) (lf 66526963769431) (lf 8657969249)) (node (lf 33537319477275) (lf 4362575931) (lf 1008927827197329564) (lf 3391803)) (node (lf 127005875314855) (lf 13490512009) (lf 132506789404873) (lf 3506539))) (node (node (node (lf 3154255887) (lf 1425454) (lf 3154255887) (lf 3154255887)) (lf 62125695688749) (lf 133605092925651) (lf 8121131093)) (node (node (lf 100615582834835) (lf 136355146301546) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 136904298930391) (lf 3383707)) (node (lf 1318945) (lf 106115557073053) (lf 106390194929471084095471648) (lf 3260741)) (node (lf 15637749927) (lf 129206375243915) (lf 1630362445917470762) (lf 3539315)))) (node (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 5436432399) (lf 132507057627309)) (node (node (lf 6493974569610265067656) (lf 128655075131446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 14295916693) (lf 16712106200)) (node (lf 119307280490633) (lf 66524816023607) (lf 12765570287955625000986) (lf 3326245)) (node (lf 123705863905425) (lf 1679561) (lf 1892455) (lf 3539287))) (node (node (node (lf 1138699) (lf 131951059927056) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 62128917192781) (lf 132506990739664)) (node (node (lf 10403111059) (lf 128655746220096) (lf 10403111059) (lf 10403111059)) (lf 63225610018867) (lf 119311441649815) (lf 1711438234930479164)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 53332555702301) (lf 3309875)) (node (lf 56628003282983) (lf 126457260597382) (lf 1908841) (lf 3342691))) (node (node (node (lf 7453250302387237781643) (lf 1277980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510375) (lf 1080987069898621072) (lf 16443662515)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 1089973376486105234) (lf 66526963769429) (lf 3187075)) (node (lf 103914386186389) (lf 4094124077) (lf 6510338135) (lf 3522875)) (node (lf 127005875298439) (lf 15638143177) (lf 128108608430249) (lf 3375473))) (node (node (node (lf 96216999387271) (lf 1753174) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 133605092909203) (lf 136905641320629)) (node (lf 118209782161559) (lf 1396146674501828646) (lf 136903762043033) (lf 3211543)) (node (lf 35736342732817) (lf 1581121) (lf 123709890896033) (lf 3424585)) (node (lf 1044931881915957384) (lf 1679437) (lf 130307900334251) (lf 3375481))))) (node (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 1966192) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 1089990970819895442) (lf 66528306077785)) (node (lf 963870385950048390) (lf 100617260679318) (lf 123709622395033) (lf 3391773)) (node (lf 53330676293657) (lf 11806492703664571351088) (lf 123709555343520) (lf 3440975))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 1053937981860438154) (lf 1504253957957566478) (lf 62129722695729)) (node (node (lf 7674638256168252833928) (lf 119859250413626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 14832803989) (lf 1990875)) (node (lf 972865490711134344) (lf 66524816023605) (lf 990912328639266970) (lf 3244331)) (node (lf 1008911880453062800) (lf 5839069255) (lf 1612345848116068390) (lf 3490139))) (node (node (node (lf 5033385995) (lf 100065759117336) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 14161436819) (lf 123159664394326) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 972895731106496662) (lf 1056889)) (node (lf 120409073868947) (lf 12550824107) (lf 123709890977997) (lf 3473719)) (node (lf 56628540137479) (lf 5973352521) (lf 66527500754985) (lf 3539303))) (node (node (node (lf 112710479093899) (lf 119857237147676) (lf 112710479093899) (lf 112710479093899)) (lf 792729753094504590) (lf 63228026216531) (lf 16309182643)) (node (node (lf 47830433718291) (lf 136354475212896) (lf 47830433718291) (lf 47830433718291)) (lf 7852204085) (lf 66526963769369) (lf 3326211)) (node (lf 121508719730837) (lf 4094009373) (lf 1843297) (lf 3473729)) (node (lf 3825541159) (lf 6107537483) (lf 1080992019110232232) (lf 3506545)))) (node (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (lf 10994520702001000833034) (lf 14832771277) (lf 7315742797)) (node (node (lf 82209907429036952849072140) (lf 123156980039726) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 91880723694654925561987088) (lf 7852433491) (lf 13872528070710125199448)) (node (lf 48930482233367) (lf 12282282134) (lf 9150562459341049888920) (lf 3293473)) (node (lf 88521223381137) (lf 106115557105825) (lf 194620672491619) (lf 3293523))) (node (node (node (lf 84122371432583) (lf 102264245534736) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 6510223437) (lf 13577380161132188991536)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 48934106587159) (lf 1794235)) (node (lf 50029725442067) (lf 66524279021593) (lf 6510321755) (lf 3440943)) (node (lf 160532187676712) (lf 6912794631) (lf 128108608413863) (lf 3408225))) (node (node (node (lf 13624254603) (lf 119856968712216) (lf 13624254603) (lf 13624254603)) (lf 26941189349415) (lf 123709085524113) (lf 64329148424243)) (node (node (lf 46731190542357) (lf 133055269191766) (lf 46731190542357) (lf 46731190542357)) (lf 100617462112403) (lf 53332287348821) (lf 8658034801)) (node (lf 981886983818403978) (lf 35738222026805) (lf 123709890928797) (lf 3277113)) (node (lf 96218610196615) (lf 14027399367) (lf 13282196222757367775272) (lf 3359083))) (node (node (node (lf 774704907479523466) (lf 131951865233436) (lf 774704907479523466) (lf 774704907479523466)) (lf 1450033) (lf 12470512451469814947858) (lf 66528306159669)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 12685058197) (lf 136903762043093) (lf 3482023)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 53332287299617) (lf 3178821)) (node (lf 7046897705) (lf 7181262859) (lf 59930565173323) (lf 3424627)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3539325) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 96218878664843) (lf 14832738445) (lf 13429734148749316948012)) (node (node (lf 114909770817679) (lf 119858981978166) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849709) (lf 14564368595) (lf 136905641238745)) (node (lf 119307817394327) (lf 66524279136309) (lf 51133398278171) (lf 3227941)) (node (lf 123705863938193) (lf 106115489988768) (lf 15705358563) (lf 3424599))) (node (node (node (lf 110512261177481) (lf 123154966773776) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 7584096337) (lf 132507057856689)) (node (node (lf 10403094675) (lf 119859653066816) (lf 10403094675) (lf 10403094675)) (lf 8855301943827363070096) (lf 12617996332616565440534) (lf 7852630077)) (node (lf 50031738707979) (lf 33539064487979) (lf 6510321749) (lf 3211569)) (node (lf 12081004712) (lf 118210990497927) (lf 1044962122311188646) (lf 3539297))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 1008921229187940496) (lf 1666395090623021106)) (node (node (lf 99516339626131) (lf 128657491050586) (lf 99516339626131) (lf 99516339626131)) (lf 133603213631667) (lf 53332287348761) (lf 8657969217)) (node (lf 51129237069837) (lf 33539064504349) (lf 1008927827197264028) (lf 3440955)) (node (lf 100617059360903) (lf 14564335817) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 3154239499) (lf 1490998) (lf 3154239499) (lf 3154239499)) (lf 35737416622121) (lf 118211795902611) (lf 8121131061)) (node (node (lf 118207768879251) (lf 133057014022256) (lf 118207768879251) (lf 118207768879251)) (lf 31339772796967) (lf 123709622509721) (lf 3522823)) (node (lf 18143888220177) (lf 864795044787683500) (lf 106390194929471083827036192) (lf 3293509)) (node (lf 11879653513) (lf 129207314768011) (lf 1630362445917274154) (lf 3309941)))) (node (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 5436399631) (lf 131957302051020)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 14832836821) (lf 136905574121688)) (node (lf 720660063086346376) (lf 31339772715033) (lf 12765570287955624935450) (lf 3162407)) (node (lf 123708011454617) (lf 1745097) (lf 57731273482279) (lf 3211609))) (node (node (node (lf 1812062219) (lf 133050571571216) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 62128917192777) (lf 132506990739632)) (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (lf 63225878454323) (lf 118211661586583) (lf 1711438234930348092)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 6510321693) (lf 3326259)) (node (lf 56628540153895) (lf 1646665) (lf 66528037642343) (lf 3359079))) (node (node (node (lf 15944059559947) (lf 100066027552796) (lf 15944059559947) (lf 15944059559947)) (lf 97318524477583) (lf 1728595) (lf 134706483716307)) (node (node (lf 954848893111279762) (lf 126458870415456) (lf 954848893111279762) (lf 954848893111279762)) (lf 1482805) (lf 53332287332377) (lf 3195139)) (node (lf 121508719730843) (lf 4094124061) (lf 794719) (lf 3350935)) (node (lf 819750800968704134) (lf 14564270217) (lf 136905372803273) (lf 3408241))) (node (node (node (lf 79174434898054) (lf 1785946) (lf 79174434898054) (lf 79174434898054)) (lf 62126769446959) (lf 133605361344659) (lf 136905641074869)) (node (lf 118209782145171) (lf 1396146674501828630) (lf 136904298930389) (lf 3277079)) (node (lf 53328528777233) (lf 35738222010417) (lf 123709622460577) (lf 3162443)) (node (lf 1400875) (lf 5436448843) (lf 15906726059) (lf 3408249))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223a47ec4790981 0x2232447c8370502 0x20c2446c281051a 0x20b6446882d04fe) (w 0x223621b855f0849 0x1efa47fc3d70745 0x200c39749019036 0x16fc47349038f86)) (q (w 0x139c429490591be 0x1d82484c5bf120f 0x139c42b490b9036 0x1daa486c8f911c6) (w 0x241c46f476b8de6 0x200c400490791de 0x1f82488c765121f 0xe8a400c8011006))) (q (q (w 0x206c395491389f6 0x245e2df868e922b 0x246637a88190d89 0x1eb448dc81b1031) (w 0x247e2bb891d8d8a 0x245c2d189010ff9 0x206c3a949218b7e 0x23ac22288388ea7)) (q (w 0x221c222882a9247 0x1f1637787c4924b 0x246c3fe49278b52 0x1a42494c6c51237) (w 0x242c395492b8ffa 0x24b60fa85ea8e57 0x1f72497c40911fd 0x18cc40c89319036)))) (q (q (q (w 0xb6418549338d8a 0x1be63da86f8926b 0x95249bc21f04d9 0x24543ee49398386) (w 0x24f641186c49277 0x24fe36286f31049 0x95a4a0c0fb0991 0x251643c89438412)) (q (w 0x1a34319494790ea 0x1cee404873a9293 0x252e0d782cb0e26 0xe1a4a6c31d05f9) (w 0xd6435e494f86aa 0x18fa4a8c6c70cee 0x18ba4a9c6450822 0x132213dc27b0b96))) (q (q (w 0x1efa4aac3cf07ae 0x7642d947bf9262 0x255e27e86a09263 0x20443d749598ba6) (w 0x1bd4406495b901e 0x257e3da87b292bb 0x25862ba87698ed2 0xe624b1c7e50f11)) (q (w 0x11342c34965855a 0x1e2e3da878a92cf 0x1bb43a249698e66 0x203c40887628e8b) (w 0x4fc0a1800892d7 0x25be40d87a092db 0x1bc43ad49718f5a 0x25d6408875492e7))))) (q (q (q (q (w 0x224b9c9730f4d 0x20324bbc13d0282 0x8fc1bc497992de 0x1de24bdc3950732) (w 0x25f638e839b0dd2 0x1d2a40fc81f0d89 0x13c4489493f927e 0x25fe37787309227)) (q (w 0x5360a780070299 0x1d020a7c56510f9 0x244434947419036 0x1d063a087609303) (w 0x1e5a378c6f10e91 0x206c3c949839006 0x20824c2c7fd0f27 0x1cc636287310fca))) (q (q (w 0x1bcc39a498784b2 0x26264c187868e6b 0xe5a4c5c21704d1 0x1e4c3d6498d8526) (w 0x263e408880e8f27 0x1a6a4c8c4fd0d39 0xc74473499383f2 0x1c524cac8991172)) (q (w 0x1d360d7874d1016 0x6da4cbc299036d 0x1dbc1cd49998526 0x6bc374871c9337) (w 0x1c7614c89988dd3 0x13124ccc7690715 0xa841c9499d88f6 0xcec4ba8742933f)))) (q (q (q (w 0x206c3c147438606 0x1e8e40887a28f07 0x268e28e89a18f2a 0x269636686c71185) (w 0x269e37687c30b4d 0x26a636586c711cd 0x26ae36786d511cd 0x22244d6c46710fd)) (q (w 0xbc40fc81b6935f 0x26c611f869d0d42 0x26c24d9c2a7072d 0x26c61ca83990a12) (w 0x59c07149b5833e 0x21f24dbc2ef094e 0x1cbc3768797096a 0x26e617483088f2f))) (q (q (w 0x1c724ddc0b5136d 0x9b24dec1d91372 0x119c46a49bf83b2 0x242c40c49c191da) (w 0xd9440cc6c50716 0x1abc35489ae9217 0x270e2df85a6935f 0x22244e2c58d1109)) (q (w 0x38e17580e2938f 0x9a24e4c54d02d5 0x187431e49cb843a 0x273e23b84c4939b) (w 0xf642f449d189e2 0xb724e9c6430c7e 0x9aa4eac2ed0cba 0x208a4ebc1cd0532)))))) (q (q (q (q (q (w 0x1b4447c48238f6a 0xc2a4d5c9ab11c6 0x19124ecc0f505aa 0x1f8a4edc3d707ba) (w 0x277e31989dd8dde 0x2786434853511a5 0x1f3e3fe881b0f9d 0x278e31688010d29)) (q (w 0x27961af82090679 0x1fba4f3c27d0719 0x14c04e47ef9006 0x206c3f549e9809a) (w 0x18fc20886229037 0x25ac1c449eb8c8a 0x225c0e188d493db 0x1fae4ae87ea93df))) (q (q (w 0x1b0c30585bf13c5 0x278e40486da92bb 0x27c60d780010e26 0x1a4a105c2030416) (w 0x19b444549f389ce 0x27de40887ec93eb 0x1f024fcc55f1101 0xe23e0c7ed1022)) (q (w 0xc7445e47ed87be 0x1cac1c549fb91ea 0x9f41aa89fd84ae 0xae418349ff8d86) (w 0x1b7436d80009403 0x1b764c787de8db7 0x8a23efc66d0ca9 0x20443964a038472)))) (q (q (q (w 0xc6c18e885a940b 0x28261bc8392940f 0x282e0d881b3055a 0x224645982091121) (w 0xcfa261c3a50985 0x1bcc3ae4a0d8586 0x1d7619189f28de7 0x20324f9c1c30b51)) (q (w 0x14fc35d4a0f8ea6 0x1f8c37787669423 0x1d9e18e887a8ddf 0x1d061c4874105fd) (w 0x1f4a509c5bd07c5 0x28563ac87d38fca 0x285e11d823f04d1 0x17da50cc2c30675))) (q (q (w 0x285419e4a1b8412 0x20443e84a158bee 0x287e3798338943b 0x16d249dc93b04ad) (w 0x28143e845b58372 0x28862fc8257140b 0x1e32511c6090c79 0x28963b7878d9012)) (q (w 0x168a236c39b08da 0x20243bf4a278b7a 0x28a630586c08eff 0x16a2515c3231185) (w 0x1f443e185f90842 0x1cb439786eb0dda 0x1bae2c6820904b6 0x1f0a376c60b0c61))))) (q (q (q (q (w 0x151c1d1472f9006 0x1f461af88628f87 0x17a2516c49f0745 0x28be31e864303f2) (w 0x28c627684f30745 0x1f0a519c5050745 0x136c3494a358a8a 0x22ec2c688bc946f)) (q (w 0x28ee0fc86a09473 0x17da51ec22104d9 0x25fc12b4a3f8fa6 0x9bc1cc47598eb2) (w 0x1bd440686c09483 0x44f1876e8deb 0xb044f8476f8736 0x12642c149e38576))) (q (q (w 0x11341d14a43898a 0x161c2078582948b 0x25f64be81ae948f 0x29261cc823f0729) (w 0x292e2c283d70b05 0xe8a526c5e50d31 0xf441dd4037806e 0x26664cc8572949f)) (q (w 0x15562aa83a10aad 0x1f9a2abc4450aed 0x244c4a047e78f6a 0x294e167830a94a3) (w 0x29560d084490b09 0x246e362891b0d25 0x24742b94a578cda 0x296e3d1881c94b3)))) (q (q (q (w 0x14bc52ec6c50a36 0x1dba52fc55b0d96 0x13121f3c3e707da 0x26041c443ed89ea) (w 0x65c22c49818da6 0xe841cf85810b06 0x298e20a862294c3 0x1bd628d86f50f41)) (q (w 0x12ae25f84bd0955 0x17ca25fc2ad0c7d 0xf5401d47a18c16 0x174c322401f803e) (w 0x12d43c9857694cb 0x299e0c883948f27 0x1f94410c8210d89 0x141c28083a28fcb))) (q (q (w 0x29ae2de864494d3 0xe3434a8a6d84de 0x13fc5194a6f865a 0x29162238a449467) (w 0x191431e824314c5 0xe8c208860694e3 0x147a497c3d7125e 0x1f9c3d94a738a5e)) (q (w 0x170421f862c8f67 0x29d621b86308fcf 0xbfa53bc4370ae9 0x1bc43cd493f927e) (w 0x1e263f287888de3 0x18c02e4a798856 0x7542eb85b294f7 0x29fe219857694fb))))))) (q (q (q (q (q (q (w 0x2962540c2ab0731 0x7c40f04a838a52 0x2a1e40e86c4950b 0x2a2e4078a899022) (w 0x208e36288230f35 0xc3a546c53f14b1 0x14bc52c4a8f83a6 0x2a4e1b68a669523)) (q (w 0x207640788111039 0xe6a54aca8b0d75 0xbc08f47798ef2 0x2a6640686bc952f) (w 0x168a4b5c96b0d81 0x1e6a3dfc62d0f7e 0x2074360479b8f6a 0x6742c3481d8d8a))) (q (q (w 0xcfc37988249537 0xef42604a9d8d8a 0x1d2e3b6874a953f 0x2a8626080290989) (w 0xe52551c35f0675 0x5d42c24aa5833e 0x2a7e5508a9e954f 0x1f8a554c4cd0981)) (q (w 0x1f9631687e38fca 0x1602555c4f50d39 0x24a448b4aad89ea 0xc2c01381e0955f) (w 0xeac2584ab18612 0x2ad649486949567 0xc2a55bc5bf0b45 0x7542d94ab98182)))) (q (q (q (w 0x10dc2b84abb8bb6 0x1dce3b9839a957b 0x203c40887af1579 0x18b436e86ba901f) (w 0x16cc01583ba957b 0x24b42dd4abf8b62 0x2a243aa492d8b62 0x1a62544c33d0eab)) (q (w 0x24742b84ac18ba6 0x2b163d685749587 0x27a563c4f5153d 0x5d42c34ac9805e) (w 0x2b360fa85e69597 0x1ddc1cd4acf8d42 0x2b4648e85748eef 0x1a72512ca250735))) (q (q (w 0x1ed43d34ad38a06 0x1d563aa833a8f4f 0x1ed63628a5b0a39 0x127c2c34a5b8266) (w 0xeac2124ad58b0a 0x22361d5888c95af 0xc2256cc5d30c79 0x38a56dc30b004e)) (q (w 0x1b3c48b40e38172 0x274607b89d0922f 0x2a3a3aec6d10eb9 0x156c5394a8f81f2) (w 0x9ee367827a94e7 0x155a490c6cf1241 0x153c53045578daa 0x1e4e2ae879294c3))))) (q (q (q (q (w 0x2a424ccc6d91331 0x1b344854a918ab6 0x1b9637280009217 0x2373c6e70001) (w 0x1b8400046df8dbe 0x637180008dc3 0x6ba00bc6f7002d 0x1c540d746e38e26)) (q (w 0x1c4e38b81ae8def 0x6ba38ac719035d 0x1dc41cd41af8e36 0xe6e3ba839a8e2f) (w 0x1b121e6c77d0799 0x204438346c5904a 0xf3640183cc8e0f 0x5a384c76d0e11))) (q (q (w 0x20243dc40178eda 0x1c6e404877a8e33 0x1c7a37dc8090df5 0x2024392471f9012) (w 0x1b7e40586de8e4b 0x1c5a37bc80b0ded 0x1fec37047179016 0x1c4e3fd87128dc3)) (q (w 0x23b6c7fb0ee5 0x1f6c38a40018fb6 0xe6e3ed839a8e2b 0x1c3a382c7ab0e09) (w 0x1eac3c7470f8f56 0x1b963d586e48ee3 0x1c423b9c7ab0eed 0x1d7c39f47118ebe)))) (q (q (q (w 0x1b9e3af86e68e7f 0x2a423afc6cd129d 0x13443b947758d96 0xbcc0db477789b2) (w 0x1df61f58ad68ef7 0x19123c7c7a30f09 0x188c12181b10bd2 0x2a8a3dcca2f0f57)) (q (w 0xdfc34847db8266 0x263c3fe862f0d7a 0x2084543891913ba 0x200e00e81e08ff7) (w 0xe22404c3eb0a41 0x1e8c543480b86a6 0x20961f58a5c9023 0x25f24a7c4150c85))) (q (q (w 0x171c4be4a5d878e 0x24643b04a918b8a 0x2b5e3f186309547 0x261634989850965) (w 0x18f432282430c45 0x2b7e1b186e895bb 0x4cc36089790a3d 0x2b02570c35f0a6a)) (q (w 0xdd41cb4ae38cf6 0xd54377838a95cb 0x25ae4b5838a95cf 0xc3a574c0c10905) (w 0x1b9c3de4aeb83ba 0x2bbe3c4842695db 0x154422481970b09 0x2bce36e86bc95e3)))))) (q (q (q (q (q (w 0x1a5257acaa30719 0x6da488c38d1222 0x6e42dc4af7854e 0x2bee1d285bd15f3) (w 0x25f257ec43b0c61 0x182c40e4aff840a 0x2c0e2e98a709603 0x25aa582c3eb15c1)) (q (w 0x18f4322860904de 0x182c56b496b8ba6 0x2c1e07e84c495af 0x132a584c1f10611) (w 0x13fc5714b0b8772 0x2c3e1a68396961b 0x2a2c35f4b1184de 0x2c563b583889627))) (q (q (w 0x26124bcc9790a39 0xfac37a498581d6 0x2a8c1c446f58c16 0x2c5e30486429547) (w 0x1afa58cc26f0d82 0x25e61af813312f2 0x146c32885ef0d75 0x193c28e4b1b931e)) (q (w 0x12ca58ec6bf0fb6 0x8c0044b1f81d6 0x261619189849643 0x1f2a591c66b0ca1) (w 0x1dcc3ec47cb8ee6 0x2c9611b87d98c2e 0x2c9e37b87c90b99 0x1e62576caed0b1d)))) (q (q (q (w 0x163425885f30fa6 0x2ca623383eb0756 0x1e82595c4590b01 0x19b42c689170f9e) (w 0x2cb62398a9e8f9f 0x25e2597c6090c0d 0xdcc0db49798a6a 0x1854309897c9663)) (q (w 0xe5411f82b49667 0xd341ca4b358732 0xcb41aa8980966f 0xa9c1b583969673) (w 0x2cf631d83989677 0x1f6a59fc60b0c59 0x174c55f4b418de6 0x2d16335869c9687))) (q (q (w 0x4cc58e4b478d7e 0x31c55c4b1d8a6a 0x2d261d284ca9573 0xeca5a5c0250995) (w 0x6e42d943b38022 0x10dc5614b4d8b7a 0x2d3e0c383889587 0x172c31981eb0d21)) (q (w 0x2d4e30586ba96a3 0x146c1d2845f0981 0x1304060848696ab 0x1f5c30b4b578992) (w 0x1f5e2ea85b08c2f 0x117c28e4b59876a 0x2d761fe877296b7 0x16c25afc2b1072d))))) (q (q (q (q (w 0xed42d84b618b36 0xf4c1e7863c96c7 0x190c1ec863e96cb 0x11bc3b887ba96cf) (w 0xecc212446f8b22 0xee44a043b3884e 0x250607e84c88ee3 0x2da620184010849)) (q (w 0x1094021800d0dcd 0x2b42384b6b8852 0x1e425b6c4b1096a 0x12d4056847116d6) (w 0x10341fc44718962 0xbe617c82c88f23 0x132a5b5c7bb0b1d 0xac41cc4b6f81f6))) (q (q (w 0xfc25b9c19516e3 0xfc621484250086 0x13225bac1011615 0x10042f94b77874a) (w 0x1ba43e64b79880e 0xe243b4857296f7 0x2df63368b528ed3 0x7f25bfc0e50965)) (q (w 0x38c09241fd8066 0x16ec1e985b29703 0x2e161dc84c89707 0xe8a5c3c2e905b5) (w 0x1d841c64b89876e 0x2e36061830a9717 0x1d7a5c7ca450b09 0x20625c8c2890656)))) (q (q (q (w 0x18243234b9386aa 0x2e5e34586be972b 0x2ccc1958289070d 0x1b0435f86770cea) (w 0x49c4dd81289733 0x184c31649bb872a 0x2e3c27685829737 0xe7c1e78b56973b)) (q (w 0xe7c1da8b56973f 0x2e562de8b949743 0x2e8e1ce85d515b9 0xae45d2c45f0ca9) (w 0x2ea616b8308974f 0xce25d5c53f0ae9 0x152c1d14bad83fe 0x19ac34d4baf8a9a))) (q (q (w 0x1ebc4c786bf1763 0x25ae4b5842d0aea 0x84638987270421 0x2b424b5c5d312d5) (w 0x1f2c2e74bb3886e 0x256e4ad86c0976b 0x16cc2d8802b03bd 0x2ee6266869c976f)) (q (w 0xe8a5ddc5df0745 0x2d8a5dec4f909de 0x4045c24b638bb2 0x14dc2678570970b) (w 0x16c41e88abe977f 0x142c28183a29783 0x2f162e986a09787 0x23fe24f840f11fd)))))))) (q (q (q (q (q (q (q (w 0x18f25e3c5df0d41 0x1a0c34e4bc98c32 0x2f361aa83889797 0x13245e7c5af061d) (w 0x2f4e07e86a117a3 0x83a5eac3550715 0x19425ebc6e30e4a 0x16345ecc81f0fde)) (q (w 0x2f76178868297b7 0x49a5efc5e10d41 0x2b9c3194be18066 0x179c0d9868295cf) (w 0x2f961aa899897c7 0x2f225f3c4671565 0x208c5f34bc9948a 0x2fa621686429047))) (q (q (w 0x1afa5f5c67d0d39 0xd544b549ed93da 0x2fb61eb8ba292d7 0x2cfa575c0f915d5) (w 0xdac1c94b3f886e 0x2fc616b8ab097df 0x1b8a5b1c59516c5 0x2c722c9c5930e32)) (q (w 0x18641d1471986be 0x2fce5ee8394963b 0x1cda5fac67f0d39 0xe8a148c2910dee) (w 0x174c0f047378936 0x135c58f4bf78bc2 0x1a8e33586a2963f 0x194a5fcc7b30c61)))) (q (q (q (w 0x3225fdc673057a 0x19b435f40d581aa 0xa1414486e897fb 0x171c0df85a497ff) (w 0x3006170894a8b8f 0xe4c2de826f0c5d 0x1fdc33c4c038d36 0x102c51647f78ee6)) (q (w 0x301e206863c980b 0x2b723d5c40d0f55 0x1eac5174c07980e 0x12fe2eb84be8f57) (w 0x168a604c4d50aed 0xb0c3a04c0b8792 0x303624b84868e83 0x303e2d883dd1259))) (q (q (w 0x1a823f9c79b0fe5 0x7c40ef4c118bb6 0x1a54315838c9827 0x257c48787610aee) (w 0x305649e881f1232 0x12ca60bc7b30c65 0x119c2584c1988ce 0x260633689809837)) (q (w 0xc2260ec9730679 0x1cfc3bc4c1f8572 0x1e2c3ea4c218592 0xe8c20a863c8fab) (w 0x30962e985b09847 0xe54613c4a517b9 0x256c2b94c298d3a 0x30ae250868292b7))))) (q (q (q (q (w 0x2fe42ab4c2d8d36 0xbc434d4bf9888a 0xd9e1b3897c985f 0x30c64ee84370c65) (w 0x203e305880f0d81 0x30ce1ee81f90bd5 0x30d633b86751665 0x1a4261bc1330a39)) (q (w 0x3040044c39932a 0x1c941094c3b804e 0x14bc5f24c3d8dc6 0xd9429f899897cb) (w 0x30fe19688a09333 0x2586297896117a9 0x147a620c35f0d81 0x10e42ba4c4387d6))) (q (q (w 0x17242e58b32988b 0x31263098630988f 0x252a377c6ef0dd9 0xcb43b44c4b815e) (w 0xd841c4476989ce 0x9dc3714c4d864e 0x153c1d14c4f84e2 0xc941c44c518aa2)) (q (w 0x9dc0d74c53869e 0x97c6094c5584e2 0x1f41354c138046 0x3166151826898af) (w 0x120a62dc29704d1 0x119c4d14c5d892e 0x127c3e149a39836 0x9ac501826c8f87)))) (q (q (q (w 0x13fc5e48a329407 0x3186151826a98bf 0x190a631c1d10b65 0x18245f44c658bfe) (w 0x2ba624b8ae897d3 0xe52633c3eb0bf1 0xdd45984c6986e6 0x9fc2df891098d7)) (q (w 0x5bc05b81729223 0x31be0fa81e298db 0x6da638c1d104c9 0x31d61b58c7386d2) (w 0x214263bc13313c9 0x31e618d899509fa 0x217263dc17f10b9 0x283c5144c7d86be))) (q (q (w 0x96263fc35f13ca 0xb0c3294c818372 0x1a845f1869c9907 0x1f063e0865097c7) (w 0x30ee2608c3b0991 0x32160d8829713a5 0x24ee37682091275 0x22643cc0d0991)) (q (w 0x184435e4c89817e 0x13141e883bc9917 0x323e23d8c8d8996 0x2f52648c22f13e1) (w 0x149a377c28d0dde 0x7641874c9387f2 0x16ec0fa81de992b 0x3440914c978b62)))))) (q (q (q (q (q (w 0x226663c88989933 0xe8a502ca050bed 0xb741854c79876a 0x326e18781e10366) (w 0x27c264ecc870995 0x194264fc1c5037a 0xa044174ca18b1a 0x329616186549947)) (q (w 0x16f43358af30c5d 0x1b8a579c6a10d3a 0x27dc32a47258e4a 0x32a639a8254994f) (w 0x952655c2c305f9 0xa9c5f7472b8e56 0xf741e984c8995b 0x32c61278338995f))) (q (q (w 0x1952659c07504b1 0x16ea65ac7ef168a 0x1a4265bc023004a 0x8244ff4cb98cda) (w 0x32ee13e8bd493ff 0x95419c81b9183d 0x16ca60fc7350de6 0x10b45354cbd8ba6)) (q (w 0xaec1ac833894d7 0x2c764ed8b1c997f 0x6da500c1b91401 0x182c35e424b8496) (w 0x330e252869c9983 0x33609780cd02b1 0x20aa097c58d0ca5 0x13d40a74cc580ea)))) (q (q (q (w 0xeac2144cc793f2 0x332e21d86329993 0x261a666c73104b5 0x10ec41b49878386) (w 0x3346546886e999f 0x1e1a669c437084d 0x287c36249a7934e 0x1ca266ac355143f)) (q (w 0x8a2394c20f0dca 0x33661328cd78476 0x9a413280511641 0xd2c35482da9643) (w 0x33761d5888299b7 0xc4266fc43b1055 0x992670c1d701f2 0x2e0c1dd4ce3868a))) (q (q (w 0x22ec1d588b48777 0x25e6233897899cb 0x482673c4990905 0x132424140318062) (w 0x33ae26a8ab299d3 0x210a22bc3a108ad 0x213a676c87309ce 0x17a2677c8dd09ce)) (q (w 0x29143224cf1995e 0x1ba43de859099e7 0x33de1f5842499eb 0x156467cc39f08b1) (w 0x33f623e8c8c99f7 0x15da67fc1d70621 0x14fc4334d018872 0x19b44794d038a5e))))) (q (q (q (q (w 0x341e336883e9a0b 0x3272684c66d11b5 0x291c2ac4c9d8d52 0x1ab41134d0b8b06) (w 0x1e4e1d587929a1b 0x343e1a580bf19b5 0xe52688c58d1135 0xd241364d1386d2)) (q (w 0x161c67c8d0a9a2b 0xe741cf855899f3 0x278668189e09a2f 0x221268ccd171495) (w 0x13342c14d1b8c16 0x2a840814d1d8a52 0x76c1354d1f898a 0x73c62b4d21996e))) (q (q (w 0x85410e8009036e 0x1f403d80089a47 0x348e69182691a4b 0x1ab4354859b0b65) (w 0x112422783a29a4f 0x84013826a9a53 0x34b614b81b69a57 0xf745664d2f853a)) (q (w 0x34c634d869d159b 0x1a0c250839f159d 0x100c52e4acf9a62 0x18b411981eb05ca) (w 0x1b2431786bd0d76 0x115e1cf845694bb 0x116e22d839d08b9 0x18ba22ec25d0611)))) (q (q (q (w 0xabc0db4d338b7e 0xd40904d358552 0xb8405582f89a6f 0x34e6265814e85f3) (w 0x2e8e1cf8a451745 0x2bba69dc5d30c7d 0x2b42577c56307d6 0x29142c04d3d885a)) (q (w 0x3506216891e9a7f 0x310a6a1cb5f1055 0x21fa6a2ca870f46 0x11441d14d4787d6) (w 0x160c2528d0a9a93 0x35364c787949a97 0xef23e0c7c10b45 0x353e2438b57000a))) (q (q (w 0x1f96364860b0fc9 0x2f962b389f917c9 0x1cf40e581ab0595 0x3c05786e50e46) (w 0x95412b8339067a 0xe1c3b089150ea6 0xfc19e41ab8412 0x1d8448a875304ae)) (q (w 0x6ae10483870356 0x21fa39ec2090be9 0x25a412c4d518a5e 0x261626d898492d3) (w 0x31ba6a9c7dd1995 0x355600280c10616 0x22e26abc05902a1 0x20826acc6cb0d9a))))))) (q (q (q (q (q (q (w 0x2122493c58d124e 0x17aa6adc8b309b6 0x91c4e94d5d87b2 0x135426d88509abf) (w 0x216c26b88e69ac3 0x139c426485b9ac2 0x139c4224d63918e 0x359e14c83989acb)) (q (w 0xbb433180c705b9 0x35a61d585a68cc7 0x35ae1cf83a108b1 0xe7c1de4d6d8b02) (w 0x358c4684d6f890e 0xbb41844d7190b6 0x35d63ee862c9ae7 0x1af26bbc0ff0011))) (q (q (w 0xfcc2934d798fd6 0x75c0824d7b8a8e 0x13041e98a9e9afb 0x238426b88549aff) (w 0x190c12381b69b03 0x361602982649b07 0xc3c18480bf05b9 0x362621685809b0f)) (q (w 0xe26c5c3bd0991 0x135443e4d8d87b6 0x131e1de84c69b1f 0x20ac42e84451755) (w 0x2eae0ba819b0322 0x9aa6c8c0fd10f9 0x29a44b34d859b0a 0xab457b4d93873a)))) (q (q (q (w 0x365e2298cc49b2b 0x2c726ccc6a51111 0x1a844f5869b0942 0x361c1a18308963b) (w 0x30643f986569b37 0x17844f547f388ce 0x13041e986a09b3b 0x2ed61d38bb49b3f)) (q (w 0x22026d0c36d0729 0x6da6d1c82b0312 0x369e1528da58556 0x4a26d4ca310b0d) (w 0x19ac1794dab81b6 0xcec35f80cb0572 0x1c1c4ba898f02b2 0x13cc3e140cb86be))) (q (q (w 0x1f0e25d8ae88e0f 0x31a2574cda310f5 0x35846b14dad8322 0x2f563668bd49ac3) (w 0x2ff2376c6c90dd9 0x1b245144bfd8d8e 0x30662b08c189453 0x1df267fc10119fd)) (q (w 0x15745df477d8ac6 0x2e7e1eb8b9e977f 0x31325f3c56317cd 0xdf444c4c4d8d8e) (w 0x29de36a8a769133 0x367a5a7c6d9169d 0x1b5459f4d6389f2 0x208e2b18822967f))))) (q (q (q (q (w 0x1bba63fc6c918fd 0x6044cc46ef8dae 0x36760d88d9c9333 0x2aba5dac3ab1769) (w 0x1b1c52b4aaf8d9e 0x2af63648abc94af 0x2d42561c6d51585 0x1b344f64b518d9e)) (q (w 0x2b9e3648ae693db 0x1da24b0c55b12c1 0x1b545fc47698da2 0x31263648c4897f3) (w 0x1fea5d5c6d51755 0x1b2457947fb8d8e 0x29be3698a6e95e7 0x20604080030105))) (q (q (w 0x2efa041c6d50fcd 0x157458f47e78d96 0x2efe2b08c1a963f 0x327260dc55f19a5) (w 0x157c53b4c9d8d5e 0x2df63678b7c94ef 0x2b0a65dc6cd1975 0x158c4124ac38abe)) (q (w 0x258636c8960904b 0x268a3b4c1870ed1 0x1b345c949a38ac2 0x334e3668cd49727) (w 0x2442594c5651651 0x1b2449d49118dae 0x25ae36c896a9277 0xeac21c80750851)))) (q (q (q (w 0x845a54cd58aba 0x367e0eb830e9697 0x52e00180050295 0x98a6d7c36513d9) (w 0x30bc1ca4cd799ae 0x36ce2c685a49b63 0x36d601585af18dd 0x8a26dbc4391051)) (q (w 0x9946c28db9847a 0x36f6010807e9b77 0xc2a6dfca330d39 0xe743114dc1820a) (w 0x37162de89ea9b87 0x7826e3c2e90615 0x366c6e4c2dd000a 0x7344e94dcb85d2))) (q (q (w 0x1fc1354dcd83b2 0x841874dcf9b0a 0x17a26e9cdcf1ba3 0x263c5144dc39b86) (w 0x7646984dd58f5e 0x376602b8b209baf 0x17aa6edc6050b35 0x20aa5c1c5b31706)) (q (w 0x377e4408ddd8342 0x20d26f0c4370876 0x12645954de38a62 0x2db2595c39f0742) (w 0x1e364cd878d0756 0x366a2e7cb7b0b9d 0x7c46c34de583e2 0x37a62e9869a9bcf)))))) (q (q (q (q (q (w 0x37ae34d82ed0615 0x166a6f6cc6b0729 0xd7c5fe4def85a2 0x23b42df88fa9be3) (w 0x23a42df88f49be7 0xeee1dd85ba9beb 0x36f26fbc66d119d 0xc226dec26b1b0a)) (q (w 0xd344cf4df9839a 0xf861f0803a9bf7 0x1c05e8d0d0695 0x37f607e830a9a1b) (w 0x28c26c8cd911089 0x16fc6654dff8aa2 0x380e2218b329c03 0x2fc65f881f11751))) (q (q (w 0x2fba702c2cd036d 0x126c3414e078526 0x20fe21d883e9c13 0x2372705c66d11ed) (w 0x31d2706c8730a6a 0x37c1794e0f839a 0x384e33688a09c23 0x1a4270ac9f51111)) (q (w 0x11e45504e178b7e 0xdac1b48da49c33 0x20ac6d2c3950732 0x60443d817502fe) (w 0x1b7c37e80f09c37 0x28a436e86ec8dfb 0xa941558e048dbb 0x387e26686a09c3b)))) (q (q (q (w 0x9c0e98e050615 0x1ece3d986ec9c43 0x166a711cbff0ef1 0x1440044e258d5a) (w 0x2172713c021017a 0xf445164e298a6a 0x35da1e8c4c50996 0x8c6e84d7799fe)) (q (w 0xf641eb86a09ba3 0x13d428481049c57 0xb5c16686829c5b 0x38c60eb826c9c5f) (w 0xb541a580bd0615 0x38d607e88449c67 0x220271bc9f70ca5 0xa044154bab9756))) (q (q (w 0x337e66f86329c73 0xc2a6e1cdc313d5 0x7641844e3b81fe 0xc3c0ea8e049c7b) (w 0x2a2c5fe4e3f8616 0x16fc2d24e418d8e 0x30b43504e43938e 0x31c2722c5e1185b)) (q (w 0x386c42e4e478532 0xeac2384e1b86da 0x1b2c4fc8d3c88e3 0x386c1b6885d0a7e) (w 0x182440e4d3d9102 0x27e41a68d3d0c86 0xdb442e853f0d96 0xdac1b481b7055a))))) (q (q (q (q (w 0x1b2c5d94d3d9102 0x220429f89f91c36 0x34f4443836d10ba 0x386e35288849a7b) (w 0x30ac3504e499112 0x160c0fb89ba9c97 0x1a3a4ddc19f0732 0x1b1c5998c4709b2)) (q (w 0x393e0cf83989c9b 0x194a728c2c305fd 0xb3c1844d799af2 0x82450289429ca7) (w 0x39562e98bb6940b 0x174250ac2091429 0x163446a47cb8f96 0x39661f588d29caf))) (q (q (w 0x99272dc44b0745 0x227272ec1b903fe 0x131272fc8930412 0x1b445684e6181ca) (w 0x5fc0bd88269cc7 0x3996368891e82ff 0xc011822904d1 0x39a6099885c9ccf)) (q (w 0x202267bc56319ed 0x1d6419e48098ac6 0x39ae66289428eb3 0x23f2654cca90d89) (w 0x208247ec3cf07ae 0x1046484e6d8d92 0xe2a648c25904aa 0xb041814e6f84fe)))) (q (q (q (w 0x79c17381ae9ce3 0x3dc07d80089ce7 0x128625086809ceb 0x5b40b4806b0aa5) (w 0x32962338ca49cef 0xb2c33c873f0ff1 0x19ac5dc42cb85c6 0xf6c04980388e7f)) (q (w 0x14c024824a8127 0xeac1f588e88497 0x23a25dcc429084e 0x9644a1889d0386) (w 0x39ee3af88bc9cf3 0xaca73ec60b0e79 0xace051809f03ee 0xe5a57ac31d15e9))) (q (q (w 0xa941cb4e7f853e 0x1b2421d8ad69d03 0x307660e851e9d07 0x92612482430145) (w 0x1a42742c52902dd 0x14dc3b949299252 0x2d3e1968b4e9d0f 0x2b7a744c56b0d7d)) (q (w 0x30c44104adf86c2 0x10f621e8b9a9863 0x2a425cdcbff0ff1 0x1041094e8b8a76) (w 0xa5414d81b68427 0x14ec29b87789d1b 0x3a464ee8b3e9d1f 0x2e6e1738b9b0cf1))))))))) (q (q (q (q (q (q (q (q (w 0x962749cadf0d79 0x29fa109c2550426 0x14ec7434a7f89c6 0x3a563248d869d0f) (w 0x3a5e336867719e9 0x2afa74cc5c90ef1 0x72a74dc5b1079e 0x72e12a8257001e)) (q (w 0x1ba274ec0130391 0x2274fc321062e 0x1a2435e4ea1827a 0x18c0b446898c5e) (w 0x1b8c38f81ca9d47 0x1454246846c9d4b 0x1456110826888db 0x17d24e5c07b1395))) (q (q (w 0x14bc2ba4ea78fa6 0x20345cb8a589d53 0x29fc3748e8f1232 0x24643d68c4d0712) (w 0x1a725cbc9190ec2 0x10dc48f4eab8a12 0x185e38986169d5b 0x3abe69d823d13d5)) (q (w 0x1692758c4530c85 0x153c6944eb39522 0x2bc453485870b06 0x3ade1468cca9d6b) (w 0x219429f843915a1 0x3aee0dc83029d73 0x3af636085f10a3d 0x6da75fcb0d1489)))) (q (q (q (w 0x6441cc4ec186ea 0x3b0c6d6871c9d87 0x111429f8ad09d87 0x3aa2762c9f9118e) (w 0x3b12754c6c9088a 0x34a42c34ec58d92 0x99e0ff82669d8f 0x1fa764c2e9133d)) (q (w 0x743f64ecb9a56 0x761778123023e 0x1b8a3f6c02318dd 0x19ac5d2471f8e3e) (w 0x3b362ef8cf2974b 0x3b3e5c784ff0b05 0x34a2768c4a302e5 0x3b4e2c185850a02))) (q (q (w 0x1b8a76ac2c30ea9 0x1b3c70b4ed786b6 0x3b6e2228ad09db3 0x174276ec27f1725) (w 0x3b7e2d285a9078a 0x3b8630c844b15b1 0x190c4ed84150745 0xc840dd82fc9dc7)) (q (w 0x3b9e305862e9dcb 0x81c0e081bb13c5 0x138c2b84ee98402 0x3bb629786be9dd7) (w 0x259a50fc209143d 0x15445194eef9466 0x952778c5850b0e 0x127c7714ef38402))))) (q (q (q (q (w 0x3bd61f58c1c9dc7 0x13aa77bce8718a9 0x952275c7170f3e 0x1c5e4a58c9f04ee) (w 0x190c322861d1775 0x35262258d488f3f 0x82419c4ef98f3e 0x6b417187d91df7)) (q (w 0x1afc20284930fee 0xf1c3a9898f0d82 0x25845f287610ec6 0x14bc1aa86d90716) (w 0xce40578c00835b 0x34ac6444753867a 0x76464a83091b0a 0x34c41768ace8ec7))) (q (q (w 0x30066a08a6e97cb 0x9926a0c58d0cad 0x2277ecd850452 0xd40924eff81ea) (w 0x17542288644824b 0x3c0e13f88189e03 0x3262782c5bf1265 0x142c3504c99899a)) (q (w 0x1f3476f4f078bb2 0xfac50d4f098dd2 0x3c2e0e68d869437 0x3b4a786ca330b05) (w 0x29147784ed3833a 0x8243ac4f0f8a9e 0x3c466948ef08eb3 0xba40d9801d060d)))) (q (q (q (w 0x2c7658e863e803b 0x3c4e2e982a11561 0x95a78ac66d10e1 0x1f7a78bc27d00ea) (w 0xdc40db4f1988ce 0xe942dc4f1b86de 0x2c5e58b88f89e3b 0x27ca78fc26b10e9)) (q (w 0x8fc69d4f218756 0x31d44cf4f23848e 0x15cc26a88409e4b 0x36dc6044c45988a) (w 0x3026622853f10e6 0x23e2622cedb110d 0x15d42b9844509aa 0x3c9e2ed81b69db7))) (q (q (w 0x38ba794c5db0b71 0x1d844f34f2b894a 0x1b2447149e79232 0x3cbe2978b129e5b) (w 0x211e5038c3f108d 0x281e5038a2b1095 0x2112515c1b91e39 0xeac4934c3f81d6)) (q (w 0x3cce75688869e63 0x27f279ac925123d 0x2a8a4fec27d00ea 0x18043c84aa3863a) (w 0x9fc53a460180b6 0x220c79888848f23 0x14bc4124a759112 0x3cde13f887a9e63)))))) (q (q (q (q (q (w 0x305e21b8c1714ed 0x38a79cc52f1069 0x10e47314f3b8952 0x14f429c87789e7b) (w 0x21dc551888a8a73 0x2a8e1958ade8a7b 0x25a60e189691991 0x2a2279fc1d51b0d)) (q (w 0x6e41874f418412 0x37f27a2c2591e87 0x10145924f478572 0x2ac2592c6bb0d7e) (w 0x2b7c7474f499c0a 0x3cee79d81289e97 0x4a27a6c06b02d5 0x31b46ab40398072))) (q (q (w 0x3740b54d578836 0x36c08f4f4f8a96 0x224644888f49ea3 0x48a7a9c2d11bf9) (w 0xf243fb4f5581b6 0x1b4c13f8af48fef 0x3d6662386329eaf 0x1a72781c6d71e05)) (q (w 0x355c0b74f5b9c5e 0x1b8438081389aaf 0x3d761d58ab68273 0x3baa7afc0f91dfd) (w 0x70c6b44eeb8866 0xc7426a86949ec3 0x289c3504f638db2 0x3d9647f816a944f)))) (q (q (q (w 0x140c7b3c0dd0245 0x134c219891e8a07 0xb0c23386569ed3 0x200e0f988029ed7) (w 0x9161bb824502d5 0x32c61618cb11955 0x1b927b6c67d1bd1 0xd345d64f6f826e)) (q (w 0x3dbe09a8f6e975b 0x1a6a3a6c74d0665 0x118c3b74f718cfa 0x12c405686fc9ee7) (w 0x91c31f46fd896a 0x3dde0e18db29eeb 0x20ca735c26f1cd5 0x135448d4eb99d72))) (q (q (w 0x23c470b88f49ef3 0x385c4594f7b91d2 0x221a7bec8ab115e 0x1cd412c8e399c72) (w 0x3e060cd83969eff 0x3e0e48f8a8d1b6d 0x3e16457820911e1 0x223e41b888f1d05)) (q (w 0x8247c3cc1f0d89 0x3f45c08dfc9f13 0x6cc0da82b49703 0x3e360cd8b709f17) (w 0x221a63dcc7b1055 0x22ba7c7c8791276 0x39a45444ca39946 0x3cf679e882a9f23))))) (q (q (q (q (w 0x20ca7c9c9051995 0x3b1646688651d8a 0x2b6e1858adb1dfd 0x15c277fc80d1451) (w 0x222c41584d5088a 0x21127cac8871aa2 0x111448f4f97830e 0x21140bd885c9f33)) (q (w 0x3e7627388b29f37 0x10e442084e7104d 0x36da7cfc5730aea 0x20a26dbc4391bc6) (w 0x5fe0bf8843030a 0x296248ec91d1f3d 0x21226f1c56713c2 0x14fc4394f9d9f3a))) (q (q (w 0x3e8e29f886e9f43 0xe627d2c52f1f3d 0x30b27d3c2ab032a 0x6cc0f881f91752) (w 0x3ea60c288449753 0x5ec4374fab9056 0x361a0bdcac310ae 0x37dc35f4fad9372)) (q (w 0x129c0704faf91a2 0x4127d8c16902de 0x2ac4184830b03ba 0x3a060ca8e809f67) (w 0xdd41c9824102e1 0x3ce46778d008483 0x172680cf9f1f4a 0xdd4740440b8816)))) (q (q (q (w 0xa9c7ba83929d03 0x3e9659883949eeb 0x154a7dace81032a 0x4040044fb7881e) (w 0xdcc1c94fb981fe 0x15dc21b8fa29f77 0x3efe1f285269f7b 0x23da7e0cdeb1859)) (q (w 0x3ef42b94fc394ae 0x3c5448b886a9f7b 0x3cfe0d98f3e9f8b 0x23e27a4ccad1e91) (w 0xf745e54fc39f86 0xb3461685e7073e 0x341c48b4bcb9562 0x3f1e4208923107a))) (q (q (w 0xe4c0d981d51b35 0x6cc7224fc9855a 0x14fc6ea85729f97 0x2ad2438c8f310e2) (w 0x7c41c94dd58b7e 0xb727e6c3091562 0x1dd443f4fcf85da 0x20ac5b9885c9fa3)) (q (w 0x247c52c84390a7e 0x3e9c6354f339e66 0x1ad46ba4fd3872a 0x16fc5578ac31232) (w 0x3f4c4154d75886e 0x5d47cd8fa91fab 0x3f5e0848f331f53 0x174c5588663153d))))))) (q (q (q (q (q (q (w 0x22127ecc5e10bbe 0x2ecc4434fdb8d56 0x222c350869d1fb2 0x133426b887d09ce) (w 0x3f4a7eec24d1fae 0x38e44994fdf832a 0x3f7429f885d1fbe 0x3f6444384370b7a)) (q (w 0x139c44586a10d3a 0x3f5c26684d710fa 0x24ce0848fa9049a 0xab47ebc5d713d5) (w 0x10dc4434fd98362 0x3f7e3578fd09fbb 0x19ac35d86af1aa1 0x3f8474888149fc3))) (q (q (w 0x16f42e988870c16 0x139c44586a10d3a 0x1ab44428f33099a 0x36847cd48159266) (w 0x42440a8da182ea 0x3f2c7a448159266 0x7e469e83929d23 0x222c3508e911796)) (q (w 0x3cce2b384cd09ce 0x20547998da11fbd 0x24cc084824d0d52 0x24ce3548888902b) (w 0x293a6d0cdad1d81 0xe42527c029097a 0xe42760c19118d6 0x45c1ca4f3386f2)))) (q (q (q (w 0x1a846168fc105e2 0x32a27e0c5d31bd2 0x36845334fe18412 0x294e07a8a529fc7) (w 0x13127accf590c61 0x199e07e8dfd0cce 0x3f967c582f10725 0x1314091849d01c5)) (q (w 0x332a071c0fd1bfa 0xe6224ec2810fc6 0x3f9e0c88fe303f2 0x3fa60d881f91411) (w 0x3f9e6d68fe71859 0x326a7f5cacf1b0d 0x1314187802b018e 0xae07e8dfd0992))) (q (q (w 0x3fb659a8de70731 0x1c541cd86150105 0x19d433b83310e9e 0x10f43fe8917156a) (w 0x20e48c87dd0b7e 0x6cc0d882ab1e65 0x2ac46e48d868663 0x20f43058d328737)) (q (w 0xb440db47159076 0x37261268ab10e9f 0x133426a802b10f9 0x23c4705812e8057) (w 0x182c6824f3391ee 0x3fbe3368cc09a0b 0x3fc647588ed11d2 0x20ac3f484450dd9))))) (q (q (q (q (w 0x36541558c1f110e 0xe641a68c6b04de 0x6441048dad14ce 0x1a944428815108a) (w 0x39a477a47e990f2 0x2214353887f1fe7 0x217429f835f0d4a 0x1a9444282090fd2)) (q (w 0x3f8c42247e990f2 0x3fd63f48f3f102a 0x1c645148fdb10fd 0x1b1440687a70de6) (w 0x3f044438919127a 0x222a7fbc35f1112 0x14fc1af8ff71c82 0x1fa44448ff510ba))) (q (q (w 0x3fd643c8815108a 0x6446d68d950731 0x221c0158aae9fef 0x3f9c44589f51fee) (w 0x222440a8845049a 0xae7fa88830fd2 0x31ec7c683310bcd 0x1334285857302ea)) (q (w 0x222c335869d0d36 0x14fc1af8e410d7e 0x1eb4406802b10ba 0x3fd43f488891232) (w 0xae40a884510f2 0x3ef2198c35f1e81 0x2a523f4c9190f5a 0x3e8453b4f418c16)))) (q (q (q (w 0x7540fc85b29f7b 0x3fd64bf8c809fcf 0x3ae27fcc19b1501 0x302648c87ad1812) (w 0x247c7e384451f45 0x3ae648c87fd14b2 0x159c75c84d51d89 0x13547ef4eb98d0a)) (q (w 0x3f0407e888b10fa 0x3b1665686a91c7e 0x135422f8b0710f9 0x27d47ef8bd9099a) (w 0x220c74889c71116 0x222412686ad1d8a 0xac40a88450d52 0x31ec42e853f188a))) (q (q (w 0xac40a88451526 0x66c6d24b079056 0x20544228b07188b 0x14fc676402b8056) (w 0x1eb40bf8f831f3e 0x1114437417f9232 0x360446548159052 0x247c54688149053)) (q (w 0x30b47f2869a960f 0x187c208824899db 0x19b4557461f8c42 0x5ee0bd8a589b03) (w 0x21b2762c665196d 0x26ca7cfc8671436 0x7ec1f049b386ea 0x6600c809287c3)))))) (q (q (q (q (q (w 0x3ada049c5651991 0x2fc6864cc98dae 0x10f6364843c9a1b 0x284253fc55f14fd) (w 0x17847894a118d96 0x34ce3678d329d6f 0x3baa754c55b1d51 0x125c5954eeb8da2)) (q (w 0x3b361cf8ecc9657 0x2ee275ac18f1d69 0x1b2c7974bb98ac2 0x15762ae8eda9e27) (w 0x29d253cc56314f1 0x1b1c7ac4a758aca 0x2e6636b8b989db7 0x3baa53fc6d114fd))) (q (q (w 0x1b2c776455f8abe 0x310e2b18c429dd7 0x305a6aac0c71aa9 0x1b5c3c84c178daa) (w 0x15862b087f28f23 0x2b5a369c6d315e9 0xaa477c47f38d92 0x156e2ad8f1295af)) (q (w 0x23aa238c56508e1 0x3f1a2b2c8f91e66 0x182c41d4af5888a 0x3bb6319862f088a) (w 0xe6459a83691bc9 0x946434ef9872a 0x8f40db4c879696 0x379e7c58de69e27)))) (q (q (q (w 0x20cc41c8f690f19 0x1e6c52c891f0806 0x182c470478d927a 0x1a3c62386bc9e5f) (w 0xca4487898f0a82 0x295c40f8a871c82 0x380a623c66d06be 0x18cc33b8675065e)) (q (w 0x380e34786950c5e 0x2c6e3d189f71635 0x3cce1378f7513d5 0x9bc21685bd0c8d) (w 0xeac4a180930b46 0xafc5484f5980ea 0x194c307861108c6 0x19b42c6873d17b2))) (q (q (w 0x207c3f788210fa6 0x3e8e01588809ed3 0x1af42a1854106cd 0x21743058b7d0652) (w 0x221c2e48885108a 0x27d448d868f03de 0xd9e48c87fd101a 0x311c7e0c6ad10f1)) (q (w 0xd9c443884510ba 0x21121b3c88b1112 0xd9c43e8fc789b6 0x6e453a43679116) (w 0x271c32982b90612 0x29d640f87ef1106 0x32a407380e90415 0xe944f584b504de))))) (q (q (q (q (w 0x16cc2d88f750372 0x260c2cd888514ea 0x1a3c0f785bd103e 0x246c19489190ffa) (w 0x3a638c887e81cf 0x39c35688790d56 0x1b143798919101a 0x211442e8a870f46)) (q (w 0x39e444836713ea 0x39a4bcc979109d 0x222c073c87d1f8e 0x29d67d18199033e) (w 0x1a9c43c8c7710fd 0x1a947efc8850d52 0x3fee42e86c50de6 0x29d67d1819914ea))) (q (q (w 0x3d664158f591c71 0x3ff64158e391995 0x221a6c4c5291b11 0x16f441089dd1ffa) (w 0x6841268e9119da 0x3d62748cfa314ea 0x82439e8c1f0c12 0x21fc3558885138e)) (q (w 0x1bcc406835f0e32 0x258c3e287d30f4e 0x21e4441885d12fe 0x24f436289191112) (w 0x6840cc8e911042 0x16f47734e919f46 0x9346768e39110e 0x26bc2668b7e99db)))) (q (q (q (w 0x33b46568bc51c7e 0x1e6c41089dd110a 0x29d40d086ad127a 0x3cca5bfce911f46) (w 0x8246768c1f0ba6 0x1c6443f86ab110a 0x1e9c379880d06be 0x222443c885d13ba)) (q (w 0x208449e86c51232 0x6840cc8e9116fe 0x29d643e8fa314ea 0x21e25bfcc5f1789) (w 0x2172676c8851fc2 0x6647fd4e919fbe 0x3e2253acfa314ea 0x3b9e44288791c72))) (q (q (w 0x1f8e30587e31a65 0x3cce59d8d13036d 0x1c644694f5992ca 0x4ac15c834a9f13) (w 0x161c56a850e9fc3 0x379e6f38b349ff7 0x34767208d1d14ad 0x136c6ad89791085)) (q (w 0x14d472049798cda 0x23444628c6b10ca 0x27746994fff869a 0x229c29a8860a003) (w 0x39b44ee8edaa007 0x22cc2338a5a9db7 0x296e43988dd1c1a 0xe52802c0550a4d)))))))) (q (q (q (q (q (q (q (w 0x38a4720500794ea 0xd9a804c87f1112 0x3902805d00706da 0x403647388e513c2) (w 0x311453a824d1df1 0x9347f64c45a016 0x29d4622836706e6 0xf141f34367a00e)) (q (w 0x1d5429080ab002a 0x39a42338c19177e 0x23642e48b328157 0x160c287848b0156) (w 0x14a480186bd03de 0x3474720866d0d1e 0xde468c82df12f2 0x260c48c880d0ffa))) (q (q (w 0xd3454387a3103e 0xa941cc40ab98d6 0x296a055c0ab12f3 0x22247ff80ab18d6) (w 0x29d480383671502 0x2ae0158881188a 0x29d41cc824d1bcd 0x14a47694367988a)) (q (w 0x3be61a68e411bcf 0x3ffc77c8eb514b5 0xe5444083671502 0xac62280ab14ea) (w 0x393444340ab9112 0x7bc0db82df10fa 0x1334287868f0916 0x1af429485831496)))) (q (q (q (w 0x1ff43368d1d1c82 0x8fc1a68919101a 0x2a047d183950732 0x22244458a7506ce) (w 0xad47c58de486cf 0xad61ca8399047e 0x34a4245ca690b0d 0x143e76985450a8e)) (q (w 0x2ac1268fa3056a 0x2172055ca7506ce 0x21fc43c8c6b0e32 0x259463580e6856b) (w 0xe5444580ab14ea 0x14045c740e794ea 0x390429483678b06 0xac440834d1112))) (q (q (w 0x29d405580e7072a 0x2ea40db40ab9116 0x234a073c23f06d2 0x22a443487190d56) (w 0x30b47938fea8a03 0x824470850106e6 0x20344ba87a3183e 0x22a448c8a870d8a)) (q (w 0xd3401588e501ce 0xe541cc823f04de 0x30b2280ca750156 0xde2525c1b303f2) (w 0x21404f4a5b9f6a 0x36fc6948a55082e 0x1a6c1f08fb3000e 0x77434e84ff136a))))) (q (q (q (q (w 0xba417889b91562 0x9342808b3514b6 0x292c1ca80e7047e 0xf860558a750732) (w 0xba41788eb70d35 0x30b42e9839a882f 0x39c52583e1082e 0x93405583950732)) (q (w 0x182c69940ab94ea 0x9ec4a88cf487c3 0x24a280c60b1cfa 0x10ec49d4a5b8876) (w 0x29d45408ee69277 0x2ac80386a9069a 0x1a9c8018b009753 0xd340db88ad06e6))) (q (q (w 0x2ac80386a9047e 0x19d420e8eda9603 0x14d4099851f0d7e 0x6e4353825911ae) (w 0xb7c1b989b910da 0x307c4488209036e 0x1b1440687a312fe 0x2c0448c8a871042)) (q (w 0x1aa45d4826f069a 0x2ac803823f049a 0x22bc7c28f86883b 0x1aa4137834d083a) (w 0x2ac35280ab200e 0x22463548878883b 0x25446254b018156 0x182c50f8209067a)))) (q (q (q (w 0x29d420e83989753 0x31160998c7e883b 0x20ec4dc81b91965 0x25fc60f8209036e) (w 0x9bc1a688210d8a 0xac453a8399047e 0x259435290070732 0x2c04055841d14ea)) (q (w 0x232c26d88548157 0x21ac09988d4883b 0x2c0614c887494eb 0x6cc43a81cd1b35) (w 0x2c060558b010726 0x20066998801122d 0x9941a08ecb060d 0xc1e0e689d71b0a))) (q (q (w 0x24643d68f951101 0x245e16a80088683 0x21042ae84450f65 0x239c46888f911ea) (w 0xc246be830a8abb 0x20023d9c45d1c66 0x237c400c60b0cda 0x312e47288e311c2)) (q (w 0x312a3d9ce050f65 0x9bc0ba8d711e6a 0x1f741f04c4b853e 0x246447188e111be) (w 0x5d46258a671d72 0x21d41c9829f04de 0x64442d4c4b8156 0x15743058fa117f2)))))) (q (q (q (q (q (w 0x234447c88f51082 0x9bc14f8c4b11ce 0x2ac43a81750726 0x2fe60ec8b828abb) (w 0x21d4580859b0aba 0x360446f455d8156 0x3582625c8e511c6 0x2494604891f0322)) (q (w 0x3e4c41b4c0982ea 0x24643ee8c0911c6 0x3e8263fc39304de 0x247c568885b14ce) (w 0x234447c8841088a 0xe4c14f8c7f11ce 0x216e055887502ea 0x222c6048341118d))) (q (q (w 0x18144df8265012a 0x216c0ec8b830d56 0x2c0405588750aba 0x233426d8856812b) (w 0x157614987b28683 0x1ece55a8a571be5 0x216e46484db10a5 0x21d4580855d0725)) (q (w 0x15760558095033e 0x22bc45584db1001 0x22b442488a51162 0x31fe1af8ff09003) (w 0x31fc6998d05155d 0xf8442d4cb39f8a 0x20344438cb3083a 0x200448c87dd0ffa)))) (q (q (q (w 0x2006137839287c3 0x6642ae888b07c2 0x341a1f0c095033e 0x16fc55789191aa6) (w 0x21622aec8871106 0x3eba659c8431be2 0x32cc26d886506be 0x18cc21685810a52)) (q (w 0x16fc48c87dd101a 0x157442d8341099a 0x222c400834190f2 0x67c0cc83e10d5a) (w 0x21d21f0c0950342 0x33d62cd880197f2 0xc246e880bf0209 0x2fe430289bf192a))) (q (q (w 0xf8467a887503b2 0x2c040558095033e 0x27d443888e4812b 0x334447143e1955e) (w 0x20347f88d7107c2 0x297434843e19232 0x182c2a08aaf10e3 0x23844828e410cda)) (q (w 0x3ae447288e310d2 0x20347f883e10336 0x5d448c87dd0ffa 0x20721f0c34d18d6) (w 0x182c63588e71f42 0xd341f088f911ea 0x2394623885087c3 0x24643fe8fc5151a))))) (q (q (q (q (w 0x5d46b88879110e 0x66c604888099a3 0x23e2668cc6b19a2 0x33d648c87ad1f7a) (w 0x1ab466888e718d6 0x366a1f0c17507c2 0xf84668c1d91372 0x25458080ab10ea)) (q (w 0x2c0670a8aae87c3 0x10747e38df71981 0x221c48c880d1602 0xd3448c880d1fe2) (w 0x311c4294cc19116 0x1ff47e28b0111da 0x13a45994b019232 0x1a44145832909c2))) (q (q (w 0x37dc419884d0d7a 0x2c0442d85bf1f8e 0x21e448c87fd101a 0x1ab44458341110e) (w 0x21d21a0c34d1982 0x6841a088338ec6 0xe3c1f08199033e 0x21d204ac0ab012a)) (q (w 0x2ac04a83e1933e 0x274a42dcd3d109b 0x3e844ad4b019b86 0x3c5435e495b91ce) (w 0x220448c8a8d101a 0x18244ad81750c12 0xe3c1a6817513a6 0x213442d8a0b1ae2)))) (q (q (q (w 0x374c4eb495b812a 0xdcc1ba81b7039a 0x33441c7895b032a 0x256e42680ab10ea) (w 0x2c0435589e11039 0x282c4e98609048e 0x21d4668895b0322 0x21341a6838f10b6)) (q (w 0x31d240ec0950156 0xa840d0899f060e 0x136c1af8842860f 0xd7c45248439ab6) (w 0x9aa421c84310ca 0x14d478a485b9ba6 0x1af468486c10d7a 0x1fc0038dc090cb))) (q (q (w 0x216c0eb85ff04d2 0x91c1bc8b011d92 0x21346688a0b13a6 0x68443a82a1060e) (w 0x25440e8199033e 0x31d41ca40958156 0x25443a83990532 0x26f41ca43078156)) (q (w 0x213675c8880903b 0x213442dcc7b1101 0x213467a88e6909b 0xe6414f881d10b6) (w 0xe6414982991f4a 0x213604a80ab10ea 0x20741ca829f0681 0x25442680ab10ea))))))) (q (q (q (q (q (q (w 0x21d414c839518d6 0x4a21a0c0950156 0x15724adc5871b1a 0x7407c895b099a) (w 0xa64137837905de 0x36841ca8293053e 0x21d440e8299109a 0xd041ca80ab060e)) (q (w 0x3f0a00ec88b012a 0x741cc43078f66 0xa841cc401d812a 0x742aec8750683) (w 0x21d200ec0ab012a 0x241470140958e3a 0x20dc42887dd0ffa 0x278452c891911c6))) (q (q (w 0x35c443a829f0d4e 0x1ece13780ab003a 0x237a426c5bf110d 0x1ff4347884d1812) (w 0x35c17989190cd6 0xc2418581d7020a 0x5d43d9871d05a2 0x2ac00e8875053e)) (q (w 0x3e6442047b39ae2 0x35c43d988e711f2 0x2ac43a829f02ea 0x1af430588868f67) (w 0x1a3c421841d1813 0x19ac3fe880d109a 0x3042cb86691232 0xc2c0eb81050d4a)))) (q (q (q (w 0x220c0db82d10612 0x1ecc0cc888b109b 0x1aa443a82930532 0x333a3d9c0ab003a) (w 0x1c542df8633088a 0x311c7a088e8988f 0x19ac48c87dd110e 0x1a9c35282f313c2)) (q (w 0x254168830b0222 0x7443a829f04de 0x1ecc0cf81910156 0x199418440959116) (w 0xa6404a8bf903b2 0xe3c055801d10ea 0x248c0ca886a812b 0x2102088c91f151a))) (q (q (w 0x29642ab8fa1032a 0x1f946c48a288f67 0x210e26688431247 0x2182623c0950725) (w 0x220263dc8a9151a 0x1fa44344cc1951a 0x110c3b947e99982 0x330614381af0806)) (q (w 0x1e323f4c1750fd1 0x24643d687750aae 0x19d43f481951102 0x155e6b88175155e) (w 0x238c3ba86a711b1 0x44446f478d82ea 0x1ecc473411182ea 0x35c43c681110aae))))) (q (q (q (q (w 0x24643d681750c92 0x1f946608e028aaf 0xcbc442882b1452 0x246440687fd0fba) (w 0xb9c2df8675108a 0x10723c6cdd5155e 0x222c2df878d1086 0x6640d08883110e)) (q (w 0x1a9448c880d0aae 0x311c1a6801d0d52 0x1eb40cf8baa883b 0x135458345579232) (w 0x5d42ab88cd11c6 0x155e0cf81910336 0x23e447a8fa11451 0x2464406855711ce))) (q (q (w 0xd3420e8191033e 0x1d8c00e86a5188e 0x2560558875012a 0xe5414c82931661) (w 0xa7c1cc441d8732 0xa64149884c8aaf 0x1aa443a80950732 0x38323c6c01d0156)) (q (w 0x182c3d9cc410d4e 0x1e3445988f510e6 0x1aa448c880d0d4a 0x2ac43a841d003a) (w 0x1e3447c47e9812a 0xdd44c6478d8fd2 0x21d420e878c8fd3 0x33623c6c0950156)))) (q (q (q (w 0x20740ec83971b0a 0x31741cf80389087 0x338433486a70906 0xbc416882ef14a6) (w 0xe6414f8299072a 0xe6414c8293036e 0x25442185970f1a 0x2ac35488750d4a)) (q (w 0x357c5804039803a 0xa844cf8a0b012b 0x1e360fa8efc8907 0x267a421c9eb1602) (w 0xa84421848306ea 0x2ac426c6a910ea 0x263600e80390d4a 0x9ac6958ec50621))) (q (q (w 0x25c03f82a103b2 0x190c114823b072e 0x36ec1328d8504d6 0x1aa443a82a103b2) (w 0xe435280ab131a 0x1a94426401d803a 0x24643ee8ffc8073 0x220c3f188848157)) (q (w 0x9bc3f1c88b110e 0x238c7f788e0909b 0x68471c498d91ca 0x20343f1802b131a) (w 0xa044204b079232 0x2c1c47388f90342 0xac3f18393069a 0x19b448289288fc7)))))) (q (q (q (q (q (w 0xe6442687e29253 0x239a3f1c875109a 0x213647288e31252 0x24a635486ad0fc5) (w 0xb34583c1cd036d 0x2eae703830b061e 0x311e336858d1af1 0x182c2df862d107e)) (q (w 0x221c7218882907f 0x33461848cc18372 0x207c397871d059a 0x87403d826299b3) (w 0x40407f81cd0012 0x381c0d28bab036e 0xe4c1b683690732 0x159441f888499c3))) (q (q (w 0x27dc3ee83090572 0x20341a68ff1150e 0x33840d08b071232 0x33641cc839306d2) (w 0x24a400e888b1c0e 0x1f8a41fc6ad0d52 0x7441f8dfd05ae 0x24a47038b069253)) (q (w 0x37f407e830f059a 0x20fe356801d107e 0x24a66c381f10735 0x3cba088c9070221) (w 0x4442df8d331dda 0x21aa583c9190fba 0x34ca63fc8ab18fe 0x2c1c0cc8c7f1a36)))) (q (q (q (w 0x159448c880d0fba 0x1c52583ca8713ee 0xae458347159c02 0x334441f829f04de) (w 0x2c1e40f872f0fc6 0x2c1c1ca8cc11371 0x1f8c38e881f0e5e 0x23d47418840960f)) (q (w 0x9bc14f8b0711f2 0x2d242d34b078fc6 0xb740dc8305018e 0x33445a4c2e91b0e) (w 0x330640f872f0b7e 0xc2424681b91d65 0x163415c82bf17b2 0x390435e860f0c22))) (q (q (w 0x382c4788565115e 0x1cbc7f88cc111ee 0x2a1c40f880d13ee 0x25f2660c34d1232) (w 0x6e42d285c30b82 0x19c45bc82051f5a 0x1af436085f50ce6 0x163440687c50fa6)) (q (w 0x23d448c8e6d0c16 0x23ec47c88ef1166 0x20fc1c9834d1982 0x1c542b24671803a) (w 0x1f7440689f718fe 0x1c746d68919150e 0x37f415c829f04de 0x7433887e3160e))))) (q (q (q (q (w 0x25f2338c88b107e 0x1af45bc84950ce6 0x400a38ac35f1882 0x328a3f1c6c10d4e) (w 0xd345d487e3032a 0x9bc13a83990726 0x19243058d3304f6 0x23840d080aa84eb)) (q (w 0x15441bc40ab8056 0x161c2c2823f1462 0x18cc21680ab072a 0x1f8e01588e104de) (w 0x8fc3f181b31b91 0x9d405583950732 0x1b1437985bf05ea 0x2ae48c880d0fba))) (q (q (w 0x1ce43b98443051d 0x37540f58713035e 0x27841158923099a 0x16fc3f2840306f2) (w 0x1af433b8a29092a 0x3ce213ac60b069a 0x6540cc8881088a 0x16fc3f2837d04ea)) (q (w 0x248a13ac34d1452 0xc2c33489e10f86 0x1a9c13a82d106e6 0xd3451486bd0cd6) (w 0x34cc13783990726 0x2ac44285bf0c16 0x7448c87dd101a 0x220c338883f0b2e)))) (q (q (q (w 0x21d41048c1e8157 0x2ae055888684eb 0x209a147c83f10f1 0x442221c4e7088a) (w 0x1ecc43941118332 0x3aa435388dc8e73 0x6640ca88e71082 0x24643d688f902ea)) (q (w 0xd3413782748f67 0x1ecc1ca8399083a 0x203439c88b30d8a 0x23d430588b31232) (w 0x20fc33880ab11f2 0x341c2ad88348157 0x9d640a844506be 0x19c64728f8910d1))) (q (q (w 0x9d4273819b1965 0x278433885750ae6 0x1bcc0ba80ab0d56 0x246440687ad0d8a) (w 0x9d61478a870f46 0xde239ccf8b1251 0x2d2455881b30362 0x6da39cc7390726)) (q (w 0x21fc29a81330196 0x5d41c782930532 0x73415a88888197 0x217406583931f5a) (w 0x1f142df87390d56 0x203436286f31cda 0x220c54387a31232 0x2ac00e82750342)))))))))) (q (q (q (q (q (q (w 0x161a065c28f107e 0x28c467c427588b2 0x240bf83f50ce2 0x1e8c43286090c0e) (w 0x246454386f3101a 0xa7c12e86ab0d8a 0x37f471d8ab119fe 0x8fc0f8837905d2)) (q (w 0xe541cc834d1f5a 0x20fc2cc80ab003a 0x32c443417f851e 0x32e05586a502fe) (w 0x3c2a0bfc5291c81 0xa4c1c9428f8366 0x110c57a42b586ea 0xdcc1c9826f0c66))) (q (q (w 0x21d414782b5036e 0x24643fe85bf0056 0x13845998a5c8887 0x19b4197832909d2) (w 0x213447288511896 0x27742df880d0886 0x64473681111232 0x24a2088c199032a)) (q (w 0xe641ba8373132e 0x20fc0658111072a 0x222c05586a5110e 0x38e4741882a8157) (w 0x3e8c065c1a1110a 0x44644388750d5a 0x4445fc8fe70ec5 0x44605586ad0b36)))) (q (q (q (w 0x22a41af8a8b1319 0x32e01580cb10d2 0x1e8c44480e910b9 0x246454386f3101a) (w 0x3a635588790d8a 0x32e08888750196 0x166a194c2811275 0x3cfc0658bf901d2)) (q (w 0x32e44380ab0222 0x38e4415843b1f1d 0x3112074ccc5110a 0x221442e887f0a6a) (w 0x684074411190f2 0x21d401586a51102 0xcbe44380cb0d52 0x1d8c33282991705))) (q (q (w 0xcbc221c1d90612 0x4032065c0ab0196 0x9d2197c02b0d5e 0x16dc1da84bd148e) (w 0x2cd40ea81f91c7e 0xaac1ca8399047e 0x166c43a832f036e 0x7405586ad06d2)) (q (w 0xe541cc823f069a 0x33b443a42758196 0xcbc3559008865f 0x9bc13a8fad0372) (w 0x32c1ca8399069a 0x34a45188a4284eb 0xd7c804432f8892 0x1aac224c87910ba))))) (q (q (q (q (w 0x1a9c088888689c3 0x9d435488750d4a 0x44440e83988223 0x238a065c0ab0196) (w 0x21d401588e1111e 0xdb41ca8199032a 0x2202088c0cb0d5a 0xac06582758332)) (q (w 0xfac502467190ea 0x2ac79f8dec8e73 0x1ece33881110196 0x21d4074c0e9110d) (w 0x19c43d98fd30d4a 0x1d8a088c0cb0222 0x3cf444046718532 0x14402481710a52))) (q (q (w 0xc246c38fb905d6 0xa7c0ba8199192a 0x26fc132881d071e 0x32c2cd86050d5a) (w 0x740ec867117f2 0x44422181110156 0x21d2055c88b0156 0x7d44f540cb9f46)) (q (w 0x32b45588309055a 0x271c32982b90d5a 0x27dc441888913ea 0x44605586ad150e) (w 0x110e095845f1f7d 0x8244f28bd90bf2 0x287436286f30b1a 0x11241af817f150e)))) (q (q (q (w 0x21e4441885d110a 0x66444488750cda 0x22040cc84e10196 0x112608888750056) (w 0x22241af817f1739 0x2ac0bfc87910ba 0x112408888751f46 0x25946f64111803a)) (q (w 0x222c22481110156 0xc241378c808223 0x4024702834d0726 0x33143628735195a) (w 0x1abc7e488810342 0x9d405581110056 0xf32224c8750056 0x16f41d2802d09d2))) (q (q (w 0x16ec3728773085a 0x6e40d786430c7e 0x4c42a085430c12 0x9cc13c80af057e) (w 0x390435e825b04de 0x8244a18a1f13ca 0x2114442882b06be 0x203440f887910ba)) (q (w 0x1b1437987351232 0x684662819f0cda 0x9ce270859b1112 0x32a13cc5351be1) (w 0x21d4055811104e6 0x21d401582750892 0x3f2479942739116 0x44413980cb02fe)))))) (q (q (q (q (w 0x3f246f680ab003a 0x76055811104e6 0x15142a38ba30745 0x7444540cb8d56) (w 0xd7c1048f90803b 0x21e442e888510fe 0x1aa443a86a50d4e 0xac13a801d803a)) (q (w 0x39ac1cb411190ea 0x720bfc34d16be 0x2ac08889651bda 0x39a429a8ef4803b) (w 0x221443f820906be 0x310a088c87910ba 0xd0c6fc42738f4e 0x2ac00e899f18ea))) (q (q (w 0xd34804888a84eb 0xa8424186ab0726 0xf3613a80ab003a 0x112615082b51085) (w 0x112430d8fbb036d 0x9d414789d3079a 0xe4055801d0542 0x1d8c055801d049a)) (q (w 0x76055801d0542 0xe666289471109 0x20aa055cb091561 0x5de422885d02ee) (w 0x238a13ac58d1eb9 0xf3647c88cd09aa 0xe9432b8a010b51 0x112626284c908be)))) (q (q (q (w 0x14c453b89711885 0x39a443f44e18266 0x1ece0e68d8489d3 0x14523f1c2d91c75) (w 0x16fc65c451580f6 0x241c48687fd10b2 0x2056183891909ce 0x24a40ec0ff1339)) (q (w 0x3e5c43d4827886e 0x7ce0f981e0906b 0x95241fcd811181 0x20fc45f484d9e6e) (w 0x360442c483f9176 0x20fc196885710a6 0x228c0c38848907f 0x215c1aa8b4e830f))) (w 0x1d8475688bf115e 0x8519232 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,130868802688602808906743815),(12,114910240563337),(14,1116998822741934174),(15,109412682498185),(21,7121267441558950232111),(24,65289410570967669760229511),(27,954875282531164297),(28,91282533294896196627071023),(64,11678122127),(65,174244678729124070326476525222090766614552),(73,1504258906229702670),(74,74962293200719306162569384),(85,1035928531555983534),(101,1085494518890602715),(102,703177750965524787600633831443),(106,64383048328715367900954771),(113,7969961814378463592601),(115,9187347847351838892209),(116,1080992565912797231),(136,8634058113479888060463),(146,7969898747490334834833),(151,13651113095330943262770),(156,2139948428184489377798),(165,102265051635847),(166,119859250954395),(167,1753183),(187,85772108693537),(189,594258372572334214982023217240),(191,747788628630165314667079491631),(195,7084387477404552478753),(213,174243515532930815350438074963846827999279),(214,19940732408796442992636460055474331680),(215,222104838832168),(229,747804643539490373091471999016),(249,1035923583015133318),(254,8560081976655523029137),(261,32340684347767820887670790),(264,32038452888361113923944458),(265,747805852612901954708832616486),(288,8117436682278578372756),(290,4462605538907061055616509398958228),(292,8744693534779314937998),(293,71333560143779537324466315),(307,792729752825872427),(313,1932103070188789786),(314,108203325485551235583762519),(316,14020070494802197045277),(317,13577348635934796931113),(327,1089973376687399081),(328,33851841631294956146851856),(345,4868293345967603203088656224075916),(346,106114617548957),(357,36272091640008663909163026),(380,1378133375638200343),(387,5030636817228663644870905437028408),(404,4169446078257234583566),(407,8302003221998886633617),(408,38689574254270711154843674),(416,132504104591520),(435,1085491220019675289),(461,73148498426729119549341864),(473,827042477460491792596444201032),(477,1040455773099180166),(486,9150666047630171045977),(488,995413729243398294),(496,132504104697902),(499,3357685765020355543046),(502,1121520016703504534),(504,827043686533885362014318592070),(517,66800715464475091397607563),(523,75264524470952838343073969),(526,106114617442461),(542,1657386792259428429),(545,990912320115400731),(548,7505377983709173572520184189345890),(555,123159598211216),(557,131956429430928),(558,824256600223375531),(566,28715419697600355663151122),(567,34458149440711615975153682),(568,6937411062853300212682059015684176),(577,614091105900292558283462795420),(581,1013424279059169433),(590,4722875446808451342353),(592,136355885498585),(597,73752592532275843088703636),(607,1085497268072095913),(609,972895731106103367),(611,69521204589670402100478086),(624,34156102444244243623182365),(628,119857236893723),(629,36271058496239748084465688),(640,517290349550164463064450039035320150122540),(641,9187437903399454187670),(647,1013430323420274833),(650,1058442681200550027),(668,1837521980522823709),(670,74960116007462272821067808),(682,123160135155868),(683,106114617442449),(685,63778184716348),(686,132504104468526),(687,1585333595798208585),(688,34760233285634986286137366),(690,916150591401302634678472015922),(713,4206335084795594637352),(730,1044962122311188519),(739,13208413748962376736809),(743,36271648864101102147436584),(768,15906463915),(779,33853944816841031007174696),(783,8855504637145870639246),(817,134704335896755),(819,1094493471136735385),(824,1040437629077020841),(836,7708226811946639649682388093968432),(849,136904768684149),(866,28992077918),(873,4464535439940503601184),(877,213856219643910),(878,4169446096401391386672),(879,216055242899462),(880,218254266155014),(881,213308745809960),(882,222652312666118),(883,224851335921670),(884,224853617901608),(885,284758551601769308144737239054),(886,1657386792460615728),(887,34156102367668756306722833),(888,2810167),(889,3547451),(890,316946806159488084370820579388),(891,216057524879400),(892,3514641),(893,3186967),(894,6936816843775835016753970621267974),(898,3318043),(899,1013431426891849943),(900,3547421),(903,3318049),(904,3350817),(905,218256548134952),(906,4237634337858100592877346213997377552313024541),(907,3367567710852568978379504140460612707462299658),(908,7708172398800219968447085843800093),(909,3187015),(910,106114953126063),(911,162181455118376),(914,164380478373928),(916,17531121683048928624328710),(917,1445681871819456550),(919,3449191),(920,20335034462),(922,3547439),(923,134704336044232),(924,32644945142686766466457614),(925,3186995),(926,13355929156955920621615),(927,16711065689),(928,2596433175123707895498212230037526),(929,18136064257745605194104854),(930,3449143),(933,3547447),(934,36270136028414079079350296),(935,1094475326778867880),(937,6368958884011645846577117779017768),(938,4722789854223926706202),(940,32340979549718945017839630),(942,13872496542762679066649),(943,1441187618846343216),(945,127005875372207),(947,105561236906039),(948,36573585135081779058147353),(949,3547457),(950,218258695880776),(951,3099395317538511470598),(952,1040450275608043655),(953,222656742391880),(954,53332421574688),(955,1824024375511933004),(956,224306009833544),(957,9002857882568285814932),(958,12322906983029065572432),(959,3187019),(961,3383631),(964,22482518110),(965,3514703),(966,70730757467960454830981289),(967,2842959),(968,13577312604388260847663),(969,316943783475977141976410882070),(971,11179690730671198224406),(973,3514711),(975,9187564032779745624237),(976,1630365194696540234),(977,3416411),(979,3514715),(981,74962293200719307437859016),(985,824255500577480843),(986,4722789871818260496410),(988,74962293200719307437867208),(991,316946806196426614562297086022),(992,35063091988392191936053318),(993,119861331779735),(994,3481959),(997,36271907132035531643879464),(999,36574249303445074409619530),(1000,864776894657568827),(1001,3481963),(1002,2974031),(1003,1085494518957547718),(1004,33853944816845430664527916),(1005,1414180314733232157),(1007,1666398390298755122),(1009,133605092679827),(1010,508965588745044048),(1011,1585320400987529296),(1012,869290946961080477),(1013,3121523),(1014,1049465169229701263),(1015,3449203),(1017,508965588073840688),(1019,297140974715045566830726447156),(1021,36574286196933771651694657),(1024,74962256293718160435380270),(1025,126455515504777),(1028,1558304301049856026),(1029,96718788228419618752167965),(1031,316946806159501596269281476668),(1032,23287824478),(1034,337600322000791274460749412554602206445624),(1036,4722789856972772868128),(1037,3383667),(1038,986407080079843475),(1039,28186771550),(1040,28455207006),(1041,4722884453457749278807),(1042,576519582350270546),(1043,12322934004627232448526),(1044,8634085150470546735193),(1046,864786795631353905),(1049,127005875372078),(1050,105563317608481),(1055,4908937404822880087306338527019065),(1057,614091105900292554434501009580),(1059,1116992773347090489),(1062,11142698173774585741350),(1064,39880734556751015826053899608950243360),(1069,123155772473377),(1080,517291678899872038878513852524855158317140),(1094,12322934004627232448586),(1096,1990714),(1100,67707852753721205614714937),(1150,1094495120404390089),(1151,14832836817),(1152,3383655),(1153,2941231),(1154,9150621011627119288416),(1155,9150621011629736509529),(1156,69518842983037269615321177),(1157,423374102322216989),(1158,9150666047626010296409),(1159,3449209),(1160,299615645461891771489036132384),(1161,119311441690777),(1162,3383599),(1163,842273747645841542),(1164,27717009502),(1165,4722911482202540408888),(1166,614064203979932779571881672736),(1167,4722803383716452892704),(1168,36574286196931022469922886),(1170,131951059804241),(1171,38689869460746878073749542),(1173,15200693644017212915768),(1174,9150666051479267770566),(1175,8670987647470515396778),(1176,1044962122311065775),(1177,1532018),(1178,133602944925843),(1179,1058448728514674830),(1180,11142297321521979711530),(1182,28723642462),(1183,4722789852024635015190),(1184,972895730301067417),(1185,11142315338119512449038),(1186,11142671148878353784846),(1188,911162559004888571988586995760),(1189,34456378341592113233592338),(1190,11437526296992653131814),(1191,1085489020191482032),(1192,1711434386102509621),(1193,132506722082992),(1194,118211527385238),(1195,136904768675993),(1196,1121528813870309529),(1197,557138305871506982509401473158),(1198,299615645609533294567945273400),(1199,3514721),(1200,29319808793399880902377504),(1201,3481935),(1202,132504104542368),(1203,1085491219751575712),(1204,255044061059643067450268180494),(1205,5050916748227246663339448310652960),(1206,120407060603014),(1207,3383643),(1209,2842939),(1210,3416379),(1211,102814874558598),(1212,106114483224721),(1213,869296994744795292),(1214,3099395317540793450536),(1215,3481903),(1216,36574249190831991095230496),(1217,3449175),(1218,316949224343168704206558650393),(1219,38689426680315922522431502),(1220,2810191),(1221,792729753295634571),(1223,3416445),(1224,136905573982361),(1225,136905573671081),(1226,9150593972441799458873),(1228,3579091737047499931677),(1229,213310893555784),(1230,986407080079573139),(1231,132504104698031),(1232,2842967),(1233,34760011924706101771681818),(1234,16644571265),(1235,1508763056686546982),(1236,16644833409),(1237,136355549806721),(1238,119854485659731),(1239,12550070355),(1240,1121520015226699929),(1241,1085473624679514269),(1242,136904298733721),(1243,121508719665298),(1244,103916131229862),(1245,1013428676367556761),(1246,8523265060698026549423),(1247,1040432130981970062),(1248,8929260079443331440723),(1249,13208413754460270542886),(1250,128650578813027),(1251,133056611278947),(1252,66196252509633430609363084),(1253,842269899086766219),(1254,1085495067505434797),(1255,972895731307430035),(1256,118211795427475),(1257,9150670557827942449320),(1258,134702658117778),(1259,869295345141883022),(1260,102816619372691),(1261,132505715417264),(1262,3481969),(1263,15680308985534809243696),(1264,123159933321309),(1265,17833685210871661313736710),(1266,11585037195888474431514),(1267,38689094508318756245340177),(1268,6494024117452704669832),(1269,1085496168627437740),(1270,4280058992004488953888),(1271,8486484158686758821927),(1272,1918659564040838266886),(1273,13208332681418425950255),(1274,16643956851),(1275,3416435),(1276,1835103),(1277,9150639008432972570679),(1278,38688024574639534816624657),(1279,264947882793629694072239300622),(1280,100615380688935),(1281,8633913992245169733770),(1282,32644945066125572801159182),(1283,1116998270905163831),(1284,7121280980950436905116),(1285,1085473625552003228),(1286,11585073224686030372890),(1287,3121467),(1288,1711431637323751453),(1289,7969930299079226622057),(1290,32644945066126123295170586),(1291,103915594293390),(1292,11585073225236054728730),(1293,13355929156955450859567),(1294,3416427),(1295,38689574254271261716135983),(1296,32342381569822541354450958),(1297,132506722107501),(1298,186372858675272),(1299,13208990271837423026246),(1300,1711429987989159996),(1301,127558851551271),(1302,121510599164104),(1303,9150670557827942711496),(1304,123709622509772),(1305,136904298930380),(1306,123709890977992),(1307,113643749955257344492765209),(1308,8634112159971199967296),(1309,136903694622889),(1310,1058442130840731787),(1311,1914089222441615402),(1312,12953321521),(1314,132506252378321),(1315,123709555318944),(1316,12953428128),(1317,136905439453353),(1318,1121530462131003561),(1319,14564253847),(1320,968386083359498375),(1321,100617461899411),(1322,1013430876196315281),(1323,544998783139381304),(1324,4722803383716721393696),(1325,12322934004626560786446),(1326,7708226808319567020413126003294265),(1327,53332421525578),(1328,1080987620124303517),(1329,130307833176236),(1330,1121528813870252208),(1331,106115489833113),(1332,123709622419609),(1333,132502963167313),(1334,132505110650929),(1335,7626978365443625745080110658355225),(1336,1085496168627806416),(1337,1558298803491651610),(1338,8486484144393913065499),(1339,1585329197751697440),(1340,576510785049116686),(1341,61057026490673648194666635),(1342,1085494518957400233),(1343,1585333595798052896),(1344,106114214789265),(1345,8154037394664548139040),(1346,1035925232752582790),(1347,27918336094),(1348,4722789854223926640666),(1350,4722803383716452499485),(1351,100616656593031),(1352,36573880323514957748928556),(1353,106115422724249),(1354,576524531226361948),(1355,5903647236803349586055),(1356,1855553423006335036),(1357,1013428677374058641),(1358,4722789853673566847002),(1359,1035946675981140168),(1360,118761685926023),(1361,1842038772410589241),(1362,123708011675801),(1363,123709823778849),(1364,118211594469465),(1365,136905574064343),(1366,1121520017039089872),(1367,4464634545523806421080),(1368,1035928531555958952),(1369,12618036868861905264722),(1370,4722911475605470642232),(1371,13208413754460270772294),(1372,14161469587),(1373,1121523315976364201),(1374,4280153591239116816464),(1375,1044962122311319752),(1376,1121530463808970968),(1377,62128917282904),(1378,124524082223690521716064288),(1379,9187514500331140169928),(1380,62870046267194771252543623),(1381,123709555343393),(1382,1080992019110371495),(1383,9187568551774012211367),(1384,4722803383716721328160),(1385,136905573965977),(1386,123709354016928),(1387,1121528812594897041),(1388,1121528814205984976),(1389,100617260572810),(1390,1085496168627699916),(1391,224854490456104),(1392,38689611147776452572176413),(1393,9187573055923462799573),(1394,869291496716894365),(1395,34155991687204314049544224),(1396,123158188392481),(1397,127005875183751),(1398,3911169165215450349574),(1399,576519582283071502),(1400,123708816728209),(1401,9187451388356523950128),(1403,1085473625149415592),(1404,127558852591655),(1405,127000640020519),(1406,13577380161132188532753),(1407,264944558653512676857186967592),(1408,74962293200719305290121384),(1409,9187564044875917402320),(1410,38689611206324898136285213),(1413,1040449725516660871),(1414,9187573055923462873301),(1415,106114684551229),(1416,106113609998385),(1417,576524530286821436),(1418,15975456864322930016288),(1419,9150521906047507890285),(1420,114856845130852397012713521),(1421,8458081752435895626034420575330386),(1422,1121528813937098924),(1423,12618009843415447429145),(1424,792729753094414482),(1425,1666466560019808338),(1426,7707632597100673135379230344486984),(1427,33853797224871843798024232),(1428,34760602292582301121052759),(1429,1080987619922960528),(1430,8486488680986473832648),(1431,1058470170803388525),(1432,869298643475431581),(1433,4169455099202062680104),(1434,8855306445777454497936),(1435,12953321533),(1436,36574286084320138447028249),(1437,1085473625619144864),(1438,1085495617328259232),(1439,1657386792460812385),(1440,1950108670390321181),(1441,9187564043226314358984),(1442,16711876725),(1443,14020647011082320969788),(1445,118211594018951),(1446,127008760471591),(1447,11806461196059701379097),(1448,113652604392412726822567977),(1449,14020102020550821240924),(1450,856719797112265680849350508615),(1451,8929206035155875692742),(1452,1085494518957662409),(1453,12766097210211606159386),(1454,222664862629960),(1455,1085473625686147217),(1456,1089999768255258822),(1457,9187573052624927908041),(1458,132506990485703),(1459,132506990485680),(1460,1504253958830006342),(1461,222108463186019),(1462,6937420966373282454330931436748870),(1463,968389381894381703),(1464,132504104468625),(1465,132504104444049),(1466,1040449725516931207),(1467,118761685434439),(1468,1630361895557636173),(1469,198465338834984),(1470,14020070494803673833564),(1471,9187564045425740407009),(1472,65289927314005407328051336),(1473,9150666051479267508390),(1474,1040450275608289415),(1475,1089975025887764626),(1476,968390481809039495),(1477,15200693613226860347424),(1478,100615717044371),(1479,1085491220020101280),(1480,11806461204855794393129),(1481,423374103060545568),(1482,1085481871217631337),(1483,2596448040076840282599352716034080),(1484,940931148387079202435282509884),(1485,297140974715081595626671513649),(1486,1085491220020125856),(1487,1089990971021205705),(1488,8929264583050610270409),(1489,1085496168560730313),(1490,1666466566462398514),(1491,1666447872617250931),(1493,869297544702058646),(1494,1414234198319259698),(1495,121510733349021),(1496,16712007797),(1497,4722875442960161013792),(1498,36271648796553706417479720),(1499,8560329705972183711912),(1500,100953940049925980071526414),(1501,1121528814004502732),(1502,136903762043084),(1503,12618090910408166268998),(1504,1044962122311344342),(1505,136903761952921),(1506,136905372786904),(1507,136905372664009),(1508,8892389116998885998797),(1509,616567288431679148076333121704),(1510,11806492703664504242208),(1511,1049465720126496918),(1512,8597223188624259342486),(1513,9187518998982964994201),(1514,1441187618846277664),(1515,17531343052985563827470346),(1516,4722888963654916227154),(1517,38689906390266022139248722),(1518,134706416484541),(1519,136905372663977),(1520,7969754636150751019153),(1521,75264561576132710451806408),(1522,9187568551774012203175),(1523,12618090917005437370455),(1524,132502963200081),(1525,136905506881717),(1526,1085496168560664777),(1527,106115422879917),(1528,8966153550553756868782),(1529,1103514963841392800),(1530,136903694917813),(1531,9187564044322335940742),(1532,74962256293718160435437736),(1533,1666395090622799925),(1534,1711434386572542012),(1535,1842034374364004401),(1536,511837853857300509387526326461032374206489),(1537,911199133549191299052908453996),(1538,121510599155912),(1539,1085496168627699915),(1540,14020606430306357829692),(1541,13208332681419164295238),(1542,1089990971155439762),(1543,9150666051479267909830),(1544,136904701575337),(1545,100067437764751),(1546,2596448044912654372142095438118944),(1547,4169432588352093552672),(1548,12618090910408166268950),(1549,1504264404458881038),(1550,232760536037143348928926007322),(1552,207996898847108949220239237138),(1553,8892375600151817486536),(1554,1121528813870399686),(1555,134706416558269),(1556,9187568541327712329888),(1557,134706416525492),(1558,136905439903924),(1559,136904768463029),(1560,4722875446808653054000),(1561,1117024664621359281),(1562,4464639049123836264488),(1563,104575551798932480008347677),(1564,62478746394127924395127306217507848288),(1565,972895730300936330),(1566,32038674276311596202786826),(1567,83568722632727),(1568,14020102016151365050397),(1569,1558304301117038618),(1571,316949224306338277450448338994),(1572,1657386790648651824),(1574,1441218405574549536),(1575,1747432393037717551),(1576,123709890822301),(1577,96718788228419618550841369),(1578,1819489987075645487),(1579,792729752825897095),(1580,1085463728873414798),(1581,1085463729074946190),(1582,981904030141407378),(1583,9187564045425740357849),(1584,1085463728604979342),(1585,1044962122311000233),(1586,1085496716772638891),(1587,1630361895557619754),(1588,106115020095645),(1589,106115557032093),(1590,8117414157133615882380),(1591,1049465169229701254),(1592,1040428282691272873),(1593,869298644482097320),(1594,106115557187752),(1595,11585037213481465929757),(1596,1040449725651321031),(1597,554653358406423106844067577888),(1598,10469482555),(1601,13651113095330338922551),(1602,9150670557827942441133),(1603,73148055835457595490033799),(1604,98416425255046),(1605,14020102020550418202669),(1606,1035946125889290374),(1607,8486488680432355401862),(1608,6125438744705404038538038238920710),(1609,70730278001252019729547402),(1610,127005875363990),(1611,8523413684433464967302),(1612,5903665252851260743769),(1613,599232499111764944048062873734),(1614,968382784086392978),(1615,31131758528153741401669642),(1616,13651113095330943262802),(1618,111829918476942290041921591),(1619,1878064824006098994),(1620,4722789847626051567654),(1621,11437499272096421175334),(1622,132504104689837),(1623,128107534688406),(1624,6369444173129812637842476311650351),(1626,15533280025125631705138),(1627,127008760782983),(1629,11806208973588639514641),(1630,1121528813870399654),(1631,1414162722278776874),(1633,136904030486741),(1634,9664061455),(1635,16711884895),(1636,1657386792259166225),(1637,13577380161131920097297),(1638,4722789847075960176654),(1639,1008885488952279121),(1641,423374103060561962),(1642,12322888965331752443921),(1643,579413066993516285054074077322),(1645,56826413423925238221193362),(1646,15435751495),(1647,13577452226972899672112),(1649,851283145722814630),(1650,1035945574924869696),(1651,995415378779332754),(1652,65894427117316265315844242),(1653,103367622153040726390923346),(1655,9150566928848098377817),(1656,9150634525731381903510),(1657,1085495068646342832),(1659,1504261105521393734),(1661,72543703619657961527541904),(1662,8966153565944704819334),(1664,7140022264636939165630201739329568),(1665,119857237205085),(1666,8929278040516533821549),(1669,8302016736649549185180),(1670,6936818040514165268627),(1671,56826413423925238221193367),(1672,8486321992267675230262),(1673,106115422920864),(1674,842269348727054478),(1675,121510666248348),(1676,1013429776415981724),(1677,15704399981),(1679,7969961829223346929810),(1680,1040455770549117063),(1681,6899893028269067485329),(1682,96217066512527),(1683,127558852501670),(1684,123709286916241),(1685,96768768532615),(1686,1085466478122492072),(1687,132503232192687),(1688,1121530463741853863),(1689,13577348635934797389872),(1690,132503232192657),(1691,65289410570967669760229521),(1692,115462009700447),(1693,1121528814205984944),(1694,123158255870139),(1695,1085491220020134100),(1696,13651108587333000773682),(1697,1085473625686147088),(1698,4722848419712995123226),(1699,14630608971),(1700,132505379938449),(1701,9039918025895102906524),(1702,3121495),(1703,599232500292505206097327055048),(1704,14630527069),(1706,1049465171175858323),(1707,39216688545572550453213186462837874828),(1708,15033958529),(1710,1117024664621293736),(1713,136903627784393),(1714,83571004678233),(1715,106114617516192),(1716,1612345848116207654),(1717,131955691233424),(1718,8855450586257519452304),(1719,73148498570859702062825606),(1721,134702456807590),(1722,38690090848697360554115160),(1723,7932924208295196156042),(1724,38689906390266571559239730),(1725,8302021236950171861131),(1727,1049465171511795922),(1728,4464630041924179050584),(1729,8892267496166426804392),(1730,96768768655499),(1731,1089973376687440038),(1733,8486475169636828758150),(1735,117655865139289),(1736,100615448084504),(1737,1085491218744606873),(1738,132504104632497),(1739,1085491219280551951),(1740,1925234),(1742,1121528814071316649),(1743,100617059221639),(1745,123154966519841),(1746,106115422748817),(1747,106114953126033),(1748,1013428127618662560),(1749,7969808679346547925128),(1750,106115020071065),(1751,4280058992004220321821),(1752,1121523863517569184),(1753,13208386729564038815782),(1754,128106460790951),(1755,8043483056850581823569),(1756,1067481767030907018),(1757,8744810635517526139046),(1758,792729752825946256),(1760,7896030720146233507974),(1762,1085496164869308521),(1763,103916131229846),(1765,599232499222458924238951006376),(1766,74962293209700666021634215),(1767,792729752825888902),(1768,12282093703),(1770,38690090848697360352739384),(1771,9187577558970112794791),(1772,792729752087707787),(1773,16242204843),(1774,123708011454480),(1775,106113677393936),(1776,106113677533265),(1777,65892213129662372327915552),(1779,123705326968925),(1780,136905574195431),(1781,1121523862846480534),(1782,106114147680413),(1783,1053967119656853683),(1785,9150675058121249792105),(1786,9150639029324163661929),(1787,1089988765688963158),(1789,132504104591421),(1790,118209782366361),(1791,1013431426757615773),(1794,842273747646120104),(1795,106115422871725),(1796,134706416476340),(1797,1090003059340124272),(1799,7121294495598079500455),(1800,604178819176496170611382616210),(1801,1116992770998689846),(1803,113643749955257346237980728),(1804,1094495120471548039),(1805,1990762),(1806,7121285486199533084817),(1807,16712007769),(1808,842273747176317063),(1809,34155253799430815851380785),(1810,16242204859),(1811,10403111055),(1812,10469744731),(1813,16711819465),(1814,9187491977930661314694),(1815,1103498469489172659),(1816,824254950485901447),(1817,846779546565165203),(1818,118209782145048),(1819,1878064824006230066),(1820,131951059410991),(1821,118209782366355),(1822,127005875388591),(1823,1040434330542112918),(1824,544998783139414076),(1826,1121529364296925353),(1827,1040437628540108969),(1828,933994),(1829,1121531013631901876),(1830,7626485627525553365355790273511464),(1831,123708011577497),(1832,11437499272096421175318),(1833,100617462005907),(1834,75264524642109965081100456),(1835,8486484121854260568154),(1836,1008926170479853643),(1837,1085484072456224913),(1838,96768767647783),(1839,8633913996085943459883),(1840,118761685925911),(1841,4464548966684787605536),(1842,4464548966684519170080),(1843,70729023428980979902242951),(1844,85768014356507),(1846,28455084126),(1847,96718788444595699669393440),(1848,11437247068317056942099),(1849,1819518574713471015),(1850,118207768879242),(1851,4543799557155107736773363735101585),(1852,747786514375139103323181146126),(1853,96722699510146236577939504),(1855,869298093920878737),(1856,106114483200145),(1857,508965588073578513),(1858,6936696433977169379421),(1859,222657614946376),(1860,114852675752343530304405537),(1861,299613227610293090022374932524),(1862,98967926202513),(1863,224306882388040),(1864,1414263889361862703),(1865,123626685157616383599058984),(1866,837770148085809267),(1867,4464639043075850993704),(1868,15053088161831360036940),(1869,1044962122311319761),(1870,10847144907794660253719),(1871,1842038771873669164),(1872,842259452384067718),(1873,56825417187140972093513867),(1874,6125540256393235927987932551790632),(1875,1914089222441812010),(1877,136905574064281),(1878,4722875442960160981024),(1879,75264524655624065786445995),(1880,1085497267669303441),(1882,123705595469969),(1883,75264524651099022461124785),(1885,1396207697397170198),(1886,63145347830451359732031829871780257818),(1887,9187573055923462873297),(1888,869291496381325465),(1889,106114617417881),(1891,1013428677642551441),(1892,1085473625216540847),(1894,1121528813467541680),(1895,1121528813467697312),(1896,66498926925102680015872140),(1897,123709823328401),(1898,38689869402176441069002778),(1899,14314948153214964662301),(1900,13872496542763753201720),(1902,4169387534761419202592),(1903,891425031574052344718489354278),(1904,9187564045425673085073),(1905,1085489020795486384),(1906,11437526291494759424041),(1908,2176963526717933445159),(1909,1711431636585504828),(1911,9187564039926302974112),(1912,1121520016233332893),(1913,11142099159290017587238),(1915,29319882544347378251866159),(1917,11585037196439035723823),(1918,8633913992795529773222),(1919,1855545176065015868),(1920,1085494517279621265),(1921,4169387534761486311456),(1922,38690090848697360352673840),(1923,136904701452441),(1924,7261399777570449922909246547361830),(1926,1121520017038999712),(1927,9187564039927443488925),(1928,9187491975182486315153),(1929,130304208887976),(1931,1360122824748253201),(1932,13651135613328006242354),(1933,103916399558813),(1934,127558852329543),(1935,96768164479022),(1936,13208332681419566800943),(1937,1121528813870096557),(1938,1085473625619161256),(1940,1121523314097201318),(1941,1103503417291497651),(1942,131956428775520),(1944,576519582685814866),(1947,105560699969583),(1949,74054676251068184176828552),(1951,1089998115900416169),(1952,4722888962556008579164),(1953,12282150951),(1954,11142657661718971670542),(1955,118209782161459),(1956,72846267003352858871840936),(1957,3579087224651779645480),(1958,66498483964537087903039633),(1959,66196547657538609962229900),(1960,6678442016945168629896),(1961,1094492919233421465),(1962,7969808679346547925142),(1963,36574175430877293685628960),(1964,132504104689824),(1965,9187451442787652133043),(1967,100615582834826),(1968,13208337187767973240879),(1969,113643491624268673533354039),(1970,65591937173778705698422924),(1971,7969952794534623781014),(1972,21270102388879247494174543062623543343),(1973,111829881506892948957519927),(1974,1121529914053157045),(1975,1824007880823758854),(1976,136905507012789),(1977,284752506234715910802440798214),(1978,132506721984685),(1979,108203104088588605979025455),(1980,38690090862204860699959352),(1981,7626800101776696917023053826572344),(1982,7626800101776549144912080545464376),(1983,15975961310911032246286),(1984,869298093987930257),(1985,47153420203777851090731040),(1986,8855491099955487432747),(1990,132504104411281),(1997,85772108308513),(1998,9150422813660022513722),(1999,896339318646545811890508259356),(2003,106114214764689),(2004,106113073422369),(2005,83572548182049),(2006,1089975026156232870),(2007,940909392186893088302765359164),(2008,465519862336850895076083253388),(2011,1008927827197329617),(2016,1925178),(2019,83571004612695),(2021,136905439977641),(2022,8486371572000851640494),(2023,1103514962096447634),(2024,119853277708320),(2025,106113610784913),(2026,106113610784784),(2027,8892384612846214152361),(2028,1085496168560468137),(2029,1794154),(2030,16106922065),(2031,1414263889360969757),(2032,846779545691775003),(2033,106114147655833),(2034,9039985566143269421200),(2035,1040455771018895529),(2036,8597052035343395922076),(2037,75264561576132708438302900),(2041,386269634491115604153870016554),(2042,1914121654074990606),(2043,132504104444057),(2044,106114214731921),(2045,74961702814824861019668632),(2048,15680277460337686274096),(2050,8117553796209653702795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fe2b3883f1029 0x2972432c2d51c75 0x137448688550c16 0x2034346868b09ce) (w 0x246440a883f0fba 0x1aa400e86ad0ace 0x7441a8850902b 0x31345ff483f902a)) (q (w 0x2e643bc856b1726 0x27743b0880d087a 0x212c73683551232 0x138c7ce890d1212) (w 0x205441f84e709ba 0x222240ac567003a 0x20fe44388831b02 0x3a1c56f8c551031))) (q (q (w 0xc2a428ca591d1e 0x19b407e84c5174e 0x135426688c1116a 0x19b4305887090d3) (w 0x22ec46088bd0b7e 0x23b47118d3290e3 0x1a1c3368d05087a 0x1fea447c4e309ba)) (q (w 0x232c2df87fb8c16 0x1fec47948fb9192 0x3d1c32a47fb9be6 0x131422f87fb11e7) (w 0x313444788fb01fa 0x1f743b084d5099a 0x21c454389f71232 0x1f7426e801d0d5a)))) (q (q (q (w 0x1fee48c880d0ffa 0x2cca447c677111d 0x2d4435f8f7b05ca 0x13744478f410d76) (w 0x20343fe87dd09c6 0x15ac26e88711232 0x20343fe87dd0ade 0x743fd86ad1232)) (q (w 0x23c422f8bda8ff7 0xf3435680fd098a 0x1fec4758e0b11ee 0x20542b3883f099a) (w 0x280432a43cd8d52 0x22ec46089c30cda 0xe241aa88b08ff7 0x22c2438c68b0cda))) (q (q (w 0x14ec4be488f91e6 0x2e441aa82850d7e 0x3134438888f1726 0x131422f84e309ba) (w 0x135443e80fd099a 0x27dc48c880d0ec2 0x19b4744488f950e 0x22ac476888f06aa)) (q (w 0x27dc39787fb1386 0x2464543881f101a 0x6e426483a508be 0x3f426684c5061e) (w 0x205400e84d510fa 0x23623fdc3cd107e 0x249c47886ab0ab6 0x22bc70588f706aa))))) (q (q (q (q (w 0x6e43fd88bf11d6 0x3f426483a5061e 0x20fc26684d510fa 0x1fee1e68815003a) (w 0x400241fc5bf1861 0x3754736860b03d6 0x20e45d88bd0106 0x220c6ea8385107d)) (q (w 0xbd435280831d5a 0x7440a87fb0212 0x3cc445e4083910e 0x3d0c4e1483f916e) (w 0xd542978a28911f 0x223c45588d511d2 0x246440f880d0e5e 0x3f426684c9074a))) (q (q (w 0x1a9441f84d510fa 0x3f4262847908be 0x20c26684d510fa 0x7440a83cd0ff6) (w 0x1b042f785a2907f 0x156c406872f0d0e 0x23c452f8919103e 0x23641aa852f0d4a)) (q (w 0x20fc45f88eb115e 0x132422f8479074a 0x135443e80fd098a 0xf343fd8083099a) (w 0x2112041c01d102a 0xe2a1e6c911065a 0x3f44ce472b8e56 0x1354273887d1096)))) (q (q (q (w 0x63c08f47fb899a 0x131443e481581a2 0x2241fc4cd09aa 0x63c0b4488f817a) (w 0x21ec0c0885c91db 0xbac0ba8ea311e7 0x23ca47dc2dd05d2 0xd4454849099d42)) (q (w 0xcb45a78c53156a 0x222a486c9190ec2 0x2d6c64640838106 0x248e2668e609223) (w 0x5c2494c4d51045 0x24a444444a98952 0x24a6441887f10fa 0x125c6c5493b8d52))) (q (q (w 0x112224bc487073e 0x1fbc26684e71c6a 0x271c40f8a590e5e 0x112644186ad1112) (w 0x24ee354893b1aa2 0x194c23584051841 0x37dc1b08b1b152a 0x207c3f78a871f5e)) (q (w 0x251e4678919101a 0x13224b8c07b18b1 0x21a4425498d9ade 0x16344a3486989ce) (w 0x137427188c91196 0x278452c8ad109aa 0x219400449478ace 0x26762338d40932f)))))) (q (q (q (q (q (w 0x1a3c19585c510a1 0x243c3368a57189a 0x280648c8761103e 0x21ec422890d10f1) (w 0x38d44c6883e921b 0x32324c6c4cd09ce 0x290e71a8497892e 0x24f43cd8be71111)) (q (w 0x297643e84d51106 0x14ac07e890d1105 0x1c24b8a590a5a 0x2974003898d14ba) (w 0x2212486c01d1276 0x13543ba493b904a 0x20fc22f893a931b 0x1dd429784e71c6a))) (q (q (w 0x2434352898d10fa 0x1ece14e87b2921b 0x2407f8ab91919 0x1f8e3f1800894bb) (w 0x208c45d8a6f01e1 0x541e0899b0df6 0x10b417a8c19177e 0x14b400488890152)) (q (w 0x1d843fe879b0a56 0x246449e8a59123e 0x243443e84d50106 0x14ae4868a5d003a) (w 0x14ac3f1898d10f9 0x8d4548452b921a 0x2e4c626868f0d7a 0x1d8429b866d06aa)))) (q (q (q (w 0x100c48c880d0ffa 0x22dc11ac91f14b2 0x236c45388d5003a 0x99237dc87d09aa) (w 0x32123f1c29d039a 0x138c77b490d8c36 0x28045c98c4d1c82 0x297648c876106aa)) (q (w 0x3002545c0fd092d 0x1ff4545884f19de 0x22dc04189190ec2 0x14ac43f4af5803a) (w 0x1a2c74386be8a57 0x2e4c626838918aa 0x2464406876106aa 0x2f6c45e468b89c6))) (q (q (w 0x28044674b079176 0x1af2464c4b31192 0x14aa500c68f172a 0x288c2fa4b098d5e) (w 0x1634104842d0b7a 0x21a445e891f0d1e 0x1ff43f78a1d0d56 0x2464336881f150e)) (q (w 0x21d445d88a31182 0x2d3c35c891a90d3 0x24643b08a59065a 0x216652e88589447) (w 0x3f4511884910a6 0x2f546268ef690a7 0x32844564a239156 0x1afc1aa88ab1162))))) (q (q (q (q (w 0x29744564b1b90e2 0x22c252ec6510b1a 0x2974511468b8d16 0x138c4388b1b0d16) (w 0x1fbc48c880d0ec2 0x214c464468b903e 0x117c55c8c9b01ca 0x24f43cd88750a4e)) (q (w 0x2142429ca590a52 0x2ad43d5832b077e 0x214c6268c070b7a 0x20c434891f085a) (w 0x14ac35589190ec2 0x1eae00e8b0910ea 0x3f47ce8859120d 0x139c43e881d1936))) (q (q (w 0x21a43d584cd09aa 0x20c2b3801d10ea 0x149a3d5cb090a56 0x1a3c22f85bd180e) (w 0x1ff4294842d17b2 0x246452c891f0b1a 0x19b445d86ab117a 0x117c3558b0690a3)) (q (w 0x21f442580fd107e 0x19b442884d509ce 0x1824749484b9182 0x16f41e4863d1d1e) (w 0x19b452b868f0656 0x24643fe842d101a 0x210c1158b9690a3 0x2e4c1c4826f0656)))) (q (q (q (w 0x1d8442888b106aa 0x212c48c891f14b2 0x14ac58487ab0d56 0x21e2428c01d0106) (w 0x16c134826f1726 0x3f47ce485380aa 0x1afc22f8355107e 0x21c426a887d1636)) (q (w 0xfc407e8b7690b3 0x17bc35e486990aa 0x163445583b306aa 0x266c38d877f10d2) (w 0x1e2c48c880d17b2 0x18244e943b3927a 0xd545c986bd04de 0x149c22f83b31162))) (q (q (w 0x216429485690a76 0x144c43888530d56 0x1ecc27184dd09ce 0x1fbc48c880d0ec2) (w 0x133440e8009103e 0x212c42884d510fa 0x20c2958b090f56 0xece29586a7003a)) (q (w 0xde2f1803707c5 0x139c43e8d910989 0x340c52c84cd09aa 0x4f46f145698282) (w 0x251c46745e38012 0x13544bb88b5118a 0x7417a89970bc6 0x12222f1c3350766))))))) (q (q (q (q (q (q (w 0x5042b48d030892 0x11261d985e3000e 0x21f2244c9711f05 0x15a626a84e71486) (w 0x229a2f1c0071fa2 0x22dc46a88db046a 0x8d6224801d0eea 0x2444780c5107d)) (q (w 0xecc2f182350893 0x51c0a48008846b 0x52629f8862828f 0x2a241048a8d10d9) (w 0x31ec52c814906aa 0x122443a45e38ace 0x4ac02b81430bc6 0x252c3368a008913))) (q (q (w 0xb8413781eb045a 0x1d5440c8a890712 0x20340a4842d06aa 0x296448f87610ffa) (w 0x4fc2b3891918f6 0xbd424480090152 0x218a0a4c1470256 0x1a2c45188bd0662)) (q (w 0x25c40d380e285c3 0x117c6b282e110ea 0x13340958d91107e 0x159c26a887d09ce) (w 0x240a1801d00ae 0x133426a887d103a 0x7411a81470292 0x1ab4071c3b30106)))) (q (q (q (w 0x21f44c686fa828f 0x1dd457a4147828e 0x1c2b48007028e 0x11246a88a58828f) (w 0x38c35583b3028e 0x31405e8c8c81c7 0x38c353852a828f 0x52624f8a9e81c7)) (q (w 0x2f620d3cc431109 0xd542ad423593ea 0x222443d887913ea 0x34d457442e190fe) (w 0x2a2c41a43318ace 0xecc43282e08767 0xb86071801d1252 0xece47981411211))) (q (q (w 0x2a444a5832b1569 0x287c3088a89015e 0x3bca224c3550412 0x1bf43ec81c504e2) (w 0x101422483ab0abe 0x156c36086770cea 0x1eb46a8857106aa 0x207c4c18919101a)) (q (w 0x135401e86c50e6a 0x21f443d887910fe 0x424324862505ea 0x112600e8883106a) (w 0x1c5a244c52f1221 0xd541048a1f0c22 0x1b0409a86771c36 0x35441aa84890ab6))))) (q (q (q (q (w 0x1cd448c880d0c92 0xf454387a30d8a 0x21ec273c87910fe 0xbd4004844901fa) (w 0x38c44188350106 0x33ac43e452b803a 0x344064845f08fa 0x260c29582d901ea)) (q (w 0x23cc44186a9103e 0x38c00e8875106a 0x122445b447d85c2 0x3f427380fd003a) (w 0x20c17a80090892 0x2a1c3d188350256 0x7407183b31106 0xc340f9811e8893))) (q (q (w 0x112406180bd016e 0xb8423e883510ea 0x2de0718175003a 0x1a4a0f9c01d10f5) (w 0x9642d483850c96 0x12c437e800d038a 0xf426a83ab096a 0x346fe887c801b)) (q (w 0x1ff44c1872f0e6a 0x222448c881f0d8a 0x2435788fb03e6 0x4242b38ae905ea) (w 0x2dc43a8883106a 0x20d2006c01d01c6 0x3da47ed41c593b2 0x24643fe89f50d1e)))) (q (q (q (w 0x7ce26a887910ea 0x22240f98c8f10f9 0x20d400680f5038a 0x7407180b71106) (w 0x71667284b0801b 0x25b405b86a70019 0x38c00e80b711e6 0x2de2c68c66801b)) (q (w 0x85c01a85e913d5 0x1ecc4b8851513d2 0x2ba4151883502ea 0x8d20f9c567003a) (w 0x32422f8889138e 0x3d444186ad05aa 0x23cc41a800901a2 0x3d449a82e0846b))) (q (q (w 0x7441a81f30012 0x7ce041800d01c6 0x3d3c05180351cb5 0x25c4031807b13d2) (w 0x1aa411a42e18546 0x159c57488f305c2 0x340f9801d106a 0x8d604180e302ea)) (q (w 0x22f4019890d036d 0x19b4329858d102a 0x3d406482cf0572 0x71443e42cf81a2) (w 0x1fbc167845f08f6 0x230400e881f1306 0x3a2a0e2c01d0ff6 0x118c72086bd0462)))))) (q (q (q (q (q (w 0x19541aa8cd3064e 0x1ff44fa8f790d1e 0x207c3f78919101a 0xb3c646887c859f) (w 0x34407a80c90572 0x240e288791112 0x2ba4479817505c2 0x20c00688350ace)) (q (w 0x38c0f98883046a 0x2acc43e41c5803a 0x260c0e2845f08f6 0x5d41708009103e) (w 0x159c57488f31106 0x7cc041800d106a 0x363a0e2c01d01c6 0x240e284cd103a))) (q (q (w 0x159c57488f305c2 0x7cc0418175106a 0x71600e80e3001a 0x71423f82d90191) (w 0xb8400480f501a2 0x20d400681750106 0x7cc479856715d2 0x23cc4b6801d01c6)) (q (w 0x3600e80e303e6 0x1312071c4691ee5 0x8450141c5899a 0xc35786ab061e) (w 0x27e427a8b8483e7 0x151c69f8be2846b 0x132423983b70746 0x13d411a84c51c32)))) (q (q (q (w 0x8d64fc814f0202 0x8d4167c56310fd 0x327c163833e846b 0x1cb41ad835712ea) (w 0x28844a1875907de 0xcfe37582090b1a 0x2a8426484731711 0x221a1adc9f91462)) (q (w 0xcbc07443cd879a 0x13341e681750b0a 0x3a21e6c9f909ee 0x27e41e6887b14aa) (w 0x160469480e8879b 0x222c08089f9079a 0x21d444183a1046a 0x27e41ad85471b3e))) (q (q (w 0x4ba1e6c14f0202 0x1126444888513ea 0x11221e6c6af0799 0x96415c872d13ee) (w 0x27e452a8cc50616 0x804548444984de 0x1a4c34a88790cea 0x1d9448a890f04aa)) (q (w 0x21ec196838d0ec2 0x18740db82df0892 0x33c44a98a2f04de 0x1b0c18781b903a6) (w 0xff41ce88831116 0x2e3c0ba84cd088e 0x13dc42282350d4e 0xd6c2a383a11a7e))))) (q (q (q (q (w 0x21d40a789f90202 0xd944c041d3879a 0x74a11ac88910ba 0x75c0f941d38d5e) (w 0x166c2dd41d383a6 0x2dd41dc847903e7 0x1aac0a781d303ba 0x1464341d3859e)) (q (w 0x1c744c581b686b7 0x112635382ce879b 0x2aa223cc0ff191d 0x328434783a508be) (w 0x240440d890f156e 0x1634361880d1026 0x328223ecb7d0b7e 0x2cb45f1447f88be))) (q (q (w 0x11f6336847c8913 0x1b0c35d87eb1941 0x11fe23f84c089cf 0x133449084210f9d) (w 0x11fa210c66d0b1a 0x1efc3ee83a51036 0x10842c0842d0c5a 0x19b423e860b0a52)) (q (w 0x222444585bf0b1a 0x53c4418887110a 0x1aac22489f90d86 0x11fe2918d7e8843) (w 0x122471586a10b02 0x27e4210814f198e 0x1162210c2cf0892 0x97c02e44499c56)))) (q (q (q (w 0x326c187884304ba 0x12261f98d7b0976 0x9bc42e833f10f1 0x6845058cc51602) (w 0x221444189f90842 0xcfe16786a71112 0x21d211ac32d0469 0x8d443d8483067e)) (q (w 0x1084244812b0286 0x2451884cd1116 0x21140ba81d308f2 0xb3c35389f909ee) (w 0x187420c86af029e 0x13cc5188a2f0c32 0x108455685810b0a 0xcfe0a782cf13f2))) (q (q (w 0x1aac2918d7f14e1 0xb3c19f85471462 0xcfe0a789f90842 0x2cb223cc3d30779) (w 0x53c1678a451462 0x108419f8447089a 0x3a4400433f93f2 0x1a9c2cd86af1e7e)) (q (w 0x108619f89f90342 0x22244c0835510f1 0x21ec19686a70d5e 0x5d4266888b0842) (w 0x160427b88450b0a 0x1086355814f13f2 0xed4241c5230981 0x151451884898746)))))))) (q (q (q (q (q (q (q (w 0xcfc4fc84210a8e 0x17643504421829e 0x2ab42a385450746 0xcfc4fc842109ea) (w 0x172210c2cf029e 0x9bc0ff86430832 0x201c39a825904b6 0x12e42d885bd0d1e)) (q (w 0x2ab444586c31af6 0x160451883f3099a 0x108419f89f9029e 0x31f443c44bb859e) (w 0x964396898f0d7a 0x16bc304864504de 0x14940258d390836 0x21d40408cc50976))) (q (q (w 0xfcc18781b903b2 0x166c444866d0d86 0x8d443d81a10d56 0x13dc42284cd1116) (w 0x2ab42c08a3102ea 0x53c5ce82cf0d5e 0x8d64fc8421067e 0x11ec6038b8d0a4d)) (q (w 0x2423d8d39179e 0x1aac0a781d3046a 0x8d6210833f059e 0x3314104873504b5) (w 0x12ee3478875100e 0x16ec2de81b903b2 0x68411a84bd0b62 0x21e459c887b0332)))) (q (q (q (w 0x1abc35588850b36 0x13345ce81750d86 0x160433684f7108a 0x222c1678421067e) (w 0x22240a789f9155a 0xb3c06582cf0d4e 0x32e19f89f90842 0x23c4f2815717f9)) (q (w 0x25d44c786f906be 0x1cb4399885d1056 0x365c104826f04b6 0x16bc43a8f7513d6) (w 0x130421681b903b2 0x2214357887902ea 0x68c5e2888b0d56 0x131407e85450b06))) (q (q (w 0xb3c22683a308e6 0x53c2238a3108a6 0x23e06589f9067e 0x16cc31d8fad0725) (w 0x160c22981a3011e 0x11cc26280fd0a8a 0x111c518844d0746 0x166c3578889029e)) (q (w 0x27e4167833f0d56 0x365c4ff408f8196 0x15402d89bf10ea 0x21e4442887b0a4e) (w 0x1abc35581990286 0x24239833f011e 0x28c42c18175103a 0x11341d18545029e))))) (q (q (q (q (w 0x20ac16781d3088e 0x1a9c06589f908a6 0x275434e405b859e 0xa3c6ae8309011f) (w 0x3a443a81d91262 0x166c357805b067e 0x32c2bf881d0d56 0x55e167814f13f2)) (q (w 0x21d413f82090e55 0xcfc36181b903b2 0x1abc43c805b110e 0x8d616786ab110a) (w 0x16f443a827f15cd 0xd5411a85b31b0a 0xcfc0d0809b10f6 0x21e402d8887085a))) (q (q (w 0x207400481750d5e 0x53c4fc80cb0afe 0x166c0ab81d3059e 0x21d204dc2cf0d56) (w 0x12f40748157992a 0x13d42768c0f1a52 0x1aac2cd809b0b06 0x32c19f89f90d5e)) (q (w 0x1a9c167814f00b6 0x1514244405b859e 0xb3c02d85790a8e 0x32c19f89f9029e) (w 0x28344f2885e80b7 0x35ec403812b0de6 0x8242de84b90d1e 0x1b0c43a8bb7192e)))) (q (q (q (w 0xc33684cd00b6 0x26e4fc814f1462 0x1af4161835f10bd 0x117c40d898f0fbe) (w 0x1a3c69c87fd0ffe 0x361430485bd1b6a 0x26c15086430c8a 0x1b0c00180070206)) (q (w 0x27e427b84cd00b6 0x217a04dc66d029e 0x149c1af812b141a 0x190c304840d0d7a) (w 0x1bcc4c7894304de 0x1a3c40387ff0e6a 0x2edc66282090b7a 0x66402d86c310ea))) (q (q (w 0x211459c887b0342 0x1604266817509ee 0x53c556888b0cda 0x190a065c9f90b0a) (w 0x32c15082691b72 0x2403f8a3108f6 0x21ec0cc809b0342 0x5d427b88451672)) (q (w 0x222c33684cd0b0a 0x27e42c0814f155a 0x12ea04dc879110a 0x16ec2de81b903b6) (w 0x53c36183b90b62 0x32c7ec809a8197 0x211459c887b0342 0x19b42c2817509ee)))))) (q (q (q (q (q (w 0x2ab44458581099a 0x21e4442814f13f2 0x32e02d88768137 0x217404d835f1811) (w 0x206c4c7812f1106 0x1a4c0cc87fd0ffe 0x211459c832310f6 0x133427b81750cda)) (q (w 0x2ab42c085851116 0x22140a789f90d86 0x26e43c80cb0586 0x3a600380bd1925) (w 0x222a097c6c30e81 0xd54097831d12b2 0x3a4081819f10f6 0x11cc55084c501ca))) (q (q (w 0x16c0ba857f1a7e 0x27e422380cb029e 0x2e745228a31165a 0x53c4fc844d088e) (w 0x3a42048526825f 0x16c2628d1f017a 0x2d34316405b829e 0x1fc43a589dd05fa)) (q (w 0x1b0c19187df0fea 0x18b465a87e083a7 0x74c44586a10b7a 0x67c422805b08be) (w 0x10b406582c30d86 0x21e409788870c16 0x166c04d857f110a 0x27e444486af0d56)))) (q (q (q (w 0x3b4c239805a846b 0x21ec377882b1a52 0x27e40ba857f046a 0x221c2168885029e) (w 0x21e42cd809b025e 0x8d644486ab0d5e 0x18b405685c908d9 0x263c4ee8e5116fa)) (q (w 0x201c3ff88050e96 0x19b419181d30d26 0x28c4445884507fa 0x160c26684f509ee) (w 0x12b44fc86c3046a 0x10b406582c3029e 0x26c09788870c16 0x222435788790b36))) (q (q (w 0x21720e9c6ab110a 0x7b414385c10e2a 0x1f4c40686ed0c5a 0x195c3f8881b13ba) (w 0x67c415805b08be 0xb0c36181990342 0x182c21688790196 0x27e42bf88850b1a)) (q (w 0x222c3358aaa80b7 0x21ec1aa8c471af2 0x53c4fc86c300b6 0x182c43c80cb0586) (w 0x2214441858d110e 0x2114191895c80b7 0x133427a84f71116 0x74c441805b0b06))))) (q (q (q (q (w 0x26c216812f110e 0x1aac43c88850b36 0x22240a789f90d5e 0x16f42da405b8196) (w 0x21140cf887a8137 0x32c4fc8323063a 0x74e05e8526825f 0x16e353805b059d)) (q (w 0xb3a11acc3f10f9 0x139c441405b80b6 0x117c33585d90c16 0x358c34e86a1110e) (w 0x161c097888b178e 0x222402d852913f2 0xc0404d8690825f 0x205c409874b121e))) (q (q (w 0x221c2648b7d01ca 0x27e43618ba3076a 0x2214065805b0a52 0x35fc56e409b8cda) (w 0x27e402d85471462 0x1a442de8adc8197 0x117c650881b0ffa 0x1b0c23e88870196)) (q (w 0x27e433685470a52 0x26c442888300b6 0x151c51885450746 0x11fa04dc9f900b6) (w 0x26c44586a10bb2 0x2214097859b1112 0x151c51885450746 0x1a9c355805b13f2)))) (q (q (q (w 0xf3c2bc84828137 0x16c2a285470746 0xb3c0a7809b13f2 0x26e21d86ee80b7) (w 0x1b72065c0750651 0xa3457e412f851a 0xa1e1b28a28829f 0x2f02167c67b0d39)) (q (w 0x7c46ce43298ba6 0x39542e985b3067f 0x108627b85828813 0x13d45718475158d) (w 0x11f61e784c088db 0x2182097c365025d 0x246223fc84902f2 0x281c44a448380b6))) (q (q (w 0x1a6432d84c08913 0x1e2225dc3d9079e 0x44443a44e78d8e 0x14ae6dd86428223) (w 0x2a7c2a2c65b0d39 0x16c29e455f9606 0x9401084c88ac7 0x182c3648b048ad3)) (q (w 0x21fc442885d110e 0x178e35285b580b6 0x20422afc6a50abd 0x222c7348c430d8e) (w 0x16c352887f110a 0x17bc2be855e8bdf 0x23e22f7c5291a2e 0x178a32dc6c70d92))))))) (q (q (q (q (q (q (w 0x17be35488790bde 0x221444584e719ed 0x139e02d86a510fe 0x126426083a5085a) (w 0x342c68b846d0b0e 0x310a2f1c5e30bde 0x178c43c45ef8f1e 0xd5429e45e38d52)) (q (w 0x177c4d2887b0a7b 0x15f40cc8a7118a2 0x16c2f186a502ea 0x1a2c52285868d17) (w 0x21ea345c5e30a9e 0x2214443882b0136 0x5d40cc81970137 0x1a2c2f186a50d87))) (q (q (w 0x1bae49d887e8dbb 0x130432d86ef88be 0x314435283cf0976 0x178c29486dd0b0e) (w 0x1a2e35488790d16 0x177c26089a50ddd 0x6645388c5107a6 0x29142c385290afa)) (q (w 0x178c36186dd8a9e 0x60c42246c38d4a 0x3f404d887b0307 0x255425d882b003a) (w 0x221c6288d290d92 0x161c02d854f0d4a 0x178c36e868b0d86 0x26e35488790d4a)))) (q (q (q (w 0x258225dc3550ed1 0x238445e883b0872 0x115c7db45e3904a 0x203458c875e8d17) (w 0x33da361c3550ec2 0xfac3c1896f16aa 0x16c29e46dd80b6 0x177c2af453d90f6)) (q (w 0x1a9453886670a7a 0x26c0d48d5902ea 0x1be602d893c8abf 0x247444046fb92be) (w 0x15146bf46fd80b6 0x15163528a711606 0x6442a289a90df9 0x155429481750abe))) (q (q (w 0x22da2a2c09b0d16 0x190c13785e31726 0x117c24c8553082a 0x14a429e8b031afe) (w 0x2ba46ac868b14e2 0x12ec422441580b6 0x16c440887b1116 0x21ea29ec6670977)) (q (w 0x21d443f8881035a 0x12643cf829704de 0x17845f58d7f036e 0x105429e86851606) (w 0x1894324852915d2 0x1a9404d868b14e2 0x10566348d94835b 0x365229ecfab1101))))) (q (q (q (q (w 0x190a2afc53d1b5a 0x6b44d98a63082a 0x26c34585550a8a 0x1bbc6bf41ad8d4a) (w 0xb3c27344159606 0x154c24c84c1074a 0x1b0a273c42d081e 0x21dc4458919063a)) (q (w 0x15166ac805b10f6 0x1a942948a71082a 0x26c273809b1ab2 0x6dc24c8ad6882b) (w 0x2c0c2f08beb1afe 0x29c433385290976 0x10540d6809b0d4a 0x3f456084ba89cf))) (q (q (w 0x126425284c5153e 0x139c20784510aa6 0x6b404d8529082a 0x26c2aa81ad16e6) (w 0x105636e8ac4835b 0x105225dc6dd1dfd 0x236220acfdd00b6 0x10dc25d44e79766)) (q (w 0x221443d8355110e 0x1a94294888110fe 0x105225dc09b035a 0x1b2c29484e70a52) (w 0x1a94440888500b6 0x139e5888a28882b 0x182c3ee880d0c62 0x221c21b86dd0bc7)))) (q (q (q (w 0x178a333c6cb02ea 0x199c46c84371232 0x221402d86cb02ea 0x1a9429484151102) (w 0x21e404d81ad0976 0x16c5c9409b8d52 0x10565ea887a835b 0x310c3d4876b04de)) (q (w 0x314443f88851cd2 0x14a42bc84f31dc6 0x12ee352809b1102 0x16d62798c510b69) (w 0x12ec440809b0d4a 0x21fc02d8ff28977 0x21ec442820906aa 0x31440bb82a310ea))) (q (q (w 0x15e427b84f31dc6 0x2202333c8810a52 0x12ec33385b58b6a 0x307225dc09b0d4a) (w 0xfac02d813306be 0x314415081108ccf 0x1a942bc84f31dc6 0x16c25d809b0d52)) (q (w 0x26c35285b51102 0x314415881768223 0x15e427b84f31dc6 0x103c2af8ee28977) (w 0x12ec2aa855316e6 0x133454144bb893e 0x1edc3b584148abf 0x151220ac05b0ae6)))))) (q (q (q (q (q (w 0x20d427e83311ea6 0x9bc3658567082a 0x103c2948ee3099a 0x26c24f85670aa6) (w 0x16c52c43318222 0xd544078886882b 0xcc4442887b00b6 0x133435285290d96)) (q (w 0x15ca198c1110136 0x39e4399895f0d96 0xe540b082f305a2 0x36b42888b030d2e) (w 0x21d46628d9506e6 0x29c4771826f0542 0x1a9429484bb16e6 0x103c1ce8555099a))) (q (q (w 0x127c08885670aa6 0x58602d83310136 0x1bb225dc05b0abd 0x1ebc4ee898f09ce) (w 0x221c21b85710f62 0x23c2273c05b02ea 0x14a425d84e71586 0xcc40b086cb099a)) (q (w 0x21e404d86a50222 0xe7c2a9409b8d52 0x19f45604111873a 0x16c0e18ccc82c3) (w 0x12ee207894e8663 0x139e02d8d4511c1 0x131e00280bf098d 0x161a288c05b0de9)))) (q (q (q (w 0x346c4434545889e 0x157e51d83988aab 0x2b422b4c5691591 0x182c50d45b580b6) (w 0x1b0e1f587a08d17 0x294236ec44f1535 0x23cc44043b7876e 0x1bd61518f008ddf)) (q (w 0x1bf606880f70241 0x151238ac27f070d 0x2adc44145458342 0x1c6e423838c8e2f) (w 0x21ca395c05b1031 0x5e442e473386ca 0x22da3a0c87b108a 0x10ec09747598d9a))) (q (q (w 0x1d9602d8b12825f 0x1cc23b4c1b11fad 0x76c62b473180b6 0x130e22f84c28eff) (w 0x3ca23c1c4f70b0d 0x76c2dd478983a2 0x87400447ab8772 0x52624c81488f5f)) (q (w 0x207a3d8c6cb1e59 0x16c36947b780b6 0x21740be882a8da7 0x1ed602d87b482fb) (w 0xc2a3dfcd471109 0x5246a747cf8f86 0x1f6a3ecc09b153e 0xc4213cc279141e))))) (q (q (q (q (w 0x16c25847db9aee 0x15de02d85768963 0x147a2b9c05b0ae5 0x16c28e451f80b6) (w 0x146e02d851a8a3b 0x15c22bac05b0ae9 0x16c25a457180b6 0x12de02d84b6896b)) (q (w 0x1482259c05b0965 0x16c213452180b6 0x10a602d8428884f 0x10aa212c05b0849) (w 0x16c3cb442b80b6 0x1f8602d890a8f2f 0x24fa3f5c05b14ad 0x16c48d47f180b6))) (q (q (w 0x1b1602d86c48feb 0x20823fdc05b150d 0x16c1f847ff80b6 0x201602d898487e3) (w 0x2db2403c05b1539 0x16c38c480f80b6 0x204602d8ae08e33 0x25aa409c05b16d1)) (q (w 0x16c48f481780b6 0x206e02d8cd29033 0x30da40ec05b1331 0x16c3f2481f80b6) (w 0x208602d89268fcb 0x2aba41dc05b17b1 0x16c54a483f80b6 0x214602d8e409097)))) (q (q (q (w 0x3a0a3aac05b0ea9 0x16c732485380b6 0x218e02d8e6290b3 0x3af2432c05b1cd9) (w 0x16c50f486980b6 0x1fce02d87f290e3 0x32a2447c05b1db9 0x16c4c348b180b6)) (q (w 0x232602d8968916b 0x3d5a467c05b1511 0x16c78148db80b6 0x240602d8ed491f7) (w 0xc1a015c05b0055 0x16c6ea430780b6 0x242602d8f40920f 0x1272485c05b1ae9))) (q (q (w 0x16c680449d80b6 0x244602d8ab4921b 0x720bdc05b02f5 0x16c006401d80b6) (w 0x246602d89e6801b 0x3ab2041c05b0105 0x16c60a491b80b6 0x16e02d8f04923b)) (q (w 0x247e6f485d31c95 0x1f62490c0211c61 0x9a443a4927946a 0x24d661485829253) (w 0x12d249dc19f0a12 0x70c43b493d8f36 0x1e7439a82591106 0x8d443b493f8966))))))))) (q (q (q (q (q (q (q (q (w 0x251e1238642846b 0xa9c1cc83930afe 0x1f3e3e78668929f 0x1a6c2f0894f0e9e) (w 0x3f7c7cf49558d4e 0x14ac304887510f2 0x1aa435286a70c86 0xa9c1c7877a92b3)) (q (w 0x2e3c2f0819912b2 0x2ec34d8d55148a 0x1e643e9879d0de6 0x19a462e82350966) (w 0x1424352859712aa 0x13d4353887d099a 0x1dee1508874871f 0x3a424accb3d0b09))) (q (q (w 0x360c4cf495d8d4a 0x21d44b0c2a11d92 0x12cc3ce86f312ba 0x25642bf8199046a) (w 0x21f41c7869b0bc2 0x255428484f5099a 0x1d0a1c7c6a50b2e 0x21740e18e6906be)) (q (w 0x21e4441887710fe 0x66411a896110ea 0x1a6c2f089590afe 0xe3c22f86690572) (w 0x142427a859712aa 0x37a435486a50d4e 0x2566366887a871f 0x1d4502438f871e)))) (q (q (q (w 0x21d4418860907d6 0x291414e82af0c7a 0x1d6445e88a3036e 0x6da3acc9eb04de) (w 0x1d664f58759055a 0x1d6452289cd1465 0x1a9c35286a90d9a 0xe3e1c786970cfa)) (q (w 0x34fa3acc2a70f3d 0x13fc2c0438f871e 0x14d42f7479f871e 0x21e442e8cf71cd2) (w 0x21f44428cdd10fe 0x66435286a70d52 0xe7c2368b0d0b06 0xe3c27f879f085a))) (q (q (w 0x3c7a1c7c88912b2 0x169c0388d970372 0x10b44b187c50126 0x2f7c0db446d8756) (w 0x15622f7c88917d6 0xa9c25d83990332 0x256434e867b0bde 0x22243538889071e)) (q (w 0x8d4662893e8ab3 0x25ec174866908be 0x9bc43e8395099a 0xa8462888750732) (w 0x1a5c4aa83990562 0x1aa45818a710b2e 0x13d444489590d4a 0x15e4284857b0a0a))))) (q (q (q (q (w 0x2ac21c7c38f0ab2 0x12da2accf491b96 0x11b623683ab0f32 0x2fca2bcc02303c5) (w 0x1a8434d84ff0afe 0xeac3cb45ef8c76 0x8d46628e791106 0x133427a887d10f2)) (q (w 0x2f1c51a85808c77 0x24ec35586af0c76 0x19242f782b104de 0x271c79045ef871e) (w 0x24c3c3872f10ee 0x3314596887d1106 0x34fc2c081a1085a 0x18ee3248a350b06))) (q (q (w 0x1e643e28f6110ed 0x8d444183ab096a 0x13d443e8cf30b7a 0x3b3431d84cd09fe) (w 0x166c49d84090bde 0x21d41c786490d56 0xce4359873c8bdf 0x250c3968975143a)) (q (w 0x21e4442858d0412 0x9bc1588cc51106 0x2ac42ac82b90726 0x166c7e586af0652) (w 0x21d41c786490d56 0xbb41cd45598bde 0x18ee5e2869d1562 0x17bc31d84f50ab1)))) (q (q (q (w 0xe3c3248fcb0d5e 0x1fc02890048ab3 0x361c50b849b03ae 0x373a2f7c3930d3a) (w 0x11b444146b383c6 0x16f4239823510fa 0x149c22f849b0d32 0x1acc001814b07f2)) (q (w 0xe845fa81b70bde 0x34fc2c081990342 0x1aac3578a350b06 0xe3c324893b1f96) (w 0x52e2ac82a11d9a 0x4142068d5503a5 0xba4321830b0c46 0x27ac733857f0af6))) (q (q (w 0x253c1cc8fad036e 0x3f2c35586af0726 0x74e27a82a11276 0xa84295857f0731) (w 0x399c522875887f3 0x13fc0e983f903c6 0x3f2c35586af0296 0x1564150838f0c92)) (q (w 0x13140748d1e8297 0x28d46798a3308e6 0x16cc0ec8953157e 0xa84766814b0ba6) (w 0x1aac49d859b0ab2 0x1a82074c38f0c92 0x1914208814b9466 0x1ac20e9c5d31a76)))))) (q (q (q (q (q (w 0x3c9473343f9842a 0x78c011826907f2 0x8a2206cd9d03a6 0x361413283f91e4a) (w 0x1a721fccd9d081a 0xde41788c650afe 0x87c4cf83990332 0xe3c32480e907f2)) (q (w 0x8c7e581e2881b 0x74c206826504d2 0x9a2206c38f0c92 0x18fc236c2650fda) (w 0xfe4206861b0432 0x3a41c7864903a6 0xfac5dc88ca83a7 0x235404988c487f3))) (q (q (w 0x23147b08896881b 0x32b40db452b91aa 0x18ea2acc6491f96 0x12dc2588235099a) (w 0x1e8c714851c8bdf 0x21e473485ef0f2a 0x9343248fcb08ce 0x156443e8cdd10fe)) (q (w 0x1c16e8dc08ab3 0x74c50b8dd100fe 0xa840db899f1c0e 0x67c0cc855910ea) (w 0x19247e580e90342 0x220c1d886e68ab3 0x13341e18bc50ef2 0xc2c07284b3096e)))) (q (q (q (w 0x18406782b910ee 0x56419d8a1900be 0x1bcc4c1815b019a 0x207c3d487a50e12) (w 0x119c734853506be 0x20ac42e884510f2 0x2d043d4405f90fe 0x6640ba805e80c3)) (q (w 0x3a41c781a1033e 0x34fa066c87d00bf 0x1a742e9849b0fb2 0x33e27a8bc70d42) (w 0x3a406684f5098a 0x121c24d869c819b 0x3a43e180c102b7 0x306066838f0c92))) (q (q (w 0x13045e38bc50779 0x33602f887d1542 0x17c06684f510f9 0x13d45e2405f8182) (w 0x3040678ac68183 0x33627a8bc701d2 0x6dc1b4899f1a19 0xc2c1848e21020a)) (q (w 0x33e6568fcb1c0a 0x220c66e89c70f81 0x19ac324887d135e 0x1a8434e85bd0d5a) (w 0x17c1c780cd0bdf 0x106c35683fa8c37 0x2ca4442463b8c6e 0x182443e887f1106))))) (q (q (q (q (w 0x18ec31ecc5f0c7a 0x13342bf857b1466 0xe4c06680e90c36 0x17c656806f071e) (w 0x1be0d080070332 0x39543508c5f0b35 0x33c037861b8ba6 0x3f2c0cf805f019a)) (q (w 0xe3a037c38f0c92 0x156231dc4cd0c7a 0x37c31d869705e6 0x3a40cc84ff0afe) (w 0x33c7e5861b00de 0x19240cf805f019a 0x33c30d85ef071e 0x19247e580cd033e))) (q (q (w 0x1582037c05f071e 0x192443f8883138e 0x1a7426686ad10fa 0xae40db82ed1bd2) (w 0x33c11a80e900de 0x17c65680cd033e 0x31d41c786491f96 0x17c1c786491f96)) (q (w 0x1bc15081d280df 0x192402f80cd019e 0x221a02fc19f071e 0x6e476f406f8d92) (w 0x37e010835a819b 0x1de2074c06302d5 0x349a0e9c4df09ca 0xcfe2e986ad067e)))) (q (q (q (w 0xd6e12c8a2b0851 0x20ca272c26f1065 0x1392140c26f0502 0x1a722acc38b1cde) (w 0x8642cd45619ae6 0xa543bf82650776 0x248471283ba8433 0x32543b18d870472)) (q (w 0x3b8c2c3423983b2 0x186e07f89ce8bdf 0x1a8434e85df0e6d 0x10bc29685748c77) (w 0x18f625e86a08a5b 0x37a234bccaf0bcd 0x1c08246b39ae6 0x10dc2bb46e78006))) (q (q (w 0x1234058876e8e6f 0x7542eb81fc8eb3 0x2b641218a6483fb 0x173e0f785ce8f0f) (w 0x15c23cac7351e89 0x1bee36884d50df6 0x5ac3cbc8ff0251 0x1e7e47f80a68f33)) (q (w 0x2032387c70f035d 0x1f0e36087c18906 0x120c3b5880d1731 0x1fb636683550d8a) (w 0x3762418c4830ec1 0x47405348c5800e 0xea49dc06b02d6 0x824403493f87be))))))) (q (q (q (q (q (q (w 0x253e1b28e6e900f 0x146a3c7c78f084d 0x7642dd495587d6 0x25863368a3692bb) (w 0x14824b4c4670f69 0xa7443a496b88ce 0x25c612c887492df 0x12224bbc26d10e9)) (q (w 0xb0c1814489908e 0x12066a78480908f 0x12da4bdc4831715 0x1fbc3db498188ce) (w 0x3f411c49858ca6 0x27743ff4987992a 0x25ec4ee89489317 0x1e6c25b49498ffe))) (q (q (w 0x20c64188558931b 0x109a4cbc27f12f5 0x329c3fd43f987f2 0x7346c2807e9333) (w 0x258c3ff499b93ae 0x26ce1a68850934b 0x28a24e6cb150d89 0xbc05247c18f82)) (q (w 0x28fc3ff49cf80fa 0x364c628836693b3 0x279e4ac86f893cb 0x19124fcc0911ec9) (w 0x112c05349ff8bae 0x3440b54a0180d6 0x281e2668414940b 0x221c43f84e11109)))) (q (q (q (w 0x138642e88791102 0x2a62506c7d30ffd 0x283e30586c90906 0x99250dc4370fe5) (w 0xb6a2bcc2690af2 0x1b5c4cb4a1f818e 0x1b7628386dc932f 0x2c9a510c6090f21)) (q (w 0x64c4f24a2383da 0x24ae241892a93cb 0x24aa515c4830ff9 0xc8c3fa492b8b7a) (w 0x27661f589d8946f 0x222a51dc52f0b69 0x119c4044a3f8d8e 0x202643f88851112))) (q (q (w 0x1df2521ca350b05 0x1ff4537477d934a 0x10c43bc4a518ec2 0x14fc2da4431886a) (w 0x24f437c4a578d96 0x225a52cc3ab127b 0xd543e14a5d98ce 0x2a0e336884a94df)) (q (w 0x2ab4543c4f5124d 0x2a2e22f883a9513 0x3614136807b056d 0x2142546c21d056f) (w 0x13345134a918a6a 0x16343db8a590e5e 0x25643fd4a278756 0x2a6629a886c952b))))) (q (q (q (q (w 0x228a506ca0d0bf1 0x96254dc8b3063a 0x2a760dc87318e62 0x3c82554c66d0ca5) (w 0x7fc40d4aaf8f8a 0x2ad613f82549567 0x39e1ca80e70731 0x31c2562c6c90df1)) (q (w 0xf742f34ac9853a 0x3fac34d81b315a3 0x1af424a867895b3 0x120c406835514de) (w 0x2b860c78d368cf3 0xf8a573ca6108a9 0xf7c51643e38bba 0x5a21efc11f0246))) (q (q (w 0x66c05345dd827a 0x2bd647f8ee2945b 0x21f257ec6a70f9d 0x3aac0824b0394b2) (w 0xd0c1c94b0589ea 0x2c2635081f9160f 0x2fbc7038e1d0101 0x2c261668b09036e)) (q (w 0x1ab425e81f31795 0x387459a8117020a 0x6dc5f78e07195a 0xc1416682d505ae) (w 0x34f2588cb090042 0x292c6158393160a 0x845848b11059a 0x3612584c2d705aa)))) (q (q (q (w 0xb3416b8c2d03f2 0x4bc4154b11860a 0x278443d885d110a 0x1ab40d486af1f62) (w 0x2a3411f8887130e 0x1240288763123e 0xf747ad412f80f6 0xb5c61685e7073e)) (q (w 0x34b413241a9859a 0x2c4409781a9130f 0xc1416682d505ae 0x261a097cb09043a) (w 0x38ba4c3c2cd0fc6 0x13d434e8f2b1ada 0xb5c0db81a90472 0xc1410e8987059a))) (q (q (w 0x4be03d812f1622 0x221211cc58d1309 0x222443e8883144e 0x337c443498592b2) (w 0x2c2670e8398951b 0x2c24588c8351101 0x221a584c1750a7a 0x1bb2589c885167e)) (q (w 0x16ec4c24b1584fe 0x238258cc6ad0b36 0x239647288c7144e 0x220401586d5110d) (w 0x155455e4a2790ea 0x21fc443885d0a6a 0x6a435681f2957b 0xb5c0678b071496)))))) (q (q (q (q (q (w 0xa408080f9060a 0x65c78640cf922e 0x18ba0f9cc5115e2 0x2602583c8870aaa) (w 0x39458c4b1b8756 0x33c0148101060a 0x18ca067c2d7122e 0x2d740d749179316)) (q (w 0x6f42608bbd0752 0xef4247867308be 0x195c2d185a5130a 0x1f1435689c70ca6) (w 0x21d454a87ff13ee 0x86c656898712b2 0x178444181b70456 0x30b448f85bd0bbe))) (q (q (w 0xc1407282cd0572 0xb5c44480cf0006 0x2ef45e18104837b 0x3cac2548e2e8753) (w 0x29644e084b28953 0x874182826c9317 0x21d4067812f019e 0xea42248588825f)) (q (w 0x31440b7806700c6 0x3cea136c0030282 0x9b43a08eab0a12 0x7ee0ba85e503f6) (w 0x3aac2848f2b0b05 0x6a42ec826d0e82 0xb5416b8c2d03f6 0xe540de80cf059a)))) (q (q (q (w 0x26b432a41fb82ea 0x2a5434e89f70cd6 0x22243578169022a 0x3f40a0887d00c6) (w 0x7ec58486ef15d2 0xb5c15c8175072a 0x281c34e41fb819e 0x3cac136c7b11102)) (q (w 0x17660de81fb0a52 0x1a7408d84a301c1 0xb54254817102de 0x13044c244a3859a) (w 0xe8c34e849b0953 0x50425180670752 0xef42ec80e505aa 0x33c00185e50bb6))) (q (q (w 0xb5c61681f90726 0x30ac2544655859a 0x1abc4f0826d1c12 0x17941de83930caa) (w 0xc07285db03f2 0x30b40de81fb019e 0x2af20fdc2d7059a 0x1abc33588811fba)) (q (w 0x16ec2de8a4f0d3a 0x128a136c59b185a 0x6a4136814100ca 0xb5c2ec81fb036e) (w 0x6f40678305059a 0x30ac58240658d5a 0x4142248aac83f7 0x6f44da83931c3a))))) (q (q (q (q (w 0x1a7471783a11e56 0x33c001806503f6 0x9b616b82d5059a 0x9fc57986ad0aa9) (w 0x221c43d885d06ca 0x1940fd81bd025e 0xb5416680cf0006 0x38bc530826d05ae)) (q (w 0xb5416b81fb0d3a 0x6f40678003059a 0x30340ad406580ca 0x4be582869c819f) (w 0x2202032c34300c9 0x504074415b9aa2 0x6f60ba86ef15d2 0x7ee4928ccf11c5))) (q (q (w 0x9b60ba809d15d1 0x220c4e38e371529 0x38fc5f244a39112 0xb5c0db8e45061e) (w 0x25e216bc065059a 0x65c78844a982ea 0x176e75f87868bb3 0x173a2f2c43b0851)) (q (w 0x1f3c5f546558792 0x155a3e7c2d10cfa 0x3ac25a45578342 0x6dc0e68efc930b) (w 0x281e6bb887c935b 0xe647d6823f0e9d 0x29861848a81072a 0x2cd255ec9e11451)))) (q (q (q (w 0x5aa579c39903e2 0x2b341844b058256 0x2b361688beb1ee2 0x72584c9b90729) (w 0x292c0d449a99352 0x6a61c98fcd17e2 0x6dc18481f51859 0x26a41b5834306d2)) (q (w 0x358c5f149a98d52 0x38cc71680cf020a 0x2b3433f825d0d5e 0x7640db83690726) (w 0xc240e68dd703ae 0x26d47038bab00ca 0xc24032830e9633 0x22ec11c88c080cb))) (q (q (w 0x34fa11cc959117a 0x1912460c3a313b6 0x9fc7c249db8bc2 0x2ca60be887a964f) (w 0x2562596c3a11791 0x1b345e6405f80be 0x7f615781fc9673 0x3239bc6d50e6d)) (q (w 0x14d4333400d8da2 0xede1ce83b68ccf 0x25824a7c6d7129d 0x39c53049618d8e) (w 0x2cf627e8b8094c3 0x522288c6c90a21 0x31c2634149873e 0x131e3648908818f)))))))) (q (q (q (q (q (q (w 0xda02dc6cf00b5 0x1b5c2ac4037873e 0x1b5e0c7893a8ab3 0x2bf2484c39f15cd) (w 0x1b54485493b85a2 0x1b6636c891c9217 0x178a170c18f05c1 0x1b1c18345e38d92)) (q (w 0xdf44ac838a860f 0x36342800c8717 0x241a48ecc7512b1 0x6d448f46cf8d9e) (w 0x247e3638a82920f 0x246a366c6cd14dd 0x114401b46d58daa 0x11461d08908806f))) (q (q (w 0xb82484c67d1275 0xa644cd42e18286 0xc1e34283069237 0x1e4a49dc5d31639) (w 0x21da3c9c8e91052 0x9c451147678ece 0x197e32f84c09053 0x724cdc35d1915)) (q (w 0x1b1c46e401d947e 0x29be36388409447 0x270a1fcc3f90819 0x222c443888319ba) (w 0x1b1c459440d90fa 0x1e3e3c7851e9387 0x288c09986c710e5 0x21fc78c888a90e7)))) (q (q (q (w 0x146c0958e849507 0x73443a4ae78a42 0x2cfe6ed85ba95fb 0x21ba41ec0751079) (w 0x262425a486f8d92 0x38c259498994b6 0x1ffc20f89de9683 0x9bc037887d127a)) (q (w 0xba418580e50b7a 0x1a7461784f5099a 0xe6411f81b705e2 0x21d4398801d072a) (w 0x2c240dc82f11bae 0x9bc1ca823f036e 0x1cc6037801d0732 0xe9c3cd82071681))) (q (q (w 0x24f437c88b1075a 0x23dc1d188cd07fa 0x21d44848731115e 0x133427a84ff0b5a) (w 0x34c46eb83dd01ca 0x30bc0dc830b0d3a 0x6dc58482e905e2 0x8fc13780e700de)) (q (w 0xe9e00e83950732 0xeb64668a5911d5 0x1e6c21385190965 0x219437c875512c6) (w 0x10ec47486ab11aa 0x296441c80750196 0x21f42668395069a 0xae46b388751502))))) (q (q (q (q (w 0x1a6c3308abb075a 0x394525830903f2 0x13d41cc81f1061e 0x741d3855f099a) (w 0xeac4c443dd80de 0x20bc45588a500ea 0x198455d83ad07ba 0xc24187869b01ca)) (q (w 0x7e443a84cd09ea 0x359c2af81f11496 0x39c1cc83a71502 0x220a073c06f003a) (w 0x133403783a79606 0x34c21d6c01d09ea 0xc2c1878be50cba 0xeb600e83ad01ca))) (q (q (w 0x2f8c2f38acd1fd1 0x743508d6b07b2 0x179c3538d1687bb 0x743508acd1fd2) (w 0x6840cc83dd0b02 0x220a28cc3ad01ce 0x1ffc0dc87c51ad2 0x16f40378feb0ac2)) (q (w 0xeb428c801d0d42 0x35fc2918d168a33 0x1a8443e8aad1512 0x6641d683dd0a32) (w 0xeb600e80e70342 0x1c641eec6ab10fd 0x1fec40689750f46 0x1bc35288890906)))) (q (q (q (w 0x221228cc19910ba 0x39c14085190fe6 0x21e4443843b075a 0x16ec3028a028503) (w 0xa046ef43ad9242 0x39a140c0e70ace 0x1aa461545199bba 0x76434d86a11fca)) (q (w 0x221a302c01d00ca 0x96448a87dd1996 0x16f428c81b900de 0x76443a8cc50c0a) (w 0x68400e828100ca 0x31cc1c940e781ce 0x9bc073451997de 0xa0403281d50a32))) (q (q (w 0x2c640d440e7803a 0x7560738281003a 0x7541b486a9159d 0x74140806501ce) (w 0x21d4015888081cf 0xeb20eac06f01ce 0x1946448dd10052 0x740ec8e3d192a)) (q (w 0x275456c85608503 0xa043528d2b0e3a 0xc3c05f806503aa 0x1a6a1d6c01d0612) (w 0xa3c176856115a2 0xc240ea82811fd6 0xe4a302c01d00ca 0x37441d6871d19ae)))))) (q (q (q (q (w 0xa043028acd00ca 0x2fc004801d03aa 0x138205fc309061e 0x26b456782b50d4e) (w 0xe6428c82f102ea 0x34c40e6825f0726 0x7540738281017e 0x285c1c943ad803a)) (q (w 0x7456681b70526 0x75414080bf039a 0x1e4c46543ad875a 0x237a270c9250fe6) (w 0x294c44384e111ca 0x9bc14f80091c76 0xe541c980e502ea 0x2b3c5f282f10616))) (q (q (w 0xa04698806f075a 0x2fc0eb801d01ce 0x35442da43ad83aa 0x2204492817509c3) (w 0xa7c03786ab072a 0x1ab47f582f10726 0x2fc69883ad0d4a 0x75400e80e70502)) (q (w 0xa064d28a5a817f 0xfe21d6c0e71101 0x16f470f43f9934a 0x181600e87e51032) (w 0x3f6a270c06f09c1 0x1bc44384e10c0a 0x6a21d6c3ad124a 0x6a600e80e71352)))) (q (q (q (w 0x6a40e6829f0a31 0x6a61d6801d00ca 0x7341e6c2f10799 0xe4c05f807b1a62) (w 0x13861d6801d053e 0x26e4131821706f1 0xe4c1cc819509c2 0xeb405f829f00f6)) (q (w 0x377c53042178352 0x2822270c087003a 0x2a140d981b11f4e 0x21d401584e103c2) (w 0x1bc1d681a9042e 0xf320d4c0bf0006 0x34c4542825f03e2 0x13f446342178006))) (q (q (w 0x237c03a82810a7a 0x157c01588e3106e 0x2c2438e81b710ea 0xe6411f821714c2) (w 0x740d48175072a 0x6a605f80e700de 0x14a44408c17110d 0x28f41d480490836)) (q (w 0x16ec2cd85fb0c06 0x1a6c0ba8a4f0b7a 0x1d3c1ca845b0ac2 0x26f414f871d13aa) (w 0x1d8c338826f0526 0xc24032830f03aa 0x1c00180e7003a 0x24c1a9017e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,1035928528602734689),(11,130868802688602808906743815),(12,114910240563337),(14,16644579511),(15,109412682498185),(21,869295341987176495),(24,65289410570967669760229511),(27,72845750544066088493457553),(28,91282533294896196627071023),(36,131954348843174),(45,544997684231667760),(47,1121528813467213953),(48,1562799102436458525),(50,136901748514982),(55,1966209),(64,11678122127),(65,9150666050926625685601),(71,1121515066954768530),(73,1504258906229702670),(74,74962293200719306162569384),(77,133605495619799),(85,1035928531555983534),(91,13355960682153648021546),(96,1121528813870391511),(99,8486475169636828995731),(101,508965585724760081),(102,891425033308082321392344514600),(103,1121529362753675410),(106,64383048328715367900954771),(111,1089990971020664967),(113,34759827421229969580310534),(115,131956496408759),(116,66496823744058005491163275),(136,123160135155913),(146,7969898747490334834833),(151,9187577550721627865222),(156,2139948428184489377798),(163,1035946122198278278),(164,126458670014677),(165,136904768757964),(166,119859250954395),(167,13577380161132188672017),(171,127005875159086),(173,15034171485),(176,9187573055923462799541),(187,85772108693537),(189,72541305245646266477281368),(190,85771571175457),(191,747788628630165314667079491631),(193,83567246057489),(195,7084387477404552478753),(211,1558374120105402394),(212,131956831953079),(213,174243515532930815350438074963846827999279),(214,35738087718944),(215,222104838832168),(222,67707963330605608711839777),(226,118211594076249),(229,747804643539490373091471999016),(233,1837521980254421017),(249,1121520015696437393),(253,131956428898385),(254,8892371075658583056529),(261,32340684347767820887670790),(264,32038452888361113923944458),(265,747805852612901954708832616486),(268,73148535446313658018480273),(282,117659959230487),(284,73148646198845036336513074),(288,8117436682278578372756),(290,4462605538907061055616509398958228),(292,8744693534779314937998),(293,71333560143779537324466315),(307,792729752825872427),(310,67706930240855147390500897),(313,1932103070188789786),(314,108203325485551235583762519),(316,4464630029826597994525),(317,13577348635934796931113),(323,14020034461607198728221),(327,1089973376687399081),(328,33851841631294956146851856),(345,4868293345967603203088656224075916),(346,106114617548957),(347,594269253753459172555980325003),(357,36272091640008663909163026),(359,136905506881749),(363,1121499123834839212),(368,72845861093901949281116299),(380,1378133375638200343),(387,8929305122037949988920),(404,9187564043226314383574),(407,8302003221998886633617),(408,4722830383870988599310),(415,1121528813870080169),(416,132504104591520),(429,827035228702344553834146553870),(435,1085491220019675289),(453,1441187618913386528),(455,1121528813466951794),(461,73148498426729119549341864),(467,1035945570630041622),(473,7084391982655930638369),(475,118210990121095),(477,1040455773099180166),(488,995413729243398294),(494,1925210),(495,8154379702874804502676),(496,132504104697902),(497,69823436013043914066174088),(499,3357685765020355543046),(502,1121520016703504534),(504,100957481266341228285886534),(508,70730646931632088215584782),(516,75264524655623515695136942),(517,66800715464475091397607563),(518,13208985781440458965030),(522,576514084792107040),(523,75264524470952838343073969),(526,106114617442461),(528,1013430876867133593),(530,183623811153990),(531,183623811153934),(532,183623811121166),(533,183623408467982),(536,224307956056145),(542,1657386792259428429),(545,990912320115400731),(548,1121528262638010512),(552,1080982672120619165),(555,123159598211216),(557,131956429430928),(558,824256600223375531),(566,8597218666330316988586),(567,34458149440711615975153682),(568,6937411062853300212682059015684176),(572,128108541304966),(574,972895731106586825),(575,6862891440529069260833),(576,73148498570862451714842824),(577,3383424),(580,1116998272919207993),(581,1013424279059169433),(587,73148498570861897797746822),(590,576522881690099729),(592,136355885498585),(593,8929278100444950724658),(596,106114483101729),(597,73752592532275843088703636),(600,1540279456911474758),(601,1540279456911474710),(602,1540279456911376406),(603,1540278906820018198),(605,132505983885488),(607,1085497268072095913),(609,972895727079022663),(611,63779258589276),(626,127005874331694),(627,70730425165314363635752986),(628,119857236893723),(629,36271058496239748084465688),(640,517290349550164463064450039035320150122540),(641,9187437903399454187670),(647,1013430323420274833),(648,4169446096402129764412),(650,1058442681200550027),(652,106115422879912),(653,1558296054712647754),(654,1558296054712647706),(655,1558296054712582170),(656,1558295504352788506),(661,886434589406704404525478527023),(662,12987084341976249245728),(668,1837521980522823709),(670,123155504037921),(674,1013428676904624273),(682,16108044397),(683,123708011569297),(684,96722588789153246367678496),(685,63778184716348),(686,132504104468526),(688,1121515066753458342),(689,9150404786065225777184),(690,916150591401302634678472015922),(692,534855084408654759800486330503),(696,12987084341976316444752),(697,12987084341976316444704),(698,12987084341976316379168),(699,12987084341976047943712),(700,8486322025807343861928),(713,4206335084795594637352),(730,576514084792041504),(739,13208413748962376736809),(743,36271648864101102483046444),(748,1121520016501743761),(749,9187573055923462873261),(750,56826413324833400558870668),(753,124526480584157326849310800),(754,1504264402646474766),(759,8892344074954157195424),(768,15906463915),(779,33853944816841031007174696),(781,972895731307700371),(783,8855504637145870639246),(797,1121528812863643852),(798,1121523864994111639),(810,36271648864106050285371436),(813,16644964481),(815,9039999095636198351046),(817,134704335896755),(819,481935191867473949),(828,921066079282282640084342104116),(836,7708226811946639649682388093968432),(837,13355951674953587712047),(843,8855486620552029077654),(849,136904768684149),(857,9187564043223428407462),(865,1630365194696540251),(866,3539072),(870,59379802447931),(871,544997684231733304),(873,544971292731113504),(874,62128917250080),(875,4462667441652123926058495919726737),(876,36574175444400737622622240),(877,213856219643910),(878,123708548259985),(879,216055242899462),(880,218254266155014),(881,213308745809960),(882,222652312666118),(883,117657945956491),(884,224853617901608),(885,1053962168162811986),(886,1657386792460615728),(887,123158188490785),(888,2810167),(889,3547451),(890,1085494517279613073),(891,216057524879400),(892,3506304),(893,544988887400505424),(894,65289927079803932852248712),(898,3318043),(899,1013431426891849943),(900,3547421),(903,158882920235048),(904,3350817),(905,218256548134952),(906,96718788444595699669467183),(907,13208904651218371756102),(908,940939013525417476616874319901),(909,792356585258758943291015036960),(910,106114953126063),(911,162181455118376),(914,164380478373928),(916,17531121683048928624328710),(917,576496490458251296),(919,3449191),(921,1116978477548445757),(922,3547439),(923,1585329197751664672),(924,32644945142686766466457614),(925,3186995),(926,13355929156955920621615),(927,16711065689),(928,105563586494497),(929,18136064257745605194104854),(930,3449143),(933,3547447),(934,36270136028414079079350296),(937,6368958884011645846577117779017768),(938,576493741612089370),(940,28110587807869520008265734),(942,13872496542762679066649),(943,1441187618846343216),(945,127005875372207),(946,70376529559612),(947,105565331071033),(948,1085496168560328873),(949,3547457),(950,218258695880776),(951,3099395317538511470598),(952,1040450275608043655),(953,222656742391880),(954,53332421574688),(955,1824024375511933004),(956,224306009833544),(957,132504104607790),(958,4722848424660730306640),(959,1040428282691068039),(961,1013428127618302105),(963,1121528813870252205),(964,1121523314097250473),(965,3514703),(966,70730757467960454830981289),(967,3394610781114079592462),(968,13577312604388260847663),(970,15975704609030874193934),(971,8154402220872941338760),(972,517507299247044817684809220232),(973,3514711),(975,66801158213357756927279240),(976,1630365194696540234),(977,3416411),(979,3514715),(981,1040455773166362759),(983,842269349062525062),(984,16107962497),(985,1085468127255666827),(986,576511335945879578),(987,3440768),(988,74962293200719307437867208),(991,15705260107),(992,576522881891795004),(993,70375992688700),(994,3481959),(997,36271907132035531643879464),(999,9187573047676252905653),(1000,864776894657568827),(1001,3481963),(1002,2974031),(1003,1085494518957547718),(1004,8486497689285307326664),(1005,7932924208295196278922),(1007,1666398390298755122),(1008,35737349390365),(1009,1085468127255675049),(1010,62129588469840),(1011,1585320400987529296),(1012,869290946961080477),(1013,66528171720760),(1014,4464621023177971605563),(1015,3449203),(1016,576491542320398358),(1017,62129588273200),(1018,576527280542253112),(1019,297140974715045566830726447156),(1021,3408000),(1023,3473536),(1024,74962256293718160435380270),(1025,126455515504777),(1026,38690090862199362336251929),(1027,4722848400468722704410),(1028,12766236898774324273178),(1029,96718788228419618752167965),(1031,846853145309220565352855535686),(1032,4722852921662146830365),(1033,183624683593798),(1034,5792966772361025167496),(1035,616566985867583820107105132576),(1036,576514084523606048),(1037,35738087735338),(1038,436897546729029661),(1039,12765561280206010277917),(1040,4722884455657577693222),(1041,4722884453457749278807),(1042,576519582350270546),(1043,12322934004627232448526),(1044,277330306866150151540777033775),(1046,864786795631353905),(1048,69822218167598691608133664),(1049,127005875372078),(1050,105563317608481),(1053,576524531696156754),(1054,1080943082922696719),(1055,544999334170386520),(1057,614091105900292554434501009580),(1059,11437499272096353927190),(1061,70376529690716),(1062,11142698173774585741350),(1064,66528171753532),(1065,62129588011025),(1068,544988887132012576),(1069,123155772473377),(1073,544988887400448032),(1074,3473521),(1076,7708172342584394489531290641326106),(1079,131951865372700),(1080,4722848401019082522671),(1081,9150566931049268863003),(1094,12322934004627232448586),(1095,508942495980576800),(1096,1990714),(1100,67707852753721205614714937),(1112,576487143736950822),(1114,4722830383871055749134),(1120,8892344074404670046384),(1122,96768768565387),(1124,31133049948863736691679246),(1127,576493741612023834),(1133,4464621008333423632416),(1142,56825306493165181198278796),(1145,105563586043937),(1149,508942496047685664),(1150,1094495120404390089),(1151,14832836817),(1152,4722884429816101527578),(1153,2941231),(1154,9150621011627119288416),(1155,1121529364297343149),(1157,544997684231807064),(1158,871584749101188862991967985696),(1159,3449209),(1160,576527279736946744),(1161,119311441690777),(1163,576522881690370096),(1164,4722659247634904252433),(1165,7121267467402305732742),(1166,103916399558785),(1167,66528171884636),(1169,118211593576471),(1170,131951059804241),(1171,8486515705333084250312),(1172,96768432914478),(1173,1049409090042626104),(1174,9150666051479267770566),(1175,8670987647470515396778),(1176,1044962122311065775),(1177,1532018),(1178,9187568543526735585440),(1179,1058448728514674830),(1180,11142297321521979711530),(1181,1121528813869990060),(1182,576509136654090262),(1183,977373488317800582),(1184,972895730301067417),(1185,11142315338119512449038),(1186,11142671148878353784846),(1187,1085481872090595501),(1188,316949224232465717916732882976),(1189,34456378341592113233592338),(1190,11437526296992653131814),(1191,11806425149669288181789),(1192,1711434386102509621),(1193,132506722082992),(1194,1558304301117038674),(1195,136904768675993),(1196,1572993),(1197,557138305871506982509401473158),(1198,1040455772025577647),(1199,3514721),(1200,13872496542212252172313),(1201,3481935),(1202,132504104542368),(1203,1085491219751575712),(1204,4722884447410435317786),(1205,12765664862997775466522),(1206,120407060603014),(1207,132503030800430),(1208,1360182748199043086),(1209,2842939),(1210,3416379),(1211,93469629595694),(1212,106114483224721),(1213,576496490189815840),(1214,3099395317540793450536),(1215,3481903),(1216,12618090910408099020822),(1217,3449175),(1218,12617969311017995788313),(1219,72844680538322124993282214),(1221,846824135369770922095881674774),(1222,1932092074401251350),(1223,3416445),(1224,136905573982361),(1225,136905573671081),(1226,9150593972441799458873),(1227,508942495779250208),(1228,576524531696025650),(1229,14020102020550418194477),(1230,111829881547431942942285874),(1231,132504104698031),(1232,2842967),(1233,34760011924706101771681818),(1234,2744448),(1235,1508763056686546982),(1237,136355549806721),(1239,12550070355),(1240,1121520015226699929),(1241,103911969939548),(1242,136904298733721),(1243,121508719665298),(1244,103916131229862),(1245,1013428676367556761),(1247,1040432130981970062),(1248,8929260079443331440723),(1249,136351925149754),(1250,128650578813027),(1251,133056611278947),(1252,66196252509633430609363084),(1253,842269899086766219),(1254,576496490458316832),(1255,62870636662092568835793031),(1256,118211795427475),(1257,9150670557827942449320),(1259,869295345141883022),(1260,576520133112717354),(1261,1121528812326486185),(1262,3481969),(1264,123159933321309),(1265,17833685210871661313736710),(1266,132506251927705),(1267,3506368),(1268,6494024117452704669832),(1269,1085496168627437740),(1270,4280058992004488953888),(1271,8486484158686758821927),(1272,1918659564040838266886),(1273,13208332681418425950255),(1274,16643956851),(1275,3416435),(1276,537329149327595157081480634511),(1277,9150639008432972570679),(1278,38688024574639534816624657),(1279,1085494517749383337),(1280,72845344589573134576918664),(1281,8633913992245169733770),(1282,66496823744058005826723980),(1283,6752310067928769839190),(1285,1085473625552003228),(1286,576519582752784426),(1287,63779258589244),(1288,1711431637323751453),(1289,7969930299079226622057),(1290,32644945066126123295170586),(1291,103915594293390),(1292,11585073225236054728730),(1293,62129588412464),(1294,3416427),(1295,1089987120515678387),(1296,13577871053490833858607),(1297,136354072633434),(1298,186372858675272),(1299,1080987068824740014),(1300,1711429987989159996),(1301,3088512),(1302,62871263855890825760309384),(1303,9150670557827942711496),(1304,123709622509772),(1305,136904298930380),(1306,123709890977992),(1307,4722911482202137485337),(1308,8634112159971199967296),(1309,576514084724932640),(1311,2031745),(1312,12953321521),(1313,1013430327178756256),(1314,132506252378321),(1315,123709555318944),(1316,12953428128),(1318,1121530462131003561),(1319,14564253847),(1320,1020135437826175646525613670425),(1321,100617461899411),(1322,1013430876196315281),(1323,53331682918429),(1324,576517383058546710),(1326,109415830275254040306040874),(1327,53332421525578),(1329,130307833176236),(1330,1121528813870252208),(1331,106115489833113),(1332,123709622419609),(1333,132502963167313),(1334,132505110650929),(1335,136349106577424),(1336,1085496168627806416),(1337,1558298803491651610),(1338,8486484144393913065499),(1339,1585329197751697440),(1340,576510785049116686),(1341,61057026490673648194666635),(1342,1085494518957400233),(1343,1585333595798052896),(1344,106114214789265),(1345,13651707627107141738546),(1347,9187514500331542864072),(1348,9187514500331140153544),(1349,950329897904922722),(1350,13577884581334226894896),(1351,100616656593031),(1352,544998782937825309),(1353,106115422724249),(1354,3408064),(1355,5903647236803349586055),(1356,1053928081825964123),(1357,9150449853946866901047),(1358,752171509736661006),(1359,1035946675981140168),(1360,118761685926023),(1361,1842038772410589241),(1362,123708011675801),(1363,123709823778849),(1364,1666398390298886194),(1365,136905574064343),(1366,1121520017039089872),(1367,15680196387296646717487),(1368,1035928531555958952),(1369,94012606734386),(1370,11142342363015744405542),(1371,13208413754460270772294),(1372,14161469587),(1374,114856217986605281734123580),(1375,1044962122311319752),(1376,1121530463808970968),(1377,62128917282904),(1378,3506289),(1379,9187514500331140169928),(1380,1085494515534741673),(1381,123709555343393),(1383,9187568551774012211367),(1385,136905573965977),(1386,123709354016928),(1387,1121528812594897041),(1389,100617260572810),(1390,1085496168627699916),(1391,224854490456104),(1392,65289410557456870878118033),(1393,9187573055923462799573),(1394,869291496716894365),(1395,856711332602670283501880361034),(1396,123158188392481),(1397,127005875183751),(1398,3911169165215450349574),(1399,576519582283071502),(1400,123708816728209),(1401,8855306445777387389072),(1402,132505983983792),(1403,1085473625149415592),(1404,127558852591655),(1405,127000640020519),(1406,100616656707630),(1407,264944558653512676857186967592),(1408,74962293200719305290121384),(1410,8117288054694178029595),(1411,13577884630812250144816),(1413,1040449725516660871),(1414,9187573055923462873301),(1415,106114684551229),(1416,123158188458017),(1417,1657456619972001889),(1418,13577312603837364183087),(1419,9150521906047507890285),(1421,12618090917005437362198),(1422,1121528813937098924),(1423,12618009843415447429145),(1424,792729753094414482),(1425,1666466560019808338),(1426,7707632597100673135379230344486984),(1427,72544183090809514660061227),(1428,105563586428961),(1429,1080987619922960528),(1430,1085496718383653069),(1431,1058470170803388525),(1432,869298643475431581),(1433,4169455099202062680104),(1434,8855306445777454497936),(1435,12953321533),(1436,1441187618846343200),(1437,1085473625619144864),(1438,75263565325826098019377288),(1439,1089998116705624230),(1441,9187564043226314358984),(1442,16711876725),(1443,14020647011082320969788),(1445,118211594018951),(1449,14020102020550821240924),(1451,8929206035155875692742),(1452,1085494518957662409),(1455,1085473625686147217),(1456,1089999768255258822),(1457,9187573052624927908041),(1458,132506990485703),(1459,132506990485680),(1461,222108463186019),(1463,968389381894381703),(1464,132504104468625),(1465,132504104444049),(1468,1630361895557636173),(1469,198465338834984),(1470,14020070494803673833564),(1471,9187564045425740407009),(1473,9150666051479267508390),(1475,1089975025887764626),(1479,1085491220020101280),(1480,11806461204855794393129),(1485,297140974715081595626671513649),(1486,1085491220020125856),(1487,1089990971021205705),(1488,8929264583050610270409),(1489,1085496168560730313),(1490,1666466566462398514),(1494,1414234198319259698),(1495,121510733349021),(1496,16712007797),(1498,36271648796553706417479720),(1499,8560329705972183711912),(1501,1121528814004502732),(1502,136903762043084),(1505,136903761952921),(1506,136905372786904),(1507,136905372664009),(1512,8597223188624259342486),(1513,9187518998982964994201),(1514,1441187618846277664),(1515,17531343052985563827470346),(1518,134706416484541),(1519,136905372663977),(1520,7969754636150751019153),(1522,9187568551774012203175),(1524,132502963200081),(1525,136905506881717),(1526,1085496168560664777),(1527,106115422879917),(1531,9187564044322335940742),(1532,74962256293718160435437736),(1533,1666395090622799925),(1534,1711434386572542012),(1535,1842034374364004401),(1537,911199133549191299052908453996),(1538,121510599155912),(1541,13208332681419164295238),(1542,1089990971155439762),(1543,9150666051479267909830),(1544,136904701575337),(1545,100067437764751),(1548,12618090910408166268950),(1549,1504264404458881038),(1553,8892375600151817486536),(1554,1121528813870399686),(1555,134706416558269),(1556,9187568541327712329888),(1558,136905439903924),(1559,136904768463029),(1561,1117024664621359281),(1562,4464639049123836264488),(1564,62478746394127924395127306217507848288),(1565,972895730300936330),(1566,32038674276311596202786826),(1568,14020102016151365050397),(1569,1558304301117038618),(1572,1657386790648651824),(1574,1441218405574549536),(1575,1747432393037717551),(1576,123709890822301),(1577,96718788228419618550841369),(1581,1085463729074946190),(1584,1085463728604979342),(1585,1044962122311000233),(1586,1085496716772638891),(1587,1630361895557619754),(1588,106115020095645),(1589,106115557032093),(1590,8117414157133615882380),(1591,1049465169229701254),(1592,1040428282691272873),(1594,106115557187752),(1595,11585037213481465929757),(1596,1040449725651321031),(1601,13651113095330338922551),(1606,1035946125889290374),(1608,6125438744705404038538038238920710),(1610,127005875363990),(1611,8523413684433464967302),(1612,5903665252851260743769),(1613,599232499111764944048062873734),(1614,968382784086392978),(1615,31131758528153741401669642),(1618,111829918476942290041921591),(1621,11437499272096421175334),(1622,132504104689837),(1624,6369444173129812637842476311650351),(1627,127008760782983),(1629,11806208973588639514641),(1630,1121528813870399654),(1631,1414162722278776874),(1633,136904030486741),(1634,9664061455),(1636,1657386792259166225),(1642,12322888965331752443921),(1645,56826413423925238221193362),(1646,15435751495),(1649,851283145722814630),(1650,1035945574924869696),(1651,995415378779332754),(1652,65894427117316265315844242),(1659,1504261105521393734),(1661,72543703619657961527541904),(1662,8966153565944704819334),(1669,8302016736649549185180),(1671,56826413423925238221193367),(1672,8486321992267675230262),(1673,106115422920864),(1674,842269348727054478),(1676,1013429776415981724),(1680,1040455770549117063),(1681,6899893028269067485329),(1682,96217066512527),(1683,127558852501670),(1684,123709286916241),(1685,96768768532615),(1687,132503232192687),(1688,1121530463741853863),(1689,13577348635934797389872),(1690,132503232192657),(1693,1121528814205984944),(1694,123158255870139),(1695,1085491220020134100),(1697,1085473625686147088),(1699,14630608971),(1700,132505379938449),(1701,9039918025895102906524),(1702,3121495),(1704,14630527069),(1707,39216688545572550453213186462837874828),(1714,83571004678233),(1715,106114617516192),(1717,131955691233424),(1727,1049465171511795922),(1730,96768768655499),(1737,1085491218744606873),(1738,132504104632497),(1739,1085491219280551951),(1740,1925234),(1742,1121528814071316649),(1743,100617059221639),(1745,123154966519841),(1746,106115422748817),(1747,106114953126033),(1748,1013428127618662560),(1749,7969808679346547925128),(1750,106115020071065),(1751,4280058992004220321821),(1752,1121523863517569184),(1753,13208386729564038815782),(1754,128106460790951),(1755,8043483056850581823569),(1757,8744810635517526139046),(1758,792729752825946256),(1762,1085496164869308521),(1763,103916131229846),(1766,74962293209700666021634215),(1768,12282093703),(1773,16242204843),(1775,106113677393936),(1776,106113677533265),(1779,123705326968925),(1780,136905574195431),(1781,1121523862846480534),(1782,106114147680413),(1783,1053967119656853683),(1786,9150639029324163661929),(1789,132504104591421),(1790,118209782366361),(1791,1013431426757615773),(1794,842273747646120104),(1795,106115422871725),(1796,134706416476340),(1799,7121294495598079500455),(1800,604178819176496170611382616210),(1801,1116992770998689846),(1803,113643749955257346237980728),(1805,1990762),(1807,16712007769),(1808,842273747176317063),(1811,10403111055),(1812,10469744731),(1813,16711819465),(1814,9187491977930661314694),(1818,118209782145048),(1820,131951059410991),(1822,127005875388591),(1827,1040437628540108969),(1828,933994),(1830,7626485627525553365355790273511464),(1831,123708011577497),(1832,11437499272096421175318),(1833,100617462005907),(1835,8486484121854260568154),(1836,1008926170479853643),(1838,96768767647783),(1839,8633913996085943459883),(1844,85768014356507),(1848,11437247068317056942099),(1849,1819518574713471015),(1850,118207768879242),(1851,4543799557155107736773363735101585),(1853,96722699510146236577939504),(1855,869298093920878737),(1856,106114483200145),(1859,222657614946376),(1862,98967926202513),(1863,224306882388040),(1866,837770148085809267),(1867,4464639043075850993704),(1868,15053088161831360036940),(1869,1044962122311319761),(1870,10847144907794660253719),(1871,1842038771873669164),(1874,6125540256393235927987932551790632),(1875,1914089222441812010),(1877,136905574064281),(1879,75264524655624065786445995),(1880,1085497267669303441),(1882,123705595469969),(1883,75264524651099022461124785),(1885,1396207697397170198),(1888,869291496381325465),(1889,106114617417881),(1891,1013428677642551441),(1892,1085473625216540847),(1894,1121528813467541680),(1895,1121528813467697312),(1896,66498926925102680015872140),(1897,123709823328401),(1899,14314948153214964662301),(1900,13872496542763753201720),(1903,891425031574052344718489354278),(1904,9187564045425673085073),(1906,11437526291494759424041),(1908,2176963526717933445159),(1909,1711431636585504828),(1911,9187564039926302974112),(1912,1121520016233332893),(1913,11142099159290017587238),(1915,29319882544347378251866159),(1917,11585037196439035723823),(1923,136904701452441),(1924,7261399777570449922909246547361830),(1927,9187564039927443488925),(1929,130304208887976),(1931,1360122824748253201),(1933,103916399558813),(1934,127558852329543),(1936,13208332681419566800943),(1937,1121528813870096557),(1947,105560699969583),(1951,1089998115900416169),(1953,12282150951),(1957,3579087224651779645480),(1958,66498483964537087903039633),(1959,66196547657538609962229900),(1960,6678442016945168629896),(1962,7969808679346547925142),(1964,132504104689824),(1967,100615582834826),(1969,113643491624268673533354039),(1971,7969952794534623781014),(1973,111829881506892948957519927),(1974,1121529914053157045),(1975,1824007880823758854),(1976,136905507012789),(1978,132506721984685),(1979,108203104088588605979025455),(1982,7626800101776549144912080545464376),(1983,15975961310911032246286),(1984,869298093987930257),(1990,132504104411281),(1997,85772108308513),(2004,106113073422369),(2006,1089975026156232870),(2016,1925178),(2019,83571004612695),(2023,1103514962096447634),(2025,106113610784913),(2026,106113610784784),(2028,1085496168560468137),(2030,16106922065),(2032,846779545691775003),(2033,106114147655833),(2035,1040455771018895529),(2042,1914121654074990606),(2043,132504104444057),(2044,106114214731921),(2045,74961702814824861019668632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1240d481d9144d 0x383c4cf404981ce 0x2fe00e80650092 0xae44086cb0055) (w 0x24ea073c0bf10ea 0x293c5b041a99e46 0x2ac75b8bc51eda 0xab40db801d0616)) (q (w 0x24a0eac049054e 0x220c43e83ab134e 0x6422b81a5167a 0x16f40dc842d012e) (w 0x3dd403882650c86 0xad450b823b048e 0x1d8c1cc899f0362 0x7401588750542))) (q (q (w 0x281c43a40198092 0x1b0210bc30b0056 0x2784365898b1a9a 0xe8431186a50d56) (w 0x182410b84ad0a1a 0x69403d80970c86 0x1a7407284cd022e 0x30bc178830b0bbe)) (q (w 0xd343b183791d92 0x21d41508399133e 0x220400e80e70056 0x6da04bc0190092) (w 0x25c5b983731236 0xac43a899f1ba2 0x28204bc0190092 0x1b9c0268bbd0896)))) (q (q (q (w 0x1aac4f08414842f 0x24fc0d282170452 0xc2c34e84cd022e 0x1b2c764837305e2) (w 0x9a44eb81d7036e 0x267c00c809704d6 0x21d4150839902ea 0x7402480e70056)) (q (w 0xb3c52240199102 0x6dc12386430afe 0x267c00c8ec905ba 0x1241508399017e) (w 0x111c31d402b803a 0x41404bca89158e 0x1c015830b1c5a 0x3b343b1891b00fe))) (q (q (w 0x26d402482a10aae 0xae00e8dd10032 0x6da05fc1a116e1 0x25941cc823f082e) (w 0x39e024801d072a 0x2ac75b8b7f03a9 0x1241508019003a 0x133427a83a68157)) (q (w 0x39418286b30ac2 0xa9c0db801d00be 0x12400c80e7055a 0x2a7418740ab8156) (w 0xa8443a8cc50156 0x7402f80bf04de 0x2ae024801901ce 0x8ec024802b18b5))))) (q (q (q (q (w 0xb5a082c0ab0726 0x45e00e8049195a 0x66408b894706f1 0x39c055839305d2) (w 0x23a0eac0490032 0xe6c16c81d50afe 0x45c1bc81051416 0x741c982e90332)) (q (w 0x12400c80e70156 0xba408b83791e46 0x6407381990092 0x23e00e80ab0726) (w 0x124350857f0c89 0x74055801901ce 0x1c6328228822f 0x9a434e812f0afe))) (q (q (w 0x14640db802b05e2 0x12408b85e117ee 0x2ac1c9801901ce 0x23c1858309004e) (w 0x4145584019803a 0x23c0d480190362 0x7402480ab0726 0x763c584268033)) (q (w 0x5ca013c1871151 0xae0a8814d0096 0x1da2024c24502d9 0x31c2025c1df03e2) (w 0x1a82047cc6303f2 0x7c418740ab8b5e 0x416028815081cf 0x1fe002800700fd)))) (q (q (q (w 0x220208bc15b0b69 0x5bc377412f8d96 0x241461c414d82ea 0x61e4d588e311ce) (w 0x224a0eac7671115 0x385c44541df9536 0x39a446742179106 0x97e5158216848b)) (q (w 0x109a140c31d1671 0x20aa15ac5f30faa 0x21ec146c887051a 0xb5e07b8814859f) (w 0x22021bcc9130df9 0x3dc0644117822e 0xd541b288608193 0xae015816c874f))) (q (q (w 0x216a1d4c3ab0961 0x7a1d6c53d1b5a 0x7e05180a1031e 0xf3651784f30b01) (w 0x105e18186f1096d 0x111e24f88ff1845 0x22ba22bc49f1985 0xa744ed44e1886e)) (q (w 0xade11082b6853b 0x15cc2bb84331d1d 0x11411682108a1b 0x222a116c33b0672) (w 0x1baa28cc845065a 0x157e43f887d08ce 0x15ac5ff8e991221 0x1d8451483870a76)))))) (q (q (q (q (q (w 0x120c33b8675131e 0x25644428a0f152a 0x222c0ea888710f6 0x2964441878913fe) (w 0x293c43e84cd13f2 0xb5c09480e51ebe 0x22044ac8033102a 0x1bbc068813d000e)) (q (w 0x9a22bfc1751ace 0x1ab4691857f068a 0x1fca2d7ce8d069a 0xe0c32188871fba) (w 0x5d46b3887b0afe 0x1ec00488851102 0x5a4531809100fa 0xecc00480d102da))) (q (q (w 0x22040d8807d00f6 0x1ab40ba8d670dde 0x3443cb816c8123 0xcc0528d23027a) (w 0x1bbc2d780911d1a 0x2460ba8e8d1ace 0x142468584a70251 0x14a451a88511116)) (q (w 0xcc4448ed30dba 0x3ad442e83650d52 0x5d40488d6710f6 0x133419687ea8123) (w 0x34a42ec85871116 0x153c06c816c8767 0x4f435488890766 0x5d473f887b0e82)))) (q (q (q (w 0xe5c58840d9908a 0x2c441b68f9a8aff 0x27d454545af9102 0x271c64689eb159e) (w 0x3a3444186a91112 0x7440fa81cf06e2 0x155c4ac836f1e36 0x1d1418080e5046a)) (q (w 0x73443b831b0f6e 0x21ec78d86ad0372 0x736422855712b2 0x21f411a84db14b1) (w 0x3a340e68ce2839f 0x16bc2ab874106de 0x3bc422781f2839b 0xcb4266830683e7))) (q (q (w 0x153c44584530b06 0x2c441d981f315aa 0x1aa473f888910f6 0x7d60e6884502ea) (w 0x272c00480d90afd 0x7340ba81f50efe 0xd2c175816881b3 0x7d60a0821d00c6)) (q (w 0x1fd456a84cd08a1 0x27d444583b3065a 0x2c4435481f31112 0xa8c14f895910f6) (w 0x366422817501b2 0x73406c8e7f0e81 0x31d41cb40d982ea 0x222a0e6c29f1ace))))) (q (q (q (q (w 0x2224183c52910a2 0x153e29a87c08767 0x221c75886090f85 0x22141b285350f82) (w 0x21ec4ac86ad10fe 0x1bbc42e86af039a 0x2422bfc175039a 0x21fa048c0d90366)) (q (w 0x2564442854f0a1e 0x73443d8365110e 0x1bbc2bf82a30d5a 0x5d406c81cd10ba) (w 0x28a42b688808a9f 0xe141c085090fe6 0x47c07282ff03aa 0xbc4c787451b56))) (q (q (w 0x21dc00487fb0f6e 0x5d415c82cd05a6 0x15fe06d887b12b2 0x1a42d7c0d10bb9) (w 0x3c6c74681b71a46 0x21f44d786ea8b77 0x56c09e8e7713a2 0x176606d86af1d6a)) (q (w 0x4841a488ff02d9 0xbc4e78d2b04d2 0x25642ec800900fa 0x7d406d86ad039a) (w 0xbcc33584c68243 0x48415188870afe 0x56c2dd80db03ea 0x1ab444286af1d6a)))) (q (q (q (w 0x3c6c0ba80d9039a 0x2112048c0910a9e 0x114c2284121839e 0x2bc46d48a311a52) (w 0x73e1c78a3e839b 0x221c143898f1529 0x21ec628885d0a52 0x174c22386a083eb)) (q (w 0x14243a0883084d3 0x6443d836512b2 0x9a44438c5110ba 0x2a544c78b46888f) (w 0x6443d836512b2 0x3f45e8445190ba 0x14a422384508a9f 0xd94428444798a2))) (q (q (w 0x2174228c01910f6 0xb44697457f9116 0x22422ddc7631c7a 0x21d454a897518ee) (w 0x7d442e887f0b76 0x111c2bf88891c36 0x642948a3518a2 0x20343d1886883eb)) (q (w 0x39a424187fb048a 0x73c354887906be 0x217451a887f0a52 0x73e70d864918a2) (w 0x120c4068c411121 0x73c44385550d92 0x314442e85290d4a 0x1bac32586c2848b))))))) (q (q (q (q (q (q (w 0x287444286c910fe 0x14a444284c70ff6 0x1b241228889146a 0x25cc50c4447910e) (w 0x15fe1af8e69103e 0x3f0213cc2c304f1 0x22243fd87a30e32 0x28d443f8483101a)) (q (w 0x221c36486c50de6 0x314442e82450bb3 0x9a41d94447888e 0x3d621d9c447048a) (w 0x7541918845033e 0x20122eec88b10ee 0x24ac53845df88ce 0x21ec1ca857d0d5a))) (q (q (w 0x17741d9834d06ca 0x28fc4fa827910f2 0x222422382691116 0x21fc0fa8877048a) (w 0x7d6628885d146a 0xa8443a8cc51169 0x15ec49343b384de 0x26cc1cb444783ea)) (q (w 0xac41d943979116 0x220c2948447072e 0x21142ef887d03ea 0x22244458a3f13ea) (w 0xe5e51a887f10ee 0x217443d87411b5d 0xe5c12f88868767 0x14a442283230766)))) (q (q (q (w 0x28fc44581f518a2 0x97e43b888913ea 0xd341b28aa510f5 0x14a412f888910a2) (w 0x11444458c5110ba 0x314442e85291116 0x19ac3b2425f9112 0x21ec1b289590a52)) (q (w 0x21f21cbcc5110ba 0x21fc26684f51046 0x22240fa8883146a 0xe5c34e83b384be) (w 0xe5e00c895904be 0x28a4223c6ad1109 0x221c3648483101a 0x31442ec885c88a3))) (q (q (w 0x25a47f0899c8af7 0x19ac0ff8aab10fa 0x15544e384c70bea 0x11441a6857b110a) (w 0x28744fb871910f2 0x1fec3d3880d0de6 0x1b2456284830d8a 0x28d443f8529110e)) (q (w 0x220c4448c5110ba 0x157a228c25f03ea 0x222451a8529124e 0xece35683b303ea) (w 0x21e41af8e691201 0x217451a887f0766 0xe5c43b888918a2 0x15fc7ac88788767))))) (q (q (q (q (w 0x17c543887d08ce 0x28d443f85290766 0x22240fa8c5110ba 0x11441cb887704be) (w 0x15fc7e086ea8767 0x14a4543887d08ce 0x7d44448a3510fe 0x25641cb887704be)) (q (w 0x7d6628885d0766 0x9140fa41cf839e 0x207c4d084b6848b 0xfac213425f88ce) (w 0xece2848bc4872f 0x21d2228c209119d 0xab44ff44c798e2 0x15ee02a841a8abf))) (q (q (w 0x21fc4448cdd1301 0x222c66e87168afb 0x3f1c445457f910e 0x17760cf8d928bb3) (w 0x177e1d881c70b51 0x33f22f0c6a70135 0x36dc40c4603800a 0x3bcc3714605882a)) (q (w 0x18ee1898319189e 0x17ca322c0ed1ce1 0x16921ffc3ff080a 0x29920f3c1ef03ce) (w 0x2ba2202cd3b0822 0x13122d2c175171e 0x2bda325c47509e2 0xbdc3af465d9fb2)))) (q (q (q (w 0x120c43888b10ec2 0x212a17bc3550412 0x163445546618d96 0x344444e4671915a) (w 0x1bc626a88188d67 0x10aa37ec2091271 0x1b7451a47178f16 0x1141d7876e8e63)) (q (w 0xf04235846518ce 0x1634621842b07fe 0x258c1f58397104a 0x1be43d387ff0fa6) (w 0x1d3e2828bc68783 0x5ba3b2c52f0df5 0x1c03180e105de 0x10e40c2881881c3))) (q (q (w 0x1da64fa8216830b 0x220c43f899d1109 0x9fc02d88828eff 0x238a3c4c8871116) (w 0x12ca3c9c8a9111e 0xcbc2c347978f36 0x1d0427b8b2902ea 0x1d0407e832f8dde)) (q (w 0x1b7452147c18032 0x16d431486cc8f87 0x252442c47d5835a 0x124435d480584fe) (w 0x2b7c3bc86750fea 0x120c4068761070e 0x120c3ee862f0b92 0xe1c31386bc8923)))))) (q (q (q (q (q (w 0x20c607c8d9e8d77 0x221a41bc95510d9 0x1d41cb47e58fca 0x197c5ac48398876) (w 0x2d8c56e83a3079e 0x2ef45718ac10746 0x161a32fc5d3080a 0x11f454f484b89ea)) (q (w 0xeec014830e88fb 0x12da430cddb167e 0x1c244c181590216 0x268c28e87a90f4a) (w 0x3c74214410b88ce 0x342c252869882b3 0x34f44cf44b78b06 0x1e963658a3a8e13))) (q (q (w 0x193433cc7f90cf1 0x32fc2fa881b17fe 0x1bcc43287d30c16 0x1ea61aa8a0f0d8a) (w 0x18ba33ccbff0cf1 0x206c3d4864d0fee 0x1f4c4ee8cbf0bea 0x125436286f310ca)) (q (w 0x1b342018355141e 0xf2457f47a98c16 0x18bc18c84030f52 0x21944ee875f0fe6) (w 0x283c24a86c50ed6 0xf2630586cd06aa 0x21d20e6c1970399 0x118441247a984ca)))) (q (q (q (w 0x7dc1cc44618a66 0x160c52a8a328fef 0x224628489ba8ff3 0x22966c98a3506cd) (w 0x3b3c2a38eef1469 0xbb403282dc8a8f 0x2ac434e81e1018e 0x17bc2c240c7978a)) (q (w 0xf2c34687ca83c3 0x9744f545ef83de 0x1f2e19183008d1b 0x2612463c43714ad) (w 0x6c43c648cb89b6 0x23362e98eae8f1b 0x237e0eb81d90019 0x21ea245c19f0915))) (q (q (w 0x1adc32948e58032 0x24162c58c0e91ef 0x2142353c6a71111 0x19b4507490986be) (w 0x246e4d28cf6922b 0x23f604d88fd1469 0x1b0a490c355168d 0x103c22446c38b1a)) (q (w 0x240428b89988893 0x24ae33682c310a2 0x1bcc6558e5d0671 0x147a49dc2c30e96) (w 0x1b32212c4250ada 0xb0c40d49478c12 0x222c42c88809293 0x215c075889e90b3))))) (q (q (q (q (w 0x1b46368857690af 0x25641c786491851 0x1b2c470805f0a12 0x238402f85090b06) (w 0x3ac43e49558d96 0x4cc1af8a870e86 0x3b3c787886d1a32 0x102442a88e90386)) (q (w 0x151c2cd895511ae 0xe3c02f86490586 0x256400c889d049a 0x1d0e47886cb11c2) (w 0x221410486cb1151 0x21b64b281b68d97 0xe640378d9512b1 0x25564ac8d1312b2))) (q (q (w 0x1d1a4b9cd1312b1 0x25944ac4981955e 0x2cec4b981b692cb 0x30a44ac497392b2) (w 0x25964b28972930b 0x227a4b9c269124d 0x26264ac80190d92 0x177c1d880170f8d)) (q (w 0x82c4178073005a 0xc5418f82c5017e 0x3ac4c083010606 0x5e0e1820912b2) (w 0x162403a842d1191 0x3e341378985105e 0x5c42483990a12 0x270c1c7864912b2)))) (q (q (q (w 0x25ca00bc2091156 0x21f427a8b9d12ce 0x166c2048671002e 0x1b24457838f0c92) (w 0x644aa8e5f1386 0x2214104824d12b2 0x1b2c4b287b0802f 0x67c4224017802e)) (q (w 0x1ce02f8a3e805b 0x5e097801700de 0x2fe49c89031eed 0x131218ac6c71141) (w 0x6418a45df8cc6 0x3dc42cd431592b2 0x198e00c85d30812 0x1cc365c39912b1))) (q (q (w 0x1b1c47747b1825e 0x1b1e4ac891d1fb2 0xda4363805f10d9 0x21e2363c95906d6) (w 0x199c43547c79956 0x23a4455839506e6 0x1cc15382ad036e 0x166c20480170f62)) (q (w 0x64097838f0c92 0x344c464c24d12b2 0xab40db854713de 0x166c2048073054e) (w 0x64097838f0c92 0x240e4ac87b1049a 0xdcc449866710bd 0x151c4f7839506d2)))))))) (q (q (q (q (q (q (q (w 0x240c0e1889d1b2a 0x102400b87b100e6 0x4bc1c786490b36 0x199e12689590032) (w 0x2274359854714b9 0x1ace1c789590032 0x6dc3a18d131159 0x36c44ac474392b2)) (q (w 0xe3c05f85bd036e 0x23243638394817f 0x1d0c05f854711aa 0x9543968a1d0d66) (w 0x19242cd84090cce 0x18941268019071e 0x9bc03982a7055a 0x5c4ac87b1025e))) (q (q (w 0xe4c4ac4017947e 0x21fc73481a680e7 0x9564f18338817f 0x215a1c7c6c911b1) (w 0x199e4ac80190d92 0x22ba00bc01700dd 0x119c20b46b38d92 0x12da20bc0eb0756)) (q (w 0x14ac25a85bd099a 0x3b3c3e2879b1e1e 0x105c18187470e92 0x222435581c30756) (w 0x21f407580170d4a 0x147220bc9590032 0x14a44358a7500c2 0x27043a78ecf18a2)))) (q (q (q (w 0x1aac161841711aa 0x21f400b86a51112 0x268c087810a80c3 0x217c099825f06be) (w 0x3b3c1d585291e1e 0x1aac03088971136 0x21f400b86a51112 0x1ab443c89590032)) (q (w 0x174c5bf4061802e 0x184087c0170217 0x259c3ec858280c3 0x1aac087806109ea) (w 0x13d449a4061802e 0x24d44ac410f92b2 0xcec099886e84bf 0xe5437981f3069a))) (q (q (w 0x256460c879d166a 0x264a20bc9890586 0x105c0d983990d06 0xe3c12f84cd09fe) (w 0x1acc087887d0cce 0x1aac352888900c2 0x5c12689590d5a 0x17c0374061908a)) (q (w 0x3ac2030ca3f00c2 0x782087c9590562 0x78212fc2b108a6 0xd9a1c7c6350c6e) (w 0x1844ac8367833e 0x247455244178cb6 0x2a844ad44b592b2 0x117c233887d09ee))))) (q (q (q (q (w 0x28643ad87a70a3a 0xbbc43986a51112 0xc545528dad069a 0x12fc25a89c3021e) (w 0x196c0cf88a51446 0x256420b8529002e 0x256425f81b700c2 0x3dac43e42ef8cb6)) (q (w 0x162c2d587ef0982 0x8ec50c86070eae 0x22241f28073069a 0x126443980750f1e) (w 0x10b45228c510d4a 0x190c31f8b6715ea 0x105c29482ef054e 0xc540cf88a51446))) (q (q (w 0x270c00b810f14de 0x196c4ac84bf096a 0x17ec5db407380c2 0x93400c838f1376) (w 0x18645348959033e 0x5c030865b00e6 0x122c31c839880e7 0x393a11dc959033e)) (q (w 0x6c4ad42a7855a 0x25640cf81230252 0x29a41d1810f094e 0x364c153823b06ce) (w 0x17a45968959033e 0x1cc00b819f1b26 0x2564030865b054e 0x4bc4ac8061136a)))) (q (q (q (w 0x13d460c887c802f 0xfbc2fc401b899a 0xa840374061841a 0x1b2c4ac801710ea) (w 0x5c02f812e802f 0x296400bca3f00de 0x23d457788dc80bf 0x1ad441d406f802e)) (q (w 0x1ffc3e985f3104a 0x246a039c01707d6 0x1c9c1d7876d1816 0xfac506820f0e52) (w 0x43e00b87b70e5e 0x14a4473842d0799 0x1046218a7300de 0x1194468810f008a))) (q (q (w 0x1844039846b08ce 0x17cc47c86090c1e 0x28343d387d30d86 0x23741f586f90ffe) (w 0x1ab447a86af0b1a 0xcd447786a91112 0x2c5a097c017049a 0x1bc4ec842d0876)) (q (w 0x1be00b88f511ba 0x22fa106c6031111 0xbca107c8bd122a 0x14243e1423b8942) (w 0x2ca40ba850e854f 0x5840db42ad8e82 0xa1c70d41618f0e 0x221c6f38483101a)))))) (q (q (q (q (q (w 0x2ca43a0885d10f6 0x2442143c0170dde 0xbbe21a8633070a 0xbba18ac2451da5) (w 0x5c24187dd0b92 0xcac599868885df 0xe3e00b8387064e 0xc521f7c77917fe)) (q (w 0x2ca40ba84179b26 0xa1e37782870e82 0x3a3206cc0d90a79 0x10d671e876305a2) (w 0x122e4568a1b115d 0x21e2250c07b10e9 0x10a2253c87b0ebe 0x5c38a44b5934a))) (q (q (w 0x12fe00b8916896f 0x20aa287c0170df1 0x257443a41838306 0x12d600b84b48a3b) (w 0x20ea295cdf511e1 0x16ae00b84670cda 0x7ac16183130459 0x17a603d8a7a845b)) (q (w 0x21dc1618b370ea9 0x5c00c8d1310f2 0xa9c21b88808bf7 0xc7c0f78845097e) (w 0x94c1008cab035e 0x4b4372835f0672 0x221c42e85fb09d2 0x1bcc634807700f2)))) (q (q (q (w 0xb0c3db86c50e8a 0x21dc16f8d1310f2 0x231a129c0170032 0x221c0d0888102ea) (w 0xac4129819510ba 0x94e662888904de 0xb7218fcd651115 0xb4444442dd8c92)) (q (w 0x17ee33e888885a3 0x2222301c6691111 0x192434045958b2a 0x18e632486828c1f) (w 0x22222cdc6490b35 0x1964444465b8cca 0xe3600b838c8cb3 0xb6a1c3c017070d))) (q (q (w 0x192424342db8c92 0x15de00b8576890f 0x1a4a2b9c0170ae5 0x5c34a4665802e) (w 0x19a600b868e8ccf 0x222233ec0170d21 0x1924242447588ea 0x18c600b8630890b)) (q (w 0x1b02316c0170c59 0x5c3174681802e 0x1a0e00b86bc8c5f 0x15c22bac0170ae9) (w 0x5c35f4571802e 0x1a4632486b08d1f 0x222233dc67b1111 0x5c1c442d985b2))))) (q (q (q (q (w 0x18ce00b86328713 0x10522ccc6490b31 0x5c3f84415802e 0x1a563248b568d27) (w 0x2222352cae31111 0x5c24146a9961a 0x1ac600b87f48907 0x1eda359c0170d89)) (q (w 0x5c3fd46bd802e 0x1b0600b87fe8d7f 0x1c62362c0171049 0x5c40846c7802e) (w 0x1b2e3248ba08d93 0x208a37cc649173d 0x5c6294715802e 0x1c9e3248c9a8e33))) (q (q (w 0x2f723a1c0171031 0x192461347478c92 0x1d3e00b8aee8e93 0x2b3a3abc0171041) (w 0x5c41d475b8c92 0x6ae00b81aa8f1f 0x376a2dac0170b69 0x5c3aa479d8c92)) (q (w 0x1ec600b8a788eab 0x21c23dbc01710d1 0x5c39547c3802e 0x1f663248be48e57) (w 0x158a3f8c0171161 0x5c45a4563802e 0x1fee00b8b248feb 0x27f23ffc017119d)))) (q (q (q (w 0x5c7be4811802e 0x208600b89009033 0x12721cdc6490735 0x19247d6449d802e) (w 0x209600b890c9047 0x24422b2c6490ac9 0x5c620483b802e 0x5ee00b817a90af)) (q (w 0xa3a42fc6491e7d 0x5c48c428f8c92 0x20e00b808290d3 0x125a06fc64901bd) (w 0x26c44444978c92 0xcc600b83308137 0x2e1a38dc0170e35 0x5c3da486b8c92))) (q (q (w 0x1bae00b86ea8f6b 0x14b2437c649120d 0x5c4b4452d802e 0x21ce00b897a90e3) (w 0x862240c6490901 0x192470442198c92 0x202e00b880a9127 0x2832458cf711111)) (q (w 0x5c4ec48b5802e 0x20263248808918f 0x1df2464c0171805 0x5c49e477d802e) (w 0x23467b68888919f 0x33a46ac6491859 0x192411c40cf8c92 0x176e2ed88888473))))))) (q (q (q (q (q (q (w 0x2c1a473c0171519 0x192460648ef802e 0x128e32484a291f3 0x266a480c0171331) (w 0x1f3c4444903802e 0xfe600b83f88f9f 0x2222302c0170c09 0x5c4e645e18bc2)) (q (w 0x48600b8120920f 0x201a0a7c017029d 0x5c5a94807802e 0x85e00b8216921b) (w 0x1432488c017146d 0x19240fa450d802e 0x45e00b811683eb 0x11422bec6490af9))) (q (q (w 0x5c2734451802e 0xf0600b83c089cf 0xf223eac0170fa9 0x5c40243c9802e) (w 0x1da600b8768900b 0x31a35dc0170d75 0x192c44440c78c92 0x124600b84908c97)) (q (w 0x287a48bc6491f9d 0x197c44449198c92 0xbde00b82f68cbf 0x19e20c2c0170309) (w 0x19244304679802e 0x118600b846090c3 0x1bc22ddc5bb1111 0x5c48d46f1802e)))) (q (q (q (w 0x1a2600b86889237 0x222248ec0171241 0x5c49548fd91fa 0x8ee324823a802f) (w 0x22220b0c1611111 0xa1c444492197d6 0x10d621a8888850f 0x25c2129c64904a5)) (q (w 0x1cc47694649905a 0x49628581248e63 0x2722285c7931171 0x13f42ef4793831e) (w 0x177e4c88dfd01fa 0x6a615081a9133d 0x121a416c3eb1531 0x120c40648899656))) (q (q (w 0x24d6335868f1257 0x9ce29a82730a1d 0x19f249ecdc50cf9 0xc6c48349558cda) (w 0x256e266869e92b3 0x14d41af87b70679 0xb0c34941338266 0x1ede463889c867b)) (q (w 0x3a9a430c1d910c1 0x17d24b2c6c10b1a 0x1b043e988c71cae 0x27aa4b3c1ff0c12) (w 0x641508d8518de 0x193434149698006 0x25a445d881b06aa 0x1f4c2fa858d0ce2))))) (q (q (q (q (w 0x188424186c1101a 0x259c3578229044a 0x8f42ff81ff0c12 0x259e2408a9e8c9b) (w 0x188c29383a10909 0x1c11e85ff14c6 0x17fc442448580ae 0x2fe2326c64d12e3)) (q (w 0x12f478986370ac2 0x257442f826b061e 0x14c2cd81d91262 0x12f62ff823d044a) (w 0x15860ec87db10c1 0x233206bc0d702e1 0x2282430ccbd04ba 0x1ff2498c8b31292))) (q (q (w 0x257633e89498906 0xd54241880d0d05 0x16ca4bdc37d03be 0x25ec4ae468d8d1a) (w 0x230a498c9310cda 0xb0c3ef83391bf6 0x25ee6fd868292bb 0x20344ae8e13112a)) (q (w 0x1af424186f30fde 0x20344bd495d8d66 0x22cc45184830cda 0x1a342de893112ba) (w 0x149c25e845f10c2 0x1a445318621090a 0x166c30081ff0c12 0x8f411280570c9a)))) (q (q (q (w 0x231c45344858bfe 0x36ec31b85b2897b 0x1a4600f8cc48c03 0x1a02498c4f70b01) (w 0x203443d891f0e66 0x3842399c9e10906 0x24c630787331262 0x133441d806f1081)) (q (w 0x12244128e590b02 0x36c00f869102ea 0x1abc498816f02e2 0x1f4c2fb850f12be) (w 0x3c4c1c988750d82 0xeec2de85d70c6e 0x10240258c970b66 0x19342cd81ff0c12))) (q (q (w 0x15c003800312e2 0xd1c1a28053009a 0x10441d08a63043a 0x17fc24286210c46) (w 0x6e43f8401f847a 0x9bc31b8d270097 0x7fc0d188750142 0x6410e8053009a)) (q (w 0x10442c0893f171e 0x166c00f8a7d14c6 0xe8400186210c9a 0x17fc11e84850c46) (w 0xecc08d823a80df 0xd142c08b8f00de 0x10441d08a63068e 0x7c53e8f130c46)))))) (q (q (q (q (q (w 0x1214310864d0b36 0x1cca037c23d0bfe 0x46e00c86af0c12 0x2d0c0638a4f1bd5) (w 0x31e53e85d3184a 0x3c4c063806f0235 0x188c1ce801f14fa 0x121410e823d0c42)) (q (w 0x17fc2cd864d0006 0x284662825a80df 0x1fc4359826f0e6a 0xec18488750372) (w 0x3c4c037817101b6 0xe74208801f14fa 0x87453186230c42 0x14c2428345068e))) (q (q (w 0x7fc0018057009a 0x19342ff859b047a 0x68c5c78e58803f 0x199a026c0a1104a) (w 0x98444583bb038a 0x2842d2804c80df 0xbcc05d80b500de 0xd1c357803b0912)) (q (w 0xd241a280d71a42 0x39644fa8660809b 0x8ec2c0406f93c2 0x17dc02680d300de) (w 0x1b044af890f0fa6 0x7fc304850f0d7a 0x10441ce86af12e2 0x158443083a10c1e)))) (q (q (q (w 0x2406b85bd068e 0x175c78986371a42 0x19342cd82270d1a 0x298c31184190c42) (w 0x7c1148349068a 0x2372026c23d0bfe 0xe4c026406f918e 0x166c113868d0c6e)) (q (w 0x8a41a286210c9a 0x7e11e85ff003e 0x20da026c4bd1159 0x13a43ff40a1903e) (w 0x2c04168845c8177 0x8a43d985bb1e26 0x17fc3108933044a 0x9bc42140c7847a))) (q (q (w 0x25a445b875f01af 0x132443e411b914e 0xc043bb84cd01ca 0x6e46da87bb0cce) (w 0x1a3430085910b7a 0x17d42c5811b0b3a 0x1d843fe874b0fa6 0x225c24186b30d82)) (q (w 0x8a40ff860911ae 0x188c1fe8621044a 0x24cc35385ff047a 0x180a08dc01f018e) (w 0xc0415c80e519d2 0x19ac26687b705fa 0x1acc33e86670e96 0x36d42d680070d4e))))) (q (q (q (q (w 0x16f431b8d850372 0x188411281ff0c12 0x188c1d089330452 0x7c06385ff047a) (w 0x39ea0e2c7fd0236 0xa84026c04d118e 0x1d840e289eb04de 0x89435381ff0c12)) (q (w 0x8f42ff86211266 0x716241811b003e 0x1acc3b580d70099 0x182408d81c512d2) (w 0x1884112822903fe 0x24cc353823d0bfe 0x231c45e404d803e 0x22b454c80a081af))) (q (q (w 0xdcc301845f118e 0x3c4c2d68ec905e2 0x36144f5878d18de 0x188411281ff0c12) (w 0x8f42ff82290006 0x7c499850f0f4e 0xc7406b899f0542 0x8940ff86090f6e)) (q (w 0x24cc2ff823d0c42 0x28600f804d018e 0x267c760834d0175 0x213c4b482a10abe) (w 0x225c18e8323116e 0x13406380a1114e 0x89411486a703fe 0x188c20886211266)))) (q (q (q (w 0x1362ff823d003e 0x1824026806f11e9 0x7c35385ff03fe 0x1be2cb87ce809b) (w 0x120c3b040a191a2 0xa744688f128177 0x1343118411044a 0x7c499823d0c42)) (q (w 0x18dc34d40c78bfe 0xc06381e31b76 0x3c4c05085fb0452 0x10444998225053a) (w 0x8f4310804d0c46 0x7e2ff801f0d4e 0x13645687571155 0x221c44089250c61))) (q (q (w 0x22144e2873c8143 0x5440b740c79106 0x16fc6d940d798da 0x18c432a862e8237) (w 0x78e0fc878c838b 0x8e2113c79b0a1d 0x2252114c8950586 0x8ee45d88bd1eee)) (q (w 0x242211ec2c3100d 0x142411a42618a7e 0xff648a889e8767 0x27a208c2271831) (w 0x2ec1c34419823a 0x121611f837688bb 0x26a25ec355120d 0x1f14360455f8a92))))))))) (q (q (q (q (q (q (q (q (w 0x165e16189008ac3 0x259a2d2cb650d29 0x2d943eb45ad8df2 0x17de216891a8baf) (w 0x3c222ffc4671201 0x8542bc460184ee 0x3a7417e46038362 0xeb457442ff85fe)) (q (w 0xaa403480a6875b 0x18de0ba83948553 0x250a326c4d50d9d 0x3e6c44040898112) (w 0x118c24a878e8cab 0x199e15184048cc3 0x1af2346c3230fd5 0xc741c446918fde))) (q (q (w 0x83e10788c28e67 0xca65a18329178d 0x24023c6c3a70fa1 0x119c41088710d72) (w 0x24ac51447b38586 0x1f3e30589648f6f 0x367a3e8c4cd0cd1 0x9bc3fa41018202)) (q (w 0x6e11a801a8faf 0x201e45789971145 0x13e027805902d5 0x3a240fc98d0a1d) (w 0xe9c45140e9831e 0x1adc19c43a78f1a 0x20de0c8816a8f1b 0x13e0ba804f0ddd)))) (q (q (q (w 0x211a420c2c30fbd 0x220c43b88790386 0xaa421c6bd0e8a 0x27420782ab1662) (w 0x1440338e81013e 0x1882423c1410286 0x213e015841b06ea 0x213c2dc88431b31)) (q (w 0x1c740af887515e6 0xe646d68a671866 0x50c0a0884708b6 0x13f40c8801900b2) (w 0x166489806709ee 0x7fc39a8e3904ad 0x204662805d0d66 0x13ec6028d6710ea))) (q (q (w 0xdcc1ba81b7106e 0x244c033819102d2 0x1c741558a2c8e3b 0x1e641b98375036e) (w 0x244c033805902d2 0x39452781150232 0xc0818191020e 0x331425a40598032)) (q (w 0x12d63fb812886e7 0xc08181910fed 0x121c04d471d8032 0x40c38e8fe28f33) (w 0x64409480190006 0x16400c80030206 0x1fde0c88a488e3b 0x102e033840b02dd))))) (q (q (q (q (w 0x640018a670205 0x220c71c87f4906f 0x331400c88771087 0xed41f1484790ea) (w 0x160c22d8c6b108e 0x7428743e38322 0x204112805d07ca 0x760fd8875198a)) (q (w 0x17f449683a506e5 0x741fa805d0836 0x116c04088751822 0xe8c43b884303f6) (w 0x21d4662858307c6 0x31ac1ba81910032 0x6440838d6706da 0x40c06e811300b2))) (q (q (w 0x59c63580190006 0x3fe438e883702c6 0xc081883718d6 0x57425a401d8032) (w 0x74533819118d6 0x64001810300b2 0x6400181031fee 0xe842a68798803b)) (q (w 0x274c30c8b0080b3 0x5a2040c9d30c3a 0x31445c7410381b6 0x3b5a0aec3a1073a) (w 0x4b43e186db06ae 0x70411e82c30262 0x3ac3e5412d8376 0x58e58789148263)))) (q (q (q (w 0x241c39584951735 0x220a0b3ca0f0f6e 0xe942d085bd0b72 0x4c4465883b0372) (w 0x1acc3a588450646 0xe2a098c50f0f36 0x4c20ddc87b059e 0x4c6342887d0bb2)) (q (w 0x21fc3848fdd0f49 0x36606c88810d5e 0xa7c0ba892514ad 0x34f41c98395133e) (w 0x21e406c8ec310ba 0x2446d140d99102 0xd5e048817c844b 0x19721b9ce2100c9))) (q (q (w 0x2f521bacd3b0cc6 0x8b61aa8b39045a 0x24721f1c22f1879 0x66c1cc445b899a) (w 0x240439f8410896b 0x24cc356859a8823 0x19766a486428bfb 0x130e2d184c30cad)) (q (w 0x60a331c3231115 0x1c265888741039a 0xf4206ac47701a9 0x21ea23bc5530932) (w 0xb3c473471d8306 0x5e60bc880a8f97 0x202e03c80770db5 0x17142d183c30cd1)))))) (q (q (q (q (q (w 0xfc409876e8b8b 0xf9c3d8851b0a42 0xf9e23384d909a2 0x15da368c4d50da1) (w 0x394c74a44d789ae 0x13dc0c981228aef 0x7ac3a9419381a2 0x1dac379838b0712)) (q (w 0x17363e685cc83d7 0x9961328bad0721 0x2b6a3a9c8fd0b05 0x161a16cc2d9000e) (w 0x723a9c4f70ea6 0x1e64673401d800e 0x1e667878ece8edf 0x20ac43c827d0359))) (q (q (w 0x18f631e8dea8f9b 0x20de45188211129 0x210e43d894f10b9 0x22f4456828111e9) (w 0x24943764281913a 0x1bb644388851c72 0x2204423ca5710b9 0x15862b08db2909f)) (q (w 0x1a4c287864f0f2d 0x3ae19180eb1222 0x146441d8a6d0ebd 0x120c3b0888b0bb2) (w 0xd8c19586e28c9f 0x1d84626872b10e6 0x15f443e47978906 0x1f603e8c608afb)))) (q (q (q (w 0x21e2010c0211b3d 0x9ac13788e5035a 0x22560eb8021126e 0x1d8400c8519094d) (w 0x1d040f988e50906 0x6444a81750e3a 0x367c07c826b04de 0x860eb8021126e)) (q (w 0xcee19c80450675 0x225674680db11d9 0x22094cbc30251 0x5d405189cf00c6) (w 0x2ba469288f3106a 0x1fac23848358ace 0x143c3c5879b03aa 0x20d2238c4d50eca))) (q (q (w 0x20d62b38ae91a92 0x21c2465c0e51635 0x1c5c287456b8ad6 0x255c42247178756) (w 0x13ae1e584ea91bb 0xb942e7c3cb0b9d 0x1eb41c5838d0e6e 0x167c329438b8ec2)) (q (w 0x10145de8ac08b3f 0x174c4378b1c91e7 0x109c20085b490df 0x1006287878b085e) (w 0x18cc31882370715 0xe2e297891e846f 0xa5614a829315d1 0x20d22dac02f024d))))) (q (q (q (q (w 0x36c0db48358546 0x2314136816b0066 0x2ba4031807b02ea 0x27840bd48c58dde) (w 0x32ac086830282f7 0x16f40ac410d8586 0x56628784bf0f16 0x24462a486f918a1)) (q (w 0x157a492ce2910a1 0x1122488c5871222 0x2172495ce2b12e6 0x10740bb427984f2) (w 0x3ea444081750aae 0x7347d488808aaf 0x28c41228a54925b 0x1514122493189e6))) (q (q (w 0x1954498c9310b06 0x36a232ac175125a 0x31442a885490df2 0x14f40bb81750abe) (w 0x2be4441492d8caa 0x1b3c12c83a5126f 0x20ac4438e390bca 0x1acc2de878b0e6a)) (q (w 0xc8c662883b0a1e 0x2e7426684f51116 0x195429e892d0b06 0x5d4422855710ea) (w 0x157a2abc01910ee 0x160a2afcc510df2 0x33ea32ac4f71222 0x13dc2c18587148e)))) (q (q (q (w 0x1be60ba85570caa 0x222c48486af10f1 0x161c37c892b10ba 0x195427b85830a52) (w 0x91237cc1750aae 0x5d42c186f91b26 0x155c3a9855709ee 0x1be60ba893102ea)) (q (w 0x220200ec01d0011 0x5d454047538ae2 0x31ac7c085569223 0x3ec54b49119222) (w 0x5d46348da69257 0x248c72849119222 0x2a040db49238fd6 0x155a254c4a902ea))) (q (q (w 0x984724492d9f1a 0x14fc1af888b0f6e 0x24fc49a8990927f 0x22042ab835f0a7e) (w 0x221c42e88790df2 0x12a46898911125a 0x36b42ab44a982ea 0x244637c84a910b6)) (q (w 0x216c2ab80f70039 0xc200ec6f90952 0x21b2018c4fb01f6 0x5d4572891102ea) (w 0x12a442d89111b2a 0x3ec00e486d8df2 0x7dc635401d8aae 0x12a442d8399072a))))))) (q (q (q (q (q (q (w 0x5d400e81270df2 0x1fdc0db401d8aae 0x12a42ab885b1222 0x162c2d947f78df2) (w 0x3ba46cc86b50ca6 0x21e444180a10ae2 0x95c12c882b088a 0x221c3768cc50fea)) (q (w 0x1f7439a87ef1102 0x120c35986bd0f5a 0x133413781f903e2 0x7400c88770732) (w 0x1be4254885b1526 0x155c3fb8d6710ea 0x3ca00ec86d02ea 0x272050c0010dfe))) (q (q (w 0x1c72052c0a50826 0xedc5d740f3839a 0x7c600e8b110dde 0x5d40f887070b0d) (w 0x2d2a1dbcaa703e3 0x244c035809f0a4a 0x2c4401781750dde 0x12a600e83b715d2)) (q (w 0x5bc06d86af0909 0x1ac05384a90f26 0x1bbc0f881751226 0xedc5888ae9005e) (w 0x3ec0178127003a 0x5d41db8b1115d2 0x5d42b441f1803a 0xedc2c38ae8876f)))) (q (q (q (w 0x2c421dbc01d02ea 0x5d41db84a98b0e 0x5d425443b7803a 0x59401844a9803a) (w 0x2ba2018c58918a2 0x12a407d80310b6a 0xc600e8175076e 0x5d401885870ddd)) (q (w 0x36c4954031803a 0x29c15482af036e 0x244c0358175005e 0xc427b8ae90dde) (w 0x90c3104165803a 0x5946cc83fb0836 0xc5a580df00b2 0x27c05381f1000a))) (q (q (w 0x244c0358175005e 0x13dc00e8ae90dde 0x3cc58840318062 0x7401880598e82) (w 0x13dc62885828063 0x5d438e8ae91652 0x37e01883db003a 0xbc58881cd0e81)) (q (w 0x221a06fc01d01be 0x3cc3a041658ed2 0x13dc09341f1803a 0x37c0ba81f101f6) (w 0x37c07d812683e3 0x7c40ba801d1622 0x21d43c4887a876f 0x47c06d81b70536))))) (q (q (q (q (w 0x2ba43778b1102ea 0x941dc80a5047e 0x3ec06f842d02ea 0x13c46a4891309fa) (w 0x7c45748b11076e 0x2c42012c01d0062 0x47e00e81f116de 0x12fc1edc3851171)) (q (w 0x12a62df890b0d9e 0x13f444584cd085a 0xedc2788d49110e 0xc40f88ae91622) (w 0x351c15a4525803a 0x8c2f585b70b16 0xddc05281b100e2 0x221406d860b090a))) (q (q (w 0x121c0a88d9902d6 0x1bbc06f842d02ea 0x221c20984fd07ae 0xc57484f11a92) (w 0xc447f85251106 0x244c012811f000a 0x740f88b11076e 0x19b4482878e8047)) (q (w 0x149444180230d4e 0x222c012811f08be 0xedc2788d4909fa 0x740188ae91622) (w 0x96499802383e2 0x9444188f91615 0x1401186af0952 0x222c26680fb085a)))) (q (q (q (w 0x13c46a4888709fa 0x7c45748b11076e 0x2b9a011c01d0062 0x22141f5850f0f4e) (w 0x132c22f84871b32 0x21fc25488830772 0x3ec21680050d5e 0x221c27e888b099a)) (q (w 0x8c57484f11a92 0xc4489841302ea 0x7c458883b70dde 0x165c0ef4025803a) (w 0x47c0ee845f10ee 0x220c2de83b90b72 0x1fac33684a90cd2 0x35c35384830ffa))) (q (q (w 0x104c4438023004a 0x13c4489888b1a92 0xedc26688ff09fa 0x7c458886ef15d2) (w 0x5d40018031085a 0xd3448a4003803a 0x1aac0a1888502de 0x2ba4377817500c6)) (q (w 0x11ec09f85268047 0x8c4c8888a804b 0xddc123865d110e 0x5bc06d8747090a) (w 0x18c0a180e91e9e 0x5d435380250012 0x2ba43778b110006 0xed42dc4025803a)))))) (q (q (q (q (q (w 0x304c3fa88830baa 0x29c43a807104de 0x5d46a48835013e 0x1bbc001800900c6) (w 0x745748b11006a 0xe94509403185ea 0x1c413784290c66 0x962052c09f014e)) (q (w 0x1acc39a87f5126e 0x21ec559805c81bf 0x18c79b80df00e2 0x17600e8ae90dde) (w 0x27a419c834d1129 0x17443a85e903fe 0x10dc05283d9079e 0x1e2c3798031110e))) (q (q (w 0x120c28786b30fba 0x21e40ba82c31102 0x1bbc001800900c6 0x745748b11006a) (w 0x3f429183d08063 0x244c2a5803110ee 0x17845888baf0a9a 0xc0048143004a)) (q (w 0x2b82018c01d0dde 0x3dc0688baf1226 0x2c44012854d0062 0x9600e8ae90dde) (w 0x3a40b780db0909 0x1fcc443403180c6 0x10b46a4826f00bb 0xe8c01a809f013a)))) (q (q (q (w 0x1541f98f4f110a 0x2c440ba806307ee 0x37e00e8ae90dde 0x15345d7803506f1) (w 0x5b4174804881f7 0x34423d80c901f6 0xc0ba80df0012 0x7457486ef1622)) (q (w 0x74377802512da 0x5d421040258006 0x7407980250a92 0x7415640c9804a) (w 0xea012c0250192 0xee04f80a303ee 0x326518855f0b05 0x208206fc355002d))) (q (q (w 0x21dc43c80f389d2 0x73414383a70f82 0xcf207dc025003a 0x222a08fc8210702) (w 0x14a422483bf0fda 0x21e4523858308b2 0x279444384f702ea 0x7407d871d1652)) (q (w 0x146a07dc01d10f6 0xfac3c287a302b6 0x2814243413f99ee 0x5461d0840f0826) (w 0x186c06e80e90011 0x5d40a883a308ee 0x3f457486ef0006 0x21420d8c01d1622))))) (q (q (q (q (w 0x11545e2888b02b6 0x6c406284870742 0xd5409f88851b32 0x9443f8879085a) (w 0xf3c00183bd074a 0x4fe25c845f01f6 0xe9401285f710fd 0xe14299838e8363)) (q (w 0x21443b587dd101a 0xbbc35984830fd6 0x22146cc8355110e 0x13f46a4888b0362) (w 0x4fc26284cd09e2 0x21e45748b1101fa 0x7407d802510fe 0x221400b8d98827f))) (q (q (w 0x10b427e888b1236 0x6c600e83a51622 0x21fc43c80df1b31 0xcf206fc877004a) (w 0x174c44384bf070a 0x3946cc86a10b7a 0x6c406f888b085a 0x21fc09f887706aa)) (q (w 0xc1de8879004a 0x121a0f8c0fb079e 0xe840a8c151018a 0x13146cc8bc508aa) (w 0x5d406f888b03e2 0xc1de86ef1622 0x21dc1aa81b1079e 0x21e4012887f027e)))) (q (q (q (w 0x221206fc0fb003a 0x21fc21680df1236 0x144206fc3a5004a 0x21fc6cc888502b6) (w 0x5441aa888708be 0x352437781750996 0x2c4448984f115d2 0x9bc136413f803a)) (q (w 0xc741a6810508ba 0x45443b802b02d6 0x4fc08c80fd01ee 0x21e4377802502ea) (w 0x23fc27e888b01be 0x3ec58889130826 0x11d42604115803a 0x1264582811e827f))) (q (q (w 0x5d426484c101ca 0x35240a8c0dd027e 0x18c588894110ee 0x6c600e8ae90dde) (w 0x12dc137826310e9 0xd34082805708ba 0x120c3b0802b02d6 0xd440e089e283e3)) (q (w 0x12fc1c3887503d2 0x7de01e826f1d1a 0x27403883971c91 0x7c406d811303ee) (w 0x21e45888175110e 0x2ba4377806310fe 0x143c3c584830ec2 0xc7418081b90d26)))))))) (q (q (q (q (q (q (w 0x1d2c43b80e51116 0x36aa0f8c42d0d66 0x392204cce8d0132 0x5ac095852107d6) (w 0x1ec04c809d0226 0x1bbc0318b1102ea 0x124c275409995d2 0x9fc25f87530c26)) (q (w 0x221c0ad87910ab6 0xd5404c88751102 0x1f743d381f10d0a 0x12b4241850f0f5a) (w 0x2504084887f085a 0xc00481b11622 0x1a5422f84c910f2 0x3ec08a84c10ede))) (q (q (w 0x54401280df003a 0x1bbc001800900c6 0x250443b887915d2 0x3ec58880df022a) (w 0x3dc2644099803a 0x2c4406f81150132 0x7443d801d01f6 0x27600e887a8133)) (q (w 0x5aa06fcdfd1329 0x7402c40e181c2 0x2640ba878280b3 0xd5445c40fb80b2) (w 0x456336838b0d06 0x546517839f0b49 0x18c06f856f0149 0xde46d5800905ba)))) (q (q (q (w 0xc0ba839d006a 0x7457486ef0132 0x117c4208876814b 0x2941de8a9f1282) (w 0x544443883f1db2 0x1f7402c80990006 0x27dc287878b0ffa 0x454304866d152a)) (q (w 0x222c4418483101a 0x3ec43c802510fe 0x28bc44340a5803a 0x29426684fb107e) (w 0x26433681150c12 0x222c43f887900b2 0x3ec4418483101a 0x832052c025003a))) (q (q (w 0xf6c69940df81ee 0x1864443890b0d9e 0x1f741fa841b0c12 0x117207dc88b0906) (w 0x3436b81d504de 0x21ec440834d0256 0x22141f58ae70a42 0x5d4266891301f6)) (q (w 0x220c28787a70006 0x7457480631116 0xef41ea812681f7 0x323422f80fb0992) (w 0x21fc04d809902ea 0x16406f8009004a 0x7405282870006 0x1c43fa887481f7))))) (q (q (q (q (w 0x29c04f826f1d1a 0x49e03180db0226 0x21fc22f815b0f69 0x54408c8a9e82a3) (w 0x4ac082809f006a 0x3f443b812702d6 0x220c004806301f6 0x264001817515d2)) (q (w 0x9404d801d050e 0x3ee02c80a501be 0x26c07d84f70b11 0x940ba8059014a) (w 0x11e435040598132 0xc04d81490d2a 0x5d44258b1109fa 0x35fc4ab40a5803a))) (q (q (w 0x1202067c4fd019e 0x3444e88c8d15c2 0x1bbc00180cf01ee 0x7458884fd15d2) (w 0xe8c0628f4c819f 0x3dc06889d1098a 0x5d442580ce81f7 0x33e012809900b2)) (q (w 0x3a424281050145 0x21da08cc0630056 0x5260ba80fd024e 0x29c04f81050061) (w 0x13241de83d5014f 0x2403181190292 0x294067892101be 0x2ba437780250006)))) (q (q (q (w 0x212c58884fd1106 0x16400e81750132 0x29603180a680b3 0x34407b81750245) (w 0x21441aa887a814f 0x29c27e888b019f 0x9400e88790136 0x13ec57040a78a52)) (q (w 0x17cc246846e81bf 0x1e9c50e851f0a42 0x106c304850f152a 0x366444283fb07d6) (w 0x4ac05480070b3a 0x263c08a411990fe 0x45600e8609152a 0x1e2c3d384251101))) (q (q (w 0x45420d83e50a1e 0x222c26583a50232 0x4ac062887910fe 0x3ec0b584f709fa) (w 0x37c1d180a700d6 0x9400e8175095a 0x1644e880f70132 0x64c57440a781a2)) (q (w 0xcbc07b801d014e 0x2b2a053c01d01ee 0xa2410840c58132 0x206c118867304fe) (w 0x1b342ad87b7097e 0x16f42a788770586 0x3f741aa85290d42 0x21444458269110e)))))) (q (q (q (q (q (w 0x21fc43c83551102 0xc0538009007a 0x9404d86cb0a52 0x7443d80c500b2) (w 0x131406e848681bf 0x47c1a680e502e6 0x131207dc1751042 0x37424380a50226)) (q (w 0x27407d812b01d2 0x940ba8bd310ee 0x2403188790132 0x2ba43778003014e) (w 0x16400e80c501be 0x4d400980a08233 0xc7407d894d1ca2 0x12b443b809d0586))) (q (q (w 0x18c01e88790212 0x1bbc00180a70012 0x1acc3a580df15d2 0x74062802510fe) (w 0x13147b38486807b 0x1bbc012817501fa 0x28600e80a7018a 0x28408c803d1115)) (q (w 0x286255813e807b 0x285407dc2a310e9 0x106c304861f0233 0xbc409180a10746) (w 0x8fc44281b707d6 0x28c6cc8033006a 0x4ac082834d013e 0x5d40b5804f0056)))) (q (q (q (w 0x9443f88790132 0xc053800900c6 0x740628ae90dde 0x292015c03d01be) (w 0x9404c81750226 0x2ba400180a70012 0x314377802b01be 0x15ec051403d803a)) (q (w 0x2f840db8485048e 0xf426483b50746 0x18c02c809902ea 0x2ba400180a70012) (w 0xac06e80db01be 0xf600e80c50dde 0x6dc1d182431aad 0x27c0518033006a))) (q (q (w 0x37401e814d020a 0x18c06f802b01b6 0x3143778ae90012 0x94001801d02ea) (w 0x1062015c0a70132 0x5d40a68173020a 0x26a01acae90dde 0x26401a8529019e)) (q (w 0x13f4445802510f2 0xc053800900c6 0xac27b8ae90dde 0x14a45fe4035803a) (w 0xf401886d6807b 0x1bbc0ba8a95131e 0x9bc39c403195d2 0x106c36b88850c12))))) (q (q (q (w 0x21d4018809b1b32 0x1c402a807b020a 0x9443f88790132 0x222c27884fb0746) (w 0x29c004806309fa 0x13dc57486ef0006 0xd41a6801d0056 0x182408c8620807b)) (q (w 0x2214095841b07d6 0x26c6cc80e9009e 0x2ba4377806310fe 0x13c20d4055803a) (w 0x13e57486ef00c6 0x454027815f0061 0x28c08e823f00aa 0xd41a6803d013e))) (q (w 0x241d1888b00c6 0x1bbc574887910fe 0x13dc27884fb09fa 0x740ba80a70056) (w 0xae04c80250006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(1,14429511713),(6,1035928528602734689),(11,4464630029826665177143),(12,1581239),(13,6937200646598519608488126743208027),(14,14429986849),(15,1941675),(16,1058469619772547207),(17,4543804511031032541977268062134305),(18,120410953170977),(19,8265006138415116664865),(21,118209983488033),(22,123708011454488),(27,72845750544066088493457553),(28,91282533294896196627071023),(29,515043508537341656271311437958),(36,544751652587908354480348020884),(37,91812442529834),(38,70730646787462470421659686),(45,544997684231667760),(46,131948576636976),(47,56630755123222),(48,1630361895557357579),(50,136901748514982),(55,75264266383184935540662386),(57,517972787597107282),(62,1085463728604979335),(63,9866182799),(64,9150670554527729844392),(65,1117024664419754081),(68,747748125482682656079890096145),(71,1040455770481967273),(72,102816082436129),(73,1504258906229702670),(74,74962293200719306162569384),(75,75264524637605817979953352),(76,118211527262241),(77,121510666362994),(78,14428930081),(85,1121523315305406631),(91,13355960682153648021546),(93,321),(95,12766200861177051578427),(96,1121528813870391511),(98,1013428677844090913),(99,109416420787241579843117103),(100,68010121102127860983005341),(101,508965585724760081),(102,891425033308082321392344514600),(106,64987621918987124745617555),(107,544759510679549847462585925770),(108,123158255755322),(112,4462655047742850250367179529748619),(113,34759827421229969580310534),(115,100617193595030),(117,4464630028179209642009),(121,8043483040905179914295),(125,132503030603822),(128,118209782341767),(129,56826191963904516446953612),(133,1121528814138876129),(134,93695994037013331371630617),(135,145657968840508864789447987494046799118346),(136,123160135155913),(139,123159932698656),(141,108203325485551235583762470),(144,963870386016952423),(146,9187383856355165241489),(147,34563173464703816282564307340437020727),(148,9187397371002539376776),(150,34760565182894980355907613),(151,1117019163975868536),(152,117657945710647),(153,114860719424477891580616733),(156,2139948428184489377798),(163,1035946122198278278),(165,136904768757964),(167,1657386792527601681),(171,127005875159086),(172,8523143421719732420622),(173,15034171485),(174,1085491219013042333),(176,75264524642104469267742834),(177,58337164770962271992946795),(178,13873068568094002012216),(179,36271980955053267146473504),(187,85772108693537),(188,11806208973589243469849),(189,72543814300093263236571224),(190,85771571175457),(191,747788628630165314667079491631),(193,83572547919905),(194,53332219731985),(195,7626800101776549316084055187292256),(211,1558374120105402394),(212,1121528813870129327),(213,18943669410322057190275958781503733807),(214,35738087718944),(215,222104838832168),(221,11806997176647462387744),(222,67707963330605608711839777),(226,7464223873909382567510261274902572),(229,747804643539490373091471999016),(230,123709487816849),(231,132506252452040),(233,1837521980254421017),(234,136352328237113),(239,9150449853955188408377),(240,1085491219214500000),(241,1053970418393014441),(243,1612345298024603689),(245,8782565628357388804040473824280608),(249,1121520013012082833),(250,123709890822259),(253,131956428898385),(254,8892371075658583056529),(261,32340684347767820887670790),(263,74962256307210263055564860),(265,747805852612901954708832616486),(267,13873068562588793446456),(268,69823362077433436214272115),(274,1008909132612771873),(275,343),(276,579425458704555253046377447483),(278,6491148534273734070906387322748960),(282,117659959230487),(283,560846487607681651636061303835176284323872),(284,70730646814484620961644594),(285,7261682063566002567025611843829807),(286,4243233054552609906714),(288,8117436682278578372756),(290,15101305032),(292,8744693534779314937998),(293,71333560143779537324466315),(297,75262753529471965063405583),(298,6368825186185023938097789209231366),(303,1085491218207735953),(304,544998783340470301),(306,777484681836057353645084598322),(307,792729752825872427),(308,1121528813870358728),(313,58829979230234),(314,108203325485551235583762519),(316,5755929149780317921335),(317,13577348635934796931113),(320,792356587177400502835592642592),(323,105563586183201),(326,131951059542065),(327,837770147750289523),(328,33851841631294956146851856),(330,1008903635055517729),(334,1121528812326477993),(339,9187491979030776979601),(340,72845455256526777952116872),(345,4868293345967603203088656224075916),(347,594282250333222840224126910603),(357,36272091640008663909163026),(359,131954281414705),(360,100617462112370),(363,7932807100959110078600),(364,100615582802034),(365,819754100241612915),(366,837768498751094899),(368,72845861093901949281116299),(375,4464621020979015458849),(379,3947895998188907528239),(380,1378133375638200343),(383,767611684168065468537604784168),(387,136354273845308),(394,123708481151121),(399,136349643186265),(404,1121528813870399702),(408,463901001343385614),(413,1414163272303001611),(415,1121528813870080169),(416,132504104591520),(427,842269348055228449),(429,827035228702344553834146553870),(435,1085491220019945625),(441,1121499123834781831),(442,75264524664632364552954030),(444,64987289796530653948436616),(452,1441187618913452064),(454,1441187618644951072),(455,63145794518835847095676069033602940976),(461,69520097640894297032425587),(467,105565599793213),(468,1540287703315832914),(470,123157450194977),(473,9187491977934889467927),(477,1040455773099180166),(480,4243233078744349106190),(484,297139765530791377438882824240),(486,614091105974079552172769075408),(494,1925210),(495,8154379702874804502676),(496,132504104697902),(497,32038784983802034270830602),(499,57495885442121480643095490468843241478),(502,1121520016703504534),(503,517290348698303259407778375541522428297268),(504,100957481266341228285886534),(508,8634112174271494750222),(510,72542264336719364770725942),(511,1630361895557537869),(512,53331481591822),(514,1121528813870227632),(516,75264524655623515695136942),(517,507612241893141447603477659787),(518,13208985781440458965030),(520,75259875432023019672190998),(522,53332488683552),(523,1085491215993086097),(526,106114617442461),(531,183623811153934),(532,183623811121166),(533,183623408467982),(536,224307956056145),(538,1040432130981765234),(542,1657386792259428429),(545,990912320115400731),(547,1532010),(552,481918149437284378),(555,16711917781),(557,14020646942909982580795),(558,35738154893360),(560,58829979705429),(566,8597218666330316988586),(568,5030513005691289219620038515523664),(574,1035946675981140177),(575,6862891440529069260833),(577,413),(578,864795044787683505),(580,1116998272919207993),(581,8855491099954480889904),(584,299615645646305169030603210792),(587,69521278376613707965841523),(590,62129386676241),(592,79724190720046),(593,8634112159971267207218),(595,1441257446357532720),(600,1540279456911474758),(601,1540279456911474710),(602,106114684493969),(605,132505983885488),(606,35738087784480),(607,62129386946608),(609,61484056442545548688442607980019204146),(611,1040428282355720238),(619,12986944724889504055321),(624,1080966171660525626),(626,127005874331694),(627,8634085085595334041626),(628,119857236893723),(640,517290349550164463064450039035320150122540),(641,9187437903399454187670),(645,72543814183016161840848928),(646,1837662168523931680),(647,428),(650,1058442681200550027),(652,136349642924089),(654,1040455772025577518),(656,1558295504352788506),(661,9150666053128802877545),(662,1585320401255899168),(668,1837521980522823709),(670,123155504037921),(674,1013428676904624273),(675,1121528813467689120),(682,16108044397),(684,96722588789153246367678496),(685,63778184716348),(686,132504104468526),(688,517972787999858726),(689,1116992767508578336),(690,916150591327488634579128811570),(693,34760196392147388622708762),(697,1585320401323098144),(698,1585320401323032608),(699,837770147146129523),(700,8486322025807343861928),(702,12618608894192758186006),(703,13208985781440458014807),(713,4206335084795594637352),(714,129208120270962),(716,15436898419),(717,15705333875),(719,111829918476949987696984103),(725,544998783407841367),(726,69521278381153046150914163),(727,56826413324833400894414988),(733,1085494516071653490),(738,113652235457531251960594505),(739,13208413748962376736809),(742,15053047625036465766440),(743,36271648864110448331882540),(747,1085497268072366281),(748,136349643120727),(749,9187564043226246914162),(750,1085491218744877209),(751,1121514517198987417),(753,124526480584157326849310800),(754,1504264402646474766),(759,4132543599405718667321),(765,136905640812658),(766,1859771),(767,522480784801194034),(768,487304290122605574295806762269036482232358),(769,8486344547104082747565),(770,8043483056850581782560),(775,136355885252723),(779,33853944816841031007174696),(790,1657386792527921232),(791,1657386792527921200),(792,1657386792527724592),(793,1657386792259289136),(795,12953550881),(796,134704402956403),(797,960732746783178471124440047654),(798,9187523502031762809013),(802,11437373171306787553299),(804,91280983714334314741415950),(805,968391028141899890),(806,4464621029226963460152),(807,74962293083582828051439675),(810,1013428124397052057),(812,16443531378),(813,15235178610),(815,9187564043225575850098),(816,517967839459205205),(817,136343267500057),(818,1693419988130136120),(819,9187564043224904753297),(820,1693419988130267224),(824,8634112156672665083962),(828,297140067983800868063471370289),(829,136905641074802),(830,1693419988130267192),(832,208914457788476),(833,208914994790460),(836,940945655496914586780666634288),(837,13355951674953587712047),(838,544998782736457753),(839,208914994659388),(840,371),(841,30790016974870),(842,8043753311868605218931),(843,8855486620552029077654),(849,136904768684149),(850,9187564043225643262066),(851,1794162),(852,9187564043226247241842),(856,66528238829624),(857,432),(861,940931148202611768844542771256),(862,420),(863,416),(864,424),(865,13355960685452451438683),(866,58830046847058),(867,114860719424482289627127837),(868,486438792501616669),(869,8523377665534265466995),(870,59379802447931),(871,544997684231733304),(872,12987052816778589241376),(873,544971292731113504),(874,62128917250080),(876,36574175444400737622622240),(877,213856219643910),(878,123708548259985),(879,216055242899462),(880,218254266155014),(881,213308745809960),(882,222652312666118),(883,117657945956491),(884,224853617901608),(885,128657490935890),(886,13577884630813323829295),(887,123158188490785),(888,544988887064903712),(889,3547451),(890,1085494517279613073),(891,216057524879400),(893,544988887400505424),(894,91277847448039477437923375),(898,3318043),(900,968379483202002977),(903,158882920235048),(904,3350817),(905,218256548134952),(906,517970588104065111),(907,56630687907854),(908,11806208973589042167833),(909,96723215973969593341706272),(910,105563317993505),(911,162181455118376),(914,164380478373928),(915,569508639874179046496250413171),(916,17531121683048928624328710),(917,35738154827808),(919,3449191),(920,123709756219537),(921,11806461178467179749408),(922,3547439),(923,1585329197751664672),(925,3186995),(926,13355929156955920621615),(927,16711065689),(928,105563586494497),(929,53332220182560),(930,3449143),(932,134705007009907),(933,3547447),(934,36270136028414079079350296),(935,58829979648014),(938,32989308665882),(939,517972787932479526),(940,28110587807869520008265734),(941,9187559539073843781747),(942,13872496542762679066649),(943,1441187618846343216),(945,127005875372207),(946,544988887333396560),(947,105565331071033),(949,3547457),(950,218258695880776),(952,1040450275608043655),(953,222656742391880),(954,53332421574688),(955,1824024375511933004),(956,224306009833544),(957,132504104607790),(958,481941791085092944),(959,111834272426527463511351346),(963,1121528813870252205),(965,3514703),(966,11585082259373344309290),(967,63779392733266),(968,13577312604388260847663),(970,15975704609030874193934),(971,1747463180235702304),(972,1121528813467205789),(973,3514711),(974,15235113075),(975,66801158213357756927279240),(976,1630365194696540234),(977,3416411),(978,53332421509152),(979,3514715),(980,96768433111086),(981,1040455773166362759),(983,842269349062525062),(984,50032745693198),(985,4243161012352003268634),(986,50583642456090),(987,62129588371516),(988,74962293200719307437867208),(991,15705260107),(993,481918149437308975),(994,3481959),(995,11437819058456290058278),(997,1657456617153757288),(998,837748699890573344),(999,517976086736068650),(1000,1693472765024043112),(1001,3481963),(1002,4169401060404111040544),(1003,797193762584780814),(1004,9187559539073776672883),(1005,7932924208295196278922),(1007,1666398390298755122),(1008,35737349390365),(1009,1085468127255675049),(1010,131948576833616),(1011,1585320400987529296),(1012,869290946961080477),(1013,66528171720760),(1014,4464621023177971605563),(1015,3449203),(1016,26391433527334),(1017,62129588273200),(1018,463901001410535438),(1020,9187491979582747443345),(1021,940869492838205937824014409800),(1023,32989308600346),(1024,74962256293718160435380270),(1025,126455515504777),(1026,36574175444396339576037408),(1027,72542633564303475236790304),(1028,12766200861174300074010),(1029,213858165866511),(1031,846853145309220565352855535686),(1032,2398346971401226027025),(1033,183624683593798),(1034,5792966772361025167496),(1035,616566985867583820107105132576),(1036,931005871798895159290219675704),(1037,35738087735338),(1038,436897546729029661),(1039,47834259308566),(1040,517946946456313882),(1041,851282596436689011),(1042,106394622693016218626695200),(1043,12322934004627232448526),(1044,277330306866150151540777033775),(1046,1053928080953532491),(1048,100617059246215),(1049,127005875372078),(1051,58035302350015978734583834),(1052,12322934006825852723217),(1053,66527433523256),(1054,1080943082922696719),(1057,11806780984072058822688),(1059,85768417181728),(1061,1121520016703488160),(1062,11142698173774585741350),(1063,123155771949088),(1064,66528171753532),(1065,62129588011025),(1067,1711427238203187229),(1068,1117015858796429344),(1069,123155772473377),(1071,1040433780786274419),(1072,75264524655623515695079595),(1073,544988887400448032),(1074,3473521),(1076,292764765259038737),(1077,851280397144834163),(1079,1121528813869990003),(1080,517964540790104090),(1081,35737886392352),(1092,72543851193611646823170163),(1094,12322934004627232448586),(1095,508942495980576800),(1096,1121520015226773657),(1097,134704335847539),(1100,67707852753721205614714937),(1106,1085491219952566425),(1112,136904768397426),(1114,58830449360938),(1120,8892344074404670046384),(1122,4543804502870193125925789109411873),(1123,59380809293866),(1124,111230362982079015997546604),(1125,12618253053189897805911),(1126,9187564044875917033643),(1127,48384350666774),(1128,1121528813870030962),(1130,136904768389235),(1133,4464621008333423632416),(1134,136904768675864),(1135,824254950284402785),(1138,1499200),(1139,1657456613932204080),(1142,56825306493165181198278796),(1143,1657456619972001840),(1145,9187577559523090161840),(1147,13651108588432176685106),(1149,508942496047685664),(1150,1013431426623348850),(1151,14832836817),(1152,63779392602162),(1153,1711431637256331309),(1155,35738154893344),(1156,544998783004925981),(1158,1711431637659377756),(1159,3449209),(1161,119311441690777),(1162,544998784414605372),(1163,1103484175300837491),(1164,950359589014364275),(1166,14020647011079904829499),(1167,66528171884636),(1169,767587811867917566494399463479),(1170,702628070041542716),(1171,8486515705333084250312),(1172,96768432914478),(1175,8670987647470515396778),(1176,1013428126611669137),(1177,1532018),(1180,11142297321521979711530),(1181,1072109273214080734491128037431),(1182,931003755957106702728525938744),(1185,11142315338119512449038),(1186,11142671148878353784846),(1187,130298302439483),(1188,377),(1189,34456378341592113233592338),(1190,11437526296992653131814),(1192,1711434386102509621),(1193,132506722082992),(1194,1693419988063158328),(1196,292766964819165209),(1197,136905574121561),(1199,3514721),(1200,13872496542212252172313),(1201,3481935),(1202,517973337956999210),(1205,12765664862997775466522),(1207,132503030800430),(1210,3416379),(1211,93469629595694),(1212,106114483224721),(1214,3099395317540793450536),(1215,3481903),(1217,3449175),(1219,72844680538322124993282214),(1223,3416445),(1224,136905573982361),(1227,508942495779250208),(1230,111829881547431942942285874),(1240,1121520015226699929),(1243,121508719665298),(1244,103916131229862),(1247,1040432130981970062),(1250,128650578813027),(1262,3481969),(1264,123159933321309),(1266,132506251927705),(1267,3506368),(1268,6494024117452704669832),(1269,1085496168627437740),(1270,4280058992004488953888),(1272,1918659564040838266886),(1273,13208332681418425950255),(1274,16643956851),(1275,3416435),(1277,9150639008432972570679),(1280,72845344589573134576918664),(1281,8633913992245169733770),(1285,1085473625552003228),(1287,63779258589244),(1288,1711431637323751453),(1291,103915594293390),(1293,62129588412464),(1294,3416427),(1296,13577871053490833858607),(1298,186372858675272),(1300,1711429987989159996),(1304,123709622509772),(1305,136904298930380),(1306,123709890977992),(1308,8634112159971199967296),(1312,12953321521),(1314,132506252378321),(1315,123709555318944),(1318,1121530462131003561),(1320,1020135437826175646525613670425),(1321,100617461899411),(1323,53331682918429),(1327,53332421525578),(1330,1121528813870252208),(1333,132502963167313),(1339,1585329197751697440),(1342,1085494518957400233),(1343,1585333595798052896),(1344,106114214789265),(1345,13651707627107141738546),(1348,9187514500331140153544),(1351,100616656593031),(1352,544998782937825309),(1353,106115422724249),(1354,3408064),(1359,1035946675981140168),(1361,1842038772410589241),(1362,123708011675801),(1364,1666398390298886194),(1365,136905574064343),(1366,1121520017039089872),(1370,11142342363015744405542),(1371,13208413754460270772294),(1372,14161469587),(1374,114856217986605281734123580),(1375,1044962122311319752),(1377,62128917282904),(1378,3506289),(1380,1085494515534741673),(1385,136905573965977),(1387,1121528812594897041),(1391,224854490456104),(1392,65289410557456870878118033),(1396,123158188392481),(1397,127005875183751),(1398,3911169165215450349574),(1405,127000640020519),(1406,100616656707630),(1416,123158188458017),(1417,1657456619972001889),(1418,13577312603837364183087),(1421,12618090917005437362198),(1423,12618009843415447429145),(1424,792729753094414482),(1425,1666466560019808338),(1427,72544183090809514660061227),(1428,105563586428961),(1431,1058470170803388525),(1434,8855306445777454497936),(1436,1441187618846343200),(1441,9187564043226314358984),(1442,16711876725),(1455,1085473625686147217),(1461,222108463186019),(1465,132504104444049),(1468,1630361895557636173),(1469,198465338834984),(1470,14020070494803673833564),(1471,9187564045425740407009),(1473,9150666051479267508390),(1480,11806461204855794393129),(1486,1085491220020125856),(1489,1085496168560730313),(1490,1666466566462398514),(1496,16712007797),(1498,36271648796553706417479720),(1499,8560329705972183711912),(1501,1121528814004502732),(1502,136903762043084),(1505,136903761952921),(1506,136905372786904),(1507,136905372664009),(1515,17531343052985563827470346),(1519,136905372663977),(1520,7969754636150751019153),(1524,132502963200081),(1526,1085496168560664777),(1527,106115422879917),(1532,74962256293718160435437736),(1533,1666395090622799925),(1534,1711434386572542012),(1535,1842034374364004401),(1549,1504264404458881038),(1554,1121528813870399686),(1559,136904768463029),(1562,4464639049123836264488),(1565,972895730300936330),(1569,1558304301117038618),(1572,1657386790648651824),(1574,1441218405574549536),(1575,1747432393037717551),(1589,106115557032093),(1594,106115557187752),(1596,1040449725651321031),(1601,13651113095330338922551),(1606,1035946125889290374),(1608,6125438744705404038538038238920710),(1610,127005875363990),(1611,8523413684433464967302),(1612,5903665252851260743769),(1614,968382784086392978),(1615,31131758528153741401669642),(1618,111829918476942290041921591),(1621,11437499272096421175334),(1624,6369444173129812637842476311650351),(1627,127008760782983),(1629,11806208973588639514641),(1630,1121528813870399654),(1631,1414162722278776874),(1633,136904030486741),(1634,9664061455),(1636,1657386792259166225),(1642,12322888965331752443921),(1645,56826413423925238221193362),(1646,15435751495),(1650,1035945574924869696),(1671,56826413423925238221193367),(1673,106115422920864),(1674,842269348727054478),(1676,1013429776415981724),(1683,127558852501670),(1684,123709286916241),(1687,132503232192687),(1688,1121530463741853863),(1690,132503232192657),(1694,123158255870139),(1695,1085491220020134100),(1697,1085473625686147088),(1700,132505379938449),(1701,9039918025895102906524),(1704,14630527069),(1717,131955691233424),(1727,1049465171511795922),(1730,96768768655499),(1738,132504104632497),(1739,1085491219280551951),(1740,1925234),(1742,1121528814071316649),(1746,106115422748817),(1757,8744810635517526139046),(1758,792729752825946256),(1763,103916131229846),(1766,74962293209700666021634215),(1775,106113677393936),(1776,106113677533265),(1780,136905574195431),(1782,106114147680413),(1783,1053967119656853683),(1790,118209782366361),(1791,1013431426757615773),(1794,842273747646120104),(1795,106115422871725),(1807,16712007769),(1811,10403111055),(1812,10469744731),(1813,16711819465),(1818,118209782145048),(1820,131951059410991),(1822,127005875388591),(1827,1040437628540108969),(1828,933994),(1830,7626485627525553365355790273511464),(1832,11437499272096421175318),(1849,1819518574713471015),(1850,118207768879242),(1859,222657614946376),(1862,98967926202513),(1866,837770148085809267),(1867,4464639043075850993704),(1869,1044962122311319761),(1871,1842038771873669164),(1874,6125540256393235927987932551790632),(1877,136905574064281),(1882,123705595469969),(1885,1396207697397170198),(1889,106114617417881),(1891,1013428677642551441),(1894,1121528813467541680),(1895,1121528813467697312),(1896,66498926925102680015872140),(1897,123709823328401),(1903,891425031574052344718489354278),(1904,9187564045425673085073),(1906,11437526291494759424041),(1909,1711431636585504828),(1912,1121520016233332893),(1915,29319882544347378251866159),(1917,11585037196439035723823),(1923,136904701452441),(1924,7261399777570449922909246547361830),(1931,1360122824748253201),(1933,103916399558813),(1936,13208332681419566800943),(1937,1121528813870096557),(1953,12282150951),(1957,3579087224651779645480),(1960,6678442016945168629896),(1962,7969808679346547925142),(1967,100615582834826),(1969,113643491624268673533354039),(1973,111829881506892948957519927),(1975,1824007880823758854),(1979,108203104088588605979025455),(1983,15975961310911032246286),(2025,106113610784913),(2026,106113610784784),(2028,1085496168560468137),(2030,16106922065),(2035,1040455771018895529),(2042,1914121654074990606),(2045,74961702814824861019668632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1222018c05101c1 0x188201ac32d11ca 0x36641fd841b048e 0xc406b80350fd6) (w 0x37fc035815d0076 0x222c26684ed09e6 0x211442580c51462 0xac58887410e3a)) (q (w 0x740ba80250132 0xae49980258006 0xc606d836f02d1 0xe9403883eb0f61) (w 0x154c64e88850816 0x1abc07e86ad10fe 0x5bc0b480dd19b6 0x16bc00481410436))) (q (q (w 0x5d40da806906e2 0x1bbc58880250006 0x1e7a01ac01d15d2 0x336c07e8be101ce) (w 0x5d4012803102de 0xabc500403b8066 0x13e48a8446807b 0x244c445803d110e)) (q (w 0xcc015817509fa 0x2ba45888035036e 0x743778025069a 0x13c34e888a80ab) (w 0xcc01e88870056 0x2ba401a81b71622 0x9400e81750dde 0x13e07e8be0807b)))) (q (q (q (w 0xac1d086390079 0x18e406e81bc807b 0x1663778b110e92 0x5d40de8129060d) (w 0x1ee5748b110066 0xed45f081271105 0x3741d18877079e 0x15401e804f00f6)) (q (w 0xd40db803b069a 0xc4574802b000e 0x9458886ef0282 0x61a04cc01d02ea) (w 0x214443f86cb0a5e 0xac342866d0046 0x222a011c01d110e 0x120c3fe8023149a))) (q (q (w 0x26dc1d18099006e 0xf402c807b01ba 0xec1a68055009e 0x6dc003802b15d2) (w 0x2c4437781410062 0xd40ba8025003a 0xabc216805c8047 0x27a4442809f04de)) (q (w 0xcc011822300a6 0x5d40a08031036e 0x2ba43778b11004a 0xb5a011c035003a) (w 0x4f401881b70066 0xc0ba80230012 0x2ba43778b11004a 0x352011c035003a))))) (q (q (q (q (w 0xcc1d181b705a6 0x4f407b80d115c2 0x1ac004891306f2 0x2ba401a802300c6) (w 0x740ba8b110dde 0x19f2001c0250006 0x1abc06440238d76 0x2ca436e81f48057)) (q (w 0x13dc2c3858311fa 0x5d400e809d0e12 0x161c523802b0006 0x740ba870909ee) (w 0xe04e8003004a 0x6bc2b682330d01 0x30d43b9862d0c5e 0x18b200ec675087a))) (q (q (w 0x7421f86fb0d6a 0x1ff419083170cd2 0x120c41d898f0fba 0x20ea00ec4d50d7e) (w 0x96191874314d6 0x1d5a015cdbb10e9 0x22d2007c00f0022 0x234a008c045008e)) (q (w 0xc643388b7103a 0x21d2019c29710e9 0x202c6274035842a 0xee1aa8958806f) (w 0x21f4441871510fd 0x10b41378a64807b 0x10cc512880e809f 0x260c4b188130a6e)))) (q (q (q (w 0x1af436084150e86 0x1a9424f8ed080a7 0x1560348ad71e46 0x2fe202cc4230f41) (w 0x1b64443405d90be 0x1ee43d888b03aa 0x1e5a04cc2970c05 0x119c039409d989e)) (q (w 0x21f44e2887f110a 0x120c3b0822c80e7 0x223c04fc6bf12ea 0x2961aa81668143) (w 0x72053c8e311c2 0xd543db40c58b7e 0x158a064c87b02b6 0x19e41e440cf86aa))) (q (q (w 0x37638f82fe81af 0x96206fc27103d5 0x5e2070c25b164e 0x13743bc40e7865a) (w 0x3de151876281d3 0x37e35980df0359 0x18c37389b90205 0x26fc64a8e8d00ae)) (q (w 0x15e0ec826b1406 0x40e217853b0ae9 0xc9437481d30a19 0x17443a41058206) (w 0x198415f8e4c80bb 0x120c3fe866d0ca6 0x1432089c6bd0fde 0x40c53f877909ba)))))) (q (q (q (q (q (w 0x7642bb8008822b 0x4762dd88748233 0x21d208fc6f110f9 0x1334528412384ce) (w 0x323455c8496824f 0xb1c64f41018202 0x81430885f48253 0x5262c685c4827f)) (q (w 0x1fea0a6c5bd0fa1 0x5462ba8573078e 0xbba0aec4030c59 0x57e001887d09b2) (w 0x8e19386770045 0xe320b0cbdf02c1 0x1e9445341678512 0x59e18c816682d7))) (q (q (w 0x5be14e8ad7036d 0x23cc5de88930989 0x9bc4374179880a 0x11cc2778a9e830f) (w 0x6c627c8bc68327 0x6b20decd7f0d31 0x8dc3954187830e 0x2c8a0f5c4830fba)) (q (w 0x7c654f869d08be 0x6842c185451469 0x13242398c7883ef 0x19ec5694205898a) (w 0x8460cf88a4841b 0x6da10ac1991739 0xa6414f8293075a 0x28d210dc1750732)))) (q (q (q (w 0x88e0fb87f90a0a 0x1d1418181b904c9 0x8b635986f30d7a 0x31600180c510f9) (w 0x8ce15f83590f85 0x89c4558b1b114d 0x3bc5768f6a844f 0x18241ba8554846f)) (q (w 0x217476188448487 0x222c4fa82610eba 0x31c2c688f6848f 0x3dbc5b540c79106) (w 0x135a12dc7b31ed6 0x45a130c87d085a 0x5aa131c8811fba 0x1aac131416b89c2))) (q (q (w 0x1b1c7e9885c84cb 0x1e9c379880d1056 0x143c35984830872 0x220443c887f022e) (w 0x3a7c49142678d56 0x117c43e858f0f7a 0x1f7c2ff865306ba 0xb0c2ce866d002e)) (q (w 0x1af43f786b30e96 0x134c00780e284d7 0x117c0de887d104e 0x2de432986570cd6) (w 0x29dc4e284cd00c2 0x220c44382c30daa 0x143c4af878b10f2 0x1afc50e86bd0fde))))) (q (q (q (q (w 0x16cc0f18b8284db 0x22145208a1a83c7 0xa4e4408267110e 0xd0443a817f1df5) (w 0xb0c35987350de6 0xa4c133888510f2 0xb0c06387c282ff 0x1afc50e86bd0fde)) (q (w 0x99e0bf8d98818f 0x3a1c4a88903035d 0x29dc30585cb0d0e 0x222c58986d514fe) (w 0x143c4af8879110e 0xa4e241880d0fba 0x1e9405f84391fa9 0x1e9c353887f1aa2))) (q (q (w 0x99c44088790a1e 0x5fe00c887702fe 0x215a029c77500a5 0x163c32b42678a7e) (w 0xa4c2de86a0852f 0x1f7413288851626 0x221c36a8483099a 0x2fa413342659102)) (q (w 0xac40ca885d109e 0x1a32149c483101a 0xa66422888b063e 0x1aac6a88b4502a1) (w 0x17b431284cd09be 0x120c406850f12be 0x20ac4228299030a 0x5fc13288790526)))) (q (q (q (w 0xa6621c884e82a3 0xa4c41581510322 0x36640bf826510f2 0x7fc3c6896482a3) (w 0xa841238d9d0af2 0x271416188750ca6 0x1bcc4418019018e 0x1fbc24187fd0d66)) (q (w 0xa6441540c78d7a 0x45a123c19b0322 0x1a9c05f42938d4e 0x20ac0ca885d0a7e) (w 0x1e9c06382930872 0x9940bf88790a1e 0x15e2063c151110a 0x21d415080191416))) (q (q (w 0x92149c1ff0412 0xac40cd8845063e 0xc7c0c2882a804b 0x96422888b004a) (w 0x642cd81a90811 0x299432f8260830b 0x174c0c288b11b2a 0x91c4af8845004a)) (q (w 0x544063817f0a1e 0x167c33e402584ca 0x31e161866d1956 0x130a012c0251101) (w 0x27141618e5101ca 0x1fbc39786b30e96 0x136c07541518d7a 0x38e466287f482ff))))))) (q (q (q (q (q (q (w 0x21f432a88448337 0x5940cc8ca50646 0x222c43c827913ea 0x1af43f784830ffa) (w 0x6a6355887f1b32 0x27d46414261804a 0x9e643c8883138a 0x91449885070241)) (q (w 0x10ec2c285871056 0x16fc3f2842d1bc2 0x221c441888b110a 0xa7c43a42998032) (w 0x941308298853b 0xa7e0798d9884c3 0x66c150c41d10e9 0x220c363885d03e6))) (q (q (w 0x21e46cc86ab10fe 0x1acc3798ac50f4e 0xa8e4438483101a 0xa7e42e835f053d) (w 0xa8c156c1990d56 0x290442942a390f2 0x2fa157c8871056 0x7cc3fc82230a52)) (q (w 0x195a05fc885055e 0xb0c41087a10886 0x287435e87ef138a 0x14a435388850d7e) (w 0x4cc1af885710fe 0x155405f819910ba 0x21e44438883110a 0x1acc379850f0f4e)))) (q (q (q (w 0x9841518483101a 0x2e7443e40bf804a 0x10b42268093048a 0x33143fa826f03c2) (w 0x220c12f834110ea 0x3662049c50f0f16 0x67c4228323018e 0x1d2c3fe87ef0126)) (q (w 0x222c35984830d7a 0x2fc01288791106 0x48404d821484c3 0x21fc099885d13ca) (w 0x20343f782790d4e 0x120c35e87a70de6 0x222c442850f0d66 0x48600c88791106))) (q (q (w 0x98605f802504c2 0x3b3c2a38d190489 0x21e415682a38f32 0xb0c1498338855f) (w 0xd7c35986f3110a 0x21fc353887910ba 0x1bcc406885d0266 0x1acc24181990f4e)) (q (w 0x21e444282a30a1e 0x2fc1308293855e 0x9ac43f40bf804a 0x17b444588790d56) (w 0x9ae05f82619b32 0xe643a8e390071 0x214c13781630d4d 0x133407586a682c7))))) (q (q (q (q (w 0x1cc40fb887d108a 0x221c0b1882b1262 0x37b2075c8851116 0x21d442e81ff1c8e) (w 0x15543458133118e 0x221c43c80eb10fe 0x1bcc28787a7110a 0x2874241880d0d66)) (q (w 0x6e40f140eb8d7e 0xe4353859b1956 0x1acc3a5873510f2 0x67c42283230342) (w 0x21fa01cc88b01d6 0x217401c81638266 0x1bcc40680eb0332 0x143c35984830f4e))) (q (q (w 0x9443c826b110a 0x88443a4039817e 0x78e10f8874833f 0x21d20ebc1d710e9) (w 0x87443a41db83b6 0x7660ec887483ef 0x21d2042c24d0109 0xa6c43a41d183a2)) (q (w 0x87e12e8874843b 0x2cd2110ca1710e9 0x9345db425d849a 0xa6e126872684d7) (w 0x21d2157c24d192d 0x34bc43a42b59a2a 0xb5e5908874857f 0x21d2174cd8510e9)))) (q (q (q (w 0x373443a42ef9c0e 0xace12682b285ff 0x21d2183c24d0735 0x1f8c43a431f8fd2) (w 0xb8617088748643 0x200a192c51510e9 0x934204432f849a 0xd063d58874867b)) (q (w 0x21d21acc6f510e9 0x11b443a43758fb6 0x86610c887486ef 0x21d21bcc57910e9) (w 0x38f443a43879592 0xe5e4c388748717 0x21d2048c09110e9 0x3a3443a42b7856e))) (q (q (w 0x23e04788748733 0x21d21cdc83110e9 0x24ec43a412f825e 0xe8621a8874873b) (w 0x21d21dac24d0c91 0x1ebc43a43b791be 0x26604c88748773 0x21d21dec66710e9)) (q (w 0x3b0c43a43bf90c2 0x36606c8874878f 0x21d2112c22510e9 0x391c43a435786ae) (w 0xa5614a8874879f 0x21d203ec07d10e9 0x231443a40218042 0x90e126824287a3)))))) (q (q (q (q (q (w 0x21d20b7c16f10e9 0x40443a424d851e 0x8b611688748203 0x21d2147cdbd10e9) (w 0x3dc43a41198232 0x86e10d887481ef 0x21f202bc05710e9 0x27d465243d58006)) (q (w 0x1af43f78d9907af 0x941ea86ab10fe 0x111431943db90f2 0xccc0c585c30516) (w 0x3dbc37087510e1a 0x70c655830301de 0x4d43398845078e 0x1ecc6528b1f026e))) (q (q (w 0xf541be82c308ce 0x21fc14f8d9902a6 0x220c43c88870d56 0x1d2c24187dd0d0a) (w 0x1af43f789830d66 0xa2e1ed80251102 0x1b6c3858cd50315 0x434181813701de)) (q (w 0x1e2c1be82c30f66 0x15740e186450a1e 0x1acc3a5888302ea 0x1aac14f815310fe) (w 0xf54145888110f2 0x1bf2086cd99004a 0x1acc39a821b1482 0x21e4441810d110a)))) (q (q (q (w 0x1042086c02502ea 0x86c012418b88ce 0x4d43f782368437 0x1ed435e818b026e) (w 0x1aac43f815b08ce 0x167401283d507b6 0x366443c82c30bda 0xfc4a14135821a)) (q (w 0x1c041c8813b04de 0x240c3ef871308d2 0x203428989f50466 0x1fbc35987350906) (w 0x1f0c1a6888b0d7a 0xfc1eb887e807f 0x8f43e18ee502aa 0x1d2c44281750586))) (q (q (w 0x222c35e87ef0d66 0x4d4353803f87aa 0x4de012821b10f2 0x217427485311885) (w 0x220435f87a3110a 0xd74514415590fe 0x234044418b8a02 0x3f646358b5f1056)) (q (w 0x56c3b2818b110e 0xfc09b887f02aa 0x4342ce81751116 0x1f74442888110f2) (w 0x1acc39a8483101a 0x4d410d86bf143a 0x1bb201fc02507aa 0x162c42e833d1fa6))))) (q (q (q (q (w 0x64121873d04ce 0x21e4442888102ea 0x2874241880d0fba 0x9409a821b0d7e) (w 0x2aa2012c10d007e 0x1674724858f0586 0x240c4fa8590807f 0x182c4a881af027e)) (q (w 0x1fbc74387bb007e 0x1f4c2e485cb101a 0x219400e84830d7a 0x1354443859d1586) (w 0x165200ec3d51116 0x21da01fc58b1ed6 0x24a012c019004a 0x9405f81a902ea))) (q (q (w 0x13d400d408984c2 0x3bc471581f50b06 0x26c4355887f053e 0x143c3cd88790032) (w 0xab404480251b32 0xa6200dc879004a 0x226012801b0242 0x9401c817501d5)) (q (w 0xd9a01cc0890036 0x9401c8ba3048a 0x1a9a046c0890036 0x24e2c184cd0fd6) (w 0x32ac096877b0739 0x21741af86a70e96 0x211419180930332 0x28d435988851116)))) (q (q (q (w 0x6c01280391746 0x24e04688790112 0x4cc098821510b9 0x221444581cf10fe) (w 0x143c3d38483101a 0x23404986b30de6 0x6c01c8ba310f2 0x8d201cc089004a)) (q (w 0x14a4116858309ea 0xb0c42985e304de 0x10ec06586a70906 0x22600c82231056) (w 0x7cc41580cb0541 0x21fc3df86c910ba 0x221c44289b10112 0x16f45d840898aaa))) (q (q (w 0xd7c44387e5141e 0x2240cc8de110ba 0x6c43c8885110e 0x6da044c039004a) (w 0x6142e985db1162 0x6c04482931fb2 0x6443b8039004a 0xd5406289068037)) (q (w 0x9600d887b10f2 0x5e1aa801710fd 0x10b42b689470c81 0x16f4358848f08e2) (w 0x9bc7b184d50752 0x11743fe879b07aa 0x221c241850f120e 0x21ec0ea8355004a)))))))) (q (q (q (q (q (q (q (w 0x21e4440888b1106 0x21e2012c01b05ea 0xbd400d887b019e 0x30d40ae83ee8073) (w 0xa243f682170046 0x27744c787610ffa 0x120c22e84d109b2 0x16fc3678865152a)) (q (w 0x22643d83551106 0xa1c22989e50305 0x1d2c13780c703c2 0x1acc22e89f70ffa) (w 0xd540ba8a950906 0x21ec4418089110e 0xe41ea82f503aa 0x9600d8879004a))) (q (q (w 0x222a046c66d1031 0x2e946bf4025804a 0x3242049c6a10d3a 0x70c181864501de) (w 0x1041f140bf866e 0x31645587f51272 0x31e32280ef0db5 0x312049c4f50125)) (q (w 0x9fc47d81670626 0x6c45188af100e 0x1acc39a84830ec2 0x24042de86a2818b) (w 0x13141d2845f0b4e 0x1d2c18180e50992 0x32e35e872f0d66 0x27c075c01b10f5)))) (q (q (q (w 0x221a086c8790bda 0x3140758121911e 0x32a062c5ed021a 0xf9459740cb89fa) (w 0x206c52f86cd03fe 0x119c43d888102b6 0x4b616183d510fe 0x166400d88790d56)) (q (w 0xa5a09ac0c50263 0x1b8c36d87bd08d2 0x65c0f941378dd2 0x19ac1ec869e82ab) (w 0x24bc2ff8583048a 0x7cc778887f1ad6 0x206c07981ff02bb 0x21e416186ab06aa))) (q (q (w 0x3ac01281350b32 0x1b6a09ac3d502ea 0xc0c32280ef0676 0x4d406241858c76) (w 0x185c36640c59b32 0x14bc22d8774826b 0x2fa0c5c483101a 0x21cc49c82e50632)) (q (w 0x1acc3a587350e56 0x8345dd86a0817f 0x64c1d141979786 0x21fa0c9cbbd178e) (w 0x438141a98316 0xcec07680ef0276 0x1acc37986930eaa 0x18ec0638302839f))))) (q (q (q (q (w 0x1aac0d48880818f 0x4c4012887901d6 0x85679088aa8263 0x24a098c1311b31) (w 0x31a049c6bd0fde 0x206c59c833b049e 0x24c43e8355035a 0x1bcc43c82c301d6)) (q (w 0x1acc3b087350e96 0x4c4012810d0906 0xe9c07940939b32 0x1e6400d86ab10f2) (w 0x94098809302ea 0x1ea049cd99018a 0x316445888109aa 0x37203dc07b1101))) (q (q (w 0x32ac1a8834f03ca 0x1acc3a5890710e6 0xd4419d40c78586 0x72439086df0dee) (w 0x3b42e5866f0f8e 0x1ac44ba874b01de 0x2a5435986931076 0x222a06ec2c30036)) (q (w 0x12bc3ef4017802e 0x2a5434980dd13ee 0x21ec17a876707aa 0x37643c82c30036) (w 0x5e43d86ab002d 0x3fea076c4d50fd5 0x5d40c1845306b2 0x5c43c41318006)))) (q (q (q (w 0x32c43af40178036 0xd543b5874b0de6 0x3bc0e083028307 0x4de10081368393) (w 0xaba0f2c1830d65 0x5c6cc4217874a 0x228c01f88b6802f 0x22a210dc0930036)) (q (w 0xfc43f416b82d6 0x4b61ea812d007f 0x6c0b5809f10f5 0x1fbc096422d8bda) (w 0x21e4049801b0d7a 0x8b6355822d025b 0x22da050c0a111b1 0xcec09b423784b6))) (q (q (w 0xe0418983190672 0x1fbc0e4823703ca 0x1acc35e874b0de6 0x4d209bc2c307aa) (w 0x14bc10082770626 0x14b440d81ad0306 0x21ec16180a1111e 0x17b400d850b02d6)) (q (w 0x4b424187ad0d66 0x2f12050c6ab045a 0x229c096c775099a 0x5ae2978816826b) (w 0xef4100cbc31789 0x6c0868ae91622 0x8b600b80930142 0x4b645c812d116d)))))) (q (q (q (q (q (w 0x4b40c381351151 0x1aac00b80930036 0x1a4410d412d8142 0x804770882e8437) (w 0x6c45480270312 0x16742f68136804f 0xf54194821b004e 0x284116812d0006)) (q (w 0x5c049801b0d56 0x1de41e183f0804f 0x48443c40a18f02 0x436075810d0243) (w 0x4b612c8afb0851 0x43400b810b004d 0xfc0ae410d8126 0x1fbc1aa81ff01e6))) (q (q (w 0x5d404986bd1036 0x21e435580eb0586 0x4341ea8017004e 0x24c00b80270216) (w 0x16fc0a840179b32 0x1ec443887d099a 0x220c43c81d5018a 0x5c17a801b1116)) (q (w 0x22041368884804f 0x73a013c027002e 0x221c1aa83c9070a 0x3dac336867310f6) (w 0x1af43f7858d0ca6 0x1bbc0a983d50586 0x9c442888310f2 0x173a013c0170036)))) (q (q (q (w 0xec422403f850a 0x24e2c6888280f7 0x1cc4062c3550375 0x21ec241876100f6) (w 0x1ee43c80270036 0x21f2085c4f50379 0x1fbc161810d8efe 0x1ccc44541378d7a)) (q (w 0x22f20a8c4830ec2 0x22ec45f88b70d86 0x19ac08589f482bb 0x4dc32b865308be) (w 0x9c35e87ef0126 0x1ec0ae809f0586 0x5c00d86bf143a 0xbec026407b90f2))) (q (q (w 0x229c11383ab133a 0x13600b88ab115a 0x6c45981df0119 0xa9c0f9847e811b) (w 0x234026814f105e 0x22b445188af0c16 0x1ff43ee82f50036 0x5c35e87ef0906)) (q (w 0x1ec1ea8175004e 0x7a40e389f0804f 0x19cc3ab85a308d2 0x339409f80610cae) (w 0x22ec45e8a390452 0x1afc50e872f05ea 0x13635e87ef0586 0x23635e87ef04f1))))) (q (q (q (q (w 0xfa40e385c10eb1 0x1d5c2d188211452 0x337403083550f42 0x120c406858d0cae) (w 0xf5435f8a1d0e5e 0x221c35e87ef0586 0xf5402688851106 0x5c03d80270006)) (q (w 0x189c39e40278036 0x22f451c823b0dfa 0x1ee17a88bb117e 0x70c37e837f1955) (w 0x228a049c2c30f86 0x1acc39a801b00f6 0x1afc50e86bd0e5e 0x38203dc027002e))) (q (q (w 0x70c4f987a10846 0x22ac33888ad115e 0x1af439786b30e6a 0x9c00b86bf143a) (w 0x223c478409f80f6 0x27c03d8027002e 0x4de104881a81c3 0x6141ea41bb8586)) (q (w 0x3840c183550386 0x27c16181bb11d2 0x1d2c379802700f6 0x9e00b86b30e6a) (w 0x1ee44380dd1115 0x6b4589803f0e6d 0x9c2ce8881110e 0x5c24187dd0f5a)))) (q (q (q (w 0x16740638313063a 0xfe013887901d6 0xd5475a873101e5 0xc6c01f80c5108a) (w 0x6c43c80eb018e 0x120c3b080270b3a 0x221c48a888a807f 0x21e41aa8017110a)) (q (w 0x73c28980c8813f 0x283c33983c9070a 0xd54377815307aa 0x27c34288870586) (w 0x5c00d888501d6 0x1ea04fc03f10f2 0x9e01f80270b3a 0x142427f8d290e39))) (q (q (w 0x28a429485830b0a 0x9c442888706aa 0x6c43c809f01d6 0x120c406803f02ea) (w 0x4840754027802e 0xd8c0e2403f804e 0x122c454407b8c16 0x5c01380eb04fe)) (q (w 0x14242c3409f915e 0x31e0ba8ef108fe 0x2df413d84030921 0x27c06388b303be) (w 0x9fc58a860b085a 0xbd400d88ad115e 0xfc241880d0fba 0xfe013801701d6))))))) (q (q (q (q (q (q (w 0x5c07581371109 0x9e01f82c3004e 0xc4c1b187dd0389 0x9fc4cb88fb0906) (w 0x17c4213403f91b6 0x3c5c0a780750876 0x222c0ea864c813f 0x221c1ea88811106)) (q (w 0x306c35387be818f 0xbd406340c980e2 0x2202063c01b0072 0xe443c80c7003a) (w 0x18a40508742803b 0x29429b852f0a76 0x1a143ea867917fe 0x221c287878b035a))) (q (q (w 0x7401389070626 0x29c075887906aa 0x1a1400b8879004e 0x73a050c0eb003a) (w 0x1fcc1c286790576 0x182c3db856d0a5e 0x221c1ea83550302 0x743428881110a)) (q (w 0x3ac00b802710f2 0x704180401d8142 0x221c05288848143 0x3ac01c8685014b) (w 0x29e00b802710f2 0x1ddc3bc85c91075 0x6bc24a8e9716f2 0x16741428a0f17fe)))) (q (q (q (w 0x2e441aa80231452 0x221c4428089094e 0xbd40ea888b10f6 0x2a544c78a1d10f2) (w 0x120c3fe87610036 0x22600b80a707aa 0xaec2c183b30d25 0x283c06b852905ce)) (q (w 0x22141aa860b0d02 0x224342888710f6 0xbd400d8a95131e 0x5d400e8879004e) (w 0x7600b80a70006 0x852013c0ef0141 0x2dec2e840898ce2 0x80c13889388143))) (q (q (w 0x1d0c0278872814f 0x1b6c1bf833a809f 0x21f40778645017e 0xc0c42a863b0196) (w 0x1d2c39a81c30126 0xc6c16186b30de6 0x230c33682388127 0x23600b808c817f)) (q (w 0x9bc0ff8d9d06f1 0x27c2063c1ad1036 0x71c0df80ad00c2 0x22f409f8cab1ca2) (w 0x1b92065c0170036 0xbd441b833b0162 0x74a06bc01b0586 0x1ae420a857507fe))))) (q (q (q (q (w 0x1f2476f81c701ae 0x1d340d786f70dd2 0x4fc32b80cb03ce 0x8e445d8a390ce6) (w 0x1eb431288bd1172 0x1acc379874b0906 0x1a1435f8a1d0e5e 0x21e435e87ef0586)) (q (w 0x6c00b801d011a 0xbd443c82c3018e 0x32e0468017003a 0xe2443983610c01) (w 0x1af439784830ec2 0xc4c18c8f0881af 0x22ac0e180a701ae 0x6c45688a30ce2))) (q (q (w 0x1acc39a801d0c4a 0x29e00b86bd0e5e 0x28e43e186b70e79 0x1afc50e88bd0472) (w 0x24c0c140d78586 0x35c0dd809391d2 0x23434280cb014e 0x23600b801b0d66)) (q (w 0x208473987050275 0xeac1aa81cf0eae 0x195c026846900c2 0x26740a9813f0ca6) (w 0x6c44186ef0b1a 0x23444283d50006 0x1afc50e86bd0fde 0x23643c82c3002e)))) (q (q (q (w 0x19ac085804d10f9 0x2fc22f82f50452 0x228c51c82c30cae 0x1af43f7808d0036) (w 0x5c13c404d802e 0x7417a80c7014f 0x1fbc43c82c3009a 0x29a026c0170d7a)) (q (w 0x1fbc046801d0546 0x13602681750d7a 0x35c0dd80930501 0x1d8417a801b10f2) (w 0x13400b86b30906 0x1af43978088811b 0x2341ea804d002e 0xcec32286da8113))) (q (q (w 0x60c1aa81c30c76 0x35c0e481bb11d2 0x2341ea80890586 0x1cd43a586f3009a) (w 0x13600b801b0d66 0x21fa044c2f5019d 0x24e0c5808d8d4e 0x13407580891102)) (q (w 0x12ec69f40a790f2 0x9bc2848197041a 0x22401d81ad108a 0x21e402680a701d6) (w 0xb0401b403b803a 0x28c0358622806f 0x1c5c32180710492 0x21fc3be83eb085a)))))) (q (q (q (q (q (w 0x2ba444180fb0d4e 0x22141ea8175050e 0x5c026801d0036 0xdc19840898076) (w 0x220c17b881b197e 0x22410486b30de6 0x5c44280eb10f2 0xa1c3cc8024806f)) (q (w 0xec0ba804d0036 0x782012c01d006e 0x27aa01bc45301f6 0x199433b82910456) (w 0x3d8c26a85bd03da 0x120c3fe86250312 0x2ca201dc26f07aa 0xdc098804d93ca))) (q (q (w 0x222c253803b1102 0x6c01282f503aa 0x5c00e84830ec2 0xee075803902ea) (w 0x952044cadf0b99 0x1ef42c88011004e 0x9c413b84510dd2 0x79417b8355197e)) (q (w 0x167418e88790412 0x1acc379874b004a 0x2214075803b07aa 0x464458039002e) (w 0x299420282051d35 0xc04266826f01ca 0x174c075804f10e6 0x32f40dc86b30e96)))) (q (q (q (w 0x9400e80170b36 0x11047a540278022 0x1d0c20a872b105e 0x21bc266826f01f6) (w 0x4d40138319178a 0x4400e80eb1152 0x740758187004a 0xca2013c011004a)) (q (w 0x5c2cd80270006 0x9e00e8011004a 0x17ec1d182bf0809 0x2f146f48bed0cf6) (w 0x9400e8011002e 0x19646f44027804e 0x74013833d0b36 0x5c00882f5004a))) (q (q (w 0xc6c0d68848804f 0x2f1401cc8730a12 0x3ac008886f04de 0xee00e8025004e) (w 0x2914137803902c1 0xec2ed86a913d6 0x9400885d3002e 0xe601380eb003a)) (q (w 0xe40ba82691d9d 0x5c00880271746 0xca2008c01d004a 0x23ba00bc59b0182) (w 0x7644385bf059e 0x1ea012c59b00b9 0xd5406f402785ca 0xee00888768073))))) (q (q (q (q (w 0x1aac4428f430ac1 0x221c441888b0b7e 0xb1c541404f8076 0xf400983ab07ce) (w 0x4042be887d081a 0x27dc3d1804f10fe 0x1b043e28963152a 0x222c01d850f0f36)) (q (w 0x4e00d88791106 0x21f471a832d02c9 0x222c355888504ea 0x120c3fe888710f6) (w 0x1b043e2801b1106 0x2172027c0130076 0x15f471a80e7039a 0x20ac00980e5009e))) (q (q (w 0x1d843ee879b1992 0x221c241850f0b7e 0x220c445887910f6 0x4e01d801b04ca) (w 0x113c55685291239 0x13d4442858d03e2 0x1af43f78483101a 0x1dac0758879018a)) (q (w 0x994355801b0d66 0x1a82027c8830026 0xec27a824d0d2e 0x21fa03dc2650026) (w 0x29e43c885d0d8e 0x7344448d7f0d41 0x3fc13284f5014e 0x203437987a700f6)))) (q (q (q (w 0xec24186b30a1e 0x17a027c04f0026 0x16f418780e51c3e 0xeac3ab85a30372) (w 0x1b043e288850b1a 0x13c43e803b0d56 0x217201dc8830026 0x99443f81550d8e)) (q (w 0x120c40686b30de6 0xec009850f0f4e 0x4c062887a8027 0x1acc3b5801b10f2) (w 0x211201dc6a70027 0x734769885d01ce 0x6c43c809b10f6 0x1b3a027c6b30ed6))) (q (q (w 0x1ee44585190bb2 0x1ec04dc6dd0629 0x20ac027887d014f 0x1b042df89dd1992) (w 0x6c445887b110e 0xee01d801304ca 0x3ac34280a510f1 0x220c009803b1b32)) (q (w 0xee04d882a8027 0x16fc4cb849d0a32 0x222c441887b110e 0x13e00982650036) (w 0x239c1da85a10bc9 0x21740aa8cc51056 0x221c13f88fb06a6 0x258c07588791106))))))))) (q (q (q (q (q (q (q (q (w 0x13c36089dd12fe 0x4e00982650036 0x120c3b083550ab1 0x21dc443887b10f2) (w 0x4e009801b0022 0x4443b80831101 0x21ec05383d4809f 0x13c009801b1106)) (q (w 0x13c3ee87ca809f 0x222c44185bf0906 0xe6c08c404f8036 0xada041c01110ee) (w 0x86404183d1043a 0x4443b800303b2 0x3664009801b1622 0x16c42c581128107))) (q (q (w 0x1e407184b1074a 0x16f42e5835b00ee 0x9fc3c884bf080e 0x258c3cd85290106) (w 0x57c37d87dd12fe 0x366424186c10a1e 0x3f7400d887b10f2 0x4c1ea888109aa)) (q (w 0x15c01280c88107 0x258c008887702ea 0x15e00980030d82 0x3a94193834f08b9) (w 0x82425f860d0b96 0x25fc02b827f0f22 0x20c44286c113ba 0x4444086ef1fba)))) (q (q (q (w 0x21ec43c80131116 0x15e027859d0036 0x764137879d0f51 0xe3a041c01110ee) (w 0x27d4328835508c6 0xf5402e858b0106 0x222c0af801110ee 0x20343ee876110f6)) (q (w 0x1af43f788790906 0x4c00d804f1b32 0x63430a870e80bb 0xe3c19686890a82) (w 0xd543f68b910046 0x203402e827f094e 0x57c3b087dd0ffa 0x21e4009888b0906))) (q (q (w 0x159c043801b10f6 0x941d0402380ae 0x1a22012c01110ee 0x9fc253855506aa) (w 0x27744c78761004a 0x8c36086bf0906 0x6c43d88791116 0x3fd40ac4023809e)) (q (w 0x13c02e8cc50d82 0x8c415843b059e 0x214c44240258036 0x8c167882b004a) (w 0xc2a011c8870036 0x25dc3ec887f1196 0x220c250819f0d56 0x294c3ad402587aa))))) (q (q (q (q (w 0x1e6c01280090aee 0x21dc011839b0a1e 0x4c00d8b110022 0x245c4ad805e804b) (w 0xc242bb85bd01ca 0x16340dc85a3061e 0xeac01288850eae 0xf5444186c10f8a)) (q (w 0x4400988770046 0x206c1cc8122804b 0x128418482b905a2 0xd54507866b1a62) (w 0x2c441cd88790012 0x4443b8d99110a 0x9416c801b0026 0x21dc00d8b1101d6))) (q (q (w 0x9601180110026 0xa6c0728b1b07b9 0x143c3cd801110ee 0xc1a027c3d51106) (w 0x3e40178a8f1ea2 0x4443b817500af 0x221410487ce80bb 0x13e4418879009e)) (q (w 0x15dc07a832f1029 0x2c44377805d009e 0x4c00888770036 0x2234440404f804a) (w 0xd5477d8e4880bb 0x1afc4ba83090572 0x221451086068107 0x7fc104858b1102)))) (q (q (q (w 0xeac43c884d0b52 0x20a052c3d50036 0x1741f280a50372 0x1f14012804f01d6) (w 0x1b044ee897f12c6 0x21dc1ea88791106 0x3b1a012c0110026 0x14247558ed3094a)) (q (w 0x94027c1f30e82 0x4c01181750036 0x38ac52383a2804b 0x1c7477885091ad6) (w 0x5d400d8ae91652 0x37ba02ec0130046 0x3d400481b7056e 0xe6c1dd8295043a))) (q (q (w 0x76441981570716 0x17444380250006 0x4c43b801b1622 0x50c43f40838022) (w 0x195c031816908ce 0x162c00480db0572 0x208c74a83090aee 0x1bbc00181750776)) (q (w 0x6c5888aeb07aa 0xaca052c01110ee 0x5a40b988ff00a2 0x6d46e380db1eaa) (w 0x5d400d830b05ba 0x18c008801310ee 0x233c26980e280a3 0x184c0f78bb5103e)))))) (q (q (q (q (q (w 0x3f743c887e7097e 0x1d7c12c888100f2 0x14407280eb04fe 0x1d8437786850012) (w 0x2bac24187dd0f5a 0x81c00888771622 0x1fbc05281b9109a 0x25fc02e80250d7a)) (q (w 0x8c44383d50d82 0x6c00988790106 0x103c24280a280a3 0xe8c03488ed0092) (w 0xc2c09281b70186 0x34452980850a06 0x5d4028800701ea 0x217c57580830dde))) (q (q (w 0x2c4402e8887004a 0x4400988770036 0x3d4416e40498046 0x77407c802f061a) (w 0x4443b8175000a 0x18e0248d9880a3 0xc184865b0775 0x221c012804915d6)) (q (w 0x4443b8b1100ba 0x232012c0130036 0x21343968a1d0d16 0x221410480250372) (w 0x124041887900c6 0x174027801b110e 0x4c01181750036 0x8e1db807c8027)))) (q (q (q (w 0x96008805710ed 0x31341aa8ef717f9 0x940114049835a 0x22040088877001a) (w 0x96445801313ca 0x3524378864b10f9 0x6da027c013085a 0x9402782a9151e)) (q (w 0x3401780f91ea2 0x222c00989e51102 0x21da012c01110ee 0xbe009801101ee) (w 0x1d844068a7f0091 0xbc4f3848312be 0x220443d88791116 0x4c00d802513ca))) (q (q (w 0x21e40088038805f 0x474104801b10f6 0x9443c802f1c92 0x96009801110ee) (w 0x6c43d84bd10f1 0x6c43d80250a32 0x63c28c84bc804b 0x6c43d8879004a)) (q (w 0x22041cd800c804b 0x2794445801110ee 0x146459c402f8026 0x21e42418761005e) (w 0x25f2017c01b10f6 0xcac1a884e309ba 0x1cac42c8049864e 0x9f444588690802))))) (q (q (q (q (w 0x20ac66288810872 0x13e00d887b10f2 0x279402bc51910d1 0x21ec009802f009e) (w 0xbe00d80251056 0x4443b80fd02ad 0x27944408439023e 0x4c012882b1116)) (q (w 0xa3c0ab404f805e 0x6c43d838d04de 0x2ec008887703b2 0x9443d804f0a32) (w 0x1caa017c01b005e 0x216443984010092 0x220421c88811116 0x331443c801313ca))) (q (q (w 0x20ac43d802f04fa 0xbc02b801b004a 0x6c43d80251056 0x8e011800c804b) (w 0x2204017c19d082d 0x5243bc40238046 0x1a0c2a185410c2e 0x220c31289f51212)) (q (w 0x1b043e28a95131e 0xa0c37486bd121e 0x21dc28c80231056 0xc9c39580130022) (w 0x21e41a989070656 0x12600d888b10f6 0x366444286a702c5 0x25d43d1898f0092)))) (q (q (q (w 0x12600d8879152a 0x21ec1a984e50e55 0x9442e804910f2 0x126008801b10ee) (w 0x218c20a842f01d1 0xbc4408a7f0a72 0x9f4138882b0dd2 0x1cac4af83270656)) (q (w 0x222c00989e7120e 0x6c43c887b06a6 0x21741a989070a32 0x12443c887b004a) (w 0x13457440258036 0x222c00980230093 0x94008801b10ee 0x2c4401b871c8047))) (q (q (w 0x13e0ba80130036 0x8c02480f70025 0x6c43b8013009e 0x1ffa011c0250022) (w 0x95c38b8383008e 0x1bfc000820700ee 0x1cd41d480ad01e2 0x279c359805f0f36)) (q (w 0x2c1ea80110036 0x222c440800d09aa 0x21ec43c801110ee 0x220c011802507aa) (w 0x5f2000c1090036 0x4005c9e5005e 0x9400d887b0026 0x1c74229864e8003))))))) (q (q (q (q (q (q (w 0x4c000800d9622 0x941ea887b10f2 0x3b444540018036 0x82402583ba808f) (w 0x12600188850b36 0x12442886ab02b5 0x222c023838500a2 0x1bbc1ea887b10f2)) (q (w 0x11e00d8ae91102 0x21ec023838101d9 0x6c44583d51102 0x9c413b894a808f) (w 0x11440d582e3015e 0x7a43f840498f86 0xd441a783831d4a 0x1cd4358883b0092))) (q (q (w 0x1b92024c2090d66 0x1dc03c8723015e 0x25140e587c308a2 0x1241c283810656) (w 0x13540238e490412 0x21e444580111102 0x1cd42ce83d510f6 0x4c005801b0d66)) (q (w 0x8c012801b10f6 0x941ea800d0002 0x4c00d887910f6 0x4fc0f381048003) (w 0x1aac44289c51672 0x1f1424187ad0ec2 0x287404981a90d82 0x6c43d8879152a)))) (q (q (q (w 0x21dc2ef88451106 0x25a005c0010022 0x220427a80130362 0x18fa005c0010016) (w 0x168c0dc85bd0056 0x1aac44289c50eae 0x62c0d6887f04de 0x1f1400d887b10f2)) (q (w 0x21e404980130d82 0x4a2006c01b10f6 0x1f0c3ab802380c2 0x22144e28233004b) (w 0x6b443f82710d56 0x21ec43c818b06aa 0x3400d8a95143a 0x21f4441800119ba))) (q (q (w 0x17bc2d3402b8016 0x2ce4081824f099e 0xac0d6803900a6 0x4c3128011001a) (w 0x3374441887b10f2 0x120c3d6876110fa 0x2c36087c50036 0x254c0a5400d8002)) (q (w 0x15dc17480088057 0x169c4e281b90042 0x9bc01585bd0b46 0x6c43d8879035a) (w 0x1f1443e8cdd1106 0x34440800b0d82 0x4009801110ee 0x21740aa882a8043))))) (q (q (q (q (w 0x4cc38b81ad0116 0x22143df887f0efa 0x21e40108d990d4e 0x203443e888310f6) (w 0x1e8c35986f30906 0x400d800b152a 0x92010c00d1102 0x21fc3558885138a)) (q (w 0x217442286c70e32 0x9c44158155005e 0x4c1aa81ad1976 0x3374441887b10f2) (w 0x120c406876110fa 0x28743d186b30de6 0x400d800b152a 0x96010800d1102))) (q (q (w 0x93c38c85930b51 0x211413882770412 0x1f3401781ad0072 0x344408021004a) (w 0x120c36087610f8a 0x220c005887d19ba 0x4400d887910f6 0x61c009400b8026)) (q (w 0x21ec43c80010016 0x23343d4400d8036 0x23446cc81d9057e 0x1a9c0b5887e8043) (w 0x34d453284531102 0x8241aa88111056 0x3472488d10042 0x2c43b887910f6)))) (q (q (q (w 0x400980110036 0x3d7c64c803c8017 0x5d419286ab0012 0x4443b839b0006) (w 0xc3a006c01301f6 0x1d5c17081b91ebe 0x2ba4006888500e6 0x6c02782a30dde)) (q (w 0x21dc00181750026 0x337444180010022 0x3baa006c00b07aa 0xc43f803d0e7e) (w 0xd544408483101a 0x8600d887b10f2 0x8cc09f80230f85 0x1aac44289c50eae))) (q (q (w 0x21ec43c83550042 0x2a5450e8cdd1106 0x400583d50036 0x400982a3001a) (w 0x5ca006c00b02ea 0x2f0c61780db00d6 0x3c1c5e288d504d2 0x5d400d8b110dde)) (q (w 0x4c00685d30016 0xca42cd8b7f0002 0x42e9800b0006 0x2ba2006c013001a) (w 0x5d4009801b0546 0x1a9c037816e8043 0x7f40db40239b32 0x3662012c8d100aa)))))) (q (q (q (q (q (w 0x2c0008021001a 0x3bac23082ca8073 0x1f0c05786a710fe 0x203401c888508a2) (w 0x21ec440848306aa 0x83422580250046 0x1e645888879032e 0x21dc010800d050e)) (q (w 0x1a14005817507aa 0x4c008801b0002 0x2552005c3350003 0x227447a852b13f6) (w 0x2006c4830ffa 0xb3400040118d5e 0x6e16980008027 0x2010c3690001))) (q (q (w 0x1ab4000402386de 0xe60f18000804b 0x2023c1450001 0xd2400040498282) (w 0x13e1b680008097 0x2028c13d0001 0x2c16440538696 0x15e499800080ab)) (q (w 0x202ec3450001 0x7dc0004035806a 0x1861b5800080bf 0x2031c3470001) (w 0xd0c000406985aa 0x1be1b8800080d7 0x1ca203bcbef0001 0xad400040798016)))) (q (q (q (w 0x20e687800080fb 0xbe2042ccdb0001 0x349c000408b8016 0x24e1778000811b) (w 0x204bce050001 0x2c5eb40a39526 0x29e63a8000814b 0x2057c00b0425)) (q (w 0x17f400040bb9a7a 0x3060058138817f 0x2061cf1b0001 0xcfc00040c59b4a) (w 0x1960328000818f 0x2064c3970001 0x344c00040918122 0x33e09780008197))) (q (q (w 0x2068c00b021d 0x26400040d78772 0x2e00580d88133 0x206cc2250001) (w 0xdcc00040db86ae 0x37657e80648003 0x37e48a8733113d 0x38608d894d1135)) (q (w 0x38e0c881951049 0x39643b86d310f5 0x36606c800b10f5 0x26604c837713d5) (w 0x3674073c0a707c1 0x24457440e98ef6 0x124028800881d7 0xd400080d68093))))) (q (q (q (q (w 0x11423280d08003 0x69c36282310162 0x354405b852d0be6 0x221443f89c50f7e) (w 0x1e9c24187ad1106 0x9436087d30a1e 0x15c06c88810022 0x2c63b3816480a3)) (q (w 0x221206fc0df041d 0x3b644388830f9e 0x183a078c02503fe 0xd3400d82f301aa) (w 0x1cac0db8e7501a6 0xd4137896f0e36 0x34e241876100be 0x21fa06ac86b0725))) (q (q (w 0x2de4418885016e 0x940ff86c10fa6 0x9414c40f38022 0x1b0c44b40f580a2) (w 0x1ea413786d31136 0xae42b280e10372 0x3406f834d00a6 0x1f4c3f780f502ba)) (q (w 0x1af43b0874b0f8a 0x9424186b30d82 0x3607980cf0022 0x39206fc77b0131) (w 0x3406f809904de 0x3601280f3019e 0x231a04cc0e51115 0x37e442887f0aaa)))) (q (q (q (w 0x2272006c00d00ad 0x222a070c8a107fa 0x1ff402882990162 0x1d3a058c0250906) (w 0x10403983cd085a 0x11ac304823101a2 0x17cc294840708ca 0x2dc0d389c50a42)) (q (w 0x220c442887f0f7e 0x1b043d387d30162 0x14400880250a1e 0x3602b800d0256) (w 0x5d4028855d0531 0x592020c025001a 0x1ff443b815d063a 0x2c636087d30906))) (q (q (w 0x5d401b804d0e39 0x4401280b0806f 0x340208037019e 0x24400e400d80a2) (w 0x15a00ec8831116 0x1cc441400d801a 0x16b424d8aaa8083 0x1a52026c4f508fa)) (q (w 0x2a241cf86a107a6 0x13602084f5009a 0x44012800d00a2 0x20b44b5400d80ae) (w 0x37f4422407390e2 0xd341078907065a 0x15a058c01900a6 0x3f424b40d181e2)))))))) (q (q (q (q (q (w 0x39619688450736 0x1ea40eb8305092d 0x1a4072887304de 0x57406780030162) (w 0x6402b86c10fa6 0x4406880570082 0x132058c00d004a 0x2c402b804d8022)) (q (w 0x2da058c02500a2 0x1f4c0ff80b78022 0x34601280570d82 0xd34395826f0129) (w 0x2304294891e812b 0xfe421687b9073e 0x24a424b860900e2 0x75c18282ff0102))) (q (q (w 0x4c03480c9057e 0x4443d809500a6 0x9406880cf0642 0x2c402b8019006e) (w 0x2912038c00d00a2 0x2d432182f30cfe 0x174032830b043e 0x40db801f00c6)) (q (w 0x3406e8051006a 0x114c06181a28003 0x37f44938a891d9e 0x37400c84f50362) (w 0x4029800d00a2 0x9402080b100e2 0x160202ec01100ae 0x18d451983a31986)))) (q (q (q (w 0xac004824b0c3a 0x1ac0eb8ecd1252 0x1a406482bf012e 0x374000805d0026) (w 0x3402880b100e2 0x1f2015c04b0003 0x21ca025c3111c4e 0x125c13780fd0a32)) (q (w 0xac000800d05ae 0x10402ec001028e 0x574000804b03ae 0x9436087d30022) (w 0x6400e800d0032 0x9400684830fba 0x18e4fa84a2803b 0x3400c801d0572))) (q (q (w 0x21f200ec057004a 0x222c4e285ab00ba 0x75c441887b10fe 0x15c000804b0022) (w 0x9400c801d006e 0xb5a025c051001a 0x12c0098069057e 0x4006802b003a)) (q (w 0x15c0288025009a 0x7fc00880de8003 0x36a009c025001b 0x29c10781510186) (w 0x15c1a6808f01c2 0x940098053017e 0x38c4f0401d8002 0xae44081fb0aea))))) (q (q (q (w 0xb443b866305f9 0x35414e83950056 0x1d2c287895f0572 0x24c0db402b8d66) (w 0x1ac008802b0036 0x166c5c181b9003a 0x4c00083cf004a 0xae00e806b0c6e)) (q (w 0xbf2016c21d00fd 0x2e0c0dc887703aa 0xac00e82b90002 0x94359874b0b36) (w 0xb6c01689768057 0xac0d981d1098e 0x15c009801d0002 0x47ec80e68027))) (q (q (w 0x24f200ec0390026 0xd424180d30ffa 0x166c000834101ae 0x21ec18e866d0072) (w 0x21dc445801d0026 0xc744a489548057 0x16f4445887710f6 0x7c2eb802b157e)) (q (w 0xe42cd80130002 0xdc075401d803a 0x7400fc1750aba 0x14d44f6401d8026) (w 0x75443f89f510ba 0xd3405380c310f6 0x4c1c380530022 0x15c01d0002)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1884206),(1,1761313),(5,15033966638),(6,16108044459),(7,517972787932028935),(8,219),(9,1117024661198290990),(11,9187564044875917434995),(12,1581239),(13,12148170899),(14,9150404809710698913838),(15,16173613089),(16,12953559221),(17,12685058205),(18,235),(19,7464223873909345674026512506363952),(21,74960116232675242893754400),(23,132506251894929),(24,67707889543612267550670896),(25,132503030833198),(26,11611234350),(28,15771983918),(29,15100747792),(30,1035947775424880728),(31,34156139360236095259664416),(32,1053968771273375859),(35,14698127515),(36,10537361542),(39,12953559197),(41,103366039781530),(42,1378131176279400466),(43,114),(44,13355951674954057572367),(45,544997684231667760),(47,11476754478),(48,12953559213),(49,9150639029329465335858),(50,16711606438),(55,12684992669),(57,104580717175516689578254362),(59,12953452717),(60,1697298636805591089158),(61,9150269669832617812033),(65,6936795525814429106327),(66,6936795525814429106322),(68,33853797224871844670578728),(69,168229104672791),(70,15571148966),(71,1040455770146414638),(72,9731162145),(73,12953428014),(75,100617327837352),(76,1116998272918356000),(77,15100747921),(78,14315218372491141832736),(79,911224825362320089968539983889),(80,36271907132028932963270696),(81,12953297049),(82,1918668573440794230794),(83,12953559208),(85,1121523315305406631),(87,91284894117780385517895718),(91,1630431723404550186),(93,15033966781),(95,227),(96,126115634181390342),(97,12684951709),(98,12953321617),(99,136905372786857),(100,8892154900677513232430),(101,12953493664),(102,891425033308082321392344514600),(108,15032762401),(109,85766269419553),(111,131957100593194),(115,132504104534062),(116,1121528814071455790),(118,1080992568865349674),(120,131956831772787),(125,132503030603822),(134,111834272426527470155358258),(136,123160135155913),(138,1837662170134618144),(139,123159932698656),(141,108203325485551235583762470),(147,1020135438158608871161908690969),(150,827035228664883612133678768142),(166,1693481567559557236),(170,136904298438801),(173,15034171485),(175,544997682218278945),(179,11806425149669825126432),(187,85772108693537),(188,616566985868115293249096302707),(189,72543814300093263236571224),(191,544998782669348889),(201,9187564042676088791244),(205,1080943082318782511),(211,1558374120105402394),(215,222104838832168),(226,7464223873909382567510261274902572),(236,127005875298350),(237,127004801294382),(243,1612345298024603689),(245,297139765346468063435406311456),(250,123709890822259),(261,32340684347767820887670790),(264,1085491219952836761),(267,8523413675634149875759),(272,103915459821614),(273,9187491979032991629457),(282,117659959230487),(288,8117436682278578372756),(289,9187532518026707312687),(291,8265010628270916116512),(297,75262753529471965063405583),(302,8855306442478382612527),(303,1085491218207735953),(305,131956429504544),(309,8560329705972183662639),(313,58829979230234),(326,131951059542065),(337,136905372737696),(359,131954281414705),(363,792727003308638254),(365,819754100241612915),(399,869289846577012782),(404,1121528813870399702),(408,463901001343385614),(414,75264524655623515695136815),(416,1040455773166034990),(435,1085491220019945625),(442,7932924208294592069678),(451,1085494515199189038),(452,1441187618913452064),(453,127005875388462),(455,63145794518835847095676069033602940976),(470,123157450194977),(474,91280983579209279060885518),(477,1040455773099180166),(479,75264524655623515695046702),(480,4243233078744349106190),(490,704545),(495,8154379702874804502676),(502,1121520016703504534),(522,53332488683552),(533,183623408467982),(536,224307956056145),(555,16711917781),(577,413),(590,62129386676241),(592,79724190720046),(601,1540279456911474710),(602,106114684493969),(627,8634085085595334041626),(647,428),(652,136349642924089),(654,1040455772025577518),(670,123155504037921),(682,16108044397),(685,63778184716348),(693,34760196392147388622708762),(698,1585320401323032608),(702,12618608894192758186006),(703,13208985781440458014807),(717,15705333875),(739,13208413748962376736809),(748,136349643120727),(750,1085491218744877209),(770,8043483056850581782560),(792,1657386792527724592),(796,134704402956403),(798,9187523502031762809013),(818,1693419988130136120),(820,1693419988130267224),(830,1693419988130267192),(839,208914994659388),(857,432),(862,420),(863,416),(864,424),(872,12987052816778589241376),(873,544971292731113504),(885,128657490935890),(887,123158188490785),(888,544988887064903712),(891,216057524879400),(904,3350817),(914,164380478373928),(917,35738154827808),(919,3449191),(921,11806461178467179749408),(922,3547439),(925,3186995),(928,105563586494497),(930,3449143),(933,3547447),(935,58829979648014),(939,517972787932479526),(947,105565331071033),(949,3547457),(950,218258695880776),(952,1040450275608043655),(963,1121528813870252205),(965,3514703),(967,63779392733266),(968,13577312604388260847663),(970,15975704609030874193934),(972,1121528813467205789),(973,3514711),(976,1630365194696540234),(979,3514715),(980,96768433111086),(984,50032745693198),(987,62129588371516),(991,15705260107),(994,3481959),(1001,3481963),(1003,797193762584780814),(1008,35737349390365),(1013,66528171720760),(1015,3449203),(1018,463901001410535438),(1020,9187491979582747443345),(1024,74962256293718160435380270),(1026,36574175444396339576037408),(1028,12766200861174300074010),(1044,277330306866150151540777033775),(1049,127005875372078),(1052,12322934006825852723217),(1054,1080943082922696719),(1057,11806780984072058822688),(1059,85768417181728),(1064,66528171753532),(1065,62129588011025),(1069,123155772473377),(1081,35737886392352),(1096,1121520015226773657),(1100,67707852753721205614714937),(1114,58830449360938),(1124,111230362982079015997546604),(1130,136904768389235),(1134,136904768675864),(1139,1657456613932204080),(1149,508942496047685664),(1152,63779392602162),(1158,1711431637659377756),(1162,544998784414605372),(1164,950359589014364275),(1170,702628070041542716),(1176,1013428126611669137),(1180,11142297321521979711530),(1196,292766964819165209),(1199,3514721),(1200,13872496542212252172313),(1202,517973337956999210),(1211,93469629595694),(1212,106114483224721),(1215,3481903),(1224,136905573982361),(1227,508942495779250208),(1240,1121520015226699929),(1250,128650578813027),(1264,123159933321309),(1266,132506251927705),(1269,1085496168627437740),(1272,1918659564040838266886),(1273,13208332681418425950255),(1274,16643956851),(1288,1711431637323751453),(1293,62129588412464),(1294,3416427),(1323,53331682918429),(1342,1085494518957400233),(1343,1585333595798052896),(1344,106114214789265),(1352,544998782937825309),(1361,1842038772410589241),(1362,123708011675801),(1370,11142342363015744405542),(1371,13208413754460270772294),(1374,114856217986605281734123580),(1428,105563586428961),(1441,9187564043226314358984),(1465,132504104444049),(1489,1085496168560730313),(1502,136903762043084),(1506,136905372786904),(1524,132502963200081),(1533,1666395090622799925),(1549,1504264404458881038),(1554,1121528813870399686),(1559,136904768463029),(1565,972895730300936330),(1572,1657386790648651824),(1574,1441218405574549536),(1606,1035946125889290374),(1608,6125438744705404038538038238920710),(1627,127008760782983),(1634,9664061455),(1636,1657386792259166225),(1646,15435751495),(1676,1013429776415981724),(1690,132503232192657),(1697,1085473625686147088),(1701,9039918025895102906524),(1739,1085491219280551951),(1775,106113677393936),(1780,136905574195431),(1812,10469744731),(1813,16711819465),(1820,131951059410991),(1859,222657614946376),(1877,136905574064281),(1885,1396207697397170198),(1912,1121520016233332893),(1915,29319882544347378251866159),(1924,7261399777570449922909246547361830),(1937,1121528813870096557),(1979,108203104088588605979025455),(1983,15975961310911032246286),(2025,106113610784913),(2028,1085496168560468137),(2030,16106922065),(2035,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4009838701cd 0x6e43d4402d803a 0x1b4c3a5826f05fa 0x21dc445831d0d66) (w 0xac01682b910f6 0x15c009801f003a 0xd04024885c8027 0x21fc404887d04e6)) (q (w 0x4428787a7110a 0x4ac00080250b36 0x24459440138026 0x4e0098056803b) (w 0x2fc4008fe71065 0xeea00fc0010026 0x25c187802906ea 0x17c2cd8a7d0a3a))) (q (q (w 0x7c0ec8039006a 0xe2a014c0010026 0x7c0ec80290192 0x4e02b80010026) (w 0x2172006c0390019 0x24c167887b0fc2 0xa60618084803f 0x5c429484151101)) (q (w 0x13d4266806d0057 0x1bc00984c5177a 0x11407780c0805b 0x21dc06f88090606) (w 0x143c35987a70e96 0xb443e83bb0372 0x20c15c89190172 0x2a40db806f00a6)))) (q (q (q (w 0x942cd808f0052 0x44006800102a6 0xb600882628053 0x88439584a10519) (w 0x29c1bd887b0012 0x2ac61d4035869a 0x1c0db823f0f52 0x42cd808f006a)) (q (w 0xfb2003c01309ea 0x1c02980831232 0xa40068013005a 0x26c4224007804a) (w 0x18443d801f12b2 0x21dc029834d04c6 0x23c0088029036e 0x3400080250b36))) (q (q (w 0x20240228078803f 0xc0c05480ef01be 0x8ac00f82b905b6 0x21f41dd81b9036e) (w 0x1acc00387a70e96 0x166c04788770a1e 0x440068001004a 0x13d4033802a800f)) (q (w 0x1a742668009177a 0x142413140098026 0xeec0dc8303046a 0x21dc359874b0012) (w 0x6c17582ed0d3a 0x4c01180530572 0x1c05f80110002 0x5ec44c4009801a))))) (q (q (q (q (w 0x7e266899109ea 0x202414280450149 0x7c43e888701be 0x1a7439583890632) (w 0xd3401082f110f6 0x143c3d3887705be 0x3aea00fc6b30ed6 0x13d475583bb046a)) (q (w 0xae4176869d04c6 0x1acc3a5801f00a6 0x2401280bf10ee 0x40098011000e) (w 0x14d40d34007801a 0x1e9c004c87f10ba 0x4ac01280490a1e 0x32da003c0070022))) (q (q (w 0x7e0ed8977017e 0x21ec16783130389 0xc7c44380910aaa 0x30c02982b905fa) (w 0x1d2c0dc887702ea 0x8ac24187dd0d66 0x2e00586ee8053 0x25e40538aa502ed)) (q (w 0xa4005801d02ea 0x166c04783bb036e 0xc342859d004a 0x4c006801f000e) (w 0x1cc43f401d8002 0x9428787a70092 0xf5400e812b0022 0x4006801f000e)))) (q (q (q (w 0x3642a883de803b 0xc0c083816d046a 0x14c15c801b05d6 0x6e443b81750046) (w 0x42cd80030776 0x21ec359874b01b6 0x1c0ba801d0196 0x94000800d003e)) (q (w 0x14246a58eaa8037 0x44024800b0e82 0x5d400e80cb0036 0x4c006801f000e) (w 0xb5a003c0570002 0x2d0c0bc8083017a 0x1e1c79180331c56 0x166c1df80c7036e))) (q (q (w 0x2e000802500ae 0x139a006c2ed1bd1 0xc41d689e10c0a 0x14c0958049002e) (w 0x2f1407d84cd001a 0x30bc4f580e904de 0xefc0ed800b036a 0x942cd8011011a)) (q (w 0x4c00380570ba6 0x76403240078002 0x60008013000e 0x235a003cabd1109) (w 0x2362005c915124a 0x2174445800b1522 0x102005c34d009e 0x20c48c8005191a)))))) (q (q (q (q (q (w 0x440058053010a 0x1a002c0f1004a 0xd340db8a810342 0x1e4438061009e) (w 0x1da005c2ab0725 0x1c00581b7054a 0x440128483101a 0x1edc29a887e800f)) (q (w 0x13c1a6885d110a 0x7e446a400b910e 0x18e434d400d8726 0x66408884570bce) (w 0x2322009c25d0482 0x2784305890d0cd6 0xe5200bcaa5110a 0xfb4086401b834a))) (q (q (w 0x6e35e87ef0036 0x20f444f87d711d5 0x4c00d801700ee 0x246405c800d036e) (w 0x14c04280830572 0x203400880070016 0x1401284830fba 0x1643d800101e2)) (q (w 0x1e04280a91921 0x59c1178725015d 0x220c43b81c31272 0x1b044bf87610bda) (w 0x9fc47d899705ca 0x2e0008483000a 0x59c0ff800f000d 0x22140e189390fea)))) (q (q (q (w 0xb94005888310ee 0x23ec4cb827f069a 0x1b043b0897f000a 0x1644380010906) (w 0x22140e18cdd0ead 0x4003c0251106 0x14005c87707aa 0x19941e58088800b)) (q (w 0x1d843fe87330cfa 0xc5c17e400d863a 0x10c4f84013857a 0x259445a800f0c22) (w 0xebc10540178662 0x194c00982c5002e 0x27140e185c713e6 0x220c4fa888b110a))) (q (q (w 0x1fbc3a286c10f8a 0x21dc009c0010d7a 0x80c0504017804a 0x6e3fa833103da) (w 0x112c6cb8193022d 0x21f42f986090c8e 0x337469a8423083e 0xf145fd801b198a)) (q (w 0x27147bb89f30b7a 0x1f4c3f78883110a 0x9436086bd0f8a 0x5c34286250002) (w 0x21da002c877000a 0x400283d5000e 0x9bc12987f4800b 0x195a003c0210726))))) (q (q (q (q (w 0x82c1628303015a 0x9fc55a87f5001e 0x170c445800710f6 0x27140e18f770236) (w 0xb7c4418887110a 0x1d1436087c512fe 0x9443b86bd0fde 0xe4a003c0050002)) (q (w 0x5e158800f8042 0x76439831b11b9 0x337400b887d10f6 0x3ddc3ab85bd198a) (w 0x1f1400287f5110a 0x444181c30d82 0x5e00380250026 0x21ec13b82711e11))) (q (q (w 0x5c137800f138a 0x1416f80130d0a 0x1b043e280070c4a 0x444181c3004a) (w 0x32002c00b10ee 0x377c49840078cda 0x82a005c0871102 0x171c329800d858a)) (q (w 0x2fec198801b0cda 0x1d5c1e286bd0fde 0x1b043e28f770386 0xec40068302801f) (w 0x70c3ab887d046a 0x2c7438574801b 0x9bc31584b5001a 0x257c35987f51efe)))) (q (q (q (w 0x1d5c1e287450a1e 0x3b410181af0386 0x1af43f789c517f6 0x22147bb88870b86) (w 0x220c01286c10f8a 0x2dcc423400d8002 0x3c662841f0016 0x70c3ab83af0c4a)) (q (w 0x16400640138002 0x337443e8013110e 0x1d5c4e286c10fa6 0x220c0e18025110a) (w 0x54180400d8002 0x1d1400d800f0ece 0xf1435e87ef17f6 0x1f147bb81c30eae))) (q (q (w 0x7404c400f8d82 0x108c43e85f904a2 0x1f4c312800f19ba 0x1f147bb85bd138a) (w 0x70c44287570d82 0x1fd2007c87b1106 0x221c13f87a10846 0x1d5c006887b001e)) (q (w 0x220c44289c50386 0x401286c10fa6 0x3f74368400d90ee 0x4e0d080c4801f) (w 0x21ec04c8277000d 0x7d2003c88b0906 0x220200ac3670bba 0x2c41540178026))))))) (q (q (q (q (q (q (w 0x21fc3df88391836 0x214a005c8850002 0x6e443882b1c72 0x143c3c580110015) (w 0x14a43fc400b910e 0x98c23381a10dd6 0x4442801b10fe 0x76005887d0022)) (q (w 0x2c43e800f002d 0x21ec00d801d1116 0x16744438555007e 0x4287895f001a) (w 0x85a005c025110a 0x133421588450ee2 0x19f433487bf0646 0x3e13585bd0022))) (q (q (w 0x1bc421c82471a85 0x5e10880bb1102 0x119c37580a31c51 0x5fc422801710fe) (w 0x222c7ec800f10fa 0x189419e800713ea 0x166c006859d0016 0x120c3fe850f0f16)) (q (w 0xb2005c0250002 0x377c062400f8ace 0x155401f887b001e 0x94006859d110e) (w 0x40058075198a 0x28445f48a56801f 0x97a00bc483101a 0x217400b88811bbe)))) (q (q (q (w 0x1c4fa82b116e6 0x1d40078625067a 0x942cd800b198a 0x21dc006859d0002) (w 0x6e466283b4800f 0x64000806502aa 0x23ec3ee80268017 0x7aa006c483132e)) (q (w 0x9fc4408fdd100a 0x221c003801910f6 0x32007c59d0002 0x9fc01288850d0a) (w 0x4443801910f6 0xea006c0070b3a 0x1e2c3ee8519013e 0x143c24189970e6a))) (q (q (w 0x2214007800d0d66 0x1c00c887b004a 0x2202006c001110e 0x9fc4218a1b02aa) (w 0x3e000801910f6 0x21f420f80fd0f29 0x14642bf8ab700b6 0x27c415800f1116)) (q (w 0x1dac39a87dd0e5e 0x120c35e89970f16 0x220c287858d0d66 0x221c442827f001a) (w 0x64000802510f6 0x1f24066400d800e 0x79c007c6f700ca 0x1cac439836306c2))))) (q (q (q (q (w 0x5e35e872f0d0a 0x19f41bf8ef710a1 0x143c4af8a7f1052 0x1dac62684830ffa) (w 0x235200ec66d0d66 0x2fc61283290c7a 0x7e003800d0ba6 0x743958aa310e5)) (q (w 0x76287895f022a 0xe942c0814d0b61 0x863a787b1085a 0xbc2c081271089) (w 0x1efc0108cc51b2e 0x166c44281f510fe 0x22040128ba30022 0x27d424187fd003a))) (q (q (w 0x18942ce801f1116 0x1c00c887b001a 0x145c1e0401d8002 0x7e442801110fe) (w 0x241e0815502b5 0x1e3c00f801110fe 0x20ac28787a7110a 0x220c4e2801704fa)) (q (w 0x343128025003a 0x1c00c887b0002 0x1a14339800e8013 0x9dc13886bd0e5e) (w 0x94405b400f802e 0x287400b800f0012 0x189401289c50d7e 0x1c00c887b001a)))) (q (q (q (w 0x2600e88830002 0x2cc02a873b0139 0x19b462680630f1e 0x9435989c50ed6) (w 0x7444180091116 0x6417a800110f6 0x25e40db4007800e 0x972004c17510b6)) (q (w 0x411181771122 0x2c443400d82ea 0x1e4401285548017 0x21ec00084830fba) (w 0x2212007c8871102 0x15ac01e4017804a 0xc095804710fe 0x1d5c00b401d87aa))) (q (q (w 0xca200fc0650372 0x27d42ad4021817e 0x1fac1c0801110fe 0xc010888b09aa) (w 0x1c440887b07aa 0x4401e400f801e 0x1400f888b09aa 0x22040018cdd003a)) (q (w 0xf5400788830dde 0x26c5944005800e 0x10b4096400f8e82 0x5547788cc511ce) (w 0x9fc0028175001e 0x1cd4287878b10f6 0x221c24187dd0d66 0xe3a00ec0070002)))))) (q (q (q (q (w 0x27d41b2868f0a82 0x1dac43d827f10ba 0x120c40687dd0d66 0x258200fc88b0002) (w 0x8644588450a32 0x1c343b684311891 0x22c25940238e22 0x134423187eb1202)) (q (w 0x1e6c385873b0046 0x8e24187dd0a1e 0x1d421d812d1991 0x840848023031a) (w 0x57c00f815313ea 0x142b3801d1116 0x143c3c5887b04fe 0x1ff43ee86b30e6a))) (q (q (w 0xf5400088870906 0x66c43b401d800e 0x400781550016 0x27d4011818c8017) (w 0x42424e801f02a6 0x222c03d85bf02be 0x9fc00285670016 0x221c359873510f6)) (q (w 0x220c00383d50002 0x17643f5400b803a 0x1e644f2888b0a32 0x21ec002800b001e) (w 0x1600383d502ea 0x32c42d8a810011 0x28c29e400982ea 0x260ba80091fa6)))) (q (q (q (w 0x5dc68c81f50ff1 0x2415189b1001a 0x2e0038175000a 0x18c401282430af9) (w 0x3bc40088e39085a 0x1e6c3ee800b1fa6 0x221c11a850f0906 0x640ba82a31362)) (q (w 0x400380090006 0x6c00b4003800a 0x400380090026 0x540044001800a) (w 0x60008007000a 0x222c000817f1089 0x1400c88770006 0x2b800707aa))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h92 h95 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3860,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1025,(R u34 Z1910 34),Z2736⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z3972 u15 15) u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1192,(R Z2111 u97 97),(R (R Z3012 u114 114) u126 126)⟩,⟨Z558,(R (R Z1366 u31 31) u59 59),Z2262,Z3445⟩,⟨Z793,Z1618,(R (R Z2482 u111 111) u128 128),Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,(R u39 Z1969 39),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,Z1217,(R u98 Z2157 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z613,Z1403,(R Z2302 u61 61),Z3500⟩,⟨Z823,(R u98 Z1739 98),Z2604,Z3733⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3916,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1114 82),Z2029,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z447 65),Z4076,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,(R (R Z2217 u111 111) u123 123),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z652,Z1478,(R u62 Z2348 62),Z3572⟩,⟨Z934,(R u34 Z1800 34),Z2653,Z3786⟩⟩,⟨⟨⟨Z262,Z3945,Z262,Z262⟩,Z1167,Z2065,Z2947⟩,⟨⟨(R Z509 u66 66),Z4136,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1290 18),Z2239,Z3321⟩,⟨Z710,(R u62 Z1513 62),(R u63 Z2394 63),Z3614⟩,⟨(R Z966 u81 81),(R u98 Z1841 98),Z2691,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3866,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1038,(R u98 Z1932 98),Z2753⟩,⟨⟨Z362,(R (R Z3978 u15 15) u79 79),Z362,Z362⟩,Z1200,(R Z2116 u97 97),Z3086⟩,⟨Z565,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2268,Z3458⟩,⟨Z797,(R Z1629 u31 31),(R Z2487 u128 128),Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1074 u81 81),(R (R u39 Z1983 39) u55 55),Z2875⟩,⟨⟨Z406,Z4056,Z406,Z406⟩,Z1224,(R u98 Z2163 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z617 u92 92),Z1410,Z2329,Z3524⟩,⟨(R Z828 u79 79),(R u39 Z1752 39),(R (R Z2620 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3924,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),Z2052,Z2912⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,(R Z1256 u17 17),(R (R Z2221 u111 111) u123 123),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z664,(R u125 Z1493 125),Z2359,Z3578⟩,⟨(R Z940 u17 17),(R u34 Z1811 34),Z2664,Z3794⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,(R (R Z1179 u95 95) u119 119),Z2080,(R Z2962 u123 123)⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,(R u82 Z1319 82),Z2243,Z3328⟩,⟨Z718,Z1527,Z2446,Z3618⟩,⟨(R u18 Z974 18),(R u39 Z1855 39),(R Z2697 u114 114),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1046 u17 17),(R u98 Z1943 98),(R u62 Z2762 62)⟩,⟨⟨Z383,Z4032,Z383,Z383⟩,Z1205,(R u34 Z2128 34),(R Z3093 u59 59)⟩,⟨Z592,(R (R Z1393 u95 95) u123 123),Z2275,Z3475⟩,⟨Z815,(R (R Z1653 u92 92) u95 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3706⟩⟩,⟨⟨⟨Z176,Z3903,Z176,Z176⟩,(R u18 Z1083 18),(R u39 Z2014 39),(R Z2883 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1228,(R Z2191 u59 59),(R (R u125 Z3175 125) u126 126)⟩,⟨Z626,Z1415,Z2333,Z3540⟩,⟨(R u82 Z906 82),Z1766,(R (R Z2641 u119 119) u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3931,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1132,Z2056,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,Z1265,Z2226,(R u63 Z3270 63)⟩,⟨(R Z670 u79 79),Z1502,Z2370,Z3586⟩,⟨Z950,(R u98 Z1827 98),(R Z2673 u50 50),Z3803⟩⟩,⟨⟨⟨Z300,Z3958,Z300,Z300⟩,Z1184,(R Z2089 u33 33),(R u62 Z2971 62)⟩,⟨⟨(R Z533 u15 15),Z4158,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u82 Z1332 82),Z2253,Z3337⟩,⟨Z722,Z1534,Z2456,Z3633⟩,⟨(R u82 Z997 82),(R Z1877 u33 33),Z2710,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1053,(R u98 Z1950 98),Z2782⟩,⟨⟨Z398,Z4041,Z398,Z398⟩,Z1213,(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z600,Z1399,Z2294,Z3493⟩,⟨Z819,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3721⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3912,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R u39 Z2020 39),Z2901⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,Z2198,(R u62 Z3196 62)⟩,⟨(R Z639 u15 15),(R (R Z1469 u31 31) u61 61),Z2342,Z3547⟩,⟨Z917,Z1792,(R (R Z2645 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2060 u103 103),(R u125 Z2943 125)⟩,⟨⟨Z492,Z4129,Z492,Z492⟩,Z1277,Z2231,(R u63 Z3274 63)⟩,⟨Z694,(R u62 Z1507 62),(R Z2380 u126 126),Z3594⟩,⟨Z961,(R u98 Z1837 98),Z2681,Z3816⟩⟩,⟨⟨⟨(R u39 Z319 39),(R (R Z3965 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,Z1188,Z2102,(R Z2989 u50 50)⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,Z1344,Z2257,Z3397⟩,⟨Z789,(R Z1551 u126 126),Z2472,Z3641⟩,⟨(R u82 Z1009 82),(R (R Z1901 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,(R u34 Z1916 34),(R u125 Z2743 125)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z3975 u15 15) u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1196,(R Z2112 u97 97),(R (R Z3016 u114 114) u126 126)⟩,⟨(R Z559 u79 79),(R (R Z1367 u31 31) u59 59),Z2265,Z3446⟩,⟨Z794,Z1620,(R (R Z2484 u111 111) u128 128),Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,(R u39 Z1971 39),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z403,Z4050,Z403,Z403⟩,Z1218,(R u98 Z2158 98),(R (R Z3123 u92 92) u128 128)⟩,⟨(R Z614 u92 92),Z1404,(R u125 Z2308 125),Z3505⟩,⟨(R Z824 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3735⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3918,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),Z2030,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4077,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,(R Z2218 u111 111),(R u63 Z3235 63)⟩,⟨Z653,(R u125 Z1480 125),(R u62 Z2349 62),Z3574⟩,⟨Z935,(R u34 Z1801 34),Z2654,Z3787⟩⟩,⟨⟨⟨Z275,Z3946,Z275,Z275⟩,(R Z1176 u95 95),Z2067,Z2948⟩,⟨⟨(R Z510 u66 66),Z4137,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1297 18),Z2240,Z3323⟩,⟨Z714,(R u62 Z1515 62),(R u63 (R u39 Z2396 39) 63),Z3615⟩,⟨(R Z967 u81 81),Z1850,Z2692,Z3829⟩⟩⟩,⟨⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1039,(R u98 Z1936 98),(R u62 Z2755 62)⟩,⟨⟨Z363,(R (R Z3979 u15 15) u79 79),Z363,Z363⟩,Z1201,Z2117,Z3087⟩,⟨Z569,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2269,Z3469⟩,⟨(R Z798 u15 15),(R Z1630 u31 31),Z2488,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3897 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R (R u39 Z1984 39) u55 55),Z2878⟩,⟨⟨(R u1 Z420 1),Z4059,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1225,Z2166,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z618,Z1412,Z2330,Z3536⟩,⟨(R u18 Z891 18),(R u39 Z1763 39),Z2623,Z3756⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3925,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,Z2053,Z2920⟩,⟨⟨Z459,Z4119,Z459,Z459⟩,(R Z1259 u17 17),(R (R Z2222 u111 111) u123 123),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R Z665 u79 79),(R Z1494 u95 95),Z2362,Z3579⟩,⟨(R Z941 u17 17),(R u34 Z1813 34),Z2665,Z3799⟩⟩,⟨⟨⟨Z288,Z3955,Z288,Z288⟩,(R (R Z1180 u95 95) u119 119),Z2083,Z2965⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,(R u82 Z1322 82),Z2247,Z3331⟩,⟨Z719,Z1528,Z2448,Z3619⟩,⟨(R u18 Z981 18),(R u39 Z1866 39),(R Z2699 u114 114),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1048 u17 17),(R u98 Z1944 98),(R u62 Z2767 62)⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,Z1210,(R u34 Z2131 34),(R Z3094 u59 59)⟩,⟨Z593,Z1395,Z2276,Z3488⟩,⟨Z816,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3716⟩⟩,⟨⟨⟨Z184,Z3907,Z184,Z184⟩,(R u18 Z1087 18),(R u39 Z2016 39),(R Z2884 u55 55)⟩,⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1230,(R Z2193 u59 59),(R u62 Z3192 62)⟩,⟨Z628,Z1420,(R u62 Z2335 62),Z3542⟩,⟨(R u82 Z907 82),(R Z1770 u33 33),(R (R Z2642 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1141,Z2057,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z488,Z4124,Z488,Z488⟩,Z1267,Z2228,(R u63 Z3271 63)⟩,⟨Z671,Z1503,(R Z2376 u126 126),Z3589⟩,⟨Z951,(R u98 Z1828 98),Z2678,Z3806⟩⟩,⟨⟨⟨Z306,Z3959,Z306,Z306⟩,Z1185,Z2091,(R u62 Z2972 62)⟩,⟨⟨(R Z534 u15 15),Z4159,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1337 u92 92),Z2254,Z3339⟩,⟨Z723,Z1538,Z2458,Z3635⟩,⟨(R u82 Z999 82),Z1887,(R (R Z2721 u55 55) u61 61),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,Z1955,Z2783⟩,⟨⟨Z399,Z4044,Z399,Z399⟩,Z1214,(R u98 Z2151 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z604,Z1400,(R Z2297 u61 61),Z3495⟩,⟨Z820,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3722⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3913,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),(R u39 Z2021 39),Z2904⟩,⟨⟨(R u65 Z441 65),Z4073,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1236,Z2200,(R u62 (R Z3198 u61 61) 62)⟩,⟨(R Z640 u15 15),(R (R Z1470 u31 31) u61 61),(R u62 Z2343 62),Z3553⟩,⟨Z922,(R (R Z1794 u97 97) u103 103),(R (R Z2646 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2061 u103 103),(R u125 Z2944 125)⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,(R Z1285 u81 81),Z2233,Z3317⟩,⟨Z695,Z1508,(R u63 Z2385 63),Z3595⟩,⟨Z962,(R u98 Z1838 98),Z2682,Z3823⟩⟩,⟨⟨⟨Z329,(R (R Z3966 u15 15) u79 79),Z329,Z329⟩,Z1189,Z2103,Z2994⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,Z1355,Z2258,Z3422⟩,⟨Z790,(R Z1552 u126 126),Z2474,Z3642⟩,⟨(R u82 Z1012 82),(R (R Z1904 u97 97) u103 103),(R u125 Z2731 125),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u34 Z1917 34),(R u125 Z2744 125)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z3976 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1197,(R Z2114 u97 97),Z3071⟩,⟨(R Z560 u79 79),Z1381,Z2266,Z3447⟩,⟨Z795,Z1623,(R (R Z2485 u111 111) u128 128),Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1071 u81 81),(R (R u39 Z1979 39) u55 55),Z2859⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,Z1222,(R u98 Z2160 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z615 u92 92),Z1406,(R u125 Z2321 125),Z3517⟩,⟨(R Z825 u79 79),Z1746,(R (R Z2616 u55 55) u59 59),Z3737⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3919 u15 15) u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),Z2031,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1251,(R (R Z2219 u111 111) u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z654,(R u125 Z1482 125),Z2356,Z3575⟩,⟨Z936,(R u34 Z1802 34),Z2655,Z3789⟩⟩,⟨⟨⟨Z281,Z3950,Z281,Z281⟩,(R (R Z1177 u95 95) u119 119),Z2070,(R u125 Z2956 125)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R u18 Z1299 18),Z2241,Z3325⟩,⟨Z715,(R u62 Z1516 62),(R u63 (R u39 Z2399 39) 63),Z3616⟩,⟨(R u18 Z971 18),Z1852,Z2693,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1043,(R u98 Z1937 98),Z2757⟩,⟨⟨Z373,Z4019,Z373,Z373⟩,Z1202,(R u34 Z2122 34),Z3091⟩,⟨Z571,(R (R Z1391 u92 92) u123 123),Z2271,Z3471⟩,⟨(R Z799 u15 15),(R Z1631 u31 31),Z2499,Z3697⟩⟩,⟨⟨⟨Z146,Z3900,Z146,Z146⟩,(R u18 Z1077 18),Z2011,(R Z2880 u55 55)⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1226,Z2170,(R u127 (R u125 Z3165 125) 127)⟩,⟨Z624,Z1413,Z2331,Z3538⟩,⟨(R u18 Z894 18),(R u39 Z1764 39),Z2624,Z3758⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3929,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,Z2054,Z2921⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,Z1262,Z2223,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R Z667 u79 79),Z1500,Z2364,Z3582⟩,⟨Z948,Z1824,(R Z2670 u50 50),Z3800⟩⟩,⟨⟨⟨Z293,Z3956,Z293,Z293⟩,(R (R Z1181 u95 95) u119 119),(R Z2086 u33 33),(R u62 Z2966 62)⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,(R u82 Z1323 82),Z2250,Z3333⟩,⟨Z720,Z1529,Z2450,Z3620⟩,⟨(R u18 Z983 18),(R u39 Z1867 39),Z2700,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,(R u98 Z1948 98),(R u62 Z2768 62)⟩,⟨⟨Z387,Z4035,Z387,Z387⟩,Z1211,(R u34 Z2134 34),(R Z3096 u59 59)⟩,⟨Z595,Z1397,Z2277,Z3489⟩,⟨Z817,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2525,Z3718⟩⟩,⟨⟨⟨Z185,Z3908,Z185,Z185⟩,(R u18 Z1089 18),(R u39 Z2017 39),Z2897⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1231,(R Z2195 u59 59),(R u62 Z3194 62)⟩,⟨Z637,Z1447,(R u62 Z2339 62),Z3543⟩,⟨(R u82 Z910 82),Z1780,(R Z2643 u119 119),Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2058 u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z489,Z4127,Z489,Z489⟩,Z1273,Z2229,(R u63 Z3272 63)⟩,⟨Z674,(R u62 Z1504 62),(R Z2378 u126 126),Z3591⟩,⟨Z952,(R u98 Z1829 98),Z2679,Z3808⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R Z3963 u15 15) u79 79),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1186,Z2093,(R u62 Z2977 62)⟩,⟨⟨Z541,Z4160,Z541,Z541⟩,Z1341,Z2255,Z3341⟩,⟨Z777,Z1540,Z2459,Z3637⟩,⟨(R u82 Z1000 82),Z1888,(R (R Z2722 u55 55) u61 61),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,(R u39 Z1962 39),Z2795⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,Z1215,(R u98 Z2152 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z606,Z1401,(R Z2299 u61 61),Z3496⟩,⟨Z821,(R u98 Z1735 98),Z2594,Z3724⟩⟩,⟨⟨⟨Z194,Z3914,Z194,Z194⟩,(R u82 Z1109 82),Z2025,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4074,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1239,Z2205,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),Z2344,Z3560⟩,⟨Z924,(R (R Z1795 u97 97) u103 103),Z2647,Z3774⟩⟩,⟨⟨⟨Z244,(R (R Z3940 u15 15) u79 79),Z244,Z244⟩,Z1156,(R Z2062 u103 103),(R u125 Z2945 125)⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,(R Z1286 u81 81),Z2235,Z3318⟩,⟨Z703,(R u62 Z1509 62),(R u63 Z2388 63),Z3596⟩,⟨Z963,(R u98 Z1839 98),Z2683,Z3826⟩⟩,⟨⟨⟨Z332,(R (R Z3970 u15 15) u79 79),Z332,Z332⟩,Z1190,Z2106,Z2995⟩,⟨Z548,(R (R Z1363 u31 31) u59 59),Z2259,Z3424⟩,⟨Z791,Z1606,Z2476,Z3654⟩,⟨(R Z1021 u92 92),Z1905,Z2733,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,(R u34 Z1922 34),(R Z2749 u119 119)⟩,⟨⟨Z353,(R (R Z3977 u15 15) u79 79),Z353,Z353⟩,Z1198,(R Z2115 u97 97),Z3085⟩,⟨(R Z564 u79 79),(R (R Z1388 u92 92) u95 95),Z2267,Z3452⟩,⟨Z796,(R Z1628 u31 31),(R (R Z2486 u111 111) u128 128),Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1072 u81 81),(R (R u39 Z1982 39) u55 55),Z2872⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,Z1223,(R u98 Z2161 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z616 u92 92),Z1407,(R Z2324 u111 111),Z3521⟩,⟨(R Z827 u79 79),(R u39 Z1751 39),(R (R Z2619 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3923,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),Z2051,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4115,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,(R Z2220 u123 123),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z663,(R u125 Z1491 125),Z2357,Z3577⟩,⟨Z937,(R u34 Z1810 34),Z2656,Z3792⟩⟩,⟨⟨⟨Z282,Z3951,Z282,Z282⟩,(R Z1178 u119 119),Z2076,(R u125 Z2957 125)⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,(R u18 Z1303 18),Z2242,Z3327⟩,⟨Z716,(R u62 Z1520 62),Z2435,Z3617⟩,⟨(R u18 Z972 18),(R u39 Z1854 39),(R Z2696 u114 114),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1044 u17 17),(R u98 Z1942 98),(R u62 Z2761 62)⟩,⟨⟨Z377,Z4025,Z377,Z377⟩,Z1203,(R u34 Z2125 34),(R Z3092 u59 59)⟩,⟨Z572,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2273,Z3473⟩,⟨Z814,Z1646,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3704⟩⟩,⟨⟨⟨Z172,Z3902,Z172,Z172⟩,(R u18 Z1081 18),(R u39 Z2013 39),(R Z2881 u55 55)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,Z2174,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z625,Z1414,(R u62 Z2332 62),Z3539⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1765 39),Z2630,Z3759⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3930,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1130,Z2055,Z2922⟩,⟨⟨Z472,Z4121,Z472,Z472⟩,Z1264,Z2224,(R u63 Z3269 63)⟩,⟨(R Z668 u79 79),Z1501,Z2368,Z3585⟩,⟨Z949,(R u98 Z1826 98),(R Z2671 u50 50),Z3801⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3957,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1182,(R Z2088 u33 33),Z2969⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,(R u82 Z1331 82),Z2252,Z3335⟩,⟨Z721,Z1532,Z2453,Z3632⟩,⟨(R u18 Z985 18),(R u39 Z1868 39),Z2706,Z3837⟩⟩⟩,⟨⟨⟨⟨Z113,Z3879,Z113,Z113⟩,Z1052,(R u98 Z1949 98),(R Z2776 u50 50)⟩,⟨⟨Z388,Z4040,Z388,Z388⟩,Z1212,(R u98 Z2145 98),Z3111⟩,⟨Z598,Z1398,Z2283,Z3491⟩,⟨Z818,(R (R Z1656 u95 95) u128 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3719⟩⟩,⟨⟨⟨Z186,Z3909,Z186,Z186⟩,(R u18 Z1094 18),(R u39 Z2019 39),Z2898⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1234,(R Z2196 u59 59),(R u62 Z3195 62)⟩,⟨Z638,Z1452,(R u62 Z2341 62),Z3546⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1781,(R Z2644 u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2059 u103 103),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,Z1274,Z2230,(R u63 Z3273 63)⟩,⟨Z680,Z1506,(R Z2379 u126 126),Z3593⟩,⟨Z960,(R u98 Z1836 98),Z2680,Z3813⟩⟩,⟨⟨⟨(R u39 Z316 39),(R (R Z3964 u15 15) u79 79),(R u39 Z316 39),(R u39 Z316 39)⟩,Z1187,Z2094,(R u62 Z2978 62)⟩,⟨⟨Z542,Z4162,Z542,Z542⟩,Z1343,Z2256,Z3349⟩,⟨Z788,(R Z1548 u126 126),Z2460,Z3639⟩,⟨(R u82 Z1008 82),Z1898,(R (R Z2724 u55 55) u61 61),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,(R u39 Z1965 39),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,Z1216,(R u98 Z2154 98),(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z612 u92 92),Z1402,(R Z2300 u61 61),Z3498⟩,⟨Z822,(R u98 Z1736 98),Z2598,Z3726⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3915,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),Z2028,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1242,Z2211,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),(R u62 Z2345 62),Z3561⟩,⟨Z926,Z1799,Z2652,Z3784⟩⟩,⟨⟨⟨Z249,Z3944,Z249,Z249⟩,Z1161,Z2064,Z2946⟩,⟨⟨(R Z507 u66 66),Z4135,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1288,Z2236,Z3319⟩,⟨Z707,(R u62 Z1510 62),(R u63 (R u39 Z2390 39) 63),Z3613⟩,⟨(R Z964 u81 81),(R u98 Z1840 98),Z2690,Z3827⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z3971 u15 15) u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1191,Z2109,Z3007⟩,⟨Z554,(R (R Z1364 u31 31) u59 59),Z2261,Z3427⟩,⟨Z792,Z1617,Z2479,Z3661⟩,⟨Z1023,(R u34 Z1906 34),(R u125 Z2735 125),Z3859⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
