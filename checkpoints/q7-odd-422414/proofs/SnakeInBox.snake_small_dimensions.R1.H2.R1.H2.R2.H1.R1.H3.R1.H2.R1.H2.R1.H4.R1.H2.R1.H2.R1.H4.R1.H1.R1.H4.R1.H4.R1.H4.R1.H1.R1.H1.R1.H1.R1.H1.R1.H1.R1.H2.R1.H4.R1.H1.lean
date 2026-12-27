import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 155655) (lf 10994736881380184383498) (lf 118211795902611) (lf 7315628093)) (node (lf 96216999387275) (lf 32439284424723) (lf 123709622509769) (lf 3506491)) (node (lf 48929945346069) (lf 833265998702641304) (lf 194621209362531) (lf 3424627)) (node (lf 6509830169) (lf 7181279307) (lf 130307833036972) (lf 128655343566906))) (node (node (lf 11208351879) (lf 7315234859) (lf 7852499029) (lf 3293443)) (node (lf 1812127763) (lf 1482805) (lf 51133398278219) (lf 3490127)) (node (lf 7969822186296669536392) (lf 12550824091) (lf 1044962122311188646) (lf 3408255)) (node (lf 1368103) (lf 7315628109) (lf 64329148424243) (lf 133055269191766))) (node (node (lf 5033287691) (lf 1360113478899417102) (lf 47834326425623) (lf 3277089)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 6241869853) (lf 3490139)) (node (lf 120407060603019) (lf 5839069255) (lf 136904835915945) (lf 100065759117336)) (node (lf 127005338427527) (lf 183623408467982) (lf 8121131093) (lf 133056611369066))) (node (node (lf 95118293049483) (lf 62125695672337) (lf 66526426882133) (lf 3506479)) (node (lf 47832447000599) (lf 101167352037526) (lf 53332555800609) (lf 3211625)) (node (lf 8117414157133615939724) (lf 5973352521) (lf 130307900137643) (lf 128653330300956)) (node (lf 11879653513) (lf 132505178546321) (lf 136905574121688) (lf 11879653513)))) (node (node (node (lf 1204363) (lf 102815948431499) (lf 133605092909203) (lf 1711438234393477180)) (node (lf 1187857) (lf 11289920813158069854226) (lf 119311441666201) (lf 3178821)) (node (lf 119307280507029) (lf 1116994424494424216) (lf 16242229475) (lf 3252619)) (node (lf 88521223381137) (lf 58829979607051) (lf 13577380161132188794928) (lf 1753174))) (node (node (lf 13356032135) (lf 12684992683) (lf 14295916693) (lf 3482023)) (node (lf 5570256915) (lf 7852204085) (lf 1558296054712582170) (lf 3293523)) (node (lf 3959660571) (lf 4094124085) (lf 66528037642343) (lf 3539327)) (node (lf 30239724199943) (lf 14832771277) (lf 1666395090623021106) (lf 128657491050586))) (node (node (lf 9597722763) (lf 97318524510351) (lf 1540278906820018198) (lf 3260709)) (node (lf 117108257235091) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 981886983818403978) (lf 5839052807) (lf 136904835670185) (lf 119856968712216)) (node (lf 1035927981128999046) (lf 6510223433) (lf 136905641074869) (lf 1035927981128999046))) (node (node (lf 112711552868493) (lf 132503030849709) (lf 66526426882121) (lf 3162419)) (node (lf 5838659591) (lf 66524279136297) (lf 12987084341976316379168) (lf 3441003)) (node (lf 2214813711) (lf 14564270279) (lf 7584194667) (lf 136351119769646)) (node (lf 15637749897) (lf 1728595) (lf 1121530463204868280) (lf 15637749897)))) (node (node (node (lf 2617368583) (lf 129205167022219) (lf 1089988771796639890) (lf 1056865)) (node (lf 114908697043081) (lf 133602945179827) (lf 136903762026649) (lf 3293509)) (node (lf 119307817394325) (lf 32439015923739) (lf 1612345848116297798) (lf 3506553)) (node (lf 88521156264080) (lf 129207314768011) (lf 132506789224625) (lf 1917034))) (node (node (lf 92919001391241) (lf 15906250925) (lf 16443482325) (lf 3391773)) (node (lf 12013707411) (lf 12685058227) (lf 990912328639266970) (lf 3473751)) (node (lf 3959644179) (lf 103916399599773) (lf 66527500754985) (lf 102264245534736)) (node (lf 10847144907794660253702) (lf 15906480269) (lf 16309313747) (lf 126458870415456))) (node (node (lf 10403045515) (lf 96768768688294) (lf 118761685926086) (lf 3211559)) (node (lf 954848893111279762) (lf 101717107957927) (lf 121510733455517) (lf 3162467)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 1925227) (lf 133051108442136)) (node (lf 3825606697) (lf 7583965201) (lf 66528306077785) (lf 3825606697))) (node (node (lf 3154255887) (lf 132503030833297) (lf 53332287332377) (lf 3424567)) (node (lf 100615582834823) (lf 11511308765289616048152) (lf 123709823844560) (lf 3244397)) (node (lf 157232310468622) (lf 15638077641) (lf 7584194605) (lf 119858981978166)) (node (lf 58827026571307) (lf 63228026216531) (lf 1925339) (lf 58827026571307)))) (node (node (node (lf 9597689991) (lf 1053944578930204810) (lf 5973385299) (lf 3162371)) (node (lf 7674638256168252850316) (lf 133602945163411) (lf 136903761928345) (lf 3359055)) (node (lf 119309428072601) (lf 1414162721943142426) (lf 128108608643271) (lf 3391869)) (node (lf 1417385) (lf 5436448843) (lf 132506990543024) (lf 119861129461846))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 1761367) (lf 3440927)) (node (lf 14161207443) (lf 12416622741) (lf 6510321755) (lf 3359067)) (node (lf 6107389979) (lf 1745097) (lf 136905372803303) (lf 128652524994576)) (node (lf 100616656707719) (lf 5033746447) (lf 2007157) (lf 136354475212896))) (node (node (lf 13624369291) (lf 1450033) (lf 118761685827734) (lf 3244331)) (node (lf 1677910035) (lf 828762948696850582) (lf 1008927827197329612) (lf 3424615)) (node (lf 121508719730837) (lf 126457260597382) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 12416524455) (lf 123709085556881) (lf 13872528070709319761976) (lf 12416524455))) (node (node (lf 122891) (lf 1466419) (lf 103972048106303450790821912) (lf 3277113)) (node (lf 118209782145159) (lf 136901614297257) (lf 1013430876934635680) (lf 3375473)) (node (lf 2214830105) (lf 15638012041) (lf 132507057873069) (lf 117660227125306)) (node (lf 58827026554891) (lf 12470404365078758055954) (lf 8657805373) (lf 58827026554891))))) (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 133604958691475) (lf 1711438234930479196)) (node (lf 96216999387271) (lf 63225878470707) (lf 136904298930391) (lf 3522875)) (node (lf 48930482233367) (lf 1116994424628740264) (lf 194621209395299) (lf 3473779)) (node (lf 6509830161) (lf 7181393995) (lf 1974385) (lf 131953878499386))) (node (node (lf 13355835527) (lf 4094042157) (lf 14564368595) (lf 3326211)) (node (lf 3422740499) (lf 4094074931) (lf 51133398212635) (lf 3539279)) (node (lf 7969822190145161576584) (lf 12550758555) (lf 127558852591782) (lf 3441023)) (node (lf 30239724216359) (lf 7315496973) (lf 1666395641519816786) (lf 136353804124246))) (node (node (lf 2885902347) (lf 1360113478899384334) (lf 1540279456911474758) (lf 3178789)) (node (lf 15944596496403) (lf 1499191) (lf 6510321749) (lf 3539291)) (node (lf 120409073868947) (lf 6912811079) (lf 136905372803273) (lf 102264782405656)) (node (lf 127005875298439) (lf 1712209) (lf 8121131061) (lf 136355146301546))) (node (node (lf 112710479093899) (lf 11215841098488869093392) (lf 53332287348809) (lf 3522863)) (node (lf 3691175955) (lf 100617260679318) (lf 53332287299617) (lf 3309929)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 15772442795) (lf 133051376877596)) (node (lf 15637815465) (lf 132506252353681) (lf 136905574121656) (lf 15637815465)))) (node (node (node (lf 9799024774) (lf 102816082649227) (lf 133605361344659) (lf 3129472)) (node (lf 97316511015053) (lf 11289920815357093109778) (lf 136903762043033) (lf 3195205)) (node (lf 101715631349911) (lf 1531963) (lf 16242262243) (lf 3375481)) (node (lf 123705863938201) (lf 12175328519691929477130) (lf 13577380161131920359472) (lf 1785946))) (node (node (lf 84122371432583) (lf 11611234445) (lf 14832836821) (lf 3514795)) (node (lf 5570453523) (lf 7852236853) (lf 1558295504352788506) (lf 3342675)) (node (lf 6107144219) (lf 4094124077) (lf 62129454243913) (lf 83572547584016)) (node (lf 56628540203047) (lf 15906513101) (lf 16443662547) (lf 131956025983066))) (node (node (lf 10403029131) (lf 97318524477583) (lf 119311441748119) (lf 3309861)) (node (lf 99516339626131) (lf 1396146674501828630) (lf 123709890978005) (lf 3375457)) (node (lf 981886983751221386) (lf 6912794631) (lf 1080992019110232232) (lf 123155503644696)) (node (lf 3288670247) (lf 7583965257) (lf 136355885498580) (lf 3288670247))) (node (node (lf 112711552966797) (lf 97318524493969) (lf 48934106505241) (lf 3277107)) (node (lf 5838921751) (lf 66524279136281) (lf 12987084341976047943712) (lf 3457387)) (node (lf 2214780943) (lf 15638012103) (lf 7315742797) (lf 102266795671606)) (node (lf 8560118009301034123400) (lf 50033618231379) (lf 1990891) (lf 8560118009301034123400)))) (node (node (node (lf 4764852231) (lf 837765199746654346) (lf 1089990970819895442) (lf 8658034801)) (node (lf 6493974569610265067656) (lf 102816485367955) (lf 136904298930377) (lf 3342661)) (node (lf 101715094446217) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3187075)) (node (lf 123156108116120) (lf 119860459298954) (lf 132506990739664) (lf 1966192))) (node (node (lf 110511187435657) (lf 12684992653) (lf 14832803989) (lf 3522845)) (node (lf 14161191059) (lf 12148170901) (lf 1810525) (lf 3490135)) (node (lf 6107127827) (lf 103916332548268) (lf 13282160193960348811304) (lf 1179664)) (node (lf 10847144912192706764806) (lf 8707854109071898132620) (lf 16309313715) (lf 128657893703776))) (node (node (lf 11476787339) (lf 96768768688270) (lf 972895731106496662) (lf 3309863)) (node (lf 954862087250813074) (lf 101717107957911) (lf 121510733389981) (lf 3228003)) (node (lf 85837127663781805736280076) (lf 118210990497927) (lf 59930564976683) (lf 136349643374616)) (node (lf 7046832169) (lf 62128917192781) (lf 13872528070710125199448) (lf 7046832169))) (node (node (lf 139279) (lf 132503030800529) (lf 66526963769417) (lf 3506487)) (node (lf 118207768879239) (lf 101717107974297) (lf 123709823844512) (lf 3260781)) (node (lf 157232310435854) (lf 14027399305) (lf 7315497005) (lf 126456051843126)) (node (lf 58827831877675) (lf 50033618214931) (lf 1925307) (lf 58827831877675)))) (node (node (node (lf 11208302727) (lf 1417261) (lf 6241820755) (lf 3187075)) (node (lf 7674638256168252850312) (lf 837769598330101906) (lf 9150593986187843240136) (lf 3408207)) (node (lf 6789122479188201341064) (lf 12685107379) (lf 128108608413863) (lf 3416479)) (node (lf 1482921) (lf 6241755211) (lf 132506722107568) (lf 123159664394326))) (node (node (lf 1138699) (lf 1433647) (lf 48934106587207) (lf 3473695)) (node (lf 12013756563) (lf 16443187381) (lf 53332555816989) (lf 3391835)) (node (lf 102814874558611) (lf 1745101) (lf 132506789404873) (lf 131951059927056)) (node (lf 127005875314855) (lf 183623811153990) (lf 8121131123) (lf 128658296356966))) (node (node (lf 13624500363) (lf 62125695688749) (lf 118211594469526) (lf 3309867)) (node (lf 1677910023) (lf 101167352135846) (lf 995415378645057692) (lf 3457383)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 11342766217) (lf 132505178579089) (lf 136905641238745) (lf 11342766217))) (node (node (lf 3154239495) (lf 32439284441139) (lf 123709622509781) (lf 3309881)) (node (lf 819738705199775878) (lf 136901614297241) (lf 1859683) (lf 3457393)) (node (lf 2214830097) (lf 8560262142083443769480) (lf 132507057627309) (lf 119859250413626)) (node (lf 58827831861259) (lf 12470512451469814947858) (lf 7852630109) (lf 58827831861259))))) (node (node (node (node (lf 1138823) (lf 96218878664843) (lf 133605361377491) (lf 1711438234930479164)) (node (lf 79174434898054) (lf 63225610002451) (lf 123709622509721) (lf 3350935)) (node (lf 48932092846103) (lf 1116994424628740248) (lf 133606435250403) (lf 3506547)) (node (lf 53328528744465) (lf 6107521035) (lf 13577380161132188991568) (lf 133053390143546))) (node (node (lf 11208417415) (lf 7315365933) (lf 14832804051) (lf 3350935)) (node (lf 5570224147) (lf 7852171315) (lf 1558296054712647754) (lf 3162451)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 127008761233574) (lf 3473791)) (node (lf 56628003282983) (lf 14832738507) (lf 1666395641519816754) (lf 123159932829786))) (node (node (lf 5033385995) (lf 1360112928808026126) (lf 1540279456911474710) (lf 3195173)) (node (lf 86321931657363) (lf 31339772698647) (lf 6510321741) (lf 3244381)) (node (lf 120409073868939) (lf 56630687899719) (lf 136905372803241) (lf 1245208)) (node (lf 819750800968704134) (lf 6510223437) (lf 136905641320661) (lf 136355548954736))) (node (node (lf 95118293082253) (lf 11216124826914660876304) (lf 66526963769431) (lf 3211569)) (node (lf 5838659603) (lf 1515577) (lf 12987084341976316444752) (lf 3342697)) (node (lf 8117414157133615890572) (lf 7047159881) (lf 1062978719843958954) (lf 136349911810076)) (node (lf 12416524425) (lf 1080987069898653896) (lf 136905573990584) (lf 12416524425)))) (node (node (node (lf 1105927) (lf 129205167055019) (lf 1089990970954121427) (lf 1056889)) (node (lf 114908697059465) (lf 102816619602099) (lf 136904298930389) (lf 3227973)) (node (lf 119307280507017) (lf 33539064487963) (lf 1892455) (lf 3424633)) (node (lf 123705863938193) (lf 120410282221707) (lf 132507057856721) (lf 1835104))) (node (node (lf 92919001325703) (lf 15906218155) (lf 16443449557) (lf 3547567)) (node (lf 10134659219) (lf 7852171285) (lf 14832853203) (lf 3408215)) (node (lf 50029725442067) (lf 4094124061) (lf 62129454243881) (lf 85771570872336)) (node (lf 56628003266567) (lf 14027432077) (lf 134706483716307) (lf 133055537627226))) (node (node (lf 11476770955) (lf 96218744414351) (lf 119311441649815) (lf 3326245)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 123709890977997) (lf 3490145)) (node (lf 1286173) (lf 56630687883271) (lf 1117020816129196200) (lf 126454038577176)) (node (lf 3825541159) (lf 7584096337) (lf 134706416484532) (lf 3825541159))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 66526426882073) (lf 3309875)) (node (lf 100615582834835) (lf 66524279021593) (lf 123709890961617) (lf 3506539)) (node (lf 1812127759) (lf 13490512009) (lf 7315742765) (lf 1490998)) (node (lf 1400875) (lf 63227757764691) (lf 1990875) (lf 1400875)))) (node (node (node (lf 2617434119) (lf 1053944579064430763) (lf 1089990970954113170) (lf 8658034785)) (node (lf 7674566190327676371080) (lf 102816619585683) (lf 123709622395033) (lf 3342663)) (node (lf 119307280490633) (lf 1414163272303001626) (lf 1612345848116068390) (lf 3219847)) (node (lf 123156108083344) (lf 128656552321162) (lf 132506990739632) (lf 1982578))) (node (node (lf 110512261177481) (lf 15906349229) (lf 16443416725) (lf 3359007)) (node (lf 10403111059) (lf 16443154611) (lf 53332555817045) (lf 3539287)) (node (lf 3959644171) (lf 178126521466952) (lf 13282196222757367775272) (lf 119856431841296)) (node (lf 100617059377319) (lf 5436432399) (lf 16309182643) (lf 131956428636256))) (node (node (lf 13624270987) (lf 96768768655502) (lf 118761685926038) (lf 3326247)) (node (lf 954862087519248530) (lf 101717107859607) (lf 123709890928797) (lf 3309923)) (node (lf 121508719730843) (lf 127008023044231) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 7046897705) (lf 62128917192777) (lf 13872528070710125199416) (lf 7046897705))) (node (node (lf 3154255887) (lf 1080961229026328744) (lf 53332287234073) (lf 3522871)) (node (lf 118209782161559) (lf 136901614297269) (lf 123709823778976) (lf 3309933)) (node (lf 157231907782670) (lf 15638143177) (lf 13429734148749316948012) (lf 128655075131446)) (node (lf 32438747488267) (lf 63227757748243) (lf 1794235) (lf 32438747488267)))) (node (node (node (lf 13355786375) (lf 3288703019) (lf 7852433491) (lf 3195139)) (node (lf 7674638256168252833928) (lf 1089971177462849682) (lf 9150593986187708924056) (lf 3440975)) (node (lf 7969714099905612644488) (lf 12685107371) (lf 127558852821190) (lf 3359103)) (node (lf 1482925) (lf 6241787981) (lf 1085497268139327664) (lf 126458199326806))) (node (node (lf 1812062219) (lf 26941189349415) (lf 48934106587159) (lf 3490079)) (node (lf 14161240211) (lf 12685058197) (lf 6241869909) (lf 3440987)) (node (lf 120407060603027) (lf 14228750536) (lf 132506789404841) (lf 136349106503696)) (node (lf 100617059360903) (lf 183623811153934) (lf 7852679253) (lf 133056342933606))) (node (node (lf 7453250302387237781643) (lf 62125695688745) (lf 1777753) (lf 3408175)) (node (lf 3691192343) (lf 101167352135830) (lf 1843297) (lf 3506535)) (node (lf 8117288054694580748428) (lf 5973286983) (lf 15906726115) (lf 123155772080156)) (node (lf 15637749927) (lf 132506252353737) (lf 136905641238713) (lf 15637749927))) (node (node (lf 122887) (lf 63225610018867) (lf 136903762043093) (lf 3391803)) (node (lf 963853893275631750) (lf 136901614280857) (lf 63229100089443) (lf 3482023)) (node (lf 6509830173) (lf 1663051) (lf 131957302051020) (lf 123157785346106)) (node (lf 10994520702001000833034) (lf 120410953392339) (lf 7852630077) (lf 10994520702001000833034))))) (node (node (node (node (lf 1204359) (lf 129204361732267) (lf 120410953375891) (lf 1711438234930348092)) (node (lf 95667109314694) (lf 11289668611578937106450) (lf 136903762043081) (lf 3547567)) (node (lf 84122774184073) (lf 1116994424628641944) (lf 15705358563) (lf 3539315)) (node (lf 10625756950164750401552) (lf 7181262859) (lf 13577380161132188991536) (lf 136351925076026))) (node (node (lf 13355901063) (lf 11879686315) (lf 16443416787) (lf 3449251)) (node (lf 3422773267) (lf 4094107701) (lf 1558296054712647706) (lf 3277139)) (node (lf 1269787) (lf 1548349) (lf 1908841) (lf 3506559)) (node (lf 56628540153895) (lf 15906480331) (lf 1666395641519685682) (lf 126458467762266))) (node (node (lf 5033517067) (lf 97318524510375) (lf 1540279456911376406) (lf 3227941)) (node (lf 99516071190675) (lf 30239992635415) (lf 6510321693) (lf 3342685)) (node (lf 981886983818403986) (lf 6912925767) (lf 132506789159081) (lf 117657945423896)) (node (lf 1035923583082487942) (lf 7583965261) (lf 136905641320629) (lf 1035923583082487942))) (node (node (lf 112710479126669) (lf 97318524526737) (lf 53332287348761) (lf 3244337)) (node (lf 3691175943) (lf 66524279136309) (lf 12987084341976316444704) (lf 3391851)) (node (lf 2214813719) (lf 14027399367) (lf 1941613) (lf 1425454)) (node (lf 15637881001) (lf 1080978823225868432) (lf 136904768684216) (lf 15637881001)))) (node (node (node (lf 1543626759) (lf 129204361715851) (lf 981902380739747986) (lf 1056881)) (node (lf 97317584773263) (lf 100617462112403) (lf 123709622493337) (lf 3260741)) (node (lf 101715631349909) (lf 33539064422427) (lf 57731273252903) (lf 3449251)) (node (lf 123705863905425) (lf 129206375243915) (lf 132507057856689) (lf 1884262))) (node (node (lf 110511187370119) (lf 12685025453) (lf 14564368533) (lf 3383707)) (node (lf 10403094675) (lf 12416622771) (lf 14698569883) (lf 3424599)) (node (lf 50031738724379) (lf 103916399665309) (lf 66527500755017) (lf 100065222246416)) (node (lf 56628540137479) (lf 15906611405) (lf 134706483585203) (lf 136354072559706))) (node (node (lf 13624254603) (lf 792729753094504590) (lf 118211661586583) (lf 3162407)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 123709890977949) (lf 3514795)) (node (lf 51131384569883) (lf 12027736550504451858438) (lf 1117024664621220008) (lf 128653061865496)) (node (lf 7046766631) (lf 6510223377) (lf 2039929) (lf 7046766631))) (node (node (lf 1171471) (lf 132503030849681) (lf 66526963769429) (lf 3326259)) (node (lf 118207768879251) (lf 11511025036863824265240) (lf 123709890896033) (lf 3539307)) (node (lf 157232310468630) (lf 14564335817) (lf 7584194637) (lf 117659958689846)) (node (lf 32438747504683) (lf 63228026200147) (lf 1990843) (lf 32438747504683)))) (node (node (node (lf 4764917767) (lf 1053937981860438154) (lf 1744981) (lf 8657969249)) (node (lf 7674638247921714299016) (lf 133603213631667) (lf 136904298930329) (lf 3342667)) (node (lf 119309428007061) (lf 1414163272302936090) (lf 1612345298024710182) (lf 3375485)) (node (lf 160532187676712) (lf 128657491845258) (lf 1085497268139327664) (lf 2031736))) (node (node (lf 900812294115631238) (lf 15906218125) (lf 9003002018649834406036) (lf 3408159)) (node (lf 12013723795) (lf 12685090997) (lf 53332555817037) (lf 3211609)) (node (lf 6107127819) (lf 1679561) (lf 13282196226605859799080) (lf 123154966773776)) (node (lf 127005338443943) (lf 5436399631) (lf 1099011914909499570) (lf 133055940280416))) (node (node (lf 11476885643) (lf 96218677297294) (lf 972895731106496662) (lf 3162411)) (node (lf 1237015) (lf 100617327796375) (lf 123709890863261) (lf 3342691)) (node (lf 121506572181645) (lf 117661167575174) (lf 1630362445917470762) (lf 1277980)) (node (lf 11879653543) (lf 132506252353741) (lf 13872528070710125068344) (lf 11879653543))) (node (node (lf 3154239499) (lf 1080961228892078224) (lf 66526963769369) (lf 3211577)) (node (lf 118209782145171) (lf 101717107875993) (lf 123709555343520) (lf 3285391)) (node (lf 1318945) (lf 14564270217) (lf 132507057873101) (lf 1523770)) (node (lf 58827831894059) (lf 63228026183699) (lf 133056612221114) (lf 58827831894059)))) (node (node (node (lf 10134610055) (lf 4094009387) (lf 6241853525) (lf 3260675)) (node (lf 1204243) (lf 1089973376486105234) (lf 1794139) (lf 3457359)) (node (lf 7969822190145161576596) (lf 12550824107) (lf 127558852821158) (lf 3383707)) (node (lf 12081004712) (lf 7315529805) (lf 1990771) (lf 128657222615126))) (node (node (lf 2885804043) (lf 1360113478899417126) (lf 48934106488855) (lf 3522847)) (node (lf 14161436819) (lf 16443220149) (lf 6241869901) (lf 3473755)) (node (lf 102814874558603) (lf 1630279) (lf 136904835915977) (lf 85772107743256)) (node (lf 127005875364007) (lf 183623811121166) (lf 7852679221) (lf 136354877866086))) (node (node (lf 86321394720907) (lf 62125695688721) (lf 53332287348821) (lf 3457327)) (node (lf 5838675991) (lf 828762948696850582) (lf 53332555800657) (lf 3178857)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 15906726059) (lf 126454307012636)) (node (lf 12416589993) (lf 123709085524113) (lf 136904835801273) (lf 12416589993))) (node (node (lf 385039) (lf 63225878454323) (lf 119311441764505) (lf 3473723)) (node (lf 1253401) (lf 136901614182553) (lf 194620672491619) (lf 3391859)) (node (lf 2214797329) (lf 6107537483) (lf 131957302050988) (lf 126456320278586)) (node (lf 10994736874783114616842) (lf 133605092925651) (lf 7852499005) (lf 10994736874783114616842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x97e399825f0ecd 0xcf23e3c3cd0775 0x1c7c31a47c986de 0x1ec429487b88c6b) (w 0x1f3609c816e8f97 0x1df2386c70f0e19 0x141428e47cf8272 0x1f4e244833c8fa3)) (q (w 0x1b2a3eac5290ba5 0x182a3ebc1730c6a 0x1c72317c62f0e3a 0x182c36587d98e3e) (w 0x1b6a3eec4eb0fb7 0x1f7e28b86db8c52 0x182c3ecc7d90e15 0x1f8e0ee854e8fc3))) (q (q (w 0x1c743f2c71f0df1 0x1c4238ec60b0b16 0x18b431f47118c56 0x1f9e0d5823e8c7f) (w 0x18ac3f4c7270c15 0x18b439447eb8c7a 0x1bf431d47ed8c16 0x3cc22c47ef8cbe)) (q (w 0x1fce09c81708fe3 0x19a23fac1f70481 0x65c14486430e26 0xdac28d854c8cd3) (w 0x170c19486048fef 0xdbc22c47f98c1a 0x1fbc0b847fb86ce 0xa6e157829a8fdf)))) (q (q (q (w 0x1a323fec18b0f19 0x132419a86c50e12 0x1ffe0df851e8d8b 0x1d9c3b6878f0a72) (w 0x179a400c7970f26 0x125c2f348038916 0x201e17b811a900b 0x1a7a366c6cf0d99)) (q (w 0xf7427b48098dfa 0x1a8636786a09017 0x2a313c6270ce1 0x1ae2338c13d0282) (w 0x18ac34046b98e3e 0x203638d867c8d03 0x1a04360480f8c6e 0x4ec09f800a8d03))) (q (q (w 0x1ae635c87169023 0x193419a86250d25 0x1c8e391860a9027 0x1f4a3f6c7ed0ce9) (w 0x18a432f47d388fe 0x5240048146902b 0x52638885d6828f 0x1aba339c62b0ce5)) (q (w 0x1c4631c86af8e1e 0x189c31c4817888e 0x197c37e87249033 0x206e121865f8c16) (w 0x90c331c62d0cc5 0x5260a486b2903b 0xb8a40fc6af0d39 0x1c6c38c4821837e))))) (q (q (q (q (w 0x18ae315863c9047 0x1912412c48b0bc9 0x209e0cb86770e2a 0x1932414c6890669) (w 0x1152312c1970c4a 0x1c7c34c464d880e 0x1aea415c6cb0e3f 0x20be356882d8e36)) (q (w 0x18343cb4831894e 0xefc404863a9067 0x10cc0ac80d4906b 0x205c0b94159857a) (w 0x20e60df8522906f 0x1e5241dc1bf04ad 0x145241ec78b07e2 0x13f43d9483f8a52))) (q (q (w 0x210e15980d49083 0x94a422c4d302b9 0x15ec2c948478416 0x212e20084549093) (w 0xdc42a6484d88fe 0x1c9a427c5990b2a 0x18f631e87278d9e 0x166a428c7eb02e5)) (q (w 0x1bea429c36f06ea 0x13043d246298c52 0x7dc18b475d8eba 0x66c1824855865a) (w 0x1c3c3804305860e 0x1340298092860f 0x215e0f3837a8e03 0x190c42cc7130c31)))) (q (q (q (w 0x7e442dc1970006 0x1c6c37f485d83e2 0x217e0fb82448dff 0xa16cc27905b1) (w 0x169a30cc61b0c32 0x89c10c461b8b76 0x218e38d865c90c3 0x1da63c381f70ed1)) (q (w 0x145a316c62d0d05 0x1f9434c46838356 0x1f4c07784528d33 0x2196293837a8fcb) (w 0x19fc375c6fd0dd5 0x219e14183148cff 0xc5a434c1f70ab1 0x1b9a33fc5590cfe))) (q (q (w 0x218c373486b8e36 0x1a9638986a48dcf 0x15a430448638d12 0x21be175879690db) (w 0x1b62438c5690b11 0x133419e46d98e1e 0x21ce19687568e1f 0x21d6012802908b5)) (q (w 0x9da43bc42b0679 0x78c2a64879833a 0xcf243dc5930b32 0xcf243ec47b0902) (w 0x9e4171487f8926 0x220e0cc83089103 0x17842f382bb0b99 0x221e265870e910b)))))) (q (q (q (q (q (w 0x22263c784fd0f21 0x71a445c6eb0ab1 0xb8c16e888d83b2 0xc42c8688911f) (w 0xa0442d4689866a 0x1094279485984f6 0xf7419e489188aa 0x13dc1d484f29127)) (q (w 0x204e4098196912b 0xd5a01ac0350679 0x1f4c3f8489786d2 0x17840f385e49133) (w 0x227606f816e9137 0x18da44fc28f05b9 0x1f642eb48a18e36 0x1f662dd85d78c16))) (q (q (w 0x1c82451c7db09cd 0x182c25288a5905a 0x22a630884b9114f 0x22ae1bf83850d11) (w 0x4a444e880f062d 0x22be2418454915b 0x2066165881902e5 0x13c4279818d07cd)) (q (w 0x1602458c33b0672 0xc442d448b3875e 0x113421b48b58ab6 0x15a42aa48b7889e) (w 0x741b680389173 0x22f629c859a9177 0x1f3435dc8a10d75 0x1a22450c1390952)))) (q (q (q (w 0x182a1f5c3f307d6 0x22fe37e87258e4a 0x230624a848f0679 0x224a43fc48d10fd) (w 0x4ac254489387ae 0x8c445948c38706 0x5ba462c59b0b26 0x12e425448c78252)) (q (w 0x182c31e81709193 0xf542c2463d80fe 0xf3427443d58a56 0x1fb63f682ca9197) (w 0x19ce16586730d65 0xf04466c8bf0d3d 0x23463f5816e919f 0x5ca469c07310a1))) (q (q (w 0x1612388c4450e22 0x205c0b748d5879a 0x235e02f805c902f 0x23660dd853d0a3d) (w 0x182a46dc3c909d5 0x237638d87218e42 0x237e30287198e32 0x1c9e30587270d65)) (q (w 0x131c45148e1888e 0x239625c88a291c7 0xcd2473c7190c05 0xac08d46938d26) (w 0x23ae07588e091d3 0x1aca2c6c58d0bc1 0x63c27b46b38d9e 0xc64316872891db))))) (q (q (q (q (w 0xd6422848ef8c16 0x19d6343867491e3 0x23ce228802708a9 0xc5247ac2fb0bc9) (w 0x5dc27a48f7865a 0x23c647988f091f3 0x23ee014802705c1 0x1bea47ec2f90bcd)) (q (w 0x22fe2c286fb917e 0x1f5247fc48309e1 0x940e349018fc2 0x110a481c2db05ba) (w 0x3ac0b74905868e 0xebc1d584f0920f 0x1f863f085d89213 0xb82485c5290a21))) (q (q (w 0x7642f3490d83be 0x147a487c5410a3e 0x1a3419a49118376 0x147c01483568d1b) (w 0x149248ac51d1227 0x19f23f1c51d0fc6 0x237618b867d91ba 0x139248bc5390bc1)) (q (w 0x120c47849198fb6 0xc6609c83189237 0x13da48ec02b0129 0x4e4254491f82ee) (w 0x1a4634883349243 0x144428b81cf0a6d 0xef441584e89247 0x1f6c274482b80e6)))) (q (q (q (w 0x1bf431d81708fb7 0x218c19a469f8d3e 0x218e24885e48dfb 0xb2a360c6cf0d81) (w 0x33c21b46cf81d6 0x19f633e8314924b 0xeea493c4b90fb5 0x22942534929919a)) (q (w 0xd1c3e348a58c16 0x24ae29c85928f8f 0x210a496c07302e1 0x184c3ea48438162) (w 0x2136077884c8fab 0xa458c4d51161 0x188c00146218c42 0x187630e80028c47))) (q (q (w 0x65a001c61f0005 0x19140cb461f8c86 0x191632381968c87 0x65a323c649032d) (w 0x1a2c19a41978c96 0xcd634783348c93 0x18c2305c7290c15 0x1a1c31946318e36)) (q (w 0x192e38986d08c67 0x195a327c7130c9d 0x1c5430e46578e26 0x190e38a86428c3b) (w 0x1b4a324c7150c91 0x1c2432246878e12 0x1a2e384868c8c8b 0xa346c6f70de5))))))) (q (q (q (q (q (q (w 0x1bdc32340038dee 0xcd637b83348c8f 0x1882347c6c90d51 0x1b2434846218d92) (w 0x195634286548d23 0x188a337c6850cdd 0x7743fb46238d0a 0x1aa60bc88ac8d0b)) (q (w 0x249a364c61111c9 0x5b41e046d18c22 0x1abc40484ab0892 0x1c843918725105a) (w 0x1bce2b485848da7 0x23da37bc82d0d35 0xb4c14d4709825e 0x6e00d81c68537))) (q (q (w 0x4e4389c3830955 0x1c6e41687208e2b 0x1662394c383114d 0x14c440947f7875e) (w 0x1c6430348138a5e 0x223644682e2914f 0x22b600380b9111d 0x19b247bc6fb0b11)) (q (w 0x207c1e0466d8c42 0x24be0958906924f 0x164c2cd82310b01 0x182435c84a89263) (w 0x1ae619684c1025e 0x230a499c5c5122d 0x2e420749358982 0x24e60e182e0926f)))) (q (q (q (w 0x13d249dc8cd0779 0x135c1ec893d831a 0x25060d08522927f 0xef24a1c0730779) (w 0x1a7e03983d10d3e 0x23124a2c12b1139 0xe0c35c49478a72 0x23de2b488f68d73)) (q (w 0x116a4a4c1d705b5 0x1234499494b86aa 0x168c183869c929b 0x25461fb88aa929f) (w 0x144425286c10db9 0x254e27e8383068e 0xf024aac5670b31 0x168425349579012))) (q (q (w 0x181a384c6070e12 0x35c22c45a18b42 0x256e010800a92b3 0x25761a483411155) (w 0x11124afc6910dc5 0x1a4437a496181be 0x13c237ac2250aea 0xe0c494496387ce)) (q (w 0x259629c89149253 0x17924b3c3e908a9 0x1c224b4c2e50b72 0x22b2384c4c1025e) (w 0x8c22d48ad817e 0x1bf637e83fa92d7 0x24624b6c07d0d11 0xe0c490496f879a))))) (q (q (q (q (w 0x180a490c721105a 0x2e420949718ad2 0x14724b9c45908a2 0x25de1a889758a76) (w 0x129a4bcc07d0c45 0xd4428e497b87d2 0xdac1b3859292fb 0xfec34786d492ff)) (q (w 0xd543f8468f8a02 0x260607a84588fe3 0xe761ce839b0775 0xeec020800f0c45) (w 0xe9c1ca4983877e 0x261e079845a930b 0xefc1dd80410715 0x262e19f84589313))) (q (q (w 0x26361d0839b0aa9 0x25c24c7c6250dc9 0xc40f549718b76 0x14941b5851e9323) (w 0x26561aa84589327 0x16724cbc89309e9 0x3a4455459d8ace 0x15be2b785849333)) (q (w 0x11ec279499b878e 0xd9c4b9499d932e 0xd444b9499f8672 0x149c2ce49a18672) (w 0xcdc29d89308b3b 0x269606b89669347 0x269e13c83e90b4d 0x26a626984d10679)))) (q (q (q (w 0x7fe322865903fd 0x7124afc95f0a69 0x26ae28f851d0052 0xb8c17082af053d) (w 0xd442438458935b 0xfd40728448935f 0x26ce2a1833c9363 0x26d6243847d0679)) (q (w 0x13924bec53f12f9 0x24524dbc4c308be 0xcf24dcc51d06d2 0x22124ddc4990922) (w 0x14e448b89bd8862 0x10ac1d487c8937f 0xce42a188848f93 0x270e2bb85929383))) (q (q (w 0xb824e2c1df033d 0xb624e3c4590a36 0x188432942d985ca 0x1a4437189228ca7) (w 0x2212491c46308be 0x1a5a4e4c33906e2 0x262403c807d0c46 0x26261a389b1077e)) (q (w 0x272e39183070b45 0xa5417149cd89fa 0x274617a85e4939f 0x23f24e9c2bf0b99) (w 0xc409145418a82 0x25461f7895093ab 0x270a4ebc3f11209 0x1c9c4eb49c39126)))))) (q (q (q (q (q (w 0x27661e185988e4f 0x268a4e8c5c713a1 0x3740b749db86de 0x24e6078893893bb) (w 0x23c2379c3cd0de5 0x19404949df87d2 0x278e282897c93c3 0xcf2384c32d0e11)) (q (w 0x190c33249e58aee 0x32606480c08ccb 0x144a4f3c5bb0c0d 0x5ca298c531034e) (w 0xe9443b49e981d6 0x27b631f87cc93d7 0x27be20480f708a9 0x166a1d3c3a70b25))) (q (q (w 0x3ac3e649f183be 0x126e1ba849a93e7 0xa1a1d3c3a71261 0xd8c28849f58cd6) (w 0x27e6211841293ef 0x1f8e28e83750fc5 0x712382c6b30e09 0xfc422249fb83ae)) (q (w 0x27fe1f8844293fb 0x1c4606f83f10e21 0x1a4a340c681062d 0xa1e15282870cde) (w 0x164a337c6a10dd9 0x1472376c33d075e 0x10c44e94a018a72 0x281621685cc9407)))) (q (q (q (w 0x129a503c2bf0bc5 0x2e40054a09825e 0xe0c2544a0b804a 0x283e23b88a2941b) (w 0x284609881350c45 0x284e09981370c41 0x285626b84d50679 0x27ee010824b13f5)) (q (w 0x94a50bc08304a9 0x9a41294a1984de 0x27fc1f888309437 0x1c3e215870e9063) (w 0x218612a886104ad 0x21fa41bc0df106d 0x9524e1c48d1386 0x6dc28f4a1d84de))) (q (q (w 0x24de2118936943f 0x275a510c3830ab5 0x110a493c347124e 0x592417c4ab105e) (w 0x722511c161015e 0x6dc12841c983ba 0x289e0978854944b 0x95a514c12b02e1)) (q (w 0x26f42f04a2b8342 0x11445058458937b 0x664134884e9417 0x28be4fc8458945b) (w 0x1812518c0b70015 0xda41ac4a338ada 0x101c51ac45b08aa 0xe561ca84b0946f))))) (q (q (q (q (w 0x165251cc1bf05c1 0x7740e24a3b845a 0x156251ec51d0a4a 0xa7c16e46e78dce) (w 0x26b40e3819b03b2 0x2906517845a947f 0x290e0d681a510b5 0x169a522c2830b4d)) (q (w 0x198c11f4a478dfe 0x292e14182c89493 0x29361ba836b08b1 0x14924b4c9690b4d) (w 0x147a527c0210046 0xca41894a518a72 0x214c4f24a5384f6 0x22060d0888093cb))) (q (q (w 0x30e09680c302a1 0x164a096c4fd0b49 0xd1c1df4a558a86 0x29661e8858a94af) (w 0x214252dc65f0489 0x6ac40d4a5d80fe 0x297e364878a9037 0x1112530c3d10e6d)) (q (w 0x60c3994a6381d6 0x3ac40c4a658f1a 0x29a6307858494cf 0x2352535c3cd0779) (w 0x188432d48d58c2e 0x1444ad4a6d83fa 0xa724adc25304a2 0x67a537c3250bde)))) (q (q (q (w 0xeac2c04a718406 0x29d62ca859b14e7 0xc0a53bc3830f15 0x29e60ec82af05a2) (w 0x1e2253dc99306ad 0x94253ec78f068e 0x149253fc1df03b2 0x10942074a81867e)) (q (w 0xbe017811c881f 0x2a0e12b820710c1 0x13aa542c4651209 0x11dc3a44a87879a) (w 0x224c2cd4a898f5e 0x2a361c183ba9517 0x28d2547c3830779 0x255c35f4a918812))) (q (q (w 0xb8a4abc4a5067e 0xf3c2754a93837a 0x12e4263875a952b 0x29062f78a40952f) (w 0x2a66279889509b5 0x2a6e19280b714dd 0xfaa3b9c4fd0ee5 0x136a54ec38506fe)) (q (w 0x1d7254fc3370672 0x70412a475d952e 0x142c28f4aa1949e 0xcf2551c5f30bde) (w 0x952552c3d907be 0x1422553c01f004a 0x862284c5650bd6 0x66453f825500a6)))))))) (q (q (q (q (q (q (q (w 0x161a554c1df03b2 0xcc08e4aab8a52 0xce444989a2955b 0x2abe29c85949347) (w 0x13c249dc3831275 0x20b45064ab19126 0xf8419e4ab38e42 0x25cc0038358956b)) (q (w 0x15a445f4ab78826 0xdd42a748bf8c1e 0x155a55cc5df03ce 0x1640a54abb83ee) (w 0x2afe308878c957b 0x1f7e27e87df0e49 0x1d2a560c0291415 0x1ee2561c46508da))) (q (q (w 0x1d4e561875308ce 0x2b0e3cd84770e8d 0xad42d780bf053d 0xce419d83e68b5f) (w 0xd62563c4f1158b 0x1e8a564c4130672 0xb6a3a9c7531586 0x1be42c24ac3856a)) (q (w 0x2b2e05e84548b0b 0x2b36228836b11e1 0xa7a567c05304a1 0x2b4617082db016e) (w 0xda569c35908b1 0xd6422b4ad586e6 0x2b3e567825488af 0x2b5e19b88c11015)))) (q (q (q (w 0x29d42f1842d13c9 0xc6c16d49e58bce 0x77412a4ad995a2 0x151453a41dd83c6) (w 0x2b760bc89dc95b7 0x5d24afc34112bd 0x21f427b4adf80fe 0x2b8e03f817295c3)) (q (w 0x2b9634980770c45 0x24da387c4810e1d 0x183c438444b8896 0x24de30689e690e3) (w 0x286a436c60f10d9 0x3e454949e7840e 0x267e1b7899e9527 0x232a4a2c1791289))) (q (q (w 0x185c37948cb8c2e 0x2b6e0cc8ada8de7 0x24024afc34712bd 0x18343ec49018c26) (w 0x25be30b896e8fb3 0x26da1eac61707a9 0x183c4cd49b78c22 0x29062fa8a409337)) (q (w 0x25aa4b8c61312e1 0x6f44d6496b803e 0x27fc2dd814895cf 0x1f4428289128293) (w 0x1f4627e85128a0b 0x726014851b0391 0x862489c3cf0e59 0x2ba61288acf045a))))) (q (q (q (q (w 0x1cca575c3370b01 0x1b5c2814aed879e 0x2bbe15882dc8a07 0x2bc614f8007038d) (w 0x1532579c01f05c1 0x8140054aeb95d6 0x2bd61488299033e 0x142a57bc05712b5)) (q (w 0x264c2a74af98ac6 0xcfc41c4afb8a3e 0x19dc1774afd8a4e 0x12ec39a4aff8c86) (w 0xcec21289629603 0x263c29a49638672 0x263e29c85e28a6b 0xb72581c34507d5))) (q (q (w 0x142a582c5e3056a 0x29ec2924b078522 0x2c2607a82dc94f7 0x21c2585c4d710f9) (w 0xa340cf4b0d87a2 0x2c4621385cc961f 0x1752068c0d10581 0x19941314b138a52)) (q (w 0x2c5606d86228ccb 0x2c5e197828d0649 0x940dc8b0f05b9 0x2c662f9850a804b) (w 0x115422d836910ed 0x2bce0108af290ef 0x2c6e1b8836f0bcd 0x1732382c7050b4d)))) (q (q (q (w 0x95a58ec297051a 0x4fc58b4b1f837a 0x2bae5758a74962f 0xb6a590c0f705b9) (w 0x6ec5874b23837e 0x24da592c2dd05c2 0x179a38cc60d0e32 0x2ca62f18b27940a)) (q (w 0x67a595c2830595 0x1fca596c2f505f2 0x2cc60398b2f8fd6 0x1d6a599c28f05b5) (w 0x5c43f98b358252 0x7dc37387f4966f 0x26ae29c89aa8dcf 0x18e259cc6630fe9))) (q (q (w 0x19fa59dc5a5060e 0xe0c3d2467f83ee 0x2cfe1ed833c967b 0x1d1a59ac1391669) (w 0x11523a3c0eb01ba 0x18545074b4181ae 0x1f72507c77d0e86 0x4e44ee4b438c2a)) (q (w 0x2b060028ac093bb 0x1d525a2c073077d 0x37c3b74b478256 0x1cda3a0c7470e82) (w 0x182a3a3c17f0302 0x183c392476f9492 0x2d2603f83c09493 0xaa40cb4b4b868e)))))) (q (q (q (q (q (w 0x10b42e54b4d839a 0x56c03384d8885b 0xfc45224b4f82be 0xdcc0468036948b) (w 0x2d4612f8792811b 0x1fd43ba81ab0f75 0x15a455d4b538486 0x2540f0827496ab)) (q (w 0x67444142758132 0x1a0634084a89107 0x8de11b82310131 0x1a425abc4b302c1) (w 0xf4c2b746918986 0x1314261869287a7 0x236e23988da8adf 0x2b42348c4c50d21))) (q (q (w 0x1b542804b598b3e 0x14741b3891496b7 0x2d7e00a81b096bb 0x77628f81dd15f5) (w 0x2d8617482e70c49 0x94a5b1c05f02b5 0x293c1ab4b65841e 0x211a1abc9930a4a)) (q (w 0x1bac2ab48478102 0xd3e34a834e9327 0x179234ac1350c31 0xf343ee4b67892e) (w 0x2abc1168a7496d3 0x15a44c98a4896d7 0x13cc26a8aa496db 0x6841674b6f89ee)))) (q (q (q (w 0x18242a984a896e3 0x2dce4a688928aa7 0x13da407c80f02e9 0x39c30c4b75954a) (w 0xde41b9859a96ef 0x1aee35d88c286f3 0x2a2a327c64f0c3d 0x2a9427c4b798a86)) (q (w 0x2df624684f296f7 0x10bc0b24b7f932e 0x13d42478aa49703 0xa0c33e4b8389e6) (w 0x2c4e3098b12970b 0x5ca2f4c5490bd1 0xd7c29b4b8781ce 0xcf25c4c5130a2e))) (q (q (w 0x16644298b8b875e 0x9140b682ce90a7 0x1a560988694971b 0xcac0d481a30c3e) (w 0x23bc1898a53171a 0x182c31686750cc6 0x2dde0718b76971b 0x202a5c7c47309c9)) (q (w 0x135c43f480b90fe 0x18825c8c4f509ee 0x24f25c9c07b00ee 0x10ac429493d87c6) (w 0x1fae3f5817490a7 0x11e25cac4b90e31 0x26ca23cc6490d6e 0x19262cc859b0af6))))) (q (q (q (q (w 0x192435bc3db1569 0x2e5e0fb8312956b 0xe2c1a183c90775 0x2621a1c6970d26) (w 0x2a9c518438b80ca 0x6fc51c82db159e 0x2db627e8b6c8d2f 0x482488c1e71221)) (q (w 0xf842cd41218066 0x12642f34b998a76 0x156a5cdc2fb0a7e 0x2e225cec72110d6) (w 0xadc16d4b9f8dca 0x4e431e4ba18562 0x2e9603f87f29747 0x2b42434c38310d1))) (q (q (w 0x21fc2794ba7836a 0x2e0e0c78b829753 0x2eae26a88931721 0xa2a4f2c9e50b29) (w 0xcc40cf428b8cda 0x1f5c275466d865e 0x2eb619f85228faf 0x1d9a4aac9550f89)) (q (w 0x29c1454baf84aa 0xd1c341428b80fa 0x8d41178aae8d07 0x2ece52e87669763) (w 0x1cee1e783cd0e75 0x2c7221fc43f077d 0x12e44534bb58862 0x21be4378744914f)))) (q (q (q (w 0x2b8a5dbc1a11759 0x6d412a4ae381be 0x1ec5724bb984d6 0x28a41fb84190732) (w 0xd8431f84a70952 0x1f6c30588a3105a 0xd8609584bb0e42 0x261225dc7c10ec2)) (q (w 0x1e4a02dc05b0ac2 0x1d43994561879a 0x261625c87288f83 0x1cd2572c6d10f15) (w 0x10d44214bbb8972 0x1aee35d8a289087 0x2342514c63f1451 0x9e433e4bbd8272))) (q (q (w 0x2f060fb88ee977f 0x179a5e1c1bb15a1 0x4cc3444bc58a72 0x181c1cf86f4978f) (w 0x9c41c546038c06 0x1bd61cc84a88717 0x1e643ac83610f41 0x1e861e1809c8eb3)) (q (w 0x5725e4c8430249 0x288c55e4bcb80ce 0x33c0ae4abd8766 0x33408d4bcd89a2) (w 0x1da63b487c2979f 0x47a4eac2f713a9 0x2c742f24bd1819a 0x2af655e816097a7))))))) (q (q (q (q (q (q (w 0x129a5c7c3c9171d 0x17924a8c4a912a2 0x67a5eac2fd0b8e 0x33c08f4bd785fa) (w 0xf243ee4bd98922 0x16e45224bdb88c6 0x12dc25a8692948b 0x6e0ed801a97bb)) (q (w 0x5725efc4b90f51 0x263a119c3330466 0x16ec4e54be18b8e 0x209e41382f097c7) (w 0x111a5f2c3ed0d11 0x1b22581c4451606 0x1ec03b8b0302d6 0x1de39186af08ca))) (q (q (w 0x228c27281690de9 0x1b2c4168077096e 0x1de232862f0e42 0xc6237ac17d0ead) (w 0x59c253431983ee 0x12aa0b3c3f113fa 0x67a1c4c1370712 0x6ac3e84b03844e)) (q (w 0x2fa6094817097cf 0x1a7a514ca290d85 0x1ca234fc3830256 0x4a442a4beb87d2) (w 0x244a42ac7870eca 0x24d2471c7dd11c6 0x6043a24a299452 0x2fbe23b878697db)))) (q (q (q (w 0xf3c39e84770e55 0x244a5f8c4e709d2 0x1e3a489c3cf1602 0x228a580c7950e4e) (w 0x1d0a5f9c4dd0eba 0x12e42734bef97de 0x2fde25c8bf097eb 0x6060c181810e55)) (q (w 0x34a395cba115a1 0x2fe60ad81610866 0x2a52388c0710e21 0x2fc45fb8bbb1512) (w 0x1761d2805c952b 0x1c439a81390e61 0x2a038c17302de 0x2fc607b8bbb81f2))) (q (q (w 0x28fa42ac8550f85 0x2fde45689ad0052 0x12725e1c19b1785 0xda622a845b06d2) (w 0x161224ec5290fc1 0x24044b7862f0bf6 0x29d22c2c3cd0a52 0x113444b4bfb8a7a)) (q (w 0x4ac3bd4897804e 0x5c459b8bfd8eaa 0x30060ea8afe97ff 0x296244fc0ed113d) (w 0x15c41ea46fb8df6 0xbbc33c8647066a 0x1f543f085c10b86 0x1be429483d30e16))))) (q (q (q (q (w 0x2bc456846478c5e 0x14a445f4af19206 0x231c3e6875a9807 0x301e3f78240980b) (w 0x15fc2be83ab046d 0x15f62dd8900846f 0x2a52604c5b3149d 0x640464c0b8d96)) (q (w 0x23611d8b508033 0xf4a582c2f51609 0x184c55543d38c1e 0x2aae30a8b8e8c27) (w 0x258a577c2b715dd 0xce45bc49638846 0x1a7e0bd869e96a3 0x236a453c611114d))) (q (q (w 0xdbc4e448db8c2a 0x52630681489393 0x2ad247bc60f11ed 0x5f41b04ab584e2) (w 0x25ac0118a2e86c3 0x2de6116819e945f 0x1c625c7c0df118d 0x18a43094c0d8982)) (q (w 0x1cd40bf87488c27 0x2a9446084f6981f 0x23065c184cb099a 0x123e279848f132d) (w 0x2a608c3d114ad 0x6fc57d4c13852a 0x1de4232877c982b 0x1df600189f48ef3)))) (q (q (q (w 0xda4facaeb109d 0x12cc49b437986f2 0x2e3e0bc8b8e95d7 0x9545538c0905c5) (w 0xcfc4ac4c09837e 0x2e9e0cd8ba692b3 0x305e19681290629 0xf64552887d1121)) (q (w 0x30661c186e69123 0xb8a4b3c45d12cd 0x268c19e4c1b9582 0x6ca265c4cb099a) (w 0x190c33486510002 0x91411182a30396 0x7dc3fa8319062e 0x15d4346866a8003))) (q (q (w 0x7bc1d182ad0512 0x54406186090c0e 0x305c260831702a6 0x30e3b0874f065a) (w 0x18ec40688150001 0x2832000c1390c6e 0x252448141538d82 0xa263bc87868447)) (q (w 0xcfc2d488810a2d 0xab622a845907d2 0xab2000c0011749 0x6d4567431989fa) (w 0x19a614c8b208747 0x1932335c08116c9 0xf3452b468d81ee 0x25c02f81928ef3)))))) (q (q (q (q (q (w 0x76c0e341938136 0x15f62be87949103 0x9124a4c88105c1 0x15f43c94b6580fe) (w 0x2da43c9457d8f1e 0xa5407b888e983b 0x30765f68c1c983f 0x307660e84770e89)) (q (w 0x3d422a89a7111d 0x11743ca87890b76 0x3d418c49a788ca 0x17540d082d88633) (w 0x14a441f85bb0b4e 0x26b216cc78f0f2a 0xb622d3c2e3017e 0x1c8c38586ff0db2))) (q (q (w 0xcfc1f4862f0e42 0x3d422e845508b2 0x15f460e84650f12 0x74430942d98f26) (w 0x191c24e8a490ad2 0xb0c2f5878f0f22 0x1e4c60e82d901fe 0x1e2c4c28790893b)) (q (w 0x115420283e90bd6 0x1174232878901ea 0xb6660e82d9093a 0x5f60be88110ead) (w 0x1cfc3a483610ea1 0x1e9c1b087bc893b 0x3d432643618ebe 0x119423b87890e8a)))) (q (q (q (w 0x62408d457d88ba 0x11543c44613818a 0x193622e84650c8f 0x2a223a4c0b50015) (w 0x35c07a8bef0f9a 0x204606b88d08ea3 0x1bd24c2c18902b5 0xac4159817716c6)) (q (w 0x1c4c3c54a89853e 0x2f6c3494b638f22 0x2f6e00780e50c46 0x129a4bdc97b1469) (w 0x1fa436088a312ce 0xae408b830892cf 0x27bc17180c1036a 0x3dc14c84090cd2))) (q (q (w 0x234406b8966822f 0x1bde37b8a8c8cd3 0x58a16cc2d90f2d 0x108c5694435886a) (w 0x2f72211c4130672 0x27fc2738623068a 0x11944fe80e901ca 0x1acc3c787950f12)) (q (w 0xd143444ad38d9a 0x27f44ff80e901ca 0xec56987e897bb 0x1d8a569c78b0bde) (w 0x11dc095849d0632 0x2a5c451866908ba 0xd8425d86d9060e 0x1d821b0c7670e46))))) (q (q (q (q (w 0x1cfc3af87630632 0x19a422e84770256 0x1b641838a971146 0x127656985f30e46) (w 0x1b2423b89a70e89 0x286225dc723060e 0xc643a2473f8102 0xc663c787950f22)) (q (w 0x6d44d3c269033d 0x2144037825704a6 0x2b2422c4bef81ae 0x239422e8bef08aa) (w 0x2c5c569800905b2 0x17bc24e84bb0416 0x307c005449d8f16 0x12e430187da8977))) (q (q (w 0x2b26232878891cb 0x1f7c3c84ad38d92 0xcfc58bc78f0f2a 0x684364845d08b2) (w 0x2b4c00580f7139e 0x1e2c2f7849d0be6 0x273e5de8776893b 0x2451f80d71765)) (q (w 0xd341ad83ea947f 0x27f43de8447088a 0x108e2118a348f7b 0x2f6c3f94bef8ea2) (w 0x18ac5ee878517b7 0x12dc25a87e90d66 0x1dfa5eec03b1146 0x12dc3de8bdd17b6)))) (q (q (q (w 0x2d0c31586b3096a 0x119401d87e91146 0x35c4e747bd8f12 0x12743de80090846) (w 0x2d0e23286c88f7b 0x11525edc13912cd 0x117414480f517d6 0x1e0425c86c9141e)) (q (w 0x1d445ed4a0f89ba 0x1b2425c87e90c56 0x12745078b430f12 0x1ef63de8a0f8bd6) (w 0xa1a1d1c26d0745 0x27fc2d489cb06b6 0xc1c3f486b307e2 0x22b451a42878e46))) (q (q (w 0x12dc143878901ee 0xb0c27384eb096a 0x13f404f862f0d96 0xab2143c77f0f02) (w 0xa1c22e82890ea2 0x1b643f4862b09ba 0x13f40058723060e 0xa1e3c2877f0f02)) (q (w 0x1ef41438ba30ecd 0x2fdc3264287893a 0xa1a144c75108b2 0x18ac1444287941e) (w 0x11745a187890fd2 0xa1c2f5849d0d92 0xa261d28392850f 0x1744317871711c9))))))))) (q (q (q (q (q (q (q (q (w 0x1b64239846f0a2a 0x2c5c2a8878f0e46 0x117422c833f0b06 0x169c0d082d901ee) (w 0x2c07b86c90c9a 0xab63de849d15a6 0xab456981170015 0x94208bc7bd050e)) (q (w 0x28b2143c26d036a 0x3d421142ad8af2 0x45e08b878a8727 0x12763c789cd0f21) (w 0xfa429383a70961 0x12cc1e189cb0ba6 0x228c3ee84fd0e16 0x1e3c2f887910c5e))) (q (q (w 0x17c424e43a78b76 0x1d1407a864d07d2 0xe9c23284770f12 0x262a1d3c7950b76) (w 0xe9c08b449d81ea 0x45e08b85ed05b2 0xd62a3803506f5 0x11943ac881108a9)) (q (w 0x2a5c3b388a308ba 0x2fca1bdc127027e 0x2b241d3c00b0276 0x1e2a25dc1170976) (w 0x4fc1bd841506c2 0xd8608b84bb0012 0x119432687510f11 0x1e2405e8bee86f7)))) (q (q (q (w 0x18ac52f846506f6 0xd8608b83610fd2 0x15c09f873f11c5 0xdee16c8361022e) (w 0xe9a25dcad30f15 0x1d121bdc11706f6 0x1174564845501ea 0x1e2a1bdc37b08ee)) (q (w 0x2c09f8a970cd2 0x49c1bd80bd082a 0x18d4605437b822e 0xe9e211875101ea) (w 0x1cfc52f84650f12 0xd8408b800900ae 0x19321b0c37b05b2 0x297c0058749017a))) (q (q (w 0xd8608b836106f7 0x105645184c70ead 0x4f420a44c78282 0xc6220ac4c70016) (w 0x117439186d9060e 0x1054232878908ee 0x17cc18cc11706c2 0xe9a20aca3f06c3)) (q (w 0x11943c484150e7e 0x45c004805714be 0x45c1bd836105b2 0x17bc18cc3190be2) (w 0x1d4425c896686c3 0x45c093860b0c7e 0x297c1b0878b0976 0x28d208bc3190bda))))) (q (q (q (q (w 0x10ac4784319817a 0x1194580878a86c3 0xe4c5f6437b8f12 0x1e545ca878a8727) (w 0x29940bb8b4f064e 0x31442686f509ba 0x2fb437a837b0726 0xc641c943a7822e)) (q (w 0xe9c5f6837b01ea 0x6941774319822e 0x1f842e985150552 0xe6422083eb0a5e) (w 0x12e446484e5094e 0x20b439186d90d96 0x1194317870b0e42 0x39407486210cf6))) (q (q (w 0x1e2c03b813902ea 0x182c31f82c30eee 0x2fb407f87890076 0x12e44bd40778f1e) (w 0x1ddc3c58139034b 0x1dc07a8721105a 0xdee08b8bed0016 0xfa42048a850f11)) (q (w 0xa6407680c50182 0x17bc39186af06f6 0x1d9c5f686f50f1e 0x1e2a18cc319022e) (w 0x2c03b80f5034a 0x1c844168bed024e 0x46a03bc11702fa 0x2bc44682df1102)))) (q (q (q (w 0x1d9c03b80bb016a 0x45c0bb831917da 0x15bc194871880ef 0x174c0ea852f05de) (w 0x18bc38585bb0fb2 0x3a430e86230cee 0x119453e84471362 0x1c8c357803b0f12)) (q (w 0x223a057c7770f2a 0x3fc16180af01ea 0x17d45448bed0f1e 0x137403b8a650016) (w 0x252430940af822e 0x1e542be87d905ca 0x2fb407684dd14ca 0x45c03b80af0dea))) (q (q (w 0x5f653e8442815f 0x19c403b85ed015d 0x1de08b80770dea 0x814019854d14e9) (w 0xe8c39f866b0e02 0x29941378bed02ee 0x15342cb40af89ba 0x57426c83370752)) (q (w 0x2d3c1998065046a 0xb7420181b505e6 0x17bc14c80c105c6 0x2c07680c5074e) (w 0x299437a826f015e 0x45c0bb84dd17da 0x2a057c2d900ee 0xe6440941a595ee)))))) (q (q (q (q (q (w 0x170c2e084e51192 0x175c3f086cb105a 0x86c25c862f0e42 0xb94179878b033e) (w 0x193417182dd036a 0x69405d80b5017a 0x2fb4532878f04de 0x45c26e80af024e)) (q (w 0x2cfa057c2d900ee 0x1c045e680990066 0x9bc39f805f0102 0xc4156819e834b) (w 0xb9427e86130f22 0x9e42dd87d90b4a 0x31407680c1051e 0x101c0be8788840b))) (q (q (w 0x1abc183820507d2 0x2c2be87950e46 0x299437a8177034a 0xb6403b8bed09ba) (w 0x5f608b80af0f1e 0x5f420582990181 0x69400580ed018a 0x2fb403b817705b2)) (q (w 0x2bc37a84dd14ca 0x2bc37a8671022e 0xfd45f24077822e 0x45e22e8454815f) (w 0x17c44d6801f10c1 0x1c00285ed0bea 0x28ba102c1bd02fb 0x3dc51b42ad800e)))) (q (q (q (w 0xbbe4e483e685bf 0xd6218cc1630321 0x24445e1437b86d6 0x2405a83948727) (w 0xe9e08580fa872b 0x26e2201c35308a5 0x75c56d440b8a72 0x26ac29c851f082b)) (q (w 0x131e24284f28977 0x120c49983ff1235 0x172418085e68a8f 0x153648b890f0a72) (w 0x15f621284310b6d 0x1e042cbc6f71419 0x21bc3b645c18ef6 0x17842d584508b87))) (q (q (w 0x2aca2e8c37106ce 0x1d5c3c8860d025e 0x175e3cb87770f16 0x282a175c2eb0e9d) (w 0x18342ea41c98392 0x203438688550bab 0x16e460286370c72 0xd6428c8a310b6e)) (q (w 0x2a7c2f58027089e 0x19a606b85270bde 0x136c292890910f5 0x2a7c22884250b62) (w 0x19a417587748cd7 0x2cd460381f70ed2 0x17bc3b3817700fe 0x17ac462800b01de))))) (q (q (q (q (w 0xbae12c802709de 0x1dec3c3860d139d 0x136c484859905d6 0x28c41ac85190afa) (w 0x5dc54f80d7004e 0x13bc46281c90cd6 0x2a175c5eb0bde 0x136c484887b132a)) (q (w 0x2a7c22a8409084a 0x23c57485988afb 0x9c1758861010a 0x7242f7866b0afa) (w 0x72627785eb118a 0x2d4c330862b166d 0x642175c77700fe 0x1d9c134826f17ae))) (q (q (w 0x16642f2825905d6 0x136c47889090b56 0x7242a389470a8a 0x2a7c2f785eb118a) (w 0x175a0e4c4ef02ee 0xbae2f785eb0966 0x136e011801f08b1 0x1e442b4860f0d71)) (q (w 0x15f63c987570f16 0xcb43ad8a0d0ec1 0x18dc406882d062e 0x15f22ebcb35180a) (w 0x2b743a146618bd6 0x1cc4361818f0c7e 0x4ac34f88c30cd3 0x1dec3c087550f06)))) (q (q (q (w 0x12cc0e486610ed6 0x17920e4c5ef0bd6 0xd642d58459074e 0xbac2f5894711e2) (w 0x2400284ef153e 0x1cc39641c98392 0x24d40958668874f 0x1e043aa87830d3e)) (q (w 0x724330876b0ef6 0xb8a0e4c5ef0bd6 0x115422c85b50d0a 0x2c2da8c1a8cd3) (w 0x16d64f78bbb08aa 0x7dc30680c30f51 0x30e59a87670ed2 0x208c061873f0321))) (q (q (w 0x18dc0f68631101a 0x35c07a8c050bae 0x17bc2f5859f0cd2 0x160c0bb85b50586) (w 0x2ad407a81908187 0x15141ac819f08b2 0x142a3894713a2 0x30c27785eb118a)) (q (w 0x13bc54f85eb118a 0x30e25981c90b6a 0x726306860f0f89 0x17bc3bb80c30cc1) (w 0x2a7c2a382ea8187 0xbae33080c31532 0x1dec3aa812b0b81 0x1094228833f05d6))))))) (q (q (q (q (q (q (w 0x30c27b8a990786 0x30e2f785eb0966 0x2b0400f88611765 0x20cc20480fb000a) (w 0x29342a1845101ae 0x62c4628a1506d6 0x30c2f5817709de 0x224c27b42eb8bde)) (q (w 0xbae06184d505d6 0x2ef442880730e69 0x2d4a2e0c1c90b6b 0x1c4046863b102a) (w 0x2aa4038c76700fe 0x179c2f085c70602 0x17bc2f5835106d6 0x7c43080708baf))) (q (q (w 0x3ec4be80051582 0x175c22884090b62 0x17bc06b8a150b82 0x5dc061818d0316) (w 0x1e2a038c5eb05d6 0x1fa43608b630272 0xdac50a44098392 0xfa42d584090bc2)) (q (w 0x17ac038845508b2 0x129a038c2eb0186 0x300c3d3436b8272 0xdac3d487ab0f5e) (w 0x16c428e87e90d82 0x174422881c907d2 0xf0c2f5837106ce 0x147630789208813)))) (q (q (q (w 0x1c427b84091429 0x1ddc17580c30966 0x20cc2da40718bde 0x2854526854301ae) (w 0x5dc277818d118a 0xbae26a889309ee 0x102645083830f21 0x1b0c31f892d0e65)) (q (w 0x35c22a83e906d6 0x10263c581390812 0x30c2598177031a 0x1c6c1b545ab8bd6) (w 0x7241f48409181e 0x1fec2e8845101ea 0x2a942f583e706ce 0x135425985ab09ee))) (q (q (w 0x30c175807109ae 0x1c62f787770bd6 0x30e0c087470e95 0x17ac3c889210f15) (w 0x1c42598181957e 0x72609c859680e3 0x1dda175cbed0f19 0x1cca038c5ef00e2)) (q (w 0x289c496876704de 0x18fc31681390eae 0x1e4409c8a0d0d86 0x12044298a150f16) (w 0x1c43c684b309da 0x28542be44098bd6 0x1e3403885eb0902 0x5e43a244098812))))) (q (q (q (q (w 0x120450a81798eae 0x1c4204878d090a 0x4bc196868080e3 0x3745de44098706) (w 0x12cc26e818089ab 0x1844273407180e2 0x17bc03887768303 0x135e2e3891680e3)) (q (w 0x1fda2bec1ab14b5 0x2acc3d945978752 0x1c05b84568b57 0x16c62a288fc88af) (w 0x2c2214dc0b70535 0x183c3c945b585f6 0x174626d891c8b83 0x22e22ebc56910d1))) (q (q (w 0xf7c47646318706 0x19a61a988988cc3 0x19ae2e187ed0ed9 0x2e6233bc6f50f19) (w 0x3bc08e467b84de 0x2040054681818a 0xe0c03a83c08d0b 0x20aa34fc7910e66)) (q (w 0x6645fd46b9879e 0x1cb60e08a168def 0x85a37ec46f0df9 0x255a3a1c05f00ca) (w 0x1d1e22a845907d2 0x14923a7c48509ed 0x1ae23a8c3550382 0x82c00546b98306)))) (q (q (q (w 0xd8621283608eab 0x1cc23acc96f0f19 0x1aec3c8473180e6 0x1a1c37846bb8eae) (w 0x1ae61c186b88d0f 0xb72378c5450b25 0xd8455b444b8896 0x26823adc07111e2)) (q (w 0x2a3b4ca151616 0x1dae1718a9301ee 0x1e0e4c78539164d 0x205a3c2c01f163d) (w 0x221c3ad47bd81be 0x224a3fdc9bf0fef 0x1d9a408ca1516fa 0x94e037807504a6))) (q (q (w 0x111240bc6b3088d 0x3843a246738ce6 0x19ce3c4876d0ce6 0x222a225c44b0b6d) (w 0x20bc33986b10622 0xbd42db83e90886 0x77c2b3819f055e 0x177c54585930462)) (q (w 0x1e2424b845d05ca 0x27ca188c8930906 0x38422386b50c7e 0x2ce4351444382ee) (w 0x9a43b3869f00ea 0x2ad4324873304b2 0x1db42258291033e 0xc442f185450886)))))) (q (q (q (q (q (w 0x1e2422e8a7d0706 0x1d14449878b0906 0x1ddc2838791092e 0xb345db84468623) (w 0x1bbc37486750d5e 0x102c1c184fb0aaa 0x67c17a876d01c2 0xb940ef85670af6)) (q (w 0x14e44c7892b1516 0x11743a287910622 0x1e242f785eb092e 0x224c2f6878b0906) (w 0x1b9a188c99710fe 0x1ccc2b3838300ea 0x9b413985930ece 0x1e443bb819f1126))) (q (q (w 0x1d653a82590f16 0x1d4449884910fd 0x171c2f685eb0bde 0x1d655883110bb6) (w 0x37c3b682fb0e89 0x1234278431181d6 0x24bc1d3444380ea 0x112435a863f02e6)) (q (w 0x644087843707d2 0x1e4145410f82ee 0x5cc3e6816f0d9e 0x112435a863f0cea) (w 0xa8415c843707d2 0x1db4087818b0602 0x43e0bb834705ca 0xa2e0b987cd0e61)))) (q (q (q (w 0xfcc23580111155 0x111c28a8a570776 0x1abc36c88090892 0x1d1414586390c76) (w 0xc4408782fb0bde 0x149c2f2889b082e 0x5dc1a385c50bc2 0xf8c1e1848d09e6)) (q (w 0x110c3c4894d0f1e 0x1e5403a83390a8e 0x1d42f6878a80eb 0x6845d740758f2a) (w 0x295c28a806f00fe 0xd1c1e188090db6 0x1e444618756821f 0x164c2e28b8a8517))) (q (q (w 0x1bc51543a78bc2 0x202436d83c10a2a 0x29f41c18a0d0d7e 0x10240f681f70ece) (w 0x1e443ab8777025e 0x251c29384098f1e 0x28542f585ef074e 0x1e2c03a84b30f2a)) (q (w 0x150c2f588c4874f 0xe9e03a8795074e 0x1e2c2f585ef0811 0x12cc50a85930a4e) (w 0xebc49584930f2a 0x1c41d3807510fe 0x1afa1d3c0750f2a 0x16442f5828b021e))))) (q (q (q (q (w 0x1e242f0878f0a4e 0x28542a385c5129a 0xe9c1ee84ed1126 0x1d425987950f16) (w 0x77c118819e8517 0x171c1ee8b5114aa 0x124c2a185e10bce 0x1d43ca828b110e)) (q (w 0x1d7c196877e80eb 0xd1c35884488517 0x1aa43af410f821e 0x43c3a6828b0efe) (w 0x2d1a087c7410f12 0x129a145c16f0f9a 0x5ca1d3c3170bf2 0x7c156440980e6))) (q (q (w 0x8e61018238855b 0x2c42221c959077d 0x11ae48b8bc50576 0x1da2246c05f02b9) (w 0x11d434944ed899e 0x1054551447188e2 0x179220ac5390be6 0x29ea23ac2f51586)) (q (w 0x2b4411387851632 0x151e0df8a390d2e 0x2c822c9c85309ed 0x3dc42545b7851e) (w 0x17e603f83be8bb7 0x18e61e284b709d1 0x8e619880650471 0x179a339c4b310d9)))) (q (q (q (w 0x29342a5469f889a 0x1ac606c86228d53 0x263a35fc1df174d 0x3f2373c2f51586) (w 0x1a22374c0050012 0x582398c41b0152 0xbdc4c84741846a 0x22f23a6c1bb0a7a)) (q (w 0x24623b4c92b0462 0xb023bfc61508ca 0x1f2404e442d885a 0x272415c11d0f9b) (w 0x20be033815d022a 0x1d121bbc3770071 0x20b4255484982fe 0x215603987329097))) (q (q (w 0x275a434c0770f2d 0x149240fca57103e 0xfc4452486f837e 0x223627e87c29103) (w 0x215244cc26d0ecd 0x130427a8757031a 0xf5c49384a50966 0x275c356882d07e2)) (q (w 0x270c29c878f08ba 0x170403a85f10f16 0x20cc241878910fe 0x4e41d348a1957e) (w 0x14243bb83a783da 0x20b4450837d0be6 0x275c35a86ad0c5a 0x1e2c29c83f10f1e)))))))) (q (q (q (q (q (q (q (w 0x1d42f889c30aee 0x21fc241878908ba 0x228655f85c11066 0x24fc0bb84090e65) (w 0x18fc4a287571722 0x1d406f89fd0d6a 0x1d14241878908ba 0x20cc43f83d7092e)) (q (w 0x1cca456cabf0b82 0x4a40398757127e 0x29f43bb87bd106e 0x1e2422e840b0bea) (w 0x142c24b87450906 0x5dc03a859f1142 0x22b43c5888709ea 0x20cc43f83d70926))) (q (q (w 0x1d5a249cabf0b82 0x20b42538777025e 0x1db407584490d5a 0x67c109824708ea) (w 0x1bc42f98509044e 0x26fc25989090b2e 0xfc42cf849309e2 0x20cc2e080750f16)) (q (w 0x23d43a24213957e 0x219c22481010eda 0x18cc31686af02a2 0xcb441886c30d7a) (w 0x124c3ab812f1412 0x20cc2e0807507e2 0x1dda080c78b157e 0xcf421881010be6)))) (q (q (q (w 0x13dc0bb82890426 0x26fc3c783470966 0x124c2788a9f0b3e 0x20cc2e080750f12) (w 0x29140804151957e 0x1ab437f85f30eee 0xfc40bb80eb0892 0x20cc2e080750f16)) (q (w 0x83c1114213957e 0x165c1d282b50a12 0x177419e85cd1212 0x26f43bb81010862) (w 0x544109876d0be6 0x12cc27b8177153e 0x13c44df878f068e 0x124c55f80750b3e))) (q (q (w 0x5463c488330b82 0x13c40a889c1110d 0x124c55f80750b3e 0x28520a8c8330b82) (w 0x167c27881511382 0x17042498abf00ea 0x254c3c841519066 0x150c443878b07e2)) (q (w 0x12cc3c488c50a4e 0x167c27889bf0f1e 0x17042498abf00ea 0x26f20a8c1511066) (w 0x20cc03a82138b3e 0x88e2e08abf0926 0x1abc22483110bcd 0x1e3c1a38a570d3a))))) (q (q (q (q (w 0x1bc1e187891066 0x90c3b342898926 0x165412c82690623 0x6840ec819f0af2) (w 0x20241df833f0a46 0x168c38387030cc6 0x17242f3891509f6 0x1d414489170b72)) (q (w 0xf741e184931066 0x2afc2e081511126 0x17c43c5428980de 0x1d414483f10af3) (w 0x1e2455f88330b82 0x177405884368513 0xb842d389ad05c6 0x167c27780eb0eda))) (q (q (w 0x224c249883300ea 0x13be06b8abf0b82 0x40408e81030e89 0x12cc50a84310866) (w 0x1ddc06b84ef09e6 0xfc440f85f30892 0x14540d085f10f16 0x295c34e86af0db2)) (q (w 0x15143c78019068e 0x1bc14485270a72 0x1e24249883300ea 0x54444983dd0786) (w 0xdaa00ccabf0b82 0x43a080c69b105a 0x7b40cf82f505fa 0xdf43b3850913ce)))) (q (q (q (w 0x40452b83bb0f82 0x17943bb85270b22 0x17cc4de889b0b1a 0x12cc00c83e30786) (w 0xd1c4498431142a 0x124c2cf89bf0f1e 0xf74443878b07e2 0x170403a878902a2)) (q (w 0x2caa080cabf1066 0x1ab433a86ff12d2 0x3ac14184490d6a 0x2afc41985c100ea) (w 0x279c0cf41038926 0x17942e48af1021f 0xa262d885f3178a 0xefc351863f0fe5))) (q (q (w 0xbd408787670f82 0x40c3b685b10512 0xf8c44983c30b3e 0x13cc0bb801902a2) (w 0x17cc3bb84930202 0x1e242f8878b07e2 0x2afc41985c100ea 0x9643e0881c8203)) (q (w 0x168c2ca87670e0e 0x15740d081d9021e 0x148c2dc85c909f6 0x14e448b8915178a) (w 0x40419f83470f1e 0x642f8878b07e2 0x1e24249883300ea 0x54444983dd07c6)))))) (q (q (q (q (q (w 0x1e3a00ccabf0b82 0x170419f83471402 0x2b8a080c7891066 0xbec279874502ee) (w 0x1a0c293876d0446 0x1e2424984fd0a22 0x1b64351863f0f22 0x142c08083bf0d3a)) (q (w 0x20cc03a859f0032 0x2afc2e083e30f82 0x3f2081c1510786 0x5f417d82e3072a) (w 0x9e414181a10eda 0x1bfc36c85a50a2e 0x4041eb869b0d3a 0x16e44de879109fa))) (q (q (w 0x224c24985e1084e 0x40c3b385f50eee 0x6428589650f1e 0x5441ee80750b3e) (w 0x43e2e08833157e 0x67c1348a3b1435 0x2aa408783bf00de 0x1d9c08083c30bea)) (q (w 0x142c4b2878f0206 0xf7403a859f0032 0x20cc24985e10b92 0x2afc2e081511126) (w 0xfc44a78a8c8207 0x17842dc81030f16 0x4041e187890926 0x142c4b2878f09fa)))) (q (q (q (w 0x1e440a883dd0b3e 0x20cc2e080750032 0x1a845a24103957e 0x43e29385110dba) (w 0xf8c39983c30206 0x25943c784fd0202 0x5441ee859f0a16 0x170403a80190f22)) (q (w 0x179a081cabf1066 0x1e3c27e8103021e 0xf0c249810112ca 0x5441f1873307ba) (w 0x170403a859f0a16 0x643c88abf1066 0x2b043aa85f68033 0x1f043b3825504a6))) (q (q (w 0x1ccc03a859f00de 0x164420083fd07c6 0x2afc44984270bc2 0x170424988330032) (w 0xd2c5218a6c8203 0x10c11080a7054a 0x16a42888513116a 0x12ac51085550b46)) (q (w 0x20b443586ff0db2 0xe0c27e869b0d3a 0x29c08083bc814f 0x1e3c1e185510706) (w 0x149c1fe878b07d2 0x270448d84270bc2 0x170444980750b3e 0x124c4198019157e))))) (q (q (q (q (w 0x17041f18854814f 0xe9c2844101957e 0x203441684ab06fa 0x4043f981390c6e) (w 0x29c3c885f30eee 0xff4213878b0b1a 0x167c4e0891b07d2 0x20cc249801900ea)) (q (w 0x5dc55f85c11126 0x1cc41a8408814f 0x115422880d7067e 0x167c0bb80a708d6) (w 0x20cc249801900ea 0x17041f187330786 0x26fc1b040a7957e 0x270444980a7133a))) (q (q (w 0x2afc03a859f0032 0x29e2e088330926 0x270405387fb09e1 0x1d42cf84930032) (w 0x6655f85c11066 0x1d2a03ac2570ecd 0x3843b640a78e22 0x88418b40e18e8a)) (q (w 0x2adc2064101844a 0x43e1f884a68207 0x1dea0a8c3f10891 0x1c8a0becc050516) (w 0x67a0ecc5a5060e 0xd142884223840e 0xa26236896084a7 0xf02145c6b30891)))) (q (q (q (w 0xa9635081750882 0x2f1a1a2ca470e41 0x12fc25e84ab0712 0x1ca41a48341105a) (w 0xfc41c186d30e42 0x5d41dc84488713 0x28e43b343a78956 0x20c015809a8773)) (q (w 0xf76445872487af 0x103656b8a15091d 0xb601680f1100d 0x18ac220c0190fd1) (w 0x12e435c449382de 0x13be29e859a894f 0x142603383db0139 0x35228bc0191145))) (q (q (w 0xadc50340d58866 0x15a430788de8867 0x16361e688f68abb 0x19822cac0bf0539) (w 0x643174495892a 0x10360c5840c8b47 0x2d8a1eec38307b9 0xfc438945a7907a)) (q (w 0x13ca2d8c7710eea 0x242c3c745c1910e 0x117c23186928b93 0xf2c1e386928bbb) (w 0xf2e1a388e0878f 0x1fda319c5bb11cd 0x20ea330c8ff0906 0x20413b4683949e))))))) (q (q (q (q (q (q (w 0x1c8234dcacf04ae 0xa0c477469d8032 0x183e30787e88d47 0x203a356c26d1449) (w 0x2ab235acc170252 0x22c41f246b98312 0x1b0e09d815a8d7b 0x3f236ec7c910a5)) (q (w 0x2b3a378c48316ce 0xa3414b8b2903c6 0x2982381c2d705a6 0x18ec314858b0e76) (w 0x1e4c551852702e6 0x35c34b878304b2 0x204532801900de 0xce41ba8bd28e23))) (q (q (w 0xa3414b8b290a96 0x9422a5c2d306eb 0x1c442a58713934e 0xb4c14682970e06) (w 0x1c4a2a5c20b05ae 0x2c72143c28d050e 0x120c2f28bb5158e 0xa5c0cf83750a8e)) (q (w 0x82c1698287051a 0x2042a5870305ae 0x76627e81d88a8f 0x11122a5c31f04ad) (w 0x6452e44458e0a 0x1c1642087b08e07 0x304c07882eb0e05 0x152c3b3471181ae)))) (q (q (q (w 0xb4c57982d70e22 0x6345d447119826 0x542389ca15127e 0xeb40364151868e) (w 0x5e45fc8b910e26 0x1c0c0cc854902ee 0xc8456c876706ea 0xa54594854b0a4a)) (q (w 0x2bcc16b80d7051a 0xb4c388802701e2 0x17cc14b850b1826 0x5e44088b908e77) (w 0x152c3b3870302ee 0xa3414b8b290a86 0x3c457982d701ae 0x1c4439d8c1305a6))) (q (q (w 0xa1e10582868a97 0x1c464da89bb01f9 0x13e409283e306f1 0xde60bb81790cee) (w 0x13c433b87c110a1 0x164600c82710b22 0x1cee3d6812d0f51 0x4ac3b1812d0ec1)) (q (w 0x4ac3d3412d8e76 0x234437f812d0ebe 0x16441bc80190d3a 0x17942dc8bb51086) (w 0x17cc00280d704f2 0x1d9c5948545033e 0xa1c14b828d0f06 0x17d416b854b05a6))))) (q (q (q (q (w 0x1bc433b8a5c825b 0x35c14a812d140a 0xa1c3b38019000a 0xb5c16982970a96) (w 0x299452e412d851a 0x1bc4388833b156a 0x6400280d70bca 0x2ed421a8b1c86f3)) (q (w 0x2b64096806106f2 0x15140cf87670642 0xa3414a82971652 0xb5c2a582d3050e) (w 0x4b640b844080c3 0x152c10582d704ad 0x104a143c54b0a8e 0xa1c3b342d7884e))) (q (q (w 0x1c4417784f8850f 0x28540b0806300be 0x2f22177c005027e 0xbbc0bc8b67092e) (w 0x7a60bb854903d2 0x2d9c24b8bb509e5 0xdd429f82ef02f2 0xa5414b8b2903d2)) (q (w 0x5dc030854b051a 0x4245e9406185a6 0x4fc02f815b019e 0x184175867714ca) (w 0x186169854b02ee 0x18414380d70e05 0x27e416b85e480c3 0x18618d806083d3)))) (q (q (q (w 0x19dc532813f0919 0x2efc16e428782ee 0x1244180429581ae 0x2ad42e28933131e) (w 0x1da214bc199033a 0xf441df42d396e6 0xbbe039872e85af 0x2742180c2f517c1)) (q (w 0xbd414885c70896 0xdd617d88048643 0xb8214ac29511a1 0x7643ca406180c2) (w 0x76600c87910f1e 0xb6a1bcc46509cd 0x15142cd406180c2 0x6e417c8060884f))) (q (q (w 0x1d5c0bd8732886b 0x112e179889e82f7 0x1d3216fc00705bd 0x18445fa449184e6) (w 0x152630b8a868a8f 0x19a203bc61500ed 0x2e41ca454b866e 0xd8619c83608173)) (q (w 0x115a1cac01910d1 0xce401a4457817e 0x16460c4882e806b 0x16122cdc3390d79) (w 0x6240d245858c2e 0x184600c866a834b 0x2c5a03bc5cf00ed 0x6743c146158032)))))) (q (q (q (q (q (w 0x183630686328cd3 0xd230bc61716d1 0xcec2cd403587c2 0x166e00c8bb287c3) (w 0x29ca0d2c1410349 0xa5e55788bd052e 0x28ca2d6c5ad08a1 0x199c13246338656)) (q (w 0x8b442742658c8a 0x1ebc49a87c28cd7 0x286c3b346bd8eca 0x12940938b568de3) (w 0x6d43b347118956 0x1cbe57c8524836b 0x1e2c3c68a970d75 0x5dc0af81788d77))) (q (q (w 0x1d2e03281628e77 0x52c0a3804b02c9 0x51e119815e8097 0x7160e281d70ded) (w 0x8ce50f81e31449 0x1cea0ebc1d71219 0x52a39dc1770096 0x24042474d80a2)) (q (w 0x58433b475f800e 0x4e446e476182ee 0x155433783bc8ec7 0x1d964f686ee8cdf) (w 0x1a02309c0ef0c25 0x2cc43bb477b8fa6 0x1e0e00c878b0e66 0x1eb62dc8327114d)))) (q (q (q (w 0x58a060c0ef0181 0x57a3dec0490e9a 0x9b44d3404b8096 0x25c0c488ba8f83) (w 0x120427847f38132 0x1f2437647fb90f6 0x9b421346ed8856 0x1a6e107869a884f)) (q (w 0x139c27583c90add 0x13ae1d086c489cf 0x1b165c883df0e25 0xf82361c0c50d85) (w 0x2b8443e8aa507c6 0x1bb44df43e1927e 0xbec4e346ed8a72 0x20b42a9471381ea))) (q (q (w 0x18bc39087630e2e 0xbec5b347638272 0x48c15c811c900b 0x203e59a8bfc900f) (w 0x169a408c4971789 0xa922d3c0190e36 0x28943b342a58c56 0x205e02a83b28e37)) (q (w 0x212a40ecae30e89 0xe0c34e8441054a 0xbec49c481f80fe 0x1ccc0468b0c905f) (w 0x17b403848318f26 0x20d60038a909067 0x20de45189130fb9 0x155241ec59f1381))))) (q (q (q (q (w 0x144a1ccc399073e 0x22f20eac1d5039a 0x29921cfcaaf0756 0x2082420c177132e) (w 0x1dd2421c299016a 0x11943ee47738ee6 0x14de37285369097 0x67a100c65b0401)) (q (w 0x1254443465b85e6 0x1ccc20688488dcb 0x214e2f58790909f 0x5823bfc4b90efd) (w 0x2402f80d3057a 0x3c4424885081a7 0x1e6a15ec01901ae 0x1cdc3d287b7014e))) (q (q (w 0x1cde0038ae6814f 0xfea3cdc2f3179d 0x9a412847b78836 0x13da424c1bd0406) (w 0x12140bd81771122 0x3d4433c67702f2 0x12542e0486982f2 0x17060cd8878892b)) (q (w 0x77652781c103b9 0x21e628f81e715f5 0x2d6a43fc0f10e6d 0x7dc3fa87e71726) (w 0x2e4c2be85008fcf 0x97430f81970c96 0x7dc5aa87e704b6 0xd9c2d689768c97)))) (q (q (q (w 0xcf44f18931067a 0xe7c4da8933122e 0x120c27b45ad8a72 0x15144f885e68fcf) (w 0x26b418f82e28a8b 0x1cbc53d8007004e 0x2eb41df472f95f2 0x2962125c06f0496)) (q (w 0x6341f046998d32 0x222e128876687c3 0x123e56b8887091d 0x2dfc266880b110d) (w 0xad4030829e899b 0x240c2f281c708ae 0xf2434941c7978a 0x11c445187dd096a))) (q (q (w 0x115e3f486cd0c72 0x12aa2c9c59309e9 0x1b0409988d1014a 0x91c53a480b8fd2) (w 0xfcc07283a69123 0x185c1e6843e81cb 0x10fe1578820874f 0x2daa358c6b108e1)) (q (w 0x6fc03b489f8a72 0x2d7445e48a1837a 0x133c27948a38a72 0x1d260288748914f) (w 0x56c3de84ed0329 0xbcc5d082b90dd2 0x2045918821037e 0x149c12544ed8092)))))))))) (q (q (q (q (w 0x1e4c1e88a590497 0x1d5c276819f04d2 0x208c31488090e12 0x18dc31d880d105a) (w 0x17c43c5813902ea 0x20439985eb0f2a 0x17cc3bb80190016 0x1bc5918a7f01ae)) (q (w 0x1d240df825104b2 0x212276c8211076 0x214231bc00904ce 0x22c047815b02f2) (w 0x18dc0cf8ba1010a 0x13b400480ed015a 0x94453f806f0e92 0x2c8c0df80191076))) (q (q (w 0x1cba045c82101ae 0x83c0df876b0bd6 0x11b43f0408b8116 0x1e242938b2d0f2e) (w 0x2a4c54185230e8a 0x14013801f01e2 0x208459182e50116 0x22e2f981bf0032)) (q (w 0xaf2047c0190fc1 0xaf6137873300e6 0x161c18982250c3d 0x23bc37c862d0d2a) (w 0xaf43c9862f0c16 0x7b4293808f05da 0x9c3c282590a46 0x2c150800d154e)))) (q (q (q (w 0x6fc00c829f135a 0x17cc04582790eee 0x24442b18a7e8543 0x6fc1478ad10612) (w 0xaf607f808b0be6 0xaf44d686e90541 0x173c07f85f3037e 0xaf646682d68543)) (q (w 0x1be4404824b0b15 0x9641e8862f0e4a 0x99c3c9824b8e66 0x2a0c12887c105db) (w 0xbe40cf8309840e 0x64004828f15a2 0x1e5c2f9808b037e 0x17f42d244ed8542))) (q (q (w 0x18b437f85870626 0x18bc30587210df2 0x14940f6852709f6 0x2c01387850a46) (w 0x1a5c3c9869b04b2 0x66c0ce82f50dce 0x1e5c276829f135a 0x1ddc0df80190542)) (w 0x17cc3ca808b04f2 0x543 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,220453289410566),(12,129),(13,126455515504777),(18,6899911046515666509959),(22,6752269527285920596103),(23,65289410570967669760229511),(26,72845750544066088493457553),(37,544759510679549847462585991314),(45,15906463915),(46,66800715464475091397607563),(48,1121499123901980838),(56,133605495619799),(58,93469629595694),(59,1035928528602734689),(69,1058472918307455151),(70,131951059410991),(71,66527433523256),(83,40213690672051463397749079811142574112),(87,34759827421229969580310534),(92,8634067138824306352275),(96,64987511238522682488291475),(97,123155504037921),(100,64383048328715367900954771),(104,4949432886693967323635782427803794),(105,4462655047742850250367179798225035),(106,995394484165582994),(112,100065759387671),(114,104584702257691367991099411),(128,1414190210337841178),(129,73148498570862451714842824),(135,12765664863547799822362),(139,118211594076249),(144,65289410679054060817121425),(150,48384350666774),(163,66497783078335928956305556),(164,36574249204355436173115448),(168,12618090917005437362198),(169,1932103070188789786),(172,121508719665298),(179,856757874586225719177231654945),(188,10470228001),(189,10470162465),(190,10552519497145680920598),(192,1585320401323098144),(201,554660008236408864685138469000),(203,222104838832168),(210,72845861093901949281116299),(218,100616656707630),(226,72846414748439485005226118),(227,338961451488722772878842636294408990163078),(228,3948017612972710477883),(234,1612345298024603689),(235,100617193595030),(236,1089999768120098866),(238,9150666051479267565703),(244,9187568539678109270162),(255,32038452888361113923944458),(256,14905446625006609326090),(258,120408805597319),(265,1121523865396904051),(273,1058444880224018600),(281,1040455770481967273),(283,8855504637145870639246),(284,71333523232276441975726225),(293,69821997018356037245206641),(297,13208337187768711700553),(303,95667176218673),(306,4132304886632550826000),(314,594274089419844137426158207116),(323,8265132239754171080737),(324,1540297598853333017),(325,1932092074401251350),(330,55617339787097661344317466),(331,616567590700045578468744102033),(333,102266997989527),(336,599234011929386045506318958617),(338,15827698274045075341326),(342,1089990971020664967),(350,576522879408152590),(361,9187573055923462873261),(363,1504264402646474766),(364,9150666050926625685601),(367,1035948325248360595),(373,15033630753),(374,72544072369873157218230400),(375,100065222246415),(384,9187573055923462529205),(386,136351858475160),(387,3449203),(388,4766938241377984623486453196865664),(392,1360182748199043086),(396,544750442739634438176733528204),(400,9187573047676252905653),(410,220457719136328),(417,8276050094276458852959615952977930),(418,576524531696025650),(423,15053002578592818323462),(427,1040455773099180175),(432,126458670014677),(436,74961665925842512922214550),(437,1558296054712647739),(442,1121523865665069209),(443,977373488317800582),(444,106390195037559124419862560),(445,128108541304966),(452,576523981403414615),(453,72845455256526777952116878),(457,8929264587446643253417),(458,1117019163707097185),(460,1630361895557537869),(462,183624683593798),(463,1121528813870227632),(465,1085468127255666827),(467,100949475338879189205049358),(476,1040432681274490926),(483,224307956056145),(485,576517383058546710),(489,1657386792259428429),(490,13577312604388663763017),(491,62870636662092568835793031),(494,576520133112717354),(496,123709487816849),(501,27506272503542194532073478),(513,7969961829224621981831),(516,157232310435857),(517,9187564043226314383574),(518,132506251927705),(519,995415378779332754),(522,1121528813870080169),(529,73148498570861897797746822),(531,1121528812326477993),(534,614091407504369007302144311444),(537,136904768463029),(538,1121499123834757255),(543,8523229028602338467990),(544,428),(545,12323397936960361390094),(546,35063091916325800731099158),(549,100617461899411),(555,15053119678231718658073),(565,9187568552323835429075),(568,1837521980254421017),(570,1121515066753458342),(572,36271058496239748084465688),(582,66496823744058005491163275),(583,1085491219952566425),(584,8892371075658583056529),(585,2147696662),(586,8302021240245686837393),(589,9150634522432981614804),(590,972895729294188615),(595,576519582685814801),(605,75264524655623515695136942),(611,1013430876867133593),(613,8892384612849502888155),(614,1121528813467689120),(618,4722776342875020197913),(619,9187573055923462799541),(621,118761685377159),(627,15054128501591082991648),(629,32946770778245046251094044),(631,1085494517749383337),(641,224308023345251),(642,8966176093294126874824),(644,72845344589573134576918664),(651,53332488683552),(654,508965587939713083),(664,13208413748962376736809),(666,36271648864101102147436584),(667,15053083657681976754216),(672,1121523315305275561),(674,1121528812863619241),(675,1585320401255989280),(676,1585329197751664672),(677,118210990121095),(678,616566985868164852638689968280),(681,7708172342584394489531290641326106),(686,63779258589244),(688,16106922065),(695,224306882388040),(700,1925210),(702,4722830383870988599310),(706,544997684231807064),(710,62129588412464),(712,4462667441652123926058495919726737),(713,1085491219214500000),(714,1089987120515678387),(715,132505983885488),(717,11677204502),(718,1085481871217631337),(720,114852675747837181495312435),(721,413),(723,1089999767314554906),(725,70730425165314363635752986),(726,9187573055923462791344),(727,134704335896755),(728,856725237389530740534217719834),(730,1121514516997619865),(731,968375087236817043),(736,131953543487632),(737,136351656902713),(740,13208904651218371756102),(744,534855084408654759800486330503),(746,1693419988130267192),(747,13355951674953587712047),(749,972895731307700371),(750,1837521980254511180),(756,9187577545777181294761),(764,183623811121199),(769,7707632597100673135379230344486984),(773,3539072),(774,66528171884636),(775,3506289),(776,1116992773346967574),(777,64986551913254707258335368),(778,1089999768119722022),(779,62128917250080),(780,213856219643910),(781,1666398390298755122),(782,216055242899462),(783,213308745809960),(784,222652312666118),(785,224851335921670),(786,224853617901608),(787,3449143),(788,3481969),(789,3514655),(790,3547451),(791,3383424),(792,1630365194696540251),(793,14020102020550418194477),(794,3383583),(796,12987084341976249245728),(798,70371898556442),(799,3547423),(801,216057524879400),(802,218256548134952),(803,118761349890134),(804,9187564032779745624237),(805,492779048254790489421641704333317222293522),(806,945838393240854617),(807,162181455118376),(809,162179173138438),(810,3350823),(811,3186987),(813,833266547921584281),(815,2482304),(816,9187514500331140153544),(817,3547439),(818,1918682085339255078928),(820,9187568552323835166893),(821,74962293182675219765354664),(822,103916399558813),(823,3984978658962830868494),(824,120407060603014),(825,1711489362019835964),(826,3547447),(827,15033663521),(829,1085494517279613073),(830,576493741612089370),(831,32644945066126123295170586),(832,65289927079803932852248712),(833,8523413676186657964167),(834,788210208870621318),(835,2990435),(836,3099395317538511470598),(837,218258695880776),(838,986407080079843475),(839,34458149440711615975153682),(840,222657614946376),(841,224306009833544),(842,213858971246598),(843,1040432681274704047),(844,12359895052267089690641),(845,72544219934816898037104779),(846,416),(847,9187523502031762817175),(848,3514703),(849,4722884429266077171738),(850,3187027),(852,8855486620552029077654),(854,1085494515534741673),(855,3449175),(856,29319734988387194905903110),(857,3514711),(858,265739867751890958),(859,132505379938449),(860,65289410557456870878118033),(861,8634085152669837819918),(862,12766263920372089061496),(863,8929061901823307538601),(864,3514715),(865,56826413324833400894414988),(866,1121520013012082833),(868,53332421574688),(870,3514721),(871,1396163716999209010),(872,53332421509152),(873,4722776358269995270214),(876,3449191),(877,3481959),(878,132505983983792),(882,1013431426891325585),(883,9187564043223428407462),(884,117657945956491),(885,3481963),(886,9187568552323835470024),(888,1085462629361762350),(889,1657386792460812385),(890,10469777441),(891,1085496168560328873),(893,576522881690107921),(894,2454453841690544221455374980022290),(895,3416435),(896,6494024117452704669832),(897,3154378774),(898,8634112177563386011744),(900,940939013525417476616874319901),(902,3449209),(903,1013431426891849943),(904,856711332602670283501880361034),(905,75264229494199290384801945),(906,1558304301049856059),(908,66528171753532),(909,1040428282355720238),(910,576522881690370096),(911,3383631),(912,3408000),(913,3440768),(914,3473536),(915,4722884453457749278807),(916,576519582350270546),(917,8929075414271926919334),(918,1040428282691068039),(919,8929264580849372061862),(920,28110587807869520008265734),(923,8929061901823173116039),(925,544759510679549843063935483937),(927,1085463728873414795),(928,71636972158769917806723212),(929,8633859946850014077069),(931,65289927034732198289293326),(932,85222285762694),(933,66497856833785376934101137),(934,981886983751221391),(935,1013428127618302105),(936,1040455773166362759),(937,1117015867252736089),(938,842269349062525062),(940,123152886366296),(941,8486497689285307326664),(942,123159933321309),(943,9866182799),(944,8265132240304329556001),(945,4722848418613416132667),(946,1634856696474238998),(948,1121528813870252205),(949,7932924208295196278922),(951,576487143736950822),(953,8634112154473641828406),(956,12322934004627232448526),(957,64987289796530653948436616),(958,17531416866987303042629638),(959,544988887333396560),(961,119859250855968),(973,55315034689386229911437448),(976,6493974569610130817105),(982,134702858772571),(987,12470512455318239862802),(990,4462669911486872336897757622165643),(992,132503232192687),(995,12322934004627232448586),(996,14832836817),(997,9150621011627119288416),(998,66801158213357756927279240),(999,1008908577555570715),(1000,13208386729564038815782),(1001,119311441690777),(1002,13872496542763753201752),(1003,38689205292379183064989710),(1004,66528171720760),(1005,576514084792041504),(1006,576514084523606048),(1007,4722884455657577693222),(1008,576527279736946744),(1009,9150666051479267909830),(1010,7933045819780329840787),(1011,1121520016703488160),(1012,3506304),(1013,70370489188366),(1014,576491542320398358),(1015,166578159304718),(1016,1040450275608043655),(1017,515043206896254627164032450700),(1018,11142315338119512449038),(1019,8486515705333084250312),(1020,1711434386102509621),(1021,614091105974079552172769075408),(1022,88521223381088),(1023,1044962122311065775),(1024,8338468814851498491950),(1025,1121523864993988761),(1026,1121530462734835865),(1027,7969808679346279465096),(1028,3481935),(1029,576510785048805395),(1030,3416379),(1031,119859250954267),(1032,9187564043226247004313),(1033,36573880323514957748928556),(1034,3481903),(1035,71334740861516985543000203),(1036,2066283061724913516558),(1037,4722830383871055749134),(1038,1288113062150529056),(1039,481935193746563098),(1040,1040432131183337622),(1041,3416445),(1042,1121530462063755417),(1043,4427475311459307946008),(1044,213310893555784),(1045,4482848325663525781442146834940040),(1046,3416411),(1047,1121523313090437255),(1048,1657456613932228655),(1049,16309264599),(1050,1094501167717859475),(1051,65892213201737008997400608),(1052,1044962120432017583),(1053,1040432130981970062),(1054,1121528812863561843),(1055,13208413754460270542886),(1056,1085488470703603745),(1057,8966158051953823932563),(1058,66196252509633430609363084),(1059,842269899086766219),(1060,8892172917275381571719),(1061,4722911471756710117408),(1062,118211795427475),(1063,1085491215791685665),(1064,70370891841550),(1065,1990762),(1066,1179663),(1067,65289669010057027776749704),(1068,17833685210871661313736710),(1069,1918659564040838266886),(1070,32340684347767820887670790),(1071,11142315338119445266446),(1072,8633913992245169733770),(1073,1121530461929537689),(1074,7969930299079226622057),(1075,118207970197537),(1076,118209782186017),(1077,3416427),(1078,1711429987989159996),(1079,1040455772025577647),(1080,1657386792460615728),(1081,10469482555),(1082,118211594215559),(1083,995413729243398294),(1084,9150666051479267647654),(1085,9150670557827942711496),(1086,123709622509772),(1087,8929061901823173140615),(1088,4722884447410435317786),(1089,136351858401432),(1090,1121529363693240532),(1091,123709890977992),(1092,128658296430691),(1093,96768433111086),(1094,9150638968851158327395),(1095,8486326530506415587462),(1096,72846414752939236207714471),(1097,132506252378321),(1098,123709555318944),(1099,14564253847),(1100,132503030800430),(1101,136905573990569),(1102,1288077324331466777),(1103,9187564044875917033643),(1104,824254950284402785),(1105,9187564043226314358960),(1106,576511335945879578),(1107,1013430327178428573),(1108,53332421525578),(1109,3357685765020355543046),(1111,1121520016703504534),(1112,1080987620124303517),(1113,130307833176236),(1115,73752592532275843088703636),(1116,1630365194696540234),(1119,62129588469840),(1120,1013430323420274833),(1123,1288061931168702486),(1124,1558298803491651610),(1125,1585329197751697440),(1126,2744448),(1127,70373710807054),(1129,70370891841553),(1130,1657386792527921249),(1131,61057026490673648194666635),(1132,1085494518957400233),(1133,1585333595798052896),(1140,55616491349509745386070151),(1141,576509136654090295),(1144,1035946675981140168),(1145,118761685926023),(1147,62129588273200),(1148,123709823778849),(1149,109413756493959),(1151,1121520017039089872),(1152,544999334170386520),(1154,1540287703315832914),(1155,1288077325875019802),(1160,1040455771153162409),(1162,1044962122311319752),(1163,1121530463808970968),(1167,123709555343393),(1169,59485386977857125768675234441385836614),(1170,73752592536779443454320793),(1172,576519582283071558),(1173,1121528814205984976),(1174,157232310468625),(1177,9187573055923462799573),(1179,1711434386572542012),(1181,576519582283071502),(1182,1085491220019650705),(1184,127558852591655),(1185,183623811153937),(1187,9187564044875917402320),(1189,1040449725516660871),(1190,9187573055923462873301),(1192,104576326562183575138156550),(1194,9150521906047507890285),(1197,792729753094414482),(1198,3357699280767241740306),(1199,36271648796553706417479720),(1201,1080987619922960528),(1202,9187564043226314358984),(1205,118211594018951),(1206,3099395317538511511562),(1207,62128917282904),(1208,14020070494803673833564),(1209,8929206035155875692742),(1210,1085494518957547718),(1212,224851335962634),(1215,132506990485703),(1216,972895730301067417),(1217,15090940898555117887506),(1218,56825306493165181198278796),(1219,968389381894381703),(1220,6937411063155642406598053234081868),(1222,1630361895557636173),(1223,1121530463808970936),(1225,1914089222441812010),(1227,1085491220020101280),(1228,27506272508045244403736594),(1229,202317723664461),(1230,1085491220020125856),(1231,1089990971021205705),(1232,8929264583050610270409),(1233,1085496168560730313),(1234,118761684885527),(1236,121510733349021),(1238,8929061901822569136274),(1239,1121523315238314134),(1240,1540294300318351379),(1241,1121528814004502732),(1242,136903762043084),(1243,1585320400987529296),(1245,136903761952921),(1247,9187568552323835470040),(1249,9187564045425740357849),(1250,101716906614956),(1252,136905439715529),(1253,576524531696156754),(1257,134706416484541),(1258,65288746528717261354746001),(1260,132506990280785),(1261,1085496168560664777),(1262,10551947470167238508569),(1263,1035946675981058131),(1264,53199119357155448965939336),(1266,9187564043773251289260),(1268,1288077325875019790),(1269,121510599155912),(1273,10551947485560669921312),(1274,74962293200719305290121384),(1275,13208332681419164295238),(1276,1089990971155439762),(1277,100067437764751),(1278,12618090910408166268950),(1280,1121528813870399686),(1281,134706416558269),(1285,972895730300936330),(1286,1558304301117038618),(1288,224854087524358),(1289,222657211752454),(1290,123709890822301),(1292,1085463728873414798),(1294,1085463728604979342),(1296,1630361895557619754),(1297,8117414157133615882380),(1300,481935190055428110),(1304,98416425255046),(1306,1035946125889290374),(1308,1040432681274695830),(1310,8523413684433464967302),(1312,968382784086392978),(1313,31131758528153741401669642),(1316,3473521),(1317,11437499272096421175334),(1319,127008760782983),(1320,1121528813870399654),(1321,1414162722278776874),(1323,1504258906229702670),(1327,119853277708320),(1329,1540279456911474743),(1330,15033565217),(1331,3209985700644520198158),(1332,1657386792527921232),(1333,1504264404458881038),(1334,17531121683048928624328710),(1335,56826413423925238221193362),(1336,842272098110234792),(1338,1085496168627437740),(1339,14630608971),(1340,136351858450599),(1341,1040455773099180166),(1342,15436791879),(1343,101716571013289),(1344,127008760971335),(1349,1085495068646342832),(1351,1504261105521393678),(1353,968374537145409671),(1354,871584749101188862991967985696),(1357,56826413423925238221193367),(1358,3357699280217485934598),(1360,1040455770549117063),(1361,127558852501670),(1362,123709286916241),(1364,1053944579802652841),(1365,1585333595798208585),(1367,1121528814205984944),(1368,1085491220020134100),(1370,1121528812594897041),(1372,131957033476281),(1373,13355929156955920621615),(1374,39216688545572550453213186462837874828),(1378,131955691233424),(1381,972895727415115923),(1382,1049465171511795922),(1383,96768768655499),(1384,8929061902373466046630),(1386,941344690761965702),(1391,157233317101590),(1392,1013428127618662560),(1394,119853277642784),(1396,8744810635517526139046),(1397,1711489362556772412),(1398,9664471121),(1399,103916131229846),(1401,101167351849095),(1402,73448995856160252103032966),(1405,9150666051479267508390),(1406,1040432130981437511),(1407,2103172047373022330904),(1409,98967926169768),(1410,1121523862846480534),(1411,1053967119656853683),(1413,1013431426757615773),(1415,842273747646120104),(1416,134706416476340),(1417,13872496542763753201720),(1418,1841985993033531402),(1421,136903225057464),(1425,1040432681274720431),(1426,8523238036351483216022),(1428,1121529363692978356),(1429,11437499272096421175318),(1430,136901614297260),(1431,576510784042172430),(1433,828762948898177171),(1434,119857236893723),(1437,1292596872448065586),(1438,1008926170479853643),(1440,118761685925911),(1444,183623408468015),(1445,1504258906229653551),(1446,1819518574713471015),(1448,1121528813467541680),(1452,6863017558368784269427),(1454,1044962122311319761),(1455,10847144907794660253719),(1456,1842038771873669164),(1457,1558374128561045530),(1458,166029410254886),(1462,517976086736068650),(1463,1013428674152865937),(1464,1396207697397170198),(1465,9187573055923462873297),(1466,1013428677642551441),(1467,213858702778378),(1468,130304208887976),(1469,8302025743848803926161),(1471,1121528813467697312),(1472,66498926925102680015872140),(1473,123709823328401),(1474,4722884429816101527578),(1475,1288059732145324039),(1476,891425031574052344718489354278),(1478,4722632225487585665066),(1479,1288077326143430681),(1480,1121520016233332893),(1483,11585037196439035723823),(1485,1121523314298642585),(1486,576519582752784426),(1487,1010267275345448851108805279782),(1488,103916131229862),(1490,1288079525166833696),(1491,8929061902373466005673),(1493,9187564039927443488925),(1495,96768164479022),(1496,1121528813870096557),(1500,824254950418817166),(1501,968374535333232778),(1502,576510784042172438),(1504,4722848400468722704410),(1505,8929264565456276480169),(1506,1121528813870317752),(1509,66498483964537087903039633),(1510,66196547657538609962229900),(1512,65288783476248604570755222),(1514,1121529912375025817),(1516,75263491412736369298186390),(1519,1053962166686457949),(1521,576527280475226194),(1523,108203104088588605979025455),(1524,1288061931168702478),(1526,10201341985),(1528,118209782145162),(1535,10552519497145680920590),(1536,3874072990348069928984),(1540,8966158051953891205255),(1542,544998782937825309),(1544,12322934004626560786446),(1546,74962256293718160435437736),(1547,172627285393437),(1548,32644945142686766466457614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c0cf80090611 0x11b43cb84750a82 0x6fc00c82a108ba 0xa862f987890116) (w 0x1e4c41d82670495 0xa3c3e08b03033e 0x17cc35f808b0032 0x5dc204424b8ece)) (q (w 0x1d5c383815b0c7e 0x13ec2dd86b50b4a 0x1d2402487330f2e 0x9bc3738a7b00de) (w 0x35c107869b1076 0x2c0ce82b10566 0x1afc125829f135a 0x22c13c8777037e))) (q (q (w 0xa843a2887f0f2a 0x88a024c7670be6 0x1a5c12882af05ee 0x6fc15087450092) (w 0x2bd2024c7670116 0x1a5c1288aa103ce 0x2fc22a4223837e 0x2b4414f829b1572)) (q (w 0x1592125c19d04d2 0x2c34d80550b1e 0x1d44125819f051e 0x1afc04581bf0ffe) (w 0x92e41d85f30bd6 0x1e5c0b985bb1675 0x1d14373873302fe 0x28c407a869b0102)))) (q (q (q (w 0xabc4d68af301ae 0x9e40df819f051e 0x17cc2f587950116 0x9a4176429b80de) (w 0x20ec12584fb0536 0x17cc2f586bf0032 0xa3c5dd89ac8497 0x1afc125820f1606)) (q (w 0x17ac04585f3037e 0x67c2b18910841f 0x1a5c12882af040e 0x22c2f58049041e) (w 0x1e2a024c767037e 0x27641df408b8292 0x6443c87251012 0x1bc437833f037e))) (q (q (w 0x1d9c34b80490a16 0xf043468a768293 0x1243c881bf14f6 0x20243b3886f067e) (w 0x640a485df0e4a 0x142c527806f0ffe 0x2c3b386970092 0x9240298a4f15d2)) (q (w 0x1d9c024850b037e 0x6fc44b84748293 0x1d9c024850b10de 0x83e0bf8408840f) (w 0x182c07a863f0e8a 0x2bec137873314f6 0x244d680d7040e 0x9544308b03000a))))) (q (q (q (q (w 0x6fc00c83930292 0xc7c3b380490a16 0x17d4236808a8293 0xbcc3c487970e8a) (w 0x82c538876b05ea 0x3b4441408b85ca 0x83a103c2190016 0x1ccc3a2860b0c7e)) (q (w 0x2b3c581826f05e6 0x35c00c8879040e 0x2c8c01389110116 0x21bc19f81491042) (w 0x6fc3ca80490a16 0x1dac53d408b8ece 0x6fc17a8b03159e 0x24444378821004e))) (q (q (w 0x12428581491646 0x30a013c08b0ece 0x234c07a8869109e 0x35c341801914f6) (w 0x8cc57d826f0e66 0x9c12880490a16 0x29ea045c767037e 0xb5a061c1bf01ee)) (q (w 0x2040a4c7330d32 0x173c40080c30016 0x143400c82c30116 0x21bc19f87ff0a4e) (w 0x1bc024850b0d06 0x9c12882591076 0x1e4a045c767037e 0x67c3e082670292)))) (q (q (q (w 0x22c51c8821055e 0x944119806f04b2 0x149c19f80271076 0x6428587ff10de) (w 0x9e0248767037e 0x1d5a045cafd088d 0x20cc3c587bd1452 0x1d14374817f0bda)) (q (w 0x67c5d082b905e6 0x21456782690bde 0x7e00f87330ebe 0xabc3e085b30445) (w 0x1e440f3801f1042 0x1d9c0df80270092 0x1ef455886ba803f 0x113c41985ed086e))) (q (q (w 0x1d14374889702fe 0xaec15c82f31042 0x17bc0cf82911742 0x2141d18acf04d2) (w 0x12400f88390046 0x1d9c0df80270ebe 0xa443e0401f8e66 0x7c061cb230d2e)) (q (w 0x2a00fc0270ece 0x1d9c0df8acf1812 0x149c37d4149804e 0x79e39987930032) (w 0x79c41c833f0579 0x1e4c3b3801904b2 0x1d7c0a48733003e 0xcfc00c82bc803f)))))) (q (q (q (q (q (w 0x1e4c13b81e31072 0x95441d82270e66 0x5263b381bf003e 0xf3c23b81850fad) (w 0xc644ce41858032 0x6143c680fd1066 0x140048057009a 0x1e5c15c8ba10e66)) (q (w 0x30c17987450602 0x67c148882101ae 0x20ec113814904da 0x9c0df801f04aa) (w 0x17bc43040c38ece 0x1d9c0df801f0186 0x196a00fc0270092 0x215400f40c383be))) (q (q (w 0x1cec3b28a20803f 0x7b42f688330f16 0x17bc04087771076 0x1243c880f717e2) (w 0x30c41080d71742 0x6fc43c84fb0572 0x9c1488b2305ea 0x9bc133826b033e)) (q (w 0x22a07ec01f0ece 0x11b43f487e10d66 0x1d143cb80fd0f12 0x35c17280c305ea) (w 0x67c14888211646 0x1d9c00c826704d6 0x81a045c01f004e 0x56c0bc40c38bde)))) (q (q (q (w 0x1bbc31f817302ee 0x2abc3c985690aae 0x2cb45bc82290456 0x1a5c3c880c305ea) (w 0x124421806f03da 0x208405680ed01ae 0xa643b58a7b09f6 0x94456780270016)) (q (w 0x22c39681bf04aa 0x2aa200fc767003e 0x22c34b801f0bde 0x7e3b38049004e) (w 0x5d2024c5ef0eed 0x13ec3f1408b8272 0x3f62f687948187 0x1e520a4c5bb0ab9))) (q (q (w 0x13f431841858bde 0x1cc221840883c7 0x138c54e83ba83cf 0xd1c1e5844908c6) (w 0x81e3f486b30d42 0x83e25a84b71051 0x192a111c1f71719 0x1bac141827b0502)) (q (w 0x182c39282230cc6 0x9262f587948457 0x92e31d88090bf1 0x1152128c0dd0e89) (w 0x2164189427b8b5e 0x22e03f808a8503 0x156a147c0731821 0xf2a0fdc1fb070e))))) (q (q (q (q (w 0x24ec3d742918032 0x272a14cc0190f86 0x1bac2aa87290bf6 0xa6e00c83830e4a) (w 0xd2c34589f71251 0x2e740fe8a6d0cb2 0x6439186d90706 0x1ee41e187fa8543)) (q (w 0x283446482990966 0x1e8c1508043007e 0xa6c1fb83f107de 0x1f142b3856b0ada) (w 0x1b0437581e30aaa 0xe0c3f48725173a 0x1f0c2fa84fd0f5e 0x1efc2f787950be6))) (q (q (w 0xfe00c823b0616 0xf741e183d112a9 0x643e187af0532 0xa8604186848533) (w 0x1e4a15ec8350f29 0x10b2176c7910292 0x125c24a41198232 0x5ec0bb88c08613)) (q (w 0x19cc3c8431982f2 0xcb43c985eb1706 0x5ec31787170eae 0xe8e00c867702f2) (w 0x1e2c260876310a5 0xcb40bb83a3091e 0x643ab867702f2 0x229438b85a08747)))) (q (q (q (w 0x130400c862f0cfa 0x4a40bb848f0f16 0x1d5c33b8179065a 0x1e5c2f882ec8797) (w 0x20b4384878b0612 0x18bc3908717101a 0xcb40bb87950796 0x1d5c33b817902f6)) (q (w 0x67a184c3a30032 0x1221d1c76909ae 0x6431e40498612 0x10b604087668797) (w 0x1c72184c3090eed 0xfc45f144378032 0xe1425544438032 0x4cc0724449826e))) (q (q (w 0x113e2e4879281cb 0x235a236c95d0779 0x10143ca448f8102 0xa7e2cf829e880b) (w 0x172a24ac5c70f29 0x167c2e644b78b3e 0x13b62cf850a89af 0xa72285c5b30f29)) (q (w 0x167c209429d8b3e 0x150600c85d88827 0x1e522adc0190ba5 0x167c20843ff87fe) (w 0x157600c85888823 0x18122b1c0190c11 0x6427445878032 0x139600c84e489d3))))))) (q (q (q (q (q (q (w 0x17da2c4c0190c0d 0x17143ca45a18b3e 0x162e00c858a8b5f 0x22122d9c01910a1) (w 0x643f645c58b3e 0x172600c88ea8b8f 0x1e522e5c59f12e5 0x25343ca45cd9266)) (q (w 0x176600c86d28ba7 0x1c8a2efc0190c15 0x6439245eb8032 0x17be00c87288bdb) (w 0x26fa2fbc0190e11 0x167c4d045fb8b3e 0x18162cf89c88bfb 0x1c9a303c59f133d))) (q (q (w 0x167c4d646098032 0x18be00c87dc8c17 0x280a31bc59f13a5 0x6449d463b8b3e) (w 0x192e00c87de8c7b 0x1e5232cc0191395 0x643ed45058a0a 0x19ce00c88ce8cb7)) (q (w 0x2e322a9c0190aa5 0x643b7467d8032 0x1a1600c881a8d07 0x2e12301c0190c05) (w 0x167c395468b8032 0x1a6600c8a948d1b 0x2e9a35ac59f1785 0x167c30a46bb8b3e)))) (q (q (q (w 0xb6600c82d88c2b 0xab235fc0191779 0x167c21142ad8b3e 0xe4e2cf83928847) (w 0x15f2038c0710f29 0x64452457d8032 0x11ae2cf846a8da7 0x18e2334c59f0cd1)) (q (w 0x6444046398032 0x40e2cf81028dcf 0x197a374c59f1621 0x64351465f8032) (w 0x135600c84d48d47 0x2e721c4c0190711 0x641ee46ef8032 0xde600c837887bb))) (q (q (w 0x1e5237dc0190fd5 0xa5c3ca43018602 0x1c1e2cf8b28852f 0xa520f4c59f03d1) (w 0x167c0ec42958032 0xb4e169879483b3 0xd12384c59f13f1 0x6431943458032)) (q (w 0xc8619087948c67 0x20da253c019094d 0x167c2d3471d8032 0x1c8641987948b4f) (w 0x2cba391c0191781 0x6427347258032 0x1bb62cf86ec89cf 0x16aa053c59f014d))))) (q (q (q (q (w 0x6422b45ab8032 0x1c9e2cf873688af 0x1e52394c59f10fd 0x167c0e3472b96e6) (w 0x16562cf8594838f 0x1cba2d6c5ad0f29 0x64405472d8b3e 0x9e2cf80268e5f)) (q (w 0x24a239bc0191095 0x64103473b8032 0x1d2600c88cc840f 0x8aa111c0190445) (w 0x167c08c40198032 0x8ae1d187948233 0x1e521d1cbd50f29 0x97c18840498092))) (q (q (w 0xc463728b8284bf 0x2112090c4990241 0x122c13d44998312 0xbec41285b501ea) (w 0x167e4b1841284f7 0x11022dac5a30e2d 0x1a720a9c4c102a6 0x10042e246e5905a)) (q (w 0xc5a3b2c4550ec7 0x4bc260832d0aa6 0x9ac133819e825f 0xcb614185c6862f) (w 0x264a2a9c1bf0e59 0x1e3a2e3c5ed09fa 0x17b4375855709fa 0x157c3c881ed0ace)))) (q (q (q (w 0x12c419d84108e5b 0x8b42af88b30b02 0x3052208c0570012 0x11345bc858f08ea) (w 0x21bc1c982550c16 0x2427681bf0ffe 0x157c116821500a6 0x1fc32f8244889b)) (q (w 0x1dac2a9460b8342 0x32c0b14553837e 0x1dae2af87908cbf 0x91e5288247113d) (w 0x1e5a3b7c8910a3d 0xc1c3b682830c36 0xfa412387770bd6 0x15fc20884b1089a))) (q (q (w 0x13b402d85a11166 0x8b410a80570e5a 0x3ac167405b8abe 0x13c2208c283042b) (w 0x1d8428b444d890a 0x1d842cd45a188ba 0x168422a859b81ae 0x3422d0c75d167a)) (q (w 0x104c2d0844d060a 0xa6439e40d1896e 0x2cf4278845d011e 0x1fc0bb85c30d32) (w 0x5840b180cd0fe6 0x110436685f501a2 0x1d9c2f686eb0ab2 0x149c29e858f16f2)))))) (q (q (q (q (q (w 0x71451e851f14f6 0x13b40f685670976 0x24002876b0e5a 0xc74029804d00ae) (w 0xcec459820b063e 0x16c2bf85810756 0x1a0a047c22d0abe 0x9642c78aa30342)) (q (w 0x7b40c88767012e 0x265c1058053009a 0x22cc1d584f106ee 0x1cb4276808f11b2) (w 0x160419d80050afe 0x3462af822d00b6 0xbcc40881110231 0xc74278899701a2))) (q (q (w 0xeac19d88b3063e 0x23c46c8b790b02 0x16c2bf872d09da 0x2c92068c22d0abe) (w 0x13402b82f30b36 0x2de4459820b063a 0x1cb4276808f11b2 0x8b42af805b0afe)) (q (w 0x1c74053411181a2 0x163c04b87610ece 0x236401c89150ea6 0x166c1b440a789da) (w 0x2c12053c5f5014e 0x259417a81c7112e 0x71646c85391402 0x15c0688111014d)))) (q (q (q (w 0x22cc18e8053009a 0x17d419d84130756 0x23645bc81c50012 0x15fc2c08337011e) (w 0x1402d820b045a 0x29e2af84ed0e5a 0xae416d860b0ecd 0x23645bc80a702c6)) (q (w 0x82c459857f011e 0x13402d831d063e 0x13b411681ed00ae 0x2cf2026c72d0abe) (w 0x25c34c8191132e 0x29ec08b854080af 0x15a02dc24d0f2e 0x2b402d80971082))) (q (q (w 0xe42e182c10166 0x2a8418f85f5060a 0x15e191831d0cbe 0x1b043ae860d0d79) (w 0x4644cb405b8882 0x15c063805b09e2 0x1b3438686eb0ab2 0x159c22085eb0bda)) (q (w 0xcdc2fa876b03da 0x91c19d84b70756 0x197c293831f0aa6 0x2de42c78aa10016) (w 0x13b410b876f0a7a 0x16041d8857f0e5a 0x864191831d1166 0x136116855f009a))))) (q (q (q (q (w 0x1e2a02bc4590f11 0x136026805b81fa 0x7b42b383dd0f21 0xc82026c04d0abe) (w 0xaac1a2408f8a0e 0x177c316827f172e 0x288c0a58160812f 0x15e19f8056814f)) (q (w 0x2b63b6828303b1 0x1e3c3c88be70ed9 0x31e03e81748167 0x1b043668aab12a1) (w 0x159c2c340d18882 0x24dc27585868223 0x45404a41178b76 0x64611783328233))) (q (q (w 0x2dea0e2c2b70605 0xcc50a80cf022a 0x85e03f86fa838f 0x79a10cc18d16dd) (w 0x1c2116c6350e3e 0x1b6c2f6424d899e 0xaae14183448533 0x25d215cc97f0b95)) (q (w 0x15cc2b142f392fe 0xb2c5af82c88643 0x9c4032809c8597 0xdde093815a86d3) (w 0xeae27f8b4d0b49 0xb5c28785230f1d 0x198c350852704be 0x2342ef8441086e)))) (q (q (q (w 0x1ccc1e887670b06 0xfb4210865884bf 0x94e1b182528763 0x67a1b1c33f05ad) (w 0x9a45e289170576 0xcec25b426d84da 0x1e2c60687568843 0xbb61768796886f)) (q (w 0x113627f86870ae9 0x102e4b2840b1079 0xd12087c4c1021d 0xfc434586e70bfe) (w 0x16d443644b78506 0x3e607c87268983 0x572275c18d114d 0x1102027c04f00b2))) (q (q (w 0x62424640598516 0x123643987768517 0x141e0bb804f0ced 0x1c2287c2830c35) (w 0x1740b0451f8826 0x35c37d405d80c6 0xcec269851e8a7b 0xcdc50a89968a83)) (q (w 0x99c11c45538676 0x11b623683be8473 0x67417a802500c1 0x11043508b48804b) (w 0x9421a819e8ab3 0x1e409b8170804b 0x157e06c8b14886b 0x5bc2d9813312f1)))))))) (q (q (q (q (q (q (q (w 0xbac22b84350abe 0x177c31f878d0e8a 0x6142f984ec82df 0x15ce35b859888af) (w 0x3222bac5a70f11 0x109443b40c98802 0x5fc399442589b2 0xd742ad417f8e8a)) (q (w 0x1a22297c52f0a22 0x1294255803d073a 0x11a423088ab0ce6 0xe9c2d9403d87e2) (w 0x10d45bb820e874f 0x18bc28b862b0792 0xd7439d44618882 0x2d62252c4df041e))) (q (q (w 0x1d242fc44df9666 0x1a040f2811e8b03 0x62e06284850316 0x18ba0f2c23b111d) (w 0x272096c12d076e 0x11521dbc3c304b2 0xdcc570458f890a 0x1a040c58037066e)) (q (w 0x103e28f840e806f 0x5ea28fcbab16fd 0x1686532859b909e 0x169e58282f50d3d) (w 0x1ddc2dac68b0ed9 0x15541108a6c8bf3 0x1f42110c3831442 0x4b42d942998532)))) (q (q (q (w 0x1e4c1478732825b 0x20c50e428f8f1e 0x182e5bb861e8107 0xc5618980430629) (w 0x18d618b80cd1309 0x492341c26f0f25 0x2a092c2ff1376 0x5dc04c83d700be)) (q (w 0x299415086f517da 0x137453286b709ba 0xf5e2b483dc8543 0x1b9a1eec0d7059d) (w 0x5ac0b489fd09c2 0x1a1e1a3867282d3 0x1a261cf89b5122d 0x19a629c866913c9))) (q (q (w 0x1a661cf89b51789 0xaee34c82bb0d11 0x196a21fc43f1471 0x1a841e283bd0736) (w 0x9cc27746998882 0x36c2af834e89df 0x36606c8620869f 0xf0603e834b0781)) (q (w 0x1a7e3c581390eed 0xd7435ec619041d 0x128c1dd83bd0026 0x18321aec4350266) (w 0x11bc41443bb8972 0x18ac21a8b7708c2 0xc9c34543bd8882 0x99e1338a648947))))) (q (q (q (q (w 0x1bd6079802b100d 0xa82386c7190f2d 0x181c12642a184de 0x2ddc37d4607942a) (w 0x1c9e07988e88e3f 0x6a430f86950e3d 0x90c0fa81ef0346 0x7d62ef86630482)) (q (w 0xbe24480f3005d 0x24a120c3510679 0x5fa04dc09b075a 0x152c4d4471f87c2) (w 0x13da396c2eb0cee 0x1c3e0bb872d0e1e 0x12bc4b5472d91f2 0x19dc3e98067012a))) (q (q (w 0x2994175802b02ee 0x17d40c8473d8e5a 0x1cf424c8161019a 0x5dc3e98067013a) (w 0x299401586770e1e 0x215a24cc72d05d6 0x19419e819f06a6 0x136c04a435380ce)) (q (w 0x47409180cf06a6 0x3cc01584990dea 0x1cb4175867714ca 0x5dc2e8449982ee) (w 0x174427b8a648ba3 0x13dc17545d182ee 0x17460bb85d10e1f 0xba387c1770e1d)))) (q (q (q (w 0xbe27c8a1502ae 0x48c08e80cf06a5 0xbc532802b0dea 0x5dc2e8870f01e6) (w 0xbc27b8676805f 0x7140b2402f82ee 0x67c066879b0e4e 0x122c079836904e6)) (q (w 0x19c0bb802b013a 0x121453286770fa6 0x8c42bf4157805e 0x55c12483970766) (w 0x144b582ad0a82 0x25404e8499000e 0x1f4c03381770056 0xbc2428a650cee))) (q (q (w 0x5e438f82ea805f 0x13ca017c02f02af 0x29940bd8485142a 0xbc1b9817702fe) (w 0xbac1f08178838b 0x5e20e2c1c50056 0x77c58143538e3e 0x100a12ac25504ae)) (q (w 0x13cc2678a15081e 0x3cc08e8007019e 0x7140bb8353090a 0x95c06a84f284af) (w 0x3cc2428807023a 0x714003817706a6 0x104c0c280a681ab 0x1c0028761095e)))))) (q (q (q (q (q (w 0x67c11783ad11e6 0x26c37a812303be 0x33c26d854b067a 0xbac0e280f3023a) (w 0x5dc532802f0cee 0x23cc19e854101aa 0x47406780070a96 0xbac0e2817701e6)) (q (w 0x1a1208ec0d50cee 0x67c135876700fe 0x23ec08d876d019a 0x299433b82eb02ee) (w 0x271212bc78f04b2 0x26c1178257056e 0x7140bb802306aa 0xbac08e87d301e6))) (q (q (w 0xbaa011c0d514ca 0x1e3212bc0d5130e 0x1e5c22e83738b0a 0x11fc35b87930916) (w 0x35453282eb023a 0x29dc3374403805e 0x842a7852109f6 0xccc04d819900de)) (q (w 0x1e4406685690322 0x104c0a5824902ba 0x19dc0e283c302ee 0x1e4c1d6848b06de) (w 0x14532847f0d6e 0xbc3e484030f1e 0x1f4c0118257000e 0x8606a82eb023a)))) (q (q (q (w 0x3f42dd80c30cb1 0xfa4201878f0042 0x122c3cb802304ae 0xbac08e847f0d6e) (w 0x8606a802f14ca 0x1c244a54023830a 0x17d41b980230f1e 0x117407980070042)) (q (w 0x1adc3c9848b0f2e 0x2994175811d08fe 0x1c42010c02f01aa 0x1e441c184410d82) (w 0x116c1f484130492 0x1e2c1b9878f06aa 0x117407980070bea 0x1adc3c9848b0f2e))) (q (q (w 0x5dc0108a6508fe 0x19dc01787d3075a 0x8e06a82eb023a 0xfa43b682ab0eed) (w 0xd5429182570386 0xdcc2ad878f0a4e 0x3f42d1870b0b76 0x1e4c0108023014e)) (q (w 0x1f4c3cb86b7075a 0x11743e4848b08fe 0xbac33b8a65023a 0x5dc002802f01aa) (w 0x58419381488043 0x17c2f881410f22 0x8e532867702ee 0xbe203813d0961))))) (q (q (q (q (w 0x149c08987a1117d 0x1e5c24585c5104a 0x8d42b987930046 0x33431b81910666) (w 0x1e441458bcd02c2 0x2c02f85f10282 0x840bb80fd005e 0xbe532867705d6)) (q (w 0x1e3c29d83510a45 0x1bc12c89fb0d0a 0xa8404a809d0ece 0x2c02f81770d6e) (w 0xbac01986770042 0x219204dc2c314ca 0x9641df858b067e 0x30e04a809d00de))) (q (q (w 0x1a1412189410f1d 0xf7206ac5df0cc6 0x3ce33e8459047a 0x19d4079807f01a9) (w 0xc9c31a40d58bbe 0x123c0f687010626 0xdc41b380d50ece 0x26c3c983cd0186)) (q (w 0x177c37c86a10c5a 0xa0c3c685a30882 0x2c02f877702ee 0xbac01986770042) (w 0x12b443b409b94ca 0x134404d876d01ea 0xbac4d484d30fa6 0x2c0a0802f0e42)))) (q (q (q (w 0x1ae204dc6770042 0x3bc06289a90fa6 0xbac01784d30136 0x642017ca650cee) (w 0x17c1458161019a 0x35647b87928137 0x24c1e186b704b2 0x1e4419e8033012a)) (q (w 0xe4402a838d179a 0x19dc175817700be 0xcc3bd409394ca 0x51a079c4d31352) (w 0x304079815f0562 0x24c00580c5080e 0x19dc175802102ee 0x19dc017867114ca))) (q (q (w 0x5dc263402f8042 0xbc38f802f099e 0x90a017c02f0632 0x1a8433183bf076e) (w 0xe2049c4410bbe 0x3ce04a809903c2 0x44e43e860709e5 0x2b5208ec3e10611)) (q (w 0x5dc07786810316 0x114a09ec4850042 0xf9c20783670a7a 0x1cc562889509e6) (w 0xbc0bb869f0e66 0x5ec09e840d090a 0x1e4208ec11d02fe 0xffc228413d8e76))))))) (q (q (q (q (q (q (w 0x52e12787668283 0x5720c5c2490f21 0x24419e83a91596 0x3bc0bb86810d72) (w 0x160400f4091818a 0x92409e41998bf2 0xcfc1ac8199027b 0x1a7c3c583c30042)) (q (w 0x5941938489005e 0x5dc3e983ad0f92 0x47433b82eb018a 0xeb40ae80bd08b6) (w 0x31404887d30f92 0x19dc175817701de 0x25ba048c11d14ca 0xbc3c6878b0972))) (q (q (w 0x117453286b70f26 0x7341674199823a 0x1cec153867503fe 0x1a8c196821f0bbe) (w 0x1db42fc8283042e 0x104c22a80d701ea 0x4f40e1c02f0d3e 0x1ddc17583c3067e)) (q (w 0x2c01d802f0f16 0x664010811d0122 0x1e2c25c86d28123 0x474017869f0f1a) (w 0x2440cc845107d2 0x243ad804a8123 0x4f6017867702ee 0x4f400584010fc9)))) (q (q (q (w 0xd644c085f9064e 0xce4017869f0042 0xbac067847f0676 0x31c455413d8cee) (w 0x1e5c06b83f708e6 0x10941b584a909ca 0x18ac3c584b30bf6 0x3d42fc41998d9a)) (q (w 0xbac1b583e908aa 0xc9c25c81c58eee 0x1e343c581770096 0x7fe33b802f0d3e) (w 0x1ddc0ff81990881 0x1b94017869f0f1a 0x105c19d813d109a 0x19dc17580cf08fe))) (q (q (w 0x12c3d68924827b 0x4f403883ff109a 0xcec23f80cf07ca 0x1e2c3c680910672) (w 0x5dc08e82eb0cee 0x572048c3c3005e 0x5dc3a740d381a6 0x4f60ab8091023b)) (q (w 0xae20ccc3bb0f19 0x30a0ffc87b0672 0x2c02f878d09c6 0x5dc19b80330ef6) (w 0x299433b80910042 0xfa4287876c8187 0x30c1ac88f11302 0x840ff87931202))))) (q (q (q (q (w 0x1a8437c81570122 0x16ec34e86ff0882 0x1e3c2d181990ace 0x1ddc017878b0f2e) (w 0x21ec3c940c3827a 0x30c22e84891202 0x2442dd81990ace 0x1e3c3cb878b02ae)) (q (w 0xaf2061c02f027a 0xdcc3c9413d81de 0x1e5c1c783b30aee 0x7fc38a879083ff) (w 0x1104360845d0fa6 0x7fe532805f0f1e 0x27404a874d0135 0x11641ac836d042f))) (q (q (w 0x28d41f481ff047b 0x1ddc038809102ee 0x2c02f802f0f16 0x1240108157027a) (w 0x1d9a0ffca650186 0x96418b806f0d0a 0x334083809d012a 0xed4534424f80be)) (q (w 0x159c2bb87b50f96 0xcf41d984b90df6 0x12ac36983830f22 0x1b043c583e907fe) (w 0x95e2d186f90882 0xcc12b810d11e1 0x13c093874d012a 0x3d43b6824f02ba)))) (q (q (q (w 0x2c02f81ff01ae 0x840bb8a650f1e 0xbc03880490122 0x13e0ab80c3027a) (w 0x1c4027848509f1 0xbc0bb81570186 0xcb43b6404f8122 0x179c06b80f505ca)) (q (w 0x172c3bd837b0846 0x1d6c1b083370066 0x299433b802100e2 0x5dc3f382eb0916) (w 0x7a456688028187 0x3d43b6832d05ca 0x122c010842301ae 0x28d435c810282af))) (q (q (w 0x55c07780c5109a 0x122c53286770042 0x2f45e5410385d6 0x3144268455067a) (w 0x40c3bb415781de 0x24402781770fce 0x1d3404c4103805e 0x17c025828b0322)) (q (w 0x3d4127876c83d3 0x17c0f4823d02ee 0x40c1d1813d0016 0x19dc01780210186) (w 0x122c3c7877714ca 0x5dc04887e705d6 0x17c10b404f809e 0x159428c87648187)))))) (q (q (q (q (q (w 0x208418185ef0f22 0x6441148099010e 0x2fc0ad82b7033e 0x47c01883e9017a) (w 0x5dc340845508b2 0x2402780910042 0xbc3c580c501de 0x4f622e87588207)) (q (w 0x4f43c9826f0db9 0x7d4600413d8966 0xca4385807f0ab6 0x1c642d18259044a) (w 0x21c04c87d90c1a 0x1e5c2dd813d0ece 0x1c4081845d0916 0x1ddc03383af074a))) (q (q (w 0x840bb8a15067a 0x2407f8091005e 0x1ae2081c4b3109a 0x106c34741f58912) (w 0x21ac25484ab0aaa 0x159c220869d0d82 0x1e441cb83830766 0x27c004850d0492)) (q (w 0x66204fc78b024e 0x20842da41ff8ace 0xecc1be85590ece 0x116c19f809f03fe) (w 0xc9c3bb878b0f2e 0x122c09380bd0176 0x55c0ae8165090a 0x7d419e810300ce)))) (q (q (q (w 0x24401781770872 0x314027884d01de 0x29942428036813f 0x3bc0108177013e) (w 0x247a01bc0ef10ce 0x1cfc3b3409f8122 0xfa45a08174817b 0x1104369807d0c56)) (q (w 0x40e3c6879701a2 0xdf42b385190ac9 0x1e442548a6908a2 0x7b436086f907d2) (w 0x11042d186d30a3a 0x149c389876d0d46 0x1bb43c985610426 0x17f43c6869f0206))) (q (q (w 0x1e2c3bb84b300e2 0x40e027809f005e 0xcfc0b280cf0385 0xfa40e28451064e) (w 0x5dc22086d30d82 0x17c01d878b0eee 0x19dc01080370016 0xbc34f810314ca)) (q (w 0x12e404f878d0ac2 0x27c017878b0f1a 0x12c15b81e88077 0x115420980cf023e) (w 0x244017817701ea 0x27c0058a650cee 0x70e0818021006e 0xe2c2cc874d0e81))))) (q (q (q (q (w 0x49c25141c584e2 0x67a0f4c15d0096 0x7140f480cd09de 0x1ddc04881770076) (w 0x8401b800b00be 0x40c04f8a650cee 0x70c3b6804f005e 0x50645b81408077)) (q (w 0x19fc0e1c26f0ecd 0xecc2b38237038b 0xadc08f8141067a 0x1e440cf8383057e) (w 0x9240188033045e 0x1d3419380950132 0x574283804b024e 0x1e2c3bb809102ee))) (q (q (w 0xdc005805f005e 0x27c53286770042 0x30a01dc03b0206 0xbc0488177020e) (w 0x299401080370016 0x27c33b803b0206 0x2740ef81228187 0x205c04c409d8062)) (q (w 0x2740cf8191046a 0x30c22c8351067a 0x17c027809102ee 0x299401080370016) (w 0xec06780cd0206 0x2af2061c09f0cee 0xcc0cf833d0462 0x1d3404a80990062)))) (q (q (q (w 0x33406780c30ec2 0x2c02f81030076 0x5dc04f867714ca 0xdc048802f0042) (w 0x5943a681188067 0x299433b81770ec2 0xf341e486028077 0x208c1f7878d0b02)) (q (w 0x156434e86d30706 0x4f419f81270ece 0x43408a845b02b6 0x16ec2598a6502ee) (w 0x121424587970cee 0x34400a80928187 0xcfc3c6869f15be 0x424220845b0c56))) (q (q (w 0x2043a6876702b6 0x103c061809500de 0x5dc01d84b300e2 0xbc3c5847f0122) (w 0x2c02f848b0f2e 0x299433b8021006e 0x164201dc033090a 0x1a744118aeb0136)) (q (w 0x24e532867702ee 0x1e442b382591831 0x1c412483b30b22 0x2043a687670126) (w 0x1ddc048806f00aa 0x122419e802f0f16 0x17c245879708fe 0x19dc01080370016))))))))) (q (q (q (q (q (q (q (q (w 0xc9c019848514ca 0x7142bf40558076 0x49c1d983830ace 0x92414585070f22) (w 0x19dc02f878b00e2 0x141c1d9407194ca 0x206532867700be 0x7fc04081550125)) (q (w 0x26408a822f00e2 0xec1938055012a 0x2c19e879700be 0x19dc53287770f16) (w 0x121423f84890916 0x840bb80370066 0x34a019c091005e 0x7c2e1403780a2))) (q (q (w 0xecc11a857e8077 0xec3ec8249072e 0xdc05380870476 0x2c2c033855301e6) (w 0x1e5c22e847b0902 0x5fc3f3809f10fa 0x13c01982eb02f2 0x840bb802f0122)) (q (w 0x56a019c185005f 0x19ca01bc0cd065e 0x17419f806f0706 0x1e2c26c8a410f22) (w 0x29bc2fa80f50be6 0x8240b0815b019e 0xcc4361800b027e 0x840bb819d00ca)))) (q (q (q (w 0x299433b82eb005e 0x27540eb87cc8077 0xdc0b08a6f01ea 0x13e0188177005e) (w 0x1e4202ac2730a11 0x1c60a4805d8be6 0x1f4c3cb80550f26 0xc401981770916)) (q (w 0x2994175803b033e 0x20633b802f064e 0xcc038889b0f2d 0xbac01880550f26) (w 0x19dc532803b033e 0x275202ac02f02ee 0x135c02a407181ea 0xa1a02ac0330676))) (q (q (w 0xbac31d84d7019e 0x12cc38640918cee 0xc40bb8287024a 0x1e3a049ca6505d6) (w 0xd9c1a8809d049e 0x24c067833d0eda 0xc9c040805500e2 0x2401d819f009e)) (q (w 0x4fc01b8a650066 0x5dc01782eb0cee 0x1e2c25c878c80e3 0x1e4c01980230e32) (w 0x1e5c17f85e88047 0xcf403880350046 0x24404980cf02b2 0x13c193808100aa))))) (q (q (q (q (w 0x67c004803314ca 0xbac33b813f006e 0x8e01d8177005e 0x96413983c301a9) (w 0x14c3808791012a 0x67c01880230422 0xbc0bb813f006e 0xec532867705d6)) (q (w 0x184c0ef882a8047 0xdc0ae819f0062 0x2c09d80ef018a 0xbc01081770046) (w 0xec532867705d6 0x67c14980c88047 0x31435c8031067a 0x1f4c3bd813b01de))) (q (q (w 0x8c02f80670016 0xbac33b8a650076 0x86017802102ee 0x8e01080ff06a5) (w 0x1d12018c3e10041 0xce0108023023a 0x1e2c095815300b9 0xbc01983df110e)) (q (w 0x2e0c01080310eae 0xc601080230e8a 0x13dc44a85f50225 0x1d14018817b090a) (w 0x5dc01780210046 0x124c4d286d28043 0x1afc31c83bc8047 0xcd2017c5a30d96)))) (q (q (q (w 0x209c33c832b0642 0xaa42c4403185e2 0x1112018c031054e 0xce1f685bd08be) (w 0x1bba01ac07d1421 0x1d9a01bc043008a 0x80c3b3403b84d2 0x14e4248766809f)) (q (w 0x1a7c02ac6e70f15 0x1c60ee876680bb 0x2a74311850304a5 0x17342158b808103) (w 0x2460328ab51762 0x1a1a049c4270ecd 0x2bc03c8171008a 0x20241ce83c9120a))) (q (q (w 0x18bc074863f0d5e 0x177c2f585ed0a2e 0x6c204ac3470522 0x1f3c3d2409b8ca6) (w 0x1e409a86fa813b 0xba40d886510c3a 0x19d41418b2b059e 0xbf45e8409f8bbe)) (q (w 0x30e1c98c14814f 0xf341a3839d1311 0x3a431140c99196 0xe1c4b68a56819f) (w 0xf34064839d1362 0x32646583470f8e 0x1e4c399836304bd 0x90c0d084410d42)))))) (q (q (q (q (q (w 0x177c3318767011a 0x1e2c1c48790811b 0x1dd41c4877081a3 0x35648385b081a7) (w 0x1a5a077c2551471 0x10fc07740f385f6 0xed425440ef837e 0x1bc07740f58cb6)) (q (w 0x18ac249817101ae 0x12e407a41038882 0x1e34220862b02e2 0x1a74416869f020f) (w 0x43622e81e68213 0x1132084c1090f15 0xdfc0cc84430202 0xfc409c87150956))) (q (q (w 0x1e243c587770f2e 0x160c28681090042 0x40634e882d101a 0x1bf42f741138492) (w 0x1e1c3c083791556 0x4cc31c84b90a8e 0x44c083809d0272 0x1b3434e882d0202)) (q (w 0xed43bf409d8882 0x3ac37d878d1192 0x1a7441681390eda 0x7c01087890f2e) (w 0x207c0c541078476 0x1ddc09c81070ece 0x40404e80210f12 0x1ff42c9409d8f16)))) (q (q (q (w 0x1a0c12883e3091a 0x3bc3b687830bf2 0xf2c06b806f0ece 0x1ddc09c86bf0e4a) (w 0x40604e84dd0b06 0x1acc259845d02cd 0x110427a84f7105a 0x1e242d083e30d3a)) (q (w 0x27408081770042 0xfec075876c8203 0x1cbc20d80030d4e 0x1e441c18715141a) (w 0x1bc03e876701de 0x1afc3928ba501ae 0x18ac21a87770272 0x92434e8441105a))) (q (q (w 0x276c50a40ef8202 0x1241f184f509ee 0x92407781770b42 0x2763c5809d0202) (w 0x3be1e581030ecd 0xbe017847308c1 0x55c20984290095 0x12e0c484550bfa)) (q (w 0x12a080c1a109bd 0x12142fe848d142a 0xc9c3a287890f1a 0x17e44ee80eb005e) (w 0x1e0c31f80d70eda 0x1e2c2ef86bf01de 0x11b2017c7770d3e 0x1e241e68169096a))))) (q (q (q (q (w 0xec4236404b8042 0x1b540c384ff07a2 0x3a400186210c82 0xfc4224807f0116) (w 0x177c31f80e50096 0x1acc01087890d82 0x27a001c4410d42 0x9c3b680eb018e)) (q (w 0x1b0407282890006 0x110402e863f0d66 0x14342ba85510bbe 0x1e241f887770d3e) (w 0xc240a6878b0042 0x2743cb8793005e 0x1b5c28086308007 0x1a7c077402f8c46))) (q (q (w 0x283435587b68097 0x3ac3c8862316c6 0x1f403c824901c6 0x110439286bf0d82) (w 0x1e2c001804b0eda 0xba025c7770d3e 0xe0c152807d00f2 0x394124879116c6)) (q (w 0x18fc35986c110d6 0x14342ef84410d3a 0x1e4c34f878b0006 0x12c0108789013a) (w 0xf1426284e88007 0x12e35884e6805f 0x18bc31f86a10219 0xa04ec5df0882)))) (q (q (q (w 0xbc2ee40c78be2 0x124c03e86cb1422 0x40e2d9812d0b46 0x12cc267848d126d) (w 0x16841f184f4820f 0x3ac081410d82ee 0x5432981b28207 0xf3c04e40158396)) (q (w 0x1fd400a885e813b 0x1fc38181350262 0x1434161802701de 0x139a00ac5df0cc6) (w 0xbc46d869308de 0x292c0e782ca81df 0x3bc32a8b610baa 0xa0c2dd86330446))) (q (q (w 0x17ac31380150eda 0x168c365870b0e2e 0x31c3bb87970f22 0x67a077c78d0a1a) (w 0x3c400e89e10f36 0x6842928a7b06ae 0x1fc3fa885f04b2 0x1ddc276802711b2)) (q (w 0x762ef86630f22 0xfd41a48223013d 0xa0c0758a630b92 0x843c484410d66) (w 0x6cc04b864e813f 0xe1c1a08349015e 0x160412e825b0702 0x15843fa8a6b10be))))))) (q (q (q (q (q (q (w 0x9c00e807f0f26 0x2994232809f0eda 0x843c482eb0cee 0x1a8433180ef02ee) (w 0x1e443c684410bbe 0x31c28687770f2e 0x124a00ec00301fa 0x188a013c5b3006a)) (q (w 0xd601380e701c6 0x31c3bb80150f21 0x43204bc00301fa 0xe4c57d409f8996) (w 0x1ddc3c8885f0342 0x177c3b3866300fe 0xc276809f0186 0x3f404b801d018e))) (q (q (w 0x94430840978006 0x305c3ab840d013f 0x1db43bb801d0506 0x3f404b85df0c5a) (w 0x250c13140c38006 0x199c264855d0736 0x2d8432286c7078e 0x117432340ef85d2)) (q (w 0x2cac3ec86cf01ae 0xcac20d83e901de 0x25c460b861b0652 0xa0c17680190ad2) (w 0x7426e8003093e 0x1db43c887970eee 0x1a842d187170df2 0x17ac18386270882)))) (q (q (q (w 0x25c06385df0c5a 0xc07e80c30f26 0x7646387568007 0x187c37d83490d29) (w 0x74c130807305ae 0x2a9445f88710e66 0x202431480eb0786 0x11cc30140979492)) (q (w 0x12e436886c908de 0x155a061c5a30e2e 0x2bfa077c1f30ada 0xc3c10f84930c16) (w 0x7542aa85c7008e 0x44e15385eb0db2 0x124c0cb80db01b1 0x44c023830f043e))) (q (q (w 0x1b640ea85550b8e 0x1452023c2a70bd6 0x2d840e6876d093a 0x1a442b78745032e) (w 0x119423984770f12 0x204c2ea855b08ba 0x1fe426284c30656 0x16ec3bb860d0b0e)) (q (w 0x1b642d187170e16 0x30c2bc40d98bd6 0x160c2a887970b76 0x44e2f8869e8187) (w 0x22743c483e10f05 0x17dc3ab840d0e8a 0x168c38b87770f16 0x18ac2ef862d0d82))))) (q (q (q (q (w 0x123408841158882 0xf8c137893d0b32 0x1fc49687670e66 0x44c08a810702e2) (w 0x1e5c2dd80c30f1a 0x110431585a30e2e 0x2d8416c876c8187 0x11bc23985710d26)) (q (w 0x14a437c80d907a6 0x24042d1870b1626 0x16ec001878f0f26 0x71c3c141078f2e) (w 0x1d5c3fe811f0246 0x1c5c3bb878b0bee 0x177c31686c10b46 0x124c06b84410f1a))) (q (q (w 0x124c08287450be2 0x117417281070226 0x30c3c989011626 0x1c2c3cb85bb0f1e) (w 0x1c62061c0030b46 0x41e09a830d0e62 0x6042ad84c31025 0x41c24980d70c9a)) (q (w 0x36403b856b001a 0x18cc38586cb0f1e 0x9fc2d187170b76 0x45a06cc3e90eee) (w 0x4a418687190836 0x19ac4fa41078272 0x1ccc5dc826f1432 0x1bc03f892d0ece)))) (q (q (q (w 0x2b406c810702e2 0x1b64385852f0f22 0x222432c878f0bd6 0x1c5c2dd80c303b2) (w 0x18ac3bb87970b46 0x11a06cc0030882 0x1e4c1768b130ad2 0x30c444879101b2)) (q (w 0x168c34e870b10d6 0x16ec001878f0eee 0x30e07e80478f2e 0x8a06cc0470491) (w 0x8e25c86c908ba 0x1c9422086c101e9 0x1af2083c4b901eb 0x3d403c88db014a))) (q (q (w 0x1afc392800f16c6 0x1b042d186cb0f16 0x1ddc34f87970882 0x2e0c3a240f581b2) (w 0x1aac1fd80df0223 0x29420d84b30c46 0x1e0c5b18a0d00f2 0x1c9400787910d3e)) (q (w 0x1b043bb878b0d7e 0x3d43c6800f8882 0x11e061804701b2 0x3940a880e90079) (w 0x1a843158609068e 0xf622086c10d66 0x1e4148846907d5 0x12ac343816b00fa)))))) (q (q (q (q (q (w 0x2662061c0210f12 0x1284482805908d2 0x39425f84bd0186 0x1104360862b0d66) (w 0x3660108789068e 0x28341c1839d0185 0x30e0108789068e 0x5d41f58011107d)) (q (w 0x3d621e84690876 0x5ac074808114ad 0x1a840618291070a 0x17ac36c84410d82) (w 0x206010878907e6 0x12cc22e86d30952 0x16841f1893d09ee 0x1104360804902ee))) (q (q (w 0xe1407a80808187 0x1be401087891336 0x1b64294862b0b46 0x1b0425486d30bd6) (w 0x126c0f540818882 0xbdc0dc89d5085e 0x1e6c0cf802d04e6 0xf0c2b0802b06d2)) (q (w 0x5ac3b68a57072a 0xa442e486a101ae 0xbac3c781770882 0x1e5c3c6846514ca) (w 0xc240108a7d0f12 0x202015c0470006 0xf4061879301b2 0x1e5c3c4878b0d3e)))) (q (q (q (w 0x11c010802b0f1e 0x2224227402d8006 0x17ac36c85f101fa 0x29f401684cf021a) (w 0xc2400187970042 0x8aa001c02b008e 0x1f45c3402b8a8a 0x11e17a85b6805b)) (q (w 0x2062138ab5033d 0x17ea025ca110095 0x1152061c6ed090e 0xe7c34489b50dd2) (w 0xff423e88f081b3 0x3d6243883c81d3 0x43635b826f0325 0x1aea089c5dd0129))) (q (q (w 0x1a841d3411585f2 0x2b342f041178882 0x11e42af80268233 0x19ec2828296804f) (w 0x26a08ec53904de 0xff4120409b839a 0xb3a092c45508b2 0xa0c59581310136)) (q (w 0x4b62d788628137 0x1e42099c1350135 0x1b5c1d5413d8fea 0x4c450881ef0c42) (w 0x1a2c5cb83150626 0x18b42f583070506 0xfe2098c1a90bbe 0x5062d485a5083a))))) (q (q (q (q (w 0x21720a4c0230f4d 0x1ec0a6c28504fa 0x17ac31385b3059e 0x874310820080f7) (w 0x5b42be86850086 0x29aa021c0e301ce 0x11603c8171008a 0x1d9a0aac20d0ecd)) (q (w 0x7043b34157837a 0x576105876682b3 0x21a0b3c1bf0ecd 0x6dc3b340878476) (w 0x5b6135876682d3 0x1d9a0bac95b0ecd 0x2a4c3b3418194fe 0x62e11d8274830f))) (q (q (w 0x1d9a0c9c2050ecd 0x8ec00d4199834a 0x69611d84ba8037 0x1d0a0d8c7510ecd) (w 0x1ab43b341b38476 0x6e65918766836f 0x1d9a0dec8470ecd 0x1f043b341bf8d36)) (q (w 0x71611987668383 0x1d9a0e3c7290ecd 0x123c3b3403f807e 0x75e45087668397) (w 0x1d9a0eec7550ecd 0x91c3b341df84da 0x7ae11c876683d3 0x1d9a046c23b0119)))) (q (q (q (w 0x20c3b341ef84ce 0x3ce07987668107 0x1d9a086c10d0ecd 0x4543b340818102) (w 0x47608e8766822b 0x1e2207cc0f90ecd 0xf440f341f38042 0x130c01a834283eb)) (q (w 0xbc46580450da2 0x1e3c3c687930ac2 0x18fc2d186cb0aa2 0x1ddc22086a10bbe) (w 0x1e2c09c84b683ff 0x1ddc2f8813983e6 0x1cca0ffc1ff0403 0x7d624183e103ea))) (q (q (w 0xa3c101c18d0d89 0x305c3ab81f50f12 0x18ac3bb828303fe 0x18b43c9860f0d42) (w 0xa3a102c0030bbe 0x5dc0f983090d8a 0x1e4c30786a1040a 0x7fe124800303fe)) (q (w 0x8a102c56115c9 0x179a011c78b0d3e 0x8264dd812d1366 0x22ba09cc1390eed) (w 0xcf2105c78901ae 0x8364da883d01d2 0xc2081c1030f19 0xcc2708463039a)))))))) (q (q (q (q (q (q (w 0x3ac2e484110d9e 0xbac07f81f30f1a 0x177c33a85a30e2e 0x1a7c08340318506) (w 0x41e3c680338f16 0x4e4108c5f10211 0x85e12481398be2 0x2ac41f180e90f05)) (q (w 0x120c07a87f70cc2 0x3a6001821703fe 0x1e242f889f30f15 0x1ddc2ef863f01d2) (w 0x2cd425b40e98492 0x1ddc266851f0f16 0x85c074817703e6 0x3a612481ff0006))) (q (q (w 0x8143c640c7818e 0x81625c805c83ff 0x177c31f80450069 0x4c210bc4410d42) (w 0x104436786fb061e 0xa0c03f80eb0cfa 0x241a098c5df0cea 0x1e2409880eb0266)) (q (w 0xb460b875703ea 0x18fc33a862d0d42 0x1e4c14185df0882 0x31c074850d0eee) (w 0x120c3c441318272 0x299c10588188267 0x1ddc399828300e6 0xf8c5e282e508d6)))) (q (q (q (w 0x14e44e1821309e2 0x4e409880c701d2 0x209a039c2490402 0x19d420886cf039a) (w 0x16fc14181f30bbe 0xf1c29588be818f 0x16f41c080350d26 0x222405688b903f6)) (q (w 0xb0c3c787930f22 0x1ddc039869d10d6 0x466241811881d3 0x1e4c3c581e30f21) (w 0x6bc42d41318f1e 0x192c28883f5039e 0x3bc0fd85a90b7e 0x1e4444480ad14fa))) (q (q (w 0x21ac36c82c30f1e 0x17ac18382830d3a 0x1ddc01081f30273 0x26a074c07301d2) (w 0x27a448381350022 0x15ba008c41101d6 0x232c022803506ca 0x1b2c3c688d50a92)) (q (w 0x177c31f85a30df2 0x7d43c984410d42 0x305c00887570f12 0x1e4c3c885690006) (w 0x19d431f80e90a1a 0x110435085df0c5a 0x4603987770506 0x173c0d08a810061))))) (q (q (q (q (w 0x7cc27680030822 0xc603985df0cea 0xd6008877701d2 0xf0c5ae8527117d) (w 0x1e4418480031722 0xd401081770f26 0x1cc00880e909da 0x1e4c00c87908023)) (q (w 0x1cc00880198eee 0x8e07e80228023 0x85c26183650d25 0x185c46586f3005e) (w 0x1e343c887930eee 0x1cc2d186f90d96 0xca41958664806b 0x22fc47b84c10a5a))) (q (q (w 0x172204dc4e309c2 0x1ddc0c1809b14fa 0x7cc3c687910f26 0x1e3c03980350042) (w 0xca419585348137 0x7cc27084630982 0x1394262895e81d3 0x26dc0e980e90b92)) (q (w 0x1ddc2b0858d0de6 0x1e443c980030b9e 0x1be436581f30f1a 0x143403980350b46) (w 0x1cc00c40358136 0x4bc3c54019806a 0x1ddc008875701fa 0x18b42d187170f22)))) (q (q (q (w 0x1cc22086c10bbe 0x1ff44538782806b 0x137424b80350432 0x16a01ac0190006) (w 0x1d143bb801109aa 0x12cc2b14035806a 0x125c04b84f30652 0x1b142b4817f158a)) (q (w 0x7cc0bb87911722 0x1a7441180030f26 0x643bb80110092 0x762008c073006a) (w 0x216a00cc7970b76 0x6bc0d380a503f6 0x1e440778a4b1656 0x2a4310403580e6))) (q (q (w 0xa0c16185f9062a 0x13a41cc8470812f 0x6bc04b85ff0a2e 0x190c31286e11712) (w 0xd40ea8827032e 0x22242df80ef0b52 0x1e443c681d90f1e 0x19d42d186cb0b06)) (q (w 0x21ac36c85df0c5a 0xc1c14185cf0d3a 0x4400187770bd6 0x16ec063403580e6) (w 0x13f407f80ef0b4a 0xd43c8878f05d6 0x1a7443585eb060e 0xd63bb828300e6)))))) (q (q (w 0x16e408c81390f11 0x641f482c3015a 0x1ddc44482830b52 0x1cc2f58307006a) (w 0xd601d86488033 0x8c04bc1030f11 0x8e3bb80190f1a 0x6403980fd001d)) (q (w 0x72402d40238046 0x29f414884e109c6 0x1e440f9802101d6 0x8c039878d0f1e) (w 0x4dc0190eee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,2031802),(7,8634089656271479128096),(8,16107651127),(10,8523219984014721376288),(12,126456320385079),(13,126455045496879),(14,1288115259294613526),(15,15503646766),(16,1761313),(17,126456319893536),(18,1121499123834781831),(19,67959215394035584199972730627550347274),(21,9187564043225643221106),(22,157233854021639),(23,193520556679200),(24,69823731061822613287788577),(25,981886979858194464),(26,9187564032779745599534),(27,58830448975883),(29,132503030833198),(30,544998783743385687),(31,1117019163975417902),(33,32040334510305875408936983),(34,12323713132860325232651),(35,1121514516997644435),(36,10469916705),(37,58487999396452571427728982753492942854),(38,1941675),(39,102815948431406),(41,8892172917275247042606),(42,981847946860093466),(43,118757322833991),(44,47834259308566),(45,933978),(46,981886981066424407),(48,1121499123901980838),(56,9150666051479267237934),(57,15772106807),(58,93469629595694),(59,1035928528602734689),(61,2332742040212813377453618920423446),(64,75264524556531676421955630),(65,1085458779393286190),(67,78624343506991),(69,1288079525166833686),(70,131951059394574),(71,75264266383184935540662386),(72,616566985867926131068355354738),(73,1121528812326428718),(74,4243215061047036272672),(75,1008923968235036704),(77,126458871103543),(78,118204009807889),(79,1116992773347008562),(83,75263602079690012673384598),(87,34759827421229969580310534),(89,108207494967663784778072111),(92,8634067138824306352275),(94,1085460978416574510),(96,64987511238522682488291475),(97,9187564043225978822771),(100,3925396716716939097658544245706517913528762400),(103,1842020077893992458),(104,128657491124311),(105,8634058111278113284150),(106,7018421895296153251793295267594266),(108,616566985868115293249096302707),(112,100065759387671),(114,12766687287315840819219),(119,1630361895557357613),(121,9187518980838405644334),(122,1121528812796452979),(124,7932937721840172687406),(126,1794162),(128,6863017558366569259047),(131,1008926175781150752),(132,123159933567008),(134,4888615375696329325408216954241070),(135,12765664862997775097882),(136,123709823262744),(137,123314676815753222789103648),(138,9187316318854703898670),(139,508960090045546510),(142,616566985868110790746899890222),(144,75263048690874751508447377),(146,8523382169133892862102),(150,1121513417552896114),(152,13356523701934581563507),(153,136904298930262),(158,11142887295272188502030),(160,916177787546131378791088799762),(163,66497783078335928956305556),(164,69521278376587316397604890),(165,792727004046802990),(166,284758549830683712087677796358),(168,12618090917005437362198),(169,58829979230234),(170,129205167022126),(171,100616522227758),(172,127004801294382),(174,102815813951534),(179,127005875298350),(180,127004935774254),(182,97318121644078),(183,15033630811),(186,792727003308638254),(188,10470228001),(189,10470162465),(190,10552519497145680920598),(191,10201727009),(192,101716235460654),(194,1532018),(195,968374537145081902),(197,594274089346003109689253003311),(200,103916332548273),(201,120408805269550),(203,222104838832168),(204,72845861012834956428271662),(210,75264524655623515695136815),(216,1040455773166034990),(217,8633846428353745231919),(218,100616656707630),(219,1085494515199189038),(220,1040432681274720302),(222,842269897073451054),(223,72544219921303899997298734),(224,132503232192558),(225,132503030603822),(226,1040455770146414638),(227,6863013038273462165550),(229,61057026490673648194641966),(235,824250549150687278),(236,1053968764427460658),(238,842267148361449518),(239,9187564043225642967086),(241,13355960685452451438683),(242,8486326530504804843567),(243,100955858448327420332474385),(244,75264524655623515695046702),(245,8707705471039519727662),(247,1008903634920259617),(249,704545),(250,827030393626228446450158542880),(255,131956429504544),(257,136904298438801),(258,8043618148896484319319),(259,31133418933302397962993670),(260,9187564028380088311922),(262,75264524637602519377870963),(263,1747449987975569480),(264,129207650172960),(265,1121523865396904051),(266,1396163716932059174),(272,7342497225312351914061631659786246),(278,15237983500606470619153),(292,1925234),(293,157785287868463),(294,1013431426622922866),(296,10200997911),(306,4132304886632550826000),(317,1121514517198987417),(320,6368825186185023938097789209231366),(327,1504334232373297239),(328,56630755123222),(330,6789226010846232313882),(332,517972787999858726),(333,517972787597107282),(334,819754100241612915),(335,837768498751094899),(342,981902925864427635),(349,9187564043225575891120),(361,9187564043226246914162),(364,1117024664419754081),(367,1035948325248360595),(373,15033630753),(374,1117024664687632444),(375,100065222246415),(377,1085497268072366281),(384,9187564043223428407410),(386,136351858475160),(387,3449203),(392,123709756219537),(418,63779392602162),(423,30830781564451929509257226),(430,6775032938642011789044591418933275),(442,1121523865665069209),(443,6936696433976766726171),(452,63229099991127),(476,1040432681274490926),(480,183625354657799),(485,3154378778),(490,13577312604388663763017),(491,62129588363306),(496,123709487816849),(514,120410953375858),(516,157232310435857),(517,9187564043226314358899),(518,132506251927705),(522,1121528813870080169),(528,136355885195379),(529,69521278376613707965841523),(534,79724190720046),(537,136904768463029),(538,157236269940747),(539,981870488794849340),(544,428),(549,100617461899411),(555,1859771),(565,9187564043225643245683),(570,1121515066753458342),(582,12483526717),(584,8892371075658583056529),(586,136905640812658),(594,14315155339691296514137),(595,58830382391313),(614,1121528813467689120),(623,6863017558367844589683),(626,1585320401323098192),(629,1013430327178403985),(630,15705333875),(645,15235178610),(651,53332488683552),(655,1121528813467205789),(663,113652235457531251960594505),(664,13208413748962376736809),(667,15053083657681976754216),(678,616566985868164852638689968280),(688,16106922065),(695,224306882388040),(700,1925210),(702,463901001343385614),(704,5369282607),(707,208914994790460),(710,62129588412464),(711,1013428127752462486),(713,1085491219214500000),(714,950359589014364275),(715,132505983885488),(717,132506251821089),(718,1085481871217631337),(719,72543851193611646823170163),(720,16174415905),(721,413),(723,9187523502031762809013),(725,8634085085595334041626),(726,9187564043225575850098),(729,2147663886),(736,131953543487632),(737,136351656902713),(738,1121523865061326963),(745,9187564043226247241842),(746,1693419988130267192),(747,13355951674953587712047),(748,409875400350056518),(749,972895731307700371),(750,1837521980254511180),(751,432),(757,420),(758,424),(759,58830046847058),(765,9187564043225978830963),(770,136903225057395),(778,1053968764359983142),(779,62128917250080),(780,213856219643910),(784,222652312666118),(785,224851335921670),(786,224853617901608),(787,3449143),(789,3514655),(790,3547451),(791,53332220182560),(796,1585320401255899168),(798,58829979648014),(799,3547423),(805,517972787932479526),(811,3186987),(812,63779392733266),(813,53332488618016),(815,66497856869814173953056908),(816,9187514500331140153544),(817,3547439),(820,9187564043223495475315),(822,103916399558813),(825,4966629390),(826,3547447),(827,15033663521),(834,463901001410535438),(838,6973707030560253460595),(841,224306009833544),(844,53331481591822),(846,416),(847,14631256091),(848,3514703),(850,3187027),(852,8855486620552029077654),(857,3514711),(858,8523233532751855820915),(864,3514715),(866,1121520013012082833),(868,53332421574688),(870,3514721),(872,53332421509152),(877,3481959),(878,132505983983792),(885,3481963),(886,9187564043225978699891),(887,58830449360938),(888,1085462629361762350),(891,1085496168560328873),(895,3416435),(897,3154378774),(898,8634112177563386011744),(899,1121523862913581171),(900,981904029939548275),(908,66528171753532),(909,1040428282355720238),(910,8043483056850581782560),(913,481917599077490714),(917,9187564043226247209074),(919,50032745381907),(920,28110587807869520008265734),(923,544988887064903712),(925,58829979648070),(931,65289927034732198289293326),(933,66497856833785376934101137),(942,123159933321309),(943,9866182799),(945,75264192533156598530596979),(948,1121528813870252205),(953,8634112154473641828406),(956,12322934004627232448526),(958,17531416866987303042629638),(961,119859250855968),(995,12322934004627232448586),(996,14832836817),(1002,13872496542763753201752),(1004,66528171720760),(1015,166578159304718),(1016,1040450275608043655),(1018,11142315338119512449038),(1026,1121530462734835865),(1028,3481935),(1031,119859250954267),(1032,9187564043226247004313),(1034,3481903),(1038,1288113062150529056),(1042,1121530462063755417),(1044,213310893555784),(1047,1121523313090437255),(1048,1657456613932228655),(1070,32340684347767820887670790),(1077,3416427),(1082,118211594215559),(1084,9150666051479267647654),(1091,123709890977992),(1092,128658296430691),(1093,96768433111086),(1094,9150638968851158327395),(1097,132506252378321),(1098,123709555318944),(1100,132503030800430),(1102,1288077324331466777),(1105,9187564043226314358960),(1108,53332421525578),(1111,1121520016703504534),(1112,1080987620124303517),(1125,1585329197751697440),(1133,1585333595798052896),(1151,1121520017039089872),(1169,59485386977857125768675234441385836614),(1173,1121528814205984976),(1174,157232310468625),(1184,127558852591655),(1187,9187564044875917402320),(1202,9187564043226314358984),(1208,14020070494803673833564),(1217,15090940898555117887506),(1218,56825306493165181198278796),(1222,1630361895557636173),(1223,1121530463808970936),(1233,1085496168560730313),(1239,1121523315238314134),(1242,136903762043084),(1245,136903761952921),(1249,9187564045425740357849),(1263,1035946675981058131),(1268,1288077325875019790),(1269,121510599155912),(1280,1121528813870399686),(1285,972895730300936330),(1289,222657211752454),(1290,123709890822301),(1300,481935190055428110),(1312,968382784086392978),(1313,31131758528153741401669642),(1317,11437499272096421175334),(1319,127008760782983),(1320,1121528813870399654),(1321,1414162722278776874),(1323,1504258906229702670),(1327,119853277708320),(1330,15033565217),(1335,56826413423925238221193362),(1338,1085496168627437740),(1340,136351858450599),(1341,1040455773099180166),(1342,15436791879),(1349,1085495068646342832),(1351,1504261105521393678),(1357,56826413423925238221193367),(1361,127558852501670),(1367,1121528814205984944),(1368,1085491220020134100),(1373,13355929156955920621615),(1378,131955691233424),(1382,1049465171511795922),(1398,9664471121),(1399,103916131229846),(1405,9150666051479267508390),(1411,1053967119656853683),(1415,842273747646120104),(1417,13872496542763753201720),(1421,136903225057464),(1426,8523238036351483216022),(1438,1008926170479853643),(1444,183623408468015),(1445,1504258906229653551),(1448,1121528813467541680),(1452,6863017558368784269427),(1458,166029410254886),(1462,517976086736068650),(1464,1396207697397170198),(1466,1013428677642551441),(1471,1121528813467697312),(1473,123709823328401),(1479,1288077326143430681),(1480,1121520016233332893),(1485,1121523314298642585),(1487,1010267275345448851108805279782),(1495,96768164479022),(1496,1121528813870096557),(1506,1121528813870317752),(1516,75263491412736369298186390),(1519,1053962166686457949),(1524,1288061931168702478),(1535,10552519497145680920590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x64024851f0005 0x4404d802302ee 0xf8c0e185928033 0x70c576862e8047) (w 0xb945e2866908ba 0x13b452881a11496 0x1e0a04dc5df0cea 0x26c2d680fd0386)) (q (w 0x6400187770f1a 0x1ddc04b80730022 0x1ddc0188018812f 0x4745324031812e) (w 0xb0c04b80210062 0xc600180190022 0x20445e280e10265 0x68452582cf05ca))) (q (q (w 0xb0c276828314a2 0xcfc4a082cc812f 0x3844c7844705ca 0x117424b8789092a) (w 0x77c4a388ff033e 0x174c53a88931132 0xb0c018809705a6 0x19d400c80030a72)) (q (w 0x1ddc22086b30bbe 0x7ca018c0730022 0x180432d84e50bba 0x68c0d486250502) (w 0x1e343fa823f0082 0x2abc1e1872b04b2 0x1bbc2b3856b1256 0x13b452980ef1576)))) (q (q (q (w 0xc40d281f709f6 0x1b2c331862d10d6 0x1e442d185df0d3a 0x1cc00882c30eee) (w 0x362008c0030032 0x120c15d854d0216 0x14e445186691516 0x102c5bf848303be)) (q (w 0x664d184ed0dda 0xcf2018c0330eed 0xce07a89b50bb6 0x15a020c0110ed9) (w 0x160408b80d708ba 0x15e03f87030c2e 0xf5406480270add 0x107c02285690da2))) (q (q (w 0x1a84359886b131a 0x1be434e865b0c56 0x168c220862f0d96 0x1e4c00f878f1112) (w 0xc2e785610f22 0x1e4c3c6856100ae 0x9e10887770082 0x9e01380fd0211)) (q (w 0x22bc35483fd0b89 0x7d400e40578906 0x18fc2f688090eee 0x45402b80d70bbe) (w 0x7600180270082 0x22bc35487630845 0x10407c8483022a 0x15e00e80270006))))) (q (q (q (q (w 0x22c42cf8acd0b89 0x9c241817d07c2 0x18fc02b80d701ee 0x7400180410bbe) (w 0x1d5c22e84ea803b 0x1d1406f8b8f0522 0x1e243bb828f0622 0x177c31f85ed1012)) (q (w 0x15e3c78027003a 0x17444e84b30221 0x18fc3c480270d3e 0x1e0c02b801d0bbe) (w 0x3f400ec79300ae 0x740138249001e 0x3c03f808c801f 0x7600180270406))) (q (q (w 0x1ddc03f8be90ead 0x1104315801d00af 0x7c020400f801e 0x232007c00f003b) (w 0x9c03f80570406 0x3c00184410c56 0x221c1ec88fe801f 0x2e2013c9af024a)) (q (w 0x221c07d88ff07b2 0x1e42013c311004e 0x1ddc03f878b0002 0x17c43c840018022) (w 0x7cc057838100af 0x118c07e807d00f2 0x81c14880590f16 0x1de43e3816b00fa)))) (q (q (q (w 0x17b440483470f1a 0xb8202cc1f30f1e 0x3a02ec0f102ae 0x10c45ba405980b2) (w 0x5e424b88051706 0x5dc02c80738d8a 0x44007876d0006 0x2c6c44a833c80b3)) (q (w 0x2e4424b82fb158a 0x5dc532817b02fe 0x44007876d0006 0x67c0df8b0680f3) (w 0x7bc0b680ed0016 0xee40dc805d14f6 0x164010816701e6 0xbac17d80790f26))) (q (q (w 0xc008800f0eda 0x1f24028818a80bb 0x334053815b02ca 0xb7414f819d15de) (w 0x3c3b682fb02ee 0x14602f80030022 0x35c3bb808b0af1 0x18ac33b800b00a2)) (q (w 0x1db4175882f0882 0x1e4c03c80590022 0x146007805d0006 0x51c1d481910131) (w 0x2ec19e8065130a 0x2f6416e8121033e 0x3b4062844b010e 0x19dc0bb80510012)))))) (q (q (q (q (q (w 0x16435a882f00ba 0xbac17d80790f26 0xc008800f0eda 0x17c1bb872280a3) (w 0x137c066800b04f2 0x6843468b5905b6 0x1443c881f716ca 0x1e402c8177105e)) (q (w 0xbac17d87770cee 0x205402e80110eda 0xc00787930bda 0x29ea02fc24900a3) (w 0xbec01082db0a16 0x1e4c02c8051105e 0x443b682eb00f2 0x16a02cc00f0006))) (q (q (w 0x2d9432e886b0bae 0x1e440fb80590342 0x14402e877700be 0x5dc03c80730f26) (w 0x44007876d0006 0x1dc0eb8082801f 0xbac011817e80a3 0x2d6202cc177001e)) (q (w 0x149c28a81a108ea 0x1b6c04a845d0bce 0x3f4083405d8bda 0x9ec3c48a7d00ba) (w 0x1db43c6878f05f6 0xa5202ec0110eee 0x1d5c17d8129091a 0x103400887770eda)))) (q (q (q (w 0x176001805d001e 0xcec01c842d0219 0x83407a87330016 0x64c3c6809d05be) (w 0x5bc3c580fd022a 0x443b6800f00ba 0x119c04a40398006 0x1e2c07e80390f12)) (q (w 0x1743a2878d02de 0xf0c47f40398f1e 0x1e0c39984cf03ce 0x20242ef863f0406) (w 0x17e00184830bda 0x70c1f18b510cc1 0x1d5c094892d0e66 0x1ddc01c800f00be))) (q (q (w 0x17e00185df0c7e 0x10243ab82030e65 0x17c3c480df171e 0xe400185df0c7e) (w 0xe602e87450eee 0x93402fc5430425 0x120c00788ff0cc2 0x36c09a804a80e7)) (q (w 0x1c0c1e586990d9a 0x1fc3c687770882 0x12e01c805d0e8a 0x224c558805f0cc1) (w 0x17e241800f07fa 0x16045ff83c300e5 0xcfc220862b00fe 0xe438180d708b2))))) (q (q (q (q (w 0x1ce001804b0906 0x22bc039805f0809 0xe4001870301ae 0x18ac40e404b8096) (w 0xe402e805f8882 0xc201cc04b0f12 0x443b6801500ae 0x5601c87770f1a)) (q (w 0x3f428682490001 0x601c8015003a 0x35c19f824b02e5 0xf0c03f88af08a2) (w 0x30c24188ff08d6 0xc01c8001003a 0x17c3c44015801e 0x740208375002a))) (q (q (w 0x3c01c80030a72 0xc043b640158002 0xb4c0088093033e 0xc00785d31126) (w 0x120c24b878900be 0x542e988930056 0x3c01c80030002 0x7cc102878a8003)) (q (w 0x40400540158f1a 0x542f881990c2a 0xd1c33b81c70b42 0xbec3c781f3001e) (w 0x16401180110eda 0x42d0800302ee 0x1674288401d801e 0x4f427e8abb04b2)))) (q (q (q (w 0xae3bb800f0f22 0xf0c01585f10029 0x1a843c7834714ae 0x1b6c34e886b0882) (w 0x7cc2ef86630bda 0x5600e800100fe 0x1334259880f00a9 0x168400a8b7f0406)) (q (w 0x7cc0bb8003001e 0x19c0b240158002 0x1bb44dd8433019a 0xbec5cd8bc50e0e) (w 0x1db40bb82eb0cee 0x5429c80110002 0x17ea00ec003001e 0x13b400e8b7f1386))) (q (q (w 0x401081770816 0x3c00a80030a72 0x762d0800e802b 0x92407e808f0101) (w 0x1e441c1805a8043 0x20240108b4b0492 0x4b40f9878f0bda 0xbac17d820907b6)) (q (w 0x1db40bb80490a3e 0x7400780150022 0x67a010c0030002 0x8418080910922) (w 0x54024851f05d6 0x40bb876d003a 0x600780110006 0x1ce4001c3cf0e6d))))))) (q (q (q (q (q (q (w 0xc2c000400f8f86 0x562fa80008023 0x200ec28d0001 0xcbc00040218526) (w 0xc62f980008057 0x201cc1550001 0x50c0004041828a 0x12e09f80008093)) (q (w 0x202ac3230001 0xc9400040578276 0x16e00881fc80b3 0x202ec1850001) (w 0x13c000405f863a 0x19e0ae8000809f 0x2039c31f0001 0xcc400040798636))) (q (q (w 0x20e52080008103 0x2043ca9b0001 0x2a8c000408b94de 0x2465878000811f) (w 0x2049cb250001 0x1054000409788ae 0x26e33680008133 0x2030c0610001)) (q (w 0x443be40a7837a 0x14e02980008153 0x201fc03f0001 0x7ac00040ad83ba) (w 0x60128000815f 0x10a012c0110441 0x1dcc2d440118022 0x10e07180a3014a)))) (q (q (q (w 0x28e17c81b500c1 0x21d2052c88d0f7d 0x2ebc0148a0b0e12 0x4c2003c007055a) (w 0x5401885ed0dd6 0xd74465402980ba 0x177c31f83cd0c2e 0x110435085a30d96)) (q (w 0x20a432b805a8173 0x163426183d5043a 0x232c0228b6d0ad2 0x1eac3d387a9005e) (w 0x1be436585df0c7e 0x11622086a10b46 0xb414d83f70049 0x18fc4448791086a))) (q (q (w 0x1742f686eb0bbe 0xc400a876d0f16 0x1acc0a8805c805b 0x1e3c3c5844101d6) (w 0x5401681f30eda 0x16e5ef88ca805b 0x1e62007c00f0f3d 0x17ba001c7350006)) (q (w 0x1864349820f07de 0x10d446d872f0c46 0x3c00183830c72 0x168c36585df0c7e) (w 0x1c44c80908007 0x160298005030e 0x1dc028800d0006 0x12c02b800a8007))))) (q (q (q (q (w 0x1445328002800f 0xb400a82d9007e 0xd2c33940038062 0x1cbc21a802500fa) (w 0x1c1459e803d03e6 0x1ec43d287b30f72 0x17b431f86eb0006 0x17400a80310bbe)) (q (w 0x176c01a819e8007 0x260a006c0a3008e 0xd1c0a8811301ca 0x1ea43cf83cd0c72) (w 0x1b2c2ef863f0f76 0x110436086b30d42 0x1bac0f1400f8b46 0x1b2c02d80450bda))) (q (q (w 0x2e40a440358b46 0x186201ac045006a 0x2a3c252872f0026 0xe0c39d84351196) (w 0x1b2c35083cd0c2e 0xd400780450c7e 0x1e4c2ef85a30882 0xeca007c031002a)) (q (w 0xf6c2bd80690b2e 0x2c0238033033e 0x1cd40e180a7072e 0x4e00280a3013a) (w 0x1174053800d0015 0x196c28b81c30786 0x92006cbdf0e72 0x961c184fd0782)))) (q (q (q (w 0x1b24454845d13bd 0x4c04e800d0706 0x1600280f50062 0xbc1a389230129) (w 0x1e9c3d4879909fa 0x17b436d85a30d96 0x3940678112801b 0x10d43dd879f02a2)) (q (w 0x941c4879c8027 0x18e400983830e5e 0x1bac002800d086a 0x1b2c35086b30d82) (w 0x168c22085ed0c7e 0x160c01885cf0bbe 0xb40018015001e 0xfc41c185d88007))) (q (q (w 0x1e443c7878b068e 0x10d4012400583e6 0x17b431586a10dd6 0x1ecc59e84410e5e) (w 0x1400187b10f4a 0xe02e80150062 0x160f081db1115 0x360bb80230b35)) (q (w 0x1bc1778b710295 0x3e2ef86750b66 0x1d5a009c76d04a2 0x8e3c8878b02a6) (w 0xe0c21a872f0049 0x18ac3c787910f16 0x17b437584410d42 0x1740068031002a)))))) (q (q (q (q (q (w 0x7fa001c0030052 0xf5c3c54025802a 0x7b43c980150f22 0xbb2016c0310053) (w 0xb402c805d064e 0x46c0bf402f8062 0xd60b6875e8067 0x47a01ec12b0f15)) (q (w 0x170c06b818f090a 0xfe3b682c9059e 0x167c00980d70b1d 0x7fc01f85c1001e) (w 0x19d413c829d0566 0x2bec53c81a10bbe 0x1e32007c4ed0006 0xb242e184850c2e))) (q (q (w 0x115422e876d0f26 0x9e400780bf016e 0x2bec0d085df0cea 0x1db2007c4ed0006) (w 0x6840078789042a 0xbc13c800315f6 0x19d4016801509da 0x1d2007c0310bbe)) (q (w 0x5a438d829d006a 0xbc001800f0336 0x68410a400f805a 0x13b42ef867515f6) (w 0xbc13c80030062 0x4e007876d03e6 0x5b405880b70065 0x1c6c0c08005053a)))) (q (q (q (w 0x3c0bb80130336 0x174016802f0006 0x3e44c86f6800b 0x197c160842100d9) (w 0xf842068a15060a 0xfa406040138196 0x1e2c1c1816f1152 0x32c00987910f1a)) (q (w 0x13c007819f00ce 0x134179805f002a 0xc0d880ad000a 0x8a007c03909da) (w 0x3c009c757007a 0x1e22007c039002a 0x54007802d81a2 0x1e2a007c0730072))) (q (q (w 0xbe3c880150712 0x1e5c193809b086d 0x16400a8003036e 0x1d2a019c00f000a) (w 0x1bc422a80850dba 0x70404380090162 0x6dc14e8595033e 0x129c3c640098006)) (q (w 0x2f43c887330f16 0x103404f876c806b 0x24010800b006a 0x540d8807904f2) (w 0x13b40198003001e 0x5400980050062 0xc400a802d0062 0x2602a800580ba))))) (q (q (q (q (w 0x1e240d880070045 0x14093800301aa 0x1b04315801509da 0x2a007c0310882) (w 0x43c3c580490082 0x7cc09380070eae 0x13b403884410d82 0x3c00280030062)) (q (w 0xb60068a648047 0x19dc0e1805702e9 0x3c011800d005a 0x7c02e8009000a) (w 0xe401440058006 0x3604d808a8013 0x58c1d780af0329 0x26d4241806b02b6))) (q (q (w 0x20400284550916 0x8e10a80d2801f 0x29ec0d085df0cea 0x1654058800f0f12) (w 0x20402c808704f2 0x13b40e2800d033e 0x5400480030062 0x3400a8012801b)) (q (w 0x72c13b400d8062 0x58c28d89eb1116 0x26d407d80630106 0x178c29f800b104a) (w 0x2e00180050bca 0x1e2453d81a10045 0xabc2ef86750016 0x9e401082b3056a)))) (q (q (q (w 0x54001802b00b2 0xc404b819d0336 0x4a005c009001a 0x2e00a800b0062) (w 0x5401880070025 0x25c527400b8016 0x24005815900ea 0x5d2004c05d0006)) (q (w 0x259406c8087016a 0x1da45d8803b0c0a 0x13b40f48099033e 0x2e001803100ba) (w 0x3615a82af131d 0x29943ae871d0b55 0x49c00380190f16 0x70c22e800d00b2))) (q (q (w 0x6742198a7503be 0x23c0f481590016 0x14e401884ed002a 0xc002800900ba) (w 0x5c2001c003003e 0x1e3c3b680058022 0x18ac2a8870300fe 0x142d940078882)) (q (w 0x9f43558140800b 0x3ac42e862303c6 0x7e403d804301ce 0x22240d58b6d0a5a) (w 0x1b6c3c787910166 0x1bfc435876d0bda 0xc3c980070d3a 0xb3c1a6814c800f)))))))) (q (q (q (q (q (q (w 0x6ac5b6864b0a5a 0x3ac3c787910166 0x1b6c3b681f30006 0xc42f586270bda) (w 0x12004c0070f26 0xb22002c4410c56 0x65a005c27d05ce 0x7c427e86210a62)) (q (w 0x1402180e703f2 0x17b436d85b30afa 0x189c0d5800b060e 0x36001807f0bd6) (w 0x74c0fc8623173d 0x1a142be804301ce 0x144c2f583070b66 0x3e2f686db0356))) (q (q (w 0x3405287c300fe 0xfe2006c0030b06 0x1b7c37186a51426 0xd1420c83650a66) (w 0xb1416387d90baa 0x16ec2d1870b0346 0x74c2ea401181ce 0x90c122885d05d2)) (q (w 0x39c005c0110016 0x16cc4f481710086 0x168c38584410c56 0xc1c31385ed102a) (w 0x1fc2dd87bb0bd6 0x160c001800d0f7e 0x161c1d08730801b 0x2ac05482a30e32)))) (q (q (q (w 0x6b400b864a8023 0x16cc0b880370022 0x169438b84410c56 0x1b6c29785eb060e) (w 0x462d1870b0bda 0x1fc00284fd001d 0x14da002c5cf0b06 0x5c1af81d30c46)) (q (w 0x3e32582990486 0x15f40e8821d04c9 0x160c2d080890d0a 0xb34167827d00fe) (w 0x7cc3b680eb0356 0x1e3c00185eb0c4e 0x1c002800c802f 0x1db4001878f0062))) (q (q (w 0x1e2a002c009002e 0x9c3c54007802a 0x2d241e683830f1a 0x1fc422c833f0b02) (w 0x1e4c3a288310916 0x1be422086a10f22 0x1e244d780030b46 0x374220862b13d2)) (q (w 0x1401885b301ae 0x22a004c00300fe 0x58406680c50366 0x53c3ab818902be) (w 0xbb44b883270966 0x1e443c987451062 0x1c5c37c81270f2e 0x5c42d980dd0b46))))) (q (q (q (q (w 0x1fc00184410c56 0x2601880030012 0x1e5c3c885bb0015 0x198c2d1870b0cea) (w 0x2e07380e30bbe 0x2a006c45d0e8d 0x5c40d285830a1a 0x18ac4f485b30006)) (q (w 0x2403f84ed0882 0x1db40188003000a 0xbe40dd8060800b 0x6c0c781228013) (w 0xb9408282e10e8a 0x35c3ea8b1308ba 0x1e5c38185bb011a 0x1c2c3c7879300fe))) (q (q (w 0x28a4003400b8b46 0xc03f82030eae 0xf4411640078f22 0x1c41887330df2) (w 0x1e3c880030906 0x34406f83110e89 0x1c3c485b3011a 0xc03f8031004a)) (q (w 0x1641688878800f 0x58403281b30126 0x12cc0a78757031a 0x1c5c1768971064e) (w 0x2342d180d7024e 0x1e443cb87030796 0xc4276800300fe 0x2c0028007004a)))) (q (q (q (w 0x940018005000e 0x2e0088658800f 0x1fba003c0070f25 0x1fc02c8243024e) (w 0xb4406c8259044e 0x67c3838bb105aa 0x280420581a10b4e 0x13b429c8a510012)) (q (w 0xc00380050062 0x68417c80608013 0x794007801d033e 0x198c06b80a1006e) (w 0x22242ef87030796 0x42e787910f1e 0x9e40ec400180fe 0x68452182e30b7e))) (q (q (w 0x35c01b80a1001e 0x177c38183cb0cc6 0x1e3c44480010436 0xc403f85cf0f22) (w 0x1400480030b06 0x12e40064001800e 0x543c58a5f0706 0x1e4403f870301ae)) (q (w 0x2401787888013 0x2600180310f1a 0x2d243a2835b069d 0x18f409b840d0d42) (w 0x1c0c22083cb0706 0x1e443c580d10026 0x54001807f0a1a 0x1e00380090062)))))) (q (w 0xc43c888890015 0x1fc3c787970b76 0x1c00180050586 0x3440f940018002) (w 0x17400a80010062 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h32 h39 h55 h59 h61 h62 h79 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1048 u17 17),Z2094,(R u62 Z3197 62)⟩,⟨Z329,Z1247,Z2254,Z3595⟩,⟨Z569,(R Z1441 u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3837⟩,⟨(R u15 Z784 15),(R u39 Z1855 39),(R (R Z2804 u114 114) u126 126),Z4060⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1083 18),(R u34 Z2134 34),Z3325⟩,⟨(R u1 Z417 1),Z1288,Z2281,Z3686⟩,⟨Z615,(R u125 Z1492 125),(R Z2644 u123 123),Z3882⟩,⟨Z917,(R u34 Z1922 34),Z2922,Z4121⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1153 u31 31) u55 55),Z2185,Z3472⟩,⟨Z455,Z1337,(R u62 Z2339 62),Z3739⟩,⟨Z653,(R u39 Z1751 39),Z2682,Z3923⟩,⟨Z962,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u62 Z2977 62),Z4159⟩⟩,⟨⟨Z281,Z1198,Z2226,Z3542⟩,⟨Z522,(R (R Z1392 u95 95) u123 123),Z2448,Z3794⟩,⟨Z721,(R u34 Z1810 34),Z2736,Z3956⟩,⟨(R u82 Z1008 82),Z2056,(R (R Z3118 u123 123) u128 128),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1057,Z2106,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z353,(R Z1259 u17 17),Z2258,Z3632⟩,⟨Z595,(R Z1446 u96 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨Z814,Z1872,(R Z2883 u55 55),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1107 82),(R u98 Z2152 98),Z3335⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3704⟩,⟨(R u15 Z621 15),(R u62 Z1507 62),Z2652,Z3886⟩,⟨Z934,(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),Z4128⟩⟩,⟨⟨(R u65 Z221 65),Z1158,(R (R Z2196 u47 47) u59 59),Z3493⟩,⟨Z489,(R (R Z1363 u31 31) u59 59),Z2351,Z3756⟩,⟨(R Z668 u79 79),(R u39 Z1764 39),Z2693,Z3930⟩,⟨(R Z967 u81 81),(R u39 Z2016 39),Z3007,(R Z967 u81 81)⟩⟩,⟨⟨Z289,Z1212,Z2231,Z3553⟩,⟨(R u15 Z530 15),Z1403,(R Z2459 u47 47),Z3805⟩,⟨(R u15 Z726 15),(R u98 Z1827 98),(R u62 Z2755 62),Z4032⟩,⟨(R u82 Z1012 82),Z2064,(R Z3123 u128 128),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1069,(R Z2114 u97 97),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z392,Z1265,Z2265,Z3639⟩,⟨Z604,Z1464,(R (R Z2615 u55 55) u59 59),Z3863⟩,⟨(R (R Z824 u79 79) u96 96),Z1898,Z2904,(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨Z184,(R u82 Z1115 82),(R u98 Z2160 98),Z3452⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),(R Z2324 u111 111),Z3721⟩,⟨(R u15 Z630 15),Z1534,Z2656,Z3902⟩,⟨(R Z940 u17 17),(R u98 Z1950 98),(R u125 Z2955 125),Z4135⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨(R Z507 u66 66),Z1369,Z2362,Z3765⟩,⟨Z694,Z1780,Z2700,Z3937⟩,⟨(R u18 Z981 18),(R u39 Z2021 39),Z3085,(R u18 Z981 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1224,Z2236,Z3575⟩,⟨Z546,(R Z1420 u32 32),(R (R Z2482 u111 111) u128 128),Z3813⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1837 98),(R u62 Z2768 62),Z4040⟩,⟨Z1027,Z2076,(R u127 (R u125 Z3164 125) 127),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1074 u81 81),(R u34 Z2119 34),Z3317⟩,⟨Z403,Z1277,Z2269,Z3680⟩,⟨Z610,(R (R Z1473 u31 31) u61 61),Z2623,Z3874⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),Z4114⟩⟩,⟨⟨(R Z191 u66 66),Z1126,Z2170,Z3463⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),(R u62 Z2332 62),Z3733⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),Z2678,Z3913⟩,⟨Z951,(R u39 Z1971 39),Z2965,Z4139⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨(R u15 Z513 15),(R Z1388 u95 95),(R Z2376 u126 126),Z3787⟩,⟨Z716,(R (R Z1795 u97 97) u103 103),(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨(R u82 Z998 82),Z2052,(R Z3096 u59 59),(R u82 Z998 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1235,Z2247,Z3585⟩,⟨Z558,Z1429,(R Z2487 u128 128),Z3826⟩,⟨(R u15 Z778 15),(R u98 Z1841 98),Z2783,Z4054⟩,⟨Z1039,(R Z2086 u33 33),(R u62 Z3193 62),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,Z2100,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z332,Z1248,Z2255,Z3596⟩,⟨Z572,(R Z1442 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3839⟩,⟨(R u15 Z786 15),(R u39 Z1866 39),Z2859,Z4061⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1087 18),(R u98 Z2145 98),Z3327⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2285,Z3688⟩,⟨Z616,(R u125 Z1493 125),(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨Z922,(R u34 Z1924 34),(R (R Z2933 u59 59) u61 61),Z4122⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1154 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3488⟩,⟨Z460,Z1341,(R u62 Z2341 62),Z3741⟩,⟨Z663,(R u39 Z1752 39),Z2690,Z3924⟩,⟨Z963,Z2011,(R u62 Z2978 62),Z4160⟩⟩,⟨⟨Z282,(R Z1203 u32 32),Z2228,Z3543⟩,⟨(R u15 Z524 15),(R (R Z1393 u95 95) u123 123),Z2453,Z3799⟩,⟨Z722,(R u34 Z1811 34),(R u125 Z2744 125),Z3958⟩,⟨(R u82 Z1009 82),Z2057,(R (R Z3119 u123 123) u128 128),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1063,Z2109,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z382,(R Z1260 u17 17),Z2259,Z3633⟩,⟨Z597,Z1447,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3858⟩,⟨Z816,(R Z1877 u33 33),(R Z2884 u55 55),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z172,(R u82 Z1108 82),(R u98 Z2154 98),Z3337⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3706⟩,⟨(R u15 Z622 15),(R u62 Z1509 62),Z2653,Z3895⟩,⟨Z935,(R u98 Z1943 98),(R u125 Z2944 125),Z4129⟩⟩,⟨⟨(R u65 Z225 65),Z1161,Z2200,Z3495⟩,⟨Z491,(R (R Z1364 u31 31) u59 59),Z2356,Z3758⟩,⟨(R Z670 u79 79),(R u39 Z1765 39),(R Z2696 u114 114),Z3931⟩,⟨(R u18 Z971 18),(R u39 Z2017 39),(R (R Z3012 u114 114) u126 126),(R u18 Z971 18)⟩⟩,⟨⟨Z293,Z1214,Z2232,Z3559⟩,⟨(R u15 Z531 15),Z1404,(R Z2460 u47 47),Z3806⟩,⟨(R u15 Z729 15),(R u98 Z1828 98),(R u62 Z2761 62),Z4034⟩,⟨Z1021,Z2065,(R u127 (R u125 Z3161 125) 127),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1070 u81 81),(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨Z400,Z1267,Z2266,Z3641⟩,⟨Z605,(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z1900 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z185,(R u82 Z1119 82),(R u98 Z2161 98),Z3458⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),Z2329,Z3722⟩,⟨(R u15 Z631 15),(R (R Z1548 u96 96) u126 126),(R Z2670 u50 50),(R (R Z3903 u32 32) u96 96)⟩,⟨(R Z941 u17 17),Z1955,(R u125 Z2956 125),Z4136⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),(R Z2218 u111 111),Z3505⟩,⟨(R Z509 u66 66),Z1370,Z2364,Z3769⟩,⟨Z695,Z1781,Z2710,Z3938⟩,⟨(R u18 Z983 18),Z2025,(R Z3092 u59 59),(R u18 Z983 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1227,Z2240,Z3578⟩,⟨Z547,Z1423,(R (R Z2484 u111 111) u128 128),Z3814⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1838 98),(R u62 Z2773 62),Z4044⟩,⟨Z1032,Z2077,(R u127 (R u125 Z3165 125) 127),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1076,(R u34 Z2122 34),Z3318⟩,⟨Z404,(R Z1282 u81 81),Z2270,Z3682⟩,⟨Z612,(R u125 Z1480 125),Z2630,Z3875⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z4115⟩⟩,⟨⟨Z194,Z1129,Z2172,Z3464⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),Z2333,Z3735⟩,⟨Z650,(R u98 Z1739 98),Z2679,Z3914⟩,⟨Z952,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u62 Z2966 62),Z4153⟩⟩,⟨⟨(R u65 Z239 65),Z1186,(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨(R u15 Z517 15),(R (R Z1389 u95 95) u123 123),(R Z2380 u126 126),Z3789⟩,⟨Z718,(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨(R u82 Z999 82),Z2053,Z3111,(R u82 Z999 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1236,Z2250,Z3586⟩,⟨(R Z559 u79 79),Z1430,Z2488,Z3829⟩,⟨(R u15 Z779 15),Z1850,Z2795,Z4055⟩,⟨Z1043,(R Z2088 u33 33),(R u62 Z3194 62),Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1052,Z2102,(R u62 (R Z3199 u61 61) 62)⟩,⟨(R (R Z348 u79 79) u103 103),Z1251,Z2256,Z3613⟩,⟨Z575,(R Z1443 u96 96),Z2525,Z3840⟩,⟨Z795,(R u39 Z1867 39),(R Z2880 u55 55),Z4062⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1094 18),(R u98 Z2148 98),Z3328⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨Z617,(R Z1494 u95 95),(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨Z924,(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z4124⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1155 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3489⟩,⟨Z486,Z1349,(R u62 Z2343 62),Z3745⟩,⟨Z664,Z1754,Z2691,(R (R Z3925 u32 32) u96 96)⟩,⟨(R Z964 u81 81),(R u39 Z2013 39),Z2994,Z4163⟩⟩,⟨⟨Z287,(R Z1208 u32 32),Z2229,Z3546⟩,⟨(R u15 Z525 15),Z1394,(R Z2456 u47 47),Z3800⟩,⟨Z723,(R u34 Z1813 34),(R Z2749 u119 119),Z3959⟩,⟨(R u82 Z1010 82),(R Z2058 u103 103),(R (R Z3120 u123 123) u128 128),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨Z88,Z1064,(R Z2111 u97 97),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z386,Z1262,Z2261,Z3635⟩,⟨Z600,Z1453,Z2594,Z3860⟩,⟨Z818,Z1887,Z2897,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z175,(R u82 Z1109 82),(R u98 Z2157 98),Z3339⟩,⟨(R u65 Z434 65),(R u18 Z1308 18),(R u125 Z2308 125),Z3718⟩,⟨Z625,(R u62 Z1510 62),Z2654,Z3896⟩,⟨Z936,(R u98 Z1944 98),Z2946,Z4130⟩⟩,⟨⟨(R u65 Z226 65),Z1167,Z2205,Z3496⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),Z2357,Z3762⟩,⟨Z671,Z1766,(R Z2697 u114 114),Z3934⟩,⟨(R u18 Z972 18),(R u39 Z2019 39),(R (R Z3016 u114 114) u126 126),(R u18 Z972 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1215,Z2233,Z3560⟩,⟨Z541,Z1414,Z2472,Z3808⟩,⟨(R u15 Z735 15),(R u98 Z1829 98),(R u62 Z2762 62),(R (R Z4035 u32 32) u96 96)⟩,⟨Z1023,Z2067,(R u127 (R u125 Z3162 125) 127),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1071 u81 81),(R Z2116 u97 97),(R u63 Z3270 63)⟩,⟨Z401,Z1273,Z2267,Z3651⟩,⟨Z606,(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z1901 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z186,(R u82 Z1120 82),(R u98 Z2163 98),Z3460⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),Z2330,Z3724⟩,⟨(R u15 Z632 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2671 u50 50),Z3908⟩,⟨Z948,(R u39 Z1962 39),(R u125 Z2957 125),Z4137⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3506⟩,⟨(R Z510 u66 66),Z1375,Z2368,Z3773⟩,⟨Z707,Z1792,(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨(R u18 Z985 18),Z2028,(R Z3093 u59 59),(R u18 Z985 18)⟩⟩,⟨⟨(R u39 Z310 39),(R Z1230 u96 96),Z2241,Z3579⟩,⟨Z548,Z1424,(R (R Z2485 u111 111) u128 128),Z3816⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1839 98),(R Z2776 u50 50),Z4045⟩,⟨Z1037,Z2080,(R u127 (R u125 Z3166 125) 127),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1077 18),(R u34 Z2125 34),Z3319⟩,⟨Z405,(R Z1285 u81 81),Z2275,Z3683⟩,⟨Z613,(R u125 Z1482 125),(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),(R Z2911 u128 128),Z4118⟩⟩,⟨⟨(R u1 Z205 1),Z1130,Z2174,Z3465⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),(R u62 Z2335 62),Z3737⟩,⟨Z651,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680,Z3916⟩,⟨Z960,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u62 Z2971 62),Z4155⟩⟩,⟨⟨Z244,Z1189,Z2223,Z3538⟩,⟨(R u15 Z518 15),(R (R Z1390 u95 95) u123 123),Z2435,Z3791⟩,⟨Z719,(R u34 Z1801 34),(R u125 Z2731 125),Z3952⟩,⟨(R u82 Z1000 82),Z2054,Z3112,(R u82 Z1000 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1239,Z2252,Z3591⟩,⟨(R Z560 u79 79),Z1436,Z2499,Z3830⟩,⟨(R u15 Z781 15),Z1852,(R (R Z2800 u114 114) u126 126),Z4056⟩,⟨(R Z1044 u17 17),Z2091,(R u62 Z3195 62),(R Z1044 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1053,Z2103,(R u62 (R Z3200 u61 61) 62)⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1256 u17 17),Z2257,Z3620⟩,⟨Z593,(R Z1445 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3841⟩,⟨(R Z803 u32 32),(R u39 Z1868 39),(R Z2881 u55 55),Z4063⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1103 82),(R u98 Z2151 98),Z3333⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3703⟩,⟨Z618,Z1500,Z2647,Z3885⟩,⟨Z926,(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z4127⟩⟩,⟨⟨(R u1 Z213 1),Z1156,(R (R Z2195 u47 47) u59 59),Z3491⟩,⟨Z488,Z1355,(R u62 Z2345 62),Z3749⟩,⟨(R Z667 u79 79),(R u39 Z1763 39),Z2692,Z3929⟩,⟨(R Z966 u81 81),(R u39 Z2014 39),Z2995,(R Z966 u81 81)⟩⟩,⟨⟨Z288,Z1211,Z2230,Z3547⟩,⟨(R u15 Z529 15),Z1398,(R Z2458 u47 47),Z3803⟩,⟨(R u15 Z725 15),(R u98 Z1826 98),Z2753,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u82 Z1011 82),(R Z2060 u103 103),(R (R Z3122 u123 123) u128 128),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1065,(R Z2112 u97 97),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z387,Z1264,Z2262,Z3637⟩,⟨Z603,Z1455,Z2604,Z3861⟩,⟨Z821,Z1888,Z2898,(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨Z176,(R u82 Z1113 82),(R u98 Z2158 98),Z3341⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),(R u125 Z2321 125),Z3719⟩,⟨Z628,Z1532,Z2655,Z3901⟩,⟨Z937,(R u98 Z1948 98),Z2948,Z4131⟩⟩,⟨⟨(R u65 Z227 65),(R Z1176 u95 95),Z2211,Z3498⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),Z2359,Z3763⟩,⟨Z681,(R Z1770 u33 33),(R Z2699 u114 114),Z3935⟩,⟨(R u18 Z974 18),(R u39 Z2020 39),Z3071,(R u18 Z974 18)⟩⟩,⟨⟨Z300,Z1218,Z2235,Z3561⟩,⟨Z542,(R Z1415 u32 32),Z2476,Z3809⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1836 98),(R u62 Z2767 62),Z4039⟩,⟨Z1025,Z2070,(R u127 (R u125 Z3163 125) 127),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1072 u81 81),Z2117,(R u63 Z3272 63)⟩,⟨Z402,Z1274,Z2268,Z3670⟩,⟨Z607,(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1904 u97 97) u103 103),(R Z2908 u119 119),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1121 82),Z2166,Z3462⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),Z2331,Z3726⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),(R Z2673 u50 50),Z3909⟩,⟨Z950,(R u39 Z1965 39),(R Z2962 u123 123),Z4138⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),(R Z2220 u123 123),Z3517⟩,⟨Z512,Z1381,Z2370,Z3774⟩,⟨Z715,(R (R Z1794 u97 97) u103 103),(R (R Z2722 u55 55) u61 61),(R (R Z3946 u32 32) u96 96)⟩,⟨(R u82 Z997 82),Z2051,(R Z3094 u59 59),(R u82 Z997 82)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1234 u96 96),Z2242,Z3582⟩,⟨Z554,Z1428,(R (R Z2486 u111 111) u128 128),Z3823⟩,⟨Z777,(R u98 Z1840 98),Z2782,(R (R Z4050 u32 32) u96 96)⟩,⟨Z1038,Z2083,(R (R u125 Z3175 125) u126 126),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1081 18),(R u34 Z2128 34),Z3323⟩,⟨Z406,(R Z1286 u81 81),Z2276,Z3684⟩,⟨Z614,(R u125 Z1491 125),(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1917 34),Z2912,Z4119⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1151 u31 31) u55 55),Z2179,Z3467⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),(R u62 Z2337 62),Z3738⟩,⟨Z652,Z1746,Z2681,Z3918⟩,⟨Z961,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u62 Z2972 62),Z4156⟩⟩,⟨⟨Z275,Z1192,Z2224,Z3540⟩,⟨(R u15 Z519 15),(R Z1391 u123 123),Z2446,Z3793⟩,⟨Z720,(R u34 Z1802 34),(R u125 Z2735 125),Z3955⟩,⟨(R u82 Z1007 82),Z2055,Z3117,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1242,Z2253,Z3594⟩,⟨Z565,Z1440,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3835⟩,⟨(R u15 Z782 15),(R u39 Z1854 39),(R (R Z2801 u114 114) u126 126),Z4059⟩,⟨(R Z1046 u17 17),Z2093,(R u62 Z3196 62),(R Z1046 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
