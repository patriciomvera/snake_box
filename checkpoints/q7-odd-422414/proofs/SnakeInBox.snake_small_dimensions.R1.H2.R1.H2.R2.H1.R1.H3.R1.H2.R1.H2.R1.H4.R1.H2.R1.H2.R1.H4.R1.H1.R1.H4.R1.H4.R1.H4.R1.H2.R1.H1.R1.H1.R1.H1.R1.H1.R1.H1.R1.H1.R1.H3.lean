import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2088325 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 102264782405656) (lf 141838208024582) (lf 141838208024582)) (lf 129205167038635) (lf 1679437) (lf 139104396091627)) (node (node (lf 9961593089371192508422) (lf 123158187999296) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030833297) (lf 14832803989) (lf 1135041812513849524)) (node (lf 1253401) (lf 16711590041) (lf 121510733373595) (lf 3309861)) (node (lf 123705863938201) (lf 1581121) (lf 16242262243) (lf 3490145))) (node (node (node (lf 13355835527) (lf 119857237147676) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 1504245711217672206) (lf 7584194609)) (node (node (lf 3288473609) (lf 119861129461846) (lf 3288473609) (lf 3288473609)) (lf 63225610002451) (lf 14430036119) (lf 14020102025498824900700)) (node (lf 50031738707979) (lf 1414163272303001626) (lf 68725987057693) (lf 3506487)) (node (lf 1482925) (lf 1630279) (lf 127558852591782) (lf 3285391))) (node (node (node (lf 900812294115631238) (lf 1917034) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360112928808026126) (lf 7584096273) (lf 1666395641519685682)) (node (node (lf 12013723795) (lf 136354475212896) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 53332287234073) (lf 8658067553)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 139103053717661) (lf 3178821)) (node (lf 127005875364007) (lf 963883583378350214) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 62126769446957) (lf 133605361344659) (lf 68727329415221)) (node (node (lf 47830433718291) (lf 138555109113976) (lf 47830433718291) (lf 47830433718291)) (lf 1396146124410372118) (lf 136903761928345) (lf 3482023)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 6510321697) (lf 3408215)) (node (lf 11879653513) (lf 50033081294923) (lf 1630361895557480490) (lf 100065222246416)))) (node (node (node (node (lf 9799024774) (lf 119856968712216) (lf 9799024774) (lf 9799024774)) (lf 129204361715851) (lf 630797) (lf 139104127639725)) (node (node (lf 113809185431687) (lf 133053792796736) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607889) (lf 48934106587159) (lf 1693423836756607080)) (node (lf 10805780629) (lf 16711491737) (lf 990912328639266970) (lf 3309867)) (node (lf 106113677861009) (lf 11806492703664571285536) (lf 1612345848116297798) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 133051376877596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 113813011087502) (lf 16175169768)) (node (node (lf 792721505079378060) (lf 136353804124246) (lf 792721505079378060) (lf 792721505079378060)) (lf 102816485367955) (lf 66526426882133) (lf 139104664527069)) (node (lf 102814874558603) (lf 103916399648923) (lf 123709890977997) (lf 3440955)) (node (lf 56628540153895) (lf 47834057990151) (lf 62129454243881) (lf 3482023))) (node (node (node (lf 2885804043) (lf 2064508) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 63228026200147) (lf 134706483585203)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 119311441764505) (lf 8658034753)) (node (lf 103914386186381) (lf 68723570860061) (lf 9298167940976811344028) (lf 3342661)) (node (lf 1035927981531660455) (lf 1646665) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 86321394720907) (lf 113262180548666) (lf 86321394720907) (lf 86321394720907)) (lf 91882494582086001678942224) (lf 1744981) (lf 13724936101522781667380)) (node (lf 47832446984199) (lf 100617260679318) (lf 9150593986187843141784) (lf 3211535)) (node (lf 53328528777241) (lf 139100906021021) (lf 15101304993) (lf 3539287)) (node (lf 15637749897) (lf 58829979607051) (lf 129207851638955) (lf 117657408552976)))) (node (node (node (node (lf 2617434119) (lf 131951596797976) (lf 2617434119) (lf 2617434119)) (lf 1053944578930204810) (lf 13758980237) (lf 132507057627309)) (node (node (lf 927820697673220230) (lf 119860592590926) (lf 927820697673220230) (lf 927820697673220230)) (lf 8855301943827497287824) (lf 1540279456911376406) (lf 16712114409)) (node (lf 10805780617) (lf 1116992775226982552) (lf 68725987057755) (lf 3522863)) (node (lf 864779649611399312) (lf 106115557105825) (lf 128108608643271) (lf 3506535))) (node (node (node (lf 92919001325703) (lf 1490998) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488486540) (lf 7583948873) (lf 16175136944)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 53332287348761) (lf 139104597410012)) (node (lf 981870491076804746) (lf 103366643826858) (lf 139103053766861) (lf 3350935)) (node (lf 10847144907794660253702) (lf 113812943986823) (lf 66528037642281) (lf 3506547))) (node (node (node (lf 5033517067) (lf 136351119769646) (lf 5033517067) (lf 5033517067)) (lf 96218677297294) (lf 12470512451469814947858) (lf 134156727763122)) (node (node (lf 46731190542357) (lf 133056611369066) (lf 46731190542357) (lf 46731190542357)) (lf 2007221) (lf 119311441666201) (lf 3162371)) (node (lf 121506572181645) (lf 68723839311917) (lf 1843415) (lf 3359055)) (node (lf 3288670247) (lf 14564270279) (lf 1117020816129196200) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 126456320278586) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783081) (lf 7852499029) (lf 136905641320629)) (node (lf 118207768879239) (lf 12953510057) (lf 1558296054712647706) (lf 3375389)) (node (lf 35736342700049) (lf 139101174472877) (lf 1859683) (lf 3473755)) (node (lf 58827831894059) (lf 129207314784459) (lf 1062978719843958954) (lf 128652524994576)))) (node (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 1062970472097464460) (lf 1080994218401956012)) (node (node (lf 1187857) (lf 131955220676686) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 14564384967) (lf 2072701)) (node (lf 1269787) (lf 33539064487963) (lf 51133398229021) (lf 3359031)) (node (lf 1008911880453030032) (lf 1679561) (lf 127558852821190) (lf 3359083))) (node (node (node (lf 110511187435657) (lf 1753174) (lf 110511187435657) (lf 110511187435657)) (lf 25841409253391) (lf 7584096333) (lf 64329148424243)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 1089973376620331187) (lf 66526963769429) (lf 1139544861982818492)) (node (lf 1286173) (lf 102816283967642) (lf 123709890928797) (lf 3473729)) (node (lf 100616656707719) (lf 127008023109831) (lf 136905372803303) (lf 3252619))) (node (node (node (lf 13624254603) (lf 119858981978166) (lf 13624254603) (lf 13624254603)) (lf 62125695688745) (lf 133605361361107) (lf 68727597867123)) (node (node (lf 810733705035423890) (lf 136355548954736) (lf 810733705035423890) (lf 810733705035423890)) (lf 30239992635415) (lf 136903762026649) (lf 3293443)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 1761487) (lf 3244369)) (node (lf 1384615) (lf 14564270217) (lf 59930564976683) (lf 83572547584016))) (node (node (node (lf 1171471) (lf 138550948364346) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 14295916693) (lf 139104933028053)) (node (lf 819738705199775878) (lf 16711606441) (lf 14832853195) (lf 3293473)) (node (lf 10625756950164750401552) (lf 7084401006900703232156) (lf 194621209395299) (lf 3244381)) (node (lf 102816082665643) (lf 981897982156300426) (lf 68726792478797) (lf 138548129792016))))) (node (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (lf 129204227498123) (lf 630859) (lf 132507057873101)) (node (node (lf 96216999387275) (lf 126456722931776) (lf 96216999387275) (lf 96216999387275)) (lf 106114751733905) (lf 16443416725) (lf 1135043461982617780)) (node (lf 48930482233367) (lf 12953395353) (lf 14698569931) (lf 3326245)) (node (lf 106113677893777) (lf 35738221944865) (lf 1892455) (lf 3514795))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 113813078204559) (lf 7584161841)) (node (node (lf 6493974569610265067656) (lf 123159664394326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289920815357093109778) (lf 972895731106496662) (lf 14020102025498824900668)) (node (lf 10404224881745549475850) (lf 1414163272302936090) (lf 105180088500219139439820828) (lf 3522871)) (node (lf 12081004712) (lf 47834058006599) (lf 127008761233574) (lf 3375473))) (node (node (node (lf 900812294652502150) (lf 1966192) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510375) (lf 12396644405983100600336) (lf 1666395090623021106)) (node (node (lf 14161207443) (lf 138553498501216) (lf 14161207443) (lf 14161207443)) (lf 7852236853) (lf 66526963769369) (lf 8658067521)) (node (lf 103914654638235) (lf 68723839311931) (lf 139103053652125) (lf 3227973)) (node (lf 127005338427527) (lf 1035941177416278150) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 35737416572945) (lf 981902380739747986) (lf 68727597867093)) (node (lf 47830433718279) (lf 12282388647) (lf 8265118743802991411352) (lf 3514795)) (node (lf 1318945) (lf 139100906021045) (lf 6510288929) (lf 3424599)) (node (lf 15637815465) (lf 58829979623499) (lf 130307900334283) (lf 102264245534736)))) (node (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 7315628109) (lf 130307900154029)) (node (node (lf 113811198713999) (lf 136352327729216) (lf 113811198713999) (lf 113811198713999)) (lf 7084346957107568115856) (lf 47834326425623) (lf 1693423836756607064)) (node (lf 10268876937) (lf 864791196094234776) (lf 1810525) (lf 3359023)) (node (lf 123705863905425) (lf 1441222253865205792) (lf 1612345848116297766) (lf 3342691))) (node (node (node (lf 84122371432583) (lf 136349911810076) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 6510207053) (lf 132506990739632)) (node (node (lf 792721505079378056) (lf 138552827412566) (lf 792721505079378056) (lf 792721505079378056)) (lf 133603213615283) (lf 48934106603545) (lf 139104664527037)) (node (lf 120409073885339) (lf 103916399583387) (lf 139103322218715) (lf 3473723)) (node (lf 30239724199943) (lf 56630151012359) (lf 66527500755017) (lf 3539313))) (node (node (node (lf 5033287691) (lf 105564793733166) (lf 5033287691) (lf 5033287691)) (lf 96768768688294) (lf 63228026216531) (lf 133605898215603)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 123709622509769) (lf 8657969249)) (node (lf 121506572230797) (lf 35738221977629) (lf 9298167940976811278492) (lf 3162439)) (node (lf 1035923583082487942) (lf 598087) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 95117487743115) (lf 117660227125306) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783085) (lf 5973385299) (lf 13724936103172250435636)) (node (lf 100615582834835) (lf 12953510069) (lf 9150593986187708924056) (lf 3244303)) (node (lf 35736342732817) (lf 106115557138589) (lf 15101272225) (lf 3359067)) (node (lf 1400875) (lf 12175328513094859710474) (lf 129758144512202) (lf 119856431841296)))) (node (node (node (node (lf 4764917767) (lf 136349643374616) (lf 4764917767) (lf 4764917767)) (lf 1053944579064422538) (lf 15906611405) (lf 139104127393965)) (node (node (lf 927837190414786698) (lf 123159127523406) (lf 927837190414786698) (lf 927837190414786698)) (lf 8855301943827363070096) (lf 1540278906820018198) (lf 16712114393)) (node (lf 14563942553) (lf 1116998272919339160) (lf 53332555816989) (lf 3211569)) (node (lf 1008894837687255184) (lf 12953460897) (lf 128108608643239) (lf 3178857))) (node (node (node (lf 110511187370119) (lf 1523770) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 7584096335) (lf 132506990739632)) (node (node (lf 5570224147) (lf 131956025983066) (lf 5570224147) (lf 5570224147)) (lf 133602945163411) (lf 66526426882121) (lf 139104597409980)) (node (lf 981886983818403986) (lf 103366643826842) (lf 121510733389981) (lf 3375425)) (node (lf 100617059377319) (lf 127008023060679) (lf 13282160193960348811304) (lf 3539315))) (node (node (node (lf 9597722763) (lf 102266795671606) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 12470512453668838203410) (lf 1099011914909499570)) (node (node (lf 86321931657363) (lf 136355146301546) (lf 86321931657363) (lf 86321931657363)) (lf 12685058197) (lf 136903762043033) (lf 3187075)) (node (lf 121508719730837) (lf 68723839311901) (lf 1843407) (lf 3440975)) (node (lf 7046766631) (lf 15638012103) (lf 1117024664621220008) (lf 3473791))) (node (node (node (lf 112711552966797) (lf 128655343566906) (lf 112711552966797) (lf 112711552966797)) (lf 97318524493969) (lf 14564368595) (lf 139104664576213)) (node (lf 118209782161559) (lf 12953510041) (lf 1558296054712582170) (lf 3391773)) (node (lf 53328528744465) (lf 139101174472861) (lf 63229100089443) (lf 3490139)) (node (lf 58827026554891) (lf 129206375243915) (lf 129207784521898) (lf 131951059927056)))) (node (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 1140973577) (lf 133054732320846) (lf 1140973577) (lf 1140973577)) (lf 63225878454323) (lf 14564384919) (lf 68727329366109)) (node (lf 50029725442067) (lf 33539064422427) (lf 68725718605853) (lf 3408183)) (node (lf 160532187676712) (lf 1745097) (lf 127558852821158) (lf 3391851))) (node (node (node (lf 110512261177481) (lf 1785946) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899417126) (lf 6510190609) (lf 63228563054643)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (lf 1089971177462849682) (lf 53332287332377) (lf 3129472)) (node (lf 33537319477275) (lf 1548349) (lf 139103322218701) (lf 3506497)) (node (lf 127005875314855) (lf 127007486173319) (lf 132506789404873) (lf 3375481))) (node (node (node (lf 10403045515) (lf 123157516910646) (lf 10403045515) (lf 10403045515)) (lf 35737416622097) (lf 133604958691475) (lf 66528306159701)) (node (node (lf 954862087250813074) (lf 138554572243056) (lf 954862087250813074) (lf 954862087250813074)) (lf 170427993702438) (lf 136904298930377) (lf 3326211)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 123159933796558) (lf 3162451)) (node (lf 11342766217) (lf 15638012041) (lf 1630362445917470794) (lf 85771570872336))) (node (node (node (lf 43433863553039) (lf 113262583201856) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849681) (lf 14832836821) (lf 139104933028021)) (node (lf 963870386017198226) (lf 16711606425) (lf 14832853147) (lf 3326241)) (node (lf 10625756967207516209176) (lf 9298023808194401697964) (lf 133606435250403) (lf 3318163)) (node (lf 96218878664843) (lf 1053955576194228362) (lf 68727060930637) (lf 85772107743256))))) (node (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 761933) (lf 132507057873069)) (node (node (lf 113809185431691) (lf 128655746220096) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607913) (lf 9003002018649834406036) (lf 2039929)) (node (lf 10330573015638421454856) (lf 16711688361) (lf 14698569883) (lf 3211559)) (node (lf 123705863938193) (lf 1441222253865304112) (lf 57731273482279) (lf 3539297))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 13893197967) (lf 13577380161132188991536)) (node (node (lf 720655664502898824) (lf 128657222615126) (lf 720655664502898824) (lf 720655664502898824)) (lf 102816619602099) (lf 1777753) (lf 14020102025498824769596)) (node (lf 102814874558611) (lf 1414162721943142426) (lf 105181121531399715324264476) (lf 3359035)) (node (lf 1368103) (lf 56630687899719) (lf 1908841) (lf 3441009))) (node (node (node (lf 900812294652559497) (lf 1982578) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524477583) (lf 1728595) (lf 134706483716307)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 1482931) (lf 66526426767385) (lf 8658034801)) (node (lf 121506840682651) (lf 68723570860085) (lf 9298167940976811344076) (lf 3260741)) (node (lf 127005875298439) (lf 1035945575462789254) (lf 136905372803273) (lf 3375485))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 62126769446953) (lf 1089988771796639890) (lf 68727597867061)) (node (lf 47832447000599) (lf 12282388631) (lf 9150593986187843240088) (lf 3547567)) (node (lf 18143888220177) (lf 103916399599773) (lf 12987084341976316444704) (lf 3473751)) (node (lf 1384585) (lf 58829979639883) (lf 130307900334251) (lf 105562780467216)))) (node (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 837765199746654346) (lf 14832738507) (lf 139104396091597)) (node (node (lf 113811198697611) (lf 138551351017536) (lf 113811198697611) (lf 113811198697611)) (lf 8855301943827497320616) (lf 1540279456911474758) (lf 1693423836756508760)) (node (lf 119307280490633) (lf 1116998272919437480) (lf 53332555817045) (lf 3408175)) (node (lf 123708011454617) (lf 12953559217) (lf 1612345848116068390) (lf 3424615))) (node (node (node (lf 92918464454791) (lf 138548935098396) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 7583948877) (lf 132506990739632)) (node (node (lf 792721505079361672) (lf 123159932829786) (lf 792721505079361672) (lf 792721505079361672)) (lf 133602810945683) (lf 53332287348809) (lf 139104664395965)) (node (lf 120409073868947) (lf 102816351084699) (lf 139103053766869) (lf 3506491)) (node (lf 56628540203047) (lf 12027736546106405347334) (lf 66527500754985) (lf 3391859))) (node (node (node (lf 2885902347) (lf 119858445107246) (lf 2885902347) (lf 2885902347)) (lf 96768768688270) (lf 50033618214931) (lf 134156727894226)) (node (node (lf 15944596496403) (lf 138553901154406) (lf 15944596496403) (lf 15944596496403)) (lf 1548469) (lf 136904298930391) (lf 8657969217)) (node (lf 121508719730843) (lf 68723839311925) (lf 9298154428528259072156) (lf 3211591)) (node (lf 1035927981128999046) (lf 5973286983) (lf 1117024664621465768) (lf 3383707))) (node (node (node (lf 95118293049483) (lf 119859250413626) (lf 95118293049483) (lf 95118293049483)) (lf 97318524526737) (lf 6241853525) (lf 139104933028083)) (node (lf 118207768879251) (lf 12282405017) (lf 1794139) (lf 3490073)) (node (lf 53328528777233) (lf 139101174472885) (lf 123709890961569) (lf 3391835)) (node (lf 32438747504683) (lf 120410416455883) (lf 129758144512170) (lf 123154966773776)))) (node (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 14832738445) (lf 1135039063399416012)) (node (node (lf 927837190414786694) (lf 126457662455886) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 14564384979) (lf 16712016089)) (node (lf 14563877001) (lf 1116998272785121432) (lf 68725718605909) (lf 3244337)) (node (lf 1008911880453062808) (lf 106115489988768) (lf 128108608413863) (lf 3309929))) (node (node (node (lf 110512261111943) (lf 1572928) (lf 110512261111943) (lf 110512261111943)) (lf 26941189349415) (lf 6510206993) (lf 1990771)) (node (node (lf 5570256915) (lf 133055537627226) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 48934106505241) (lf 139104597278908)) (node (lf 981886983818403978) (lf 103366643761306) (lf 139103053766813) (lf 3408193)) (node (lf 96218610196615) (lf 118210990497927) (lf 13282196222757367775272) (lf 3277173))) (node (node (node (lf 10403029131) (lf 105565330604086) (lf 10403029131) (lf 10403029131)) (lf 35737416622125) (lf 133605092925651) (lf 133605831098546)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 16443220149) (lf 136904298930389) (lf 3195139)) (node (lf 121508719730829) (lf 68723570810909) (lf 1794263) (lf 3457359)) (node (lf 7046832169) (lf 13490512009) (lf 1925227) (lf 3506559))) (node (node (node (lf 918828891648401546) (lf 131953878499386) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849705) (lf 14832804051) (lf 139104664576181)) (node (lf 118209782145171) (lf 16711688375) (lf 1558295504352788506) (lf 3490077)) (node (lf 53330676293657) (lf 139100905971869) (lf 194620672491619) (lf 3539291)) (node (lf 58827831861259) (lf 129206509461643) (lf 1941613) (lf 133050571571216)))) (node (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 5302214727) (lf 1135039063399170220)) (node (node (lf 2214731791) (lf 136353267253326) (lf 2214731791) (lf 2214731791)) (lf 32439284424723) (lf 14430134471) (lf 68727329366077)) (node (lf 50031738724379) (lf 32439015923739) (lf 68725987057749) (lf 3424567)) (node (lf 1417385) (lf 1745101) (lf 1044962122311188646) (lf 3457387))) (node (node (node (lf 110512261243017) (lf 1835104) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417102) (lf 7584096329) (lf 1666395641519816786)) (node (node (lf 14161191059) (lf 128657893703776) (lf 14161191059) (lf 14161191059)) (lf 1089973376486105234) (lf 66526426865689) (lf 8658067577)) (node (lf 51129505521691) (lf 35738222026805) (lf 123709890863261) (lf 3522881)) (node (lf 127004935774343) (lf 127008023044231) (lf 132506789404841) (lf 3424633))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 62126769446959) (lf 133605361377491) (lf 66528306159669)) (node (node (lf 954862087519248530) (lf 136355683172466) (lf 954862087519248530) (lf 954862087519248530)) (lf 170427993702422) (lf 123709622395033) (lf 3350935)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 1843297) (lf 3342675)) (node (lf 15637749927) (lf 1044953874296258696) (lf 1630362445917470762) (lf 1179664))) (node (node (node (lf 43433863536651) (lf 117660629778496) (lf 43433863536651) (lf 43433863536651)) (lf 106114751766673) (lf 16443449557) (lf 1135043461982863540)) (node (lf 963870386017198214) (lf 12953493657) (lf 121510733439179) (lf 3178789)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 15705358563) (lf 3375457)) (node (lf 129204361732267) (lf 1053962173263995018) (lf 68727060930605) (lf 1245208))))) (node (node (node (node (node (lf 1204363) (lf 117657945423896) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 893005) (lf 139104127639757)) (node (node (lf 96216999387271) (lf 131954281152576) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 1761367) (lf 13872528070710125199448)) (node (lf 10805780631) (lf 16711688345) (lf 14698504347) (lf 3162411)) (node (lf 123708011454621) (lf 1441222253865304096) (lf 57731273252903) (lf 3162467))) (node (node (node (lf 13356032135) (lf 131951865233436) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 13893165199) (lf 132507057856689)) (node (node (lf 792713258540826760) (lf 131955757547606) (lf 792713258540826760) (lf 792713258540826760)) (lf 133602945179827) (lf 53332287348821) (lf 14020102025498287898684)) (node (lf 120407060603027) (lf 103916399648939) (lf 123709890978005) (lf 3391803)) (node (lf 30239724216359) (lf 56630687948871) (lf 66528037642343) (lf 3457393))) (node (node (node (lf 1812062219) (lf 2031736) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 50033618231379) (lf 134706483716275)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 136903762043093) (lf 8658034785)) (node (lf 121506572230805) (lf 68723570860077) (lf 8265136760400524181660) (lf 3293509)) (node (lf 819750800968704134) (lf 1035945575865442438) (lf 136905372803241) (lf 3391869))) (node (node (node (lf 15944059559947) (lf 105565599039546) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446929) (lf 1089990970954113170) (lf 13724918087124272185396)) (node (lf 47832446984211) (lf 100617327796375) (lf 9150562459341049888920) (lf 3383707)) (node (lf 35736342732825) (lf 139100906021037) (lf 15101305049) (lf 3490135)) (node (lf 1908905) (lf 50033081278475) (lf 130307900137643) (lf 113259361976336)))) (node (node (node (node (lf 2617368583) (lf 128653061865496) (lf 2617368583) (lf 2617368583)) (lf 1053937981860438154) (lf 15906480331) (lf 139104396091565)) (node (node (lf 113811198697607) (lf 117661569302606) (lf 113811198697607) (lf 113811198697607)) (lf 8855301943827497320592) (lf 1540279456911474710) (lf 136905641238745)) (node (lf 14563877013) (lf 1116998272919437464) (lf 53332555817037) (lf 3457327)) (node (lf 123708011454609) (lf 12953559201) (lf 1612345298024710182) (lf 3457383))) (node (node (node (lf 110510650499207) (lf 1425454) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 6510207049) (lf 16175169712)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 66526963769431) (lf 139104127525053)) (node (lf 120409073868939) (lf 846779546229620890) (lf 121510733455517) (lf 3522875)) (node (lf 56628540137479) (lf 127007486189767) (lf 66528037642313) (lf 3424627))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 96768768655502) (lf 63228026183699) (lf 134156727894194)) (node (node (lf 29139004497941) (lf 131957099724906) (lf 29139004497941) (lf 29139004497941)) (lf 1482901) (lf 136903762043081) (lf 8657838145)) (node (lf 121508719763613) (lf 35738221912093) (lf 1843419) (lf 3162443)) (node (lf 1384489) (lf 729161) (lf 1080992019110232232) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 7852466261) (lf 136905641320661)) (node (lf 100615582834823) (lf 16711606453) (lf 1558296054712647754) (lf 3244315)) (node (lf 53330676293661) (lf 106115557073053) (lf 123709823844512) (lf 3440987)) (node (lf 58827831877675) (lf 129206509478091) (lf 129758144315562) (lf 126453501706256)))) (node (node (node (node (lf 10134560903) (lf 1277980) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 15906480269) (lf 1135039063399415980)) (node (node (lf 927837190347636870) (lf 128656685744206) (lf 927837190347636870) (lf 927837190347636870)) (lf 32439284441139) (lf 119311441748119) (lf 136905574121688)) (node (lf 7969714099905612644488) (lf 1531963) (lf 68725718605901) (lf 3309875)) (node (lf 1008911880453062800) (lf 178126521466952) (lf 127008828350631) (lf 3342697))) (node (node (node (lf 92919001391241) (lf 1687630) (lf 92919001391241) (lf 92919001391241)) (lf 26941189316623) (lf 7583948817) (lf 64329148555315)) (node (node (lf 5570453523) (lf 136354072559706) (lf 5570453523) (lf 5570453523)) (lf 837769598330101906) (lf 66526426882073) (lf 139104060407996)) (node (lf 981886983751221386) (lf 846779546229620890) (lf 139103322218709) (lf 3440961)) (node (lf 127005338443943) (lf 127007083520135) (lf 13282196226605859799080) (lf 3309941))) (node (node (node (lf 11476770955) (lf 113261912113206) (lf 11476770955) (lf 11476770955)) (lf 35737416622121) (lf 118211795902611) (lf 2007157)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 123709622493337) (lf 3227907)) (node (lf 6936696433977169445004) (lf 68723570745373) (lf 1794255) (lf 3490127)) (node (lf 11879653543) (lf 15638143177) (lf 59930565173323) (lf 3539327))) (node (node (node (lf 918828892453707914) (lf 136351925076026) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783057) (lf 16443416787) (lf 134706483601589)) (node (lf 118209782145159) (lf 12282306713) (lf 14832853203) (lf 3178785)) (node (lf 53330676293649) (lf 139100905906333) (lf 194621209362531) (lf 3178845)) (node (lf 10994520702001000833034) (lf 129207314768011) (lf 68727060930667) (lf 136349106503696)))) (node (node (node (node (lf 11208351879) (lf 113260167282716) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 5302214671) (lf 1974385)) (node (node (lf 3288473615) (lf 138552290541646) (lf 3288473615) (lf 3288473615)) (lf 63225878470707) (lf 14430134423) (lf 68727329235005)) (node (lf 50031738707987) (lf 1414163272303001642) (lf 68725987057741) (lf 3473719)) (node (lf 1482921) (lf 14228750536) (lf 1044962122311188646) (lf 3309933))) (node (node (node (lf 756688309946753158) (lf 1884262) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360113478899384334) (lf 6510157841) (lf 1666395641519816754)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 66526963769417) (lf 8658067569)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 139103322218653) (lf 3547567)) (node (lf 100617059360903) (lf 1035945575865450695) (lf 136904835915977) (lf 3449251))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 133605092909203) (lf 68727329415253)) (node (node (lf 1237015) (lf 138554706460786) (lf 1237015) (lf 1237015)) (lf 170427993604118) (lf 136904298930329) (lf 3449251)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 53332555800609) (lf 3359063)) (node (lf 1450153) (lf 1663051) (lf 1630362445917274154) (lf 95667175669776))) (node (node (node (lf 43433863536647) (lf 119859653066816) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607917) (lf 16443482325) (lf 1117027414004367540)) (node (lf 963870385950048390) (lf 16711688373) (lf 121510733439131) (lf 3195173)) (node (lf 106113677893785) (lf 9298023808193998979228) (lf 16242229475) (lf 3440993)) (node (lf 102815948431499) (lf 1053962173398212746) (lf 13429734148749316948012) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e12f82671095 0x212c3ef825d0fc9 0x2304219889c8fbf 0x22ec2d388c09097) (w 0x23963e6873291c7 0x236445f84c31021 0x1cf6372873c91cf 0x1efc3de48e98716)) (q (w 0x1e92476c73711d7 0x16623d2c7bd0f7e 0x13441cf48ef8af6 0x23ce3e6870a91e3) (w 0x1ef447ac7bf0efd 0x23de2d386868f7b 0x1b9e37387cb0d75 0x1f2a47cc7cd0f75))) (q (q (w 0x1aec3be88fb8f9a 0x1c963e6872491fb 0x23fe42184410fb9 0x66c3a3877b0e01) (w 0x1b843c74901872e 0xba2482c58f1207 0xacc004490783b2 0x23ee47d87ba9213)) (q (w 0x243647b890b8d76 0x1c2a487c7bb0d11 0x23e438c470b91ca 0x24460ee85d291f3) (w 0x942489c419073d 0x6b411d4915840e 0x4640f58334922f 0x23cc3d14919847a)))) (q (q (q (w 0x247615883309237 0x209a48fc25d0715 0x1aea490c8b30a26 0xd0441349238faa) (w 0x20bc1038832924b 0x24a622087e4924f 0x20cc495c1f10479 0xad4004492d905e)) (q (w 0xf4c2ca85d0925f 0x24ce1a183849263 0x189249ac2d10d05 0x18aa12cc2590b62) (w 0x17c2f7493784de 0xb1415b4939849a 0x87c11186b29277 0x24fe3008628927b))) (q (q (w 0x1de44a0c7b90e85 0x1942291c523072e 0xbf40d147798cda 0x25162e286969287) (w 0x251e41a83731091 0x1cec3c0c7830f01 0x1d563d487549293 0x252e41e86cf1069)) (q (w 0x1c723abc7830ead 0x1f2439a46df8dbe 0x4a4004471d8f8e 0x1f343b5494d824a) (w 0x253e371872c8ed7 0x1dca393c7c90e4d 0x1b0c461494f929e 0x254e3b587c492a3))))) (q (q (q (q (w 0xe7a3e8c7d10d75 0xe524aac53b0a6e 0x255e1b886b70452 0x23c24acc3031285) (w 0xa7c41848f18992 0x25760e0824a92b7 0x4ca4afc6e10e1d 0x1c62099c135000e)) (q (w 0x1b8c39041358f9a 0x1c663df87628dc7 0x1eec3afc7cd0ebd 0x258e05f80fe92c3) (w 0x1aec38787a90fa5 0x1c424b2c23f0e1f 0x9ac1ca47118dca 0xba24b4c37112cf))) (q (q (w 0x14c41cf496b8382 0x25b625788468a63 0x1f243e3496f907a 0x25ce13881a292e3) (w 0x68a4bac35b12b1 0x1d041cb497784d6 0x25ee18181a292f3 0x1c0a4bec3710729)) (q (w 0x94236ec19b0dba 0x9c44bb470380b6 0x25fe1af833292ef 0x260619980610661) (w 0x92a4c1c9490711 0x81c2f74985840e 0x2626393871a930f 0x1d424c5c57b0bd9)))) (q (q (q (w 0x1f243b647518f9a 0x222a4c7c761131b 0x211a4c8c6c30d7a 0x19b434b49938d92) (w 0x1b14366888a932b 0x1b2c2dc8842932f 0x23024ccc83d107e 0x211a4cdc6c10d7a)) (q (w 0x23024cec83d0d8e 0x18ba4cfc6c50d96 0x112c41d49a18c1a 0x222a4d2c8451347) (w 0x23024d3c8810d8e 0x269e4d386cf0d92 0x26a60db85bd0b41 0x25f60d1897712f9))) (q (q (w 0xe524d5c9030ec9 0x26be1b889ad84fe 0x16823a9c7bf0ea5 0x70412849b18382) (w 0x232422588ae9367 0xd0c1a0882c936b 0xe2447287ca936f 0x26e61a987cb8d76)) (q (w 0xcd24ddc5a70b19 0x372381c2050e06 0x51e05c8481028e 0x21144dec5731081) (w 0x270616480dc937f 0x18c24e1c2050499 0x1f524e2c1d703ba 0x1b1c46c47d58f06)))))) (q (q (q (q (q (w 0xcc24cfc99f117e 0x18c24e3c359054a 0x1b843d349c987ae 0x18c2f785809397) (w 0x230c28d88ac939b 0x16ec1ee49cf9046 0x87c11685ee93a3 0x1f363e6879893a7)) (q (w 0x1a344eac5a50c61 0xc8a4ecc7bb13af 0xc3a4edc34903e2 0xc42187c313033e) (w 0xe2a189c19d0342 0x246c31249dd84b6 0x1ebe3df87ae9237 0x17405149df8e52))) (q (q (w 0x17d431749e180ae 0x27960f3863093c7 0xc323ccc8e50f31 0x1f12472c19d0342) (w 0x18bc42149e78f9a 0x1c6a4f5c5f513d3 0x27b63d6871b8f92 0x1a324f7c2950661)) (q (w 0x1c943dd49f18f76 0xb14166833293e7 0x27de10e81a293eb 0x1b424fcc733070d) (w 0x437e89fb8f82 0x130c34549fd8336 0x280632c884693ff 0xb723d6c7c90f59)))) (q (q (q (w 0x94c31749ed93da 0x280650088489407 0x1c2e11e870b0711 0x1b4636986d10001) (w 0x1a32369c6590c81 0x84247cc2df11f2 0x1f243864a05843a 0x21dc0f888508e1b)) (q (w 0x1b96372872e90a3 0x1a92397c5f50d4d 0x6b42c74a078cb2 0x282e39287c49413) (w 0x17ca506c6e10e3d 0x17ca507c06100c6 0x1f9a508c05d00be 0x110444c4a138882))) (q (q (w 0x27c62d389f0942b 0x1ce250bc5a70d19 0xe2c370c7a70dc2 0x195c19d86b48e73) (w 0x26264c482da8f4f 0x210a50cc6010d61 0xa7c3214a1b8882 0x14b62968530943b)) (q (w 0x14c64498a131131 0x142c509c6570d69 0x28863d4879c943f 0xb543584a238e56) (w 0x8941264a258d6e 0x75c1264a27843e 0x1e3e506878e9453 0x1adc35882d50cfd))))) (q (q (q (q (w 0x28ae1b686b4941b 0x177a516c29f0641 0x288c1914a2f83e2 0x1f243cd4a238bbe) (w 0x28ce32b86b29463 0x1e6a51ac6e5063d 0x6b416d470d8e1a 0x28de12986308f37)) (q (w 0x1d6a51cc47f0d6d 0x16223adc7410f82 0x1f043a74a3b8b4a 0x28f632c889e8e9f) (w 0x210a51fc35f0d69 0x12dc50b4a418c62 0x213c12d87f2942f 0x290e119825d109f))) (q (q (w 0x1a9a427c7df109d 0x1efc3c64a458bee 0x246e48d823e8f7f 0x2072294c529073d) (w 0x11ec1cf481d8692 0x221c21b87e4948f 0x18bc0f185d09493 0x136c1cf4a4b8c52)) (q (w 0x1c6e38d876c949b 0xc523b6c5f51405 0x11d41cf4a03833a 0x1a5c1688680949f) (w 0x149e29385288d03 0x1964294c4b70d15 0xa440ce828e94a3 0x16343c782de851f)))) (q (q (q (w 0x1e3e32b86968523 0x173a529c2c50615 0x177a2e7c69703ce 0x7640e54a559442) (w 0xe5252cc2e914af 0x27ec3a04a5b859a 0x27f24fdc3970002 0x1a0a52ec297053a)) (q (w 0x153252fc6ad05aa 0xc42530c35f06ba 0x193a531c39503be 0x10dc4594a658ae2) (w 0xac41744a678fd6 0x29ae158833894d3 0x1ac2536c35b0669 0xec1cf4a6f88fa))) (q (q (w 0x1b04367888c94e3 0x29d61e883c094e7 0x152a4c1c9830ac9 0x19322a4c549073a) (w 0x133c34b454b88fe 0x79c34b4a778b96 0x3d407b800894f3 0x29f6158865494f7)) (q (w 0x1b2445f84cd11b1 0x23ec3454a7f8d9e 0x2a0632c88fb8d76 0x1f3a541c8fd0ac9) (w 0x1aec2778a85931a 0x2a263608511150f 0xa7c278871b05b9 0xf9c4fd471b8896))))))) (q (q (q (q (q (q (w 0x15ec3264a8b87c2 0x2a3e11681a2951b 0x2a463618353070d 0x2a4e16586490cfd) (w 0x190a54ac4130c35 0x18aa18ec5e1063a 0x17dc2ed4a97850a 0x2a6e2dc86309533)) (q (w 0x110c1cb89410eb1 0x137426b839e8887 0x250612989d48eb3 0x293254ec38b0d1a) (w 0x8a454a4a4d89aa 0x1dc254fc6310c52 0x1784277879d0f52 0x7ec0d1479d87ca))) (q (q (w 0x70c0db87a98012 0x18ac308839e9543 0xb541984aa39392 0x540214aa58596) (w 0x13ca553c0ad0152 0x28a41284aa98a22 0x2aae158864e9453 0x2ab60d186090d05)) (q (w 0x1d9a557c2950ca1 0x195c55746e38dc6 0x2ac630281a2955f 0x1d8e3b188f50ac9) (w 0xf162ac83c50851 0x166a47ac5131505 0x2ad60dd8ab38b7a 0x2ade3a4842f072d)))) (q (q (q (w 0x1f2455cc7cf0d75 0x1f543b34abb8f8e 0x2af624887d58d76 0x14845414abf874e) (w 0x2b0e111820c9583 0x1a82562c3c30945 0x14445414ac79576 0x1f1c3e487ce9593)) (q (w 0x1d263a483968f8f 0x68c30e81bd1565 0x1f3e38e86a6837b 0x2ace1a18175070e) (w 0x1a9a3b3c7830ecd 0x24ba3e3c6bb0f8e 0x1c1064acb8416 0x2b3e37287d6959b))) (q (q (w 0x1c8a568c6bb064a 0xb743eb87238e7e 0x5d4541473f8d76 0x2b561a4832095a7) (w 0x1ad256bc28513c9 0x2b2c1064ad992aa 0x2b7626685ce95b7 0x1a323e9c7d30d75)) (q (w 0x1f043a0490b9216 0x16223a0c3970f0e 0x1f542464adf8b4e 0x2b8e0c6856e95c3) (w 0x166a572c3df0be5 0x2ba62e08ae783b2 0x2bae2e081bb0b35 0xf023a1c743072d))))) (q (q (q (q (w 0x1664576c59b004e 0x2bc61dd85a295df 0x24462cc89110b45 0x1a5a579c327056d) (w 0x19b43584af58b72 0x2be61d084a295ef 0x2bee33882a70ca1 0x19323a3c747072d)) (q (w 0xb2c3414afd8ae2 0x16da57fc64d0caa 0x16de2c4858f03a6 0x18ba580c5c70345) (w 0x1d6c1cb4b03843a 0x16242d286288eb7 0x1dce3c18772960b 0x17ba567cacf0d75))) (q (q (w 0x35c2424b039606 0x17ac03283f8960f 0x2b3c1904b098bda 0x1d4e3a9878c959f) (w 0x128a3c6c27f0345 0x13c2585c3a101be 0x2a142784b0d8232 0x2c3e08e8a858d76)) (q (w 0x832588c9550d61 0x18a2589c327043e 0x2ec4e04b158b72 0x213e1c0884e9383) (w 0x29fa52fc47f14bd 0x1b1447b4a7f8d9a 0x27461d789d091ef 0x27fa4ccc9991339)))) (q (q (q (w 0x1b1412c49ff8d8e 0x260e367898284b3 0x24dcc6c31371 0x1b6c00046d98db2) (w 0x1b5636a80008db7 0x66a000c6d70001 0x1bfc0cd46d78dfa 0x66e380819a8dfb)) (q (w 0x1aea1cbc745072d 0x1f2437946bb8fae 0x1bb63c186ec8de7 0x1e1a37ac7830de9) (w 0x1f043a546ff8f82 0x1c1e3e087068e03 0x1bf236ac7c30da9 0x1ee400046fd8f86))) (q (q (w 0x1d0e3dc87428003 0x1be21cbc7a1072d 0x1dec36c46f98ef6 0x1d163bd87468db3) (w 0x1b6a37dc7310df5 0x77449846db8e62 0x1d1e23b8a928e63 0x27323a5c6c31265)) (q (w 0x1b04564477b80c2 0x1e1e4d585888f07 0x1e8625984a90e89 0x118a3dcc1c5056d) (w 0x1f060648009077a 0x18c23e1c21f0345 0x186c114819d0ba2 0x47456a47c99496)))))) (q (q (q (q (q (w 0x24c6172893a8faf 0xf0a499c0190395 0x263455c49ab8042 0x2a1e1f28a86939b) (w 0x2c42549c4130c5d 0x3243274ac98c1a 0x16b44804ad588c6 0x18410745ab8b56)) (q (w 0x140618a58962f 0x2c6e03081309633 0x87c1074b1d8666 0x1cca58fc3390666) (w 0xa140d14b218dce 0x1c5e36c87169647 0x25863458961091d 0x292a592c27f1645))) (q (q (w 0x11d42a54b278c1a 0x193c23b86548a97 0x18c4114861a9653 0x8b430c4b2b8c52) (w 0xd4436e4b2d8d6a 0x1a9c4a984f2965f 0x2cc61a4851b023a 0x2bd2599c3a11221)) (q (w 0xe8c4fd4b358cde 0xdbc1ca4b378752 0x2bf62228afc9673 0x15ba3e7c7cf0711) (w 0x30c2314b3b830a 0x2cfe3418650967b 0x1a325a0cb210715 0x1694476c38b11da)))) (q (q (q (w 0x2d0e317862904a6 0xc0c5a2c2fd0f19 0x2d262228650968f 0x6ec18a4b4b852a) (w 0xa545324b4d94d2 0x27364e684f294cb 0x1f3a5a7c5b9153d 0x18a431885f504a6)) (q (w 0xd7c35b47cf8b72 0x2cd626a8b3496a3 0x1a925a9c44f1515 0x3944b04b559576) (w 0x2d5e5908a9092c3 0xbfc5acc3050345 0x2d76590838696b7 0x1a943eb863909e1))) (q (q (w 0x2d86302862e96bf 0x1ad25b1c5f50bd5 0x88c30e4b6586d2 0x123a5b4c5f316cf) (w 0x7c0044b6b81ca 0x2dbe1d18a8a96db 0x2dc62ff87450f3d 0x17ec4804b738436)) (q (w 0xd6c1ca45fd8bfa 0x2cb43584b7584fe 0x2d7a5bbc679165b 0x2c625afc51b023a) (w 0xb5435b4b198192 0x46414a833296f3 0x2df63d7876e96f7 0x5840ae80b901b5))))) (q (q (q (q (w 0x2c2420685ea96ff 0x2e0e11281a29703 0xe7a5c2c75b08a1 0x1adc5c3c5410a86) (w 0x18bc11286b69713 0x29be23d8a6e9717 0x75c3184b8d941a 0xe1a5c7c5bd0b36)) (q (w 0x12744884b9182ea 0x1a9410d85fe9727 0x16ec2cc45ff8d42 0x11142784b958766) (w 0x2e661448394972f 0xecc2cc4b9b86e6 0x2e7e1e98628973b 0x2bfa5d0c2890c61))) (q (q (w 0x342104ba38af6 0x17aa006c3a90922 0x11543264ba58af6 0x19d43274ba78ce6) (w 0x124405984529753 0x103c1fd4453891a 0x2eb60eb81a29757 0x68a5d7c1830729)) (q (w 0xfc42f54bb18506 0xdac0d14bb38c06 0x1e5e36e879686d7 0xe1c5dac9490ac9) (w 0x1d143cf85fe976f 0x168c1e9859a8bff 0x2ee60ce81c68f3f 0x2c225ddc35f0669)))) (q (q (q (w 0x2ef62bd8ba5081a 0xaea5dfc6470d65 0x2f0619c8335058e 0xcd25e1c3d7127d) (w 0x2f1e1058bc58252 0x2f2607880ed0011 0x1d2a5e5c0d30195 0xd0c3e54bcd84ca)) (q (w 0x2f462228afe979f 0x2f4e1fc800708c5 0xe125eac3a70919 0x199433185fd04ca) (w 0x18722fec6a70d4a 0x2f5e2f985eb0402 0xd6c5ecc2010669 0xe642dd8b2a97b7))) (q (q (w 0x2f7e3068a0c97bb 0x15fa5f0c65711f5 0x180449f8b090b76 0x2f961b381a297c7) (w 0x1e9e47d87a7070d 0x14be299852f073d 0x17ac2f9841316cd 0x166401381c68a67)) (q (w 0xb1415e4b678b36 0x180c3144be785d2 0x2fae30185ea97d3 0xe7a5f6c5c5073d) (w 0x16625f7c4cf098e 0x16fc5ce4bf18b7e 0x16641e88aee973b 0x138426c839e97e7)))))))) (q (q (q (q (q (q (q (w 0x2bd423f868089b3 0x171434044e18b72 0x274c35b4bf58736 0x181c1cf4bf78c12) (w 0x2fee1a1838697f3 0x2ff630483670d6d 0x19ec5ffc3630d69 0xcd406282ba9803)) (q (w 0x7da602c3311807 0x18f2383c6d70e0e 0x18c2603c7d10f5e 0xf7c5b14c0983be) (w 0x302e15782e896c7 0x1ada606cae90345 0x2ba2607c60906ee 0x77c3154c118ae2))) (q (q (w 0x19ec0d14c138b8e 0x2d4e2248b52982b 0x1f563ea844b17a9 0xcc260bc7af0fa1) (w 0x2d9a60cc2b10402 0xd0c3e74c1b95d2 0x307611686b48f9f 0x194260fc2b10665)) (q (w 0x1622610c6710556 0xa5416d4c239206 0x309e03780a2984b 0x2bdc35983690a8d) (w 0x183c3594c298cda 0x30b61668be49857 0x30be1cf860d15ed 0x29a56acad50c99)))) (q (q (q (w 0xd245af4c318452 0x30ce1f7839e96bf 0x240261ac35113f9 0x1bf43894c3783a2) (w 0x19e42e746fd84d2 0x21400447138736 0x1d3c1f54c398112 0xb0433543eb92f2)) (q (w 0x1aca160c63d0c86 0xa04317466b8c12 0x12c45b5474f8c0a 0x30ee17d8c1a96d7) (w 0x2a0a5bbcb77073d 0x13c1f54c3d8962 0x123400983ac987f 0x181c5064013891e))) (q (q (w 0x101c2ff43ad873e 0xfbc5f545ff8d42 0x1ef63de856497d7 0x31061b8836d0345) (w 0x1b72621c39b0a8d 0x162a130c26104ca 0xcc22d6c5ad0352 0x116c1cf4c4586be)) (q (w 0x1d143db8666988f 0x291e2068a468ccf 0x3126161846f0ccd 0x1154625c66f0c99) (w 0x1a9c62486a0989b 0x2f0c537839e9893 0x23a43c24bc38c02 0x18bc1168394989f))))) (q (q (q (q (w 0x16f454b4c5184fe 0x315615a833898a7 0x18ba62bc2ad0ca1 0x10345274c598c02) (w 0x30ee2dc8c3a949f 0x316e0e283bb0b41 0x31762cc83d71221 0x2f7a62fc7670f61)) (q (w 0x183c0d14bdf873a 0x318e1d78bf098c3 0x1862632c1d7038d 0x188c1c54c67873a) (w 0x1b9c47587330d1a 0x112c24746238fa2 0x31ae225848c98d3 0x27c2636c92f0665))) (q (q (w 0x253c19149f18dce 0xeb64aa83ac98df 0x1ad2638c6a915a9 0x19d435a4c738cf6) (w 0x31de372832298eb 0x31e61cf84130c51 0x1ac263dc0e50e35 0x31f630686290d1e)) (q (w 0x1aca63fc02301f1 0x78c2e94c818452 0x10e43a44c8387ae 0x321e08e84f0990b) (w 0x15f2644c57b1221 0x322e103824f0386 0x8f2646c43510ad 0x10dc3f04c8f83d6)))) (q (q (q (w 0x2184219885a9923 0xd4c29089829927 0x1f8664687e09307 0x1e0a646c2070671) (w 0x15ec2f94c958986 0x2c86590874a992f 0x218a64cc3490d4d 0x130c5db4c9b8986)) (q (w 0x32761a68386976f 0x327e12a82570dad 0x328629e8539073d 0x328e12a82570335) (w 0x329619a82c70671 0x3192653c12b0669 0x1932122c01f048a 0x93a632c47d08e6))) (q (q (w 0x81c19a4ca9810e 0x32b62bd8c649957 0x118a657c26f0499 0x7341284cb188e6) (w 0xb1c35a4cb39452 0x93c5028250996b 0x32de5f48a4c940b 0x2cf265cc1b70b35)) (q (w 0xaac1984b3d88e6 0x17b420783f89977 0xe6c2744cbd8be6 0x9f459c44e589ca) (w 0x2ce615a833289d3 0x32fe1b4812502b5 0x23b21b5c36f06d5 0x582476c25d0b4e)))))) (q (q (q (q (q (w 0x2a9a660c15d0172 0x330e05681e907b6 0x331611282290d6d 0x2da2663c1dd0399) (w 0x193a5b4cba50af6 0x2a62664c2ab0ce2 0x6dc1254ccb95fa 0xd6c1ac81a2999b)) (q (w 0xcd40628330999f 0x334e112862e99a3 0x1d266ac6c11505 0x335e0ac815b0456) (w 0x942648cc9110c1 0x5b440b4cd9834a 0x336e1a4881682db 0xd244ed8a0b1489))) (q (q (w 0x282e32a884493b7 0x286e3ee8a1b1079 0x18ba66ec2cb0575 0xb1c1bf4cdf84de) (w 0xb2c15b4ce1844a 0x1fb2671c6550c9a 0x8145e04ce5886e 0x168c0ee81c699cf)) (q (w 0x7c445e4ce98b32 0xd040b5838899d7 0x33ae675886e99db 0xc82677c3b319d1) (w 0x2b0c2f549899312 0x1c342ef4ac38be6 0x33c61eb85a08e1b 0x1ad435984130a8d)))) (q (q (q (w 0x33d614f864099e7 0xb6a67bc7110475 0xe3c1854cf9853e 0x168a67dca79059a) (w 0x33c267ec01f0042 0x184c35b4cff875e 0x7c42b985dc9a03 0x341651d86969a07)) (q (w 0x33608d80cd027d 0x2aaa08dc5730c7d 0x17143144d078cda 0xb1c57985f09a13) (w 0x181c35886b3081a 0xc9c27b86b495e7 0x2b5449d85030be6 0x19340648af317de))) (q (q (w 0x2bce632866d0c9e 0x68c30483670d65 0x2bcc53c893b058a 0x19b4327864d0192) (w 0x17b420785f295e7 0x342e24a8ad4881f 0x3436440843310f5 0x226445f84350fe5)) (q (w 0x20dc03d87dc9a1f 0x344e21988809a23 0x20d268ac4331079 0x1c3c1204d1784ba) (w 0x25960d689649a33 0x21fa68dc433110d 0x10cc41b4d1d8f06 0x3486366891e9a3f))))) (q (q (q (q (w 0x343e41e8d1f1a1d 0x221a691c3531045 0x8042f84d0d9a1a 0x138c18481a30c16) (w 0x17c6162839907e2 0x153c2f8850317ad 0x24ec6328af308ba 0x342c327864d0192)) (q (w 0x210a2f8cc650c9a 0x349641b8d0b9a2a 0x68c1cf81df1391 0x24ec2f98cc90402) (w 0x125456a8bb30a06 0x19340648c650be2 0x18142f645f18c9e 0x34a631288429a4f))) (q (q (w 0x20f44248a891075 0xcd403183f90aa6 0x17cc1ef844515e6 0xe7c22c85ed045a) (w 0xb140d18201081e 0x193c064893b14f2 0x2b52695c64d0be2 0x236a696c64d0a06)) (q (w 0x18c1fc4d2f8d9a 0x34b422e83350ab2 0x17b41168d2b0736 0x24ec100840f0be6) (w 0x17c453c82c50346 0x1176327864d0192 0x21ea2f8cd1f1085 0x34ae312843304ba)))) (q (q (q (w 0x20d4696c16f102d 0x34ce21988429a63 0x28d61a18a350d75 0x7de0fb86d90e11) (w 0x7c02d8cd10011 0x2db2384c24d0496 0x2db6126824b00b6 0x21a469ac4350fc5)) (q (w 0x1c2638483349a6f 0x34ee0d18d3983f2 0x19fa69ec437106d 0x1adc69fc6b308fe) (w 0x350e21b87dc9a83 0x22026a2c1f90345 0x9bc5b64d478882 0x6fc07782e89a93))) (q (q (w 0x193c59489349a97 0x353e111862e9a9b 0x1f923dec7bd0d15 0x87c1994d51886a) (w 0x15dc2ed4d538672 0xb8c1864d558bea 0xa26abc1d9058a 0x1e7c1e04d598776)) (q (w 0x357611683309ab7 0x168a6a3cd470fc9 0xe9c43e4d5f8af6 0x15ec2cd4d619106) (w 0x35966a8887a9ac7 0x92a6b3c2cd0661 0x2ff26b4c1df03b2 0x34fe1b386091a7e))))))) (q (q (q (q (q (q (w 0x30126b5c3a10b45 0x11d42314d6d86ce 0x28e651c867e9adf 0x21a260ecc1d0d61) (w 0x35c63f1886f086a 0x35ce12881fd1409 0x17b26bac60f19bd 0x35e60fe8d778c12)) (q (w 0x19f26b3c2c51acd 0x10d450a467d9472 0x1444289882c942b 0x35ee21988b29473) (w 0x35f641584c30ff5 0x35fe45b84c31011 0x206a6c0c2c505d1 0x18aa6c1c86f0a26))) (q (q (w 0x1e2c2bb4d858c02 0x10cc3f9478b8dba 0x36260df82e89b0f 0xcca6c5c6910c65) (w 0x10d43f84d8d8576 0x364621a87ea9b1f 0x27d46c64d939122 0x208429088b89b1b)) (q (w 0x10d44484d959472 0x28f651e889a9b2f 0x19026ccc6591169 0x19b43594d9b8f5e) (w 0x1d8e3b18c689b3b 0x81c6cfc4130c31 0x2aa6d0c6b50d66 0x7641274da3806e)))) (q (q (q (w 0x369e1038cbc9b4b 0x2d226d4c2070be5 0x339445f4b498cae 0x10d43f44ce59126) (w 0x28546c387e69b57 0xe641cd854c942b 0x273e6ca89ce9b0f 0x20fa6d6c2071ad1)) (q (w 0x31c3284daf8b36 0x17dc4204db19672 0x1acc6cf86b49b67 0xe526dac2d11b3f) (w 0x13fc6b74db786be 0x153c2a884629b73 0x36f629088169b77 0x33f46dfc1c3049d))) (q (q (w 0x370e0da8ca89b83 0x7e410280090346 0x371e04180089b8b 0x37141268dc9810e) (w 0x372e2a7883a9b8b 0x21c1244dcd8a36 0x74011824e8493 0x374611181a29b9f)) (q (w 0x9d46e9c26f0345 0x8b41148d389bab 0x37660fe8d269baf 0x376e11182290495) (w 0x3776127805d0421 0x77c0ec819d1ad2 0x37862d386249bbf 0xa1c0d14de384ba))))) (q (q (q (q (w 0xe408b4de58502 0x329e1b48ca69bcf 0x18a4318860f1759 0x18045bc8a18975b) (w 0x37a62dc862a96f3 0x37ae33d83630d65 0x176c10c8403186d 0x28841c583870b16)) (q (w 0x1f4c260873d1206 0x5bc3678a830d76 0xbfc18088350ffa 0x210415f8cc9137e) (w 0x20fc2be86970b4a 0x151c234847b15ea 0x4e42ae850b09da 0x30dc4aa883c986f))) (q (q (w 0x14b45c3883b102e 0x104c33d86310b8a 0x37ac30085f51802 0x2b4e3678ad2986f) (w 0x1b3c0ba8c4f0ac9 0x136417f87fd106a 0x142c33d8697094a 0x255426d8696989f)) (q (w 0x94c3138c4f107a 0x30046f58413186e 0x171c6044c378cf6 0x37ae21a87dc989f) (w 0x171c3184ded906e 0x37c613a86309bdf 0x68a6f9cc7d1499 0x30de61b8df5989e)))) (q (q (q (w 0x2e126fbc67b0d2d 0x102406883cf0962 0x50409f8565053e 0x1e041908c87019a) (w 0x1cec392876b0de6 0x4741c387330e6a 0x2e1c41d88170682 0x5d435a850b0a5a)) (q (w 0x20c456c883d0d9e 0xc0417788350ffa 0x171433d82cd05fe 0x102630086b2819b) (w 0x313c0d180cd1bed 0x2932066cc371066 0x5bc541452d9592 0x1b3c5ae46f38d9e))) (q (q (w 0x205c41a81671593 0x1ad419d837506da 0x1ac430684d90ffa 0x1a3c2e2852d107a) (w 0xdb4379883495b3 0x205c1cf860d0d66 0x2b642858b8708f6 0x1a3c0d1852d107a)) (q (w 0x33425285c70b8a 0x2934569883c8a5b 0x20d428584a50c1a 0x1acc18087fd05fe) (w 0x3346fa867b059a 0x1b3c0ba8b5c8de7 0x1ff441e8305106a 0xcec30684d9149a)))))) (q (q (q (q (q (w 0x177256cc6b50d62 0x1b3c0f88ab91462 0x20f44178835137e 0x17d46ea8285107e) (w 0x18c45d6859b149a 0x19b42c08c7d0c52 0x20cc49f884115b2 0x14b40668c370346)) (q (w 0xb3435a40cd8de6 0x33456cc67b0a5b 0x36c409840cd8de6 0x1bce198833300c2) (w 0x20fa5d6c3e51075 0xf942794c37937e 0x1d4e3a9858898fb 0x32c26fac3750d69))) (q (q (w 0xf5c2e94df797de 0x37ee34a81e71bf3 0x23ba6fec1f10bb9 0x2b0a6ffc3d707a2) (w 0x6ec0db82b7000e 0x19c456581a31c03 0x380e2bd864d0caa 0x32c606485571961)) (q (w 0x1294701844515c1 0x182c41c857b081e 0x2e9430388490d7e 0x210c656839f07de) (w 0x1934658864e95c3 0x1a3c570859a9963 0x32b41cf8beb1962 0xeec1dc83a10af6)))) (q (q (q (w 0x19c46064ae1875e 0x155c56a4cb18af6 0x68a702c57b073a 0x2da457982a715d6) (w 0x32400483f51c0a 0x2b84658864f15ea 0x2b861dd83b90af6 0x2e9400483ef188d)) (q (w 0xeec57082230406 0x116c0044ae1875e 0x17cc20783f5073e 0xebc1dd857b15c2) (w 0x311e2e0859a95c3 0x2e943058e030346 0x19c41cf840f07de 0x15ec570864d0cde))) (q (q (w 0x30fa570c3af0776 0x13bc27884a90966 0x1f143af876b091a 0x57c40b851b0d42) (w 0x20e423080c71076 0x155c2314c3f888a 0x1a0c16a8c3e9963 0x118405e8ad50cae)) (q (w 0x181c4248aff1962 0x1b142fa8413082e 0x2fac1f78843174a 0x15ec2ea839d0802) (w 0x5625f5c8470836 0x1f5c2b2881702c6 0x1da43af86e50efa 0x20f428884af091a))))) (q (q (q (q (w 0x30fe42486bd0aa6 0x32c640b833b02bd 0x2b44393811d063e 0x180442186c51572) (w 0x18402b8833187e 0x2e942f981eb1596 0x116c41d800907ea 0x20e4222845908f2)) (q (w 0x15ec59482950a96 0x16f4700859a987f 0x2da41118acb0346 0x38062bd8ba50be6) (w 0x16943eb89f30d0d 0x8840af8b67102e 0xa541068b13033a 0x18b23ebc8330d7a))) (q (q (w 0x37646ea81a30b7a 0x68a316c5e70fae 0x12bc3168d27171e 0x18b61fa8553107a) (w 0x8bc116815f102d 0x21242fa861d1662 0x7f42e98b668faf 0x78c12749f3833a)) (q (w 0x8340db8b8f8b36 0x1f5c4c589f30346 0xacc06288330c5a 0x108c1fa8009125e) (w 0x212435e8e0107be 0x19dc24186731076 0x30fc32685570cae 0x2fac1cf854b1652)))) (q (q (q (w 0xebc41c8ae1108e 0xe842bd83b90776 0x6dc0f3859a8773 0x1942bd81a3041a) (w 0x1adc1ce8afe8847 0xf042aa8bbd07f2 0x87c0fe8b6707a6 0xab41598423033a)) (q (w 0xee42bd80050192 0x18ba211c0650bce 0x18b62de86b71706 0x18b44f9c1e70ba5) (w 0x1f0457f8ad50cea 0x179c5de83f9073a 0x241db83bd15de 0x15ec1dc80650846))) (q (q (w 0x2b860af8cda8c5b 0x2b443938119063e 0x68c110821f1572 0x19cc42486bd03ce) (w 0x116432686770906 0x18b41f8839f0a96 0x241de83b715de 0xee42bd88330846)) (q (w 0xa5403281eb108e 0x18b62a78d148847 0x2bfa5c1c3b9106e 0xfe41ce87c10d6e) (w 0x16f44218b83177a 0xef41db81a315de 0xaac193892f0402 0x179c1dc857b0846))))))))) (q (q (q (q (q (q (q (q (w 0x14231442380ca 0x117c00447c18782 0xfc43e04b83877a 0x11840044beb873e) (w 0x2fac1cc83b71612 0x108c32a8b291706 0xee42bd85e700ca 0x11841fb80088847)) (q (w 0xcd415b4bd397a6 0xfe261fc00700c6 0x68c0dd8c3f0c5a 0x180430486ab1086) (w 0x193432a8aff0596 0xecc1db879f17a6 0x17b41dc88370736 0x18b62bd8423081e))) (q (q (w 0x30fe00285550781 0x2bbc0ce8d270ba5 0x30fc00483bd037a 0x116432686770ce6) (w 0xe7c2f683b907ee 0x15ec211840f0c5a 0x1a8c28d8cb0987f 0x1af437387c50d42)) (q (w 0x193442486570906 0x18c1e08455174e 0x20ec1fc800300b2 0x18b41cf854b187e) (w 0x108c2f6840f0bea 0x108e42383b90af6 0x2e9c32686771c01 0x15ec1ce8b2908aa)))) (q (q (q (w 0x181c24e8afe8c5b 0xc1e0862d073e 0x15ec2118ba50772 0x18b45fc8afe987f) (w 0x2e942bd83bd1706 0x181c57f462d8846 0x32c62bd839f0f82 0x189c155824f0419)) (q (w 0x2e941118b69037a 0x2ca41ce8cfd0be6 0x18044f94cdb8af6 0xf042ca8cb119b6) (w 0x15ec61f862d15de 0x18b62118ba50772 0x193433b86730379 0x350a61fc39d08b2))) (q (q (w 0x210c2e981e3014e 0x30fc1cf8bb3082e 0x2bbc1e08cfd0036 0x2e9411183b9106e) (w 0x18b42bd84230be6 0x29a316c62d0aaa 0x90411d8d1104a6 0x1f7421b8a40987f)) (q (w 0x1af43e94cb1814e 0xa9c32786751092 0x32c40eb81a316ce 0x15c4178c3f12be) (w 0x211c41b8a110412 0x17cc0f58ba50446 0xee41ea83d30846 0x15ec316879f034a))))) (q (q (q (q (w 0x3143548508987f 0x1184326865515fe 0x258625b896099b7 0x88c33a81d90345) (w 0x24d42bd85f3174a 0x30fc0048cdb15aa 0xe6c1d983b70f3e 0x15ec2118ba50c5a)) (q (w 0x17cc1118c0c8847 0xe641db8bd3174a 0x19c433783b90af6 0x17046e8462d8846) (w 0x2fac577840f174a 0x15ec5c1862d073e 0x108c338866f0772 0x9c0db8ada8c5b))) (q (q (w 0x15ec0d185c10b36 0x9c4844adb8846 0x1a4461fc59b16ce 0x103c56d819d03fa) (w 0x108c338866f073e 0x2b8256dc57b0caa 0x1f1435086a30a16 0x1b9c2fa822f045a)) (q (w 0x7f442185ed0d7e 0x15ec0ce8c3f1bb2 0x31405d8833181a 0x16fc1db8009125e) (w 0x19c4316865515b6 0x2124211857b0cae 0x193c153845c8c5b 0xfe2570c57b15b7)))) (q (q (q (w 0x2b0c5f58503073a 0x2fae2bd864d1ae6 0x68c5f582b108b9 0x9c57785c115c2) (w 0x32400483b719fa 0x18b4326864f1706 0xede21183b90af6 0x68c304893d1315)) (q (w 0x2bcc32782a715d6 0xf02316c57b0cda 0x37dc34b849d0b7e 0x103c00380030c9a) (w 0xedc10185f307ee 0xee42bd84230c5a 0x2e0e171879e95c3 0x2b843378beb873e))) (q (q (w 0x2bac0d18203081e 0x108c31683b7054e 0x375c0d14ae18af6 0xe7c2df8ae91836) (w 0xadc56585ed081e 0xc2bd866f0ce2 0x108c31683b7000e 0x15ec570845d15c2)) (q (w 0x76c6584ae18846 0x88c02b81a303ae 0xecc5e94aeb906e 0xee42f9840f073e) (w 0x108c31683b70006 0x15ec5708b290caa 0x28441dc8aea97a7 0x17042cd8065174a)))))) (q (q (q (q (q (w 0xedc5e982030346 0x2b8432786710c5a 0xe7a1dbc57b0846 0x2da21dcc6030b76) (w 0x19d41dc85d30732 0x193c59486710847 0x2e9467481a3054e 0xc03282090406)) (q (w 0x23bc2bd85a303ba 0x70c0044203876e 0x1934327820d0192 0x832316c6711992) (w 0x32415580090386 0x108a570c64d0c9e 0x68c3168ae10cee 0x168c0ee82230bce))) (q (q (w 0x80c1db88ef0af6 0x6841688ae08847 0x80c1db857b0b46 0x11dc34886828c5b) (w 0x11de1db88ef0c5a 0x3243dcc7b90011 0x2b8423b864e95c3 0x68c34c82010406)) (q (w 0x15ec2d181dd0c5a 0x33a223bc3b711de 0x168c3dc80050566 0x13bc28586b68f73) (w 0x210c36289230ee6 0x87c2118ba507be 0x21243368847088a 0x118441d864f08ee)))) (q (q (q (w 0x80c0fe87b90caa 0x77431681a30402 0xedc477857b0b46 0x20dc2a9883c95c3) (w 0x29c3ee84370882 0x2b841ed800919fa 0x19b431788430ba6 0x193c32a84771092)) (q (w 0x8840fe82010f72 0x108c31681a3043a 0x15ec2d181dd0406 0x193a101c3b711de) (w 0x68c33a8423858a 0x23bc2d181dd0c12 0x15ec10185ed076e 0x7046eb82b688ef))) (q (q (w 0x97c48d462d8342 0xfd405387dd1a22 0x23bc2d287b91422 0x17cc1db85a3034a) (w 0x15ec10185ed0bea 0x1c8c16d491b905e 0x1f7412f86250f56 0x20c46748cfd014e)) (q (w 0x18b4417891b0562 0xf6c341864f052a 0x6942d285d30736 0xedc47785a303ba) (w 0x212442186bf0bea 0x187411782290342 0x80c2f68477081e 0x19bc22e47ab8af6))))) (q (q (q (q (w 0xedc47785bf073e 0x246e2bd8203081e 0x20cc3dc80630fad 0x11e441d891b0562) (w 0x2ca4326862d08b2 0x16fc1cf866f0a96 0x187435f81a10f56 0xedc2d188ef1086)) (q (w 0x17cc1ef840f0bda 0x11dc424857b0406 0x68c1628b2888ef 0x77423b8d270772) (w 0x17b41db88ef0b46 0x2ca223bc57b0406 0x349c1dc81a3055a 0xedc47785a303ba))) (q (q (w 0x11dc2bd82030bda 0xe6c3378c888c5b 0x1ee62df839e8f57 0x68c30487ab15fe) (w 0x77406482ad0c9a 0x17b41db88ef0b46 0x11dc2bd8203081e 0x19d430e44778c5a)) (q (w 0xe7c2df8aad0342 0x18b423b864f1652 0x77410185ed081e 0x15ec1db88ef0b46) (w 0x230c36388e08407 0x254444043b79336 0x1b3c5a0447794e6 0x24143e9462d82ea)))) (q (q (q (w 0x4744e647ab8ae6 0x1ff425b88468faf 0x12bc25b880a920b 0x204c25888c09237) (w 0x130c403491b9236 0x130c3fe49519146 0x273622286549337 0x246e48d89511151)) (q (w 0x210a4a8cd3d1085 0x3d40044a73886e 0x2b862198810955b 0x321a02ec05d0495) (w 0x20da575c4450ee6 0x82449c4bd3886a 0x17602e824e9273 0x1adc02a841700e9))) (q (q (w 0x2112606c15b02c2 0x7741274c1b8406 0x6dc0d14c3f83c6 0x20f266dc57d1963) (w 0x2ec268ac7dd02ee 0xe742714bb184fa 0x125c59e4d3d8732 0x2cf668a8834892f)) (q (w 0x2912503c6bd140d 0x3dc6c44a458d7e 0x37de35e8c9c9b13 0x378a69fc1a11a7d) (w 0x1b3c5c84de38d8a 0x2ace3608ab29723 0x260a4edc6bf13b5 0x1b14486498382de))))))) (q (q (q (q (q (q (w 0x2a0635e8a80921b 0x32725dbc6c7176d 0x1b2c6954c9d8d86 0x2d0e3648b429a57) (w 0x25254ec6c91539 0x3f2049c0930006 0x36c204ac0fb000a 0x1c67340fb856a)) (q (w 0x2f8e1cc8be281fb 0x2f3a5dbc175176d 0x1b0c51a4bcf8d86 0x23b636688ec946b) (w 0x1f2a3e7c6cf0f9d 0x88c30c4ce78682 0x2ca4341864e9b63 0x380e0df8be69c03))) (q (q (w 0x2bb2702c27b0c61 0x162a576c8ef0af6 0x16546634e078ae6 0x2a3c3174e09804e) (w 0x383621a87f89c17 0x10d440f4e0f913e 0x88c1084e118fb6 0x68a709c24b00ba)) (q (w 0x385e1788e1585d6 0x163230dc3990c35 0x353c1264e19874e 0x227c1d388cc9a9f) (w 0x3876709862e9c37 0x291230dc61b0ba1 0xacc3d44e1f92e2 0x63c6a147a9854e)))) (q (q (q (w 0x1845b64e21907a 0x166c3cf85d29c47 0x25464a887dc9c4b 0x2272713c4370fed) (w 0x63c3ee4e29886a 0x10cc7104e2b907a 0x38b611080a89c43 0x38be46685a711c1)) (q (w 0x20ea718c54b15a9 0x1941064e338aae 0x16d271ac5ed0bd6 0x120c06d45b58f2e) (w 0x38de0df80088f2f 0x187271cc08d0011 0x237271dc5ed081e 0x168a464c8c90b4e))) (q (q (w 0xf942f04d5b9ab6 0x38fe4f283109c7b 0x4c2720c60f0c5d 0xf6c0214e43817e) (w 0x391e20b80769c8b 0x337a724c08b014d 0x2fc1994e4b8446 0x393e58b83329c9b)) (q (w 0x271e1ac81a1138e 0x39463ee8bd31079 0x18c2729c60f0d6d 0x19f46154e558b92) (w 0x88c1984e578c1e 0x1fd421b889a9cb3 0x396e15281a28feb 0x397646d865911ad))))) (q (q (q (q (w 0x4c272fca011089 0x3986668833500c6 0x1a22731c57315bd 0x81c3844e658b4e) (w 0x39a60e1857e9ccf 0x502735c0c70ca9 0x932027c04f00ce 0xd9472d406784f6)) (q (w 0x9420a0c339066a 0xf7c2f74e6d810e 0x39c617881a29cdf 0x39ce21882610e91) (w 0x20f273ac0870011 0x6846da4e77886a 0x39e62b2883c9b6b 0x1d2273dc12b102d))) (q (q (w 0x12dc6344e7d885a 0x2ab66c48aac9cff 0x19fa740c4ff08c5 0x319e6cf8d4118ce) (w 0x3a0e2be83bd0b41 0x18fa280c5011cc1 0xec42144c37986e 0xce402d8a268763)) (q (w 0x3a1e0df82509d0b 0x172742ce850661 0x284448a4e89844a 0x319c1148d409d17) (w 0x38ec11485ec9d1b 0x97e12f87dc9d1f 0x356a30dc61b0c61 0x372c41e4e918376)))) (q (q (q (w 0x281a749c5210a36 0x1a9274ac6bd1576 0x1f1474bc4f11692 0x3a6649186e70ee6) (w 0xa1474dc5bd0c61 0x5a418187fc9d3b 0xd640d1835d102e 0x4b45b64e9f86b6)) (q (w 0x3a8e1d388369d43 0x20e4752c4af1505 0x18bc2fa87c69d4f 0x1484360833b1d53) (w 0xd7440b835f1092 0xd6c1ac81a3050a 0x195c5aa4eab907a 0x1b0466a84a514f2))) (q (q (w 0x211c2ac8ea699ab 0x3a7c219883719aa 0xd6c1ac81a30676 0x212441e85210d82) (w 0x210c1ae881706be 0x80c4204cd59d56 0x23e2753c8451d3f 0x68a47cc4b701ca)) (q (w 0x68a755cd671ad2 0x3abe1778ead85f2 0x1082758c3630665 0x3342759c9230eae) (w 0x15644484eb583f2 0x6b442b4eb78aaa 0x1c344954eb9912a 0x7c4511470d83e2)))))) (q (q (q (q (q (w 0x3aee2b988ae9447 0x3af618282ff18c1 0x2d9a75fc35f0d65 0x7ac1254ec18b72) (w 0x362c3594ec3834a 0x3af45ad837104fe 0xa460d682909b17 0x3af642981f110bd)) (q (w 0x5840ad805500e9 0x7c108824c9d8b 0x47440b4ec78006 0x33de67b86ba9d93) (w 0x1f4a765c40513f5 0x1ce46f14ecd8d7e 0x75c128473984ba 0x162c32b8a649d9f))) (q (q (w 0x1b7c3df868905b6 0xaac5d44a6591d6 0x35de1008d769da3 0x92a769c1eb0475) (w 0x9741c44ed5844a 0x3b6620b861c9daf 0x221a67ac44b19e9 0x23123efca430fbe)) (q (w 0x8fc495885f035a 0x290e3618b2090bf 0x236276dc1df0519 0x37f276ec6cd0d92) (w 0x1c15b4edf8bee 0x2940f0828c9dc3 0x9dc1ca4ee38152 0x68a773c18f1dcb)))) (q (q (q (w 0x3bae1808ee98612 0xe52776c2b10ca1 0x6845014eef84fa 0x31be63784f29407) (w 0x2a2778c1c11bb5 0x3892779c22f0452 0x6d41274ef5834a 0x3be628e87449def)) (q (w 0x118a597c34d165d 0x9cc0d14b199632 0x14743a44efb84da 0xfdc2f94efd8a3e) (w 0x3be628f8ef887ef 0x1e2e32c86650f15 0x1d2277fc1c315e1 0xaa41994f018b5e))) (q (q (w 0x6c600881b09e07 0x3c162cd8c3f1c49 0x68a783c3470db9 0x8147424f098366) (w 0x16d61a885b49d0b 0x2e12785c1250011 0x1a743124f0d816a 0x11641cf4f0f8d12)) (q (w 0x3c460d6858a88b3 0x3212789c2090499 0x20c4e14c8584c2 0x3c5651085dc9387) (w 0x93a78bccfd1ab5 0x180c3174f19837e 0x311e0db8c469e37 0xee43174f1d8af6))))) (q (q (q (q (w 0x17dc78a8ecc9e3f 0x31de63b86ba9e2b 0x15ba790c60519bd 0x331c3184f2389be) (w 0x92c126801f1e4b 0x195459484629e4f 0x3cae0eb81cc9e53 0x13ca796c1a505c1)) (q (w 0x3a622ecc6a70bb2 0x3a5a797c6c10a22 0x68a74bc971131a 0xdbc4bd4f3186de) (w 0x3cce0bf82fd072a 0x3b1279acddd1999 0xbf44bb4f37859e 0x16ec3184f339e66))) (q (q (w 0x2ebe13b8bae9e73 0x168a79dc5bd1b09 0x194279ec24f084e 0xf6c3184b97972e) (w 0x3d063ac856e9e7f 0xe7a663c01f198d 0x15ba7a1c60d1caa 0x17143184f458302)) (q (w 0x3d2633686b49e8f 0x377a7a5c29f159d 0x27f26c2c1e71b0a 0x9745e74f4d8b62) (w 0x2724209839e9e9f 0x9fc5b04f518c5e 0x2b3c14a8f2e9ea7 0xbfc0d14f2f8d82)))) (q (q (q (w 0x3d5e28886a49eab 0xada7acc57b15e5 0x11ec7a84f5b8192 0xe54181878c9ea3) (w 0x6347afc2fd1ebb 0x3d8e2bd8d5a9ec3 0x17ba7b2c27b0c5d 0x2fb27b3c21d0452)) (q (w 0x2fb631786310c22 0x2a27b4c1f1063d 0xb343594f6b80de 0x361613a8d849edb) (w 0x190a7b6c2d11ed9 0x3ac0044f6f8ae6 0x3dce0f1893e9ee3 0x1a24346846f0cd1))) (q (q (w 0x3dde12e87ca9eeb 0x68a7bcc25318b1 0x19ec6cf4f7b9d36 0x3dfe0f3862a9efb) (w 0x28ba7c0c5c9073d 0x2f8c4aa4a2f87ca 0x107e20f85de9f07 0x20a641486591059)) (q (w 0x38a2416cd1d1119 0x112c3694d1d895e 0xa8e38b82a29c53 0x20ec38bc5111091) (w 0x238428888b69f0b 0x3e263c188489f0f 0x2f4a7c5c5a51481 0x112c3204bd38aae)))))))) (q (q (q (q (q (q (q (w 0x3e3e3c1883a9f1b 0x21125e2c2051789 0x34742b24f918ca2 0x3e4e25787829a3b) (w 0xcd27cac05d0011 0x3e661168f978446 0x23c1274f9b8c5e 0x8dc127882e9f3b)) (q (w 0x3e7e1298079034a 0x10a26dfc08f1b7d 0x98c1c54fa18742 0x1d24597838684c7) (w 0x12b4253843b04c6 0x98e37387830e66 0x58c1318bd31075 0x21240be87dd08ee))) (q (q (w 0x3e8e2258a8497a7 0x182c2f74fa5908a 0x3ea61a98ac89f4f 0x28227d5c433119d) (w 0xa1c6f74a09874e 0x21247d488169f5b 0x3bda5e9cbd302c6 0x81c7364faf84e6)) (q (w 0x1924325845c9cdb 0x8b41128de89f63 0x3ed61408bec9f67 0x20d27d3c2011f4d) (w 0x23c1284bd397a6 0x2f4e5e9883c9f6f 0x34742b284af0fed 0x38442908e0e9a3b)))) (q (q (q (w 0x36f47524d1d9a3a 0xc1c1db8849108e 0x37ba752c17f02c6 0x15e47884fb9850a) (w 0x1cbe3978a969e23 0x2a5e41e8ea517a5 0x27a25e9c5c10b41 0x5141994fbb84a6)) (q (w 0x1ccc4ee4fbd829e 0x22fa7e0c6e71f7f 0x14446cb4fc38d7e 0x14445aa4d978aca) (w 0x3f1e136824c9f8b 0x10cc44f4fc983f2 0x20127e6c8db1f97 0x3943fe4ae195c2))) (q (q (w 0x305e60b86409f9f 0x366a7e8c2011a4d 0x93a6cdc7d10912 0x93a7e9c2730366) (w 0xaea7eac1b303be 0x4940a28c011e92 0x30c40d14fd786d2 0x21402a8a790222)) (q (w 0x65c098866d1b3a 0xca40628fd70576 0x44654b83010aae 0x83c0af860700e9) (w 0xaec111800701a6 0x2112194cf490d6e 0x19b4418873f1b36 0xcd40d1893d0cae))))) (q (q (q (q (w 0x68c1b38111052a 0x129454b83010612 0x44608981109863 0x27726cdc66d15a9) (w 0x142c2b287850e7a 0xcd441783010652 0x58c0be87dd06d2 0x20ec47a88168653)) (q (w 0x155c0b181110652 0x20f441a8c31152e 0x1adc1118ee88223 0xda47de83311802) (w 0x23d653c81a28653 0x19b47d24c318cda 0x46418481a3127a 0x20ec18083330662))) (q (q (w 0x3347bb88429faf 0x144c7eb833b06ce 0x20bc2ab883b102e 0x444194883d106a) (w 0x305a088ca9702c6 0xa0472043298896 0x2f965f289809faf 0x20e44a582fb0221)) (q (w 0x287c2b241118ab2 0x1cec47587810d16 0x12bc4ee8fd98e6e 0xda441a88470fba) (w 0x269c54b816302fa 0x3e2a54bc82f0222 0xe2c48f868d04a6 0x1e143bf873d11d6)))) (q (q (q (w 0x205c25785130aca 0x20ec54b8835108e 0x269c417855702c6 0x284c32041118222) (w 0xbb40d14a138a16 0x39627c5c2f7152f 0x12bc47d4e5986ce 0xd8c16886b29fb7)) (q (w 0x20e4088883c9fbb 0x13ec19a41118ab2 0x3f7e1b38223183a 0x300e0d082231805) (w 0x3f860d683a70f55 0xcca727ce4f0661 0x18aa7f1c6b709f6 0x2f627f2c5c7050e))) (q (q (w 0x3346994bd986ce 0x3e5a7f4ce591fcf 0xaac7744f9786ce 0x3fb63178a149fd7) (w 0x68a7f7c3671ca5 0x179c1074ff18602 0x1d1c7cb850900ca 0x4ac35a83330d6e)) (q (w 0x1d1e653853506d2 0x2a0a653c43311b1 0x18c27f9c8fb143e 0x2eaa7fac5a51bca) (w 0x68a5d5c0650bce 0x3e5c6a04ff79fca 0xd9c19981a30562 0x3e5e17b82ed0346)))))) (q (q (q (q (q (w 0x3fca7fcc6011a65 0x14444594ffb895e 0x14443f54ffd91b6 0x120c4e04fff8ff2) (w 0x209c1a988daa003 0x401602d8130a007 0x3f043ee5007814e 0x58c41e88371aa2)) (q (w 0x2d5c40b4d5188ee 0x402641a8b579092 0x58c6a8817d08ee 0x37b26a8c82f0222) (w 0x34ca805c83d0222 0x20f441b8eeb1fae 0x1d241a586dca01b 0x12e425f842b070e))) (q (q (w 0x3fcc12a82570e7a 0x211c40b8b410d76 0xd2e4d38835105e 0xcec807cb5d1069) (w 0x20f41a5c9a70696 0x402c0be900d106e 0x44608881631aa2 0x21126a8ce591f15)) (q (w 0x3904066500b8cda 0x4036129825d1086 0x1b3c41e50118f96 0x21242578f8ea027) (w 0x20ca80ac557108e 0xa5456750178222 0x21241a18ac8a033 0x1adc6848b86a037)))) (q (q (q (w 0x210c06683770c1e 0x40760cb87dd0882 0x407e0be8ce7102d 0x58c80d900d203a) (w 0x407612d87dca037 0x405a729c3771ca5 0x33280bc82f2036 0x405c41e501b9fae)) (q (w 0x40860f1828aa02f 0x205c0be89dd0fb9 0x1b9c54187330a26 0x155c41d8847095e) (w 0x405c41c882f02c6 0x20cc0b1901f1bda 0xd045ae49dd8222 0x407e0be8817202f))) (q (q (w 0x20cc4ee825b0fba 0x20f4088882f02c6 0x408e0eb862a93bb 0x277641a901313b9) (w 0x3942809cdeb1079 0x407c4ee90258ab2 0x58c41e88330d9e 0xcd2088c8350222)) (q (w 0x39640d149dd991e 0x323c60181a2991f 0x68c1008c049807 0x3d246014c8f9eb2) (w 0xa047b54c038d6e 0xc241808c8ea03f 0x409e1558e4e991f 0x874004802b0145))))) (q (q (q (q (w 0x1bc19a8b3903fe 0x100c279502986ca 0x40ae2878ab9131a 0xcd2816c06f0149) (w 0x7146ac502f83fe 0x356601580ef0112 0x68c2be83651831 0x2417b82ed1ab2)) (q (w 0x4a42ab82b11e52 0xd947c55031824a 0x4c2819c2b10666 0x400a81ac003000a) (w 0x17b248fc387123e 0x8840ab50038402 0x40ba81bc365066a 0x2f1c497502f86ca))) (q (q (w 0x2cbc77e50398666 0x300e6008c029dfb 0x4da81dc2cb0345 0x8c281ec003000a) (w 0x13646f3503f8676 0x34c6608543170e 0x562820c06f06ee 0x4084314504380e2)) (q (w 0x150c68050218c5e 0x3f641c5504586ee 0x21444694fd98d9e 0x128c00183c290a3) (w 0x3e6472d504787f2 0xd9c60c50498c5e 0x18241bb8d9ca097 0x413e72081a2a09b)))) (q (q (q (w 0x1b24828c25d1681 0x41561438e9aa0a7 0x277282bc2871ca9 0x13c24eec33b0706) (w 0x287e2258641143e 0x35aa7bbc6cd1eed 0xfe42f750598ae2 0x156482282010c12)) (q (w 0x79c573505b8aaa 0x4176719883695cf 0x3fd24dcc16f1371 0x6b41d3858d1992) (w 0x1f4c481883f0afa 0x379414090269feb 0x210c7fa905f9536 0x141c2f94ff58866))) (q (q (w 0x163c0f58571066a 0x20fc0d683a719ee 0x1f4c4818ff50406 0x210c61d883e9feb) (w 0x21042c084331fc2 0x30ee422883920ba 0xc0419a82011dd1 0x26e440b4fe18256)) (q (w 0x1b3c7fa8c3b1fc2 0x30ee41c883120ba 0x34427f0c43320b9 0x156c41988491876) (w 0x38cc2ad4c3b9c66 0x39c61a83849feb 0x23ec39f873d0cca 0x68c0e78c358d76))))))) (q (q (q (q (q (q (w 0xccc81482950556 0x260c42288170256 0x344442384af1502 0x20e441988311092) (w 0x1f403f8c3b1fea 0x417471986cf00f2 0x2d040958d2c9877 0x7ac7fa8833066a)) (q (w 0x1b3c35d8711047a 0x30ee088882f1876 0x1b3c59e82630fb9 0x7ac612833084c7) (w 0x3fd635d872319ee 0x10f4312834d0b69 0x1f143d185f7148a 0x210a2dac6cf0dce))) (q (q (w 0x69c41f85b520be 0x1b3c4208ff5035a 0x1b5437445b58d0a 0xb8407480e70102) (w 0x7ac0248331052a 0x12635d872319ee 0x1cfa2dac2030b69 0x1bac14a800101ce)) (q (w 0x12c08c80810666 0x21142258a8909e2 0x3c0d6883f0b6a 0x1dcc13180990092) (w 0x212441786cf1246 0x106c41884ed1f0a 0x1e2c2ee8840801f 0x20fc1a8869d0406)))) (q (q (q (w 0x8e40d681a7070a 0x12439e8a21108a 0x1aec3e988fb1502 0x211c80a84af02ee) (w 0x21242ad841b001e 0x1b3c41c88331062 0x3e61d84ed105e 0x600086ef0245)) (q (w 0x1dcc5548049816a 0x1b3c49189b9150e 0xcd2025c3e50a22 0x21140f5844b161a) (w 0x1dcc38885b5047a 0x144449186bb04c6 0x1b3c4188965107e 0xa5461a4081905e))) (q (q (w 0x69c420833103e6 0x8fc10181eb0356 0x2a043888845047a 0x12bc4b2883f0d76) (w 0x20e44188081108e 0x3c61d882f0d9e 0x7cc025400f9092 0x3e00788328103)) (q (w 0x3d2435b82bb1fd1 0x3ba2091c4fb025a 0xc043368d9d1fbe 0xaec0028d5a834f) (w 0x48c19981a70b02 0x20ec82e8e330602 0x69e0d6883f034a 0x69c3a38d2d1681))))) (q (q (q (q (w 0x69e41d86cf1fea 0x12bc40b816f1fb1 0x3f9a11cc8470e8e 0x8e4180812317b2) (w 0x417441c883b034e 0x3fac19841239062 0x367457986090bca 0x48e091882e834f)) (q (w 0x189432185d709dd 0x300c42182d90a16 0x16942e085b90926 0x112c2d1859b0742) (w 0x69442088450b02 0x2bd42d28d288473 0x17d420984d90d2e 0x8e43368d9d1e92))) (q (q (w 0x1e8c3d781ad107e 0x1f447fa87670ee6 0x20fa11cc9230dce 0x7ac67b81ad191e) (w 0x69e0d38301180a 0xf7211cc8390472 0x169401c8cff075e 0x1ad4346883f170e)) (q (w 0x195c3dd81a5035a 0xaee47d86e71fea 0x205a16cc5a1107d 0x3f640b78d150576) (w 0x156c11c8847095e 0x8e627686cf1072 0x1acc35a85e51c61 0x48c11c882e8577)))) (q (q (q (w 0x2bf454341239062 0x3d242fa850b0bb6 0x8e61f2866d1b3a 0x21d22dac30111e9) (w 0x48c41945d78866 0x40c4819400f801e 0x23ec68a8a01108a 0x2124367855b1f1e)) (q (w 0x48e41c8847095e 0xccc1588a811089 0x260c40b81230256 0x20e417d8847095e) (w 0x40c440b41239092 0x142c541816f1a2a 0x39647f186b70ab6 0x1b3c15883331c9e))) (q (q (w 0x142c6a886b68d3b 0x112c50f84f1052a 0x1bae0d28cf68dd3 0x1dcc37481191f2d) (w 0x1ba63e887af1246 0x1d1c40b816f1fe5 0x1a7442286e91076 0x1b3c17d8847095e)) (q (w 0x3bc7b8469d9072 0x260e60c8f8a8ddf 0x3f824dccfdd1a81 0x26e430088430dd2) (w 0x1a7417d8983108a 0x48e09186cf1072 0x8fa34ec1c50011 0x33dc388808100fe)))))) (q (q (q (q (q (w 0x8f2374c6cf0d76 0x48c4194a1f808e 0x287c554400f801e 0x1dcc38880810096) (w 0x1ba449186bb0356 0x20dc42483e50d9e 0x20c42aa883b0ab2 0x68c10e8e2c8097)) (q (w 0x8f403c8d110612 0x8e41808c0503d6 0x1f4c51086bb0e22 0x20ec4208559106e) (w 0x2f8435a40818aaa 0x8e6285855f0247 0x277403e807f0001 0x2a1c2798119016a))) (q (q (w 0x2d041c2816f0472 0x1cf43888081108e 0x1b3c49186bb0ee6 0x20ec42083e51066) (w 0x12c2ac88370aaa 0x6b441f404b9082 0x80c50fc2db0103 0x8041988c05052a)) (q (w 0x20c418083090346 0x2a0257ec6bb0e46 0x20fc10188450ac6 0x211c5a08ff5035a) (w 0x212441886cf15fa 0x69e0d388308ac7 0x2bf62798b5309e1 0x1f439f80b10001)))) (q (q (q (w 0x46419989dd052a 0x80c422842f15fa 0x6ac0d68385107e 0x1cf4388816f0472) (w 0x1aec5a08ff50ee6 0x211c41986cf1246 0x20c40258563034e 0x155441d88330d9e)) (q (w 0x27f2025c559106e 0xd4403e807f03a6 0xe2c4ee8689069a 0x46405a86591d2a) (w 0x29a42798847108a 0x1cf438887bb05f6 0x1aec37381a50ee6 0x1b3c3748a871246))) (q (q (w 0x20ec1f280f31066 0x15547c28559106e 0x7ac37540b19092 0x68a0d3c91d14d2) (w 0x26fc72b883f156a 0x10cc2ed82a51086 0x16044dc85f51aa2 0x1b3c3e98a21034e)) (q (w 0xf9405882fb1082 0x155441d88331082 0x2c60798559106e 0x18fc0d185712005) (w 0xba414a82a505ee 0xcd408c8afc834f 0x33dc11f81eb00fe 0x12fc2fa81a7034a))))) (q (q (q (q (w 0x2b1c3b987110f5e 0x248c35d87d111f6 0x212417d8a01108e 0x156441b86cf1f0a) (w 0x20ec4c1884501e6 0x3fe44dc41a78aaa 0x2c44c181a705f6 0x156441988370096)) (q (w 0x3e088882f001e 0x195c4df8c250c9d 0x17d40d68ac70b16 0x18bc2d2883f0afa) (w 0x417431885111536 0x1c8c12e884304a6 0x1b3c3e989030d76 0xe9c4ea858c8097))) (q (q (w 0x2a6c41f81ad0163 0x97442182530096 0x1b3c42487d31206 0x12bc4eb41a79062) (w 0x1b9c3dd81a7108e 0x97442182530d9e 0x1b9c4ec41a79072 0x8e642384af0357)) (q (w 0x94c36781a7201a 0x69e41c825d1086 0x158e7d6874f1fe1 0x210c12986cf0355) (w 0x1ba6257863f84ba 0x20e42b186eb908e 0x210c12d87dd034e 0x69e007882f04ba)))) (q (q (q (w 0x1a324dcc1ad1c31 0x8e24ebc6cf095e 0x20e412986cf05f6 0x20bc007825d1086) (w 0x278c2ef41a7834e 0x2aa408c833503d6 0x248c3e987731442 0x21041f282530d9e)) (q (w 0x212441d8559106e 0x18147f842398aaa 0x6b42c585711612 0x16942dc85c7107e) (w 0x20fa2c5c7d31206 0x327c10186ff1e22 0x1a245008665108a 0x1eec481858b108e))) (q (q (w 0x28dc37387d30b4a 0x212411c85d51e36 0x97442182530d9e 0x8e641885590aaa) (w 0x17842109059107d 0x69411a8237035a 0x1d5c3918a2105b6 0xa5449186bb0fa6)) (q (w 0x31644208e4f07ca 0x1b3c41882391fae 0x1f7412e884304a6 0x20ec2ac883704b6) (w 0x3bb442242358aaa 0x1a2432b8a010473 0x2a1c2d287bb088a 0x211c3678a370dce)))))))))) (q (q (q (q (q (w 0x1a244c18e5e8b17 0x162c2d287bb1082 0xbec4238a370dce 0x8d47c58e411f0a) (w 0x20cc42188371076 0x9740d385590aaa 0x20bc367800f04a6 0x1aec39e8384801f)) (q (w 0xcec11ac6cf034f 0x20ec2b182628b17 0x5bc56442639072 0xd840d14563902e) (w 0x158c4eec36513b3 0x162c375833b0612 0x3c41788391066 0x225c2fb8898946f))) (q (q (w 0x205c0b78b5c9553 0x2bf62eb88689593 0x27725a9c3a710e1 0x195c269856314f2) (w 0x155441d88491f8a 0x3eea2b1c6cf0676 0x211c21783850bfa 0x1f1435385f50ac6)) (q (w 0x3e1435d86e70e7a 0x155419d86cf1092 0x40422b1c559106e 0xd2c40b816f0d9e) (w 0x158c1b4881702de 0x20bc2ac88370676 0x3e0078a371066 0x12a1a5cd3320b9)))) (q (q (q (w 0x12e2ad82630836 0xe6c06b81610a5e 0x3454421806f17da 0x290c1c3825304ba) (w 0x1b3c35d873d0686 0x35e77588491062 0x35c42386e91485 0xd0c56488491072)) (q (w 0xd2a06bc6cf1092 0xe45c4426389da 0x158e03780a51de6 0x34c820896302ad) (w 0x1bc2b180891872 0x1aec39e838b1a2a 0x40343678433106e 0x183c34886288ac7))) (q (q (w 0x3bac2b188431856 0x258e0b78ce68ac7 0x1b3c8068563102e 0x1d2422380128ac7) (w 0x16c436b86dd0e02 0xcfc19e85b18b4e 0xe144eb843d0872 0x1b9c3b3873d0f76)) (q (w 0x1b3c82e89230d76 0x20fa51bc433095e 0x33dc2b8858516ce 0x180442081f11bfa) (w 0x275c35985a50bea 0x1eec5108657050e 0x1b9c3e988fb0356 0x28dc42184af0d9e))))) (q (q (q (w 0x1ba42578fd91a2a 0x35c2b188471072 0x35e0078111105e 0x207a088c1f11c79) (w 0x112c321456382de 0x258a51bc29f0dd3 0xbec06b49638d9e 0x1bac52188489593)) (q (w 0x20e44178ac90dd7 0x16c43464ac9801e 0x1d9c257843d0872 0x1b3c37387bb1246) (w 0x6ac1768de48b63 0x2e263678a831a2a 0x210c5c4850b0245 0x12bc20d8e330b62))) (q (q (w 0xcfe19e833f0d9e 0x21040f8841f1259 0x210c35b85f50c02 0x20dc2ad84330a6a) (w 0xbec4238317067e 0x1f4c51086bb0e22 0xe144b188170d9e 0x18fc36786bb0e7a)) (w 0x20bc17d8847095e 0x2b2406b800f1072 0x1af 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,103375480398456633684475911),(7,67706930231853992563449914),(9,846849518089030855946956030024),(36,3062420740409147867142),(37,22747306775687826169590472886487065535381911248943),(39,703177750375228977241928114187),(46,96768768655499),(51,1085463728873414798),(64,126447528566823),(73,113261375783055),(74,117659959230615),(88,108207752978843004245237798),(102,139104932995244),(107,554661822215596242517847973953),(125,1099011912359174291),(126,8929066404873044705419),(136,109411734719758510718410799),(141,13651113095330943262770),(145,9335043396577738563672),(153,119859250954395),(154,3383607),(160,6899906535768945041562),(163,121508115734677),(182,85768416796689),(205,222104838832168),(211,70373106745392),(213,1085464275810459736),(216,10847144907794660253719),(222,623993417178057513059625566343),(251,17531121683048928624328710),(257,16309379303),(282,53330676514864),(284,1098993770350174322),(290,100067437764751),(292,6494042137350181625991),(300,13577348635934796931113),(303,79172420902959),(304,1842034374364004401),(305,16107921505),(327,1080969475564880016),(328,3837386676579804241942),(337,34456525915544701164929030),(349,626471413319574997075018350763),(352,921139219441970303187357958226),(364,127556637737062),(391,136352328237208),(393,136351657074840),(398,7505387856700126030729720984199195),(404,4722888963654446407730),(421,16106922074),(437,106115557032093),(459,220457719136328),(470,76473708765686172778922184),(472,932356187030143111),(475,138555109933185),(476,8892398125847945208020),(482,8486434630093356777606),(501,32039633624114613744893962),(507,1058470171944239243),(516,1139544862318485692),(519,129207784546474),(529,134156727894197),(545,3542153207406987378704),(553,846853145309220565352855535686),(556,1094495120135913672),(558,9187577560622870315190),(571,138553499058305),(587,119861331779735),(620,136903761952921),(624,76171514204273961841959128),(626,1117015867454570648),(628,869289846577012881),(640,66800641758581733673107611),(657,29017651170518961222123548),(659,123709890977992),(660,13872528070710125060121),(662,139104597278901),(663,121510733349021),(664,1080987069696835662),(665,9298240006267967611082),(676,1135030266232520860),(677,133605831188693),(689,7600761173241754034209),(709,103910358917168),(725,36573880323514957748928556),(726,13208413748962376736809),(730,1121530462130765977),(731,891425031574052344718489616454),(743,9187577558973267247304),(747,1080966171660509242),(748,63145347830456800377835441619514777626),(760,16107815009),(766,63144820487807105951007829197584867388),(767,7707632599820903830494030546501704),(781,5111781311226231937892171847663784),(785,4722911480552870125600),(790,53330676416537),(819,36272091640008665385730100),(821,1139544861915447469),(830,9150688575525389566132),(832,9298280542513307254996),(846,1040432130444902538),(861,3539072),(872,213856219643910),(873,13651153631026661179442),(874,216055242899462),(875,213308745809960),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,3023169),(881,2810167),(882,3547451),(883,3383424),(884,13651108582384393183282),(885,76171476657679194917396527),(886,3514649),(887,100615582834826),(889,73753441096000287909757084),(890,3514653),(892,3318049),(893,3350817),(894,33851841631294956146851856),(895,3187043),(896,3187015),(897,846779546028261515),(899,17531343052985563827470346),(900,846779546095444138),(901,316932297315451575566866841614),(902,32644945066125572801159182),(903,2482304),(904,3547439),(905,9335174029561080512725),(907,138544975421531),(908,3449175),(909,284754017687187866719820660758),(910,3121473),(913,3547447),(914,3383611),(915,3416379),(919,7707912406611389056432115045597244),(920,136355079839911),(924,316949224232551298954036633632),(926,3547457),(927,70372435574806),(928,195168951697480),(929,218258695880776),(930,222656742391880),(931,9335169514413695025309),(932,224306009833544),(933,1441220604597854256),(935,132506923147409),(936,3383631),(937,1508763056686776390),(938,3481935),(939,3514703),(940,123709622419609),(941,186372858675272),(943,3383639),(945,2596433184796295188168745448374294),(947,3514711),(949,3383643),(950,16174129201),(953,3514715),(956,1139547611231568050),(957,1090000867430719627),(960,3514721),(961,563003285842886688),(963,1544791853705740358),(965,37783396502000237560561704),(966,1085473625149415592),(967,136904768684149),(971,1103480874954039442),(972,2974017),(973,1396172513025081391),(974,32342381650910976496230442),(975,127008761258150),(976,1824024375511933004),(978,3088753),(979,792358097817877920941605396512),(980,73448995856160252103032966),(981,4722884455657577693222),(982,3416435),(983,3449203),(988,1121524415823773900),(990,38690090862204860565749792),(991,3449191),(992,65894353330339971014918343),(993,103915929821352),(995,576529479028670524),(996,76171477306278366437540040),(997,576496490458251296),(998,3383659),(999,5050916748228279694518374927654944),(1000,3440768),(1001,3473536),(1002,38689869442725882091987023),(1003,4722780864068108902429),(1007,8855301942176215605295),(1008,927841588460920886),(1018,1089984369185931377),(1038,7084252354570109820987),(1044,9298248970029465772060),(1046,76170370280882236046180384),(1061,1117015866715603057),(1063,1080959577744744497),(1064,9150639005139001606187),(1071,747786514375139103323181146126),(1124,9150675058121249792105),(1137,9150621011627119288416),(1138,136352328237229),(1139,9150666047626010296409),(1140,1950129011758071840),(1141,3449209),(1142,36574175471422335386771488),(1143,1094503917638443206),(1144,119311441690777),(1145,3383599),(1146,1121530462130831532),(1147,13872496542763753201752),(1148,38690090808156164995727385),(1149,70376865300568),(1150,2891904),(1151,16107307105),(1152,3099395317540793450536),(1153,3481959),(1154,136349643120727),(1155,100617260703894),(1156,1094475326778589318),(1157,70376865202264),(1158,544999334170386520),(1159,1855553423341944936),(1160,9150666051479267770566),(1161,8707854111270720045196),(1162,1058448728514674830),(1163,11142297321521979711530),(1164,91280836198875739233411086),(1165,1117015867252736089),(1166,1094478076094898346),(1167,792357796324418884869007204384),(1168,8855419025868775497821),(1169,3506304),(1170,8855139778499468304443),(1171,129204092354606),(1172,864770300876431424),(1173,11142315338119512449038),(1174,11142671185715952746510),(1175,1094477525801844870),(1176,102266595106962),(1177,1035923583082487945),(1178,138555110105300),(1179,1085497268139057325),(1180,1062978716488294539),(1181,102266796662930),(1182,139104596893867),(1183,139104396075240),(1184,16174096433),(1185,106114416181401),(1186,1121530463808848073),(1187,103914385932352),(1188,2892097),(1189,15033958529),(1190,102814874558598),(1191,2842939),(1192,16107815056),(1193,3121499),(1194,139103322218696),(1195,1139531664957218976),(1196,12953419929),(1197,100063276130355),(1198,1040432131049119914),(1199,3481903),(1200,38690090862199362336251929),(1201,436884901942657053),(1202,4722830383871055749134),(1203,869298093920985248),(1204,1139516820342284448),(1205,1040432131183337622),(1206,136345952133207),(1207,136354474958935),(1208,3416445),(1209,869293696008708268),(1210,106115557187737),(1211,106114953126063),(1212,213310893555784),(1213,106114953085081),(1214,9334921794992907550880),(1215,1139516821147631770),(1216,103366643826827),(1217,8966176069101918019737),(1218,1058448728581857446),(1219,1062978718233223343),(1220,2213875031463086571546),(1221,1094504467595583658),(1222,3416411),(1223,2842967),(1224,136352327803005),(1225,16644055105),(1226,1139547611231748312),(1227,136352327802993),(1228,128108138078310),(1229,83571004678233),(1230,16644833409),(1231,136355549806721),(1232,139104395829424),(1233,119854485659731),(1234,133055537406035),(1235,136354475802753),(1236,1085494517078286505),(1237,1035941177416278159),(1238,1085473625686253728),(1239,1139543209829310624),(1240,1044962120432017583),(1241,1040432130981970062),(1242,8929260079443331440723),(1243,1134992872366907451),(1244,108202698242195238399959087),(1245,13208413754460270542886),(1246,128650578813027),(1247,133056611278947),(1248,116560246309013),(1249,842269899086766219),(1250,16174620839),(1251,70729281732942006387622062),(1252,132505715417264),(1253,3481969),(1254,133605830836307),(1255,1135030266030686301),(1256,8892371093803075444872),(1257,129206173802669),(1258,16174678121),(1259,13872496536165609562177),(1260,851283145454321821),(1261,309519165923766777377276010522),(1262,103916399558813),(1263,3039547),(1264,6494024117452704669832),(1265,16174678125),(1266,16174678185),(1267,3121515),(1268,15839133808),(1269,11812077677),(1270,203963098349590),(1271,103366643761203),(1272,576527280341049432),(1273,136355549880520),(1274,12550840474),(1275,98967926169768),(1276,1855553419583389728),(1277,3099395317538511470598),(1278,1918659564040838266886),(1279,1693419988130209817),(1280,138555109056627),(1281,136352328163480),(1282,8633913992245169733770),(1283,14020088512500852293692),(1284,108202661326189092844003375),(1285,124258908258418),(1286,9335169527061367455956),(1287,129207784136843),(1288,129207784038539),(1289,111834973213594453799485490),(1290,131955220938849),(1291,113643749955255696299319321),(1292,1139544862318485724),(1293,16107962512),(1294,13651108582383788974135),(1295,1396242332013445167),(1296,3481963),(1297,32644945066126123295170586),(1298,139104060407989),(1299,103915594293390),(1300,96218677321870),(1301,1139544860908855477),(1302,11585073225236054728730),(1303,109411771653779054783848495),(1304,3416427),(1305,139104060145781),(1306,562985691509047338),(1307,111829881506892948957519927),(1308,1134992874514653275),(1309,1612416766616289350),(1310,9298248997517256466510),(1311,1139544860908855483),(1312,15570698352),(1313,68723839295536),(1314,14020088508102268911676),(1315,121510599155912),(1316,1080969473349509184),(1317,1117025214578606280),(1318,136904298930380),(1319,121510196502728),(1320,113643749973274493660618777),(1321,864791196027125912),(1322,1914089222441615402),(1323,126455515504774),(1324,8486326530506415587462),(1325,106115020226720),(1326,17833685210871661313736710),(1327,136355885326525),(1328,66801195268999683409158331),(1329,74960522106096258303393944),(1330,1042418960044743255793500348454),(1331,1080983767000760399),(1332,1094477526070509718),(1333,1094477526070542490),(1334,869297544030929050),(1335,139104060383445),(1336,954875282531164297),(1337,16106774545),(1338,977398780709625990),(1339,1121530462063894697),(1340,136905573990569),(1341,118209782145162),(1342,1094498968359362743),(1343,1080983222009995329),(1344,68727597850712),(1345,576514084792107040),(1346,576511335945879578),(1347,4722848418613416312911),(1348,563003285842837578),(1349,27506161805062804009533446),(1350,1099011915513651410),(1351,130304812941480),(1352,1441220604597633053),(1353,132505983885488),(1354,1135037413930541228),(1355,100616858042521),(1356,13356005721448725102666),(1357,136905372786864),(1358,113650834045416353091297312),(1359,1135039612953886941),(1360,8523206506205483950226),(1361,8892375597952793968813),(1362,134702725243050),(1363,60452784991338113027678348),(1364,8855491110951476633678),(1365,1099011914909311159),(1366,7932924208295196156042),(1367,133604756594739),(1368,1085497818096238760),(1369,37782916796576828725092377),(1370,1085494518957400233),(1371,1837521979918901324),(1372,3408000),(1373,3121280),(1374,576509136654090262),(1375,4722830402015615115286),(1376,4722929486155286315037),(1377,8670987639222433071242),(1378,569517707998579937309006938246),(1379,576529479565672540),(1381,8966176068551625236614),(1382,837765199746654355),(1383,576493741612089370),(1384,576493191252230170),(1385,436899747295928345),(1386,9003105606939157643476),(1387,16174817449),(1388,139104932823221),(1389,9187577560622870315189),(1390,75264635363109005894017224),(1391,13208413754460270772294),(1392,1080977170467921944),(1393,1013430876934512793),(1394,129207784259659),(1395,15503999145),(1396,136904701657257),(1397,15828256725347812728861),(1398,73450914556265487358607560),(1399,8560329705974331457736),(1400,1040455772629418119),(1401,9335174031210683580598),(1402,1121530463808970968),(1403,1139547611231781084),(1404,972895731106103367),(1405,1121529911972389045),(1406,1080977172749623354),(1407,9298276039463033012434),(1408,1121528814004240556),(1409,1085497268340605101),(1410,13208954254035520340038),(1411,73752592536779443454320793),(1412,8707921672962785788108),(1413,972895731105456151),(1414,1558330689396105298),(1415,4722780864068645773341),(1416,1139544861982859464),(1417,851278747542053002),(1418,136905372827879),(1419,1053937981860438171),(1420,69521278372144197561409710),(1421,981878737481195666),(1422,65893393987040003142942866),(1423,8633918497494601515146),(1424,576529476142719024),(1425,1085473625149415596),(1426,132504104632497),(1427,9335169526511208865992),(1428,133605831123122),(1429,1135039612953886924),(1430,9335151511563212128460),(1431,1842040971433844776),(1432,38690238400125353480118301),(1433,9150666051479267770439),(1434,9187573055923462873301),(1435,26297235985448724523532298),(1436,1094478076094660755),(1437,1013430876934217873),(1438,123158188392481),(1439,76171477315273469722001586),(1440,70373106647072),(1441,8892393559566422908960),(1442,1085473624948015257),(1443,132504104607897),(1444,133602609111123),(1445,134156726722611),(1446,5030639290387257434695406313472150),(1447,9298280541963685781725),(1448,1139540462862344379),(1449,8486339991271142645818),(1450,576529479565541436),(1451,1134992876594798624),(1452,136902151143596),(1453,16711688364),(1454,70373106745376),(1455,7708172398800220013494626989596701),(1456,132506923172013),(1457,129207783759947),(1458,1139544860908806301),(1459,8560329705972183711912),(1460,76171292834334579537576138),(1461,12618009843415447429145),(1462,792729753094414482),(1463,225331384385924658206408327174),(1464,33853944816845430664527916),(1465,33853944816845430664527933),(1466,1085473625619144864),(1467,76473745650166570851860680),(1468,1139543212648267957),(1469,103366642786331),(1470,3039579),(1471,544757697290793403921059741836),(1472,8707921672962987213006),(1473,1040455772226904243),(1474,34457559077345613054541842),(1475,139103053611165),(1477,1139543212715376813),(1478,9335169527061367455961),(1479,8523413671788208767118),(1480,1441205211435073561),(1481,74962256293718162583216328),(1482,1085494518957662409),(1483,104581086502245966033936410),(1484,1085473625686147217),(1485,9335137974920840192145),(1486,1121523315976626377),(1487,132506990485703),(1488,132506721984657),(1489,76171477315286115515269330),(1490,1094504467595583690),(1491,1139544311555875029),(1492,1139544311555596466),(1493,130305953980587),(1494,119853948723275),(1495,869298093920854161),(1496,106114953126033),(1497,1085496717980950733),(1498,11843386209406324244512),(1499,4464548965583463874585),(1500,819750801304248454),(1501,1139516821147566234),(1502,73450951463264434129682638),(1503,9335147005764091478195),(1504,8929066404872709161106),(1505,1139543212648243404),(1506,846779546028187787),(1507,1058449279075721355),(1508,118207768879242),(1509,63475173277808086433841299),(1510,11806479219254303875113),(1511,562985691509030944),(1512,9298276039463033012307),(1513,1121523314097201318),(1514,12618036865563303231567),(1515,76171182131347189529133243),(1516,1139539910891774106),(1517,1058452027854921882),(1518,1135039612953878729),(1519,9335169527061703000269),(1521,76473487400253688167121097),(1522,9334894773395344654475),(1523,8929061901822569136274),(1524,132506923630797),(1525,8523413692131522830515),(1526,1121528812594921645),(1527,136903762043084),(1528,1121523315976511686),(1529,8560329705974532849870),(1530,9298280542513911234761),(1531,1139539913106604205),(1532,1139541013624946888),(1533,11806492736650255753248),(1534,1139539913106481325),(1535,1139544860908806325),(1536,1139547609687875765),(1538,8929070911221921120426),(1539,576524531696156754),(1540,16175136937),(1541,842273746773524627),(1542,626464157735231702525732356240),(1543,1139539913106366621),(1544,136904701190243),(1545,136905372827817),(1546,1139547611365474472),(1547,576524531696025650),(1548,8966176069101918019757),(1549,15772475506),(1550,139104597278893),(1551,1094478076094898330),(1552,1121529911972421813),(1553,1914087023150121030),(1554,170436315242534),(1555,53199119357155448965939336),(1556,5132066197314388150353245138157755),(1557,1139544862318100653),(1558,139100906021032),(1559,76473745663681218024734920),(1560,9335174031209408135340),(1561,1058462474557808840),(1563,111834567592453638510764082),(1564,113809252556943),(1566,4722803382616873762841),(1567,128104850071694),(1568,139101174472872),(1569,8265136760399987286172),(1570,1139516821147631786),(1571,1121523315976298665),(1572,63140926257734053179022696360545189960),(1573,1121529913046376658),(1574,1121529913046393045),(1575,16712081577),(1576,132504104575136),(1577,1085497268072095913),(1578,1094477525197996179),(1579,1099011913835520147),(1580,139104396075184),(1581,1044962121035997319),(1582,9150666051479267909830),(1583,3039575),(1584,1139543212782157992),(1585,1121523315976560841),(1586,133605831155925),(1587,626472622208523650349258932396),(1588,12618090910408166268950),(1589,12618090910408166268998),(1590,8965964399367460831366),(1591,27808651491857247890653210),(1592,626471110866718633786099810516),(1593,1139547609687883957),(1594,1139544311153000629),(1595,576493741612023834),(1596,1085495068377907400),(1597,284754017687187866719820660761),(1598,12765628834750780792858),(1599,819746951604134034),(1600,1139544858761240749),(1601,1117024664621359281),(1602,34155733450805529318686769),(1603,12765561280206010277917),(1604,74962367014719950362837190),(1605,68613440138143526198296711),(1606,1058448728716075162),(1608,1080963975791370294),(1609,1080987068085690422),(1610,4612231007314720849945),(1611,1094503917571096746),(1612,114852675792881974466011165),(1613,9150404769024406110233),(1614,1441220604597805088),(1615,1747432393037717551),(1616,123709890822301),(1617,1819489987075645487),(1618,102816485294234),(1619,1117024657037074511),(1620,792729752825897095),(1621,1058449279075868826),(1622,1094503917571219669),(1623,1085463729074946190),(1624,1040430481714544807),(1625,8486322025257252274310),(1626,1139544860908757171),(1627,9187564045425740357849),(1628,1044962122311000233),(1629,1094478076094881962),(1630,8670987648019868237962),(1631,76472675500278829288685715),(1632,8117414157133615882380),(1633,8596975459854200217740),(1634,139102986313901),(1635,1049465169229701263),(1636,1121529913046163637),(1637,896342341883292443312474710090),(1638,1040428282691272873),(1639,106115557187752),(1640,103366643761299),(1641,132506990387373),(1642,123158255870139),(1643,544755278406032920444406988938),(1644,96218677100583),(1645,8634098642579275219111),(1646,1103514961828012178),(1647,132506990272685),(1648,9298023808193931911324),(1649,8966135548799832473746),(1650,1080987069696835680),(1652,8523413684433464967302),(1653,8634085135073625366571),(1654,96718788228419618215272465),(1655,69823804979450584575099014),(1656,1040450824424702118),(1657,76473561110659443088392348),(1658,111829918476942290041921591),(1659,576487143736950822),(1660,1396179110363324454),(1661,75264635255000071962632344),(1662,127008760782983),(1664,1139531665762648237),(1665,109412029912708484048576559),(1666,108208048433055081740124230),(1667,9335174031210079281335),(1668,136905372827849),(1669,16107962447),(1670,1080987069697228864),(1671,131956429406352),(1672,113259361722383),(1673,1008911877231206464),(1674,123154966519841),(1675,105560699969583),(1676,576486593645559822),(1677,1080969470195392576),(1678,58491143595836943550005854831098126368),(1679,13825351777),(1680,1441214007527989280),(1681,8264843975289668640829),(1682,16107962574),(1683,1085496717980573866),(1685,911186135677808726171221499951),(1687,1135039056150757441),(1688,105563586043937),(1689,16106922063),(1690,837748702038319162),(1691,927843787484176442),(1692,846779546095444141),(1693,6936818043812968784040),(1694,1008925627905581208),(1695,9335169527061300076717),(1696,9335169527061367193780),(1697,9664602191),(1698,842272098110234792),(1699,1008911879311859776),(1700,8892118868581959295122),(1701,824256600088977543),(1702,1135043461848514738),(1703,1085464278965002382),(1705,102816283992218),(1706,109420848037343917704527946),(1707,136352328212647),(1708,8523328107792261324935),(1709,8523413693231168536710),(1710,1067455927970799786),(1711,1094503917571063974),(1712,8486466149785069477952),(1713,1094503917638443174),(1714,927847086019059776),(1715,12550840490),(1716,11745444009),(1717,127008760971335),(1718,76473487157030168680571050),(1719,995415378779332754),(1720,1008919578712080442),(1721,6862977020473640075402),(1722,139104395583661),(1723,1139539913509134509),(1724,1139539913509036205),(1725,1080983763846643791),(1726,9150287705671201398812),(1727,9150566928848098377817),(1728,100617462005910),(1729,8264979100320718872634),(1730,1139543209359564969),(1731,1135028616763613340),(1732,968374537145409671),(1733,139104932995265),(1734,8929070911221920907410),(1735,1053921484756230223),(1736,981863890114265167),(1737,981897978128900186),(1738,1135026963334570077),(1739,7139947984606919054668846254522385),(1740,8929205985121787617370),(1741,76473745663672971553325268),(1742,1139547611231781052),(1743,9335151511563211866284),(1744,626471413208682846405227020459),(1745,6494015110253986848910),(1746,96768768680078),(1747,71032730812578761746538634),(1748,1058470170803527855),(1749,963849491604750415),(1750,129205167055017),(1751,127558516785254),(1752,1080994218401956011),(1753,128651249983597),(1754,1139542662825083061),(1755,1139516821147615392),(1756,995413179554291858),(1757,123709286932626),(1758,85770296369245),(1759,1040445325188653191),(1760,1040455770549117063),(1761,792729753027223687),(1762,6899893028269067485329),(1763,788210208870621318),(1764,96217066512527),(1765,1843290),(1766,123703447494685),(1767,96768768532615),(1768,130304208887976),(1769,1085466478122492072),(1770,132503232192687),(1771,130304678682797),(1772,1085496717980590253),(1773,130303873360038),(1774,70729023428980979902275750),(1775,128655344132265),(1776,111225898316026438285582384),(1777,111225640025577860217970735),(1778,132503232192657),(1779,65289410570967669760229521),(1780,1121528814205984944),(1781,9664471119),(1782,13825605729),(1783,136905372336297),(1784,132506721837225),(1785,9335174030110500815065),(1786,1139544860908757149),(1787,11806479223652350337056),(1788,1117024664621359272),(1789,16108036313),(1791,1094503917571219657),(1792,9298276039463032750258),(1793,73146875099735434166681735),(1794,132506721837201),(1795,13208386729564038815782),(1796,128106460790951),(1797,1085471426126151848),(1798,1134986279256858703),(1799,1135020365459718241),(1800,927827294809759772),(1801,8744810635517526139046),(1802,106115154411688),(1803,12953510060),(1805,9298194954321929101383),(1806,8892384588107202551974),(1807,15385147569556775731260),(1808,106113677533263),(1809,792729752087707787),(1810,9150666051479267508390),(1811,1116971880479072335),(1812,111830250545370408986271794),(1813,106113677393936),(1815,9298276032309361516649),(1817,1695834),(1818,8707921672960638042284),(1819,824254950284607626),(1820,932341339932188806),(1821,9298240006267967209642),(1822,13355924648408021327914),(1823,9150670528137773056152),(1824,139104395591853),(1825,981870491076845706),(1826,1049431082355728518),(1827,1067447680156934282),(1828,7637744776267170939016),(1829,132502896615595),(1830,846779546229465235),(1831,8633923006042299809964),(1832,15034073232),(1833,1139543211641249949),(1834,132504641470633),(1835,76473708765689468830515373),(1836,1139541010403442861),(1837,842273747646120104),(1838,9298249016208954138736),(1840,8043694750228364476572),(1841,108203325485551235583762502),(1842,13872528070710125273191),(1843,1058449279075877039),(1844,1089995916138832007),(1845,1094498966211616915),(1846,8670811983992216232071),(1847,129758144053323),(1848,106115154477228),(1849,34155253812943813756747825),(1850,788210208870621322),(1851,15033032721),(1852,12987516704582974242848),(1853,120409073868828),(1854,1837530776011923528),(1855,103367622207080622914215958),(1856,8154424767462272884882),(1857,8634121186418619629703),(1858,842270998598623371),(1859,824254950485901447),(1860,851276548451647627),(1861,8670987630975357599883),(1862,626472622208523650349258932401),(1863,9298240006267967250602),(1864,69823804974949733793865862),(1865,8389369885),(1866,563016481593065532),(1867,8458366497383761163934009743867930),(1868,601692661014597148005957599258),(1869,132506654736553),(1870,132506654875817),(1871,16309346410),(1872,8080516174183870578843),(1873,113256610586695),(1874,76170591646349908922605655),(1875,15503081578),(1876,8892123347439554625596),(1877,102816082657450),(1878,136901480054956),(1879,16711606444),(1880,1139513522210095258),(1881,576504187979350030),(1882,846779546028318867),(1883,14429143118),(1884,8486430115490425069607),(1885,8486484121854260568154),(1886,8633913996085943459883),(1887,1139544861982597307),(1888,75264524642109965081100456),(1889,96768767647783),(1890,544755279439118145865691332752),(1891,70729023428980979902242951),(1892,85768014356507),(1893,3431472739662302363654),(1894,28455182449),(1895,797233352721899662),(1896,1139544311555645621),(1897,1360181098931675174),(1898,851276548451680422),(1899,96718788444595699669393440),(1900,1135039063398908045),(1901,1080969475564880044),(1902,136355549028417),(1903,109412398870107956040917039),(1904,837769598330101899),(1905,594269253716565678909459382412),(1906,869298093920878737),(1907,1013416031648342161),(1908,136901278662809),(1909,16711516313),(1910,1099011913835569335),(1911,869298093786661009),(1912,1067480117562171565),(1913,1067448230181216398),(1914,9150666051479267508263),(1915,792729753027199111),(1916,1824026575072108616),(1917,98967926202513),(1918,37782510950181813489213480),(1919,1040455772629491847),(1920,15053088161831360036940),(1921,846779546430816403),(1922,74962256293718159898493070),(1923,15089999635786899030056),(1924,824257699600760999),(1925,842259452384067718),(1926,34457559077345613054541851),(1927,7627097173532180577970737516093488),(1929,1058442681200525451),(1930,563012083009732650),(1931,8523413693231168536719),(1932,824255500577259655),(1934,9187573052624927580329),(1935,8892389117549044465840),(1936,132506923163821),(1937,1121520017038639257),(1938,8892366571509669748870),(1939,8892366571509669814442),(1940,8966135553199758000274),(1941,1035927981732978822),(1942,1396207697397170198),(1943,73446855664506345412321306),(1944,869298644012302493),(1945,106114617417881),(1946,579425760714622238660811366566),(1947,544755279439158684859608834192),(1948,132506654941360),(1949,9335137998015349260457),(1950,8523413689380864647334),(1951,132504641470601),(1952,1013430876128936089),(1953,9335137999113585819817),(1954,1013430876934217881),(1955,136905372541104),(1956,1139547611231649980),(1957,4722884429816101527578),(1958,299615645535516606649866469382),(1959,4612194960923368480800),(1960,132505983983792),(1961,132506923311277),(1962,136902151078056),(1963,114852675792886372848328764),(1964,9335174031210683621558),(1965,950361788171845811),(1966,8892199941622260301977),(1967,1085473625686147225),(1968,1085491218207965337),(1969,73450914551752541345202310),(1970,132506990272657),(1971,129206173704365),(1972,11585037196439035723823),(1973,6494033124652764766350),(1974,16980476085),(1975,13651108587333000773682),(1977,1139543212647915689),(1978,931043344366755122988932988980),(1979,508942496047685664),(1980,139104396075057),(1981,1085494515870335148),(1982,76473745650166568704188588),(1983,132506990280873),(1984,1085495617529675945),(1985,626470808782878217314353496270),(1986,138553095626845),(1987,9298276025712023183453),(1988,1134960438518939680),(1989,12282331289),(1990,13651113095329869389874),(1992,134154512908402),(1993,4612231007314721300512),(1994,792729752825905286),(1996,130304678666394),(1997,1085470326346064026),(1998,932341891634348167),(1999,3288653839),(2000,113813010628679),(2001,4722884447410435317786),(2002,8928800643011368902682),(2003,1058458625931436205),(2004,563003284097597469),(2005,1080992560543703119),(2007,788222853254332551),(2008,9187573052623585460403),(2009,1121528813870096557),(2010,1121528812594897041),(2011,932341341542989959),(2012,136905372475561),(2014,995398333932773533),(2015,15200693613226256236561),(2016,576496489585704977),(2017,1080987064529297504),(2018,4722929496601251242044),(2019,788225053955334286),(2020,842269349196734606),(2021,1135020364117450849),(2022,1135039061318140001),(2023,83568722632727),(2024,1085496717980688557),(2025,824254950418817166),(2026,100617059377294),(2027,139104395567249),(2029,576527280542326871),(2030,139104060137653),(2034,1121528814205477009),(2035,1139547606465912911),(2038,1062962773569437793),(2039,1139543211641364653),(2041,76471494642924289358757920),(2043,9187564045972006076561),(2045,76471494642924289358749728),(2046,9298239996914467348573),(2047,9298140877039728304144),(2048,134702188167317),(2050,981870491076804751),(2051,539795055620571132753408524424),(2052,1135012669683662880),(2053,139104933027954),(2054,1139547599284871215),(2055,105561706692640),(2057,15033565263),(2058,9298276019663165644832),(2059,576496490391011357),(2060,806214706070511642),(2061,139104932995217),(2062,79169199677487),(2063,8892109854235006476430),(2064,8892393598604857933968),(2065,1085497268139008167),(2066,15034146960),(2067,73450877464594764864536748),(2069,576514084724908058),(2070,6383294111765278867592),(2071,842268248611438731),(2074,119857237680263),(2075,6899861494274374975636),(2076,73450914358082910672863366),(2077,134702188298408),(2078,119859250946183),(2079,8707655931444491026493),(2081,66498483964537087903039633),(2082,139101979648157),(2083,38219726978965011892785803203463151766),(2084,72844680538322125060374682),(2085,9335147005211651268781),(2086,9335174031210683146397),(2087,1139543208956919976),(2088,576522879072854048),(2089,544997681681260576),(2090,132506654679185),(2091,132504641413265),(2093,76473229028716674622398602),(2094,737358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088325,get4 s2088325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a19fc1db1265 0x4172025c25d0096 0x13b441f85a51372 0x210c0258fb30c56) (w 0x894116823504ba 0xcec3e989031dd6 0x20c442486cf1072 0x94c12e8a408097)) (q (w 0x275c52182358b4a 0x1b9c3dd804b108e 0x12e36788491072 0x20bc02582fb0dd5) (w 0x12e06b800f1072 0x107e46a85111161 0x16c61bd822b02b1 0x12c06b900d0b15))) (q (q (w 0x8d44eb404b905e 0x1b9c39e87bb070a 0xcec42386cf0d76 0x162e0348008846b) (w 0x390231fcc591081 0x12c11a46eb844a 0x12e06b8839105e 0x35e2f6821f1c69)) (q (w 0x193432780c91275 0x19347ad864e846b 0x28844f18a2e9267 0x20dc2aa883b0fa6) (w 0x974421863f0ab2 0x1cf419d838504a6 0x210231fc6cf0d76 0x18bc2fa8601145e)))) (q (q (q (w 0x20ec129825d1086 0x211c25c868693c7 0x16143ae8d9d08a2 0x20fc36d89bf0ae6) (w 0x2a1c279879f016a 0x15c432b850b170e 0x17840d286b30d6e 0x33dc03e807f0bea)) (q (w 0x7c44968a2f07ca 0x248c3b983171082 0x1b9c3dd86bb0e22 0x2f8a228c7d31442) (w 0x2e1c3178de50cea 0x180435986b71bda 0x258c40b84511a66 0x2884243863f13c6))) (q (q (w 0x1b3c2aa883b0fa6 0x27a2228c559106e 0x1a9c2fa825304ba 0x21241a186e70f8a) (w 0x290c36785551f0a 0x20bc02584511092 0x48436c400f801e 0x11465df83308097)) (q (w 0x17842ed81eb0bea 0x260a2c2c5710b02 0x17b231fcd3f06ce 0x3c41e475d845a) (w 0x12e08f804a801f 0x1422007c00f1069 0x2b2c20749e3888a 0x290e1cc8c889483))))) (q (q (q (q (w 0x1ada564c1a51ad5 0x277c1924b8989f2 0x344c44349df8c86 0x2f860f189f6977f) (w 0x37b2601c1ad1c0d 0x1b2c4214c358312 0x323e67c88329877 0x68a673c3711cad)) (q (w 0x1b044244cff86b6 0x1f5a694c83d1a27 0x34b640b88330a26 0x364269fcd8f112d) (w 0x3d726a8cdab0aaa 0x35ae17e817f06e6 0x45a6c7cb250729 0x97c4214dab8046))) (q (q (w 0x37f6388823f04bf 0x386616382d50c9d 0xbf4716cc510345 0x3c61a800f0606) (w 0x1b2c36088da986b 0x30d661a85f09c63 0x397e43a81f1119d 0x68a4bac9750729)) (q (w 0x30d441e4f1184fa 0x5b60b687dc986b 0x1a9c4328f4b11bd 0x7ac1ef85ef0bea) (w 0x1dcc7648c7709e6 0x237e37387c51246 0x17c04b80150159 0x3c6e11589d30152)))) (q (q (q (w 0x68a7adc4370ff1 0x296c7054f5d96ea 0x5b480a4f718312 0x20e418382fd1e62) (w 0x30d42ac8c411ee2 0x3c1c6883d001e 0x205c76489da871b 0x212471988411066)) (q (w 0xdac7c7c9cf1086 0x20bc1c685571882 0x413a1c6cc35001e 0x340c4124f9785fa) (w 0x21046c188450a26 0x19d42c0883b16ce 0x1adc35a85f50c4e 0x12bc541850b0346))) (q (q (w 0x20bc3e98a21108e 0x5b42ab85591072 0xa2413f8d6b133a 0x3c6c5838d1f2e) (w 0x4052681c83d186a 0x20e41ca830702c6 0x360e5a28d6b8ab2 0x30d40078d03107a)) (q (w 0x28cc7ed4d03871a 0x3e5e0d188470452 0xc1c0b18ffb108d 0xbf47cb4fad872a) (w 0x3ece0078fad060e 0x30d42ac88391876 0x30ee41e8d03071a 0x3f6c6f082590f15)))))) (q (q (q (q (q (w 0x211c2fb8edf042a 0x20cc42181a31092 0x1f4c51089cb1082 0xe5418382531c62) (w 0x20e47c782fd02fe 0x30ec41e85570ab2 0x3c417838d1a06 0x2d1462c4215986a)) (q (w 0xe3617e8f3084b3 0x10fc253804f07d5 0x205c69687dd0876 0x106c0b68a831c66) (w 0x3dc2027c9230dea 0x175402743eb8512 0x20e41c689cf1a26 0x155c1f5833b0ab2))) (q (q (w 0x3c61a821504b2 0x9646c1404f907a 0x13c61a800f042a 0x3104007404f907a) (w 0x20f47cb839484b3 0xe364cf85591072 0x267c2ac8fad1071 0xbf4183838d0726)) (q (w 0x3c61a804f04b2 0x9f447f4259907a 0xfae41e838d8346 0xbf40bf8f31072a) (w 0x237a21dc04f001e 0x20cc4248ec91e5e 0x13c10a8e311c66 0x155c12c843b139e)))) (q (q (q (w 0x85641e833b186a 0x20f46b582fd07d5 0x30d40278259042a 0x2dd44ac404f801e) (w 0xa240b6421582fe 0x144c2578fad1506 0xd7c7198817108e 0x13c61a82151b16)) (q (w 0x3c6c5899d001e 0x20f461a85591072 0xd7c7d98838842b 0x30d4183899f0ab2) (w 0x85610a800f009e 0x9660d086751b3d 0x3d7a10ac2151079 0x13c10a8cd51d4a))) (q (q (w 0x30d42ac8839001e 0x3a941c6839487d7 0x8540278cd505fa 0x156441c83eb001e) (w 0xd6c777404f986a 0xc0c027883c842b 0x144c40b404f801e 0xbcc027438d9c66)) (q (w 0x2604098400f801e 0x405441c404f8666 0x5d444343eb8ab2 0x5d43fe443b9022) (w 0x9f41418e14887f 0x211a37ac183072a 0x1ff425882f51fe6 0x1574119800f1072))))) (q (q (q (q (w 0x20e246fc3730ab2 0x77c17582f51f2e 0xdcc46f8163072a 0xe3461e48df8ab2) (w 0x8cc00788390ffa 0xe362ae88df0ab2 0x2d163fe8169102d 0x8cc00788df071a)) (q (w 0x39021c6c8350aba 0x130c44e48df84fe 0x239c2198c35900a 0x68c1b88ff29877) (w 0x211c26182f105d6 0x210a66ac7fd05ea 0x3c66a4d039c42 0x3c5a2855d0466))) (q (q (w 0x285266ac55d0466 0x60c7774d138306 0x35ae26188769a5b 0x237e69688df1429) (w 0x10d43fb84c30fb1 0x68a6c1c565186a 0xdcc17582f111be 0xe361c6883519aa)) (q (w 0x1f7246fc0bb01b5 0x10d466ac1a31a5a 0x34b669681a29c43 0x13b42b284351ffe) (w 0x3b7e1f588369d4b 0x3b7e76f88fd1d49 0x3cbe40a84c311c1 0x246c2ac8e211869)))) (q (q (q (w 0x1574119800f1dbe 0x2a0a76fc2f505d6 0x3cc6276855d139e 0x1a9a6b5cd6b1001) (w 0xf9423781ed16e2 0x31dc3e283cf0866 0x1b9c3eb902b1f8a 0x30d46b58ec90692)) (q (w 0x246c6be8f2f0ab2 0x15744e78233001e 0x3b7c79881ed89da 0x3adc4474b7185ea) (w 0x41741758e209ad7 0x15546bf4d7d96e2 0x2122710c55d1236 0x148444f4dbd9b7a))) (q (q (w 0x36f42b24eb7903e 0x38846be88fd1dbf 0x1574119800f16e2 0x335440b4b7185ea) (w 0x2dc43fe816902e6 0x1574119800f05d6 0x15942888e0e96e3 0x35466a88d6a99ab)) (q (w 0x10cc46d8521104d 0x12c43fe45219d6e 0x11047fe4d6b9072 0x159450a85571ffe) (w 0x2dc61788b709afb 0x383e6c185111e5d 0x3ade40a84b11155 0x4ac199878d2091))))))) (q (q (q (q (q (q (w 0x35442438d1d0ab6 0xbd4175855d1afa 0x1e346968dbc8f1b 0x8cc0078e210aca) (w 0xbd41758b710aba 0x33567078cd48f1b 0x28e42888ea5113d 0x39148034d1d8aca)) (q (w 0x88c117903519a2 0x2e8431781a31f32 0x30d421988e71e22 0x13b466a8d1d0dea) (w 0x1574119800f0f1a 0xfac17a82eb16e2 0x211a1f5c8fd05ea 0xbc41f546f5992a))) (q (q (w 0x5cc13e87dc87d7 0xbac17887fd0346 0x3c1f58163072a 0x17c21f5c55d0466) (w 0x388476f478d8c5e 0x239e2ae8233001e 0x239c51c81ed0ac9 0xbd467f836b11fa)) (q (w 0x2d120f6c3eb05d6 0x8cc00781ed06d6 0x15920f6c3eb0aba 0x23f41f5c55d1876) (w 0x1f740b987fc91cf 0x7b617881ec91fb 0x2dc6448807b0fd5 0x30ee4028169103d)))) (q (q (q (w 0x10cc4088169104d 0x7b441a41699876 0x120406d41ed871a 0x339a1c6c15702ba) (w 0xd6c60c4c3b8342 0x325600e8a689833 0x3ffc45c8d7f1b2d 0x57a66acd8319aa)) (q (w 0x13a2673c36f00da 0x1a405444e98306 0x236c54088d699ff 0x21e40f888d49a3b) (w 0x271e15289c69a5b 0x367a68ecd1d11b1 0xdc43354c819902 0x16c02a80a68cd7))) (q (q (w 0x2e64178836a9aa3 0x360e1c081ec9afb 0x235c4678e5d0235 0x365e2fb8ac68237) (w 0x21ae40084b110d5 0x2a0a30bcef30c2d 0x2d7c45b416982d2 0x21dc470882b11ba)) (q (w 0x23761b789ac9057 0x391a4d6c1e91c89 0x8bc76c4e0f845e 0x1f7e11987de9c8b) (w 0x40ba723c54f1079 0xb346da4e5d8252 0x30ee6c58c3a9d4b 0x3782726c0c11c99))))) (q (q (q (q (w 0x397482d4de18d8a 0x395e0d08e569db3 0x3f1239cc6cd0e71 0x140419a4edf8d82) (w 0x16162ea85848a03 0x3d5a2fec6cd0bf9 0x1b245a04ef38d82 0x236408d88c69e63)) (q (w 0x1fac28987da8237 0x83a490c9210882 0x17dc45e4f57843a 0x3dc659286309ebf) (w 0xcba751cea3107d 0x38ba197c119052a 0x3852717c90b1502 0x276a7c7c39504fe))) (q (q (w 0x8b471d49db823a 0x229425b880e9c77 0x24744fb83949f2f 0x23da7d6c2eb06be) (w 0x26123d2cde10f4a 0xabc00449858366 0x3ece0e08e249bc3 0x23264858e2f1191)) (q (w 0x10230dc61b0c5d 0x146c4144e2f9e7e 0x1a8c6cc86a70d46 0x36660b6883c9053) (w 0x68a464c8c91a39 0x12bc4554d1d94b6 0xdbc4b34f3f9186 0x38027ddc1a312cf)))) (q (q (q (w 0x3f16158857d138e 0x1dac1908b4b190d 0x146c4ed4fd98e4a 0x20cc42088171076) (w 0x13a40d149db9086 0x3f7e0c789509fb7 0x1f727f0c66b0345 0x3c443fe881702ca)) (q (w 0x37766ee824a82cb 0x195c35b85f50f49 0x3c4648288388f4b 0x16aa7f1c9691ce1) (w 0x3b2441d45ab8cba 0x25f6175897c9fd3 0x3a347d6c2f11f59 0x3a36175835f072a))) (q (q (w 0x172777c3711ddd 0x20c7894feb8366 0x3fc603780ac9e27 0x8ea7fac43f1069) (w 0x295c5344d179a2e 0x33fe0418cfe94af 0x68a7fcc5130ec5 0xd8c1b3805b1452)) (q (w 0xac4102891d0672 0x7ac19d870a9ff7 0xcca385c3390666 0x8241fb4ffd9bc2) (w 0x400e22a865087ef 0x302a803c17d02ad 0x3c2653e80c31e12 0x34c2806c44b10fd)))))) (q (q (q (q (q (w 0xd041c350119e16 0x65c08b50158e66 0x40be0418066a053 0x21027b7c44b1edd) (w 0xe7a818c837150e 0x9d47f54b27964e 0x9d40d9824a9fd7 0x1b9c39987a6a067)) (q (w 0x410613a8e548f4f 0x21ea65ac2cb1969 0x29c41ee50499ac2 0x66476250598b92) (w 0x39ae0628e6a9d8b 0x5de0bb81750fb1 0x1f664208c7d106d 0x3b7a82dc83b1f0a))) (q (q (w 0x4a4808505f8686 0x152c2a250119a62 0x33fe13d8cfea0c3 0x2bc24e6c2951399) (w 0x1e9435a4af1838a 0x418e47688428f4b 0x93c12881df1a89 0x419e30881a2a0cb)) (q (w 0x280c18a820f1acd 0x276e4ed8848a0d3 0x2c461cc86071621 0x110a835c2050671) (w 0x19cc801506d880e 0x41be22f8654a007 0xa3405350718566 0x41d61e983c2a0e7)))) (q (q (q (w 0xcec1a98e7b0665 0x41de7e788389cf7 0x41e620684130bd5 0x193a83dc3531489) (w 0x2fca83eca7914a6 0x75c6f7507f8b72 0x3b0676085b90b36 0x33ee3368cfb1e91)) (q (w 0x420623a847f0ca5 0x372841c2051965 0x2c22842c117059e 0x1af446d50878c02) (w 0x1afc46c50898d8a 0x350c421508b8d7a 0x4236818883a9a87 0x5cc541508f888a))) (q (q (w 0x224c3f38805186a 0x1f9e47e883c82e7 0x23f641a834316b9 0x230a848ca151179) (w 0x3b246374fcd9f9a 0xd24637509387ca 0x291284ac3e5023a 0x1f142ef8c7d0636)) (q (w 0x248c3738a210ee6 0xf942fb86bf1d9a 0x3b36219843a8637 0x3a6284bc43310dd) (w 0x7c48494e99a032 0xe641cd8544a033 0x42663388af4a127 0x1fb284dc445150d))))) (q (q (q (q (w 0x5de0bb880b02e2 0x154423b8b3d11f9 0x23f623b88fc8fdb 0x23f284ec253179d) (w 0x6b468c48fd8aa2 0x427e2858ea89a33 0x427a484c0871211 0x20f47fa800f04f6)) (q (w 0x154447e87ed08ee 0x9ec00747ed8686 0x1fb63f6883491fb 0x2ef42bd841320c1) (w 0x10bc64e8666a0c3 0x1e0c39e846f0856 0x2ac2333c6bb1dbe 0x2ac6318862f0b8e))) (q (q (w 0x10ac82d811f1709 0x1e0c4c6846b097e 0x142c41b8ab9211a 0x11ae423883d0c6a) (w 0x68c84fc2fd0fcd 0x3a741b588dd1732 0x2f42850c1630a92 0x2f462be908d0a96)) (q (w 0x11ae285846b2142 0x2a4c850c27f16b5 0x2d3c2be854b0a8a 0x1fb42a8848708d6) (w 0x11ac360883c88d7 0x16b4783446b8aa2 0x35f42bc86a71062 0x1bfc332817f0bea)))) (q (q (q (w 0x17fc3fe8a4b0fba 0x10ac21a874912f2 0x187c3c184b90986 0x2ae44b8883f0baa) (w 0x211c21787d10f7e 0x17fe2098a4a8b5b 0x2e641ca8b470fcd 0x17d47bf4b4782c6)) (q (w 0xcec1b586a7050a 0x2ae44b885ad168e 0x424c2a486350a16 0x20f423590610fda) (w 0x2ac21b5c8370aa2 0x1fb41b590a105fe 0x3d9c549436b88d6 0xa2452d446b881a))) (q (q (w 0x1fb62a8883c8b5b 0x2b121b5c36b0d82 0x330a5a3c0050182 0xa240c18633060e) (w 0x36446bec4150826 0xdac41d4d918a8a 0x2d1c49d436b9092 0x11d423f865105ea)) (q (w 0xd2408e8e989277 0x3c1e7d588bc9d33 0x2302850c31b1085 0x10cc4564ca7994e) (w 0x429622f82b6a147 0xdac853c5511a49 0x25c421885fc86d7 0x42a635d8ab90e7a)))))))) (q (q (q (q (q (q (q (w 0x24c26a3cd47110d 0x1b0c44349318182 0x105466150ab8d7e 0x1a5c2c8864ca15b) (w 0x36ce6d98842a15f 0x4292858c1831a1d 0xbd4326864f05fe 0x25946c18830a14b)) (q (w 0x42ce41f883d04be 0x238285ac4331185 0x3d7c45f50b7a112 0x42e621988c09ebf) (w 0x2a6285dc5f7145d 0x426c57f50bd87ca 0x3b2463e8840a137 0x20dc41d8ab9131a))) (q (q (w 0x265c76e8886a17f 0x3b765698804932f 0x47441384331045 0x209e55c898d18fa) (w 0x1f62860cd311079 0x431655c90c3931a 0x431e4d3850b1d92 0x431a864c27b049d)) (q (w 0x3b5435950c78aa2 0xba43238ef1127a 0xbdc0e08fb30346 0x154400782ed01e6) (w 0x20d479888469dab 0x16ec31890cb84a6 0xdac2198843170e 0x154441e8837218e)))) (q (q (q (w 0x433e13d8f38a19b 0x78c0d182810fb9 0x1aa433a862f0c52 0x423442184450c9a) (w 0x43342be8433086a 0xdac2858837107a 0x962866c551134e 0x9b413981a306ea)) (q (w 0x2403480830146 0x111425180ed01e2 0x58c1d990cf211a 0x3fd401c800f2182) (w 0x154459e89a7107a 0x34c0768116a1a3 0xed41368f94a1a7 0xbdc25181a31aae))) (q (q (w 0x19d48698ce301e6 0x4234222864d0caa 0x3c01c90d10afa 0x142c41e8ff5170e) (w 0x58c4d3831706d6 0x154486690c1167a 0x2e9c2a34f959076 0x43365de857b0826)) (q (w 0x292a621c3991885 0x435662190d18c02 0x157486685f10aba 0x432c62c50d786d6) (w 0x19d40d150cb8be2 0x3e5486587eca1b3 0x2c3c41150cb86d6 0x436e12e8384961f))))) (q (q (q (q (w 0x17c486ec6011ec9 0x2cf43f68ff5001e 0xdac7ca90cb0aa2 0x1b2c36788869f2b) (w 0x2e1c2e28d24a197 0x3f6436689f8a1bf 0x208c45f8ec90682 0x27e686088ad1102)) (q (w 0x24c624f89310ef1 0x89449e824b001d 0x33cc16683790616 0x164c2c884a308ea) (w 0x128a870c551046a 0x42b450a50afa15e 0x151c6798379044a 0xbec0ca90af08ea))) (q (q (w 0x16e44fc90e105de 0x19b453c86970a16 0x27e62a883171262 0xb140d182251525) (w 0x2e9c327854719e6 0x310c4fc857d0b9e 0x27e62a8866d14f2 0x3fd469086e11a55)) (q (w 0x20f486581ed1086 0x320412585f5105e 0xbec1bb893d0d66 0x8d417182c50346) (w 0x17142df857d0c9e 0x29e418b89f9170e 0x3e5433686970b4a 0x411a370c55106d6)))) (q (q (q (w 0x68c4e9840d149e 0x173c3008d9d1eda 0x19b453c8c43219a 0x3fd441e49f98aa2) (w 0x1b8486f89f8949f 0x19b434b85511262 0x1b861b583171f2a 0x267c41b88271081)) (q (w 0x210a4fcc83b104f 0x22f2695c8470d8a 0x20bc0f888510d8e 0x2b7c41f4f95862e) (w 0x389e3628e26a08f 0x42fa856ce130c55 0x42fe2a8850b133a 0xdac85f90cd21a1))) (q (q (w 0x25ea85fc5511886 0x437e17e90d192d2 0x42fc4fc90d71079 0x19424fcc5510a16) (w 0x68c33a82c5211e 0x142c13c8e411b0a 0x361618b836b0dc2 0x314c847c6a90ca1)) (q (w 0x8c07c81c70182 0x16ec1d984a30b42 0x128a870c551001e 0x195435480c1173e) (w 0x43842be864d19c6 0x11148184b9f970e 0xdac2858d85173e 0x267418b89f90dc2)))))) (q (q (q (q (q (w 0x1f9a5cfc83b0aa2 0xfac6c2c1631dca 0x5fc8685031933e 0x20f4373877d2062) (w 0x298a818c99f06e6 0x40c400790b1a162 0x142c5cf837304b2 0xdac37089f90aa2)) (q (w 0xa1413f90d8973f 0x429c3008c590d66 0x27e45cf836b06e6 0x3b241904b9f8dc2) (w 0x429e0f6883ca063 0xbac82750d1905e 0x429a827c2f104f2 0x20bc2a890a78702))) (q (q (w 0xdac3708b9f209e 0x343a827c551133a 0x43441b58373175e 0x1b845cf89f90702) (w 0x27e62a8904f133e 0xe7c23a89310945 0x15f420985bf0b22 0x68c620866b1b3a)) (q (w 0x1a5c53c90a505fe 0xc5c37089f90cda 0x132c4aa459186d6 0x158e2b1887a8997) (w 0x19ae62190cd0bfd 0x221a370cedd10f5 0x2abc5674925924a 0x4741a08445121a)))) (q (q (q (w 0x208c45f8b0f1176 0x24c64cb88c11102 0x23c421d84330dc1 0x24c221dc4a51506) (w 0x431c866866b21ae 0x151c252836b0a16 0x20ec2c8856708f6 0x94c1c588348cd7)) (q (w 0x1e1439e843b1ea2 0x12944d38ff50aca 0x19ac2a188f1107a 0x142c1b585910ace) (w 0x1644265883c8877 0x3b243ec44cb86d6 0x42fc2ae88268cd7 0x1f9a413c4cb0a16))) (q (q (w 0x2a0c0b189319732 0x15741b984a50a16 0x132c2ae8591133a 0x23c421d836b104e) (w 0x1644413836b0a86 0x132a21dc4cb0be2 0x17c2413c43b21ae 0x10ec41385431786)) (q (w 0x20ec2c8836b0996 0x132e24a86508877 0x1dd43728321052a 0x22f4411811d18fa) (w 0x209e33684cd1126 0x432c2b28ecd0ac5 0x40c45a584f08ac7 0x1dac3c286e51d92))))) (q (q (q (q (w 0x2c542b149978efa 0x125432689970afa 0x151c20984d3094a 0x11ec679833b104e) (w 0x164421d84cd0cda 0x2d6a413c50b06d6 0x33cc41389f986e2 0x13341b5866d08f6)) (q (w 0x2e1c41d85910876 0x164421d84cf06d6 0x1944575872c904f 0x68c0f582c70646) (w 0x24fc2e385ef13a6 0x1cb608e833b0cda 0x22fc53f8e730711 0x4fc06780d10e5a))) (q (q (w 0x59c7ec87330de2 0x202c4118881023a 0x134c33684cd1126 0xb1c26540cf8676) (w 0x24fc2e389d30346 0x265c2b140d18cda 0x19b425280cf01a2 0x3492067c33b09a6)) (q (w 0x20ec26680cf1b16 0x151c2008413081a 0x209c336847b19e6 0x10ec266850b06d6) (w 0x10ec2678b870b22 0x2232067c36b0b22 0x3464c888e10d92 0x42f209fc5510a91)))) (q (q (q (w 0x59c40b436b8ae2 0x21ea21dc8350ffa 0x195c66544cf9492 0x2ae46cb8a871462) (w 0x33c419454987ca 0x11141b5864c8ac7 0x212435e884686d7 0x1bc684590b68b23)) (q (w 0x21044218549106d 0x212436188348e5b 0x22e4361887e9047 0x226435f86a0904f) (w 0x1afc42149919552 0x292603d8d18932f 0xcd453fc2ab1a89 0x2abe0a2814f1f7a))) (q (q (w 0x2a7e54f85bd1ae2 0x1b82575cbc518d9 0xcca370c893186a 0x394253fc33514fe) (w 0x12e47864b0f8aa2 0x2e7e423908d20b6 0x1942620c1c31951 0x174193800908be)) (q (w 0x68c636c1b7199a 0x2bac1b2836114be 0xd9454a8de9129a 0x9ec620894d15d6) (w 0x2c3e09f8563161e 0x2e7a654c92f163d 0x10bc5418ab9131a 0x111457c4b9f8856))))))) (q (q (q (q (q (q (w 0x2be61f28a870842 0x18d42438b9f106d 0x142c2a88477107a 0x71407b8a689997) (w 0x307c0308f0a9ae3 0x2d3c6654de9923a 0x1fb40078ff49997 0x2c3e5878ccb0aa2)) (q (w 0x142c58780d117a1 0x2a4c13d8d3497a3 0x21a42a8854510de 0x2c3c2be854b019e) (w 0x15146ea8a929997 0x152c6658cc90aa2 0x332e5e88b0f0afa 0x312433384bb16e5))) (q (q (w 0x25c41e788d5101e 0x199e55c8a83150e 0x224c43d862d1009 0x37940cc838c96e7) (w 0x31f432a8119168e 0x263425284450676 0x2ae454186670f96 0x11dc2be861f0c6a)) (q (w 0x2dcc41e884104a6 0x3c317883504a6 0x424c66486850a16 0x151420a84130802) (w 0x4fc5e885630aa2 0x332c587857d0a96 0x3f947da81a28ccf 0x104c6648667167a)))) (q (q (q (w 0x2f442b185510a8a 0x20ec587857d0a96 0x13a454f89668ccf 0x15f41628e9d0346) (w 0x11d423f854b0ca2 0x9e42a88a930a8a 0x17e42ed4a9f819e 0x11a42a58b850ae2)) (q (w 0x2d41448a930a8a 0x28c463e842f1a6e 0x21bc5448ab9131a 0x18d428584870aa2) (w 0x21a443983e50cce 0x21dc06788790d7a 0xaac0d145f9819e 0x307c1894a899c9e))) (q (q (w 0x3c54488dd028a 0x2c3e1ae8e9d0aa2 0x26344af891909e1 0x20bc6888ab90fa6) (w 0x104c31782530512 0x11142a883b70a8a 0x2c3c2be854b15fe 0x2a7c28585f906ba)) (q (w 0x39422fcc13f0cce 0x152c2a885451afa 0x4fc2fc8b4f0afa 0x2abc1ca45f98cce) (w 0xd7474e8b0f04f2 0x154454985449233 0x2dc44b24a9f84f2 0x104c31782530512))))) (q (q (q (q (w 0x3f1442c85510a8a 0x22bc2a58a9f109a 0x22dc35e89190afa 0x33c2fc886d1172) (w 0x22b2426c13f0cce 0x15f42a585511b22 0x17e4448884d169e 0x425a2fcc13f0cce)) (q (w 0x199e43488750aa2 0x2136199898d1619 0x3a0c00e8c3f0ba5 0x24661de81c30946) (w 0x2a7e5e28f0b15d5 0x21c0f5879d2121 0x192c2e98c3f0662 0x70c48c8e83088a))) (q (q (w 0x31b248cc571153e 0x68c72882731882 0x24641b0836514be 0x246633388370a16) (w 0x70c7418c831881 0x68c1398c6c95d7 0x2a7c1b0836514be 0x199c728891915d6)) (q (w 0x152c5c98afe9233 0x152445f49199232 0x2e7a575c8c3117a 0x18d441b8aeb1fea) (w 0x2bae243800f01a2 0x6ec586c49f14d1 0x142c5754b0f9dda 0x17e42a890931232)))) (q (q (q (w 0x3eaa48cc0cf027e 0x425c43a4aeb950e 0x279c5224b7190d2 0x230c45e88bf217a) (w 0x9941f4870693cf 0xe2c54c85dd06a2 0x1cf43e68c9d070e 0x5d42b287850efa)) (q (w 0x225c5548899100a 0x11dc449889f10f6 0x17046a2825084cb 0x70c25185a1003a) (w 0x32c0044707877a 0x191c6b484a1040a 0x6dc2e08a790b42 0x5340a983650346))) (q (q (w 0x54e6108707153e 0x227c44b8aa90bb9 0x1c1c3ce8f068e0f 0x7ac27887711442) (w 0x15c419983310232 0x192c3228a7913ba 0x15442858153088a 0x1c1e6f58ce482a7)) (q (w 0x68c0fc823104da 0x2a7c0e18e830b82 0x1e760db8bd28ee3 0x68c1b2877104c9) (w 0x104c20a8c210f3a 0x134c5f784950932 0x8cc2b88153094a 0x54e285855116e2)))))) (q (q (q (q (q (w 0x9961de81c30b45 0x2a7c1b28c470345 0x2dc40a98cc904ca 0x24642a885f9019e) (w 0x2ed46904153827e 0x21ec44c880502ea 0x1e6469041759126 0x22f444088bf217a)) (q (w 0x348446747719186 0x1f343ccce3d110a 0x15943c2877d0e7a 0xe340f581630ee2) (w 0x11dc0048129066a 0x210a3b8c4a50ae2 0x20164248841217a 0x2a660a280a52025))) (q (q (w 0x2aa653c81a10615 0x5d25b9cf5f1185 0x15c8578771094a 0x3e4155864b0c8e) (w 0x2ce419983350012 0x1dc623b8de9129a 0x8c2d085c10615 0x35c41de8c210946)) (q (w 0x2e1600780cf16e2 0x192c3228aa91c9d 0x2dc46b8800f170a 0x31f47d54aa9819e) (w 0xcd40f58798970b 0x1dac3e68b850232 0x15943c2877d0e7a 0x12940ba883d1fea)))) (q (q (q (w 0x3c41787711552 0x54c2b88b7108ee 0x17e409f89190aa2 0x35923b8c50b019e) (w 0x3fd43ef8d110e16 0x279c58f833913c2 0x20dc3238edb03ca 0x20bc23b800f14f2)) (q (w 0x142c067857116e2 0x1e660ec85a08e17 0x53419d870b0932 0xd840d185c1029e) (w 0x15445b8877106ca 0x246406785f9027e 0x39740d1414d82a6 0x1dc64a68ca88e17))) (q (q (w 0x128c3248a99163d 0x20dc83e80230032 0xef46b88cfd0b46 0x2ba4385877116e2) (w 0x2dc46648415001e 0x342c0ba47718aa2 0x11dc26984a5105e 0x15143b885510a16)) (q (w 0x15440a9814d0a96 0x17e409f80cf1232 0x152443a414d9076 0x1bc4434887310f2) (w 0x27d40ff81a282a7 0x77c4a68ca9066a 0x16822a4c35d072a 0x2a7c1de81c313e6))))) (q (q (q (q (w 0x1dc62a88b7106ba 0x15240c1901302e5 0x1dc40a986f1001e 0x33c2fc85512126) (w 0x5ce09f814d0a16 0xe540ef83131511 0xcd4189820e8a93 0x35c40078549028a)) (q (w 0x54c1ae81730006 0x142c2a890930ee2 0x5342fc813f019e 0x22cc2a890a282a7) (w 0x17e40a981739122 0x60c10a8b5a82a7 0x2ec46f545318a62 0x20f4689839505fe))) (q (q (w 0x2dc4298c35d0a62 0x33c0a681530aa2 0x42320a6c5f9027e 0x2bfc22286f10a16) (w 0x17e40a6857d0a96 0x42ac697888c829b 0x152685a88da82a7 0x154441b81530e5a)) (q (w 0xe520a9c50b0bf2 0x14c40a9472d828a 0x4fc06786670aa2 0x5ca0a6c14d0bf2) (w 0x1c220a6c14d0bf2 0x54e1c382530676 0x10344c341739e62 0x6d479245318826)))) (q (q (q (w 0x3c840d182750496 0x2b7c58582dc8bf3 0x1b7c68f88bb10b6 0x212c06887d10f7e) (w 0xd7438440d19086 0xaac2fc80d112ee 0x3bb43288571052a 0x11d423f854b08f6)) (q (w 0x154483085310a8a 0x158c0a6813f040e 0x1f4436f8a1e81a3 0x1ffc64d8ad28bf3) (w 0x2152333c5f910b6 0x1b7c33388830f36 0x194414a86678fa2 0x17fc2a2847508fe))) (q (q (w 0x344285882f001e 0x154483083b72126 0x17945254771829a 0xaac5318145066a) (w 0x11d423f854b0ca2 0xd742ff800f0a8a 0x3442b1813f0ee2 0x5342a890612126)) (q (w 0x2dc1f382a28ee3 0x253427884f30016 0xcec1a683330232 0x22fa05bc2950c6a) (w 0xe141c3825d1fea 0x1ccc2a48bbf016e 0x1b9c3708667131a 0x20bc00783b71572))))))))) (q (q (q (q (q (q (q (q (w 0x158c09f80cf0a16 0x5342a8906101a2 0x344411e40b78ee2 0x15261f5883c8547) (w 0x2e5a3cdca6302c6 0xccc531811905a2 0x212e1ae850b1f7a 0x1e0442582ab0f35)) (q (w 0x142c55c8923131a 0x1dc405b800f06ba 0xedc0688563027e 0x11fc77640b78aa2) (w 0x1e142a4477188ea 0x3b8c59e8d111bfa 0x295c53481a5003e 0x20bc2ff8fa7093e))) (q (q (w 0x4fc285800f1f7a 0x103420a83b72126 0x1dc449a8eed0a8a 0x1526158814d20c2) (w 0x15243cdcc191c2d 0x158c0688551016e 0x94c76940b7829a 0x10342098a930bde)) (q (w 0x38c47e188c281a3 0x68c6a490368a93 0x194453c82b5155e 0x11d4240847f1842) (w 0x81c298854517de 0x6b4316880c9097 0x34654980d104a6 0x11fc6108a790615)))) (q (q (q (w 0x344418491988ea 0x151441a86bb0e22 0x34623b883d1232 0x104c6108ff72041) (w 0x291c5f784951f4e 0x212c007882f01a2 0x41844199093027e 0x33c0a680b70aa2)) (q (w 0x24ea068c5511a4a 0x424c05b854517de 0x3442a8814d20c2 0x1f8c524882e88ef) (w 0x175c5498d7d04f2 0x104c20685ef03d6 0x214c43786c108ee 0x33c434887910e2))) (q (q (w 0x154483080b7027e 0x3d5223bc0d1029a 0x10345498fa7050a 0x2f6c0a288dc8baf) (w 0x11fc61088f49097 0x175e2eb854508ea 0x12547a88c211645 0x11dc692884b0bae)) (q (w 0x154405b813f01a2 0xfe458140d1829a 0xb9425183c30006 0x151423a847f0ca2) (w 0xbe40d1860508d6 0x2c0209fd09305de 0x104c235862915f6 0x2dc09f8bef092a))))) (q (q (q (q (w 0x1544068814d20c2 0x1544067886f15fa 0x10347d38eae827f 0x2dc09f87710a8a) (w 0x20ec068814d0aa2 0x34686e800e816f 0x4fe54982531e61 0x8dc008804703ed)) (q (w 0x2be471e8c7d069e 0x37c059838705b6 0x1c8c3aa8a21131a 0x2ae4798873f0e7a) (w 0x210454386bb0fa6 0x400c23d8571052a 0x142c09f85470a96 0x33c41a8847102e))) (q (q (w 0x154405b90c1134e 0x37943f54011906e 0x23ac7ba82bf086a 0xe2c3a287370f6e) (w 0x94c2d284bf0972 0x104c54986291686 0x17449740b38802 0x3c1de8de5019f)) (q (w 0x10d46bf84a30fd6 0xb742b281a501be 0x1cec09a878105b6 0xaac14a88ad0e66) (w 0xcec6158f7a827f 0x4fc1c5838704a6 0x11fc801847b0556 0x22b4059854708ea)))) (q (q (q (w 0x20dc00888b710fe 0x1a6431a850b2182 0x15444d38563016e 0x5cc0f58e3c8023) (w 0x193439e8a210ae2 0x2a1c22286bb0fa6 0x15440088d248167 0x310c59340119062)) (q (w 0x2dc008857d174e 0x462a88d250aa2 0x4fe05b85512199 0x53640b816b0fb9) (w 0x238c39b81ad14c9 0x5ae2198d211176 0x435405b4173a172 0x54e0a9838a83ef))) (q (q (w 0x37c48a89ab0945 0x4d416d82dd034a 0xa5410381530e66 0x151c23a900308f6) (w 0x8de62180b70a62 0x8dc41781731085 0x20dc0fb8c93134e 0x1544008813f0ac6)) (q (w 0x346a0b9c5512182 0x5cc440887b03ee 0x462a88011027e 0x22fa0b9c2531e71) (w 0x210a0fbc8c120a6 0x5ae6538c9302d6 0x68c0fc8ddb08a1 0x3a0c2dd85c304b2)))))) (q (q (q (q (q (w 0xda454f81c304ca 0x5ce0b98b40846f 0x1b840b98d3303ed 0x269c11b882f001e) (w 0x35d482081a282e7 0x243a0fbc57d1da2 0x238c05986e70cae 0x22b445e88c1117e)) (q (w 0x111457540b3934e 0x239c26880f10946 0x7dc0598d7b076a 0x5cc41b8a9f134e) (w 0x2dc29f8369170e 0x2ce28585630022 0x269c54389cd0ccd 0x1b842be88411076))) (q (q (w 0x5cc059882f001e 0x158c5c3853f0a16 0x68a059c0b70022 0x15f47e48ed11f5e) (w 0xda454f8237010e 0x7de21f883c82e7 0x2cc59e8173001e 0x442b18b870a7e)) (q (w 0x1e0473c40b3816e 0xf74252838b0e76 0x9cc0f181e1167a 0xed412982ab0346) (w 0x81c54f87090662 0x68a0b9c9a706d2 0x15ec4778ed10b86 0x23cc151434f8766)))) (q (q (q (w 0xe2c0d18733050e 0x17bc129867503d6 0x5ac3008c590d66 0x3c1a781f7106e) (w 0x3b641fc8173105e 0x150c28580b3178e 0xda45c3853f134e 0x20d405b80110ac6)) (q (w 0x224c61a81688023 0x3112059cd0b133e 0x19240b4c35f163a 0x2eb4420416b88be) (w 0x68c2de8ba082e7 0x2a4c2a390030556 0x7de18981930726 0x298c1a7c279204d))) (q (q (w 0xd7c18981f7072a 0x4428580b30aa2 0x2ce2a880b70ac6 0x2c9c4cf88e71079) (w 0x2e9c7688a6302c6 0xd7c28580b30afa 0x310c05b85630022 0x34e44ac40b38aa2)) (q (w 0x11461af827903ef 0x114412c897703ed 0x441af80b3001e 0x2ce2a880b70ac6) (w 0x3b440fbce550345 0x8dc13c857d1aea 0x158c00880b3170e 0x2dd48134237816e))))) (q (q (q (q (w 0x3954188445194c6 0x11447de82ab164a 0xd7c0598b87046e 0x8de05b85630022) (w 0x154411b82592161 0x158c008835f0166 0x259c4ac4237816e 0x2cc11b817f001e)) (q (w 0x25da059c5510022 0x81c62287090556 0x3934562423786be 0x5a4275903508be) (w 0x11461af90030666 0x11ae5dd8d510261 0x11de32385e51d7d 0x12fe5d390790a8d))) (q (q (w 0x3f845d881e508d5 0x298c32384770326 0xd7c22882ab056a 0x3c2a884bf1886) (w 0x158c008813f046e 0x8de0598551016e 0x311438482ab12e5 0x3db2228c35f040e)) (q (w 0x298c235ced10bca 0x12fe1af8c451f7a 0x127c1ee81dd0051 0x2c24354864d092a) (w 0x60c5dd809308ee 0x298c1da8035028a 0x12fc155892f0346 0xd7c5e38b870a86)))) (q (q (q (w 0x2cc11b8ed908a2 0x3c05b85630022 0x2cc11b8ed908a2 0x442b180b70aa2) (w 0xd623d89188023 0x2ce44990cb02e9 0x1c1a0bacc130345 0x3b6c0f280b3015a)) (q (w 0x20bc3368a79094a 0x19342be879d032a 0x5d453c84950932 0xd8c1b384150346) (w 0xd467985470d5e 0xd62a8866d0a16 0x7e46ce82290e11 0x3c53c81a306ce))) (q (q (w 0x154401a84d30602 0x2dc008866d0ac6 0x29e424a8778806b 0x10342f781a3064e) (w 0x151c357836306ce 0x2ce2a8866d19e6 0x173c0d183671855 0x11d423d8c2114f2)) (q (w 0x4fc2a88c430166 0x443368563006a 0x40d407c4035816e 0x33cc2e78475215e) (w 0x2eec66885511886 0x29e417f83071ba2 0xd7c75f841317de 0x19b42b180351b16))))))) (q (q (q (q (q (q (w 0x3a01ac0b70022 0x36c42be907d0e12 0x1a5c2df85c51902 0x2ce336836917de) (w 0x5140a58cc31a1d 0xaac1808edb066e 0x18242f281a31d56 0x14fc53b80b315e6)) (q (w 0x150c5f786970b8a 0x2ce1b48b870cda 0x3744640872d1775 0x171405982ff1fc2) (w 0x2e1c5f78a770d2e 0x150429f83691852 0x4433680350a86 0x2472008c0b70ac6))) (q (q (w 0x2aac52f8c1f1636 0x18448e4035a0e2 0x3db40d140b3983e 0xc520bac26f027f) (w 0x16f40ba800f1fba 0x1dc45498b270c52 0x29a20bac4130aa2 0x8de0e08ffb14f6)) (q (w 0x26045f286ad161d 0x3d409843378562 0x3f7419b8ca9169a 0x104c6b88ed5046e) (w 0x8de3b885510a8e 0x5d411b857d0069 0x2dc2a88c430a8e 0xd600885630ee2)))) (q (q (q (w 0x3624107800f1405 0xda46f4891d0166 0x158c15880350a7e 0x295a01ac011016e) (w 0x68c53d8a690372 0x14c42f78fdd0416 0x43342a38413081a 0x2dc008904b0ee2)) (q (w 0x11ac18a41758aa2 0x3dc53489830372 0x5d41b48de9123a 0x4405b80350ac6) (w 0x165c27584a2806b 0x41c460582f30afa 0x310c0b4816b01ea 0xd7c3b882b119e6))) (q (q (w 0x3d47de8fac81eb 0xac405b80350aa2 0x158c3cd80110ac6 0x3aba01ac011006a) (w 0x35c400480b306ce 0x3d63368eed08be 0x3d42be904b1d5d 0x4401a85631a0e)) (q (w 0x28f444e4011816e 0x2de55682e8806b 0x3a1a07acd670345 0x3a2438140f7803a) (w 0x5ae0ef81a282d3 0x2d6c75781df14a5 0x180c2be85b90c62 0x30bc41141758c22))))) (q (q (q (q (w 0x1d9c248423789b6 0x10563618848866f 0xfcc20c80570bdd 0x24c04a80290012) (w 0x68c15382ad0392 0xa2413c827f008a 0x171c2a983bf046e 0x18bc58a86290afa)) (q (w 0x19443268a4d02ea 0x25626f84db099a 0x20fa0bad0771061 0x17bc1ef8421074e) (w 0x8f411f81eb1d72 0x1da43b287110eaa 0x5d441c8d11091e 0xa2413c82f5105e))) (q (q (w 0x94c26f84cd094a 0x22ac361887c846f 0xfce3c3848c877f 0x220a228ce1b119a) (w 0x1144361904907e6 0x16943178237077e 0x15f465b85530c06 0x29342b884cd094a)) (q (w 0xf942a78826846f 0x123c3b28a210bb6 0x21ec42a83f381ca 0x227a228c803110a) (w 0x235440a886507e6 0xefc2a984510d86 0x17d43088b5b1d5e 0x293411b8b150af6)))) (q (q (q (w 0x137c26684a50ae2 0x25422284db185e 0x23343618882812b 0xfce1d38896846f) (w 0x133404a854f15a9 0x68c1428834812b 0x18c43148611082a 0x19c426d8c2f149a)) (q (w 0x3d1a04ac0950d1e 0xe4c31744158726 0x15bc20a839f0c06 0x114613f8bec882b) (w 0x2b54235c6710345 0x12fe84c81a288ef 0x153c22884770afa 0x25420a83050aa2))) (q (q (w 0x19b44a28c2e882b 0x1a5c338816a88ef 0x3d1c68485c50452 0x18a40ef9066899b) (w 0x1a44266839f0c62 0x1082268c0950ce2 0x21ea2a3c3a70ea6 0x124a2b1c89f0d86)) (q (w 0xc043288175088a 0x175e0d18eaf058a 0x20bc1ef8d110a8d 0x175c7da826f1ece) (w 0xe9c2c487910ece 0x15c42be86030c5e 0x29e456a82370b4a 0xe7c2688af50d2e)))))) (q (q (q (q (q (w 0x15441df854f099a 0x154c20a84770ac6 0xb346184095812a 0x2bdc7a4860f046f) (w 0x3a8c1488830877f 0x1c244178839107e 0x68c302857d046a 0xe3c0ba862f1ba2)) (q (w 0xbfc18382f50726 0x2cd42b783bf1046 0x19bc34b85a514f2 0x25426a85530aa2) (w 0x194c05d80d8812b 0x2544224291890a 0x255452684cc812b 0x17144aa43bf8a76))) (q (q (w 0x61c46e44158d2e 0x152c5b0857c88ef 0xbfc0d1827f166a 0x21141df8823060a) (w 0x23742a644cd812a 0x9fc5498569099a 0x208c17f83050346 0x153c4228095077e)) (q (w 0x210480c8832812b 0x7321dfc8371076 0x331c12644cd803e 0xbd441844d18496) (w 0x321c3ba86e5145a 0x112c764851b0692 0x20ec40b88491066 0x153c04a81871b16)))) (q (q (q (w 0x20e22a3c5511072 0x3a8c21045638aa2 0x194e6e8862e8baf 0xbfc1c9838f180a) (w 0x18d42a382f5060a 0x265c424438f812a 0xd7c17f8c048a8f 0x199c0fc8b5a8ccf)) (q (w 0x81c73085f28ccf 0x12ec26087488dc3 0x1c1e168830a8983 0xb446c58c090615) (w 0x1cde650856e8e5b 0x92c6ad81fd0b01 0x65239dc26d1882 0x2d1a3a9c0a700de))) (q (q (w 0x8bc0af47658ab2 0x1d4e3a980aa8f0f 0x1e4658a82291535 0x17f20a5c14b0149) (w 0x1aec373873d0f8a 0x14ca2fec6c30686 0x1c711479b87be 0x56408680ac9047)) (q (w 0x1b243d3410d80e2 0x209e0c58f408f4f 0x1592425c3531dad 0x8945c4489d8986) (w 0x17ba46ac6091ece 0x8ac05645018a02 0x243e0418fc891eb 0x2466136826f1429))))) (q (q (q (q (w 0x24ee0b482e31d09 0x156a0f6c1ed1101 0x2f14370412d825a 0x25162a9854f1b4e) (w 0x124a4b9c94d2071 0x1b7c38c82e11592 0xb7437184909307 0x1b8e2d082950742)) (q (w 0x171c17c872d0d2d 0x1cb42b38df28e5b 0x265e0b1856e8e5b 0xe745f485bd164d) (w 0x3e0449f49a78732 0x26ae22584f4927f 0x123a47ac22511e9 0x124a4e6c76f0e32))) (q (q (w 0x15c41d0863d18be 0x27860ec8ae90b42 0x1cb24f3c0cd108d 0x78c317472d8612) (w 0x2b640d149f38c52 0x1b2411689e6943f 0x1bac09f4a3d906a 0x28f441a89931826)) (q (w 0x1adc6848954947b 0x287c3548414948f 0x1834307872d149a 0x252c4c98a3d148e) (w 0x20d43668843106a 0x105641a86c31092 0x68a396c40d07f1 0x29e43e1494b8dd6)))) (q (q (q (w 0xd0463747c3859a 0x287e6b38c049327 0x28f667a8b7d190d 0x20ba523c3df1355) (w 0x39442a4a239446 0x85c1914a499006 0xa7c4c442178436 0x26262dc8aee8437)) (q (w 0x3052529c7910345 0x18a434b860f189e 0x295c2e38c6094af 0x29de5808a5694bf) (w 0x1ae44aa8b3d1681 0x94c2e284150d22 0x29dc375862f0502 0x171641a8a5714be))) (q (q (w 0x217c438896510a5 0x214e22584f08d73 0x17162e281a10199 0x3f0242fc44b0925) (w 0x9bc69c496582e2 0x297e5a0883494af 0x1cda53bc18f1b6d 0x1bc0568039022a)) (q (w 0x2ef429b8c708e6f 0x15ec2a8854f0aa6 0x2f64031872c9513 0x1e9254ccf6717fa) (w 0x8fa3d2c56f094a 0x3a62554c1a51a22 0x154c41b4aad8a36 0x289c70c8cb0955f)))))))) (q (q (q (q (q (q (q (w 0x32f44a2805f1d16 0x153c2a9857b192e 0x3c5c5c74945840e 0x7ac65e4ac99c4a) (w 0x2bae35f889e95a7 0x3f1a57cc51b1d2d 0x25dc1274afb83fa 0x6942b8859a95fb)) (q (w 0x2c2e3b384929607 0x1a8a587c7230d75 0xd9c6804b1b9576 0x2c7e20a8922963b) (w 0x2c8e29f818712ad 0x154c7ef82f51d19 0x1eb4509908c964f 0x20e44228ab90896))) (q (q (w 0x2d1e14a8a13882a 0xd9c5938a131b95 0x2c9e2a985510a9e 0x2d3616a82c70ca1) (w 0x39a23aec1fd0eb9 0x2aa5b0ce6d0556 0x1f4a5b8c0870056 0x410c3ac4a5594aa)) (q (w 0x14f48214b858ace 0x2e3e28885649713 0x5625c9c01d022d 0x27d40d14b9781a6) (w 0xd6c1358708973f 0x841e04bad83f2 0x1c1e38386969763 0x2c6a5daca210fa5)))) (q (q (q (w 0x118a58dc5f70d7e 0x195459480c70a0a 0x2eee1558e190666 0x92a5dec1750e7d) (w 0x4142266c24d099a 0x367450f4bbf8d9a 0xb6a5e8c21d0452 0x2f4e0d68b0f961e)) (q (w 0x54a5edc295161d 0x10543734c0b840e 0x30560e18fb69827 0x3df25bdcb7b05c1) (w 0x3db46a04c198342 0x1cc639886309853 0x298a617cc530345 0xd740c384771e6e))) (q (q (w 0x30d65ba8b5a88ef 0x359c4fa8601162d 0x36e43284b179eda 0x3ec0cf82ab14fe) (w 0x29561f28a54987f 0xccc32a8e6b1d01 0x13fc0638462988b 0x81c2be44ff88ea)) (q (w 0x6340ba4c538662 0x112c1f284f498bf 0x20dc41d8841108a 0x26964d2848e98c3) (w 0x31b625384ad0e91 0x2a7639987bb1539 0x2162637c4311cf9 0x77c4fb4c7198d2))))) (q (q (q (q (w 0xf7264dc3951927 0x1f1a2b6c9550ada 0x196456347c78686 0x329e2bd8cbc993b) (w 0xd561aa83570dad 0x1bc21abc4b711f5 0x2d0236bc41505ea 0x3a946334ca984a6)) (q (w 0x32de20a8ab89963 0x20ea5dacbb50bc1 0x105452f4cc798d6 0x332e2be8ad494bf) (w 0x2b42679c2dd10b5 0x97411d4ad1853e 0x1c4412f823c9a03 0x341e35f892284bf))) (q (q (w 0x2ac056805300ed 0x346e23c815e9a27 0x316268fc17d1bcd 0x4c419a4d2f9ee6) (w 0x9340eb89149a6b 0x2a946024d37840e 0x34bc0d14d458d6a 0x2bc36d4d5196f2)) (q (w 0x33342bf8da6815f 0x81c139808b0106 0x3148024d7b9a6e 0x35fe09281569afb) (w 0x364626b84dd0759 0x10a20a5c1450295 0xf945da4db78bce 0x210c365883c9b73)))) (q (q (q (w 0x32dc3d68c369bcf 0x2ff47f78b26986f 0xa8e3ef82a2964f 0xe261c4871d1de5) (w 0x217a38ecc371089 0x8841074c37874e 0x14ec58e4df3814e 0x37f612e8842963b)) (q (w 0x26d655f89b5091d 0x20f2280c20b0a01 0x9741c44e1b9f0a 0x227c449887b1122) (w 0x348c44043899132 0x58c0518b3c9a47 0x38c63ef8b409c47 0x38c2035c06b0151))) (q (q (w 0x1aa718c5532182 0x7b46548e31010a 0x1c2c41790c1032a 0x3c17a82f90346) (w 0x2162a98549054a 0x81404682e304a1 0x32bc0d14085810a 0xa94102808d1fd6)) (q (w 0x21241a987da9953 0x94c399806b070e 0x1ae5a086e71f82 0x68c38590c1032a) (w 0x20bc0f6800f054a 0xcd23edc553082a 0x7fc02d8f9919a6 0xbd417c81a30fb6)))))) (q (q (q (q (q (w 0x21615280851952 0xbe40d18de51f35 0x16c0428093054a 0x10545a081ec810b) (w 0x32a603588348fb7 0x10540f6901d0fb5 0x21fc7d1887c8fb7 0x1544285806b1112)) (q (w 0x29c0c887db0ade 0x3e641178119025e 0x18c431789ad0d2a 0xbd421d84150006) (w 0x644654406b85f6 0x1c2c21d806b0502 0x105441780850346 0xa9417c82fb05ea))) (q (q (w 0x9bc7cd406b8562 0x1ac1028eab1a92 0x24ec755406b855e 0xa947564085840a) (w 0x21f42a881ec8323 0x247c41a42af882a 0x1b5c3edc6e70e66 0xbd44178e5d0876)) (q (w 0x1ac042819105f6 0x216853882e80d7 0x20f20c8c2070bd9 0x156400846d78d8e) (w 0x1ef248fc5551113 0x361432b87bd8d8e 0x19f4179891f1236 0x1acc35b850b05d6)))) (q (q (q (w 0x193427b8ad48cfb 0xdb4738493b8a96 0x19f633e89ad86e2 0x934307808d1429) (w 0x48a654c26b0446 0x139448d83dd170e 0x32a40488559084e 0x1734363803f0326)) (q (w 0x9ac111824d0c1e 0x22c2f8412392d2 0xbcc0df824d0246 0x376c3078ef10446) (w 0x26b41788e1704d6 0x2d12091c8470cfa 0xbac7dd467d85e6 0x58c178867d12d3))) (q (q (w 0x15642f849ad905e 0x130c17987fc9953 0x48c42383b71506 0x20bc4d681230e2e) (w 0x58c4b3867c8e2f 0x2a0c1798e208cfb 0x26b609183b70cfa 0x24d4284839d07f5)) (q (w 0xacc1748651017e 0x21c7f643fb88c2 0x15541fd873a99a7 0x2404884e91b2a) (w 0x174778850b19a6 0x2bf4135824b03fa 0x22ca1fdc1a10382 0x107c31785711e2a))))) (q (q (q (q (w 0xfec2ab8f3d1172 0x92c0fe81eb1de2 0x14221fdc1c104d6 0x17c1ee860b08b2) (w 0x24401f88231272 0x1164274852088b3 0x17342bf850b09ca 0x6fc1e382f11e42)) (q (w 0x9ac2be81fd0496 0x48c4d683fb0aaa 0x8b47f643fb85e6 0x339c23c846488b3) (w 0xe5417181931c02 0x17c2848fed045a 0x684003805d1046 0xbcc2aa850b04d6))) (q (q (w 0x376c7f644658246 0x9ac2328091037e 0x248a1fdc9ad07f6 0x3352232c123076e) (w 0x13961db89cf09d2 0x9ac1fd8d4f1429 0x11943c082f309ca 0x19f41198717135a)) (q (w 0x36f21fdc2f50246 0x26b471983fb09d2 0xbd411987170246 0x9e450d4123907a) (w 0x48c73843fb84ee 0x1524859412385d6 0x13962ac8d2488cb 0xbd441e899d1b05)))) (q (q (q (w 0x1f9a284c123105e 0x21ba290c1630b5a 0x16b64288f950d8e 0x1c09480690719) (w 0x10ec3ed882e8253 0x3a1472145cd882a 0x614055460b92d6 0x1c5e0ec8b9e8cfb)) (q (w 0x356c0018cfd1ae5 0x39424847db8382 0x68c0d98ddc90a3 0x334e3368c80935b) (w 0x63c1788eef1c29 0x226266ac99f0de2 0xe641fe489995d6 0x339e557850895d7))) (q (q (w 0x35261d084450919 0x353e013802514d1 0x1c5a64ac01f1929 0x21226c1ca6b043e) (w 0x1cd441d881715f2 0x1cd41c388348e6b 0x360c60f4735882a 0x2d0257cc2b105d2)) (q (w 0x29c3ef4c1f82ce 0x36567b788409b07 0x3a6a6dec5c71be1 0x6846b64e3184ea) (w 0x36c66d886191adb 0x298a72ac1c30f3d 0x53441a4e5d85a2 0x14262848414829b))))))) (q (q (q (q (w 0x1052734c66d0c99 0x247c49d438f871e 0x335666a84149277 0x3b5a5fdc6c317f5) (w 0x1b045c74e738d9a 0x2e260c28b88971f 0x10ea0f6c50903d9 0x146c84a416582ca)) (q (w 0x212e366884a9cf3 0x2a62528c6bd14a1 0x375c0c84a9991aa 0x39f60fc8f089baf) (w 0x1d92740c3990bfd 0x68458b47658192 0x2f461128bd0962f 0x18526c8c4df1b21))) (q (q (w 0x1afc6cb46159b62 0x2b063608ac09b2f 0xe1a6d8c39b20b1 0x5f408646cd8d9a) (w 0x31168408c44821b 0x188a414c6bd1051 0x5f467f46238d9e 0x14065e3850099ff)) (q (w 0x2782741c6c51e1d 0x422446449e18b82 0x1b263648a649193 0x405a1c4c8990711) (w 0x81c126416f82de 0x299666784149133 0x32724f8c6c513e1 0x1b0c3e34c9d8d7a)))) (q (q (w 0x1cde0be87368d87 0x5ba3e3c6851191 0x12d43a4416f8d9e 0xe8424946cf8956) (w 0x3a1e0478ef69193 0x3a260d685a711f1 0xccc51f84ff0ca1 0x12bc3de4e8b86be)) (q (w 0x4be097906a9d1b 0x1ad274bc0930051 0x23c408b4e99985a 0x195c51f4ea580e2) (w 0x1b5c09180849d57 0x85908e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(6,103375480398456633684475911),(7,15033811097),(8,1094496220117393614),(9,846849518089030855946956030024),(26,9298276038911934242894),(36,3062420740409147867142),(37,1824007880823758854),(39,8043627195683594010770),(46,96768768655499),(51,1085463728873414798),(53,9298280512273448853643),(64,126447528566823),(66,136354475810999),(73,113261375783055),(74,1121528813466951794),(87,224859992965126),(88,108207752978843004245237798),(89,1094478076094898315),(91,7932924208295196278922),(102,139104932995244),(103,73449143430113391803678854),(104,9335137998014879309969),(107,8707921672960839467182),(122,102815881314472),(123,824254950485975175),(125,1099011912359174291),(126,8929066404873044705419),(134,544759209075239204665674637457),(136,109411734719758510718410799),(141,7505115550093248009750285254524978),(148,465521978694918496073670598795),(150,8265105228604384698515),(151,986391134678147211),(153,119859250954395),(154,3383607),(159,139104060014760),(160,6899906535768945041562),(163,121508115734677),(165,8154168030943002083464),(166,105563586428961),(169,96720965439677303217463328),(178,6641625096038930120737),(180,842269349196906635),(181,12081045676),(182,85771571437601),(183,53330676506653),(185,128657490829387),(186,117659959230487),(187,1008889889078911009),(200,1062978719843836079),(205,222104838832168),(211,70373106745392),(213,1085464275810459736),(216,10847144907794660253719),(222,623993417178057513059625566343),(246,1008911881928704047),(251,1085478023195918508),(257,16309379303),(266,869297544030847121),(267,1414190210337841178),(269,4243021385370123419674),(282,1099011914909302966),(283,9335174031209408209068),(284,1098993770350174322),(290,100067437764751),(292,6494042137350181625991),(300,9335147007963584495797),(303,15975961310911032279054),(304,1842034374364004401),(305,16107921505),(306,1040455773166362759),(327,1080969475564880016),(328,40546383056589018126502645403584004248),(337,91282754745906969293742122),(343,864791739540963375),(349,626471413319574997075018350763),(352,921139219441970303187357958226),(364,127556637737062),(391,136352328237208),(393,136351657074840),(397,37783101309053563839307835),(398,7505387856700126030729720984199195),(404,4722888963654446407730),(407,846779545691775003),(411,1932092624492609558),(415,126455515504777),(421,16106922074),(423,4929222291515573203759488478617772),(426,1747465378990456861),(427,576527280542244889),(437,7342836464707931695615793362001999),(452,343044507239979073989135101605219794280480),(454,465519862336850895076083253388),(455,1121528813467213953),(459,220457719136328),(470,76473708765686172778922184),(472,932356187030143111),(475,138555109933185),(476,8892398125847945208020),(479,579421832443623279609919275055),(482,8486434630093356777606),(501,7140022271288023457899419850735648),(505,8634004026300337676359),(507,1058470171944280203),(509,123158255771823),(516,1139544862318485692),(519,129207784546474),(522,1572993),(527,9298212975316300472413),(529,134156727894197),(541,105563586494497),(543,83569393803297),(545,3542153207406987378704),(552,1121528812595060909),(553,846853145309220565352855535686),(556,7600909835466542547041),(558,9187577560622870315190),(562,623994323835519722635101855758),(565,1121531013698519208),(571,337600155543030892447588336300828375842960),(587,119861331779735),(607,75264598474125007253766312),(608,1837521980254421017),(613,1099011914305560754),(614,8486322025807343861928),(615,1080977173152661568),(616,8597218666330316988586),(620,136903761952921),(624,76171514204273961841959128),(626,16107962583),(628,106114483200145),(639,121510397894811),(640,8707921670211993297035),(644,15033884801),(656,8892339555959554900001),(657,29017651170518961222123548),(659,123709890977992),(660,13872528070710125060121),(662,139104597278901),(663,121510733349021),(664,1058467422225785007),(665,9298240006267967611082),(675,16913399937),(676,138554573062273),(677,133605831188693),(689,1843286),(694,76473118393306922014220424),(706,109417121750045719400374346),(709,707145415577936006),(712,16913465473),(725,299616854830509825973505589292),(726,74962034901242087692312619),(728,41875144472763757057525538908229812372),(730,1121530462130765977),(731,891425031574052344718489616454),(738,1139547611097399488),(742,9298239982624977420440),(743,9187577558973267247304),(747,100953792367884799778045966),(748,63145347830456800377835441619514777626),(760,16107815009),(764,1035898286730788911),(766,37783396483980339681173563),(767,9150670554528803823816),(773,4685776416824698670783515229126811),(778,73148867591322213893497014),(779,76171182140358783877128334),(781,623996742093032377854448730280),(785,4464621025927824416800),(790,53330676416537),(799,76473708734134584289370265),(809,1085466478055350440),(819,76473745659151227903459503),(821,104580717400719211002290235),(830,8301827553025110163592),(832,9298280542513307254996),(846,1040432130444902538),(860,6125867125761287662362824324538382),(861,3539072),(865,563009333223759931),(868,1042418959786412277015595376678),(870,1441214007528095776),(871,1837517582073692185),(872,213856219643910),(873,13651153631026661179442),(874,216055242899462),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,71032730812568866141888668),(881,574474000299181216698546446358),(882,3547451),(883,3383424),(884,13651108582384393183282),(885,139104395698349),(886,3514649),(887,100615582834826),(888,138555110064257),(889,73753441096000287909757084),(890,9150148063845780029465),(892,3318049),(893,3350817),(894,33851841631294956146851856),(895,3187043),(896,3187015),(897,846779546028261515),(899,75264192533143952200892568),(900,846779546095444138),(901,842272097640358027),(902,32644945066125572801159182),(903,2482304),(904,3547439),(905,9335174029561080512725),(907,102815881289882),(908,3449175),(909,284754017687187866719820660758),(910,8929278100444950724658),(913,3547447),(914,3383611),(915,3416379),(918,995415378242396298),(919,7707912406611389056432115045597244),(920,1117025212095135911),(922,5111768924872855162096402393464858),(923,8301827561822008582289),(924,36574175493948579860832288),(925,599232802376341099175820443793),(926,3547457),(927,70372435574806),(928,195168951697480),(929,218258695880776),(930,222656742391880),(931,9335169514413695025309),(932,224306009833544),(933,1441220604597854256),(935,132506923147409),(936,3383631),(937,554655172533224985609106473096),(938,3481935),(939,3514703),(940,123709622419609),(941,186372858675272),(942,1058470169931014317),(943,3383639),(945,2596433184796295188168745448374294),(946,8486475169636828995731),(947,3514711),(949,3383643),(950,16174129201),(952,1094496219781619895),(953,3514715),(956,1139547611231568050),(957,1090000867430719627),(960,3514721),(961,563003285842886688),(963,71636972226331059042861204),(965,37783396502000237560561704),(966,129756197945441),(967,136904768684149),(968,136905372786861),(971,1103480874954039442),(972,127558852591785),(973,9298240006267967610955),(974,1121523314097250473),(975,127008761258150),(976,1824024375511933004),(978,5132006769239407813601146998415408),(979,9335043359741414219808),(980,73448995856160252103032966),(981,4722884455657577693222),(982,3416435),(983,3449203),(988,1121524415823773900),(990,4464634536726975152160),(991,3449191),(992,65894353330339971014918343),(993,1121530462130905259),(995,9298249016216269037656),(996,76171477306278366437540040),(997,576496490458251296),(998,3383659),(999,5050916748228279694518374927654944),(1000,3440768),(1001,3473536),(1002,38689869442725882091987023),(1003,4722780864068108902429),(1004,12766200854575686836250),(1005,571996610354788220889556443309),(1007,1080969473349263407),(1008,927841588460920886),(1011,123155504037921),(1014,1761376),(1018,1089984369185931377),(1026,109417084915129649931706447),(1038,7084252354570109820987),(1041,96768768565387),(1043,1013430876128878737),(1044,7707939644315490162489976549113916),(1045,517286693199944774364586859855298941681784),(1046,76170370280882236046180384),(1061,96718677764131256539545629),(1062,126037453512867799282442322),(1063,1080959577744744497),(1064,12617969311017995788313),(1065,12765664863547799822362),(1071,12618090910408099020822),(1077,7896044216647773003834),(1092,133605495619799),(1100,1058448728581857422),(1102,106390195037559124419411993),(1124,1540340479806816278),(1130,1139539913039290541),(1134,1085473624679514269),(1135,954862089062776981),(1137,9150621011627119288416),(1138,136352328237229),(1139,614090802635468669987398058016),(1140,1950129011758071840),(1141,3449209),(1142,36574175471422335386771488),(1143,1094503917638443206),(1144,119311441690777),(1145,3383599),(1146,851275448067432584),(1147,13872496542763753201752),(1148,38690090808156164995727385),(1149,70376865300568),(1150,1085490667378122897),(1151,16107307105),(1152,3099395317540793450536),(1153,3481959),(1154,136349643120727),(1155,100617260703894),(1156,73448995856160250357997706),(1157,70376865202264),(1158,544999334170386520),(1159,842269349196734603),(1160,9150666051479267770566),(1161,8707854111270720045196),(1162,1058448728514674830),(1163,11142297321521979711530),(1164,927838841762848865),(1165,1117015867252736089),(1166,1094478076094898346),(1167,16309264599),(1168,8855419025870922981469),(1169,3506304),(1170,8855301932278463569979),(1171,129204092354606),(1172,864770300876431424),(1173,11142315338119512449038),(1174,11142671185715952746510),(1175,1094477525801844870),(1176,72846045642424522569351201),(1177,9003105606937009897652),(1178,138555110105300),(1179,1085497268139057325),(1180,1062978716488294539),(1181,134156727894237),(1182,139104596893867),(1183,9335137998014074421417),(1184,16174096433),(1185,106114416181401),(1186,8966176092743968186543),(1187,103914385932352),(1188,2892097),(1189,1139543209560932520),(1190,102814874558598),(1191,2842939),(1192,16107815056),(1193,3121499),(1194,139103322218696),(1195,1139531664957218976),(1196,12953419929),(1197,100063276130355),(1198,1040432131049119914),(1199,3481903),(1200,38690090862199362336251929),(1201,436884901942657053),(1202,576496489585647633),(1203,869290946961080477),(1204,7121267467402238754973),(1205,1040432131183337622),(1206,136345952133207),(1207,136354474958935),(1208,3416445),(1209,8966176069101917806726),(1210,869297544232173721),(1211,106114953126063),(1212,213310893555784),(1213,106114953085081),(1214,9334921796642174992544),(1215,1139516821147631770),(1216,103366643826827),(1217,1042415336882693115867868577814),(1218,8670811988390934077609),(1219,1062978718233223343),(1220,75264524642109967228846280),(1221,1094504467595583658),(1222,3416411),(1223,2842967),(1224,940906974040069923420387377230),(1225,227808473021317092718367973402),(1226,1139547611231748312),(1227,123709823844385),(1228,128108138078310),(1229,83571004678233),(1230,16644833409),(1231,136355549806721),(1232,139104395829424),(1233,119854485659731),(1234,12618662937379830685718),(1235,9335169526511544410281),(1236,1085494517078286505),(1237,12765664862997775466522),(1238,70729023460508926341406892),(1239,1139543209829310624),(1240,1044962120432017583),(1241,1040432130981970062),(1242,6937183316949163393809462680215574),(1243,1134992872366907451),(1244,108202698242195238399959087),(1245,13208413754460270542886),(1246,128650578813027),(1247,133056611278947),(1248,116560246309013),(1249,842269899086766219),(1250,16174620839),(1251,8633945524040772264110),(1252,132505715417264),(1253,3481969),(1254,1562797455048327190),(1255,1135030266030686301),(1256,8892371093803075444872),(1257,129206173802669),(1258,16174678121),(1259,13872496536165609562177),(1260,851283145454321821),(1261,76171182126839190646915119),(1262,103916399558813),(1263,34760233245086644238106650),(1264,616563961265724099432964309014),(1265,990912328102002771),(1266,16174678185),(1267,139104395559032),(1268,15839133808),(1269,11812077677),(1270,203963098349590),(1271,103366643761203),(1272,66528037625944),(1273,16175169705),(1274,12550840474),(1275,98967926169768),(1276,139104932602045),(1277,3099395317538511470598),(1278,1918659564040838266886),(1279,1693419988130209817),(1280,138555109056627),(1281,136352328163480),(1282,8633913992245169733770),(1283,14020088512500852293692),(1284,108202661326189092844003375),(1285,124258908258418),(1286,9335169527061367455956),(1287,129207784136843),(1288,129207784038539),(1289,42041744289243880923686770095648628786),(1290,131955220938849),(1291,113643749955255696299319321),(1292,1139544862318485724),(1293,16107962512),(1294,13651108582383788974135),(1295,1089974476467519658),(1296,3481963),(1297,52592258131882136448753690),(1298,139104060407989),(1299,103915594293390),(1300,96218677321870),(1301,1139544860908855477),(1302,11585073225236054728730),(1303,109411771653779054783848495),(1304,3416427),(1305,139104060145781),(1306,562985691509047338),(1307,111829881506892948957519927),(1308,1134992874514653275),(1309,1612416766616289350),(1310,2353044268041280957057245622231069),(1311,1139544860908855483),(1312,73450914529229594131062918),(1313,74962367014719950362878150),(1314,14020088508102268911676),(1315,12766061192959392145434),(1316,7084369463005371957271),(1317,1117025214578606280),(1318,136904298930380),(1319,123158188458017),(1320,13872514559911175839769),(1321,1121528813870022824),(1322,4722852930459380867114),(1323,1085470876840091821),(1324,8486326530506415587462),(1325,106115020226720),(1326,17833685210871661313736710),(1327,12885295136),(1328,66801195268999683409158331),(1329,74960522106096258303393944),(1330,103916399558785),(1331,1080983767000760399),(1332,1094477526070509718),(1333,1094477526070542490),(1334,869297544030929050),(1335,139104060383445),(1336,954875282531164297),(1337,16106774545),(1338,977398780709625990),(1339,9335065917328614359185),(1340,136905573990569),(1341,118209782145162),(1342,1094498968359362743),(1343,8965964399368870363290),(1344,68727597850712),(1345,576514084792107040),(1346,576511335945879578),(1347,4722848418613416312911),(1348,9335147005214604402909),(1349,27506161805062804009533446),(1350,1099011915513651410),(1351,130304812941480),(1352,1441220604597633053),(1353,132505983885488),(1354,1135037413930541228),(1355,100616858042521),(1356,9335110960471713652909),(1357,136905372786864),(1358,15201202550773226414112),(1359,8965964399368870273158),(1360,8523206506205483950226),(1361,8892375597952793968813),(1362,134702725243050),(1363,60452784991338113027678348),(1364,11142761253862692487215),(1365,1099011914909311159),(1366,8965694149300729634845),(1367,1843278),(1368,1121528814138458288),(1369,37782916796576828725092377),(1370,1085494518957400233),(1371,1837521979918901324),(1372,3408000),(1373,3121280),(1374,576509136654090262),(1375,4722830402015615115286),(1376,563003285641101341),(1377,8670987639222433071242),(1378,569517707998579937309006938246),(1379,576529479565672540),(1380,614090803558139187331616596134),(1381,8966176068551625236614),(1382,837765199746654355),(1383,576493741612089370),(1384,4722884429266077171738),(1385,8670987648019867975723),(1386,9003105606939157643476),(1387,16174817449),(1388,139104932823221),(1389,9187577560622870315189),(1390,75264635363109005894017224),(1391,13208413754460270772294),(1392,1080977170467921944),(1393,1013430876934512793),(1394,129207784259659),(1395,15503999145),(1396,136904701657257),(1397,1053962173196869770),(1398,73450914556265487358607560),(1399,8560329705974331457736),(1400,1040455772629557383),(1401,9335174031210683580598),(1402,1121530463808970968),(1403,1139547611231781084),(1404,1094477526070411414),(1405,1058442131310518414),(1406,869293695874416782),(1407,9298276039463033012434),(1408,1121528814004240556),(1409,127558851780647),(1410,13208954254035520340038),(1411,73752592536779443454320793),(1412,8707921672962785788108),(1413,1932092074401251350),(1414,8966086009753754329254),(1415,70372435574822),(1416,1139544861915750605),(1417,851278747542053002),(1418,136905372827879),(1419,1139543209426722990),(1420,69521278372144197561409710),(1421,563013732679901244),(1422,1139534414541709485),(1423,3506368),(1424,576529476142719024),(1425,1139534413736288413),(1426,132504104632497),(1427,626470808192514832067965853746),(1428,133605831123122),(1429,1135039612953886924),(1430,9335151511563212128460),(1431,1842040971433844776),(1432,38690238400125353480118301),(1433,9150666051479267770439),(1434,9187573055923462873301),(1435,26297235985448724523532298),(1436,1094478076094660755),(1437,1013430876934217873),(1438,123158188392481),(1439,76171477315273469722001586),(1440,70373106647072),(1441,8892393559566422908960),(1442,85772108308513),(1443,42041744289243880923686770095649349723),(1444,133602609111123),(1445,134156726722611),(1446,133604757184693),(1447,9298280541963685781725),(1448,1139540462862344379),(1449,8486339991271142645818),(1450,576529479565541436),(1451,1134992876594798624),(1452,136902151143596),(1453,16711688364),(1454,70373106745376),(1455,7708172398800220013494626989596701),(1456,581900431904289392926215250055),(1457,129207783759947),(1458,1139544860908806301),(1459,8560329705972183711912),(1460,76171292834334579537576138),(1461,12618009843415447429145),(1462,792729753094414482),(1463,225331384385924658206408327174),(1464,6494042131851751071879),(1465,9298240005718076661856),(1466,1085473625619144864),(1467,76473745650166570851860680),(1468,1139543212648267957),(1469,93698687838108845269540886),(1470,3039579),(1471,544757697290793403921059741836),(1472,8707921672962987213006),(1473,1040455772226904243),(1474,557138607807800470738551603345),(1475,139103053611165),(1476,8301958157414907936913),(1477,1139543212715376813),(1478,9335169527061367455961),(1479,12987070831177367224352),(1480,1441205211435073561),(1481,65287897906425678936473735),(1482,1085494518957662409),(1483,66496823744058005826723980),(1484,1085473625686147217),(1485,9335137974920840192145),(1486,1121523315976626377),(1487,102815881298074),(1488,132506721984657),(1489,76171477315286115515269330),(1490,1094504467595583690),(1491,1139544311555875029),(1492,1139544311555596466),(1493,130305953980587),(1494,106115422871725),(1495,869298093920854161),(1496,963883583378350223),(1497,1085496717980950733),(1498,576519582752784426),(1499,4464548965583463874585),(1500,819750801304248454),(1501,1094498968627798197),(1502,7896026202251343618098),(1503,62126769430560),(1504,8929066404872709161106),(1505,1139543212648243404),(1506,846779546028187787),(1507,1058449279075721355),(1508,118207768879242),(1509,63475173277808086433841299),(1510,11806479219254303875113),(1511,562985691509030944),(1512,9335174000420800831661),(1513,576517380843651119),(1514,12618036865563303231567),(1515,76171182131347189529133243),(1516,1139539910891774106),(1517,98414881071142),(1518,1135039612953878729),(1519,9335169527061703000269),(1520,128105185681579),(1521,76473487400253688167121097),(1522,9334894773395344654475),(1523,8929061901822569136274),(1524,132506923630797),(1525,8523413692131522830515),(1526,1121528812594921645),(1527,136903762043084),(1528,1121523315976511686),(1529,8560329705974532849870),(1530,9298280542513911234761),(1531,1139539913106604205),(1532,1139541013624946888),(1533,1441220604597854240),(1534,1139539913106481325),(1535,1139544860908806325),(1536,1139547609687875765),(1537,108203104088588605979025455),(1538,8929070911221921120426),(1539,576524531696156754),(1540,16175136937),(1541,96722736381154323641933856),(1542,626464157735231702525732356240),(1543,1139539913106366621),(1544,136904701190243),(1545,3383488),(1546,1040445325121503367),(1547,576524531696025650),(1548,9335174029561348718773),(1549,15772475506),(1550,139104597278893),(1551,576496489652789273),(1552,1121529911972421813),(1553,1914087023150121030),(1554,170436315242534),(1555,53199119357155448965939336),(1556,1139547061408858300),(1557,1139544862318100653),(1558,139100906021032),(1559,8892393620046609809580),(1560,9335174031209408135340),(1561,1058462474557808840),(1562,1121528811319943328),(1563,103367400792108542871592982),(1564,113809252556943),(1565,1139543762806513837),(1566,4722803382616873762841),(1567,604188189569231917139658973359),(1568,1040428282691068039),(1569,1008927827197239452),(1570,73450582465323217091780786),(1571,1121523315976298665),(1572,63140926257734053179022696360545189960),(1573,1121529913046376658),(1574,1121529913046393045),(1575,16712081577),(1576,132504104575136),(1577,8486524694388450672815),(1578,1094477525197996179),(1579,1099011913835520147),(1580,139104396075184),(1581,1044962121035997319),(1582,9150666051479267909830),(1583,8301998709604642725911),(1584,104581012674759272432328730),(1585,1121523315976560841),(1586,133605831155925),(1587,626472622208523650349258932396),(1588,12618090910408166268950),(1589,12618090910408166268998),(1590,1837521980254511180),(1591,224307956056143),(1592,846816880043501910492797386774),(1593,1139547609687883957),(1594,1139544311153000629),(1595,576493741612023834),(1596,1085495068377907400),(1597,284754017687187866719820660761),(1598,12765628834750780792858),(1599,819746951604134034),(1600,9335151511563211866289),(1601,1117024664621359281),(1602,34155733450805529318686769),(1603,12765561280206010277917),(1604,74962367014719950362837190),(1605,68613440138143526198296711),(1606,1058448728716075162),(1607,1396218146784206886),(1608,1080963975791370294),(1609,12081045675),(1610,1094477526070321287),(1611,1094503917571096746),(1612,114852675792881974466011165),(1613,869298094256513184),(1614,563016481593196636),(1615,1747432393037717551),(1616,123709890822301),(1617,1819489987075645487),(1618,102816485294234),(1619,73450914551754740368490634),(1620,16107888737),(1621,1058449279075868826),(1622,1094503917571219669),(1623,1085463729074946190),(1624,76473708765688922161774764),(1625,8486322025257252274310),(1626,139102986346675),(1627,3408064),(1628,1044962122311000233),(1629,1094478076094881962),(1630,8670987648019868237962),(1631,76472675500278829288685715),(1632,8117414157133615882380),(1633,8596975459854200217740),(1634,139102986313901),(1635,12618554794363924963398),(1636,1121529913046163637),(1637,73753441168080973772538068),(1638,1040428282691272873),(1639,106115557187752),(1640,103366643761299),(1641,76473745663680669208248497),(1642,1117024661265326209),(1643,544755278406032920444406988938),(1644,96218677100583),(1645,8634098642579275219111),(1646,1103514961828012178),(1647,132506990272685),(1648,9298023808193931911324),(1649,8966135548799832473746),(1650,1080987069696835680),(1651,12953509966),(1652,8523413684433464967302),(1653,8634085135073625366571),(1654,96718788228419618215272465),(1655,69823804979450584575099014),(1656,1040450824424702118),(1657,11437990232078453981206),(1658,111829918476942290041921591),(1659,576487143736950822),(1660,1396179110363324454),(1661,626472924476781960265416843416),(1662,127008760782983),(1663,8892118859784725340299),(1664,11142342363015744405542),(1665,131954348662863),(1666,108208048433055081740124230),(1667,28723617905),(1668,136905372827849),(1669,16107962447),(1670,1080987069697228864),(1671,131956429406352),(1672,113259361722383),(1673,61661710828967140980301960),(1674,123154966519841),(1675,11142698173774585741350),(1676,4722830383870988599310),(1677,66498779342142890883367052),(1678,869291496649851040),(1679,65289410557456870878118033),(1680,1441214007527989280),(1681,8265006121920630620221),(1682,16107962574),(1683,1085496717980573866),(1684,16913268865),(1685,16644964481),(1686,9298212957725321977899),(1687,139104396075177),(1688,105563586043937),(1689,16106922063),(1690,65893393987035604089716874),(1691,1058448728514699406),(1692,846779546095444141),(1693,6936818043812968784040),(1694,1008925627905581208),(1695,1053955572166901857),(1696,9335169527061367193780),(1697,16107307087),(1698,76473487305652255388516522),(1699,1080987068757311552),(1700,1540347084392824919),(1701,824256600088977543),(1702,1135043461848514738),(1703,1094484123408851079),(1704,1139543212648267948),(1705,102816283992218),(1706,109420848037343917704527946),(1707,136352328212647),(1708,8523328107792261324935),(1709,8523413693231168536710),(1710,1067455927970799786),(1711,1094503917571063974),(1712,8486466149785069477952),(1713,1094503917638443174),(1714,927847086019059776),(1715,12550840490),(1716,11745444009),(1717,117657945514073),(1718,9335142475223409205418),(1719,995415378779332754),(1720,8966158069546815512711),(1721,6862977020473640075402),(1722,139104395583661),(1723,1139539913509134509),(1724,1139539913509036205),(1725,73148683038287243408384145),(1726,981883135527706767),(1727,56826413324833400558870668),(1728,100617462005910),(1729,594269253790217536219755454511),(1730,8265010643115799937057),(1731,1135028616763613340),(1732,968374537145409671),(1733,139104932995265),(1734,8929070911221920907410),(1735,1085473625686311072),(1736,9335142501614574313625),(1737,981897978128900186),(1738,111834271908550282834534450),(1739,563013732679901276),(1740,123155772473377),(1741,76473745663672971553325268),(1742,1139547611231781052),(1743,9335151511563211866284),(1744,626471413208682846405227020459),(1745,6494015110253986848910),(1746,96768768680078),(1747,71032730812578761746538634),(1748,1058470170803527855),(1749,65288156192370657376403591),(1750,129205167055017),(1751,127558516785254),(1752,72845750544066088493457553),(1753,131957099831405),(1754,1139542662825083061),(1755,8744815150663501963406),(1756,4722848421911951171626),(1757,123709286932626),(1758,136905372328105),(1759,1040445325188653191),(1760,1040455770549117063),(1761,792729753027223687),(1762,6899893028269067485329),(1763,788210208870621318),(1764,96217066512527),(1765,1843290),(1766,123703447494685),(1767,96768768532615),(1768,130304208887976),(1769,1085466478122492072),(1770,132503232192687),(1771,1058470169796796589),(1772,1085496717980590253),(1773,130303873360038),(1774,8633913992795529773222),(1775,128655344132265),(1776,842273747645841542),(1777,111225640025577860217970735),(1778,132503232192657),(1779,16107962497),(1780,8965964399369407144070),(1781,9664471119),(1782,13825605729),(1783,136905372336297),(1784,132506721837225),(1785,579409137541858145247805128840),(1786,1139544860908757149),(1787,11806479223652350337056),(1788,1117024664621359272),(1789,16108036313),(1790,131945757810735),(1791,1094503917571219657),(1792,9298276039463032750258),(1793,73146875099735434166681735),(1794,132506721837201),(1795,13208386729564038815782),(1796,128106460790951),(1797,1085471426126151848),(1798,1134986279256858703),(1799,130302598029450),(1800,927827294809759772),(1801,8744810635517526139046),(1802,106115154411688),(1803,12953510060),(1804,133605830926517),(1805,138553499271261),(1806,8892384588107202551974),(1807,15385147569556775731260),(1808,1116976276981891161),(1809,67706930240855147390500897),(1810,9150666051479267508390),(1811,1116971881083052111),(1812,111830250545370408986271794),(1813,106113677393936),(1814,1085473625149341856),(1815,8892123369431062618246),(1816,132506654728361),(1817,1695834),(1818,8707921672960638042284),(1819,824254950284607626),(1820,932341339932188806),(1821,76171182140359338062487722),(1822,13355924648408021327914),(1823,9150670528137773056152),(1824,139104395591853),(1825,981870491076845706),(1826,138554573168781),(1827,1794144),(1828,7637744776267170939016),(1829,132502896615595),(1830,103366643605651),(1831,8633923006042299809964),(1832,15034073232),(1833,1139543211641249949),(1834,1040455772226838663),(1835,9335169527061702738093),(1836,1139541010403442861),(1837,842273747646120104),(1838,74962440590001220902715544),(1839,8855491099955487432747),(1840,8043694750228364476572),(1841,108203325485551235583762502),(1842,13872528070710125273191),(1843,1058449279075877039),(1844,1139547611231699154),(1845,133605830647955),(1846,8670811983992216232071),(1847,129758144053323),(1848,106115154477228),(1849,11806425149670160719904),(1850,788210208870621322),(1851,15033032721),(1852,37782879876059936313393181),(1853,8080516175280025903165),(1854,601707170301409581416318328979),(1855,103367622207080622914215958),(1856,1117025214175879373),(1857,931042135330241528719900909616),(1858,842270998598623371),(1859,932341891634372743),(1860,316949224232528772159135670297),(1861,76473561196225635710099634),(1862,4464634536726975143968),(1863,9298240006267967250602),(1864,69823804974949733793865862),(1865,8389369885),(1866,563016481593065532),(1867,510091144433862215064691474567),(1868,1139544860908806312),(1869,132506654736553),(1870,132506654875817),(1871,16309346410),(1872,8080516174183870578843),(1873,126457662332999),(1874,4361114253053664262018694674227336),(1875,15503081578),(1876,8892123347439554625596),(1877,1139531664957333621),(1878,136901480054956),(1879,16711606444),(1880,1139513522210095258),(1881,576504187979350030),(1882,846779546028318867),(1883,9298122867041077305433),(1885,8486484121854260568154),(1886,8633913996085943459883),(1888,9187564043226314096814),(1889,96768767647783),(1890,37222846517228019213326997614924824720),(1891,70729023428980979902242951),(1892,85768014356507),(1893,3431472739662302363654),(1895,797233352721899662),(1896,1139544311555645621),(1901,1080969475564880044),(1903,563013731606028348),(1904,837769598330101899),(1905,594269253716565678909459382412),(1906,869298093920878737),(1907,1013416031648342161),(1908,136901278662809),(1909,16711516313),(1910,1099011913835569335),(1911,1139516820207960209),(1913,14020088509750865256508),(1914,9150666051479267508263),(1916,1824026575072108616),(1917,98967926202513),(1918,37782510950181813489213480),(1919,1040455772629491847),(1920,15053088161831360036940),(1921,846779546430816403),(1922,74962256293718159898493070),(1928,136353804386393),(1929,1058442681200550027),(1931,8523413693231168536719),(1932,824255500577259655),(1933,581894085117500871670836232337),(1934,9187573052624927580329),(1935,8892389117549044465840),(1936,132506923163821),(1937,1121520017038639257),(1939,8892366571509669814442),(1940,8966135553199758000274),(1941,1035927981732978822),(1942,1396207697397170198),(1943,9298275989428407902297),(1944,66524815949856),(1945,106114617417881),(1946,579425760714622238660811366566),(1949,9335137998015349260457),(1951,9298167937122211668057),(1953,9335137999113585819817),(1954,1013430876934217881),(1956,1139547611231649980),(1957,4722884429816101527578),(1958,299615645535516606649866469382),(1959,4612194960923368480800),(1960,132505983983792),(1961,132506923311277),(1962,136902151078056),(1963,1053939631262097546),(1964,9335174031210683621558),(1965,1134986279256989775),(1966,8892199941072504553632),(1968,1085491218207965337),(1969,73450914551752541345202310),(1970,132506990272657),(1971,129206173704365),(1972,11585037196439035723823),(1973,6494033124652764766350),(1974,16980476085),(1975,111829881547431942942285874),(1976,132506721984692),(1979,508942496047685664),(1980,139104396075057),(1983,132506990280873),(1985,626470808782878217314353496270),(1986,138553095626845),(1987,9298276025712023183453),(1988,1134960438518939680),(1989,12282331289),(1990,13651113095329869389874),(1991,8892199941622461694112),(1992,134154512908402),(1993,4612231007314721300512),(1995,8634040080387332194393),(1996,130304678666394),(1998,932341891634348167),(1999,3288653839),(2000,113813010628679),(2001,4722884447410435317786),(2002,8928800643011368902682),(2003,1058458625931436205),(2004,563003284097597469),(2008,9187573052623585460403),(2009,74962256293718160435437736),(2010,1121528812594897041),(2011,932341341542989959),(2012,136905372475561),(2015,15200693613226256236561),(2016,576496489585704977),(2020,842269349196734606),(2021,1135020364117450849),(2022,1135039062526771324),(2023,83568722632727),(2024,1085496717980688557),(2025,824254950418817166),(2026,100617059377294),(2027,139104395567249),(2029,869293695404581009),(2033,9334921796642510594208),(2035,1139547606465912911),(2036,119857236893723),(2037,1085468127255666827),(2038,1062962773569437793),(2039,1139543211641364653),(2040,6494033124652764766344),(2041,76471494642924289358757920),(2042,105563317608481),(2044,2596433184796258281169245700333590),(2046,6936818045460759527558),(2047,9298140877039728304144),(2048,134702188167317),(2051,56825306493165181198278796),(2052,1135012669683662880),(2053,139104933027954),(2054,8043645170493577388096),(2055,105561706692640),(2056,7084391982655930638369),(2058,15200693613227061542941),(2059,576496490391011357),(2061,139104932995217),(2063,8892109854235006476430),(2065,1085497268139008167),(2066,15034146960),(2068,4543794599349140874029354768793736),(2069,576514084724908058),(2070,6383294111765278867592),(2071,1085463728873414795),(2072,11585257889863274291250),(2073,1085468127255675049),(2074,119857237680263),(2075,6899861494274374975636),(2077,134702188298408),(2078,119859250946183),(2079,8707655931444491026493),(2082,139101979648157),(2083,13208904651218371756102),(2085,9335147005211651268781),(2086,9335174031210683146397),(2088,576522879072854048),(2090,132506654679185),(2091,132504641413265),(2094,737358),(2095,4612208489316584267835),(2097,72540013752862732687106080),(2098,842272098110193806),(2100,614088988730388065260259180682),(2102,4021822599817633267728),(2103,1094498968694833299),(2104,1094498968694874259),(2105,4868253726446106077655088279683208),(2106,1049465170840576134),(2109,114852565058373786924490781),(2111,75264524642109967430238414),(2113,69520134529876093897367686),(2114,534854175943384603354314457224),(2115,76473450479738995181469900),(2117,136355549028477),(2118,8634058124473125273682),(2119,9335147006313444819122),(2125,41875712506513726834234108301695213647),(2126,797205857883873312),(2127,1008912431550955553),(2128,72540161344831921641349179),(2132,316950433453541330714326736956),(2134,72846414752945283790135462),(2141,896306371543924372040243961903),(2142,109412398870107956041179215),(2144,123158188490785),(2145,15385638513042443165722),(2146,8634004038394227417114),(2148,1085463728604979342),(2151,1085494517279613073),(2153,65289927079803932852248712),(2157,11806492730053185994799),(2159,1139516820342177945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a091cf8f0de1 0x1b143f946d79c4e 0x153c04246c58fee 0x389e5928c588fe7) (w 0xe4c31786051c2d 0x16441c981aa9d73 0x211c2a88839096e 0x6ae042818d0ffa)) (q (w 0x3afe1758e411ce1 0x17d403d870d1065 0x2c9435b882f138e 0x3afc129839104f2) (w 0x3ae442083e50356 0x38ac3f9883b19ce 0x2142b480850aba 0x1fda0d5cce71a06))) (q (q (w 0x31d21c8c7f90d7a 0x8ac0d1470d86da 0xa245cc80a914b6 0x6ac66a82f1138f) (w 0x87c657882e9733 0x26bc1c8812300f6 0x6ac67382f11c2e 0x20ba091c0791732)) (q (w 0x1bc403d82eb1fc6 0x339c5cc81230d8a 0x26ea091c0790356 0x211c421883f1d46) (w 0x289c1ca43919072 0x20bc70b86c584d6 0x6ac673841b1a22 0x12dc4f84b9980f2)))) (q (q (q (w 0x340e3628d1c98eb 0x2e64178807904ee 0x3a544224d1d8356 0x274c1ef87d69c57) (w 0x276c41988490a36 0x8547778395102e 0xbac0d1827d09d2 0x20ec0d58b9905e2)) (q (w 0x48c3f98d1d105e 0x1e45cc82f1138e 0x1af443c41238356 0x6ac62847d790ee) (w 0x17bc46949c79c2e 0x13d436983df07ca 0x294440446d38896 0x211442486d3116e))) (q (q (w 0x26343d688eb1072 0x46414a8ab90fa2 0x1bc42a883350662 0x247411482f31a82) (w 0x339c1ad8c9b072a 0xbac4e387f3010a 0x38a442346d38356 0x1b4c7384b999076)) (q (w 0x350c67346d385d6 0xbc44b44c51938e 0x2ab440b49698356 0x17dc7cb4d1d9066) (w 0x20ac3ae88290f8e 0x2634393833b0afe 0x1a648458ab912e2 0xfe41cc8aa68f8f))))) (q (q (q (q (w 0x1f1c700857d13a6 0x20c0e082e31086 0xbcc10f86c50496 0x25a452d837d0456) (w 0x339c20d82771dca 0x1a644e380850aa2 0x314417887f30da6 0x3c6c1ca40858356)) (q (w 0x3f6a179c41b04fa 0xdf662882f105d6 0xbac0d182f313b5 0xbc4042882f06fa) (w 0x1fcc673869918a2 0x212436989c70356 0x142c4c68c86810b 0x28ba175cab90896))) (q (q (w 0x20cc421892d0c42 0x48c3f9883b0466 0x2ae451886d3138e 0x210467387d312be) (w 0x48c66a86d68247 0x2b92091cce7138e 0xbcc70a437d83d6 0x6ac1788ce70466)) (q (w 0x212091c12318a2 0x48c41782f112fa 0x3d6a042c2f50356 0x32f2091c8430d7e) (w 0x3a8c24641ab8402 0xbce258878285e3 0x7c41f285131325 0x210440b88331d92)))) (q (q (q (w 0xabc41b883b107a 0x1544042882f090e 0x1392157c5590aaa 0x3d943ee42f58aa2) (w 0xefc21a85f5105e 0xf9436083491662 0x210442488171066 0x273c41b883b107a)) (q (w 0x267444e8846877f 0x183c0664487907a 0x10cc243884315ee 0x8b47f34487907a) (w 0x20c2272caf71e92 0x267437346c5810a 0x20dc243877d09ca 0x20ec41e88170a26))) (q (q (w 0x11543378290890f 0x68c55884510afa 0x210c1828b251536 0x3ea441a82ff0866) (w 0x121c42486f5106e 0x205c2ac8b45123e 0x155441d8551107a 0x21243c184a50ffa)) (q (w 0x20ec41e8b45090e 0x15442aa85590ffa 0x284469b4291923e 0x139665a81a2890f) (w 0x9341dc82291d1e 0x6dc1048a111316 0x99447785a30012 0x117c24e84550c9e)))))) (q (q (q (q (q (w 0xee648f8a8d0af6 0x32e2243c4871b4d 0x1b4e6ec81a30b7a 0x35e46538ee11c01) (w 0x68c7d981fd1bae 0x2c22369c57b0da6 0x3a3c12647c78c3a 0x18a2414ca110fe7)) (q (w 0x103c301862f17c2 0x22760eb8e9a9057 0x57c496c00f0521 0x32f45088a0f049a) (w 0x3914114822d0446 0x15445d3891f0c3a 0x2c2422a864d0906 0x25a61ce85590aaa))) (q (q (w 0x212470d8ab31065 0x7b400787fd107a 0x2142a885550466 0xb9401084a283db) (w 0x6cc7f5824f0012 0xac40f6882f04ea 0x1d942fa8455174e 0x31941cd8b290406)) (q (w 0x2c244b486050346 0x7b62aa8559073a 0x25f60b1815b0875 0x20ec41e86f51091) (w 0xcb44be86f58ffa 0x32f450783349327 0x271c56b8992938f 0x18140d18487001e)))) (q (q (q (w 0x3e425149939612 0xc9c65e80030786 0x338c243800f1326 0x25a430281a303da) (w 0x156458482030eca 0xe6c48f85510aaa 0x2ca45d38c65073a 0x11543268483189a)) (q (w 0x23844ff881483db 0x9c83248159186 0x25a607884a30042 0x8143818f2b0e11) (w 0x276e39f88649327 0x33cc4ed8ef31075 0x1aec39186e70f8a 0x264c06f833b076e))) (q (q (w 0x25a41e180090946 0x1d9414a8559001e 0x1a924b4c5510aaa 0x20541db833b1c36) (w 0xfae3e483ea902b 0xfac0b18a631fe9 0x25a440a8e1b107a 0x1b9c3be87bb0f8a)) (q (w 0xedc1ce855919c6 0x193432b8551189a 0x2e9c2aa81ed08aa 0x31941cd8b290eca) (w 0x1f2671088fa8ecb 0x1f242888f2f11f5 0x1b9c3be83eb1f0e 0x28121f5c3b71fea))))) (q (q (q (q (w 0xf0c01080270006 0xfac00780f30946 0x1d9404282b1107a 0xe741cd85510ab2) (w 0x195c5948c4d18ca 0x15540f684550c9a 0x374c71243eb974e 0x70400482f700ba)) (q (w 0x3c1328c4d20e2 0xc323b2c3eb0aa2 0x34923e4c59b03ce 0x128c3e485951656) (w 0x15643b28ce30182 0x31345948c65073a 0x2e9c0f684550aa2 0x1540b0476587d6))) (q (q (w 0x56a3e4c1370266 0x313437a45b18b62 0x3fd45d385550aa2 0x2b9c18847658eca) (w 0x1d9404283eb189a 0x25a63178d24902b 0x6247728993845a 0x37443158a1493b7)) (q (w 0x24457e824d0b2a 0x674007897713b6 0x5fe0bf896693b7 0x276c0d182111999) (w 0x128c40a800f12ee 0x338c00280070182 0x15442ac8765010a 0x7b422a8b2918ca)))) (q (q (q (w 0x1d962a8883d07d6 0x3f2440accaf1429 0x1c240db82450346 0xac476f833b0e06) (w 0x1564424892f040a 0x25de0d282da848b 0x1c2a4edc2950e06 0x1a9445989cf1c62)) (q (w 0x1c8c4ed833b1636 0x216437386bb0f8a 0x24bc12288b11172 0x154462683b704ca) (w 0x7b422a864d0cae 0x1d9415883eb0aaa 0x7b63f68ba71652 0x3fd45a2835d14c5))) (q (q (w 0x8c251424582c6 0x71a132c3bd0b46 0x1c2c1484859913a 0x21642cd85bd113b) (w 0x914132892f11ce 0x1fb40f6800f1c36 0xedc1f587650562 0x31945d38b29189a)) (q (w 0x15442aa855908aa 0x33a40db889c83db 0x2bfc497849d0b46 0x33a132c2b103da) (w 0x33e0db8cb903c6 0x68c2de90230b35 0x33ba1f5cfef0c1a 0x29040d1839f090e))))))) (q (q (q (q (q (q (w 0x7b42aa85591aee 0x317425147658562 0x2cb41cf86490766 0x130c47d4859923e) (w 0x2a7a4edc84711cf 0x276c5704a4186d2 0x244424e864d0cae 0x15644cf88590732)) (q (w 0xad415880f90aa2 0x2e541f5839e93b7 0x7b448f876513b6 0x1a3c251426584ca) (w 0x29414743eb8c9a 0xe262198388851f 0x994574889d125d 0x1a3e020902884cb))) (q (q (w 0x12843859001121e 0x3c2cc8307125e 0x68c2698b9d0aa2 0x994326869115d2) (w 0x243c4e0868e8943 0x127c4978bad0e16 0x2e7426981a30942 0x99400781ed15d2)) (q (w 0x2eb46ab44a18aa2 0x68c2a8800f02d2 0x33c2508265125e 0x33e2a88265001e) (w 0x99665c81e31999 0x33e2a880cf1079 0x1286037836502bd 0x6944188999161d)))) (q (q (q (w 0x33c1de85990b46 0x160c2a882950562 0x1a3e1ff8418819f 0x144427889531321) (w 0x1ada3b2c891113e 0x193a44ec3671cb2 0x195424e85990d22 0x68c44e8683113f)) (q (w 0x12742cc85a303ba 0x247c06786550c9e 0x2e2c48840cf83da 0x1a2442349538c26) (w 0x16ec4cf87d111d6 0x254c1cf45bb8b4a 0x16640ee81a30b76 0x16ee2a8849d0b46))) (q (q (w 0x38024a9c60f1715 0x193c32b889f0b76 0x16ee0f6891f0caa 0x168a44fc5511259) (w 0x127422f82b705c6 0x21624ccc0cf0b76 0x184c3048e2505ce 0x227a42cc19d0c1e)) (q (w 0xddc10f822512ba 0x247c33688590d6e 0x276e348859a90b3 0x276a1f5c3eb0b31) (w 0x68a570c64d05c6 0x2b84341885915ce 0x266432685bb03da 0x184c1b886b690b3))))) (q (q (q (q (w 0xe7c0f381a3061a 0x7b448f879f0b36 0x2664326866d10b2 0x252c2de902295c3) (w 0x2e541cf860d0d6e 0x15442ac8ae11a4a 0xa424a5c1ed123e 0x7f46534ae182be)) (q (w 0xbd4308893695cb 0xfac4ed81c70b2a 0x2ba45ce81a3073e 0x14060894b15fe) (w 0x2664326885919c6 0x33e0f680cf0b76 0x68c1f5c1fd0999 0x400483780dc8b2b))) (q (q (w 0x105c20885ea81bb 0x184650781368b77 0x1952414c8291979 0x302242cc45f056a) (w 0x68c0f6839f0b92 0xbd44158b090c0a 0x27922e4c5550ab2 0x29f249bc2f503be)) (q (w 0x384c007494b961a 0x68c5f683150c5e 0x15442e481ed05ea 0x26664a58937010a) (w 0xa040cc8161055d 0x15441378227044a 0x3c06d8085123e 0xbd4157c55104de)))) (q (q (q (w 0x2bf602d813693b7 0x68a586c26d1a1d 0x17240f6899913b6 0x252e4a5893720e2) (w 0x1cc0cc813719ad 0x942036c06f00da 0x1952039ca0503f6 0x1a0a173c2e7093e)) (q (w 0x276e0f6899985f6 0xa444ed82e30c9d 0x9b440a42e39296 0x205641e824d0346) (w 0x364c2888a87106d 0x205404188491082 0x24222883d0f52 0x17242ac864f0c9a))) (q (q (w 0x24dc83885090aaa 0x252c2a8800f037e 0x289a284c1ed1332 0x1ea60b085b115fa) (w 0x9340af81fb026d 0x371c036826d144e 0x1b40df87a90332 0x8944c941fb810a)) (q (w 0x7ec0e5903d02be 0x36c0d1808500da 0x15442ac82e30a12 0x155406781ed123e) (w 0x1b64a5893720e2 0x8740fdc62b1a49 0x68c1b2891d0446 0x40d474281ca85c7)))))) (q (q (q (q (q (w 0x68c34882e30262 0x2aac1588af90d06 0x24dc4a582e700da 0x15442aa855920e2) (w 0x343a036c0cf03da 0xb8e2ac81cb8aa2 0xb9e5138fc914ae 0x8840e5c0a70395)) (q (w 0x7c0e48559099a 0x33c03681cd0032 0x15646874509833a 0x154458685088f53) (w 0x33c03681c90ab2 0x9bc5f64509833a 0xb9c49986830a12 0x7b40e481cd003e))) (q (q (w 0xb9e0ce806d019e 0x3872284ce6b15f9 0xefc692481584de 0x17242a885550ab2) (w 0x1a0c22882f4877f 0x24de0f6806d1266 0x252e00280070121 0x117c0af80bb0ca9)) (q (w 0x21c1258dc7043e 0x142448f826d00de 0x9bc68745098aaa 0x172417380730a12) (w 0x264e2ac8551077e 0x14244c98e1d1a1d 0x17242a8855900e6 0x41ba173c3bf05ce)))) (q (q (q (w 0x1162284c0db0176 0x16c473587c9044a 0x15542ac8199107a 0x142449b83bf123e) (w 0x7b42a882e7001e 0x210c219876488b3 0x39ac6718445107a 0x15542e485590232)) (q (w 0x1a0c7da85510cae 0x116403681ed1266 0x20f41c488428ecb 0x16c40af81630676) (w 0x11647da806f0eca 0xb9c007882f0a12 0x195c34183bf126e 0x15442aa85591266))) (q (q (w 0xb9e03681ed123e 0x6560cc84a10329 0x29b41ad822115c1 0xb9c48f8551032a) (w 0xa420cac1ed0a12 0x14241738195206e 0x11441db419583da 0x43120ccc4150a92)) (q (w 0x6641c4c83b1c36 0x15442ac81950232 0x6562aa85c903da 0x1334136826f05c5) (w 0xb9c0ca800f03f2 0x1b40678551033a 0x29520ccc16b032b 0x22b444988bd16e6))))) (q (q (q (q (w 0x92c0f58a150a92 0x15542e485590332 0x426a0ccc551001e 0x3ffc3f582751bde) (w 0x383436084350346 0x1a22171c8371a7e 0x1f4454388eb0d36 0xedc4608a55088a)) (q (w 0x37bc2d281eb15fe 0x22f413a86310496 0x22b444981a31186 0x7b42ac819905c6) (w 0x3c0ca85550b92 0x9cc6e241998aa2 0x68c2a8800f05cf 0x66642c81950332))) (q (q (w 0x2d421083ab0001 0xf940f9908d0272 0x210470d82910712 0x156468c88371076) (w 0x1b0449187570aa2 0x4e402440018aaa 0xe2403f807d211a 0x156441b8e1b0522)) (q (w 0x1b0400085510aaa 0x15247dc83b68003 0x441f4049882a 0x20bc41880019092) (w 0x68c42c831705ce 0x172403681950332 0xb8c50a407d819e 0x1f43f08001105e)))) (q (q (q (w 0x172406781ed0ab2 0xc5c0ca806d0aaa 0x62a8883d0332 0x1fb42f889c50345) (w 0x60ca85590002 0x240203ec4331321 0x21b41a38345087a 0x144428e851f1636)) (q (w 0x2ae44b8807d083e 0x68c42181cf1f96 0x15442a485550ab2 0xd0c182888080fb) (w 0x22f443788bf1636 0x154403e81a31186 0x1fe00787e680fb 0x1c444178d110d71))) (q (q (w 0x1aec1298275050e 0x1f40d180491bde 0x449986570d06 0x15642e4806d032a) (w 0x606781ed0aa2 0x27fc3fe8ddf001d 0x26743e888eb13ce 0x15440d1883d0aa2)) (q (w 0x254c00089330cda 0x18ba024c001123e 0x40f6860f055e 0x7dc1cf406da0e2) (w 0x7b4036862f0c1a 0x5ac024807d8002 0x1f2024c04900da 0x24cc03681a303be)))))))) (q (q (q (q (q (q (q (w 0x2bda024c0490cae 0xbd2036cf49151e 0x238c34440498092 0x1f64cf88bf1182) (w 0x1f444758e651085 0x211a05ac83f108e 0x31da0cac83f1cca 0x20ac84341999d92)) (q (w 0x1554000804905ea 0x125453c40498ab2 0x247c3368e6900da 0x35a4007406d8002) (w 0xda4193829103e7 0x247c2a8864f0d6a 0x2db20fbc0490002 0xce4098805b1d9e))) (q (q (w 0x45c0438196855f 0x240da80310052 0x155406e82af040a 0x127c024885903da) (w 0x3c0fb8649093a 0x295442040318aa2 0x20dc157c83b01bb 0x1adc19885f503d6)) (q (w 0x247c20a803106d2 0x154400784870002 0x19242ac85550092 0x3b12018c30303ee) (w 0x674306839f1b62 0xb8e1b486b71a4a 0x9c40eb81e11d2d 0x79c3188a1a83c3)))) (q (q (q (w 0xb8c531818303c2 0xa441b489810012 0x247c2a880310a12 0x21642ac800103da) (w 0x127424f806d0092 0x29a2018c1f70c92 0x12424f803103b2 0xc9c0f9830e8063)) (q (w 0x271a0f0c6b716a2 0xf0c1cc86190416 0x15640e541f38006 0xed4010839f082e) (w 0x7b431881f3125e 0x19542ac8555019e 0x193400086ab0092 0x390c0c18a1a8397))) (q (q (w 0x181c1ee839e83e7 0x15440f98335041e 0x1242aa800103da 0x18c4036830f14c6) (w 0x12453e80f11b9e 0x128c32680010d56 0x12442c80090396 0x1c0c00780f883e7)) (q (w 0x72c25181f30006 0x79c0f281e10d56 0x247c2a881df03b2 0x67403688590002) (w 0xc453e864d0caa 0x2f4c3ff40318092 0x239c43141cb901a 0x20f420a81cb0bf2))))) (q (q (q (q (w 0x193435581e08397 0xc424a865514fa 0x247c000804900da 0x183469241e18aa2) (w 0x1adc018855111e2 0x156448f800103c2 0x186413a89c883e7 0x121c0f984eb0732)) (q (w 0x7b42a885550ab2 0xc40ce806d0092 0x247c00081e10d6e 0x20fc831884683e7) (w 0x20bc007897d1a1a 0x24c0c1829083ef 0x7dc53181d90052 0x18644e38acb065a))) (q (q (w 0x6742ac85551392 0x29f424c849b094a 0x78435b80cf0092 0x125432a891f0002) (w 0x13ac1ec83990a12 0x1b40f681f3001e 0x34320fbc0310aa2 0x23cc4be87330716)) (q (w 0x1e4049823d0506 0x7ac565832d0052 0x6744cf8619138e 0x75c129882f001e) (w 0xb8c14281ca85c7 0x13ac1cc83d903ee 0x7cc007882f0a12 0xa5432b81e10d6e)))) (q (q (q (w 0x126432a864d14fa 0x154401884950936 0x406781ed123e 0x1b402485590aaa) (w 0x72e44e81a28063 0x3c0e582b10621 0x1adc11484cc8397 0x22741b381f90562)) (q (w 0x1b401881cb0346 0x154406780010092 0x155437a4001923e 0x20f412286f48063) (w 0x2c32024c2b1001e 0x15640248d3914ae 0x3a640d185510aaa 0x12648f80010c8e))) (q (q (w 0x34e452b8b0d0345 0x1b60d185510ab2 0x1542f7841107f1 0x126401440cf845e) (w 0x173c04980450936 0x3984004839909d2 0x15542ac806307f2 0x1162a8800f066a)) (q (w 0x740538d1108c9 0xf6c1e984a301f2 0x3d9c5f786970b9e 0x3d4c06780451f4e) (w 0x15642bd81c90616 0xad432581a30aaa 0x12419a8e990562 0x1b44178551001e)))))) (q (q (q (q (q (w 0x11648f80010c8e 0x131c185827f1545 0x15f417a8af50b72 0x124036800f008a) (w 0x191c15881a30aa2 0x27dc4b440458002 0x15442ac80450446 0x243c68740458346)) (q (w 0x289c125801f0012 0xad42ac8291001e 0x191c74c8ce1064e 0x1141ad8365123e) (w 0x18bc00085510346 0x191c74c822d19c2 0x1141ad8365123e 0xa42022c0010346))) (q (q (w 0x1a0c024c4a309a6 0xe641ce86510786 0x241fc8e4308be 0xd944e9903500c6) (w 0x1564100857b0662 0x354c48f889d0aaa 0x18e00081a3008a 0x117c12585970091)) (q (w 0xcc40048e43044a 0x15f444f81f91d0a 0x354c2aa903500c6 0x12600081a3008a) (w 0x7e4036c00f0615 0x154402483650662 0x132a024c1a3008a 0x16fc48940f98d26)))) (q (q (q (w 0x247c328869708aa 0x15644c083ff0afa 0xcc411082230aaa 0x31fa0e4c0f906b6) (w 0x72e25185a11c9a 0x1a440e583b31225 0x3e40e486450cde 0xcc41ff82230442)) (q (w 0x2eb41ad800f1302 0x15542a885590092 0x15f448f81a3008a 0xcc2024c00100c6) (w 0x3f2207cc35b1936 0x3fd459e800f010e 0x354c0b180f92022 0x72e23e86828393))) (q (q (w 0x117c2cb86510946 0x8940988e430496 0x7e4742833106ca 0x247c44e80010aaa) (w 0x3c37a41e19aa6 0x15440e4804903c2 0x68c022889d0aaa 0x4031857d123e)) (q (w 0x24b2024c551107a 0x1246b8894d0c16 0x1142aa8d530aa2 0x4031857d0346) (w 0x12542648b3e808b 0x20ec68e88488093 0x15541488307076e 0x37b2031c0450aa2))))) (q (q (q (q (w 0x1564031836f175e 0x15ec2ca40638346 0x1544031883c8393 0xa442748dea80c7) (w 0x3c41b8551107a 0x68c2a8855900c6 0x13a44b3807e80c7 0x164c0fd407f82c6)) (q (w 0x41c25141e18496 0xe7c18881130766 0x184c32286730afa 0x1adc35a8f490c12) (w 0x214031837112ae 0x18e00081a3123e 0x41e7a4822d15ed 0x15f410f822d03c1))) (q (q (w 0x1adc3078d248227 0x154400785590226 0x331448f80010346 0x2c32089c1a3123e) (w 0x18bc67241e184de 0x208c00441ed9fda 0x5f40378cc102ba 0x7b4620900903e7)) (q (w 0x7b60f0857d082a 0x2cf48608c4103e5 0x13245518d2483e7 0x371c22f80ed0946) (w 0x376c0e185970b26 0x247c0f081f303da 0x1544007857d0ab2 0x7ee1f285da83ef)))) (q (q (q (w 0x374412681f71ca1 0x15f448f81f303da 0x18c007811303c2 0x15642a880010346) (w 0x3f3470d86a683db 0x7ce20a86e70f8a 0x18ac0f98db31f99 0x87c116824b0b26)) (q (w 0x44c0f081ed0676 0x68c2aa85590afa 0x154400780630002 0x7247908b0c8227) (w 0x15442ac800f0226 0x4092089c0010346 0x2acc3fe41c98aa2 0x212470d8833106a))) (q (q (w 0x37943c641ed907a 0x7b421985f51086 0x15640e4883d106e 0x18c08980450aaa) (w 0x130c3d341c98aa2 0x20f441a87fd108e 0x44c0e48107149e 0x18c0d1891f0aa2)) (q (w 0x247c0838a028227 0x7b62fa878c8393 0x7ce5e786c304a6 0x17c421a874f0fb9) (w 0x15642be8837107a 0x1f3c42341f78aa2 0xd0c2198bb71086 0x386c41988350ffa))))))) (q (q (q (q (q (q (w 0x293c41b883d1092 0x15542ac81c903ee 0x21c72841c98aa2 0xacc0f0805d0012) (w 0x15ec0e0896b00e6 0x3cc2a8800f0ab2 0x1241cd8ac483c3 0xacc32882fb0d06)) (q (w 0x784079855908be 0x11403181130392 0x3c4a024c0010346 0x99c3ee41f784da) (w 0x99e41a82459086 0x7842be8f211429 0x18c08981c9001e 0x40d18551008a))) (q (q (w 0x38dc12542e38ab2 0x20f4171826d03ee 0x7842be81fd0566 0x18c0e48551001e) (w 0x11400081130346 0x7dc171883c85cf 0xb9c6c480490012 0x7842be8551001e)) (q (w 0x11403181130392 0x23d2024c0010346 0x244065810b0212 0x89451389390012) (w 0x191409986b71b12 0x307460786090c8e 0x3cc0f0857d0092 0x18c08981c9001e)))) (q (q (q (w 0x15542ac81a3008a 0x116000891f0aa2 0x3f4c53d890905d1 0x370a024c0450366) (w 0x1794268406384e6 0x434a065c62f0c62 0x9cc06540f391e2 0x3c4c024883d0be2)) (q (w 0x1142a8855904e6 0x2612024c0010af6 0x1243d4410983be 0x17947bf40498aa2) (w 0x9d406582752066 0x42bd80450092 0x15542e386f48093 0x1544024800f149e))) (q (q (w 0x11460480451a5e 0x36e474f404985ea 0x42e0f588371076 0x20f474d82871bd5) (w 0x124000857d05ea 0x156441b8551008a 0xa1474d857c8093 0x44e0248001008a)) (q (w 0xcec0f387c50e5d 0x386c0b183950dce 0x267469786f51092 0x44c14285510aaa) (w 0x4ce02480451f72 0x15ec09980cb001d 0x42a882850226 0x60248085008a))))) (q (q (q (q (w 0x6742be8cdb1e69 0x600082f4808b 0x3a92024c2710089 0xd8454f81610056) (w 0x3542a8800f123e 0x2122089c17d0002 0xb44000891f1456 0x148469941338002)) (q (w 0xbfc34c88370dea 0x15542a887ed0266 0x2099c0010ab2 0xd6437941c985fa) (w 0x72409941e18556 0x3c13d82f48267 0x258c3f141c98aa2 0x20dc21a8e110fca))) (q (q (w 0xa1e09987ed0ab2 0x1944143845f009d 0x72416882cd058a 0x726000855504a6) (w 0x67c2ac8e2f1429 0x93a143c7ed0002 0x45c1438019002a 0xb3c3288495093e)) (q (w 0x3c00082d1058a 0x4cc2a881970392 0x20c085824c850f 0x10542be8c410012) (w 0x13342f2878c8217 0x40cf85590772 0x15440e4800f0fda 0x422f8c5685c7)))) (q (q (q (w 0x1564171810a85cf 0x154400781330aaa 0x108c17382870392 0x15c4211410b8002) (w 0x20ca085c0010216 0x42a0e4c84903e6 0x21e2085c00105a2 0x7ce4db881b06a6)) (q (w 0x37d2085c10b0521 0x1f240ad42878cea 0x72670d81c88523 0xab41488163106a) (w 0x156415582c9058e 0x4cc3f685510aaa 0x247c000810b050e 0x30842228a848593))) (q (q (w 0x32dc10390c285c7 0x46417186f5001e 0x7241b083330662 0x105441d88351c36) (w 0x42c48f82870592 0x154400087ed0266 0x19420e4c5590aaa 0xb2600082c905a2)) (q (w 0x117c08982cd0521 0x293c06a82c9093e 0x42c0e48163167a 0x247c2a885550266) (w 0x293c018410b8002 0xbbc2a8808505da 0x42c16882cd0d6a 0x17ca000c91f0002)))))) (q (q (q (q (q (w 0x15ba018c5eb1ba2 0xe8419b410b9702 0xa544b541138e42 0x18d42b8857f0c86) (w 0x72623d8c788267 0xb262bd8ae90061 0x2b6a171c3031679 0x2afc43d42e78ce2)) (q (w 0x40c2187c4151106 0x247219bc8170682 0x1f9a059c0b3041e 0xda421d42e385c6) (w 0x120c46f434586be 0x37121a3c15b0666 0x14fc5b28347024a 0xd147728a4f0876))) (q (q (w 0x1ada1a3cefb02c6 0x35a4056832b1c1e 0x2fc05c81170ace 0x2fe0038037024a) (w 0x399c1998b39168d 0xc9c6b4432b9076 0x10846ad8ea28713 0x248c5da87570ae2)) (q (w 0x20e441b8079048e 0xf9405583b583d6 0xe2464683391082 0x18c6e280bf0656) (w 0x105441d88370aa2 0x3bec181854f0aa6 0x22c84640bf806e 0x20ec05588390896)))) (q (q (q (w 0x142c29a854311e2 0x290465f8117108a 0x399c00280d31c9a 0x2dc400443b986d2) (w 0xda45e283b9077f 0xdc77d84152182 0x25640b18347017e 0x368a05fc19d068e)) (q (w 0x3c0448543479df6 0xe1428f855f04c2 0x198c4b88733148a 0x2c6c65b86e70cca) (w 0x210c41a84151082 0xffc493824a87ff 0x7640f388470c62 0x212418b82330612))) (q (q (w 0x2fc19d8303107a 0x22c4b444119df6 0x20ec225908c883f 0x56c54a841e8847) (w 0x20c808800901a6 0x430441e819d010e 0x2ac73381630606 0x3bec01b80bf0822)) (q (w 0x2e1408b441182c6 0x107e09280d31c9a 0x153c74984231071 0x205c42488450aa2) (w 0x135c26f89348847 0x3ec72680b9022e 0x107c04584231672 0x105401b8e67068e))))) (q (q (q (q (w 0x3ee77d8dc50606 0xf940ec83b5049d 0x20dc41d8c8d1082 0x153c09283390aa2) (w 0x3ec1bf83890aa6 0x37141818415033a 0x58c2088efb1b86 0x15445de40bf817e)) (q (w 0x3ff414a80fb9062 0x49420a80070666 0x140b18ee50876 0x21c01680aa868f) (w 0x3b9421d81290012 0x3bec05f8163068e 0xe261ca8a4e8253 0x2fc77d81630252))) (q (q (w 0x293c1ae8b448253 0x373452243b5907a 0x10464208ab912e2 0x107e42185911092) (w 0x18c420f89271ad1 0x205c0d1830503ce 0xd641ae835b04ee 0x107e19d83170466)) (q (w 0x25340d28bdb1919 0x2614043824b1062 0xc5c1198899124e 0xce412380aa8847) (w 0x76c0da8efb129a 0xb6c14a836113ba 0x6cc41887d10dbe 0x107c20a89dd034a)))) (q (q (q (w 0x210c85e883a8367 0x311c6f7854f0ae2 0x16820dac8411092 0x195c2d286511a92) (w 0x2944294890b108a 0x248c3b38839096e 0x154442386e70f76 0x2ae45188849036a)) (q (w 0x12f42058522836b 0x281c2ee8e3d098a 0x210442289bf1502 0x5d425b8abe83b7) (w 0x216473e840b9072 0x76e0f587fd03b6 0x153c6d98a551075 0x15f40ed88471bde))) (q (q (w 0x28c44b881b5107e 0xc9c04588371572 0x3714125824f03d6 0x3bec21188410366) (w 0x10ec0b3836113ba 0x157420f8415106a 0xcec1a28849076a 0x4a20b3c7fd02c6)) (q (w 0x640554129833e 0x21c127808702c6 0x59c5e283470012 0x660b381630712) (w 0x105414a82a501f5 0x6477d8277149e 0x212429f8a2481f7 0x1a3a0d9c5f51b66))))))))) (q (q (q (q (q (q (q (q (w 0x36ba0dac0710aa6 0x177431289bf0b4a 0x2ae43e98a311396 0x2aba0edc8410b02) (w 0x4ac41d81eb14aa 0x90c0d981db14fe 0x293c07d833103d6 0x9dc77d8843082a)) (q (w 0x210400c825304f6 0x2c3a00cc1670252 0xa947368831034a 0xcc40048415052a) (w 0x2f1c13b8efb024a 0x644938e671956 0x660b383170466 0x59c00c8ee50875))) (q (q (w 0x9dc4ba401982c6 0x2ae470f884081f7 0x153c749872d13a6 0xcec47a81150ade) (w 0x3f24045862f1086 0x8b407d84151386 0x4560d183671092 0x205a094cabb1489)) (q (w 0x6407d90c1022a 0x210a08ac2cd02c6 0xd4c28d81291d52 0x4a6733883b1082) (w 0x15c43b98bbb18c1 0xcac5da81191246 0x1c2441c800903d6 0x21242a889c31a76)))) (q (q (q (w 0x105441d83e50252 0x210441b80fb106a 0x4542a78b711cce 0x3ec8608553102e) (w 0x2fa08ac1630032 0x104205fc019033e 0x21241a98843082a 0x359a094c0fb106a)) (q (w 0x8cc0948167924e 0x8cc0b34129862e 0xb446404167862e 0x3bec13d812902ce) (w 0x430408a8efb059a 0x58c00c80fb102e 0x2d847474115817e 0x9ec77d83310012))) (q (q (w 0x249c7338bc719a2 0x20fa094c3170466 0x20dc2ee89bf1dfe 0x160455c8a551462) (w 0x11347a641b39082 0xe0c1a88e831072 0x386c1ff8559150a 0x33242a98847107a)) (q (w 0x17742ef857107d2 0x28c44e587bb106e 0x2ae43e986e714aa 0x6407d8835082a) (w 0x210c15f884102c6 0x277409488491b66 0x2c41d8115017e 0x49441d80090366))))) (q (q (q (q (w 0xccc0f581190256 0x10546d982c50662 0x4a4424816301f6 0x45405f89dd178a) (w 0x2dc44a6400b8032 0x58c00589f504f6 0x185a005c1150032 0x8c475a8a571cea)) (q (w 0x3bec0d181f900de 0x4a40b18bc50016 0x2e08a80bf13ba 0x36d2094c6571b2d) (w 0x6ce13d816713ba 0x3fa0edce671b69 0xbb45b883b91792 0x2e1c7a880391a3e))) (q (q (w 0x3ee06a80fb082a 0x76c07d8cbf077d 0x27745e280d50366 0x21c0158c2681f7) (w 0x68c75a80090367 0x2c5e280fb1df6 0x6405f811513ba 0x102c3fe400b82c6)) (q (w 0x3b241a48f4a817f 0x9143e540fb9066 0x76e04a8590822b 0x20d440b843b1521) (w 0x41ec4b88cb68657 0x2554424850b1086 0xd1e41a8ca1102e 0xd1c17787911d59)))) (q (q (q (w 0x13821a8c0851d3e 0x2d720e4c5b90392 0xbec21d43838876 0x105437387330d9a) (w 0x205c042883506a6 0x32841a881c91086 0x3a521a8c9551092 0x205c042883506a6)) (q (w 0xe121c4c8471092 0x25c439986a70eda 0xed620a8cb70dce 0x205c41a83b986a6) (w 0x211474f83471092 0x255465083510712 0xd1a1a8c0850a16 0xe0440b8353076a))) (q (q (w 0x142c65089551092 0xd641a743479d3e 0x2dd454a81a30c5e 0x26342ec434f8ad2) (w 0x1b9c55c81990f8a 0xd3c41983491d92 0x20ec28581db1d3a 0x205c4aa88490a4e)) (q (w 0x80c74f86351942 0x42321a3c347106a 0x28c42a9883706d6 0x1afc6cb8ab90cae) (w 0x3a7c10183471086 0x2124293883b0a16 0x7ac52a434792aa 0xcec2a98a1f106e)))))) (q (q (q (q (q (w 0x26345af8a451066 0x1aec55c87c50dca 0x142c4208db30dce 0x328440b85271076) (w 0x1afc1a88347108a 0xd3e4aa88491086 0x28b21b5cec90e35 0xd247648c87129e)) (q (w 0xed622585628713 0x1cb429985710c7a 0x327419d85f50a02 0x142c4238a011d2a) (w 0x26345af88330f5a 0x1b9c3e288451572 0x1aec37285271076 0x212442186bf0aa6))) (q (q (w 0x328440b834712aa 0x107427743bf869e 0x20e40ba844b0926 0xd4c41a8551060e) (w 0x1d9c2a988370a16 0x211455c898d1246 0x212435f85271076 0x205c1a8834712aa)) (q (w 0x159c3e143e99942 0x15c432182950666 0x4641ef85330bde 0x20cc3d68a8509de) (w 0x20ec55c898d16be 0x205c35d86e50a4e 0x211435286571942 0xefc1f486a70bea)))) (q (q (q (w 0xd1c1a786e70f8a 0x255442488430d7e 0x149c41d83b50a16 0x38aa1a7c347108a) (w 0xd1c0e488470a16 0xed64aa8849069e 0x1ff454084b70ac5 0x211c1ca8b2505fa)) (q (w 0xfa62258960877f 0xefc0c687fd0ac6 0xed419d8353106a 0x72442385911402) (w 0x20c41a38845069e 0x2124293883b06a2 0x726650881712aa 0x142c64e85f51495))) (q (q (w 0x255442381c91092 0x16440e480b5108a 0xd1e42289551402 0x10541a382fb0705) (w 0x205c042883506a6 0xd3e4aa88491942 0x245c27781eb1cdd 0x20e4417844b04ba)) (q (w 0x195c2fa8add0322 0x41ec35286a71082 0x20cc388857f06a6 0x2114683877316be) (w 0x1aec37286e70f8a 0x64641f88430d7e 0x112c27783df0bd5 0x195c2fa8add1072))))) (q (q (q (q (w 0x291435286a71082 0x1b9c3e28d070ee6 0x3e8a1a8c8430d7e 0x20c441c817516f6) (w 0x1b8441781ad0aa2 0xd4419d83070e46 0x20c40c888350afe 0x20cc2858347069e)) (q (w 0x2114683877316be 0x149c41d86e70f8a 0x210c35f86bb0dca 0x72441f89551092) (w 0x3dba0c8cca1102e 0x2b7441c8fa3065e 0x365c2ee865703d6 0x6444208db3137e))) (q (q (w 0x2d7c41983510676 0x1f143728a310f5a 0x1b9c35d8ab90ee6 0x142c42186bf1a0e) (w 0x255442485271076 0x15fc4228ca1102e 0x6461a381c9107e 0x20e422585532119)) (q (w 0x149c28585511076 0x3f445ad432f908a 0xcbc1a381c90afe 0x149c41d80fb0322) (w 0x328440b89551092 0x3ee1a78831108a 0x112c1c48c351065 0x3ec1c785511072)))) (q (q (q (w 0x2124293883b0a16 0x2114650881712aa 0x6441a78831068e 0x1a9c5b184ee81f7) (w 0x2ae484687c5131a 0x154c41c844b0dce 0x149c41d850b0aa2 0x10540e4857f108a)) (q (w 0x205c07d883506a6 0x3ee4aa88491942 0x6462b88c230fa5 0x154c2f585a51d46) (w 0x104c2068ccb17d2 0x76c41f8527073a 0x20e407d863512aa 0x642197c1c90aa2))) (q (q (w 0x1a5c751893b0b4a 0x20fc1978a4d0aa6 0x3ec31a895503b6 0x6460e485511072) (w 0xcec1a98d8f1069 0x195c3388b55065f 0x212428585690322 0x25540ed8ca1102e)) (q (w 0xcba0c8c0fb0c6a 0x1a9c32888330556 0xe7c2fa84751932 0x1f1440b8e811496) (w 0x18d40ed81910dce 0x255442481c901f6 0x24ea0edc50b1942 0x15a40ed432f8afa))))))) (q (q (q (q (q (q (w 0xd1e556883283b7 0x76c23f85ff073d 0xd520c8c1c90322 0x26e42bc85a90dfe) (w 0x20dc00888391412 0x20d404288310c6a 0x14c4417855306a6 0xe7c42083491066)) (q (w 0x195c23f8d970d4a 0x328440b85270a16 0x1b9c3e281c9107e 0x210c35f87d31206) (w 0x3ec0c889551092 0x3ec29388888023 0x211c2b8845c83b7 0x6b41a7c9bb0b1e))) (q (q (w 0x1dc458c435185ae 0xd4441883471dda 0x205c293883b0466 0x240c0e4883f1942) (w 0x212442186bf0fa6 0x3ec008819112aa 0x14c43b8839e868f 0x37221a8caad1066)) (q (w 0x1f7463783e7015e 0x1e423484370842 0x2be2988915073e 0x85c279805114b9) (w 0x3b240cc90311932 0x6bc05788330692 0x20c41a781a50352 0x3a8c1a3882f06a2)))) (q (q (q (w 0x76c41c8553106e 0x205c293883b0a16 0x341c3b987571942 0x1b9c3e281c9107e) (w 0x1f4c48186bb0dca 0x255442488430d7e 0xcbc00880fb0322 0x4600880fb0392)) (q (w 0x9744198c0b105d 0x1b9c5a08ec90e66 0x105441d88451f46 0x2fc42340518702) (w 0x350c55740af9a56 0x6461c5888481f7 0x221c4418e651115 0x105437387bb1682))) (q (q (w 0x14ec29b87b88333 0x301a0e4ccc50353 0x277a0edc44b1466 0x20cc76481f112b6) (w 0x214135882f1ada 0x89411481db082a 0x20fa0edc44b043a 0x331429f81db0ae6)) (q (w 0x8941148d9d0392 0x3314295883b1082 0x8a46ce88448393 0x158c0e481db844a) (w 0x215c2258a3c8393 0x85e4488869103e 0x25542df857f0bd9 0x8a46ce821d0392))))) (q (q (q (q (w 0x33d20e4ccc5044a 0x2064072829f13da 0x3242197c7fb1042 0x321c3b787af19ea) (w 0x154c10b8a670896 0xc5c34b8657065e 0x14ac29f850b060e 0x362c04281c9198a)) (q (w 0x263c24941c984fa 0x7260e481da842f 0x20d41a08253034d 0xa7c60b427d882a) (w 0x9f441088190896 0x195c662852b0a7e 0x105411282290d66 0x331429f881684fb))) (q (q (w 0x202460f887e865f 0x9f417d832f05d6 0x76c12981c9082a 0x20ea0e4ccc50a56) (w 0x20ca13eccc50a56 0x219a175c119066a 0x1ebc1c58f8d13de 0x13c43ba876f0e7a)) (q (w 0x9f4225816505d6 0x8740ce81a104a6 0x1acc32b853f0a16 0xbec1128229198a) (w 0x20ca0b2c085082a 0x76c0e4816517a2 0x398a0b2c5511072 0x6344ab41c9874e)))) (q (q (q (w 0x96415d833083b7 0x45a13ec3630556 0x423c2f742bb859e 0xa541ef884503d6) (w 0x111422587d90646 0x4741a0833709e6 0x205c4198835190e 0xb3e3b587250a16)) (q (w 0x3b6c1398c2d1955 0x3e8c08c8bd91a26 0x2114225908d17c6 0x247447242eb882a) (w 0x23d41108d9d0647 0x2b402980771c1e 0x874191432f8156 0x13a191c165044a))) (q (q (w 0xd8c15583379c9a 0xcbc191816b0576 0x142c2a7855305d6 0x159c2b4853b0a7e) (w 0x442a888391b96 0xc8e3288fa485d7 0x8843b985ef0fb1 0x1cb403b8e0f1246)) (q (w 0x94c05580ad00a6 0x20cc08e8341070a 0x154c40b883505d6 0x14ec29f850b0a9e) (w 0x1ccc6e584150ad2 0x35f419840539826 0x1ccc67642eb866a 0x205c20a8833059e)))))) (q (q (q (q (q (w 0x2f44186432f906a 0x77c16282e50346 0xd1e0ef8c2d066e 0xaec84289f719a1) (w 0xcbc0ef8c2d068e 0x154c12988390fba 0x14dc29f854f0aa2 0x14c6e585670ad2)) (q (w 0x27040a38332868f 0x3efa0a3c1170576 0x373c16e882f026a 0xa5417280ff1062) (w 0x51c06f8e4d066e 0x29ca0a3c835082a 0x5340a386af0c5e 0x40520a3c8370fba))) (q (q (w 0x51c167c833059e 0x154c41c8817106a 0x15a429b854f0aa2 0x5346e584150ace) (w 0x14e1a3853f00a6 0x105440b82cf1069 0x94c7178244828f 0xe401987dd065e)) (q (w 0x372c29f8553007a 0x25542a8883900a6 0xe400842cf906a 0x13a172c53f029a) (w 0xc32197c363058a 0x284a1a3cd6d132a 0xd1c17d891d0c7e 0x68c5f281ff052a)))) (q (q (q (w 0x1544003832f185a 0x372c2b3853f0a9e 0x441ed803d059e 0x20ba0ffc55300a6) (w 0xc8a197ceb51f82 0xaa44fa82d109fe 0x142c616832f0346 0xb941678dcb082a)) (q (w 0x1f742a88839007a 0xcc0ff80090072 0x2e7a191c0530022 0x30b41918119065e) (w 0x10543ee81ff0012 0xe401e82e5059e 0x20d402980110066 0x3bbc4d78d428067))) (q (q (w 0xbf441b83030346 0xce2b485530066 0xdc41ca816514c5 0x211201ec0850342) (w 0xdac5678a851696 0x27cc4198d2b1d92 0xcec35686af14c2 0x142c0d1830514c6)) (q (w 0x14e04288311076 0x111441989cd190d 0x59641c86511d16 0x31a4419884d0ec1) (w 0x594422844b06d6 0xb141688847096e 0x20c4029836d05fe 0x142c41d88170ffa))))) (q (q (q (q (w 0xf404281751072 0x14dc29f854f0aa2 0xcc2b385690a76 0x4745ec8832807b) (w 0x112c8468fa30232 0x20e440b81a3108a 0x142c2a785510aa6 0x20ec01e84150a7e)) (q (w 0x14442140538a9e 0x112c846893f00a3 0x372c41c8835108a 0x153c2a8855300a6) (w 0x105429d85370a16 0x14fc019803d0876 0x20bc831883e80a7 0x14dc49f81091512))) (q (q (w 0x211c0a384b70a76 0x10ec3fe883505f2 0x20ec2a888390066 0x154c2a7853f007a) (w 0x42345a488fa82cb 0x12dc0a382b102ca 0x105428582f9108e 0x153c41d853f0876)) (q (w 0xcc3fe85511072 0x16120b2c553007a 0xa5432a86510d5a 0x2ae439f84451462) (w 0x142c420908d07ca 0x26520ffc8371076 0x2fc41f42cf8b96 0x51c0ff8a89017f)))) (q (q (q (w 0x211c0b281751062 0x10ec20a8567059e 0x20ec29f8033007a 0x20dc2a888390a9e) (w 0x8c20b2c0110aa6 0x2f641008a99019e 0xd9c2a785530c12 0x195c2c28ad4819f)) (q (w 0xf9455c88fb1462 0x51c1b380cf1082 0x10ec20a8537096e 0x20e42a7883b0a7e) (w 0xcc3fe88370aa2 0x51a067c553007a 0x16fc185857d2096 0x33c42389951b36))) (q (q (w 0x20e400881650346 0x14dc2a785531076 0xcc01e843b0ace 0x14e2a880530a7e) (w 0x9f2067c66d14f1 0x19d47c141658cea 0x14c2a785530812 0x20e4028883483ff)) (q (w 0xcc01e843b0a16 0xd8c0ff81650a7e 0x1462a8854f00a6 0x596491877318c1) (w 0x10540b2811913e9 0x153c2a885531072 0x7fe0288053007a 0x19d41558c3f1c9d)))))))) (q (q (q (q (w 0x15441b1805103fe 0x20ea028c0530342 0x10ec2a78553028e 0x20e429f8033007a) (w 0x15ba019c55100a2 0xe9c56f403d9b22 0x20ca028c8af116e 0x20d40a68415202e)) (q (w 0x12dc54e4053902e 0x10ec3fe86e7028f 0x39044d089e7104e 0x10542a888390066) (w 0x31da0ffc053106a 0x20bc5bc884103e2 0xcc0ff827b1bca 0x153c41d8ec9082a))) (q (q (w 0x20d440b88330682 0x10540d341ff80a6 0x97440b88330682 0x69e0ff8843106a) (w 0x20c4210848b05bd 0x9340d281c100f2 0x194433a8efb0496 0x3a7c1f284f5088a)) (q (w 0x1c8c49187730eae 0x3bea13ec4150d76 0x6942b8824b1752 0x210c423839115be) (w 0x2b641bc42cf907e 0x3a8c1678f49020e 0x154c41b883904fa 0x1f443df81ff00a6)))) (q (w 0x31dc0f58acf052a 0x20cc1a0883b1d92 0x20bc20a8835102e 0x15442a78033034e) (w 0x4fb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1990871),(5,102816082436129),(6,103375480398456633684475911),(7,15033811097),(8,15101305032),(9,846849518089030855946956030024),(12,842269347787448353),(24,1058470170803470504),(25,16980386013),(26,9298276038911934242894),(30,76473487373226592978600089),(34,70730536107033769406750889),(36,70730536138562265601663145),(37,1824007880823758854),(39,8043627195683594010770),(40,7261716725888061477607420839256143),(41,105565599793296),(46,96768768655499),(49,96218610016391),(51,1085463728873414798),(53,9298280512273448853643),(54,8265006136217973407912),(57,8633913992245639692430),(62,113648177709826071799431264),(63,1008912431014191137),(64,126447528566823),(66,1581239),(73,113261375783055),(74,1121528813466951794),(87,74962256217132775433363535),(88,108207752978843004245237798),(89,73450877464594764998754476),(90,1117024664419303540),(91,7932924208295196278922),(95,69521130654043428889763919),(101,72846451637448772345528495),(102,139104932995244),(103,1139547611231617193),(104,9335137998014879309969),(107,8707921672960839467182),(110,8633652746628109033514),(121,64987289796530653948436616),(122,102815881314472),(123,824254950485975175),(124,7121285484550198501536),(125,16107970704),(126,8929066404873044705419),(131,1139547611231649965),(132,1058448729051619497),(133,584378731273543600310540943520),(134,544759209075239204665674637457),(136,109411734719758510718410799),(137,1400728891425480726),(138,8855085744100032872480),(141,7505115550093248009750285254524978),(145,1135039057157431375),(148,1103450635766685788),(150,8265105228604384698515),(151,986391134678147211),(153,111834013960417611940257874),(154,3383607),(159,139104060014760),(160,6899906535768945041562),(163,124528251295933721028591641),(165,8154168030943002083464),(166,105563586428961),(169,96720965439677303217463328),(178,73148646144809538194956314),(179,129205167104175),(180,842269349196906635),(181,12081045676),(182,85771571437601),(183,53330676506653),(185,128657490829387),(186,117659959230487),(187,1008889889078911009),(191,869290946961055897),(200,96722699510158334359896096),(202,13873068562589598777457),(204,74962256289195864613060640),(205,222104838832168),(211,9335065916778791272495),(212,9335174025712856998109),(213,71032730812578761746522250),(216,10847144907794660253719),(217,435807790716356108556700885127),(218,4787228090410374680632956619464842),(222,623993417178057513059625566343),(228,886401642377635721902182555727),(229,1135043461982658740),(237,9335065932172423962777),(240,73753441096003036688851100),(246,113261509714017),(249,1135009371148263485),(251,1058442131310518411),(253,13355929156955920883791),(255,9335137992515173957788),(257,16309379303),(266,869297544030847121),(267,1562796904956870678),(269,4243021385370123419674),(282,1099011914909302966),(283,9335174031209408209068),(284,1098993770350174322),(290,131951059542065),(292,6494042137350181625991),(300,9335147007963584495797),(303,15975961310911032279054),(304,1842034374364004401),(305,16107921505),(306,1040455770481967273),(307,131954281414705),(318,9335146999714428698780),(323,1139544311152943261),(327,594269253827255150550770090120),(328,544759510679549847462585991314),(337,91282754745906969293742122),(343,8634058081590829506602),(349,7969808679346279465096),(352,921139219441970303187357958226),(356,9187573052624927801524),(364,127556637737062),(369,123156644888609),(371,1121529913650462901),(373,8043627195683057139855),(376,12618608887587232473170),(377,4612122917624860639257),(378,1966295),(391,69520835551139058686623766),(393,136351657074840),(397,37783101309053563839307835),(398,7505387856700126030729720984199195),(404,4722888963654446407730),(405,1441257444345053309),(411,8043627195683594010775),(415,126455515504777),(418,1139514622124163105),(421,16106922074),(427,576527280542244889),(446,129207783481387),(454,465519862336850895076083253388),(455,1121528813467213953),(456,108208011521560239842902054),(459,220457719136328),(470,76473708765686172778922184),(472,932356187030143111),(475,138555109933185),(476,8892195403382110298141),(482,8486434630093356777606),(500,316949224343263281998092230681),(501,71032878224385271357874344),(505,8634004026300337676359),(507,1058470171944280203),(509,123158255771823),(519,129207784546474),(522,1572993),(541,105563586494497),(543,83569393803297),(545,3542153207406987378704),(553,846853145309220565352855535686),(558,9187577560622870315190),(565,1121531013698519208),(571,337600155543030892447588336300828375842960),(579,71032730812578761746538665),(587,119861331779735),(607,75264598474125007253766312),(608,1837521980254421017),(614,8486322025807343861928),(615,1080977173152661568),(616,8597218666330316988586),(620,136903761952921),(624,76171514204273961841959128),(626,1139531664017686696),(628,106114483200145),(660,13872528070710125060121),(662,139104597278901),(663,121510733349021),(675,16913399937),(676,138554573062273),(677,133605831188693),(689,1843286),(694,76473118393306922014220424),(709,707145415577936006),(712,16913465473),(725,299616854830509825973505589292),(726,74962034901242087692312619),(730,1121530462130765977),(731,891425031574052344718489616454),(733,129207784546445),(738,1139547611097399488),(742,9298239982624977420440),(743,9187577558973267247304),(747,100953792367884799778045966),(760,16107815009),(766,37783396483980339681173563),(776,8670987648018525937810),(778,73148867591322213893497014),(781,623996742093032377854448730280),(785,4464621025927824416800),(790,53330676416537),(809,1085466478055350440),(819,76473745659151227903459503),(821,104580717400719211002290235),(830,8301827553025110163592),(832,9298280542513307254996),(846,1040432130444902538),(861,3539072),(865,563009333223759931),(866,1581110),(868,1042418959786412277015595376678),(870,1441214007528095776),(871,1837517582073692185),(872,213856219643910),(873,5030639291597622239972017665597608),(874,216055242899462),(875,1117024658647949391),(876,222652312666118),(877,224851335921670),(878,224853617901608),(879,3449143),(880,71032730812568866141888668),(881,574474000299181216698546446358),(882,3547451),(883,3383424),(884,13651108582384393183282),(885,139104395698349),(886,3514649),(887,100615582834826),(888,138555110064257),(890,9298276029017135185952),(892,3318049),(893,3350817),(894,33851841631294956146851856),(895,3187043),(896,3187015),(899,75264192533143952200892568),(900,846779546095444138),(901,842272097640358027),(902,1139544311153041589),(903,2482304),(904,3547439),(905,9335174029561080512725),(907,102815881289882),(908,3449175),(910,8929278100444950724658),(913,3547447),(915,3416379),(918,995415378242396298),(920,1117025212095135911),(922,5111768924872855162096402393464858),(923,8301827561822008582289),(924,36574175493948579860832288),(925,599232802376341099175820443793),(926,3547457),(927,70372435574806),(928,195168951697480),(929,218258695880776),(930,222656742391880),(931,9335169514413695025309),(932,224306009833544),(933,1441220604597854256),(935,132506923147409),(936,3383631),(937,554655172533224985609106473096),(938,3481935),(939,3514703),(940,123709622419609),(941,186372858675272),(942,1058470169931014317),(943,3383639),(945,2596433184796295188168745448374294),(947,3514711),(949,3383643),(953,3514715),(956,1139547611231568050),(957,1090000867430719627),(960,3514721),(961,563003285842886688),(963,71636972226331059042861204),(965,37783396502000237560561704),(966,129756197945441),(967,136904768684149),(968,136905372786861),(971,1103480874954039442),(972,127558852591785),(973,9298240006267967610955),(974,1121523314097250473),(975,127008761258150),(976,1824024375511933004),(978,5132006769239407813601146998415408),(979,9335043359741414219808),(981,4722884455657577693222),(982,3416435),(983,3449203),(990,4464634536726975152160),(991,3449191),(992,65894353330339971014918343),(995,623994324019996184319509495980),(997,576496490458251296),(998,3383659),(1000,3440768),(1001,3473536),(1002,38689869442725882091987023),(1003,1135043458022514746),(1004,12766200854575686836250),(1005,571996610354788220889556443309),(1007,1080969473349263407),(1011,123155504037921),(1014,1761376),(1017,76171182131347187582713998),(1018,1089984369185931377),(1026,109417084915129649931706447),(1034,8892384588107135426726),(1038,7084252354570109820987),(1043,1013430876128878737),(1044,623994324019996184319509258410),(1045,1085496717980836020),(1046,76170370280882236046180384),(1061,96718677764131256539545629),(1063,1080959577744744497),(1064,12617969311017995788313),(1065,12765664863547799822362),(1071,12618090910408099020822),(1077,7896044216647773003834),(1102,1139531664554606765),(1124,1540340479806816278),(1130,1139539913039290541),(1134,1085473624679514269),(1137,9150621011627119288416),(1138,136352328237229),(1140,1950129011758071840),(1141,3449209),(1142,36574175471422335386771488),(1143,1094503917638443206),(1144,119311441690777),(1146,851275448067432584),(1147,13872496542763753201752),(1148,38690090808156164995727385),(1149,70376865300568),(1150,1085490667378122897),(1151,16107307105),(1153,3481959),(1154,136349643120727),(1155,100617260703894),(1157,70376865202264),(1158,544999334170386520),(1160,9150666051479267770566),(1162,1058448728514674830),(1164,927838841762848865),(1165,1117015867252736089),(1166,1094478076094898346),(1168,8855419025870922981469),(1169,3506304),(1170,8855301932278463569979),(1171,129204092354606),(1172,864770300876431424),(1173,11142315338119512449038),(1175,1094477525801844870),(1176,72846045642424522569351201),(1177,9003105606937009897652),(1178,138555110105300),(1181,134156727894237),(1182,139104596893867),(1184,16174096433),(1185,106114416181401),(1186,8966176092743968186543),(1187,103914385932352),(1188,2892097),(1189,113259563843727),(1190,102814874558598),(1192,16107815056),(1195,1139531664957218976),(1196,12953419929),(1198,1040432131049119914),(1199,3481903),(1202,576496489585647633),(1203,869290946961080477),(1205,1040432131183337622),(1206,136345952133207),(1207,136354474958935),(1208,3416445),(1209,8966176069101917806726),(1210,869297544232173721),(1211,170435509936178),(1212,213310893555784),(1213,106114953085081),(1215,1139516821147631770),(1217,1042415336882693115867868577814),(1219,1062978718233223343),(1220,75264524642109967228846280),(1221,1094504467595583658),(1222,3416411),(1226,1139547611231748312),(1227,123709823844385),(1229,83571004678233),(1230,16644833409),(1231,136355549806721),(1233,119854485659731),(1234,12618662937379830685718),(1235,9335169526511544410281),(1236,1085494517078286505),(1237,12765664862997775466522),(1238,70729023460508926341406892),(1239,1139543209829310624),(1240,1044962120432017583),(1241,1040432130981970062),(1242,6937183316949163393809462680215574),(1244,108202698242195238399959087),(1246,128650578813027),(1251,71032730812578761813745834),(1255,1135030266030686301),(1256,8892371093803075444872),(1257,129206173802669),(1258,16174678121),(1259,13872496536165609562177),(1260,851283145454321821),(1262,103916399558813),(1264,616563961265724099432964309014),(1265,990912328102002771),(1266,16174678185),(1267,139104395559032),(1268,15839133808),(1269,11812077677),(1272,66528037625944),(1273,16175169705),(1274,12550840474),(1275,98967926169768),(1276,139104932602045),(1277,3099395317538511470598),(1278,1918659564040838266886),(1279,1693419988130209817),(1280,138555109056627),(1281,136352328163480),(1282,8633913992245169733770),(1283,14020088512500852293692),(1284,108202661326189092844003375),(1285,124258908258418),(1286,9335169527061367455956),(1287,129207784136843),(1288,129207784038539),(1291,113643749955255696299319321),(1292,1139544862318485724),(1293,16107962512),(1294,13651108582383788974135),(1295,1089974476467519658),(1296,3481963),(1297,52592258131882136448753690),(1299,103915594293390),(1300,96218677321870),(1303,109411771653779054783848495),(1304,3416427),(1306,562985691509047338),(1307,111829881506892948957519927),(1308,1134992874514653275),(1309,1612416766616289350),(1311,1139544860908855483),(1312,9335146978822566682758),(1313,74962367014719950362878150),(1314,14020088508102268911676),(1315,12766061192959392145434),(1316,7084369463005371957271),(1317,1117025214578606280),(1318,136904298930380),(1319,123158188458017),(1320,13872514559911175839769),(1321,1121528813870022824),(1322,4722852930459380867114),(1323,1085470876840091821),(1324,8486326530506415587462),(1325,106115020226720),(1326,17833685210871661313736710),(1327,12885295136),(1329,74960522106096258303393944),(1330,103916399558785),(1331,1080983767000760399),(1332,1094477526070509718),(1333,1094477526070542490),(1334,869297544030929050),(1335,139104060383445),(1336,954875282531164297),(1338,977398780709625990),(1339,9335065917328614359185),(1340,136905573990569),(1342,1094498968359362743),(1343,8965964399368870363290),(1344,68727597850712),(1345,576514084792107040),(1346,576511335945879578),(1347,4722848418613416312911),(1349,27506161805062804009533446),(1350,1099011915513651410),(1352,1441220604597633053),(1353,132505983885488),(1355,100616858042521),(1357,136905372786864),(1358,15201202550773226414112),(1359,8965964399368870273158),(1360,8523206506205483950226),(1362,134702725243050),(1363,60452784991338113027678348),(1364,11142761253862692487215),(1365,1099011914909311159),(1366,8965694149300729634845),(1367,1843278),(1368,1121528814138458288),(1370,1085494518957400233),(1371,1837521979918901324),(1372,3408000),(1374,576509136654090262),(1375,4722830402015615115286),(1376,563003285641101341),(1377,8670987639222433071242),(1379,576529479565672540),(1380,614090803558139187331616596134),(1382,837765199746654355),(1383,576493741612089370),(1384,4722884429266077171738),(1385,8670987648019867975723),(1386,9003105606939157643476),(1387,16174817449),(1393,1013430876934512793),(1394,601709892007974833099011104906),(1395,15503999145),(1396,136904701657257),(1397,1053962173196869770),(1398,73450914556265487358607560),(1399,8560329705974331457736),(1400,1040455772629557383),(1401,9335174031210683580598),(1402,1121530463808970968),(1403,1139547611231781084),(1404,1094477526070411414),(1405,1058442131310518414),(1407,9298276039463033012434),(1408,1121528814004240556),(1409,127558851780647),(1410,13208954254035520340038),(1411,73752592536779443454320793),(1412,8707921672962785788108),(1413,1932092074401251350),(1416,1139544861915750605),(1417,851278747542053002),(1418,136905372827879),(1419,1139543209426722990),(1421,563013732679901244),(1422,1139534414541709485),(1423,3506368),(1424,576529476142719024),(1425,1139534413736288413),(1426,132504104632497),(1427,626470808192514832067965853746),(1428,133605831123122),(1430,9335151511563212128460),(1431,1842040971433844776),(1433,9150666051479267770439),(1434,9187573055923462873301),(1435,26297235985448724523532298),(1436,1094478076094660755),(1437,1013430876934217873),(1438,123158188392481),(1440,70373106647072),(1441,8892393559566422908960),(1442,85772108308513),(1446,133604757184693),(1447,9298280541963685781725),(1448,1139540462862344379),(1449,8486339991271142645818),(1451,1134992876594798624),(1452,136902151143596),(1453,16711688364),(1454,70373106745376),(1459,8560329705972183711912),(1460,76171292834334579537576138),(1461,12618009843415447429145),(1462,792729753094414482),(1463,225331384385924658206408327174),(1464,6494042131851751071879),(1466,1085473625619144864),(1467,76473745650166570851860680),(1468,1139543212648267957),(1470,3039579),(1471,544757697290793403921059741836),(1473,1040455772226904243),(1475,139103053611165),(1476,8301958157414907936913),(1478,9335169527061367455961),(1479,12987070831177367224352),(1480,1441205211435073561),(1481,65287897906425678936473735),(1483,66496823744058005826723980),(1484,111834788881267204559659058),(1485,9335137974920840192145),(1488,132506721984657),(1489,76171477315286115515269330),(1490,1094504467595583690),(1493,130305953980587),(1494,106115422871725),(1495,869298093920854161),(1496,963883583378350223),(1497,1085496717980950733),(1500,819750801304248454),(1501,1094498968627798197),(1502,7896026202251343618098),(1503,62126769430560),(1504,8929066404872709161106),(1505,1139543212648243404),(1506,846779546028187787),(1507,1058449279075721355),(1509,63475173277808086433841299),(1510,11806479219254303875113),(1511,562985691509030944),(1512,9335174000420800831661),(1514,12618036865563303231567),(1515,76171182131347189529133243),(1518,1135039612953878729),(1519,9335169527061703000269),(1523,8929061901822569136274),(1525,8523413692131522830515),(1526,1121528812594921645),(1528,1121523315976511686),(1529,8560329705974532849870),(1530,9298280542513911234761),(1531,1139539913106604205),(1532,1139541013624946888),(1533,1441220604597854240),(1534,1139539913106481325),(1535,1139544860908806325),(1536,1139547609687875765),(1537,108203104088588605979025455),(1538,8929070911221921120426),(1539,576524531696156754),(1541,96722736381154323641933856),(1542,626464157735231702525732356240),(1543,1139539913106366621),(1544,136904701190243),(1546,1040445325121503367),(1547,576524531696025650),(1548,9335174029561348718773),(1549,15772475506),(1550,139104597278893),(1552,1121529911972421813),(1554,170436315242534),(1556,1139547061408858300),(1557,1139544862318100653),(1558,139100906021032),(1559,8892393620046609809580),(1560,9335174031209408135340),(1561,1058462474557808840),(1562,1121528811319943328),(1563,103367400792108542871592982),(1564,113809252556943),(1565,1139543762806513837),(1566,4722803382616873762841),(1567,604188189569231917139658973359),(1568,1040428282691068039),(1569,1008927827197239452),(1570,73450582465323217091780786),(1571,1121523315976298665),(1572,63140926257734053179022696360545189960),(1573,1121529913046376658),(1575,16712081577),(1577,8486524694388450672815),(1578,1094477525197996179),(1580,139104396075184),(1581,1044962121035997319),(1583,8301998709604642725911),(1584,104581012674759272432328730),(1585,1121523315976560841),(1586,133605831155925),(1587,626472622208523650349258932396),(1588,12618090910408166268950),(1589,12618090910408166268998),(1590,1837521980254511180),(1591,224307956056143),(1592,846816880043501910492797386774),(1593,1139547609687883957),(1594,544997684231725081),(1595,576493741612023834),(1597,284754017687187866719820660761),(1598,12765628834750780792858),(1600,9335151511563211866289),(1601,1117024664621359281),(1602,34155733450805529318686769),(1604,74962367014719950362837190),(1605,68613440138143526198296711),(1606,1058448728716075162),(1607,1396218146784206886),(1608,1080963975791370294),(1609,12081045675),(1610,1094477526070321287),(1611,1094503917571096746),(1613,869298094256513184),(1614,563016481593196636),(1615,1747432393037717551),(1616,123709890822301),(1617,1819489987075645487),(1618,102816485294234),(1620,16107888737),(1622,1094503917571219669),(1623,1085463729074946190),(1624,76473708765688922161774764),(1625,8486322025257252274310),(1626,139102986346675),(1627,3408064),(1629,1094478076094881962),(1630,8670987648019868237962),(1632,8117414157133615882380),(1633,8596975459854200217740),(1635,12618554794363924963398),(1636,1121529913046163637),(1638,1040428282691272873),(1639,106115557187752),(1640,103366643761299),(1641,76473745663680669208248497),(1644,96218677100583),(1646,1103514961828012178),(1647,132506990272685),(1649,8966135548799832473746),(1652,8523413684433464967302),(1653,8634085135073625366571),(1656,1040450824424702118),(1658,111829918476942290041921591),(1659,576487143736950822),(1660,1396179110363324454),(1661,626472924476781960265416843416),(1662,127008760782983),(1663,8892118859784725340299),(1664,11142342363015744405542),(1665,7121235942204847161486),(1666,108208048433055081740124230),(1668,136905372827849),(1669,16107962447),(1671,131956429406352),(1672,113259361722383),(1674,123154966519841),(1675,11142698173774585741350),(1677,66498779342142890883367052),(1679,65289410557456870878118033),(1680,1441214007527989280),(1681,8265006121920630620221),(1682,16107962574),(1683,1085496717980573866),(1684,16913268865),(1685,16644964481),(1686,9298212957725321977899),(1688,105563586043937),(1689,16106922063),(1690,65893393987035604089716874),(1691,1058448728514699406),(1692,846779546095444141),(1693,6936818043812968784040),(1694,1008925627905581208),(1696,9335169527061367193780),(1697,16107307087),(1698,76473487305652255388516522),(1699,1080987068757311552),(1701,824256600088977543),(1702,1135043461848514738),(1703,1094484123408851079),(1704,1139543212648267948),(1705,102816283992218),(1706,109420848037343917704527946),(1708,8523328107792261324935),(1709,8523413693231168536710),(1710,1067455927970799786),(1711,1094503917571063974),(1712,8486466149785069477952),(1713,1094503917638443174),(1714,927847086019059776),(1715,12550840490),(1716,11745444009),(1717,117657945514073),(1718,9335142475223409205418),(1719,995415378779332754),(1721,6862977020473640075402),(1722,139104395583661),(1723,1139539913509134509),(1724,1139539913509036205),(1725,73148683038287243408384145),(1726,981883135527706767),(1727,56826413324833400558870668),(1728,100617462005910),(1729,594269253790217536219755454511),(1730,8265010643115799937057),(1731,1135028616763613340),(1733,139104932995265),(1734,8929070911221920907410),(1736,9335142501614574313625),(1738,111834271908550282834534450),(1740,123155772473377),(1741,76473745663672971553325268),(1742,1139547611231781052),(1743,9335151511563211866284),(1744,626471413208682846405227020459),(1746,96768768680078),(1747,71032730812578761746538634),(1748,1058470170803527855),(1749,65288156192370657376403591),(1750,129205167055017),(1753,131957099831405),(1755,8744815150663501963406),(1757,123709286932626),(1758,136905372328105),(1759,1040445325188653191),(1760,1040455770549117063),(1761,792729753027223687),(1764,96217066512527),(1765,1843290),(1767,96768768532615),(1768,130304208887976),(1770,132503232192687),(1771,1058470169796796589),(1772,1085496717980590253),(1773,130303873360038),(1774,8633913992795529773222),(1775,128655344132265),(1776,842273747645841542),(1777,111225640025577860217970735),(1778,132503232192657),(1779,16107962497),(1780,8965964399369407144070),(1783,136905372336297),(1784,132506721837225),(1785,579409137541858145247805128840),(1787,11806479223652350337056),(1788,1117024664621359272),(1789,16108036313),(1790,131945757810735),(1791,1094503917571219657),(1792,9298276039463032750258),(1793,73146875099735434166681735),(1794,132506721837201),(1795,13208386729564038815782),(1796,128106460790951),(1797,1085471426126151848),(1799,130302598029450),(1804,133605830926517),(1805,138553499271261),(1806,8892384588107202551974),(1809,67706930240855147390500897),(1810,9150666051479267508390),(1811,1139543212648046772),(1814,1085473625149341856),(1816,132506654728361),(1817,1695834),(1818,8707921672960638042284),(1820,932341339932188806),(1821,76171182140359338062487722),(1822,13355924648408021327914),(1823,9150670528137773056152),(1824,139104395591853),(1826,138554573168781),(1827,1794144),(1828,7637744776267170939016),(1829,132502896615595),(1831,8633923006042299809964),(1833,1139543211641249949),(1834,1040455772226838663),(1835,9335169527061702738093),(1837,842273747646120104),(1838,74962440590001220902715544),(1839,8855491099955487432747),(1843,1058449279075877039),(1844,1139547611231699154),(1845,133605830647955),(1849,11806425149670160719904),(1851,15033032721),(1852,37782879876059936313393181),(1853,8080516175280025903165),(1855,103367622207080622914215958),(1857,931042135330241528719900909616),(1859,932341891634372743),(1860,316949224232528772159135670297),(1861,76473561196225635710099634),(1862,4464634536726975143968),(1863,9298240006267967250602),(1864,69823804974949733793865862),(1865,8389369885),(1866,563016481593065532),(1868,1139544860908806312),(1870,132506654875817),(1871,16309346410),(1872,8080516174183870578843),(1873,126457662332999),(1875,15503081578),(1877,1139531664957333621),(1878,136901480054956),(1879,16711606444),(1880,1139513522210095258),(1881,576504187979350030),(1882,846779546028318867),(1883,9298122867041077305433),(1885,8486484121854260568154),(1886,8633913996085943459883),(1888,9187564043226314096814),(1889,96768767647783),(1891,70729023428980979902242951),(1892,85768014356507),(1893,3431472739662302363654),(1896,1139544311555645621),(1901,1080969475564880044),(1903,563013731606028348),(1905,594269253716565678909459382412),(1906,869298093920878737),(1907,1013416031648342161),(1908,136901278662809),(1909,16711516313),(1914,9150666051479267508263),(1916,1824026575072108616),(1917,98967926202513),(1918,37782510950181813489213480),(1921,846779546430816403),(1922,74962256293718159898493070),(1928,136353804386393),(1929,1058442681200550027),(1931,8523413693231168536719),(1932,824255500577259655),(1934,9187573052624927580329),(1935,8892389117549044465840),(1936,132506923163821),(1937,1121520017038639257),(1939,8892366571509669814442),(1940,8966135553199758000274),(1942,1396207697397170198),(1944,66524815949856),(1945,106114617417881),(1949,9335137998015349260457),(1951,9298167937122211668057),(1953,9335137999113585819817),(1954,1013430876934217881),(1956,1139547611231649980),(1957,4722884429816101527578),(1959,4612194960923368480800),(1960,132505983983792),(1961,132506923311277),(1962,136902151078056),(1963,1053939631262097546),(1964,9335174031210683621558),(1966,8892199941072504553632),(1968,1085491218207965337),(1969,73450914551752541345202310),(1970,132506990272657),(1971,129206173704365),(1972,11585037196439035723823),(1973,6494033124652764766350),(1974,16980476085),(1975,111829881547431942942285874),(1976,132506721984692),(1979,508942496047685664),(1980,139104396075057),(1986,138553095626845),(1987,9298276025712023183453),(1988,1134960438518939680),(1989,12282331289),(1992,134154512908402),(1993,4612231007314721300512),(1996,130304678666394),(1998,932341891634348167),(1999,3288653839),(2000,113813010628679),(2001,4722884447410435317786),(2008,9187573052623585460403),(2010,1121528812594897041),(2011,932341341542989959),(2016,576496489585704977),(2020,842269349196734606),(2023,83568722632727),(2024,1085496717980688557),(2025,824254950418817166),(2026,100617059377294),(2027,139104395567249),(2035,1139547606465912911),(2036,119857236893723),(2039,1139543211641364653),(2040,6494033124652764766344),(2041,76471494642924289358757920),(2042,105563317608481),(2044,2596433184796258281169245700333590),(2051,56825306493165181198278796),(2053,139104933027954),(2054,8043645170493577388096),(2055,105561706692640),(2056,7084391982655930638369),(2061,139104932995217),(2063,8892109854235006476430),(2069,576514084724908058),(2070,6383294111765278867592),(2071,1085463728873414795),(2074,119857237680263),(2077,134702188298408),(2078,119859250946183),(2079,8707655931444491026493),(2082,139101979648157),(2083,13208904651218371756102),(2086,9335174031210683146397),(2088,576522879072854048),(2090,132506654679185),(2091,132504641413265),(2094,737358),(2095,4612208489316584267835),(2098,842272098110193806),(2100,614088988730388065260259180682),(2102,4021822599817633267728),(2105,4868253726446106077655088279683208),(2106,1049465170840576134),(2109,114852565058373786924490781),(2111,75264524642109967430238414),(2113,69520134529876093897367686),(2114,534854175943384603354314457224),(2118,8634058124473125273682),(2126,797205857883873312),(2127,1008912431550955553),(2128,72540161344831921641349179),(2132,316950433453541330714326736956),(2134,72846414752945283790135462),(2141,896306371543924372040243961903),(2142,109412398870107956041179215),(2144,123158188490785),(2148,1085463728604979342),(2151,1085494517279613073),(2157,11806492730053185994799),(2159,1139516820342177945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26cc21d80830ddd 0x17cc2bf81330d9a 0x3d2c27a883107be 0x9f44228c610896) (w 0x1cf43d781eb105e 0x1f4463b81a70ee6 0x7fc42189230d76 0x3b2420a88390aa6)) (q (w 0x205c41983411076 0x15442a78053106a 0x18045bc8c2e80a7 0xc8419d8f608107) (w 0x1dbc4c186e502ea 0x20c63085810eea 0x112c01985531876 0x154441c854f1076))) (q (q (w 0x20c44198845053e 0xc1c6954083810a 0x26344c18ab902ea 0x154c63085810ede) (w 0x20e42a7883b0896 0x20cc422829f0aa2 0x25ea099c0851062 0x69e01982fd03b6)) (q (w 0x1dbc192837d09e9 0x69c0ba89830e52 0x154441c844b010a 0x27840d141a7853e) (w 0x2fdc0ba86570cf6 0xcec1ef83070d6a 0x2ae419084f51a56 0x1ec43d686e50ee6)))) (q (q (q (w 0x69c2b88a370f66 0x112c01980830266 0x154441c854f1076 0x20c44198845053e) (w 0x1c8c16e4083810a 0x112c0ba84930ed2 0x154441c854f1076 0x4ce4188833053e)) (q (w 0xcc0998d9115c5 0x20c7518845010a 0x153c41d88331d92 0x154c2a8883900a6) (w 0x31845be8f6e8267 0x4cc422883b1082 0x211414f8083107e 0x20c42a888390aa6))) (q (q (w 0x20cc7648053010a 0x389a041c54f1076 0x2432099c03316f2 0x1d644238b110cae) (w 0x6342b784a509be 0x210c101883f0066 0x2d6469541a78266 0x15ac55f895703ff)) (q (w 0x20dc41c8033094a 0x4cc0d381750aa6 0x15440428203107e 0x15bc67d80ae84fb) (w 0xcc2a881a704fa 0x20fc2a98837010a 0x288a057c1330406 0x17d40d1833b0092))))) (q (q (q (q (w 0x1ac460e86b51266 0x21043868833010a 0x14643d0800c8093 0x7bc3ec819b14ba) (w 0x1d9c3b9829703ea 0x248c5678c770eae 0x68c0e789f31a56 0x20e419d83710d56)) (q (w 0x21441885511066 0x153c41d884107ca 0x364238553106e 0x29546958b251e85) (w 0x20ec6ef882f03e2 0x153c4198553106e 0xcc35b85f51082 0x66e0ed83128267))) (q (q (w 0x19cc00681330346 0x21041f280490cda 0x3b24041870d015e 0x20ec40b88371066) (w 0x214019854f0aa6 0x2140cd400d80a6 0x6dc56440498066 0x33a029c57b1c6a)) (q (w 0x15d46034083949a 0x11c425587d5015f 0x1b643bb87890a4a 0x13c41f083e70da2) (w 0x38c070844b09ea 0x211c1668eac8267 0x1d2432b865b0d6a 0x31ac2ba83a30c7a)))) (q (q (q (w 0x21420a844b0faa 0x1014277419b8d9e 0x1b6c3c4819b07c2 0x303c09981210096) (w 0xcc2ae86991082 0x154c41b800d0272 0x10542a7883b0896 0x20e43fe80e301c2)) (q (w 0x1eb43b987670aa2 0xe12099c085196e 0xa6c4b5882f1946 0x11c460b82950632) (w 0x20fc3bb84050a4a 0x48402585730da2 0xf945438c61063a 0x1eb439e81330baa))) (q (q (w 0x1a6465b86bb1462 0x20dc00681390aba 0x153c41d844b0aa6 0x21441a8415108a) (w 0x1ff407180e101be 0x4ce3b985511072 0x19e41cf858117e1 0x68c60e9045181e)) (q (w 0xe8475182f905de 0x1d9c73f8493108e 0x21420a89230266 0x20c43fe88450896) (w 0xcc2a785531076 0x4ce00685511072 0x195c0cdc357108d 0x66a0d3cc1d020e)))))) (q (q (q (q (q (w 0x211a0cdc6570cda 0x20fc4218083142e 0xcc1018a191622 0x26b4517882e83b7) (w 0x17d40ef81db1082 0x69c0d1819b0d62 0x105451887d111d6 0x20c43fe8085196e)) (q (w 0x153c2a9883b106e 0x4cc14385511072 0x298a099c033001a 0x61c7a4808506e6) (w 0x66e019828706e6 0x69e407852911a5 0x28bc4048529116d 0x6946ed882f034e))) (q (q (w 0x28c439188eb05be 0x32dc35d87d10bea 0xddc32b8aaf0d6e 0x153c60e8107181e) (w 0x20e40998fcf0066 0x340cd84150aa2 0x1ff42948846834f 0x76e20a87d111d6)) (q (w 0x1ed45968401072d 0x11bc2d086690b7a 0x124c24783a1079a 0x24cc328857d088a) (w 0xa5c0d281db0cae 0x1a6439f82df052a 0x1aec391863505ae 0x3f3c20a89230ece)))) (q (q (q (w 0x17041d0879883b7 0x24cc252857d0922 0x1d9c0ed866d14f2 0x10547e782d71246) (w 0x2bdc303808283b7 0x105405f41f58066 0x76c0fa8847155e 0xa1c0d381a305ae)) (q (w 0x4cc006819b0066 0x76c10185511072 0xa1c0cd81a70346 0x20e4099800d0066) (w 0xa7c42240bf8aa2 0x4cc7e784150e7e 0x2fe05f85511072 0xdcc0c38e5d0d69))) (q (q (w 0xb5c0068033017e 0x1a4c2b741338266 0xcc1b981870d6a 0x2fe0068133017e) (w 0x20ca099cc0f0345 0x2c8c4ac40bf817e 0x209a0cdc00d017e 0xcc0b08c0d00e2)) (q (w 0x69e00680bf0302 0x69c087c10f0add 0x3405f8181033a 0x43c0b041db8066) (w 0x1adc0ed81a3045e 0xcc00680bf0302 0x75c5d885a0821f 0x294056857d03c6))))) (q (q (q (q (w 0xe641ce841715aa 0x154c355882703b7 0x604019854f0aa2 0x80e05f8037001a) (w 0x6d4052805f0831 0x153c101882700e2 0xdc00681810066 0x195c05a41b5817e)) (q (w 0x269c588860700a6 0x66c20a85510aa6 0x2fc01981b5104e 0x1d62029c00d06ee) (w 0xcc2b789f30c1a 0x2d600680bf0302 0xddc0d1805301f6 0x68a029c00d021e))) (q (q (w 0x340878377016a 0x604019803c816b 0xf6029800d017e 0xaf406280bb02b1) (w 0x26d45998abc82b3 0x27f20dac9230ece 0x7bc67a80e90cba 0x20c408f812114aa)) (q (w 0x21144238c611082 0x37c483883b1066 0x15bc2528159036a 0x2cb42fa8399082e) (w 0xcc2a9867f141a 0x105400680bf0302 0x1eb44c680b5155e 0x20e40cd854f196e)))) (q (q (q (w 0xf42c081cf0aa2 0x135c2b7403d80a6 0x2fc0c08033007a 0x43c1bb81a3001a) (w 0x3540d3403d801a 0x3405f81a106ea 0x14c791803c80a7 0x3405f81810066)) (q (w 0x15bc0c28d42801b 0x14e5fc8164807b 0x20ec4228ea310bd 0x112c608863c816b) (w 0x1d9c41d8845016a 0x195c65b89230f5a 0x153c2a9841514f2 0x154417c81751072))) (q (q (w 0x300461881a30612 0x269205fc033001a 0x297a087c9230ece 0x93c0acc82f0fbe) (w 0x15f42d083c10042 0x366c04181f503b6 0x20e40ba8345021e 0x76435886b5189e)) (q (w 0xbe40ef81e703ca 0x153c2a885530d26 0x3418284150066 0x135426f856b094a) (w 0x68c18280bf09b6 0x20e00680331802 0x20d205fcd7b1a85 0xcec1a2810f9ce6))))))) (q (q (q (q (q (q (w 0x596417805b066a 0x840cdc1e70b41 0x209c0dd8165012e 0x17bc2f986070afe) (w 0x1d5c019842107be 0x10543738733163e 0x2abc05f809300f2 0x69e2a9854f001a)) (q (w 0x32f40f385a10afd 0x5920dac0030372 0x17c2f78607104e 0x69c1d081b5012e) (w 0x2abc05f80330126 0x1b9c3998553001a 0x43a02fc54f082a 0x15bc35a81630676))) (q (q (w 0xf0453a839b0cfe 0x1b9c39980330aa6 0x66a0b2c551082a 0x360c312419b8376) (w 0x10542d281e303d2 0x2942b583dc834f 0x1f2c267403b8076 0x6d620a87df029a)) (q (w 0x3b8c06c856b0909 0xec1d680d9904e 0xda435581a7036a 0x16423383350676) (w 0x17cc2fa8007141e 0x15fc2f6840f197a 0x2fc41781650336 0x1b9c3d18553155e)))) (q (q (q (w 0x17c2a88083082a 0x153c019800d0346 0x2ac0c28076834f 0x1ba43f541b5814e) (w 0xa540da87f50fd2 0x6c012890703be 0xc2a785510aa6 0x18940da87de8377)) (q (w 0x16842d281e303d2 0x17bc2fa84370376 0x1eb420a8aaf07f2 0x15fc2b881b9196e) (w 0x153c2a98003197a 0xe641ce83ac8377 0x20bc02f81a70376 0x3455781a3017e))) (q (q (w 0x153c20a86e70f46 0x40d45e0405f8106 0x1f7c55441a7800a 0x154c2e1803b0b42) (w 0x43e0a6810e8377 0x1aac0dd83ad01b2 0x283c3bd857f0c0e 0x2f04098805500b6)) (q (w 0x1c44373873308ce 0x59419d84150d76 0x17c6a28369034e 0xcc0d180bf105e) (w 0x153c0068551155e 0x15ac77140558106 0x1dc2f786ab090a 0x153c2a9839d07f2))))) (q (q (q (q (w 0x1de00683690066 0xeb470785c30075 0x43c01dc077141a 0x20bc01980b9018e) (w 0x1b9c3998aaf017e 0xda419d8083082a 0x1c65e857f001a 0xea03bc54f0aa6)) (q (w 0x20c55780bf0066 0x32f42bf800d06d2 0x403201dc54f0aa6 0x21140a686431ce6) (w 0xa5406480bb0076 0x25c2b880770672 0x59402a8007197a 0x351419d8369034e))) (q (q (w 0x32dc3d6805f1072 0xcc0d180bf105e 0x1ccc2a9800d155e 0x20c2a784150dce) (w 0x351201dc8430aa2 0xcc01d808506be 0x78c0da403b801a 0x2bbc78b8d5b0036)) (q (w 0x1562a885531222 0x20d44238de3107d 0x1e8c68b81a500aa 0x1aec38882a30dce) (w 0xe6c4218553082a 0x17d430385e50cfe 0x20bc10586b70d6a 0x2abc01981a3017e)))) (q (q (q (w 0x20c01d81eb001a 0x105486d40558a9e 0x15419d8843106a 0x1054373882f0e66) (w 0x3455781a3017e 0x1b5c35d40558a9e 0x20bc0c78d1104be 0x7ac02a835f1936)) (q (w 0x154c0d180bf0076 0x2abc041854f001a 0xd8c16886b48077 0xee00680330076) (w 0x1564598a55119d 0x22c202fc41501b9 0x228445a80511d76 0x174c577805500be))) (q (q (w 0x2a940cf839903d6 0x1ad463385f50c32 0x1f443df85810d6e 0x265c8074051882a) (w 0x10548074055882a 0xdc0ef80ac80bf 0x53408a883480ef 0xe7420b84e700ee)) (q (w 0x15ac5c686190732 0xcec1b483630346 0x1054019800d00a2 0x153c0418aaf0076) (w 0xcec02a85530aa2 0x153c006855300a2 0x20c01d8aaf0aa2 0x1b5c02940518066)))))) (q (q (q (q (q (w 0x3ac472781191dce 0x319c1cc839d196a 0x2d441af88390c2a 0x2abc01d8051010a) (w 0x34019854f0aa6 0xc4201dc5510106 0x9e44a582d11b4a 0x154c727804f1dce)) (q (w 0x1392027c0850a9e 0x11da028c03315ae 0x393c042804f175e 0x2f7c006805112b2) (w 0xcc35a80830076 0x4646308838809f 0x263400685530666 0x15442a7804f196e))) (q (q (w 0x229419488d080a3 0x14e20a883b14aa 0x223c44883291135 0x301455a871c80ab) (w 0x32d402a805303d6 0x154c028829509ca 0x1adc2fa8581001a 0x105401986b50cae)) (q (w 0x154401d854f009e 0x10ec413814c809f 0xcec41a8b5d00a3 0x13c1af8369082a) (w 0xcc01d8bdf001a 0xcc01d8d510106 0x13e20a8b5c8077 0x14e006833b06be)))) (q (q (q (w 0x129420a88fb108d 0x20c02981630ade 0x1ac432b800d06be 0x341af88350066) (w 0x28840fd8e9e80a7 0x15c42be883b0fa6 0x17d430386ab15aa 0xec2a8839d00a6)) (q (w 0x341af84150a9e 0x3a8c8234053955e 0x1de421884700ab 0xd7c0298051009d) (w 0xcec00683690066 0x341af8834809f 0xa0c53b404f809e 0x34ac47d4051801a))) (q (q (w 0x1ff40f384b70c62 0x2542029c8470606 0x20c2a98053050a 0x1442a888390cae) (w 0x13c35a86750346 0x20fa028c0330076 0x211c74f88430e72 0xac419b890680a7)) (q (w 0x9740b187a48173 0x3a7c4218053107e 0x1804103882f108e 0x17d402888350baa) (w 0x20c01d804f0d6e 0x271a029c033001a 0x14c05fc3310c8e 0x1ad4006854f0aa6))))) (q (q (q (q (w 0x14e01d8033009e 0x1cfc4c6848909e9 0x20c41f28cb711f6 0x20e420a883b108e) (w 0x153c55780c99082 0x46419882950aa2 0x13c35a8657066a 0x20c02880530066)) (q (w 0x153c1574083801a 0x1adc55784150bea 0x7ac02880530066 0x373a028c04f0106) (w 0x2cc05c8de903be 0x14c02882b1120e 0x13c35a86750346 0x34019854f0076))) (q (q (w 0xa541588b268077 0xcc006803b113a 0x3d2402480c8809f 0x2c742a785510c2a) (w 0x3fbc5578c1d0cae 0x46444e829517fa 0xcc1b386b71f32 0x36027800d0076)) (q (w 0x22cc4678f6f118d 0x22ba019c8a711ae 0x22dc45888a10392 0x126113828e8077) (w 0x2fd2027c2d10a59 0x101c2ed40518c6a 0x8dc7a440538806 0x2ce3608ac68107)))) (q (q (q (w 0x2e6439857310e1 0x3aca064c4cd001d 0x323206cc4151ac2 0x41c04140dd925e) (w 0x22141f280d88107 0xeac4fd40d990fe 0x113c2248e3d009a 0x31f421080530796)) (q (w 0x1d541f28a870ae6 0x248c3b987d31442 0x43e1ac8cba80a7 0x1e6c277411596b2) (w 0x32b46ff839e82cb 0x6d60158daa834f 0x36c0ddc2d302b9 0x20d206dc00700d2))) (q (q (w 0x21452741db810a 0x45e239811683d3 0x2cf20facf571be5 0x28040ca41fb810a) (w 0x1fbc7b787f0832b 0x20fc6ca883a8407 0x26aa11bc8390417 0x17cc19a83df0232)) (q (w 0x21420a8fc084fb 0x41a2147c7dd105e 0xc04283bb0336 0x76a0cdc553001e) (w 0xa3e2a981fb051e 0x94c04284151681 0xa3c04781bf049e 0x7ee2a981fb03b6)))))))) (q (q (q (q (q (q (q (w 0xa3e17481e71cb5 0x17446b385e90761 0xa5e2be81e7062a 0x4c40a181491dc5) (w 0x178c535891d0c52 0xc04284290bd2 0xa6e6a78089000a 0xabe46088ed117d)) (q (w 0x3ca42be82970535 0xac42a9800f1406 0x2242ab8005010a 0x11c42d5429783f6) (w 0x2d0434588d70432 0x1cf434688ed1722 0x101437387bb0d76 0x10540ed88471506))) (q (q (w 0x188c408429b810a 0x76c157829b1026 0x22ea14dc91b03d2 0xa6c46588c70c46) (w 0xa6e0ed81e91236 0xe94203865b0885 0xabe6358de311ee 0x12cc254906d1bc5)) (q (w 0x210a15ec8071022 0xb4e25b82cf93e2 0x202440882bd055d 0x211441f884705a6) (w 0x1eec14d855d1072 0x2c7c37387670f46 0x2640ed8085082a 0xa5c20d882f03f6)))) (q (q (q (w 0x1b9c54e42978aae 0x21420a81e91236 0xa5c2a9884703b6 0x414214bc553001e) (w 0x1d3c07a429b882a 0x7a414d884320aa 0x10a42a9819b0bd2 0xa5c1dd8d5915e2)) (q (w 0x2240ed8085105e 0x7a45a0419b83f6 0x93c12981db052f 0x66c0df8085082a) (w 0xa6e2a981fb0112 0xa6c157c2ed13ed 0x6fc7db8fd3049e 0x66e0fd80890336))) (q (q (w 0x154c3a9429b85f6 0xcec100827c857b 0xcc46b88a71166 0x15fc14a8d2116ba) (w 0x1aec39e8b1f0ee6 0x21420a8ab90f5a 0x154c0f440338562 0xce019882e83d3)) (q (w 0xff415e801b0851 0x3ed47e88de5073a 0x214158857f0066 0x2242ab800303b6) (w 0x68c0fd829b03d2 0x6e0cd82f905de 0xa0431782231ab9 0x9f66fe8b408067))))) (q (q (q (q (w 0xcc0ed8085082a 0xbbc0d1801b03f6 0xa6c0f4882f05f2 0x16e413e401b8336) (w 0x10540f4801b18b6 0xa6c0cd81db010a 0x94c14b401b905e 0x6c0df824f0aa6)) (q (w 0x10540fd80890536 0x212200dc1db010a 0x1d9c247403397f6 0x66e0028e028113) (w 0xe2c1c38253207d 0x45e23c811683d3 0x3ca406380c315f1 0x420a061c2b114fa))) (q (q (w 0x92a0fdc003011a 0x9f60df81f904de 0x1b0a14bc2fb1401 0x3c1214dcbcf0c42) (w 0x1a8215eccfd0386 0x1d2433188fb08da 0x1f143998385165e 0x1e8c31285af0dce)) (q (w 0x38ec2f642d38dce 0xb964a48bfa85af 0x2a2c3c4865f015d 0x2be1f383e50db2) (w 0x1e2a185c2a71e51 0x111c54341ef83de 0x3a3c733431d8a2a 0x412191c20705ae)))) (q (q (q (w 0x143455b40a18142 0xc9621584c11506 0x1242194c2571681 0x2452197c3a7095e) (w 0x214219bc023003a 0x81c5524339896e 0x6740ee8ddc8683 0xd1e28587a6868b)) (q (w 0xd2612684250be5 0x2d721a7c4830f0d 0x12dc3d34351965e 0x4f409d8a0686ab) (w 0x4f62de81a28277 0x26521a2c3450c61 0x42f20d4c0830352 0x2140ba436b8ae6))) (q (q (w 0xe0e6af884486fb 0xe26286850f12f1 0x3d521cbc43f1015 0x39221d5c30509d2) (w 0xb4471f43ad8086 0x2d6c04280011d16 0xd7c384832d175a 0x211c69583568763)) (q (w 0x367c32b8b5b1072 0xd7c5d68e670762 0x3a8a1abc0010ffa 0x1c843b384910b42) (w 0x211c41884b705ba 0x79c7ce80210ffa 0x25fc53f8295125e 0x1c24102824706ae)))))) (q (q (q (q (q (w 0xd7c5d68b5b1072 0xd5e000808502ea 0xcb40d186751d15 0x93a1d8c71703b2) (w 0x1c2400083b106ae 0x2eb44ac835f175a 0x43c33a8da086af 0x9e4138826b0346)) (q (w 0x286a087c35f06ae 0x9ae13c8277001a 0x383c0c990350759 0x27d402781451886) (w 0xe542ab89e50346 0x814614835f12b2 0x199c50f82071962 0xd7c087826b010a))) (q (q (w 0x13ec2ad42058aa6 0x13e00689f5009e 0x81402789e50345 0x199c50f82071962) (w 0x43c1af808504d6 0x13c0fc8d6c809f 0x20f2027c085021e 0x20e46f387fd187a)) (q (w 0x142c64d81631876 0x88c6a0830716a2 0xd7c0428d6d0342 0xe8410b84f0821f) (w 0x46481a803f0ada 0x2322102c52b0a16 0xfc3d8856d0ece 0x363414a80050c82)))) (q (q (q (w 0x20ec225820512fe 0x61c0c7852b02ea 0x35043488307021e 0x88c64d865716a2) (w 0x20e44228d6d127a 0x6740d0835f010a 0x24f43368312807f 0x2f44531410f810a)) (q (w 0x6841af8085072a 0x20f47468846840b 0x2dd410a8a1a842f 0x3fbc47f426b801a) (w 0x20e441e82170a16 0x9ac0c48163001a 0x30ac50d4217860e 0x341af82170cae))) (q (q (w 0x29a10bc26b0312 0x310c81a8d7d0086 0x64c6ce822f0726 0x6841888f49028a) (w 0x8140068a6d033a 0xfc10b810f0662 0x362c131808506be 0x85c0ce81a10622)) (q (w 0xfe006883d010a 0x367c57985e50229 0xd7c042866d1b3a 0x2d6a021cd8b007e) (w 0x3441e410f807e 0x34ac744883e822b 0x1ff44188843108e 0x43c0278839105e))))) (q (q (q (q (w 0x27c445b4145810a 0x3e8c27d88af1166 0x3a2c08c850b108a 0xb144fa899f147e) (w 0x20e45318b1705a2 0x246c027835f010a 0x20f2102c10f001a 0xaac74542179506)) (q (w 0x394430426b8cea 0x2e843ee42719022 0x1b1c47c85a50623 0x51441781ad022a) (w 0x68a08ac04f1072 0xc4e5d081e7162e 0xc4c3fb81150fdd 0x514087803f009e))) (q (q (w 0x1bb4050823e822b 0xb7c38f872112be 0x26c08240a1835a 0x28416f87210dda) (w 0x58c08a883f035a 0x43c48d8205105e 0x26e1be804f001a 0x1ff2050c50b1d55)) (q (w 0x68a04dc6c50136 0x1b8c72741059d3a 0x44c2cf41159e76 0x32c414a864705ba) (w 0x2af2089ce4f1b3e 0x30a42f2859d0742 0x267c0898d63143e 0xa0c0ec81e7022a)))) (q (q (q (w 0xd2a089c08506be 0x267c41e88171ff2 0x68c13588450306 0x63c48d81750226) (w 0x43c04d86c502c6 0xfc0428839009e 0x5d408981a3162e 0x13c41c818f1236)) (q (w 0x26c042810f007e 0x2843b141138d8a 0x279c41e883b07d2 0x64c3a387fd133a) (w 0x1b1401f804f1072 0x43c48d811302c6 0xfc082826b108a 0x3404281750136))) (q (q (w 0x340898a1a8143 0x33dc41740a18142 0x267c77a839504a6 0x2c5c0f581df0136) (w 0xe540278f570bca 0x3db46b389f500c2 0x284087808514c6 0xfc4ac800d06be)) (q (w 0x397c3658cea807f 0x13e41785ad1b16 0x13c43786c11a59 0x21040f88233082a) (w 0x21040f88832809f 0x2862a8803e8137 0x68a04dc4150136 0x10543788b7515ae))))))) (q (q (q (q (q (q (w 0x43e7ae8414820b 0x68c10a8123155d 0x359c0828305021e 0x4160f5809b082a) (w 0x240c504855310d1 0x7c407282df0e3e 0xc1c400410f835a 0x21c43eb8415021e)) (q (w 0x3b0405c856303e2 0x21d404a86350b02 0x3af469687d70d7e 0x1054042809b020a) (w 0x26e42081f10466 0x5aa05ccc350829 0xedc1af83951ace 0x2e620a8b750172))) (q (q (w 0x30641ca8cd31809 0x2e42a4899f06be 0x1054042809b009e 0x4602404f83d6) (w 0x267c1af803f1832 0x26e20a80850a92 0x26c05cc00d0a8d 0x21040f8883303d6)) (q (w 0x20cc05085908137 0x13c04d8415071e 0x2674027c84103e2 0x362c0278d288143) (w 0x13e20a809b0142 0x105404dcd8b1339 0x10541628b248143 0x219435e8862820b)))) (q (q (q (w 0x44e1c78590821f 0x3408ac1050a8d 0x33740038f568247 0x2146408c19180a) (w 0xae20a2ccd3082a 0x267c66981451832 0x8cc20a80850246 0x379a082c115020a)) (q (w 0x151a08ac00d0142 0xe546948591071e 0x41608a8415020a 0x10542a3837103fd) (w 0x333a091c105058e 0x18d415c8145860a 0xb1c20a8085012a 0x48e2c88123020a))) (q (q (w 0x43e20a8085021d 0x284091c00d0245 0x1522050c1231a52 0x28420a899f13f2) (w 0x33e2050c1050246 0xa7c18f87290dbe 0x35344224105835a 0x284027810f020a)) (q (w 0x382a050c5830afa 0x105419d80a1060a 0x10540a28833059a 0x1af446540a18b22) (w 0x10545328e9d119a 0x10541ad835916b2 0xe3c52d8414820b 0xdbc5808632821f))))) (q (q (q (q (w 0x39e451788250bea 0x28840878553112a 0xa7c457831f0e56 0x21c442e88c50a9e) (w 0x18d42c08ec1119a 0x13c20a8085012a 0x34a405081050676 0xe52027c5910466)) (q (w 0x13c69484150226 0x68c17f8414809f 0x1054027827f050a 0x256006804f8b22) (w 0x25420a809b009d 0x256335883a809f 0x282a04dc04f1bcd 0x28622285710c76))) (q (q (w 0x13c2a3800d0135 0x13c7a98f54809f 0x2e4027c415060a 0x26c00685908137) (w 0x2e622280888137 0x379a082c7791089 0x26c4ce809b009e 0x26e7008844809f)) (q (w 0x151a087c1150b21 0x1054027882f04f2 0x4542a34113822a 0x3c9c54d810e8247) (w 0x20bc04281130246 0x2d6a089c415009e 0x44c0878395043e 0x13c417841504f2)))) (q (q (q (w 0x44e11a8844809f 0x13c1c781151a51 0x301a027c10f0246 0x28842ed8a870d36) (w 0x43e02783e50fa6 0x211208acc551089 0x91452f41238002 0x1e4425f4145906a)) (q (w 0xe646c388268307 0x1a9474f86570b9e 0x3a4c37387c520f6 0x342a7884906a6) (w 0x137c40b88351086 0x13c860814d0876 0x3a4c1a990a8829b 0x20dc423800d1092))) (q (q (w 0x154c40b88351086 0x536027814d2182 0x9840c7c04f0709 0x3a4c1dc41938e92) (w 0x53440b800d1092 0x3e2a0a6c8352182 0x27ac35341f19f92 0x1f2c3e28253148a)) (q (w 0x21041a9851b0dce 0x53440b883b1092 0x13c006854f106a 0x20d40a68b5683ff) (w 0x932102c04f001a 0x28444888b090c4e 0x241cd839d0412 0x1b4c16582ad15aa)))))) (q (q (q (q (q (w 0x3d8c70481b70af6 0x7f441442358002 0x15ec52187c6848b 0x2eec7e8813c84c3) (w 0x1b209ec57b0002 0x30b435982291a72 0x3400080430346 0x45de88308087)) (q (w 0x157400782b1052a 0xe5c5244001809e 0x643f3406d81ca 0x2c59e40198aba) (w 0x6600c830704d7 0x62000c55d0002 0x3c52740198aba 0x1fc72742798aba))) (q (q (w 0x3c13c8b4506ba 0x62ae80010032 0x2d1400cc3ab0fcd 0x157400782798aba) (w 0x9fe2ae800f149e 0xbec141c2791fe9 0x1fe03f81a2850b 0x2cf40b6909f05c6)) (q (w 0x2c8441942b98aba 0x412988351092 0xb1e0278283060e 0x21246d985610d85) (w 0xc1c41a80011066 0x3ed423542e38506 0x28d414a8b290c9e 0x37bc2be84cd03d6)))) (q (q (q (w 0x212441982e31536 0xc1c0008285106a 0xb1c13f82830572 0x3c045855a8003) (w 0x21243a5883284ff 0x6940394283906a 0x6d60da81cc80e7 0x812142c04f21b5)) (q (w 0x2fc15cc36506b6 0x2fe2a785530402 0xb1e113822516fd 0x5c63ee81710ff9) (w 0x13c2258659180d 0x145c2fd8ac685c7 0x19dc5464313809e 0x262c422434b9746))) (q (q (w 0xb9e2bd82e686a7 0xd5e02784c31fe5 0x21121acc99b108d 0xaac42242a7854e) (w 0xab615688448557 0x21121adc6711089 0x1934422435d8cea 0xdc62bd884486bf)) (q (w 0x16021bec92f1089 0x191c42243858c6a 0xe2e027838a871f 0x1a2a1c9c04f0ac9) (w 0x13c3434397809e 0xec60278688875b 0x21121dac4551089 0x118442243b788b6))))) (q (q (q (q (w 0xefe22f88448773 0x1a8a1e6c04f0d4d 0x13c35243db809e 0xac6158884487c3) (w 0x21121f3c66f1089 0xacc42242b5856a 0xe1e02783868567 0x1a021f4c6350afd)) (q (w 0x13c54143ff8c6a 0x100e57f88448803 0x2112203c04f0e7d 0x2e8c422440994d2) (w 0x103659a88448817 0x1b9a208c8ef1089 0x13c47d4415809e 0x106602786ba882f))) (q (q (w 0x2ae220ec04f0fa1 0x13c491441f809e 0x110e02787d28847 0x2112223c04f150d) (w 0x2ca442244498a96 0x113e31a84e0889b 0x3122228cba51089 0x2b544224455809e)) (q (w 0x116e02787d488b3 0x211222fcc891089 0x18d45f3446198ca 0x117622e884488cb) (w 0x2112233cb691089 0x18d407e44699992 0x11ae02787aa81fb 0x301a236cb391089)))) (q (q (q (w 0x2bb4422446f809e 0x11d631a8e5688e3 0x211223bcaab1089 0x3084422447d923a) (w 0x120e671884488ff 0x3aca242ced11089 0x3d244224489809e 0x125679488448927)) (q (w 0x211224dcf591089 0x3c74422449d992e 0x12860278cf6893f 0x40aa25bc04f16b9) (w 0x13c63b44bd809e 0x130631a8c04897f 0x2112261c9331089 0x96442244c59c32))) (q (q (w 0x131e546884484b3 0x242a08dc6350235 0x39ac42244c9809e 0x133e54f88448997) (w 0x54a269cde91089 0x29fc4224153809e 0x1386826884489af 0x2a12272c6c91089)) (q (w 0x13c84644e7809e 0x21140278aac89d7 0x13fe7d8884489e3 0x3e8a01ac6350069) (w 0x29ac4224501809e 0x146631a8a1e8a13 0x2d0228fc9731089 0x13c4744521809e))))))))) (q (q (q (q (q (q (q (q (w 0x14966cd88448a47 0x2112293ce691089 0x13c4b24529932a 0x14c631a873a8a5b) (w 0x2112299cbbb1089 0x13c3874537928a 0x151e0278ad08a77 0x21122a4c04f157d)) (q (w 0x3114422454b987e 0x158e0278a548ac3 0x302a2b2cb4d1089 0x18d4630456b809e) (w 0x15ee49d88448adb 0x305a2bfcaf91089 0x1cd44224581809e 0x163e64a88448b0b))) (q (q (w 0x21122c8c6351ad9 0x41c42245959896 0x165e5728844820f 0x21122ceca411089) (w 0xa1c42242c98592 0x7860f08844850f 0x2d2067c0cf1089 0x13c0c840b58c6a)) (q (w 0xca602783288323 0x2112185c30b1089 0x13c02941a7834e 0xc96027832480a7) (w 0x6520cdc6350335 0x20c4224195809e 0x37606e88448107 0x7a2169c04f05a5)))) (q (q (q (w 0x13c05741e9809e 0x30e0618844815f 0xd4218ec04f0639 0x3d8c4224351809e) (w 0x6a60d488448b3f 0x2112027c04f042d 0x53442241838306 0x7fe0ff8844829b)) (q (w 0x211210bc2351089 0x4f4422423584c2 0x8161028844827b 0x2112021c0431089) (w 0xae442240018002 0x2fe05f884484c3 0x211215cc34b1089 0x249443a42e785ce))) (q (q (w 0x16a64c6841e8697 0x18c22d5c44509ea 0xf822d6c4a320ea 0xd0c1ed45af8cae) (w 0x16f620a87328b63 0x4de660813702b9 0x143421ec43d1909 0x170e28584008b83)) (q (w 0x12dc200833d0b81 0x144c200433d8a42 0x171e0ba85488b83 0x172663487190839) (w 0x85618182151285 0x173e01b81df0155 0x15ea2ecc2951f21 0x11141af45dd86e2))))) (q (q (q (q (w 0x178e4b387068bbf 0x2d9a2f4c343096d 0xdc419145f38646 0x17ee48184428bf3) (w 0x246c0bb84171115 0x3f5c317826f001e 0x26bc37586b30cae 0x5de0b1860f001a)) (q (w 0x5dc37584750245 0x11d6225858082ef 0x17fe0ce81f90999 0x6c616e81b105b5) (w 0x3e42305d09f1679 0x13ac222844b055a 0x142c7b686010d52 0x3cc41c85351076))) (q (q (w 0x58c59e8b870072 0x10a2306c543149e 0x4322309c3d104fe 0x6d430ac00f04fe) (w 0x68c30989d105da 0x1c300860f07fa 0xe407980d30a6a 0x6d65c390570a86)) (q (w 0x6d43178281027d 0x2cf45c3816320ae 0x3fc209fc60d149e 0x415c0d141b58502) (w 0x2e1c01c813f036a 0x4fe0b18b3d149e 0x5dc5cd89590fcd 0x4fe0b1813f1b16)))) (q (q (q (w 0x5dc41e89591689 0x4fc140d0c11b16 0xa041b98930827f 0xecc040460d82c6) (w 0x9439180ff05be 0x37c31383dd0832 0x23f459e40819eda 0xe7c1eb8631149e)) (q (w 0xf5e14085410a86 0x30e46e48b93012d 0x2b4055815100d2 0xaec040883082a3) (w 0x9ec6f2882f05da 0x293c01c83d702a2 0xe7c09f8163167a 0x20614085410a86))) (q (q (w 0x362c306817712b1 0xb4403f40818102 0x58c1ca8c8103be 0x14a203fc08106e6) (w 0x25ec6c2413f8b7e 0x27c20a8c16312ce 0x13845ad4177895e 0x48c41c8177108e)) (q (w 0xa064218c1b107e 0x20bc772860b02a1 0x1ff20a8c37302c6 0x20e42258b6b001e) (w 0x1d9c119883b1952 0x1fc14081510846 0x14d404288310102 0x5461e88cf080ff)))))) (q (q (q (q (q (w 0x293c29f807f1079 0xa0621d807f8a7e 0xfc419811d18f5 0x20ec40b85511072) (w 0x1fc285852b0ffa 0x47614080851062 0x474140cb451079 0x2f4505407f80fe)) (q (w 0xdce32b85d8823b 0x2c121e8c5711a09 0x112c00943d78ae2 0xe261c487010027) (w 0x14a65b8858b0151 0x336416d452b84f6 0x107436f854703d6 0x2a0445b453f853e))) (q (q (w 0x150607285c91172 0x92c78b81fd0709 0x3b0c18f4543849e 0x68a2c5c29f19f2) (w 0x150e17b81c10a86 0x2b9c66682070709 0xe1478b45d983be 0x1836125824f040e)) (q (w 0x9bc57a82d10345 0x2efc138461384ea 0x1b6203806d1492 0x108a138cf871181) (w 0x16f40c746179616 0x262483f8050831f 0xe6c2df83fe8c33 0x7cc40e888c87ff)))) (q (q (q (w 0x18ae28d88528c4b 0x18ce5228971083d 0x211a31ac4af0c45 0x3cfc470463b85f6) (w 0x18940f988668c7f 0x210c5df883483e7 0x13f627e8d6e8c4b 0xfb61ce83ed08c5)) (q (w 0xb7a320c549107d 0x195c1af464581ca 0x19264f2861a8c8f 0x1ccc3a48b2f070d) (w 0x15940ad425784ae 0xb622b2c1270772 0x6941d085870b4a 0x1ff432283390992))) (q (q (w 0x108c3b384190e46 0xb663428839120a 0xce64198bad16b5 0x34ea2c3c00b1a29) (w 0x39dc82e464593ba 0x1f74276854f0c97 0x1932327c27b0c9b 0x14146528c8b1b92)) (q (w 0x11fc09783b90012 0x1622234c2ab08d2 0x20fc75185a5137a 0x1efc2f88a9b0c62) (w 0x19466528207083a 0x30044248e7b096d 0x194475084fb065a 0xce441c88350b0e))))) (q (q (q (q (w 0x153c2aa8e33107a 0x11a623484ed062e 0x1404273844508fd 0x16ae08c85aa8ca3) (w 0x16ac23f85a90ad9 0x4642a9883702e6 0x300470d45a989da 0x46432885a90a16)) (q (w 0x3de41c545ab89da 0x35dc13281a28ca3 0xdc42fc8207090a 0x121613a824e84cb) (w 0x2a6a2fcc46108b1 0x2fc15b46138c26 0x2b0a15bc2cb2076 0xe7422f83f9027a))) (q (q (w 0x125415b84590736 0x7741b885530246 0xe0c0e181c50822 0x125222fc003000a) (w 0x117c22e8551056e 0x1420881dd06e2 0x85a15bc383038a 0xdc4241849509fe)) (q (w 0x113478f8234842f 0x68c12182ad05ce 0x85c0038597197a 0x48c2a9800d0a6e) (w 0x10440ee837119d2 0x57a10bc2b70706 0x35c15984cb023a 0x1cb42f380090b76)))) (q (q (q (w 0x30c5618cbd07f2 0x13f468d40d78246 0x6043cb411d9b76 0x1a0a11ac15d02be) (w 0x8d42248ca10b7e 0x349c16b811d06be 0xc40d1805900ca 0x35c0038a0f0616)) (q (w 0x48c2a9800d040a 0xadc20881dd06e2 0xe0c10b81c1010a 0xdc42078bea80b3) (w 0x2ba40c185f281af 0x35c241800d0816 0xfe4003849508c6 0xe7c1d783d30766))) (q (q (w 0xdc420781a7093a 0x57c10240d780b2 0x11dc72280850c22 0xb5c1db84ff08f2) (w 0x10342ca83e70352 0x113420781a706a6 0x4761b880d70892 0x9c00483f508e1)) (q (w 0x18740ce8e250ba6 0xc1e041a786e2 0x12741da855307f2 0x35c1cd8059081e) (w 0x48c1e041a986e2 0xd4c6938553037a 0x35c1cd8059081e 0x4740d482b906e2))))))) (q (q (q (q (q (q (w 0x6a409181a68353 0x164207849d06a6 0x4741b880d70736 0x1c2a983f881af) (w 0xdc4207849d01ae 0xebc61940d7801a 0xb5410f837a823b 0x11643488470834f)) (q (w 0x220d4c3710aa2 0x102c3e083bd077e 0x47458483990352 0x194006805906e2) (w 0x2c2208ec0d708a2 0xdc408e839d0aa6 0x4f41278ac2823b 0xc67e80270c4e))) (q (q (w 0x16409183c108e2 0xe7423385530736 0x35c08e85e7001a 0x48c3e0413d86e2) (w 0x3402c81a90816 0x30c56641a9827a 0x90c81d8b67092a 0x119c318845903ae)) (q (w 0xe643cf83d30766 0x179c006805906e2 0x4f406b811d0446 0x1642a981a880b3) (w 0x83c0618bb880b3 0x2ba40e340d78426 0x15a417d838c823b 0x30c0d38205046a)))) (q (q (q (w 0x100c550811d010a 0x15c24a84630596 0x1164001800700c2 0x30c0e0821280af) (w 0x69e6508204827b 0x83c0ce869116cd 0x6a602c813d08b2 0xc9c0d481b709ad)) (q (w 0x118c2018483065a 0x16402b813d092a 0xad46a981a28353 0x2bba0dec4cb0a66) (w 0x55c2a641dd8d22 0x317c30b41578ad2 0x55c2b7815f040a 0x324205ec445017a))) (q (q (w 0x57c1028c5f080e 0xa5405d81570ade 0xf5405380bd1416 0x136c2df85990742) (w 0x2c5455781dd0732 0x88c1108a270d06 0x91c0de82110342 0x132c06b81b70486)) (q (w 0x15c09e81a9000a 0x116441c80590aa6 0x2f6265813080af 0xe7c06bc5bf0e0d) (w 0x1a74241413d8566 0x89c4a5824c8353 0x154c06981571a3e 0x178c29e839f0ace))))) (q (q (q (q (w 0xacc0e3839f0b7e 0x40ec0d480050182 0x15a4505840315d2 0x55e19a853d0ace) (w 0x24d20d4c50b09d5 0x153c0918d8703ba 0x6a20dec57b0aa6 0x153c02c8553088a)) (q (w 0x289c68f80908353 0x14f46508157027a 0x4740de805712ce 0x2ec06082b31ab6) (w 0x48c00280070996 0x68c2b485530a9e 0x2ba42bd8a0b0596 0x159c22481a90806))) (q (q (w 0x15c3cf81dc8183 0x154c2a78123066a 0x40d202bc1a304c2 0x4763cf8d5b1942) (w 0x15ec2a9812303b9 0x1664013837c827b 0x4f46c385bf0e16 0x154c2a78123023a)) (q (w 0x15c574857b0596 0x15ec50582cb0906 0x11240d4840315d2 0x2e0c0d340278182) (w 0x6a45058027010a 0x20d40a684b6804f 0x3c0a060c1f300af 0x6dc242411d86c2)))) (q (q (q (w 0x55e4ec84d6827b 0x69e55382250519 0x12da0d4c1230ab5 0x79405181db02e2) (w 0x163c0d182f703be 0x5241b08365129a 0x28e23e833b0286 0x16b20a1c26d0491)) (q (w 0x34dc0e641499ea2 0x28044ff41bd922a 0x105420087bb00fe 0x142c42387fd06b2) (w 0x71e0ce83ea80ff 0x25a0b8c1711069 0x2ac056802100d2 0x328453885cb07ba))) (q (q (w 0x29e42b783e70a7a 0x36c5c440698aa6 0x2a4016809700b6 0x13545268071015a) (w 0x5c40ef80690ace 0xc140b18553040a 0x1902016c305149e 0x29d43ce82f902ea)) (q (w 0x154c0b8883700c6 0x48c41c84a5149e 0x11202dc02d060a 0x55424f8c47099e) (w 0x172c1ee80ad078e 0x14f4650806314e2 0x8142b781df02e2 0x67c0b181230aa6)))))) (q (q (q (q (q (w 0x16c5278a7907ce 0xb61848305005a 0xcec46184cf1a45 0xf6650803c80b7) (w 0x282c2228ea30c2d 0x5d441882dd052a 0x107436f857d05f2 0xc2441c81230aa6)) (q (w 0x28c440240698246 0x15c44024097883e 0x1a420f8a3115ce 0x346f78aaf1076) (w 0x3a8c248406983be 0x73620e871901b7 0x8412780ab02b1 0x7640f283dd078e))) (q (q (w 0x313c2b78ca10b96 0x129406d41598aa6 0x107438c855302b2 0x36c17c817481b7) (w 0x1640ef82050612 0x1a6091802d00d2 0x1a40c28c4f01f5 0xc140918839040a)) (q (w 0x11ec6278b7680d3 0x33c69e815109c6 0x48c184806903b2 0x48c230852481b7) (w 0x54406d857c82a3 0x1b442a40db819e 0x35a441c882f096e 0x2f0c182802d05f2)))) (q (q (q (w 0x48c18480691a7a 0x54406d8a6f0bca 0xa5423d84930676 0x1b60678473020a) (w 0xb7422282950209 0x5d43af8135091e 0x1ccc41881231072 0x41642188351a42)) (q (w 0x105439983871a8d 0xde40aa814f015a 0x179435986b10676 0x4144178d691b5a) (w 0x1b427183d905f2 0x54406d8bc303be 0x33c80584a51a7a 0xb40ce819f0246))) (q (q (w 0x1b618280690612 0x1e0a067c1230bf1 0x20f441d802d094a 0x36e036884900d2) (w 0x2232082c06d1091 0x21e446d8eb7067a 0x17a443741359186 0x4d43c1814f9102)) (q (w 0x417c40141558246 0x53c41c886b0962 0x313c091813502aa 0x2ba209aca790cae) (w 0xbcc41c414f86e2 0xc4c63641558246 0x20442008edf165e 0x195c0e781551006))))) (q (q (q (q (w 0x1444091883914f2 0xc2418280db189e 0x55641d8105005a 0x16c1298dc30289) (w 0x36b445e8b1b0a42 0x313c45f8bbf105e 0x4d408281551102 0x1b406d8a790cae)) (q (w 0xb41848069060a 0x188c446402d9076 0x15aa036c8c30c7e 0x12bc41640db8b7a) (w 0x211c41c80db1102 0x2e3c03688da81b7 0x108c3c08839095e 0x94c7ce889280db))) (q (q (w 0x198c63781a500b6 0xd4427284b70a42 0x22fc45d88e300fa 0x1b4461885b1102) (w 0x48c20e88eb039e 0x10e422a405b805a 0x23643c185f7079e 0x2384460827111a6)) (q (w 0x36c20f897100b6 0x1b202dc123005a 0xb4a036c02d0246 0x1fe43fb85f70872) (w 0x1f649484410fe2 0x68c69b8425090d 0x48c2998da91bae 0xc9419486dc81b7)))) (q (q (q (w 0xae41ae84c6820b 0x9bc3298cae826b 0x27404f838a82ab 0x110c3aa83e50842) (w 0x3b2a04fc4190e7a 0x122427784f5008e 0x112c25984a91516 0x5663898524808f)) (q (w 0x7662ab8919038d 0x17fc0eecbfb1065 0x84e42485f11baa 0x3a10bc295080d) (w 0x1cf4180855d0426 0x54a109c0010832 0x84c41a422183f2 0x3c41d81d90aae))) (q (q (w 0x13dc29342138aba 0x7642be82130106 0x12942ae800f1076 0x1e1c06040839dd6) (w 0x7f43ae80bb0bda 0x395481d837d0012 0x141c1f3839f1416 0xfdc1f884f90a06)) (q (w 0x126c1b882c908ba 0x7664ee84d28177 0x40ec0fe8d790fe5 0x241dc835f1416) (w 0xdc415e83f70122 0x77c2a140918aae 0x153c00785550aae 0x406c4244213833e)))))))) (q (q (q (q (q (q (w 0x3f211ac5570be2 0x130207ecda7141e 0x3782124c3650402 0x14ec495406b80d6) (w 0x562146c82f119e 0x15f4091800102a2 0x28e051850882a3 0x56620b8373080d)) (q (w 0x112091c1230a65 0x6841634045833e 0x9260d08248855b 0x15f215bcec71bb9) (w 0x71423240cb8196 0x212412d8bce8573 0xb1e41787dd1066 0x20d4424884b102d))) (q (q (w 0x337c1168a568593 0xb4e2fd8e068597 0x22216ac33b096d 0x105c20384230c72) (w 0x18e416e408981ca 0xa3443a42d7872e 0xd0c7418876851b 0x10540c787a30f76)) (q (w 0xa3441a884905bb 0x1e439b808704a6 0x1f8c2fe87f6810f 0x76c42184371092) (w 0x15bc1e4850b010e 0x345578dfb0ba6 0x60401085a10b4a 0x67417482c5062a)))) (q (q (q (w 0x7400f8465040a 0x24a043c085000a 0x60404381b5102a 0xb1400a8553062a) (w 0x7c232820505d2 0x6740428005003a 0x16fc01e8aae810f 0x168404385b90d2a)) (q (w 0x119410280210afa 0x214002801d003e 0x21e0b88144807b 0x1bc0c288f50719) (w 0x94c70e8086836b 0x24c0b888350a42 0x15ea043c553036a 0x401c0ae8481126a))) (q (q (w 0x3ea146c06f11ea 0xa340498ddb19be 0xf4043818105f6 0x153c81e800d0aa6) (w 0x81417482c5002a 0x1400e801f08ca 0x1cb47b3403d810a 0x1bc39b88f502ba)) (q (w 0x6042a9854f0006 0x24c79080fa810f 0x154c18a80870127 0xba41628015207a) (w 0xf42a7819d040a 0x1400e801f08ca 0x6d40494087810a 0x154c01e808705f6))))) (q (q (q (q (w 0xb1400a854f207a 0x7c232820505d2 0x560428005003a 0x8f42d382dd1a59) (w 0x36412e8847107e 0x1c472283f90bde 0x614417820d071a 0x257c4218d4300c6)) (q (w 0x16843188aaf0886 0x77c0f382f700d2 0x81400a81a306f6 0x741748465058a) (w 0x21403c801f0042 0x342a980050006 0x562a8854f207a 0x2ac0d1826d0091))) (q (q (w 0xac17b82ed0316 0x1ccc1414021810a 0x3c64417403d882a 0x21401e825304ba) (w 0x200c63a888a807b 0x214421803d1106 0x841338282807b 0x154441c8085007a)) (q (w 0x3420a8733002a 0x15c417180588043 0x153c2a98ac9140a 0x20ba01ec5511072) (w 0x105401e8733050a 0x211c41d88430686 0x7140ed88491066 0x342a780030042)))) (q (q (q (w 0x3da44174021802a 0x68c753829502aa 0x3bc17682b905d2 0x71400a800505ee) (w 0x13244a0874a807b 0x1c9c01e8049920a 0x211c20a841f0e66 0xd0c01085511072)) (q (w 0x20cc00681db1092 0x1ccc0248846807b 0x15c422c4049882a 0x16241cd86570cb2) (w 0x17d42d285d107b6 0x10543e2862f0c62 0xa0a043c4431206 0xbdc043809384a6))) (q (q (w 0xd0c20a87330092 0x20d47518847107e 0x153c2a980851092 0x842a88839001a) (w 0xbec010c833007a 0x15b456984be807b 0x8140f98fe907d2 0x2c7c41987730006)) (q (w 0x20e4006854f010a 0x5c2043c5530aa2 0x2fec4218163203e 0x2ae4248343050a) (w 0x21c17c82ef0346 0x20bc20a87331066 0x8400a800d010a 0xa9c0d140d9807a)))))) (q (q (q (q (w 0x35cc7ea819b05d2 0x20ca07dc003037e 0x3abc20a87330156 0x20bc06c82b9040a) (w 0x34002808501f6 0x2ae01e8021002a 0x1ccc421825d0505 0x34042882f082a)) (q (w 0x8c01285a10b72 0x3aba06cc0210156 0x5400180d91ae6 0x36605580230042) (w 0x5ac07dc2ef0041 0x540018d731b9e 0x3ab401040158046 0x6d40b882c68043))) (q (q (w 0x5404380fb0042 0x214055801701b2 0x153c81e800d000a 0x69c1c64015807a) (w 0x6140da806f005e 0x20d2010c1a1000a 0x11d200ac085002a 0xa5400680239402)) (q (w 0x71417d80ef05d2 0x3abc0c2902c805f 0x14b419588470fba 0xba400b801d14a2) (w 0x76c42481c5010a 0x10543dd8733001a 0x2cec3ee403d8ffa 0x14b41958ca10d2a)))) (q (q (w 0x190c2b8879f0b36 0x1ff401e82950046 0x105420e87330f5e 0x212422581c5010a) (w 0x20e400681db005e 0x8e2a7883b0aa2 0x9419b83850b45 0x291c41d4025838a)) (q (w 0x108c7b387731072 0x3c5c19a83850232 0x396c83289f7044a 0x176401282e9054a) (w 0x153c011882f0c1a 0x71400a85510aa6 0x47 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298280538107340922913),(5,102816082436129),(6,2072801),(7,15033811097),(8,15101305032),(9,6937391256114866212516770131591240),(10,123707541872775),(12,9187487461137297113121),(13,963884132261617799),(16,326708460676135875010797587932897319460999),(17,1040455221262737523),(19,9298199468923451842674),(22,136903828775026),(24,1058470170803470504),(25,1441290423586218016),(26,9298276019114752237646),(29,59487983428382150590640564383324520527),(31,139102583791803),(33,626472924513526810933300887666),(34,8634098645877877235881),(35,57491565274013368737156950738342133766),(36,74962292831366405511716923),(37,1824007880823758854),(39,123151477047328),(40,9298280541962477576307),(41,34760565381073707878440974),(42,108207347285591268805853271),(43,105563586183228),(44,1058472921126355058),(45,23021327190482545009671103527367329293533671284768),(46,96768768655499),(47,12885393440),(49,96218610016391),(51,1085463728873414798),(52,1121520016904495218),(53,9298280512273448853638),(54,343044507239979069757046205264418872975392),(57,8633913992245639495719),(59,108208011521560239305146455),(62,5111781309108951141211643736096808),(63,1117014213824241761),(64,1139543211910078497),(65,5050889501762491855947771490811993),(66,1581239),(68,4464630028179209642009),(72,5030631863957386532176924662431858),(73,1441290432110084273),(74,104580717454789898616406075),(75,9298240005709620797519),(77,9298276030114096889970),(79,3948013102775342211089),(80,97863179329587),(81,842273747042017394),(87,20771520163811004558456401839370944518),(88,108207752978843004245237798),(89,563013732344275036),(90,103371644061222677013782550),(91,7932924208295196278922),(92,1932160244524965910),(93,41376988307056858609519688710429671538),(94,8338910191807794069618),(95,9039963065737721258098),(96,1135012671697158258),(97,8338910223695779127410),(100,69521499588938100039286937),(101,8892366596249084100783),(102,139104932995244),(103,1099002568523849842),(104,9335137998014879309969),(107,616563963000100890667562369176),(109,8670987648018593210482),(110,71031291772857637833588850),(121,64987289796530653948436616),(122,102815881314472),(123,824254950485975175),(124,7121285484550198501536),(126,581900130816645216228114554995),(130,1967619060520045218664445557080089),(131,1139547609687761010),(132,1058448729051619497),(133,584378731273543600310540943520),(134,544759209075239204665674637457),(135,37783175096033157212422223),(136,109411734719758510718410799),(137,1099002566376079474),(138,842266599142613106),(139,7859263322892843270280),(141,7505115550093174195750185911320626),(142,842272646657949843),(145,124257364779122),(148,1103450635766685788),(150,8265105228604384698515),(151,986391134678147211),(153,9335110968167825211549),(154,9150643533480057020530),(155,544759510679549847462585925770),(157,114852565094406978030247963),(158,1085494515534733454),(159,9335174024612338540658),(160,6899906535768945041562),(161,6457139642003507781767),(162,131954281414688),(163,124528251295933721028591641),(164,4888630233699208426626881424638086),(165,8154168030943002083464),(166,105563586183201),(167,1121525515335049330),(168,616566683747408428915030237217),(169,11806758476523107786784),(171,56523739202121217682391154),(172,7748177509190992322582),(178,7018337717187497962871710070562898),(179,129205167104175),(180,842269349196906635),(182,85771571437601),(183,53330676506653),(184,105563317993505),(185,128657490829387),(186,117659959230487),(187,544997684231807063),(191,869290946961055897),(193,9187564043225642893426),(199,4362567728),(200,11806970155047147929632),(201,792315780396442806751290949684),(202,13873086586890558005361),(204,74962256289195864613060640),(212,123159933730930),(213,71032730812578761746522250),(216,93702598165046504173453352),(217,435807790716356108556700885127),(221,66497598520821549844570252),(222,71032878246906568029356166),(227,8671005642625155195053),(228,886401642377635721902182555727),(229,1135043461982658740),(230,1035941169899167766),(236,6899906534668695027826),(237,1499200),(238,1441254143729082400),(240,73752518646206061589266546),(244,96722773211589328304087072),(246,113261509714017),(247,2535600817310994151401200980156456),(248,6899906538516717379726),(249,1135012671697158205),(250,70728580684588718048231560),(251,1058442131310518411),(253,8486434621845811880075),(255,1053966020749000818),(257,7505070978808051422927532427984912),(258,123707944304754),(261,111834272426527463511351346),(265,8523382150988863578227),(266,869297543158374545),(267,12012937238),(269,4243021385370123419674),(272,11806758476523309113376),(282,1121516713470296161),(283,111834272426527470155358258),(284,1098993770350174322),(290,623994324019996184319509258413),(292,8670811987840976789619),(299,8356662267104556001036319418867744),(300,9335133493863080435826),(303,15975961310911032279054),(304,1013413832557961330),(305,16107921505),(306,8855495628299160641650),(309,1008911882198048801),(312,9298276029017134923869),(316,1121502420288675873),(318,8892172917275381571719),(319,8265123247398658908303),(320,123155772538913),(321,1441290432110084144),(323,1139531664151781490),(327,8597025012095827361942),(328,544759510679549847462585991314),(331,1135007721679921267),(333,4612194975767178207264),(337,91282754745906969293742122),(341,102816485367922),(342,66498742295524109997809816),(343,824256050064851097),(344,102816619585650),(345,100617327632498),(346,102816350888050),(347,8633913992795529773191),(349,7969808679346279465096),(350,9150666051479267565703),(352,921139219441970303187357958226),(356,96723363592960381536296992),(357,132503701938349),(359,131949516349528),(361,517972787999858726),(362,12684107808),(363,931024605758256128664122351638),(364,117657945710647),(369,4612231017210795745367),(370,1589839392301080608),(373,8043627195683057139855),(376,12618608887587232473170),(378,1966295),(391,69520835551139058686623766),(392,132506721984528),(393,563013732679770189),(397,37783101309053563839307835),(398,4612167953621134778447),(401,9298240006267967332527),(407,103367622153040725921095702),(412,136902151102522),(415,126455515504777),(416,1103511113872875695),(418,8892384588107202551977),(419,9334597487985141751840),(420,8670987641970541060266),(421,8855301948774091194429),(423,606662256222175263997708968090),(426,76472675203001115532853273),(427,9334899244553942073369),(428,136349643186265),(429,136905640812658),(430,139104664068210),(431,134155586912370),(437,896306371617738378730550288463),(440,129208120270962),(446,842271545871089778),(450,15705333875),(451,175926223011872),(452,56826829549478661405584010258208637000),(453,175926222913568),(454,465519862336850895076083253388),(455,134705409581170),(456,108208011521560239842902054),(457,1585320401323098144),(459,206716307144792),(469,136902150955153),(470,1693419988130267224),(472,206716307144808),(476,120410684416114),(482,8486434630093356777606),(486,1711436585126035516),(488,108208048433061136637419590),(491,13208954254043841880134),(496,1711436585662906428),(500,15436898419),(502,7896156836882275721362),(505,8634004026300337676359),(507,1058470171944280203),(509,123158255771823),(511,9298280536464919437427),(512,53332488683552),(515,3691397142),(516,842273746773524594),(522,413),(523,8121122904),(524,432),(526,420),(527,416),(529,428),(541,105563586494497),(542,4169401056006064472113),(543,83569393803297),(545,424),(547,481935743771099215),(551,76171514199764863985320051),(553,846853145309220565352855535686),(556,9003029041347177382002),(557,4243215057748501389391),(564,9187464939842236186799),(565,517972787932479526),(566,846779544618819698),(567,63779392733266),(570,522480784801194034),(574,846779546565165170),(575,1121511768487010418),(580,43435675926542),(586,8338910223695174844530),(587,119861331779735),(592,26391433527334),(603,4362567712),(606,53332421484570),(608,6936818044912748806259),(609,9003029023752843591794),(610,124257498996850),(612,8121024600),(613,124255217016946),(614,8486322025807343861928),(615,6936818041062914310258),(616,8597218666330316988586),(617,6936818045460960821362),(619,6936818041063652671602),(620,136903761952921),(624,9335174026808475754610),(627,50583642456090),(628,106114483200145),(629,1053962173397303378),(632,563012631691485213),(640,517964540790104090),(652,846779546498056307),(655,8670816494188309299314),(656,4362469408),(657,238048629882912),(659,1139547610090717298),(660,435807790236727249641877414030),(661,596739995343826685378763563150),(663,121510733349021),(664,571992983282041853086264336499),(671,6457000000171308146714),(672,623996741243946144036853047321),(675,517946396431958042),(676,463919145969901590),(677,604181540218852525506794217586),(688,68312463232980814893826162),(689,486447589735653418),(690,544759812652633238847762882674),(693,11806974655902626881568),(694,104580717454789895864901658),(701,134155587002482),(703,842273745968218226),(704,63779392602162),(706,5111707020012356457651222387884058),(707,1008909132612771873),(709,777520042916281053504187359287),(711,842273745229897842),(712,9334894774494520754291),(714,1121520566325100658),(718,9334894770645156020338),(719,71032915262005098922950770),(724,616564870026443938522305618007),(725,75264266189509808718831703),(727,1711502556964552764),(728,14020088509751603241019),(730,1121530462130765977),(731,891425031574052344718489616454),(733,129207784546445),(736,436899197539844125),(737,121502545149984),(738,1139547611097399488),(739,64684246648829265239007311),(740,517963990832963606),(742,9298239982624977420440),(743,761196308224680078),(747,100953792367884799778045966),(750,1099007517198622834),(751,134155586125907),(756,68723839295520),(760,16107815009),(767,8486344547104082747565),(773,123157450194977),(777,1121528813870317743),(778,72846045755028807307436177),(779,47834259308566),(780,623997044324473768516387455091),(781,623996742093032377854448730280),(785,4464621025927824416800),(786,131954280620064),(789,104576695600647841765367834),(790,53330676416537),(793,563012083009683516),(794,4464621025927757307936),(797,12282175608),(802,6899893028269067665565),(803,124258907758706),(804,76171477306278366437310636),(805,15033122833),(806,1794192),(807,132505849438383),(808,11807055750386760032288),(830,8301827553025110163592),(865,563009333223759931),(874,216055242899462),(877,224851335921670),(879,3449143),(880,71032730812568866141888668),(882,3547451),(890,9298276029017135185952),(892,3318049),(893,3350817),(894,33851841631294956146851856),(895,3187043),(899,75264192533143952200892568),(901,842272097640358027),(904,3547439),(907,102815881289882),(908,3449175),(913,3547447),(915,3416379),(918,995415378242396298),(920,1117025212095135911),(926,3547457),(928,195168951697480),(929,218258695880776),(930,222656742391880),(932,224306009833544),(935,132506923147409),(936,3383631),(940,123709622419609),(941,186372858675272),(942,1058470169931014317),(947,3514711),(949,3383643),(953,3514715),(961,563003285842886688),(966,129756197945441),(967,136904768684149),(968,136905372786861),(976,1824024375511933004),(979,9335043359741414219808),(982,3416435),(983,3449203),(990,4464634536726975152160),(991,3449191),(998,3383659),(1004,12766200854575686836250),(1005,571996610354788220889556443309),(1007,1080969473349263407),(1014,1761376),(1026,109417084915129649931706447),(1043,1013430876128878737),(1045,1085496717980836020),(1063,1080959577744744497),(1130,1139539913039290541),(1134,1085473624679514269),(1138,136352328237229),(1141,3449209),(1144,119311441690777),(1147,13872496542763753201752),(1153,3481959),(1155,100617260703894),(1162,1058448728514674830),(1168,8855419025870922981469),(1171,129204092354606),(1182,139104596893867),(1185,106114416181401),(1187,103914385932352),(1190,102814874558598),(1198,1040432131049119914),(1205,1040432131183337622),(1206,136345952133207),(1207,136354474958935),(1208,3416445),(1210,869297544232173721),(1211,170435509936178),(1213,106114953085081),(1219,1062978718233223343),(1222,3416411),(1233,119854485659731),(1236,1085494517078286505),(1237,12765664862997775466522),(1240,1044962120432017583),(1241,1040432130981970062),(1244,108202698242195238399959087),(1246,128650578813027),(1255,1135030266030686301),(1257,129206173802669),(1258,16174678121),(1259,13872496536165609562177),(1262,103916399558813),(1265,990912328102002771),(1267,139104395559032),(1268,15839133808),(1272,66528037625944),(1274,12550840474),(1275,98967926169768),(1280,138555109056627),(1281,136352328163480),(1283,14020088512500852293692),(1284,108202661326189092844003375),(1285,124258908258418),(1294,13651108582383788974135),(1296,3481963),(1299,103915594293390),(1300,96218677321870),(1304,3416427),(1307,111829881506892948957519927),(1308,1134992874514653275),(1309,1612416766616289350),(1314,14020088508102268911676),(1317,1117025214578606280),(1318,136904298930380),(1319,123158188458017),(1321,1121528813870022824),(1323,1085470876840091821),(1324,8486326530506415587462),(1325,106115020226720),(1331,1080983767000760399),(1340,136905573990569),(1344,68727597850712),(1349,27506161805062804009533446),(1352,1441220604597633053),(1353,132505983885488),(1355,100616858042521),(1357,136905372786864),(1362,134702725243050),(1363,60452784991338113027678348),(1367,1843278),(1368,1121528814138458288),(1376,563003285641101341),(1397,1053962173196869770),(1399,8560329705974331457736),(1402,1121530463808970968),(1405,1058442131310518414),(1409,127558851780647),(1411,73752592536779443454320793),(1412,8707921672962785788108),(1417,851278747542053002),(1418,136905372827879),(1421,563013732679901244),(1435,26297235985448724523532298),(1438,123158188392481),(1441,8892393559566422908960),(1447,9298280541963685781725),(1449,8486339991271142645818),(1453,16711688364),(1459,8560329705972183711912),(1462,792729753094414482),(1463,225331384385924658206408327174),(1475,139103053611165),(1476,8301958157414907936913),(1479,12987070831177367224352),(1483,66496823744058005826723980),(1484,111834788881267204559659058),(1493,130305953980587),(1494,106115422871725),(1497,1085496717980950733),(1506,846779546028187787),(1507,1058449279075721355),(1509,63475173277808086433841299),(1510,11806479219254303875113),(1514,12618036865563303231567),(1515,76171182131347189529133243),(1518,1135039612953878729),(1525,8523413692131522830515),(1526,1121528812594921645),(1529,8560329705974532849870),(1533,1441220604597854240),(1535,1139544860908806325),(1536,1139547609687875765),(1537,108203104088588605979025455),(1543,1139539913106366621),(1546,1040445325121503367),(1549,15772475506),(1550,139104597278893),(1554,170436315242534),(1563,103367400792108542871592982),(1568,1040428282691068039),(1575,16712081577),(1577,8486524694388450672815),(1580,139104396075184),(1585,1121523315976560841),(1588,12618090910408166268950),(1589,12618090910408166268998),(1590,1837521980254511180),(1592,846816880043501910492797386774),(1593,1139547609687883957),(1600,9335151511563211866289),(1601,1117024664621359281),(1606,1058448728716075162),(1607,1396218146784206886),(1609,12081045675),(1613,869298094256513184),(1614,563016481593196636),(1615,1747432393037717551),(1616,123709890822301),(1618,102816485294234),(1625,8486322025257252274310),(1627,3408064),(1630,8670987648019868237962),(1633,8596975459854200217740),(1635,12618554794363924963398),(1640,103366643761299),(1647,132506990272685),(1658,111829918476942290041921591),(1660,1396179110363324454),(1663,8892118859784725340299),(1664,11142342363015744405542),(1665,7121235942204847161486),(1668,136905372827849),(1669,16107962447),(1671,131956429406352),(1672,113259361722383),(1675,11142698173774585741350),(1679,65289410557456870878118033),(1682,16107962574),(1688,105563586043937),(1689,16106922063),(1690,65893393987035604089716874),(1691,1058448728514699406),(1693,6936818043812968784040),(1697,16107307087),(1701,824256600088977543),(1705,102816283992218),(1706,109420848037343917704527946),(1709,8523413693231168536710),(1714,927847086019059776),(1717,117657945514073),(1722,139104395583661),(1724,1139539913509036205),(1727,56826413324833400558870668),(1728,100617462005910),(1731,1135028616763613340),(1733,139104932995265),(1738,111834271908550282834534450),(1740,123155772473377),(1747,71032730812578761746538634),(1748,1058470170803527855),(1753,131957099831405),(1755,8744815150663501963406),(1757,123709286932626),(1758,136905372328105),(1759,1040445325188653191),(1760,1040455770549117063),(1761,792729753027223687),(1764,96217066512527),(1765,1843290),(1767,96768768532615),(1768,130304208887976),(1770,132503232192687),(1772,1085496717980590253),(1773,130303873360038),(1774,8633913992795529773222),(1776,842273747645841542),(1778,132503232192657),(1784,132506721837225),(1787,11806479223652350337056),(1788,1117024664621359272),(1790,131945757810735),(1794,132506721837201),(1805,138553499271261),(1809,67706930240855147390500897),(1814,1085473625149341856),(1816,132506654728361),(1817,1695834),(1820,932341339932188806),(1822,13355924648408021327914),(1824,139104395591853),(1826,138554573168781),(1827,1794144),(1829,132502896615595),(1833,1139543211641249949),(1837,842273747646120104),(1859,932341891634372743),(1863,9298240006267967250602),(1864,69823804974949733793865862),(1865,8389369885),(1866,563016481593065532),(1868,1139544860908806312),(1870,132506654875817),(1873,126457662332999),(1875,15503081578),(1879,16711606444),(1882,846779546028318867),(1901,1080969475564880044),(1908,136901278662809),(1909,16711516313),(1916,1824026575072108616),(1917,98967926202513),(1918,37782510950181813489213480),(1928,136353804386393),(1929,1058442681200550027),(1936,132506923163821),(1942,1396207697397170198),(1944,66524815949856),(1945,106114617417881),(1954,1013430876934217881),(1959,4612194960923368480800),(1960,132505983983792),(1963,1053939631262097546),(1970,132506990272657),(1971,129206173704365),(1973,6494033124652764766350),(1976,132506721984692),(1979,508942496047685664),(1986,138553095626845),(1987,9298276025712023183453),(1988,1134960438518939680),(1989,12282331289),(1992,134154512908402),(1993,4612231007314721300512),(1999,3288653839),(2000,113813010628679),(2010,1121528812594897041),(2020,842269349196734606),(2025,824254950418817166),(2035,1139547606465912911),(2036,119857236893723),(2042,105563317608481),(2051,56825306493165181198278796),(2053,139104933027954),(2056,7084391982655930638369),(2063,8892109854235006476430),(2071,1085463728873414795),(2082,139101979648157),(2094,737358),(2098,842272098110193806),(2105,4868253726446106077655088279683208),(2114,534854175943384603354314457224),(2126,797205857883873312),(2128,72540161344831921641349179),(2134,72846414752945283790135462),(2141,896306371543924372040243961903),(2144,123158188490785),(2151,1085494517279613073),(2159,1139516820342177945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210441b81730bc1 0x58c1c587330f9a 0x3e442a584970ade 0x419412982cd05a2) (w 0xac40ed85531b9e 0x71420480590b1e 0x15442a780c30ae2 0x81400a80a303d6)) (q (w 0x1482012c0850046 0x280c54d884f02e2 0x941078f5703ea 0x164051801701de) (w 0x8c204858f040a 0xc04281c503b6 0x20e2011c0150a9e 0x108c3b38025816a))) (q (q (w 0xf62be80c3005f 0x3e42017c0df005d 0x292c168839b1b76 0x21476d81df13ee) (w 0x344412f8418810f 0x3abc043862f0cfa 0x28c0f582010bca 0xbc15880c3040a)) (q (w 0x37c00b801d007a 0x15442a78005010a 0x154c0118233002a 0x94c68b89e8802f) (w 0x179420c84a10e22 0x28c0d2857d03d6 0x21420480c3040a 0x8c00a85510a9e)))) (q (q (q (w 0x7c839402f802e 0xf6042833f0372 0xbdc05681850b99 0xba476d8e5b03ca) (w 0x16ec52582a3007a 0x340428b090732 0x1c4400b8233002a 0xfa465e81eb0832)) (q (w 0xc2a78023005e 0x6141c6403d8aa6 0x18c42e682a31c8a 0x2c4c19681df05ee) (w 0xba414782a51cb6 0x340028003010a 0x1c4400b8233002a 0x21e0f585530832))) (q (q (w 0x4c4129867d1a21 0x7c38b823b0482 0xf404381a5067e 0x140018cbd03d6) (w 0x1c441f48233002a 0x8c2a7802f0832 0x65408d403d8aa6 0x77c48382950c92)) (q (w 0xc01e820f01ea 0x5c1198015001a 0x10743d784150f76 0x8da01ec02f0046) (w 0x1ebc00b82e9052a 0xbc043c551083a 0x292051c0230a9e 0xcd46888131030a))))) (q (q (q (q (w 0x3d5c1128227047e 0x54002800304a6 0x153c20c87110466 0x8ac69a40a58aa6) (w 0x3444055c0a70cfa 0xc11d823f03d6 0x10643888015000a 0x18ba06cc5530a9e)) (q (w 0x20d40538dfd045e 0x2aa053c5531a22 0x542a780050006 0x169416988408157) (w 0x7ac05587df0c62 0x29406c80a70482 0x28c0d2833f003e 0x1c441198085107e))) (q (q (w 0xf4011802f0832 0x153c001803d0356 0xbc1f480150aa6 0x7c0fa403d8046) (w 0x1732051c003067e 0xba417d832d0042 0x88c31782a30146 0x3404281eb1eae)) (q (w 0x106438880170466 0xf475781ab05f2 0x54011802f07d2 0x5e001854f0aa6) (w 0xf475781ab010d 0x54011802f07d2 0x86001854f0aa6 0xb4c2c683f31071)))) (q (q (q (w 0x2ac3ef86310b4a 0xcfc00f80a501b2 0x20fc00b8021034a 0x240c01e8eaf0356) (w 0x8cc01783e90886 0x154c2a78003010a 0x5e01180150aa2 0xa5421b82031071)) (q (w 0x3dc0a182e914ce 0x9f40fc8aaf1086 0x1ebc00b882f037e 0x542be80c3083a) (w 0x7e2a780230aa2 0x37c17482951b29 0x2292010c1bf186e 0xec01088ab06d6))) (q (q (w 0x5c4178aaf1086 0x240c2118767107e 0x10743d784431442 0x8c2a8857d0186) (w 0x7c757800d0a9e 0x37c0124021802a 0x93c13a8e5b05d2 0x960df84230ece)) (q (w 0xba432482a51ba9 0x3abc0108025003a 0x342be80c3003e 0x542a885530a9e) (w 0x5c41781bf0046 0x24541f4858e803b 0x20bc0df801d1b4e 0x154c00a8023002e)))))) (q (q (q (q (q (w 0x20da00ac0030a9e 0x195c2ef40178bae 0xc8200ec8f717aa 0x58200fc31f009a) (w 0x14a2010c06f06ee 0x37246988ff502c6 0x37c2011c55d167a 0x694235402583ce)) (q (w 0xee1d38488805f 0x17c201ec0b71061 0x18b43fe404d8f22 0x9ec144800f106a) (w 0x20dc21a85f10fba 0x94c2a8883d0ab2 0x28e06685f0810f 0x2962a8883d0ab2))) (q (q (w 0x211c1ac807f0f4d 0x15640d482f7014a 0x2962a8883d0aaa 0x20f479889e70be1) (w 0x17c2053c5590aa2 0x20f42ac80a71c82 0x1ff2053c0870aa2 0x296c1b6818906ae)) (q (w 0x15cc41f8e9d0346 0x17d442081730bb6 0x10d43c68c590fba 0x20f441b84431442) (w 0x17c472089e70352 0x156405380ab906a 0x21c2a8883d0aaa 0x2ae055883c814f)))) (q (q (q (w 0x1c5420b84b90e85 0x10bc37e82690586 0x33625b82190856 0x5cc2fa86370bb5) (w 0xec431782db1082 0x28840ea81d10ca2 0x33439e87230f76 0x20dc20c84150886)) (q (w 0x20c40d4861f107a 0x10d472089e70156 0xd5c3fe800f0466 0x20f441b84b70676) (w 0x33672089e70156 0x7ac2b9895d107d 0x110c51085630bb6 0x1804420817301b3))) (q (q (w 0x3be41d862f0bea 0x3c12a81050ff9 0x68c15f80ef105e 0x20f441b883b014a) (w 0x3340d48e410156 0x154404380a705ea 0x2da052c5590aaa 0x70410480a7858a)) (q (w 0x369c41940ab92ba 0x1f742fa8f130d86 0x2ac1f484350f1a 0x3e142ac88370352) (w 0x21242a8883d0aaa 0x21c0428835014a 0xb4c7cf80528157 0x70402e80a680a7))))) (q (q (q (q (w 0x18c42d28053107e 0x20ec0d480ab1082 0x3e140438559106e 0x154441e8555014a) (w 0x28041ac87bc80bb 0x6a417c82f7108e 0x15540528f850ab2 0x362053c551107a)) (q (w 0x21040b9883703da 0x2ae41b883b1e42 0x29c055805d0345 0x20f42aa85590352) (w 0x41202ec0870aa2 0x9543fe84b7069a 0x20ec02e882f001e 0x20f42aa8559106e))) (q (q (w 0x20d405288490aa2 0x20f42ac85f1010a 0x36a4419405d8aa2 0x14c5d58cf91082) (w 0x20fc1f484d103a2 0x198410c8a9b0dfa 0x327405983cd108e 0x1c8c31885f50b4a)) (q (w 0x10d42f8878d0f8a 0x20dc20a84190866 0x20ec0d4882f1062 0x15547c280870ab2) (w 0x2944248551107a 0x1d3c5ad405380ba 0x20fc41a8c031082 0x2a6c3ee82570b4a)))) (q (q (q (w 0x17c43df84bb0c62 0x1bd4217842b086a 0x100420a841d0ffa 0x20c40298233001e) (w 0x156441b81a900ba 0x20f42aa8f85010e 0x14e05288490aa2 0x8b404a84c11065)) (q (w 0x1f7427482230e9e 0x1dcc0428b5b05fe 0x108c41a84350f1a 0x15640d488370a42) (w 0x20f42aa8f85010e 0x14e02980a50aa2 0x17c202ec1ed1939 0x212402e884700a6))) (q (q (w 0x20f404380a51f0a 0x15642a885550352 0x21e54d85f080a7 0x25610e82250669) (w 0x354a052cd790489 0x7ac0a040a78232 0x2ce77d824e8157 0xbf415490110665)) (q (w 0x1c407940b7800a 0x2cf401b80d31afe 0x2dc64d81a32182 0x14c0b18cd11d6a) (w 0x2de2a8800f0fda 0x3bec03181b30345 0x58c8608b3d0012 0x326c26040cd801e))))))) (q (q (q (q (q (q (w 0x3660b180cd010a 0xa403882431c45 0xaec28c849911e2 0x24078802b05da) (w 0x182c17e8dc92182 0x15542ac81a901b2 0x1544007805302c6 0x8546cc4029816e)) (q (w 0x58c0148bc52182 0xa62a8800f00a6 0x2de13b8f3302d9 0xaea06cc163072a) (w 0x34ca077c0f10056 0x2cf42ac883704f6 0x1fb42a8800f01b2 0x2c1c1cf40f180a6))) (q (q (w 0x31c4788d1f05a2 0x2a6c74a884681eb 0x2422b80ed0292 0x212407785450686) (w 0x6a40408f511526 0xa44198b3d02c6 0x3c06c883501e2 0x142c2a880530fda)) (q (w 0x20dc69985590aaa 0x3d2040c5590fda 0xa440ad807101da 0x155406a8081026e) (w 0x2cf4860802902c6 0x15443f6800f01b2 0xdc079408180a6 0x58c03780710346)))) (q (q (q (w 0x2040668b3d2182 0x14c3f6800f01b2 0x113c47240ef8aa2 0x10cc1e1884312d6) (w 0x20dc0d488f10946 0x31406380050ab2 0x2e1c01b81a3200e 0x3c407680ad0072)) (q (w 0x3bc09b8b3d01a6 0x3342aa81630052 0x3c06c90c10102 0xe62a880530fda) (w 0x7ac12385470079 0xe420982310152 0x46406280370346 0x3bc8038137015a))) (q (q (w 0x6a404080cd01a6 0x43042ac81630aaa 0x3c06c8833167a 0x14c01487ed0aa2) (w 0x1c011402981e2 0x14c06c80f10052 0x8e2a8800f0fda 0x6944198fe90435)) (q (w 0x68c1b7821f0496 0xc0c19d897514b6 0x2dc042883102c6 0xb3477d4029801e) (w 0x8c0148b3d001e 0x15542ac81a90fda 0x20c201bc0530aa2 0x20cc0d1858b05ee))))) (q (q (q (q (w 0xcec007836906ee 0x6a43f680292182 0x154402985550ab2 0x1c8c01182cd006e) (w 0x144450340398dca 0x10543e280391092 0x8c41d833b0832 0x15542a887ed0352)) (q (w 0x1c8c4bb40398ab2 0x87c20c829f0496 0x20c44ee81a31066 0xe442382fb0612) (w 0xa48608037059a 0x15640d4800f0046 0x1fb402985510aaa 0x28044a386b48047))) (q (q (w 0x105c540807f0cae 0x9e421f884706b2 0x1fb40118a4f0502 0x15542a881a900a6) (w 0xb147c840238ab2 0x840d1403785a2 0x2754264402181a6 0x1c40dd8b888073)) (q (w 0x93c6498250807b 0x75c0f185a080a7 0x20614f847480e3 0x35aa054c0231071) (w 0x8c2ad40ad8046 0x2b6056883c816f 0x68a062c5711475 0x8c78840d381f2)))) (q (q (q (w 0x20d2077c2ef01db 0x34078c84903ba 0x2b420a8733010a 0x205c4ee833081e7) (w 0x4642b6862b0402 0x21240d1806b1aa6 0x3bc07982f91076 0x540768553001a)) (q (w 0x153c05484230ee6 0xa7c20340ef815a 0x3bc0ba88331062 0xa845b740f38046) (w 0x26ac30b84070752 0x20ec41888370896 0x153c21187730aa6 0x17a07ac0231072))) (q (q (w 0xccc0d1833b060a 0x20c420382951aa6 0x3cc07a811913ea 0x20e40ba80ed0956) (w 0x1ff4056802301de 0x2d41ff801080bf 0x15bc2a9800d0206 0x108c3b384a502c6)) (q (w 0x153c011805f1072 0x17e3fe80ed015a 0x1d02077c5e91069 0x201418d85770a2e) (w 0x60c02c8ea71086 0x3ce424883b0b06 0x68c1d588dd1a85 0x17a441a82ff030e)))))) (q (q (q (q (q (w 0x20dc41984f1102e 0x154c006883b1092 0x17c2a780ed00d2 0x25346a940f5815a) (w 0xbbc15882050346 0x153c0348085002a 0xcd408c87d881ef 0x68c3a282610a2e)) (q (w 0x15dc0f581230f12 0x36cc40285630ae2 0x160c0c180591d4e 0x21242a7883b00d2) (w 0x3ee2a98837001a 0xb84050c2950141 0x350a082c1ad1412 0x20bc69d8a5704da))) (q (q (w 0x11fc0d18261020a 0x20fc7518617088a 0x28c439187bf01f6 0x107c20c841d0ee6) (w 0x5d441888370846 0x12d425580f501ee 0x8c07680690152 0x2b42a9854f094a)) (q (w 0x63a07ac7fd00be 0x3ed442186c30c42 0x20d40b881a30686 0x1a4285808505de) (w 0x21242a780ed00be 0x441cd8833001a 0x129407a81630ade 0xc642d74105815a)))) (q (q (q (w 0x2a2c22284f31f22 0x20fc75181af0c2e 0x28c439180f305be 0xa5414e87730f8a) (w 0x108c20a841f0832 0x20cc0828831080e 0x3441d8849106e 0x58c2b7850b0aa6)) (q (w 0x12ac25a8103094a 0x1a401180f51072 0x17c056854f01da 0x34e17f80d281e7) (w 0x1c1c41f8ea30189 0x277406980fb0ac2 0xa543b98a310f7e 0x108c20f841d1b0e))) (q (q (w 0x3dc4188011080e 0x12ac076806901e6 0x342a78103096a 0x8c41c805f0aa6) (w 0x2b407a81630ade 0xd5202fc7fd094a 0x20d437a883d00fe 0x8c41c8085108e)) (q (w 0x5d40448c7080ff 0x1fc2118767108e 0x1fe011883900be 0x3940448c69116d) (w 0x1fc52780851062 0x108c3b3805f1072 0xd1c200407f8046 0x21f454088ab015b))))) (q (q (q (q (w 0x21401188a91146 0x20d40a385f0818b 0x155c20a883d108e 0x1fc02f80c5010a) (w 0x211c044883080ff 0x17c03f88390113 0x214044407f8046 0x17c03f8839149e)) (q (w 0xb945c7407f8046 0x105c34f84b68113 0x2b442440c58802 0x17c062c0c5015b) (w 0x20f40428847106a 0x20bc2b8811081a7 0x34a076c9b10b32 0x20c2069c085149e))) (q (q (w 0x5d4247844502b2 0x1d9c011883900be 0x211c069807f0846 0x108c05c815880ff) (w 0x135a069c8470173 0x2122079c15706ca 0x3442380f59502 0x217207bc05f00fe)) (q (w 0x40e2a988570a92 0x12445fd8b53155d 0x10543b387331092 0x416006805f0846) (w 0x5408282d50a3d 0x164042830f040a 0x40c02f854f0aa6 0x40e2a7805900be)))) (q (q (q (w 0x105441a8147059d 0x40c0ba883f010a 0x8c07b8059108e 0x17c03f80a90a9e) (w 0x342a785408207 0x17c03f80a90206 0x2a408180e501a6 0x76441940d380be)) (q (w 0x210c318804903be 0x20d426489f10b4a 0x540a68849107e 0x3dc02c8847010a) (w 0x3401180d31072 0x34e02f807f0a9e 0x20e42a9805f0399 0x20c2081c02302ea))) (q (q (w 0x34c0ba80b98172 0x8c41c80f7108e 0x8e441940d380be 0x123c1d0844501da) (w 0x28c42d286570922 0x107c26484170ece 0x2e405488410846 0x154c41d8837039a)) (q (w 0x2a442380f70a9e 0x2e602f807f01a6 0x2fec19d84d31065 0x10543998175096e) (w 0x10c428b819281db 0x1246d988430d86 0x20dc420831d0686 0x199420a87331076)))))))) (q (q (q (q (q (q (q (w 0x154c4248835082e 0x34c02f80a9108e 0x12603f854f001a 0x20cc158890703b1) (w 0x37c0ba80150092 0x34c01181ff0172 0x20c2024c07f01ee 0x124042802305b2)) (q (w 0xb5c2474049908e 0x1fe47586df0e32 0x27d2024c0490ff9 0x2e60248c0109f6) (w 0x68a069c2ef0091 0x3de6d484251a6e 0x92c1be82250661 0x2ea082c1f902d2))) (q (q (w 0x140c2ca8a0b17d6 0x53c1b8803107e2 0x172417781748177 0x20e4024805f1076) (w 0x427411a41118046 0x10d42f887dd1536 0x20f441b80491066 0x17941c2411b8a9e)) (q (w 0x4ac30c8b15194a 0x212456088170be2 0x153c41e811b0172 0x8c024805f0222) (w 0x1ccc00680328173 0x20cc08d84150ab6 0x29c4d540338046 0xbe4057806b0346)))) (q (q (q (w 0x38c42483a3002a 0x1dcc24680e102ea 0x112c2e4800d0ece 0x17c41d855b0846) (w 0x8c41c85830092 0x134024406b906e 0x12da026c54f107a 0x2122053c4011dfa)) (q (w 0x73c21780a70146 0x153c41e804d0346 0x12402f803300d6 0xe22019c0b9106e) (w 0x10043b38c6b0796 0x38cc41e804d8846 0xcc20d85530147 0x8c2c18839106a))) (q (q (w 0x116c41d403380be 0x29e41c883f106e 0x2e6011805f0066 0x20fc2a480d302e9) (w 0x2e4276905d1072 0x34e011803300be 0x2ac43ca89bd0b6d 0x10bc11a8de51df2)) (q (w 0x10cc3df87dd0be2 0x17c20e84350802 0x13b482e80490d0a 0x20fc751854f107a) (w 0xcc06980b91072 0x303c75740b98046 0x1d143db82c1137a 0x144c6358817074a))))) (q (q (q (q (w 0x1eb4285850d0a1e 0x10040ba88490ece 0x17243c18423083e 0x20fc024868500be) (w 0x20f401188390896 0xcc05c85531c66 0xa542d483328067 0x17a4203833b1066)) (q (w 0xbbc4188175096e 0x20ec01188390092 0x85a05cc00d1092 0x11f4198883102ea) (w 0xcec1a181eb1066 0x1e446d984b70ac6 0x3442480b90346 0x20d441b883b0ab6))) (q (q (w 0xb40118c1b1d4e 0x21a05cc0490066 0x20f441a862d04a6 0x21e02480b90a9e) (w 0x5442480ed0a91 0x20dc2ad800d040a 0x17c41c8835107e 0x2e60198023010e)) (q (w 0x12402f85c3020d 0x10bc3ad845281a7 0x100438c84050a3a 0x3f9c02440ed883a) (w 0x153c41e84ed20ba 0x46e07688488223 0x13b482e805f0222 0x20e4751854f107a)))) (q (q (q (w 0x34c08d41118046 0x20f441c8ea30222 0x2e4276854f20ba 0x21c019805f0046) (w 0x20fc2e388368173 0x446011883900be 0x100428582d518e5 0x44208dc04900be)) (q (w 0x2122043c0b9010e 0x20f402f87830236 0x1e0c42480d30346 0x154c41e8e3300be) (w 0x1240198557005a 0x20ca019c087106a 0x2934090803d00d6 0x145c28a856f166e))) (q (q (w 0x26ac27781190a16 0x20dc63583a3015e 0x154c4c687191092 0x107407080e3001a) (w 0x293c21d8171083e 0x12402f844b0b92 0x160c011883902c6 0xda01ec0331076)) (q (w 0x107438c848f088a 0x17c0d18eaf02ea 0x12401680231072 0x13541568aa6806f) (w 0x1ae037856f09b6 0x76475390a11065 0x34424802d002a 0x159c65080d70a16)))))) (q (q (q (q (q (w 0x20dc01b879100d6 0x293c21d81710aa6 0xb4019883b02c6 0x293a01bc049007a) (w 0xcc01b803d8a9e 0x21e5278032806f 0x159c661878f07c1 0x1ac1a182530a16)) (q (w 0x68c419828300de 0xbbc0ec89710e7a 0x29c20f8419005a 0x10ec0b88015106a) (w 0x342a981031092 0x58c024805f010e 0xdc019803d0046 0xde2e48e328067))) (q (q (w 0x13a01ec2ff0091 0x38ca027c1070a16 0xf40d1804f1f12 0x5d42ad8037005a) (w 0x12401980851072 0xf641e802300be 0x17c432585b90621 0x155c27680330092)) (q (w 0x156a027c83d007a 0x73201bc023006e 0x20e402f80370aae 0x1ae042802302ea) (w 0x1246c58d0b20b9 0x417475180ec810f 0x8c41c805f015f 0x155c043884900d6)))) (q (q (q (w 0xf4019804f09da 0x172441d403d907a 0x5d42a7883900be 0xcc0428023007a) (w 0x28479685a2809f 0x25c41d406b8ae2 0x1e44557883100d6 0x123c1d082ff0346)) (q (w 0x107439187190922 0x20e402f80590832 0x2140118175001a 0x13c034c0690066) (w 0x444024803d0a9e 0xf42a98033010a 0x12400c8280807b 0x372a00cc03d0066))) (q (q (w 0x20c4072805f0b92 0x8c01980851072 0x642a780690032 0x642a981110092) (w 0x663fe8033010a 0xe2019c96f0151 0x10d42f887dd04f6 0x3c423883d106e)) (q (w 0x28a01ec0330032 0x160c054803d0836 0xf8c27740338066 0x2a6c13d87dc807b) (w 0x12641b85f1086a 0xcc027c019001e 0xbec00c405f907a 0xd9c51c850080d3))))) (q (q (q (q (w 0xcc40d1811913ba 0x8cc4938167191a 0x1ae41980231072 0xe142d181a505bd) (w 0xe8414a829f00d6 0x10643918617080e 0x8c41c8e330896 0x12f2035c0190612)) (q (w 0x15d43c487450096 0x21e20f87ad146e 0x21c04bc56b1065 0x1ccc41c85830baa) (w 0x1ca043c023082a 0x51464781a30116 0x33d432b8af50602 0x107c3d688391066))) (q (q (w 0x38cc01184190e46 0x27d2039c0190612 0x28601188390b56 0xcec70d8a451091) (w 0x68c0fc84c10b22 0x1cc30988430142 0x1ac07480871082 0x12b418480691062)) (q (w 0x38cc02684a5094e 0x1f1402f841b0aae 0x20d441e8839082a 0x160c00c800f0046) (w 0x14c454b40338066 0x6401181c10426 0x1b5419d801e809b 0x6c429a87050d6a)))) (q (q (q (w 0x39c07486571402 0xa7c67c841703a6 0x13441889d700fe 0x20f42c384af1066) (w 0x3c1198847106a 0x2cf486085830032 0x1c9c20a87bb083a 0x20e420c8723083e)) (q (w 0x7e011855b0066 0x3c00f80491079 0xabc127401f8032 0x640e089b31fa6) (w 0x169458140498116 0x20c44eb8a3719f2 0x8c41c88470092 0x20f42ab883b167a))) (q (q (w 0x3c41a85871066 0xf463640498032 0xf2c009403d8abe 0x1d342ba803d18d6) (w 0x12c36a86db0f12 0x47c090840701d2 0x20c429f8a37053e 0x161c419804900d2)) (q (w 0x20ec2258835107a 0x7c20d85570116 0x1d9c3b987ad0e46 0x108c20f84190f76) (w 0x160c00c800f082a 0x8c0198839167a 0x7e7188d0e8027 0xd22019c6351165))))))) (q (q (q (q (q (q (w 0x289a01ecd791d1e 0x472024c9d3084a 0x1cc46db404b824a 0x9ec30a862f00ce) (w 0x3c04585570046 0x3e2c00c404d8032 0x62035cdd900bf 0x94c01c40739dd6)) (q (w 0x211c257807f9e62 0x8c41c8835107a 0x4c1f48dd900e6 0x3494043c019001e) (w 0x2e64b68f888147 0xf2069c2f70031 0x188c421403d83fa 0x2a44b68835108e))) (q (q (w 0x195c2da40d7810e 0x17c418829f0b02 0x21c01e80a90896 0x3c00983e90146) (w 0xa6c42440e18032 0x20d442180e39c36 0x13641f785eb0c0e 0x21c2ab883301c2)) (q (w 0x6400983e90146 0x28c2ab883b01ae 0xac0a540d7907a 0xa4c0de8bff0dc2) (w 0x67c6528aa506c6 0x3dc1918349084a 0x17c06b82071b52 0x28c2ab8087007a)))) (q (q (q (w 0x4c1f48019001e 0x68c0178d808057 0x211c19780df1082 0x1d9c0698839074e) (w 0x20fc82e80230846 0x4c01580b709da 0x12bc01c402f80d2 0x9bc01188391196)) (q (w 0x4c0178019001e 0x21ec01a85b0810f 0x69404388330162 0x337c42485f51bb6) (w 0x10543e288391aea 0x9bc011841d0f7e 0xbe00c800f005e 0xba043c013107d))) (q (q (w 0xbe41e801905f6 0x8c051c96d1071 0x34e17680188163 0xb4c4588f9311a5) (w 0x69442486310b4a 0x20e46ba8cdf1bb6 0x64007826f0aae 0x17c17d802b0046)) (q (w 0x20f40438019005e 0x3c165805e805f 0x211a017c02f0032 0x20e400c84af1dd6) (w 0x142c4f140878046 0x194043840105e2 0x108c3b3883900c2 0x18605b80230026))))) (q (q (q (q (w 0x3c030902f0c99 0x1332030c0b70032 0x9d41a240d78c9e 0x18410880d701c3) (w 0xbc00c800f016e 0xf12030c02b0026 0x129405885c500a2 0x4c0468cb300ca)) (q (w 0x1840018019001e 0x3e8466340b1805e 0x23465980650162 0x20e400c800f0006) (w 0x4c2118767005e 0xe03085570046 0x6442b98a1d1061 0x1054399802b1066))) (q (q (w 0x122c41f841f0f5a 0xdc2118767198e 0x94c03085571072 0x8c04380e1099a) (w 0xc1088013005e 0xe00c800f0056 0x6741378e4b0191 0x4c00c800f0006)) (q (w 0x11a2001c83d005e 0xc2401bc1a30c9e 0x6400784af108e 0x186011855b1072) (w 0x196423807f1069 0x1840328dbd006d 0x156c0018019001e 0x9bc2ff40378046)))) (q (q (q (w 0x64007803700c3 0xde0098003005e 0x38cc42380a11dd1 0x8c41c8019095e) (w 0x386c3d389e680cb 0x194200850b106a 0x3c03080370aae 0x4c001802f0032)) (q (w 0x17c4001c83d0056 0x6417d80a2805f 0x195c23740378046 0x234c60e844b0ae6) (w 0x1962858f87116e 0x19203fc1771085 0xdc200807f05f6 0x6441c883f00be))) (q (q (w 0xac001802f0aae 0xde41e80230026 0x20c44de8a371065 0x20fc01188391c66) (w 0x4c20f87ad005e 0x19641e80370056 0x195c53c82210345 0x211c22580a108de)) (q (w 0x12bc7198835137a 0x1ccc00c800f094a 0x20e441f8065082a 0x4c017802b0046) (w 0xa6421e838a80cb 0x20c4421820b0a1a 0x1942008e33106a 0x1054399802f0aae)))))) (q (q (q (q (q (w 0x4c001841f0f5a 0x8c01b88390056 0x1ac6994003907a 0xfa400c800f106e) (w 0x376401e402b8026 0x64007802b00be 0x42b2015c01307d2 0x72431d402f84f6)) (q (w 0x64007802f1086 0xe9c23581a5167a 0x4c41f80231072 0x169400580031082) (w 0x20dc2b983a70b12 0x64007883f167a 0x210401188390026 0x842017c02b0006))) (q (q (w 0x19c80f852b000e 0x7c442180078032 0x9fc17d884702ee 0x155c41f90c1167a) (w 0x10743df802b005e 0x58c0098019001e 0x20f401180031072 0x12bc30080f48057)) (q (w 0x9ec03988470c5e 0xfa400c800f1bb2 0x4c0118839167a 0xbe41b8d330006) (w 0x22c57d80730099 0x211a01bc019001e 0x16d400c403d82ee 0x331c1f78fa080bf)))) (q (q (q (w 0x17a032c4a509b2 0x3da02fccf50cae 0x19402f883302ce 0x2bec01b8843007a) (w 0xbc2ab808b1076 0x64007883f167a 0xac418883907d2 0x1eb421187670006)) (q (w 0xbe0118013083e 0x16242d28e051a65 0x20e400c800f074e 0x2cf4011841d0f7e) (w 0x2104009883f0ae6 0x20ca01bc003005e 0x155c41d8a370016 0x2cf42b98037106e))) (q (q (w 0x20e400c800f107e 0xbc420802b1062 0x4c20f87ad0006 0x11ba001c83d0046) (w 0x15c40068019052e 0x154c00a81c11ab6 0x153c05489a30046 0x96c291400b8006)) (q (w 0x20bc20c88350fba 0x327c29040138016 0x112c23785750dfe 0xae41a883b1402) (w 0x64009874f1f15 0x2e005882f0c4a 0x313c48382951731 0x20ac58486050346))))) (q (q (q (q (w 0x2d442480df01a6 0xfa42a9800d1072 0x107c3d684230ece 0xc2a780230016) (w 0x640528f8a8027 0x3782017c5530a9e 0xcec4198a59178e 0x3ddc7a780df0592)) (q (w 0x20e405a88491086 0x4c017882f106a 0x105421187330ece 0x34011800b07d2) (w 0xc00a854f0aa6 0x12947a288168017 0x112c22383ad0a36 0x21040088a01108e))) (q (q (w 0x2abc41c883b1092 0x2bbc2d284150f76 0x640118bdd0c32 0xc2a78553001a) (w 0xd2009c00b070a 0x112c2b9863d05f6 0x8c4478891112e 0x153c2a9800d0032)) (q (w 0x2104225810e805f 0x20e44de883b1092 0x107c3d6802f006b 0x340118013107e) (w 0x4e00580030a9e 0x46416480ab1065 0x21244218f4f1a02 0x1c4441a88390ada)))) (q (q (q (w 0x108c20c87330ee6 0x6940e0882f082a 0x340118d5b1d22 0xe1400a854f0aa6) (w 0x4e00180130016 0x2abc0098035107d 0x153c00680230016 0x17a404b400b8006)) (q (w 0x3442484150e66 0x94c54d802a8027 0x20bc1c3838b069a 0x175441a88490026) (w 0x153c20a8733001a 0x160c01188390006 0x169450083b08027 0x2f7430c8aef108e))) (q (q (w 0x154c0068013070a 0xc01184150f76 0x60454888168027 0x211c02880110ade) (w 0x39c07484a5008e 0x2d405388371092 0x20d44188ea31076 0x154c00680190026)) (q (w 0x1dcc3b384150e66 0x20e4001854f0846 0x20d2005c0230016 0x189441740138ad6) (w 0x1ccc2f488330026 0x344248835082a 0x2fca009c00b0006 0x15bc08684df1906))))))))) (q (q (q (q (q (q (q (w 0x205c3ee8181104e 0x146c08c883f086e 0x13ac2b680350a16 0x210c2258013070a) (w 0x2c557883b1092 0x8c41c84230ee6 0x153c2a9800d0032 0x113c2b7400b8006)) (q (w 0x4ec315401389be 0x1ec12d823e8057 0x356c0d281c1105e 0xbe2a98023002a) (w 0x3f431881cf0515 0x12cc2d285b30492 0x33d454083b11066 0x5e404c802f1062))) (q (q (w 0x1be43c9802b102e 0x15c42ba87890dfe 0x4c4238a0105c6 0x157400c81010b06) (w 0x10543e287bb02c6 0x107c3d684230ee6 0x2c41c84190e22 0x153c41d88350046)) (q (w 0x344248553106e 0x4e30f85d50006 0x17d40288c9d108d 0x15bc085850b0022) (w 0x4c1f480a7094a 0x58c2a9854f0046 0xc00688490016 0xffc008856e8027)))) (q (q (q (w 0xae006801909be 0x15d43c487a11501 0x211c50082e30626 0x20e40b185830056) (w 0x153c41d80230016 0x210c2ea800d1092 0x592017c0030026 0x29c252856f0a16)) (q (w 0x34009802f07d2 0x108c3b981630aa6 0xc2a7883b0896 0x4e011800b1072) (w 0x211c50085a50759 0x15bc01584a517e6 0x13ac01a850b107e 0x20dc2258013070a))) (q (q (w 0x20e420a87bb1076 0x34011800b02c6 0xe001854f0aa6 0x182c6cc817f0345) (w 0x38b2005c0190606 0xae00c80138606 0x4e00c818d0025 0x112c7f4851309cd)) (q (w 0x38cc41e8833102e 0x3ccc0118839016e 0xbe00c800f0006 0x21242578e930f79) (w 0xc1c86f88471402 0x3ccc40b864d0312 0xc41c802f107a 0xd600c800f0046))))) (q (q (q (q (w 0xc41e802901b1 0x1e32014c019001e 0xde52d81a3045a 0x20f400580d904ee) (w 0x58c181802f0aae 0x640078003006a 0x20ec19c80b8805f 0x640078839107a)) (q (w 0xc017803f062e 0x211a014c0290046 0xce41fd8e9300ba 0x212441e8f33102e) (w 0xc5c01f80290aae 0x64011800f005e 0xc1c50040298006 0xa400680030032))) (q (q (w 0x8c0408838805f 0x214418854f1076 0xd601780290006 0x160414a80f912f5) (w 0xbc01a883305fa 0x153c0c6883b0896 0x8c00188390052 0xc0400c40038032)) (q (w 0xd742ee82588053 0xbe001828706ea 0xd609e84271351 0xc016802914a5) (w 0x2e1c26c813e807b 0xc00c8107208a 0x3246e88cde808f 0x14600c800f04de)))) (q (q (q (w 0x402c270857d0225 0x3bec7b5405d8006 0x3c7e980d30346 0x9fc001814d02c6) (w 0x17e00c8023167a 0x64007804d000d 0x1361a18632800f 0x20ec41a80890159)) (q (w 0x20e442384af1066 0x132032c83d0046 0x20d4026c8491c36 0x11449e81a280cf) (w 0xbc77d84c3049a 0x195c7538c1b00ce 0x210c0bb8417107e 0x2cf402f827f000e))) (q (q (w 0x12bc0328163029a 0x20e400c800f108e 0x20f400181a90046 0xbe01480079066) (w 0x5bc40b80470099 0x3a9c421802f0346 0x20cc41e8835007a 0xbe0018007005a)) (q (w 0x5bc40b805d01c5 0x68c03480511086 0x20f441a802f0052 0xc003802d1066) (w 0x407c57d8150807b 0x9fc01780290346 0xf40b1814d167a 0x8c41e8007005a)))))) (q (q (q (q (q (w 0x1e0018019001e 0xc0c13b827f1a05 0x3c01181630016 0x12bc2e0400b8032) (w 0x20ec7998847102e 0x20e400c800f107a 0xc1c003800b0046 0x1ad2003c019000e)) (q (w 0xc262835d0af6 0x14c0758e38805f 0x704069801b0812 0x6e00180190046) (w 0xd8c1ae854b1d31 0x93201ec0030046 0x7e4137836705d6 0x11601a803d0346))) (q (q (w 0x13641c896d0801 0x5340118051939e 0x1c00181a9008a 0x142022c019001e) (w 0x1c011819f007a 0xc32028c019001e 0xc00381a90036 0x2ca00dc019001e)) (q (w 0x64007802304fe 0x8c490804c80a7 0x14c001814d008a 0x14400c800f036e) (w 0x14400d8003029a 0x22da00dc003029a 0x1dac47584f3075a 0x28c1c9877d0efe)))) (q (q (q (w 0x9c42578b42808b 0xfb47c88657008a 0x2cf421483df07fa 0x168413d86270b4a) (w 0xeec0478dbf0386 0x3cc5e284cf0232 0xf41b0883506e2 0x20e409182ab0096)) (q (w 0xd400d8023000e 0x6400780030352 0x68c1b28a56807b 0xc0d48035007a) (w 0x6c00c800f000e 0x174c5758428806b 0xeec04781c30b42 0x67c1b08bc5099e))) (q (q (w 0x133a01ec00304ca 0x7e41b28045982a 0x12e01e80030346 0x1761dd80711d0d) (w 0x211c036803310fd 0x14c59e805d0b3a 0xd401e804b036e 0x8c0d488390036)) (q (w 0x1c00c800f0006 0xce00c83010037 0xc016900b0085 0x46419d8584806b) (w 0x1a5c1c78d530662 0xf60fc8003029a 0xe4c3c2873d02a5 0x4142c9803d094a))))) (q (q (q (q (w 0x7e460a8835029a 0xc0d4802d0346 0xbec0198035139e 0x1c00d8019001e) (w 0x421408b8594806b 0xc00c802301fe 0xc2658114807b 0xf434980ce8087)) (q (w 0x7e402181970082 0x3c001802d0346 0x3f2201ec0070032 0xd4631803d04fe) (w 0xcc0d181f9182a 0x3c17d80230352 0x6c0168019000e 0x1140d440338006))) (q (q (w 0x64007836503f2 0x1c01980290346 0x6e001801b005a 0x31c0988f8b03f5) (w 0x15f41a08c8d1f22 0x640d081230556 0x1242be40338006 0xc01180c308fa)) (q (w 0x3ad4098403583f2 0x7ec2668095044a 0xcc0d181f9006a 0x30c084857c807b) (w 0x3e42020c0030046 0x261c1bf80c70d56 0xbac00480dd06fa 0x81c69b808f084a)))) (q (q (q (w 0x67401980030afa 0xce01e804103f6 0x6a400481df1d0d 0x10e00c800f0006) (w 0x2f402182d508d9 0xf402081fb0066 0xc0d4814d106a 0x6c0038019001e)) (q (w 0xaac1b08c528067 0x51201ec0030246 0x3ad4136870b019a 0x6a401a84cd00c2) (w 0xf40d181f906ca 0x64007801b0066 0x37201ac003000e 0x15f469b808f129a))) (q (q (w 0x320432b81988087 0x1f4459404584a6 0x28a4193804500b6 0x23c031825304ea) (w 0x125406680091d0e 0xb40e7803d0046 0x1040fd804301b6 0x6c01981a9006a)) (q (w 0x640078003000e 0xad42ce809a808b 0x7ec0218045000a 0x6a401a802d0082) (w 0x6c019803d0006 0x20f400c800f000e 0x7841ad8050800b 0x1400580070006))))))) (q (q (q (q (q (q (w 0x68c016804c8037 0x640078bad0036 0xfc4e7800b0006 0x1e0118007000a) (w 0x20f2005cf330031 0x3c002800b000e 0x9ec6e040058032 0xfdc1dc8009057a)) (q (w 0x3c0018371026a 0x15a003c0050032 0x6e0f9800b8006 0x37743188593005e) (w 0x1c00781a104f6 0xce00280190c9a 0x6a01ac33b0015 0x1c019803504b2))) (q (q (w 0xa4002864d0006 0x3c3078f648053 0x211a019c1a30032 0x534005834b0c6a) (w 0x8c41c8003106a 0x14326801b0066 0x9b454d400b8052 0x2c2f88019001e)) (q (w 0x19342ab80290346 0x167c6ee400b800a 0x6740db827300c6 0x6400780030046) (w 0x20f200dc0050aae 0x14326801b0016 0x57c5d980748017 0xfdc28284f70122)))) (q (q (q (w 0xdc409a8007098a 0x684002800f0006 0xa1a003c01901aa 0x20ca014c0030a6a) (w 0x212459e803381de 0xa6002800b0052 0x14bc15b85650011 0x5f467f90cf04f6)) (q (w 0x3540d080050052 0xc00c800f0016 0x106439e80f08053 0x1c01485f0806b) (w 0xc0400580050aae 0x1a0a003c83d0032 0x17b428384f9069e 0x1f6c261875d1af2))) (q (q (w 0x8c1b8803103fa 0x68c00c800f0006 0x572014c0050aae 0x640be802116da) (w 0x512010c6b71ba2 0x8a41178021167a 0x14d41bb8e530d6e 0x860028019001e)) (q (w 0x20ca018cbdd0a5d 0x2e5a01fcd650bd2 0xc40048041824e 0x5f40378cff1882) (w 0x21240058557007e 0x64007826f000a 0x2429780408063 0x6cc0378cff219e))))) (q (q (q (q (w 0x9bc0188163167a 0x2c0028019001e 0x155c0d180210be2 0x2c0038029000a) (w 0x40194021907a 0x212400c800f0176 0x68c0058003008e 0x20f40028021000e)) (q (w 0x1c00d801e800f 0x142ab8019001e 0x1ccc3a88016800f 0x13e435b822b03d2) (w 0x2bec2f7807907be 0x34c0d181fd0c12 0xc326814d106a 0x142ab8019001e))) (q (q (w 0x2e00380231072 0x2c29a82870265 0x6417b80050006 0x5e00180c10017) (w 0xc42384af015d 0x20e4002855709da 0x212459e80070046 0x2f2a005c00b107a)) (q (w 0xee415980eb024e 0x9b40fb81b30012 0x2c0be80d30346 0x1400c800f002e) (w 0x2e00c82f70006 0x6200bc64d0009 0x23540e3401b81a2 0x7e0028019001e)))) (q (q (q (w 0x1400b801b04c5 0x155c01f4017907a 0x5c0028b3d1092 0x18bc2f2835e802f) (w 0x9422286570192 0x210c178839704f6 0x105421987670f76 0x211c41b84af0846)) (q (w 0x640078003002e 0x1c01188390aae 0x2e41e80050016 0x7c775401780d2) (w 0x71c039401b8032 0x17c400c800f04f6 0x417404180ed167a 0x13b400180191d46))) (q (q (w 0x212401188390aae 0x1c00580170036 0x105a005c83d000a 0xc17884450c8e) (w 0x5e21187670aae 0x211c00b84af1c8d 0x2c2be80231072 0xbec00bc007000a)) (q (w 0x2bc424401b8032 0x20c17884450a4e 0x20e427680030032 0x6c21187670afa) (w 0x142ab800b0046 0x6e41e8017000e 0xc805802f0985 0x7c000883c803f)))))) (q (q (q (q (q (w 0x15f400b801b00d2 0x600180070016 0x24075812d0afd 0x8c158812f1a96) (w 0x155c00c800f0006 0x12bc0624007800a 0x20d40118839108e 0x155c0274009907a)) (q (w 0x2e41e8009000a 0x3b421a82350fb9 0x64751905d0106 0x142ab84ed0006) (w 0x1c011800b1072 0x1e41e80090002 0x64007826b0001 0xdc1ca4001800e))) (q (q (w 0x193413b83030312 0x142ab8019001e 0xd2000c83d0002 0x210a002c001001a) (w 0xc0158ea72176 0x153c41d8019031a 0x344248553106e 0xc1c1c840078002)) (q (w 0x6b42d28f710013 0x20bc003883f1372 0x13c440b82fd1e66 0x20cc41888371092) (w 0x107451887bf1076 0x20e40028085083e 0x153c00180190046 0x160008553001a)))) (q (q (q (w 0x6400a82f703b1 0x68a005c0030002 0x3e03080cb04ea 0x641818bad1285) (w 0x4e0098000802b 0x3702007c03d001d 0x7ac2678e3d0ae2 0x3cc40a9833b04a6)) (q (w 0x20d441b8847096e 0x1cf465b8a31040a 0x153c41d80050832 0x40018ea70aa6) (w 0x3ec1e48010802f 0x8140c084df0ade 0x32dc518898d0032 0x20dc0018ea7063a))) (q (q (w 0x3442480050aa6 0x8c41c854f1076 0x3554317401b8002 0x94c64f86250dfe) (w 0x5c7988df7105e 0x3a9c0b9801b108e 0x20d441b858300b2 0x106439e8cb71462)) (q (w 0xc2a7800d1092 0x1f7200bc0010aa6 0x133c69d809f1b86 0x15ac19d82531082) (w 0x20dc42384b71e62 0x20ec20c873d106a 0x8c41c8ea30a9e 0x4102803d0aa6))))) (q (q (q (q (w 0x6e00b80050006 0x1cb408c8f670fb1 0x19140d1870b0a16 0xb42b789dd09ae) (w 0x60401e801b09be 0x32dc4c68019040a 0x154c001883b000a 0x6e00b80010a9e)) (q (w 0x340018c250135 0x30942b0401f8002 0x137c016856f13ba 0x28242b88123003e) (w 0x20fc00d882f035a 0x20c439187bf002e 0x6040058419083a 0xc0028019040a))) (q (q (w 0x20dc2a780231072 0x37e200bc0010aa6 0xc0c2b78b6709be 0x1644028571004e) (w 0x4c00a88371076 0x1400c818d05fa 0x5c042841f1462 0x154c001854f001a)) (q (w 0x6b4004401b8002 0x4c3df801b107e 0x20c417e882f083a 0x1400b8085002a) (w 0x42a980190046 0x1d643018a4a800b 0x2600c800109ba 0xc29c86830af5)))) (q (q (w 0x33a00bc001001a 0x48c00b856f0396 0x4006854f0006 0x24a00bc00502c6) (w 0x400684190e7a 0x15bc25288470072 0x1640068bdd0022 0x58c00080030a9e)) (q (w 0x7bc2b1401b800a 0x20146d98bcd1636 0x164753801b1086 0x211c41b883b0b06) (w 0x106439e8cb71462 0xd0c2a785530006 0x20d400688491066 0x1b8002))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,224),(1,115),(2,32),(3,13356483146994590113839),(4,1117025214511497433),(5,12550856861),(6,2072801),(7,72846267156475246135337117),(8,15101305032),(9,16174817460),(10,12953542831),(11,136354609979549),(12,152),(13,136354945564858),(14,62480652945560966867165760774480781391),(17,215),(19,9298199468923451842674),(22,136903828775026),(29,463918595677175822),(42,108207347285591268805853271),(44,1058472921126355058),(59,108208011521560239305146455),(66,1581239),(95,9039963065737721258098),(125,60154585139554270059073790462032248904),(133,584378731273543600310540943520),(148,1103450635766685788),(185,128657490829387),(258,123707944304754),(321,1441290432110084144),(398,4612167953621134778447),(456,108208011521560239842902054),(488,108208048433061136637419590),(491,13208954254043841880134),(496,1711436585662906428),(522,413),(524,432),(526,420),(527,416),(529,428),(556,9003029041347177382002),(612,8121024600),(632,563012631691485213),(701,134155587002482),(743,761196308224680078),(781,623996742093032377854448730280),(865,563009333223759931),(893,3350817),(895,3187043),(901,842272097640358027),(918,995415378242396298),(926,3547457),(932,224306009833544),(947,3514711),(991,3449191),(1026,109417084915129649931706447),(1208,3416445),(1222,3416411),(1284,108202661326189092844003375),(1304,3416427),(1367,1843278),(1447,9298280541963685781725),(1459,8560329705972183711912),(1515,76171182131347189529133243),(1518,1135039612953878729),(1526,1121528812594921645),(1627,3408064),(1668,136905372827849),(1753,131957099831405),(1788,1117024664621359272),(1873,126457662332999),(1875,15503081578),(1945,106114617417881),(2063,8892109854235006476430),(2141,896306371543924372040243961903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2088325 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1b0c2fa83d70215 0x58c004856f0a16 0x10743df88351092 0x20fc419854f001a) (w 0x1441c801b1d46 0x2600085530046 0x94c2e7901f0c35 0x1e404e82830fba)) (q (w 0x6400481730076 0x814002883902c6 0x8c20c873d106e 0x153c00685530006) (w 0x26000801b107e 0x12a425986fb0e91 0x10b421b801d02f2 0x2442180770ae2))) (q (q (w 0x64080801b107e 0x4e400288390aba 0x1d9c4238837040a 0x1efc20a87bb0846) (w 0x154c0018023083a 0x129426440098002 0x44314856f0b4a 0x20142ed8bdd0bea)) (q (w 0x58c02c8ea702e6 0x3441d8003000a 0x42a988370a9e 0x2824007882e8037) (w 0x15c400d883f00ee 0x2400580171062 0x32dc20e8a310f7e 0x8140118839108e)))) (q (q (q (w 0x42a988370006 0x2d3c6d986c28013 0x2124001854f00b2 0x15bc2858835001a) (w 0x400c800909be 0x1162005c00502c6 0x1efc1f0865707a2 0x3a8c65b841d12e2)) (q (w 0x20e41a1800b107e 0x21242a785530046 0x14e42858835001a 0x6400484df0ade) (w 0xc102800502c6 0xc7407d400b8002 0x20dc41d88391d4e 0x15bc00883c91092))) (q (q (w 0x58c00c800909be 0x32dc518898d000a 0x34011800b1066 0x42a980030a9e) (w 0x2fb41148d08801f 0x153c01683010346 0x4400182050a72 0x6400484df0ade)) (q (w 0x46000800502c6 0x68c5eb80bf07a1 0xb4385872d0a7a 0x2426f856f0602) (w 0x10743df81630032 0xc102800b1066 0x3a8c41f854f001a 0x8c0028839001e))))) (q (q (q (w 0x2e00880010aa6 0x15f442081290af5 0x3c00888430016 0x2426f856f0a16) (w 0x3400180191092 0x2600281630002 0x1c85d857900a9 0x4c41786ff1086)) (q (w 0x5ec17e8f330dee 0x211c41984f1102e 0x1efc41d88371092 0x40420f841d1462) (w 0x153c2ae80030032 0xe040008553001a 0x8c00288390012 0x2d9c6fc856e800f))) (q (q (w 0x20142b880270606 0x2abc00a800300b2 0x6400382fd0026 0x107c518883b02c6) (w 0x214000854f001a 0xe42001c0050012 0x1efc001883f035a 0xbf44178013083a)) (q (w 0x154c00c8007002a 0x2404288310002 0x6400483070046 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h92 h95 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2088325 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3924,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1058,Z1905,Z2781⟩,⟨⟨(R Z322 u15 15),Z4070,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1224,(R u98 Z2161 98),(R Z3016 u114 114)⟩,⟨Z565,(R u92 Z1436 92),Z2311,Z3495⟩,⟨Z816,Z1606,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),(R (R Z1984 u47 47) u55 55),(R u40 Z2875 40)⟩,⟨⟨(R u40 Z372 40),Z4114,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1251,(R u111 Z2214 111),(R Z3198 u61 61)⟩,⟨Z638,(R (R Z1470 u31 31) u61 61),Z2345,Z3578⟩,⟨(R u82 Z910 82),Z1746,(R (R Z2645 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3976 u15 15) u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R u40 Z2031 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),Z2241,(R u63 Z3267 63)⟩,⟨Z695,Z1503,Z2374,Z3632⟩,⟨Z961,(R Z1794 u97 97),Z2682,Z3866⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1197,Z2109,Z2972⟩,⟨⟨Z516,Z4167,Z516,Z516⟩,(R (R Z1367 u31 31) u59 59),Z2269,Z3335⟩,⟨Z723,Z1532,(R u40 Z2450 40),Z3718⟩,⟨(R u82 Z1008 82),Z1854,(R (R Z2726 u55 55) u61 61),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3930,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1065,(R u40 (R u34 Z1918 34) 40),Z2788⟩,⟨⟨Z333,Z4076,Z333,Z333⟩,Z1228,Z2174,(R (R Z3093 u28 28) u59 59)⟩,⟨(R u92 Z603 92),(R u92 Z1440 92),(R Z2327 u125 125),Z3524⟩,⟨Z820,(R Z1630 u31 31),(R (R Z2615 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨Z139,Z3958,Z139,Z139⟩,(R u82 Z1115 82),(R (R Z2007 u104 104) u119 119),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z403 u104 104),Z4122,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1267,Z2226,Z3220⟩,⟨Z652,Z1479,Z2357,Z3593⟩,⟨Z926,Z1764,Z2654,Z3830⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3980 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),Z2070,Z2948⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2253,(R u63 Z3271 63)⟩,⟨Z705,Z1510,Z2378,Z3641⟩,⟨(R Z965 u81 81),Z1799,Z2692,Z3875⟩⟩,⟨⟨⟨Z275,Z4053,Z275,Z275⟩,Z1205,Z2117,(R Z2990 u50 50)⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),Z2274,Z3384⟩,⟨Z790,Z1536,(R u111 Z2465 111),Z3724⟩,⟨(R u82 Z1012 82),Z1872,Z2745,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3936,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1074 u81 81),(R u98 Z1938 98),Z2795⟩,⟨⟨(R Z348 u79 79),Z4104,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1233,(R (R Z2195 u47 47) u59 59),(R u92 Z3112 92)⟩,⟨(R u92 Z608 92),(R u92 Z1444 92),Z2332,Z3543⟩,⟨(R Z824 u79 79),Z1646,Z2623,Z3791⟩⟩,⟨⟨⟨Z175,(R (R Z3964 u15 15) u79 79),Z175,Z175⟩,Z1126,(R u40 Z2017 40),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,Z2230,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z666 u79 79),(R (R Z1495 u95 95) u125 125),Z2363,Z3613⟩,⟨(R Z940 u17 17),Z1779,Z2665,Z3840⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4032,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2088 u33 33),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R u92 (R u82 Z1329 82) 92),Z2258,Z3317⟩,⟨Z715,Z1515,(R u127 (R u111 Z2414 111) 127),Z3680⟩,⟨(R u18 Z971 18),(R u98 Z1827 98),(R Z2697 u114 114),Z3883⟩⟩,⟨⟨⟨Z288,Z4059,Z288,Z288⟩,Z1213,(R u34 Z2134 34),Z2995⟩,⟨Z547,(R u92 Z1425 92),(R (R Z2299 u47 47) u61 61),Z3451⟩,⟨Z794,Z1541,Z2488,Z3738⟩,⟨Z1038,Z1886,(R Z2751 u125 125),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),(R Z1955 u104 104),(R Z2802 u114 114)⟩,⟨⟨Z353,Z4110,Z353,Z353⟩,Z1239,(R u111 Z2201 111),Z3177⟩,⟨Z618,Z1453,Z2338,Z3572⟩,⟨(R Z828 u79 79),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨Z185,(R (R Z3970 u15 15) u79 79),Z185,Z185⟩,Z1141,(R u40 Z2025 40),Z2922⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1283 u81 81),Z2235,(R Z3229 u128 128)⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),Z2368,Z3617⟩,⟨Z951,Z1789,Z2678,Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4040,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1189,Z2096,Z2966⟩,⟨⟨(R Z506 u66 66),Z4163,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1355,Z2265,Z3325⟩,⟨Z719,Z1527,(R u127 (R u111 Z2425 111) 127),Z3691⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1840 98),Z2710,Z3895⟩⟩,⟨⟨⟨Z300,Z4064,Z300,Z300⟩,Z1217,(R u98 Z2152 98),Z3003⟩,⟨(R Z559 u79 79),(R u92 Z1429 92),(R u111 Z2304 111),Z3473⟩,⟨(R Z799 u15 15),Z1547,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3745⟩,⟨Z1051,(R Z1900 u97 97),Z2761,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3925,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1059,(R u40 (R u34 Z1906 34) 40),Z2782⟩,⟨⟨Z329,Z4073,Z329,Z329⟩,Z1225,(R u98 Z2163 98),(R Z3017 u114 114)⟩,⟨Z572,(R u92 Z1437 92),(R u111 Z2313 111),Z3496⟩,⟨Z817,Z1620,Z2594,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z1997,(R u40 Z2878 40)⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,(R Z1260 u17 17),(R Z2220 u123 123),(R Z3199 u61 61)⟩,⟨(R Z639 u15 15),(R (R Z1471 u31 31) u61 61),Z2351,Z3579⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1751,(R (R Z2646 u119 119) u123 123),Z3826⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3977 u15 15) u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1156,(R u40 Z2033 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1306 18),Z2242,(R u63 Z3268 63)⟩,⟨Z700,Z1504,Z2375,Z3635⟩,⟨Z962,(R Z1795 u97 97),Z2683,Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1199,(R Z2112 u97 97),Z2977⟩,⟨Z521,(R u92 Z1369 92),Z2271,Z3337⟩,⟨Z777,Z1533,(R u40 Z2453 40),Z3719⟩,⟨(R u82 Z1009 82),Z1860,Z2732,Z3902⟩⟩⟩,⟨⟨⟨⟨Z88,Z3931,Z88,Z88⟩,Z1069,(R u34 Z1922 34),Z2789⟩,⟨⟨Z336,Z4077,Z336,Z336⟩,Z1229,Z2185,(R (R Z3094 u28 28) u59 59)⟩,⟨(R u92 Z605 92),(R u92 Z1441 92),Z2329,Z3536⟩,⟨Z821,(R (R Z1631 u28 28) u31 31),(R (R Z2616 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,(R u82 Z1119 82),(R u40 Z2013 40),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4123,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1268,Z2227,Z3221⟩,⟨Z654,Z1481,Z2358,Z3594⟩,⟨Z934,Z1765,Z2655,Z3832⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4019,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1177 u95 95) u119 119),Z2076,Z2958⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R u82 Z1323 82),Z2254,(R u63 Z3272 63)⟩,⟨Z706,Z1512,Z2379,Z3642⟩,⟨(R Z966 u81 81),(R u40 (R u34 Z1800 34) 40),Z2693,Z3880⟩⟩,⟨⟨⟨Z276,Z4054,Z276,Z276⟩,Z1210,(R u34 Z2119 34),(R Z2991 u50 50)⟩,⟨Z541,(R u92 Z1421 92),Z2275,Z3385⟩,⟨Z791,Z1538,(R u111 Z2468 111),Z3733⟩,⟨Z1023,(R Z1875 u33 33),(R (R Z2747 u119 119) u125 125),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1075 u81 81),(R u98 Z1948 98),Z2799⟩,⟨⟨(R Z350 u79 79),Z4105,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1234,(R (R Z2196 u47 47) u59 59),(R u92 Z3113 92)⟩,⟨(R u92 Z610 92),(R u92 Z1445 92),Z2333,Z3546⟩,⟨(R Z825 u79 79),(R u92 Z1649 92),Z2624,Z3793⟩⟩,⟨⟨⟨Z176,(R (R Z3965 u15 15) u79 79),Z176,Z176⟩,Z1129,(R u40 Z2019 40),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4129,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1277,Z2231,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z667 u79 79),(R (R Z1496 u95 95) u125 125),Z2364,Z3614⟩,⟨Z948,Z1780,(R Z2670 u50 50),Z3841⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4034,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,(R Z2089 u33 33),(R Z2962 u123 123)⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,(R u82 Z1331 82),Z2259,Z3318⟩,⟨Z716,Z1516,(R u127 (R u111 Z2416 111) 127),Z3683⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),(R Z2699 u114 114),Z3884⟩⟩,⟨⟨⟨Z293,Z4060,Z293,Z293⟩,Z1214,(R u98 Z2145 98),Z2997⟩,⟨Z548,(R u92 Z1426 92),(R (R Z2300 u47 47) u61 61),Z3452⟩,⟨Z795,Z1542,Z2499,Z3739⟩,⟨Z1039,Z1888,(R (R Z2752 u119 119) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),Z1958,(R Z2804 u114 114)⟩,⟨⟨(R u40 Z360 40),Z4111,(R u40 Z360 40),(R u40 Z360 40)⟩,Z1242,(R u111 Z2203 111),Z3194⟩,⟨Z625,Z1455,Z2339,Z3574⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨Z186,(R (R Z3971 u15 15) u79 79),Z186,Z186⟩,(R (R Z1151 u31 31) u55 55),(R u40 Z2026 40),Z2932⟩,⟨⟨(R u65 Z440 65),Z4135,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1285 u81 81),Z2236,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z674,Z1500,Z2369,Z3618⟩,⟨Z952,Z1791,Z2679,Z3858⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4041,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1190,Z2100,Z2968⟩,⟨⟨(R Z509 u66 66),Z4164,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2266,Z3327⟩,⟨Z720,Z1528,(R u111 (R Z2430 u79 79) 111),Z3697⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨Z310,Z4067,Z310,Z310⟩,Z1218,(R u98 Z2154 98),Z3004⟩,⟨(R Z561 u79 79),(R u92 Z1430 92),(R u111 Z2306 111),Z3475⟩,⟨(R Z800 u15 15),Z1548,Z2525,Z3756⟩,⟨Z1052,(R Z1901 u97 97),Z2767,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,(R u40 (R u34 Z1916 34) 40),Z2783⟩,⟨⟨Z330,Z4074,Z330,Z330⟩,Z1226,Z2166,Z3071⟩,⟨(R Z590 u28 28),(R u92 Z1438 92),(R u111 Z2315 111),Z3500⟩,⟨Z818,(R (R Z1628 u28 28) u31 31),Z2598,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),(R u111 Z1999 111),(R Z2881 u55 55)⟩,⟨⟨(R Z401 u104 104),Z4119,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1262,Z2223,(R Z3200 u61 61)⟩,⟨Z650,(R (R Z1473 u31 31) u61 61),Z2355,Z3589⟩,⟨Z917,Z1754,Z2647,Z3828⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z3978 u15 15) u79 79),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1161,Z2064,Z2946⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R u82 Z1316 82) 92),Z2243,(R u63 Z3269 63)⟩,⟨Z701,Z1507,Z2376,Z3637⟩,⟨Z963,(R Z1796 u97 97),Z2690,Z3873⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1200,(R Z2114 u97 97),Z2978⟩,⟨Z522,(R u92 Z1370 92),Z2272,Z3339⟩,⟨Z788,Z1534,(R Z2458 u47 47),Z3721⟩,⟨(R u92 (R u82 Z1010 82) 92),Z1866,Z2733,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1070 u81 81),(R u98 Z1936 98),Z2793⟩,⟨⟨Z342,Z4078,Z342,Z342⟩,Z1230,(R (R Z2191 u47 47) u59 59),(R (R Z3096 u28 28) u59 59)⟩,⟨Z606,(R u92 Z1442 92),Z2330,Z3538⟩,⟨Z822,(R u92 Z1643 92),(R (R Z2619 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨Z173,Z3960,Z173,Z173⟩,(R u82 Z1120 82),(R u40 Z2014 40),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨(R Z405 u104 104),Z4124,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1271,Z2228,Z3222⟩,⟨Z663,Z1490,Z2361,Z3595⟩,⟨Z935,(R Z1769 u33 33),Z2656,Z3835⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4024,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u95 95) u119 119),Z2077,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z460,Z4157,Z460,Z460⟩,(R u92 (R u82 Z1325 82) 92),Z2255,(R u63 Z3273 63)⟩,⟨Z707,Z1513,Z2380,Z3644⟩,⟨(R Z967 u81 81),(R u34 Z1801 34),(R Z2695 u114 114),Z3881⟩⟩,⟨⟨⟨Z281,Z4055,Z281,Z281⟩,Z1211,(R u34 Z2128 34),Z2992⟩,⟨Z542,(R u92 Z1423 92),Z2276,Z3437⟩,⟨Z792,Z1539,Z2474,Z3735⟩,⟨Z1025,Z1880,(R (R Z2748 u119 119) u125 125),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u98 Z1949 98),(R Z2800 u114 114)⟩,⟨⟨(R Z351 u79 79),Z4108,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1235,(R u111 Z2197 111),(R u92 Z3117 92)⟩,⟨(R u92 Z611 92),(R u92 Z1446 92),Z2335,Z3547⟩,⟨(R Z826 u79 79),(R (R Z1656 u95 95) u128 128),Z2630,Z3799⟩⟩,⟨⟨⟨Z177,(R (R Z3966 u15 15) u79 79),Z177,Z177⟩,Z1130,(R u40 Z2020 40),Z2912⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,Z2232,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z668 u79 79),(R (R Z1497 u95 95) u125 125),Z2365,Z3615⟩,⟨Z949,Z1781,(R Z2671 u50 50),Z3847⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4035,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1184,Z2093,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R u82 Z1332 82),Z2261,Z3319⟩,⟨Z717,Z1519,(R u127 (R u111 Z2420 111) 127),Z3684⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),Z2700,Z3885⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4061,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1215,(R u98 Z2148 98),Z2998⟩,⟨Z554,(R u92 Z1427 92),(R (R Z2302 u47 47) u61 61),Z3456⟩,⟨Z796,Z1545,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3741⟩,⟨Z1043,Z1894,Z2753,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3946,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),(R u40 Z1959 40),(R Z2805 u114 114)⟩,⟨⟨(R u40 Z362 40),Z4112,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1247,(R u111 Z2207 111),Z3195⟩,⟨Z628,Z1464,Z2341,Z3575⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R Z2643 u119 119),Z3806⟩⟩,⟨⟨⟨Z187,(R (R Z3972 u15 15) u79 79),Z187,Z187⟩,(R (R Z1153 u31 31) u55 55),(R u40 Z2028 40),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1286 u81 81),Z2239,(R u63 Z3265 63)⟩,⟨Z675,Z1501,Z2370,Z3619⟩,⟨Z953,Z1792,Z2680,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1191,Z2102,Z2969⟩,⟨⟨(R Z510 u66 66),Z4165,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2267,Z3328⟩,⟨Z721,Z1529,Z2435,Z3706⟩,⟨(R u82 Z1000 82),(R Z1850 u104 104),(R (R Z2722 u55 55) u61 61),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z316,Z4068,Z316,Z316⟩,Z1222,(R u98 Z2157 98),(R Z3013 u114 114)⟩,⟨(R Z563 u79 79),(R u92 Z1432 92),Z2307,Z3488⟩,⟨Z814,Z1551,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3758⟩,⟨Z1053,(R Z1903 u97 97),Z2768,(R (R Z3919 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3929,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,(R u40 (R u34 Z1917 34) 40),Z2787⟩,⟨⟨Z332,Z4075,Z332,Z332⟩,Z1227,Z2170,(R Z3092 u59 59)⟩,⟨(R u92 Z597 92),(R u92 Z1439 92),(R u111 Z2317 111),Z3517⟩,⟨Z819,(R (R Z1629 u28 28) u31 31),Z2604,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3957,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),(R u111 Z2002 111),Z2898⟩,⟨⟨(R Z402 u104 104),Z4120,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1265,Z2224,(R Z3201 u61 61)⟩,⟨Z651,Z1478,Z2356,Z3591⟩,⟨Z922,Z1763,Z2652,Z3829⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3979 u15 15) u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,Z2065,Z2947⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),Z2252,(R u63 Z3270 63)⟩,⟨Z704,Z1509,Z2377,Z3639⟩,⟨(R Z964 u81 81),(R Z1798 u97 97),Z2691,Z3874⟩⟩,⟨⟨⟨Z249,Z4050,Z249,Z249⟩,Z1202,(R Z2116 u97 97),(R Z2989 u50 50)⟩,⟨Z528,Z1381,Z2273,Z3341⟩,⟨Z789,Z1535,(R u111 Z2462 111),Z3722⟩,⟨(R u92 (R u82 Z1011 82) 92),Z1867,Z2736,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3935,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1072 u81 81),(R u98 Z1937 98),Z2794⟩,⟨⟨Z345,Z4103,Z345,Z345⟩,Z1232,(R (R Z2193 u47 47) u59 59),Z3111⟩,⟨(R u92 Z607 92),(R u92 Z1443 92),Z2331,Z3540⟩,⟨Z823,(R u92 Z1644 92),(R (R Z2620 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z174,(R (R Z3963 u15 15) u79 79),Z174,Z174⟩,(R u82 Z1121 82),(R u40 Z2016 40),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1273,Z2229,Z3223⟩,⟨Z664,(R Z1494 u95 95),Z2362,Z3596⟩,⟨Z937,Z1778,Z2664,Z3837⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u95 95) u119 119),Z2083,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,(R u92 (R u82 Z1328 82) 92),Z2257,(R u63 Z3274 63)⟩,⟨Z713,Z1514,(R u127 (R u111 Z2411 111) 127),Z3661⟩,⟨Z970,(R u40 (R u34 Z1810 34) 40),(R Z2696 u114 114),Z3882⟩⟩,⟨⟨⟨Z287,Z4056,Z287,Z287⟩,Z1212,(R u34 Z2131 34),Z2994⟩,⟨Z546,(R u92 Z1424 92),(R (R Z2297 u47 47) u61 61),Z3445⟩,⟨Z793,Z1540,(R (R Z2487 u104 104) u128 128),Z3737⟩,⟨Z1032,Z1881,(R (R Z2750 u119 119) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z3940 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),(R u98 Z1950 98),(R Z2801 u114 114)⟩,⟨⟨(R Z352 u79 79),Z4109,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1236,Z2200,(R (R Z3118 u123 123) u128 128)⟩,⟨Z613,Z1447,Z2337,Z3560⟩,⟨(R Z827 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2636,Z3800⟩⟩,⟨⟨⟨Z184,(R (R Z3969 u15 15) u79 79),Z184,Z184⟩,Z1135,(R u40 Z2021 40),Z2921⟩,⟨⟨(R u1 Z426 1),Z4131,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1282 u81 81),Z2233,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z670 u79 79),(R Z1498 u125 125),Z2367,Z3616⟩,⟨Z950,Z1782,(R Z2673 u50 50),Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4038,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1187,Z2094,Z2965⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1341,Z2262,Z3321⟩,⟨Z718,Z1520,(R u127 (R u111 Z2422 111) 127),Z3686⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),Z2706,Z3886⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4063,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1216,(R u98 Z2151 98),Z3001⟩,⟨Z558,(R u92 Z1428 92),(R u111 Z2303 111),Z3469⟩,⟨Z797,Z1546,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3742⟩,⟨(R Z1044 u17 17),Z1898,Z2755,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),(R u40 Z1962 40),Z2859⟩,⟨⟨(R u40 Z363 40),Z4113,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1248,(R u111 Z2209 111),Z3196⟩,⟨Z637,(R (R Z1469 u31 31) u61 61),Z2343,Z3577⟩,⟨(R u82 Z907 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2644 u123 123),Z3816⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z3975 u15 15) u79 79),(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R u40 Z2029 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4137,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2240,(R u63 Z3266 63)⟩,⟨Z694,Z1502,Z2371,Z3620⟩,⟨Z960,(R Z1793 u97 97),Z2681,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,Z2106,Z2971⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2268,Z3333⟩,⟨Z722,Z1530,Z2448,Z3716⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1852,(R (R Z2724 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨Z319,Z4069,Z319,Z319⟩,Z1223,(R u98 Z2160 98),(R Z3015 u114 114)⟩,⟨(R Z564 u79 79),(R u92 Z1433 92),Z2309,Z3489⟩,⟨Z815,Z1552,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3760⟩,⟨Z1057,(R Z1904 u97 97),(R Z2776 u50 50),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
