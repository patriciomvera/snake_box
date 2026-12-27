import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2542921 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1753174) (lf 141838208024582) (lf 141838208024582)) (lf 11879702695) (lf 114912858316945) (lf 134706483716307)) (node (node (lf 43433863553039) (lf 136354072559706) (lf 43433863553039) (lf 43433863553039)) (lf 4094107701) (lf 12617996332616565440534) (lf 25636634718)) (node (lf 1269787) (lf 35738222026805) (lf 14564335777) (lf 3309885)) (node (lf 819750800968704134) (lf 15638143177) (lf 130307900334251) (lf 3359091))) (node (node (node (lf 10134610055) (lf 102266795671606) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 63227623530515) (lf 68727597867061)) (node (node (lf 82209907429036952849072136) (lf 138555109113976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101717107957911) (lf 14564384981) (lf 3482023)) (node (lf 981870491076804746) (lf 35738222010417) (lf 57731273482311) (lf 3342667)) (node (lf 15637881001) (lf 129207314800843) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 1812062219) (lf 131953878499386) (lf 1812062219) (lf 1812062219)) (lf 8855234388183685070992) (lf 1089988771796639890) (lf 2039929)) (node (lf 12013707411) (lf 8120639543) (lf 121510733373595) (lf 3227941)) (node (lf 990879889489035404) (lf 1745101) (lf 66528037642343) (lf 3391835)) (node (lf 102815948431499) (lf 14832738507) (lf 1925327) (lf 1179664))) (node (node (node (lf 15944059559947) (lf 128656685744206) (lf 15944059559947) (lf 15944059559947)) (lf 100617462112403) (lf 16443482325) (lf 1121530463204868280)) (node (lf 5838659591) (lf 1116994424628740264) (lf 139103053766869) (lf 3277107)) (node (lf 1368103) (lf 127008023109831) (lf 1117024664621465800) (lf 3342697)) (node (lf 15906218155) (lf 12322848423588720590862) (lf 13577380161131920359472) (lf 102265050841116)))) (node (node (node (node (lf 9799024774) (lf 1966192) (lf 9799024774) (lf 9799024774)) (lf 35737416622125) (lf 14027448465) (lf 134156727894226)) (node (node (lf 113809185431691) (lf 133056342933606) (lf 113809185431691) (lf 113809185431691)) (lf 12416622771) (lf 118211661586583) (lf 8658034801)) (node (lf 50031738724379) (lf 33539064504349) (lf 14765654176) (lf 3440961)) (node (lf 7046766631) (lf 1663051) (lf 1062978719843958954) (lf 3506547))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 12470512453668838203410) (lf 136905641320661)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 136903762043081) (lf 3522823)) (node (lf 1286173) (lf 11806492703664571351088) (lf 1612345848116297798) (lf 3457359)) (node (lf 32438747504683) (lf 981897982156300426) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 5033517067) (lf 113262583201856) (lf 5033517067) (lf 5033517067)) (lf 32439284441139) (lf 5973385299) (lf 13872528070710125199416)) (node (lf 14161207443) (lf 4362543145) (lf 120960977617050) (lf 3162407)) (node (lf 4362346513) (lf 56630151028807) (lf 66527500754985) (lf 3539291)) (node (lf 129205167055019) (lf 15906513101) (lf 1695919) (lf 105562780467216))) (node (node (node (lf 95118293049483) (lf 138552290541646) (lf 95118293049483) (lf 95118293049483)) (lf 133603213631667) (lf 1761367) (lf 14020102025498824900700)) (node (lf 118209782145171) (lf 33539064422427) (lf 14832803997) (lf 3359031)) (node (lf 30239724199943) (lf 1035945575462789254) (lf 1117024664621220008) (lf 3457387)) (node (lf 1062946280693907596) (lf 14027448519) (lf 16175145169) (lf 119857237147676)))) (node (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 62125695688745) (lf 16174948553) (lf 133605831098546)) (node (node (lf 113811198697607) (lf 133056611369066) (lf 113811198697607) (lf 113811198697607)) (lf 1098979476296319124) (lf 118761685827734) (lf 3187075)) (node (lf 102814874558611) (lf 68723839311925) (lf 194620672491619) (lf 3178821)) (node (lf 7046897705) (lf 50033081278475) (lf 62129722712109) (lf 3342709))) (node (node (node (lf 2751602697) (lf 136351656640566) (lf 2751602697) (lf 2751602697)) (lf 106114751766673) (lf 133605361361107) (lf 139104933028053)) (node (lf 1812127763) (lf 1515577) (lf 1794139) (lf 3375385)) (node (lf 85837127663781805736230924) (lf 106115288670369) (lf 15638257891) (lf 3162451)) (node (lf 58827831894059) (lf 5436448843) (lf 1080994218401956012) (lf 3359103))) (node (node (node (lf 13624254603) (lf 128655746220096) (lf 13624254603) (lf 13624254603)) (lf 32439284424723) (lf 7852499029) (lf 136905641238713)) (node (lf 1946329107) (lf 106115288719541) (lf 1810525) (lf 3309867)) (node (lf 12953329809) (lf 56630151012359) (lf 13282196226605859799080) (lf 3342691)) (node (lf 1417261) (lf 15906480269) (lf 62129722695761) (lf 126453501706256))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 1089973376620331187) (lf 48934106488855) (lf 139104664527069)) (node (lf 117659959222418) (lf 1414162721943142426) (lf 139103053717661) (lf 3506487)) (node (lf 10847144907794660253702) (lf 7047028807) (lf 58830516477995) (lf 3342701)) (node (lf 26941189316623) (lf 936862535504150670) (lf 1085497268139327664) (lf 133051376877596)))) (node (node (node (node (lf 79187223900077411688054791) (lf 131953073193006) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62126769446957) (lf 8855378520966094717072) (lf 66528306159669)) (node (node (lf 927837190347636870) (lf 136355548954736) (lf 927837190347636870) (lf 927837190347636870)) (lf 1396146674501828630) (lf 66526426882121) (lf 3326211)) (node (lf 120409073885339) (lf 68723570810909) (lf 15705358563) (lf 3342661)) (node (lf 15637749927) (lf 120410416455883) (lf 68727060930605) (lf 3424633))) (node (node (node (lf 92368641532038) (lf 117660227125306) (lf 92368641532038) (lf 92368641532038)) (lf 132504104607913) (lf 133605092909203) (lf 1135043461982863540)) (node (lf 5570256915) (lf 35737953558569) (lf 12765570287955624935450) (lf 3244315)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 15504007367) (lf 3473751)) (node (lf 10994736874783114616842) (lf 6241787981) (lf 1974503) (lf 3473791))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (lf 11289668611578937106450) (lf 14295916693) (lf 136905574121656)) (node (lf 116560313360530) (lf 136901614297257) (lf 14832853205) (lf 3457327)) (node (lf 1417385) (lf 113812943986823) (lf 136905372803273) (lf 3457383)) (node (lf 7315267629) (lf 52232104534087) (lf 62129454063665) (lf 136349106503696))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 12617996333166656897094) (lf 16980476124)) (node (lf 5973155849) (lf 12550815898) (lf 6376054863) (lf 3440955)) (node (lf 127005875314855) (lf 14564270279) (lf 1630361895557480490) (lf 3441009)) (node (lf 1360113478899384334) (lf 62127843418129) (lf 1666395641519816786) (lf 1490998))))) (node (node (node (node (node (lf 1138823) (lf 1785946) (lf 1138823) (lf 1138823)) (lf 11745452199) (lf 14027448521) (lf 134706483716275)) (node (node (lf 43433863536651) (lf 138553095848026) (lf 43433863536651) (lf 43433863536651)) (lf 7852204085) (lf 119311441748167) (lf 8658067577)) (node (lf 32437539397651) (lf 35738222026797) (lf 14765719760) (lf 3350935)) (node (lf 1035923583082487942) (lf 14564270217) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 106114751783085) (lf 63228026216531) (lf 13724918087124272185396)) (node (lf 82209907429036952849055752) (lf 101717107859607) (lf 136903762043093) (lf 3514795)) (node (lf 981886983818403986) (lf 35738222010401) (lf 57731273482279) (lf 3359055)) (node (lf 15637749897) (lf 120410416439435) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 2885804043) (lf 133053390143546) (lf 2885804043) (lf 2885804043)) (lf 8855301943827497320592) (lf 1089990970819895442) (lf 66528306077753)) (node (lf 14161191059) (lf 4362543157) (lf 120410684874907) (lf 3260709)) (node (lf 1318945) (lf 14228750536) (lf 62129454243913) (lf 3440987)) (node (lf 129205167038635) (lf 15906480331) (lf 1925295) (lf 95667175669776))) (node (node (node (lf 24740957921293) (lf 131955220676686) (lf 24740957921293) (lf 24740957921293)) (lf 133602945179827) (lf 14832803989) (lf 2072701)) (node (lf 5838921751) (lf 1116998273120764072) (lf 139103053766861) (lf 3309875)) (node (lf 30239724216359) (lf 118211393151111) (lf 1117024664621465768) (lf 3359083)) (node (lf 11879686285) (lf 12322848423038629232654) (lf 16175177961) (lf 105563585773596)))) (node (node (node (node (lf 1105927) (lf 1982578) (lf 1105927) (lf 1105927)) (lf 26941189365777) (lf 16174948557) (lf 134156727894194)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 16443154611) (lf 118761685926086) (lf 8658034753)) (node (lf 50031738707987) (lf 68723570860085) (lf 14497218720) (lf 3473729)) (node (lf 3825606697) (lf 50033081294923) (lf 1941613) (lf 3539315))) (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 120410953392339) (lf 136905641320629)) (node (lf 7674638256168252850316) (lf 101167352135830) (lf 16711885013) (lf 3490065)) (node (lf 33537319477275) (lf 11806492703664571351072) (lf 1612345848116297766) (lf 3490127)) (node (lf 58827026571307) (lf 1053955576194228362) (lf 132507057627309) (lf 3441021))) (node (node (node (lf 9597722763) (lf 117660629778496) (lf 9597722763) (lf 9597722763)) (lf 63225610018867) (lf 6241820755) (lf 13872528070710125068344)) (node (lf 12013756563) (lf 66524816023593) (lf 120960977551514) (lf 3326247)) (node (lf 106113677893777) (lf 56630687899719) (lf 66528037642313) (lf 3318163)) (node (lf 129205167022219) (lf 14027432077) (lf 1080992568866095278) (lf 113259361976336))) (node (node (node (lf 112711552835723) (lf 119861129461846) (lf 112711552835723) (lf 112711552835723)) (lf 133602945163411) (lf 52232775721043) (lf 14020102025498824900668)) (node (lf 118209782145159) (lf 1414163272303001642) (lf 16980353229) (lf 3408183)) (node (lf 56628540203047) (lf 1646665) (lf 1925227) (lf 3539307)) (node (lf 1433647) (lf 14027448463) (lf 16175145137) (lf 126454307012636)))) (node (node (node (node (lf 2617434119) (lf 113261375242286) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 14027399313) (lf 2007157)) (node (node (lf 927820697673220230) (lf 136355146301546) (lf 927820697673220230) (lf 927820697673220230)) (lf 1499191) (lf 118211594469526) (lf 3227907)) (node (lf 120407060603027) (lf 35738221912093) (lf 194621209362531) (lf 3195205)) (node (lf 11879653543) (lf 58829174300683) (lf 68726792478797) (lf 3252619))) (node (node (node (lf 4899086345) (lf 138550679928886) (lf 4899086345) (lf 4899086345)) (lf 132504104607917) (lf 120410819158163) (lf 139104933028021)) (node (lf 3422740499) (lf 35737953558581) (lf 51133398278171) (lf 3408153)) (node (lf 88521223397517) (lf 12953518256) (lf 128108608643271) (lf 3359063)) (node (lf 58827026554891) (lf 6241755211) (lf 1135037413930401964) (lf 3383707))) (node (node (node (lf 10403045515) (lf 131954281152576) (lf 10403045515) (lf 10403045515)) (lf 63225878470707) (lf 14564368595) (lf 136905641107641)) (node (lf 3557007381) (lf 136901614297269) (lf 68725718605853) (lf 3359023)) (node (lf 105563922071696) (lf 56630687883271) (lf 136905372803303) (lf 3359079)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 62129722695729) (lf 128652524994576))) (node (node (node (lf 918828891648401546) (lf 133055269191766) (lf 918828891648401546) (lf 918828891648401546)) (lf 1089971177462849682) (lf 52232641470535) (lf 139104597410012)) (node (lf 117659959222406) (lf 102816351084699) (lf 9298154428528259072156) (lf 3522871)) (node (lf 10847144912192706764806) (lf 5973352521) (lf 1630362445917470794) (lf 3285391)) (node (lf 25841409253391) (lf 1712209) (lf 1990771) (lf 136349911810076)))) (node (node (node (node (lf 9597689991) (lf 133052584837166) (lf 9597689991) (lf 9597689991)) (lf 62125695672337) (lf 1728595) (lf 68727329415221)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 1396146674501730326) (lf 8120901719) (lf 3350935)) (node (lf 120409073868947) (lf 68723570745373) (lf 16242229475) (lf 3162439)) (node (lf 12416589993) (lf 113813212455051) (lf 13429788191944845393964) (lf 3449251))) (node (node (node (lf 109960827576454) (lf 119859250413626) (lf 109960827576454) (lf 109960827576454)) (lf 132503030800529) (lf 133605361344659) (lf 1117027414004367540)) (node (lf 5570453523) (lf 4362543159) (lf 12765570287405265141786) (lf 3522845)) (node (lf 990879889489084564) (lf 178126521466952) (lf 15504007335) (lf 3490135)) (node (lf 10994736881380184383498) (lf 7315529805) (lf 1974479) (lf 3506559))) (node (node (node (lf 13624369291) (lf 117661569302606) (lf 13624369291) (lf 13624369291)) (lf 11289920813158069854226) (lf 14832836821) (lf 136905573990584)) (node (lf 1237015) (lf 136902151184565) (lf 14832853197) (lf 3506479)) (node (lf 1482921) (lf 127008023060679) (lf 136905372803241) (lf 3539303)) (node (lf 7315365933) (lf 43435743043599) (lf 13577380161132188991568) (lf 138548129792016))) (node (node (node (lf 25839664226315) (lf 128657491050586) (lf 25839664226315) (lf 25839664226315)) (lf 4094074931) (lf 12617996333166656897046) (lf 139104597410012)) (node (lf 10330573015638220111880) (lf 12550750362) (lf 14832836817) (lf 3473723)) (node (lf 100617059360903) (lf 15638012103) (lf 15906726115) (lf 3457393)) (node (lf 1360112928808026126) (lf 62127843385361) (lf 1666395641519816754) (lf 1523770))))) (node (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 792729753094504590) (lf 114912858284177) (lf 134706483585203)) (node (node (lf 43433863536647) (lf 128658296356966) (lf 43433863536647) (lf 43433863536647)) (lf 7852236853) (lf 119311441748119) (lf 8658067569)) (node (lf 50029725442067) (lf 35738222026781) (lf 120960776274080) (lf 3375425)) (node (lf 3288670247) (lf 15638012041) (lf 15772442795) (lf 3424627))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 97318524526737) (lf 63227757748243) (lf 13724936103172250435636)) (node (lf 97317584773257) (lf 100617327796375) (lf 14564384969) (lf 3547567)) (node (lf 981886983818403978) (lf 35738221944865) (lf 57731273252903) (lf 3408207)) (node (lf 8560118009301034123400) (lf 129207314768011) (lf 130307900154029) (lf 3375485))) (node (node (node (lf 5033287691) (lf 136351925076026) (lf 5033287691) (lf 5033287691)) (lf 8855301943827497287824) (lf 1089990970954113170) (lf 66527500640313)) (node (lf 10403111059) (lf 66524816023605) (lf 120960977617098) (lf 3309861)) (node (lf 2214830097) (lf 1630279) (lf 62129454243881) (lf 3473755)) (node (lf 129204227498123) (lf 13758980237) (lf 1892559) (lf 100065222246416))) (node (node (node (lf 42333143965709) (lf 133054732320846) (lf 42333143965709) (lf 42333143965709)) (lf 133603213615283) (lf 16443416725) (lf 68727329366109)) (node (lf 47832446984211) (lf 1531963) (lf 139103053766813) (lf 3391797)) (node (lf 56628003282983) (lf 127008023044231) (lf 1080992019110232232) (lf 3391851)) (node (lf 15906250925) (lf 114912858300615) (lf 16175177937) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 2031736) (lf 1543626759) (lf 1543626759)) (lf 35737416622121) (lf 14027432081) (lf 134156727763122)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 12416622741) (lf 118761685926038) (lf 8657969217)) (node (lf 50031738707979) (lf 68723570860077) (lf 1859683) (lf 3522881)) (node (lf 7046832169) (lf 58829174317131) (lf 68727060930667) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 133605092925651) (lf 139104664576213)) (node (lf 7674638256168252850312) (lf 101167352037526) (lf 16711885001) (lf 3522833)) (node (lf 85837127663781805736280084) (lf 11806492703664571285536) (lf 1612345848116068390) (lf 3539279)) (node (lf 58827831877675) (lf 1053962173263995018) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 10403029131) (lf 119859653066816) (lf 10403029131) (lf 10403029131)) (lf 63225878454323) (lf 7852433491) (lf 13872528070709319761976)) (node (lf 14161240211) (lf 8120705081) (lf 990912328639266970) (lf 3162411)) (node (lf 10805813393) (lf 56630687948871) (lf 66528037642281) (lf 3514795)) (node (lf 837765199746654346) (lf 15906611405) (lf 1974385) (lf 117657408552976))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 133603213598867) (lf 52232775721031) (lf 14020102025498824769596)) (node (lf 100065692762246) (lf 1414163272303001626) (lf 14832738461) (lf 3424567)) (node (lf 56628003266567) (lf 5436416071) (lf 59930565173291) (lf 3178861)) (node (lf 26941189349415) (lf 13893198023) (lf 132507057856689) (lf 128653330300956)))) (node (node (node (node (lf 4764917767) (lf 126455514972206) (lf 4764917767) (lf 4764917767)) (lf 62126769446959) (lf 132505178546321) (lf 68727597867123)) (node (node (lf 927837190414786698) (lf 138554169589866) (lf 927837190414786698) (lf 927837190414786698)) (lf 31339772796967) (lf 1777753) (lf 3285391)) (node (lf 102814874558603) (lf 68723839311917) (lf 194621209395299) (lf 3227973)) (node (lf 12416524455) (lf 58829979607051) (lf 68726792478765) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 105565599039546) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833297) (lf 133605361377491) (lf 136905641074869)) (node (lf 5570224147) (lf 3825655861) (lf 12765570287955625001034) (lf 3490073)) (node (lf 121506840682651) (lf 12953518240) (lf 15638257831) (lf 3408215)) (node (lf 58827831861259) (lf 7315497035) (lf 1135039063399170220) (lf 3408255))) (node (node (node (lf 11476787339) (lf 133053792796736) (lf 11476787339) (lf 11476787339)) (lf 63225610002451) (lf 14832804051) (lf 136904835801273)) (node (lf 5704491029) (lf 106115288719529) (lf 68725718556701) (lf 3408175)) (node (lf 368681) (lf 12027664488512367419398) (lf 136904835915977) (lf 3408231)) (node (lf 4094009387) (lf 1695823) (lf 70926084153425) (lf 131951059927056))) (node (node (node (lf 918828892453707914) (lf 136353804124246) (lf 918828892453707914) (lf 918828892453707914)) (lf 1089973376486105234) (lf 52232641470487) (lf 16980541676)) (node (lf 5972959255) (lf 102816283967642) (lf 6376087639) (lf 3359035)) (node (lf 100617059377319) (lf 7047094345) (lf 1630362445917470762) (lf 3375473)) (node (lf 1360113478899417126) (lf 44535523155985) (lf 64329148424243) (lf 138548935098396)))) (node (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (lf 62126769446953) (lf 63227757764691) (lf 64329148440629)) (node (node (lf 44531361898505) (lf 136355683172466) (lf 44531361898505) (lf 44531361898505)) (lf 1396146124410372118) (lf 8120901717) (lf 3416479)) (node (lf 120409073868939) (lf 95509714830349899516968988) (lf 16242262243) (lf 3211591)) (node (lf 15637815465) (lf 129207314784459) (lf 13429788193594314162220) (lf 3473785))) (node (node (node (lf 109962438189190) (lf 126456320278586) (lf 109962438189190) (lf 109962438189190)) (lf 132504104607889) (lf 1089990970954121427) (lf 1135041812513849524)) (node (lf 82814444134824463330082835) (lf 66524816023607) (lf 121510733439179) (lf 3178789)) (node (lf 990879889489084556) (lf 1679561) (lf 1044962122311188646) (lf 3539287)) (node (lf 102816082665643) (lf 7315628109) (lf 1974447) (lf 3539327))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 11289920815357093109778) (lf 16443449557) (lf 1121530463204868280)) (node (lf 3691175955) (lf 136902151184553) (lf 16980353243) (lf 3522863)) (node (lf 1482925) (lf 118210990497927) (lf 132506789159081) (lf 3211625)) (node (lf 11879686315) (lf 12322848423588720623686) (lf 13577380161132188991536) (lf 1277980))) (node (node (node (lf 25839664226311) (lf 131956025983066) (lf 25839664226311) (lf 25839664226311)) (lf 3557187605) (lf 12617969311018801217558) (lf 139104597410012)) (node (lf 10330573028833030750228) (lf 102816283967642) (lf 14832836769) (lf 3506491)) (node (lf 127005875364007) (lf 14564335817) (lf 15906726091) (lf 3482023)) (node (lf 97318524510375) (lf 12396576851988690042896) (lf 1666395641519685682) (lf 1572928))))) (node (node (node (node (node (lf 1204363) (lf 1917034) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 16174948559) (lf 133605898215603)) (node (node (lf 96216999387275) (lf 131956831289446) (lf 96216999387275) (lf 96216999387275)) (lf 93091568025198314593337364) (lf 119311441649815) (lf 8658067521)) (node (lf 32437539397643) (lf 68723839311931) (lf 14765719712) (lf 3408193)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 15772246187) (lf 3473779))) (node (node (node (lf 11208417415) (lf 119858981978166) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 63228026183699) (lf 139104933028083)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 16711885015) (lf 3383707)) (node (lf 981886983751221386) (lf 35737953509409) (lf 56631493189671) (lf 3440975)) (node (lf 1400875) (lf 1053962173398221003) (lf 139104396091597) (lf 3391869))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 1744981) (lf 13872528070710125199448)) (node (lf 12013723795) (lf 8120639541) (lf 990912328639266970) (lf 3326245)) (node (lf 4362346525) (lf 47834058006599) (lf 66527500755017) (lf 3490139)) (node (lf 102816082649227) (lf 14832771277) (lf 1892527) (lf 102264245534736))) (node (node (node (lf 95117487743115) (lf 136353267253326) (lf 95117487743115) (lf 95117487743115)) (lf 102816619585683) (lf 9003002018649834406036) (lf 68727329366077)) (node (lf 47832446984199) (lf 33539064487979) (lf 16980353237) (lf 3522869)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 1117020816129196200) (lf 3441003)) (node (lf 15906218125) (lf 14027448523) (lf 16175177905) (lf 117658213859356)))) (node (node (node (node (lf 2617368583) (lf 2064508) (lf 2617368583) (lf 2617368583)) (lf 26941189333009) (lf 132505178579089) (lf 1099011914909499570)) (node (node (lf 113811198697611) (lf 131957099724906) (lf 113811198697611) (lf 113811198697611)) (lf 16443187381) (lf 972895731106496662) (lf 3162371)) (node (lf 10404224881745549475850) (lf 68723570860061) (lf 63229100089443) (lf 3547567)) (node (lf 3825541129) (lf 58829979639883) (lf 62129722712141) (lf 3309941))) (node (node (node (lf 1140924423) (lf 133053121708086) (lf 1140924423) (lf 1140924423)) (lf 132503030849681) (lf 118211795902611) (lf 139104664576181)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 1117012018962530504) (lf 3391763)) (node (lf 85837127663781805736280076) (lf 11806492703664302850080) (lf 1612345298024710182) (lf 3244369)) (node (lf 32438747488267) (lf 1679437) (lf 1135039063399416012) (lf 3539325))) (node (node (node (lf 11476770955) (lf 126456722931776) (lf 11476770955) (lf 11476770955)) (lf 63225475784723) (lf 7852466261) (lf 136905641238745)) (node (lf 14161436819) (lf 8120639529) (lf 120410617757850) (lf 3244331)) (node (lf 12953329821) (lf 47834057990151) (lf 13282196222757367775272) (lf 3162467)) (node (lf 1053937981860438154) (lf 14832738445) (lf 70926084186217) (lf 119856431841296))) (node (node (node (lf 112710479126669) (lf 128657222615126) (lf 112710479126669) (lf 112710479126669)) (lf 837769598330101906) (lf 52232775720983) (lf 14020102025498287898684)) (node (lf 117657878806662) (lf 1414163272302936090) (lf 16980353181) (lf 3473719)) (node (lf 56628540137479) (lf 5973286983) (lf 59930564976683) (lf 3244397)) (node (lf 26941189349391) (lf 13893197967) (lf 132507057660081) (lf 131951865233436)))) (node (node (node (node (lf 4765048839) (lf 128654538260526) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 16174948497) (lf 66528306159701)) (node (node (lf 927837190414786694) (lf 133057014022256) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396146674501828646) (lf 66526426882133) (lf 3293443)) (node (lf 120407060603019) (lf 68723839311901) (lf 133606435250403) (lf 3293509)) (node (lf 11342766217) (lf 12175256455500821782538) (lf 68727060930637) (lf 3408249))) (node (node (node (lf 110510650499207) (lf 113262180548666) (lf 110510650499207) (lf 110510650499207)) (lf 106114751733905) (lf 120410953375891) (lf 139104664330421)) (node (lf 3422773267) (lf 66524279136309) (lf 12765570287955625000986) (lf 3522841)) (node (lf 720662262378037388) (lf 12953452704) (lf 128108608413863) (lf 3424599)) (node (lf 10994520702001000833034) (lf 5167996941) (lf 1974507) (lf 3441023))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (lf 63225878437907) (lf 16443416787) (lf 136905574121688)) (node (lf 116558702747794) (lf 136902151184567) (lf 68725718491165) (lf 3440943)) (node (lf 160532187676712) (lf 118211393167559) (lf 136904835915945) (lf 3424615)) (node (lf 4094042157) (lf 44535523139655) (lf 70926084153393) (lf 133050571571216))) (node (node (node (lf 918828892453732493) (lf 138552827412566) (lf 918828892453732493) (lf 918828892453732493)) (lf 1482805) (lf 47834326425623) (lf 16980541660)) (node (lf 5973155873) (lf 12550815914) (lf 6376087631) (lf 3391803)) (node (lf 100616656707719) (lf 14027399367) (lf 1630362445917274154) (lf 3408241)) (node (lf 1360113478899417102) (lf 62127843434513) (lf 63228563054643) (lf 1425454)))) (node (node (node (node (lf 11208302727) (lf 138550143057966) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 63228026200147) (lf 68727597867093)) (node (node (lf 82209907429036952849072140) (lf 138554706460786) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101717107957927) (lf 8120901705) (lf 3449251)) (node (lf 837755303000948874) (lf 1581121) (lf 1892455) (lf 3244363)) (node (lf 12416524425) (lf 120410282221707) (lf 139104396091627) (lf 3539321))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 8855301943827497320616) (lf 981902380739747986) (lf 1135043461982617780)) (node (lf 10403094675) (lf 3825655849) (lf 121510733439131) (lf 3195173)) (node (lf 990878240020267148) (lf 1745097) (lf 1908841) (lf 3359067)) (node (lf 96218878664843) (lf 14027432139) (lf 1925351) (lf 85771570872336))) (node (node (node (lf 7453250302387237781643) (lf 126457662455886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816619602099) (lf 14564368533) (lf 136904768684216)) (node (lf 5838659603) (lf 864792845495992488) (lf 14832853149) (lf 3162419)) (node (lf 12081004712) (lf 127007083520135) (lf 136904835670185) (lf 3309929)) (node (lf 11611234445) (lf 12322848423588720623630) (lf 13577380161132188794928) (lf 100066027552796))) (node (node (node (lf 43431850270727) (lf 133055537627226) (lf 43431850270727) (lf 43431850270727)) (lf 7852171315) (lf 12617996333166656798742) (lf 1056863)) (node (lf 10330573028833030750216) (lf 102816283967642) (lf 14832771233) (lf 3522875)) (node (lf 127005875298439) (lf 15638077641) (lf 15906726059) (lf 3539313)) (node (lf 11879702699) (lf 14027448525) (lf 1666395090623021106) (lf 1687630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2042451c4350915 0x1f22408c2170442 0x1f0e40887c3042a 0x1d4a408c37d0685) (w 0x1e6c36b47538f66 0x229e3d98704914b 0x1e62386c6a50e19 0x22ae38488a98f36)) (q (w 0x1e663cc879b0ef1 0x1e54456c7b30da5 0x22c62a08646915f 0x22ce35387b10d01) (w 0x192a45ac7b30f29 0x1ecc3d848b7859a 0x14a43a987949173 0x1bd245dc5411162))) (q (q (w 0x1a843ac46f58f66 0x1e5245fc52f117b 0x230634088b99172 0x229c36948c39162) (w 0x22d645a86e8918b 0x2042463c3a10989 0x1ecc3ba48c9877e 0x1a042f087b11197)) (q (w 0x10042028342919b 0x1b043c9876e8803 0x1aaa202c1570b36 0x5ac0fa459b8e9a) (w 0x233e45687748d57 0xcba468c26905ed 0x1eec34048d3842a 0x235e18287ee91ab)))) (q (q (q (w 0x224025824503d1 0x23660af8055011e 0x1fec46dc1b103ed 0x9b400448dd8fee) (w 0x1b7e3d086de91bf 0x23860ab825b0d7a 0xca2471c2bd052d 0xa3c31f48e5860e)) (q (w 0x1884185866a91cf 0x15342ee430b8d06 0x7c01e48e98422 0xddc1be849091d7) (w 0x19343cc85dc91db 0x23c62c6854111df 0xa2413748f38d06 0x23de0f0867491eb))) (q (q (w 0x232247cc6f50e09 0x1324283850908a6 0x1e4c38a48fb8996 0x23fe313860c91fb) (w 0x1e92480c4070a15 0x1df439449038d4e 0x1a041f087b90e53 0x241e11c8338920b)) (q (w 0x1caa484c4110a15 0x242e36d872b8e9a 0x1c1a486c69f0dd9 0x200a487c7a70f52) (w 0x45c004491189ea 0x45400441138226 0x1ecc39f49138222 0x1bf635186fc922b))))) (q (q (q (q (w 0x1d1a48bc7a90ded 0x44c41d46fd8dfa 0x24543d241139226 0x246e34d87189233) (w 0xd0a48ec6c70676 0x13ac273891f8806 0x247a490c5070a16 0x1edc340491f89b6)) (q (w 0x13ac27383428f6f 0x19e40f283369247 0x249e1cc84ca924b 0x94c3fc492989c6) (w 0x24b635086d89257 0x7e2497c70b03f2 0x48a369c6a70da6 0xd0a091c125000e))) (q (q (w 0x13e4400412587fe 0x1ecc37449318ffe 0x24d6455864a9267 0xa6c49bc9330e09) (w 0x1a8e35186f09273 0x1cca49dc79b0e6d 0x19ca399c7950f66 0x24f61a1863b0792)) (q (w 0x24fe2f086a50efd 0x1a0436c877d0f71 0x1b724a0c1f90db3 0x25160fc89438d4a) (w 0xcda4a3c93b0e4d 0x138c1a149498446 0x25363d487a69297 0x57a4a7c19902bd)))) (q (q (q (w 0x1a5437049518446 0x1b1a34ac6c304ba 0x196a34dc1570d36 0x89c4a846c78c4e) (w 0xccc0ee82f68dc3 0x197c315894e92a3 0x16417b494f8cb6 0x12324aac2f912a7)) (q (w 0x189c3054957886e 0x256e208892292b3 0x1cd44aec7a90e81 0x203c4ad880892bf) (w 0x1a1c341885692c3 0x1ff4345880c92c7 0xd0c205850292cb 0x197c31885591246))) (q (q (w 0x1a2c43a49678cb6 0x21a4203889a92d3 0x25b6313865692d7 0x25be344868d10ad) (w 0x25c629688bd0e71 0x1422452c8a50dd9 0x8cc19b49738782 0x1cdc23f880092eb)) (q (w 0x200239bc6d70d3e 0xe8c26249119222 0x2224211887892ef 0xc1c18287f492f3) (w 0xcb445387b092f7 0x229e18b87b18d02 0x25f641e83050fd5 0x201a4bfc5410a59)))))) (q (q (q (q (q (w 0x260e40589818a1e 0xbda3ddc74d0f75 0x1a843bd498584be 0x26261e485b4930f) (w 0x1e544c5c7b30ec5 0xc3c0d882ee931b 0x5640ae82e0931f 0x264e109832e9323)) (q (w 0x19fc109892f065d 0x265646785dc925f 0x1be44cbc79b0f09 0x1d8e46587628df3) (w 0x1ecc3c049998bba 0x133c1e083aa8f67 0x1a943c5499b8992 0x267e1b1802c933b))) (q (q (w 0x2686336890f0655 0x268e413816b10f1 0x1dd24d2c16b125d 0x1ea437549a78f66) (w 0xbda4d5c7831353 0x26be0d389ad848e 0x1932481c9030f01 0xa2417c49b18f2a)) (q (w 0x19a44a687969367 0x7740af49b58c92 0x7ec4528296936f 0x26ee45281fa9373) (w 0x1af44dec7a10d1d 0x6cc4dfc1570002 0x185440649c18356 0x27163d487829387)))) (q (q (q (w 0xa624e3c7b30f29 0x11bc14c49c99356 0x1a743ca86eb0c96 0x19fc3c087830d4e) (w 0xa6445a864a88df 0x11bc2fe847508d6 0x1ea43aa446f8cfe 0xaf442844758f06)) (q (w 0x270c40747559126 0x270e1c485728f07 0x272e0fb88c50659 0x273633f8213060e) (w 0x1a3e348868f0001 0x91c35386e90531 0x25343bb46918f2a 0x274630a85fc939f))) (q (q (w 0x22d614d88b50c99 0x1bdc4e9c7a90da9 0x23e647c82ee93ab 0x20724ebc2390665) (w 0xa6a4ecc8450362 0x94c17849db82d6 0x1a9635286fe93bb 0x14ba37fc6150cd9)) (q (w 0x1bd43d249df82d6 0x278e35086ee93c3 0xcba4d5c9ab0bf9 0x15044d849e5857a) (w 0x279e2a0864c9363 0x1c2a391c8cb0e45 0xcbc465c77b0d42 0x27ae309867693d3))))) (q (q (q (q (w 0x19324f6c2bd0ff9 0x13844a549ef915e 0x27c64ca81f69297 0xbea4f9c45d0c75) (w 0x46c26449f5897e 0x27e63be876893ef 0xbb24f1c9e30eb1 0x6c42bb49fb84a6)) (q (w 0x27fe3d4876493fb 0x184c33a46eb8dd6 0x280e22b84409403 0x16c2502c2d50665) (w 0x143c2bc45ef8bde 0x28262c58678940f 0x1e163c2879b0ecd 0x7da505c6a505d5))) (q (q (w 0x274c3b248cf919e 0x28360b5829693a7 0x1cc2507c4610cf1 0x184c32547318f42) (w 0x247e26c891e9423 0x140a509c5070a16 0xe0c0574a15880e 0x206410987d48707)) (q (w 0x28660f58215142f 0x279a50bc7c3142d 0x163433749e78cfe 0x28760d382fe9437) (w 0xd0a50fc2c110ad 0x124c24683570942 0x288e1bc83669443 0x1242512c493091a)))) (q (q (q (w 0x14ba513c4a506ae 0x1d943ab857907b2 0x1b5436b869d0d3e 0x1a7628781b103f6) (w 0x177a3b2c435099d 0x1e6c3ab4a298b1a 0x1e6e4ca81f88eaf 0x140a4cac4db0685)) (q (w 0x1312515c4a109b2 0xc3c3f14a2d89b6 0x28c622d8342945f 0x28ce011802b07e1) (w 0x2676379899d0bfd 0x132251ac0c50919 0x15b42ee4a378782 0xd0a51cc1f50a56))) (q (q (w 0x12941a14a3b88ba 0xd8c2494a3d8942 0xefc1bb8342947f 0xd0a520c5030922) (w 0x271c3254a43895a 0x1d064d48740948b 0x17f24d4c15905c5 0x291e30a864b138e)) (q (w 0x143c35387810bf1 0x16242df851a8f03 0x292e22a83429493 0x195c32f828f0c79) (w 0x293e26c8994949b 0x192a4a2c9450f3d 0x294e30a8a518936 0x90e12281590485))))))) (q (q (q (q (q (q (w 0x916427850f10a1 0x140c1f2c3e50915 0x1dd252ac399147a 0x184c32b4a579266) (w 0x17743348a598a7e 0x296e33f87750f4a 0x28e252ec53f0cbd 0x1a843ba86d70eb2)) (q (w 0x1bb437786a70d3e 0xb042a0829b0dd2 0xb7a34fc16b0cfe 0x6842b246a18512) (w 0x197a374c6570cb6 0x27e42bb46ed833a 0x148e29185dc8eb3 0x7da092c4030249))) (q (q (w 0x24fc36e4a39925a 0xaac0ca81828dbb 0x122a52fc2af127f 0x90419b4a6187d2) (w 0x19ba531c15b02ba 0x1c42353c6a70f4a 0x1c4619d8001137a 0x3540688033005e)) (q (w 0x26f60a280fd01fe 0x29962e385c30a31 0x9261248251137d 0x141a533ca650c15) (w 0xbaa534c48d08aa 0x66c1704a6b93c2 0x29be19b833514db 0x182a538c4110685)))) (q (q (q (w 0xf1c2834a738a1a 0xd042578a758a16 0x16c43394a77867a 0xeb41f3897294f3) (w 0x9a417f49738b82 0x29f616a833494f7 0x141a48ec91d02ad 0x19ca53fc50906fa)) (q (w 0x102c2f2834308ba 0x2a0e0ce82409503 0x204a542c6270ce5 0x285c2dd87cb0426) (w 0x2a1e2af86569027 0x1232544c269055d 0x11843044a8b886a 0x2a3e21884c9151b))) (q (q (w 0x196a548c4dd0ced 0xcba549c6570342 0x55a49bc299126e 0xf3c05446958d2a) (w 0x3ac0044a95878e 0x133a54cc0e9152f 0x9a43084a37946e 0x54420685089537)) (q (w 0x1a0445c864a953b 0x1ed254fc6151173 0x1a0425a8aa192ba 0x12dc3a082989547) (w 0x1c423a0c42304a6 0x12321c5c38b0722 0x16c1d54aa5894e 0xcaa553c4c9098a))))) (q (q (q (q (w 0x18ea554c687062e 0xcaa555c28b0c0a 0x106249ac68b126a 0xcfc2818507029a) (w 0xf342d94aad8682 0x12d4353873e8b67 0x1cfe2c685728d4f 0x1cbe19d88fd0e5d)) (q (w 0x1df43dcc7b90d01 0x290e2558a4291fb 0x1d12538c40b14e1 0x15e425a87690efa) (w 0xa2c17b4769871e 0x2ac00d803c8efb 0x8742ee40ab815e 0x2abe134860a815f))) (q (q (w 0x1832057c54d015d 0x1a8c39d4ab1848e 0x2ac63098ab08d47 0xa62559c2dd02bd) (w 0x72c53d4ab58562 0x2ae60c98182956f 0x1ea455dc7b50d01 0x1cea55fc7a7157b)) (q (w 0x1ed23ddc6810f76 0x19a23d3c7a70f52 0x1c6419d47b5957e 0x2b060bb815e8e33) (w 0x140a561c19f0671 0x1d3439d4ac587e6 0x1a043d3866e8e77 0xbc435287bc8f4f)))) (q (q (q (w 0x1e642ed4ac78d02 0x1bce38786f29593 0x2b2e34082990f7a 0x1e9a566c0e30582) (w 0xa42464acf861e 0xc3c1764ad18916 0x2b560d0833895a7 0x176c3bdc8fd0ef5)) (q (w 0xd601a80a891fb 0x122a56bc9230ced 0x122a56ccad106ce 0xb6432f4adb892a) (w 0x2b7e25386e895bb 0x140a570c4a70a05 0x9c0c14ae3892a 0x2b9e15482ab15cb))) (q (q (w 0xaa4155815b15c9 0x2ba6257850295cb 0x2bae1e683c90a05 0x23043264aed8686) (w 0x14a2578c2c115df 0xb541544af38a82 0x2bde06482aa95eb 0x19a238ac7150675)) (q (w 0x2bee2ed8af9939e 0xbbc37bcabd0ded 0x2bf62a98656957b 0x123a57fc4570cad) (w 0xe745164b01868a 0x2c0e0cc8564945b 0xcea582c6130cd9 0x143430447178e2e)))))) (q (q (q (q (q (w 0x1844145863e960f 0x246c3654b098c12 0x129c56c46cb8676 0x1d1e3a687469237) (w 0x2b62585c11d099d 0x1bdc1764b0d8942 0x18b427386728def 0x2c46119815e961f)) (q (w 0x12da589c3f30bc1 0x142a550c6811542 0x19ca58ac50908b6 0xd341ee4b179246) (w 0x2c6e06380089633 0xcba58ec3610915 0x9c1544b1f8576 0xb5c32d4b218556))) (q (q (w 0x23ae0cb88ea9647 0x22c250bc31f142d 0xc7c40948b18d12 0x23a634488e89027) (w 0x2ab245dc6891175 0x13ec5404aad89d2 0x229e34388a69503 0x234bc6970001)) (q (w 0x1a4c00046998d32 0x6635480188003 0x55a05ec6af0179 0x1afc0ab46938d7a) (w 0x1abe36081568d53 0x55a35ec6c302ad 0x1b9414341578d8a 0xa1e37382868d7f)))) (q (q (q (w 0x1a0219dc7130675 0x1ea405e46818f7a 0x1afe3d486be817b 0x1ab235ac74d0d69) (w 0x1c3c35b46ad8e1e 0x1aee38786ba8d6f 0xa1a00cc70f0031 0x1e843a742878e1e)) (q (w 0x1b0e3d0871a8d83 0x1b32362c7a10d91 0x1e8c35446c98f42 0xcee3d1833a8d53) (w 0x1aba000c7930001 0x1e4c38a46af8f26 0x1af63b986bc8d9b 0x1c5a34bc74b0d2d))) (q (q (w 0x1c0c34c46e58e96 0x1b9e22b8aaa8d33 0x23922f7c3c90bdd 0x104454047038d0e) (w 0x1c4e27a87408e1f 0x1c5624c84970dc9 0x2c6238bc3c10a05 0x17a432b471b871e)) (q (w 0x1d2e4ae87248e83 0x23d23a6c10915a5 0x1464304474f8542 0x1e4e19086488ee7) (w 0x182421f80cf0c15 0x1e8e182832a8f43 0x257455d47a9859a 0x23961c78aa28f7b))))) (q (q (q (q (w 0x2472540c5a7162d 0x152448e437386e6 0x1640e74aa38a8e 0x140648a5e9557) (w 0x2c6606682f895a7 0x177a592c8b30e09 0x8e40af4b278ef6 0x192c399847a9653)) (q (w 0x2cae1198b288e67 0x2a32596c6f30531 0x115c3084a8d88aa 0x246425c4b2f8c16) (w 0xc3c26981090cde 0x2cce3148afc9663 0xcba583c41b160d 0x32421f4b35964a))) (q (q (w 0x2ce634c8750966f 0x103459dc14d0a11 0x273c3354b3d89da 0x2d06455864c967f) (w 0x106c3064b43865e 0x29ce1238a72968b 0x2c9a3d3c58d0f4d 0x64c1544b278b1a)) (q (w 0x2d2613482f8968f 0x124a5a5c3bf0989 0x81c19b4b4d86ca 0x1fc1a883e0969f) (w 0x2d4655f866c80ff 0x12da5a9c70d0655 0x38c3994b559232 0x118422d86e88e67)))) (q (q (q (w 0x16341c786a696af 0x2ace16d8ab28d4f 0x19b25accb250655 0x1ca41f14b5596aa) (w 0x1d342fa84b696b7 0x115c33b474d8cda 0x2d7e06d849096bb 0x17e2399c2c10e65)) (q (w 0x27142fc4b618c26 0x15cc4fc873896c7 0xe3c1a6850f08f2 0x263439f4b658846) (w 0x263630a850f1162 0x225b3c42b15b1 0x12345688b69818a 0x16642cb891c96d7))) (q (q (w 0x24161a689048b2f 0x2a9c57fc5e915fd 0x196c1588aa896db 0x2dc6318867696df) (w 0x2dce20d83890989 0x2dd615886130cb5 0xc1c3d84b778cda 0x134c084874c96f3)) (q (w 0xcbc46585e08e9b 0x2b4e0678ad296f7 0x2df6080824705f1 0xf8a5bfc9970e85) (w 0xe3c25a4b8180f2 0x2e1634d87709707 0x57a5c0c3451701 0x19a25c3c23b046a)))))))) (q (q (q (q (q (q (q (w 0x16343344b89929a 0xd1420d848a9717 0x122c0648442971b 0xebc3724b8f8922) (w 0x2e4e11e83369723 0x18225cac2b70c91 0x182a5cbc62d085a 0xf0c1d54b998c5e)) (q (w 0x2e7611b815e9737 0x2d325cfc23d0671 0xd142484ba181d6 0xef41d985729747) (w 0xef634d87608767 0x2e2a5d2c35b0915 0xe942654b8b8c2a 0xe942664ba7823a))) (q (q (w 0x239c57244cd823a 0x46417c4ae58c7e 0x2eae1b284909753 0xa625d6c35d0685) (w 0x45417d4baf848e 0xcba5d9c1cb1763 0x3342204bb58e0a 0xe745168bb78996)) (q (w 0x14225dcc34109b6 0xb2c3814bbb94e2 0x106c5844bbd843a 0x2f061a68478977f) (w 0x2aaa5e1c0cf1631 0xca25e2c2f903ba 0x187c2cb82cb043a 0x2f1e337866d0c42)))) (q (q (q (w 0x2f265dd84a10a0d 0x2f2e19f8377171d 0x2f3619f835b171d 0x19e25e7c41b0bf9) (w 0x169c33c4bd18792 0x3341d584ca97a7 0x2f565538441000e 0x22e25ebc2690551)) (q (w 0x1b3c0dc4bd993d6 0xd7424841b98d5e 0x2f6e16b83328d9f 0xabc156828904e9) (w 0x2f7e20d84c497bb 0x128e25484a30685 0x29325f0c0eb1755 0xf1c4084be388c2))) (q (q (w 0x1564526481188b6 0x18f432d4be5867e 0x2ede5db84c497cf 0xcb25f4c3070655) (w 0xa8c0c04beb860e 0x124429e8027032a 0x18cc16986588303 0xd6c0c0865e8547)) (q (w 0x2fbe2d1867897db 0x19e25f8c6330ced 0x32c1394bf38b42 0x15fc5fac2f705f6) (w 0xcfc1bf8a4c97ef 0x1a4c36481b697f3 0x1edc4cb85f8836f 0x2ff613382ae97f7))))) (q (q (q (q (w 0x57a5ffc2d30cb5 0x155c56e4c0185b2 0x3016319815e9807 0x301e1df83c115c1) (w 0x30262b2815b0c79 0x1eec5e0c4231781 0x2ffe3158bfe8f77 0x302e13481c305ed)) (q (w 0x17c2606c43b0c21 0x30462d58c0f846a 0x304e1e683c30989 0x128a60ac4e31509) (w 0xd0a60bc4351826 0x9943064c19878e 0x305c60a4c1b8c56 0x16a433a4c158946))) (q (q (w 0xd0c2d38a84982f 0x30761348ae6950b 0x307e28a86c10d25 0x1d32610c00301d9) (w 0x114c5db474d861e 0x6742b24c23918e 0x309e1cc8bb6984b 0x30a619f86310dd1)) (q (w 0x30ae04680890011 0x231a616c5a30ce9 0xd0a617c46108ae 0xd046134b7196e2) (w 0x30ce1bf86569863 0x30d630d824b0bf5 0x2e3a61bcbf30685 0x19ea61cc33f06ae)))) (q (q (q (w 0x44c264467b8dce 0xcee19d871c8227 0x1c7610c821d0d35 0x59e2a481670a55) (w 0x238261dc2950c91 0x81c2ee48e184f2 0x30f632c83330a7e 0x188a61fc2d70669)) (q (w 0x28c23c7c6e50f1e 0x113c3c74c418782 0x3a4246444f850a 0x18a4304478f8872) (w 0x19bc22786689887 0x311628c87a0889f 0x292a623c26d05fd 0x91c2ff4a4b8782))) (q (q (w 0x28461588a109893 0x17f20dac1b50af1 0xd042d84c4b8c26 0x313e211847a989b) (w 0x24d2628c42308f1 0x10e424549358c2a 0x237c17c4c5386ae 0x26c645989b098ab)) (q (w 0x309a37ec6fd05dd 0x136c5db4c2789b6 0x30da62bca43094e 0x91c1544c379246) (w 0x316e319865a98b3 0x142462ec4ad1245 0x19c432b4c5f8a16 0x318e317867698c3)))))) (q (q (q (q (q (w 0x1cd2632c62f0ce9 0x8d40a94b6396c6 0x319e379829a846b 0x2aca634c0e30e25) (w 0x33c2204c6b8b52 0x31be1ff8a4298db 0x19d2638c2dd0cbd 0x81c1994c7383ca)) (q (w 0x31de22e863c98eb 0xc6c48e4c798cb2 0x188430f859698f7 0x31fe08484b698fb) (w 0x22640c6030b11 0x1242641c0270192 0x1b240dd4c8586c6 0x71c17d4c878d26))) (q (q (w 0x322e16688309913 0x22646c1c905fd 0xc5c4194c8f80b2 0x324e187866e9923) (w 0x32562a5854d0b2d 0xcaa465c8cb1451 0x1a4a64bc2c50622 0x2faa64cc209041a)) (q (w 0xd0a47cc30711f2 0x140c64dc4ed09d2 0xc04161832a993b 0x82410681568587) (w 0x32862738678993f 0x13b42758c910fbd 0x328e08c82fa9923 0x329622e84530c11)))) (q (q (q (w 0x2652653c3a11845 0x334262499588b6 0x114c59b4ca98996 0x32ae13282f6966f) (w 0xcda656c4090a11 0x9b417c4caf8462 0x8542a08b429963 0x32ce0f286789687)) (q (w 0x32d6132862b0c15 0x1cfa65bc0250921 0x32c17b4b07960e 0x85c0fb4cb985f6) (w 0x32f6084898e9977 0x286a65fc30f0fb9 0x3306187898f13c2 0x330e1b1808d07e1))) (q (q (w 0x1f72662c94b0991 0x18444054cc7862e 0x2f8e5f186569993 0x1ba2665c2530bf5) (w 0x176a604ca4d1812 0x11d42fc49a7934e 0x3336145827288eb 0x177a357c6af0e3d)) (q (w 0x1242667c7750b16 0x1322641c48b1906 0x278c2974cd188b6 0x271c2fc49e38536) (w 0x7b42ba49c79162 0x22f44fc85dd0a56 0x7da669c67f130e 0x1b740fc4cd59286))))) (q (q (q (q (w 0x28a40d888ce8dbb 0x335e66987ac919f 0xde451b8cd10685 0x24da668c493091a) (w 0x24e419749378576 0x132c22a8c189273 0xa2c1374c19899e 0x289266cc6110c12)) (q (w 0x10d43084cdb886e 0x1824145861099bb 0x7544df4cdf886a 0x337c137861099c3) (w 0x19fc49b4ce3886a 0x8844658bea926f 0x33961d584c69197 0x124249cc2bb1271))) (q (q (w 0x339e1b18a3f08a6 0x27560fb89d505d5 0x7dc4e9c9d30aed 0x33ae1ad834299d3) (w 0x56c0ca82750555 0x26fa676cbdd0306 0x17e2677c16d02ca 0x85c3e34cf18a1e)) (q (w 0x33d612985fc99e7 0x14fc3098b3f0bb9 0x1a4a59fc65f0cb6 0xcec1aa46c98d92) (w 0x33de4e285fc8677 0xa5a67cc94303e9 0x85458f4cfb84a6 0x33f61198332963f)))) (q (q (q (w 0x33fe1c0837b0921 0x34060f081e700bd 0x265c14c8b750bf9 0x945114b75921a) (w 0x1622511c493091a 0x340e1ce84cb079a 0x3416676802317b9 0x27325d1c4951745)) (q (w 0x84c5f549cd8362 0x223c4e6889a9a0f 0x273642087d51032 0x2c2c22084550995) (w 0x22de24d88b69a13 0x16c2685c49b1161 0xccc33a8d0d83ca 0xbac0b08c589a1f))) (q (q (w 0x31664a186a503ea 0x3312688c4550881 0x138619f84e116ba 0x2d7628584e90249) (w 0x26f2662c9330535 0x16b433c4d138d6a 0x345e6378c5e9a2b 0x141c68ccc6f0a11)) (q (w 0x3476287887a9a37 0x19aa68fc1e902bd 0xde41b44d218b1a 0xcbc45589e686d3) (w 0x22ae33f82cd0936 0x18e0308063137d 0x41608280d10259 0x2aba691c50f0bf5))))))) (q (q (q (q (q (q (w 0x168433a4d258c4e 0x15fc4fa86769a4f 0x1e8432c88f50cea 0x349c1a184a30702) (w 0x189c3058609019e 0x30b40af49f5994a 0x196c54982891a53 0x27d6313860b13ea)) (q (w 0x27c6346821513e1 0x1ffc695c0810f81 0x34be25387a09a5b 0x1ff2698c4a71261) (w 0xd341f04d33842a 0x34de26d84ca9a6b 0xe041a184a70f42 0xfdc2f04d39994a))) (q (q (w 0x34f636c81fa9a77 0x9bc17985871a71 0x33c1c0856502b6 0x25022c3c60b0c12) (w 0x340c697494182d6 0x340e65283810686 0x2c7a69ccca51a5d 0x5ac49c4b1f8d1a)) (q (w 0x2014071868d042a 0x20243fc88010ffa 0x34e421a87f71273 0x142269fc5c30c12) (w 0xccc69f4d41897e 0xe042b2819d0caa 0x50c6a08d389a7f 0x18242c38d031a7e)))) (q (q (q (w 0x340e1ce8d368b0f 0x16940af82dd1271 0x142417981430b12 0x290c4ca839d1a06) (w 0xa2425685c30fee 0x33c2c3865911ea 0x161e30484350c16 0x34ba49cca0d0fed)) (q (w 0x7322c3cca50b0e 0x164179826f02ba 0x23241e484cb0b12 0x182406784fb1486) (w 0x161c2e18ca50c16 0x16dc6528d2f0b7e 0x161e346889a839b 0x13ca506c6850bb5))) (q (q (w 0x34be281850b026a 0xcf44fa88f505f6 0x1ba421a837f067e 0x23d40e185b70b7e) (w 0x2a4c32d828902be 0x195c3058609019e 0x12fc2814d39839a 0xdfc69c87a105f6)) (q (w 0x16dc2df86e9067e 0x23d4144815f0386 0x73432d8a930cae 0x7363058609019e) (w 0xc1c505ca0b0d01 0x1b4634b86d09a73 0x110a3a5c74b07bd 0x18ea69fc4bf08aa))))) (q (q (q (q (w 0x19e46a0c67508c2 0x182c59788e69a87 0x213c1a6884a9a8b 0x168c6a08bee9a8f) (w 0x352622a843e9a83 0x16c2507ca0f0c75 0x19d40e783cd0b7a 0xbda6a5c8f70cee)) (q (w 0x6541024d4d8512 0x283c31c4d4f8336 0x283e1c78b308c73 0x3546570896d09e5) (w 0x18a6a9ccff0acd 0x16b433a4d558062 0x35662e38a249aaf 0x356e34d87510a25))) (q (q (w 0xf7a6aec38f07b9 0xf2c0a04d5f871e 0x1d126b0c4ed0a12 0x2d6e25a834516b6) (w 0xd0a6b1c17b055d 0x9cc17c442f885e 0x18544484d659366 0x1f6c30a87d69acf)) (q (w 0x35ae2f386749ad3 0x35b62db85b90a31 0x35be2838a7509e5 0x142a6b8c6270ce9) (w 0xf2c03a4b139626 0x16c2053c0a7015a 0x19d40e483cb879a 0xa241704d738cee)))) (q (q (q (w 0x35de24a850a9aeb 0x2d126bccd4d0669 0xcfc2794b458c26 0x35f653f8d7b867a) (w 0x20026bfc2dd0671 0x16344034d818936 0x19d41e586769b07 0x35da6c2c28f0797)) (q (w 0x2b440764d7787e6 0x22c1024d87891a 0x103420983429b13 0x36360f0815e9b17) (w 0x196c6c7c3811605 0x2c0c32f4d918cb2 0x364431e845d067e 0xa041dc83729b27))) (q (q (w 0x19a42ed81d70316 0xdce34285dd0cd6 0x8546cac5410bb9 0x3666301851a9b2f) (w 0x1a4a6cdc4931261 0x15642f846c38d86 0x367e49186789b3b 0x367a6d0c5b7100d)) (q (w 0x1fda6d1c5a90822 0xaec3fc4da58b7a 0x36a602d811e9b4f 0x159e2f885b90acd) (w 0x248a6d5c6330ce9 0x66c2f84dad8ab2 0x12b4543865f0ce2 0x1734331892312c2)))))) (q (q (q (q (q (w 0xb7419949618ab6 0x36be5388502950f 0x1ffc5ea8b651005 0x12542dc85bb100a) (w 0x36c640088071016 0x2a4c6d9c6311b5d 0x18cc32b4db592c2 0x15643198ad69b6f)) (q (w 0x36d66da815f1b6e 0x15643278a811485 0x169c5214a819b6a 0x36e631986751b6f) (w 0x36d46dc896102bd 0x36de6db867292c3 0x162c2d384a31b61 0x16ec69885b70be2))) (q (q (w 0x36c42f386789b63 0x1c3c6db86270c62 0x1c3e4b08a811b6a 0x20124b0c38f1005) (w 0xe3c25c4a819306 0x36d620a83429b63 0x14a26dbc1190991 0x141b3447588ea)) (q (w 0x23f26dcc443171e 0x15a247ec6850b1a 0x15a632a81a10702 0x7e26ddc1b10ae9) (w 0x126c3994dbd9216 0x36fe26886788e67 0x24726e0c5550685 0xaa2019c0330062)))) (q (q (q (w 0x17142b24dc385ae 0x22fc3dc4dc58b76 0x126c42248bf8a1e 0x372624d880c9b8f) (w 0xce26e5c2d70cbd 0x33c13a4dcd85aa 0x10626e7c28b0c0a 0x140c6e8c33f0682)) (q (w 0x18426e9cbe3149a 0xa2c1544dd58836 0x122c1bd83429baf 0x140c51584bf09b6) (w 0x376607480089457 0x2b626edc9030cd5 0xcca6eec48b06f6 0x31c13a4ddf8446))) (q (q (w 0xaa26f0c2ad0552 0x139c53c4de38402 0x2e3425d4a798682 0x1ca6f2c3dd171b) (w 0x50433c804d07a2 0x105c6964de78276 0xdec32f4de9880e 0x71c58d4deb8916)) (q (w 0x2e7258dc2f905f6 0x137c47d4b9d8462 0x1424250812491f7 0x37be51e850a9bdb) (w 0x37c65388d8b0481 0x17ba6f9c4a51329 0x121459b45ef83ca 0x34fe0668d3e966f))))) (q (q (q (q (w 0x30425f5c68717d5 0x1a145144c11881e 0x1bfe34186fe9453 0x313a50dc6851435) (w 0x3ac6b14c4f89ea 0x1c6e27b871a9ac7 0x2f025e5c37d1795 0x1a0c64b4bc189ee)) (q (w 0x35060ae8d40992f 0x37aa6cbc6891b2d 0x13dc3dd4deb8952 0x33063428cc08f77) (w 0x230a465c68d1195 0x1a0c54f48c38d12 0x1da627b8768953f 0x268257dc68515f5))) (q (q (w 0x12ac62b49a18d0e 0x2cfe3428b3e98af 0x25604a8003012d 0x25e078800501e5) (w 0x30e2078c4f518a1 0x17246ac40f38952 0x2e2e3448b8a89eb 0x341a47cc68711f1)) (q (w 0x13dc4724c518d0e 0x2de63438b7891cb 0x2d92683c6871a71 0x1a345a14b6589f2) (w 0x233e34288ce9687 0x16c269cc4a71aa1 0x26441994d5183c2 0x16c26083ac9ab3)))) (q (q (q (w 0x2cbc31f860a9beb 0x37e60bd8bdc9bef 0x37ee0018005023d 0x211c6fec3171341) (w 0x3806287852a9bff 0xcca701c58f1239 0xb440af4e0585a2 0x2c8a704c2d51c0f)) (q (w 0xd342964e0b9486 0x9d400281829c1b 0x21a41a6888c9c1f 0x384e1b384909c23) (w 0x200270ac0210559 0x5f46c84e179782 0x386e16a815e9c33 0xfdc70ec1510f81))) (q (q (w 0x22342a088a09c3f 0x388e54687a09c43 0xd0422a84190a05 0x185c38c4e25867e) (w 0x38a61de854e9c4f 0x1962715c63b0ce9 0x2be42ee4e2d8bd6 0x150432c880c95f3)) (q (w 0x98c6f14e2f8a7e 0x22242a0889c9bc7 0x22142a088929c63 0x38d616886e09c67) (w 0x38de439861510ed 0x183a71cc38f0af1 0x115c2464e3b8c26 0xf61c2803c9c7b))))))))) (q (q (q (q (q (q (q (q (w 0x2f6a71fc29f05ed 0x31417c4e418466 0x2aae55582f89c87 0xa9a722c15d130a) (w 0x391e00280c50306 0x167c724c4dd0cf1 0x39362cf86789c97 0x3512727c2391409)) (q (w 0x5e428c4e5184d2 0x40450e4e539bee 0xa1e0698286943b 0x18e62d48639182d) (w 0x28f2564cac90c91 0x150469d4e5589da 0x39660a883349caf 0xe9468185b50b11))) (q (q (w 0xfee1fd85969cb7 0x2f5a72ec31b02ad 0x81272fcc1d0326 0x97c0af4e3f9c7e) (w 0x398e22b863c9cc3 0x399644d8615112d 0x399e4c281fd0665 0x140a734c1d5036d)) (q (w 0x39b61cc8e6b9486 0x20c641786151061 0xb74737c2270665 0xbec02d81209ce3) (w 0x143c5794e739972 0x39de2308c089ceb 0x192273cc6051b0d 0x34c0314e7b8a82)))) (q (q (q (w 0x39f6097812d01a2 0x2b4273fc4350c11 0x4642654e81886a 0x3a163098e7e9d07) (w 0x28a2743c3a51615 0x8dc73049cf939e 0x9c1554e898462 0xaaa745c26917ae)) (q (w 0x3a3601381771cc2 0x22747c4a701dd 0x3a4601080c500a6 0x3612749c28f0c15) (w 0x134c3ee4d8582ba 0x1b9c69f86769d2b 0x124c1bc8a309d2f 0x23446a04379891a))) (q (q (w 0x358c6ec4a318386 0x3a6625f843e9bb3 0xf2c6a18c4d0c75 0x13062608e72989b) (w 0x3852540ca810bf5 0xdf432f4e158046 0xd641f84e9b86fe 0x9a412f863c9d3b)) (q (w 0x31340f28d429d3f 0x3a8e10b87c09d43 0xaaa752c389099d 0x5f41544ea781d2) (w 0xab40bc8e609d53 0x2afc37f4eab8556 0x2d143364ead8d06 0x22cc3a387a5096e))))) (q (q (q (q (w 0x15042954b4591aa 0xe3c3ff4eaf9306 0x31e46e54eb1900e 0x1ffa75ac55b1d67) (w 0x17044034eb7869a 0x3aee2df88069d73 0x3af632c8c770cbd 0x18542a08cd70cd5)) (q (w 0x198266bc58d0d0a 0x38c45a466189fa 0xa6245ac2c10936 0x376c2fd4ebf84a6) (w 0x30061698c009bb7 0x2092760c1bd1971 0x236a761c85f02d6 0x19624e9c1b113a6))) (q (q (w 0x17b619986750bda 0x143c6dd87850bf5 0x30142f6478584a6 0x17b6199823313ae) (w 0x21e2602c6270cb1 0x31ac2f64ec58a1e 0x36ec375829698d7 0x1bae129850f02d6)) (q (w 0x17c2763cab30bd9 0x17b433a86511b46 0x17b66358ec70466 0x31ae41081b11055) (w 0x50409d804d00e5 0x368e08487dc80e7 0x2092763c4f70ffd 0x33ea6afc82b1abe)))) (q (q (q (w 0x202c0b581f5114a 0x242c1ef48a5900a 0x6c4403490b83ee 0x33e667c86809d93) (w 0x228a668c43519a1 0x228a765c37b0702 0x3772766c37706fa 0x14cc06380090746)) (q (w 0x2a3474088a30c1a 0x3b2c1a18c4108c2 0x132451b8cd10eca 0x1a143dc4ecf886a) (w 0x7d40218ce09da3 0x27a46cb4ce183f2 0x184c53949e9842a 0x1d5c32488e30a56))) (q (q (w 0x2e62539c8a9121a 0x8541964ed384ca 0x3b5e74682ac9dab 0x16d276cc2510539) (w 0xb4c07645b587a2 0x33d276dc0070006 0x12c68f4cf58846 0x1f0c4294edd80aa)) (q (w 0x5ac4424a199432 0x3b7e0fc88db1056 0x3b8644a870310a1 0x2262771c19b047d) (w 0x36ea772c68d0d16 0xaf459a4ee78b1a 0x3ba61158336966b 0x1832775c1c111a1)))))) (q (q (q (q (q (w 0x31c2464eed84d2 0x29942c281ce9ddf 0x26a60ae89a89de3 0x3bce34283f7164d) (w 0x192237ec6fd0971 0x1c743c848c19182 0x3bde02181ba9deb 0x57a77ccad3087d)) (q (w 0x188a114c2250452 0x7e2141c2831dea 0x3782311c1f51dee 0x18846ad4ef58be6) (w 0x3c0b94ef78c2a 0x5c20b9c1f503ee 0x5d40af40138026 0x3bee088800882e3))) (q (q (w 0x3bf62ee86430cd5 0x3bfe34986c502e5 0x15d2780c16b0a55 0x154c32c4f0393f2) (w 0x16347818ed09e0b 0x24c41d089109e0f 0x3c2e204850a9e13 0x142c28384e91b15)) (q (w 0x3c3e1108d3a9e1b 0x3c463088b2f087d 0x3c4e337856f0971 0x2d5620d861316a9) (w 0x196a613c341184d 0x36fa78ac62b05b6 0x78c09b4dbf8b16 0x23062a088c09e2f)))) (q (q (q (w 0x189278cc1250a05 0x1b143494625889a 0x2f3e3098bce8d8b 0x141a78dc4dd1221) (w 0x50278ecbbb0956 0x189c33b4f1f88be 0x3c8e12986f69e43 0x3c96199828f0ced)) (q (w 0x2de2793c6891cf5 0xdc42a84f29842a 0x1772795c52b0a5e 0x2cf45214f2d8b1a) (w 0x136c5214f2f9e16 0x5447858d1b1e63 0x53c26f8d1a9e17 0x3cd6160829a9e67))) (q (q (w 0x57c79bc2db0669 0x282e0d88a0a9e73 0x31f255ac0db1569 0x290c4844f3b8422) (w 0x3cfe521850a9e7b 0x3d0627484ed024a 0x290a7a1c2171451 0x3d16284850b09da)) (q (w 0x18962fd86250bfd 0x1a6c36087910a22 0x145c4fa45118d26 0x3d1e4a586768a2f) (w 0x9ba7a4c1a903e9 0x18b433b4f4b819e 0x17741ba854e9e9b 0x153e0eb81db0bbe))))) (q (q (q (q (w 0x19e27a7c4171675 0x5446564f5189de 0x3d5649185069ea7 0x14f27abc6530a0d) (w 0x36d27acc5bf0a3a 0x6c4175440f881e 0xbac05b88e09b6b 0x143c78348e185de)) (q (w 0x36441458d929e0f 0x3d7614786749eb7 0x30927afc50f0bfd 0x30963638c050702) (w 0x18cc2b283810cb5 0x18cc1e54f618546 0x2e627b2c15d1ec7 0x2e142ce4f6784c6))) (q (q (w 0x3da61da859c970b 0x18927b5c2150f61 0x33bc34d82570f22 0x3d8e7b1815e9edb) (w 0x15e2466c5411199 0x3dbe2878abb13fe 0x3dc634d87611e55 0x19aa59dc4df1675)) (q (w 0x1e4c6ca4a5994b2 0x27f23c9c68b0a82 0x290c78c49fd871e 0x3c627b9cc270c62) (w 0x290c2834f759852 0x3de620989229eef 0x19e4318857d176d 0x3dcc5484f7b9522)))) (q (q (q (w 0x13a45388f449ee7 0x1fc430a87f49efb 0x279610989e48fe3 0x2ec27bfc4230bf9) (w 0x1b8c12e4bb1838e 0x13c09f425d8dca 0xd344ef4f8185f6 0x181430381cc9f07)) (q (w 0xccc0ee82fa9f0b 0x3e262308e9e9f0f 0x287a645c2bb1915 0x189c3d04a1f8576) (w 0x189c549815e9f17 0x13444f585fc9f1b 0x1c0e78cb89f1f 0xd3445f4f9184e6))) (q (q (w 0x2aae55582f69f27 0x272e10980811395 0x160e02e85831735 0x2e6e42480810f91) (w 0x202c4028f93100d 0x1fbc18b889a9f27 0x3e5e02981209f2b 0x36f60b58dbd1a69)) (q (w 0x1f927ccc2470ded 0x37827cdc85d0212 0xac41564f9d82f2 0x3e7e0fc832f02c2) (w 0x20343fc82bd16b1 0x3e862a9865e96b3 0x2b9a7d1ce8b0011 0x140904fa59cc2))))))) (q (q (q (q (q (q (w 0x234c7ca4fa78006 0x398417c4fa98656 0x3eb6145815e9f57 0x3ebe3f983171141) (w 0x49e0018005024d 0x196a037c06f0271 0x276444941398c62 0x1a2c10a8b3493b3)) (q (w 0x325664a85e09f63 0x3daa4ddc9bb0539 0x3a7c32d4f6b8d1a 0x435c810e9f67) (w 0x1ae60b58804821f 0x38327dac62b0cb5 0x99417c4fb782d6 0x21842c688629f73))) (q (q (w 0x209415e88669f77 0x3efe27286789f7b 0x182430580cf11e9 0x42c086869691eb) (w 0x3f0e03c83f09f83 0x1c427e2c62b0cb1 0x1be4178441d883a 0x246433446f98bfe)) (q (w 0x3f1e0b58e009233 0x224a594cb291899 0x3f26442888f1cf6 0x20227e5c15d0795) (w 0x18042474ea39d46 0x250c75181f8891f 0x21040d8888e9f9b 0x56c0ae82409f9f)))) (q (q (q (w 0x203c46788089fa3 0x33cc4204fd38ff6 0x8c411b8e0699e7 0x57a7eac337066a) (w 0xb4c62d4fd78462 0x241e16a89069fb3 0x3f6e42e80810f9d 0x3f764348fbb0cdd)) (q (w 0x4dc09e846301b1 0x1b1c1c08dc4826f 0x3145a4413d980a 0x9a474582ab01de) (w 0x18e60ae86389fbf 0x2b9a7f0c0211511 0x13846364fe39d12 0x4642728db705f2))) (q (q (w 0x124c0158a2489c3 0x32945844c6d855a 0x196425485649b6f 0xcca7f2c2d71646) (w 0x3f9e0e2858903ca 0x1c40f383a90b11 0xcc478b407183be 0x1a6034813e9e2f)) (q (w 0x2bd27f4c14b195d 0x1462729c15b1ca6 0xb5c7288feb8a76 0x3fb613482ab1512) (w 0x3f962df85b71fc9 0x225a7f7c389098d 0x22527f8c89b153e 0x22627f9c8470362))))) (q (q (q (q (w 0x222c44989d91e0e 0x33b2783c8a1113a 0x3fd65698bdd0056 0x56c7ce4ff78922) (w 0xb5c7208fa49f3b 0x391612f8e449ff3 0x2f9a7f8cff11131 0x3acc2b2833f0702)) (q (w 0x2f9e16b8ae704be 0x3ad616a815b1d69 0x305a1b0c3610921 0x12fc7d34ffb8c26) (w 0x31cc1e54ffd826a 0x1b1c59b860898e7 0x64c1994fff8c4e 0x400e1548ae72003))) (q (q (w 0x18ec2d68457154d 0x9d2802c6770cf2 0x3f965738fe50516 0x38f64f98e3d0c75) (w 0x3e8a803c9f30ced 0x2a6c0af8ad305aa 0x172c60585851ece 0x234413482f900b2)) (q (w 0xcdc7fe80089f47 0xde433b4ffd8cf2 0x8dc7f14e3d9c7a 0xab40c98e609fc7) (w 0x57a804c3330556 0x2372805cae704c6 0x40360f58ea31a5a 0x402a807cda305d9)))) (q (q (q (w 0x402e0f58cfd13ae 0x3ff2808ceb51ff1 0xbe40ee81e1019a 0x9a477588d11536) (w 0x3ff60f282409dd7 0x372a64acc950bbd 0x3f445ed50138aa6 0x85c3bd8d3aa02b)) (q (w 0x364e6c98de0a02f 0x378280cc02b0305 0x348a707cae71c1e 0x406e44b888f1cca) (w 0x34826b3c58d1acd 0x223444488850c2a 0x39140af4d21910e 0x9a42df8951203b))) (q (q (w 0x1ed280fcbd702f2 0x33f47d250218b1a 0x408e1d180089f4b 0x3aca812ca1b10f9) (w 0x261c7a15027a02a 0x1fb44fe87e49e87 0x14ec6a250298fd2 0x204433502b855e)) (q (w 0xf046fa502d8fb2 0xf60d1803c9beb 0x28620d1c1e70b69 0x13e469a41e783d6) (w 0x286627b8d5c8b6b 0x18e269ac68d1e1d 0x31c7214d5d8bda 0x40be12f82f89e1f)))))) (q (q (q (q (q (w 0x3652469c68d11a5 0x17b475a4d958d12 0x40c627386769d6b 0x391a712c4531c49) (w 0x1a344f44e478196 0x153e0aa854e93d3 0xbea759c2d71d65 0x143c66b44c18982)) (q (w 0x13e627c8f9299af 0x39f264ac6831929 0x1a345e34e7d828a 0x13de27b8db0978f) (w 0x2fe26d8c62d2061 0x1a2c4f2437d86fa 0x2fe61688e6693cb 0x2c9a59ac68b1669))) (q (q (w 0x406c4434b278d0a 0x7945944e679132 0x21f27c9ce451a86 0x3f44702501b9b2a) (w 0x40ce0ee81cea063 0xcd26e6c2371b99 0xb3c1fd503585a2 0x17742f086210c3e)) (q (w 0x17c2167c6470c9a 0x14a410383f30a7e 0x2041a688db0b6a 0x1c8e39185b487f7) (w 0x19ac26b84d518f5 0x1f742c68b8b058e 0x20242a58807101e 0x1e0c45c86470322)))) (q (q (q (w 0x31ee45987950f4a 0x202446185bf1009 0x20344058c7b0f06 0x13e263dc80d1b02) (w 0x16ec15487ff02c2 0x20144c185fb048e 0xac42dc87b7132e 0x31ec3c185b71172)) (q (w 0x2034400849b1016 0x171440244f9829e 0x3bcc6ca87ff18f7 0x1f044048ea30b1a) (w 0x3ade75b8804a06f 0x40dc2dc90398b76 0x16fc2e08eb6a06f 0x239a81bd037100e))) (q (q (w 0x1324155860d09b2 0xbac0808803048e 0x6c44c78cbd061e 0x203c4038fed0ff6) (w 0x3a8c2a082ce91cf 0x16fc2db88051012 0x11e406d841b11ce 0x1dd43ca903708fe)) (q (w 0x1a04459873b0d4a 0x126c3e0880f11aa 0x13e440087dd101a 0xcca473c151029e) (w 0x28467c98a911422 0x6c456385f70af1 0x4041c48a110ff6 0x106c26e84c9098a))))) (q (q (q (q (w 0x7ac627847b1006 0x1cec4598795101a 0x201c3dc89f911aa 0x2a444014a119016) (w 0x17fc2fd84230c26 0x15d40d382f7048e 0x1ffc70f85de997b 0x16e42e28ea31012)) (q (w 0x162c65e8983100a 0x5440f58e451a86 0x1ffa7c9c8071016 0x1f0475185bb07f6) (w 0x2fec1a58e2687f7 0x1c841cb842301e2 0x7dc040807b0d32 0x36ec2c583b507f6))) (q (q (w 0x126c3e089831ede 0x235439d872b1002 0x27e445e86811286 0x201c0d8880b0f72) (w 0x16e42e2900c80f7 0x1fec03d880501e3 0x22cc3ba81511f26 0x1ee44fc86811286)) (q (w 0x37c40387b7132e 0x203424d8a1101c2 0x365203dc80111ce 0x3a8c4048d430b16) (w 0x1dec40681eb2062 0x5442df88050b6e 0xd2e2e087fe81c3 0x1ee47380e100f5)))) (q (q (q (w 0x17143cf8d2d19a9 0x35b428c8a511d46 0x184c4a88eeb0562 0x69c02c8d4b039e) (w 0x7ac13488d105f2 0x19cc26e87a081c3 0x230c2c58613161e 0x284675188091b2a)) (q (w 0xb5445c8ffb02bd 0x3d9c508900b0562 0x1dd424d8519100a 0x20340a8807b1166) (w 0x250c07888e71002 0x200440380e10d02 0x239c03d8151101a 0x387c3918d3a80f7))) (q (q (w 0x20243ff8d2d0a82 0x16dc2e088051d46 0x5443e0807b0b7e 0x281203dc801101a) (w 0xbec6c681e11652 0xf9c55340e19a86 0x280c5758503098a 0x137408d8a9113e6)) (q (w 0x3c672280e11a86 0x18ec2818c2f1ba1 0x1c8e26e8a9113e6 0x3147758feb055d) (w 0x78433c84dd0242 0x234417c8059039e 0x9ac6d448e784d2 0x281630884c9098a)))))))) (q (q (q (q (q (q (q (w 0x3ae2508c2d71fbd 0x34ec2ee87ff0b1a 0x2c3e40787c11d46 0x2022562c4d11589) (w 0x14fc3dc8987161e 0xb5c0f59011204e 0xfea594c07b02a2 0x6c46dd8c590b16)) (q (w 0x364a1fdc8071306 0xfec2db8c2fa02a 0x1ca445e89f9061e 0x1fec40287dd125a) (w 0x2ca43dc8681101e 0x5440a782d703d6 0x14fc79643fb80f6 0x7ac8138ea31012))) (q (q (w 0x201c2dc880f05ae 0x5442df87b9130e 0xfee40083fb00f6 0x32f4401858b1c91) (w 0x2fec4fc89970846 0x31cc30987b90f6e 0x2ca640588071306 0x1ffc6968e1f1209)) (q (w 0x20241998b290b82 0x1704696490582a2 0x6c4496880703f2 0x1fec0b08cf90f72) (w 0x201475189051bc2 0x7ac0a890311002 0x309c6868678920b 0xb5c4824b2989ba)))) (q (q (q (w 0x24161fd807b0bda 0x1ca466a856f07bd 0x1ee434087750bbe 0x201c3ff88b31c3e) (w 0x17141038d2d1012 0x17b40a882d70666 0xfec03d89050b7e 0x24164eb8ae687f7)) (q (w 0xbac62c82471d46 0x201c3fd81b1061e 0x1a04352880f0fba 0x16d24ebc2d703d6) (w 0x1ffc7688e1f0e52 0x200440788051012 0x275c2db85c11a5a 0xfec5088151029e))) (q (q (w 0x16e475149d780f6 0x1fec0d8830f18b2 0x1a0440787dd100e 0x53c16b89d70b7e) (w 0x1ec1fd8a1102a2 0x1b1c27e8f2093af 0x1ec16b83fb13ae 0x16343bd8d9480f7)) (q (w 0x25d481a815e87f7 0xbd24ebc9070ef7 0x12ba508c101048e 0x106458ac50b162a) (w 0x273c5c54cbd94ee 0x29242e083a8939f 0x389e24d88b89ba3 0x3882796c4d914e1))))) (q (q (q (q (w 0x141a7c9caef153e 0x3ab278fc4e91e3e 0x3a56401880b1d2a 0x202c407849b153d) (w 0xcd4158880d1002 0x23245db4fdf80f6 0x6747594feb8a12 0x30fc7ef4eb382b6)) (q (w 0xd3443c4fdf80f6 0x14227f6c47f189e 0xcd249ec923127a 0x398417b4ffb80f6) (w 0x350c75085a31b1a 0x40468038506a017 0x18ec0af8d4118e5 0xb5419b901109ce))) (q (q (w 0x1ec7ef90351ff6 0x3fee4ba815e9fbf 0x40d47ef8907920e 0x3f7e03d8c3f00f6) (w 0x382253ec07b14f9 0x1b2a704c8d103ba 0x28a42bb81730762 0x24720b9c58d0362)) (q (w 0x187c2a6854b07f2 0x29441678b270c42 0x21046e387c7107e 0x1dd441c8845108e) (w 0x5ca167c8b30f2a 0x15342a0854b0c3e 0x1dd457788b91c42 0x24b455d89ff1166)))) (q (q (q (w 0x371e24d86cb8f72 0x222c2c685231dcd 0x6c467c8dc71142 0x2aec4ff88b30eea) (w 0x221424d89b08a47 0x3652291c5231126 0x21d4436886f0b1a 0x22cc3ba852310ee)) (q (w 0x23a41858d5a8a47 0x203c185c58d1dce 0x27fc45987a50eea 0x40b2474c51f1576) (w 0x24b446d88e90b8a 0xfe437248e98f72 0x15342a58157192a 0x294457786210c3e))) (q (q (w 0x225443787d30936 0xa4c29188e91126 0x202445987950eea 0xfdc64a42cf859e) (w 0x188430f87d110be 0x1dd457788b90a82 0x148e5778e211166 0x1f344368e5710b5)) (q (w 0x22cc3ba85230936 0x1f361fb85b48a47 0x1f64445902d10ce 0x1ee4394852310ea) (w 0x16d41fa891c8a47 0x1ca42a486210c3e 0x2043dc8aef1172 0x1f5444388630936)))))) (q (q (q (q (q (w 0x148c44c889b10e2 0x16fc2e08cbd06d6 0x381c0e88231059e 0xac470482070be6) (w 0x29f403d8337066a 0xfdc46742cf9fbe 0x29f43bd82ce87eb 0x42466042cf80f6)) (q (w 0x142c1c180aa8a47 0x55c26b86e48157 0x126c43743839926 0x23444db83368ef7) (w 0x389c42248e9a06a 0x31cc30982b11072 0x3f7c53e88e9066e 0x32f603d82cf066a))) (q (q (w 0x248424a88b91019 0x184c15881eb0b96 0xb3c19a833718e6 0x34b446d4d5b80f6) (w 0x22e26e3c7b9125a 0x8c46e388930ef6 0x32f46ad85c502be 0xcd41588a7d206a)) (q (w 0xcdc6398613040e 0x21e265ec2cf00f6 0x217a6adc7eb0212 0x342e43188671a16) (w 0x222c3ec902d0f99 0x29466858a511132 0x21d44388e7b10d9 0x1ee43ca872914a2)))) (q (q (q (w 0x90461686131166 0x1374284487583d6 0xac47eb887494a3 0x1ec81a8335066e) (w 0xb3c65e85bf0b82 0x1ec81a890714fa 0xb3e11387f680f7 0x1e666ca87991161)) (q (w 0x271a43ac2670011 0x31415349078a1e 0xbe40fe81c70242 0x3e4c71849c785ee) (w 0x18544054a7d95de 0xc3c6904cbd901e 0x126c43b4d0b911a 0x38262e387f69b8f))) (q (q (w 0x126c3f3830f1071 0x20e603d8da48fcf 0xcd2713c07b0fed 0x13e403d87f71c6a) (w 0x29f653e8ff09caf 0x13e627c8e57066d 0x395e6fb8bf917ad 0x9a43fb8a651ca2)) (q (w 0x3f7e37087f69f27 0x1fdc1988de30dc1 0x286a6f1c07b09f2 0x1f9c562c8fd158a) (w 0x15043bd8dc7092a 0x2014404880d1362 0xac40a788b30f4a 0x3e4c3fb85c30666))))) (q (q (q (q (w 0x171c27c8de300f6 0x23ca27cc07b0fee 0x38d419b477b969e 0x1ec3fb87e7866a) (w 0x394c57344f989f2 0x14641348e510b7a 0x20e427c4dc78b6e 0x20e63ba8b0e89f3)) (q (w 0x201440783fb100d 0x81c1fdc80d1012 0x1241408e689bc7 0x15d43358649030e) (w 0x2534454852b0ae6 0x1ddc3bc87531316 0x143c30a85dd0eea 0x206c40b85410b1a))) (q (q (w 0x206440e881f102a 0x137c5e583428eef 0x29d4285850709d2 0xfec0a88ea29ca7) (w 0x3e4e2a0880487f7 0x3e4c2ee8d670c91 0x3e4e45987950eea 0x2bcc29580170675)) (q (w 0x12742f08d3b07f2 0x38843ed850f093e 0x3e4c44f8895111a 0x1edc3ab88b30eea) (w 0x22cc2a0883887f3 0x20e64048805101a 0x3fc619a8f9382a2 0x20344028541161d)))) (q (q (q (w 0x3f5441c50279012 0xcda7f8cff10662 0x191a7f8cff11f26 0x22a4050864901f2) (w 0x34ec3bf87790d5a 0x3fc43fb40f987ee 0x14647228df69fe3 0x97c0b8503784d2)) (q (w 0x40ee6ef82ab055a 0x376a07cc54101f1 0x201281ec6150a1e 0x584757c8091d5e) (w 0x1b8412f903f8552 0x203419987b70eae 0x32dc04950419fe2 0xbec17b80530542))) (q (q (w 0x38fc0a881bd0b92 0x125427c86e1066e 0xb540af81bd14fa 0x3fc482082b105a2) (w 0x2d7e1a28b5e8127 0x395a049c0931019 0x14640498e5104d2 0x1fda049cff10b86)) (q (w 0x383a1fdc33907f6 0xfea65bcde10326 0x342c3f543fb9bc6 0x360c6ca4d0b907a) (w 0x1e943ba814f1a16 0x185c19d4de39166 0x399c6f1880e8c2f 0x81c1238abb138a))))))) (q (q (q (q (q (q (w 0x1edc3ab903f0126 0x17244334de3866a 0x224c3ec8ef31caf 0x8ac6f188a11132) (w 0xfee19983fb040e 0x57c11883f91011 0xac427c846914fa 0xfec10382d505a2)) (q (w 0xfe471a8f0687f3 0x394a1fcc3fb0126 0xc3c3f84de3829e 0xfcc285814f158a) (w 0x359c44888430bb6 0x12543d287750c2a 0x22cc3ca864914fa 0x1fc43c1889e8fe3))) (q (q (w 0x22cc3ca85410c92 0x1fc61fd82b10126 0x22cc3d28de31a15 0x135c3da4843892a) (w 0x378c55187ef0b26 0x2104324849d049a 0x226c732888f1cce 0x74442187f1112e)) (q (w 0x1e544e2849502be 0x13e44598abb14fa 0xb5416882b10126 0x186c48e459387f6) (w 0x324c33583b308a2 0x53c19b47f1861e 0x150c3f887f31087 0x744287858d0a8a)))) (q (q (q (w 0x3b444fc88b30f4a 0x14a41eb8e5694fb 0x27e42b98a7d11fa 0x3b442c6850f117a) (w 0x21144498f0702be 0x227445088991116 0xb4416a83f90b26 0x36521fcc09307f6)) (q (w 0x1f6a1fdc58d18ea 0xfec403459382a2 0x20144598775101e 0x19ac742887887f7) (w 0x22761878c9309a6 0x17821fdc3fb1011 0x1dd42a089b11aee 0x5540b94a7d9166))) (q (q (w 0x1b2c185849f093a 0x29f4446883d110a 0x250c3ba87a513fe 0x1fdc34088b31576) (w 0x17cc04982930dc2 0x81c16882b107f2 0x19a20aac3fb0662 0x1fea185c61f09aa)) (q (w 0x53c65f44d58126 0xfcc2858495158a 0x26c447e87a5092a 0xfec15884d51166) (w 0xfee40788070a82 0x1e9444e88430fd5 0x20f4442858d1166 0x146427c83fb111a))))) (q (q (q (q (w 0x20240aa83f90126 0x3f4465b4155901a 0x409a1fdc33307f3 0x3b444c384d582a2) (w 0x1fdc19a88090d97 0x210e40781550b86 0x19242f08f3b0bb5 0x1344756489d8a82)) (q (w 0x142c1f9889c94fb 0x125424f87750f2a 0x20f444ec9b11166 0x31f41c14ac58562) (w 0x15342a5861f0c42 0x22cc3d28aef1172 0x31f41088c948707 0x13443368c930c42))) (q (q (w 0x1274285850707e6 0x7441c18495093e 0x22743f5815f061e 0x3b4445989870f4a) (w 0x22762168ad88707 0x12946be8ecd0a15 0x28b451e8ad8992b 0xe0c5624d0b886a)) (q (w 0xb5416882b10d96 0x5542e187f71086 0x24e40788090126 0x14221b9c59706e5) (w 0x17841f9850b1caa 0x81c2a08ed1130e 0x53c40488050672 0x57c7f488388707)))) (q (q (q (w 0x24c1c182d105aa 0x5542e187f709f2 0x1ffa049c80d101e 0x201c75187c11de6) (w 0xe0e7c3815e82ab 0xfd2365c155101d 0xb547ce43f5842e 0x17140aa87f69073)) (q (w 0x13120aac5bf02a2 0xfdc7e94843886a 0x201c75187c10ffe 0x134c2914ac59a5a) (w 0x1fec40387dd1006 0x20240aa80928a47 0x55604985c7101e 0xcd26b3ce95101d))) (q (q (w 0x1b2c4044d7782aa 0x24c2df85c50fee 0x378e657815e8d97 0xb5416881550d96) (w 0x28f453441559aee 0x359a206c40d1b16 0x203c3fd87dd061e 0x29a629188088d97)) (q (w 0x171c0aa4d77901e 0x2b1440440938126 0x2b165d2834282ab 0xbd413d811d1acd) (w 0x22fc01f81c119de 0x2b4407483450012 0x12540e8848d0916 0xb4416a88b902be)))))) (q (q (q (q (q (w 0x2ec20d89050562 0x260c2fd85f9048e 0x2014403880b0f06 0x16dc3fb8abb138a) (w 0x275c0a7809309f2 0x106c7f742f58126 0x2fec2bc89058202 0x1a9428781b1131e)) (q (w 0x29f455d89ff0d02 0x1f7440386cb061e 0x1fdc30a87fb100a 0x16dc407814f1016) (w 0x24a17ac2f50126 0x16e440682f513ae 0x368c55e42f58126 0x201c401830f0362))) (q (q (w 0x1b2e3fd87dd101e 0x10d45028a8d1611 0x16dc28c86cb14fb 0x24c6e387f709f2) (w 0x24c4eb814f05ea 0x24c2de80930b72 0xa8474b8e3c8127 0xccc2d68d8d05ee)) (q (w 0x31346a18ea102b2 0x405a17ace4501c2 0x20143e087ff1c5e 0x406c44044f99012) (w 0x13e43fb46cb90f2 0x28f456c833f0c76 0x168417b82fb1d2e 0x3f8c8188d430afe)))) (q (q (q (w 0x389c17a85c10662 0x381470d44f98126 0x350427c8ba58666 0x13e60498e2705ea) (w 0x40d419a82d52015 0x13e604984f9066e 0x14646b3ceeb039d 0x3e8c17c80590b82)) (q (w 0x24c27c826911a2 0x57c1688fa489f3 0x359a6e3ce4f0c72 0x234428c82f900b2) (w 0x13e46e385b704d2 0x7fc4c244f98126 0x304c33c4d679d42 0x2ca426e8bd51b8f))) (q (q (w 0x314501814f138e 0xbe45fc8637054e 0x89c7508c731cc2 0x24c27c83310446) (w 0x48426e9004854f 0x38fc02985c9029e 0x57c0708d8d1d82 0xccc70282d51a86)) (q (w 0xa9e27c8093054e 0x38fc1508e971445 0x350c0708d8d05ee 0x359c1998e0505aa) (w 0x3a82070c5c30b92 0xa9c19b89c7a06a 0x24c27c85c301c2 0x6f457a815e81c3))))) (q (q (q (q (w 0x234428c8b990406 0x16f407085c304d2 0xfe2070c09309f2 0x201a153c33102a2) (w 0x18ec63943f991ba 0x24c15389c689f3 0xfa428149c781c2 0x115c2738a238916)) (q (w 0x248a57ac9f30c76 0x2a4433b84fd1872 0x3814594c5cb15ea 0x271c3fb807b0126) (w 0x2e924e3c9c7066e 0x3844e38d41054e 0x386c19a42a78126 0x35041538ba5a06a))) (q (q (w 0x367a153c093138e 0x3654245858b06ae 0x20144618987092a 0x172c3dc8809101a) (w 0xccc1038c730c26 0x271e3fb809300f6 0x2b9a502c4dd1409 0x18144e34b47968e)) (q (w 0xa9c1998c73168e 0x289c49149c78126 0x2fe630586770542 0x202440688c11009) (w 0x281621a8a049183 0x230630982b11181 0xfb42d6806b07a5 0x288409289230012)))) (q (q (q (w 0x57c5138a3f0926 0x1ae150826b0c0a 0x172c4e388c117f1 0xa9c3fb807b0a32) (w 0x17c54b43ed8126 0x15f40c98077055a 0x90409184eb0afe 0x30b454886770cea)) (q (w 0x3e43ff40778666 0x202440688050f82 0x1dc3098d2d01f3 0x9ac0a78151012a) (w 0x24c1998207168e 0x1ec1f685c10286 0x1de15380e10fee 0x2566968ea301f1))) (q (q (w 0xb540a88d290c26 0xfb42e0807705a2 0x1de0a180930fee 0x5143e040f9866a) (w 0x3f5c04a48c18fba 0x362c7fe49c78fee 0x2a5e27786790a12 0x271c6b3cfd71181)) (q (w 0x34a4309862d152e 0xfb42e09035066e 0xa9c03b80f905aa 0x184c63940778126) (w 0xccc3db88a91162 0x20346c088051012 0x26c440240f98126 0x20346c08809101a)))))))))) (q (q (q (q (q (q (w 0x1dc2e180f90562 0x19e42c5879881f3 0x372440042a78c26 0x271e6d1880287db) (w 0xac43098ddf0795 0x201440689b11186 0x2a5e04980770b86 0x2bca694c0e10ff5)) (q (w 0x1ffc6d1838f171a 0x2e3640388031306 0xfcc70dca090bb5 0x17245c684dd0a06) (w 0x1ee43a38757130e 0x150469488d50f6e 0x170c54b8495029e 0x2034049807701f2))) (q (q (w 0xfdc6f24b8d900a 0x200c3ff8da3071e 0x1cac3a388070f82 0x172424a87fb11aa) (w 0x2a5c5c68a050b86 0x1464070814f02a2 0x24c03b80f90b86 0x1de40480770fce)) (q (w 0xc2416380d30d7d 0xed45c28619049a 0x83c0d88dbb0af2 0x201c3e089830416) (w 0x34b41fc87dd1016 0x1fdc2e686630b76 0x27fc2db8151029e 0x250c3fd8805101a)))) (q (q (q (w 0x13da07cc6811576 0x200c4fe81091b7e 0x201c3ff87fb0fba 0x235455d874713fe) (w 0x3e450285bb029e 0x1ec2db8519029e 0x3843fb80770126 0x1dc2de807713ae)) (q (w 0x3a8416a88e880ef 0x38681a8337066a 0x16fc47382f51c4d 0x3e60a7809300ee) (w 0x201c3fb86d92019 0x1dc2df85c50417 0x124a07cc0f902a2 0x131429c805b1532))) (q (q (w 0x10d426e8a050992 0xb1e2779010841f 0x17140af8caf0415 0x3e407090351072) (w 0x82e04980770b7e 0x242a184cdcd1bc5 0x3a8c40183f7071e 0x34b440487ff0f82)) (q (w 0x83c40381b10d7f 0x3843fb807b0ff6 0x1dc2e285bf01f2 0x19e203dc0930416) (w 0x13bc28483370bde 0x384184807a81c3 0x1dc2df80f9206a 0x16e403b85c70126))))) (q (q (q (q (w 0x99c753407780ee 0x9ec0c28e6880f7 0x17ec29585750092 0x1634287898d0cd6) (w 0x1d4c2a08777102e 0x25343ca87b31316 0x185440a88b10f2e 0x3e640c881d1036)) (q (w 0x2c6a105c34515e5 0xbda184c0ef018a 0x7f673082a903fa 0x255a36cc26b1d4d) (w 0xb345a1477781d2 0x60e0cb81828fcf 0x37da0cbcd3303e9 0x9a455b8519205e))) (q (q (w 0x9a449f8a88902b 0x4740e582fa902f 0xabc0678bdc9037 0x99c49f8bfc903b) (w 0xbec0e08faa91d3 0xbec0d38cf89217 0x255e43a82f8927f 0x234a54bc70d11a5)) (q (w 0x60c0544ab7859a 0x149c1f141839572 0x13942644b1b83f6 0x2ff64768366971b) (w 0x3032694c37706cd 0x2c944c94c0d84d6 0xcfc2298e129327 0x108c7af4dcd8886)))) (q (q (q (w 0x37366e68a249bcb 0x384e1358ad30c21 0x3422713c5b710a1 0x255a717c05d000e) (w 0x38bc17d4e359912 0x281c44a4e2f92ae 0x281e446889f1fe6 0x33b257bc0cf15ed)) (q (w 0xa2c33b4e3d95a6 0x205640a80089ca7 0x297a72bcd471091 0x3343084e698b7a) (w 0x13dc3ff4e858196 0x143c71c4e95900e 0x1076212841c9d43 0x3752753c24d19dd))) (q (q (w 0x129c5f04dd5848e 0x3bae2e289309d5b 0x3dcc4074ead9d5a 0x170440381b111f2) (w 0x5343e082130286 0x3ccc3fe84df1a36 0x23e40d88eb89e0f 0x84c7838f21101e)) (q (w 0x1f040a18f330ffa 0x1fdc26f8d1b029a 0x3ae608087fb1bf6 0x2cbc26181251465) (w 0x170428c8611055e 0x172475c4f079d5a 0x4941f84eb99262 0x130c01080291e67)))))) (q (q (q (q (w 0x9a454d8f07165e 0x3ae449885c10a32 0x29646694f079d5a 0xcb4383870b129a) (w 0x85433f83170b1a 0x24c478d8f7494b3 0x20244c18a589e77 0x296640287dd100e)) (q (w 0xb5c5f38eb30665 0x284c0a18a590ffa 0x309c5218f3b101e 0x17043fb85bb1e0e) (w 0x3ae408c89310b92 0x2bac6cf4eb99d5a 0x367e6d783431812 0x124425f842b06ba))) (q (q (w 0x3ac253848d1d02 0x244475ccead1d72 0x115c3a08ade9e0f 0x2a2469f844315c2) (w 0x1244015835d024e 0x3c1c07584a7091a 0x3ab60028ead1d72 0x132a75cc3991485)) (q (w 0xedc0984e6d9cda 0x15dc12d839704fa 0x262c371871f1b6a 0x1a5c00086bb0d4a) (w 0x40c08387af0f4a 0x33040d8858d1436 0x1f743fd8809061e 0x203c5218a130286)))) (q (q (q (w 0x134426e84db09be 0x17cc54781251cda 0x24c41ea84b10016 0xb5c7858c2e8003) (w 0x132c1f38502820f 0x1ff452c84df0263 0x284c4078143020e 0x46138a431e76)) (q (w 0x170428c85bb100e 0x17243fb8ead0526 0x16344cc40019262 0x212dc67f1dce) (w 0x232a000c9310b8a 0x202428187c107e6 0x296426f814d0ff6 0x201c3fb81070ffa))) (q (w 0x290c5098143101e 0x2f9c3fe427d9262 0x2f8c1a18a590abe 0x203c09884d909be) (w 0x290c5098f3b0286 0x16ec3fb8b49184e 0x24c42e285c90b82 0xcead0002))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9187464954685777043551),(9,10847144907794660253719),(12,130868802688602808906743815),(25,3099395306545140080649),(26,62870636635062723996123271),(30,15637487750),(49,15717511525130361974661126),(52,8117346601489736564875),(53,344406467860518550058497633237969673805992),(55,66498483964537087903039633),(56,581900130816645208529855160458),(57,66498447125093785481150608),(59,1116998822741934174),(61,968376736571383955),(63,100949106390483070995275783),(73,9298276011972355948638),(74,5030631862445306582659138649972768),(75,14362787991),(83,435806883542358030672054009992),(85,7674638260567306018956),(87,111225898316026438285271081),(94,126033542186047456325828627),(112,1139539361538506909),(120,42041866003513379350057326778045096110),(121,9187568539678377894089),(124,2810231495336859317013295766435453736554283054),(130,85837127803408787548905491),(131,343046002986612181501502194509860524449966),(135,2139948428184489377798),(137,66499000698551131796357178),(145,119859250954395),(146,14228791503),(147,119859250946183),(152,990912329041961114),(155,6641548528797816602764),(156,1139547609419653304),(158,9335174031208804188328),(170,76171182126832593577050159),(171,222104838832168),(179,13208413748962376736809),(184,824257699600760999),(185,275403362341466700853890314268722080336439429663416360),(192,574474002033400409435051335854),(193,569515288634114005683500318854),(203,11142698173774585741350),(209,138554573168781),(218,13355924648406880313355),(219,17531343052985563827470346),(220,32038452888361113923944458),(230,9187577560622870315190),(243,1080969473349263407),(254,56524071293059089365827752),(261,13208765039629923311714),(263,626471110645326176403510976668),(276,98967926202513),(282,8892195431974849224860),(289,1080969475564880016),(290,8634112159971199967296),(292,17833685210871661313736710),(301,2535581007247940337799189867397167),(302,282275719203508000156018958354),(318,23021427560172150790284503290087039817544719777887),(321,297140974715081595626671513649),(323,130870499888155476302905373),(337,1139547610493149365),(339,626471714701966205252342054960),(353,11806492703664504217632),(355,9335169527057608867997),(359,106114751733806),(378,42041866003515193292193574532721074350),(388,963873136339771526),(389,114852675792889122365546525),(413,25995004526041467670028294),(421,1925198),(432,1040450275608486038),(436,1035947225669755014),(441,4237642504136466491769222900821201007961079848),(444,995413729243398294),(446,1135044011537080521),(449,7121285486749355933850),(453,27506161805062804009533446),(473,1630361895557636173),(478,198465338834984),(485,1139544862251368620),(498,7969961829225159319755),(502,16644751449),(506,309519165923708230582120095758),(508,11142887365099632590862),(509,4908937404822917133951513866387600),(512,116562259992721),(514,37480722275684918531293224),(518,968388829588406417),(519,132505379938449),(526,34759827421229969580310534),(535,968389932053233811),(551,63140926257734053179022696360545189960),(567,299616552599009877521965965362),(570,35063091988392191936053318),(583,74055672591451736891768982),(593,136903762043084),(608,995407130629849244),(614,8670960626972128403595),(618,7464550730885870836867555021291567),(624,9335142492817742848157),(634,968389380350853254),(635,12765628834750780792858),(636,626472622208523650350869545137),(648,61479310120983581885907971940762877992),(651,9335174031210683621558),(657,70730204065627245072228399),(679,911232676960712175905661231149),(691,74962293209714411527602344),(692,131957033476281),(705,130305953980587),(707,1135039056150757441),(713,1135013219774988304),(715,37783101318056363772248104),(717,3514641),(729,1135037413930541228),(730,12322888959833724805134),(758,139104932995265),(759,130307833077937),(779,2454461274770835405505767825530886),(785,747805852612901954708832616486),(786,921139219441970303187357696050),(796,1139547061408899245),(816,9187577554574616494241),(829,9335169523761758757043),(832,28992077918),(839,213856219643910),(840,1697955469567909910),(841,213308745809960),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,2332742054721694262400277683683342),(847,2454451368833296749082463590277142),(848,864792845495984296),(849,2810167),(850,3547451),(851,21270183513565901537836806884918157372),(852,216057524879400),(853,11142297321521979711530),(854,3547409),(855,181972664418344),(858,3514649),(859,3547417),(860,126447528566823),(861,3547421),(862,220455571390504),(863,594277112914858664786458435626),(864,3187043),(865,179773641162792),(866,162181455118376),(867,1139547611231617208),(868,164380478373928),(869,911198831170329092483483123760),(870,218258695880776),(871,972895730502123655),(872,164378196393990),(873,1860013037537509390),(876,1094492919300546707),(878,316946806048744545341571121166),(879,3186995),(880,106114953126063),(882,222656742391880),(883,136355885244595),(884,9187577558973267247304),(885,284758853980834193189330411567),(886,1121515066820534441),(889,3547447),(890,3383611),(891,4722789854223926706202),(892,34760233245086644238106650),(894,232760536037143348928926007322),(895,14020088512500852293692),(897,11806479192865622130736),(902,3547457),(903,139104932995244),(904,3099395317538511470598),(905,2332704912893443004169322554933270),(906,1824024375511933004),(907,118761216123083),(908,224306009833544),(909,100949254004974105169363023),(910,1842034374364004401),(913,626472622208523650901095121040),(916,3481935),(917,3514703),(919,185273347047496),(920,3187027),(921,38690090862203210962714679),(923,11179690730671198224406),(925,3514711),(927,13356005721448725102666),(928,1121530463808848081),(931,3514715),(933,12802463769505168965646),(934,63145348290971402350547985950191345693),(935,837771247530205330),(937,3383655),(938,9150639008432972570679),(939,3449191),(940,1914089222441615402),(945,3023211),(946,1094495120404332698),(948,32342381650910976496230442),(953,1099011915446534354),(955,986407080079843475),(957,3914901232100740197498375316897848),(958,134702725243050),(960,15237533085669964701778),(961,138555109056627),(962,287236849716500806075570118703),(967,1094493471136735379),(969,7627097171416228316220263823319101),(972,36574286196933771584536624),(973,316946806196426584322304425998),(976,9003105606939157643476),(977,96718788228419618752167965),(979,38690238422652149052440636),(980,96718788480624496621125661),(984,4722789856972772868128),(985,3383667),(986,4722929496601989464156),(987,28186771550),(988,28455207006),(989,38689869442725882091987023),(990,23287824478),(993,864786795631353905),(998,100949475365900790123339790),(1011,36574175471422335386771488),(1016,34714700495735221733825297156590293775344506044445),(1032,14832836817),(1033,783705505234690097),(1034,5111781311830436381587432015020166),(1035,73450729886136376067539078),(1037,129207314636939),(1038,8929174493463661822102),(1048,9150675031733708955702),(1052,8929264569304701395113),(1057,1094495670428688586),(1082,842273747645841542),(1102,73450730016758360065032392),(1105,1094495120471548102),(1106,599232494425719926745372942378),(1107,4612109392529710120989),(1108,3449209),(1109,299615645461923308781659619360),(1110,3383599),(1111,3088687),(1112,13872496542763753201752),(1113,27717009502),(1114,4722911475605000609830),(1115,13872528070710125060161),(1116,4722911482202540408888),(1117,36574286196931022469922886),(1118,3481959),(1119,38689869460746878073749542),(1120,10470162465),(1121,4464634545523806421080),(1122,2629935),(1123,1058466873409683663),(1124,119311240405195),(1125,309519165923712737481087778833),(1126,38690090848697360352673840),(1127,309519165923712734181814820878),(1128,133603213631658),(1129,11806425149669892284448),(1130,28723642462),(1131,8855139778499468304443),(1132,594282553118156631684418756747),(1133,11142315338119512449038),(1134,11142671185715952746510),(1135,1094477525801844870),(1136,6368958884011645846577117779017768),(1137,11437526296992653131814),(1138,4722848418613416312911),(1139,626471110755889531862092464284),(1140,69520134534379144305860742),(1141,13423141001),(1142,118211527385238),(1143,316949224232551299505336025136),(1144,2596457950851410648778954722705456),(1145,309521583996834513706558095408),(1146,9003105606937009922230),(1147,139104596893867),(1148,37781330205425513064038426),(1149,120407261946010),(1150,4612194984016132948048),(1151,1139547611231568050),(1152,132505648357536),(1153,3121523),(1154,990912320115400731),(1155,299616552599090953313529299026),(1156,132505648308384),(1157,842273746907775115),(1158,3449143),(1159,3121473),(1160,14631485535),(1161,102814874558598),(1162,3383643),(1163,3416379),(1164,12802616916633994494044),(1165,9187514494833246453960),(1166,3099395317540793450536),(1167,121510733422799),(1168,139102718124192),(1169,16980353224),(1170,1139531664957218976),(1171,990912328437964954),(1172,1139531116141191322),(1173,100063276130355),(1174,3481903),(1175,235228254575038016285747322894),(1176,14362984543),(1177,3383607),(1178,309521584070535900715876286496),(1179,28714386540302495658541078),(1180,11437765008663691845682),(1181,3449175),(1182,76473708765673526717218976),(1183,56522964240671049030950950),(1184,38689426680315922522431502),(1185,3547439),(1186,1697883450952171534),(1187,2810191),(1188,106114617548960),(1189,139103053766856),(1190,3416445),(1191,9187573042176412975271),(1192,869297544769192109),(1193,102816283844747),(1194,12550815883),(1195,842273745968119942),(1196,1139547611231699122),(1197,139104395960529),(1198,3416411),(1199,2842967),(1200,119853948723275),(1201,136352327803005),(1202,16644571265),(1203,1139547611097399480),(1204,1117010363989803073),(1205,1135022013384884302),(1206,1139547611231748312),(1207,136352327802993),(1208,1544791853705510950),(1209,981898531844653194),(1210,132504104575136),(1211,990912328639307915),(1212,8929260079443331440723),(1213,1134992872366907451),(1214,8486340029205837258813),(1215,13208413754460270542886),(1216,128650578813027),(1217,133056611278947),(1218,102816619602090),(1219,3481969),(1220,1135039063399211180),(1221,3383659),(1222,309521584070648513799190675530),(1223,94905289007684416478355482),(1224,136351858475181),(1225,38689094508318756245340177),(1226,121510733488328),(1227,3449203),(1229,8634062630277010899082),(1230,1400682712608161842),(1231,64987400504012844940984455),(1232,37783211921949166198521888),(1233,8486484158686758821927),(1234,2089323417430697127716597451071502),(1235,13688060625574446301264),(1236,136352328261805),(1237,1400683263504826418),(1238,12550750259),(1239,12549775403),(1240,38690090848697360352739384),(1241,102816753819802),(1242,316950433453554850310979813432),(1243,98967926169768),(1244,16926990841658739207225358),(1245,16624574905800796888285198),(1246,693273021172001792512732831754),(1247,1918659564040838266886),(1248,32340684347767820887670790),(1249,1630414672786972770),(1250,3416435),(1251,119857236893723),(1252,1670866251771428886),(1253,316936528740341710701602275345),(1254,343044507442723932189960079153936923361294),(1255,309521584070648513798452412464),(1256,13651153631026661179442),(1257,32644945066125572801159182),(1258,18136064235226508149735438),(1259,132504104657056),(1260,9150639005139001606187),(1261,11437445227251558113302),(1262,11585073224686030372890),(1263,13208332681418425950255),(1264,3121467),(1265,31133455732197912253612054),(1266,96718529974000387191210001),(1267,113643491664804369251631160),(1268,299615645646426766220542205984),(1269,16980344949),(1270,105561236906039),(1271,11179303435947725226040),(1272,34156139369243293977493518),(1273,1117027414004408500),(1274,9335174031210683580598),(1275,990912328639144083),(1276,3481963),(1277,11585073225236054728730),(1278,109411771653779054783848495),(1279,3416427),(1280,16980476021),(1281,1103514963975757970),(1282,626471110460858735666415460508),(1283,7342856271450350723969192462729263),(1284,16980344941),(1285,38689574254271261716135983),(1286,13577366650333306880080),(1287,2596457946922180315549132560752669),(1288,102815746121755),(1289,120411020452000),(1290,132505916866767),(1291,1080959577744744497),(1292,12322906976431257542726),(1293,14020088508102268911676),(1294,102816282927131),(1295,136352327213111),(1296,968389382498779286),(1297,990910679707435215),(1298,8486470663288824971398),(1299,118211393167510),(1300,13577366650333239574576),(1301,8597169145428731101339),(1302,129207314825421),(1303,7084252354570109820987),(1304,9335169523209788121261),(1305,936862535503896711),(1306,972895731106144403),(1307,120410617782426),(1308,1914056233065988110),(1309,134704738697416),(1310,14564384972),(1311,968389382498336903),(1312,8117540288163443466390),(1313,16711885004),(1314,13688060629973029552184),(1315,316950433453550335714759475250),(1316,1090000867967975594),(1317,121510196502728),(1318,9298280542513307254996),(1319,14832853192),(1320,139102919458976),(1321,113643749973274493660618808),(1322,8117553798962191392971),(1323,3023159),(1324,2776772210429828576466265971039400035331989536),(1325,8356969316130658788217708012601392),(1326,136903694680169),(1327,8486326530506415587462),(1328,972895731106586831),(1329,8855306449626147848336),(1330,1859759),(1331,134156727500975),(1332,72544183234991230370684975),(1333,1715904447336824874),(1334,1116994424628740273),(1335,1116998822675251360),(1336,16174973137),(1337,69955552220664109067963232467118645286),(1338,14497194144),(1339,136353804820640),(1340,9335151511563212071084),(1341,1094477526070542490),(1342,5111781311830288951767624748294300),(1343,14765596832),(1344,111834567592453638510764082),(1345,8855486591412219510928),(1346,76473745663681218024734920),(1347,136902151110825),(1348,1094477526070509718),(1349,1094495120471548054),(1350,133605831188693),(1351,1094498968963555482),(1352,16980541659),(1353,136905573990569),(1354,8154384215269987958920),(1355,15975389310328250949664),(1356,118209782145162),(1357,1094498968359362743),(1358,120960037953681),(1359,4612231017210527285304),(1360,4722789871818260496410),(1361,36573880323514957748928556),(1362,136903627784342),(1363,8634067138824709456076),(1364,11806479192865420607517),(1365,1053945129088696492),(1366,1080982672120594589),(1367,1099011914909311159),(1368,133604756594739),(1369,136902151184556),(1370,1396217599444312114),(1371,11806461204855794294816),(1372,1035925232752582790),(1373,27918336094),(1374,4722789854223926640666),(1375,25569525854),(1376,824257699399393415),(1377,869291496448458889),(1378,8523368657785053659340),(1379,4722789853673566847002),(1380,316949224343254284145827381304),(1381,4722789852024635015190),(1382,4722911470107442470962),(1383,38690238400127003955519517),(1384,118761685926023),(1385,1035943925054292115),(1386,1049444827861950624),(1387,16980541640),(1388,8486475169637500305608),(1389,118211594469465),(1390,1121523865061089449),(1391,9187577558973267239112),(1392,136903963369680),(1393,14765654105),(1394,623996742240588306150480822446),(1395,8486331036855090659496),(1396,9150575970139932065992),(1397,15906570445),(1398,130306625142984),(1399,4722911475605470642232),(1400,4722911475605470642231),(1401,13208413754460270772294),(1402,76473708779200819280601268),(1403,116010826260627),(1404,316950433269073898775002185776),(1405,37783212016548400826384464),(1406,1121530463808970968),(1407,9187564034979104710865),(1408,972895731106103367),(1409,1080992019110232231),(1410,14020628948305098539068),(1411,896342341883292443312474710090),(1412,9298276039463033012434),(1413,986403780672577675),(1414,8486470664938361307336),(1415,911200040095761348067016376367),(1416,1085473625149415592),(1417,111229145118632043306876976),(1418,1117010369292337312),(1419,139104597409992),(1420,116011027546259),(1421,55501394366766112973369486450928992270),(1422,1040450275608510671),(1423,11806425149669825175584),(1424,101167352135815),(1425,1121530462130938039),(1426,21542994014),(1427,4612194984015461744688),(1428,42041866003515193292261140621289701537),(1429,132504104632497),(1430,1950089428668399638),(1431,133605831123122),(1432,316950432973840415854866948125),(1433,9187573055923462799573),(1434,4464535439940503601184),(1435,119861331779735),(1436,195164521971718),(1437,120410483171473),(1438,13758603409),(1439,616559428347343398083389521968),(1440,11843386222601269084216),(1441,299615645461891771489036132384),(1442,4929066279031579845472555744329754),(1443,8486331036855090684078),(1444,133603213631642),(1445,990912328639324365),(1446,1040449725516660871),(1447,12953321521),(1448,4722929496601049923644),(1449,15975456864322930016288),(1450,4969712802281476021418593589100570),(1451,9187559539076595622088),(1452,74960116007462272821067808),(1453,492728548786953075409384194062),(1454,995414278797525149),(1455,118761684787223),(1456,1666466560019808338),(1457,1544798451580813394),(1458,284758853980834210783664201807),(1459,69521315274641193637101768),(1460,85222285721734),(1461,972895731106144394),(1462,41377110008942423982986738212496064716),(1463,792356889777898340815177252893),(1464,1139547609688015048),(1465,120960976576587),(1466,1042420776680072601014530097174),(1467,940909693458729988909940834361),(1468,4612109392530448449568),(1469,316946806048744554688024018976),(1470,12549775387),(1471,3039579),(1472,12323321336185217474634),(1473,104576031423286146071412815),(1474,37480832969660159670714408),(1475,132503232192657),(1476,15385161086953331720284),(1477,114852565094406983399596124),(1478,1139531116342124698),(1479,8929206035155875692742),(1480,222664862629960),(1481,132504104468625),(1482,113643749955257345633607733),(1483,1139544311555875029),(1484,1139544311555596466),(1485,7600923328665922953231),(1486,106114953126033),(1487,1085473625417711761),(1488,1040449725516931207),(1489,118207567044679),(1490,106115154411680),(1491,1058466873409495179),(1492,120409074057373),(1493,1040450275608019079),(1494,968390481809039495),(1495,1396214294534086678),(1496,102816082534539),(1497,129205166907531),(1498,15200693613226860347424),(1499,8929215044004330766538),(1500,1090000317138518221),(1501,132505916833952),(1502,96718677800186443045756969),(1503,9298276039463033012307),(1504,103367400792108542938767439),(1505,14161502355),(1506,8633918497494803005611),(1507,7708107968796173888456230609363004),(1508,132505916858528),(1509,1089990971021205705),(1510,8929264583050610270409),(1511,1666466566462398514),(1512,139102986576077),(1513,139104395952333),(1514,599233709292125307270466224332),(1515,1094477526137757862),(1516,76472675234545006568734776),(1517,136902151168176),(1518,8929061901822569136274),(1519,120960977551443),(1520,1040450275608289415),(1521,9298280542513307295960),(1522,9298280542513911234761),(1523,41875732786451682312077987517155360936),(1524,96718788498638895130804256),(1525,11806479192865622065184),(1526,616564265785070719723181252782),(1527,139103993299117),(1528,139104932823221),(1529,139103993299149),(1530,1089973926376145066),(1531,8929291613992276902068),(1532,626471413319534463028634788023),(1533,4722888963654916227154),(1534,69521167669158457826787462),(1535,1121529912375042229),(1536,136901614297260),(1537,1121523315305275561),(1538,1139547611231748280),(1539,136903627743435),(1540,623997044361407791259610415304),(1541,1094503914618151085),(1542,1094498968963309715),(1543,8892393620597372199057),(1544,1085495067303846033),(1545,130306826453197),(1546,9335174031209609765079),(1547,139104597450925),(1548,986403230916870298),(1549,1121529911972421813),(1550,73450729886136926427529384),(1551,4206335084795594637352),(1552,100065692762251),(1553,599234011523580212577161568458),(1554,76473745663680668939780273),(1555,1089991520709894349),(1556,9335174029561080512725),(1557,113809252556943),(1558,139104597401773),(1560,8929215044004330725581),(1561,1121530462131069129),(1562,13651153627726985224245),(1563,139103993233608),(1564,8929206035155875651785),(1565,930969599633468175430514532391),(1566,911199133549191296853885198444),(1567,136902151168160),(1568,121510599155912),(1569,1121529913046376658),(1570,73753441168080973772538068),(1571,1094477525197996179),(1572,1666430276136091730),(1573,1666466560019677234),(1574,76473708765688922161709228),(1575,12618090910408166268950),(1576,96718677547955175890878481),(1577,8966090515553747280019),(1578,1094477524124123270),(1579,1121529362820833482),(1580,1072111691360620170398830813226),(1581,1139547609419415733),(1582,139104932831449),(1583,139104932724896),(1584,9335174027911947329752),(1585,139104530170037),(1586,139104530301109),(1587,1950089428668301334),(1588,284754017687187866719888007194),(1589,8633913996085943459883),(1590,69521167673662056447795350),(1591,136903761993935),(1592,1121523865061171369),(1593,1139544862251368625),(1594,12953518129),(1595,1135041812513890484),(1596,76171514204269013099806900),(1597,1695846),(1598,37783396502006285545832488),(1599,104575551798932480008347677),(1600,74055672631994578025996458),(1601,972895730300936330),(1602,972895730904776839),(1603,32038674276311596202786826),(1604,102816082509963),(1605,136351656190009),(1606,1058448728716075162),(1607,94018647244934),(1608,8154384218563153469494),(1609,114852675792881974466011165),(1610,9298253506070055223452),(1611,11806479223652350337056),(1612,1747432393037717551),(1613,14832697501),(1614,118761216082077),(1615,1819489987075645487),(1616,16980476117),(1617,120409073991837),(1618,133605831155925),(1619,73148683047312037668110543),(1620,120960977551507),(1621,133603213615274),(1622,120960171901073),(1623,106114483224721),(1624,133603213394067),(1625,139102986313901),(1626,1121529913046163637),(1627,599232499111769452597506089134),(1628,12550750355),(1629,11142342353119804006414),(1630,138554706436213),(1631,85770296074299),(1633,7933036814230610911367),(1634,1860017436120891414),(1635,85770296107069),(1636,124258908258418),(1637,13651113095330338922551),(1638,1103514961828012178),(1639,15201184540224685473840),(1640,1094495120403939478),(1641,8620303888645783627377463232553007),(1642,1950085030084952078),(1643,2535600816706752625042970483589167),(1644,8966135548799832473746),(1645,69521315270132641979064454),(1646,1094498968963571890),(1647,1094498968963571893),(1648,6125438744705404038538038238920710),(1649,73450582456316567458594962),(1650,579422437386256546727319519370),(1651,968391031765778567),(1652,32644945066119525420056590),(1653,1040449725651321031),(1654,599232499111764944048062873734),(1655,31131758528153741401669642),(1656,13651113095330943262802),(1657,8855274904080005603375),(1658,111829918476942290041921591),(1659,1878064824006098994),(1660,4722789847626051567654),(1661,11437499272096421175334),(1662,132504104665261),(1663,128107534688406),(1664,8744666513181148037259),(1665,129207314784410),(1666,599232499111764944048062873743),(1667,4612109392530448465962),(1668,599229175598864247485581377675),(1669,73450914547251691101208776),(1670,1080994218401956017),(1671,76473561182725832682512568),(1672,1089992620221554834),(1673,1062179152879045114432671850506),(1674,139102986543277),(1675,1139547609486712992),(1676,1121517268058628256),(1677,136903963304096),(1678,8634058074443668545626),(1679,8707673947492268179596),(1680,63143441566239147381290725659529494588),(1681,13651113095330943262770),(1682,9335174031210079281335),(1683,139104597401805),(1684,1035942827086372998),(1685,79170139185167),(1686,113259361722383),(1687,76170370389031857075880091),(1688,136903761969247),(1689,105560699969583),(1690,13577312602188029632529),(1691,120410282213530),(1692,5050921700294099916831578119569564),(1693,111225898279992691517685777),(1694,4722789847075960176654),(1695,133055739748507),(1696,1139547061408850093),(1697,1139547061408858292),(1698,9298276039463032791218),(1699,8486466149785069477952),(1700,995415378779332754),(1701,1139544861848199306),(1702,102816753819818),(1703,833262149740863630),(1704,1080994218401956011),(1705,9150634525731381903510),(1706,15717105647220594439168006),(1707,139104597156013),(1708,1116998822675218605),(1709,8486484144393913065499),(1710,1139543762806513837),(1711,6774904225824438227951665614864398),(1712,112710680551572),(1713,968374537145409671),(1714,8929066406522781909138),(1715,7121253957702868238369),(1716,9298248963432396005392),(1717,139104597450929),(1718,1974499),(1719,9298140916629864972444),(1720,139104933011692),(1721,76473561182699992212930731),(1722,1116994424628732072),(1723,76171182126839190646915119),(1724,869297544567799968),(1725,1135028616763613340),(1726,1135026966354985116),(1727,1121502421899878560),(1728,14362288217),(1729,128651249983597),(1730,1139542662825058485),(1731,972895731106365586),(1732,6494042137350181625991),(1733,14228791441),(1734,130304208887976),(1735,1080992019110371495),(1736,9187577558973266985127),(1737,5111783787408652625982233968566452),(1738,13577348635934797389872),(1739,111225640025577860217970735),(1740,134705611301043),(1741,945869184734249055),(1742,9187564045973885362352),(1743,75264561531091216619962568),(1744,1974378),(1745,85768014356507),(1746,1974318),(1747,12214345785),(1748,914332989407846546),(1749,139104932954293),(1750,1139547611097538781),(1751,132505916866772),(1752,16980533461),(1753,9335174032310597812440),(1754,11585037196439035723823),(1755,9298276039463033053394),(1756,4908912642396202648349303235002568),(1757,13355929156955920621615),(1758,2089320948200596116642836349575182),(1759,16979435613),(1760,1121524415823773900),(1761,1121502422369714342),(1762,128106997809320),(1763,1139531666702352589),(1764,16643727447),(1765,1121523865061171383),(1766,599232500292500697545736077446),(1767,134704335896755),(1768,73148720008353628869181578),(1769,623997044361407792359121993872),(1770,133605830058035),(1771,1103483076057931942),(1772,7932924208295196156042),(1773,316950433269082905973854011442),(1774,8597218685024632193230),(1775,106115221545133),(1776,8929061902373466046630),(1777,869293695404605585),(1778,111829881547431942942285874),(1779,76472675432724834878128272),(1780,132505177284623),(1781,1121514518809747640),(1782,990911229463224480),(1783,118211460300960),(1784,7822360836893427728552),(1785,121510733488343),(1786,128657693171867),(1787,9298276039463032750258),(1788,73146875099735434166681735),(1789,102265051635847),(1790,37783211921949165929889821),(1791,5111627768877078370796643796910109),(1792,13208386729564038815782),(1793,279807396055062014500664606760),(1794,106115154485424),(1795,869296445190406312),(1796,1892398),(1797,1121530461325631671),(1798,13208337187767973437478),(1799,599232499111769452597506064552),(1800,9298194954321929101383),(1801,8966153571994233585811),(1802,101167351849095),(1803,103371053301484930229534799),(1804,75264635363083714307678375),(1805,111230510447909475455926352),(1806,12953329680),(1807,869283246352506959),(1808,9298276032309361516649),(1809,9003105606939359002838),(1810,1080981022718935184),(1811,132504036917312),(1812,36271648864101102147436584),(1813,9335169527061367390388),(1814,1121530463808585905),(1815,73148092724462486729998470),(1816,9150675058121249792105),(1817,9150639029324163661929),(1818,842273747377537158),(1819,9298249001915302977622),(1820,13355924648408021327914),(1821,1094498968359288949),(1822,599232500034115663481835536518),(1823,56524108186546687029100686),(1824,1121528811319910573),(1825,102816283811987),(1826,1053945129424298158),(1827,69520023853914703256576147),(1828,16980476123),(1829,139104396075227),(1830,139104396075228),(1831,132504104657065),(1832,76171477315281164759933111),(1833,139102986346675),(1834,121510599254173),(1835,8486466157489234174016),(1836,12953518225),(1837,5111761502371808746430327438917771),(1838,14905532195049333653533),(1839,73450729886136926427553966),(1840,842273747646120104),(1841,1135041812513841332),(1842,9298249016208954138736),(1843,7505115550093248009750285254524978),(1844,8892366572059559641222),(1845,136903963312332),(1846,9187469461035861794970),(1847,106115221545129),(1848,136902151102633),(1849,981896331747737756),(1850,108203325485551235583762502),(1851,5111783788315420822729688700616904),(1852,74055672541911589020131474),(1853,113643749955257346237980728),(1854,703177749821736581388625387526),(1855,1099011914909573335),(1856,1094495120471548039),(1857,990912328102273181),(1858,133605830647955),(1859,1058466323049701515),(1860,7121285486199533084817),(1861,1094477526137757831),(1862,6899911046515666509959),(1863,1121515614361501830),(1864,10403111055),(1865,1094498966681591986),(1866,12766200854575686836250),(1867,9335169527059689398427),(1868,8154424767462272884882),(1869,136903225057464),(1870,7674777890850203615367),(1871,9298262511619103187123),(1872,109412029908202684592807978),(1873,131951059410991),(1874,120410617364555),(1875,2332732137901572505995236178280458),(1876,1040432681274720431),(1877,8523238036351483216022),(1878,1121496922932174943),(1879,108207790160633555424583718),(1880,128656685621323),(1881,76171514204247570341306537),(1882,9187568552321285021865),(1883,126457662332999),(1884,1121516718302814411),(1885,1892458),(1886,9298280542513306992820),(1887,11437499272096421175318),(1888,102816082665619),(1889,8486430115490425069607),(1890,8486484121854260568154),(1891,13825204315),(1892,128646820257835),(1893,1094502817254269129),(1894,1094495120404390089),(1895,1094502817254269082),(1896,233104854622302),(1897,1139544311555645621),(1898,96718788444595699669393440),(1899,6899911046515666370695),(1900,11437247068317056942099),(1901,1121498024188764299),(1902,8707673947492133757067),(1903,747786514375139103323181146126),(1904,792357796103220073476047437872),(1905,8855301948225745174700),(1906,136355549028417),(1908,106114617442449),(1909,15503900767),(1910,1099011913835569335),(1911,972895731106341011),(1912,124806113878154),(1913,37783101309054662545375249),(1914,6863017558368784269427),(1915,37783396502000237560561704),(1916,69521278372144197561409710),(1917,842259452384067718),(1918,63145794043468081231188187460934246448),(1919,6125540256393235927987932551790632),(1920,13208337187768711438383),(1921,1914089222441812010),(1922,1121530463808970936),(1924,129206979223647),(1926,118757994504337),(1927,12550594707),(1928,8966135553199758000274),(1929,517286689427102108695301729244003095109658),(1930,1121529912375124149),(1931,58337496888945382551404692),(1932,120960776306895),(1933,139103053725791),(1934,136905372696736),(1935,117108727062668),(1936,139104933011676),(1937,38689869402176441069002778),(1938,1139531664957284528),(1939,13872496542763753201720),(1940,37783101250491923128770592),(1941,891425031574052344718489354278),(1942,132505984000209),(1943,1121510117407432849),(1944,136904030511321),(1945,954876934013632654),(1946,1396182408629633046),(1947,136902151151776),(1948,1121502421631434912),(1950,1121528812058255520),(1951,136903157973152),(1952,1121517817142968477),(1953,128452980529038364334481425),(1954,136903157612701),(1955,139104597270728),(1956,11142099159290017587238),(1957,950361788171845811),(1958,139104530170069),(1959,132505916383377),(1960,16980476061),(1961,120960172171409),(1962,139102718066848),(1963,1121531012155121824),(1964,1089998668676251814),(1965,623997044361407791257462661287),(1966,139104060121269),(1968,626472924366146514227314466984),(1969,9335174029561348587688),(1970,1139547611030438069),(1971,1139544311555612853),(1972,13429788193594314154028),(1973,4169387534761486311456),(1974,33798608172834084745915700856586253414964740284426),(1975,38689869460746878073782314),(1976,7261399777570449922909246547361830),(1979,136903963279520),(1980,139103053684881),(1981,76473745659174319862538454),(1982,1121528813198770333),(1983,13651113095329869389874),(1984,8117409651884519751819),(1985,108202661326189092844003375),(1986,9187573052623585460403),(1988,9298262516566905512115),(1989,76473745663672971553325268),(1990,9335174031209408135340),(1991,13651730088478953324594),(1992,599233708074473546525510582444),(1993,5111781310923742043885961525051439),(1994,9298239962829606625341),(1995,981870491076804751),(1996,6604510890821396422682),(1997,8043708243427744768027),(1999,53175245572228331539964286925090848782),(2000,1121528813870317752),(2001,5132051341127000919071551087108270),(2003,119857237680263),(2004,6490995067489639504846907622416416),(2006,134702188298408),(2007,9298275991627162460221),(2008,36574175430877293685628960),(2009,623997043402050974995499638963),(2010,1121529912375050421),(2011,108202698242195238399959087),(2012,133603213615258),(2013,8855491110951476633678),(2014,9150512902143969075257),(2015,139104060399773),(2016,1824007880823758854),(2017,936862535504150543),(2018,1121529913448792245),(2019,108203104088588605979025455),(2020,7626800101776696917023053826572344),(2021,1139544862251368629),(2022,15975961310911032246286),(2023,8855491099955487432747),(2024,1080963428250927248),(2026,106115154313361),(2028,1139547609419407541),(2029,8043708236831480209423),(2030,7707939643711617773674649356976188),(2031,106114953125934),(2032,8965959893569615552647),(2034,2776772209598979912317127548839037655338778770),(2035,71032730740514020681687179),(2037,73148129640485127041220768),(2038,6937153602757642903437406078885910),(2041,9298212957725321977899),(2042,599232500034174211926862971030),(2043,4908912641791702827025147188592790),(2044,616566985831122729758635704488),(2045,1085473625149341856),(2046,8855504605810728960144),(2047,76473745663672971553079447),(2048,106115221495975),(2049,8486371569801828384942),(2050,5132063721132004319698894051508397),(2051,9335169527060293689524),(2052,7121285486749557293206),(2054,91282754745903670759350319),(2055,11585257889863274291250),(2057,9187564043225643098295),(2058,75264487577461392254812304),(2059,38689795660254835544285201),(2060,1035937327380496551),(2062,8633918500243380732072),(2063,73450766806648320945479854),(2064,38690238436166247341867100),(2065,986402131471908998),(2066,940906973449409311594649436220),(2067,911200040391341654887770357807),(2068,7342811698354348181614135569932316),(2069,623996742166805818611863011478),(2070,9150512881256066572303),(2072,8855306450726129352848),(2073,1053939631262097546),(2074,106115154485408),(2075,623996742166819354150025224366),(2076,132506586898503),(2077,7121285486749557317782),(2078,2596457950851484440261049218203698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542921,get4 s2542921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd741a18c071a6d 0x129c24684910856 0x6756800101d6 0x3b1c40146e39222) (w 0x129c24883630e3f 0x600086e301d6 0x492371c1431155 0x26665098509194a)) (q (w 0x137c49882150dc6 0x51c10a88aa985f 0x1fdc000880d0fba 0x24c42dd88090ffa) (w 0x30ba455c801100a 0x201445585c10a32 0x16ec4048001101a 0x1ff43fb88011262))) (q (q (w 0x30be12d880e9157 0x22ae49885c51155 0x12542c582cd11dd 0x203c37189211c92) (w 0x202410a854104b6 0x19fc402850f0b76 0x202c000880d1262 0x22ac2e085c5100e)) (q (w 0x24c43fe88010ff6 0xac462c425b8fee 0x409c18788f30efe 0x2024406867f101e) (w 0x22ae75181b1100a 0x3c6c153c2a70ced 0x544751849b1156 0x16ec4048001101a)))) (q (q (q (w 0x171440387f7100a 0x3a7262cc9310b82 0x13744ca8b09097a 0x49462c8a131332) (w 0x46fd87dd151e 0x96c2e085c50a32 0x266262cc7fb1262 0x20024ccc4df029e)) (q (w 0x171428c899918b2 0x3166498825b0b82 0x330626484530881 0x4c64988f1b0262) (w 0x4c4407830f19ad 0x201c0028dfb0fba 0x202c3fd89310b82 0xb1c7518c2e8263))) (q (q (w 0x137c0a790351ea6 0x202c2a0850f0262 0x20343fd8809100a 0x24c42e088070002) (w 0x24c412d87f70b76 0x4c649885c518b2 0x201424a84fd0ef5 0x203c1a183871012)) (q (w 0x2a3c26584dd09b6 0xfbc28c89991bf6 0x17142b1880707d6 0x440682d50b82) (w 0x385415880250036 0x8c0108bdd0b76 0x6e49880050262 0x162c3ee8fbf101d))))) (q (q (q (q (w 0x27544f88305060e 0x96c2a08c7a84b7 0x20242e088070362 0x6c3fe81e70ff6) (w 0x8415782470b76 0x4c403c8023011a 0x440689310fee 0x38200dc9310b92)) (q (w 0x53c28440e1829e 0x11b423a413189be 0x1e74323825b88d6 0x203c3c1858d19a6) (w 0x19fc405898301e2 0x20142a087f7100e 0x202440689310b8a 0x40dc4cc88e6858f))) (q (q (w 0x171428c85c90002 0x400a1f5c01b1262 0x192469182b1048e 0x143c669879d0f0e) (w 0x21cc438858d0a82 0xb1c4078e3710da 0x17143fb83eb01e2 0x4406867f0b92)) (q (w 0x24c400d85bb100e 0x49474e8ae881e3 0x2d2459784bf0986 0x24c400082691536) (w 0x1b8c3fe42c78036 0xa9a1f5c809100a 0x3c6c1f58a13092a 0x8544028001101a)))) (q (q (q (w 0x1fdc49885bb1012 0x1e621f5c0f10ffa 0x203c3c1858d04b6 0x1504405898307d6) (w 0x20344048805042a 0x24c42dd88070002 0x20043fb80f10ffa 0xb1e28c82c701e3)) (q (w 0xb1a1f5ce511d15 0xb1e49885c50b92 0x8c0108a8901e1 0x24c416380910036) (w 0x2463c1825a8037 0x170449885c50035 0x371c31f401b9262 0x12842528a3d132a))) (q (q (w 0x10d47408cdf1cfe 0xfc2078c01b0002 0xd0c163c3991a0a 0xd8c67385c9024a) (w 0x6c0758005144e 0xd746c5841887df 0x2a9c24885030856 0x358c2e5435d947a)) (q (w 0xf0c265846b9d2e 0xfbc1ae86791826 0x6c075800109ba 0xb1a1aec51901e2) (w 0x3c40028a3d07fe 0x3ac1b184910a32 0x2eb2163c5c90036 0x28f456884910856)))))) (q (q (q (q (q (w 0x11b63f3880887df 0x50c284840d02a9 0x552206c49508da 0x103620687fd153a) (w 0x3ac2068ff715a1 0x1fdc4028001101a 0xb1c1f784db1bf2 0x6c075800506ba)) (q (w 0x54a163c51901e2 0x11ac2e48cc305ea 0xf0c28484cb0232 0xfbc33c8c130792) (w 0x6c075800109ba 0xd76163851901e2 0x1fdc4078ea311e1 0x103633f8809100e))) (q (q (w 0x7dc44f856d0bfd 0x150433f88f311de 0x1e543d9879f1286 0x35a4691446b93ce) (w 0x1ecc23582170fae 0x2252235c9e70f2a 0x1ecc235889113a2 0x399a235c9e70f2a)) (q (w 0x11d633f8e65148a 0x3e633f80f9103d 0x11ac4448a471119 0x3e4406867f08ea) (w 0x385415782b1048e 0x330c1f88a3300f2 0x451e83ff0732 0xb1c172851901e2)))) (q (q (q (w 0x125451f841b06ba 0x6c07583630922 0x1e0c691446b8b92 0x1ecc371c80b100e) (w 0xac423a89e70f2a 0x5ec6b182ad048e 0x203407584950b96 0x230223ac8050002)) (q (w 0xefc6c58c190232 0xd0419e81430a0a 0x2dec3fe486d89b6 0xbcc10282070662) (w 0x290428184cb07e6 0x150443685cb14ea 0xabc15682b11012 0x11d4248802b004a))) (q (q (w 0x20141f7834109b6 0xb1c1ae846b101a 0x6c07580010cfe 0x1242012c51901e2) (w 0x271437142c78056 0x7e415586d5048e 0xf0c2f882070662 0x53c6968dfb0996)) (q (w 0x2eec2058805153a 0xfbc26d8bd30682 0x354c0b080250b76 0x3c45ee800102ee) (w 0x6c00280eb0a32 0x18540d8889086bb 0x7d4503864b0ff6 0x1c24456898b1152))))) (q (q (q (q (w 0x17c4103832f0e0a 0x102c33f83890786 0x1f1c34e87ca88d7 0x34b449787d70fa6) (w 0x11ac2658dfb029a 0x50c6d78495100a 0xb341a084db1776 0x2f4c406835d0ffa)) (q (w 0x942dd83ef09b6 0x2f740bb8d5302c2 0x3ac002851901e2 0xd763fb801b0002) (w 0xb542b385ab02bd 0x3b5a235c33d0662 0x3ac722846b19fa 0x1f7418b893488d7))) (q (q (w 0x132c08c880b101e 0x6840cd85f10786 0xabc156825f05c6 0xb3426d8bd30816) (w 0x4fa23ac80d0ffa 0x17c40a981e30232 0x97c2d58c1101b2 0x3ac00282ab1d1a)) (q (w 0x73c6a646e38682 0x354c37189a905c6 0xd74235847502ee 0x146407880010006) (w 0x50c6d784950816 0xfbc1a084db1776 0x16f4012801b01d6 0x15a41564025804a)))) (q (q (q (w 0x10d428e853d0b72 0x5fc5d08be106ca 0x9600d80eb004a 0x3c621a8a2d07dd) (w 0x53c81a80d91ac1 0x27bc0fc435d8682 0xd743fe81e7059a 0x12442a08d2d092a)) (q (w 0x202440687f702c2 0x2f747fa8b3d100a 0x340c5168dfb0b82 0x4002867f07de) (w 0x6c075802501e2 0x11d62d28a4888d7 0xb4416a82f302be 0x11d22b4c2ad055e))) (q (q (w 0x3ac1558e8d05e6 0x11d60e184748b4b 0x15a40bb8e070b49 0x3c41ce84751a06) (w 0x15a6012801b01d6 0x162c575849511dd 0xab417982b11492 0x7d2371c67f055e)) (q (w 0x12540d3864d115e 0x57c24882b11a9a 0x5840bb802b0b4a 0x15a43fe82150dc6) (w 0x20343fb854108ea 0x340c1ce88051012 0x433f846b07de 0x6c075802501e2))))))) (q (q (q (q (q (q (w 0x942db80250b86 0x244400dc0250b7e 0x12442168bac804b 0x330a078ca3d15a2) (w 0x2fe4206815112e6 0xabc15686e70562 0x440685190006 0xffc51f801b100a)) (q (w 0x3c41b18491092a 0x35da1cec02501d6 0xd741e18a4b0cf2 0x6c002839d1466) (w 0xcf43fb83ff147e 0xd7601280eb01e2 0x267c04683cb0819 0xac44d482e3033e))) (q (q (w 0xabc15682630dce 0x125451f8001101a 0x9407583630922 0x25cc0a1846c873b) (w 0xd743fe839d1466 0x440680030fee 0x3c41ff801b100a 0x3ac1b18491092a)) (q (w 0xb8a078c5c9004a 0x5dc2848fa7029e 0x2a245cc82f91246 0x3c4745826907d6) (w 0x110c51385190002 0x339c0928005147e 0x94075801b0e3e 0x962e0871e8003)))) (q (q (q (w 0x1c7a000c0010036 0x400d80f18b76 0xd762e2871e8003 0x3ba000c0010036) (w 0x14642e480011c26 0xe766ff87e08037 0x4941f883690a05 0x25dc265843100a6)) (q (w 0x29ac64943ef8746 0x1f742c681b1061e 0x137c40788090ff6 0x241f784d109ba) (w 0x205c7098a5f048e 0x1724000867f0fee 0x6e00d8519100e 0x24c2235c1c705fd))) (q (q (w 0x6e49885c10036 0x2c24236cdeb0685 0x131426e84db09b2 0x303400082a12046) (w 0x25da23ac4350c22 0x11d4510800909b6 0x11d621a8c0d0002 0x28f426e865f1611)) (q (w 0x3b3c51b84c9151e 0x11b453e4569886a 0x131450284db09b2 0x242b4805b022e) (w 0x2a6c23a8a250542 0x10d40008c0d0c22 0xe744bd89a088db 0xac43fe8143073b))))) (q (q (q (q (w 0x11d66f58dcb192a 0x184c23a85c315c9 0x1d9408b8e870c1a 0xd0c4078ecb09a2) (w 0xe9426284dd09b2 0x28f4000878f0012 0x10d42368519145a 0x19fc58744758036)) (q (w 0x25ec17645699012 0x15a40a887fb0ffa 0x13743b28101192a 0x20242a08435098a) (w 0x170c3fb4569900a 0x1a943ba85690b4b 0x2034579875b0ea6 0x91c30182a10cba))) (q (q (w 0x3a1c1a2850d08ea 0x20147658765022e 0x131426c83431012 0x43c78009074a) (w 0x28b451e848d1146 0x6c21a846d0a32 0xcc416a8d1e8037 0x11d6028805d2006)) (q (w 0xb8c771819f0151 0x54c0c182a91352 0x15e02b805108ea 0x400c19882d51db9) (w 0x15c1f8808902a6 0x248428184ef0ce2 0x2438f89591ece 0x400d891101d2)))) (q (q (q (w 0x370c6bd8b0280af 0x2b720c1c14f1b96 0x7a40af84758abe 0x16bc279814d0486) (w 0x301c02e80511496 0x16bc23a88d880a3 0x2240a984ed193a 0x142c0c1805107e2)) (q (w 0x15c5728ae117fe 0x2cbc59b8489024a 0x2438f860b0c22 0x400d891101d2) (w 0x81c0d240518a32 0x162c2d6879902be 0x12c04483d30076 0xe6c30483f10c26))) (q (q (w 0x121c51e8b370ac2 0x4942818495094a 0x343a01dcfff172e 0xff2025c71f0b82) (w 0x2dec24e83bb0e5e 0x85404d8b4313d2 0x12c3fe8153059a 0x248424581430c0a)) (q (w 0x248c51e836b06ae 0x150401d84ef09d6 0xa941508fff101a 0x146402887f71ece) (w 0x201433f85c10b92 0x3a4004871f07aa 0x6c48888090002 0x128459b8b088077)))))) (q (q (q (q (q (w 0x10b478c404b894e 0x60e291880e80af 0x1c7c02580571445 0x15e01d801b1222) (w 0x6962a082cd16f5 0x15c1fec0250a31 0x53c29140578036 0x360c4f444758fee)) (q (w 0x203423a87fd059a 0x9a415086050cb6 0x142c3fb80510286 0x203c40488050b92) (w 0x4942e0803b0096 0x244438f8057151a 0x60c3fb40518036 0xd5c64e85c90a47))) (q (q (w 0x17040288a9b0916 0x1c7c0258a8d024a 0x6c488803b1012 0xee00d83fd00ae) (w 0x2b7a025c67f0349 0x22ec40640518c52 0x129c309850d068a 0x18343088493092a)) (q (w 0x15e13584390f1e 0x10340d2c2b10669 0x1586407880908ea 0x15843fe82cd0819) (w 0x205c52f860515ae 0x20341f885c90112 0xe6c24a84a70906 0x24513842d0686)))) (q (q (q (w 0xec402880900ae 0x15e000801b1222 0x148a2b0c9230a05 0x327400085c9102e) (w 0x289c02b85611012 0x15e00d89110076 0x1ac5a182d50ff9 0x13d415687f70562)) (q (w 0x1284131863f0002 0x1e543a9897f02c2 0xd1430984951162 0x1234253880d0926) (w 0x18fc49185090286 0x123413184a70942 0x170402b86110c12 0xec4028809144e))) (q (q (w 0x288202bc01b1222 0x1ae1ff8125085a 0xec03583fd00ad 0x184201dc01b1222) (w 0x1c7a02bc26b0872 0x1f7200dc01b0076 0x202201dc7fb1156 0xff6402880b131a)) (q (w 0x203a249c98d10e5 0x13241c484dd07fa 0x203406280c9099e 0x309c24a8a4301de) (w 0xea27ac9111262 0x137c0a88e2f1b02 0x31406484c909ba 0x13d44888a130012))))) (q (q (q (q (w 0x1fdc000801b100e 0xee40689310b92 0xb34291c58d13d1 0x203401d85698ffa) (w 0x13744078809100a 0x2406280c90992 0x24444988a130286 0x400d880709ea)) (q (w 0xec717827c8077 0x137400d8931184e 0x2406280c90992 0x17243fb89110002) (w 0x1504048403b9262 0x2004405898307fa 0xe24407827d101a 0x32c26484cf09ba))) (q (q (w 0x452f8ad311d2 0x244400d8931184e 0x2464038809100a 0x22ec3ca84730f01) (w 0x260c3c1825b1162 0x96e40685411016 0x24649885c90121 0x24213ec26705f1)) (q (w 0x170400080090076 0x280c33b403b9262 0x24444988f1b12ee 0x4746844091800e) (w 0x3bc6764473800e 0x11cc00380010b92 0x244401d89310746 0x96c403403b8036)))) (q (q (q (w 0x13d62e48cec84b7 0x28822d7c0010011 0x10dc6548a250732 0x426e85af01d2) (w 0x2bd433b465d8076 0x6c7a985c92062 0x1c7c0748a271246 0x50c4f446e38076)) (q (w 0x19e449e858b059a 0x2b4c130848d0942 0x42e487f714be 0x3a45138923100a) (w 0x2882130c80d0e3e 0x1ff2217ca27085e 0x202400d86e304c2 0x10bc1ff8ae10076))) (q (q (w 0x240748a271246 0xec000865d0e3e 0x10ac2428f1884c3 0x106c56d465d898a) (w 0x2bcc6788647068a 0x1eac3a987b31152 0x1504287867f0f4a 0xf961f284c48c8f)) (q (w 0x32a2371c399085d 0x1ddc51286e31be6 0x42d780e9086e 0x11d42b445af8076) (w 0x201400087f711d2 0xffc28485c90286 0x203c38f80e9085e 0x60a2b4c8090076)))))))) (q (q (q (q (q (q (q (w 0x20242e487f711d2 0x10bc403856909da 0xec07480010e3e 0x16bc000800904c2) (w 0x20342538c088307 0x289c21783410306 0x16bc38f800901d2 0xec00d800104c2)) (q (w 0x60c2d780248307 0x132c08e84f48307 0x41d182618cba 0x28f2217c4dd000e) (w 0x13d626e84851b8e 0x19e42d8815d2009 0x140c5e8856989ba 0x197626e84f50b5f))) (q (q (w 0x3640af811700d1 0x372c1518add02a6 0x370c0a94069800e 0x132c08e811704ea) (w 0x2b7c581839f0c66 0x362c034837f16e2 0x34c46148ae10a0e 0x10bc26e80070cba)) (q (w 0x9d600d803b0306 0x57c0548e0502a5 0x20740ba820111d6 0x137428480011c7a) (w 0x132c08e8053022e 0xe7c2d683d10792 0x13742b48679067a 0x10bc0008275144a)))) (q (q (q (w 0x80601d801b0306 0x34c45708bfd0921 0x137421782750402 0x60c01d801b0002) (w 0x6c00082608403 0x60c1d180070076 0x158c01c838684c3 0xa8e65b833284eb)) (q (w 0x9d40ad82d505f6 0x23c02a808902a6 0xd5c24583f11a7e 0x4941a18a3d0a16) (w 0xec0c1801b0002 0x10be3238b8a87a3 0x2240a98be7020d 0xd5c2af83f1011e))) (q (q (w 0x4941a18a4d1426 0x80400d83d1094e 0x136426d81830746 0x22601d826109be) (w 0x28f4083c39f0989 0x260c39f4261890a 0x16342ed87751316 0x106c67843d18cfe)) (q (w 0x1dd426287b30b5b 0x18541e885db0712 0x201c2c6867f0a82 0x2d9c60443d19016) (w 0xfcc1e8880d06fa 0x203c40488050a06 0x60c01d82610c8f 0x1976044801b0402))))) (q (q (q (q (w 0x129c4068615120d 0x106c32386e3892a 0xec000865d144a 0x202c100880f1012) (w 0x22440288070036 0x10be30a842e8cbb 0x19fc334890319e1 0x19c0df805e8e5f)) (q (w 0x54c76d808702be 0x1cbc3098e0b0cb6 0x106c69f84bd0b96 0x377467f855f0a16) (w 0x137c2c68be306fa 0x60c26d8343147a 0x1344217880d09b2 0x201c00d880b0cba))) (q (q (w 0x20144048201101e 0x1c8a02fc0890076 0xdfc03481532062 0xd0c28185071b16) (w 0x29242e185a1147a 0x132c215811700b2 0xe9400d84dd098a 0x19e01d818300be)) (q (w 0xac42a086151591 0x54c1be8fe7101a 0xfcc6c589890686 0x984281850715d6) (w 0x29242e1858b1c7a 0x132c215811700b2 0x433f8ba7098a 0x202440283a50a36)))) (q (q (q (w 0x19c407801b1016 0x1a601d818300be 0x1ff4158815107f5 0x261c4548d970c92) (w 0x19fc33487ad0f56 0xa8a044c5410036 0x9d40a9815b05aa 0x806166839c837f)) (q (w 0x133c0a88489037d 0x292410080590ffa 0x142c0a180890b16 0x137c2688809100a) (w 0x136426d8343147a 0x1c40d8ced0fee 0x41d280690b86 0x6c405880d0c2a))) (q (q (w 0x60c02f8067101e 0x230404a40898076 0x203430a80891b16 0x1364407880b0cfe) (w 0x170c2e087f709be 0x17c00d806700d2 0x6fe16b8fe48113 0x2a2151c67f15f1)) (q (w 0x13c02a81c5047e 0x1dfc1588a96809f 0x162c0ae85dd1c1e 0x8540278a491cb6) (w 0x50c0df87fd02a6 0x157c1c28a2b0a16 0x2245f1837d0a7e 0xd0c2e187f71036)))))) (q (q (q (q (q (w 0x136c26c84df147a 0xe94404806700d2 0x6c28d867f00be 0x13e0c180070076) (w 0x1ff47a99031200d 0x49428481430fce 0x201400d84950942 0x1c7c2e487f71012)) (q (w 0x17e027880d0076 0x172400d90311651 0x1ff43e1804a80cf 0x50c1f9840900ce) (w 0x201402f89210a06 0xec38f85c91012 0x30e2025c04f101a 0x248c025405f894a))) (q (q (w 0xec027871f00be 0x15417d404b8036 0x2ae4199405580a6 0x121c20682b1055a) (w 0x3d4c23a805507e2 0x1fdc0a187e70ffa 0x4941cd85c90a12 0x424a84a1147a)) (q (w 0x1c7c40281830076 0x12c407880d1012 0x16b42454055809e 0x1c7c40583e90c2a) (w 0xfcc2ed87750f66 0x16342a0867f0a06 0x203400d803b00aa 0x2024025880f100a)))) (q (q (q (w 0x10ba02ac04f100e 0x12c02a880f09a2 0x2024402803b101a 0x12e403801b1016) (w 0x15661481250ac1 0x118422b8a6115c1 0x129c56f80551812 0xec38f805f0096)) (q (w 0x1c7c2e0801b009e 0x1d8c2ed401b809e 0x33c201dc67f0ae6 0x12e33f858d134e) (w 0x13e0ae89f31521 0x19e40278ca70b61 0x1062033cc2709ba 0x16ec00d406986fa))) (q (q (w 0x336a0c1c9310113 0x47426541bf81d2 0x28f467681c5873e 0x6fc004850304c2) (w 0x35b423685bd0002 0x60c044871f0036 0x7640818ea6847f 0x237473e8db51b76)) (q (w 0x250c35d86a51316 0x5b40b287af0f4a 0x1f04187869d0cda 0x34b43ff87dd0ff6) (w 0x19fc10087fd02a2 0x40df8009007e 0x201428785bd0fee 0x18540a185b7100e))))) (q (q (q (q (w 0x35b4236880b101e 0x2240c1871f0036 0x17c411d815282db 0x97c0af855d1c9e) (w 0xbec0e085b305f2 0x2f94406816d023a 0x137c51e83430a16 0x134426e84db09b2)) (q (w 0x16dc6b6846d047e 0x1c7c0df80090036 0x5b600080890306 0x1c7c5388a3d16cd) (w 0x102c20881830112 0x171400dc01b02da 0x40aa0b6c9310113 0x46c06586d9041e))) (q (q (w 0x131402d800901d2 0x6c00084350992 0x20e40af418382da 0x171c027903105ea) (w 0x5b4281801b0b7e 0x14240a7818302a2 0x2421b89f68403 0x8040aa420f838a)) (q (w 0x171c3fb85bf02a2 0x28f410785090036 0x40b680890a06 0x10d408981828403) (w 0x185430f880b02e6 0x15342a58a91101e 0x261c325864d0c26 0x1c2c456898b1152)))) (q (q (q (w 0xb3419787050e12 0x50c10087fd042a 0x19fc2818509092a 0x5b428f80010526) (w 0x1fdc40688090962 0x6c2df88070b8e 0x54417c81548227 0x5cc55b87fc82e7)) (q (w 0x1c343d989d1048e 0x34fc5c587af0f4a 0x228c245880b0836 0x50c27e834306b6) (w 0x201c404816d0036 0x203c26c84db09a2 0x2a9a0b9c08909ba 0x5cc3fb4107820e))) (q (q (w 0x6c2e385bf0a16 0x44c0b684db147a 0x228c5f14113901a 0x13641a1835b0aaa) (w 0x129c57084dd09b6 0x1c7c0b6801b0226 0x16e400d41138112 0x1312089c11302db)) (q (w 0x14f20b9caa7074a 0x10640b0835b06fe 0x1fec4a181c503f2 0x85c2ef88cf0efe) (w 0x10ac6c587c11a5a 0x201c28e81070b1a 0x171c00485bf0fee 0x6c33f85010eee))))))) (q (q (q (q (q (q (w 0x1c7c498811307e6 0x203c0b688090002 0x362c10781548307 0x16fc3fb84a1147a) (w 0x44c00d85c70a0e 0x438f893102da 0x28242ef41838306 0x1f0410b83f30cfe)) (q (w 0x24083842b1b16 0x44c2df85010eee 0x1fdc0b688090002 0x24c438f81830b8e) (w 0x300c48542018036 0x1fec0e2811d0ad2 0x8043bf894311b6 0x362c3e08d2d042e))) (q (q (w 0x1ddc00481070856 0x202400081130a02 0x1fdc2df880702da 0x24c438f81830b8e) (w 0x2f4451e42018036 0x60c10085070477 0x1dda0c1c9310226 0x16c1df8009147a)) (q (w 0x60c21a84c9098a 0x438f89310226 0x85c4e78eba8003 0x171c405880d0fee) (w 0xd0c3e08ecd06fa 0x136c26c880f1b16 0x202400084d109ba 0xfcc00d89310e3e)))) (q (q (q (w 0x492000c16d0226 0x224000401b8856 0x3392044c7f90003 0x131a089c007018a) (w 0x361c0628113077e 0x44e4988001091a 0x86c2a187f10fb9 0x1e9451485db031a)) (q (w 0x1e1c3d9898713f2 0x1f04089841b0bfe 0x94c33f814f02a2 0x16341f987fb0112) (w 0x44e28088070a1e 0x2034309841315bd 0x232c81e8ddb0f82 0x50c08987fd060e))) (q (q (w 0x22412989310cfe 0x20242c683f30ff6 0x44e40388050a1e 0x5b629f81610a79) (w 0x83c2ee81f906ca 0x1f046968155042e 0x1fdc58f87fd02a2 0x1c344a189870b8e)) (q (w 0x1634325879f0f3a 0x125433f880f0c2a 0x24c41608143147a 0x20244038089101a) (w 0x8060a887fc8307 0x24b4382900d163e 0x6c44ee86fb0dea 0x20240a1808905ca))))) (q (q (q (q (w 0x98674b82f6847f 0x8fc3fd81c5039e 0x132c08085c70fee 0x13c33c83c31826) (w 0x201c28e85b90306 0x140c51e85091016 0x60e2df893115c2 0x15e42de89c10fed)) (q (w 0x131410783890016 0x94c12a841b0ff6 0x59c6918cf10496 0x1e543a9898b0f66) (w 0x2f4c40786150c96 0xb0451e84950cfe 0x24c4570880d0a06 0x202c403850f0112))) (q (q (w 0x112c19d41c5900a 0x1b8c4c6836d07ae 0xebc23483d1085e 0x14ac5798017147a) (w 0x12544f387950ea6 0x150404489310582 0x8fe40588070a1e 0x33c41ec836d0c2d)) (q (w 0x162c20d85730bb6 0x203c27a86791b36 0x14ac1a28017047e 0x262c3d9898715e6) (w 0x279c3ca879d0ea6 0x143c0e288090a82 0x11a4405867f100e 0xb0451e83af092a)))) (q (q (q (w 0x24c4570880d0a06 0x5e0c188050112 0x1fdc5a184d50ff9 0x279c3ce89870b86) (w 0x5c61b85b71012 0x50c1608183100a 0x142424a84a1094a 0x2034044867f0a06)) (q (w 0x203a00bc93115c2 0x131433c841b148e 0x203446483c90582 0x125425384a1147a) (w 0x22440589310cfe 0x7165a58aa68307 0x198c08981551c11 0x7142158d8b14e2))) (q (q (w 0x2a42089c2e51262 0x236c36a89c51896 0x94c3e08d2d042e 0xcf46cf41558112) (w 0x36c1588ebe847f 0x8fc1a188ed1d36 0x143c2ff878b0de6 0x5543fb85c7100a)) (q (w 0x141c089880f0b5e 0x22440582530306 0x20246c5841b100e 0x24c40e2842b14e2) (w 0x3d0c3ce4113802e 0xb042e3864b0fee 0x1b8c40688050c2a 0x24c433f8495094e)))))) (q (q (q (q (q (w 0x556404841b0112 0x1ecc0fb89af0bf9 0x28a43bf87751286 0x171c3fb8d2d042e) (w 0x1f041f9880d0c2a 0xbd653888091b16 0x28404f8d550fb9 0x9543fb8d2d042e)) (q (w 0x2dd42e386ad0496 0x46406d877f0ef2 0x132c0058bab0bb6 0x374c1df820f0a7e) (w 0x191c0a182f500d2 0x198c2c681550a0e 0xfcc044880b0cfe 0x29c4404841b100e))) (q (q (w 0x7142158d8b0f82 0x44c3fd80171262 0x83e575867882ab 0xd6c1bf81811d35) (w 0x24c42e3820f0686 0x5c11d823e841f 0x354417b423f9262 0x9cc107823f0cf2)) (q (w 0x203c11d85af17e2 0x408987fb02aa 0x10ac53884370a3a 0x44e00b8931038a) (w 0x1fdc4a18d2d1975 0x192c0d381c90f3e 0x20243e08a490ff6 0xf2412986150582)))) (q (q (q (w 0x23244068a711b16 0x129c2508a3d0306 0x202c498867f092a 0x55608980170112) (w 0x5ce264817316d1 0x29c42158ad1091a 0x5ca0c1c9310816 0x24c4568848d145a)) (q (w 0x83e160808882e7 0x192211fc0db0531 0x85c2a0816b128a 0x16fc3fb88051a5a) (w 0x203430a820f0b86 0x2024044880b0cfe 0x10ac6c587c10306 0x24c4089815502e6))) (q (q (w 0x88449b42f5802e 0xdf42df8c088677 0x60c0b9842b05ea 0x44c00b893102aa) (w 0x333c33c41558cc6 0x85c0b581f9115a 0x16fc3fb88051a5a 0x10ac6c587c10b86)) (q (w 0x8ec0c181731012 0xfcc0898155101e 0x224498867f002e 0x44e1cc8a3c802f) (w 0x34820aac0c51b0d 0x27644a689871b2a 0x2fac47c87070e16 0x26920c1c2e5060e))))) (q (q (q (q (w 0x22343ed881f143e 0x27342c581831066 0x4cc3fe83d3142e 0xb9408f8b3d029e) (w 0x50c08080010cfe 0x85c3cc41338a12 0x20a461587c50b1a 0x3aba0c1c82b1062)) (q (w 0x185445887950ea6 0x20140b5880b100a 0x171400088090306 0x4cc07c880d101e) (w 0x172403c8053147a 0x1314265848307e2 0x171424a81131952 0x3e600b85bb15c2))) (q (q (w 0x225c40c87851059 0x2012099c887111e 0x285c3098133054e 0x2cf40a787fd1522) (w 0x4ce00082e5023e 0x203409982610ff5 0xfc42e48053039e 0x32a426284cb0906)) (q (w 0x14240898a3d0b16 0x171407c804f0cf2 0x5c2dd849515c2 0x1232027c0170b82) (w 0x3e600084c902aa 0x124a027c04f0a05 0x20242e2880504b6 0x290c40684950b76)))) (q (q (q (w 0x13c403880f184e 0x4ce2628389002e 0xe242e285bb07f9 0x12540998453176e) (w 0x5c6138a43101a 0x4ce0278807101e 0x55600b8f091845 0x55409985bb00cd)) (q (w 0x5c0278c271486 0x143c01d404f8a06 0x28f41f2403b8b1a 0x6c00b804f07fe) (w 0x16c200dc017009e 0x54c33c85ef1ab2 0x5561f384c48267 0x11ca0c1c5c5002d))) (q (q (w 0x2dcc02542618746 0x96c2a088730076 0x13c203880907e6 0x203465e880f002e) (w 0x201201dc01b100e 0x5a01dc03b0306 0x1ff201dc03b0b82 0x13a025c7f714b2)) (q (w 0x1ba212dc01702aa 0x60c12d84331406 0x31bc09284070806 0xec00d8017009e) (w 0x1ff4071833a8077 0x11ba0c1c143029e 0x2fc23386130582 0x202c1298183023e))))))))) (q (q (q (q (q (q (q (w 0x202404488010ff6 0x203420487c1024a 0x13c20380671242 0x132400b801b0076) (w 0x60c27081328307 0x248420483ff0002 0xec00d809100ce 0x115c00b804f080e)) (q (w 0xec02781250cee 0x2dc400b85c1002e 0x13c20183ff0076 0x6e0788017802e) (w 0x334c01dc5c90fed 0x185438f88b10f3a 0x143c40485410b1a 0x1714571880b100a))) (q (q (w 0x201c406871f0036 0x30ec691401b802e 0x1d4c3d988a90a56 0x143c2ed87750ef2) (w 0x17142c688050a82 0x6c1f984071012 0x22438f867f100e 0x5c405880d0c2a)) (q (w 0x6e00b880f004a 0x2982027c02101d9 0xdf41ae86e908ae 0x1c7c48884a7024a) (w 0x6c2538ae1142a 0x6e00b871f1222 0x1d4c295816b0075 0x20244f385410f2a)))) (q (q (q (w 0x1714402850f0b76 0x202c2818495041e 0x203440380890e3e 0x5c4888ae1002e) (w 0x1e744c38e1a80cf 0x19fc33b86130c92 0x150400d820f07e6 0x202440685c5100a)) (q (w 0x5c38f8067080e 0x2441ae80548123 0x101c20183ff147a 0x6c38f891100ce) (w 0x5c38f85c1002e 0x2406d8b4c802f 0x183412380cb0532 0x1bcc454864b0c26))) (q (q (w 0x125433f876b0ece 0x202200dc0890582 0x6c39f80678b72 0x1324262805b0712) (w 0x146407c8017086a 0x2a9c1a08b090a1a 0x10d4403880d101e 0x44c07c401b802e)) (q (w 0x5c21a84c50036 0x802048ceeb0037 0x83c0a18ea313d2 0x23cc01d80f99012) (w 0x20142dd88090b1a 0x24c4284820f0122 0x6c407880d100e 0x10c40aa4091892a))))) (q (q (q (q (w 0x5c0488133824a 0x140a048c01b1262 0x24c404880170266 0x371c553401b8036) (w 0x295400b84350036 0x24600b8435098a 0x2002099c5bb1261 0x60e14d815581c6)) (q (w 0x172440287f702d6 0x192c3cf86f30b8a 0x24c433f86770c26 0x83c28184950112) (w 0x96e048880d0036 0x96c153cdb10249 0x5c00d80911262 0x2b841f281c48037))) (q (q (w 0xfba048c435094e 0x6c04889310006 0x2742ef41c5802e 0x34435b898701f6) (w 0x11f44e0873d0e72 0x1f7407182b5057e 0x19fc0fa81f91002 0x73c17b40fb8112)) (q (w 0x14fc32c860512a2 0x3ec36b87570a5a 0x106c0a1814f023e 0x2c04487f702d6) (w 0xac4403858d0012 0x18140d382f681f7 0x14fc29086590aea 0x22b44ff87750bba)))) (q (q (q (w 0xfc403c81f90daa 0x1f0475180fb068a 0x1ff40a78151023e 0x24c433f82b10576) (w 0x163404487f702d6 0x7e207dc8071012 0x1f0475185df013a 0x3fc46987fd02a2)) (q (w 0x261c49686b50e0a 0xa6c37786f11266 0x201c33f858d01f6 0x1fdc0b588090286) (w 0x203a04ec08902aa 0x20140e2809d1e42 0x13142dd85c50b92 0x39b424a8eb91952))) (q (q (w 0x2444988d1b0a06 0x1ba204ec01b002e 0x49463786290b8a 0x24c404e84070806) (w 0x6e00b801b0122 0x231c5168a3d02e5 0x24600d8017086a 0x6c04885c11261)) (q (w 0x7d2048c35d0037 0x5447518d950ada 0x5ac3f3852b0ffa 0x1d4c4c385c90fee) (w 0x1e7c3ca879d1286 0x24440289e70a82 0x14240a185bb1012 0xb0424a88070e3e)))))) (q (q (q (q (q (w 0x2244888ae1101a 0x38ea048c5030036 0x19fc14c8649048e 0x1de437988a9041e) (w 0x20342a085db0efe 0x201428c80510b1a 0x36c406d8b1d101e 0x1ac4048a3d085a)) (q (w 0x101c20183ff024a 0x19fc403809107e6 0x6c48880890e3e 0x6c38f85c1002e) (w 0x16343978804802f 0x202420d86130aaa 0x2f946f5865b0cbe 0x5c268820f101a))) (q (q (w 0x6e158880f1016 0x22a414d816d0c91 0x36c3d787ab0de6 0xd6c40484911716) (w 0x5c268867f0b72 0x203c30a88070112 0x16f40b587f68123 0x122c06d834513c6)) (q (w 0x136c51e808906f2 0x34b204ec805002e 0x7e43fe80fb82a2 0x81c3fb832f02d6) (w 0x192429f85f10b7a 0x162c38689430f2a 0x33c4397878b0f66 0x10bc404809d0836)))) (q (q (q (w 0x50c04484d10cfe 0x185426d8a3d0a16 0x143c00b84dd101e 0x13740488807100a) (w 0x136c51e84d90686 0x267475f409d802e 0x196c6b287fb04a6 0x36c287872f0c26)) (q (w 0x201420d8437097e 0x15546ee8cff0b1a 0x20345f28a4d1012 0x202c2688001013a) (w 0x6c28e880f0112 0x28f426c8343100e 0x6e00b84dd09b6 0x5ac12989ab0539))) (q (q (w 0x170c17c87f70ff6 0x33fc145880501b6 0x12fc309863d0aaa 0x37ac32d865f0836) (w 0x202c26e820f101a 0x136c1a18a3d0112 0xac400d801709b2 0xa6c5af897e813b)) (q (w 0x1d4c2e187f702d6 0x19243cf87950de6 0x20142db88090a82 0x28f4044867f0b7e) (w 0x185404e801b09b6 0x202c00b84dd101e 0x7ec07d819682db 0x296a07dc08902d6))))) (q (q (q (q (w 0x5442c587c1042e 0x234c0d387fd0b12 0x24cc496870501f6 0x1fdc0b5829b0dde) (w 0x146c25e80db0b86 0x15546ee8cff100a 0x20345f28a4d1012 0x1344285814302da)) (q (w 0x28f426e880f0112 0x5c26c84db0686 0xfc200dc09d0036 0x122c21b84bd009e) (w 0x2761a18357144e 0x27207dcdf3002d 0x3ec26c84db0002 0x361a00dc0170036))) (q (q (w 0xde40008cdd018e 0x5c21a84db147a 0x3ee00d8d6d013b 0x1e5414c8ab10c91) (w 0x2bcc3ad87530de6 0x22433f820f0a82 0x5ce53287f682db 0x37ac15889e302d6)) (q (w 0x3ec404816d101a 0xde406d809d0a1a 0xd6c40283450112 0x136c1a18a3d1146) (w 0x6c21a801709b2 0x202c28e80908037 0x276c3fb40918b7e 0x1e7c2e186f3013b)))) (q (q (q (w 0x10bc2a088070c92 0x18541608091100a 0x23b41be80db101a 0x202c27d84d10cfe) (w 0x202426e880f0112 0x136426d834314e2 0xd0a048c01b002e 0x136c00d80911d9a)) (q (w 0x202200dc01709b2 0x2534334858d0b76 0xb04403864b0f2e 0x134433f84950b82) (w 0x24c426e880f0112 0x4ca048c01b002e 0x16345c440fb8036 0x170432488070f2e))) (q (q (w 0x134433f88050a82 0x137465e880f1262 0x171400d8809002e 0x6c49880fb041e) (w 0x1724199804a8267 0x196c30982a3040e 0x155429f84df09a2 0x201c2c6850b0286)) (q (w 0x24c448f8a4d0b82 0x20345218be51012 0x136426d83430266 0x5c26e801b101e) (w 0x5546628a5a8097 0x5ac3fe81511d46 0xac42e487f714b2 0x1704403858d0096))))))) (q (q (q (q (q (q (w 0x20242aa8143100a 0x290c5f28a4d0a16 0x137c2688133101a 0x247c26e880f0112) (w 0x136426d83431262 0x182a025c01b002e 0x201428c89e70d22 0x184c2dd88090b8a)) (q (w 0x125404881550b82 0x83c02589310112 0x3baa048c01b101a 0x3e46ca41338036) (w 0x25fc3a987750a16 0xd142e487f702d6 0x5c498891f0112 0x5b600d8809100a))) (q (q (w 0x1fdc07c816b0f35 0xfc42e480790a16 0x150458484bd02da 0x163409988050a32) (w 0x22426c867f100e 0x5c48f84dd101e 0x244406804b1262 0x170400d80fb1012)) (q (w 0x272048c01b1262 0x1ebc37981550b92 0x195c15886130cd2 0x224268867f0cbe) (w 0x171440284dd101e 0x5c26d80911486 0x296a04ec01b1262 0x85410040f98da6)))) (q (q (q (w 0x290c28580fb9d46 0x2442dd8809123e 0x17243fb801709b6 0xfc2099c01b1262) (w 0x1e4304816d897a 0x4cc15180f90c26 0xdec2e487f702d6 0x163428c809d0a7e)) (q (w 0x134440385bb1012 0x201426e880f0112 0x12c0488a430b8a 0x247c26c84db0686) (w 0x170400d8931002e 0x3c400dc01b1262 0x171421788048097 0x1344403804b1012))) (q (q (w 0x248c407880b101a 0x5c488871f00be 0x6c012405f8036 0xd5c491402580be) (w 0x24633f89b480bf 0x91c2ee8a57052d 0x184c0a8860b1d46 0x83c29180910ffa)) (q (w 0x5c268867f0286 0x5ac4068541004a 0x246404858d0112 0xb04477877b1a65) (w 0x1634048850b092a 0x20242a080890cfe 0x3a8c34f4091901a 0x1c1446987fd02a2))))) (q (q (q (q (w 0x50c107829b1266 0x1294513892101b6 0x5ac048880f1246 0x172440285190fee) (w 0x5c02588090b8a 0x244440680890e3e 0x2cb2025c01b100e 0x176c123877f041e)) (q (w 0x201428c85410c1e 0x36c4078b1d0b1a 0x2484404842d08c2 0x13ec203812500d6) (w 0x201c02583f309fe 0x22438f80170cfe 0x6c4888025101a 0x9600d871f0b82))) (q (q (w 0x7e2025ce770dd1 0x2024044816b01f6 0xbdc5e18c8e8123 0x91c23a848d05f2) (w 0xa6c14b87fd01b6 0x14fc32f82b111a6 0xfc41a283630a5a 0x1bcc3a9809100f2)) (q (w 0x1e941e0870d1286 0x5ac33483430f5e 0x1fdc2c6861308c2 0x172440486e9100a) (w 0x19fc40385bb0b8a 0x50c044871f09a2 0x9448884a70a16 0x6c00b8923101e)))) (q (q (q (w 0x22600d871f0b82 0x841f885c10759 0x314c51380ed0006 0x22419e83571872) (w 0x94253871f0002 0x1ba2000c01b1222 0x49422a8461163a 0x129c00084070806)) (q (w 0x6c488871f004a 0x2041fa4001802e 0x6e2508c36802f 0x961a08431154d) (w 0x2260a381490f7d 0x286a048c1490fa9 0x33ac451409d862e 0x3fc069803281e3))) (q (q (w 0x1a84305403381fa 0x211a069c65b1526 0x1f8441f8841013a 0x2ccc216891a81f3) (w 0x28f449040fb894e 0x3fe1bb848a81fb 0x732099c3bf0755 0x1a0c55e41978c0a)) (q (w 0x22ca0e2c30f0362 0x287c41142018002 0x1a24341889a841f 0x21a427b888284b7) (w 0xf041d342a3912a 0xcee812887a85eb 0x283a1aec00116b1 0x1f74404858d0d0a)))))) (q (q (q (q (q (w 0x440187ff100e 0x1a0c342889886c7 0x1ffc472880686cb 0x106c47243859006) (w 0xe6e20d83848733 0x2de21cec00111a9 0x2c945f443a78002 0x13dc00087bc8757)) (q (w 0x1f947cd81c487a3 0x4430886910ce 0x42418786fc838b 0x2bc43ef43d38002) (w 0xf4a1ebc0010fe6 0x163456743d3871e 0x41b2887d0fd2 0x13dc1748a1a87b3))) (q (q (w 0x27e43a387a50aee 0x1a1476888d51166 0xba61c780010b1a 0xf9642683070675) (w 0x2d121f3cb4f1451 0x1f721f7c0011f32 0x1d243528807131e 0x16e456c841b096e)) (q (w 0x1fdc2688d7b1b46 0x203c40180010b7a 0x272c3e043f58b6e 0x1ff40d883070d0e) (w 0x5343ff880f100e 0x142c3fb8143029e 0x16dc2748a710b7a 0x8e46bf43f587ea)))) (q (q (q (w 0x40b58d3c87f7 0xe145468bbe87fb 0x2acc7da440d8a32 0x2b62217c2331656) (w 0x156c56e44338736 0x21241838fdc88cf 0x214c174885088db 0x1fbc17487ec88df)) (q (w 0x2024174880688e7 0x2aec4a6846d05d3 0x41fa836509a2 0x11f600086a688eb) (w 0x134423a8abf07c9 0xf9600083f506ca 0x11d6187810907dd 0xfd426882e90ffd))) (q (q (w 0x3bdc1c6873e85d3 0x2c9c10f8541123a 0xfcc3e7830d11fa 0x142c1b584130676) (w 0x27fc4a686210c3e 0x2aec810814f1936 0x21f41b284d107b2 0x2174000887b1102)) (q (w 0xba61fa83e505d2 0xfba186c3f51011 0x1f8c1f2c3071b46 0xfd41b284d108ea) (w 0x326c1b5859687df 0x188430f87fd177a 0x1c34268866f0cda 0x455d894d0d02))))) (q (q (q (q (w 0x124e18387fc8907 0xd9418683ef0906 0x104c28543ef87ea 0xfbe1f7880c8907) (w 0xd9426884750fb9 0x127445c44bd87ea 0x42c1c5861f0582 0x1fc20d84b7096a)) (q (w 0xdac1bb87d50916 0x221c41683431b16 0x2aec4ae83f310c6 0x127600088d50e56) (w 0x55a263c43904dd 0x166410f861f172a 0x176c2f086970716 0x434085854100fe))) (q (q (w 0x20143ff87f90f82 0x122c20d84b7096a 0x326c1b5841306ee 0x1cac3ba8795093a) (w 0x2aec46a88b312ba 0x53c28583f30b7e 0x134425e84e909da 0xd941f7807705d2)) (q (w 0x200c406800107ea 0x13b46e0865680ff 0x19b4309810b89d2 0x11b42378473060e) (w 0x134455d8475129a 0x16fc000807f07ea 0x1ba41838b04821b 0x87e2688d7b0fc6)))) (q (q (w 0xdfc5f481431e89 0x196c32b87fd0562 0x1a04386866d0c26 0x124c0008abb129a) (w 0x134423a821f1936 0x4340008abb129a 0x602086c07f07ea 0xd6c300865f0b8e)) (w 0x42c64d8ac50aaa 0x43f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95),(9,10847144907794660253719),(11,37783101309046414865981457),(12,130868802688602808906743815),(13,1139539912905384136),(18,8966171583096624423118),(25,46524764912514075155380630838503981073),(26,62870636635062723996123271),(29,1695790),(30,15637487750),(37,623997044361407791259945992392),(39,100065692762255),(40,75264598469620857803808968),(42,76473745650164371560194248),(43,1094498968694874259),(47,1139532216189706439),(49,15717511525130361974661126),(51,1892464),(52,623997044361407779714067169424),(53,1094492920978464918),(55,66498483964537087903039633),(56,581900130816645208529855160458),(57,66498447125093785481150608),(59,1116998822741934174),(61,968376736571383955),(63,41875712506512215898716895048228642875),(68,85771571175457),(72,1080943082922844193),(73,9298276011972355948638),(74,5030631862445306582659138649972768),(75,14362787991),(78,114852565058373786924490781),(83,435806883542358030672054009992),(85,7674638260567306018956),(87,111225898316026438285271081),(94,126033542186047456325828627),(105,75264635376617605148704950),(112,139103925969053),(120,73450766923757856256327884),(121,9187568539678377894089),(124,7707939643711617683618049972248634),(125,75264598474116210959696072),(126,1139528917117927584),(127,972895731106586825),(130,85837127803408787548905491),(131,8634067138824709456011),(133,9187577554024860942493),(134,2810224686199851151726968290604092717965991995),(135,2139948428184489377798),(137,986407629835854027),(145,119859250954395),(146,14228791503),(147,119859250946183),(152,120410483466397),(153,1053957225595887754),(155,6641548528797816602764),(156,1139547609419653304),(158,9335174031208804188328),(170,14361747479),(171,222104838832168),(179,13208413748962376736809),(182,66801232157986431163744398),(184,824257699600760999),(185,1859630),(192,574474002033400409435051335854),(193,1396233535987572774),(203,75264598447100660375011507),(209,138554573168781),(210,12953321529),(218,13355924648406880313355),(219,17531343052985563827470346),(220,32038452888361113923944458),(223,69521315270132644193656966),(226,5111781309109910651150291754770479),(230,9187577560622870315190),(243,1080969473349263407),(254,56524071293059089365827752),(256,3383424),(261,13208765039629923311714),(263,1116998272918487097),(271,5050921699991979146897612246450333),(276,98967926202513),(282,8892195431974849224860),(285,1139531666568175825),(287,1396198901371297842),(289,1080969475564880016),(290,8634112159971199967296),(292,17833685210871661313736710),(301,138554572284025),(302,282275719203508000156018958354),(304,8929210537655454359691),(314,41210936217154976201204749689232162950),(318,102816619380883),(321,297140974715081595626671513649),(323,130870499888155476302905373),(337,856730678146176996341057290266),(339,139104530079951),(353,11806492703664504217632),(355,972895728220422279),(359,106114751733806),(378,1053963823470985419),(388,963873136339771526),(389,114852675792889122365546525),(390,623988580995118678679262986299),(413,940906974040123966614305194044),(421,1925198),(430,9150404786065225777184),(432,1040450275608486038),(433,72544183235002225486962747),(434,136355549028477),(436,1035947225669755014),(441,4237642504136466491769222900821201007961079848),(444,995413729243398294),(446,1135044011537080521),(449,7121285486749355933850),(450,8634058124473125273682),(460,7785102518687781052495),(461,8634058127227139129436),(462,3506304),(467,562985691509030944),(469,38690238337060664039112736),(473,1630361895557636173),(478,198465338834984),(485,1139544862251368620),(488,4722848418613416288282),(489,309517351981630540618521722909),(491,74960116133581756702588956),(492,5030631858816684363827940768301115),(498,601686011922589267545496756283),(499,111228296568403003400085584),(501,76171477315281164759916679),(502,16644751449),(506,623994625734906224017009131579),(508,11142887365099632590862),(509,1121528811319795872),(510,4722830383870988599310),(512,116562259992721),(514,37480722275684918531293224),(518,41875712506516145350375020009479995484),(519,132505379938449),(526,34759827421229969580310534),(535,9187573055922455978161),(537,4746653365566989284954425950994524),(551,63140926257734053179022696360545189960),(563,1121528812863414441),(565,842270998598467723),(569,4868357707967505525086157099458588),(570,73446966471072129072193565),(574,2596457948433337581060219975884860),(577,118760745992337),(583,74055672591451736891768982),(593,136903762043084),(608,995407130629849244),(611,73450176591902205642440883),(614,8670960626972128403595),(635,12765628834750780792858),(636,626472622208523650350869545137),(648,61479310120983581885907971940762877992),(651,9335174031210683621558),(679,911232676960712175905661231149),(691,74962293209714411527602344),(705,130305953980587),(707,1135039056150757441),(713,1135013219774988304),(715,37783101318056363772248104),(717,3514641),(722,1925166),(729,1135037413930541228),(730,12322888959833724805134),(758,139104932995265),(759,130307833077937),(785,747805852612901954708832616486),(786,921139219441970303187357696050),(796,1139547061408899245),(816,9187577554574616494241),(829,9335169523761758757043),(832,28992077918),(839,213856219643910),(841,213308745809960),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(849,2810167),(850,3547451),(852,216057524879400),(853,11142297321521979711530),(855,181972664418344),(858,3514649),(860,126447528566823),(861,3547421),(862,220455571390504),(863,594277112914858664786458435626),(864,3187043),(865,179773641162792),(866,162181455118376),(867,1139547611231617208),(868,164380478373928),(869,911198831170329092483483123760),(870,218258695880776),(871,972895730502123655),(872,164378196393990),(878,316946806048744545341571121166),(879,3186995),(880,106114953126063),(882,222656742391880),(883,136355885244595),(884,9187577558973267247304),(885,284758853980834193189330411567),(886,1121515066820534441),(889,3547447),(891,4722789854223926706202),(892,34760233245086644238106650),(895,14020088512500852293692),(897,11806479192865622130736),(902,3547457),(903,139104932995244),(904,3099395317538511470598),(905,2332704912893443004169322554933270),(906,1824024375511933004),(907,118761216123083),(908,224306009833544),(909,100949254004974105169363023),(910,1842034374364004401),(916,3481935),(917,3514703),(920,3187027),(921,38690090862203210962714679),(923,11179690730671198224406),(925,3514711),(927,13356005721448725102666),(928,1121530463808848081),(931,3514715),(933,12802463769505168965646),(934,63145348290971402350547985950191345693),(935,837771247530205330),(938,9150639008432972570679),(939,3449191),(940,1914089222441615402),(948,32342381650910976496230442),(953,1099011915446534354),(958,134702725243050),(961,138555109056627),(967,1094493471136735379),(969,7627097171416228316220263823319101),(976,9003105606939157643476),(977,96718788228419618752167965),(979,38690238422652149052440636),(980,96718788480624496621125661),(984,4722789856972772868128),(986,4722929496601989464156),(987,28186771550),(988,28455207006),(989,38689869442725882091987023),(993,864786795631353905),(998,100949475365900790123339790),(1032,14832836817),(1033,783705505234690097),(1034,5111781311830436381587432015020166),(1035,73450729886136376067539078),(1038,8929174493463661822102),(1052,8929264569304701395113),(1057,1094495670428688586),(1082,842273747645841542),(1102,73450730016758360065032392),(1106,599232494425719926745372942378),(1107,4612109392529710120989),(1108,3449209),(1110,3383599),(1113,27717009502),(1114,4722911475605000609830),(1115,13872528070710125060161),(1116,4722911482202540408888),(1118,3481959),(1119,38689869460746878073749542),(1120,10470162465),(1121,4464634545523806421080),(1122,2629935),(1125,309519165923712737481087778833),(1126,38690090848697360352673840),(1128,133603213631658),(1129,11806425149669892284448),(1131,8855139778499468304443),(1133,11142315338119512449038),(1135,1094477525801844870),(1136,6368958884011645846577117779017768),(1137,11437526296992653131814),(1138,4722848418613416312911),(1140,69520134534379144305860742),(1141,13423141001),(1142,118211527385238),(1146,9003105606937009922230),(1147,139104596893867),(1149,120407261946010),(1150,4612194984016132948048),(1151,1139547611231568050),(1152,132505648357536),(1154,990912320115400731),(1156,132505648308384),(1157,842273746907775115),(1158,3449143),(1159,3121473),(1161,102814874558598),(1162,3383643),(1163,3416379),(1164,12802616916633994494044),(1165,9187514494833246453960),(1166,3099395317540793450536),(1167,121510733422799),(1168,139102718124192),(1169,16980353224),(1170,1139531664957218976),(1171,990912328437964954),(1172,1139531116141191322),(1173,100063276130355),(1174,3481903),(1177,3383607),(1180,11437765008663691845682),(1181,3449175),(1183,56522964240671049030950950),(1184,38689426680315922522431502),(1185,3547439),(1187,2810191),(1188,106114617548960),(1189,139103053766856),(1190,3416445),(1191,9187573042176412975271),(1192,869297544769192109),(1193,102816283844747),(1194,12550815883),(1195,842273745968119942),(1196,1139547611231699122),(1197,139104395960529),(1198,3416411),(1199,2842967),(1200,119853948723275),(1201,136352327803005),(1202,16644571265),(1203,1139547611097399480),(1204,1117010363989803073),(1205,1135022013384884302),(1206,1139547611231748312),(1207,136352327802993),(1208,1544791853705510950),(1210,132504104575136),(1211,990912328639307915),(1212,8929260079443331440723),(1213,1134992872366907451),(1214,8486340029205837258813),(1215,13208413754460270542886),(1216,128650578813027),(1217,133056611278947),(1218,102816619602090),(1219,3481969),(1221,3383659),(1224,136351858475181),(1225,38689094508318756245340177),(1226,121510733488328),(1227,3449203),(1229,8634062630277010899082),(1233,8486484158686758821927),(1236,136352328261805),(1238,12550750259),(1240,38690090848697360352739384),(1241,102816753819802),(1243,98967926169768),(1244,16926990841658739207225358),(1245,16624574905800796888285198),(1246,693273021172001792512732831754),(1247,1918659564040838266886),(1248,32340684347767820887670790),(1249,1630414672786972770),(1250,3416435),(1251,119857236893723),(1252,1670866251771428886),(1256,13651153631026661179442),(1257,32644945066125572801159182),(1259,132504104657056),(1260,9150639005139001606187),(1262,11585073224686030372890),(1263,13208332681418425950255),(1264,3121467),(1266,96718529974000387191210001),(1269,16980344949),(1270,105561236906039),(1273,1117027414004408500),(1274,9335174031210683580598),(1276,3481963),(1277,11585073225236054728730),(1278,109411771653779054783848495),(1279,3416427),(1280,16980476021),(1281,1103514963975757970),(1284,16980344941),(1285,38689574254271261716135983),(1286,13577366650333306880080),(1288,102815746121755),(1289,120411020452000),(1290,132505916866767),(1291,1080959577744744497),(1292,12322906976431257542726),(1293,14020088508102268911676),(1294,102816282927131),(1295,136352327213111),(1298,8486470663288824971398),(1299,118211393167510),(1300,13577366650333239574576),(1302,129207314825421),(1303,7084252354570109820987),(1304,9335169523209788121261),(1305,936862535503896711),(1306,972895731106144403),(1307,120410617782426),(1308,1914056233065988110),(1309,134704738697416),(1310,14564384972),(1313,16711885004),(1316,1090000867967975594),(1317,121510196502728),(1318,9298280542513307254996),(1319,14832853192),(1320,139102919458976),(1321,113643749973274493660618808),(1326,136903694680169),(1327,8486326530506415587462),(1329,8855306449626147848336),(1330,1859759),(1331,134156727500975),(1332,72544183234991230370684975),(1334,1116994424628740273),(1335,1116998822675251360),(1336,16174973137),(1337,69955552220664109067963232467118645286),(1339,136353804820640),(1340,9335151511563212071084),(1341,1094477526070542490),(1343,14765596832),(1344,111834567592453638510764082),(1345,8855486591412219510928),(1346,76473745663681218024734920),(1347,136902151110825),(1348,1094477526070509718),(1349,1094495120471548054),(1350,133605831188693),(1352,16980541659),(1353,136905573990569),(1354,8154384215269987958920),(1356,118209782145162),(1357,1094498968359362743),(1358,120960037953681),(1359,4612231017210527285304),(1360,4722789871818260496410),(1361,36573880323514957748928556),(1362,136903627784342),(1363,8634067138824709456076),(1364,11806479192865420607517),(1365,1053945129088696492),(1366,1080982672120594589),(1367,1099011914909311159),(1369,136902151184556),(1370,1396217599444312114),(1372,1035925232752582790),(1373,27918336094),(1374,4722789854223926640666),(1375,25569525854),(1376,824257699399393415),(1377,869291496448458889),(1378,8523368657785053659340),(1379,4722789853673566847002),(1381,4722789852024635015190),(1382,4722911470107442470962),(1384,118761685926023),(1386,1049444827861950624),(1388,8486475169637500305608),(1390,1121523865061089449),(1391,9187577558973267239112),(1392,136903963369680),(1394,623996742240588306150480822446),(1395,8486331036855090659496),(1397,15906570445),(1398,130306625142984),(1399,4722911475605470642232),(1401,13208413754460270772294),(1403,116010826260627),(1405,37783212016548400826384464),(1406,1121530463808970968),(1407,9187564034979104710865),(1408,972895731106103367),(1409,1080992019110232231),(1411,896342341883292443312474710090),(1412,9298276039463033012434),(1413,986403780672577675),(1414,8486470664938361307336),(1416,1085473625149415592),(1417,111229145118632043306876976),(1418,1117010369292337312),(1419,139104597409992),(1420,116011027546259),(1421,55501394366766112973369486450928992270),(1422,1040450275608510671),(1423,11806425149669825175584),(1424,101167352135815),(1425,1121530462130938039),(1426,21542994014),(1427,4612194984015461744688),(1429,132504104632497),(1431,133605831123122),(1432,316950432973840415854866948125),(1434,4464535439940503601184),(1435,119861331779735),(1436,195164521971718),(1437,120410483171473),(1438,13758603409),(1439,616559428347343398083389521968),(1440,11843386222601269084216),(1441,299615645461891771489036132384),(1443,8486331036855090684078),(1444,133603213631642),(1447,12953321521),(1448,4722929496601049923644),(1449,15975456864322930016288),(1450,4969712802281476021418593589100570),(1451,9187559539076595622088),(1453,492728548786953075409384194062),(1454,995414278797525149),(1456,1666466560019808338),(1457,1544798451580813394),(1458,284758853980834210783664201807),(1460,85222285721734),(1461,972895731106144394),(1462,41377110008942423982986738212496064716),(1463,792356889777898340815177252893),(1464,1139547609688015048),(1467,940909693458729988909940834361),(1469,316946806048744554688024018976),(1470,12549775387),(1471,3039579),(1472,12323321336185217474634),(1473,104576031423286146071412815),(1474,37480832969660159670714408),(1475,132503232192657),(1478,1139531116342124698),(1479,8929206035155875692742),(1480,222664862629960),(1481,132504104468625),(1483,1139544311555875029),(1485,7600923328665922953231),(1486,106114953126033),(1487,1085473625417711761),(1489,118207567044679),(1490,106115154411680),(1492,120409074057373),(1495,1396214294534086678),(1496,102816082534539),(1497,129205166907531),(1498,15200693613226860347424),(1499,8929215044004330766538),(1500,1090000317138518221),(1501,132505916833952),(1502,96718677800186443045756969),(1504,103367400792108542938767439),(1505,14161502355),(1506,8633918497494803005611),(1507,7708107968796173888456230609363004),(1508,132505916858528),(1509,1089990971021205705),(1510,8929264583050610270409),(1511,1666466566462398514),(1513,139104395952333),(1514,599233709292125307270466224332),(1515,1094477526137757862),(1516,76472675234545006568734776),(1517,136902151168176),(1518,8929061901822569136274),(1519,120960977551443),(1521,9298280542513307295960),(1522,9298280542513911234761),(1523,41875732786451682312077987517155360936),(1524,96718788498638895130804256),(1525,11806479192865622065184),(1526,616564265785070719723181252782),(1527,139103993299117),(1528,139104932823221),(1529,139103993299149),(1530,1089973926376145066),(1531,8929291613992276902068),(1533,4722888963654916227154),(1535,1121529912375042229),(1536,136901614297260),(1538,1139547611231748280),(1541,1094503914618151085),(1543,8892393620597372199057),(1545,130306826453197),(1546,9335174031209609765079),(1547,139104597450925),(1549,1121529911972421813),(1550,73450729886136926427529384),(1551,4206335084795594637352),(1552,100065692762251),(1554,76473745663680668939780273),(1555,1089991520709894349),(1556,9335174029561080512725),(1557,113809252556943),(1558,139104597401773),(1560,8929215044004330725581),(1561,1121530462131069129),(1562,13651153627726985224245),(1566,911199133549191296853885198444),(1567,136902151168160),(1568,121510599155912),(1569,1121529913046376658),(1570,73753441168080973772538068),(1571,1094477525197996179),(1572,1666430276136091730),(1574,76473708765688922161709228),(1575,12618090910408166268950),(1576,96718677547955175890878481),(1577,8966090515553747280019),(1578,1094477524124123270),(1579,1121529362820833482),(1581,1139547609419415733),(1582,139104932831449),(1583,139104932724896),(1584,9335174027911947329752),(1585,139104530170037),(1586,139104530301109),(1587,1950089428668301334),(1588,284754017687187866719888007194),(1589,8633913996085943459883),(1590,69521167673662056447795350),(1591,136903761993935),(1592,1121523865061171369),(1593,1139544862251368625),(1594,12953518129),(1595,1135041812513890484),(1596,76171514204269013099806900),(1598,37783396502006285545832488),(1599,104575551798932480008347677),(1600,74055672631994578025996458),(1601,972895730300936330),(1602,972895730904776839),(1603,32038674276311596202786826),(1604,102816082509963),(1605,136351656190009),(1606,1058448728716075162),(1607,94018647244934),(1608,8154384218563153469494),(1609,114852675792881974466011165),(1610,9298253506070055223452),(1611,11806479223652350337056),(1612,1747432393037717551),(1613,14832697501),(1615,1819489987075645487),(1616,16980476117),(1617,120409073991837),(1618,133605831155925),(1620,120960977551507),(1621,133603213615274),(1622,120960171901073),(1623,106114483224721),(1624,133603213394067),(1625,139102986313901),(1626,1121529913046163637),(1628,12550750355),(1631,85770296074299),(1632,73148129640485127040745618),(1635,85770296107069),(1636,124258908258418),(1637,13651113095330338922551),(1638,1103514961828012178),(1640,1094495120403939478),(1642,1950085030084952078),(1644,8966135548799832473746),(1646,1094498968963571890),(1647,1094498968963571893),(1648,6125438744705404038538038238920710),(1649,73450582456316567458594962),(1652,32644945066119525420056590),(1654,599232499111764944048062873734),(1655,31131758528153741401669642),(1657,8855274904080005603375),(1658,111829918476942290041921591),(1659,1878064824006098994),(1660,4722789847626051567654),(1661,11437499272096421175334),(1662,132504104665261),(1663,128107534688406),(1664,8744666513181148037259),(1667,4612109392530448465962),(1669,73450914547251691101208776),(1670,1080994218401956017),(1671,76473561182725832682512568),(1672,1089992620221554834),(1673,1062179152879045114432671850506),(1674,139102986543277),(1675,1139547609486712992),(1676,1121517268058628256),(1678,8634058074443668545626),(1681,13651113095330943262770),(1682,9335174031210079281335),(1683,139104597401805),(1684,1035942827086372998),(1685,79170139185167),(1686,113259361722383),(1687,76170370389031857075880091),(1689,105560699969583),(1690,13577312602188029632529),(1692,5050921700294099916831578119569564),(1693,111225898279992691517685777),(1696,1139547061408850093),(1697,1139547061408858292),(1698,9298276039463032791218),(1699,8486466149785069477952),(1700,995415378779332754),(1701,1139544861848199306),(1702,102816753819818),(1703,833262149740863630),(1704,1080994218401956011),(1707,139104597156013),(1708,1116998822675218605),(1709,8486484144393913065499),(1710,1139543762806513837),(1711,6774904225824438227951665614864398),(1712,112710680551572),(1713,968374537145409671),(1714,8929066406522781909138),(1715,7121253957702868238369),(1717,139104597450929),(1718,1974499),(1719,9298140916629864972444),(1720,139104933011692),(1721,76473561182699992212930731),(1722,1116994424628732072),(1724,869297544567799968),(1725,1135028616763613340),(1726,1135026966354985116),(1727,1121502421899878560),(1729,128651249983597),(1730,1139542662825058485),(1731,972895731106365586),(1732,6494042137350181625991),(1733,14228791441),(1734,130304208887976),(1735,1080992019110371495),(1736,9187577558973266985127),(1737,5111783787408652625982233968566452),(1738,13577348635934797389872),(1740,134705611301043),(1742,9187564045973885362352),(1744,1974378),(1745,85768014356507),(1746,1974318),(1747,12214345785),(1748,914332989407846546),(1749,139104932954293),(1750,1139547611097538781),(1751,132505916866772),(1752,16980533461),(1753,9335174032310597812440),(1754,11585037196439035723823),(1755,9298276039463033053394),(1756,4908912642396202648349303235002568),(1757,13355929156955920621615),(1758,2089320948200596116642836349575182),(1759,16979435613),(1760,1121524415823773900),(1761,1121502422369714342),(1762,128106997809320),(1764,16643727447),(1765,1121523865061171383),(1766,599232500292500697545736077446),(1767,134704335896755),(1768,73148720008353628869181578),(1770,133605830058035),(1771,1103483076057931942),(1772,7932924208295196156042),(1774,8597218685024632193230),(1775,106115221545133),(1776,8929061902373466046630),(1777,869293695404605585),(1778,111829881547431942942285874),(1779,76472675432724834878128272),(1780,132505177284623),(1781,1121514518809747640),(1782,990911229463224480),(1783,118211460300960),(1784,7822360836893427728552),(1785,121510733488343),(1786,128657693171867),(1787,9298276039463032750258),(1788,73146875099735434166681735),(1789,102265051635847),(1790,37783211921949165929889821),(1792,13208386729564038815782),(1793,279807396055062014500664606760),(1794,106115154485424),(1796,1892398),(1797,1121530461325631671),(1798,13208337187767973437478),(1799,599232499111769452597506064552),(1800,9298194954321929101383),(1801,8966153571994233585811),(1802,101167351849095),(1803,103371053301484930229534799),(1804,75264635363083714307678375),(1806,12953329680),(1807,869283246352506959),(1808,9298276032309361516649),(1809,9003105606939359002838),(1810,1080981022718935184),(1811,132504036917312),(1812,36271648864101102147436584),(1813,9335169527061367390388),(1814,1121530463808585905),(1816,9150675058121249792105),(1817,9150639029324163661929),(1818,842273747377537158),(1820,13355924648408021327914),(1823,56524108186546687029100686),(1824,1121528811319910573),(1825,102816283811987),(1826,1053945129424298158),(1827,69520023853914703256576147),(1828,16980476123),(1829,139104396075227),(1830,139104396075228),(1831,132504104657065),(1833,139102986346675),(1834,121510599254173),(1835,8486466157489234174016),(1836,12953518225),(1838,14905532195049333653533),(1839,73450729886136926427553966),(1840,842273747646120104),(1841,1135041812513841332),(1843,7505115550093248009750285254524978),(1844,8892366572059559641222),(1845,136903963312332),(1847,106115221545129),(1848,136902151102633),(1849,981896331747737756),(1850,108203325485551235583762502),(1852,74055672541911589020131474),(1853,113643749955257346237980728),(1855,1099011914909573335),(1856,1094495120471548039),(1857,990912328102273181),(1858,133605830647955),(1859,1058466323049701515),(1860,7121285486199533084817),(1861,1094477526137757831),(1862,6899911046515666509959),(1863,1121515614361501830),(1864,10403111055),(1865,1094498966681591986),(1866,12766200854575686836250),(1868,8154424767462272884882),(1869,136903225057464),(1871,9298262511619103187123),(1872,109412029908202684592807978),(1873,131951059410991),(1874,120410617364555),(1876,1040432681274720431),(1877,8523238036351483216022),(1880,128656685621323),(1881,76171514204247570341306537),(1882,9187568552321285021865),(1883,126457662332999),(1884,1121516718302814411),(1885,1892458),(1886,9298280542513306992820),(1887,11437499272096421175318),(1888,102816082665619),(1889,8486430115490425069607),(1890,8486484121854260568154),(1892,128646820257835),(1893,1094502817254269129),(1896,233104854622302),(1897,1139544311555645621),(1898,96718788444595699669393440),(1900,11437247068317056942099),(1903,747786514375139103323181146126),(1904,792357796103220073476047437872),(1906,136355549028417),(1908,106114617442449),(1910,1099011913835569335),(1911,972895731106341011),(1912,124806113878154),(1913,37783101309054662545375249),(1914,6863017558368784269427),(1915,37783396502000237560561704),(1916,69521278372144197561409710),(1917,842259452384067718),(1918,63145794043468081231188187460934246448),(1919,6125540256393235927987932551790632),(1920,13208337187768711438383),(1921,1914089222441812010),(1922,1121530463808970936),(1926,118757994504337),(1927,12550594707),(1928,8966135553199758000274),(1929,517286689427102108695301729244003095109658),(1930,1121529912375124149),(1931,58337496888945382551404692),(1932,120960776306895),(1934,136905372696736),(1935,117108727062668),(1936,139104933011676),(1937,38689869402176441069002778),(1938,1139531664957284528),(1939,13872496542763753201720),(1940,37783101250491923128770592),(1941,891425031574052344718489354278),(1942,132505984000209),(1943,1121510117407432849),(1944,136904030511321),(1945,954876934013632654),(1946,1396182408629633046),(1947,136902151151776),(1948,1121502421631434912),(1950,1121528812058255520),(1951,136903157973152),(1952,1121517817142968477),(1954,136903157612701),(1955,139104597270728),(1956,11142099159290017587238),(1957,950361788171845811),(1958,139104530170069),(1959,132505916383377),(1960,16980476061),(1961,120960172171409),(1962,139102718066848),(1963,1121531012155121824),(1964,1089998668676251814),(1965,623997044361407791257462661287),(1966,139104060121269),(1968,626472924366146514227314466984),(1969,9335174029561348587688),(1970,1139547611030438069),(1971,1139544311555612853),(1972,13429788193594314154028),(1973,4169387534761486311456),(1974,33798608172834084745915700856586253414964740284426),(1975,38689869460746878073782314),(1976,7261399777570449922909246547361830),(1979,136903963279520),(1980,139103053684881),(1981,76473745659174319862538454),(1982,1121528813198770333),(1983,13651113095329869389874),(1984,8117409651884519751819),(1985,108202661326189092844003375),(1986,9187573052623585460403),(1988,9298262516566905512115),(1989,76473745663672971553325268),(1990,9335174031209408135340),(1991,13651730088478953324594),(1992,599233708074473546525510582444),(1993,5111781310923742043885961525051439),(1994,9298239962829606625341),(1995,981870491076804751),(1999,53175245572228331539964286925090848782),(2000,1121528813870317752),(2001,5132051341127000919071551087108270),(2003,119857237680263),(2004,6490995067489639504846907622416416),(2006,134702188298408),(2007,9298275991627162460221),(2008,36574175430877293685628960),(2009,623997043402050974995499638963),(2011,108202698242195238399959087),(2012,133603213615258),(2013,8855491110951476633678),(2014,9150512902143969075257),(2015,139104060399773),(2016,1824007880823758854),(2017,936862535504150543),(2018,1121529913448792245),(2019,108203104088588605979025455),(2020,7626800101776696917023053826572344),(2021,1139544862251368629),(2022,15975961310911032246286),(2023,8855491099955487432747),(2024,1080963428250927248),(2026,106115154313361),(2028,1139547609419407541),(2029,8043708236831480209423),(2031,106114953125934),(2032,8965959893569615552647),(2037,73148129640485127041220768),(2038,6937153602757642903437406078885910),(2041,9298212957725321977899),(2044,616566985831122729758635704488),(2045,1085473625149341856),(2046,8855504605810728960144),(2047,76473745663672971553079447),(2048,106115221495975),(2049,8486371569801828384942),(2052,7121285486749557293206),(2055,11585257889863274291250),(2057,9187564043225643098295),(2058,75264487577461392254812304),(2059,38689795660254835544285201),(2060,1035937327380496551),(2062,8633918500243380732072),(2063,73450766806648320945479854),(2064,38690238436166247341867100),(2068,7342811698354348181614135569932316),(2070,9150512881256066572303),(2072,8855306450726129352848),(2073,1053939631262097546),(2075,623996742166819354150025224366),(2076,132506586898503),(2077,7121285486749557317782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542921 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37ac30880c70e9d 0x2d5437442e9891a 0x13446bd8da31236 0x246427b436b8002) (w 0x1a1c429438b8b1a 0xfd408683ef8d0a 0x3a6c3008180821b 0xd8a236c55506b6)) (q (w 0x142a1b1c3f50b7e 0x326c0858ac508da 0xd8c27484ed029e 0x42e03f810d0b8e) (w 0xd8e32b85330c11 0x2022236ceb10969 0xb6c263446f9b06 0x2c8c32d86090c16))) (q (q (w 0x1fbc1c587ec8927 0x368c1b5830f0fca 0x3c5c19b438b89a2 0x3b406c81271566) (w 0xba447682d70872 0x53c64d850b1d36 0x124c309862b0716 0x4341728519151a)) (q (w 0xba61fa810b00fe 0xdfc1c5c14f1e89 0x127656f86571af6 0x1fc0858cbf06d5) (w 0x1c409b436b87ea 0x3b400181271566 0xb5c24584390c02 0x142c74d837711da)))) (q (q (q (w 0x18ac1b5814f1936 0xfd417282e9093a 0x1c6085807f021a 0x1fe16e86ed1afd) (w 0x1c603886850619 0x1184085c3630915 0x1c4401410d88aa 0x96c4504071901e)) (q (w 0x258c23a87e2826f 0x96e253896307ca 0x1fa416681470755 0x134412d8881109a) (w 0x403884a712c6 0x11ca12dc0711caa 0xba62dc836508ea 0xba443d85b907b1))) (q (q (w 0x129c26885bf038a 0x71603885c70fee 0x219c3f2868308e9 0x165481442e990ba) (w 0x16dc55187f70fda 0x1fbc310861f0b7a 0x1e5416085410c96 0x1fac3ef83d713fe)) (q (w 0x11d455d88b30fe6 0x224a186c00100ee 0x16dc4ec87f307a6 0xc341b286830b7a) (w 0x21ea174c2e905ca 0x21f448e85b70b2a 0x188430f85490a8e 0x324c336864d1362))))) (q (q (q (q (w 0x209c4a687950582 0xc3c03b8abb1166 0x22043f488790d06 0x28f40e283af05d2) (w 0x1344253825b1caa 0x1c60008071092a 0x35fa0e2cb83100d 0x16344fe425b844e)) (q (w 0xc361c7873e85d3 0x203a1b1c3991611 0x2941c3407180e2 0xdae24188c0814b) (w 0xe66424868b10cd 0xeae440868b1099 0xf4e4b78ee510a5 0x41078acb1045))) (q (q (w 0x3364063861087af 0x40e243d9891a 0x1f743d4880c838b 0x4340870d0ffa) (w 0x13bc03843e592ca 0x1b3a1f2c3e507eb 0xdac491447381d6 0x13bc1f2814300e2)) (q (w 0x854194436b80e2 0x182c15080d287cb 0x248c2aa8cff0a32 0x12f631386570d8e) (w 0x2d4a263c07106d6 0x20243a483050d1a 0x368c25b87dd0ffa 0x317c0a188030002)))) (q (q (q (w 0x1344491855906fe 0x1b1c15886270cae 0x16fc6ee84ef0836 0xdac3138657098e) (w 0x6c4178436b80e2 0x131e3a486a5100e 0x200c0008da3096e 0x182c30482470836)) (q (w 0x16f43fb85b90a32 0x248c03844d589a2 0x13d60d8876889c3 0x146e433868910c5) (w 0x148e4498689111d 0x1526440868910f9 0x2b4430680c701d9 0x368c5504561891a))) (q (q (w 0x20322b4c8030002 0x158420d85690d12 0x2b1428c45619012 0xcfc19e86090adb) (w 0x5445c082748b33 0xcdc16a8d0109fe 0x1ca468786750796 0x13440e2838f0e8a)) (q (w 0x1fda2d6c001067a 0x182c533850d09ea 0x1fdc2e385ac8b5f 0x2417881b118e6) (w 0x1d2435285af048e 0x106c2a48da3038a 0x11cc28d85230b32 0x48c2b080770f1e)))))) (q (q (q (q (q (w 0x1c426884d509c2 0x4172836b05ea 0x2c6c402412387ea 0x1ffc0d8838f09ea) (w 0x1d144a18729100e 0x34b46d184b70e92 0x71620d88030002 0x16e40a8851907b2)) (q (w 0x1fdc26884e11212 0xbd6172836b0b7a 0x8cc2f881c51bb9 0x29c4484815102be) (w 0xbd42dc8e4f09c2 0xdac26885bd0fee 0x48c31786710c5a 0x15b41ec41c580e2))) (q (q (w 0x2034344880885eb 0xbd420d856907eb 0x1da17ac33d05ca 0x71427082f507ea) (w 0x48c316836b09a2 0x17c2091c00100e2 0x13bc09141c58466 0x31c306412380e2)) (q (w 0x54404a8d870c26 0x2b141bb850b0286 0x120a04ac48d0916 0x106c2b442f582a2) (w 0x139c49183f5012a 0x170c3fb84d109d6 0x1c41b581230b6e 0xfd204ac07109de)))) (q (q (q (w 0x25403b84838b6e 0x256000836b0246 0x14cc1a184550915 0x35c428c83cd0aaa) (w 0x124c16d815f185a 0x189c36386571526 0x1c4172836b012a 0x48e2528922812b)) (q (w 0xcba1b5c8d710a5 0x16a40e244939916 0x1c4091809489ab 0x25611b8d7e80e3) (w 0x258c450868b10b1 0x2abc1348ae489c3 0x13442dc843289eb 0x2c22219cd7b09c2))) (q (q (w 0x16e41cdc5190736 0x1384268843308b6 0x14ce286830c8867 0x1e9420d898b1612) (w 0x210418b80f908fa 0x20fc42387e1106a 0x214207cc4e1106e 0xd7442c88530f4e)) (q (w 0x3eba2a4c00109c2 0x47ca8c911f62 0x13442a487fd0ac3 0x73c4d4807a8a93) (w 0xbe47d380590012 0x13cc2a4826911a2 0x1c407c85c70fee 0x1f7203dc43309a2))))) (q (q (q (q (w 0x331c40740f9828e 0x3e607c87fc8a93 0x1344270839b00f6 0x27fc3098b0680f7) (w 0xe3c55d902111ca 0x122c29c8ad88737 0x1ec22a8a8d0942 0x1c43fd407b9af6)) (q (w 0x15b622a8b0c8ad3 0xb1e54482c7102d 0x15862b08c8b0655 0x1a0438684e10ffa) (w 0x1666000814309c2 0x29ec2d6c1011541 0x13442cc84f50b0a 0x13cc2e187f709c2))) (q (q (w 0x13f456c80010836 0x16fc2b685690b6e 0x26c22cccd7b00f6 0x215c429884f041e) (w 0x1384340870d0ac2 0x16646b745618002 0x1ec6bd85bf0ada 0x2cdc7d38a5e8b33)) (q (w 0x2b942c2860d14f6 0x12542b0826909ea 0x170c3fb85b70b32 0x16fc2b684f30ad2) (w 0x1ee07c8d7b00f6 0x13442198abf0675 0x220c3f4831709c2 0xcee000807b109a)))) (q (q (q (w 0x170c3fb81471ed5 0xc5c19d85b710fa 0x1ec44187e9109a 0x14cc304407b8002) (w 0x41cd433b8836 0x10ce341880c8737 0x17c227ac80f070a 0x203a299c56715aa)) (q (w 0x106c27a44338866 0x16e46b6856d1612 0x4da27acd7b09a2 0xe6c3ff413786ca) (w 0x4dc40788071012 0xd9640184f509a2 0x9fc059861f04b9 0x24e445c829b0a8e))) (q (q (w 0x20b4160816b15de 0x1bcc24a8899110e 0x19ba12ec0010d02 0x187c63e86e51cba) (w 0x1fac2a5854d0c42 0x1e944d88aef1172 0x13440d280011166 0x12542e185f304ba)) (q (w 0x409b8f92834b 0x20340d2880e84bb 0xebc038825d1ade 0x24c27985c30fee) (w 0x16dc2b68001026e 0xd942df807b1af6 0x19b43098b6e80f7 0x1d2448a870d0f4a))))))) (q (q (q (q (q (q (w 0xe3c3438317096a 0x20fc42387e1106a 0x24e000883b106e 0x18140d2c5ad05f1) (w 0x146420d84a701a6 0x2aa212ec91b0002 0x209c45987050576 0x97444187e9109a)) (q (w 0x129c07d8d6f0286 0xf42f8425d8002 0x4840298b87152a 0xbe416380eb02a6) (w 0x13cc1e6825d04d2 0x10e404985bd196a 0x16e428c891b0836 0x3ec6b7814314e2))) (q (q (w 0x1ec2688071094e 0x1a1c3fe403d9af6 0x1a1c4264093901e 0x24c01e425d9106) (w 0x372c2ad8ff8807b 0xd96000846c858f 0x7ec0af81a703d1 0x1fe42f8816b0ab6)) (q (w 0x1d244a1842f100a 0x200c28c8cb506ca 0x1fdc69687fb058e 0x106c01e85bd02a2) (w 0x16e41e683cf1236 0x3ec53884f31ade 0x129c6bd807109a2 0xaec416403d80f6)))) (q (q (q (w 0x3ee18b8ed51552 0x19b420d86130215 0x1c1c48a894d06ca 0x1f7418b80fb0e0a) (w 0x3ee40783ef0ffa 0x484085c05911a1 0x3ec134878f05f2 0x13442e387f70ff6)) (q (w 0x129c0a1803d00e2 0x243c76a40fb80f6 0x171c18b809d0fee 0x213443d887d04ba) (w 0x134407d88830fd2 0x2aea07dc143007a 0x48212ec00107de 0x1fec163c2f912a6))) (q (q (w 0x10e425386e90c0a 0x35ec03880fb1236 0x14207dc03d00f6 0x311a086c4a7021a) (w 0x40435f8d87034e 0x41b284f70836 0x1ca470f83de86cb 0x20241c783650e8a)) (q (w 0x1ffc40380011a5a 0xd9416b901e86cb 0x171c3fb88030ff6 0x20221b2c151094e) (w 0x203c1c2842f8d0a 0x3ec1b2891b0836 0x134401e810d1ade 0x1ec2538d7b00e2))))) (q (q (q (q (w 0x1f1207dc5b7007b 0x2d42086c7d102d6 0x48417c43658002 0x18042c487fb0396) (w 0xf3407d86e90c0a 0x15b421c8a4b09e6 0x129c01e85bf1236 0xf60388d7b00f6)) (q (w 0x315203dceef1b0d 0x2c9424940fb9762 0x13d620d8b0088db 0x1234248841b16b5) (w 0x3ac54445478002 0x16477d454d82fe 0x103202cc8d11692 0x103626885b909c2))) (q (q (w 0x2d246588e7905f1 0x29c42ac8d2f0cae 0x15a427684a71936 0x1464546803d081a) (w 0x2a341b1440d8b72 0x211434185b90a32 0x134441b883f108e 0x35d46a2436380e2)) (q (w 0x53c19b83350472 0x16e428c8561a06e 0xf420685bd06c6 0x53c538850a86c7) (w 0x14645468567894e 0xf41b185998b72 0x16f42b04363881a 0xd8c41d85b90a32)))) (q (q (q (w 0x166401e840d00e2 0x3bda1b1c03d081a 0x1e941868669015e 0x1d1448a898713f2) (w 0xe3c23e84b5062a 0x2b12057c0010b1a 0x103627484ed1caa 0x210442280af0836)) (q (w 0x20dc41f8847106a 0x2be270851f09a2 0x134430380010349 0x696206841b09c2) (w 0xf5c0fb88c50925 0x79c6968247034e 0x4d40a682f905f6 0x449f43d78286))) (q (q (w 0x14f40b08c83022a 0x142c6c5837f03ce 0x171c3fb84e107ae 0x124406d81a509d2) (w 0x69672a8c9b06b6 0x6960d2854d00b1 0x3ee5d88efb01f5 0xf41b181a5015d)) (q (w 0x129c10f40af80e2 0x223a0d2c4e909da 0xc34404421f963e 0x2ba1ebc80f100e) (w 0x2be401803d034a 0x395428589911be1 0xcdc19a819b09d2 0x4dc0a780770b8e)))))) (q (q (q (q (q (w 0x2bc1b1803d0002 0xe12057c03d034a 0x2c2420d813709a2 0xd8c0578519151a) (w 0x20fc268839a881b 0x211c4208685106e 0xac411f8cfe8737 0x182c32d8657048e)) (q (w 0x1ed43db8613121a 0x29ea11fc001104a 0x2448985cb038e 0xfbc11f847300ae) (w 0x8fe28c88691f76 0x40425b895d04b9 0x106c069860505f2 0x428c80fb15a2))) (q (q (w 0x2ad2069c4a709a2 0x18442468deb048e 0x23943db841b121a 0x134406988951066) (w 0x42538c9b0a32 0x3ee03d861081a7 0x326c11f80d30b95 0x1034038839b094e)) (q (w 0x134401e8363015e 0xfbc2c3885881a7 0x9760e38008847f 0x34a1f7c47300b1) (w 0x129c64d83ef047e 0xd8c038840d0736 0x1b842e540d3807a 0x32d4069814f066e)))) (q (q (q (w 0x1c401e83630736 0x200c0578519081a 0x2ba069c5c3015f 0x85423643638b6e) (w 0x2334402439b8002 0xe6c0a1850b07e6 0x409b8809042a 0xaf4539439b901a)) (q (w 0xe6e72a839a87df 0xa741c880b7021d 0x106c06d84b5096e 0xd141a8848b0922) (w 0x215c411816b12fe 0xe6c4248853109e 0x1edc4ae890d0eae 0x4dc09484d11576))) (q (q (w 0x1c43fb80011caa 0x2bc06983630b7e 0x298c5364071807a 0x53c17a8337066a) (w 0x34c72a8c9b00e2 0x2052038c363007a 0x326c3c784731226 0xf403885bf1caa)) (q (w 0xa5a038c569015e 0x1edc05bc90d0d72 0x34b40fb410f8002 0x11542308eec86c7) (w 0x16140cb8d868723 0x4d417d8cb105f2 0x287425b4197894e 0x2aec4a1895d03ee))))) (q (q (q (q (w 0x106c30280010d02 0x79c69686570916 0x3d146c5837f06ee 0x326c27484d1032e) (w 0x16dc11f87f7094e 0x2bc038856901a6 0x366417b4197807a 0xea40f281dd0b12)) (q (w 0xcdc7a2849d1be2 0x53c2b3807f1766 0x2bc2b480d3032e 0xf40d284ed09d2) (w 0x15a203fc071094e 0x326c03f847300b2 0xf6038803d094e 0x166443816b1059))) (q (q (w 0x1eda01ec03d1005 0x375408740718002 0x1fdc2688519070a 0x1ff440682bd0b7a) (w 0x1fe3fc89650b72 0x2b1420d83d30709 0x139c27584d10246 0x2eba057c03d00fe)) (q (w 0xde430886f301b6 0x1344472841b0d02 0x146415e88070002 0x34e1e9880d0ffa) (w 0x200a087c0011669 0x1ffc03f84eb01a6 0x1fe3fc803d015e 0x3b0c46983ef0e11)))) (q (q (q (w 0x2be42f8541104a 0xfbc0a187791625 0x150410a8ec3015e 0x2094431885f0246) (w 0xf4c42488671f7a 0x5ac2a083ee815f 0xaf44698709100a 0x1fdc1e98809101a)) (q (w 0x1fc2df85b70b86 0xfdc04086dc81a7 0x65e42987c903ce 0x34e3fc80d30ff9) (w 0x48c2858d8b0111 0x6960a1803d09ce 0x362c411816b032d 0x214c09185410a16))) (q (q (w 0x50c0d2884f10ae 0x139c3fb80af01a6 0x170c2df85b707a6 0xf4277803d00fe) (w 0x71c7d3800880ff 0x10e430282f705f2 0xf2c6398d58815f 0x65e491803c81a7)) (q (w 0x18140d2cfa705f1 0x124421c80d301da 0xcfc1ad85b9158a 0x151a11fc33d147a) (w 0xe1c4038489071e 0x179c0af8333033e 0x3b4c33a8c170bc6 0x200c28c80fb0a32)))))))) (q (q (q (q (q (q (q (w 0x10e43ff82c70c0a 0x29c43fb8d2d01f6 0x28f417a833f0b7a 0x67e11f8519067a) (w 0x172c06980af01f5 0x28f411f8519033e 0x15a42688197067a 0x19d2057c03d00fe)) (q (w 0x16142bd82f70c06 0x67e0008aa0832f 0x5ac2a08e1f0db9 0x203440288091d46) (w 0x1ffc53787f907ea 0x34b40cb8ed30b6e 0x48c17a85c30fee 0x1fc05785bf1246))) (q (q (w 0xf4277803d0ad2 0x2be4b0880680ff 0x30920cbc4a70979 0x65c03f423f8336) (w 0x3e9c17e4197807a 0x3e146b880ed0b02 0x195c6ee8cff0872 0x189c2b484a71246)) (q (w 0x1fc0cb89f50b7e 0x3b467f4197807a 0xbec65c89231f4e 0x195c54982db1b1a) (w 0x19d41e684a30d8e 0x1fc3138569032e 0x1fe01e84ef007a 0x2d244688473191d)))) (q (q (q (w 0x15e02b89230246 0x41c7874b0969 0x2f5c4d483ca832f 0x48c562853b0c02) (w 0x13ac02b85191ada 0x15a403f8391007a 0xe6e4d48e8a86b7 0x2342085c10b1691)) (q (w 0xd6c01e80570b0a 0x123a1adc07f0ad2 0x48c28c85391532 0x9a417b8d4b00ae) (w 0xf42b4807f0216 0x16dc2df8fa280af 0x15c13482f70392 0x1fc01e835b0ad2))) (q (q (w 0x1534085800880af 0xd6e3138eed0872 0x30043638b370555 0x3bb41ad85191816) (w 0x15a43138d2504d2 0xf601e807f00ae 0xf456c856d1b71 0x326c72a8bcc80af)) (q (w 0xd6e6ec82ae80ff 0x12e21e9c00108f1 0x425b43ef8002 0x11b600084b4881b) (w 0x120223cc00108fd 0x423d447d8002 0x11fe00084ba88f7 0xf821efc00107bd))))) (q (q (q (q (w 0x41ee43e18002 0xf8e00083e287bb 0x229a240c0010e6d 0x454f448f8002) (w 0x12760008aca8927 0x22e225ac0011599 0x434044b78002 0x12ee0008aba8973)) (q (w 0x1cca25ec0010f71 0x456344e18002 0x14f6000874c8a73 0x341a2a3c0011661) (w 0x463f45618002 0x15b600088fc8ad3 0x2fea2bdc001117d 0x446145858002))) (q (q (w 0x16260008d5e8b0f 0x3bca2ccc0010ded 0x476845ad8002 0x178e0008f128b5f) (w 0x2c9a300c0011415 0x479446038002 0x183e00087b08c0f 0x33e230bc0011edd)) (q (w 0x44a0461f8002 0x191e0008dbc8c7b 0x3ec232ec0011579 0x47b546698002) (w 0x19fe0008f228cdf 0x4082340c0011361 0x480b46918002 0x1a7e0008fec8d3b)))) (q (q (q (w 0x1da350c00115dd 0x44c940778002 0x1ab600088cc8d4f 0x15a000c00117b1) (w 0x156c63846b7949e 0x156c16e8c790d73 0x11e235fc5ed02b6 0x35b430446cf8e76)) (q (w 0x5560aa87f88da7 0x1b6643b86871095 0xcc455985ab0be1 0x1bcc14c87f88dbb) (w 0x1b640aa847b0e7a 0x29c42848a430dba 0x91c24a82b10caa 0x1a1c41146dd894e))) (q (q (w 0x1a1c42746e39066 0x25c41e946e5911a 0x38443438e568ddb 0x1b8c372816b0dda) (w 0x14fc2f583330db2 0x129c24a86dd0cb2 0x17ac5ed46d98b76 0x1b6404982d70cb2)) (q (w 0x182c2dc85bd0fee 0x2a14369841b1ada 0x15c47c146d3895a 0x1b6639488bd07c6) (w 0x71236ecb2b0665 0x18ac36e41c58b56 0x194c2568a850126 0x18ac0af45ab8da6)))))) (q (q (q (q (q (w 0x16ac6d746d38f42 0x16ac25585028b57 0x16ac25586290e82 0xc3c6da45ab9016) (w 0x216442887e3106a 0x66c2d985f08dc7 0x35b43d045b382b2 0x1b9631384e709ba)) (q (w 0x1b942538dad0cad 0x35b407d46e58c4e 0xcf42b38d39086a 0x15646e58411067e) (w 0x26ec36c86ee81f7 0x201c3fc816b0532 0x34b43ff88011d6e 0x5543088247100a))) (q (q (w 0x5ac633873c8acf 0x201475b87f908fa 0x159c20d88010db3 0x16dc6b685b902aa) (w 0xbd42de87f70b76 0x156432f82b11b96 0x16ac372809301f6 0x53c4ba40fb9016)) (q (w 0x71432883328acf 0x8cc2b384f3078e 0x293c01e87a10da6 0x3ec2dd8d6d151a) (w 0x16ac37280930d72 0x194c19a40fb9016 0x1b940498d6d0f42 0x13f425384ab1016)))) (q (q (q (w 0x12b44ca85ab01f6 0x293a07dc5ab01f6 0x17cc2f68f3117ca 0xd045b643c781f6) (w 0x16dc2dd8daf0a06 0x3b7c75b84808acf 0x400c40081550ff6 0x196463b828b0efa)) (q (w 0x17c40e782070662 0x34b424a85ed038a 0x17ac19941c58fee 0x2a747f581c50caa) (w 0x2f541e1839f0816 0x159c25584a7176e 0x16dc2dc85bd078e 0x71607d85f30b76))) (q (q (w 0x200440184230db1 0x20141a98698873f 0x12541b790130e32 0xaac06d847b08fa) (w 0x35412387f905ae 0xbb44fd806100ca 0x24ec0978105025a 0x1d243a186bb0d4a)) (q (w 0x368c269830f0ad2 0x1f7440787fb0846 0x50c2f688030f82 0x71407d8151029e) (w 0x15a082c80101ab 0x115c096cdaf0b76 0x2f9432f865b0aa6 0x2b82097c4a70bda))))) (q (q (q (q (w 0x195c09684550bd2 0x4bc16d8e6315fa 0x414253848d17ca 0x3ec2f981c50bda) (w 0x115c3a08ae0820b 0x324222844308aa 0x3ec2f981c5166e 0x16e41b34105820a)) (q (w 0x17b4568848b17ca 0x35440080fb0be6 0x4b42538800825b 0x3562dd810501aa) (w 0x15c5708aff1b5d 0x7142dc85bb1236 0x17b407d85f317ca 0x3c3c0774057894e))) (q (q (w 0x39841558dc31d1a 0x41616b8e411d6a 0x19642db81cf0ef9 0x1afc0af83330bd6) (w 0x35467e80fb0be6 0x2554004412d800e 0x53c0d280d5025a 0x38b2096c0d5038a)) (q (w 0xccc096815f0516 0x3ec2f986bf19fa 0x16e42dd839e825b 0x4b4158815501f6) (w 0x15c08281c50fee 0x16f407d85f301aa 0x356217880e80af 0x4b619982db17e9)))) (q (q (q (w 0x3caa097cab30665 0x6f409741a582c2 0x1a14407412d825a 0x1fe26f807e825f) (w 0x196a0e2c2171c11 0x32121b7c2d31bae 0x375c782439f81d6 0x1c07743c785a6)) (q (w 0x2e4388442f8006 0x61c0fa40b98896 0x112e0c88e28888b 0x3e7a222c4451dfd) (w 0xca2240c70d1286 0x1a5c0ab82b30602 0x58c0b481a9035e 0x1c344a181f903ee))) (q (q (w 0x159e1e48a488aa7 0x80438687a5178d 0x16ae34383070972 0x12e22f4c94d0975) (w 0x6c429c45eb8e1a 0x634580008cab 0x292235cc3171da9 0x12bc57546bb8982)) (q (w 0x16d44a38bc08d7f 0xfc42e08df48da7 0x67a37ac4ff0ddb 0x1a3440446f78846) (w 0x1c3c40646fd8ffa 0x1c8e28788928e3f 0x1fda397c3c10751 0x2bfc281473383f2))))))) (q (q (q (q (q (q (w 0x16e456c86b71b5e 0x16ec12147378b76 0x35345fa42438b92 0x33d45bf85688e73) (w 0x224c34588508e7b 0x1d362dd86fc8e97 0x13da3a7c9691095 0x290c44547538e8e)) (q (w 0x208a345c84f0d16 0x12ac4b2476381c6 0x83e645820e8ecb 0x11b23b4c4dd17a9) (w 0x162c4ae867909a2 0x2f045b284230e6a 0x1d3c3b483ab071e 0x12540498a3d0d16))) (q (q (w 0xe663a5874d0732 0xe621d5c4eb17a5 0x24c1d585b70b72 0xeac521880b0eca) (w 0x3ec4b243998126 0xe6637e83990be6 0x14621d5cb6307a5 0x534283468b8a62)) (q (w 0x2dfc67a473589de 0x1d366ee86568e97 0x24247aa474f95fa 0x10f66dc843c8ecb) (w 0x31842f8476b8c62 0x1ddc27782348eef 0x156420889091b5e 0x24c4b28399067e)))) (q (q (q (w 0x36cc33e42358dfa 0x1bf42d489650732 0x24c11a89230126 0x1bf44b280930e1e) (w 0x8d61008bb48127 0x1c3a1ccc8db100d 0x108c23e46fd82ba 0x17ae2f5832a8eef)) (q (w 0x1de62fd899700e1 0x1dd23bdc2350ff9 0x158a3bfc5e10402 0x3ef44244563833a) (w 0x1e1611085de8f03 0x21a223ac4d308e9 0x1cec23e478f8d0a 0x17a62f4866a8f2f))) (q (q (w 0x8d23ccc0930739 0x3e3c1c2479b842a 0x202c25d8423138a 0x22423cec0931002) (w 0x1e7e27b886f0dee 0x108c3d3ccf70975 0x1eae16a8e6e8f53 0x377c3d581fd0665)) (q (w 0x1eae39484bc83fb 0x1ba3acc7590979 0xb6c7e2406f89da 0x1ec616d83328f5b) (w 0x17a23d9c9f90979 0x8d22f4c58d0d0a 0x55424e47b58576 0x1ee606782728f6f))))) (q (q (q (q (w 0x350a3cdc68d0f35 0x1ce23dec73903c2 0x1efe0ee81e51ae2 0x1a520c1c6f30305) (w 0x9ec34a47c98166 0x19dc31881248d2b 0x2df414e47cb8a06 0x9453f83428faf)) (q (w 0x1f9e7a98151153a 0x1e4a3f8ce7102bd 0x19d23c9c6130b16 0x3d746a148158efa) (w 0x206e14a8f2a9033 0x3e8240fc2c1096d 0x3ce2418cf0518ee 0x33f2436c97507f6))) (q (q (w 0x1d62439c5ed1322 0x3a1474c4759871e 0x17c2448c2f90c22 0x33421f489f881e) (w 0x2aaa451c455097e 0x229e132815d0b6e 0x202c211838f08fd 0x22ae3ff8803100e)) (q (w 0xe5a457c92d0979 0x1eac38d48b18762 0xcd40cd89b68e37 0xc1432e47ab866e) (w 0x13f41c348b38212 0xe7245cc4ff1246 0x24a367c34d0d9e 0x129400d48bb866a)))) (q (q (q (w 0x13146d484c88037 0x168c6408c2c917f 0x23167e883329187 0xc6e18c831b0d25) (w 0x231e57084a70d6d 0x3132464c2070469 0x14c17f48cd9b0a 0x57a17fc1c71a9e)) (q (w 0x297429448cf92a2 0x1c43678757092a 0x12ea46ac34d0a1e 0x1ecc2bc48d78126) (w 0x1dee049877a8f67 0x58446cc8af03f1 0x15262a4860e91bb 0x7d2473c2e10665))) (q (q (w 0x1a141ce48ef842a 0x7f616881fc91e3 0x11e423e84490851 0x46c5e1899a8853) (w 0x2f6c1394449800e 0x23ce17d82f92066 0x3eca47cc0cb1f2d 0x3af42b2833f0702)) (q (w 0x1de247ec25f04d2 0x271454047798a1e 0x241e405890391ae 0x200440288d5100d) (w 0xd8a46ac0931016 0x34ec3e0436383ce 0x4bc34e490f9012 0x235646a87fe9223)))))) (q (q (q (q (q (w 0x2352489c2151451 0x184c48349158b8e 0x1b8419949198cb6 0x19e40ce88b88dc3) (w 0xbec479857f136e 0x7942be85b091e7 0x246e33c84c50786 0x1ffa497c2a10665)) (q (w 0x203c3e088070b5a 0x23f42e285bf1012 0x21d407581051d66 0xa84744820704d2) (w 0x280c48d4931925e 0x99c4988a9109ba 0x21d40758269020a 0x3acc1c14105925e))) (q (q (w 0x53c082812111e6 0x9a4370892f187e 0xa400e825f04ce 0x3dda082c2a110ea) (w 0xe0e64d8b3d029a 0x2024407846f0bb9 0x2a40ef81ce8dc3 0x1fdc2e4891491e7)) (q (w 0x11bc4c385dd042a 0x20243fe880f097a 0x41404980eb01b6 0x9a475e853f10ea) (w 0x248248ac25f0542 0x31bc614491b9a2e 0x13ac1d6492f824a 0xf0c33c493189ba)))) (q (q (q (w 0xfc449885031486 0x2dc2498c5cb125e 0x15540af89231a2a 0x345249acf590aae) (w 0x172446a493789d6 0x9a448a89351262 0x385415280db04be 0x414150802901d6)) (q (w 0x70c524491590ea 0x57c26e86710e5e 0xd0c74d855f0a06 0x290c32d865f1852) (w 0x1cbc2758bf28e5f 0x79c48787fe8e5f 0xf1452449318126 0x2a449841a38346))) (q (q (w 0x2a41df85668153 0x85440440a98346 0xe0c07c87fd0a92 0x261c05481a706c6) (w 0x24c25c84bd1286 0x157c0ce853f0fee 0x17043978ebd11fa 0x41448a85c30b7e)) (q (w 0x9a443a8e15003a 0x2022054c25f0542 0x24542e187f71a66 0x1dfc40441a3820a) (w 0x12c28183f30346 0x14fc2af80a91486 0x17043978ebd11fa 0x97c13489150b7e))))) (q (q (q (q (w 0x12e08280930542 0x12b4521892317a5 0x16ec46a40a992ce 0x12c2db80a91062) (w 0x9a443a80eb020a 0x12e15080db04be 0x128c1a48b9102ad 0x186c20d81650916)) (q (w 0x23543ff8367089a 0x17ec2ff85290a56 0x22f42db89830b76 0x1fdc46b84bd138a) (w 0x74467e85bd0126 0x15642ad880502be 0x3af4418880f0a7e 0xc06d825f048e))) (q (q (w 0x9a440582a10096 0x184c52489028153 0x242c2dc867500b6 0x1c3c0ac85a90382) (w 0x91c40580a90bda 0x1fb202dc04b04d2 0x1a7c42e40a99a46 0x68e50b860e820b)) (q (w 0x12c001811d1c69 0x152622b844286c7 0x197c2a485c71bb9 0x9a41b184a70cb6) (w 0x12c00180ef0542 0x1aea1b1c7f704ce 0x7040f445678396 0x1a7e57080ee83d3)))) (q (q (q (w 0x1aee44d821510b1 0x3a24077806915c1 0xd047c4805b0666 0xc747865b1d3e) (w 0xa8413482670096 0x13347398a4880d3 0x2cfc2c5846f0396 0x1f744078317042a)) (q (w 0x16c1b188090ffa 0x3a3c32d8f891cc6 0x99c12f804b0006 0x1a603482a104d2) (w 0x1a423281151f01 0x3a3c32d8e9f1f12 0x12c00182a104ce 0x35441e4869e80d3))) (q (q (w 0x19e402d80030396 0x456133804b00d2 0x3bc2538deb15d9 0x45417d811d0a92) (w 0x9a433b86790c62 0xa84025800304ce 0x159c2e5411580d2 0x196c32f86710aaa)) (q (w 0x4542778923095a 0x16c025826900d2 0x1a61b181eb0542 0x202208ace8f0cb5) (w 0x12ac09c43638cde 0x6742e288fc8273 0x16c1348ebd0666 0x16e12f82a100d2))))))))) (q (q (q (q (q (q (q (q (w 0x3bc49184dd01e5 0x9a402d8e8f0f96 0x1a4025800304ce 0xdec376890a80b7) (w 0x3a3a232ce9b0abe 0x99c12389190006 0x9a402d82a10096 0x1a42e280690b82)) (q (w 0xb642ad8ebc8097 0x1a610987c080b7 0x16c1568eab1eb5 0x97c134815f05b2) (w 0x393c0af405b8096 0x5c60fe817084cf 0x72c0fecf0f0011 0x5c40af89851c8a))) (q (q (w 0x116622c84408543 0x13360c9823f1bc1 0x1a7e38688d31011 0x112a397c3f707c1) (w 0x534797437586ea 0x1dfe07184788897 0x1bd23f6ca430cbd 0x2ae480c86791c2a)) (q (w 0x30fc2e282fb17ce 0x1bd616b833302b2 0x400a418c5c90ffd 0xa9403b82d70b8a) (w 0x26c70e8c3e9137 0x189c63948d580ee 0xc3c27e8b3e922b 0x29a423787dd117e)))) (q (q (q (w 0x24c63fd89199012 0x13f459b8dfb124d 0x373c59181151c16 0x31c03b82d71262) (w 0x170448a880f029e 0x2f6c1038fd11bc2 0x235403b8dc305ae 0x1dc61f87f71136)) (q (w 0x7d676481f49137 0x7d246ac14f187d 0x1fdc5ed8207115e 0xb5c44d82ad02c2) (w 0x5447ea41f580ee 0x17040fa87fa9137 0x2f6a0fac8310ffe 0xb5480049278462))) (q (q (w 0x30140ce83329263 0xb540ad89311bc2 0x1a1448c8840927b 0x19646e7834b101e) (w 0x39c4103819d0fee 0x370c063814f17b6 0x24f40fa8931055a 0x1e3c431491985aa)) (q (w 0xb5448c83348f1f 0x7d248cc1f507ea 0x4f4707493187ea 0x1ffc16b90310b8a) (w 0x4f649889191136 0x170c16b8ddf1ec5 0x4f64988919027a 0x3c543d68d8f1b85))))) (q (q (q (q (w 0x4f4407426384c6 0x16ec0fa88090d0a 0x7d64e98806827b 0xfbe6d184c707dd) (w 0x219a09ec13d0ffd 0x246603b84c78d06 0x400c72f8eb311f9 0xaa247ec2d717b6)) (q (w 0x377c81d804b02e2 0x172428d417185ae 0x146e09e817100ee 0x2d2470984dd0241) (w 0x7040f088190cf2 0x24c61fa80769033 0xab229bc5371605 0xb5c6e1893d8096))) (q (q (w 0x77437a87fe927f 0x12c804833303ca 0x24c449f82d70a36 0x170455546f5827a) (w 0x146c37a89510ffe 0x146e09e893105ae 0xaac4a78e431d1d 0x146c1348e8b12a2)) (q (w 0x4f449882d7127e 0x16e47098e8e8a37 0xaac74685bd1ada 0x24fc4a785ed00b6) (w 0xb5c09e851b1c82 0x1bd475a82a08deb 0x390402d8e8d0556 0x4f416b85ed127e)))) (q (q (q (w 0x391c090405b8a36 0x393c2b38e6105f2 0x33f47258e4d0b3e 0x53c02d80770866) (w 0xa8628d85b9027a 0x33f41508e4f2039 0xcca150c51b027a 0xa8628d82a1045a)) (q (w 0xb4428d8d5d02bd 0x21a2150c2a105aa 0x146c15085bb1232 0xa8628d89d700b6) (w 0xbdc80188191555 0x35b47228df701c2 0x9a42db85b90b7a 0x4f428d805b0542))) (q (q (w 0x17c432889a880b7 0x182c46881e1136e 0x2aac134815915ce 0x16e445385b700b6) (w 0x35b45978a710b7a 0x12fc01e413d84d2 0x16a433c8b491122 0xa861348b2f1536)) (q (w 0xae01580291511 0x205a011c0231fc1 0x2d247428a650a76 0x9a40028f0f055e) (w 0x14ec1a5851885a3 0x1dea16ac269055e 0xfc420081e701f2 0xac478881190986)))))) (q (q (q (q (q (w 0xac1348a9b165e 0x194c171434b8046 0x302c2e5834b073e 0x2d24168817f02be) (w 0x182c14782af032a 0x6563fb82690556 0x205c1a5c5c50ffd 0xb5409e805b032a)) (q (w 0x130c799413d9062 0x2cbc01580231f4e 0x8e28c8a9b04d2 0x15fc59788910cf1) (w 0xb645558ef11bee 0x42c134815b02b2 0x3bc4749402b91a2 0x3c420cac9a905c6))) (q (q (w 0x171401185190232 0x1ffc07582d104d2 0x654169815f1816 0x3a2c07588310056) (w 0x2d2408588d103fa 0x8e02d8269027a 0x492015c1470469 0x50c07c8f451e3e)) (q (w 0x65634f87fc827b 0x16ec049813d0972 0x7f634f84b8827b 0x171457382b10279) (w 0x16c17b81df0ffe 0x213209ec1590fee 0x213c42588551bca 0x379440341df90a2)))) (q (q (q (w 0x213c3bc885485ab 0x1da2171c09310a2 0x100626e8a430f96 0x2f52261c4e31861) (w 0x146e5e98aa708ae 0x36ba34fc15d17e9 0x16c237ac4dd147a 0x3d1a3bccd510d3e)) (q (w 0xaa240cc33f0c62 0x227c3e94831927a 0x1f4e10a8213111e 0x212e0bb82d91061) (w 0x294422e823b1fd5 0x10d4077423b8a0e 0x8547e748558876 0x227e04487fc9123))) (q (q (w 0x24a48cc6270c11 0x16f4453405780ae 0x24f62dc8e68914f 0x6fa271c4e317a5) (w 0x1a1c5f441bf800a 0x25063468ed48d0f 0xc2a037c14d00dd 0x14474430b8d06)) (q (w 0x41e4bb810691d3 0x1ae24a2cd6701f1 0x1a0c52946b98d1a 0x14619f8050928f) (w 0x1a422d9c1a10b65 0x1a345bd46918d0a 0x1ab634486ac8d1b 0x1f4a2b3cbb30acd))))) (q (q (q (q (w 0x193c3b547d3840e 0xce0a280328ed7 0x51618f80930659 0x3d82340c6890d01) (w 0x148c7e4468985a6 0x1ef60ae87bc8a47 0x1fda3b5c6270ed5 0xd1423e46bb8d76)) (q (w 0x5ac2a088b4929f 0x254e26e8fa6916b 0x1fe2235c11d08d5 0xbd4695495593da) (w 0x258e0a7850692c3 0x114c33985e50a05 0x137455387690a36 0x146e02d83d509c6))) (q (q (w 0x146c4b2c42b0de9 0x16c1ea84dd154e 0x1464150451b89c6 0x16c1ea86391462) (w 0x259e21980768543 0x25a603b84dd0865 0x2a9a4b7cbd3154d 0x2eec20584530b6e)) (q (w 0x1354133440b94a2 0x36bc53884af0702 0x25bc7b38025086a 0x16e42db85190a36) (w 0x1dc4b4896707ea 0x28f2012c05b07aa 0x33c49e438197a6 0x114c1c0843f000a)))) (q (q (q (w 0x1dc2198025166e 0x115c2f28672819f 0x10cc0678daf0a06 0x17dc71c40cf80ee) (w 0x25744ff82f108fe 0xf7c39687250d4a 0xe061c780810362 0x24ec24a8a3d1c2d)) (q (w 0x38e41f987670a06 0x2f4c40589830702 0xe060d8856b0866 0x7ec1f185271c71) (w 0x1bec496872913f2 0xe04308824705e2 0x16f43fb80810362 0xe3c40280770212))) (q (q (w 0x146402d80251006 0x38121c0c5b90ad6 0x39840af8aab045a 0xe043fd82a11c9e) (w 0x16e403b84330ad6 0x1f7470e80cf1b42 0x7d43fd40cf829e 0x167c4038e45071e)) (q (w 0x1fdc401805b0b16 0x19d41458b4683eb 0x10cc01285b903ea 0x2cac198820700ee) (w 0x16c11687f70102 0x91c78841f59c3a 0x1fec1f7803d1c26 0x1fdc0af82a10c72))))))) (q (q (q (q (q (q (w 0xf542f885bd0aba 0x381449184d1029e 0x201c1c785b90a32 0x9440184ff0b6e) (w 0x1dc21981f500b6 0x16a41334025819e 0x10cc0fa8e05004a 0x220a012c93100ee)) (q (w 0x1f62067c8810d06 0x211a0fac7db0d06 0x25d2133c8450d06 0x960128ba5004a) (w 0x1f3c43e87cd10f1 0x25742b442a190d6 0xe0625d842309a2 0x249427384f9066d))) (q (q (w 0x1dc01283f487df 0x383c0b08830804b 0x1fdc1038c2503f2 0x9416b8ddf0666) (w 0x203c03bc15902ba 0x164a26ac6851286 0x24fc1568de11ffe 0x14a4296850d02c2)) (q (w 0x1d6c2da87cd0baa 0x1a1425884d50e5a 0x57402d834d0a3e 0x135601282d71176) (w 0x1b6c3958e490541 0x377c03b83331ffa 0x56426a812f124e 0x11a401282d700b6)))) (q (q (q (w 0x387c02d40778a3e 0x64c18482408543 0x20c419990091d1a 0x57a184c02505ae) (w 0x135628f80250d12 0x56c01282d70999 0x1b1c24a8478899b 0xb5c1568de101b6)) (q (w 0x175c0fc44f9804a 0x5840ba852d0fee 0xc2426a815b09f2 0x1c9c4a1893b0eae) (w 0x54415085b50e5a 0x30fc02d834d08d2 0x1de03b812f004a 0x20e20bac1750fed))) (q (q (w 0x2014150c557180a 0x9416b830902be 0x9416b82a089ab 0x54423484d48543) (w 0x5442e3903089ab 0x9426a815b0d12 0xa8615084cc89ab 0x9409784d5187d)) (q (w 0x1374455407780ee 0x387c1ef83891492 0x1b5436d895d0e56 0xbec0b0810103f2) (w 0x16c1ea88310cf2 0x17f2266c02505ae 0x18c38c824d0c3a 0x18e03080650d32))))) (q (q (q (q (w 0x40c06882570179 0x18420e806301be 0xd3c1a3803100ca 0x202c1f080a1013e) (w 0x1cac3fd8e1f1c3a 0x1b5436d89c50b36 0x13346f0816103f2 0x3ff410381dd1ae2)) (q (w 0x249c6ef83330fee 0x50c0ac815d00b6 0x9416b80771176 0x2ae2018c685101e) (w 0x137432f85551f4e 0x19e4521834305f6 0x24dc09c81e503ba 0x21dc1848ddf0666))) (q (q (w 0x18601282d71062 0xbda031c37b0a6d 0x320c0af82a50382 0x40540cc80630922) (w 0x18425381710cbe 0x9416b883102a2 0x14d470740618d0a 0x6746f0815f1bbe)) (q (w 0x129c32f8fd90d8e 0x184400802505ae 0x92018c1290062 0xc45ed406197b6) (w 0xc6342880f004a 0xc4031cc3f0049 0x249c69587f68063 0x9416b805b1bbe)))) (q (q (q (w 0x1de150806080cb 0x1a2475484fd1ca5 0x34b40af87f718b6 0x16c1ea815100ee) (w 0x203c032802505ae 0x1a1401282d71176 0x3c3c7478c5a80ef 0x64c8048e8d02be)) (q (w 0x20c4407833300ca 0xb5c342803100ee 0x1fba018c809004a 0x22ea032c7f50d0a) (w 0x1f7203bc02505ae 0xc603b8031029e 0x37841998ffd1ae1 0x5740ac8ddf124e))) (q (q (w 0x1de012893f05ae 0x940ad85c70d11 0x20143678800813f 0x125402d80310143) (w 0x200a05ec025094e 0x22fc3ee880f08ea 0x3d6c6c8826b0c0a 0x2f406d82ab055a)) (q (w 0x9401882d709fa 0x2f6a05ec063029e 0xdfc2b280d1833a 0x37e01282d70cbe) (w 0x203a068c0d10049 0x244470e410386ca 0x57c19982230fee 0x14fc02d826301a2)))))) (q (q (q (q (q (w 0x18c01282d70cbe 0x383440240d1817a 0xdbc25e8161117a 0x14fc02d80311b26) (w 0x34401282d70cbe 0x170c23740d1817a 0x2b843fb84d115f6 0x387c400880f0d3a)) (q (w 0xb5c32f853f1c3a 0x2c8c30980df01a2 0x940188063017a 0x2f640487fb00b6) (w 0x7142df8603100d 0x20241fb80bd101e 0x2f60318e1d00b6 0x233a068ce1d00c5))) (q (q (w 0x372c22e90151d3e 0x20c40be81790cb2 0x202206fc02505ae 0x7e445687751a76) (w 0x14fc06881610062 0x5f43fb8d2d01be 0x9416b80bd1062 0x16c1ea806302a2)) (q (w 0x23f2068c061040e 0x34405e802502e2 0x57c6ef8e0e817b 0xb5c61282a10d12) (w 0x254c33c40d1804a 0x377c0f282fb1572 0x64c319815f136e 0x18406888311b22)))) (q (q (q (w 0x9405e88d505ae 0x13f429a865e80c3 0x5f40a88ffd0cf2 0xb5c4188c3f0326) (w 0x18603080bd004a 0xf540a88d2d11b1 0x16c3fb82070062 0x9416b8161066a)) (q (w 0x1dc44d824081a3 0x2f403082a101a2 0x377c04f815e80ef 0xb5c03082a100ee) (w 0x945ed80bd004a 0xb5c2dc8b4680c3 0x2e7a03bc061004a 0x8b403b409f82a2))) (q (q (w 0x129c050407780c2 0xa941e3836f092a 0x9402b805b01b6 0x18c11c823302be) (w 0xab203bc07700c2 0x1fdc696807711ba 0x16c1ea8207045a 0x9402b82d7013e)) (q (w 0x945ed806100c6 0x16e75b83d2804b 0x1863fe80250ff1 0x18e0a1813b01f1) (w 0x184203bc84b02bd 0x27f2050c43904da 0x39ec40640bd9412 0x1c445480d1900a))))) (q (q (q (q (w 0x1c347d440df9012 0x202411087c08253 0x211a0bec7fd02e3 0x64e4bd87e1062e) (w 0x122a0ccc8f90dd9 0x3444267405f80be 0xd1429641c18996 0x5ac03c85d907e2)) (q (w 0x7161f983fd0d56 0x22110c0e31051 0x106c23d424d88e6 0x9b61fb864684c7) (w 0xe942468b690991 0xa86421843515a2 0xbac02381d30371 0xb3440641b985da))) (q (q (w 0x1f74182900e85af 0xd1e74588168613 0x1eda1a7c11911f5 0xaec2748d8b1bde) (w 0x3043fc806300de 0x1c17c8957048e 0x3e408887fd0126 0x18e00281431dd2)) (q (w 0x1b3a037c1a70eb1 0x30640081550936 0xe0a088c7591005 0x1a021b7cf450826) (w 0xb0414d880901ea 0x5ec05687f9082e 0x22c0a18161003e 0x11bc08887fe803f)))) (q (q (q (w 0x16f42e481a7069e 0x1c4486801f040a 0x22c1b7880d0866 0x201c0a180630012) (w 0x7e4078bb1100a 0x1cd2031c6811019 0x203416684b7092a 0x13bc33b836f0c26)) (q (w 0x7c77480930ffa 0x201200fc5c70286 0x3d42e3836f00c6 0x97c3fc82bb093a) (w 0x24c1178809048e 0x7c114822b0ffa 0x7fc17b40638286 0x7e2e1801f00c6))) (q (q (w 0x50c00f8ee901f1 0x362c20b8aac803f 0x1cd453f8a3a80c7 0x102403140ad89de) (w 0x18e59e8def147a 0x10ca07ac4ef101d 0x3e4554411181f6 0x235a0bdc7fd0fba)) (q (w 0x1344404809d129a 0x326c3ee8923101e 0x9475d85b90ffa 0x1ff4166817a8453) (w 0xc5c37f87af0e1a 0xe120bdc0250ffa 0x27fc2e287ff0676 0x1a1434884bb0c26)))))))) (q (q (q (q (q (q (w 0x3aec2df85b91012 0x203c527880309a2 0x1bc3ff422b9246 0x1ff461e85c50e72) (w 0x257429e809d0ff6 0x1e0c3ba87a50d4a 0x80425c84bb0c26 0x1344403846f0d22)) (q (w 0x326c3ee8a4f1006 0x1a14114822b1016 0x1be491880f1012 0x1ba04ecda30e25) (w 0xb043fc406f8b7e 0x108c2704229901a 0x1be2dc806e8457 0x1fdc31e85bb1a59))) (q (q (w 0x1ada117c207045a 0x1bc27e833b8b76 0xcdc11e822e8707 0x200403788050706) (w 0x248c21987830456 0x200c3fc880b101a 0x3e46fe422b949e 0x37a117c7dd0ffa)) (q (w 0x1344160822f0456 0x2034037880f1936 0x202c49187830866 0x2cac19b40df8ff2) (w 0x20340bd80de8457 0x1f74491880f09a2 0xd9206fc80b1936 0xc5c04984d10c26)))) (q (q (q (w 0x203c64d87dd0ffa 0x16ec3ff417b9246 0x129c40087bb045f 0x20145278803092a) (w 0xe0e06f880b00de 0xe0c32d82b10bd5 0x24c06f817b01f2 0x1f7401287fd062e)) (q (w 0xe96491880f1936 0x286c3fb85c3100d 0x80407c87a50cde 0x1ff418b83a51012) (w 0x203c26880250126 0xe9664d87dd1246 0x1bda1e3c49500b5 0x1fe440081550fae))) (q (q (w 0x129c2e086b6883b 0x170c3fb816b083a 0x37c1d287f90de6 0x1d1c29e87fb09a2) (w 0x8043d2880b11e2 0x12e43528a4f1006 0x248c40788090d0a 0x326c3ee806f100a)) (q (w 0x1bdc5088de4874b 0x184c0d38adf1002 0x11bc4c186910aea 0x14f43fd83a5100e) (w 0x1e9435289ff138a 0x80425c84bb0e8e 0x1344404868511e2 0x248c4078a4f1006))))) (q (q (q (q (w 0x20144058c9b0fba 0xe121d2c0df00de 0x200c40084230b76 0x202c52784d10676) (w 0x16dc1d2838300de 0x240435b433b874a 0x15c436441d894e 0xcee1d280df0676)) (q (w 0x200421185b70709 0x200c268841d1202 0x37c037880b149e 0xcec1d280930706) (w 0x12e43868b6e88bb 0x5ec1c1845d0286 0xe9419d80930ffa 0x1f74491880f01be))) (q (q (w 0x30743fc40df9936 0x11d445e87fb1f6e 0x1ffc40087f7097a 0x156c2dd87370b7a) (w 0x293c401865f0a7e 0x201464d87dd101e 0x13f42f989230222 0x1ff20bdc0df00de)) (q (w 0x37f42f8815f0466 0xac430986510c56 0xcec39b87a08677 0xd0c1e6817b0b66) (w 0x13f42db8519151a 0x293c268814309fe 0x326c3ee8923101e 0x31120bdc0df00de)))) (q (q (q (w 0x37c52783410b6e 0x3cfc037817b083a 0x8ac3fe433b82f6 0x184c3158365062e) (w 0xcec40887408457 0x203c268817b0456 0x248c0888c9b0fba 0x388a0bdc0df0be6)) (q (w 0x293c2dd803d1ada 0x11d43fd422b81be 0x118431f88a70677 0x200c088817b0456) (w 0x1f74491880f149e 0x44606f85f31936 0x14542a286c10635 0xf44008f831f6e))) (q (q (w 0x943fc85f30ffe 0x1fdc2e083170ffa 0x1a4433688070b86 0x1f7452784d10c26) (w 0x1e9403788051936 0x1a1425e88bd0402 0x444491880f1012 0x14340e6417b81be)) (q (w 0x5ac4bf852f101a 0xe4477c41cd8526 0x7343fc833b1dda 0x1f74527880303d6) (w 0x22f403788051936 0x203c4048685097a 0x37c0bd81111246 0x15b40d381c4839b)))))) (q (q (q (q (q (w 0x1fdc080854105f6 0x2b7c2e4819f101a 0x106c52587f9007a 0x2a343048aaf0f42) (w 0x201426888070a32 0x22f425c894300de 0x11d43fd817b097a 0x326c3ee8a4f1006)) (q (w 0x248c40788090d0a 0x732088c0df0222 0xf43fb88011d6e 0x293c08885c10b86) (w 0x5c2037c0df00de 0x31445f587f70b7a 0x5340a787c10ffa 0x1c140a184d30fba))) (q (q (w 0x30440641118402 0x35041f7417b87ea 0x7160ae84dd007a 0x191a0e6c4ef1181) (w 0x19f210bc081042e 0x380c449422b9eae 0x177c2a085450a86 0x139c6e043178bc2)) (q (w 0xcee659831b89d6 0xd962118a010b09 0x368c0d8892b0df1 0x88c3fb869f0ff6) (w 0x7941b280930062 0x2012018c42303ba 0x13bc01883658a1e 0xcec49185591966)))) (q (q (q (w 0x201c0f28d711966 0xc665984dd1006 0x79419dcd711015 0x2002018c0310707) (w 0xdec0188391971e 0x7946b884e71246 0x1cf2018ccb309ba 0x20dc3f288250846)) (q (w 0x258404943a590ba 0x22f44a184bd03f2 0xfbe0b58fb70eb6 0x25e441e874b08d9) (w 0xe943fc83ef10f2 0x21941f7882e883b 0x20043fb841d1112 0x17045c785671c1e))) (q (q (w 0x15541bd85c31ba2 0xe2430986511246 0x14fc0188a490cea 0x7740ac815d040e) (w 0x13ac27384ef09a2 0x32cc26e81e51ae2 0x2042df85888063 0x265c67a87c507ee)) (q (w 0x15a43a287430e52 0x20b21f7c7f70846 0x200c08483ef18d2 0x94c4e48cf487df) (w 0x10763f487df01c6 0x20b43e280810f99 0x1ca44cb8cf51052 0x108c2b487450e86))))) (q (w 0x3f6c13687ce88bb 0x117443e8879104e 0x246c1d283ef07aa 0x1fdc32b8613083a) (w 0x81c158833105ca 0x32cc26e84ef09a2 0x8c42f680250062 0x26d8446))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335043359741414219832),(9,10847144907794660253719),(11,37783101309046414865981457),(12,130868802688602808906743815),(13,139103993274583),(15,102816082436129),(17,133603213631566),(18,1581239),(21,576496490189815837),(24,9335174025711849971885),(25,5679292591859628314865799461519377),(26,62870636635062723996123271),(29,1695790),(30,1094496220117393614),(37,1121499123834839191),(39,100065692762255),(40,9187573055373639868629),(42,76473745650164371560194248),(43,136905372213377),(44,8855473083357954695207),(45,12618608887587232473170),(47,9335047915576367923407),(48,524342),(49,118208238690449),(50,1135039057962737692),(51,1892464),(52,79169199677487),(53,1094492920978464918),(55,1810632),(56,3440768),(57,66498447125093785481150608),(59,9187320822455069933703),(61,972895731106365619),(63,1089998118249488541),(68,85771571175457),(72,1080943082922844193),(73,1572993),(74,1121502421430042769),(75,14362787991),(78,3164340652187347774002491088625686),(79,132504104665233),(80,1094498968694907027),(82,574469467897426504580433453201),(83,435806883542358030672054009992),(84,916146356987535491015058538524),(85,7674638260567306018956),(86,9335155995366663626897),(87,128657490829387),(91,15533194368767754649647),(92,28110587807869520008265734),(94,896345061117755271947678605359),(96,7896026189056734715983),(103,1135043460169998426),(104,113648177664733993184927800),(105,76473708774696121416556726),(106,16913399937),(111,16242155720),(112,139103925969053),(120,73450766923757856256327884),(121,9187568539678377894089),(122,14832345212),(124,12886179873),(125,136905371951218),(126,1139528917117927584),(127,972895731106586825),(129,1134977482626924604),(130,6937153602761000305435512970862614),(131,1053963273782313099),(133,133603213631627),(134,8486322008206566809616),(135,544971292731113504),(136,5940428121212497649723),(137,986407629835854027),(138,9187577528181639495814),(145,139103053750487),(146,14228791503),(147,119859250946183),(148,8782907352702278262752947017736224),(150,75264561364439886183399599),(151,16912490609),(152,120410483466397),(153,1053957225595887754),(155,138555110064257),(156,139104932765880),(158,75262532177550833519796302),(162,1441187618913386528),(170,14362787863),(171,222104838832168),(179,13208413748962376736809),(182,66801232157986431163744398),(184,131951059542065),(185,1859630),(186,100616656707630),(189,9150666042130465349711),(190,131954281414705),(192,574474002033400409435051335854),(193,1950176290154143782),(201,1135009371148263485),(202,15975961337299915366432),(203,32342160285473544417697806),(204,547235391496084967445138473115),(207,576511335945879578),(209,72541969292404120854429728),(210,891425033308082321392344514600),(218,13355924648406880313355),(219,17531343052985563827470346),(220,6368939076971017257972522568499240),(223,8486488680436113793171),(224,8929210537655118545042),(226,5132063720527061772020517180907680),(230,139103053152289),(239,7505090787060779112545626662371378),(243,1080969473349263407),(244,8707705472689860870283),(250,1135043455203942416),(254,8855013651870774583328),(256,3383424),(261,13208765039629923311714),(263,136352328237113),(267,279805581928444819058503049233),(271,792354169325373897480312578080),(272,1035927976699158551),(276,16644489273),(277,9335174027361385914528),(279,1974350),(282,576496490189815840),(285,9335156016261411594400),(287,76473745663680668939722921),(289,113812339826832),(290,8634112159971199967296),(292,17833685210871661313736710),(294,7969961824275611664522),(301,1121502421832769696),(302,842269349062525062),(304,8929210537655454359691),(305,1540347076943732758),(307,1135043458022514746),(310,42041886221537708214691685283090063419),(314,41210936217154976201204749689232162950),(318,102816619380883),(321,297140974715081595626671513649),(323,130870499888155476302905373),(336,8966176086696251818199),(337,856730678146176996341057290266),(339,139104530079951),(353,11806492703664504217632),(355,981887535050621074),(359,106114751733806),(360,133603213631635),(362,111834271908550282834534450),(363,16643530809),(369,73148646198845036336513074),(372,896306371543924372040243961903),(378,118760746262673),(383,6899915547366716153995),(388,11585257889863609835570),(389,14020088512500382474269),(390,109412398870107956041179215),(395,500936854921891544670650188451273482043436),(397,1139547610560651485),(413,139104932954226),(419,73450729886136926427529366),(421,1892430),(423,120409073909917),(429,7932924208295196278922),(430,9150404786065225777184),(432,1040450275608486038),(433,1080899648723738656),(434,126451555590243),(436,1035947225669755014),(437,8855301932278463569979),(439,136899936362641),(441,4237642504136466491769222900821201007961079848),(442,36271648864106050285371436),(444,995413729243398294),(446,1135044011537080521),(448,66797874418155122313355293),(449,1139547606802079858),(450,8634058124473125273682),(453,136903157883037),(456,8929206035155674251350),(460,11142887295272188502030),(461,74962366798520776748540039),(462,3506304),(463,972895730905047175),(467,562985691509030944),(469,35063091961362347096424518),(473,1630361895557636173),(478,198465338834984),(483,12618608893642465271890),(485,1139544862251368620),(488,4722848418613416288282),(489,1540279456911474758),(491,109417084915129649931706447),(492,73450582442805770187129014),(494,1504246261309063238),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(498,96718788444595699669467183),(499,111228296568403003400085584),(501,76171477315281164759916679),(502,16644751449),(506,16644964481),(508,11142887365099632590862),(509,1121528811319795872),(510,4722830383870988599310),(512,626472924439951524164196270284),(514,37480722275684918531293224),(517,76473450412181152413106336),(518,1558296054712647706),(519,132505379938449),(532,846853145309220564801958363154),(535,14362534027),(537,16913465473),(542,599232500292505204447992463560),(546,6125540257300004097690147737665578),(548,1053962723153895571),(549,136903090479249),(551,63140926257734053179022696360545189960),(556,1089988771729023122),(562,41376947717475224075076304954889191563),(563,1121528812863414441),(565,986391134678147211),(567,131957099831405),(570,8965694149300729634845),(572,1540279456911376406),(573,1540279456911474710),(574,1540278906820018198),(575,1558295504352788506),(576,8782736489774992637541603795533838),(577,16644923521),(583,562985690770702365),(585,563016481593032760),(590,576491542320398358),(593,136903762043084),(602,576527278595825714),(603,576527280542253112),(604,3539072),(605,3408000),(606,3473536),(608,995407130629849244),(609,9335142492817743012045),(611,1117005965943611470),(625,139104395944141),(634,972895727079022663),(635,12765628834750780792858),(648,61479310120983581885907971940762877992),(651,9335174031210683621558),(657,931005871798913197877985361976),(665,614091105973980459235259318432),(668,576493191252230170),(670,7708172398800220013494626989596701),(675,38690238400125353480118301),(676,1103514964244193426),(678,8966158069546815512711),(679,911232676960712175905661231149),(681,8782600290678451883182326737420302),(688,562985691509047338),(689,1117024664621465777),(691,8929287110394931273867),(692,12765561280206010277917),(694,563012083009781840),(701,4722884455657577693222),(705,130305953980587),(706,576524531696156754),(707,544999334170386520),(715,37783101318056363772248104),(716,576493741612089370),(717,3514641),(722,1925166),(725,37783396483980339681173563),(726,4612194984014454849553),(727,28455182449),(729,76171219020328988810092713),(753,63145347830456800377835441619514777626),(756,563013732679901244),(757,576496490458316832),(758,139104932995265),(759,130307833077937),(768,4722848401019082522671),(769,563012083009585200),(771,4612194960923368480800),(775,576496490458251296),(779,4722884455657577725994),(783,576487143736950822),(785,747805852612901954708832616486),(786,921139219441970303187357696050),(796,1139547061408899245),(798,4722830383871055749134),(810,4722848400468722704410),(814,576493741612023834),(816,9187577554574616494241),(820,4464621008333423632416),(823,508942496047685664),(829,9335169523761758757043),(831,4722884429816101527578),(832,544997684231733304),(835,11806479192865622130720),(836,76473745650164369345388712),(837,15705383139),(838,34155991687204313848217632),(839,213856219643910),(840,563013732679901276),(841,213308745809960),(842,34456636623030742931537938),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,4722875446807444709393),(847,1089973926376087722),(848,576527279736946744),(849,2810167),(850,3547451),(851,4722659247634904252433),(852,216057524879400),(853,11142297321521979711530),(854,544997684231667760),(855,181972664418344),(858,3514649),(859,8486497688185728516296),(860,96718677764131256539545629),(861,9298239982624977158193),(862,220455571390504),(863,9150652531333597339848),(865,179773641162792),(866,162181455118376),(867,1139547611231617208),(868,164380478373928),(869,911198831170329092483483123760),(870,218258695880776),(871,4722830402015615115286),(872,164378196393990),(873,284757342233196325944519417870),(876,569514684465991780937687752726),(878,132504104665268),(879,3186995),(880,111230473644551595707138096),(881,6369300608055669179713394143805487),(882,1139547611231822045),(883,136355885244595),(884,9187577558973267247304),(885,284758853980834193189330411567),(886,8154397743114857177230),(889,3547447),(890,9335137989218182791372),(891,4722884447410435317786),(894,139104932995253),(897,11806479192865622130736),(902,3547457),(903,139104932995244),(904,3099395317538511470598),(906,1824024375511933004),(907,118761216123083),(908,224306009833544),(909,38689574294820702671994959),(910,1842034374364004401),(911,139104395559032),(913,9150638968851158327395),(916,3481935),(917,3514703),(919,12322933991431280402446),(920,3187027),(921,1360182748199043086),(922,139102717714577),(924,1089973926577488042),(925,3514711),(927,13356005721448725102666),(931,3514715),(934,75264635318065312367788238),(935,75264635367604908268863694),(937,15827788350986566361114),(938,9150639008432972570679),(939,3449191),(940,4722852930459380867114),(945,864791189852258327),(946,139104395919520),(948,626470808524551736640463814860),(949,5132066197918740406717715165331656),(953,1099011915446534354),(955,12618090910408099020822),(956,73148867591322213893497014),(957,105556874756128),(958,134702725243050),(959,1540279456911376439),(960,9150512907648506642489),(961,138555109056627),(962,111225898279994890608189457),(967,1135039061318180942),(969,7627097208897392872371151748735037),(971,1932092074401251350),(972,3506368),(973,508942495779250208),(974,5132048863433090933067232676896818),(975,7018312956572548321169490475343898),(976,9003105606939157643476),(977,96718788228419618752167965),(979,576524531696025650),(980,4722888963654446407730),(981,106114953076896),(982,1121529913448865973),(984,136902151151792),(985,576519582752784426),(986,576496490122706976),(988,1089987120515678387),(989,38689869442725882091987023),(990,76473708765659781815255213),(991,76473745411448850015985837),(993,864786795631353905),(996,34456525915544702910005271),(997,1139547609688113359),(1001,584378429263391017159820189743),(1011,8966171583096624259217),(1014,136904768585912),(1016,1121502422168363180),(1033,783705505234690097),(1034,1139540460647653546),(1035,73450729886136376067539078),(1036,139104932815061),(1037,59822521210098784730594229708680224808),(1038,8929174493463661822102),(1039,576527280542253111),(1048,1121499123901980838),(1057,1094495670428688586),(1061,1121499123834757255),(1066,1094495120135479430),(1081,1139543209829384365),(1082,842273747645841542),(1096,72544183090809514660061227),(1102,73450730016758360065032392),(1103,105563586428961),(1105,121510397894811),(1106,599232494425719926745372942378),(1107,133606837543093),(1108,3449209),(1109,104581012674759272432328730),(1111,2482304),(1112,12175256457150223441930),(1113,4722776346173823598621),(1114,38690090848697359882706991),(1115,13872528070710125060161),(1116,9335097457919906816136),(1118,3481959),(1119,8117553796211801292946),(1120,10470162465),(1121,76473524266702093262626986),(1122,8855306451275885166736),(1123,9187514494833112236232),(1124,797207507151290400),(1125,309519165923712737481087778833),(1126,76473708765688922161750188),(1128,133603213631658),(1129,11806425149669892284448),(1131,3408064),(1133,11142315338119512449038),(1135,1094477525801844870),(1136,6368958884011645846577117779017768),(1137,11437526296992653131814),(1138,4722848418613416312911),(1139,9150454355355659272360),(1140,8486344547653704138899),(1141,13423141001),(1142,118211527385238),(1143,11142342363015744405542),(1144,28723617905),(1145,4746598883509989897574609851596936),(1146,9003105606937009922230),(1147,139104596893867),(1148,981883135527706767),(1151,1139547611231568050),(1152,132505648357536),(1153,73148646198845036336930866),(1154,990912320115400731),(1155,8929278100444950724658),(1156,132505648308384),(1157,842273746907775115),(1158,3449143),(1159,111230030490289986723242032),(1161,111225787599529898595065903),(1162,9335174031211019190449),(1163,3416379),(1164,1139547611231699154),(1165,139104932716704),(1166,3099395317540793450536),(1167,121510733422799),(1168,139102718124192),(1169,16980353224),(1172,1139531116141191322),(1174,3481903),(1175,9335174029561080455375),(1177,3383607),(1178,76473745659172119362568358),(1179,16980222125),(1180,11437765008663691845682),(1181,3449175),(1184,11806425149670160719904),(1185,3547439),(1186,810745250981314593),(1187,13872514559911175839800),(1188,106114617548960),(1189,139103053766856),(1190,3416445),(1191,1540340479806816278),(1192,869297544769192109),(1194,105565331071033),(1196,1139547611231699122),(1197,139104395960529),(1198,3416411),(1199,2842967),(1201,120960776151197),(1202,9335137989218182783180),(1205,1135022013384884302),(1206,1139547611231748312),(1210,132504104575136),(1214,8486340029205837258813),(1215,13208413754460270542886),(1216,128650578813027),(1217,133056611278947),(1219,3481969),(1224,136351858475181),(1227,3449203),(1229,8634062630277010899082),(1233,8486484158686758821927),(1238,12550750259),(1241,102816753819802),(1244,16926990841658739207225358),(1246,693273021172001792512732831754),(1247,1918659564040838266886),(1248,32340684347767820887670790),(1249,1630414672786972770),(1250,3416435),(1251,119857236893723),(1256,13651153631026661179442),(1262,11585073224686030372890),(1263,13208332681418425950255),(1264,3121467),(1266,96718529974000387191210001),(1269,16980344949),(1273,1117027414004408500),(1274,9335174031210683580598),(1276,3481963),(1277,11585073225236054728730),(1278,109411771653779054783848495),(1279,3416427),(1286,13577366650333306880080),(1289,120411020452000),(1290,132505916866767),(1291,1080959577744744497),(1292,12322906976431257542726),(1293,14020088508102268911676),(1295,136352327213111),(1298,8486470663288824971398),(1299,118211393167510),(1302,129207314825421),(1303,7084252354570109820987),(1305,936862535503896711),(1306,972895731106144403),(1307,120410617782426),(1308,1914056233065988110),(1310,14564384972),(1313,16711885004),(1316,1090000867967975594),(1318,9298280542513307254996),(1319,14832853192),(1320,139102919458976),(1327,8486326530506415587462),(1330,1859759),(1335,1116998822675251360),(1336,16174973137),(1339,136353804820640),(1340,9335151511563212071084),(1343,14765596832),(1345,8855486591412219510928),(1347,136902151110825),(1348,1094477526070509718),(1349,1094495120471548054),(1350,133605831188693),(1352,16980541659),(1353,136905573990569),(1357,1094498968359362743),(1358,120960037953681),(1362,136903627784342),(1363,8634067138824709456076),(1364,11806479192865420607517),(1365,1053945129088696492),(1366,1080982672120594589),(1367,1099011914909311159),(1369,136902151184556),(1376,824257699399393415),(1377,869291496448458889),(1384,118761685926023),(1388,8486475169637500305608),(1390,1121523865061089449),(1391,9187577558973267239112),(1392,136903963369680),(1395,8486331036855090659496),(1397,15906570445),(1401,13208413754460270772294),(1403,116010826260627),(1409,1080992019110232231),(1412,9298276039463033012434),(1413,986403780672577675),(1416,1085473625149415592),(1418,1117010369292337312),(1419,139104597409992),(1420,116011027546259),(1422,1040450275608510671),(1423,11806425149669825175584),(1424,101167352135815),(1429,132504104632497),(1431,133605831123122),(1436,195164521971718),(1437,120410483171473),(1438,13758603409),(1440,11843386222601269084216),(1441,299615645461891771489036132384),(1444,133603213631642),(1447,12953321521),(1451,9187559539076595622088),(1454,995414278797525149),(1456,1666466560019808338),(1461,972895731106144394),(1464,1139547609688015048),(1467,940909693458729988909940834361),(1470,12549775387),(1471,3039579),(1474,37480832969660159670714408),(1475,132503232192657),(1478,1139531116342124698),(1479,8929206035155875692742),(1481,132504104468625),(1483,1139544311555875029),(1485,7600923328665922953231),(1486,106114953126033),(1489,118207567044679),(1492,120409074057373),(1500,1090000317138518221),(1501,132505916833952),(1502,96718677800186443045756969),(1506,8633918497494803005611),(1508,132505916858528),(1509,1089990971021205705),(1510,8929264583050610270409),(1511,1666466566462398514),(1515,1094477526137757862),(1518,8929061901822569136274),(1519,120960977551443),(1521,9298280542513307295960),(1522,9298280542513911234761),(1525,11806479192865622065184),(1526,616564265785070719723181252782),(1527,139103993299117),(1528,139104932823221),(1530,1089973926376145066),(1531,8929291613992276902068),(1535,1121529912375042229),(1538,1139547611231748280),(1541,1094503914618151085),(1543,8892393620597372199057),(1545,130306826453197),(1546,9335174031209609765079),(1549,1121529911972421813),(1550,73450729886136926427529384),(1551,4206335084795594637352),(1552,100065692762251),(1555,1089991520709894349),(1556,9335174029561080512725),(1557,113809252556943),(1558,139104597401773),(1561,1121530462131069129),(1562,13651153627726985224245),(1568,121510599155912),(1569,1121529913046376658),(1571,1094477525197996179),(1572,1666430276136091730),(1574,76473708765688922161709228),(1575,12618090910408166268950),(1576,96718677547955175890878481),(1577,8966090515553747280019),(1579,1121529362820833482),(1581,1139547609419415733),(1582,139104932831449),(1583,139104932724896),(1585,139104530170037),(1586,139104530301109),(1588,284754017687187866719888007194),(1589,8633913996085943459883),(1590,69521167673662056447795350),(1591,136903761993935),(1593,1139544862251368625),(1594,12953518129),(1598,37783396502006285545832488),(1603,32038674276311596202786826),(1604,102816082509963),(1606,1058448728716075162),(1609,114852675792881974466011165),(1610,9298253506070055223452),(1611,11806479223652350337056),(1612,1747432393037717551),(1613,14832697501),(1615,1819489987075645487),(1616,16980476117),(1617,120409073991837),(1618,133605831155925),(1620,120960977551507),(1621,133603213615274),(1622,120960171901073),(1623,106114483224721),(1624,133603213394067),(1625,139102986313901),(1626,1121529913046163637),(1628,12550750355),(1632,73148129640485127040745618),(1636,124258908258418),(1637,13651113095330338922551),(1638,1103514961828012178),(1640,1094495120403939478),(1642,1950085030084952078),(1646,1094498968963571890),(1647,1094498968963571893),(1648,6125438744705404038538038238920710),(1649,73450582456316567458594962),(1652,32644945066119525420056590),(1654,599232499111764944048062873734),(1655,31131758528153741401669642),(1657,8855274904080005603375),(1658,111829918476942290041921591),(1661,11437499272096421175334),(1662,132504104665261),(1669,73450914547251691101208776),(1670,1080994218401956017),(1673,1062179152879045114432671850506),(1676,1121517268058628256),(1678,8634058074443668545626),(1683,139104597401805),(1684,1035942827086372998),(1685,79170139185167),(1686,113259361722383),(1690,13577312602188029632529),(1697,1139547061408858292),(1699,8486466149785069477952),(1700,995415378779332754),(1701,1139544861848199306),(1702,102816753819818),(1707,139104597156013),(1708,1116998822675218605),(1709,8486484144393913065499),(1710,1139543762806513837),(1712,112710680551572),(1713,968374537145409671),(1714,8929066406522781909138),(1717,139104597450929),(1718,1974499),(1720,139104933011692),(1721,76473561182699992212930731),(1724,869297544567799968),(1726,1135026966354985116),(1731,972895731106365586),(1732,6494042137350181625991),(1733,14228791441),(1734,130304208887976),(1736,9187577558973266985127),(1737,5111783787408652625982233968566452),(1738,13577348635934797389872),(1742,9187564045973885362352),(1745,85768014356507),(1746,1974318),(1747,12214345785),(1749,139104932954293),(1751,132505916866772),(1752,16980533461),(1755,9298276039463033053394),(1757,13355929156955920621615),(1759,16979435613),(1762,128106997809320),(1764,16643727447),(1766,599232500292500697545736077446),(1767,134704335896755),(1768,73148720008353628869181578),(1774,8597218685024632193230),(1775,106115221545133),(1776,8929061902373466046630),(1777,869293695404605585),(1778,111829881547431942942285874),(1779,76472675432724834878128272),(1780,132505177284623),(1781,1121514518809747640),(1782,990911229463224480),(1783,118211460300960),(1785,121510733488343),(1787,9298276039463032750258),(1788,73146875099735434166681735),(1789,102265051635847),(1792,13208386729564038815782),(1796,1892398),(1799,599232499111769452597506064552),(1804,75264635363083714307678375),(1806,12953329680),(1807,869283246352506959),(1808,9298276032309361516649),(1810,1080981022718935184),(1811,132504036917312),(1813,9335169527061367390388),(1816,9150675058121249792105),(1817,9150639029324163661929),(1820,13355924648408021327914),(1823,56524108186546687029100686),(1828,16980476123),(1835,8486466157489234174016),(1836,12953518225),(1840,842273747646120104),(1843,7505115550093248009750285254524978),(1845,136903963312332),(1848,136902151102633),(1850,108203325485551235583762502),(1855,1099011914909573335),(1856,1094495120471548039),(1857,990912328102273181),(1858,133605830647955),(1859,1058466323049701515),(1861,1094477526137757831),(1862,6899911046515666509959),(1863,1121515614361501830),(1864,10403111055),(1866,12766200854575686836250),(1872,109412029908202684592807978),(1873,131951059410991),(1874,120410617364555),(1883,126457662332999),(1884,1121516718302814411),(1885,1892458),(1887,11437499272096421175318),(1888,102816082665619),(1889,8486430115490425069607),(1890,8486484121854260568154),(1893,1094502817254269129),(1900,11437247068317056942099),(1904,792357796103220073476047437872),(1908,106114617442449),(1914,6863017558368784269427),(1915,37783396502000237560561704),(1918,63145794043468081231188187460934246448),(1920,13208337187768711438383),(1921,1914089222441812010),(1926,118757994504337),(1927,12550594707),(1928,8966135553199758000274),(1930,1121529912375124149),(1932,120960776306895),(1934,136905372696736),(1935,117108727062668),(1936,139104933011676),(1938,1139531664957284528),(1939,13872496542763753201720),(1941,891425031574052344718489354278),(1942,132505984000209),(1943,1121510117407432849),(1944,136904030511321),(1946,1396182408629633046),(1947,136902151151776),(1948,1121502421631434912),(1950,1121528812058255520),(1951,136903157973152),(1952,1121517817142968477),(1954,136903157612701),(1956,11142099159290017587238),(1957,950361788171845811),(1958,139104530170069),(1959,132505916383377),(1960,16980476061),(1961,120960172171409),(1964,1089998668676251814),(1965,623997044361407791257462661287),(1966,139104060121269),(1969,9335174029561348587688),(1970,1139547611030438069),(1971,1139544311555612853),(1972,13429788193594314154028),(1974,33798608172834084745915700856586253414964740284426),(1976,7261399777570449922909246547361830),(1980,139103053684881),(1981,76473745659174319862538454),(1982,1121528813198770333),(1983,13651113095329869389874),(1985,108202661326189092844003375),(1989,76473745663672971553325268),(1990,9335174031209408135340),(1992,599233708074473546525510582444),(2003,119857237680263),(2004,6490995067489639504846907622416416),(2006,134702188298408),(2011,108202698242195238399959087),(2012,133603213615258),(2015,139104060399773),(2016,1824007880823758854),(2017,936862535504150543),(2019,108203104088588605979025455),(2021,1139544862251368629),(2022,15975961310911032246286),(2024,1080963428250927248),(2031,106114953125934),(2041,9298212957725321977899),(2045,1085473625149341856),(2046,8855504605810728960144),(2070,9150512881256066572303),(2073,1053939631262097546),(2076,132506586898503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2542921 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276401809d0ff1 0x197a1d2c95f08f9 0x9b61c1803104da 0xfbe65984ef0fb9) (w 0xfbc1c0802b1099 0x9b4049865f0562 0x13741c18031040e 0x1374401402b9966)) (q (w 0xbec3fd426d9966 0x26b441a43818202 0x1c344cb832f1efe 0xe0420687490e86) (w 0x81c1368423128a 0x13440ee815902ba 0x32cc33a861309de 0xac4012809303ca))) (q (q (w 0x1a7a136c0310cbe 0x1fec0f28d7103ba 0x20041c1802b04da 0x50c198877a8057) (w 0x248c1bb82b10a16 0xc40158b8f0cbe 0x139c0f282071ae2 0x712015ccb309ba)) (q (w 0x350a018c4eb01fa 0x9d20e2c15d007a 0x289c2b18387003a 0x248c0e285c506ae) (w 0x8c426e81e502b2 0xac119803109fe 0xac71540319966 0x5740f28cb309ce)))) (q (q (q (w 0x158c0528242838b 0x3f42dd83570b8a 0x248c0e2803d024a 0x137427584e70062) (w 0xf8a018c02b1966 0xf7a052c4bd0e52 0xd3473a40fd871e 0x90e2c68a0c838b)) (q (w 0x22aa136c6271525 0x2bca13ac39d0e8e 0xe0643c8881069a 0x37921c1c1b10cb9) (w 0x200c40388ab16fe 0x27ac67a43879016 0x3adc3bb43ef938a 0x21ea20ec8031016))) (q (q (w 0x21ac43f83811d8a 0xcfc31d86768703 0x21743d4886488bb 0x22dc440446d90b6) (w 0x11ce049886b109a 0xe3c25e89f90ae5 0x1336049884d10a2 0x1e1226ac3f5103d)) (q (w 0x22ac40044e187ee 0xf5401288d712ba 0x11b452187ca89f3 0x94123809309f2) (w 0x184c49b8549154a 0x40465c8bef0cee 0x78417b804b05f6 0x290c12644f98cf2))))) (q (q (q (q (w 0x13e408e840116e2 0x2fbc33b89370c62 0x19e40f082fb1972 0x2a9c2e28906849b) (w 0x2fbc3098937004a 0x78417b86e7048e 0x100633b824d0cf2 0x21f44478de5110d)) (q (w 0x177a27cc871112e 0x177c27c44ff842a 0x172c1ea84091026 0x146e1f9809305c6) (w 0x146c2e2879d08e5 0x1c445488d7138a 0x11ce04984bd130e 0x9423985c7120d))) (q (q (w 0xbdc123858b0c26 0x19e42d48bef03c2 0x19dc12689f30a06 0x652200c40102ba) (w 0x12e43fe880d059a 0x1fdc01281958126 0x122c1f483670b8e 0x141c0a1840115a2)) (q (w 0x1b9c4f9845d0a06 0x16a433b815d049a 0x93633c81e105ee 0x38c440086f70d95) (w 0x23e437683690cae 0x8542ee853f1f4e 0x265c4c381df09f2 0x940498071097a)))) (q (q (q (w 0x1fdc080867109a2 0xbec17b82470b92 0x13742e2858b03c2 0x6621b3c24d09de) (w 0xd9c1bc805f090e 0xbdc2738443126e 0x13740f08cb905f6 0x139c092824d09de)) (q (w 0xeb41f84199849a 0x197c6e2837b08ca 0x234c24082b100f2 0x94049850b0286) (w 0x1fdc10a870d09ba 0x265c17184f90b92 0x4f425c8071048e 0x564474854900be))) (q (q (w 0x1374309812507aa 0x94049824d09ce 0x350c33a85c91486 0x24dc2e2815d0332) (w 0x17c025813c80bf 0x5740cc8d430b92 0x3742025c5c107aa 0x24dc2d181c30ace)) (q (w 0x7a202fc24d09ba 0x24dc0268a430056 0x3b040de82fb0242 0x13bc0ae8d430b96) (w 0x12c02f824d09ba 0xbec65c8120809b 0x1d5c3cf83808243 0x386446b807112ba)))))) (q (q (q (q (q (w 0x81471f82a518da 0x134404985cb1012 0xbec029810105ee 0x139c65c84430242) (w 0x13433881e503c2 0x13bc26e805f0096 0x12c3ff8025049a 0x14e51e8bcc809b)) (q (w 0x23dc123861308d9 0x1bdc08082fb05f2 0x2194491805310b6 0x1374268893710ba) (w 0x1bdc5be87a68243 0x24c268813d8846 0x20041268613004a 0x24c1e8886e8333))) (q (q (w 0xbec08086f7004a 0x484268819911ee 0x24c025805f009a 0x486405824d004a) (w 0x5fc1af89351a85 0x242c13e800903c2 0x1340ac815d05f6 0x22aa0bfc24d1246)) (q (w 0x1e643a3817f0202 0x17c26e812110d6 0x17e012824d0096 0x13402f80531245) (w 0x13612684dd126e 0x139c4918a711b39 0x18e42d48a430056 0x13649b824d009a)))) (q (q (q (w 0x7840048d710735 0x134468810b05a2 0x5bc297404d804a 0x257c2b4405386a6) (w 0x2f9202fc423189e 0x3d2434941218be6 0x5fe15982b91932 0x6660d7808307f9)) (q (w 0x15ca0d7c0e51db1 0x14aa0f2c3b10776 0x14220f4c191030e 0x13c47a6424d8286) (w 0x1c1414a870284fb 0x6c410086010c3e 0x23d432d42a5860e 0x20fc287883c86bf))) (q (q (w 0xda60d886aa86cf 0x2960498d470149 0x32321bcc4df01f1 0xe3c052438191be) (w 0x1c42052c84d10a2 0x107c71c804706a2 0xf8c0f2836d084e 0x3f4472850f09ee)) (q (w 0x12f44fc8729071e 0x2a1a0f2c39d0e8e 0x8fe655815f047e 0x1ff2048c09110a5) (w 0x270c1f8436d804a 0x22321cdc3f30ba2 0xec62bb86170b1a 0xed40ed86af072d))))) (q (q (q (q (w 0x111418987ea87a3 0x61c1e885750a1e 0x250c0fb861f008a 0xa0425e89f90972) (w 0x1f441db80a2830f 0x7a40c788b1072e 0x109434c89c10e42 0x6cc17b82470bfe)) (q (w 0x22f40c381a70ae2 0xa0425d89c5097a 0x224405860f046a 0xbdc2128c488147) (w 0x185c0f481a71382 0x271425e88bd0a1e 0xa0440281878976 0x2004405860f046a))) (q (q (w 0x46440080890146 0x61c40540a38962 0x73c0e88801088a 0x183c14082fb034e) (w 0x250c3fb8293046a 0x61e01280930972 0x137c26484590275 0xe240c38143113e)) (q (w 0x24c14980a30382 0x17143cc859b0016 0x941b685c90fee 0x1fdc03483d50046) (w 0x1704403836d0b92 0x137c66085048017 0x8c0a1811900d3 0x102401280f907aa)))) (q (q (q (w 0xac409440a38016 0x16ec15684b90fee 0xdc475801d0b92 0x14a200ec0250126) (w 0x143c18b85730ba2 0x8043ba83b10356 0x202c25e89f9117a 0x12bc2238805100e)) (q (w 0x9404984c10a06 0x23ca01bc2150712 0x28cc1564129a066 0xc5c1cd8e00830f) (w 0xb40b08e8d03a2 0xdc2578345088e 0x27e445e82010eea 0x13042818215097a))) (q (q (w 0x201c405850f030e 0x17140128093100a 0x140c52183d50046 0x61c33782810982) (w 0x7404688090562 0x24c25c870d1f52 0x1e0c4814037804a 0x20c415482471016)) (q (w 0x8c01285c5004e 0x1cfc710402787aa 0x201c405850f1c02 0x91c7ad8e67100a) (w 0xd6401681610556 0x9c0c380370712 0x1fdc7d482b10252 0x12e4386808d003a))))))) (q (q (q (q (q (q (w 0x271425e89f9117a 0x9404985c50976 0x762e483d50046 0x7408c814d00d1) (w 0x8c2e08c270b76 0xdb4005840907aa 0xa40c3400b8146 0xc005401d87e2)) (q (w 0x16ec2d8400b800a 0x170426e804d0cf2 0xf54011800b0986 0x9e3c180d08017) (w 0xa67a08c6f0a0d 0xde0a1802d9e8a 0x141c6f3845f0249 0x9c0e6804d049a))) (q (q (w 0x202c048889f006e 0x80411a87950286 0xdb4012809303ce 0xac42e283d50046) (w 0x840c340378076 0xb54401401d803a 0x1a64008021900a 0x9404984bb138a)) (q (w 0x8c405800b0b8a 0x91c590400b87aa 0x16ec2e080370016 0xb3434088088017) (w 0xde402880d0936 0x17142dd836d1002 0x16ec0258f5a811b 0x2b9c4188e8d1d16)))) (q (q (q (w 0x3e2025c08d1096 0x24601281431e5e 0x28e012809303f9 0x12c15885bb06da) (w 0x2c04680910fee 0x203a005c5c90b8a 0x28c3fb404b874e 0x12a048c2b1011b)) (q (w 0x1cec23d40a3842a 0x203c18387fa8253 0x156422580930346 0x50c1e0834309e6) (w 0x49432f850b0a06 0x203c0888102830f 0x4fc0c987fb1006 0x290c62083c50a12))) (q (q (w 0x24c2e48187095a 0x184c1b68127004a 0x49400e800501b2 0x40e314862b0c4e) (w 0x50c2e485bb0119 0x40c15886530a16 0x40e1b68629024a 0x40c2e285c10ee5)) (q (w 0x1ba2088c005087e 0x44419f84ab0b76 0x37e2081c1030b8a 0x1a240254111800a) (w 0x20246f0821502b6 0xdb42dd808d0562 0x3642025c7f70b8a 0xac45738e0f0516))))) (q (q (q (q (w 0x16ec025808d02ee 0x40c2e485c506da 0xb407c404b8ff6 0x94025802d8286) (w 0x236253839e8097 0x172450b404b8096 0x24c07c832c8207 0x13744948e6a824f)) (q (w 0x10246fd81270326 0x72093c4091676 0x140c11a82b11d72 0x2c0258093049a) (w 0x4fe012808d06da 0x18d411a82b11b25 0x141c37481430c52 0x24c5218343125e))) (q (q (w 0x247c1ff8403004a 0x64c044832c82ef 0x5dc09f84dd09be 0xdb425c870d024e) (w 0x9404985c50096 0x1aea044c08d0016 0x196c30985c90cda 0x142c0a185eb0562)) (q (w 0x9404982010f4a 0x13740c984d10112 0x2c02584df06da 0x12c26d8a43011a) (w 0x242093c08d0016 0x50c75c801d0b92 0xdb409385090a06 0x76046800b0096)))) (q (q (q (w 0x22400e84090205 0x234a00ec5bb06da 0x12e166849b1682 0x2a6c78880cd1691) (w 0x42c0c9408984d2 0x2466db8ad0811b 0x40e19485d30cd5 0xb14165864506e5)) (q (w 0x4fe58c82c6824f 0x290c31384eb0ced 0x203c2b6880882ef 0x63e1f98ae0830f) (w 0x129c53884111139 0x3fe07f8ad88347 0x29e2031c14d00c5 0x362c0568f1f00da))) (q (q (w 0x1b62778509167a 0x2b62838a9d1485 0x293a0e0cf370f55 0x73678e84db1e7a) (w 0x8d20f3c4e51d05 0x10120fec20d0592 0x160c33c424d8776 0xaae24d877e8553)) (q (w 0x1a7a164c1c90ef9 0x81216ac1bd009a 0x24c3da4205834e 0xb043404313863e) (w 0x126c0004317892a 0x199c2fd4001859a 0x93c21085fe863f 0x1db43b7868f0d9a)))))) (q (q (q (q (q (w 0x6342e9859d170a 0xdc4022801103b2 0x250c70081fb0c3e 0x271425e88bd0972) (w 0x143c3d983b50976 0x93e01280d283b3 0x140c6d7842d01fd 0xc6c4b6432d942a)) (q (w 0x13bc283431b9e42 0xdce0a180f906b3 0xe5e1838b770d0d 0xc321cdc4431b0d) (w 0x2fdc3bc430d8a1e 0x19e47908bf115d6 0x363417d43b1804a 0x289c0768fa71e2a))) (q (q (w 0xf46b8826d18a6 0x3b21dac4dd004a 0x30b428c43b79bf6 0xc6c3138f8d06be) (w 0x27f21ddcf15004a 0x27e433a83c18b16 0x202a1e2c4f70e8a 0x7b417543d193ea)) (q (w 0x202a1f1c25319f6 0xcf435f43e999ba 0x5ec3ff43ff8b62 0xf2c3138025100a) (w 0x171c2de85c90b86 0x3c84451891882f7 0x5ec0de82fb1322 0x5ee199802514ca)))) (q (q (q (w 0x57c655862f1ae5 0x5ec11682270446 0x8b42e183ca82f7 0x39241fa82748803) (w 0x8b4400817b07fe 0x40431986370592 0x57c200828b05f2 0x233213ac5c9044e)) (q (w 0x4b439c81c90b7a 0x5ec01282750666 0x4b40de869e825b 0x1032096c02502f6) (w 0xe445c8345074a 0x137426881011f4e 0x22e439d894e82f7 0x142fe80390f12))) (q (q (w 0x5ec17c8d65048e 0x13740aa88030846 0xccc328814f02a2 0x77430986791a86) (w 0x1a7c47b81e10f56 0x57401288011016 0x189c6ac403982b2 0x5ee01288f703ba)) (q (w 0x77640684d50ff1 0x184c313880d0936 0xc6c28c42759002 0x13f413a80d31232) (w 0x32e46d8843f004a 0x29ba069c03902f6 0x9419a83370f7e 0x3ff46ac427582ba))))) (q (q (q (q (w 0x56401286791e42 0x9d40a880d30593 0x230a069c12d0072 0x137409a80d30982) (w 0xbdc13a81510592 0xe4096817b05f6 0x8fa01cc02510e6 0xf2c28b89f50b02)) (q (w 0xe401286271ae2 0x13f432f40d38bda 0x57c543819d0336 0x945fa87ab0072) (w 0x8fe319817b81a6 0xccc19a81511ff9 0x4b40bd815b0512 0x5ee2f6823f0cea))) (q (q (w 0x2fe23180bf01ad 0x198206bc2db0521 0x57c543819b033a 0x70409a80bf01ae) (w 0x8fc0bd82f905ee 0x15fc55540bf8072 0x945fa8679025a 0xe405f8bf101a6)) (q (w 0x1c2bf81ce81af 0x2fc45fa80d7199a 0x34c05f86770cf2 0x2fe01c812d004a) (w 0x20341fa88b51009 0x20043fb87f91012 0x34e01280bf025a 0x1bc439d903908f1)))) (q (q (q (w 0x8a424d816b0536 0x5543fc871f100a 0xe409688010fee 0x34e0698025017e) (w 0x34a06bc0e31059 0xfb40ee412d8b72 0x2fc01c83cb0c26 0x34c2df8025025a)) (q (w 0x2aac17988148073 0x8e42db85e702be 0x1d940918bc8817f 0x16ec205876481a7) (w 0xed4491412389ba 0x3d942538bf51e42 0x4b6012803901c2 0x4d640381b10ff5))) (q (q (w 0x9940cd827502bd 0xbdc19a83370e72 0x69c0498025026a 0x8e46bc815e826b) (w 0x29c45e483cd0a66 0x128409b8975147a 0x69c04984a7094a 0x35e4049417b826a)) (q (w 0x8e42d9833883bb 0x4dc4ba81dd02be 0x24a114c4fb0126 0xce406a823f9656) (w 0x1aca13ac1350126 0x1e3c4de84f712ba 0xebc2e287db0202 0x32bc17d80e30fea)))))))) (q (q (q (q (q (q (q (w 0x220c7a285b91486 0x1254012883302be 0xb7415884fb09a2 0x1a1403342c98126) (w 0x200440381b30592 0x69c09a817b0452 0x24cc358406784ea 0x16403289bd0536)) (q (w 0x9441687d501ae 0xebc276823f0126 0x200424a88070366 0x9d4158813502f6) (w 0x116c1a18093173a 0x69c09a8229095a 0x293c09a8067025e 0x69c09a8229095a))) (q (q (w 0x8a479b8093066e 0x19e09a81a70126 0x25ac44680810da5 0x1b4c445412f87e6) (w 0x4bc3418867205a 0x7d4553880b019e 0xfcc20b8453194a 0x16ec2848bbb14ee)) (q (w 0x4dc2e685b90a32 0x24a097c801092a 0x344c03241379ff6 0x36414c81410de2) (w 0xebc17b8cb9048e 0x20b43ea80d700cb 0xac404980250686 0x290c071806481af)))) (q (q (q (w 0x35c34288330fb6 0x57c657833703c6 0x12b425582dd026e 0x201c0d982b1025e) (w 0x200403381dd092a 0x4d4049802502f6 0x2cac06a4065834e 0xce40d3813503ba)) (q (w 0x21a2032c09300ca 0x2040cb4067898e 0x2a34405842300ce 0x29c426881f5019e) (w 0x141c1f984171e5a 0xfec2dc85190a16 0x57a033c9010126 0x19c049897503ba))) (q (q (w 0x19409a8807034e 0x33e2dc86b680cf 0x19c40085071212 0x4d406a80651202) (w 0x20dc24a890080cb 0x22f439d8f83189e 0x1d6a033c6ef0de2 0xbc02983530032)) (q (w 0x27c4e087c700fa 0xac415a82bf04aa 0x38c033829b053a 0x20ec0b581b10126) (w 0x20f413380fb039a 0x16ec06740198362 0x20042538bc91212 0x3ec2dc83670032))))) (q (q (q (q (w 0x3fcc13386851082 0x9409a806518d6 0x6640381b10126 0x2312017c12d0125) (w 0x352029c09305b6 0x1fec1fa81a7005e 0xcca017c8070362 0x36ba032ccfd017e)) (q (w 0x169c51e86f5007a 0x35b45cb8a710be2 0x1ce417081a10b76 0x15c01283311a9a) (w 0xbec03280930072 0x24c02b87fb0866 0x201c0d88019005e 0x35aa00cc1eb034e))) (q (q (w 0x24c11c82331f5a 0x24c1448b2a805f 0x19e02b843280cb 0x24c0178065066a) (w 0x3f42032c0d5005f 0x245413882db1cb2 0x7ac1fa8093004a 0x1ea03ec065005e)) (q (w 0x2454253809f8f72 0xe4639828b07ea 0xbc049802500fa 0x1ef47c8402f80ca) (w 0xa24049802504e2 0xe47878aa480cb 0x9c413987b900ca 0x1961448093004a)))) (q (q (q (w 0x13f46c6812d0775 0x1f616e8f211ae2 0x26e205fc09307ea 0x1fe4067c80502d6) (w 0x2fc2dc85bb1a5a 0xac4144815100ca 0x24c01283370666 0xbc123801903d6)) (q (w 0x10cc02b80d480cb 0x1940178093066e 0x19626e84c8805f 0x2fe0498067066d) (w 0x24a06bccfb0ff5 0x8cc11c815f1e6e 0x10cc04980bf00ce 0x2fe6ae8aaa80cf))) (q (q (w 0x24a06cc5f31a85 0x9447340fb9e4a 0x24c2f6812d8126 0x31945888c65025f) (w 0x16e436c41358126 0x30c14881550562 0x2004306841b087e 0x318c54884e7007a)) (q (w 0xbc012815f0c5e 0xf5409a85a90126 0x19a09ac067045e 0x3ec033412f825e) (w 0x368c1e2880681f7 0x1baa09bc22f00ce 0x21ec44088790582 0x17b40128137104e)))))) (q (q (q (q (q (w 0x4de2c5809300ce 0x4dc0a0caab0ff5 0x137427786710b72 0xbc0f580fb09a2) (w 0x202c09780670b52 0x27f440140fb826a 0x7dc36a89ff100e 0x8bc1ea80191a5a)) (q (w 0x3ec11e82070b16 0x18dc3b4412f8126 0x13745488503147a 0xe3c0408ce8826f) (w 0x4bc41f883b0f8e 0x17bc555815f026e 0x169c07d8207047a 0x7ac049858b0b52))) (q (q (w 0xf54033802f0032 0x50207dc135045e 0x24c01781eb1aba 0x2e4a097c13500ce) (w 0x3a5209bc09302a2 0x25740a0c8031b46 0x81c69681f70daa 0x137431d8f5d0666)) (q (w 0x328433a80e109a2 0xf542f680190cf2 0x24c0338137045e 0x19e09a80fb025e) (w 0x33742f883c11005 0xa6c597815514e2 0x94c4ff890d1016 0x7ec06786d50dae)))) (q (q (q (w 0x6840a8816b1a5a 0xccc19b88050562 0x2aac3fd85b91ada 0x56411c87f9100e) (w 0x9411783d500ce 0xbc00c81eb0126 0x19c16e83f480cf 0x28d207dc0930666)) (q (w 0xe417c82c7027e 0x26447248653025f 0xbdc55581e111ee 0x4d604980e1004a) (w 0x1da45b883770301 0x140c78c8aeb0b96 0x206432986510a3a 0x19e4147812d00fa))) (q (q (w 0xcdc19984dd1522 0x245c4ee412d8126 0x7dc03e86d51016 0x3a8c3ee81091eca) (w 0x1fec40187f907ea 0x3840a88135025a 0xbc00c81eb004a 0x24c19b833300ce)) (q (w 0x2f1417b40fb81f6 0x19e41e18d0c825b 0x368c40184dd0996 0x245440541378202) (w 0xbc43fc83f504a6 0x24c0708025026e 0x1b5448b80670ff6 0x4b400c820703ee))))) (q (q (q (q (w 0x3ee0f5802f01f6 0x3ec096c06701a9 0x14342fb8cc881f7 0x1a2c60241378836) (w 0x19c1fa413f92b2 0x108c4c183aa82f7 0x130c1f88803068a 0x19e440285b10786)) (q (w 0x129c28084fd1002 0x17144058613092a 0x34b409f83cb0cbe 0xccc0a8812d033a) (w 0x1e4033802f066a 0x5ec04982dd01f6 0x34b448d80d4825b 0x19c7b180d4827f))) (q (q (w 0x4fa096c12d02f6 0x1fea09fc093195e 0x4d43fc8ea3114a 0x7ac01283330562) (w 0x171428c89590032 0x24c09f81511a5a 0x5ec09680d5005e 0x19e200cc06701f6)) (q (w 0x647fe802b09fa 0x56406a813f02a2 0x19c0f58093025a 0xaa00cc17b01f6) (w 0x3ff4120822b18ba 0xbe04983310336 0x19e7908c5d0775 0x54462f8f790159)))) (q (q (q (w 0x4b63178fca81f7 0x7ac19a802f066d 0x16dc04980d501f6 0x16fc00c402f8032) (w 0x4bc01e809e826b 0x14c2e083b109ba 0x7ac0128039094e 0x15c049814f02a2)) (q (w 0x3742029c019005e 0x19c403280cf034e 0x1c06285030562 0x3fc19e8deb0cae) (w 0x2a9456c8ddd1b0e 0x642e08d2d004a 0x35402987fb04a6 0x24c0a88057026a))) (q (q (w 0x27e253880b005e 0xac452481a7019d 0x195c3f683a90ce2 0x2f2c1bd80070a06) (w 0x10f45c7839b067a 0x1fec1298d2d004a 0x129c61485c11016 0x640298067013e)) (q (w 0x54402b813501aa 0x23b2067c093005e 0x15f41a184cb076e 0x10dc57086790b42) (w 0x30a404f80cf09ba 0x19c0a78025094e 0x4d406a801900a6 0x27e049802f00ae))))))) (q (q (q (q (q (q (w 0x1fb2067c4dd1ef5 0x2acc1998241033a 0x24c33c85a30b42 0x2a0a09ac01903d6) (w 0xac4199865f0056 0x4d426884fd013a 0x27c4008155019e 0x7ac01280671016)) (q (w 0x35402987fb029e 0xbc0a8801900ae 0x24c01287f90126 0xbe14483328057) (w 0x14e01e8ecb149d 0x6601584830031 0xfba015c41b0251 0x23fc405405789a2))) (q (q (w 0x1fdc2de83f480cf 0x17b47b2409d8032 0xb6c2f6807c813f 0xea03ec093013a) (w 0x194c6ab40cf8032 0xdec1c841359486 0x195c37489c7070e 0x1fec129814f1522)) (q (w 0x1fe403e880b05aa 0x30a440280cf004a 0x2742f68949026a 0x1fdc0498ddf0b8e) (w 0x8142ba413f8032 0x14a439785cf00f2 0x36c0aa8491068a 0x27e406b8ebf02c2)))) (q (q (q (w 0x1e1c3798729117a 0x4fc30985fb0f16 0x1ffc402850f026a 0xac411180cf0b8e) (w 0x201c04e85ed1012 0xb543fd82531c3a 0x1fe46ef807d1016 0x9400c87f71292)) (q (w 0x39c47b1407d8126 0x643fb809d0bda 0x1fda03ec07d0126 0x128c62d40938fe2) (w 0x1fdc2e1807c813b 0x37dc405407d8032 0x35e305880a819f 0x1fdc2de807d01a9))) (q (q (w 0xd7c40540198032 0x3561fb821680fb 0x1bcc09ac0190971 0x23943328584827f) (w 0xe3c25e89f90ae6 0xfdc34641598032 0x606623880a82f7 0x65e3fe81710ef5)) (q (w 0x165c77e419b841e 0x6419482c50596 0x1fea0cec7190e3a 0x6863fe880f0e06) (w 0xe720eec01907c9 0x5243e041e38032 0x223a0fac7fd0293 0xacc0dc42059c66))))) (q (q (q (q (w 0x3b0a0dcc18b04a6 0x272086c10d0102 0x3d946d580390b42 0x54479b409d85b6) (w 0x10d440542179a5a 0x8a6132880a8447 0x202a115c6091015 0x237c40542338c1a)) (q (w 0x8fe2f9851c8473 0xca2120c019065d 0x17cc13942658032 0x9c62f9844284cf) (w 0x202a139c6271015 0x6432542758c5a 0xa4600c864c8513 0x202a15fc0190c91))) (q (q (w 0x17cc22042c78862 0xb6e21d880a8593 0x202a16ec4391015 0x642ef42e18c0a) (w 0xca600c85da85e3 0x19aa197c0190bb9 0x9a440543318032 0x9ae135880a84d3)) (q (w 0x1782195c0190655 0x17cc4f943438032 0xdde2f98a4c86bf 0x202a1c3ca9b1015) (w 0x6424e438f9612 0xe6e544880a8723 0x202a1cec0190969 0x17cc5c743a59b62)))) (q (q (q (w 0x80600c82008753 0x1c21d5c019096d 0x6425d40718032 0xec600c84bc875f) (w 0x202a1dac0190a71 0x2cbc40543b7951a 0xf1600c853c8783 0x113a1e6c0190a8d)) (q (w 0x305440543e58032 0xdf62f9837c87db 0x202a1f7c5f31795 0x2ffc40543f58f42) (w 0xffe60e880a87f7 0x1eea200c5f31771 0x17cc62b44058032 0x3ce2f980f28817))) (q (q (w 0x202a161c0190585 0x17cc676440d99c6 0x107e66f880a8823 0x202a210c5f317b9) (w 0x17cc5f14427996a 0x10c600c857a885b 0x1612219ccb11015 0x256440544358032)) (q (w 0x10e6740880a886f 0x18e221dce7f1015 0x3a2c405443f8be6 0x110e557880a8883) (w 0x202a223c8d11015 0x17cc626444b97ae 0x114e602880a889f 0x166222ccc1b1015)))))) (q (q (q (q (q (w 0x3344405445b8032 0x117e2f98a4888bb 0x1802231c0190bc5 0x6430744658032) (w 0x11ce790880a88db 0x202a240c6c71015 0x145c40544839ece 0x12762f98f5a890f)) (q (w 0x187a250c0190a9d 0x641ae44a38032 0x12be00c863c86bb 0x19fa25ac5f317e9) (w 0x6434e44b78032 0x12ee685880a8973 0x357225ecc951015 0x6435044c38be6))) (q (q (w 0x135600c8c92898f 0x202a273c0190d4d 0x14440544f1902e 0x13de2f9881c80a3) (w 0x3732035c06b1015 0xfac40544f98be6 0x9862f9826087d7 0x202a27dce851015)) (q (w 0x1534405403d807a 0xff600c83fc8a03 0x202a1ecc3d91015 0x42c40545059086) (w 0x145e605880a8217 0x67a078c0f11015 0x641c2419f8032 0x202c00c8474870b)))) (q (q (q (w 0x146e00c86f688eb 0x8d228ec5f31eb1 0x642a942358032 0x10f62f9843c8a4f) (w 0x202a296cf8b1015 0x25b440545339232 0x14de372880a8a6b 0x202a29cc5f31999)) (q (w 0x64457453d8fce 0x152600c87a28a8f 0x202a2a6c0190d9d 0x643d9454f8f5a) (w 0x155e5a4880a8aa7 0x202a2adc0190eb1 0x17cc455455d914e 0x159e00c871a8ac7))) (q (q (w 0x202a2b4c5f30ef1 0x17cc0ef40238046 0xb8e2f982e283bf 0x1b822b8c019121d) (w 0x17cc11d45778032 0x15ee2f989068477 0x1e9a168c2d11015 0x2154405457d8032)) (q (w 0x16262f9869e8b0b 0x202a2c9cc431015 0x318c40542a18542 0x166600c88b28b2f) (w 0x3022cdc0190bd5 0x6427040c18032 0x167600c865489c3 0x207a068c01901a1))))) (q (q (q (q (w 0x9b4405459f8032 0x37e2f980de84db 0x1072050c0a11015 0xd1c405441d8be6) (w 0x4f600c813c868f 0x23220ccc0190331 0x23440545b38032 0x9f613e880a811b)) (q (w 0x12a0fec01903f9 0x3ee4405404b8032 0xe0e00c83828b6b 0x202a0f2c01903c9) (w 0x17cc08841a38346 0x9e00c80268223 0x202a081c0190205 0x2a2c40543818702))) (q (q (w 0x13fe00c84fe8b9f 0x202a2e8c5f30f71 0xa9c40540918122 0xa9600c82a4854f) (w 0x202a044c0891015 0x17cc16a417782ee 0x1fe2f9807e85ab 0x202a0ecc01903b1)) (q (w 0xc6c405432d865a 0x6600c83968637 0x2fa1cbc3bb1015 0x4b440540bf8be6) (w 0x14e029880a825b 0x21021ddc7c30e65 0x3894138436b86d6 0x10cc12e82fa8bab)))) (q (q (q (w 0x175e10087a48867 0x1766269875303c5 0x166a2edc615057d 0x118c17745dd8576) (w 0xbbe08484d3061e 0x118e1d8850f1e05 0x1c122efc9e10661 0x10c441e45e18402)) (q (w 0x26046dd45e3907e 0x38022f2c805100e 0xdd419745eb8a82 0x56c344432f85e2) (w 0x20f47e3882082b7 0x94c1714375907e 0x3f1c41145ef9046 0x17de3c686248be7))) (q (q (w 0x17ce42785f310a1 0x1c22fec2530b39 0x181662786019276 0x3c32304c2470465) (w 0xba4704460b829a 0x1836183859a85d3 0x183e0a78ded12c5 0x326c27684031bdd)) (q (w 0x141a307c14f0c1e 0x2534198461196ba 0xa41c543318e0e 0x137c01e4029829e) (w 0x185e0a78a6e8717 0x12ba30ec5a91c91 0x1054607461f8102 0x215c0a387f2882b))))))))) (q (q (q (q (q (q (q (q (w 0x142c24a83aa8c4f 0x25d4277862714e2 0x19e433a861304ea 0x189e21f81430b52) (w 0x189c0a18975143d 0x3c744ad8c5e8c4f 0x156420a46298286 0x189e31486268c57)) (q (w 0x15f2314c5a91ea1 0x3edc400457d8846 0x1054433803d0a7e 0x3c04427462d8b76) (w 0x18ce45e83b08c5f 0x189231ac29310e5 0x1a6c3c687611036 0x18de15982b90d7a))) (q (q (w 0x5ac31cc20d1ee1 0x173411a85bd0fee 0x18dc038875703a2 0x19d430985fb0496) (w 0x16a40e886630b9a 0x1c44cb87570c4e 0x18f62dd88608c77 0x1916327876b1bb9)) (q (w 0x200425187d30ab2 0xf542c4813d034e 0x18c43fb816b0c7a 0x19d42de84d10c26) (w 0x143c1b3887b0cf2 0x19042d482930c76 0x12d231dc61d0b6e 0x18f64288e39034e)))) (q (q (q (w 0x143c31e85bb1091 0x18ec426883510a2 0x27e40ae82930b6e 0x18ee30e86350762) (w 0x4f42f886451001 0x1f442dd862b081e 0x134443c85b309ce 0x19d431886130cf2)) (q (w 0x16f43fb82bb0b52 0x10fc31d883d109e 0x4f630e86350c4e 0x1fac4278305096d) (w 0x347431b440f9ab6 0x27ec15e81090b6e 0x198c2e683050a92 0x1a94386862703a2))) (q (q (w 0x1c44cb8757026a 0x18a431a813d081e 0x184c2f746318c3a 0xa4c31885b70cea) (w 0x18c609e86350b52 0x19d430985b70151 0x265c20786310b52 0x18a409e825300e2)) (q (w 0x2a62dc861d0c6a 0x1f6209ec53708e5 0x215c445862d09ce 0x292207c0710eae) (w 0x15ac2d988491736 0x2942d98e26814b 0x10542f885bb0062 0xeac15f84950a7e))))) (q (q (q (q (w 0x187403888a9081e 0x16f43fb86130c4e 0x118453889230b72 0x16a419d86790cea) (w 0x18d450f86350152 0xc62d480a90676 0x4e14c8013052d 0xf8a052c5c10079)) (q (w 0x13bc07c40a9864a 0x31a407b805e8533 0xe43fd810901c6 0x1f742098def1002) (w 0x13ac06f88031182 0x13bc268814309ba 0x17e14c80250ff2 0xfa427d80c708b9))) (q (q (w 0x184c30440df881a 0x426329835e81ef 0x78a14cc2bd0655 0x1784132433b8f2e) (w 0x64c517885884cb 0x10362eb8a1a86bf 0xca2207c58d08c5 0x3ac088441587e6)) (q (w 0x4460648c2a81d7 0x201425786b900c1 0x3a8c3ee880f1012 0x137426f81111182) (w 0x18626587f700f2 0x446004801d1b91 0x10bc088860108f5 0x2004064841b01b6)))) (q (q (q (w 0x271c00c80f48223 0x8040cf87050f4a 0x2b84268850b0286 0x271a07ac8030836) (w 0x16ac0cf880f09de 0x127c281880309a2 0x203416b88090d02 0x8c2c287fb01ea)) (q (w 0x943fe841b07aa 0x16ec09285c5100a 0x3d60888485073e 0x17241f88e9100c1) (w 0xea410083a30e0a 0x4942e285bb01ea 0x12141cf80090912 0xb5a030c0c90222))) (q (q (w 0x1dea07ac2b1022a 0x5240be80f5004a 0x115450a85030812 0x943fe806108ae) (w 0x3240888485073e 0x21043cd883480c3 0x4460b6850281eb 0x4561af81931069)) (q (w 0x203a04bc061012d 0x3a8c257416d8d22 0x1e40478c2b0fee 0x64e13986e8811f) (w 0x44621581250221 0x67e1f887170759 0x202475186ad1019 0x115c2e286e9100a)))))) (q (q (q (q (q (w 0x100c2048125080e 0x1fdc088819f07e6 0x18406485c9009e 0x170404b8489090a) (w 0x1ff4107879a809f 0x308402740979012 0xf2027c0c900c2 0x43466a411184e2)) (q (w 0x3cd2086c4a3026a 0x1144141412581c6 0x17a4206859b08da 0x11ec20d8066833f) (w 0x78c1c8873b048e 0x5f40a2428381c6 0x3a34418435f8ffa 0xd82169c15d05a6))) (q (q (w 0x2faa1b0cb1d009e 0x6e618386870372 0xe6a1cfc1d5190d 0xb4c03b43ad8a76) (w 0xb4e0aa833a80ef 0x11ca201cd8b15c1 0x8946c44409807a 0x14a427a85fe844b)) (q (w 0x132c654811e885f 0x24ec75b8478823f 0xaec306445580e2 0xa845168a3c88bb) (w 0x51c2a442a18446 0x214041868e828f 0x9ec142857c8107 0x91c30980d6810b)))) (q (q (q (w 0x214c1b5859a850b 0xcac0c588e086d7 0x51638686a5028a 0x492054c3270151) (w 0x106c07b412582d6 0x37bc27585088317 0xeac07b839088c3 0x426147810881ef)) (q (w 0x3c72088c1111a91 0x101c0d1428f9efa 0x1b8c08a866e8347 0x297c1238dcf0cee) (w 0xebc48b85c50b82 0xf5401180031012 0x45c07c84bf00c2 0x16ec2e487f7004a))) (q (q (w 0x17241b187f680c3 0x941bc83638b76 0x13741b684df011a 0x1fea046c3a30996) (w 0x9426e811508b6 0x1c08b88bf0202 0x332412383d50046 0x1842e085c50a32)) (q (w 0x4541b14061811a 0x3e401287fd004a 0xfcc301408d804a 0x133c027841086c7) (w 0x1841d180070006 0x2342e485c5022e 0x45e5138a4e811b 0xe8c2658b0b009e))))) (q (q (q (q (w 0x1840468261023a 0x47426e84ca811b 0x1042130c08d0746 0x13c2e280070006) (w 0xe8c0308261098a 0x1862e4808d09ba 0xfc4400834505a5 0x106c027891f022e)) (q (w 0x1841d184cf0996 0x1fe40478804811b 0x171403080070b76 0x34214408d811a) (w 0x1a4c124873106a6 0x75c39d82111002 0x128c06f827b04a2 0xed41c181e307fa))) (q (q (w 0x20240d8816b0bfa 0x1fe440388050ff6 0x17042dd85190962 0x17243fb8061007e) (w 0x1714046811d0202 0x18611184c8807f 0x25fa046c0a101bd 0x7da047c6811746)) (q (w 0x3802040c2130102 0x17d409441178c66 0x38c2cf839103c6 0xb2c34940e38582) (w 0x325c2368235062a 0x2002094c2010e0a 0xb5c0d041d7883a 0x6d61c981b48423)))) (q (q (q (w 0x11e175804705d9 0x1a9475f832305d5 0x94c0388135121a 0x986454807084a3) (w 0x118a13dc2291991 0x35b406742d383b2 0xdb616084c6819f 0x9a1bcc1431dd1)) (q (w 0xe2c03f84ef04c2 0x20241468d6100e6 0x8b41588ab302be 0x252419b8335044e) (w 0x50c1bc88c10c1e 0x28f40378a9c80e7 0xbd4037407f894a 0x50c03fc07f0a0e))) (q (q (w 0x137c1f78dee844f 0x50c1c58c9b09da 0x8b611388c10c1e 0xf7c402856f1d75) (w 0x1ffc34081f705e2 0x1cac4a188091d46 0x8040f181350eea 0xfcc40682c11a5a)) (q (w 0x14245e48495094e 0x2304307822d0a0e 0x50c03987f7044e 0xa6a039c0250ff2) (w 0x7de0b5808f01b6 0x7d2113c41b1991 0x1ce03980f900c6 0x12da116c0271011))))))) (q (q (q (q (q (q (w 0x3341384261938e 0xd5c027848a819b 0x40c15f428d944e 0x1c1458f88088207) (w 0xa5417542f18402 0x20c349817f0352 0xae415983230a4e 0x10c2041c943064e)) (q (w 0x1fda008c00f0022 0x15544a541bd837a 0x1f0214ac4730a6a 0x91c09b435789c2) (w 0x4de0b58f83053a 0x3da1bcc3030889 0x164a015c1e30056 0x10144014383858e))) (q (q (w 0xe4e40088050ffe 0x1cfa082c6050209 0x326409443a387b6 0x201c21181588253) (w 0x20044c08803101e 0x80438281b882b3 0x67a0dcc3af122e 0xc1c1ae419f860e)) (q (w 0x89e123822687bf 0x203a009c6c50025 0x8240a243df87be 0x101659c8514828b) (w 0x101e0fd889103f1 0xe9a0a3c2cd028d 0x32b20a2c135028a 0x4a208c4ef029a)))) (q (q (q (w 0xa641818301043a 0x136c6f980f08533 0x8ec33b40f189b2 0xa9c528423b89ba) (w 0x3c40898504854f 0x32b40fa40f186c2 0xac404741138286 0x13e427b8af702c2)) (q (w 0x33ba047c0eb144a 0x1b0c1aa40eb84ae 0xaf4334829884af 0x221c4148253021e) (w 0x1c448682010e0a 0x6b42ca85748533 0x15d47b48552835b 0x1dc43c8862505ce))) (q (q (w 0x265c18083030d36 0x61408b42e780e2 0x166c11a82e7031a 0x76c12643558a1e) (w 0xb2c1908d950686 0x10520edc541058a 0x534036424d8b16 0x19cc126850280db)) (q (w 0x3c9c1488613092a 0x1c2438588a9130e 0xcaa126c5410656 0x19da148c58b0662) (w 0x2c52165c6790f26 0x18c0a68d8b14fe 0x1374150433189de 0x22e04587f686c3))))) (q (q (q (q (w 0x49e24c8497024d 0x40a194c3b90651 0xd0a081c2c50c42 0x12541f98681064e) (w 0x50c27783590a12 0x87412042c58a82 0x12a45f642418572 0xa561f68294864f)) (q (w 0xbb2090c4a90241 0x91c30981010bbe 0xbb6664822b0992 0x88c13983ed0e9d) (w 0x9cc1f6874c8687 0x6e444a43598446 0xfb62b0888c8773 0x1ba420ac41b16c1))) (q (q (w 0x27ac2fd441d95b2 0x141c17a8a4e8853 0xb7407642f582a2 0x2f22076c4910916) (w 0x293c68c4445829e 0x3cc4056445b9426 0xd1428e448985ea 0x106224fc1610a7e)) (q (w 0xb4a252c50914fe 0xd4c4e044a9881e 0x151412a824b0952 0x5ac1ba829d0bc6) (w 0x243441f8821107a 0x185a254c0710eae 0x12c601284ef0b2e 0x12541df8bdf00b5)))) (q (q (q (w 0x13862838509094a 0x20142f2850f063d 0x7660ec89de863f 0x20142f2850f02d6) (w 0xebc4ff80710eae 0x7646dd44eb8362 0x119418f84ea83b3 0x27fc038899704a6)) (q (w 0x12e43fb431f875e 0x39c09b833a8973 0x3e0c0cc81af080a 0x1bcc2b5816b069a) (w 0x6660388757026a 0xaae09286a30555 0x1ffc40680c11009 0x17b4275c025080b))) (q (q (w 0x10dc7a5853289db 0x106c7528552886f 0x13d603889970bfe 0x369218fc31f1b49) (w 0x12541b644f98362 0x2d3c2b8436d9242 0x8043ba80c100fe 0x15041b687ff004a)) (q (w 0xdb64068809100a 0x17043ff85c30971 0x20142a0836d1c3a 0x10ba1b6c80d1012) (w 0x26041298ebf01b6 0x265c3ab81350de6 0x9bc06b442f80e2 0x10bc09683d905ba)))))) (q (q (q (q (q (w 0x12546e486131002 0x1e54160868101a2 0x15041b685190402 0x1fec4048805101a) (w 0x6c283412d804a 0x126c071426f89ba 0xa9e11d82a685bb 0x246c13784e11001)) (q (w 0x47a137c4dd01f6 0x12ba1b6c3a1007e 0x16941d0cea31a5a 0x9bc0a7836d07b3) (w 0x78c39d80fb09ba 0x246c1ec426f900a 0x1521b6c0fb100a 0x146a02ac4a7051a))) (q (q (w 0x5dc1cb405780ae 0xf6202bc80100ae 0x53c4e3805700aa 0xebc137880306da) (w 0x5de3fd880501f6 0x10dc4c082530851 0x1fec01284dd013e 0x1544e38056813f)) (q (w 0x200c3fd83af0052 0x1c44cb8805013e 0x175202ac1770a32 0x124424583970192) (w 0x28644008345094e 0x1543ff83f70ace 0x3ec3e0809f1006 0x14644048805100e)))) (q (q (q (w 0x1c44cb81e30e56 0x15e096805582ee 0x1e5440682c10459 0x137c25e409f8402) (w 0x122a064c2a10976 0x32428684fd0416 0x13ac06f82a10446 0x2034012809f0b82)) (q (w 0x201440785af117a 0x18c1d040c99012 0x170c23a87f70fba 0x17043ff80c1025b) (w 0x20340648803013e 0x943fd8805101e 0x1e0c665409f80ae 0x3263fd88051302))) (q (q (w 0xca0bbc071132e 0x5546e4821b0582 0x134426b8f530f82 0x4c43ee84d50616) (w 0x15041218d9507e6 0x203c406880708de 0x1ad43fd8809100a 0x8043d2877503c6)) (q (w 0x940bb80df1002 0xc5c30840338a32 0x200c17787dd029e 0x2014407880d100e) (w 0x78c3a387fb1012 0x8043d281350d4a 0x1fc06040338066 0x61c70f83f70f82))))) (q (q (q (q (w 0x203440387ff0a82 0x4c60128809100a 0xce02b809f0066 0x27e402848907b1) (w 0xf143ee836f07b1 0x27c401880f100a 0x20040cc87f682ef 0x200c0bb812d0b86)) (q (w 0x1fec2e087ff013e 0x1a9440788f10e8e 0x201410087a5026a 0x17041ec409f9012) (w 0x27e402809f02a2 0x20dc3e38cf30c3d 0x57c11880aa825b 0x362c279854f079e))) (q (q (w 0x2546be8b570aca 0x116a055c36f015a 0x135440184d114fe 0xa601487dd05de) (w 0x20243e083f707cd 0x13440a041778ffe 0x5dc1b780ad0912 0x203c23788070052)) (q (w 0x1cfc48285fe8053 0x265c4c08253096e 0x201c1d789ff00e2 0xfc75c811e8417) (w 0x1f4400841b078e 0x184c10580df05da 0x135440185e909a2 0x53c3ee82ef061e)))) (q (q (q (w 0x203c403846f0052 0x943fd8809100a 0x78c3a3873b0a32 0x1e943ba81350d4a) (w 0xcc014c09f0402 0x34c276403380ae 0x201c18f87fa80af 0x11fc113893880fb)) (q (w 0x200c05789c70b7a 0x304160807d01be 0x16ec3ff8057029e 0x78c09a87470de6) (w 0x943fd8805101a 0x15e01985b70a32 0x30203ec5b70065 0x111204fc02501be))) (q (q (w 0xbbc3ee80c1007a 0x16ec3ff809f1006 0x1a943d289970192 0x4d410080710e8e) (w 0x203c406880703c6 0x146401287fb100a 0x15e02b803300fa 0x3c740e68d7d00dd)) (q (w 0x13e4175407d851e 0x4d4352880704a6 0x203c3fd87dd061e 0xcec09b87f6813f) (w 0x20040aa85bd1d6e 0x16ec3ff809f01be 0x1d5c3ee82ef1006 0x1d1c37986a50f4a)))))))) (q (q (q (q (q (q (w 0x4d41008071029e 0x203c403807d03c6 0x17b401287fb100a 0x15c04fc5b70a32) (w 0x15e2df80338066 0x20040aa826301ed 0x1254160849301e2 0x1cec1538a13101e)) (q (w 0xfe2069c02503c6 0x37e3fb8ea31a5a 0x8ec26e85c70a7a 0x3de00b8e0881e3) (w 0x38c23d818b0b3d 0x20040aa8495073a 0x3dc3e0807f05ea 0x34c3ff80f1101e))) (q (q (w 0x201c40688090ff6 0x4d44a181e30e76 0x34ac70440d3804a 0x118403f83f301fa) (w 0x200c0f1872b100e 0x94c1ce40e38ffe 0x2f208fc80d01e3 0x171c0a087f709a2)) (q (w 0x38c400811f0962 0x17143ff83af13fe 0x78c3a380d31006 0x203a05ec7fb100e) (w 0x17143ff80bd05d2 0x20243fd80d31006 0x2f61d789ff100e 0x1714069c5c701bd)))) (q (q (q (w 0x2f40a881351286 0x1fda05ec03300ae 0x7ac0e740e38392 0x53e0e387f6823f) (w 0x1fda04cc1eb0131 0x7ac2e54087810e 0x71e10187f68317 0xffa0e4c1ff0fed)) (q (w 0x32243fb41cd83d6 0x7fe6b187f6839f 0x1fda101c1eb15cd 0x7ac278420b9292) (w 0x89e1ad87f68437 0x1fda118c1eb1555 0x7ac819426385fe 0xa8623587f684df))) (q (q (w 0xd1a00fc01f0fed 0xe043fb42a783d6 0xb5616a87f685d3 0xeea05fc1eb017d) (w 0x9743fb42ed83d6 0xbbe21987f684bb 0xc9a112c2250fed 0x23c3fb42f583d6)) (q (w 0x96e12d87f6811f 0x200206fc1eb01bd 0x4ac23241eb80e6 0x1714019412b8b3a) (w 0xcc2dc80bc85ff 0x15c2a380de8067 0x3ec02a8e0905fe 0x3dc3e040558066))))) (q (q (q (q (w 0x82c79c40bd8912 0xdbc3e0801704b6 0x200c05783cd0fba 0x11bc4048807017a) (w 0x3dc70e4017901e 0x1ffc404880f002e 0x15c17f87fb100e 0x5e01980550052)) (q (w 0xcc00b85b9013d 0x20a00bc0250ff2 0x1cd43ee4029835e 0x1a040cb8305092a) (w 0xce3fe88090b36 0xa4c10788050b6e 0x5c3fe87fb07be 0x5c40bd40558526))) (q (q (w 0x1f7413a83310f82 0x150412683051522 0x67202bc4dd1012 0x3440818c7d0652) (w 0x1c143ca821d0b56 0x125c24c8987129a 0x16bc46b820104ca 0xc1c40285410d02)) (q (w 0x60c09a409f8ffa 0x169402a807302d6 0x5c1498805041e 0x2f6142829680ab) (w 0x203206fc7631001 0x2f3c6ee405580aa 0xf207bc65f0cb6 0x338207dc47306b2)))) (q (q (q (w 0x5ac14e81af01ce 0x1aac021839e82e3 0x14420bdc83d095e 0x5ec129830302e2) (w 0x19bc120879b0502 0x250c1008705042a 0x1c44cb81350de6 0x213c0cc884882e3)) (q (w 0x1b420c1c017106a 0x340ea81bb0166 0x33ec14b829b0086 0x10e0b584af0d56) (w 0x33ec18081630a21 0x10c41e82530606 0xa0a059c21503ba 0x5c3fe41998562))) (q (q (w 0x85402181dc833b 0x218c0148cfa8087 0x2cf407c402980b2 0x1661b98a4303ea) (w 0x6ee00b82f11069 0x200425385c101ed 0x15ac3cd81710562 0x1c44cb86630c82)) (q (w 0x94c3fe880900aa 0x5c62d280170376 0x19bc12082b302f5 0x20d442080f5042a) (w 0x250c1008705002e 0x129c07b417b826a 0x33ec14e82b101be 0x1bcc149884f02d6)))))) (q (q (q (q (q (w 0x94c0388997026a 0x362c158813881bf 0x246c62f8043025a 0x5c41e88351082) (w 0x250c10087050ad6 0x1542d281350de6 0x1a3a07bc1710286 0x12bc0d7829d001a)) (q (w 0x6a4288869302d6 0xae4159804705d6 0x7ac10a80b30646 0x37c014800d84a6) (w 0x50c0f580f71236 0x15ac149801702e2 0x80438286630c82 0x4d435286f31286))) (q (q (w 0x1542d28071132e 0xdac3cd862e8053 0x14fc1bf8c5f0286 0x64c29a82b109de) (w 0x1434521848108e6 0xa413983d11a4e 0x5c2d280710eae 0x203a014c0550526)) (q (w 0xa42b5819d0372 0x28c40440b38ff6 0x5ec014819d0147 0xdba059c56b0166) (w 0xdbc0fa40df829a 0x4b60a180f901ef 0x9840a18f410225 0x1fec00b880f060e)))) (q (q (q (w 0x13646c5889e8273 0x290c79f850709be 0x1cc0a180170802 0x5c6178819c829b) (w 0x6bc07380470d1d 0x75a023c17f053a 0x9943ff808301ca 0x3410a8139060e)) (q (w 0x20240a687fb0ffa 0xa4320856b002e 0x1bcc4a182010e0a 0x78c39d81350d4a) (w 0x1542d28071132e 0x20e05981eb00e6 0x1ff4059c45d101d 0xa400b87fb0273))) (q (q (w 0x53600b802c8053 0x3e20bdc0550052 0x60c2d2417f86de 0x5ec01481eb0106) (w 0x3e41b781488107 0xa40418143002e 0xa62df85b700aa 0xc0c18081850025)) (q (w 0x1bcc2cd823519f6 0x1c0a009c253026a 0x1c3437986a507c6 0x5a414e4055860e) (w 0x1bcc05e408381ce 0xf8205ec1350756 0x222a0bdc1f9093e 0xaec00941838532))))) (q (q (q (q (w 0x201a0c9c50f030b 0x9140c981a98052 0x13742148029002e 0x1fec1298071132e) (w 0x6be059819c8327 0xd7a0c9c7fb0326 0x2b7a0dcc80f060e 0x3794309880101e6)) (q (w 0x104418440f38bf6 0xa4c00b819b1006 0x82e07988028377 0x6140d4850f0376) (w 0x265c09a86a5033a 0x1fec129819300e2 0x3cc30a88568353 0x213442882450bde))) (q (q (w 0x1c44cb884f10b2 0x17ec105878281e7 0x1c44cb81850a1e 0x64c12980f30772) (w 0xa40d480170526 0x129c3a640f38ff6 0x18641a4891c830b 0x61442b8af302ce)) (q (w 0x16442c7841b089a 0x13340ef85ff0c26 0x212442882450bde 0x1d5c149884f10a6) (w 0x6a6038899704a6 0x5c406820f0065 0x94c03440338526 0x60a034c071132e)))) (q (q (q (w 0x1a2019c2930066 0x106c3098033030a 0x201c1b285ff0bf6 0x6a4038899704a6) (w 0xa40c987fb01e6 0xc344284033802e 0x21644298849109a 0x6143c14183909e)) (q (w 0x17fc2fd841b0c26 0x1c44cb836500d2 0x3cc0c183b904a6 0x5c1d789ff0326) (w 0xce3fd80290066 0x7ac3fd82530041 0x1c44cb81430476 0x322010c0330052))) (q (w 0x1a60148017005a 0x10940c4816f137d 0x17fc30d84310a52 0x17bc72b81ad036a) (w 0x21644248851048a 0x27fc3ab8293109e 0x1c44cb8253075e 0x1e7))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139531660124676161),(5,963884132261617799),(6,152225242857700545257931879526049548336988993870468548825360752673),(8,517972787932028935),(9,284757039042380109021027090464),(11,1581242),(12,7708108006276379231926934898696224),(13,139103993274583),(14,136903090692231),(15,102814068359201),(16,76473413563710852479508526),(17,102816619053134),(18,1581239),(19,113648325319807451179917368),(20,15772106807),(21,36574212297355938035589142),(22,136903090765857),(23,106115020251312),(24,139104395567159),(25,72544035516884413176987680),(26,62870636635062723996123271),(27,1117024664418967617),(28,139102583791803),(29,1695790),(30,995415378846400626),(31,14698537099),(33,435612943369210359391100203294945976967215),(35,3501638996484411368382235422130799376385564710),(37,36574175475925385258328096),(38,139100771770541),(39,14161666199),(40,9187559539076192968818),(41,1049460223642288242),(42,1072093857196046178592678666287),(43,2821381867603391419226647625343789050899136544),(44,139104932593697),(45,12618608887587232473170),(47,139103052914721),(48,990912328974418034),(49,14429692049),(50,139102919475354),(51,1139547609016713330),(52,916151799884251746354917204001),(53,968388832742522994),(54,1139542662824829073),(55,1810632),(56,420),(57,1761313),(59,1121499123834781831),(61,972895731106365619),(62,138555177181344),(63,118210453307537),(64,11142189240628413808657),(65,11437373169107428827143),(66,517963990765641781),(67,79724190720046),(68,8338910223695779127410),(69,79724190687278),(70,8338914727844826472562),(71,32703664017738734952550731854524219007199855042606),(72,76171477238713925323776114),(73,1121502422168338478),(74,1121502421430042769),(75,9150666030035836985376),(76,927820147581829167),(78,9335174029558597247157),(79,5030607092156737112583682847629368),(80,1017931725836279922),(81,9298239912798270644256),(82,1058467423098429554),(83,435806883542358030672054009992),(84,6369444173129997105282663248683041),(85,5111783786803820727254096341508210),(86,1121517266447630481),(87,128657490829387),(89,1134942844185141280),(91,15533194368767754649647),(92,28110587807869520008265734),(94,68308773433751125872795686),(95,626470506292979724547169083439),(96,963870383936430159),(100,916151800548456154392421097527),(102,981901281160552563),(103,9298276038360434098290),(104,13873068562588793446456),(105,91282754872029203498746000),(106,34155954825249060334985233),(107,134155586650226),(108,1139547061005746291),(111,16711393425),(112,139103925969053),(113,129205167022126),(117,2332732137901609417499431710023690),(118,7969961822626277015666),(120,544998782669381687),(121,343043510440666789403826158752757342232631),(122,72542633564303475236790304),(123,1121501871070224417),(124,12886179873),(125,9335174024062515658866),(126,12322906976431257542670),(127,8486475169637500330190),(129,7708246677015855167253122675867701),(130,846820508149536170096974290966),(131,1053963273782313099),(132,134704738541683),(133,102816619257970),(134,69520835506133846121111594),(135,544971292731113504),(136,8154442781860782784658),(137,120960172163105),(138,1135012671697158205),(139,517972787999858726),(143,1053936882281431087),(144,9298280541962410467443),(145,139104395944096),(146,11437526317885521584175),(147,63145794036039231885188840001720819769),(148,117270416733608749864181792),(149,3947868971642803986461),(150,16711680033),(151,76472601843925067599593628),(152,76171477301774766810185921),(153,1053957225595887754),(154,432),(155,7261870192064704909931283600498710),(156,1135012663173505056),(158,139104932995186),(159,311),(160,104580717454789898616406075),(162,2535583470432674313464720629514272),(163,1441218405574598685),(164,9664208929),(166,136903090716705),(167,102815813951534),(170,14362787863),(171,222104838832168),(172,76170960693850508305948751),(173,9335174029561080242357),(179,13208413748962376736809),(182,1134970885355954268),(184,1080966168841674784),(185,1859630),(186,100616656707630),(187,911196412064144601143250493547),(189,55501394683683599139538171311887343630),(190,131954281414705),(191,1121501871070126113),(192,842266599142613106),(193,60152678570769512973758263831053623360),(195,1135039054674198608),(197,1080992568866095151),(199,136903963369553),(202,1117024661868503072),(203,1080969473349320736),(204,76473745402402611789488183),(205,9150666030035837780000),(206,1523776),(207,309521281802300121991927521312),(208,11807051219845809373232),(209,9187564042675820306546),(210,891425033308082321392344514600),(215,1135009364638621728),(218,13355924648407215857675),(219,17531343052985563827470346),(220,792357796324581023251685662752),(222,102815948431406),(223,8486488680436113793171),(224,136902151069856),(226,886401642377635721902182555727),(227,11476983854),(228,11879669806),(230,69520134538887692943245359),(231,102814673100846),(235,103371644061227081167429654),(236,4036922185888840249218562394648995687376961574),(237,7464233779847732975262144062267449),(238,11806425149670160793647),(241,428),(242,34760565381073707878440974),(243,1139531115805499549),(244,1612345298024603689),(245,704545),(250,12886081569),(251,7261870225915882372859095769604143),(254,35737282355232),(255,968374537145081902),(256,413),(257,8486331036855090610223),(258,9150666053128802877545),(263,136352328237113),(264,96723363845181756777439280),(267,9187406396345614196751),(269,69520134534365949092315183),(271,792354169325373897480312578080),(272,1035927976699158551),(273,120410953375858),(274,6383339152709354840110),(275,7932924208294592069678),(276,102816485367922),(277,134155586912370),(278,113648325319812956455591992),(279,1974350),(280,1053945129088679983),(281,134154512908402),(282,35737886392352),(284,842271545871089778),(287,15705333875),(288,11806425149669825126432),(289,13577366650333239771216),(290,8634112159971199967296),(292,17833685210871661313736710),(295,9335169528161147633857),(296,34759015656392788417978390),(299,212949263467218823329530314758),(301,1121502421430042670),(302,842267148361449518),(305,6899915547366313254958),(307,819754100241612915),(308,102816619585650),(309,100617327632498),(310,1139547609419292786),(311,1053939631060500527),(312,981901281160478835),(313,139104933027954),(317,1017928977057489010),(318,139102516387954),(323,130870499888155476302905373),(324,1693419988130136120),(326,118761685901513),(327,136905372205213),(328,71633467020638500919115808),(330,9335174024612539981938),(332,4868347812305061599175295669592096),(336,986391134677852206),(337,856730678146176996341057290266),(338,37782879758955350617096239),(339,69520134538887691735285807),(340,1139531665829879979),(341,4464575984432784531503),(351,1693419988130267192),(353,1441187618846318624),(354,911200339264953144450086346785),(355,120410819158130),(356,963886882650996851),(357,7627097211314617322301903973392445),(359,106114751733806),(360,102816619323506),(361,307043890308155370335036063782),(362,1139513521672708142),(363,16643530809),(365,120410684416114),(366,66528171712567),(368,134704335839346),(369,70730646814484620961644594),(371,492749472769627473792103522737424108576808),(372,71031291678273249297186862),(374,91280983579209279060885518),(375,842257801707143214),(376,1080899648388194336),(378,75264192600716640523984943),(393,35737819283488),(397,1139547610426310770),(405,1441187618913452064),(406,8892366592403075424370),(407,7464223873909382567510261274902572),(408,1139547059394945169),(413,47834259308566),(417,76473745654661923806494834),(421,1892430),(423,120409073909917),(426,492749472769627473792103545255422111186976),(427,13577452218726226714689),(430,1116992767508578336),(432,1139539913039601778),(433,941321049181347888),(435,8634112156672665083962),(436,91277847448039477437923375),(439,136899936362641),(441,139102718001185),(442,7261682063565781206096727329161263),(443,9298280537014675341427),(444,411078048215947592297046454630857218318378),(446,1135044009322422387),(449,1121520566727778418),(450,1053962173397303378),(451,1017928977057505394),(453,995413728974577778),(455,9298276030116244635762),(456,30790016974870),(457,8486484176286730051672),(460,11142887295272188502030),(461,842273746773524594),(464,8855364976075572961327),(465,896306371543924375888534757391),(466,16980287602),(467,562985691509030944),(468,8043753311868605218931),(469,66528238829624),(470,8523418181985845297266),(471,416),(472,424),(473,1630361895557636173),(474,32438948806682),(475,124259646742642),(476,5111746610819134821233990375424032),(478,198465338834984),(480,124259109585010),(482,940939013525403965817992208413),(485,1139544862251368620),(488,9335174026812032729202),(489,1540279456911474758),(491,109417084915129649931706447),(494,1504246261309063238),(498,7707625170669437038695704552898632),(499,111228296568403003400085584),(500,1017933926738837618),(501,76171477238698530349047922),(502,76170812597398444479758378),(503,981902930294153331),(506,9003029041347177382002),(509,1121515066753458290),(510,463901001343385614),(513,1121517267924451473),(514,1117019165788061878),(515,747788327911460495553596801038),(516,9335174017465445892210),(517,1121516718302773363),(518,563012083009683516),(519,4612203994514123972650),(520,139102113734801),(522,1666466566462398562),(526,61481845719324408449308839558192717922),(527,1017933926738862194),(528,6863013045421294633075),(531,1121520564580032626),(534,9298280537015010918515),(536,517972787932479526),(538,63779392733266),(539,76473745587089785239273586),(540,986407080079450226),(541,1099002568590942322),(542,569518312498392242719450267763),(543,1139547061341233267),(544,842274297670066290),(545,1099002566443196530),(547,102816619511922),(548,1053962723153895571),(549,842274297670320242),(551,76473708756678420748140659),(553,1139547610493157490),(554,1035941169899167766),(556,1121511768487010418),(559,1062978718233084019),(561,517973337956999210),(562,481918149437308975),(563,1121528812863414441),(566,35738154827808),(567,131957099831405),(569,139104932823154),(572,1540279456911376406),(573,1540279456911474710),(574,1540278906820018198),(575,1558295504352788506),(576,1139547609419415666),(577,1139534962821079154),(579,9335174026812368273522),(580,1121516716691816593),(583,562985690770702365),(585,563016481593032760),(590,623997044287575753677247668339),(592,111234457600773039487164461),(593,26391433527334),(594,8855428060561995464848),(596,38884584291486334148847883814657450006),(599,463901001410535438),(600,1139547058119876722),(602,842273197957398643),(603,517946946456313882),(608,995407130629849244),(609,1139543209829310579),(611,66527433523256),(625,139104395944141),(627,292764765259038737),(634,66194370739048437453832234),(635,7785363769252576936051),(637,124255217016946),(639,13577312604387119996975),(640,8523364138790316728434),(642,990912328974811250),(651,1058448729051603058),(653,517964540790104090),(657,931005871798913197877985361976),(662,76473745587107379573063794),(665,1139547610090717298),(668,1103481976277581939),(676,11806208973589243494429),(678,463919145969901590),(681,58830449360938),(683,102816619380850),(685,486447589735653418),(686,132503701987442),(689,104580717454789895864901658),(692,72544293987523164351414387),(694,563012083009781840),(696,13577884581332616077360),(699,13577938677313427013680),(701,8634112159971267207218),(705,130305953980587),(707,544999334170386520),(708,842273197487636595),(716,409863304178384925),(717,35738154893344),(719,66528238829623),(722,1925166),(726,4612194984014454849553),(730,102816485163122),(743,986407080079573106),(744,950359589014364275),(746,72543592907666668718784627),(748,4612167953620597448730),(749,13872514559911175979064),(750,35738154885152),(754,109416420787241579843117103),(756,563013732679901244),(757,108203325485551235583762470),(758,139104932995265),(761,7261682063566002567025611843829807),(763,990463861641951598581708652594),(766,4243233054552609906714),(768,343),(769,563012083009585200),(771,4612194960923368480800),(773,14496800913),(774,562985691509096480),(785,747805852612901954708832616486),(789,9187564045973415370897),(796,487304290122605574295806762269036482232358),(820,4464621008333423632416),(823,508942496047685664),(829,9335169523761758757043),(832,544997684231733304),(835,11806479192865622130720),(839,213856219643910),(841,213308745809960),(842,34456636623030742931537938),(843,222652312666118),(845,224853617901608),(850,3547451),(852,216057524879400),(853,11142297321521979711530),(862,220455571390504),(863,9150652531333597339848),(868,164380478373928),(878,132504104665268),(879,3186995),(883,136355885244595),(889,3547447),(894,139104932995253),(897,11806479192865622130736),(902,3547457),(903,139104932995244),(906,1824024375511933004),(908,224306009833544),(910,1842034374364004401),(911,139104395559032),(913,9150638968851158327395),(916,3481935),(917,3514703),(919,12322933991431280402446),(925,3514711),(927,13356005721448725102666),(931,3514715),(938,9150639008432972570679),(939,3449191),(960,9150512907648506642489),(961,138555109056627),(973,508942495779250208),(981,106114953076896),(984,136902151151792),(996,34456525915544702910005271),(1034,1139540460647653546),(1036,139104932815061),(1048,1121499123901980838),(1061,1121499123834757255),(1082,842273747645841542),(1103,105563586428961),(1105,121510397894811),(1108,3449209),(1118,3481959),(1120,10470162465),(1123,9187514494833112236232),(1125,309519165923712737481087778833),(1129,11806425149669892284448),(1131,3408064),(1133,11142315338119512449038),(1137,11437526296992653131814),(1143,11142342363015744405542),(1158,3449143),(1161,111225787599529898595065903),(1174,3481903),(1179,16980222125),(1181,3449175),(1184,11806425149670160719904),(1185,3547439),(1187,13872514559911175839800),(1189,139103053766856),(1190,3416445),(1192,869297544769192109),(1194,105565331071033),(1198,3416411),(1202,9335137989218182783180),(1214,8486340029205837258813),(1216,128650578813027),(1219,3481969),(1227,3449203),(1229,8634062630277010899082),(1233,8486484158686758821927),(1241,102816753819802),(1247,1918659564040838266886),(1248,32340684347767820887670790),(1250,3416435),(1256,13651153631026661179442),(1263,13208332681418425950255),(1266,96718529974000387191210001),(1269,16980344949),(1276,3481963),(1279,3416427),(1292,12322906976431257542726),(1293,14020088508102268911676),(1298,8486470663288824971398),(1299,118211393167510),(1307,120410617782426),(1308,1914056233065988110),(1310,14564384972),(1313,16711885004),(1319,14832853192),(1336,16174973137),(1343,14765596832),(1347,136902151110825),(1358,120960037953681),(1362,136903627784342),(1363,8634067138824709456076),(1364,11806479192865420607517),(1366,1080982672120594589),(1376,824257699399393415),(1377,869291496448458889),(1384,118761685926023),(1390,1121523865061089449),(1391,9187577558973267239112),(1392,136903963369680),(1397,15906570445),(1409,1080992019110232231),(1419,139104597409992),(1423,11806425149669825175584),(1441,299615645461891771489036132384),(1461,972895731106144394),(1474,37480832969660159670714408),(1475,132503232192657),(1478,1139531116342124698),(1492,120409074057373),(1502,96718677800186443045756969),(1527,139103993299117),(1545,130306826453197),(1551,4206335084795594637352),(1556,9335174029561080512725),(1561,1121530462131069129),(1562,13651153627726985224245),(1576,96718677547955175890878481),(1583,139104932724896),(1594,12953518129),(1611,11806479223652350337056),(1615,1819489987075645487),(1617,120409073991837),(1628,12550750355),(1636,124258908258418),(1661,11437499272096421175334),(1683,139104597401805),(1684,1035942827086372998),(1685,79170139185167),(1686,113259361722383),(1690,13577312602188029632529),(1701,1139544861848199306),(1718,1974499),(1731,972895731106365586),(1733,14228791441),(1734,130304208887976),(1736,9187577558973266985127),(1745,85768014356507),(1746,1974318),(1747,12214345785),(1749,139104932954293),(1751,132505916866772),(1757,13355929156955920621615),(1759,16979435613),(1764,16643727447),(1774,8597218685024632193230),(1777,869293695404605585),(1780,132505177284623),(1781,1121514518809747640),(1785,121510733488343),(1792,13208386729564038815782),(1796,1892398),(1806,12953329680),(1807,869283246352506959),(1828,16980476123),(1840,842273747646120104),(1859,1058466323049701515),(1863,1121515614361501830),(1866,12766200854575686836250),(1872,109412029908202684592807978),(1873,131951059410991),(1883,126457662332999),(1885,1892458),(1904,792357796103220073476047437872),(1914,6863017558368784269427),(1915,37783396502000237560561704),(1939,13872496542763753201720),(1941,891425031574052344718489354278),(1947,136902151151776),(1954,136903157612701),(1959,132505916383377),(1969,9335174029561348587688),(1970,1139547611030438069),(1974,33798608172834084745915700856586253414964740284426),(1976,7261399777570449922909246547361830),(2003,119857237680263),(2015,139104060399773),(2016,1824007880823758854),(2017,936862535504150543),(2019,108203104088588605979025455),(2021,1139544862251368629),(2022,15975961310911032246286),(2031,106114953125934),(2041,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2542921 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe340b785430171 0x10c429484b71436 0x3adc0da83070e7e 0x143c2ff87ff101e) (w 0x27fc3ab82010f4a 0x265c12981eb075e 0x201c402880900e2 0x1a403981eb01e6)) (q (w 0x843fd8071132e 0x8600b80290066 0x270435e82550bed 0x23bc0ea80110067) (w 0x15144a082b3080e 0x210407a816b0a82 0xd9c1ba883f106a 0x1c141498017107a))) (q (q (w 0x1d5c09a89430402 0x840148071132e 0xda42e98dba80d3 0x214c42882450be6) (w 0x87a05cc293109e 0x2e4079c2010e0a 0xebc4ff802100d2 0x4d44a180710eae)) (q (w 0x33ea07ac0170052 0x11940b583690642 0x3efc4d1416f84a6 0x55c0b4858b1f82) (w 0x1e6c12088ef065e 0x221c14c897d042a 0x1194180830302de 0x2e407a81b10bfa)))) (q (q (q (w 0xa4c00b806904a6 0x250c10087750e0a 0x1c43ab81350de6 0x8401483af13fe) (w 0x2e441a40698cc6 0x1d5c09a8943002e 0xa41d789ff00e2 0x9fc21a40b98042)) (q (w 0x23bc23b89c10bfe 0x277c2a280e701ca 0x20fc42084a902d6 0xa4c41e836706ea) (w 0x265c3ab81351286 0x2e4010802900e2 0x3415e804281cf 0x804382888f110a))) (q (q (w 0x4d435286f31286 0x840148071132e 0x7ac07386630172 0x884128400d80d2) (w 0x39c00681b102de 0x250c149806903d6 0x2e401081350de6 0x1e41f88836801b)) (q (w 0xd141c483db07e6 0x277c39f8913080e 0x20fc420884702d6 0x8043ba883d06ce) (w 0x1c43ab81351286 0x8401483af13fe 0x3ca021c00d0172 0x1a605c80210052))))) (q (q (q (q (w 0x94c0d8816f07d9 0x5ac02381ea81cf 0x22140348055060e 0x10c12980e7112a) (w 0x1a9401080b9001a 0xa409a89430de6 0x25a010ce09001b 0x5c40104043802e)) (q (w 0x163418a832e808f 0x20641648b8c80d3 0x1d7c250831c812f 0x2167e080850e02) (w 0x2e3404b80c30275 0x215c042884d09ca 0x3c43f181010cc6 0x17f4232812b0106))) (q (q (w 0x20d4429885104a6 0x1dd4006851f002e 0x8409a86f30402 0x7ac03981430052) (w 0x58c4df400d808e 0x23bc180830301ca 0x17f4232804104a2 0x250c40383990362)) (q (w 0x4d437982530106 0x202410a81eb0052 0x11c010800d0ff6 0x5c15d8ee0801b) (w 0x3401482010e0a 0x203a020c7fb033a 0x6740068041054a 0x1fec05480210ff6)))) (q (q (q (w 0x1bcc3528047033a 0x10da006c021026a 0x3401482931eca 0xcba020c1730043) (w 0x80415983150eea 0x19a410a879b0cde 0xcc418287dc808f 0x1fec00b819b06ba)) (q (w 0xa4c00683a5033a 0x8470485188107 0x203a041c0290106 0x67c40340858c1a) (w 0x2ca04bc80f1012 0x20e3fd819d0106 0x10e04182930085 0x129c22981991001))) (q (q (w 0x146418d8531092a 0x10c014800d0042 0x10e3fd80170272 0x129430983c9162d) (w 0xeac0898a7f0a12 0x203424a84ef0662 0x50c1b980f9041e 0xa4c00683a50086)) (q (w 0x131a020c0170082 0xecc38a87190a96 0x1c740ab84511dee 0x286c28f82190bd2) (w 0x6845de83070206 0x2024403880f013e 0xa4c107880d0ffa 0x235c4a689ff0ff6)))))) (q (q (q (q (q (w 0x8043ca8705002e 0x20e014804303d6 0x20c04fc14301ed 0x104021801701f2) (w 0xe9419880f88083 0x10c00b800d0292 0x162c58b4083833a 0xfcc18d84ff095a)) (q (w 0x841398c5f0a32 0x6740a1800d0106 0x10402182010eea 0xed2010c8090052) (w 0x92434783910162 0x1d442898553008a 0x3c0b1869b0d26 0x3fcc1b488db11de))) (q (q (w 0x1c0c77083010606 0x3400b821503ba 0x250c10087050ff6 0x1040148021026a) (w 0x20240ce82bb033a 0x138c4b28aa6801b 0x3694006400f89ba 0x1f742778f4e8043)) (q (w 0x27942a480418f82 0x166404080408087 0x48c2dd88030ffe 0x1c144a180430286) (w 0x201c0d88201026a 0xa4c3fd820f101a 0x67400680170052 0xef42a840418042)))) (q (q (q (w 0x6ac10486aa8087 0x20e1a184088103 0x9140d8816b03b1 0x27fc3ab8851109e) (w 0x1c3a054c071075e 0x106020800d0062 0x4a018c0310e3d 0x804382868706aa)) (q (w 0x36ea009c3af13fe 0x91405484650cce 0xebc4ff885105c6 0xaec02a40a984a6) (w 0x15605480e7112a 0x2a601480410191 0x2a432082bb0025 0x6741dc800d0b9a))) (q (q (w 0x10403889970ff6 0x1f405440138052 0x1040388997001a 0x1fea009c0130286) (w 0x1bcc4a1801700aa 0x4c0148041026a 0xc4410687c88027 0xcac11a82970536)) (q (w 0x4d437982010e0a 0x5ac04082bb00ab 0x20d441e88470042 0x250c0098017107e) (w 0x4e0148041026a 0x4e0098041035d 0x1bcc40681251009 0x4c01081eb026a))))) (q (q (q (q (w 0x3400b80f9051e 0x342dc80130286 0x5f41628576801b 0x20242a087fd113e) (w 0x8043ba81da8027 0x343fc40218f36 0x181c010866e8053 0x20343fd87fd100a)) (q (w 0xec2b580171012 0x3e416282108043 0x20343fe8805042a 0x1dd438280171012) (w 0x8601d80210402 0x652020c2d70f35 0x2c601d80a9802e 0x15042bb82c501f1))) (q (q (w 0x20343fe8805042a 0x2c410087751012 0x16ec00b803b0042 0x250c18083788043) (w 0x85409a866f0f36 0x7d420880f88163 0x862e280208167 0x1f7205cc51f0161)) (q (w 0x1794182858b1f7e 0x235c33789ff0ff6 0x202401d85c1002e 0x28c3fd40c3833a) (w 0x30e01d819d0186 0x5944e283951ed9 0x235c2a982810606 0x6c411a846d0946)))) (q (q (q (w 0x26044018807042a 0x6743fd8809100a 0x8432080170cc6 0x30e061803b0b82) (w 0x19a034c28100d1 0xfc004826b05b6 0x289c56f401d803a 0x146429983f5009e)) (q (w 0x742e28273074a 0x2e406180a2803b 0x202400b87fd001a 0xec2e088070362) (w 0x74051404f8ff6 0x5c3fd87fd009e 0xec2e080290042 0x740a68020803b))) (q (q (w 0xc1c0a2401d8b76 0x2b84146806e8043 0x155417a404f894e 0x5840df842080cf) (w 0x201c0e281171002 0x20342a087ff0b4a 0xec445e8809100a 0xe4a037c01d0052)) (q (w 0x1bc04788011b92 0x203401483b1117a 0x1be404801d100a 0x8b42cd84dd0595) (w 0x20243fe880d059a 0x201410087950eea 0x18c3ee408f802e 0x23c0eb80a3828e))))))) (q (q (q (q (q (q (w 0x34d43e0806f01b6 0x150438287750e76 0x1ffc404820103c6 0x201440687fb0ffa) (w 0x1ffa037c017003a 0x64407408f803a 0x104c57084d109ba 0x129c403850f083a)) (q (w 0x8043d281350e1a 0x19da00cc071132e 0x140c1be80ff082a 0x1c44cb84a7083a) (w 0x2e426e81b88173 0x1fec00c88070a1e 0x5c09a870d033a 0x2014037801d0b4a))) (q (q (w 0x169421888068033 0x124427b834502c2 0x1bc01484a7154a 0x203c1e288028173) (w 0xdda061c7fb0fba 0x18c55685d51bba 0x18e00e84a70186 0x134427781410ff5)) (q (w 0x30a413880ff15c2 0x2e407480630b4a 0x78c3d286a50e8e 0x740148201026a) (w 0x201400c806f094e 0x166c03281148033 0x13dc15782b10196 0x18e00b8421055a)))) (q (q (q (w 0x197c15885490fb9 0x18c06d854d092a 0x10c429481610a7e 0x201c287808f069a) (w 0x1c341d888bd01be 0x18e01485a5026a 0x56c15881611de9 0x6e40cb8eb70862)) (q (w 0x4d43868017100e 0x1fec031808f803a 0x169400c8801033a 0x18e402806f0052) (w 0x37c6d185a50ac5 0x78c3a388011006 0x18c037801d0032 0x1ff42d2808e80c7))) (q (q (w 0xa400b87fb00c6 0x201403780191002 0xb5c02b80848033 0x1fec3fe87ff101a) (w 0xa600c801d002e 0x25c02bc4dd08e5 0x16940ce86410ff6 0xa640280190052)) (q (w 0x146028803d0805 0x5c3fd80a30ff9 0x1a02031c1350e1a 0x1be40682d71b92) (w 0x34d43e080631002 0x20241d88541130e 0x5c40687fd0ffe 0x232c4034063803a))))) (q (q (q (q (w 0x203c0ce87fb0f82 0xf40288473031e 0xa400c85a5003a 0x23e1d2852c80a3) (w 0x67432080970ff5 0x169428c8051011e 0x202400c802900c6 0xa60548019900a)) (q (w 0x15c417685250e5d 0x1f7406f8d2d0f82 0x202410a866f060a 0x6743fd88050ffe) (w 0xec44c3892d0e52 0x6400e80170052 0x3aea014ce090033 0x1ff428f80b10362))) (q (q (w 0xa400b800d0ff6 0x7aa00cc8090032 0x5c40287fd00de 0x1462df80298032) (w 0x3e416b806d0341 0x6410087050ffa 0x1447048215002e 0x18e01480170ffa)) (q (w 0x1441d8892d01a5 0x202400e802900c6 0x50c00b817e8053 0x7d2014c0190052) (w 0x660148019002e 0x647a784ef0109 0xb5c00b87fd0ff6 0x62014c0170ffa)))) (q (q (q (w 0xb5c27340519b4a 0xa43e087fd00a2 0x16e400c4029802e 0xc1416b859a80c7) (w 0x1f7400b87fb0ffa 0x35b41fa40298052 0x13a41c983ab0c26 0xb5c6e48f4f09be)) (q (w 0x203400c81f501f2 0xa403981eb0ffa 0x642dc801d002e 0x21601e832c8053) (w 0xe2c27785590859 0x6400e8ae1118e 0x9e45c24097894e 0x15e4173838d08ca))) (q (q (w 0x17940d8835503d2 0x16dc0e888071302 0x642e686630e1e 0x1ffc3fe87fb0c82) (w 0x5c46b89ff100a 0x28e00e83b1117a 0x314446384170f81 0x28c382880f0242)) (q (w 0x1ff43fd80190402 0xa42054c01d002e 0x195c31582b10c26 0x57c18381530cbe) (w 0x203c463809700a6 0x68c19683fb00fa 0x129c23380a90106 0x1fec00c801d00a2)))))) (q (q (q (q (q (w 0x343fc80170ffa 0x6d407540538052 0x201c4c084650862 0xe9c10482c30b6e) (w 0x64051880f060e 0x20143ff87fd0ff6 0x80438288011d6e 0x5c02988d713fe)) (q (w 0x1f60288029003a 0x7b41618c1f0a5d 0x84104820d0362 0x1f409e880f074e) (w 0xec438288bd00a2 0x14c4008eb70402 0x5c3fd87fd100a 0xa400c801d001a))) (q (q (w 0xa3c07c400d80c6 0x5c014800d0286 0x1cec082400d8032 0xb94006401783c6) (w 0x7629c83ca8033 0x13945c685830cf5 0x3408c81e71752 0x222c20788a08043)) (q (w 0x8143aa85da8053 0x1e544158893112a 0x103c40740518402 0xa6014889880a7) (w 0x18e006809d0125 0x3203ec00d0b12 0x143c446408385f6 0x27612f800c812f)))) (q (q (q (w 0x32051c2290019 0x72c00640a98386 0x2e6071800c8163 0x32061c2390019) (w 0x46c00640c9823a 0x38e08c800c81a7 0x32073c2f30019 0xbf400640e985ee)) (q (w 0x3c617c800c81d7 0x32079c01904b1 0x6f400640f584d2 0x40e0a7800c81ef) (w 0x32082c9510019 0xe1c00641139366 0x45e1cd800c822b 0x3208cc1cd0019))) (q (q (w 0x32e4006411b8302 0x486213800c823b 0x32091c1cf0019 0x3984006412b9946) (w 0x4ee743800c8273 0x6da09ec4430019 0x111c00641418032 0x51e225800c828b)) (q (w 0x320a4c0190c45 0x1304006414d88b2 0x55e10d800c829f 0x320b1c3eb0019) (w 0x42c00641658a02 0x5a625a800c8217 0x320b7c8150019 0x155c00641718462))))) (q (q (q (q (w 0x606224800c82ff 0x320c2c55d0019 0x15a4006418984c6 0x8e011800c831f) (w 0x320c9c2a10019 0x20c400641959096 0x66e2c4800c8333 0x3200fc01f0019)) (q (w 0xd3c006404d809a 0x286050800c833b 0x320cfc2a70019 0xba400641a18b6a) (w 0x226044800c8347 0x32005c00b0019 0xb5400640398072 0x2fe05f800c8353))) (q (q (w 0x320d6c5170019 0x4bc00641af8882 0x6c612e800c825f 0x320dac2ef0019) (w 0x21d400641b7875a 0x1de03b800c8373 0x320ddc1e70019 0x9ec00641bd85a2)) (q (w 0x6fe00c8694801b 0xaa200cc01900a9 0x332202ac1bb09ca 0x6ee0d880c305b6) (w 0x220e1c2730795 0x236111808d0122 0x1e04048cfdf0665 0x217c4338f270562)))) (q (q (q (w 0x72e25f8472838b 0x23431f83b7020d 0x23620f843b0446 0x41e16c81750331) (w 0x222a0e6c49d0331 0x3a8440141cf8e46 0x74640387ff100a 0x7407441d7834e)) (q (w 0x30a4066401d823a 0x1dc0d840cd891a 0x15409541d981ee 0x369407b81c280ab) (w 0x7764aa822c8387 0x77e26e82a90995 0x91c27a89d1012d 0x265c028802901e2))) (q (q (w 0x77c6d2813100e2 0x69c05c899b0836 0xa6091803b0106 0x14626c82c70991) (w 0xe3c28c813b0345 0x1840328df315a2 0x6ea028c0510446 0x1b9c33b40618206)) (q (w 0x4c2032c4dd00ca 0x1946d280978076 0x169428c806101d6 0x5541c840658052) (w 0x14403287f9041e 0x146403080eb048e 0x140a032c0290b4a 0x16a099c4cb0266)))))))) (q (q (q (q (q (q (q (w 0x20040f1873b0936 0xc4cd841b101a 0xec02885a500ca 0x14c40340298052) (w 0xcca028c809100a 0xbc13340538226 0xec44fc81d0805f 0x1962d281a70076)) (q (w 0x220209dc0830052 0x162c24a855b0756 0x19e429181c515a2 0x6d4158861305c2) (w 0x93c01d803d1012 0x69c01c80f10666 0xb3c05c82010f2a 0x25c07b81a102be))) (q (q (w 0x25e05c813b0052 0x166c165803d0181 0x255440487fd0ffe 0x1e543ba8805101a) (w 0xec04b80290402 0x11bc2ad40978276 0x201c40787ff1006 0xa404b803b0277)) (q (w 0x20c6d280b9034e 0x17e42cf81ce8053 0x2bac20d84950ff2 0x19e4309818f1826) (w 0x1c44cb84dd0796 0x3dc0d38da500a2 0xec44fc81d10172 0x25e0d380b90076)))) (q (q (q (w 0x2e609881dd1019 0x25c0d1c1a90039 0x8043ca80b90b4a 0x25e6d2803b0b4a) (w 0x19e428283c3154d 0x1014111808d09ba 0x25c01d85a50a32 0xac4048820e8173)) (q (w 0x34115861301a2 0x200c057847f0836 0x25c6d288090ffe 0x1e540f187470a32) (w 0xa408080b90402 0x2ca006c03b0b4a 0x4c2014c0730072 0x2460398da50072))) (q (q (w 0x4a036c06d03e9 0x1dd4402880d003e 0x340488da50402 0x18a006c5a50076) (w 0x96c0af40138bda 0x14200fc0f71e6e 0x69c07b80131b4a 0x20c009c5a5001a)) (q (w 0x20140ac87fe80c7 0x200c4c083d68123 0x27e401d88050ffe 0x3dc04940978762) (w 0x148450c40938342 0x20241eb8e1f030e 0x201440387ff1006 0x78c1d8872b13f2))))) (q (q (q (q (w 0x18c04980828167 0x5dc4074063801a 0x3403e8489100e 0xec10087750026) (w 0x186c14340938b4a 0x50412582b50632 0x1cfc0c681d30092 0x1f744c082430c06)) (q (w 0x14440788091c3e 0x20143fc88070ffe 0x1dd44fc803b0126 0x1f409a82010762) (w 0x16940718013001a 0x25a049cda500c6 0x4c04985a500fa 0x14ca009cda5001a))) (q (q (w 0x12240bb407d8396 0x55425385ce8127 0x129c21c409781b6 0x131426883e48173) (w 0xf7420d8389071a 0x200475b854d0676 0x387c2b685430172 0x202423780090126)) (q (w 0x201440387ff101e 0x80439587750f4a 0x169404b864103c6 0x1f406484fb0076) (w 0x4c6d2806302e6 0x2cc19b407d801a 0x11fc20d85331fbe 0x1d1c3ff8803015e)))) (q (q (q (w 0x369401d810103c6 0x1f403181730242 0x4e00680130b4a 0x1254253805b1001) (w 0x4cc26e805080b7 0x20c20d81a700b6 0x78c39d803b1336 0x3694091800d0b4a)) (q (w 0x160c2058aea80c7 0x3924028407d831e 0xec2d281a700fa 0x16940d1407d801a) (w 0x1240a0407d80fa 0x123c39f82b30432 0x1f744c082411552 0x1443fe8809101e))) (q (q (w 0x1f440287f9100e 0x235c09a89ff0e1a 0x18c07180130b4a 0x10f407f40499b4a) (w 0x2bac0c7406387de 0x235c4ff81d680fb 0xec02480130b4a 0x115c56f40938106)) (q (w 0x129c1f780ff00c6 0x10b41bd83a880c7 0x18c4638ae1067e 0x24604880b3894e) (w 0x37ac0af818916d5 0x231c6d5827104ce 0x18c03e8c29018a 0x18e0d484a7019a)))))) (q (q (q (q (q (w 0x18c03ec5631001 0x235c4ae800d0076 0x40402480130b4a 0x2cc03e40638126) (w 0x24c08080630076 0x342d288d712ba 0x1266d280490026 0x64c20c82e11865)) (q (w 0x13242658133077e 0x18e2d2803b1b4a 0xb844cd80030369 0x293c078837f0cae) (w 0x169401d8d8b00c6 0xd2001c1730706 0x1840e4815f00ea 0x20c0b980f70206))) (q (q (w 0x21c04580c2806b 0x136c0a980f1006a 0xc281850b09be 0x1240b981210026) (w 0x180402d4003801a 0xc5218a370836 0x180a001c00d0076 0x201c404880f02fa)) (q (w 0xd628183f31b16 0x184c403816d1011 0x134425f822b00b7 0x16946d28013006a) (w 0x12402b81730706 0x1152001c003001a 0x12542538801012e 0x34024803b0006)))) (q (q (q (w 0x11cc08d81108007 0xec0e18533074a 0x20a01ac1730b4a 0xd409d8057834e) (w 0x1694001803b1b4a 0x11ca01ac00d0092 0x18629983a50222 0x1f743ba80df06ad)) (q (w 0x203c2c685d90402 0x1ffc40187fd1012 0x40427d8061100e 0x16940b98003006a) (w 0x4c0248da50076 0x104c4604003801a 0x6742858507149e 0x2a7446040138286))) (q (q (w 0x12b45218a4f01f2 0x4e0a1819d0026 0x103200fc01f0105 0x201c4078603064a) (w 0x27e402c88090306 0xf9c43d40358762 0x40428d82a310fa 0x1cc01a8039003e)) (q (w 0x134428583f303d6 0x78c3a381430a0e 0x16946d282010eea 0x3400180130076) (w 0x55401d8016803f 0x3400f8013092a 0x5e001807303d6 0x13441db805b07e9))))) (q (q (q (q (w 0x1cc04781430a0e 0x7e2d281730026 0x194c0968fdf0671 0x4c00f84ab07ea) (w 0x369400b81730242 0x34001814300e6 0x27422780f48007 0x3dc2d2800301e2)) (q (w 0x69c2d28050801b 0xc0bf800d002f 0x56c028400d8106 0x3dc0ec815f037a) (w 0xc08385a5034e 0x36940068083003f 0xcf41a086be801b 0x39240d885b103fe))) (q (q (w 0x3dc2d2800301a6 0x19401ac00d01ce 0x2240e382268093 0x146400180350092) (w 0x3407381030b4a 0x2200bc017006b 0xd400b816309f6 0x40c2d285190006)) (q (w 0x3a400bcda5001a 0x12604e844e806b 0x1342d2801701d2 0xac406840598006) (w 0x16e1008795028e 0x184c02d817502bd 0x16407a80d70906 0xc4048519009a)))) (q (q (q (w 0x1e0c2bd40598b4a 0x9401a824700b7 0x51402c85a50006 0x5e6d280170006) (w 0xd6074801f803e 0x4c0dc8225032d 0x3400f80250192 0x1340e6829f0562)) (q (w 0x5c07a81070272 0x13404880350006 0xd407a81390076 0xc00b81070b4a) (w 0x3a52001ce091b4a 0x203c40187dd09a6 0x4e751810c801b 0x9bc6a581090665))) (q (q (w 0x1c2468a250b82 0x99c2e880c7000a 0x5e00180f10072 0x69c009814b0f55) (w 0x54456180a6803f 0xee13380f0806b 0x1400f80990069 0x57c00982370076)) (q (w 0xc05880a90b82 0x5c0d38051034e 0x4e0a88094800b 0x1c2002c00502d1) (w 0x7842274017816e 0x1aac402401f81b2 0x24b43fc8809042a 0xd600187fd0762))))))) (q (q (q (q (q (q (w 0x1ff201dc24701d5 0x1b240a44005800a 0x1aaa030c1d500b3 0x20143fc806380ae) (w 0xec44968005042a 0x1ffa002c8090006 0xacc14b40659f86 0x1c08f40758496)) (q (w 0x3c426182670b6e 0x16dc00240078106 0x118c2c580d880fb 0xa5c0d3803a810f) (w 0x201c4aa816b010e 0x243440287f9101a 0x14003807d00e2 0xc43fc40078006))) (q (q (w 0x1e00280070c82 0xc612582b7052d 0x442ca8045137d 0xee1fe84630aa6) (w 0xec4e08351045d 0x277c2fd803104aa 0x203c4c0816b02ce 0x20143c1880d100e)) (q (w 0x265c48683b1117a 0x1fe401dc00300e2 0x116003800500fa 0xff40c681ab0085) (w 0x37a42f84043895e 0x2e1c1ed85730b16 0x10c2dd8d2d0ffe 0x277c29f8371186a)))) (q (q (q (w 0x201c40789811f8e 0x22f44fc8997100a 0xc03e83b100e2 0x11432080070b9a) (w 0x251a002c7f9000a 0x124c16940078562 0xa6c07284711382 0x22f4018816712aa)) (q (w 0xd4c038890d0762 0x1aaa018c16b0862 0x44c0d3880518ea 0xec449680050106) (w 0x18447740458006 0x85433788d30572 0x20243fe816b00c3 0x1413b8045100a))) (q (q (w 0xec449682010e0a 0x1163fc856b0006 0x5740b8828b1f95 0x1ec4103806280fb) (w 0xa7405a85fe80c7 0x12bc00889c104aa 0x18c3fe821511de 0x3f1c2f58545101a)) (q (w 0x2024403898102d6 0x22f44968277100a 0x1c44cb890d0762 0x1400180450ff2) (w 0x18e0b584a2808b 0x112045ca390761 0x8f43d8408f8b6e 0x24418987fc8123))))) (q (q (q (q (w 0x1425785bb1a5a 0x23c01d8003100a 0x8247b84091808a 0x1ec44c087fd041a) (w 0xec3208091040e 0x1142e6800504ee 0x5ac04783b1117a 0x18a01dc003100a)) (q (w 0x544e0405780ae 0x238c14d82d304aa 0x201c38f820f0862 0x14c37e87fd041a) (w 0xec3318057040e 0x9dc0ae880502d6 0x1c44868045000a 0xee3fc8003011e))) (q (q (w 0xcd2022cb1f0ff9 0x23e0a180538226 0x1fe400180571009 0x204018863880af) (w 0x201c4c087fd02d6 0x24b445e808f100a 0xc02b85b70762 0x1fe40f5800504ee)) (q (w 0xd2018c5cd0076 0x1404181a700a6 0x16018803b0286 0x81c25785c1042d) (w 0xb0401340318f62 0x20240188027901a 0x8043ca88050ff2 0x9a018c0030b6e)))) (q (q (q (w 0x18c0af8ea30026 0x202440281a70152 0x1fe40b482010f2a 0x4e00185b70062) (w 0x162013c13708f9 0x250410a8241062a 0x1ff4404816b00ea 0x4c2b58805101e)) (q (w 0xec449682010e0a 0xc2db8071121a 0xbc07440138ff2 0x7e40fd8207034e) (w 0xc40d3811c8063 0x1fa018c16b07fa 0x34b401ac09b1c3a 0xec449680310b82))) (q (q (w 0x4c01c8003100a 0xc62db88088027 0x24b4486807500c2 0x8041d880710e0a) (w 0x5ac00987fd0ad6 0x4e3fc8003100a 0x17ec01dc2551381 0xff4021861502ce)) (q (w 0xdc40388997186a 0x22f47e3816b0862 0xec14e40538762 0x10c4400815506a6) (w 0x4d47e6803502d6 0x30d4028816b121a 0x1c44cb880f1302 0x201c7e388090a8a)))))) (q (q (q (q (q (w 0x201400983b1117a 0xd8c1f8403b8006 0xe2401d807903de 0x16ec40480510e7e) (w 0x203c4c083b113f2 0x4c4038431068a 0x146001880502d6 0x173402980351a55)) (q (w 0xc0b5843106a2 0x20241d1803a80af 0x1ffc75b880100ae 0x26041d889f900a2) (w 0x4c4038431101e 0xee001880502d6 0x14c4aa80150535 0x265c61a890d0086))) (q (q (w 0x5ac218837100e2 0x1461d888bd1f8e 0xf6c2bc81ef0625 0x173402885bb0ffe) (w 0xec4407898113f2 0x20140b588070862 0xfcc03240518ffa 0x244c257838907b6)) (q (w 0x14440482150e7e 0x10c41a2803b0ffa 0x201c4c0880f02d6 0x27e41008775100a) (w 0xee00180130762 0x99c01785e702dd 0xbe05f80cb01ce 0xca028c2d30861)))) (q (q (q (w 0x7bc08782350322 0x1d5c7e389970022 0x1d402881ab00e2 0xce09a86f302d6) (w 0xa6c12a80150d2d 0x327c02182bd11c6 0x1d401981f9042a 0x6cc09a86f31286)) (q (w 0x1d5c7e3837100a2 0x560b5843100e2 0x1ff4017819b0039 0x5ac02881a7002a) (w 0x198c40288071302 0x4c00180050076 0x2c7c00140058ff2 0x252c33c40138e0a))) (q (q (w 0x3f454388031b1a 0x22c70f8067040e 0x5a40d387ab003e 0x4c3fe803900fa) (w 0x1cac100823f000a 0x2024001880703c6 0x12009c0050696 0x4e00980158b72)) (q (w 0x202410087050089 0xd401c401d8006 0x4c0018d2d003a 0x1fe400285c5002a) (w 0xcd2009c0050b7e 0x12003c151000e 0x3a8c2d640158b7e 0xd400ec8090f82))))) (q (q (q (q (w 0xc403880f0ffe 0x2b2017c013003f 0x108c0a8838509a2 0x203c3ff801d1006) (w 0x1222019c003100e 0xbc40080331c3a 0x203c3ff801d0136 0xbe00188070026)) (q (w 0x203400f80071001 0x11c3fe801d005e 0x1428f880908de 0x201c00182010f2a) (w 0x1ffc009880f002a 0x142e280050b72 0x8409540058ff2 0xb640bc8198800f))) (q (q (w 0x2c406480828027 0x6642af8b02802b 0x54a00fc2d915ba 0x141c07f842b1b16) (w 0x1c00d84dd0a06 0x53c22f4007804a 0x6e05485a317de 0x240dc80d301e1)) (q (w 0x5402a801b00ee 0x15040258800802b 0x201400a880d000e 0x943fe88090b7e) (w 0xe4a003c003000a 0x57c00f8495094e 0x1dd40ed880d02b6 0x1c100879b0cde)))) (q (q (q (w 0x15ac0018663009a 0x202400280250ffa 0xbb2003c5bf100a 0x66406f81611a5a) (w 0xac416b80250006 0x4d43cd87dd1286 0x854003880f091e 0x1401287fd1012)) (q (w 0x1dd403440078006 0x56100879b0cde 0x203a00dc04d1ec5 0x4e009801b002a) (w 0x85400388070c82 0xc40480250ffa 0x1ff402080050a3e 0xc4048005004a))) (q (q (w 0x1e00180070316 0x1d740d240158b72 0xac40f486a90332 0x11b411a83150622) (w 0x6e03887570c82 0x142010c5b7000d 0x1c3a017c1ef03e2 0x1740754033809a)) (q (w 0x79201dc99b099e 0x40401d88030966 0x10620d88070ffe 0x65455482b10405) (w 0x32407180090fba 0x943fe81810076 0xec06f800c8077 0x10d4123841b0082))))))))) (q (q (q (q (q (q (w 0x1c340f187470af6 0x6c10987c1026a 0x20144c08033101e 0x1c2e685b7002a) (w 0x1401287fd0006 0xac4333859a801b 0x5840f6819908c6 0x186c354875d1e56)) (q (w 0x82403887570c82 0x742020c01b041a 0x91c20d81ef0076 0x1042bd8435001a) (w 0x27fc019880f0036 0x260409a83af0e1a 0x1c2e685b7100e 0xc00280250ffa))) (q (q (w 0x2002006c015100a 0x1ff400784dd0002 0x84003880d004a 0x15ca000c005001a) (w 0x200c05781e51b7e 0x27fc4c088070002 0x20143ff8021075e 0x7cc7004001802a)) (q (w 0x2742bd80870c86 0x8d421f8171048e 0x1c4078001005e 0x203400280250ffa) (w 0x1c43ab8807001a 0x5440280030042 0x3cc36f81288003 0x325c02d84350176)))) (q (q (q (w 0x1c3400086630c2a 0x203401081351302 0x1ff400a8805001a 0x1401282930006) (w 0x2003c5c10003 0x6e4078400d8b8a 0x1240b8400f807e 0x12543054015809a)) (q (w 0x3c06980088037 0x4412b400f807e 0x23bc0fc85430356 0x4610a852b0a5e) (w 0x440b0819905ad 0xac401287fd08d2 0x36440cc401183d2 0x8400a87828043))) (q (q (w 0x200c21185f90c26 0x44400800b001e 0x1e6c33782b10502 0x943fe83d51012) (w 0x1d5c09a89431302 0x344028071132e 0x40018007100e 0x600085bb000a)) (q (w 0x16fc036400581f2 0x9404f4007804a 0x184c02f86768017 0x1e542498289101e) (w 0xfcc0bd400d8402 0x37c7a28d2d0ae2 0x1ff410a814301f2 0x4d44a181e30e56))))) (q (q (q (q (w 0xc40482010eea 0x1fe2007c7ff0002 0x40f5880d05ba 0x203416b89468023) (w 0x440038015901e 0x1e543fe800f000a 0x1600081eb0402 0x14014802d0029)) (q (w 0x7ac10087950ffa 0xe843fc40058002 0xc07c80df0016 0x7ac40487fd00de) (w 0x1e00288050002 0x8b440681270b0d 0xa4016880f0f06 0x1e940028805000e))) (q (q (w 0x202410087750f2a 0x163fe800103d6 0x203416b8dc90019 0x1ff400280f9051e) (w 0x1600081eb0286 0x50c79b81c102d1 0x1e0028001004a 0x943fc82dd03d5)) (q (w 0x1c40680050002 0x161a680268003 0x3ec03b80ef02ad 0xc2df81ad037a) (w 0x228c07540078002 0x19d4051814d0b02 0x1204136847305be 0x290a005c3d104e6)))) (q (q (q (w 0x121c07d800b1a4e 0x1e0008273000e 0x2e2818d2901d9 0x3e40fa827d0661) (w 0x27ac15f400d8002 0x22a4402880d0a82 0x3400188d30e12 0x202405287fd05ae)) (q (w 0x42db85bf06c2 0xb5c5a1400f800e 0x20144008dc9101a 0x3400787fd1012) (w 0xc00385b70b7e 0x8d41048018800f 0x1fe4402880f02d6 0x1ff400180070002))) (q (q (w 0x1e3fe8da70b7e 0x1bc439d801b08f1 0x20140b5834d0536 0x1ffc0aa836f041e) (w 0x7ac07c87f903ea 0x16fc003814300e6 0x1e6c00140078006 0x6f4747400d8062)) (q (w 0x4640cf81af003e 0x1ff400682b105ae 0x1c2db85bf0006 0xdc3fe40078002) (w 0x7ac07c81f506de 0x16fc2db80070286 0x360008294800f 0x5ac0df80dd0535)))))) (q (q (q (q (q (w 0x8242dc8805002e 0x8d42ee86f31012 0x409a81fd0f36 0x3e3fc82bb0006) (w 0xdbc4068dc90055 0x7ac07c81f502aa 0xaec007814300e6 0x3e00087fd0ff2)) (q (w 0x24dc08b8ac102ad 0x2b8451e8485019e 0xf040888a71065a 0x35b40c2811507d2) (w 0x3d400181bd0b72 0x42c00440118002 0x440de818b02ca 0x1c00780030002))) (q (q (w 0x46000817e8013 0x62c10a851f0025 0x190440380031012 0x1cec24a83d28027) (w 0x78c20d84bf1b5e 0x3adc08a83c10112 0x4b400985b91ada 0x3c008800101ea)) (q (w 0x2440087fd000e 0x11ec06d81b68023 0x8cc09e841b0a32 0xeac0f186130e76) (w 0x4440682d71b92 0x3d400487fd1002 0x1e0008007001e 0x2600084a70109)))) (q (q (q (w 0x8c3fe82f10ff1 0xc000800707aa 0x492007c0070b76 0x17144028011827e) (w 0x7ac3fc812d101a 0xf540118003001e 0x2a003c001000e 0x15fc51e80831f4e)) (q (w 0xd8401e86790b42 0x16fc07d80250962 0x2e00080070072 0x4239800d0079) (w 0x13746098aa6801b 0x3e01c8e490446 0x9409782e100f5 0x167c3fc40138072))) (q (q (w 0x184c0098495101a 0x3842dc800d049e 0x1c00780250072 0x169c51e400d8002) (w 0x3433b818b0026 0x384007803d0cf2 0x400180390016 0xd41d0400b800e)) (q (w 0x16dc3fc8003100a 0x362df8007004a 0x2aa002c0050005 0x3543e08e1d0912) (w 0xc3ff88051012 0x3440085bf0016 0x1fe400380010b6e 0x2032007c007004a))))) (q (q (q (q (w 0xc75b88050556 0x3c00688010b7e 0x3600380250ff2 0x54404a8f371bc5) (w 0x1ffc403880f003a 0x16e4006800b0006 0x194c36e400f800e 0x94111843b1b0e)) (q (w 0x62c00480a1030a 0x14640018001000e 0x20040aa80048013 0x243449d87570012) (w 0x1ffc3fc880500e2 0x340038025001e 0x55424d802a800b 0xb0400e80351002))) (q (q (w 0x1fe44068807101e 0x9400085b90ffe 0xc006800b000e 0xcb40984009800a) (w 0x23405e803d092a 0x20340b580c10582 0x14643ff87f9100a 0x2c00680050012)) (q (w 0x1c01280010006 0x5c2004c5c5000b 0xa6c12382b1020a 0x13a005c003053a) (w 0x2c06d815500d6 0x1c4486880502d6 0x2400085c10006 0x1fe40038025000a)))) (q (q (w 0x2022000c007004a 0x1d5c40085bb03ee 0x1c400882c1121a 0x140018805101a) (w 0x943fc80090002 0xe 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h76 h79 h94 h95 h97 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2542921 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3970 u15 15) u79 79),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u119 Z1162 119),Z2041,Z2946⟩,⟨⟨Z310,Z4131,Z310,Z310⟩,(R u18 Z1299 18),(R Z2196 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z618,Z1501,(R u112 Z2479 112),Z3603⟩,⟨(R Z964 u81 81),(R u98 Z1839 98),Z2733,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,Z2074,Z2978⟩,⟨⟨Z378,Z4167,Z378,Z378⟩,Z1370,(R u112 Z2250 112),Z3335⟩,⟨(R Z666 u79 79),Z1617,Z2597,Z3670⟩,⟨(R u82 Z1011 82),Z1892,Z2787,Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4061,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1231,(R Z2114 u97 97),Z3071⟩,⟨(R u65 Z440 65),(R u12 Z1404 12),Z2311,Z3491⟩,⟨(R Z723 u94 94),(R u98 Z1739 98),Z2652,Z3735⟩,⟨Z1057,(R u98 Z1936 98),(R u127 (R u119 Z2846 119) 127),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z249,Z4109,Z249,Z249⟩,Z1264,(R u98 Z2160 98),(R Z3123 u128 128)⟩,⟨(R u12 Z521 12),(R Z1444 u76 76),Z2361,Z3559⟩,⟨Z917,Z1789,(R Z2694 u114 114),Z3800⟩,⟨(R u82 Z1109 82),(R Z1983 u55 55),(R Z2884 u55 55),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3977 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1184,(R u112 Z2046 112),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z330,Z4155,Z330,Z330⟩,(R u82 Z1316 82),Z2211,(R u63 Z3269 63)⟩,⟨Z628,Z1506,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3616⟩,⟨(R u18 Z974 18),Z1852,(R Z2751 u125 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,(R Z2089 u33 33),Z2994⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),Z2257,Z3349⟩,⟨Z671,(R Z1628 u31 31),(R (R Z2615 u55 55) u59 59),Z3684⟩,⟨Z1025,(R Z1900 u97 97),Z2794,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4067,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1236,(R u34 Z2119 34),(R Z3093 u59 59)⟩,⟨(R u65 Z447 65),(R u12 Z1411 12),(R (R Z2325 u111 111) u125 125),Z3498⟩,⟨(R u12 Z794 12),Z1752,Z2656,Z3741⟩,⟨Z1064,(R u98 Z1943 98),(R u127 (R u119 Z2852 119) 127),Z3903⟩⟩,⟨⟨⟨Z281,Z4113,Z281,Z281⟩,Z1274,Z2170,(R Z3198 u61 61)⟩,⟨Z554,Z1455,(R u112 Z2368 112),Z3572⟩,⟨Z934,(R Z1796 u97 97),(R Z2699 u114 114),Z3806⟩,⟨(R Z1126 u94 94),(R u119 Z1990 119),(R u119 Z2891 119),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4019,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1189,(R u112 Z2054 112),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z345,Z4159,Z345,Z345⟩,(R Z1337 u94 94),(R (R Z2221 u111 111) u123 123),Z3318⟩,⟨Z650,Z1513,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3632⟩,⟨(R u18 Z985 18),Z1867,Z2757,Z3849⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4048,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1222,Z2096,Z3003⟩,⟨(R u1 Z417 1),Z1394,Z2276,Z3432⟩,⟨Z697,Z1649,(R u119 Z2621 119),Z3697⟩,⟨Z1038,(R u34 Z1906 34),(R Z2802 u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1247,(R u34 Z2134 34),Z3112⟩,⟨(R u12 Z460 12),Z1421,Z2329,Z3524⟩,⟨(R u112 Z823 112),Z1765,(R Z2673 u50 50),Z3774⟩,⟨Z1076,(R u98 Z1950 98),Z2871,Z3912⟩⟩,⟨⟨⟨Z293,Z4120,Z293,Z293⟩,(R Z1283 u81 81),Z2179,Z3220⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1473 u31 31) u61 61),Z2374,Z3578⟩,⟨(R Z940 u17 17),(R u34 Z1802 34),Z2719,Z3817⟩,⟨Z1135,(R Z2006 u111 111),(R Z2911 u128 128),Z3958⟩⟩⟩,⟨⟨⟨⟨Z113,Z4030,Z113,Z113⟩,Z1197,Z2060,Z2969⟩,⟨⟨(R Z352 u79 79),Z4163,(R Z352 u79 79),(R Z352 u79 79)⟩,(R (R Z1364 u31 31) u59 59),Z2231,Z3327⟩,⟨Z654,Z1519,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3641⟩,⟨(R u82 Z1000 82),Z1880,Z2768,Z3860⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4054,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1226,Z2106,(R Z3013 u114 114)⟩,⟨(R u1 Z424 1),Z1399,(R Z2300 u61 61),Z3445⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),(R u119 Z2632 119),Z3721⟩,⟨(R Z1046 u17 17),(R u34 Z1916 34),(R u127 (R u119 Z2837 119) 127),Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4078,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1256 u17 17),(R u98 Z2152 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R (R Z509 u66 66) u76 76),Z1429,(R u112 Z2356 112),Z3540⟩,⟨(R u82 Z906 82),Z1779,Z2690,Z3789⟩,⟨(R u18 Z1089 18),Z1969,Z2878,Z3916⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,(R u18 Z1290 18),(R Z2191 u59 59),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u12 Z585 12),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 Z2399 63),Z3593⟩,⟨Z952,(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3828⟩,⟨(R (R Z1154 u31 31) u55 55),Z2027,(R (R Z2933 u59 59) u61 61),(R (R Z3964 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3971 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u119 Z1168 119),(R u112 Z2042 112),Z2947⟩,⟨⟨Z316,Z4132,Z316,Z316⟩,(R u18 Z1303 18),Z2198,(R u63 Z3265 63)⟩,⟨Z624,Z1502,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3613⟩,⟨(R Z966 u81 81),(R u98 Z1840 98),Z2736,Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1210,Z2076,(R Z2989 u50 50)⟩,⟨Z379,Z1375,Z2252,Z3337⟩,⟨(R Z667 u79 79),Z1618,Z2598,Z3680⟩,⟨(R u82 Z1012 82),Z1893,Z2788,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1232,(R Z2115 u97 97),Z3086⟩,⟨(R u65 Z441 65),(R u12 Z1406 12),Z2320,Z3493⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2653,Z3737⟩,⟨Z1058,(R u98 Z1937 98),(R u127 (R u119 Z2847 119) 127),Z3900⟩⟩,⟨⟨⟨Z261,Z4110,Z261,Z261⟩,Z1265,(R u98 Z2161 98),Z3177⟩,⟨(R u12 Z522 12),(R Z1446 u76 76),Z2363,Z3560⟩,⟨Z922,Z1790,(R Z2695 u114 114),Z3801⟩,⟨(R u82 Z1114 82),(R Z1984 u55 55),(R u119 Z2886 119),Z3946⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3978 u15 15) u79 79),Z88,Z88⟩,Z1185,(R u112 Z2051 112),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z332,Z4156,Z332,Z332⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),(R u63 Z3271 63)⟩,⟨Z637,Z1507,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3617⟩,⟨(R u18 Z981 18),Z1854,Z2753,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,Z2091,Z2995⟩,⟨Z403,(R (R Z1390 u95 95) u123 123),(R u112 Z2261 112),Z3397⟩,⟨Z674,(R Z1629 u31 31),(R (R Z2616 u55 55) u59 59),Z3686⟩,⟨Z1027,(R Z1901 u97 97),Z2795,Z3876⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4068,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1239,(R u34 Z2122 34),(R Z3094 u59 59)⟩,⟨(R u65 Z449 65),Z1412,(R (R Z2326 u111 111) u125 125),Z3506⟩,⟨Z817,Z1754,Z2664,Z3756⟩,⟨Z1069,(R u98 Z1944 98),(R u119 Z2855 119),Z3906⟩⟩,⟨⟨⟨Z283,Z4114,Z283,Z283⟩,Z1277,Z2171,(R Z3199 u61 61)⟩,⟨Z558,(R (R Z1469 u31 31) u61 61),(R u112 Z2369 112),Z3574⟩,⟨Z935,Z1799,Z2700,Z3809⟩,⟨Z1129,(R u119 Z1994 119),(R u119 Z2892 119),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,(R u112 Z2055 112),Z2965⟩,⟨⟨(R Z348 u79 79),Z4160,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1341,(R (R Z2222 u111 111) u123 123),Z3321⟩,⟨Z651,Z1514,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3633⟩,⟨(R u82 Z997 82),Z1868,Z2761,Z3854⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4049,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1223,Z2097,Z3004⟩,⟨(R u1 Z420 1),Z1395,Z2283,Z3433⟩,⟨Z699,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2623,Z3716⟩,⟨Z1039,(R u34 Z1910 34),(R Z2804 u114 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4075,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1248,(R u98 Z2145 98),Z3113⟩,⟨(R u12 Z471 12),Z1424,Z2339,Z3536⟩,⟨(R (R Z824 u76 76) u79 79),Z1766,Z2678,Z3784⟩,⟨(R u18 Z1077 18),Z1955,Z2872,Z3913⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4121,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1285 u81 81),Z2181,(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z563 u76 76) u79 79),Z1490,Z2380,Z3579⟩,⟨(R Z941 u17 17),(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3823⟩,⟨Z1141,Z2011,Z2912,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1198,Z2064,Z2972⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,(R (R Z1366 u31 31) u59 59),(R u12 Z2233 12),Z3328⟩,⟨Z663,Z1520,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3642⟩,⟨(R u82 Z1007 82),Z1882,(R Z2778 u50 50),Z3861⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4055,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1227,Z2109,(R Z3015 u114 114)⟩,⟨(R u1 Z426 1),(R u12 Z1400 12),(R Z2302 u61 61),Z3458⟩,⟨(R Z720 u94 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2633 119),Z3722⟩,⟨(R Z1048 u17 17),(R u34 Z1917 34),(R u127 (R u119 Z2840 119) 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4103,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1259 u17 17),(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z512,Z1433,(R u112 Z2357 112),Z3542⟩,⟨(R u82 Z907 82),Z1780,Z2691,Z3792⟩,⟨(R u18 Z1094 18),Z1971,(R Z2880 u55 55),Z3917⟩⟩,⟨⟨⟨Z303,Z4128,Z303,Z303⟩,(R u18 Z1293 18),(R Z2193 u59 59),(R (R Z3228 u94 94) u125 125)⟩,⟨(R u12 Z587 12),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u112 Z2472 112),Z3594⟩,⟨Z960,(R u98 Z1828 98),(R u119 Z2727 119),Z3829⟩,⟨(R (R Z1155 u31 31) u55 55),Z2030,(R (R Z2934 u59 59) u61 61),(R (R Z3965 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3975 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1176 u95 95),Z2044,Z2948⟩,⟨⟨Z319,Z4153,Z319,Z319⟩,(R u18 Z1306 18),Z2200,(R u63 Z3266 63)⟩,⟨Z625,Z1503,(R u112 (R Z2483 u111 111) 112),Z3614⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),(R u119 Z2739 119),Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1211,Z2080,(R Z2991 u50 50)⟩,⟨Z396,Z1381,(R u112 Z2254 112),Z3339⟩,⟨(R Z668 u79 79),Z1620,Z2604,Z3682⟩,⟨Z1021,Z1898,Z2789,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4063,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1233,(R Z2116 u97 97),Z3091⟩,⟨(R u65 Z443 65),Z1407,(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨(R u12 Z788 12),Z1746,Z2654,Z3738⟩,⟨Z1059,(R u98 Z1938 98),(R u127 (R u119 Z2849 119) 127),Z3901⟩⟩,⟨⟨⟨Z262,Z4111,Z262,Z262⟩,Z1268,(R u98 Z2163 98),Z3194⟩,⟨Z528,Z1447,Z2365,Z3564⟩,⟨Z924,Z1792,(R Z2696 u114 114),Z3803⟩,⟨(R u82 Z1115 82),Z1985,(R u119 Z2888 119),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3979 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1187,(R u112 Z2052 112),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z333,Z4157,Z333,Z333⟩,(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),(R u63 Z3273 63)⟩,⟨Z638,Z1509,Z2488,Z3619⟩,⟨(R u18 Z983 18),Z1855,Z2755,Z3847⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,Z1217,Z2093,Z2997⟩,⟨Z404,(R (R Z1392 u95 95) u123 123),(R u112 Z2266 112),Z3399⟩,⟨Z694,(R Z1630 u31 31),(R (R Z2619 u55 55) u59 59),Z3688⟩,⟨Z1032,(R Z1903 u97 97),Z2799,Z3877⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4069,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1242,(R u34 Z2125 34),(R Z3096 u59 59)⟩,⟨(R u65 Z450 65),(R u12 Z1413 12),(R Z2327 u125 125),Z3517⟩,⟨(R u112 Z818 112),Z1763,Z2665,Z3763⟩,⟨(R Z1070 u81 81),(R u98 Z1948 98),Z2859,Z3907⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,Z1280,Z2175,(R Z3200 u61 61)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1470 u31 31) u61 61),(R u112 Z2370 112),Z3575⟩,⟨Z936,(R u34 Z1800 34),Z2707,Z3810⟩,⟨Z1130,(R u119 Z1996 119),Z2898,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1191,Z2056,Z2966⟩,⟨⟨(R Z350 u79 79),Z4161,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1343,Z2223,Z3324⟩,⟨Z652,Z1515,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3635⟩,⟨(R u82 Z998 82),Z1872,Z2762,Z3858⟩⟩,⟨⟨⟨Z173,Z4050,Z173,Z173⟩,Z1224,Z2102,Z3007⟩,⟨(R u1 Z421 1),(R u12 Z1397 12),(R Z2297 u61 61),Z3437⟩,⟨Z701,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u119 Z2627 119),Z3718⟩,⟨Z1043,(R u34 Z1911 34),(R Z2805 u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1251,(R u98 Z2148 98),Z3117⟩,⟨(R u12 Z472 12),Z1425,Z2348,Z3538⟩,⟨(R u18 Z890 18),(R Z1768 u33 33),Z2681,Z3786⟩,⟨(R u18 Z1081 18),Z1958,Z2876,Z3914⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4122,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1286 u81 81),Z2183,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u12 Z572 12),(R (R Z1494 u94 94) u95 95),(R u63 Z2394 63),Z3589⟩,⟨Z948,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3826⟩,⟨(R (R Z1151 u31 31) u55 55),Z2015,Z2922,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1200,Z2067,Z2975⟩,⟨⟨Z360,Z4165,Z360,Z360⟩,(R (R Z1367 u31 31) u59 59),(R u12 Z2239 12),Z3331⟩,⟨Z664,Z1526,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3644⟩,⟨(R u82 Z1009 82),Z1886,(R Z2779 u50 50),Z3862⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4059,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1228,(R Z2111 u97 97),(R Z3016 u114 114)⟩,⟨Z429,Z1401,Z2307,Z3488⟩,⟨(R Z721 u94 94),(R u98 Z1735 98),(R Z2644 u123 123),Z3724⟩,⟨Z1051,(R u34 Z1922 34),(R u127 (R u119 Z2841 119) 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1260 u17 17),(R u98 Z2157 98),(R Z3121 u123 123)⟩,⟨(R u12 Z515 12),Z1438,(R u112 Z2358 112),Z3543⟩,⟨(R u82 Z910 82),Z1781,Z2692,Z3794⟩,⟨(R u82 Z1103 82),(R Z1979 u55 55),(R Z2881 u55 55),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨Z306,Z4129,Z306,Z306⟩,(R u18 Z1296 18),(R Z2194 u59 59),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u12 Z588 12),(R (R Z1498 u94 94) u125 125),(R u112 Z2474 112),Z3595⟩,⟨Z961,(R u98 Z1836 98),(R u119 Z2729 119),Z3830⟩,⟨Z1156,(R Z2033 u48 48),(R (R Z2935 u59 59) u61 61),(R (R Z3966 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3976 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,(R u112 Z2045 112),Z2958⟩,⟨⟨Z329,Z4154,Z329,Z329⟩,Z1311,Z2205,(R u63 Z3268 63)⟩,⟨Z626,Z1504,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3615⟩,⟨(R u18 Z972 18),Z1850,(R u119 Z2742 119),Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,Z2083,Z2992⟩,⟨Z400,(R Z1388 u95 95),(R u112 Z2255 112),Z3341⟩,⟨(R Z670 u79 79),Z1623,Z2610,Z3683⟩,⟨Z1023,(R Z1899 u97 97),Z2793,Z3874⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,Z2117,(R Z3092 u59 59)⟩,⟨(R u65 Z446 65),(R u12 Z1410 12),(R Z2324 u111 111),Z3496⟩,⟨(R u12 Z789 12),Z1751,Z2655,Z3739⟩,⟨Z1063,(R u98 Z1942 98),(R u127 (R u119 Z2850 119) 127),Z3902⟩⟩,⟨⟨⟨Z276,Z4112,Z276,Z276⟩,Z1273,Z2166,Z3195⟩,⟨Z532,Z1452,(R u112 Z2367 112),Z3570⟩,⟨Z926,(R Z1795 u97 97),(R Z2697 u114 114),Z3805⟩,⟨(R u82 Z1121 82),(R u119 Z1987 119),(R u119 Z2889 119),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3980 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1188,Z2053,(R Z2962 u123 123)⟩,⟨⟨Z342,Z4158,Z342,Z342⟩,(R u82 Z1329 82),(R Z2220 u123 123),Z3317⟩,⟨(R Z639 u15 15),Z1510,Z2499,Z3620⟩,⟨(R u18 Z984 18),Z1866,Z2756,Z3848⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4047,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1218,Z2094,Z2998⟩,⟨Z405,(R (R Z1393 u95 95) u123 123),(R Z2273 u76 76),Z3403⟩,⟨Z695,(R Z1631 u31 31),(R (R Z2620 u55 55) u59 59),Z3691⟩,⟨Z1037,Z1905,(R Z2800 u114 114),Z3879⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4073,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1245,(R u34 Z2131 34),Z3111⟩,⟨(R u65 Z452 65),(R u12 Z1414 12),(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨(R u112 Z819 112),Z1764,(R Z2671 u50 50),Z3765⟩,⟨(R Z1072 u81 81),(R u98 Z1949 98),Z2870,Z3908⟩⟩,⟨⟨⟨Z288,Z4119,Z288,Z288⟩,(R Z1282 u81 81),Z2177,(R Z3201 u61 61)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1471 u31 31) u61 61),(R u112 Z2371 112),Z3577⟩,⟨Z937,(R u34 Z1801 34),Z2710,Z3813⟩,⟨Z1132,(R u119 Z2000 119),Z2901,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,(R u112 Z2057 112),Z2968⟩,⟨⟨(R Z351 u79 79),Z4162,(R Z351 u79 79),(R Z351 u79 79)⟩,(R (R Z1363 u31 31) u59 59),Z2226,Z3325⟩,⟨Z653,Z1516,Z2525,Z3639⟩,⟨(R u82 Z999 82),(R Z1874 u33 33),Z2767,Z3859⟩⟩,⟨⟨⟨Z174,Z4053,Z174,Z174⟩,Z1225,Z2103,Z3010⟩,⟨(R u1 Z423 1),Z1398,(R Z2299 u61 61),Z3439⟩,⟨(R Z718 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2630,Z3719⟩,⟨(R Z1044 u17 17),(R u34 Z1912 34),(R u127 (R u119 Z2834 119) 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1254,(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z507 u66 66) u76 76),Z1427,Z2349,Z3539⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1777,Z2682,Z3787⟩,⟨(R u18 Z1087 18),Z1959,Z2877,Z3915⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4123,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1288,Z2185,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u12 Z584 12),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z2396 63),Z3591⟩,⟨Z951,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3827⟩,⟨(R (R Z1153 u31 31) u55 55),Z2021,Z2932,(R (R Z3963 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,Z2070,Z2977⟩,⟨⟨Z377,Z4166,Z377,Z377⟩,Z1369,(R u12 Z2243 12),Z3333⟩,⟨(R Z665 u79 79),Z1606,Z2594,Z3665⟩,⟨(R u82 Z1010 82),Z1887,Z2781,Z3864⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,Z1230,(R Z2112 u97 97),(R Z3017 u114 114)⟩,⟨(R u65 Z437 65),(R u12 Z1402 12),Z2309,Z3489⟩,⟨(R Z722 u94 94),(R u98 Z1736 98),Z2647,Z3733⟩,⟨Z1052,(R u98 Z1932 98),(R u127 (R u119 Z2843 119) 127),Z3896⟩⟩,⟨⟨⟨Z244,Z4108,Z244,Z244⟩,Z1262,(R u98 Z2158 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u12 Z516 12),(R Z1441 u76 76),(R u112 Z2359 112),Z3553⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1782,Z2693,Z3799⟩,⟨(R u82 Z1108 82),(R Z1982 u55 55),(R Z2883 u55 55),Z3944⟩⟩,⟨⟨⟨Z307,Z4130,Z307,Z307⟩,(R u18 Z1297 18),(R Z2195 u59 59),(R u63 Z3235 63)⟩,⟨(R u12 Z590 12),(R (R Z1499 u95 95) u125 125),(R u112 Z2476 112),Z3596⟩,⟨Z963,(R u98 Z1837 98),(R u119 Z2730 119),Z3832⟩,⟨(R u119 Z1159 119),(R u112 Z2039 112),(R (R Z2938 u59 59) u61 61),(R (R Z3969 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
