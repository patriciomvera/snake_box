import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16643981413) (lf 155655) (lf 155655)) (lf 4094042157) (lf 14094483606) (lf 3506497)) (node (lf 113810124955783) (lf 12148170901) (lf 62129454243881) (lf 3506547)) (node (lf 50031738724379) (lf 4094074909) (lf 1085497268139327664) (lf 11678220316)) (node (lf 88521357598865) (lf 119860593516682) (lf 1056881) (lf 16241770610))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 11745452199) (lf 16980386011) (lf 3490127)) (node (lf 5570256915) (lf 101717107957927) (lf 1925227) (lf 3539325)) (node (lf 120407194820755) (lf 1532063) (lf 66528306159701) (lf 11678236702)) (node (lf 10773348927599370633250) (lf 113813078204559) (lf 3211535) (lf 113262180548666))) (node (node (lf 13624254603) (lf 797232803100295312) (lf 12987084341976450662480) (lf 3440993)) (node (lf 17044108140551) (lf 8120639541) (lf 62129722712109) (lf 9664225296)) (node (lf 10551960966121102983190) (lf 811075) (lf 2039929) (lf 12214255651)) (node (lf 6715398561535624495238) (lf 12396716473473078755344) (lf 3195173) (lf 16107044931))) (node (node (lf 43431850270727) (lf 133602810945683) (lf 893029) (lf 3342697)) (node (lf 12282159239) (lf 33539064422427) (lf 1974385) (lf 100065759117336)) (node (lf 2214846489) (lf 1908945) (lf 14020102025498824900668) (lf 16241279011)) (node (lf 58827831877675) (lf 16309248211) (lf 3359031) (lf 128657491050586)))) (node (node (node (node (lf 1335431) (lf 133056342933606) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 1549291054346960920) (lf 3195205)) (node (lf 7600842271574514024582) (lf 16443187381) (lf 13282196222757368004648) (lf 3342709)) (node (lf 50029859659787) (lf 8389107741) (lf 64329148424243) (lf 113260167282716)) (node (lf 123705863938201) (lf 7315497035) (lf 3195139) (lf 12214362166))) (node (node (lf 13356032135) (lf 1450033) (lf 16913268954) (lf 3277139)) (node (lf 10403111059) (lf 100617327796375) (lf 1630362445917274154) (lf 3441023)) (node (lf 8043618172539944263818) (lf 102266796621982) (lf 68727597867061) (lf 113260301500446)) (node (lf 1417385) (lf 114363102445710) (lf 3211543) (lf 126456320278586))) (node (node (lf 11476885643) (lf 1466419) (lf 15101206689) (lf 3539297)) (node (lf 10256632912558071889926) (lf 136901614297269) (lf 68727060930637) (lf 9664503824)) (node (lf 88521357582479) (lf 1468216364241534982) (lf 13872528070710125199448) (lf 13825064995)) (node (lf 3825541159) (lf 132506252353743) (lf 3326245) (lf 119860592590926))) (node (node (lf 9961593089371192508422) (lf 8929043885775664726162) (lf 1612345848116297798) (lf 3244397)) (node (lf 101715094462613) (lf 1414163272303001626) (lf 62129454063665) (lf 119856968712216)) (node (lf 6509830175) (lf 1663051) (lf 16980549821) (lf 16912449571)) (node (lf 96218878664843) (lf 133055538421906) (lf 3522871) (lf 138553095848026)))) (node (node (node (node (lf 89070240874630) (lf 133056611369066) (lf 89070240874630) (lf 89070240874630)) (lf 15906250925) (lf 1558297154224275482) (lf 3342661)) (node (lf 7674566190327676371080) (lf 1499191) (lf 132506789404841) (lf 3449251)) (node (lf 85232590957988797898440714) (lf 139100906021021) (lf 1666395090623021106) (lf 126454307012636)) (node (lf 319523) (lf 44535523139655) (lf 3326211) (lf 12214640694))) (node (node (lf 11342651529) (lf 7583703081) (lf 6510338139) (lf 3391835)) (node (lf 14161436819) (lf 3825655861) (lf 129758144512202) (lf 83572547584016)) (node (lf 10478020867438799962124) (lf 3825606689) (lf 139104933028083) (lf 126454441230366)) (node (lf 1368103) (lf 62127843434573) (lf 3490077) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 100615985504407) (lf 136901614182553) (lf 110016824881924623227781164) (lf 133050571571216)) (node (lf 10671546511) (lf 1892551) (lf 16712106216) (lf 15033172003)) (node (lf 7046897705) (lf 15101206673) (lf 3162411) (lf 128656685744206))) (node (node (lf 87420906365063) (lf 4094074931) (lf 128108608643271) (lf 3375473)) (node (lf 828746454143238280) (lf 846779546229620890) (lf 13577380161131920359472) (lf 128653061865496)) (node (lf 6509830173) (lf 50033081278475) (lf 8658067577) (lf 1425475)) (node (lf 129204361715851) (lf 5973385237) (lf 3506491) (lf 131956428636256)))) (node (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 11879702699) (lf 14698569883) (lf 3162443)) (node (lf 1204243) (lf 1396146674501828646) (lf 136905372803241) (lf 3375485)) (node (lf 102814874558611) (lf 1135011022429913244) (lf 134156727763122) (lf 136349911810076)) (node (lf 1368227) (lf 12322848423588720623686) (lf 3514795) (lf 133053121708086))) (node (node (lf 5033287691) (lf 132503030849705) (lf 6376087583) (lf 3539291)) (node (lf 85772108734610) (lf 8120639543) (lf 129207784521898) (lf 10939924496)) (node (lf 6936696433977169445004) (lf 1441222253261226016) (lf 138555110105330) (lf 136350046027806)) (node (lf 10847144904496058220550) (lf 62128917192781) (lf 3473695) (lf 15033172035))) (node (node (lf 94568470151309) (lf 92484965266054652776169490) (lf 133056343859362) (lf 3178857)) (node (lf 10671546515) (lf 1116994424628641944) (lf 139104396091565) (lf 86871619387416)) (node (lf 18144022470673) (lf 15503777927) (lf 136905574121656) (lf 15704342563)) (node (lf 12416589993) (lf 63228026200147) (lf 3162419) (lf 138552290541646))) (node (node (lf 113810124972175) (lf 7852204085) (lf 127558852591782) (lf 3506545)) (node (lf 17044376608787) (lf 4094124061) (lf 132506990739664) (lf 138548666662936)) (node (lf 6509830161) (lf 120410416439435) (lf 8658034801) (lf 1425509)) (node (lf 3288703019) (lf 14094483606) (lf 3375425) (lf 15435874405))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449637) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288702989) (lf 66526963769429) (lf 3522881)) (node (lf 113811198697607) (lf 16443154611) (lf 66527500754985) (lf 3539315)) (node (lf 32437673615379) (lf 8389107765) (lf 1990771) (lf 100066027552796)) (node (lf 123705863954585) (lf 128656686538890) (lf 1056865) (lf 16644423800))) (node (node (lf 13355835527) (lf 11745452175) (lf 15101288605) (lf 3244369)) (node (lf 5570453523) (lf 101717107957911) (lf 59930565173323) (lf 3359103)) (node (lf 120407194820747) (lf 1499311) (lf 66528306159669) (lf 100066161770526)) (node (lf 1384611) (lf 114363102478534) (lf 3244303) (lf 119859250413626))) (node (node (lf 10403045515) (lf 1080961229026328744) (lf 12987084341976450662432) (lf 3473761)) (node (lf 30238650343447) (lf 8120639529) (lf 68726792478797) (lf 113259361976336)) (node (lf 10551960966121102983182) (lf 1459221260487196738) (lf 66528306077785) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 15101206735) (lf 3227941) (lf 16241279043))) (node (node (lf 43432789811215) (lf 133602945163411) (lf 958565) (lf 3391851)) (node (lf 6715326495144419672198) (lf 32439015923739) (lf 62129722695761) (lf 102264782405656)) (node (lf 53328528793625) (lf 1712265) (lf 1711438235534524476) (lf 16241680498)) (node (lf 58827831861259) (lf 14698569875) (lf 3408183) (lf 131956025983066)))) (node (node (node (node (lf 1204363) (lf 136354877866086) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 1794139) (lf 3227973)) (node (lf 1187857) (lf 16443220149) (lf 13282196226605860028456) (lf 3252619)) (node (lf 50031738740763) (lf 95509714816837451367415836) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 123705863938193) (lf 7315529805) (lf 3227907) (lf 113261912113206))) (node (node (lf 84122371432583) (lf 3288702993) (lf 15034171548) (lf 3342675)) (node (lf 12013723795) (lf 12282290327) (lf 1630361895557480490) (lf 3473791)) (node (lf 8043618172539877081226) (lf 4094107697) (lf 112434528969722038816768052) (lf 119857371365406)) (node (lf 1482921) (lf 113813011087502) (lf 3244315) (lf 128655343566906))) (node (node (lf 13624500363) (lf 32439284441139) (lf 15101198496) (lf 3162467)) (node (lf 87421443301523) (lf 136901614297257) (lf 68727060930605) (lf 126453501706256)) (node (lf 10805829783) (lf 1468229558381068294) (lf 13872528070710125199416) (lf 13825761358)) (node (lf 7046766631) (lf 123709085573265) (lf 3162407) (lf 123159127523406))) (node (node (lf 87420906365067) (lf 8929061901273685835922) (lf 1612345848116297766) (lf 3309933)) (node (lf 101715631349911) (lf 1414163272302936090) (lf 13577380161132188991568) (lf 123155503644696)) (node (lf 18143888220177) (lf 50033081294923) (lf 139104597409980) (lf 16912769148)) (node (lf 129205167038635) (lf 5973385299) (lf 3211577) (lf 15033213024)))) (node (node (node (node (lf 1543626759) (lf 136355146301546) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 1558297154224209946) (lf 3162439)) (node (lf 7674638247921714299016) (lf 31339772796967) (lf 16712016103) (lf 3539321)) (node (lf 87421711769747) (lf 139100905971869) (lf 134706483716307) (lf 128653330300956)) (node (lf 352291) (lf 44535523139599) (lf 3350935) (lf 126456051843126))) (node (node (lf 1138699) (lf 7583703057) (lf 6510338127) (lf 3440987)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 129758144512170) (lf 85771570872336)) (node (lf 10537312397) (lf 1441222253529727024) (lf 136905641320629) (lf 128653464518686)) (node (lf 56628540153895) (lf 62128917192783) (lf 3359007) (lf 138550948364346))) (node (node (lf 95117487743115) (lf 63225878470707) (lf 106994141370980030466244642) (lf 3424615)) (node (lf 10671562903) (lf 833265998702641304) (lf 139104396091627) (lf 136349106503696)) (node (lf 720663361889681550) (lf 1630343) (lf 136905574121656) (lf 15033720928)) (node (lf 11879653543) (lf 16174948497) (lf 3244331) (lf 131955220676686))) (node (node (lf 96216999387271) (lf 7852171315) (lf 127558852821190) (lf 3408241)) (node (lf 828750302635278472) (lf 1548349) (lf 132507057856721) (lf 131951596797976)) (node (lf 2214797329) (lf 58829174300683) (lf 8658067569) (lf 13825851470)) (node (lf 129205167022219) (lf 7852433429) (lf 3522875) (lf 133055940280416)))) (node (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 14698504347) (lf 3195211)) (node (lf 3422740499) (lf 1396146674501828630) (lf 16175145129) (lf 3391869)) (node (lf 120407060603027) (lf 1135011022429847708) (lf 133605831098546) (lf 138548935098396)) (node (lf 1400995) (lf 12322848423588720623630) (lf 3547567) (lf 136351656640566))) (node (node (lf 2885902347) (lf 132503030849681) (lf 6375989279) (lf 3318163)) (node (lf 98966516703378) (lf 66524279136297) (lf 1941613) (lf 11678122000)) (node (lf 1302559) (lf 581699) (lf 136355885498548) (lf 138549069316126)) (node (lf 127005875314855) (lf 53331750395921) (lf 3490079) (lf 827459))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 133056612294818) (lf 3211625)) (node (lf 12282159251) (lf 1531963) (lf 131957302050988) (lf 10200834072)) (node (lf 2214846493) (lf 1712327) (lf 2072701) (lf 15704809578)) (node (lf 11879653513) (lf 63228026183699) (lf 3277107) (lf 123159932829786))) (node (node (lf 113811198713999) (lf 7852236853) (lf 127008761233574) (lf 3359091)) (node (lf 17044376608779) (lf 8389107771) (lf 132506990739632) (lf 86871887822876)) (node (lf 88521357631641) (lf 129206509461643) (lf 8658034785) (lf 15436464230)) (node (lf 4094009387) (lf 1720470) (lf 3408193) (lf 15704342629))))) (node (node (node (node (node (lf 1138823) (lf 128658296356966) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 53332287332377) (lf 3547567)) (node (lf 113811198828687) (lf 12685090997) (lf 66528037642281) (lf 3277173)) (node (lf 50029859659795) (lf 4094009373) (lf 64329148555347) (lf 102265050841116)) (node (lf 123705863954577) (lf 128657491845258) (lf 3162371) (lf 16912859260))) (node (node (lf 11208417415) (lf 11745419407) (lf 16980336797) (lf 3260753)) (node (lf 12013707411) (lf 12416639127) (lf 1630362445917470794) (lf 3383707)) (node (lf 120409073868939) (lf 1499295) (lf 68727329415253) (lf 102265185058846)) (node (lf 1417379) (lf 936862535504150670) (lf 3326223) (lf 123157785346106))) (node (node (lf 11476787339) (lf 1080961229026328720) (lf 12987084341976450596896) (lf 3490145)) (node (lf 30238650327059) (lf 8120639513) (lf 68726792478765) (lf 119856431841296)) (node (lf 10551960966121102950414) (lf 1630279) (lf 66528305946681) (lf 12482723875)) (node (lf 8486322021408760414342) (lf 16174948559) (lf 3260709) (lf 16643981379))) (node (node (lf 43432789794827) (lf 133603213598867) (lf 1892455) (lf 3457387)) (node (lf 1253401) (lf 11584825526706189451290) (lf 62129722695729) (lf 10201096216)) (node (lf 2214846481) (lf 1908873) (lf 1711438235534458940) (lf 16643981347)) (node (lf 10994520700901422022666) (lf 16309182611) (lf 3424567) (lf 133055537627226)))) (node (node (node (node (lf 1335435) (lf 138553901154406) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 50033349713947) (lf 3260741)) (node (lf 82209907429036952849072140) (lf 16443154581) (lf 136905372803303) (lf 3375481)) (node (lf 50031738707987) (lf 139100906021045) (lf 1666395641519816754) (lf 123155772080156)) (node (lf 123705863905425) (lf 5436448781) (lf 3285391) (lf 119858981978166))) (node (node (lf 10268778631) (lf 7583703085) (lf 16913219740) (lf 3211609)) (node (lf 14161207443) (lf 828762948696850582) (lf 130307900334283) (lf 3506559)) (node (lf 1286173) (lf 4094107681) (lf 112434676543674628493180980) (lf 123155906297886)) (node (lf 1482925) (lf 1712209) (lf 3375389) (lf 131953878499386))) (node (node (lf 7453250302387237781643) (lf 63225610018867) (lf 1859683) (lf 3309923)) (node (lf 10268893331) (lf 136901614297241) (lf 110016382146554406048989228) (lf 128652524994576)) (node (lf 10805829775) (lf 1695943) (lf 13872528070710125068344) (lf 14630469667)) (node (lf 3825606697) (lf 132505178595473) (lf 3211559) (lf 13825253454))) (node (node (lf 96216999387275) (lf 1482805) (lf 1612345848116068390) (lf 3342701)) (node (lf 720660063086346376) (lf 1414162721943142426) (lf 13577380161132188991536) (lf 10201374744)) (node (lf 2214830105) (lf 58829174317131) (lf 1056863) (lf 12215238710)) (node (lf 129204227498123) (lf 7852433491) (lf 3359035) (lf 126458870415456)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 12765570287405265141786) (lf 3211591)) (node (lf 7674638256168252850312) (lf 31339772796951) (lf 136904835915945) (lf 3187075)) (node (lf 87421711769739) (lf 139100905906333) (lf 134156727894226) (lf 131951865233436)) (node (lf 417827) (lf 44535523106831) (lf 3449251) (lf 128655075131446))) (node (node (lf 1812062219) (lf 11216124826914660876304) (lf 6510338079) (lf 3473755)) (node (lf 86321931657363) (lf 3825655849) (lf 129758144315562) (lf 86871082516496)) (node (lf 12684861589) (lf 1441222253529727008) (lf 139104664576181) (lf 131951999451166)) (node (lf 56628540137479) (lf 53331750412305) (lf 3408159) (lf 13825065027))) (node (node (lf 95118293082253) (lf 63225610002451) (lf 133606435250403) (lf 3457383)) (node (lf 10268893319) (lf 1116994424628740264) (lf 132507057873069) (lf 138548129792016)) (node (lf 1318945) (lf 15503843527) (lf 16712106168) (lf 15435874339)) (node (lf 12416524455) (lf 132506252353681) (lf 3309867) (lf 133054732320846))) (node (node (lf 113809185431687) (lf 4094107701) (lf 127558852821158) (lf 3457393)) (node (lf 828750302635262088) (lf 4094124085) (lf 132507057856689) (lf 133051108442136)) (node (lf 53328528744465) (lf 99740291179273090748661770) (lf 8658067553) (lf 14631157850)) (node (lf 6862972516324592599178) (lf 14161600663) (lf 3277117) (lf 136354475212896)))) (node (node (node (node (lf 4765048839) (lf 136355683172466) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 120410684874907) (lf 3359055)) (node (lf 5570224147) (lf 1396146674501730326) (lf 16712016041) (lf 3416479)) (node (lf 102814874558603) (lf 1532087) (lf 2007157) (lf 10603487262)) (node (lf 1466531) (lf 12322848423588720590862) (lf 3383707) (lf 138550679928886))) (node (node (lf 5033385995) (lf 132503030833297) (lf 1843297) (lf 3375457)) (node (lf 1237015) (lf 66524279136281) (lf 68727060930667) (lf 100065222246416)) (node (lf 18144022454287) (lf 614467) (lf 138554908754100) (lf 1425443)) (node (lf 127005875364007) (lf 62128917192721) (lf 3522847) (lf 15435874371))) (node (node (lf 17043571204107) (lf 92487031319405306755432466) (lf 827491) (lf 3228009)) (node (lf 10671546503) (lf 33539064487979) (lf 138554371817644) (lf 10939990040)) (node (lf 53328528793629) (lf 1908935) (lf 68727329366077) (lf 16107044899)) (node (lf 8560118009301034123400) (lf 12470404363979179180050) (lf 3309875) (lf 14630559834))) (node (node (lf 113810124955787) (lf 12416622771) (lf 1908841) (lf 3391859)) (node (lf 32437673631771) (lf 33539064504349) (lf 132506990543024) (lf 10469269532)) (node (lf 88521357631633) (lf 129207314768011) (lf 1056889) (lf 15704899690)) (node (lf 3020251149) (lf 14094483606) (lf 3440961) (lf 16107044965))))) (node (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 66526963769369) (lf 3178821)) (node (lf 6420178585566483398790) (lf 12416622741) (lf 13282160193960349040680) (lf 3309941)) (node (lf 32437673615371) (lf 8389107757) (lf 64329148555315) (lf 10469531676)) (node (lf 88521223381137) (lf 5436448843) (lf 3187075) (lf 102266795671606))) (node (node (lf 13355901063) (lf 792729753094504590) (lf 16980385949) (lf 3162451)) (node (lf 14161191059) (lf 12282388631) (lf 1630362445917470762) (lf 3408255)) (node (lf 8043618172539944263826) (lf 1433759) (lf 68727597867093) (lf 10603749406)) (node (lf 1482915) (lf 114363102478478) (lf 3457297) (lf 12483076154))) (node (node (lf 13624270987) (lf 1080961229026295952) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 59930564993069) (lf 123154966773776)) (node (lf 10551960965571011592206) (lf 56630151012359) (lf 66527500640313) (lf 12483584058)) (node (lf 3288670247) (lf 14027448465) (lf 3309861) (lf 16912449603))) (node (node (lf 43432789794823) (lf 6863008549520194945170) (lf 57731273482311) (lf 3178861)) (node (lf 84122774184073) (lf 1414163272303001642) (lf 62129722499121) (lf 113259898847256)) (node (lf 53328528793617) (lf 127557309087880) (lf 16980549869) (lf 16644333688)) (node (lf 10994736873683535806474) (lf 133605361344659) (lf 3506487) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 131957099724906) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 1558297154224275530) (lf 3293509)) (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 16175145191) (lf 3424633)) (node (lf 50031738707979) (lf 139100906021037) (lf 1666395641519685682) (lf 10469810204)) (node (lf 725166411895472272) (lf 1695823) (lf 3293443) (lf 123157516910646))) (node (node (lf 10268844169) (lf 3288670225) (lf 16913268892) (lf 3359067)) (node (lf 14161240211) (lf 1515577) (lf 130307900137643) (lf 3539327)) (node (lf 10478020867438799962132) (lf 4094042145) (lf 112434676557187076642734132) (lf 10604027934)) (node (lf 98967590600866) (lf 53331750412365) (lf 3391773) (lf 133053390143546))) (node (node (lf 9887797121271134789642) (lf 63225878454323) (lf 63229100089443) (lf 3342691)) (node (lf 87421443301511) (lf 136901614280857) (lf 110016824868412175078228012) (lf 131951059927056)) (node (lf 10671579287) (lf 15503843527) (lf 13872528070709319761976) (lf 14631067738)) (node (lf 7046832169) (lf 16175079633) (lf 3309863) (lf 126457662455886))) (node (node (lf 113809185431691) (lf 3825639475) (lf 1612345298024710182) (lf 3285391)) (node (lf 828750302635278484) (lf 12550758555) (lf 13577380161132188794928) (lf 126454038577176)) (node (lf 2214830097) (lf 58829979639883) (lf 25636634718) (lf 12483674170)) (node (lf 129205167055019) (lf 7852466261) (lf 3391803) (lf 128657893703776)))) (node (node (node (node (lf 4764852231) (lf 133057014022256) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 14698569931) (lf 3342663)) (node (lf 7674638256168252833928) (lf 31339772698647) (lf 16712081641) (lf 3219847)) (node (lf 120407194837147) (lf 1135011022429913260) (lf 134156727894194) (lf 133051376877596)) (node (lf 811043) (lf 43435743043599) (lf 3482023) (lf 131953610063926))) (node (node (lf 2885804043) (lf 132503030849709) (lf 6376087631) (lf 3490139)) (node (lf 99516339658901) (lf 3825655833) (lf 1062978719843958954) (lf 9663963152)) (node (lf 12684861581) (lf 1441222253529661472) (lf 139104933028021) (lf 133051511095326)) (node (lf 10846928731713944436742) (lf 62127843434513) (lf 3440927) (lf 14630469699))) (node (node (lf 94568470126730) (lf 63225878437907) (lf 128658297348258) (lf 3539303)) (node (lf 12282175639) (lf 1116994424628740248) (lf 139104127639725) (lf 85772107743256)) (node (lf 18144022470681) (lf 13893165191) (lf 16712007864) (lf 15436374118)) (node (lf 15637749927) (lf 1728595) (lf 3211569) (lf 136353267253326))) (node (node (lf 96217938927759) (lf 3825639445) (lf 1044962122311188646) (lf 3482023)) (node (lf 1269787) (lf 4094124077) (lf 132507057660081) (lf 136349643374616)) (node (lf 6509830169) (lf 129207314800843) (lf 1056893) (lf 15033811040)) (node (lf 8633913990596238000266) (lf 1720518) (lf 3350935) (lf 138553498501216)))) (node (node (node (node (lf 11208302727) (lf 138554706460786) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 120410617757850) (lf 3457359)) (node (lf 3422773267) (lf 1396146124410372118) (lf 1117024664621465768) (lf 3441021)) (node (lf 120407060603019) (lf 1532079) (lf 68727597867123) (lf 10940039198)) (node (lf 1859747) (lf 12322848423038629232654) (lf 3178765) (lf 12482797626))) (node (node (lf 5033517067) (lf 132503030800529) (lf 53332287299617) (lf 3408225)) (node (lf 17044108140563) (lf 3825639449) (lf 62129722712141) (lf 102264245534736)) (node (lf 17044242358287) (lf 680003) (lf 138555110105268) (lf 1425571)) (node (lf 127005338427527) (lf 12396716465226540220432) (lf 3178789) (lf 15704342595))) (node (node (lf 17043571204103) (lf 133602945179827) (lf 860261) (lf 3260777)) (node (lf 12282224791) (lf 33539064487963) (lf 138554573168812) (lf 11678187544)) (node (lf 18144022437905) (lf 1630345) (lf 1711438235534524524) (lf 16107462768)) (node (lf 1400875) (lf 12470512450370236071954) (lf 3326259) (lf 126458467762266))) (node (node (lf 113811198697611) (lf 12685058227) (lf 66528037642343) (lf 3424627)) (node (lf 50029859676187) (lf 68723570860061) (lf 132506722107568) (lf 10940022812)) (node (lf 123705863954589) (lf 128657491869899) (lf 8657969249) (lf 16107552880)) (node (lf 7315234859) (lf 1622166) (lf 3473729) (lf 16241279077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133a411c3e107ed 0x8cc35d482588c2 0xecc2198398904f 0xcec1a084689053) (w 0x6440cb846a9057 0xeac1ad83a6905b 0x20c641384f0905f 0x16ca328c6a50ca1)) (q (w 0x20d62fc88338d4a 0x11fc3fa48378282 0x1a942fc48398fda 0x20f641a83369077) (w 0x20643f884070de5 0x21060858140907f 0x1ce43d8843102d2 0x166c30148438fce))) (q (q (w 0x1802422c3390c07 0x211e2dd83390b32 0x17f4424c6910d1d 0x213611983389097) (w 0x11ca427c10b0f49 0x1a44320485188aa 0x11fc2a4468f8d1e 0x1f7c08587a890a7)) (q (w 0x215e419863c90ab 0x1a8c2b74859828a 0x1a94351485b8b3a 0x217e2b7863d10bb) (w 0x1a942f64861888e 0x183c31d85c68bdb 0x21961a188638342 0x11bc433c5970ca9)))) (q (q (q (w 0x217642e868c90d3 0x841d4486b8ade 0x21be352867090db 0x19a2438c59b0b79) (w 0x133e26785c30d16 0x1aba356c6ad0add 0x16f62de856f0b36 0x1c2a439c2f90e29)) (q (w 0xffa43ac33505f2 0x42c0a1487781aa 0x20c243dc16910f3 0x10d4395483188fe) (w 0x10e4396487d8862 0x1b1a43ec87d0fb6 0x13c243fc16902ca 0x19c419c84470a8e))) (q (q (w 0x422a3c5f90c7a 0x1762440c19d04ca 0x96c2df85d98d2a 0xae414c425b8342) (w 0x221617d83329107 0x99a443c35b07fd 0x8342b5488984fa 0x17b42fc488b8416)) (q (w 0xbec19a82e7111b 0x13e2447c57502d2 0x14c428c489189a6 0x225626984b09127) (w 0x225e19b88350289 0x3b244cc4970aa1 0x167434c489b81a6 0x227e3238644913b))))) (q (q (q (q (w 0x19dc30f48a18c02 0x22961e7844a9147 0x1882453c5830e59 0x16542f246218c8e) (w 0x179642b84448b2b 0x215e34d869d0bf5 0x17ba317c6a50c5d 0x22a62da85ef8d3a)) (q (w 0x1fda455c5830f49 0x1d3c00848ad8aee 0x22be3b580108e9f 0x42458c7530021) (w 0xf0c22547478e8e 0x22d61aa83a29167 0x49a354c6a90add 0x1782093c1290016))) (q (q (w 0x17862fc81298d4a 0x16642f348b7853a 0x16ca45cc5bb053a 0x16542db45b390de) (w 0x1d0e3a1801090df 0x1a6a45dc6770d55 0x16642dd48bd8d3a 0x1e3c15c87f48b33)) (q (w 0x17ac34b85c08b77 0x16342ed45eb8342 0xd0a2c6c5c504ba 0x1dac0d748bf8c0e) (w 0x6842c985c88ed7 0xd0c13b88628b27 0x218e29885548b93 0xfea460c3210f0d)))) (q (q (q (w 0x133c0d048c387c6 0x23162988516899f 0x1872463c4550965 0x1a74318461d8d4a) (w 0x232e1e787349193 0x155a466c57d0e71 0xd341d448cf892e 0x234e298855091a3)) (q (w 0x1fd246ac8a30b71 0x1fd246bc5790afe 0x21a46cc5830afa 0x236e1d483a3008e) (w 0x23763b9843b0e41 0x237e17d82f90e35 0x15bc19b883b0d45 0x1c42470c3091077))) (q (q (w 0x1eba471c7a905f2 0x1e12472c71705f2 0x11b2473c7010612 0x10ec3eb48e988fe) (w 0x211c0a248eb8e72 0x20042f582c6908f 0x17ae39f8010858f 0x1cca3a5c74b0021)) (q (w 0x23be39b88ed889e 0x2ea478c44f0fdd 0x10d438f42818502 0xd6c27f47538ea6) (w 0x70e0cc81c291e7 0x23d60e981d709fd 0x23de27e836109f5 0x206247cc5bd0289)))))) (q (q (q (q (q (w 0x235e46b87f10af6 0x12d247dc5970ce9 0xb5a10ac20b042a 0x19fa16bc2d90356) (w 0x1a9433d42d98d22 0x1a9626e84fa8cff 0xb5247ec3570751 0x90247fc1a9035a)) (q (w 0x215c19a490183b2 0x1a742f149038ac6 0x227433d49058cfa 0x22761ab83aa8cf7) (w 0x241e06e80d90021 0x242619a888d05d1 0x16fc485c6950b09 0x1ce2486c1a10006))) (q (q (w 0x1a7433e490f8a3e 0x244615c88128cfb 0xa487c90f0e75 0x19ca2c2c5870b0a) (w 0x147c2874587917a 0x244e09088b08ce7 0x245615b82b90ded 0xfe248bc2b90ed9)) (q (w 0x166c2f94919868a 0x11660cf84588b37 0x158c17485ed0d31 0x246e1bb83aa8be7) (w 0x247602280470971 0x12ca48fc2b90671 0x165c2ff492189a6 0x10cc21a87288b2f)))) (q (q (q (w 0x1f2c21d872c9247 0xbe448449239246 0x165c33a49098ada 0x242612989088b2f) (w 0x42492c2530a21 0x3341fc47538ea6 0x1ddc21a8720924f 0x24ae33b86649253)) (q (w 0x198a496c25305d1 0x166c17346638d3a 0x24c624784f8925f 0x13e223bc1b108ed) (w 0x1a5431349338976 0x186249ac6070c4f 0x147c3ec46198d2a 0x20404285ea926f))) (q (q (w 0x24e61bb841e8103 0x1dfa426c56d1099 0x12f42b2493b904e 0x24fe1a683fe927b) (w 0x13ba4a0c3e1083d 0x1a443294943897a 0x1a4606d83fa8ca7 0x10024a2c34d0745)) (q (w 0xa2429e494786ae 0xfea29ec5510aae 0x6a41224949815e 0x11f42ab4245848e) (w 0xb4a4a5c2af048f 0x1b74008494d84fa 0x167434c85648dbb 0xc48586068b3b))))) (q (q (q (q (w 0x94448646078686 0xa2c29f424b8496 0x10dc3f3428b8ad2 0x68c008490b8fae) (w 0x1e3421b878a8347 0x1db415b86de929f 0x19e6323867892a3 0xe8a4a9c3e107f5)) (q (w 0x12742a8495586ee 0x16362c681a092af 0x50a4acc69d0b69 0xbec0b282e91152) (w 0x15bc42e854c9153 0x110a4adc51f10bb 0x2324353495d90be 0x25862b7840f12bf))) (q (q (w 0x181a4b1c4310aea 0x11e21b8c36b06e2 0x1452303c36106b6 0x21bc0a2496588aa) (w 0xc2419a49678536 0xb8c28849698aee 0x12f425242e38956 0x25b624684fe92d7)) (q (w 0x104a318c9590c61 0x13724acc36f01fe 0x25be27f84f90422 0x103c33286770c69) (w 0x502332c36f0956 0x56436b497181fa 0xd5420049738d62 0x142c323868092eb)))) (q (q (q (w 0x209c19c49778c6e 0x191633c864492f3 0x146233cc3e10ee9 0x13aa4bdc51d0492) (w 0x144026497d8766 0x26060b186de92ff 0x15ba4c1c5bd1081 0xc4438049858d4e)) (q (w 0x262604986ba930f 0x1a6e34d869d0d4d 0x262e2af86a78ade 0x1b7a308c6110685) (w 0x1a642b0498d81de 0x26462de8140931f 0x264e31b86470d59 0x11a42b788bb0ca9))) (q (q (w 0x1b7a32ac77f08fe 0x215c2b248bb81ae 0x2656355856e90af 0x19543bd49978cee) (w 0x13ce27985508cab 0x16724ccc2fb0edd 0x15bc3b786a305f6 0x15922cec7210642)) (q (w 0x1aba34dc56f0d36 0x15bc17686a38b36 0x17a630285e89337 0x18162b7829b0d5e) (w 0x9e1fb802707f5 0x251c1ab80210755 0x1c841908998933b 0x26860698720933f))))))) (q (q (q (q (q (q (w 0x214a4d1c2cb0aad 0x194c234485390d6 0x19d64cb8674934b 0x59c390499789d6) (w 0x26a623f8468934f 0x125423a81d50aad 0x12540dd84749357 0x125630583428377)) (q (w 0x182e1d9885f0881 0x1c824d6c48d0aa1 0x241c06689819302 0x1aea39fc73f0022) (w 0xac048490782f2 0x26c6190876e935f 0x11a24d9c51d0ac5 0x42c20949b5889a))) (q (q (w 0x183e3078342936f 0x14fa4dcc44d0a29 0x26ee28a851b0506 0x1462435c86b0a9d) (w 0x72c24549bd8a66 0x1b7a0e5c46908de 0x26fe20383fb019a 0x42c07f89870edd)) (q (w 0x24d649a8342930f 0x107a31bc6470c6d 0xc8439049c1824a 0x1a8c2b749c38ede) (w 0x3fc08089c28d47 0x12c402583809387 0x1a8c17449c58966 0x245c16288ba8d47)))) (q (q (q (w 0xd1405e83fc9177 0x15bc4af841087fb 0x8a423e84fa92bf 0x27261aa83f6938f) (w 0x23e24e5c48d09f1 0x18c0a149cd80c6 0x187c1a2839c939f 0x1aac05e867707fe)) (q (w 0x187e031856f11f2 0x115a052c0a50501 0x6640e04281833e 0x115e0cf845a8383) (w 0x7d2134c19d04d1 0x66c0fb41f58336 0x7160cc81c483ef 0x99a135c19d04d5))) (q (q (w 0x6744444267833a 0x1f603e808088b7 0x121a040c19303cd 0x118c29641e788be) (w 0xd2e19d834a890f 0x12221bac33d06e9 0x117c245448988be 0x14b6231852e8917)) (q (w 0x972295c4630a55 0x65412c425d832a 0x6de0c881b684b3 0x1332268c46109a1) (w 0xcfc1ee44cd88c2 0xf7e19f83de87bb 0x6e20f2c19303c9 0xcec1a441b98322))))) (q (q (q (q (w 0x11460cb84508693 0x2102229c19708a5 0x10c4209452f8872 0x210621a887a8d57) (w 0xb1a12dc19504b5 0xcf41b842c78eca 0x21ee218895c86e3 0x151a444c57711c1)) (q (w 0x163c00145478afa 0x16462c880028b1f 0xa2c4c5890005 0x16fc0d040038b16) (w 0x16fe2e081a08b17 0x6822e0c5c30341 0x171c0d045c38b8a 0x171630483428343))) (q (q (w 0x15ba1a1c60d0685 0x1a742d7456f8d5e 0x169e33b85a68b5f 0x192a2d8c6470b61) (w 0x1a5430945c78d2a 0x172e34a85ca8c13 0x186a2e8c6950ba1 0x1a5c2c4460d8d2e)) (q (w 0x16fe34b85be8b13 0x19722e2c6970b89 0x1a2c00146138d16 0x170634585c08007) (w 0x189224ac68b0929 0x19bc32f461b8cde 0x170e33785c28c4b 0x163a1a1c66f0685)))) (q (q (q (w 0x18ec307458f8c76 0x16962fb85a48c1f 0x16422efc5f70bbd 0x66400845918bee) (w 0x69e0d380108333 0x420cfc19f0021 0x674008419b8336 0x6960d28010833b)) (q (w 0x422fbc71f0021 0x1d8c008463b8eae 0x192e3af80108c8f 0x4232ec6ff0021) (w 0x1d6c008465f8ece 0x4635c80108cdf 0x6ba004c009035d 0x3c0d7400d801a))) (q (q (w 0x6be1a08450801f 0x6ba228c34108a5 0x117422841af88ba 0x114e2bb888488a3) (w 0x21ea33bc5791061 0x270c4af45758aea 0x1a562bb87848d17 0xfea34bc2a308b5)) (q (w 0x240ce469d8156 0xbe419a46af801a 0xea237fc2c50d73 0x120c432471f80fa) (w 0x1d6e42d85f88eaf 0x50a2eec58f0bb9 0x104a3afc39f11aa 0xdbc35686371386)))))) (q (q (q (q (q (w 0xe8c02383848ec7 0xc1c2c947678752 0x21ee1eb89b89063 0x25d2442c23309dd) (w 0x215c19b48d587ae 0x25d629f851891c3 0xce24ccc31d1331 0x22d43b949b98eb6)) (q (w 0x18aa4e1c36906de 0x242f549d18b22 0x14624e9c00d001e 0x6c423c49d587ae) (w 0xb0c12d49d788fa 0x1dfc25e869a84b7 0x12344b7469b8efa 0x12ec11488e093b3))) (q (q (w 0x238624684f909fe 0xe724edc57d0f05 0xdc2030c061068e 0x104420989dd87b6) (w 0xd141cc49df886e 0x239c353856293c3 0x2796301833493c7 0xcd24f3c75b0669)) (q (w 0x14242b149e9906a 0x27864f083f693d7 0x27b625c820d09bd 0xabc45d82c51319) (w 0x27be0c58826931b 0xce24f8c0bd07fd 0x19f428549f382e6 0x1334307866a93eb)))) (q (q (q (w 0x5124fcc20713ef 0x196c0f349fb80c6 0x11c2f549fd8b7e 0x9c05485ea93ff) (w 0xbe44f34a0187f6 0x249c06a85ea9407 0x132c2648864924f 0x187e30f8720940b)) (q (w 0x1552503c3d707f5 0x165c2784a098a3a 0x25dc2074a0b8672 0x28361eb83f692ef) (w 0x28462078a0f868a 0x7fc2684a139052 0x285e2558a15894a 0xf7a508ca110731))) (q (q (w 0xdbc2074a19926a 0x25861b789609437 0x20a41a5c0170695 0x79a50ec3b30736) (w 0x141442e854903a2 0x285c3548849089e 0x171424a865b0cd2 0x198c1b7896107b2)) (q (w 0x94c3b641e7930a 0x1b7a282c3250ede 0x164430b465b81a6 0xf6c01d8a17802e) (w 0x104c414839b143a 0x23241b789610952 0x1ab431089850cc6 0xd450b4a1f8766))))) (q (q (q (q (w 0x20a41cd8a1d07b6 0x285e1d9840f0826 0x51a50ec0d307f5 0x1c84033839d0036) (w 0xf6c2068371143a 0x19340d7850b07ae 0x287c50b836b0c1e 0x1de4275854308fe)) (q (w 0x1b7c201873d0ee2 0xb642b78871080e 0x18844c288c90d52 0xecc42d86710d5a) (w 0x3dc02d81528037 0xf5c1a28411073a 0x1c840698a1d07fe 0xa342b5440d82d2))) (q (q (w 0xcdc19c82f3131a 0x8a411f823d13a6 0xeb41da84fd0d76 0x10fc206428d888a) (w 0x287409e8720881b 0x104c1cd8445027b 0x2324310889f07ae 0xdbc4c286ad12c2)) (q (w 0x285e1eb840e931b 0x188444f840d0889 0x10364c286ad1192 0x15aa50fc3d70801) (w 0x5c428e87010626 0x8f423e89d30a92 0x1aec27e84f9047e 0x212422083ad076a)))) (q (q (q (w 0x1ab4354895d113e 0x5dc36f4a218f0a 0x11041d781e69447 0x28960bb833483cf) (w 0x121427881cd0a95 0x152c23f81ae944f 0x68413882750a1a 0x1324307864d144e)) (q (w 0x100c2af85630996 0xb6442488bd11f6 0x1aa44c289950c16 0x157a513c3b30a3e) (w 0x147c5138a29897a 0x142a515c985117a 0x1dec0d78351141a 0x814278847f0a86))) (q (q (w 0x183c334864d104a 0x20963b88779092a 0xecc412836b1425 0x18844c687830806) (w 0x28ac35482d90c6e 0x1ab43bc87710e7a 0x6c20386df0766 0x1e0c4ca88fb0c16)) (q (w 0xfdc05683e88037 0x28361a8882587fe 0x134c509c9c508b2 0x5a44cf4a2b8f0a) (w 0x140c515851f0ac6 0x28ae3c18985117a 0x1332146c4d30519 0x28b62af8563040e)))))))) (q (q (q (q (q (q (q (w 0x19a414687850a3e 0x28ac22283af092a 0x1dfc1c787710ef2 0x261445e856f0c06) (w 0xa363be87830806 0x26440a1801313bd 0x604380872101fe 0x11141da86bb030e)) (q (w 0x277e39e877902aa 0x11ca266c6690999 0x1642515c351091e 0xd14084839f00ce) (w 0x1dc450e83f70e42 0xdbc20986210e7a 0xf6c1eb86ad0c6e 0x26341d7861112c2))) (q (q (w 0x101c36f89df051a 0x102c3b887790806 0x227c31b85990036 0x2882146c7830d5a) (w 0x24ca4efc78509a6 0x15242af893388fa 0x1aa442489df0a3e 0x11041d68985117a)) (q (w 0x6824efc6ad113e 0x158c13a81d1098a 0x256c30785490abe 0x25840f383d90a3e) (w 0x11041d789df0efa 0x227c42488bd051a 0x1de435686a9130a 0x1dfc3c1873d0ee2)))) (q (q (q (w 0x271c19c401b8036 0x1dbc18e89170a96 0x35c0e041e785f6 0x245e1a88472851b) (w 0x11f423f877b08aa 0x263447d877d09d6 0xffa4e3c3b3132a 0x12ec4e349df81ae)) (q (w 0x1c82510c4070dbe 0x34c208856b130e 0xfdc1ff83d70a26 0x115432a8345130f) (w 0x26144648785089a 0x1dfc1d9898d0efa 0xe3c4c6877d138a 0xecc20386df0816))) (q (q (w 0x6c3c0877f1442 0xd441ff4a218f06 0x14a4159854a945f 0x13c40e381b70342) (w 0x195423f834708d6 0x194c39e87790ef6 0x265447d86a91092 0x11544e242b38efe)) (q (w 0x193422882b31463 0x13242e2860f0b9a 0x1df44e384bb0996 0xe3c3b88779131a) (w 0x6c3c084030816 0xecc3c184070dbe 0xf7a159ca210efe 0xd0c39081050c52))))) (q (q (q (q (w 0x23241d78a1d0826 0x25844c2898d07ae 0x26363b8877906de 0x16724e3c4551455) (w 0x2841ef4a2182d2 0xe444b186ab07bf 0x18a4326845108d2 0x11141d783430c1e)) (q (w 0x227c2af85431442 0x1ab432988c9117a 0x1dc43bc86a9130a 0x1dec26987850976) (w 0x1b7c4c6877d138e 0x28863c08403080e 0x28ce1ae835b09f1 0x1e1420589c5130e))) (q (q (w 0x1e041c789851192 0x101c36f898d0efa 0x6c1598a210806 0x34c1ff49878f06) (w 0x28cc0b48721146b 0x28e618381a0946f 0x11ac19c83370392 0x1dec4e9845104da)) (q (w 0x11f424d864d047a 0x183c35d89c70452 0xebc1da84fd09f2 0x227c51b8445075a) (w 0x1aa435686030ca6 0x1cf43b887790ade 0x1b7c4c6877d0f02 0xacc5108403080e)))) (q (q (q (w 0xace4c387830036 0x103a24dc2290671 0xe621efc6ab07be 0x182a1a5c39b0696) (w 0x120c51c439b8566 0xf7c228839108d2 0xd0c30786290c9a 0x11042948527075e)) (q (w 0x22f444f855f0aca 0x261435686531192 0x271c3c2877b0d52 0x1dc43bc84a109a6) (w 0xe4625d87810e7a 0x119c36f813d073d 0x1524515877b02ee 0x11341d78a1907da))) (q (q (w 0x104c25284410142 0x23243318621113e 0x1ab44ae83d71092 0xdbc4b086a9130a) (w 0x1de425d83910efa 0xc944a8413d8ee2 0x11f4390854f146e 0xeb43c184f902d2)) (q (w 0x2574424889f0882 0x1dfc09e86a90d5a 0x1e0c00d82b30736 0x4f622a89ba8037) (w 0x12c2159c0d302a5 0x8a441d439188aa 0xf7e1a884788737 0x9b418282c30341)))))) (q (q (q (q (q (w 0x8fc4e983370672 0x8f439e87790452 0x46c2f5426d8d76 0x25461eb85148d57) (w 0x143428580a307b9 0x37406a8980930f 0xf8c2f5473f8e7e 0x26361a283fe9303)) (q (w 0x158a309c6130cd1 0x261445e885d065a 0x25bc23883f6865b 0x10ba334c3e1138e) (w 0x21761be8941023e 0x19a414083fb0e7e 0x147c3c083e10a2a 0x10f42ad832d0a3a))) (q (q (w 0x227c22083ad12ba 0x5744d0432d8d5a 0x26860b887008cd3 0xd441fb4a21884a) (w 0xcb45108784946f 0x1e0c305877f12ba 0x17ca196c01b0eea 0x1c043b782ff04a6)) (q (w 0x107c07b811f024a 0x17ac06b837d0eda 0x1b7c4df83fb004e 0x261a2f9c51f080e) (w 0x189c0d78a2d0cf6 0x183c45f864d0cd6 0xf4c0b386ba8cd7 0x34c1b384450e42)))) (q (q (q (w 0x7043408031113e 0xffc23c850b01ae 0xd44247844d10ee 0xf5c33583af1456) (w 0x1dc43bc84a10be6 0x101c36f87750806 0xc6232851f09c2 0x15bc301851f03cd)) (q (w 0xd2c21f86a91092 0x185431389870946 0x12ec26185c5117e 0x22f4310855f0ac6) (w 0x1aa44c286ad05b2 0x1de423280310efa 0x1e0428f84030ee2 0x12c420b85f28063))) (q (q (w 0x79e28f855f0976 0x113c2618935130d 0x22f42af81e70efa 0x1164354898505b2) (w 0x1e0428f80310ef6 0x100c3ba87710ef2 0x28dc14089ba8063 0x26fc01385eb10ba)) (q (w 0x10f42ad803107c2 0x1e0c196801b0eea 0x11e40e9828c8063 0x123c47b887707fe) (w 0xfe20e9c4d306a2 0xdf420b8a33124e 0x134c0e984590962 0x261c05189d083a7))))) (q (q (q (q (w 0x150c0da850b0a1a 0x1db4234846f0066 0x9c06b83450bd6 0x1dc44df83fb07ee) (w 0x101c36f84030e7a 0xdb426384a483cf 0x16442c286110b16 0x17ac12a81b30066)) (q (w 0xffc06b80d50eda 0x11a42358345068e 0x142c28885430a46 0x1de40f383d707c6) (w 0x1dd4201873d0ee2 0x1dec22784070dbe 0xb643318a2b051b 0x115c35489850ca6))) (q (q (w 0x1b7c3c081d30efa 0x1dd43c1832d080e 0x74e01887850036 0x180c280858f04d9) (w 0x159c07c806300ce 0x14544c888f90ade 0x2244019828102ba 0x17ac39083510e02)) (q (w 0x109405e835b06ba 0xfec1fb8027143a 0x1e140e983e1137e 0x1dd439e87710062) (w 0xcb420386df0036 0x19a41ff40318f06 0x74e21283510e02 0x9b63c184070dbe)))) (q (q (q (w 0xdf4414873f1319 0x13ac25d84b106d2 0x9b43bd845908fe 0x1de42508a270f0a) (w 0x6c3ba873d0ee2 0x23ec3108783065a 0x1ab444f8445132a 0x1e04018877f0766)) (q (w 0xd1e28f8a2884db 0x34c1a5c1690e41 0x6c0e98774898f 0x111419684070dbe) (w 0x1e141d986ad113e 0x1e04136877d068e 0xc43bf8985117a 0x9b43be828d0f06))) (q (q (w 0x1e0c196801b0f02 0x198c35482d90ca6 0x47c4a041d3930a 0x5741b4870104db) (w 0x1cfc1a287211052 0xf841fd83f7143a 0x188444f844503a6 0xc43bf83b30d5a)) (q (w 0x101c36f801b0eea 0x11d200dc783065a 0xffa018c47b06ba 0x28cc1fb41d386b2) (w 0xcb62f28140851b 0x2712146c4d30519 0x144c2b543598a26 0x17ce2fc83388bcb))))))) (q (q (q (q (q (q (w 0x189e06a80cd0bd5 0x114a2f2c5e51389 0x20ea334c2310586 0xda450b466b85f6) (w 0x20a625d85008d03 0x1df2493c5450ac5 0x1dec2778851097a 0xd841ad8677104e)) (q (w 0xcca49ac3ad07a2 0x149c50282c30462 0x26362b285630a52 0x26fe1d884c909d5) (w 0x6c3bb842313c5 0x1e0c3c287810a3e 0x278e1ad882493a3 0x157c114847d1051))) (q (q (w 0x212445e83390a96 0x15bc35489850c06 0x10b40c486df058a 0x1ddc45281550892) (w 0x1e143c0851f0036 0x12ec50948298f06 0x22f41a3855f0efa 0x2744414877f130a)) (q (w 0x1e0c1c787810a3e 0x19d449a48298f0a 0x1e0c452877f0896 0x6c3bb88290f0a) (w 0x22ec3ad89688ceb 0xf8421183fb0e02 0x55441487850f06 0x1d6e00d87770cea)))) (q (q (q (w 0x30c19a89990ed9 0xb142b788f90c06 0x22ee247896e9053 0x20a249ac0bd140d) (w 0x1aec36f872100c6 0x10b40c5818902fe 0x5543c287830eb6 0x19d600d87770cea)) (q (w 0x112a3adc3d70a1d 0x1ddc33a842113c6 0x123c22c48298036 0x25a62698891138a) (w 0x1dd421387630e01 0x19d400d87770842 0xf6c060837093a3 0x1044209814107b2))) (q (q (w 0x63439086df01fe 0x55439e8779030a 0xedc11984f086e3 0x11fc1b886bb07b7) (w 0x18dc47d8a0d0ef6 0x1dfc35689950b32 0x1dd44e8877d12d2 0x109c21084490e02)) (q (w 0x1ddc33a838f1052 0x20a63c187810036 0x274600d88a50eed 0x1df442886770ef5) (w 0xd841e8835b0ec6 0x1c043c1844b075a 0x20a42108775084e 0x23ec33a801b0eee))))) (q (q (q (q (w 0x19de4e8877f132a 0xb1419a82f91361 0x5543c181830dbe 0x15bc30184270e02) (w 0x19d400d87770cee 0x264449a84108ec7 0x23243b1872101fe 0x109c3808155130a)) (q (w 0x1ddc33b84210eea 0xcd200dc6750036 0x19d62aa899f055e 0x94c25981df05cd) (w 0x16743b7876d0976 0x1c844cf8321064a 0x14f233bc9850bde 0x27b425847638926))) (q (q (w 0x26c628e85529053 0x22f419a8563055e 0x1114324863f0c06 0x202470c8e1075a) (w 0x74a4e8c5c10ba6 0x12344704a1381ba 0x285e22c867691c3 0x285a510c85f0889)) (q (w 0x1e0400d87850ec6 0x289e0ec8556942f 0xecc3bf84971121 0x5c42224a29875a) (w 0x1c04356889f1452 0x1ddc00d8a17084a 0xa40e04a178eea 0x141619085048053)))) (q (q (q (w 0xa623a802908e5 0x13ec014823f0d75 0x12ec24688e102f2 0x267c192859d0d36) (w 0x16763c2801b0e42 0x14742b786030ce9 0x261445e899f0ac6 0x5dc32d81528ceb)) (q (w 0xe0c023867502aa 0x144407b83d7083e 0xc84282876f05d2 0x1c8400d838f133e) (w 0x17bc35482d9089e 0x16743be877b130a 0x26ac014459d8f0a 0xa600d8493064a))) (q (q (w 0x147419a82af0aa9 0x1dbc28682f902e2 0x1aa416c83210a0a 0x140232dc56f0c06) (w 0x155c2b382af0936 0xecc3bf84970aa2 0x227c00d8445075a 0x23862b786030d5a)) (q (w 0xa43bd844f0cb5 0x115c2ce84250e02 0x1e0400d8a170efa 0xa63ba87210eee) (w 0x11ca2cec1690889 0x124c48b465b8926 0x267e246853c922f 0x6c50bc4970a79)))))) (q (q (q (q (q (w 0xda420b89e09453 0x1ab444f859c93c3 0x28a43bf83b30b3b 0x28b601487771453) (w 0x23da51cc1d913a5 0x238251dc2af0936 0x28b4212870102ba 0xa601487770eea)) (q (w 0xcd2470c98107ed 0xbec19b498185f6 0x27c0328584945b 0xab251ec8f91322) (w 0x13ac3bf4a3f8492 0x2622520c47d092e 0x7cc02d806300ae 0x12dc114814503d6))) (q (q (w 0xffc25d84f1017a 0xd941b08a410efe 0x6c23e849706ba 0x1c04413888883d7) (w 0x7ce0aa817f030a 0x1dfa25bc3610a79 0x12dc50b844b03e6 0x6c01487210f0a)) (q (w 0x2224273856483e7 0x55442d86990612 0x7ac4b8876e904f 0x209c1ff89e1017a) (w 0x112c1ae877f02aa 0x1e1425b853d142e 0x19c422c84230e02 0x1ab4310859910b6)))) (q (q (q (w 0x6c01487750ec6 0x17440f241eb83e6 0x29022e8c58b03e7 0x112c3bf8827097a) (w 0x1df425b853d142e 0x19c421187010f0a 0x6c014877510b6 0xb6428541eb83d6)) (q (w 0x10840f547638d52 0x211a014c7750052 0xf5c50e41eb80c6 0x11340bb85110dbe) (w 0x1c8433b85050cea 0x6c3c086a905b2 0x2832282c7850eee 0x141233ac0290816))) (q (q (w 0x28ea282c7771452 0x1aec0bc84451142 0x13e42ab83ad07a6 0x6c3bb84d3091a) (w 0x5dc20686de8cef 0x18f422281550c16 0x1dfc1d9802910b6 0x10363bb85050cee)) (q (w 0x134c24c8a2709f5 0x19de26989c48c17 0x14dc4e982d11445 0x13ac23e85510aae) (w 0x11144e284bb09ae 0x19dc3bf83b30c7a 0x19c41c7840b08b2 0x1414206802910b6))))) (q (q (q (q (w 0x902206c01b0eee 0xd7441245058412 0xa4205853d104f 0x102c41348898036) (w 0xf3c44848278052 0x1c041b889789143 0x278c225842702aa 0x1ab42fc85990c6e)) (q (w 0x1e04014840b10b6 0x1dfc00d8557055e 0x103444488271142 0xc4c18a89d286e3) (w 0x209e1a28824881b 0x7fc0e5861309a1 0x1294255838b09c6 0x194c331839908d2))) (q (q (w 0x1ab435489850c42 0x19d43bd844f104e 0x1df41b788890ab6 0x6c2a0877906e2) (w 0xa63c080290816 0x13fa0e5c3d913b9 0xb643544371875a 0x19d61d684fc8c27)) (q (w 0x240a413c35d07ed 0xb3436f81771332 0xf844134889855e 0x26261f3851a92f3) (w 0x26824ccc4bb0ad5 0x30c0a0440d881a 0xa8c302876c9343 0x2776205842893a7)))) (q (q (q (w 0x22fa511c4970efd 0x1c8420281b5147a 0x1b7c14d829d075e 0x1db4221844501b2) (w 0x1cfc2f586270ef6 0x1de442e8a371112 0x16543c2873d0ee2 0xfec05e80270d52)) (q (w 0xabc2a8851d07c2 0x27743ba89790aae 0xa43bb885b0c7a 0x9244e948898036) (w 0x22241a882810a36 0x2f44bc8557055e 0x6c1f083f707f6 0x222601489dd0eea))) (q (q (w 0x13e427f84d51471 0x13ac206899893a7 0x103631e8671088a 0x255c3bb83b310b6) (w 0xa4298855108fa 0x15aa4ccc01b1112 0x266451149dd89b2 0xa444485310aa2)) (q (w 0x27bc21648898036 0x216c33884f10896 0x22241b0847d0816 0x27be41187749333) (w 0x2666014835d1332 0x288e225818b0859 0x1aec44483610816 0xd744f78999076e))))))))) (q (q (q (q (q (q (q (q (w 0xd641fb49998052 0x115448b4359871e 0x157c25d835893df 0xa428e885b0d32) (w 0x5540bf861e86b3 0x288c225842d0d76 0x12f43be835906b6 0x147442d86990abe)) (q (w 0x6c44489990aa2 0x239c48143598f0a 0x1c0417f876e8c3f 0x107c2118a01024a) (w 0x18842b183e113c2 0xd6442d86ad0d32 0x26642a8851d0f0a 0xd6600d80291112))) (q (q (w 0x112c0aa818b0c3d 0xd641d683b70d76 0xabc2a8851d0f0a 0x6c44489990aae) (w 0x14cc4e9896e86b3 0xf3c24b85510aae 0x222401483590efe 0xf5c34543598036)) (q (w 0x1dd42138701104e 0xa429885510842 0x6e1ac88890036 0x7d2014c35508e5) (w 0x113c2344359841a 0xe8c45a83450ef6 0x8d42df85d68c3f 0xd5c43683fe846b)))) (q (q (q (w 0x1a2e1a683f68baf 0xd34412476f87ae 0x222600d877310db 0x1bc2f548e78816) (w 0x18641ba499980ea 0x21642224619917e 0x54435d872102ce 0xeac1d6805b1332)) (q (w 0x6c3b983770746 0x115c48b4859817a 0xd541f183ff10b2 0x1ddc00d87731392) (w 0x107a4e9c8e70eea 0x17ac0fa83e305de 0xbbe2eb83a7008a 0x12dc2b383610aa1))) (q (q (w 0x12c425c820d05de 0xd1447042ef86ee 0x113c30f846906f2 0x1dbc285461f8bae) (w 0x187c23e85510a3a 0x1dbe3c0877d089e 0x1db401982550b21 0x35c39f86170a22)) (q (w 0xfdc1ff834907ae 0x11a42358345003a 0x281a30bc73d0ee2 0x154428e850b098e) (w 0x5dc36f861708fa 0xeb43b744c7888a 0x18f432982d9098e 0x1df4227885b0d52))))) (q (q (q (q (w 0x1dd400d877305de 0x274c3bd84590f02 0xea2177c77711ce 0xd5445a85d713fe) (w 0x186601e8618898f 0xffa3b7c1450e41 0x27241aa84c7015a 0x238600d8773098f)) (q (w 0x16c05e81510edd 0x239e39f83fe8edf 0x2512022c045074d 0xf8c42c49d386ee) (w 0x274c1a6888707ee 0x22243bb801b0ee6 0xa41b088e090b3 0x6c3b9885908ae))) (q (q (w 0x238628f85628053 0x287a4e9c68f0885 0xda4023840f0e7e 0x1cfe1a683a30752) (w 0xd341d1837911cd 0x6c3b9895d11cf 0x142c2a1861e93c3 0x102c4f081e707ae)) (q (w 0x113c00d87731112 0x1dec35482d90ca6 0x269a0f3c7810f06 0xf341eb86bb143a) (w 0x11fc2a1877f0a16 0x111420386df0c2e 0x1dcc0f383ad0882 0x216c31e844f0036)))) (q (q (q (w 0x1dec35482d90ca6 0xa43be87810f06 0xa6177877710b2 0x79e11682310b25) (w 0xbbe24181b308d5 0x185e4cc8369074d 0x18dc39f88e70ee9 0x110c00d87730d5a)) (q (w 0x1ddc42f8441075a 0x164c33084888883 0x13ac27781cf0402 0xeb4263448984f6) (w 0x1cf43bc84650912 0x157c2b2864311f6 0x122625e863f117a 0x187e30786870a55))) (q (q (w 0x270c3b788d5081d 0x18bc32488710752 0x221a31fc3550c7a 0x103c1b483ab0ede) (w 0x18bc32488710c7e 0xf5c33c83550c7a 0xf1c35d462f9392 0x18bc31fc179098e)) (q (w 0x1aac217462f8eee 0xddc4ce841f10ba 0x27bc3be464387c2 0x1e143bf87830912) (w 0x1112244c01b0ee6 0x18fe26383ad0c7e 0x122600d87730912 0x187a33cca070821)))))) (q (q (q (q (q (w 0xe9a30fc27b07de 0x26642f586ab86f6 0x1a461f286908edf 0xef42eb876f0d75) (w 0x187c2af4859875a 0xf1c39f461f8aca 0xf9442c8445120e 0x1dd435686370d16)) (q (w 0x1ddc00d87730c86 0x190e42f877f0052 0x1a1424082010b85 0xee429584eb09de) (w 0x157c30f83ef04f6 0x216c34d86710d32 0x1dec321877d097a 0x1dc43bc87850912))) (q (q (w 0xa428187770e7a 0xca2240c4410efe 0x1e428c888104c6 0x1aec1eb899900ea) (w 0x103431b83bd081e 0x6c3b9885b0d5a 0xda41bb837b0eea 0xd741b083a30752)) (q (w 0x1dfc3bb801b0ee6 0x14c42a8847d12ae 0x98e3c180290902 0x6c3b9862f0c7d) (w 0x98c3be80290eee 0x105c20787748913 0x1aec4cc83a506d2 0x1ab42068637077a)))) (q (q (q (w 0x1dfc00d877310b6 0x145c05883d70a62 0xa041ae83610a2a 0x255c23e82630912) (w 0x1e0c24085310aa2 0x1c82131c0290eee 0xffc1d680d30b3a 0x101c36f8355098e)) (q (w 0x1862206c01b0ee6 0x13ac208840f0712 0x216c35686710c6e 0xf841f2877510b2) (w 0x1de4250868b07ae 0x11fc00d87730ee2 0xd2e50e834a8903 0x1954235801d0691))) (q (q (w 0xd2c1eb840f0946 0x13ac25f85c50c2a 0x11fc3b88779088a 0x19c431e877f0ef6) (w 0x194c356863710b6 0x1a21a5c01b0d52 0xcc2368145036a 0x189c1a287210eda)) (q (w 0xfdc50e80bd01ae 0x185c207448987f6 0x169424483d707ca 0xef41dc86bb0c22) (w 0x1de41a583ad087e 0x12043be847f0ee2 0x16643bf84030ef6 0x1aa432986ad0c6e))))) (q (q (q (q (w 0x6c3b984070dbe 0xd34411434b881a 0x10341a58774881b 0x6c3b9844104c6) (w 0x25ba131c0290eee 0xf144a2434b892e 0xfea220c369087f 0x76427f448187ca)) (q (w 0x128e29888988913 0xe8a263c34d0ecd 0xd342eb83a913fe 0x1dcc34583e5078a) (w 0x9fc133459d8036 0x18561b483aa8b4b 0xa6131859d0051 0x1542131c4d311ed))) (q (q (w 0x11f44b7459d8926 0x18660f184aa8c2f 0xd541ff80ad1391 0x1dbc4cc88fc8c4f) (w 0x18fe16885568c5f 0xce21a7c34f0cb5 0x17e4223854f09d2 0x1aa442d889f1092)) (q (w 0x191427844478d5a 0x19561bc85ea8c87 0x196e00d88b30ee5 0xfda34dc0290316) (w 0x3b235dc34d07ca 0x196c014473d819a 0x1cfe281886c8cb7 0x1dbe1a685d711b5)))) (q (q (q (w 0xa41e1865b02fe 0x196e34d801b0ee6 0xd3435d871f0edd 0x196e32d842c8d37) (w 0xe8c38fc41707ed 0x1dcc1e1876f869a 0x196e32d80290036 0x222435d862f0d35)) (q (w 0xa400d87730786 0x6c3b983c3098e 0xa432d84210052 0xa629b85548037) (w 0x6a317c5830eed 0x16043bf465b8d2a 0x159c2a846958036 0x1de624b84f90d37))) (q (q (w 0x1a5432d801b13b6 0x6c3178695079e 0x18be2cd82ea8037 0x152a32dc1010821) (w 0x6b426f46958b76 0x2b40cc477b8a7e 0xd5c1ff4025804a 0xe341f885c88efb)) (q (w 0x4c409781cd0406 0x44e08987428263 0x107a101c4bd0f29 0x4841f184010742) (w 0xe86162879a871b 0xeaa1f8c2ff0ac9 0x10064a38357083a 0x44a20ec4851409))))))) (q (q (q (q (q (q (w 0x41c2c84113822a 0xc0c19a45c98206 0x9e42b1477f8582 0x163a42cc303066a) (w 0xcd242ec1050212 0x1d0a42fc2f5057e 0x1a82444c00f001a 0x87423c4845908a)) (q (w 0x222600488889133 0x19d246ac07f0755 0x160c35646758976 0x7160eb81c491b7) (w 0xe461c8845513d9 0x22063a188811311 0x248a43dc87b12d5 0x1d41d448e78efa))) (q (q (w 0x94c28648fd86ae 0x24a603f8928920f 0x9a2473c02111cd 0x24a43a942698506) (w 0x13ba3a9c3ab11ce 0x241414e48e78976 0x147415789298a16 0xffa4a3c5510aae)) (q (w 0x23da4c4c3f7004a 0x1a2c491499d846e 0x105c1a68752934f 0x248c43e89a707c6) (w 0x21f645b83388ea7 0x99a491c0ab0339 0x269e28d85150506 0x146a45bc8b70669)))) (q (q (q (w 0xa0c28d49c387c2 0x146a141c3e10a2a 0x27861f0828304ce 0x22de2b68915116d) (w 0x1d4a43ec2b710f9 0x75c0e049ed864e 0xffa4ffc47308f6 0x27b43ba4a0186aa)) (q (w 0xbe40b78336940f 0x289e0b9884c9447 0x27b450384310eed 0x244e0918912940f) (w 0x155a514c9ed0eed 0xd444ff4a3986c2 0x12e41ac84b09477 0x10cc4f6877286b3))) (q (q (w 0x36436e4a3d9452 0x290e1aa847a9483 0x1d4a03ec07d0ea5 0x1f451e415182a2) (w 0x1d4c51e8a07071a 0x2ec077407d82a2 0x54615782b70dba 0x191c0a881711211)) (q (w 0x19740cf81a713c2 0x1dca0a8c7430e8e 0x10cc4f681510802 0x3dc19083251452) (w 0x281c0a98123022e 0x11ba0a8c75300fa 0xde4417438d868a 0x1dcc06e85eb0803))))) (q (q (q (q (w 0x281c4f6875302a2 0x54603e8a290866 0x54409080d902a5 0x1f6503875300fa) (w 0x1d4a090c44f0a15 0x143a0a8c07d0296 0x94c14c446f8cfa 0x20bc1f186548a1f)) (q (w 0x10c43be877507f6 0x5464f681510eee 0x17ae1a0845d1219 0xffa32ac2fb0e8d) (w 0x54451e477786ba 0x255c14282d282a3 0x221c26349098aaa 0x1d4c0a6815093db))) (q (q (w 0x123423a407d80fa 0x1f9428f87e882a3 0x281e227850c8ea7 0x15aa514c49709f1) (w 0x9f435784d7061e 0x2c42aa895708b6 0x28f629885170a2a 0x13c2522c8dd0035)) (q (w 0xf8428a4a47876e 0x1ca407e87089493 0x3f438a4a4b8f42 0x21fa526c7ad0e6a) (w 0x206a527c155012e 0x294e2bb8a518b02 0x15ba4bec57f12f9 0x1d1a497c2fb125e)))) (q (q (q (w 0x2956007800d0012 0x17da20cc41907d1 0x295e0078009001a 0xb524e9c9d30a99) (w 0xa860ea827d0542 0x3b216ac45508e9 0x13644ce402d805a 0xed41de87d2933b)) (q (w 0x1f9c20386e894b3 0x29761e784fe94b7 0xe6252fc4d309f5 0xe0c20f4a6186de) (w 0x107e49b87d48707 0x298e36a851f0da1 0x1e4a532c5310ad5 0x7bc25c4a67889e))) (q (q (w 0x275628e89d494d3 0x38a26dc4db0ad5 0x17da535c3fb004e 0x157a039c07300da) (w 0x76427d4a6d8ae6 0x1bc03a85f694df 0x29c61d9844480eb 0x3b2539c47f09d9)) (q (w 0xf3c45d4a75805e 0x29de304858a9177 0x15aa53cc48d09f5 0x1442186c537061a) (w 0x125c27f4a7b85b2 0x29fe29b855094fb 0x13cc53e84f50aa1 0x1562186c537061a)))))) (q (q (q (q (q (w 0x13e427f856703b2 0x13ce27088cb0932 0x255c2ab856714dd 0x184c28644f58932) (w 0xc3427a8a568c27 0x94c4778612861b 0xb2c23a87230e62 0x182c2ab845703aa)) (q (w 0x14c439b851d0932 0x1f42c1830d0e4a 0x1cb20eac957087a 0x15aa0eac1d509e6) (w 0x125c53f42cb89a6 0x1caa0eac1d514ae 0xdbc209430d86de 0x15cc25e899689e7))) (q (q (w 0x184e058869c89eb 0x1a761f3837d0bed 0x295c26b888b118d 0x28f428b825f0376) (w 0xe420ddc4550a62 0x97c28b8535091e 0x7c40f689ff14ae 0x11ec0eb80050096)) (q (w 0x26241a8885108aa 0x97e1a8845508f6 0x8a41db80930d69 0x216c33884ed09d6) (w 0x1043958729086e 0x17dc34e891d06f6 0x14d428a8721037e 0x295c2bc836106ca)))) (q (q (q (w 0x134c26b87390e6a 0x11ec0eb847d0376 0x12ec25c835110a2 0x6ee22a825f0966) (w 0x6b40de831f04cd 0x11ec29f85170e42 0x6ec26f81ad06a2 0x124c22a825f0966)) (q (w 0x2144247835110a2 0x124c4dd41bb86a2 0x2c41308a5709ae 0xd44428847b03ae) (w 0x6ec22a825f0966 0x295c26b853e8377 0x6b429a84de837f 0x6ec28b8493037e))) (q (q (w 0x75c12f84b3138e 0x11541a8885108f6 0x6fe15583fe8377 0xe9a12fc377074d) (w 0xc6a130c3cb00f6 0x22b2155c319035a 0xadc4dc43198b06 0x265218dc1770b06)) (q (w 0x1cda26fc44f10d2 0x126435241bb8376 0x14d60ab89a089db 0x1a761fb835d0aad) (w 0x21fc35a81790e59 0x21a605b80f48d4b 0x3b4142814f0271 0x1d0a0a7c0b710d2))))) (q (q (q (q (w 0x1062067c0cb019e 0x1ec4cc40af815e 0x1d603c80748833 0x28b2067c0d1019d) (w 0x10e44db40d18aee 0x222e2b9894290ff 0x28a2357c00f0d5d 0x15c447048ad878a)) (q (w 0x23862b9893c9197 0x273a49ec43712b1 0x10e443c49438876 0x1dfe2b8877e90f3) (w 0x17aa46dc43511b5 0x15fc53845eb832e 0x265e2c18a2492b3 0x13b24ccc33f1431))) (q (q (w 0x15e442941a98352 0x53e0bd814e89db 0x1992429c57112b5 0x15dc4814665886e) (w 0x256e2308a049207 0x216220ec45f0839 0x117c3ab48598aee 0x26862b989be8eaf)) (q (w 0xd1a219c43312b1 0x10dc4b043478af2 0x19ae2bb866a92b3 0x20ea497c577125d) (w 0x168c034496185f2 0x14fc28b45a38006 0x26fe11d8a5c936f 0x240a130c37704c1)))) (q (q (q (w 0x27fe3d989cf8612 0x20ba502c44f08d5 0x11fc4104a1986ee 0x12c0fa4a25901a) (w 0x6da0fac4b30962 0xedc3e54a2d8b9a 0x1fc2fb4a6f8d8e 0x35c36c4a718106)) (q (w 0x202423f881c94ff 0x2a061b784aa9013 0x67a541c53b13b9 0x2a16004800d001e) (w 0x205a543c00f0331 0x1742544c81b0a3e 0x170c2fa4a8b83f6 0x2a3623f854a8beb))) (q (q (w 0x1642013c3e1004d 0x270207cc0fb01f2 0x26cc2aa40fb86fa 0x23842c3888a9367) (w 0x222e47d888a8b0f 0x14324e0c1e70c21 0x16fc5164a8f8cfa 0x15c435388ca9523)) (q (w 0x10444ea85629527 0x1ab442d86370d32 0x2a56129829a93ab 0x126024804b1281) (w 0x24fa54bc3c300f9 0x1f454cc44b0296 0x1dbc37484390db2 0xea40a483fe9537)))))))) (q (q (q (q (q (q (q (w 0x1f41e18a9a953b 0x2a7e19386de9537 0x2a6c373843b0db2 0x290606e8a409537) (w 0x16f603185bd10f1 0x2a8600780090335 0x3c00680090e95 0x2a9607e870a9547)) (q (w 0x26c2553c14310f2 0xdbc3ed49b188fa 0x42c5524aa98f96 0x2aae2bd8a20954b) (w 0x1b8c2bd840712b9 0x22c2556c07d0f4a 0x3e006800f0012 0x2abe080810b0df5))) (q (q (w 0x2ac621b84390e51 0x1b1a559c0ff0e09 0x208a55ac15f02c6 0x10ec3af4ab786b6) (w 0x2ae62b989948ebf 0x2aee15b81610669 0x38a55ec2790341 0x2c00282cf0592)) (q (w 0xc6429b88d88593 0x114c5288332957f 0x114c2bb885694a3 0x2b060ec824290af) (w 0x2b0e2c0857d1031 0x2a8a4dcc2b91371 0x112a168c2cf05a2 0xb144cb4ac58306)))) (q (q (q (w 0x20c61818830932f 0x14ac563c1e70d11 0xdf425c4ac984f2 0x2b3600c81b89597) (w 0xea2567c07b04bd 0x172c0dc4ad180b6 0x24ac2534ad38b16 0x2b5e1bc83a695ab)) (q (w 0x19aa56cc1070b09 0x12342a94adb8452 0x13362e084cc8aa7 0x279a2e0c62f0add) (w 0x112a317c43502d2 0xf442254add8796 0x15cc1de844495bf 0x2b8e063858495c3))) (q (q (w 0x297a572c1df044d 0xee44e044918922 0x2b9e02d8ae49383 0x162a296c3ed0a59) (w 0x14743ad4ae98b96 0x2bae24b8a5c8eb7 0x2bb62fc85ed1259 0x2bbe24b869b11ed)) (q (w 0x11aa578c5791519 0x40c56c448b8916 0x2b8a579c58b15b3 0x14b42884ae3818a) (w 0x1a240d7852d8a1a 0x171e2c585930b8e 0x143257ac6071261 0x19340d081af0a46))))) (q (q (q (q (w 0x2be648e882e95ef 0x82610482110969 0xa1614482850ad5 0x121a498c3d31261) (w 0x121e2a5854f07de 0x13fa2a7c38909a1 0x122a57dc48f07a6 0x222c2ff4afd8cc2)) (q (w 0x2bfe15c87029117 0x4422eec5dd04b9 0x1772001c0030b56 0xce2088c195013e) (w 0x177615a85ab845e 0x9c4185c5f50615 0x2c06158858a8beb 0x2c0e03280670005))) (q (q (w 0x296436183b30d9d 0x24541d086e094b3 0x2456157849a8743 0x1552550c00d1541) (w 0x1aba582c537059e 0x1af2583c23d047e 0xdc2584c6d30572 0x19144be437188fa)) (q (w 0x190c21946458866 0xc2440d46438766 0x3fc3f14b0b8e2a 0x16143334b0d8e2a) (w 0x1edc4ac87be961f 0x9243514b11867e 0x1f2408087088493 0x1c8c15c89e69627)))) (q (q (q (w 0x12342ab4b158e72 0x158c1c589f8962f 0xe1c20949f98abe 0x2c664c28a211192) (w 0x1e1a1cdc2f30735 0x16a40644b1b8216 0x16a617c86b28193 0x2c7626b831514c9)) (q (w 0x1d7a077c0b701dd 0x126a3afc33b067a 0x4644584b1f8bf2 0x1440484119823a) (w 0xf0631183c0823b 0x1e5a311c2530d45 0x5e43594b218866 0x72c2084b2382e2))) (q (q (w 0x14cc2aa41cb8826 0xdc2c74b25859e 0x1f4425e87d2964f 0x2bfe57f87189653) (w 0x2cae3c582b90fad 0x2cb618a831314a9 0x2582597c1710e11 0x21924b0c58302e2)) (q (w 0x2cc63ae87fd0f82 0x436086810f0b1d 0x43e3d5893d0e09 0x1ea43d68a8d0f61) (w 0x1ecc43c873a927b 0x5760ae89709667 0x2cd635f80fd0d65 0x2cde0b481770db1)))))) (q (q (q (q (q (w 0x2ce637384070fad 0x208259dc4070f61 0x1b8a59ec6f9080e 0xecc41f4b3b9676) (w 0x10f422184451672 0x59c0ba86d89673 0x1ad40b186b082eb 0x2ca42b2417582ea)) (q (w 0xddc1ac4b3f8fb2 0x2d0e35788c49683 0x21820fac4d303e9 0x2ccc3f44b458766) (w 0x1ecc08587e89667 0x206c4298816968f 0x245434b499032 0x11fc4354009801a))) (q (q (w 0x1c1407f87a2950f 0x9b61be826c9697 0x2d364b8852f0e15 0x12e25a7c4bd1315) (w 0xef438a4b518336 0x23843f14b538d66 0x2d5e10b805696ab 0x2902042c08514e1)) (q (w 0xc445964a4181a6 0x298621b8a608623 0x5721edc58107b5 0x15e4539415d886a) (w 0x10c62188ae094e3 0x1742539c1ad1505 0x64c54545d18326 0x27de23089f69507)))) (q (q (q (w 0x2b7a266c4610999 0x10d41964a8b830e 0x10d62c1862e865b 0x2632125c1950495) (w 0x10dc279462f8b02 0x215e17d885689e7 0x26e2321c57f0c85 0x10dc0e5498d8afa)) (q (w 0x16f621b85bc8397 0x1fba4dcc20d1541 0x214c5124ae1897a 0x57c3594b2d90d6) (w 0x25ce4b986d896b3 0x2d664b9815716b1 0x20264358b2d1011 0x2d2226ec4dd11ed))) (q (q (w 0xd144f848099012 0xeb456b866e965b 0x291c27884bd1652 0x112a523c47f14e2) (w 0x29b256bc42d156e 0x3f41744a6d92b6 0x16ce2d989429653 0x25cc37d816b0d69)) (q (w 0x2a94395497396b2 0x36c4614b49955e 0x2d6e0bb86e296b3 0x1eb437982fb132d) (w 0xc8c00d49979036 0x2d7e1bb882896bb 0x2d863d089830f91 0x2522355c06f0d55))))) (q (q (q (q (w 0x14bc52d49498152 0x2f406b86d91676 0x2b1e563848696c7 0x29fa565c1f11595) (w 0x4e253fc0bd1322 0x5a437d4b65830e 0x5a43944b6782e2 0x2dae0b4873096d3)) (q (w 0x2425b6c1690bed 0x4c5934b6f805e 0x109438c4b278342 0x1ab431b867896e3) (w 0x2dce4c88679817a 0x14425bac3230f05 0x1125bbc195032e 0x37c5b140458096))) (q (q (w 0x2de61f483fa96c7 0x29ca2d5c2c30b55 0x7d60fa89210416 0x69c0ce8921136d) (w 0x28d2105c19f0336 0xf8c45749b7868a 0x70e47a81c296f7 0xfea078c35f01e1)) (q (w 0x2d42203c40716c6 0xb0c11a4b5186ee 0x5e40bb86b096c7 0x2dfe3bb889096fb) (w 0x230a32ec1710cb9 0x36c4a94b81817a 0x2e16459807c9707 0x2ac4395843b0f91)))) (q (q (q (w 0x1df25c3c3251563 0xd4c1ff4b8981c2 0x1cc421d87ce9717 0x2e3e19188dc971b) (w 0x10ec3e94b919712 0xc945c84b938e6a 0x1b6421d86e69723 0x1f7c21b87ce972b)) (q (w 0x1f8c21b87d2972f 0x2e6e21b86c49733 0x1d4e20f84370ea5 0x146a4ffc9ff0e09) (w 0xf841fd83e1054e 0x17dc21d874a973b 0x10842ab89ba973f 0x2e861f0807d12f2))) (q (q (w 0x2e8e39d843b0fb1 0x27fe4ff88df1205 0x12d428c869d0ef5 0x12421082a7054a) (w 0x1a441fd819f06fa 0x1f41f08b9d0502 0x10e43a7477b9722 0x10e43904b9d8bee)) (q (w 0xf0c1d144398eea 0x2e9602383a88e43 0x1c8603e83f50e41 0x2e9e23f82c51415) (w 0x37c21cc3230871 0x2e943904ba98ef6 0x1c8603e83c307ea 0x24fa5d3c56d174d))))))) (q (q (q (q (q (q (w 0x16a435f4ba99752 0x2e1a2d4c335109a 0x1f23bdc77b1752 0x36c49f484d8842) (w 0x21345d4cb9d1562 0x283c0904bab9722 0x1a64328867f1352 0xc7432a4a0f889e)) (q (w 0x15b428f8a0f0ac2 0x19bc32588af097a 0x10641d246559722 0x2e1406b8417031e) (w 0xd7449f83c307ee 0x195432f84230a7a 0x1f4323863b173e 0x2d645d5877b1722))) (q (q (w 0x2d445cf44198872 0x1dec22c8b9116b2 0x10665c88ba90832 0x195603e83c31289) (w 0x19524a2ca0f068d 0x1f5232ac41906f2 0x10ec3e84a0f8876 0x283c39b4b518e66)) (q (w 0x251628f8944941f 0x15b42af867b0241 0x14c0f4804c8cf7 0x63c164806d001a) (w 0x237433d851d0aaa 0xf5c057841701ae 0x209c3bb849d0896 0x108c25e853d096e)))) (q (q (q (w 0x2514475807d0832 0x2e8c5a8877b141e 0x19545c68b93109a 0x14e16289fe801b) (w 0x341be884d1051 0x3620c877b08b2 0x340f4c86d1561 0x15b42d4400d8ef6)) (q (w 0x36192800c8833 0x3421f834d0e3d 0xfdc3908b9c8b53 0x10e62d484388cab) (w 0x10e22d4c37b0415 0x14c4754439864a 0x2e5428c869d0a3a 0xfec06b82a7054a))) (q (q (w 0x2e8c558831d07c2 0x29415647218872 0x25bc26a890101e2 0xffc3bb8a3311e6) (w 0x14c54d80d7031a 0x23ac28f83230386 0x5543908a0f142e 0x108c5c8800d0896)) (q (w 0x2ac403e84211746 0x1e8a052c31d0872 0x1f62078c7a1086e 0x2920e1c7e9086e) (w 0x1f400683cf064a 0x26240cf8a42801b 0xea402383550c4e 0x2e4445a8355014b))))) (q (q (q (q (w 0x10ec39242ad801a 0x189e17d84398f42 0x112c0aa831d00a5 0x283c5ca851f00fa) (w 0xd441ff882301ae 0x23ac21084231746 0xc94156800d00fa 0x124c411853c863b)) (q (w 0x1f418e842106a2 0x10dc3ba400d801a 0x2e6c361431d8ee6 0xab40068b86886f) (w 0x361928b8f152e 0x34391843b0f15 0x10ee23e8476855b 0x2372390c2b90559))) (q (q (w 0x2e323bdc439063e 0x147424984bd0cf6 0x15542ab8b9307ae 0x1c844758a170d3a) (w 0x23761578ba3141e 0x212414e843b0a95 0x2f4350869f0bd2 0xd445c983ff068e)) (q (w 0xab403e856d1176 0x10ee5d1851f16a2 0x1f4210882712dd 0x1a3430b854a9313) (w 0x26241eb81210cfe 0x147c2b689451726 0x2e3403e84211746 0x1f4210843b16a2)))) (q (q (q (w 0x215c18f84388243 0x15c04982290486 0x340c782d3035a 0x1f42108ba30846) (w 0x3ac07180050042 0xf8c33d851d0aaa 0x127425e8b8d07ae 0x124c413877706ca)) (q (w 0x23ac50b853d1726 0x283c006844b0242 0x2d4446e84571746 0x20a202bc07d0842) (w 0x155c20b849308b2 0x1c844758a170d3a 0xabc02b807d0842 0x87400f81c08243))) (q (q (w 0x13fc23c836711ea 0x275c2a5401f891e 0x19fc2f4868d053a 0x20a4226850b0d06) (w 0xf5c20b80bd003e 0x15b41a883f707fe 0x70603e8421001a 0x12ec11488450abd)) (q (w 0xfdc4138a3311e6 0x13fa121c1550ada 0x21242a5847d0936 0x157c350869f0c06) (w 0x90c20b84b10976 0x147c22581550ada 0x90e03e84211746 0xfec05e8a950ef5)))))) (q (q (q (q (q (w 0xab42108829082e 0x152c34985e900fa 0x11641218b9308fe 0xab42b681c1171a) (w 0x2e8c28f812100ae 0x486507807d0842 0x209c22c84171051 0x23ac50b853d0926)) (q (w 0x15c03e84210242 0x3ac53540578ede 0x270c4dd80ab0d3a 0x108456b83fb001a) (w 0x48603e842307c2 0x23ac21c872110ad 0x2e7c075855701f6 0x8a44a080a914d6))) (q (q (w 0x28cc27f84bb095a 0x9c5d183fb001a 0x108c2108ad712f2 0x208c1a881210502) (w 0x70602b83e100fa 0x1a3414d897b0a95 0x26a432b86510bd2 0xab42b6872108fe)) (q (w 0xc7c31389028487 0x1544157851d148a 0x2e4c12188eb0d3a 0x554090844d0382) (w 0xfec05e842315ae 0xd144bc84211746 0x1f44118351171a 0x15c206805707c2)))) (q (q (q (w 0x283c22b843a80af 0x6c422689288243 0xab409084791052 0x2e8c28f83f707ae) (w 0x20a45a84121941e 0x4845c68459128a 0x2f447584170572 0x283c44384b707ee)) (q (w 0x2e4c2108ba3055a 0x1f41ad8361079e 0x2adc02b8a9700ae 0x105c1d2405780ae) (w 0x70602b81e88243 0x1aec49f85d70ca9 0x15c55881c1069a 0x15c558807d0786))) (q (q (w 0x3ac431842c80af 0xc9c18e41c18312 0xc2419087b283d3 0x1ac2121c05711be) (w 0x5cc36b42ad82de 0xedc445431d8d66 0x1b5c3898233144e 0x1c5438d87090d66)) (q (w 0x10ee0aa844a8873 0x126e0b681730d65 0x1b5a24ec32700ad 0x5cc37942ad855a) (w 0x273c359455f8d9e 0xffa30bca630daa 0x189e02b83510296 0x2a640f4c1e900ad))))) (q (q (q (q (w 0x161a32ac07d00ae 0x201447183b70466 0x1f3c3658807101a 0x2c2c54485628b0f) (w 0xf6c3ec46579036 0x23ec32b847f148e 0xce42fd85ff117a 0x185c36946578ada)) (q (w 0x1a4e0a587768cf7 0xf8c32b469f80ae 0x2e841fd8b8b0c2e 0x5342c387831276) (w 0x55419083270296 0x60c1d0818502fe 0xa04006807d00ae 0xb5c426869f12de))) (q (q (w 0x189c00680570306 0x23920a6c65500fa 0x15b402985650a3e 0x60c54d817f02aa) (w 0x14e3c2807d00ae 0x14c41088570f61 0x8a419c85fb117a 0x12c441484bb09fe)) (q (w 0xfec4a9841708b2 0x1a7c19083270296 0xe840aa884d0ada 0x189c00680570306) (w 0x14e32a814d00fa 0x2e9a0a6c35307f1 0x14c22545878466 0x2a7402b405380fa)))) (w 0x1f42258053069a 0x15c0a5895280a7 0xd44411461783d2 0xc4f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(4,98967590600871),(6,1499231),(7,1008905284121591904),(8,657604719695413264),(13,1425502),(15,1085494517749563574),(18,116009685147786),(19,16309248135),(20,139104932528309),(22,720660063086346375),(24,15503999142),(34,114363102224523),(36,133605361016971),(41,16644702303),(43,1294431),(48,100949106390483070995275783),(57,6457072074813548388382),(58,932325396946477086),(62,1835103),(64,1342130966025822218),(66,932341339932188702),(82,8523332624589384106118),(87,16242073755),(100,14462490561363849658374),(103,716156463526002742),(104,1441220604195110944),(119,6789217058629136621718),(120,981897980947456058),(124,123615100178952994481725446),(125,1058466323049701515),(134,122407096840672632358789126),(135,856725236208822013031818412063),(136,282270278373146871828672757766),(137,6715331001493094449206),(140,8264983604474263158880),(142,62870046285209169762017416),(144,8080624278169261228174),(147,981886983952629915),(148,3383607),(152,3166841945927421353194763392032168516887224346),(158,9298276039463637147858),(166,14094090375),(167,6678437513345541177480),(168,1121528813870399654),(174,10551974491763392094230),(186,711652313672720417),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(212,9298280541963685331113),(215,194620672491619),(219,1324087979945549830),(220,1324114368224616454),(221,1058472916629209118),(223,13289054375),(224,75264598402060262699114647),(225,1135026966690234463),(226,1049465169229701254),(229,856689267492555756559959015430),(233,15503376519),(234,9335174030106943537182),(242,1342104577746755594),(243,15089945614031377539106),(244,14631419999),(245,2596381185873150654672487250575377),(249,1751932143837470730),(250,626472622208528154501192302766),(251,1053944578930204810),(257,8633895950355312517174),(260,129206173704365),(261,74962367019223544285446278),(266,129206173802669),(282,277328793864097631546246447120),(289,1134992874380173341),(290,131953275027600),(291,16711614569),(292,6604510890821396422682),(293,2028404386284037923462673126735878),(300,11289668611578937106450),(301,2454453842596057850413397265711122),(302,11289920815357093109778),(303,1058466322915647630),(304,8670983144970063831185),(305,139104396075184),(307,837769598330101906),(308,1103514961828012178),(309,1089973376620322962),(310,1094503916765421707),(320,15705358563),(321,133605831172277),(322,139104060121269),(325,16645005501),(326,139104396075218),(336,136351858450599),(341,138551150198940),(342,702645114417455128),(345,720663361889706126),(355,614054529363309102598229131288),(356,9187311814154826997899),(357,1139544862318485692),(360,9187406391946964574286),(362,1094503917638443174),(363,136351858475160),(364,3449203),(369,7505387856700126030729720984199195),(375,13208413748962376736809),(389,2515266397298923014271456770277404),(390,8043492043707663343646),(392,1139514620849135674),(396,16913268865),(397,436900844592824345),(398,702645114417455132),(406,38689205256323997699883030),(417,1805998431794724930),(419,14020088512500852465771),(420,179225630400518),(421,1135044011470176464),(423,136904701657295),(428,8670987639222433071242),(440,132502963167313),(442,12175328513094859710474),(449,8634062630277010899082),(454,1612398074918617126),(456,9298253519816232853706),(461,851277644942786592),(464,136351656902713),(480,14610325762318224949264),(493,1657386792259280913),(494,1522266157712302098),(495,15571148966),(504,14020102025498287628317),(510,14093443095),(512,120410415939723),(515,47524931426697780667544829889757257760),(518,16309248207),(524,792337845949288187664567566368),(526,2535600816102142132265419658395682),(527,9298248997517256466510),(536,106390084321065885076029457),(537,1585329197751590944),(538,53330340937759),(539,981897978128883728),(540,41875550224947930218708569106380423196),(541,15101198369),(543,16174932170),(544,16174932043),(547,316949224232501754411876810784),(552,194621209395299),(553,1441220604195176496),(555,16242262243),(556,16242229475),(557,837771247731761298),(567,1878064824006098994),(571,1044962122311188519),(576,16308682899),(579,7627107077052457967525339045756980),(580,1085495067505270953),(581,891425031574052344718489354278),(584,9335137998015349260457),(586,1787984033285242946),(589,85771570913305),(590,1433695),(593,139104933011697),(603,138555177189585),(611,128657491886287),(614,277331515939561726010775109666),(615,2515288693821595256373964144181282),(616,13429788193594314162220),(621,9335151511563211866284),(622,1135039612953428140),(623,38689869460746878073749542),(630,4464634545523806421080),(633,1558304301049831450),(634,4612194984016132948048),(642,797232803033186448),(647,11437499272096421175334),(661,13724918087124272185396),(662,921139219441970303187357696050),(663,10551947470165694996502),(666,86441664338046867269173273),(670,138555177189608),(675,1020099166546597750554042433568),(679,13429788193594314154028),(681,1121530463808970936),(687,1080947483117223969),(695,28992077918),(698,563003285842886688),(706,14351864145614343323654),(707,299615645461923304931154141201),(708,14499438098204019736582),(709,14315123789751604543522),(710,2312442300355490579888528234397714),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,3449143),(715,3023169),(716,3514655),(717,3547451),(718,16712106215),(721,193138594659002634868287946758),(722,851282596369686674),(723,3481873),(724,614091710621479308325842731142),(725,11806492734449621663761),(727,3416349),(728,3514653),(729,13614052928362477994001),(733,1117015865104793657),(734,38688983890906357032017937),(735,14499591230488700059682),(736,4722789854223926640666),(737,14794739135668052885538),(738,1769969634775760962),(739,4125806661722910743014263376384913609589063714),(740,123615100291544634567647238),(741,3186983),(744,30225285546889652440727562),(747,13960339591),(748,3186995),(750,11806492698165737947153),(751,3350835),(752,2629943),(754,626471110829865676385589772476),(756,3547447),(757,29922832695026112912244742),(758,3383611),(759,3416379),(761,1855553418979311648),(762,2515266397298923009767857142906908),(763,711649014735487006),(769,3547457),(770,4722789852024635015190),(771,15503859878),(772,3187015),(773,1139547611097555113),(774,3219787),(775,1824012830304206914),(776,1837523629186318402),(777,1466515),(778,113812742193227),(779,133604488519775),(780,13355924648406880313355),(781,3285329),(782,3383631),(783,63140926257734053179022700758591701058),(784,3514703),(785,38689869402176441069002778),(786,3285353),(787,16309346523),(791,7708107968796173888460628253179938),(792,2842911),(795,3514715),(797,1035908187906162790),(799,136904768299161),(801,4169432588351221137440),(802,4169450606599229530144),(803,1089951383434608754),(805,1080944184179867760),(808,3383655),(809,3449191),(813,12765570287405265018909),(814,5756041752418271895585),(815,1116972981198831736),(817,3416427),(818,3948044634570608992298),(820,11806479223655571611689),(821,563001634427633696),(823,1053922586415644778),(825,13651153631026661179442),(826,132502963200081),(827,9335137998015014060238),(828,576512435457048599),(829,623996742129574537943878729744),(830,3416435),(831,3383667),(832,1558361483170791515),(837,1720527),(839,3088737),(840,16308953235),(841,15637684383),(842,7626800096939074717809861051875424),(843,837771247530205330),(845,139104932962536),(846,16711827640),(847,15637684319),(849,4722789854223926706202),(850,123155906691105),(851,25569525854),(852,28186771550),(853,1058460275534078091),(854,28723642462),(855,98968060395688),(860,11806492700365767835677),(861,16309149843),(878,684627416971264024),(895,96718788480621196274278425),(911,14698504390),(926,720660062952120456),(927,14631428211),(929,819735405792378934),(931,837749804301860922),(933,927821796849270862),(935,981864992377716826),(937,76171255841751290015031391),(939,2454431560583041301546289728946210),(941,1666466566462398514),(943,2914887322415409610766),(945,4722888963654916227154),(947,1053962173532463302),(949,1135006073687965820),(955,1908886),(956,139104932995280),(958,13892763783),(959,1441220608355901472),(1028,41875712504042078660114793304267882552),(1041,16309248198),(1042,16242131142),(1043,1908946),(1045,196819561537603),(1046,196819561537571),(1047,13893189774),(1048,15089999657227509891106),(1049,3383583),(1050,2629919),(1051,11843233051280771596310),(1052,9150621011627119288416),(1053,576512433376854048),(1054,1292603465826435104),(1055,9150666047626010296409),(1056,10551974509357457203214),(1057,708176663915671796788658708502),(1059,316941061880069820791631560718),(1060,3449209),(1061,3088705),(1063,8264979067335235330075),(1064,1094503917638443206),(1065,4612231017210527285304),(1066,8486484160886587252763),(1068,1711543788650274848),(1069,27717009502),(1070,122407096840658888262115334),(1071,11806492700365566509081),(1072,4722803383716452892704),(1073,139104933011640),(1074,247613398103490327562007412770),(1075,3481959),(1076,6789217058629136621704),(1077,4722911475605470642232),(1078,16242131151),(1079,2547999),(1080,3547423),(1081,1080949679992578107),(1082,792347517355773034457127649312),(1083,13288808583),(1084,10551947470165694996494),(1085,896342341883292443312474710090),(1086,38687655585709916623675414),(1087,1558295503815794719),(1088,601707171482019217629267410998),(1089,1396182408629731366),(1090,13577380161132188794897),(1091,1712278),(1092,819754099772031030),(1093,11843372707404541722672),(1094,2629947),(1095,37782510797050629058805791),(1096,1139543212648366288),(1097,1139547611231568050),(1098,1139543212648317130),(1099,316941062027643773381307973646),(1100,1044962120431968431),(1101,720663361822556296),(1102,113813010628743),(1103,3514721),(1104,1139543212648366305),(1105,3481935),(1106,16175079584),(1107,123155906568222),(1108,309513421755047010233657466894),(1109,123157785616442),(1110,136905372827855),(1111,1134987379708313724),(1112,1008886590141939808),(1113,15101190304),(1114,127007553347786),(1115,614064202171845592480181649430),(1116,1292563883072208918),(1117,1135039612953878753),(1118,3416445),(1119,1747451636638908482),(1120,100066228912182),(1121,14698070163),(1122,1139547611231699122),(1123,1094504467595583658),(1124,3416411),(1125,1711436585998639164),(1126,136350046101534),(1127,16712081592),(1128,13960339598),(1129,139104933011688),(1130,932356186829086859),(1131,136355549806721),(1132,16644833409),(1133,28723388447),(1135,138548934582331),(1136,1711436585461702716),(1137,1035930179346415677),(1138,1089973374874959933),(1139,13577871061738244931632),(1140,13208413754460270542886),(1142,8633787858466026315806),(1143,8929278060856559296542),(1144,8634085096041432768608),(1145,132506722033840),(1147,16175169712),(1148,4722789838828884639758),(1149,3481969),(1150,114363102011527),(1151,136351858475181),(1152,833263249520951440),(1153,563013729122713632),(1154,3039543),(1155,13651113095330338922551),(1156,1121530460318908568),(1157,1117012568180719711),(1158,2028404384168011861222355525255174),(1159,9298275992726473170974),(1160,1117021357562339383),(1161,8265127720761850642528),(1162,1441253597463445536),(1163,16711999714),(1164,14094090311),(1165,1058466322848465038),(1166,129207784038539),(1167,11806492734450561318944),(1168,1139543212648317098),(1169,98416425255046),(1170,13651108582383788974135),(1171,114852675792889121090273337),(1173,3481963),(1174,11585073225236054728730),(1175,563001634427650090),(1176,132506990731409),(1177,132505110683753),(1178,679959),(1179,9298086821201158496334),(1180,1058466323049865370),(1182,7626800101776549144912080545464376),(1183,1695894),(1184,133605361270938),(1185,10551893412126692425745),(1187,616564261504849560192244039702),(1188,1269907),(1189,16710967353),(1190,833265998635532440),(1191,981897980679020598),(1192,134156727894099),(1193,16309248150),(1194,1058466322915647686),(1195,16712106153),(1196,576519582283087951),(1197,309519165997517728723721584674),(1198,576514084926324768),(1199,576512435457507354),(1200,436900844861259805),(1201,563003285842837578),(1202,1099011915513651410),(1203,232749654376493142173167042574),(1204,76473487400253688167137486),(1205,13356005721448725102666),(1206,1121528813870252208),(1207,1135039612953886928),(1208,86441664356061815668711446),(1209,711654513233231905),(1210,9298276039461959008434),(1211,35063091961365645899743306),(1212,16309362907),(1214,13577312604388730871887),(1215,61057026490673648194666635),(1216,11806492736649853075488),(1217,38689094625413994817773590),(1218,27918336094),(1219,111838108835827811588194388),(1221,576529479565672542),(1222,544987235649716256),(1223,15200693646216236204092),(1224,4722789838828884672534),(1225,23287824478),(1226,28455207006),(1227,792357796324554006055726481505),(1228,4206308054953573842962),(1229,4722789853673566847002),(1230,139104395583661),(1231,1135044011537342695),(1232,13577366650333038239821),(1233,136904768413865),(1234,1896072624640639046),(1235,8966135548799832473746),(1236,13208413754460270772294),(1237,136904701657257),(1238,136905574195431),(1239,62870046267194771252543623),(1240,136901546647657),(1241,14020646993490135195708),(1242,1612413468148555846),(1243,10671562823),(1244,130304208887976),(1245,1135043461848514770),(1246,1121529911972372658),(1247,1085495068646039697),(1248,2292159902540046377448017102250018),(1249,133605831172274),(1250,1062978719844090062),(1251,133606837936359),(1252,15503868111),(1253,1121528814205984976),(1254,38689094571355955815170065),(1255,563013728854081565),(1256,262473513392650549699564290058),(1257,316949224343182218854134120480),(1258,601692661014597149105469227034),(1260,9298280541963685781712),(1261,16644423809),(1262,1139544862318100653),(1263,13289054361),(1264,8966135553747634798738),(1265,16242131153),(1266,1950129011422593056),(1267,576512433376919584),(1268,1292603465826500640),(1269,114852675792885822152736819),(1270,128657491878038),(1271,136905507037415),(1272,1622039),(1273,11806492698715963465745),(1274,1878064824006230098),(1275,33853944816845430664478764),(1276,63140926257732844179407102634988544066),(1277,86441664446133808216064017),(1278,277330306866276245182980882466),(1280,15503843478),(1281,4722789853673969418269),(1282,13208386729564038815782),(1283,13651113095330943262770),(1284,16711614581),(1285,38689795660247137419395104),(1286,16242237658),(1288,104584406245095059713810506),(1289,15503450247),(1290,7383693401798483610300883088785451),(1291,138555177189617),(1292,129207314800782),(1293,12765628835850292445263),(1294,14094164121),(1295,13288783955),(1296,576514084926259232),(1297,11806492700365230940177),(1298,9298276032309361516649),(1299,11806425166162566520849),(1300,136905372827856),(1301,16175128802),(1302,1765440743427858438),(1303,1892502),(1304,8966180598543021719758),(1305,16175169735),(1306,13288857753),(1307,1892562),(1308,16711819448),(1309,1040455770951762054),(1310,9335174031210683580598),(1311,828762947891413043),(1312,87421308977176),(1314,13825851550),(1316,134156727894235),(1317,7600896314770914394139),(1318,8855274911783164182555),(1319,67707520536664406315245599),(1320,96723363809080383468142640),(1321,16913399937),(1322,837768498281513018),(1323,810742502202261534),(1324,1080977169931051089),(1325,9150566928848098377817),(1326,132506722246832),(1327,1139543212648366256),(1328,12322906976431257542726),(1330,1139547611231781052),(1331,8486321992267675230262),(1332,1058470170803527855),(1333,945855987910377618),(1334,7707625169460474217492240767713314),(1335,8265069165717538734161),(1336,13577348635934797389872),(1337,9335169527061702738093),(1338,720660063086346385),(1339,12064621012759039246370),(1340,1121528814205984944),(1341,1896078671618916402),(1342,136905372598448),(1343,453133812519817181157262573592),(1344,13355924648408021327914),(1345,30225396254380090508771338),(1346,124806650757288),(1347,38690090848697360352739384),(1348,9298249016208954138736),(1349,123705595469969),(1350,113643749955257346237980728),(1351,1878064824006230066),(1352,247604330274300416515931127814),(1353,563016481593081916),(1354,11437499272096421175318),(1355,14027448415),(1357,10201325592),(1359,10671554584),(1360,98967590625448),(1361,927840490828922958),(1362,981870484633411611),(1363,708167594684214036332414230542),(1364,8265123242997524987979),(1365,544988887534665760),(1366,8264979098123574394912),(1367,711654509138894875),(1369,6862891406993494630427),(1370,1008885483583037465),(1371,16309248209),(1372,233104854622302),(1373,11806492700915456532505),(1374,122105824769582096451960866),(1375,134705208270977),(1376,1080965627274182828),(1377,16644964481),(1378,123709018071193),(1379,4192714342501109059614731114031178115524730914),(1380,2434178864865948503441732438204450),(1381,1058470171944280203),(1382,1324114368224616471),(1383,8670956117324985655441),(1384,114363102445583),(1385,252569993078367505851036745734),(1386,1914089222441812010),(1387,1135040711860945052),(1388,117570471193471488694116358),(1389,797205859830030368),(1390,123708950970513),(1391,15100805265),(1392,8634085101539662078048),(1393,117570471175457090184601610),(1394,792729752825872427),(1395,792729752825061391),(1396,10884029392041627942946),(1397,136905372737712),(1398,11843327642267988451354),(1399,139104932995248),(1400,13872496542763753201720),(1401,16616688732437931716369072554770653190),(1402,132506990731430),(1403,549957784193497929607120731413282958934050),(1404,1058470171139195019),(1405,132506654736529),(1406,1010267275345448851108805279782),(1407,1116992773615460380),(1408,117269494108169190139822114),(1409,14955417426364607916704153666395979791),(1410,139104932503705),(1411,1085466478256726161),(1412,1116992772810154000),(1414,8855419025868774957083),(1415,13466420430076284846086),(1416,1053962168162705475),(1417,8043708243427744768027),(1418,614073271440088721703009779742),(1419,136905372786872),(1420,38689205319406831163146266),(1421,6863008500583537827867),(1422,9335174031210683146397),(1423,1855580361846095904),(1424,106394327382951211756339232),(1425,85771571437601),(1426,136905506594969),(1427,16616688715104353277841031299877453839),(1428,11584825526706189361181),(1429,1117005969499996217),(1430,581655),(1431,927827291655487521),(1432,72539681625894415052931112),(1433,708177872841491411418101317646),(1434,6862891436128740794384),(1435,86871619936289),(1436,7140022271288023457899419850752032),(1437,9150422813660022513722),(1438,9298275989428407902297),(1439,940910601039015841513018605628),(1440,71032730817082911062605962),(1441,76473745663672969002844328),(1442,38689795628729638756933664),(1443,9298140900131283918875),(1444,981871590654828571),(1445,8043618171433854951451),(1446,708167594684214036332414230550),(1447,4722929496602325114974),(1449,8855139796093801996316),(1450,114856808282398597606752316),(1451,130302598029450),(1453,837753100084658209),(1454,1499230),(1455,9298240006267967594703),(1456,4422075381112023131038133562630166),(1457,2454448890835900699883448677187600),(1458,56825306493165181198278796),(1459,86871888371745),(1460,927828391167115297),(1461,1035914782559707169),(1462,5829828728713110102049),(1463,7674566194725924225164),(1464,1139547059864403996),(1465,4722789871264544841754),(1466,16644497528),(1467,203417369329699),(1468,133055537922194),(1469,9298145417475747004540),(1470,83572548182049),(1471,1139543212648169622),(1472,14698045463),(1473,133605361115283),(1476,13893034119),(1483,1035947774887903327),(1484,1080983771161690207),(1490,936862535571259531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b232ac51d1205 0x195e03e805702fe 0x15544ab894d0a2d 0x185c20686568d43) (w 0x14c434f85508c2f 0x14f230bc61700a6 0x15c0f484210d26 0xf6c3d6465780fa)) (q (w 0x14a349c6bf0f42 0x21b4029c6170cae 0x4841fb46178c2e 0x14c49f834d0292) (w 0x1f422580570c2e 0x14c1d6858680a7 0x8cc4458a268243 0x20120a4c053075a))) (q (q (w 0x2a5c02945878242 0x204a32bc1e90c2f 0x282c51281490b0e 0x14c1d6856d0466) (w 0x5cc00680e50742 0x1a7e55b80528b0f 0xf3c03e47218cae 0x5bc4e7476f80a6)) (q (w 0x108c1e887150d9e 0x1dee544805300fa 0x1dbc3cb88190572 0x1e1632b8721001a) (w 0x1e163c2876f1035 0x1bd2414c35b07ed 0x211636888110292 0x273c0a4851f1025)))) (q (q (q (w 0x126c21c88450cf6 0xd6c51a8a9b0742 0x3403e842307a2 0x138432b805300ae) (w 0x161a0a4c7210f0a 0x2f454d88b708ee 0x1b540b78243146a 0x1c6c1b0835b110e)) (q (w 0x15c03e842307a2 0x343ce865700a6 0x1e14390814908ae 0x185c32b807d0842) (w 0x108455b84b68293 0x524121c07d00a6 0x165c19941498cae 0x5cc0908b968873))) (q (q (w 0xd841ad843710a2 0x524029807d07a2 0x5cc1e884368243 0x2e6409087531206) (w 0x14c03e82fb0ede 0x253c15e80f10386 0x206a090c90b001a 0x1f41e788190ef6)) (q (w 0x21f43b6447780a6 0x2a8412281dd0362 0x66c147849d03da 0x37425a826b0172) (w 0x221c20b83e3017a 0x15c006856d07ee 0xd6c1b083cf0292 0x14c1e8849b06c6))))) (q (q (q (q (w 0x239c54d807d0846 0x19ec2ff823311f6 0xf4423b849b0832 0x2a6c02983ad0ada) (w 0xaac00682d70742 0x1a7c03e85390846 0x195205cca9b0242 0xbec21b855102e6)) (q (w 0x14c1e88361056e 0x344a781c300fa 0x2a6c05c824301e2 0x1f41e180570642) (w 0x221c029400d80a6 0x36006805701a6 0x2ea02bc0d3110d 0x2e607680f3050e))) (q (q (w 0x7a403e84210019 0x36029807d0786 0x206a029c49b0559 0x13ca03ec5790ae2) (w 0x2d543f040bb9326 0x3c60068b1481bb 0x8e011802107fd 0x4862b885731031)) (q (w 0x5260b2815b0d65 0x260c47c80630d89 0x256439941c3801a 0x2d820eec72b0e52) (w 0x10420f4c00d0386 0x1b520f6c00d0216 0xadc0f5424380c6 0x1b8c35f82330186)))) (q (q (q (w 0x340aa81890316 0x14bc31881ec83d7 0xf5c0f481dc848b 0x1ddc1fb80bd0aee) (w 0x11240c5896f06ba 0xf5c122426b82aa 0x1fa41fb828f817a 0x9ac1ae87770e76)) (q (w 0xf3c225896f02aa 0xaae17d862e84d7 0x15dc35f80bd1399 0x25bc0aa818b0eee) (w 0x1ecc39283cf114a 0x42c5b942ad801a 0x1bac55a872c85af 0xbec078417582ea))) (q (q (w 0x10de5b487ca8833 0x1b0a23bc1690fdd 0x1caa24dc7cb02f2 0x11dc399449d82d2) (w 0x1cac0ad870a88ef 0x15b60b086d68a73 0x12a427982e111c1 0x216c49586370d32)) (q (w 0x12f42b98ab90d5a 0xbec06e42e1801a 0x161e006895c81bb 0x926006824913a9) (w 0xc9c00d45978202 0xb6c1354617801a 0x2aec061883684d7 0xc8c5224655801a)))))) (q (q (q (q (q (w 0x62437386550f16 0xbec2bb88a502aa 0x1f643e487290216 0x106456d8aea8caf) (w 0x92220cc00d0aee 0x42c2bb867b85f6 0x229419181550832 0x15dc06181c28833)) (q (w 0x106439586e90f1a 0x62c0c481550646 0x20820e1ca45114a 0x1dac4c680ab137a) (w 0xc8c11c879d14d6 0x25d220cc00d0452 0x90415381ab1346 0x23cc26a84190652))) (q (q (w 0xfec1fb88271466 0x16d446481ed07ae 0x1cec36a810b1286 0xb6c32b81c30fd2) (w 0x22940c5818902aa 0x70e216861704d6 0x1b1a135c00d0cd5 0xa9e5be86eb02e6)) (q (w 0xf5c20cc99303d9 0x70e0e1842889ab 0x2d7232bc63109e5 0x22f4493466b801a) (w 0x344c2895d086a 0x1c8624e87da8d3f 0x1fba3a9c2af1365 0x2dca05dc7cb0176)))) (q (q (q (w 0x2ea3b7c10b001a 0xbec59f40bb801a 0xb861b782e08ef7 0xe843c2c0d3145d) (w 0x15bc3018981064a 0x20de00681c30242 0xb84422c2330d99 0x180c1d0855f08a6)) (q (w 0x1e1400681210ade 0x20dc0aa832515be 0x4844c288bd0ef6 0x1cca2afc00d0386) (w 0x1dec2af873505c2 0x70c0908985117a 0x42c33d42e1801a 0xb860e1812105c2))) (q (q (w 0x1fec40782ab1025 0x1dec19e836f0eb2 0x180c46488bd081e 0x34090856f130a) (w 0xb8414089bb07ae 0x1a9c06e42e18386 0x70c09082e101bb 0x18bc40942e1801a)) (q (w 0x15942308759101e 0x28744cb455f8242 0xf5c3f887351032 0x15942af8959097a) (w 0x42c3bd8b1105f6 0x261433d8603117a 0x3409082db0ade 0x70c09082e101ba))))) (q (q (q (q (w 0xbfc2cb40dd801a 0x157e0f681dc85c3 0x261430188bd0c5d 0x1ed43e685978ade) (w 0x1f5c00682fb0e92 0x284233dc1210fa6 0x8144fb83890716 0xc943cb82b908a6)) (q (w 0x158c08585270e6a 0x1f0417d82490aca 0x180c06e867b0942 0x261445e88c90ade) (w 0x70c09086ad0c42 0x1d544ad4389801a 0x20ac31744538f7a 0x19a4229847f105a))) (q (q (w 0x14a42938a3108c2 0x180c2b285630976 0x194c4c288bd0ade 0xe42229c00d0d52) (w 0x4f6006813d0d02 0x48406e82fb08a5 0x2b7a1c4c3890386 0x43455e439182fe)) (q (w 0xf6c0308a5103a2 0xe443698233076e 0x42c265880b0e72 0x9242b28563027a) (w 0x200440c871905f6 0x19c41c487650f8a 0x180c46488bd0c42 0x2614356885b05c2)))) (q (q (q (w 0x37433d81210ade 0x186214800d0386 0x37615d81b30539 0x1d343ee87b70b2d) (w 0x1f8c090800d05f6 0x18603081c30fce 0x2602086c2df0c09 0x154415783610876)) (q (w 0x180c2b1851d0aaa 0x344c288bd0ade 0x186030842905f6 0x124c1a8851308e5) (w 0x1862bb80608243 0x2052124c023135d 0x26144ac88c9027a 0x4842ce4389801a))) (q (q (w 0x1f6451b83d70712 0x18440d85810fd2 0x62c56f41218386 0xf6c1c8c6d50713) (w 0x1f64512885b0ce2 0x114e006881b0b02 0x8cc37c860313e5 0x1b5451a82af0ade)) (q (w 0x112c1e8835b1472 0x114c40d858102fe 0x70c0308121085a 0x16f436a4121801a) (w 0x114e2c081550316 0xf4436a81650b79 0x48439d84530896 0x16043f487d9085a))))))) (q (q (q (q (q (q (w 0x10a403081c31036 0x4860ad856c80c3 0x25620e1cae10fe1 0x286c399445392a2) (w 0x15b61d987e28a53 0xdbc4b545978f92 0x256432d87128b7b 0x344c288c9001a)) (q (w 0x1b1423f83da8cd3 0x19c43f387df0fc6 0xf6e006885b0cd2 0x180c3858a230d89) (w 0x19ee006856f0cd2 0x77202bc0571589 0x209c05e83d7169a 0x6a0eec00d0eee))) (q (q (w 0x1ab42cc81dd137e 0x63c00688a502aa 0x6fc00f4681914a 0x6fe247835108f2) (w 0x2c4c394867903d1 0x7a600682db0f92 0x8a428a83d70cf5 0x109c27c8a5d0ace)) (q (w 0x7a4356859903ba 0x1a040c681bf0502 0x109c1e788a502aa 0x776006861700c2) (w 0x1c2437382c51405 0x2d3233cc00d0fae 0xf5c39983fb017a 0x2324557866909e6)))) (q (q (q (w 0x343568599130a 0x1ba437f870a8cd3 0x15bc30186690fce 0x25ca33cc679001a) (w 0x19e633c815515be 0x1cac3628aa51285 0x3435686690b32 0x63422541e983d2)) (q (w 0x594361466987a2 0x84c2b5467b8e52 0x144c0268059042e 0x11cc0128221044a) (w 0x221c1ad83610c0e 0xf5c33d801b07b6 0x554225835b07ee 0x77433c866903d2))) (q (q (w 0x109c1bf8617024e 0x96006806105b6 0x1f9a0eec57d0fad 0xc9c4ed41e98afa) (w 0x1ddc14788268427 0x8861a98876842f 0x145c02683e5033a 0x159c10c821f0a2a)) (q (w 0x13e452e8059031e 0x85c4ed899d137e 0x55409388cd0502 0xf3c4528213037e) (w 0x109c01281e91586 0x961bf82db00c2 0x10aa026c00d10b5 0x56c3964059804a))))) (q (q (q (q (w 0x1cb2093cb670e1a 0x6763f78aa910fe 0xfec4d380ab0a35 0x2f420388428427) (w 0x157c1eb83fb0426 0x25741d681bf0502 0x23242cc819d1442 0x236416d89850d5a)) (q (w 0x87e0068617004a 0xf5c1fd80d70425 0x6fc140855f044b 0xb6c0ce8b3707a6) (w 0x185c01286a511b2 0x9446c821f1326 0x1d5c243421f801a 0xa3e19a82f705ea))) (q (q (w 0xae407980d70f19 0x61c017828f055e 0x6fc36286870fbe 0xeb41d783b50c1e) (w 0x180c3468a5b0806 0x15bc42d895d1442 0x1f743db855b0a06 0x6fe00687e70e9a)) (q (w 0x87c3e487db093a 0x185c01288d900c2 0xa04109405980b2 0xf5c1fd8a3701ae) (w 0x227c0ce8b390abe 0xb6c4c286ad1192 0x7b4294421f801a 0x28dc1eb8993001a)))) (q (q (q (w 0x2cda147c00d11b2 0x23240ce855f044a 0xa0400682db130a 0x236410f8437051e) (w 0x67602c8617004a 0x1f8c24e83b31555 0x6743e487e70fb6 0x34012861700b2)) (q (w 0x3445c8140804b 0x67611d8afa80b3 0x28ea10fc0b50e79 0x11545098327064a) (w 0x96e15c825a844b 0x2c5419a82c514fd 0x260c37d873905f2 0x10441eb83fb017a))) (q (q (w 0x26142b788c90c06 0xa3e30b800d155e 0x2b0c46682171141 0x18430b828f11b2) (w 0x1a242434217804a 0x1fc441c8ac6851f 0xce417a822904c6 0x1d443f5855b066a)) (q (w 0xc942dd437f8fea 0x216c301868d06fe 0x9428182250ade 0x34030842711b2) (w 0xdfc16b872c86ff 0x18410b842711b2 0x9dc12d4217801a 0x26c0fc812f066a)))))) (q (q (q (q (q (w 0x170441d85af0c06 0x26142b789910d46 0x259212dc00d05f2 0x184518856709aa) (w 0x2a9412d4277801a 0x109c38586170e56 0x1f743f387db03d2 0x85e0308503042e)) (q (w 0x85c12dc43d0855 0x98c1cd85e485af 0xdfe00684d3051a 0x4cc47f8ac1012d) (w 0xc9444d832701e6 0x29640bd80d3005e 0xeb444f837f1672 0x10f446c8a210d5a))) (q (q (w 0xb5c10b8025001a 0xecc39a417b80c2 0xdfc3b7839b8e52 0x15b21bfc00d1442) (w 0x1f240068a21037e 0x18421e88d906fe 0x9410b82d702f6 0x6fe452842a82f7)) (q (w 0x1ab431b865b0639 0xfdc1eb83d100ae 0x340aa844b06b6 0x15c557895e80af) (w 0x112c1ad83f707ae 0x340bd81550856 0x89413b872c80af 0x1cb406f85ba842f)))) (q (q (q (w 0xffc17981ed0666 0x28cc2f283d70452 0x37e269828d04c6 0x35c1a289b50425) (w 0xf5c37583fb07ee 0x185c39681ed02c2 0x194c06f87f11072 0x1ab435485f90c6e)) (q (w 0x109c10b87ed10b6 0x9403082db00ae 0x6fa02bc00d02f6 0x37e46c8ac3084e) (w 0x1c2c1e8816f0d89 0x15c3ed84270896 0x1840bd815501be 0xa9a0dfc25b00af))) (q (q (w 0x7640ed823f01ea 0xc4c09a8315150a 0x271414682630bca 0x4d621e815509a6) (w 0xa84357802f10d1 0x1a9459b885103ae 0x11ec26b85670a2e 0x28c422a822506a2)) (q (w 0x2db20ebc43d02aa 0x4dc047802300da 0x152c00d851d0ad6 0x13c425d82290662) (w 0x11fc338868d12fa 0x1ce439a839b10b6 0x10f4352843702d2 0x55459b821f16d6))))) (q (q (q (q (w 0x1a9459b802f001a 0x10f40aa80df0c2e 0x15c0df813503ae 0x96030802502f6) (w 0x70428b82a30d41 0xd843bb82810896 0x14c42a888630926 0x145c1f2869680af)) (q (w 0x124c3bb8281104e 0x14c42a8886305b6 0x279206fc061004a 0x1cd431c82f90b02) (w 0x2abc12284110df6 0x27a44b84135801a 0x1f8c39582f90b02 0x5540a581350e16))) (q (q (w 0xd843bb844b017a 0xabc2988551092e 0xf5c215800d10c6 0x1f6c122872c826b) (w 0x5ee2c1837e826f 0xc8c19a810d0f19 0x6c19686490c06 0x1f8c39583b30866)) (q (w 0x4dc2c1817b0f92 0x43600680bd055e 0x1fc439685810831 0x2a1209bc00d0fb6) (w 0xb3c1668a3d163a 0x185c0868137166e 0x4d421384970eee 0x218c06f882707ae)))) (q (q (q (w 0x94298855112ae 0x28dc140402580c2 0x179414640618426 0x116c43440df89a6) (w 0x3441d410d84ce 0x15dc2be8820826b 0x5ee00689e6826f 0x48436c816d0df5)) (q (w 0x198c28e887a8243 0xdbc4c28b4f12b2 0xc7c3d141bf801a 0x3432b814283b7) (w 0x8961eb8918842f 0x6a122c4031331 0xc9c156425b801a 0x10b401287a10852))) (q (q (w 0x9de006801b063e 0xa363d1831f0ee9 0x6a150c31f04b5 0x70c3fb42a3863e) (w 0x1eac2b981be8387 0xa8c3d987ad0f42 0x6fe0068277004a 0x6fc3ba802503b6)) (q (w 0x166406189fa837f 0x62c35686e30d7e 0x1c943c381550312 0xf3c19383230896) (w 0x10b4214800d0f42 0x943d987b10ae2 0x79c4d0861083b7 0x149c2ae847f14e2)))))))) (q (q (q (q (q (q (q (w 0x18bc49e87a904f6 0x17e4338868d027a 0x261442d88c9117a 0x1e9c3a287870572) (w 0x1ecc3d885710f3e 0x6fc191800d0f5a 0x4f601287a103b6 0x6fe3d28b5b1559)) (q (w 0xc7c006813d0035 0x245209ec00d0036 0x2294575855702aa 0x59442341db892e) (w 0xabc05e823300c6 0xf4451c88870d7e 0x76c3d681eb0896 0x6c00683270e4a))) (q (q (w 0x1e842bb856f0c06 0x943d9800d0f0e 0x4f400682a3085a 0x1eb209ec00d16ba) (w 0x4f421441db8866 0x4f4012828c827b 0x1ec42be8958827b 0xf5c3d587a300ae)) (q (w 0x2f402c405780c2 0xd4401883ff0362 0x18c35f406188aa 0x8a411d80bd112e) (w 0x37c1318b7f05e6 0x1ec42be87a1079e 0x9de00683270e4a 0x21240d98593051d)))) (q (q (q (w 0x16dc02c83050602 0x15f429a80c30caa 0x166006815b0572 0x19a435f85b30d25) (w 0x1eb423f80590dc6 0x56c03087a904ee 0x140c193872501fe 0x1e843d187450ab6)) (q (w 0x6c3d882b90f4e 0x6e00687050f0e 0x2d5c0498833163d 0xb2401180ff0a6a) (w 0x38c0c7872514ca 0x1b8c0a5890905a6 0xf942c081550382 0xd8441387ad0896))) (q (q (w 0xabc24b877706ca 0x14c443189570aa2 0x1c143c387a30036 0x4f43d08057084e) (w 0x91200dc00d004a 0x5a42228443075e 0x13cc0508a1d0e4a 0x6fc1eb863d0c6e)) (q (w 0x1ec44ac885b0d5a 0x1e843d587a50f4e 0x114a011c00d1156 0x14c42ce87ab0502) (w 0x4f428188ab0046 0x9400d87a10f46 0x15e00d842a8047 0x21443d6847d0c89))))) (q (q (q (q (w 0xd444e384bb03ae 0x4f401287a11462 0xca411c831080b3 0xc2a030c0df04c6) (w 0x212419a893d04f6 0x190411682310c06 0x11fc21986430c92 0x1c940b480610f5a)) (q (w 0x1e9c3d087450ab6 0x1ec43c382b90af6 0x4f430b87a9025a 0x1e94011805700b2) (w 0x1eb202bc0250036 0x125c25d8b5b0c8a 0x154414282cf08fa 0x2c744ab8a8510c6))) (q (q (w 0x28f429887a50856 0x1e8400d802300ae 0x6e150813d004a 0x112a011c00d0d51) (w 0x2632012c3d1030a 0x943914057801a 0x18618f877280b3 0x1ad2050c31f0ed9)) (q (w 0x1f2a06fc6fb02de 0x5a439c413d965e 0x5a439141858fea 0x344af41bf8f1e) (w 0x75e18687328383 0x2d0a122c53112ad 0x19ac00d4277950a 0x37e0a480de8037)))) (q (q (q (w 0x89a0a4c41f0fad 0x8a402d828d8362 0x17a419c8145053a 0xa3e006860310e2) (w 0x502151c00d13a5 0x340a24141801a 0xab60068442828b 0x51a0a1c00d0285)) (q (w 0x342094147801a 0xb5e0068410859b 0x111216dc00d081d 0x3420a4305801a) (w 0xc460068546861b 0xe6218ac00d0739 0x341cf431d801a 0xd9600688f8865b))) (q (q (w 0x22a21bfc00d12cd 0x344294399801a 0xe7e0068970873b 0x15ba1edc00d0c09) (w 0x344c24407801a 0x104600686ac881f 0x25da209c00d1329 0x344cd4415801a)) (q (w 0x107e00689908833 0x24ba214c00d10c1 0x3427a442b801a 0x110e00684de885b) (w 0xc6a222c00d0ec5 0x34510431b801a 0x116e00684ec88a7 0x262a239c00d0a69)))))) (q (q (q (q (q (w 0x345534487801a 0x13560068a92893b 0x2aaa26fc00d0d45 0x3458c44ed801a) (w 0x146e00685c089eb 0x2582293c00d1399 0x343114529801a 0x151e00688088a6b)) (q (w 0x2d3a2afc00d150d 0x345a6456d801a 0x1676006886a8adf 0x111a2d7c00d1689) (w 0x344c14447801a 0x125c34d8a16801b 0x1daa2d9c3cf1452 0x28a40ec82110aee))) (q (q (w 0x155c29983cf15d6 0x16ce2d984970aa2 0x16de0a0852f1565 0x16d22e0c0630289) (w 0x2cb418a45e593ea 0x181e49a830c8c0b 0x1842311c4231419 0xa241694639880a)) (q (w 0x288c41a814285a7 0x1bc1d4464181fa 0xde61bc86468c87 0x50a322c3af0609) (w 0x8444b6464781fa 0xc9c3c042119396 0x195e0b486498e6e 0x101a32dc3d316dd)))) (q (q (q (w 0x19ee0a3867990e2 0x1c5c0b786690da1 0x1a0632b87f3084e 0x207430186990555) (w 0x14f4203804d0f5e 0x1d843e187ff0642 0x59439b881f0aee 0x2b141b088170da2)) (q (w 0x229434081650e6e 0x1b4432b87f302aa 0x476037811c8557 0x2a2c38b815b0c91) (w 0xaae15586570fe6 0x101a1b0c8bd081d 0x55456f46498c06 0x1b4432b87f30d03))) (q (q (w 0xaae15586f502e6 0x11ea1c2c3850755 0x75439c41bd837a 0x11ee318830c83ab) (w 0x285a268cb0f09a1 0x16cc09b46318a06 0x3a09bc31914a6 0x8dc12d43198b06)) (q (w 0xd342d487668b67 0x108443686bb087e 0x4dc46c83c90bae 0x1084251886c8b53) (w 0x154455f83188caf 0x4dc456849709b2 0x233c09b865703b2 0x16a41e28a7d0b52))))) (q (q (q (q (w 0x11c2c0864a8b53 0x2b42eb83a90746 0x1fc232bc3f707fe 0x195a343c5830b02) (w 0x16a41a686870786 0x195e2c187ec8b53 0x1fba349c581102d 0x94c3d646978b06)) (q (w 0x1a8e2c187f28d37 0x1f8a353c57d1025 0x160439a46a98b02 0xbc617883288d5b) (w 0xca62d485830f95 0x13460f181e109a1 0x201a357c5830d8d 0x16043e946c38b02))) (q (q (w 0xf0418a46c58b52 0x72c1b58067092a 0x22c46488a3059a 0x5040c785b50b72) (w 0xf641fd80bd01d6 0x1f043ae858307ae 0xd1434986a90ffa 0x554412835d0aae)) (q (w 0x16a400d89e30896 0x10843568b0d1586 0x4dc34384270b02 0x113c4e2880e8397) (w 0xb5c31982d90a16 0x1aa43568b0d0396 0x11643618693084e 0x15442b3851d141a)))) (q (q (q (w 0x16a400d882506ba 0x2b0c2c086870842 0x15420e5c617026e 0xa142ac42d7904e) (w 0x13e2142c137157e 0x85c353436b879e 0x7a400d896901fe 0x1c6403184210892)) (q (w 0x6240c6857d0da6 0x55430b88cd0b52 0x4dc0e588d9114a 0xd744df825a83d3) (w 0x109c00d818f104a 0x229430b85a90842 0x7a409b81cb11b2 0x15442b3836a83d3))) (q (q (w 0xf4c53e4217892e 0x1de40e5436b8476 0xc621e0c13703d2 0x13dc11c8237050a) (w 0x1702142c1e90396 0xfdc05e83d70bca 0x1a5c32b844f07fe 0x185c453826314f2)) (q (w 0xd6c09b88d30d46 0xf4c35785510a3a 0xc660f481cb092e 0xa94057826905e1) (w 0x15a41ff83f7015a 0xa140ec8505026e 0x28e42a885670632 0x234c1e083d306b6))))))) (q (q (q (q (q (q (w 0x10842128127092e 0x4dc0f486170396 0x9a624c863e815f 0x234c4d5860b08ad) (w 0x15440f442858932 0xa960f481cb092e 0x159c0578a331049 0x7a409b82a50a62)) (q (w 0x11ec43c40af8396 0x85c09b41cb8216 0x1b142d481dd0652 0x8dc3b940af815e) (w 0xa1455184d914f2 0xd3a09bc9ad0a6e 0x4dc1e28211150a 0x4de4d682850a6e))) (q (q (w 0x5ea0eec04d0be5 0xf143bc41e9815e 0x1e9435c870c8423 0x16dc3d14217815e) (w 0xc8c3b942858ade 0xff41ed42a58422 0x155423e82af08d2 0xf5c01186530aa2)) (q (w 0x94c28685110a3a 0x1e2c01182d90f9e 0x2bc1088137054a 0xbc403087a085e3) (w 0x114a030c2110faa 0x28a43e5813d075a 0x99a09ec421084a 0xb4405889dd061e)))) (q (q (q (w 0x1a8428a8517160a 0x84415288630a62 0x1f5422780608163 0x1f3c25082810162) (w 0xe02030c1370422 0x12c402580af027a 0x1843e884d31242 0x128c22c404b8422)) (q (w 0x1952025c1370096 0x11bc207406182c2 0x64c0cb84aa8163 0x4f607f8472826f) (w 0x1542152c02101d9 0xb4c2ab42d188e2 0x24ac20942d38aa2 0x15cc026898e85e3))) (q (q (w 0x3fc20f430f897a 0x9c404d858c8633 0x17a419a8299053a 0x101c118822d0c06) (w 0x9c42c6429d83ba 0xd3e28e8a068653 0x6b60d6853709b5 0x22921e0c1cf13f9)) (q (w 0xa4c24543d98312 0xd861b0856487fb 0x2432237c0af10e9 0xbac01b801303c2) (w 0x10442cc841f0286 0x1842238c40f0bde 0x2bc09a44db8762 0xd82282c2f909ef))))) (q (q (q (q (w 0x147c243436185f6 0x142e0ad86b8890f 0x36e06d80e10c95 0x12aa070c0af081d) (w 0xae43d842f185e2 0x145e05781dc8957 0x1bec385887f0e09 0x1e8c29c846e8ab3)) (q (w 0x156407f82cc88df 0x103c30188c908de 0x42c3d6440f880e 0x94c20c45398fc6) (w 0x15962b984108ab3 0x159e54a85e11301 0xcf41a084a50f7d 0x15be1e388d08ad3))) (q (q (w 0x42c303458180f6 0x12bc0fb45a98a5e 0x7141138045041a 0xea427f84fd06aa) (w 0x1fca0e2c8fd074e 0xaac3b7420d8866 0x10943f286170e6e 0x1ebc47282fb103e)) (q (w 0x2bc1558135015e 0xba417a81a0895f 0x31c032824b0b1e 0x21c420f8143018a) (w 0x13f605784070b36 0x1f9438b84230419 0x1f5427e810b01fa 0x1f0c026863d0b02)))) (q (q (q (w 0x1cdc15587610ffe 0xc8c3cc80af0c2e 0x8cc11687810da2 0x8363d784af0462) (w 0xc8c11d807b0389 0x19e443c41c5879a 0x205c0e2825a895f 0x2bcc0a144fd841a)) (q (w 0xac415a82f70b03 0x77409a8871018e 0x776057840706ca 0x1df441783e306f1) (w 0x2f443c87e507f6 0xaac203836510e2 0xde605786170e6e 0x2b8c17482f50b15))) (q (q (w 0x2b6458045e1827e 0x92c2f0841f07b6 0x92e05784070b36 0x92c11582f70269) (w 0x2bc02685f90bba 0x1f0c1bc805d00be 0x1cdc15587610ffe 0x2b640a143798c2e)) (q (w 0x101c1b28871018e 0xcd411582f50b16 0x1d843ff87c30672 0xaac2ee86170e6e) (w 0x8ac2c045e1815e 0xd940ee8871018e 0x1ffc3e182b1080e 0x185c39b82ab0ec2)))))) (q (q (q (q (q (w 0xaac2ee85e1015e 0x19241918799015e 0xc8c3cc837900b6 0x1b4405787af04b6) (w 0x123c44c437989fa 0x11642698a3304c6 0x864131448f9242 0x2072247c48f09fb)) (q (w 0x260415782b91366 0x2bc15585f90d32 0x123c40f804d05f6 0x205c05783230f32) (w 0x19c125448f84b6 0x77417b82b500ca 0x1342fc83370672 0xdbc2d441dd815e))) (q (q (w 0x160630b87370556 0x73414c82dd0669 0x142a2d4c0af038e 0x109440e87170572) (w 0x1f941b0881f15de 0x8a447b84bb0b02 0x1e04191879903ba 0x10442fc88710c6e)) (q (w 0x123c408804d080e 0x83440b83790faa 0x1d843ff87c3015e 0x1ebc30b87370556) (w 0xaae1bb8af8841b 0x29d21bcc0c30019 0x20f44a1448f830e 0x58439645818466)))) (q (q (q (w 0x1fb22f0cb370dd6 0x281c3f045e591e2 0x181e05784108be7 0x182e52c8a6f0fe1) (w 0x1cc44778a8f01c1 0x7bc259463f8e6e 0x1c6c323873a83df 0x22cc3c544b38f66)) (q (w 0x19560c58adc8c93 0x13fa32bc07b0751 0x14c428a46798476 0x1a1e2bb89808a2b) (w 0x16aa349c18d15b9 0x15ec151457d8afa 0x15ee0c989d08547 0xf022d5c15b0c81))) (q (q (w 0x15dc2b343c188be 0x15b62b9856c8acf 0x196a223c583088d 0x64c2684573830e) (w 0x160e2c1869e89a3 0x103a03ec07d0a8d 0x2bc19b440f815e 0x51441985f90a8f)) (q (w 0x157e2bc855e8c83 0xd82243c571090d 0x15fc2d743618aee 0x1f62a0807c8aff) (w 0x1c8a207c13b081d 0x20bc00d45af8572 0x1a5e1e388fc8cb7 0x1cea289c51307ed))))) (q (q (q (q (w 0x2d6c3d242438486 0x1b8c16287b08d3f 0x1f2408587a08d43 0xde43d246a38e52) (w 0x1cb43ed878f0dd6 0x12745a5814286f3 0x10e021812a893b 0x4ae0b383b508a5)) (q (w 0x1fc43fa88390d29 0x16bc39c469591ae 0x12ae25587868d4f 0x1aa63cb82b91031) (w 0x1f9c356c2b90d0d 0x1cd411986b48d5f 0x1b160c3821e8d87 0x2ca368c2330269))) (q (q (w 0xc243d946f5819a 0x12e2184c8df0e0a 0x11237fc4b11372 0x94c40f40458792) (w 0xbb617582ed05f6 0x2c8c386816f0d8d 0x135c10a8a648e2f 0x1cde0fc857a842b)) (q (w 0x1cf617482e70076 0xd341e28ba5087d 0x1d8e45e80e08ec3 0x1d9e3ca891f1025) (w 0xa1e079828701d9 0x1e8c07f8aaf0e09 0xbe438440ff954a 0x16060b285808edf)))) (q (q (q (w 0x1e323b9c1650d79 0x91413b47759636 0x124611c84908ef3 0x1c5438c845b0e21) (w 0x1cd40ad87148ef7 0x10e621c84ee82b7 0x22d2277c3b71109 0x6a052c5d7014a)) (q (w 0xb1436b47859282 0xe1c1c584a48f33 0x7440e4846a870f 0x1b5c0b886ea8393) (w 0x5dc0b6870c8f5f 0x113c3d447af8f5e 0x299c3ca47c38f56 0x1f9605784068fab))) (q (q (w 0x96a3f9c6210659 0x59439a47ff8106 0x1dcc39146cf8d9e 0x20261bd88d48ee7) (w 0x1fc2408c10b0619 0x37a40bc73502d2 0x139c1b0481d8d02 0x29b240fc26b08a6)) (q (w 0x2bda415c2c10586 0x2a34242841d04e2 0x132c28f85790a96 0xb64264860f1056) (w 0x8c26a84870d32 0x1c1c37e870f009a 0x107628f856d0af2 0x6bc22283d7146d))))))))) (q (q (q (q (q (q (q (q (w 0x9d426585930c9e 0x1bf438784d5090e 0x74428f856d0af2 0x116c2bc854d0a92) (w 0x13434641d18a3e 0x15e4270877b03a2 0x1c020e8c7190a3e 0x1114226830903de)) (q (w 0x1a3425d841d07d6 0x74402684d5090e 0x156c2bc856d0e26 0x11c20e8c7190a3e) (w 0x26c14a87910f12 0x107c117826f0326 0x9ac0bd851b09be 0x14620f7c57705f6))) (q (q (w 0x54a13ac5a50516 0x28aa145c11500d6 0x27bc4b7835b0a26 0x107624689ad11a6) (w 0x260048a8502a1 0x155a052c3550149 0xc720a8c4990912 0xa2a1aac63d0c3a)) (q (w 0xb441fb417d82fa 0x12161d6893285a3 0xd82244c3270e71 0x1ec44098499897a) (w 0x122624487828993 0x5140a0805f15b1 0x144e42f8af28997 0x2d02106c31f0419)))) (q (q (q (w 0x2bc02642ab8556 0x107c04e830c8a93 0xc362088637020a 0x133a106c20d0f01) (w 0xb7c14d438b8716 0x101c2f480c3083e 0x20c415c817a880f 0x100c13d88648823)) (q (w 0xcd42ce854b0402 0x1342fc80231092 0x183c2018586899f 0x15f411583bb0342) (w 0x15de02685f90efe 0xddc1ab80830755 0x5ec16f83da8af3 0x1ac22d2c0af083e))) (q (q (w 0x147c187461d8712 0x1c0618f86de861f 0x1bdc2b882fb0ac5 0x1be42b8804d0d32) (w 0x1dee38086e30dee 0x1464055814b01c5 0xf844a98027114a 0x1b763b086dc8f03)) (q (w 0x1e0e2eb87618d76 0x8343c0801b0792 0x1be43bd851d0a3e 0x1a4436e477b8dee) (w 0x832348c77b1712 0xbec37b869109aa 0x1a4638086e30df2 0x6c11489790a01))))) (q (q (q (q (w 0x55425d820d026a 0x22941e7836109aa 0xbec37b85710d22 0x140638086e30df2) (w 0x63a2b8c14b0db1 0x4ec00d84230116 0x1ac44df86de831f 0x6c4a98571031e)) (q (w 0x140424b8a17114a 0x175c3b08a16831f 0x63e280818f0792 0x6a280c4bb090d) (w 0x229421084490f06 0x2bc18c4449831e 0x2f40aa814b0db2 0x109c36b86e9114a))) (q (q (w 0x1d5a0a5c18f0842 0xe1c0ff82730a42 0x11a425285110dee 0x24ac16c855114c2) (w 0x18cc28e88a310ce 0xb6c20a86650c6a 0xdbc0a583fb07ae 0x1b9c4b486f1089e)) (q (w 0x2094436834506ba 0x1bbc10686e50db6 0x63c21086e9079e 0x10840c7414b8892) (w 0x63c506814a831f 0x124c469414b8892 0xc6621386d6831f 0x185c36c80af0a16)))) (q (q (q (w 0xe2407e86d6882b 0xc6617c83188893 0x105620a866b0741 0x1b8435884490a69) (w 0xc6419b866b0466 0x185c36c814b0de6 0xc66057804d0bf2 0x185c18c84270241)) (q (w 0x5941354319841a 0x19ac37043378466 0xe2436b80fd0a6a 0x1be417d83370d62) (w 0x2bc0a586f30632 0x1b8c10686170db2 0x4840b2861c8633 0x5ea224c6170db2))) (q (q (w 0xbec19180af0742 0x17e420a86e282f7 0x10540bd86f8882b 0x5ee12d84490dc6) (w 0x105617d87530d0d 0xc8c3bb86bb01c5 0x175c20a86f911a6 0x17e434c817b0786)) (q (w 0xc643718617015e 0x2b220bdc25b0892 0x3f4097862f07e6 0xc2406886870ac6) (w 0x108421186f90dae 0x16b434c817b0036 0x140c22485490bf2 0x1b9436d86e30632)))))) (q (q (q (q (q (w 0x2bc0a586f30dda 0x4be15086170db2 0x52e03186050b81 0x5ee3758a9f166d) (w 0x83218cca3d0419 0x18c3c543f39386 0x18c3eb44498d7a 0x218c10645718da6)) (q (w 0x181632c848a8b5b 0x83230ec0c3025d 0x2adc106401b8036 0xbf412782e88c5f) (w 0x18ce449820c85fb 0xbc40f284950ba5 0x8320f2c0af06de 0x1b0c28b44818902))) (q (q (w 0x56c09a44958d4e 0x4d605787ad10e6 0x27aa2e9c66901bd 0x13426f81c10d32) (w 0x814266404d815e 0x1ad40b086b0899b 0x5cc0b286d88c6b 0x26a43d446358c6a)) (q (w 0xac439e46658f5a 0x25fa348c1cd04a6 0x231c10646b180da 0xf861f0820c8d6b) (w 0x832299c5330419 0x115410645198a32 0x115e281845688ab 0xcca19cc0af0671)))) (q (q (q (w 0x140c1f44333815e 0xab605782ac87d3 0x1532298c5310419 0x2bc2a5454d815e) (w 0xf9e1f3820c8a97 0x13aa1f2c3e50419 0x2bc2b044eb815e 0xc1605783048ac3)) (q (w 0x8322b1c0af0ac5 0x2bc19a426584ca 0x13c605784f0866b 0x8321b2c0af06c9) (w 0x140c22c46dd9282 0x14f6281853c88b3 0x8322c3c0af0b0d 0x2bc1ed46df9376))) (q (q (w 0x1b9e281882487b7 0x8a380c9c70419 0x2bc2094023815e 0x106605784188827) (w 0x267a20fc0af083d 0x140c50647538a06 0x187e057861e8ec3 0x12da3bdc8230419)) (q (w 0x140c4f144b78a06 0x1aee35d820c8f03 0x217a206c40d0419 0x27841064783815e) (w 0xa0e141820c9047 0x832214c0af0851 0x140c29d48259102 0x110e05784428a77))))) (q (q (q (q (w 0x832222c0af0889 0x9c106482f918a 0x20d6524820c804f 0x29ca229c0af08a5) (w 0x299410648378a06 0x126024820c9073 0x2aea26fc0af09bd 0x25e4106483b815e)) (q (w 0x211e4a9820c907b 0x27e2078c0af01e1 0x2bc27a484d815e 0x146e057851a89eb) (w 0x149a2eec0af0bb9 0x2bc49e4527815e 0x14d6057853490a3 0x83203ec50300f9))) (q (q (w 0x2bc2ce485395ae 0xfc605783f08b3b 0x320fac50303e9 0x82c106400d815e) (w 0x215e2818b788417 0x18242dcb830419 0x84c1064061815e 0xa3e057828e8427)) (q (w 0x702313c6270419 0x2bc17041c1815e 0x140c0a442e1841a 0x7ae05781ea8293) (w 0x832322c0af0c89 0x234c10645158a2a 0x128e251820c90bf 0x16aa285c0af0a15)))) (q (q (q (w 0x2bc2ac45ab815e 0x11c605784708ab3 0x1ae214ec0af0539 0xb5410646b9815e) (w 0xbc605782f085ab 0x18fa33dc0af0cf5 0x2bc058463f8a06 0x160605785808163)) (q (w 0x83232dc65b0419 0x9dc1064215842a 0x1de63bc820c84ef 0x1b423c2c7850419) (w 0x2bc27746d1815e 0xbb628182ec89df 0x832257c0af095d 0x9b41064245848a))) (q (q (w 0xde6057837884db 0x1d9a21cc0af0871 0x9d41064767815e 0x2ee05780ba84eb) (w 0x4aa40fc0af103d 0x2bc289412b815e 0x107620e820c8a27 0xc32203c0af080d)) (q (w 0x2bc208430d815e 0x133e05784ce8823 0x188a2bbc0af0aed 0x63c10645038a06) (w 0x2be0578414831f 0x151a106cb250419 0x162c17b82e503f2 0x180c15a82b1052a))))))) (q (q (q (q (q (q (w 0x21cc3d642e58b36 0x188e2278a80882b 0x7a2430cb3d0fed 0x4a454a4863856e) (w 0x113c56a48658bf2 0xbec2b048698826 0x21b623f8a0490d7 0xadc43ac25307b5)) (q (w 0x21ee379879710ef 0x230243ec6690d79 0x29c05c488185fe 0xd6c1b1889b07f2) (w 0x1af2053c0d3084e 0x1c0c0b5815700b2 0x1b840bb878f084e 0x5bc43e878e80b3))) (q (q (w 0x1e3a0abc05902e2 0x55c381842702f2 0xa2c110874282d7 0x6fc01780d30d8a) (w 0x1c0c213816b0d7a 0x1660aa805902ae 0x1af40b686690dc1 0x1c0c0b8878f02de)) (q (w 0x5ae0aa82b282af 0x5ac08a80cf01e5 0x55c0aa8a8b037e 0x1ac038874282d7) (w 0x5ac05a81bf00e3 0x55407a81571516 0x354066874281eb 0x55c09980ed00a2)))) (q (q (q (w 0x83c18b416b82aa 0x23c190814f16ca 0x6fc067806b022a 0x55c02c81550d02) (w 0x33e07a80e902d6 0x80a074cadf037d 0xbec1c084390412 0xa2c0a98787022e)) (q (w 0x22243cb81bf0642 0xeb41e383d307a2 0x23c048822903b2 0x3d415780590f3a) (w 0x554067828702d6 0x1c4074405982ae 0x33c07680b500b2 0x1db202cc15702aa))) (q (q (w 0x55c54581bf00ee 0x1de545815680e3 0x5540df81130565 0x1c402c802b02ae) (w 0x221c225402b80ee 0x5e43c7805981a6 0x1dcc01586bd02aa 0x5cc35e402b8056)) (q (w 0x1c6340802b0dc2 0x1b8403881770f1d 0xbec0f4402b8056 0x1c63c3802b0f3a) (w 0x1de1d080a1084e 0x6a047c31f0f0d 0x112c1e184230f02 0xd1437340cf82fe))))) (q (q (q (q (w 0x192422483b7062a 0xe2435e84231166 0x18843cb80cf0e46 0x1db2074c7970aca) (w 0x62c35e8337011e 0x33c391879d01d2 0x1e1a074c4270f2e 0x21fc04740f594d2)) (q (w 0x44e3c68369011f 0x1db43038637011d 0x12bc07a8794811f 0xac3c5844906de) (w 0x1db4089808f087e 0x116439186070c6e 0xe2406784230f1a 0x14ba047c50301d2))) (q (q (w 0x108c1a6878d13e2 0x8cc06885f91066 0x1af406787230056 0x1e72074c7970712) (w 0x1e1c07480f5884e 0x42c211878c81d3 0x33c39182fb0b02 0x1e2c1c486bd01ea)) (q (w 0x3d6211801a819f 0x1e1c3cb80e9019d 0x3a604780f4819f 0xf640a8849705a5) (w 0x33e06780e90792 0x1dc089c1891165 0x1de05080e9019e 0x28626c85b311ed)))) (q (q (q (w 0x2bb2067c8670825 0x1eac08086b905f2 0x14b2074c7e10e26 0x164c342866107fa) (w 0x40615882b50b86 0xcd208ac5bb042d 0x53e15c854b1096 0xc120abc3ad08a5)) (q (w 0x16b20b5c601113e 0x2b3414c416f855e 0x210404241718536 0x16c3a788b10e8e) (w 0x1e34257872282e7 0xbc10f41898f0e 0x17843528155037f 0x8f402a809683b3))) (q (q (w 0x7660ec812680ab 0x59e45881670021 0x14407680d51161 0x46402140ed8266) (w 0x2dc143813901aa 0x15cc11f800f0626 0x15421280ed149e 0x5a40aa85e1005e)) (q (w 0x49c0ec86a507a6 0x1cc15280888087 0x254099805100ea 0x8ec12d4055812e) (w 0x17841e9802f00aa 0x10c0ec81550d4a 0x185c2f04043824e 0x940294055884e)))))) (q (q (q (q (q (w 0x9602a81210f5e 0x940aa80a71589 0x9202ac0df0e2e 0x9609380550cd2) (w 0x208c1f980ab108d 0x1af4583809280ab 0x1ce1d983b50f2e 0xac03983550609)) (q (w 0x29ac440890280e7 0x155c22582af01d6 0x1084381879d0dbe 0x104039878f00ee) (w 0xd141af878b008e 0x9c3bd840d0e86 0x20f436e83690c5e 0x147414183e10056))) (q (q (w 0x1541f98265106a 0x189c3a180fb0502 0x9941f08847004e 0x2092039c05507e6) (w 0x1cc02a8125004e 0x2244590878e80e7 0x18f41f8879d0842 0x12ec2da8833117a)) (q (w 0x1c8c38184b5073e 0x48c13680490f0e 0x106c054874301f6 0x211c05e80270056) (w 0x103441488270f16 0x164431c404987c2 0xab41d7806700ca 0x228c31e831d065a)))) (q (q (q (w 0x213203ac5b91066 0xc141568433080a 0x1524044c63d0d32 0xe7c38184250f3a) (w 0x1d43b6831f0f0e 0xac3c487410f22 0x1e2c25080bd068a 0x2641b4840d0ef6)) (q (w 0x36439180cd0dc2 0x146428e8073033e 0x12436e837d1246 0x1d61f08027108e) (w 0xbfc2da88bd0ac5 0x1db418f8787073e 0x1dc21087030f3a 0x1c8c28e80750f1e))) (q (q (w 0x67c49180d90a32 0xac02486dd06fa 0x2f4013807307c2 0xd441404049908e) (w 0x126024877b00e6 0x1f92039c2d90045 0x232407040758bd2 0x26b414480088127)) (q (w 0x25611c8237162e 0x238204bc2b90669 0x12f443440a78ec6 0x3ae241854a8153) (w 0x22c2076c9c108a5 0x1a9403780fb96da 0x1bc1e383a48233 0x14bc085847a824b))))) (q (q (q (q (w 0x80e568836483b3 0x7663ed81d90f49 0x22bc4908277093d 0xda44b1802f06ce) (w 0x68c0cf81a5034e 0x38c458874f0336 0x1a5c05286430746 0x19ac05683d7078e)) (q (w 0x343a340a587ea 0x1fc3a78167063e 0x96c05680bd010a 0x96a0d1c0d5014a) (w 0xa843a341a580fe 0x17dc3a78167001a 0x3540d183ab06f6 0x2941fa80ad017a))) (q (q (w 0x5d422983788347 0xc7c2eb83ad014a 0x19ac0d180e304b6 0x2961fa86e7015a) (w 0x12e20d1c80904b5 0x840d1819b033e 0x2b4052891b06ee 0x2db40a240a587ea)) (q (w 0x16c01085f71162 0x16641d580ad017a 0x96a0cdc3f50c0e 0x105c1fa819b11aa) (w 0x17dc01083848337 0x2940cd83f5015a 0xf5c30a82da8347 0x181c31b872b07ea)))) (q (q (q (w 0x68e0d181a50336 0x113c011825314f5 0x696337863b0e8e 0xda41d6830503b1) (w 0x16c12d88d50752 0xf5c2a483650c7a 0x76605e8202834f 0x66c05e82a1034d)) (q (w 0x1a920d3c3f50346 0x8260d38203878e 0x1bc092804116dd 0x38c1fa82090d4a) (w 0x69c0aa80ad000a 0x3540ba40058cd6 0x16c1c2406f82ce 0x2b405e806f06ca))) (q (q (w 0x68c052819b07ea 0xfd40ec4005800a 0x1be00283c70346 0x141e383f50751) (w 0x140108118800b 0xd92002c06f015a 0x1ec042801102ca 0x2b405e805b0042)) (q (w 0x2161e183a880df 0x1be00283f500de 0x840718693010d 0x19ac056806f010a) (w 0x212010c00507ea 0x14010825b00fe 0x1a2c002c61707ea 0x1be00283f68043)))))))) (q (q (q (q (q (q (q (w 0x2dc29f810d0a31 0x8a042c13901ce 0xfa400d4087934a 0x2b63618546814b) (w 0x2de4e480051401 0x198c18e86750ad1 0xcec30380e10c42 0x1fca071c4a1067a)) (q (w 0xc9c393860700c6 0x8ec360833d0676 0x2dc3da825b01c6 0x39e193872681c7) (w 0x4361ea818b0895 0x1e7c0e584230f6d 0x1b04031815f063e 0xcf41ec86e5021a))) (q (q (w 0x3f43af410d867e 0x18c0ac831f0f3e 0x4640ce86c08233 0x342086c10d0e0e) (w 0x46617d86870d22 0x144434186030b36 0x1eec1a0870104a6 0x1efc18f879f067e)) (q (w 0x25453c412581c6 0x8a4131413989a6 0x1ad20acc2b90672 0x19fc1318219124a) (w 0x4e43e281590bf2 0x1e7c09287c709a6 0x1efc19f8341063e 0x4343dc816901c6)))) (q (q (q (w 0x43405b87b4821b 0xcfc1a08924821b 0x4360868770824b 0x4e619f833d1021) (w 0x38e07187010f7d 0x38c039c0730249 0x38c190879e81c7 0x10fa071c10d0e4e)) (q (w 0x19e4360410d86ee 0xcb418e8063075a 0x4e43db810d0f6a 0x104c45186070c6e) (w 0xc9c393833d0676 0x21c23e831f0f3e 0x38c3de83410676 0x43609c80e6810f))) (q (q (w 0x1dc2092c0730f3d 0x91c2344087810e 0xae43e280230ca6 0x38c3de83410676) (w 0x1214252415f855e 0x228c4958469063a 0xcec01184130ca6 0x38c3de8341067a)) (q (w 0xce20b3c0870f7e 0x1f94301815f02f2 0xf3436084fb0452 0x11f427c83c90f72) (w 0xcec011865308d2 0x104c49584a50976 0x1ef404387bf0682 0x59c3da833d01c6))))) (q (q (q (q (w 0x1b0456f87b8810f 0x554393816502d2 0x57e05e884681c7 0x10343db80930271) (w 0x24e3b8831f0f3e 0x4e20b3c31f0ee1 0x24c07341398c6e 0x59c09240938ee2)) (q (w 0x1f1a049c09301cf 0x11f4271885f06c2 0x26a4234831d0f8a 0x8c20986531146) (w 0x1ed41a0833d0676 0x1f043de80730126 0x1ce0b3879f010e 0x1c1a049c0550f6d))) (q (q (w 0xc9c393850b084a 0x114a092c7710572 0x38c27b87b909ce 0x20e419382f30842) (w 0x15a425d81250f8a 0x1f9420986031256 0x1f043b881670f3e 0x4e439340e3810e)) (q (w 0xc7c19386070f3e 0x18dc0868092824b 0xc7c3cf84550c0e 0xa443b8807301ce) (w 0x38c09287b680e7 0x104c495896b0f8e 0xcf407380730f7e 0x1dc404387c10682)))) (q (q (q (w 0x1cc191878880e7 0xbe459440738ee2 0x1940848142810f 0x8cc0b285168127) (w 0x11a4112851081c7 0x4361bb86dc81cf 0x49609083890c69 0xcbc07641398bc2)) (q (w 0x5b435c40ed80e6 0x206435687ac82cb 0x1b9a0b3c81b0f2e 0x71c199416d8816) (w 0x1314261855d1662 0x27c07c800282eb 0x51c45f861115b2 0x129401f839706da))) (q (q (w 0x1ff4292817510d2 0x9cc00e844f0eba 0xe54229400380e6 0x10943f8802506ca) (w 0x1f4c001881b0842 0x2f400284450a22 0x1f8c1fb83ff07ae 0xabc502846902da)) (q (w 0x15442aa847d06ba 0x198c403880f089e 0x8c32980e10cfa 0x1cd43f288710c06) (w 0x9614080548007 0x3e614d886f0281 0x1aaa0a0c77707bd 0xfac16d4147878e)))))) (q (q (q (q (q (w 0x5d620a81e882db 0x191a030c41500c1 0x93c0fc81cd164e 0x146c0ba81350b32) (w 0x1d74303841f09be 0x1c543d687350ffa 0x4d6039815b082a 0xa8a06dc0db07f5)) (q (w 0x66e40c87f1107e 0x66c2118a4d00c1 0x1bcc40c82bd0e6a 0x66e21187f080c3) (w 0x56e39a815b02c6 0x206c52680890335 0x184319841f0a92 0x1f4c1c184a102b6))) (q (q (w 0x1bcc28c851d0d76 0x36406680ab0e6a 0x1ff40058847017a 0x1e5c03983e71292) (w 0x4d2030c2a110b6 0x17bc0704089949a 0x5a432a87f08157 0xa7c00a83650d9e)) (q (w 0x162c56c80230b2a 0x1ff43ae82b50562 0x21d403987ad0e6a 0x24e440781e104a6) (w 0x2ac17482e70f5a 0x185c0308253017a 0xf8c212881b05f6 0x159a055c7ad1292)))) (q (q (q (w 0x1bcc15b80c302c2 0x18405580b3016a 0x184c30b87350f5a 0x25241f184251036) (w 0x18404c86170112 0x2ac33587968157 0x3341fd40ab863e 0x2ae055825a8167)) (q (w 0x36a09ac44f101d 0x2062005c3e30016 0xf6c15782bd0d3a 0x94c39a86f30186) (w 0x2d404440db8f2e 0x26400580db0dea 0x18415087ad1292 0x230a04cc3e30c26))) (q (q (w 0x21ea04cc0990196 0x1eb404c800b1702 0x1ae2005c0610542 0x1e40a9406190ca) (w 0x33424040798302 0x14e412980f88133 0x285454040cb8f5a 0x1cc2c740db86de)) (q (w 0x586039859082b7 0x183a0b1c0730685 0x1cc45f418180e6 0x67603986108337) (w 0x16120d1c0730b89 0x1cc2c441a780e6 0x766039861e8397 0x2172104c07312b5))))) (q (q (q (q (w 0x1cc2e4420f80e6 0x8960398756842f 0x2b6211bc07315c5 0x1cc426423980e6) (w 0x4460398110847b 0x134211fc0731605 0x1cc238424780e6 0x92e039824a84cb)) (q (w 0x136a0eec07303b9 0x1cc2d1427380e6 0x4c6039813084ef 0x144a141c0731055) (w 0x1cc265428780e6 0xa8e03984ce8517 0x792152c0730aed 0x1fc325407380e6))) (q (q (w 0x71618f81c483cb 0x146a07fc13b01fd 0x1fc20042b381fa 0x1eac356881280ff) (w 0x96a15ec8150f2a 0x99440a407f80fe 0x66a169c7691006 0x5a43fb42db834e)) (q (w 0x33c50243178e76 0xc1c161858a819f 0x17e43bf84f70a2e 0xdcc30c431f8a92) (w 0x8dc19387348643 0x1ff43d682f50b16 0xec174432f8eba 0xa5420f42e985ce)))) (q (q (q (w 0xb64080433389be 0x145c22782f710ce 0x9ac27b84130046 0x1d743fe880f00ae) (w 0xcf601b857a8677 0x17a40f185a90495 0x1f942ac84af0bf2 0x201c19d833f8a92)) (q (w 0xd06407875d0ffa 0x2dc3e9833f03b9 0x203c3ae87fd0682 0xcfc17b81e8867f) (w 0x14e406580c70fc6 0x1ddc42f40cb8f5a 0xd060d3858a867f 0x1bfa1a1c1690e49))) (q (q (w 0x3644614355950a 0xd9e34d879681b3 0xdb6496888d012d 0x4c21b9c3c10a95) (w 0x114c21a84f70b62 0x9da098c8db0b0e 0x115c515437b8072 0x3260e580c886fb)) (q (w 0x24c43c852f00ce 0x161c201819a8707 0x181c2cc8093046e 0xbdc0e382348337) (w 0x25c02b888305ea 0xf8c08d8938872b 0x1d603a850e8237 0xa26144827d0a31))))))) (q (q (q (q (w 0x3d21cbc51d0ac1 0x74438a43a38f02 0x42c02641d18e36 0xb606a802c809b) (w 0x1a92124c1550491 0x55412483a58896 0x112c2f042498c2e 0x185c0aa8249075f)) (q (w 0x185c0aa83ae8493 0xebc099802c875f 0x49a016c1550492 0x185c0aa802d0896) (w 0x4ce5b587ec805b 0xb2124c3430f49 0xe24090434386c6 0x185c09241218bc2))) (q (q (w 0x108c052814c824b 0x35401680070786 0x49406a80b9024a 0x1e1a1800702aa) (w 0x185c00382210bc1 0x77c358825a800f 0x92409382530856 0xb600380fb0d4a)) (q (w 0x221c048806d04b5 0x554016802b01ae 0x1a942f0802f00a2 0x3ec08f807f0f0a) (w 0x123a016c127000e 0x178401680cd016a 0xc5a016c6a5024e 0xb6093802d084a)))) (q (q (q (w 0xbc048835b0e3d 0x17840aa8051008e 0x3ea023c6a5024e 0x1c0aa8047037e) (w 0xb435281270bc2 0xb440e8423005b 0x16456f8052805b 0xcb2023c42302aa)) (q (w 0xc40d24051936e 0x1884028836906b2 0x16c1eb81990c0e 0x1e40a983fb0e96) (w 0x440bd8a41064e 0x5e40bb80550056 0x1c458819f064a 0xb4023815501b2))) (q (w 0x23fc48084dc8023 0x1164079860b123a 0xd141a8835f062a 0x181c51a853d0c42) (w 0x16c24d84250eee 0xc94423815302fa 0x554193807f01a6 0x63)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,616567892894606993427251748976),(2,14161666199),(3,1105953),(4,9187564043223227007144),(5,131956093378672),(6,409860003831472150),(7,1008905284121591904),(8,986390583311417377),(13,14631420018),(15,1085494517749563574),(16,1695895),(17,420),(18,8634112174819372351602),(19,14697947250),(20,139104932528309),(21,12214255649),(22,120409006784545),(24,554663332155246029355921530913),(33,1139543211909562401),(34,1085491219147350155),(35,123709756268577),(36,120408737988662),(37,139104932995150),(38,4612203982416341590047),(42,1017933924792713330),(43,66524144861216),(48,34758794281953104350126102),(55,13893157015),(56,1135009372893020214),(57,17780452927247368828870411389432594442),(58,517946396499173414),(59,123707273224246),(62,76171182108771461058199608),(63,14698537099),(64,1342130966025822218),(66,188591442872195216207427061292494920106301537737867378),(67,1414162721943052317),(68,72542412077327681185513490),(71,1013409982253522998),(73,10551947481160811274251),(74,1121528813869998255),(75,1441218405239021600),(76,10268860530),(80,16980517037),(82,119860929085586),(83,68727060914236),(84,4612203994514123972650),(85,1080984320984899696),(86,96722920717973624549802014),(87,14020966784797604536352),(88,63779392602162),(89,14094114963),(91,1892559),(93,8634085146068742004762),(100,16321753051493542756696070),(101,39881586497192807100286866479332458527),(103,517972787999858726),(104,1441220604195110944),(108,14698143891),(109,7383693401798483610300884095459404),(110,11437526317883373985814),(111,86871888756769),(112,416),(113,62126165319697),(115,916183833466578105988018880562),(116,4746623645332425819207001845456928),(117,13872496542763081728041),(118,279804675603032994063516573730),(119,6789217058629136621718),(120,9150404802557564420126),(122,123708883837042),(124,16926990841650492131721238),(125,8264852994036614610977),(127,981886983817388059),(128,33801217365467661710479232388333880489371964375074),(134,1058466322848104562),(135,856725236208822013031818412063),(136,34456525915544701768908806),(137,123708950945945),(138,792356586808438597562869219360),(140,6491148537296380846006412010512416),(141,1058466322848129171),(142,62871780292669494613074056),(144,86871620329505),(147,123155906789409),(148,3383607),(149,53331615801361),(151,15100739608),(152,247617326521964138564054917146),(153,1035951070201561121),(154,8855491060922825105507),(155,199018785882147),(156,10604445729),(158,10551947467966604615705),(160,15503507606),(161,1288047087694594062),(162,1288047087694561294),(163,129206508986507),(164,9298276019114752237646),(165,100955857835763100998164497),(167,4464634540573118095392),(168,136905372598441),(171,14026547232),(172,96723400707168341942788128),(173,1823976541990764550),(174,10551974491763392094230),(175,14697775127),(176,1841990940500246534),(177,220458792943692),(178,1441184320109912089),(179,792357796619945124310748626976),(181,176478126473248),(182,1558295504822640714),(183,139104931954745),(184,93702598165047054264844328),(185,47524444648866386333053929133809156230),(186,8855274910680699306016),(189,123155503128600),(190,716158662482206859),(192,222657816199244),(194,1117015863494377505),(196,65893320177534707198853134),(199,139104932913266),(205,164713282907300588285135668122947737083927),(206,224307083640908),(207,124804368777350),(208,14905419600110310195234),(209,216060746432588),(210,4746653355892999837050313785360439),(211,1751918947952836614),(212,9298280541963685331113),(214,9335174029561348718773),(215,194620672491619),(219,1324087979945549830),(220,1324114368224616454),(221,1058472916629209118),(222,1040455772025577647),(223,720662262310920337),(224,6107578394),(225,9298240005718076661856),(226,132505044115601),(228,1612345298024603689),(229,1769933346462318598),(232,9298276037809067155484),(233,15503376519),(234,9335137963375833579550),(235,8634058098081557733406),(236,940872213216484013513196118092),(237,106394327400965610265853984),(238,247611886318976968973818789919),(242,72543186917134474973069424),(243,15089945614031377539106),(244,4026990624),(245,4564002723181297032928555589623839),(246,1558295504352665631),(247,450647957179610338971116322833),(249,1751932143837470730),(250,626472622171607639805522198643),(251,1053944578930204810),(257,1008921229388922913),(260,37783101318056362429972514),(261,74962293205176722878677106),(262,136901345615986),(263,14942272545964605792262),(264,139104932995279),(265,1017928976990388338),(266,9335174026810422042738),(267,15089702383366206349318),(271,720662262310920328),(274,299613227610234533879222730786),(282,277328793864097631546246447120),(283,14351814606019314769930),(284,14351832620417824284678),(286,940872213068901052624753295441),(287,1825612476385536330874805383479311),(289,9297870661063897899023),(290,139104932405362),(291,2515296122368783587787465577086982),(292,1008908581716049953),(293,136122750940485778154724214206602305159174),(300,11289668611578937106450),(301,174),(302,11289920815357093109778),(303,1058466322915647630),(304,8670983144970063831185),(305,139104396075184),(306,145657469609199642671983077534381105168402),(307,837769598330101906),(308,136905372278937),(309,68723436552224),(310,1058466319492538482),(313,15053052125886106181711),(314,74961149299900563212877938),(315,23575307942155871548686342),(320,15705358563),(321,940872213253386511607575027746),(322,86446239720617418101612566),(323,435578046205519662110949182453532078579718),(324,115461137539186),(325,963203790936997240536834424849),(326,792729753094307879),(327,1072108970797892674968132771862),(334,2312474499490454489182211777249312),(336,187),(337,20106683054462959463753209761889533984),(338,2535600812172690388554471153336337),(339,123155504037921),(341,8670987648569691291822),(342,193520556769312),(345,270248416054075421),(350,792357796619918102712984354848),(355,614054529363309102598229131288),(356,9187311814154826997899),(357,1139544862318485692),(358,190221619118106),(360,1121530463137849554),(361,343043508290350041451459899711208093335570),(362,1058473471284396146),(363,16712106194),(364,3449203),(365,30226244885662377158197254),(368,563012631691485213),(369,7505387856700126030729720984199195),(370,71952335094390630085134960507564015639),(372,1414163272303001611),(374,94909974516707936260407322),(375,13208413748962376736809),(376,58830449360938),(382,11585073224685896048666),(386,193520556703776),(388,138550948626493),(389,2515266397298923014271456770277404),(390,409868250168680467),(391,4612231017211802509372),(392,124523824041332732282142752),(395,1135030262003892257),(396,9335174026812032729202),(397,53330005327897),(398,1504246261309063238),(399,117270416733627991049125920),(400,13355924648407215857675),(404,2312442301262406305528384630046738),(407,39880612835046621321395870992745816074),(409,18136064266755552825303066),(410,175925887434784),(411,563012079787958289),(412,175925618933792),(413,4868357695575536308212293714706464),(414,32040223802813787805122575),(415,139104932249714),(416,247603725516224686323537100806),(419,14020088512500852465771),(420,179225630400518),(421,1135044011470176464),(423,13651694059682874056754),(426,1058456975187476648),(432,8389492795),(434,17594266599438),(435,8855274924974552252467),(437,136905372328081),(438,36574249064727902658232346),(440,132502963167313),(441,62476170260689030679145684050542690338),(442,12175328513094859710474),(444,554663030920027897868583698464),(445,23576820647228609348624390),(446,132506856513651),(447,16926990841650492131688462),(449,47521746744197034613650580761506676754),(450,8634058125027579117706),(451,1630361895557537869),(452,15100780689),(453,2515288693821595278891962281033762),(454,1612398074918617126),(456,1135030811692597264),(458,435612939698086789559169020407340656230416),(459,1711502556964683836),(460,37781108803954884980383758),(461,8855364983771751915550),(462,563016481593032760),(463,10551803340134145040406),(464,136351656902713),(465,1013429776953229469),(466,936836694027665441),(480,33853797224860848480419874),(492,132506251927705),(493,30790016974870),(494,1522266157712302098),(496,14698569842),(498,14161174642),(505,124259512238194),(515,18438295717155610491609113),(518,14698537074),(519,8043618171434928898079),(520,1012672735531866478068896120864),(522,1080966175620202557),(524,32438948806682),(526,136905372786802),(527,17594266632214),(532,53332220182560),(533,68723436568618),(534,563012083009781840),(536,106390084321065885076029457),(537,1585329197751590944),(538,53330340937759),(539,1008919576832491553),(541,15101198369),(543,16174932170),(544,16174932043),(545,517972787932479526),(546,63779392733266),(547,4464621025927824343072),(548,7600878292668978028559),(552,194621209395299),(553,6510215200),(554,129208120270962),(555,15705333875),(556,15436898419),(557,544999334170386520),(567,96722109187342873920225336),(569,10551785325185745502233),(571,1053965468711075873),(579,68727597850732),(580,16643981342),(581,891425031574052344718489354278),(584,9335137998015349252265),(586,74962256073004392680521758),(588,68727060914235),(590,86446239720617418101612558),(593,139104932995186),(597,1116994974383554617),(599,409860003831472142),(601,708177871660773688811612012558),(603,138555176919155),(611,128657491886287),(612,9150639005135713271921),(614,277331515939561726011110653986),(618,68727597850684),(623,32989308665882),(629,1657386792527921232),(630,66526963695648),(631,1657386792527716369),(632,1657386792259289136),(633,1558304301049831450),(634,436899196801646618),(635,4026925088),(638,1139543212647899307),(640,130300517490803),(642,32438814507037),(645,1441184320109928477),(647,11437499272096421175334),(650,1139547610090717298),(651,3758489632),(653,32989308600346),(659,355801964828868625),(660,53330273763357),(661,13724918087124272185396),(662,921139219441970303187357696050),(664,139104933027954),(665,136905640812658),(666,517946946456313882),(668,8855419042361449373723),(669,136355884990579),(676,413),(677,1693419988130267192),(678,1693419988130136120),(679,13429788193594314154028),(681,1121530463808970936),(684,517946396431958042),(687,544997684231733304),(688,1711436585663037500),(689,208915598835772),(690,28723617905),(691,37783174879837282938126358),(694,68727262290027),(695,13892722830),(696,9150512881256066441231),(698,563003285842886688),(700,1058466322848276615),(701,32040223802813787805122570),(702,1441218403963764753),(703,508960090113040416),(705,4612231007312640475167),(707,6510280736),(709,14315123789751604543522),(710,2312442300355490579888528234397714),(713,15089887040847405711394),(714,3449143),(715,8855419053355559501905),(716,3514655),(717,3547451),(718,66527433523256),(722,2176968032515577339926),(723,3481873),(724,792375319070627035314632597536),(725,2176931990524217401358),(726,139104932528242),(727,819742001720664094),(729,16174686381),(731,86445058993852977741291542),(733,1117015865104793657),(734,109412398870107956041179215),(735,14499591230488700059682),(736,10551893412126692392977),(737,14794739135668052885538),(739,4125806661722910743014263376384913609589063714),(741,3186983),(744,30225285546889652440727562),(745,1013396788047192097),(748,3186995),(750,1441182120080048145),(751,3350835),(752,123155906756641),(754,8634112177563386011744),(756,3547447),(757,29922832695026112912244742),(758,3383611),(759,3416379),(761,916146359274931756155043266610),(762,2515266397298923009767857142906908),(769,3547457),(770,960749673774033640112840310822),(771,428),(772,3187015),(774,3219787),(779,159),(781,3285329),(782,1013393482733314071),(784,3514703),(785,109412029908202684592807978),(786,3285353),(787,15503941746),(792,138555177181299),(794,86871620321313),(795,3514715),(799,70730646661362233630933022),(800,2213825479221526577166),(802,1585320400450592800),(803,10551803340134145040398),(805,1080944184179867760),(808,3383655),(809,3449191),(810,123708950945937),(811,936862535235526801),(813,119860324581490),(814,5756041752418271895585),(815,1116972981198831736),(817,3416427),(818,886437612163849164542370693178),(820,15100747921),(821,183),(825,13651153631026661179442),(827,9335137998015014060238),(829,17044175241230),(830,3416435),(831,3383667),(832,15100682273),(835,1441220604195176480),(837,1720527),(839,3088737),(840,6368961373795883989433495803322417),(842,931005871798895180185370263648),(843,13892722823),(847,1008908581313396769),(848,1116994972370288697),(849,8043708259925788049435),(850,123155906691105),(851,1116992773749678110),(852,1117024661197946937),(854,11806479223651947700256),(855,792356586586802898517040226336),(860,1441184320109936669),(861,13892739186),(872,62126433763345),(878,120410080493682),(879,1135043460707532914),(883,14631354483),(907,123155772473377),(912,1008926173902356513),(923,32040223802816536584192010),(926,6368939089060312379133258705018920),(927,14631428211),(931,837749804301860922),(937,1135044011470151795),(941,1666466566462398514),(944,15503933555),(945,381),(947,96723216208173269390852128),(949,1135006073687965820),(951,927827290380279867),(954,8043618185727237677083),(955,1908886),(956,1139547607003398258),(957,14698463346),(958,13892763783),(959,1441220608355901472),(961,1441184319908610073),(972,702645112874147868),(983,123155772538913),(993,8634112156672665083962),(1002,8634112154473641828406),(1010,432),(1023,13892706439),(1035,1080987066475348001),(1039,563012082338324512),(1043,1908946),(1046,196819561537571),(1047,1139547610090455154),(1048,15089999657227509891106),(1049,3383583),(1051,9335169526508390031475),(1052,1139547610761625714),(1053,1441184869798633497),(1054,15638159474),(1057,708176663915671796788658708502),(1058,1053921485226065969),(1059,14698070130),(1060,3449209),(1063,8264979067335235330075),(1064,931005871798895159290219675704),(1065,1135030811894186098),(1066,8486484160886587252763),(1067,119856834953331),(1068,1711543788650274848),(1071,139104932921458),(1072,9298276029012705771609),(1073,32989040082969),(1077,1711436585663037499),(1078,108203325485551235583762470),(1080,3547423),(1081,1080949679992578107),(1082,517946396499173398),(1083,517946396431818774),(1087,1558295503815794719),(1089,1396182408629731366),(1095,37782510797050629058805791),(1096,1139543212648366288),(1098,1139543212648317130),(1102,113813010628743),(1103,3514721),(1106,16175079584),(1111,1134987379708313724),(1112,1008886590141939808),(1113,15101190304),(1117,1135039612953878753),(1118,3416445),(1125,1711436585998639164),(1127,16712081592),(1136,1711436585461702716),(1137,1035930179346415677),(1140,13208413754460270542886),(1142,8633787858466026315806),(1145,132506722033840),(1147,16175169712),(1153,563013729122713632),(1154,3039543),(1155,13651113095330338922551),(1159,9298275992726473170974),(1160,1117021357562339383),(1161,8265127720761850642528),(1163,16711999714),(1168,1139543212648317098),(1174,11585073225236054728730),(1176,132506990731409),(1178,679959),(1179,9298086821201158496334),(1183,1695894),(1185,10551893412126692425745),(1187,616564261504849560192244039702),(1189,16710967353),(1194,1058466322915647686),(1205,13356005721448725102666),(1206,1121528813870252208),(1214,13577312604388730871887),(1219,111838108835827811588194388),(1230,139104395583661),(1236,13208413754460270772294),(1237,136904701657257),(1240,136901546647657),(1247,1085495068646039697),(1250,1062978719844090062),(1260,9298280541963685781712),(1263,13289054361),(1270,128657491878038),(1272,1622039),(1283,13651113095330943262770),(1284,16711614581),(1292,129207314800782),(1295,13288783955),(1298,9298276032309361516649),(1301,16175128802),(1302,1765440743427858438),(1303,1892502),(1305,16175169735),(1308,16711819448),(1311,828762947891413043),(1317,7600896314770914394139),(1318,8855274911783164182555),(1322,837768498281513018),(1323,810742502202261534),(1327,1139543212648366256),(1336,13577348635934797389872),(1339,12064621012759039246370),(1342,136905372598448),(1345,30225396254380090508771338),(1349,123705595469969),(1352,247604330274300416515931127814),(1354,11437499272096421175318),(1362,981870484633411611),(1381,1058470171944280203),(1383,8670956117324985655441),(1385,252569993078367505851036745734),(1391,15100805265),(1394,792729752825872427),(1395,792729752825061391),(1396,10884029392041627942946),(1397,136905372737712),(1400,13872496542763753201720),(1402,132506990731430),(1403,549957784193497929607120731413282958934050),(1406,1010267275345448851108805279782),(1407,1116992773615460380),(1412,1116992772810154000),(1424,106394327382951211756339232),(1429,1117005969499996217),(1430,581655),(1433,708177872841491411418101317646),(1434,6862891436128740794384),(1437,9150422813660022513722),(1443,9298140900131283918875),(1444,981871590654828571),(1449,8855139796093801996316),(1455,9298240006267967594703),(1457,2454448890835900699883448677187600),(1464,1139547059864403996),(1466,16644497528),(1467,203417369329699),(1469,9298145417475747004540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c0be80bd10ed 0x189c140405182f6 0xac028805504da 0x44018869f064a) (w 0x22c2008c02d008e 0x34c0a9806b0cba 0x1c00887af0e2e 0xb4023815501b2)) (q (w 0x45c32e89128023 0x36402380110246 0xe8a008c007005a 0xbec26a402d9166) (w 0x11e5a485348063 0xb2028c4c91041 0x1a0406f801102aa 0x2941fb402d8c2e))) (q (q (w 0xffa029c01106b6 0x17841ad8053019a 0x80a016c617005a 0x37a029c02d0c2e) (w 0x14c1e586350226 0x24fa016c617005a 0x5541d240218042 0x166016843a80a7)) (q (w 0x96a035c07b04b5 0x87c07d406d838a 0x164093802f023a 0xb4029800702aa) (w 0x185c02981210c2e 0x185c09c4053805a 0x24628f886a80f3 0x24425d84591389)))) (q (q (q (w 0x14c2a48699062e 0x185c1248011030a 0xc8c01540a580b2 0x113c286825304b6) (w 0x147c070867d08ee 0x4cc18b80a5030a 0x29630b80590492 0x148c29085930339)) (q (w 0xac12982ef0a1a 0x13044d4834513be 0x11fc416844f097e 0x129423080230ca6) (w 0x18b205ac44f06de 0x152c1f784090346 0x1fac19883b10abe 0x12ec4be8a7109d6))) (q (q (w 0x11fc05a8477138a 0x614390845901ca 0x198c2a4868d0ce2 0x10dc09980e10cfa) (w 0x14c03c80590492 0x185c40b80110c2e 0x164052804300b2 0x44029801b0c2e)) (q (w 0x554017811c80a7 0x16635281270bc2 0x6c02c809901f5 0x55422585e1000e) (w 0xabc43a802a800f 0x215c2ab80bd01ae 0xbc373821f06ba 0x17843528127000e))))) (q (q (q (q (w 0x92400881550896 0x185c0aa802d0896 0x1d8400d400780a6 0x44016c0b70057) (w 0x1582003c2a1000e 0x109c2e940118ec6 0xabc2ab402f8272 0x107c49a81c080a7)) (q (w 0x34322819a80b3 0x85a03cc5490c7a 0xdc42ce40a580ce 0x13fc40740b58852) (w 0x8a42a5847d09d2 0x28ac40240b9875a 0x115c441850708d6 0x8c32987e50bd2))) (q (q (w 0xeec11a40d38a86 0x203c06981c70546 0x2e42a1852301da 0x1d9c0f4820108a6) (w 0xa443fd87590806 0x15042a4868d0bf2 0x5400b84428173 0xec01e82f0802b)) (q (w 0xf617d88628077 0x50a069c4250e19 0x213c3ed40d98076 0x3ce195869081bf) (w 0x41c33d40fb952a 0x6e42e681cb00ca 0x94c54a829f0576 0x3ba08bc7e50bd2)))) (q (q (q (w 0x111c39a40ef859e 0x196208ec7390d4e 0x17e408c411f834e 0x46607085ef0a92) (w 0x3c2090c81f0e75 0xe64369412385f6 0x5c2092c7b10e72 0x48c39d413395d2)) (q (w 0x11440b0864e8247 0x114c1c982cc8273 0x54e1628164829b 0x24c429d81ab0481) (w 0x134c41b82630596 0x100c03382da82ab 0x8a40cd80b506ca 0x1d1425587b10a2e))) (q (q (w 0x4143ba86450f4e 0x24c44f80df0216 0x1e1a0b0c6070b32 0x19143d387b10336) (w 0x50a0b2c607113e 0x5363038599029a 0xdca0bbc2530729 0x5943d24179860e)) (q (w 0x208417d892c82cb 0x1e4439b417b8f36 0x66617d836c82fb 0x92a0cdc6690d7d) (w 0x31c17b81c703c6 0xdb402b85590a1e 0x1e2c595800d095e 0x1e8435187d70fa2)))))) (q (q (q (q (q (w 0x17a409d87cd0e92 0x1ab43ec41a38fca 0x69e3d087d70f16 0x1ec4255839d0f65) (w 0x55410e8af48357 0x7a0aac4d304c6 0x9c4088401f86a2 0x107c1ed805d00be)) (q (w 0x162a02fc1e906ca 0xdc11881c5846e 0x12bc00682f705ea 0x94c26f841903ba) (w 0x20043b2879b1032 0xecc22941cb8216 0x181c31b814c8407 0xe242db42178216))) (q (q (w 0xc4210ec6690c3a 0x1e9210fc233077a 0x8863d884ab088e 0x792120c59708a5) (w 0xc2426a40838106 0x261a151c7b303cb 0x5ac0ac41af835e 0x5ae0b58338854f)) (q (w 0xf04182868f0a95 0x5ac11589030606 0x1d1423287b30a3e 0x1e841da84ab0f62) (w 0x1afc1da82a70f4a 0x1e843d887870f4a 0x2c220b5c66b09c2 0x145c59585bb0256)))) (q (q (q (w 0x23dc114866b054f 0x7f402742bb89a6 0xb9c04686450b3e 0x17b42d3889f046e) (w 0x17e42ff8601020e 0xbec06881250c82 0x208412983b50b56 0x1d943cd86d30ae2)) (q (w 0x15c3ce404f8276 0x19340d7408d84d6 0x58e0b181810c52 0x1f5a027c08d009d) (w 0xa2a027c04f011a 0x162c2cc81af846e 0x8ac07982b10be2 0x56c2ea41fd845e))) (q (q (w 0x223c06380818102 0x41c08181fd0ace 0x2084129822b024a 0x1d943cd86d30ae2) (w 0x52a092c13b1002 0x1f9430388710c42 0x2bdc482817083fb 0x2dec1fd42cb8b9e)) (q (w 0xb2c0ad803303a6 0xdfc05e80c5018e 0x94c15c822b045e 0x1e743b488030daa) (w 0xed40fe41d388ca 0x74c018816a83fb 0xaec0278125005a 0x74e250866b02d6))))) (q (q (q (q (w 0xae40cc813f0acd 0x4ec0e984490486 0x5ac15d804f024a 0x1f62027c4a10cd6) (w 0x13c3e6878b0232 0xaec0b5866b0942 0xbec28f8902809f 0x1fd43fb85bb024b)) (q (w 0x19ac0b582bb009e 0x4fe2698930809f 0x1534322840302c5 0x180433f8849113e) (w 0x119419c85f90bfa 0x1e843d3802d0816 0x58e3d8851f0f4a 0x7a4346830302f1))) (q (q (w 0x147c25587450a92 0x1ecc0b187b10f66 0x128423284ab027e 0x58e027866b09c2) (w 0x208440084a10231 0x22f4465416b8f36 0x81400841798bf6 0x34434381cd046a)) (q (w 0xbec28f81790efe 0x463c887410f3a 0x2a540d880bd0281 0xce42fc81291106) (w 0x1d2068c2b904a6 0xbdc17a8235038e 0x1da415c808b09c2 0x56c16540759006)))) (q (q (q (w 0xb9c00c81c703f2 0x4a42f68883152a 0x40c03a80970bf2 0x94c2508465020e) (w 0x1d640187690572 0x50c17680650101 0x179c2f185990bde 0x31c11a81c70a1e)) (q (w 0x3e417b82f5018a 0x200c068807506da 0x22c27084a10ed2 0xae409282b904a6) (w 0x58c09f816b0022 0x1384335804f0116 0x1f6417d89028023 0x4fc0088b2b0292))) (q (q (w 0x46335804f02c6 0x1e941d984ed0f61 0x44027c7ad0f42 0x171c17a81e880eb) (w 0x8c42cd867d01e6 0x7743f280e1045a 0x1d943cd881904a6 0x1094526408b9002)) (q (w 0x109443940d18276 0xb43cb80d106da 0x1194250855b0116 0x1d4008866b0406) (w 0x3e6212870881a3 0x4fe12985ed010e 0x17e404b84250edd 0x96c191878b027e))))))) (q (q (q (q (q (q (w 0x1d401680d10fae 0x1e6c08c882081a3 0x49440d413f9002 0x496250813f0d52) (w 0x15143a082830f39 0xbd409941498572 0x7a412987691006 0x8c40a480710d0e)) (q (w 0x17e434c85e9045a 0x15243f2808d0806 0x19ac09f81250afe 0x1d400884a108ca) (w 0x4643c5407181a2 0x1f343ec825b0646 0x1d425080d100e2 0xbd4118813280e3))) (q (q (w 0x25c0ee80d185ee 0x19ac3c785bb04a6 0x15243f285f90bd2 0x1d443f587f50f96) (w 0x4403a80710fe2 0x189c016401188ca 0x92a008c01100e3 0x8b4118806500ce)) (q (w 0xb5203ac1dd06ca 0x28bc1f982a9107a 0x42092c02d08aa 0x10841514011816e) (w 0xf3c00f41498846 0x4fa00fc66b0022 0x1f5c3d8808b0ab6 0xb40a480108117)))) (q (q (q (w 0x1284335801f0116 0x2f420f408b88ca 0xd440e883ff01fa 0x52601684230842) (w 0x22a0b1c6690d65 0x4600f80110292 0x49200fc255047d 0x4422a80550022)) (q (w 0x45a008c0b7005a 0x42045c10300ce 0x45e1be8011800e 0x1c64384808b0e05) (w 0x57420f836516ee 0xffc1fb80bd07ae 0x8c16c86070b32 0x15242fc811506a2))) (q (q (w 0x11943358117009e 0xd440de825a8117 0xd1c3fb412588ae 0x59c15e84330fea) (w 0x17e431e8699034e 0x109408b81250a92 0x22e008802d0116 0x109408bc0310fed)) (q (w 0x9240c2812702d2 0x22e016813b0116 0x1e6c38c8253010d 0x200c0bb41258f62) (w 0x25f2093c79d0ed2 0x25a0a4c45f08c2 0x100c15640d181a2 0xb9a0aec645033a))))) (q (q (q (q (w 0x2dc045416983c2 0xbe4199850a8117 0x5ae2a485f901fa 0x5de15c815f0b49) (w 0x1c20bcc0c70289 0x29420f408b8116 0x108401640a586ca 0x5ac22441858116)) (q (w 0xe8457f86470cd2 0x181c0f485990956 0x614184866b0116 0x1d1400f87a08333) (w 0x21d41ed8365083e 0xf641d0861d025a 0xb42058199011e 0x1e7200fc66b0116))) (q (q (w 0xc240928097061e 0x6140b382bd0846 0x15243f285f90b36 0x22c008802d003e) (w 0x108445d401f8cd6 0x23e016808b0022 0x5c40dc800104b9 0x8c42c585cb0bb2)) (q (w 0x25c14e877f060e 0x1e1c25587b300ae 0x11943d387450f62 0x59c0118595003e) (w 0x19ac04785490bf2 0x26c1324001830a 0x1e443a0817184de 0x3f40b58087073e)))) (q (q (q (w 0x7a427b8aff039a 0x166c30385990612 0x5dc02841998fca 0xaf4000819900ee) (w 0x6142a485f902ce 0x44016801f011e 0x142000c66b0116 0x200fc6a90572)) (q (w 0x1e82000c007016e 0x1f6a016c7a3021e 0x19ac3c340518176 0x1e2c3ba814c8117) (w 0x18dc335878d0f1e 0xbe4159408f8c0e 0x43e21287028177 0x2ec0fc894316c5))) (q (q (w 0x14a407e850b05fa 0x16642a485f90e06 0x1e3c3f2859b0c0e 0x1d043cd87910f16) (w 0x23c045866b084a 0x8ec153408f89c2 0x23c14882630452 0x536000845903ea)) (q (w 0x64c385870f00f1 0x24b42ac816b0ede 0x3fc0168115024a 0x18dc2a485f90522) (w 0xb63f2859b0c0e 0xbbc1ed81f90be9 0x59402b80970c46 0x1eac25587a90f86)))))) (q (q (q (q (q (w 0x1e9c3a287a10f62 0x15242fc82910f46 0x38433180230ca6 0xb6016812d0002) (w 0x1f743f3812b0729 0x15242fc82170e9a 0x1e612980230b2a 0xe52095c1a30f91)) (q (w 0x1d443f587f51286 0x94c095807901be 0x15242fc8291005a 0x8c2ca86070b32) (w 0x6843228180805b 0x9c428640798602 0x100c03c830b0a46 0x25c2c382ef0402))) (q (q (w 0x1e943d487c300ae 0x1e9c3a287a10f62 0x152431e85f90ab6 0x1e601182d90ca6) (w 0x6d419080c50681 0x169417a82f70366 0x2bfc04b8883089e 0x1c4438986fd0e1e)) (q (w 0x15242fc8291024a 0x1f942cd80230b2a 0x1094384816b04a6 0x198c016807902d6) (w 0x4047814d01c2 0x248203cc4e10ab6 0x422c81f509fa 0x12ec22084a4811f)))) (q (q (q (w 0x1e1c02b822911ee 0x1f0c07086630cd6 0x1e400087b10f56 0xc34123414d811e) (w 0x12bc00982f1094a 0xf141d34177801a 0x198c0bb818586d2 0x113c07084f500b6)) (q (w 0x202c409810b095e 0x68e27080010fce 0x18dc02d818510fd 0x6163ed8607095e) (w 0xe9c0dcc3ad09d9 0x13d4331817706d2 0x1f540c4805b01c2 0x19ac3c687750f2a))) (q (q (w 0x409d81850346 0x23c03c84e10ab6 0x2b9412d4177829a 0x12bc0c2c55900b6) (w 0x150c07341bd8216 0x6f43ef85f3089e 0x220c05a81b10172 0x194c16c8229017a)) (q (w 0x8c02b85a50b2a 0x40d182b904a6 0x5dc04780790ab6 0x15f413b40b5829a) (w 0x7840f185f90496 0x15642a48015018a 0x1fd43f684af001a 0x37c3f787510fd6))))) (q (q (q (q (w 0x40bb80b50fb6 0x5340478079071e 0x5de07e8b70816b 0x2dd40d1c4250249) (w 0x1e520e8c7e50b36 0xf5c17141d38cd6 0x2f433587d507f2 0xd341d4805b028a)) (q (w 0xb643038599078a 0x95c06442178046 0x78c087808702a6 0x4c33587d505e2) (w 0x17e410b841f0286 0x166c30385990a92 0x11040e981370fca 0x12a40f185ea8193))) (q (q (w 0x12ec21f8369094a 0x71c47b80b9018a 0xbdc2c385a50032 0xae4441822905ea) (w 0x3241298057012e 0x3842fc85950cc6 0x74400085490046 0x1e4047814d016a)) (q (w 0x43e07e80d28193 0x7dc114828d04b5 0x16ec05080570a1e 0x50c02d866b0f1e) (w 0x8c2cc8595021e 0x1fc0e880c90c0e 0x1e4047814d016a 0x100c29180ec80f3)))) (q (q (q (w 0x88402b809710a2 0x19ac047c7870956 0x1eb42a485f90d1a 0x1e9c3a287b10f4a) (w 0x1e6a05ac0790002 0x2c843c540c98cd6 0x1e412d8323026f 0x1f5a0a6c5490c7a)) (q (w 0x162a0a9c7e70396 0x1a8c29c82390292 0x2b9c2ac41498276 0x640e381490286) (w 0xbd417b81b10322 0x25c44182290b4a 0x96c0a980570572 0x1e40a6829104a6))) (q (q (w 0x16642a486710bf2 0x52601185950c0e 0x148c0fc85a90af5 0x1e3c34a855900ae) (w 0x1f2c049825b0646 0x1f6c06f87eb0fea 0x1a342fc80790292 0x165430385990a92)) (q (w 0x2020a4c0010046 0x14d4062803705ee 0x4c335879b0ab2 0x1f9c421810b095e) (w 0x181c2cc813b0eca 0x18dc01c887e829b 0x18341ba41538c0e 0x9dc034830d0b42)))))))) (q (q (q (q (q (q (q (w 0x87c009815300d3 0x1e5c257800d09ea 0x15243a0878d0eea 0x8e43ee858a82a7) (w 0x6140a141cb8216 0x64400c81c70396 0x169417a82f70362 0xae404b88830452)) (q (w 0x19ac0a9825300ae 0x16642a485f9029a 0xe3c01185950c0e 0x8b4118833c8033) (w 0x1a5402b85590a46 0x1fc4257866b0f1e 0x1f6c06f87eb0fea 0x152434681490032))) (q (q (w 0x2d425080790002 0x8e403281428033 0x7a417a858b046e 0x3cc1168231018e) (w 0xc8c3cd81dd00ea 0x1d9440087d704b6 0x181c2cc88190f62 0x1e6a05ac7e50b36)) (q (w 0x77c2ac81498646 0xaac1bb84b902ee 0x128422c87b1016a 0x53603c804e816b) (w 0x13ac35f83ad159d 0x12ec2a48671043e 0x53415583770962 0x11643d687a908fe)))) (q (q (q (w 0x403c8019016a 0x250c083832e829b 0x143c1ca82f70366 0xd9c12d80970b4a) (w 0x201c33587970d52 0x17e43e9875d0ffa 0x165430385990a92 0x2b4a0a9c0010046)) (q (w 0x8b411880c705ea 0x15c03a80971106 0x1fe43aa879304a6 0x16542a485f90f9e) (w 0x100c07641858046 0x15c04b844705ea 0x10cc3e6878b1656 0xc8c0c2847f105a))) (q (q (w 0x6405a815304b6 0x152431e85f900f2 0x40a680230ca6 0x20c44e864a82a7) (w 0x20e1bb807f0156 0x74622c83230555 0x74e365807b1431 0x97c03d842516a5)) (q (w 0x74c23f84eb075a 0x77c05d8083043e 0xddc25884b90976 0x152433881530556) (w 0x6405a8459029a 0x45203dc00100f2 0x6412d8323084a 0x6603d85490bf2))))) (q (q (q (q (w 0x1e42ad802d0f2d 0x19ac09584330032 0xb600c85490c7a 0x1d143d8808f0f59) (w 0x152434685f90f4e 0x9dc2ee824a80f7 0x3142ac81e103c6 0x1e6c08584af018e)) (q (w 0x1d943f388131086 0x15242fc813b1002 0x1e5a041c6070b32 0x9da047c6a90196) (w 0xeac0198369061a 0xce02d838f070a 0x6244d48015068a 0x1e4c3a0878d0faa))) (q (q (w 0x8c329813b0f2a 0x1ec041808f043e 0x1524016838f0cd6 0x2d603c80010032) (w 0x15640a181e304ed 0x31c06280b90396 0x8c422382f50322 0x25c441829b045a)) (q (w 0x2d412980570572 0x1ec041808f043e 0x17e4016838f0cd6 0x165430385990a92) (w 0x403c80190046 0xc8c2dd80e2805b 0x74028825b0066 0x26a4257886d068a)))) (q (q (q (w 0x1d443fa87ed0fe2 0x1f6c06f87ef0f4a 0x8c329802d0bca 0xb600080790032) (w 0x18f440c84330fad 0xbdc19740338a92 0x16940f482ef0642 0x203c3548797089e)) (q (w 0x8c32987d3100e 0x412d80e10cc6 0x18f4219878a80a3 0x113c073407b8a92) (w 0x20e22380bd0172 0x1ec12982b90536 0xcc028818508fe 0x194c2ca866b009e))) (q (q (w 0x1e400c802305b2 0x29dc1a440338002 0x214400e822d04f6 0x21b41778057012e) (w 0x1f0c3c384ab0cca 0x1ec43d587ad0f52 0x1a342fc87a70e8a 0x13e01186530a92)) (q (w 0x1463f2859b0345 0x94c02b82b901a1 0x201c3fc87550f26 0x8c2ca85490bf2) (w 0x169405e877c80f7 0x2ac35487970c96 0x195c12d408f80fe 0x1f544d483450372)))))) (q (q (q (q (q (w 0x1ec2a4821f0d7a 0x2ae00080230ca6 0x94c15c80830b49 0x1ec047847f0156) (w 0xe3c335804f00a2 0x8c16c86530066 0xb400080790032 0x26a4596841e8067)) (q (w 0x1fd43f687f1021e 0xb401985e50f4a 0x1e400c80230ca6 0x3ac20840198002) (w 0x57433587870956 0x1ecc3d487a10a3e 0x18f43d387450f62 0x400c85490d1a))) (q (q (w 0x162c11c8942805b 0xbdc0da81c7046a 0x94c04b888305ea 0x20343ce88030ed2) (w 0x1d0416184cc8067 0xbec343877f0ac2 0xcc28f86ad0c8a 0x19ac0d3813f011a)) (q (w 0x18f42fc84e1005a 0x181c2cc85490d32 0x128400c80230b2a 0xbec2b1402d8002) (w 0x1e943fa87f70a3e 0x152434c802d0067 0x1343f3402d8032 0x4640a4404d9042)))) (q (q (q (w 0xbec02682ab009f 0x128440087b11042 0x15d4201823c809b 0x1462a4869908a6) (w 0x1e8c1bb85010961 0x1e9c3d9851f00a2 0x712028c4a108b2 0xbd417b80370b52)) (q (w 0x2343ce809705da 0x1da4599800d0cd6 0x4ec3f48b471006 0x181c2cc85490bf2) (w 0x1f942cd80230b2a 0x20e17d858280f3 0x8e42c5408f80f2 0x8ac17a80c70157))) (q (q (w 0x25c07d82ed0afa 0x200c3b4879d024e 0x23425d81df0122 0xddc0e884b10972) (w 0x11640268051011e 0x152434c85f90942 0x1f942cd80230b2a 0x152434c80330002)) (q (w 0xb601684e10032 0x1fc08d85790e8d 0x136191878e8067 0x1a6420182830a95) (w 0x147c2a4845b0d1a 0x1eb43d987a908fe 0x1e2028c7450f62 0x18f421987d916be))))) (q (q (q (q (w 0x1164410881b0a92 0x464064407980a2 0x14403c80831002 0xb425080190002) (w 0x96c0a7804c80f3 0x1fdc28f847f05f6 0x1e943fa87ed0fe2 0x64000802d00f2)) (q (w 0x130c15283be805b 0x57418f848708a6 0x176c2ef85d90c36 0x8941c38452809b) (w 0x6ac2a583070806 0x96414882b9012e 0x1dfc28680a3009a 0x227c34682d90cc6))) (q (q (w 0x8c07084e10c06 0x147c30384450a92 0x1ea43e180510fca 0x1d143d887ab0f66) (w 0x18ac1ee404d8f4e 0x3141f68593037a 0x143417a82f70362 0xbbc11483db0a22)) (q (w 0x94c15c80970a1e 0xb64335879d011a 0x8c30185e90ca6 0x1da440a87e5089e) (w 0x13440688211006 0x1460008019005a 0x1e60f084c5094d 0x41c2c581af0469)))) (q (q (q (w 0xc8c3cd817b0562 0x198c0e6807904b6 0x9ac0f485990b36 0x181c22787e501c2) (w 0x20043b2880b1026 0x13402882fb09c2 0x20c0008019005a 0x64016804d00a2)) (q (w 0x2f450f40518002 0x94c15c83db0a22 0x26a41a2866b0f3a 0x208440a881b089e) (w 0x8c16c8653101a 0x204c470881880f3 0xbec2c185490d32 0x4026805100f2))) (q (q (w 0x1fd2016c02d0032 0x6401687a5022e 0xb621387188033 0x116449081df0176) (w 0x129c2a782f0809b 0x19b4344852d05ba 0xb6417a82f70b26 0x10843f340518046)) (q (w 0x95c12782650216 0xb643b288010a1a 0x81425340798046 0x71c067408383c2) (w 0x145c02881cf011f 0xe82048c44f03d2 0x244335812507b2 0x1f94070859b0cc6))))))) (q (q (q (q (q (q (w 0x64270804d1026 0x440587651002 0xb2026c8210f62 0x322016c7b105f2) (w 0x200401684f701e6 0x12843f2859b0f62 0x1b4c1c48718805b 0x1ec401680e30d72)) (q (w 0x56a016c5490bf2 0x50c17880130072 0x95c16f82dd083e 0x164c0d086890a5a) (w 0x181c2cc82f505ee 0x1f9a01cc02305b2 0x142413281ed02ee 0x79c344852d04ae))) (q (q (w 0xe427b807904f2 0x20843b288010392 0xb6432986070c6e 0xe203cc44f0046) (w 0x1e40f485170462 0x20640168813089e 0x202c3d88821009a 0x6400088010eca)) (q (w 0x28cc1d48380805b 0x98c10d8421079e 0x248444a81f109a6 0x64000845903ea) (w 0x56c02e8142809b 0xa2c06080bf050e 0x1e60d0858b046a 0x145c03c822f0721)))) (q (q (q (w 0xbdc1ec86f9058a 0x1ecc270830905ea 0x15242fc87691006 0x1cda05ac6070b32) (w 0x1c6c25980bb006e 0xb1416186f907b2 0x2d40f484f70582 0x1ecc09d86070b32)) (q (w 0x187454a40b99006 0x128402680b88193 0x1272026c019005a 0x2e61ec80630842) (w 0x32e1e48421098d 0x19a435f80b90f42 0x7da067c6070b32 0x149c1478a4b008a))) (q (q (w 0xbbc30e8473046a 0x1c1418083230f0e 0x16643f284e10276 0x1e9c01186530c0e) (w 0x145c10086e30e8a 0x9c41ed40458d42 0x1e1c177861d0616 0x2674022812d0646)) (q (w 0x1d143d380230ca6 0x145c10087c30f52 0x11612d80cf0d42 0x1140f4866b0955) (w 0x40268019005a 0x2e40658708808b 0x2e61ec86690d66 0xb143038599025e))))) (q (q (q (q (w 0x23a065c2f90032 0x1c3c36b80790906 0x23e38987110dfa 0x23c067c32300ed) (w 0x15242fc84e10192 0x8c2ca86070b32 0x181c2cc80b90a2e 0xbd417b80cb04b6)) (q (w 0x134016801905f2 0x2bfa047c0450002 0x1e440d040b98646 0x4c12b815b0646) (w 0x21c0c981f9006e 0x2e405d839f0c8e 0x1f942cd86070b32 0x17e404b84f704b6))) (q (q (w 0x7a416182c10a92 0x96c06780188173 0x11404780970172 0x11601685490bf2) (w 0x3f4043825705a5 0xb0c37c83d90e36 0x2d40f482c1058a 0x1143d987e50b36)) (q (w 0x1160168019009a 0x29c427882070715 0x11fc16082c30656 0x103c139837a809b) (w 0x1b8c27580c1017e 0x109c25d8285093a 0x164c2b584210cd2 0x147429185210d7e)))) (q (q (q (w 0x2144071822d0462 0x19c4179804d0a2e 0x181c2cc85490d1a 0x11fc3a287a70032) (w 0x1ea401680450f5a 0x66a047c4a10002 0x7a427b86a10466 0x29c42608a90816b)) (q (w 0xae416082c30656 0x1d143d385490ce2 0x8740db40b9816a 0x16fc21085cd0f46) (w 0x8b411885230d7e 0x2e428b885101c6 0x1f0c4368665003a 0x1eb405a808f0f56))) (q (q (w 0x643d387450f52 0x15243468045005a 0x8c32986070b32 0x109c388408f8002) (w 0x1bf4387804c816b 0x128405a8427082a 0x109c3358702816b 0xbe401185950192)) (q (w 0x105407181628173 0x2d405c80bf884e 0x2d62a4867105f2 0x166405d833d0c8d) (w 0x109c3cc40b98c0e 0x1bcc376822d0172 0x30616182c50582 0x32e38a823302c5)))))) (q (q (q (q (q (w 0xdc00982570101 0x191c043819303f2 0x181c2cc80bb073e 0x32a067c7e50b36) (w 0x13dc06080cf084e 0xb425080b503d2 0x23c00c8001008a 0x30600e8a2c816b)) (q (w 0x21b4068c5bf1352 0x1c4c37e870f089e 0x8c329841511c6 0xbe421382c30572) (w 0x11a2075c2f705ea 0x21b422785bf0182 0x1bf4387847f0462 0x109c20a88e30e26))) (q (q (w 0x8c32985950192 0x145c17b82f505f2 0xbe407580bf01d6 0x21b404180d0817f) (w 0x1bb436d86ef089e 0x1fe2060c6f10de6 0x22413281b110da 0x16c12b825b044e)) (q (w 0x21c067819303be 0x32c07e80bb0c8e 0x194c30385990276 0xb043f2859b0046) (w 0x13dc11481e90586 0xb1416180c1084e 0x7a427b80970582 0x6404780b5017e)))) (q (q (q (w 0x15242fc8045005a 0x38433180230ca6 0x38c1c840878002 0x15243388309009a) (w 0x206c3b48803101a 0x19ac3ce404d8942 0xb400c804d012e 0x21c00085490bf2)) (q (w 0xb0c548404d808a 0x743b488030572 0x2263d982f705ea 0x23e1c384bf09d5) (w 0x2bc40f383ef0339 0xbd4044851700fa 0x200c3d985490d1a 0x113c4d4886d0ed2))) (q (q (w 0x8c329880d102a 0x8b4548407d9036 0x13dc04b82c10586 0x74047807d03d2) (w 0x2054227886d1352 0x1da440d8a25009a 0x198c043880d1006 0x3842fc86710ca6)) (q (w 0xb400085490046 0x7e403c401d808a 0x181c2cc810b05d6 0x73417d87e50b36) (w 0x17e43c1868704d6 0x108c3f3402d8a92 0x1c641ec86f7005a 0x1d943d8826b019e))))) (q (q (q (q (w 0x13ea016c4e11002 0x152c114847d0a02 0x147c34686a10a2e 0x792022c01d0a92) (w 0xb42ad804507b2 0xc400e80190942 0x128400c801d005a 0x73415f8078805b)) (q (w 0x3f417e82c6808b 0xf640cc87190522 0x198c04180450dee 0x7342cc85f90b36) (w 0x113c3f280e103d2 0xbec13586070a92 0x1d9440587b11026 0x156c00c80011002))) (q (q (w 0x11601684e1003a 0x176c2b084c50b85 0xb0c1ec82590612 0x1e9c2ad86a10572) (w 0x130c243404d8e8a 0x152c18383eb044a 0x28c02681e9073a 0x1a6416c877f0a1a)) (q (w 0x8c22285f90d1a 0x1ea43d587c30a92 0x114018851f0e8a 0x740008019005a) (w 0x2004250804e8033 0x204a016c7b104b6 0x206417d802d014e 0x6c451f402d8f62)))) (q (q (q (w 0xd141eb88e90ce6 0x1a8406b89df07f6 0xb642a582af0956 0x8c23f868d0ca6) (w 0x147c3d487ad0a92 0x400c802d0062 0x5640454019803a 0x1d1a00ec5490bf2)) (q (w 0x61c0a38697037e 0x10cc59d86bf0f42 0x7429c8587043e 0x18f43d880ff168e) (w 0x109c3d2401d8a92 0x2d1c07f801d005b 0x1e843358160803b 0x27b2018c43d0f46))) (q (q (w 0xc43358213000a 0x1600082810032 0x25c428827b01d9 0x19ac3c384ab00ae) (w 0x1429c85870806 0x17e43d887450f4e 0x400e85490d1a 0x165a380ff005a)) (q (w 0x220a00ec66b0ee9 0x31c0e5802d8366 0x169410082f505be 0x1d3402b82b9012e) (w 0x16542a485f90216 0x1f9c3ef801d0046 0x1600080050216 0x1e1c00ec1590049))))))))) (q (q (q (q (q (q (q (q (w 0x17e43d880190cd6 0x1e82012c0010a92 0xc63bd834d0866 0x1eb401884210f49) (w 0x1ecc2a4863d004a 0x2dc441040258032 0x74024403181fa 0x762a485f90cd6)) (q (w 0x72022c42101a5 0x82a00ec0190002 0x9c14080b304da 0xf842c386df10c2) (w 0x108c3fb404d887a 0x7438d804d009f 0x14012803101fa 0x1c2200ec0010032))) (q (q (w 0x109438a8433081a 0x9407e85490c7a 0x11400e8019000a 0x136002802501fa) (w 0x61c13a80410109 0x1b74066866b115e 0x9c36a83e1108e 0x10f42c3821f10c2)) (q (w 0x13438d804f1036 0x3f40188549003a 0x3dc00c8005004a 0x1ddc47983fe800b) (w 0x92a00ec0570452 0x7740328231045a 0x17411b82e4804b 0xc620f87e501c6)))) (q (q (q (w 0x2f449f80190035 0x2f449f4041883e 0x1060028040809b 0x1400c815f083d) (w 0xccc0f440058082 0x1f9c085866b0f36 0x10600287b105f6 0x1a8a027c38f0035)) (q (w 0x13e09d804f0042 0x162c1ec82310f59 0x8dc30e8309060e 0x1e1c0b28057012e) (w 0x1dfc3d387450f46 0x142ad85490bf2 0x146c161817c80af 0xbec04686870d5a))) (q (q (w 0x1dfc250806500ae 0x50c20f85490bf2 0x166400c8041009e 0x142ad866b0c0e) (w 0x10402681a68083 0x15242fc804f083e 0x64002855b0cd6 0x374194829a8083)) (q (w 0x444016858a809f 0x41402780c7046e 0x25c18380590212 0x1e8c3c384ab0efe) (w 0x1e9c3a287b10f52 0x15242fc80230b2a 0x6433580050002 0x1dd408586ae805b))))) (q (q (q (q (w 0x9dc1c1878c809f 0x65404d80370026 0x137c28d81430666 0x39402781ef083e) (w 0xb417d86870742 0x17e415e86070b32 0x104002855b0a92 0x11842b0402d8cd6)) (q (w 0x27c11f404188c6 0x10bc09683db06ca 0x2f43c387450ab6 0x26fc35f404f8f42) (w 0x194412d85c10cca 0x25c1a285f91066 0x13c21183090ef6 0xa0405e810d0f42))) (q (q (w 0x154423883d089a 0x102c002855b0002 0x1e1c3d88019005a 0x107c07b866b0956) (w 0x13e016801902be 0x211c06a80cd0cbd 0x1ab41408aff04da 0x7a4024805502d6)) (q (w 0xe842a485f905f6 0x19ac02782fb03d2 0x400c8005005a 0x66136842e800b) (w 0x1b8a016c05b1431 0x12027c6bf0cd2 0xabc51c4005800e 0x224452f82290a2e)))) (q (q (q (w 0x15e002848d0ea6 0x15c22b89170009 0x1e6246885e80af 0xce203ec09504b5) (w 0x207c3ec40858462 0xad404240878fa6 0x19e0338178810b 0x36c0ff81f30ccd)) (q (w 0x198c3228093094a 0x38431e859905e2 0x1eac2a4860706de 0x162044c7a10f86) (w 0x19dc318408b8216 0x76c3d0408d88b2 0x902047c5490c7a 0x234049c08f0116))) (q (q (w 0x23600d802b000a 0x1e8c044855b0c61 0x22c044c4e1000a 0x14741eb82d68117) (w 0x113c2f980958a22 0x1f7c3c687e104a6 0x8c16c80890116 0x19ac0158093000a)) (q (w 0x1fda015c01b011a 0x3bc343800f0142 0x1fc40c382e504d2 0x1c3401286c7046e) (w 0x2f4063806300ca 0x34257816b0bf2 0x1e3c1bc85490fca 0x1fac3e587db01be)))))) (q (q (q (q (q (w 0x19ac01587a50ea2 0xb5a006c0050276 0x96a007c3e10a62 0x7f435f802b86d6) (w 0x20c08040638f42 0x1b34032c44f0122 0x1adc0ee822904c6 0x7f435e86cb0d92)) (q (w 0x8c16c865309c2 0x15041b5804b0ab6 0x384331806304b6 0x12e002866b00ae) (w 0x15e3fd81191029 0x12e002804b0c61 0x2f40d883d7128d 0xd44517847907ee))) (q (q (w 0x12c04740898926 0x152431e81368117 0x14741eb82d0811b 0x245c226850d0a22) (w 0x23401182d904a6 0x14025866b0116 0x3ec1a989f08127 0x1ff400581dd0c96)) (q (w 0x1f942cd80230b2a 0x2e2a4863d0866 0x1d54287894b08d5 0x194c2ca8191032e) (w 0x2b2c005409b8046 0xd3c407400b8942 0xcea001c8070006 0x1ff4407806580ca)))) (q (q (q (w 0x96c0058203100e 0xb64329855b0a82 0x116407086630046 0x5ac04d80f9000a) (w 0x34025808d0116 0x2e00280930cd6 0x22e2a4863d03b5 0x1e5a043c0870f41)) (q (w 0x2363c3879d103e 0xad415881f90155 0xbec343842b0a6a 0x1d743fe881b03ba) (w 0x166403385490bf2 0x22c10182530c0e 0x2c043c087011a 0x67a045c66b0096))) (q (q (w 0x189c0064027804e 0xf94133408d8116 0x114a049c515105e 0x7ec040409b8772) (w 0x15640628193006e 0x4e2009c0130a6a 0x15400d4037832e 0x2cd204fc2810103)) (q (w 0x4ec20f8a4b0b82 0x2552051c6070b32 0x10c43d640ab82ae 0x2ce3d186bf0f66) (w 0x1f3c3eb8937140d 0x25604a850c816b 0x1c94398825311da 0x39a05fc02305b2))))) (q (q (q (q (w 0x23b41298a95017a 0xb6432987e50bd2 0x108c42940c18046 0x23b448789068193) (w 0x10b2065c7250e62 0x1ecc3d086bf076e 0x1cac02382e0819b 0xc72023c6fb05fe)) (q (w 0xdbc2de8467076e 0x1e843d580cd0d7e 0x3363d687b30f46 0x96a067c3c90695) (w 0x86412d40d18446 0x356130825a81a7 0x96a06bc57904b5 0xcbc12d40db82e6))) (q (q (w 0x37e248825a81bb 0x682019c03304b5 0x26c0c0822d04f6 0xce4042854b012e) (w 0x17e434680070806 0x1cbc38e85490abe 0xa44353873508fe 0x1439687390e62)) (q (w 0x17e402181588137 0x1439c809b0a92 0xbec00381e88087 0x1c481409b8e76) (w 0x26a072c73b05f6 0xa4439286a70086 0x1bea021c617000a 0x7a417c809b884e)))) (q (q (q (w 0x48c14880e78d4e 0xa4400287250086 0x50a021c617000e 0x1d6c41340eb8026) (w 0x12e2077c5570aaa 0x1cfc1bb8a1901a2 0x1ffc06d40d188b2 0x196c19f86bb0592)) (q (w 0x135c25685ad0ef2 0x7a206dc40d1072 0x21c406d82f302de 0xa4406883190fca) (w 0x2c3d240db8086 0x2c02240f98e4a 0x3ee006804582d6 0x1cb439a84330e51))) (q (q (w 0x152431e80fb01ff 0x6a07dc0db01f2 0x10c06d80fb001e 0x3ba007c617000e) (w 0x117428640db855e 0x108414240fb88c6 0x13c35f80c30712 0x30c1db814a8187)) (q (w 0x30e3d687a10e4a 0x2c428e87770aa1 0x2a5405e83fb07ae 0x30c12980ef055e) (w 0x17a4438800f0c2e 0xb6430386210fca 0x1c06880430046 0x38c09e804e8187))))))) (q (q (q (q (q (q (w 0x1f9443887250e0a 0xa2410a8354809f 0x70416683d706d2 0x18dc237804f1692) (w 0x5d42a486070bf2 0x91415784270842 0x30c30b802f0b5a 0x15ba007c00f0086)) (q (w 0xbe07186bf00d6 0x1e8c1de83b900d1 0x16c01a8a1908a6 0xa5c0da8365083e) (w 0xe3c3d487450942 0x11b44d880b0809f 0xffc1fd834507ae 0x1f942f4829f017a))) (q (q (w 0x2ca034c0230ca6 0xd9402d8a190ade 0xabc0278069052a 0x1e94392808b005e) (w 0x3c3d98565113e 0x185c3d687a90086 0x162c11c80ea805f 0x169410082f5018e)) (q (w 0x1f9443884350a2e 0x94c01182d901f6 0x6d411c841e809f 0xbdc034858b052e) (w 0xabc15880f309ee 0x203440d8085009e 0x46439d87690fee 0x17e42cd82d901f6)))) (q (q (q (w 0x12842a487e50046 0xbc129800f0086 0x38a017c0070c2e 0x44c35f86e3056e) (w 0x2d7c39f40698caa 0x112a058c00f08b2 0x63435f40c3896e 0x218c27b86e30466)) (q (w 0x30c068c1eb0612 0x1eb439280b10f42 0x2c6021802f001e 0x2ccc5a38013083d) (w 0xb6407d81190e76 0x94c3f2802310e2 0x116400784a116be 0x8cc1c840138162))) (q (q (w 0x1f640b581dd0e36 0x46439d87691036 0x4c01182d901f6 0x3c25080b104a6) (w 0x4ba009c617005e 0x5fc0c1830910c6 0x1c009402f8186 0x2c60bf88b28027)) (q (w 0xc2438280f70261 0x1e9c3a28033021a 0x5b2019c00f0026 0xe9c0ec820906d2) (w 0x15d41d683b910b2 0x2cc3d1806b08a6 0x1d1400985410066 0x159444f86370f4e))))) (q (q (q (q (w 0x21434c800f0f66 0x1eb402185490bf2 0xce3d28725011e 0x1fc08d80d7115d) (w 0x1ae39d816b0e36 0x2aa016c02d06c9 0xb4398872d071a 0xac439e8293052a)) (q (w 0x9ac3438041039a 0x2d7c226806b05f6 0x152434c85f90942 0x8c32987e50b36) (w 0xc42b786d4811f 0x206c5998b4700b6 0x3c39d87691006 0x11b2018c7e510e2))) (q (q (w 0x9dc2728017802e 0x14e442a86d106c2 0x194c1b28333006a 0x1a1c17d826b0046) (w 0x1cb201ac5490bf2 0x94401a8735103e 0x1cf40ca8293052a 0x1a1c02081cd0562)) (q (w 0x23c01882fb04d6 0xcc00784a1071e 0x166c2a486990bf2 0x10cc3ec40358fca) (w 0x152431e87f71036 0x139400b87ce80b7 0xcdc1b0807504ee 0x10413580230ca6)))) (q (q (q (w 0xccc08383650d32 0xbec2a485f90d0e 0x29401b8afc802f 0x5c40387d300ce) (w 0x194c4388333020e 0xa5414981950046 0x166c158873d04a2 0x1a1c13581cd0fca)) (q (w 0x152434c80410bf2 0x16c07f801785f6 0xd42a4863d0942 0x4c021800f0a82) (w 0x44c37140338066 0x38c27b82b70612 0x3c06a86bf0466 0x34406440358f5a))) (q (q (w 0x4c00780350f42 0x1a414240358f5a 0x1eb43f28871009a 0x4c39280350036) (w 0xa5439e40358066 0x1040e682b1005a 0x1ac17d826b0d0e 0x1a642fc800f0942)) (q (w 0xd43f2859b0a92 0x206c03a87d8805b 0x57c00b87691006 0x10c2a084a1005a) (w 0xb601a8013001e 0xf405686690db1 0x3c016873b05f6 0xd42a485f90066)))))) (q (q (q (q (q (w 0x2a9408986e8805b 0xf434383330216 0x15242fc803105f6 0x19c01240318066) (w 0x200c40d8b330fb2 0x128401880170ed2 0x21c4009800f0a82 0xb401a80430fca)) (q (w 0x2b454586d88027 0x1cec02382fb007a 0x17e401a802d0026 0x185c019800f0a92) (w 0x17e4057400f800e 0x1c92009c5490d32 0x98a00bc7a50096 0x10c318892101a6))) (q (q (w 0x1c92012c00f08b2 0xb630b87a500c6 0x1f6434382af119d 0x128c2a485f90042) (w 0x9a018c043001e 0x128c02a80190132 0x10c00782910033 0xc6c37c4027804a)) (q (w 0x101c41d403384d6 0x17e439d86f9056e 0xa4c30240358a92 0x41c0818239006e) (w 0xac419980670e7a 0x1b6c37686d9056a 0xf417d86870dde 0x12840138033006a)))) (q (q (q (w 0x15242fc84e10a82 0x194c3f2859b10e2 0x8401680310046 0x10c00786170946) (w 0x643754027804a 0xb401387f7007a 0x9414880210946 0x8400d8043001e)) (q (w 0x28a00cc007004a 0xac00d842302be 0x8430b8725004f 0x10c0078019004a) (w 0x9c057873a8057 0x1a642fc86170946 0xac00c80210a92 0x1c0218025001e))) (q (q (w 0x6630b8724801f 0x3a012c11d0e59 0xe6c2764027816e 0x3c00887390e5a) (w 0x1cea013c0270c2e 0x3c408c82f90136 0x128414887250e5e 0x9c30b800f0022)) (q (w 0x71c0c88132804f 0x145c28782f705ea 0x3ec3f285e903d2 0xae129802305b2) (w 0x9a016c90f01c9 0xc4c52b4027800e 0xb405080df02aa 0xb614887390b5e))))) (q (q (q (q (w 0x4a444181b10281 0x1ae403085f9017a 0x1ce42d7802d0df6 0x1c9400382530522) (w 0x185c013800f0022 0x4430b81ba804f 0x3a008c027001e 0x42013c011122e)) (q (w 0x46226800f0112 0x9a016c0530055 0x22c39240118022 0x25b2013c2490f4a) (w 0xc622983ad00fa 0x3a019cadf0d7d 0x302007c01100e2 0x1c94353873508fe))) (q (q (w 0xa4400287390e62 0x3c05f4011801e 0xd5c03740118022 0xf8c0d240378efa) (w 0xdc345800f07ae 0x114008403780fe 0xd843fb4041804e 0xa4404380438386)) (q (w 0x48439a4045801e 0x9c02080450e5a 0x3b428b4027806e 0x106013873e806f) (w 0x9c020800d0021 0x202a008c617000e 0xbd41a0402780f6 0x6440da809d045a)))) (q (q (q (w 0x143c54a851703d2 0x94c07d87e50bd2 0x17e4042802305b2 0x11619080418a92) (w 0x194c3ae8065100d 0x94c07d80e10cc6 0x42023c02305b2 0xc0c541404b8842)) (q (w 0xac411685d0809b 0xfc02681e909ee 0x12c3d980a912d6 0x1f0c3d587ad010a) (w 0x15242fc87a70f52 0xfe00780e10cc6 0x1c4c4228a8b0c39 0x1f440b581dd00ea))) (q (q (w 0x4d4403404d8e66 0x16e002890e80a7 0x113c01580db004d 0x8c16c82530522) (w 0xb6402b809500c3 0x143402d82530046 0x8c16c805700c2 0x12c01f8253001e)) (q (w 0x2d400f8044807f 0x144407086630522 0x3c01182d9089e 0x185c01f401f84a6) (w 0x13ca022c73f007f 0xfb4039803b8076 0x181c31b85110a1a 0x12fc260802305b2)))))))) (q (q (q (q (w 0x384331836f094a 0x93401d85d08097 0xdbc25284c10096 0x18dc02287a10c46) (w 0x1e9c07086630c0e 0x1e8c3d587c30f52 0x17e43d68085007e 0x203a01dc00f0a92)) (q (w 0x39a025c759009a 0x147416b8291000a 0x184288850d07ae 0xb6412980fb0096) (w 0x4401d80450046 0x109c074404b801e 0x3a2026c00f1222 0x3c0778427055e))) (q (q (w 0x8c16c8253009a 0x6d41908348809b 0xae443689a90082 0x170c30486850a5a) (w 0x38433186530b16 0x15242fc808501f6 0x8c16c844f0a22 0x10617b82f504a6)) (q (w 0x64c3a686230e91 0x17e404b848880c7 0x9c03180410a92 0x10607086630522) (w 0x8c16c844f0129 0x36c015406384a6 0xb64026804100c6 0x1142ad82530046)))) (q (q (w 0x4ec008803f0076 0x37454a403f8096 0xbbc15c80970642 0x1f4c02380530106) (w 0xfc403880f0676 0x17a42a485f90ab6 0x198c01186530fca 0x11401d800f01c2)) (w 0x7f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,7505108120034865465256412724461618),(2,16644522015),(3,33),(4,9187564043223227007144),(5,626465367325197129460195000351),(6,8265123243002826063903),(7,15772106807),(8,8855473106452665491511),(9,136897586749472),(10,517972787932028935),(11,596754806382348026503324188704),(12,12482723870),(13,14631420018),(14,1085449981688995872),(15,23021416407075630486594254608177902362320529973280),(16,207),(17,420),(18,614090803299686581121832976414),(19,614090803521047486367787343904),(20,139104932528309),(21,4243210536554540228640),(22,75264192078230903557906464),(23,623997043733975259334165585952),(24,1121528813869342752),(25,1013412181477638160),(26,76168156491464247265910816),(27,2292159902540046287370526996578336),(28,1382809556954843590091062144868479267229663263),(29,72544035516884413378388000),(30,562982392705581081),(31,76473413563710852479508512),(33,9298240005718076555323),(34,72544035611499042041159712),(36,120408737988662),(39,19109802615004354093543310238412963871),(40,4036603680928788265304912132200573380002644002),(42,1017933924792713330),(43,76170960229920369300398112),(44,50029926801434),(45,9298276008122387439731),(47,282267860447734166629275320337),(48,594280736334843449672236195872),(54,16174932113),(59,123707273224246),(60,1139547611097522290),(64,1017926777967132786),(66,1441214006856851488),(69,67707446794710361238143007),(70,69823731151933641047932959),(72,4036603680928788265304912242890043921801691168),(73,76473745587089785239273586),(79,8634112167672546771058),(80,16980517037),(81,62266542601589531305304086),(83,68727060914236),(88,123708950962333),(91,1892559),(92,2150183023828508639873210566041629),(93,32438411845661),(101,61481906586361469475084013708197158942),(102,492784367682104417401942250588357547319354),(103,9298280541963685732559),(104,41875245869948029670036238535575732255),(108,86442144147048117584379915),(112,416),(113,62126165319697),(120,9150404802557564420126),(122,123708883837042),(124,626465367325197153100903170080),(125,203417369485362),(128,33801217365467661710479232388333880489371964375074),(137,123708950945945),(143,1625818158386462726),(145,76171477040524195503800350),(162,1288047087694561294),(168,136905372598441),(173,1823976541990764550),(179,792357796619945124310748626976),(180,11585037196439035723821),(181,265742616732360733),(184,1193225991038563485151610531389329626622017559),(199,139104932913266),(208,14905419600110310195234),(212,9298280541963685331113),(214,9335174029561348718773),(215,7890565455356656166736593024065546),(234,9335137963375833579550),(235,8634058098081557733406),(244,4026990624),(262,136901345615986),(263,14942272545964605792262),(264,139104932995279),(282,277328793864097631546246447120),(283,14351814606019314769930),(309,68723436552224),(320,15705358563),(336,187),(363,16712106194),(364,3449203),(372,1414163272303001611),(388,138550948626493),(409,18136064266755552825303066),(410,175925887434784),(452,15100780689),(459,1711502556964683836),(492,132506251927705),(493,30790016974870),(526,136905372786802),(527,17594266632214),(533,68723436568618),(555,15705333875),(581,891425031574052344718489354278),(586,74962256073004392680521758),(588,68727060914235),(623,32989308665882),(631,1657386792527716369),(635,4026925088),(642,32438814507037),(647,11437499272096421175334),(651,3758489632),(661,13724918087124272185396),(662,921139219441970303187357696050),(665,136905640812658),(668,8855419042361449373723),(676,413),(681,1121530463808970936),(694,68727262290027),(707,6510280736),(709,14315123789751604543522),(710,2312442300355490579888528234397714),(717,3547451),(729,16174686381),(750,1441182120080048145),(756,3547447),(771,428),(779,159),(784,3514703),(786,3285353),(799,70730646661362233630933022),(809,3449191),(817,3416427),(820,15100747921),(821,183),(835,1441220604195176480),(851,1116992773749678110),(949,1135006073687965820),(993,8634112156672665083962),(1010,432),(1039,563012082338324512),(1047,1139547610090455154),(1048,15089999657227509891106),(1080,3547423),(1106,16175079584),(1127,16712081592),(1147,16175169712),(1163,16711999714),(1185,10551893412126692425745),(1237,136904701657257),(1260,9298280541963685781712),(1284,16711614581),(1322,837768498281513018),(1342,136905372598448),(1397,136905372737712),(1443,9298140900131283918875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xf5c28e82d700b5 0xb6403085110a1a 0xfc02b82530046 0x9a020c03b001e) (w 0x1040178291003e 0xfc02280570022 0xa00fc03b001e 0xfc00f8167005e)) (q (w 0x17e4148803b04a6 0x3c01182d90a92 0x1406540038022 0xe00380028023) (w 0x7e00180010031 0x9e0078457122d 0x1a9a00fc01f0006 0xac14880010c2e))) (q (q (w 0xc00f802708ca 0x13bc0194001800e 0x2dc3d080d10007 0x1ecc25e85490ce2) (w 0xe5a00fc00f0f56 0x1b8c08985550612 0x9e3d982af056e 0x6b2017c0050031)) (q (w 0xa44417809304fe 0xa02019c001001e 0xbc01dc033031e 0x14aa01fc00f0002) (w 0x1a242b6858707de 0x150405383031062 0x1e9c3a287a5005e 0x33401380e28083)))) (q (q (q (w 0xa441c480550d7e 0x1eb43038621097a 0x152434c87b30f56 0xa0400080e10cc6) (w 0x21402087a9001e 0x29c18485490bf2 0x1eac00087ad005e 0x1c9401f87b3001e)) (q (w 0x40208725003e 0x15242fc80850f56 0xfc3d987ad001e 0x5fc00187a0803f) (w 0x29c184801f0162 0x17e433880850082 0x1ecc25e80010a92 0x3c3d587ad007e))) (q (q (w 0x185c39a4003800e 0xda013c005003f 0x1c74397840305ea 0x9407886a70e72) (w 0xa4400280030e5a 0x9600380270c2e 0xcc1408001031d 0x232012c025001e)) (q (w 0x185c39d4027816e 0x2d1c02c87e8805f 0xa04000829100aa 0x14e2019c00f004a) (w 0x1a1c199881f00aa 0x4148803305f6 0x15242fc82810006 0x940178033801e))))) (q (q (q (q (w 0xdc40f801e806f 0x9c019c0330006 0xca017c025005e 0x23400f4037816e) (w 0xbc019881f006e 0x9400180430006 0x1bea00fc007001e 0x1254078838905f2)) (q (w 0xa4400180050c2e 0x4007803b003e 0xbe08980f4804b 0x1c6c38984990e29) (w 0xc000816b005e 0x60078025003e 0x1cec39a84990e65 0x1bc424c86f2803f))) (q (q (w 0x7c0008035007a 0x185c0078003004a 0xb741ed4001800e 0x740eb80bd0952) (w 0x12ec0108729084a 0xbe411488f70df6 0x38407885170cc6 0x1a9c39987390522)) (q (w 0x1400782910e4a 0xe00386170002 0x185c3d280270e49 0x410880f8803b) (w 0x9f4014401f8006 0x7a012c82f0126 0xa4414080250c2e 0x7600e8003001e)))) (q (q (q (w 0x6cc048804f0fdd 0x17a4287802b0322 0x3ec07086630fca 0x7e01182d904a6) (w 0x1fbc005c2110015 0xc2a080a103aa 0x402013c00f0002 0x113c01c802982d2)) (q (w 0x3ec32987e50b36 0xad401182d904a6 0x75400587ec805f 0x400185410142) (w 0x1a14312848a8017 0x113c017852d0322 0xac415a80270016 0x138400781d5003e))) (q (q (w 0x194c2a080a10ab6 0xc000802305b2 0xa2005c01d04a6 0x1f942cd844f00a2) (w 0x3ec07086630ca6 0xad401182d904a6 0x9430b800a804f 0xc00782910502)) (q (w 0x143c15785528017 0x11d400481b10a6e 0x123405084571356 0x17a4007800b00f2) (w 0xc000801d0fca 0x145c1148aea8013 0x2600080030012 0x2e15788cf0001)))))) (q (q (q (q (q (w 0xe00380030012 0xb6400286170195 0x2600780030046 0x1f94438805d01b1) (w 0x8dc12a83da803b 0x198424581b502b6 0xc1c41881a10b16 0x15242fc83350606)) (q (w 0x1432012c0230ca6 0xa601182d91412 0x5142458015023d 0xa412a82950526) (w 0x177400e8025055e 0x1c9400b806d0d7e 0x21c42a485f909c2 0x150401186530fca))) (q (q (w 0x1e9c3a280010012 0x1ea400787c30f56 0x5630b80030f66 0x17e4343801f0e75) (w 0x9c40640178a92 0x5c009801f8ed2 0x4e2a084e100ae 0x1a1c01587690121)) (q (w 0x38433185490bf2 0x8c16c825301f6 0x5430b8012802f 0x2400780030002) (w 0x740124009800e 0x22940c586bf0bba 0x427083350612 0x1e9c3a285490bf2)))) (q (q (q (w 0xc3d9800f0f56 0x33a009c0050a82 0x1c94002800f0006 0xa200ac0010012) (w 0x5433480a3052a 0xabc15b86e307b2 0x2439280050026 0x1ea400787c30002)) (q (w 0xc00840098c2e 0x282431f4011801e 0x7e42c58235035e 0x10ac13582e90326) (w 0xac415a801f05f6 0x442a08017055e 0x1f942cd887109c2 0x94c07d80570002))) (q (q (w 0xc01182d90012 0x260038617001e 0x6843d1820f00b1 0xa6406381c700aa) (w 0x17a4140829107b6 0x243d387450fca 0xcd418383030a2e 0x1ecc00785490bf2)) (q (w 0x3142c640118006 0x15242fc85dd00be 0x1afc036809e8027 0xc0c18380110026) (w 0x17e40048291066a 0x1e9c3a2800f0a92 0x4600080030f66 0x1552009c5b314f9))))) (q (q (q (q (w 0x5440098a550a66 0x2400882af078a 0xa4404080050002 0x64004800f0502) (w 0xa4400281228023 0x4c3b540158006 0x15400d83c5041a 0xa4428b82290352)) (q (w 0x4004800f0502 0xc01a800b0006 0x1a1a004c011002a 0x442a485f90016) (w 0x185c00880150012 0x543924009800e 0x160038617000a 0x1e92005c3cf13b1))) (q (q (w 0x2400280010062 0x42468465005a 0x4600380050012 0x14004841d0001) (w 0xc00540118022 0x40048005001e 0x19ac39140018022 0x9bc05c40038002)) (q (w 0x137c0f481f90462 0x3f417c80bb09ee 0x1c8c024800c800b 0x1c8c045878e8013) (w 0x2e33580210002 0x19ac01080010011 0x5c2004c6170016 0x107c26f81e90462)))) (q (q (q (w 0x1407e82f90a0a 0x1e5c03b87230e06 0x43c387410f22 0x1c30b866b0012) (w 0x1e3c0458048800b 0x84000866b001a 0x9bc4a182348013 0x137c43881f9039a)) (q (w 0x1f9405d81e909ee 0x1e2c38180fd05f2 0x43c387410f22 0x1dc00284e10042) (w 0xc33580090002 0x1508617000e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h100 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4149,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1087 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3618⟩,⟨Z344,(R u82 Z1322 82),Z2654,Z3840⟩,⟨Z628,(R u32 Z1512 32),(R Z2911 u128 128),(R Z3943 u23 23)⟩,⟨Z808,(R (R Z1900 u97 97) u102 102),(R u63 (R u32 Z3273 32) 63),(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u95 Z1166 95),(R u110 Z2358 110),Z3686⟩,⟨(R u1 Z424 1),Z1369,Z2700,Z3879⟩,⟨Z657,(R u127 (R u95 Z1595 95) 127),Z2968,(R Z3963 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1997,Z3384,Z4053⟩⟩,⟨⟨(R u65 Z227 65),(R Z1229 u96 96),(R Z2456 u46 46),Z3760⟩,⟨Z517,(R u32 Z1407 32),Z2757,Z3904⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1669 1) 34),Z3071,Z3983⟩,⟨Z964,(R Z2037 u36 36),Z3489,Z4095⟩⟩,⟨⟨Z307,Z1271,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R u107 Z558 107),Z1455,Z2859,Z3923⟩,⟨(R u32 Z783 32),(R u100 (R u98 Z1837 98) 100),(R Z3199 u61 61),Z4011⟩,⟨Z1032,(R u107 Z2102 107),Z3572,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),(R (R Z2245 u36 36) u43 43),Z3633⟩,⟨Z352,(R u82 Z1329 82),(R Z2671 u36 36),Z3849⟩,⟨Z633,(R u32 Z1516 32),Z2922,Z3949⟩,⟨Z816,(R u34 Z1911 34),Z3319,Z4036⟩⟩,⟨⟨(R u65 Z130 65),Z1182,(R u110 (R (R Z2376 u102 102) u106 106) 110),Z3703⟩,⟨(R u65 Z443 65),Z1381,(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨Z668,(R (R u95 Z1600 95) u96 96),Z2978,Z3969⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3424,Z4059⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R u110 Z2476 110),Z3764⟩,⟨(R Z536 u43 43),Z1424,Z2767,Z3910⟩,⟨Z755,(R (R Z1768 u36 36) u43 43),(R Z3092 u59 59),Z3993⟩,⟨(R u18 Z972 18),Z2045,Z3496,Z4104⟩⟩,⟨⟨(R Z323 u23 23),Z1285,(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z594,(R (R Z1470 u31 31) u61 61),Z2878,Z3930⟩,⟨(R u32 Z787 32),Z1852,(R u110 Z3222 110),Z4015⟩,⟨Z1052,(R (R Z2115 u97 97) u106 106),Z3579,Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4159,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1115 82),(R (R Z2299 u46 46) u61 61),Z3641⟩,⟨Z401,Z1341,Z2680,Z3861⟩,⟨Z643,Z1536,(R (R Z2938 u59 59) u61 61),Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),Z1959,Z3327,Z4042⟩⟩,⟨⟨(R u100 Z187 100),(R u32 Z1200 32),(R u63 Z2385 63),Z3735⟩,⟨(R u65 Z452 65),(R u32 Z1395 32),(R (R Z2747 u119 119) u125 125),Z3895⟩,⟨(R Z695 u46 46),(R u32 Z1623 32),Z2992,Z3975⟩,⟨Z917,Z2014,Z3456,Z4063⟩⟩,⟨⟨Z275,Z1247,Z2511,Z3784⟩,⟨Z544,Z1440,Z2779,Z3915⟩,⟨(R u95 Z767 95),(R u107 (R u100 Z1780 100) 107),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3999⟩,⟨(R u18 Z985 18),(R u100 Z2055 100),Z3517,Z4109⟩⟩,⟨⟨Z331,(R u18 Z1293 18),Z2623,Z3826⟩,⟨(R Z615 u108 108),(R Z1498 u125 125),(R Z2884 u55 55),Z3935⟩,⟨(R u32 Z793 32),Z1867,(R u63 Z3265 63),(R Z4020 u23 23)⟩,⟨Z1065,(R u34 Z2132 34),Z3595,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1157 95),(R u110 Z2309 110),Z3661⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),Z2691,Z3873⟩,⟨Z650,(R Z1549 u96 96),(R (R Z2961 u123 123) u125 125),Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1979 u55 55),Z3337,Z4047⟩⟩,⟨⟨(R u1 Z207 1),Z1215,(R u63 Z2398 63),Z3741⟩,⟨(R (R Z507 u66 66) u106 106),(R u32 Z1401 32),(R (R Z2752 u119 119) u125 125),Z3899⟩,⟨Z718,(R u32 (R Z1631 u31 31) 32),(R (R Z3012 u106 106) u114 114),Z3979⟩,⟨(R Z940 u23 23),Z2025,Z3464,Z4085⟩⟩,⟨⟨(R (R Z299 u66 66) u102 102),Z1256,(R (R Z2538 u97 97) u114 114),Z3793⟩,⟨(R u107 Z551 107),(R Z1445 u96 96),Z2794,Z3919⟩,⟨Z779,(R u107 Z1792 107),(R (R Z3123 u108 108) u128 128),Z4007⟩,⟨(R u82 Z1007 82),Z2070,Z3553,Z4113⟩⟩,⟨⟨Z335,(R u18 Z1303 18),(R (R Z2645 u119 119) u123 123),Z3831⟩,⟨Z619,(R u32 Z1503 32),(R (R Z2906 u119 119) u128 128),Z3939⟩,⟨(R u32 Z797 32),Z1893,(R u63 Z3269 63),(R Z4026 u23 23)⟩,⟨(R u18 Z1077 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3614,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4151,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1088 18),Z2235,Z3619⟩,⟨Z345,(R u82 Z1323 82),Z2656,Z3841⟩,⟨Z630,(R u32 Z1513 32),Z2912,Z3944⟩,⟨Z810,(R (R Z1901 u97 97) u102 102),(R u63 (R u32 Z3274 32) 63),(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1169 95),(R u110 Z2359 110),Z3691⟩,⟨(R u1 Z426 1),Z1370,Z2706,Z3880⟩,⟨Z659,(R u127 (R u95 Z1597 95) 127),Z2969,Z3964⟩,⟨(R u82 Z901 82),(R (R Z2005 u111 111) u119 119),Z3385,Z4055⟩⟩,⟨⟨(R u65 Z231 65),(R Z1230 u96 96),(R Z2458 u46 46),Z3761⟩,⟨Z518,(R u32 Z1412 32),Z2761,Z3906⟩,⟨(R Z748 u31 31),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3085,Z3984⟩,⟨Z966,(R u100 Z2042 100),Z3491,Z4097⟩⟩,⟨⟨Z309,Z1277,(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨Z559,Z1464,Z2871,Z3924⟩,⟨Z784,(R u100 (R u98 Z1838 98) 100),(R (R Z3200 u46 46) u61 61),Z4012⟩,⟨Z1043,(R u107 Z2103 107),Z3574,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),Z2276,Z3635⟩,⟨Z353,(R u82 Z1332 82),(R Z2673 u36 36),Z3854⟩,⟨Z634,Z1525,(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨Z818,(R u34 Z1917 34),Z3321,Z4038⟩⟩,⟨⟨Z172,(R u32 Z1196 32),(R u110 (R (R Z2377 u102 102) u106 106) 110),Z3706⟩,⟨(R u65 Z446 65),(R u95 Z1384 95),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨Z670,(R u32 Z1617 32),Z2989,Z3971⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3445,Z4060⟩⟩,⟨⟨(R u65 Z239 65),Z1236,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3765⟩,⟨Z539,Z1429,Z2768,Z3912⟩,⟨(R u95 Z756 95),(R (R Z1770 u36 36) u43 43),(R Z3093 u59 59),Z3994⟩,⟨(R u18 Z974 18),Z2046,Z3498,Z4105⟩⟩,⟨⟨Z328,Z1287,(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨Z597,(R (R Z1471 u31 31) u61 61),(R Z2880 u55 55),Z3931⟩,⟨Z788,Z1854,(R (R Z3225 u125 125) u128 128),Z4016⟩,⟨Z1058,(R u34 Z2119 34),Z3582,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4160,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),(R (R Z2300 u46 46) u61 61),Z3642⟩,⟨Z402,Z1343,(R u100 Z2681 100),Z3864⟩,⟨Z645,Z1545,Z2946,Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),Z1962,Z3328,Z4044⟩⟩,⟨⟨Z194,(R u32 Z1202 32),(R u63 Z2390 63),Z3737⟩,⟨Z455,Z1398,(R (R Z2748 u119 119) u125 125),Z3896⟩,⟨(R u110 Z715 110),(R u32 (R Z1628 u31 31) 32),Z2995,Z3976⟩,⟨Z926,Z2019,Z3460,Z4064⟩⟩,⟨⟨Z276,Z1248,Z2513,Z3787⟩,⟨(R u107 Z545 107),(R Z1441 u96 96),Z2781,Z3916⟩,⟨(R Z772 u111 111),(R u107 (R u100 Z1781 100) 107),(R (R Z3119 u123 123) u128 128),Z4000⟩,⟨(R u82 Z997 82),(R u100 Z2056 100),Z3521,Z4110⟩⟩,⟨⟨Z332,(R u18 Z1297 18),(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨(R Z616 u108 108),Z1500,Z2897,Z3936⟩,⟨(R u32 Z794 32),Z1868,(R u63 Z3266 63),(R Z4022 u23 23)⟩,⟨Z1069,(R u34 Z2137 34),Z3596,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1158,(R u110 Z2311 110),Z3663⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),(R u100 Z2692 100),Z3874⟩,⟨Z651,(R Z1550 u96 96),(R (R Z2964 u123 123) u125 125),Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1982 u55 55),Z3339,Z4048⟩⟩,⟨⟨(R u1 Z211 1),Z1218,(R u63 Z2402 63),Z3756⟩,⟨(R (R Z510 u66 66) u106 106),Z1403,Z2753,(R Z3900 u23 23)⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R (R Z3015 u106 106) u114 114),Z3980⟩,⟨Z952,Z2026,Z3465,Z4087⟩⟩,⟨⟨Z300,Z1259,(R (R Z2539 u97 97) u114 114),Z3794⟩,⟨(R u107 Z554 107),Z1447,(R (R Z2802 u102 102) u114 114),Z3920⟩,⟨(R u32 Z780 32),(R u100 (R u98 Z1826 98) 100),Z3177,Z4008⟩,⟨(R u82 Z1008 82),Z2083,Z3559,Z4124⟩⟩,⟨⟨Z336,(R u18 Z1306 18),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨Z620,(R u32 Z1504 32),(R (R Z2907 u119 119) u128 128),Z3940⟩,⟨Z804,Z1894,(R u63 Z3270 63),(R Z4028 u23 23)⟩,⟨(R u18 Z1081 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3615,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4153,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),Z2236,Z3620⟩,⟨Z346,(R u82 Z1325 82),Z2665,Z3847⟩,⟨Z631,(R u32 Z1514 32),Z2920,Z3945⟩,⟨Z812,(R (R Z1903 u97 97) u102 102),Z3317,(R Z4033 u23 23)⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1172 95),(R u110 Z2365 110),Z3692⟩,⟨(R u65 Z440 65),(R u95 Z1373 95),(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨Z664,(R u127 (R u95 Z1598 95) 127),Z2971,Z3965⟩,⟨(R u82 Z902 82),(R Z2006 u111 111),Z3390,Z4056⟩⟩,⟨⟨(R u65 Z232 65),(R Z1232 u96 96),(R Z2459 u46 46),Z3762⟩,⟨Z524,(R u32 Z1413 32),Z2762,Z3908⟩,⟨(R Z749 u31 31),Z1746,Z3087,Z3985⟩,⟨Z967,(R u100 Z2043 100),Z3493,Z4099⟩⟩,⟨⟨Z315,Z1280,Z2594,Z3806⟩,⟨Z565,(R Z1468 u31 31),Z2872,Z3926⟩,⟨(R u32 Z785 32),(R u100 (R u98 Z1841 98) 100),(R (R Z3201 u46 46) u61 61),Z4013⟩,⟨(R Z1044 u23 23),(R u107 Z2106 107),Z3575,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4157,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),Z2294,Z3637⟩,⟨Z377,(R u82 Z1334 82),Z2678,Z3858⟩,⟨Z637,Z1533,(R (R Z2934 u59 59) u61 61),Z3952⟩,⟨Z821,(R u34 Z1918 34),Z3324,Z4040⟩⟩,⟨⟨(R u100 Z176 100),(R u32 Z1197 32),(R u110 (R (R Z2380 u102 102) u106 106) 110),Z3726⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),Z2732,Z3885⟩,⟨Z671,(R u32 Z1618 32),Z2990,Z3972⟩,⟨(R u82 Z910 82),Z2011,Z3451,Z4061⟩⟩,⟨⟨Z244,Z1239,Z2488,Z3773⟩,⟨(R u107 Z542 107),Z1430,Z2776,Z3913⟩,⟨(R u95 Z758 95),(R u107 (R u100 Z1777 100) 107),(R Z3094 u59 59),Z3997⟩,⟨(R u18 Z981 18),Z2047,Z3500,Z4106⟩⟩,⟨⟨Z329,Z1288,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R Z613 u108 108),(R (R Z1473 u31 31) u61 61),(R Z2881 u55 55),Z3932⟩,⟨(R u32 Z789 32),Z1855,(R u63 Z3235 63),(R Z4017 u23 23)⟩,⟨Z1059,(R u34 Z2125 34),Z3589,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),(R Z2302 u61 61),Z3644⟩,⟨Z404,Z1344,Z2682,Z3866⟩,⟨Z646,Z1546,(R (R Z2959 u123 123) u125 125),Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),Z1965,Z3333,Z4045⟩⟩,⟨⟨(R u1 Z205 1),(R Z1205 u23 23),(R u63 Z2392 63),Z3738⟩,⟨Z486,(R u32 Z1399 32),(R (R Z2750 u119 119) u125 125),Z3897⟩,⟨(R u110 Z716 110),(R u32 (R Z1629 u31 31) 32),Z2998,Z3977⟩,⟨Z937,Z2020,Z3462,Z4079⟩⟩,⟨⟨Z287,Z1251,Z2525,Z3789⟩,⟨(R u107 Z547 107),(R Z1442 u96 96),Z2783,Z3917⟩,⟨Z777,(R u107 Z1789 107),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4005⟩,⟨(R u82 Z998 82),Z2057,Z3524,Z4111⟩⟩,⟨⟨Z333,(R u18 Z1299 18),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R Z617 u108 108),(R u32 Z1501 32),Z2898,Z3937⟩,⟨Z795,Z1875,(R u63 Z3267 63),(R Z4024 u23 23)⟩,⟨Z1070,(R u107 Z2211 107),Z3602,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1160 95),Z2320,Z3680⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R u100 Z2693 100),Z3875⟩,⟨Z652,(R u127 (R u95 Z1592 95) 127),Z2965,Z3961⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1983 u55 55),Z3341,Z4049⟩⟩,⟨⟨(R u1 Z212 1),Z1224,Z2435,Z3758⟩,⟨Z512,Z1404,Z2755,Z3901⟩,⟨Z726,(R u34 (R u1 Z1666 1) 34),(R (R Z3016 u106 106) u114 114),(R Z3981 u23 23)⟩,⟨Z961,Z2031,Z3467,Z4091⟩⟩,⟨⟨Z302,Z1260,(R u34 (R u18 Z2551 18) 34),Z3795⟩,⟨(R u107 Z556 107),Z1452,(R (R Z2804 u102 102) u114 114),Z3921⟩,⟨Z781,(R u100 (R u98 Z1828 98) 100),Z3195,Z4009⟩,⟨Z1021,(R Z2086 u43 43),Z3560,Z4125⟩⟩,⟨⟨Z341,(R u82 Z1316 82),Z2647,Z3835⟩,⟨Z621,Z1506,(R (R Z2909 u119 119) u128 128),Z3941⟩,⟨Z805,Z1898,(R u63 (R u32 Z3271 32) 63),(R Z4029 u23 23)⟩,⟨(R u18 Z1082 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3616,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),Z2242,Z3632⟩,⟨Z347,(R u82 Z1328 82),(R Z2670 u36 36),Z3848⟩,⟨Z632,(R u32 Z1515 32),Z2921,Z3947⟩,⟨Z814,(R u34 Z1906 34),Z3318,Z4034⟩⟩,⟨⟨(R u65 Z129 65),(R Z1178 u119 119),(R u110 Z2371 110),Z3697⟩,⟨(R u65 Z441 65),(R u95 Z1379 95),(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨Z667,(R u127 (R u95 Z1599 95) 127),Z2977,Z3967⟩,⟨(R u82 Z903 82),(R (R Z2008 u111 111) u119 119),Z3395,Z4057⟩⟩,⟨⟨(R u65 Z233 65),(R Z1233 u96 96),Z2460,Z3763⟩,⟨Z529,Z1418,Z2763,Z3909⟩,⟨(R Z750 u31 31),Z1765,Z3091,Z3986⟩,⟨(R u18 Z971 18),(R u100 Z2044 100),Z3495,Z4101⟩⟩,⟨⟨Z318,Z1282,Z2597,Z3810⟩,⟨Z593,(R (R Z1469 u31 31) u61 61),Z2875,Z3928⟩,⟨Z786,(R (R u100 Z1850 100) u108 108),(R u110 Z3220 110),Z4014⟩,⟨(R Z1046 u23 23),Z2109,Z3578,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1113 82),(R (R Z2297 u46 46) u61 61),Z3639⟩,⟨Z400,Z1337,(R u100 Z2679 100),Z3860⟩,⟨Z638,Z1535,(R (R Z2935 u59 59) u61 61),Z3953⟩,⟨(R Z824 u96 96),Z1958,Z3325,Z4041⟩⟩,⟨⟨(R u100 Z185 100),(R u32 Z1199 32),(R u110 (R (R Z2381 u102 102) u106 106) 110),Z3733⟩,⟨(R u65 Z450 65),Z1394,Z2736,Z3886⟩,⟨(R Z694 u46 46),(R u32 Z1620 32),Z2991,Z3973⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2013,Z3452,Z4062⟩⟩,⟨⟨(R Z272 u2 2),Z1242,Z2499,Z3774⟩,⟨Z543,Z1436,Z2778,Z3914⟩,⟨(R u95 Z762 95),(R u100 Z1778 100),(R Z3096 u59 59),Z3998⟩,⟨(R u18 Z983 18),(R u100 Z2054 100),Z3505,Z4108⟩⟩,⟨⟨Z330,(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R Z614 u108 108),(R u95 Z1487 95),(R Z2883 u55 55),Z3934⟩,⟨(R u32 Z791 32),Z1866,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4018 u23 23)⟩,⟨Z1064,(R u34 Z2131 34),Z3591,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),(R u110 Z2307 110),Z3651⟩,⟨Z405,Z1349,(R u100 Z2690 100),Z3868⟩,⟨Z648,(R Z1548 u96 96),(R (R Z2960 u123 123) u125 125),Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,Z3335,Z4046⟩⟩,⟨⟨(R u1 Z206 1),Z1212,(R u63 Z2396 63),Z3739⟩,⟨Z497,(R u32 Z1400 32),(R Z2751 u125 125),Z3898⟩,⟨(R u110 Z717 110),(R u32 (R Z1630 u31 31) 32),Z3004,Z3978⟩,⟨(R Z938 u23 23),Z2021,Z3463,Z4083⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),Z1254,(R (R Z2537 u97 97) u114 114),Z3792⟩,⟨(R u107 Z548 107),(R Z1443 u96 96),Z2788,Z3918⟩,⟨Z778,(R u107 Z1790 107),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4006⟩,⟨(R u82 Z1000 82),Z2064,Z3546,Z4112⟩⟩,⟨⟨Z334,(R u18 Z1302 18),(R Z2643 u119 119),Z3830⟩,⟨Z618,(R u32 Z1502 32),Z2901,Z3938⟩,⟨(R u32 Z796 32),Z1892,(R u63 (R u32 Z3268 32) 63),(R Z4025 u23 23)⟩,⟨Z1074,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3613,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u95 Z1163 95),(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R Z2695 u114 114),Z3876⟩,⟨Z653,(R u127 (R u95 Z1594 95) 127),Z2966,Z3962⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),Z3372,Z4051⟩⟩,⟨⟨(R u1 Z213 1),Z1227,Z2453,Z3759⟩,⟨Z513,(R u32 Z1406 32),Z2756,Z3902⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),(R (R Z3017 u106 106) u114 114),(R Z3982 u23 23)⟩,⟨Z962,(R Z2034 u36 36),Z3488,Z4093⟩⟩,⟨⟨Z305,Z1265,(R u34 (R u18 Z2557 18) 34),Z3797⟩,⟨(R u107 Z557 107),Z1453,(R (R Z2805 u102 102) u114 114),(R Z3922 u23 23)⟩,⟨Z782,(R u100 (R u98 Z1829 98) 100),(R (R Z3198 u46 46) u61 61),Z4010⟩,⟨Z1023,(R Z2088 u43 43),Z3561,Z4127⟩⟩,⟨⟨Z342,(R u82 Z1319 82),Z2652,Z3837⟩,⟨Z622,Z1510,(R (R Z2910 u119 119) u128 128),Z3942⟩,⟨Z807,(R (R Z1899 u97 97) u102 102),(R u63 Z3272 63),(R Z4030 u23 23)⟩,⟨(R u18 Z1083 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3617,Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
