import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2497310 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 68723570860061) (lf 1666395641519685682) (lf 12214452278)) (node (lf 117108525703317) (lf 15906480331) (lf 3482023) (lf 16107044960)) (node (lf 417827) (lf 14967087315) (lf 3342691) (lf 417827)) (node (lf 91880723694654925561987088) (lf 1908841) (lf 10940022812) (lf 91880723694654925561987088))) (node (node (lf 110511187435657) (lf 614467) (lf 1135041812513980628) (lf 15369453626)) (node (lf 1253401) (lf 132505178579089) (lf 3309861) (lf 136354877866086)) (node (lf 88859811084653856798556166) (lf 12839492372788570325020) (lf 3539313) (lf 88859811084653856798556166)) (node (lf 1089971177395601554) (lf 1630362445917470762) (lf 12214255646) (lf 1089971177395601554))) (node (node (lf 25840603766799) (lf 56630687883271) (lf 68727329366109) (lf 133053792796736)) (node (lf 12550643867) (lf 7852499029) (lf 3309881) (lf 12550643867)) (node (lf 58827831894059) (lf 6510321753) (lf 3408255) (lf 58827831894059)) (node (lf 1515577) (lf 110016824881924623227781164) (lf 12214255651) (lf 1515577))) (node (node (lf 792713258540826760) (lf 8560262142083443769480) (lf 8658067553) (lf 15704342606)) (node (lf 2080579601) (lf 1777753) (lf 3162443) (lf 2080579601)) (node (lf 1360112928808026126) (lf 893029) (lf 15369109520) (lf 1360112928808026126)) (node (lf 1414163272303001642) (lf 13577380161132188991536) (lf 15704342563) (lf 1414163272303001642)))) (node (node (node (lf 1335435) (lf 139101174472861) (lf 134156727763122) (lf 15369420854)) (node (lf 30238650327059) (lf 15906611405) (lf 3211535) (lf 15435874405)) (node (lf 1466531) (lf 14967005339) (lf 3539303) (lf 1466531)) (node (lf 132504104607919) (lf 66528037642281) (lf 10469621788) (lf 132504104607919))) (node (node (lf 2885902347) (lf 11953940565911115726914) (lf 66528306077753) (lf 133053390143546)) (node (lf 972861642219094152) (lf 63227757764691) (lf 3408175) (lf 136355146301546)) (node (lf 819750800901554310) (lf 14832738461) (lf 3309941) (lf 819750800901554310)) (node (lf 7852204085) (lf 131407546245291) (lf 639006) (lf 7852204085))) (node (node (lf 43432789794827) (lf 126457260597382) (lf 14020102025498287898684) (lf 14362001475)) (node (lf 990895282651873428) (lf 16443449557) (lf 3522875) (lf 990895282651873428)) (node (lf 837765199679471754) (lf 1859683) (lf 3539327) (lf 837765199679471754)) (node (lf 66524816023607) (lf 139104396091597) (lf 12885426211) (lf 66524816023607))) (node (node (lf 936845489248239752) (lf 12175202411205714526218) (lf 8657969249) (lf 16912449614)) (node (lf 6509813777) (lf 53332287348761) (lf 3490127) (lf 6509813777)) (node (lf 1071953480082833550) (lf 1941733) (lf 10200793112) (lf 1071953480082833550)) (node (lf 103916399648939) (lf 132507057856721) (lf 16241680498) (lf 103916399648939)))) (node (node (node (lf 13355786375) (lf 4362543153) (lf 68727329415221) (lf 133053121708086)) (node (lf 47832447049751) (lf 12322848423588720590862) (lf 3408159) (lf 16108003440)) (node (lf 1368103) (lf 122060556353690) (lf 3391851) (lf 1368103)) (node (lf 1466419) (lf 136905372803303) (lf 15369207836) (lf 1466419))) (node (node (lf 11476787339) (lf 1745101) (lf 13872528070710125068344) (lf 12885540928)) (node (lf 1269787) (lf 16309199059) (lf 3178801) (lf 138554572243056)) (node (lf 7046766631) (lf 1826911) (lf 3449251) (lf 7046766631)) (node (lf 1396146674501828646) (lf 1062978719843958954) (lf 1875998) (lf 1396146674501828646))) (node (node (lf 43433863536647) (lf 7047094345) (lf 139104597409980) (lf 15704342595)) (node (lf 2080595983) (lf 12617996333166656897094) (lf 3522881) (lf 2080595983)) (node (lf 4094042157) (lf 106994141370980030466244642) (lf 10939924496) (lf 4094042157)) (node (lf 106115288719513) (lf 16175194347) (lf 1335374) (lf 106115288719513))) (node (node (lf 5570453523) (lf 15772246155) (lf 3187075) (lf 131955757547606)) (node (lf 6510092317) (lf 66526963769369) (lf 3473751) (lf 6510092317)) (node (lf 35737416622121) (lf 1612345848116297798) (lf 10201096216) (lf 35737416622121)) (node (lf 103366643761306) (lf 1085498367919390896) (lf 105564793733166) (lf 103366643761306)))) (node (node (node (lf 11208417415) (lf 12953551032) (lf 112434676557187076642734132) (lf 12482887738)) (node (lf 100615582834823) (lf 62128917192783) (lf 3293473) (lf 16913309820)) (node (lf 30239724199943) (lf 68725987057749) (lf 3375473) (lf 30239724199943)) (node (lf 63225610002451) (lf 1117020816129425608) (lf 133051376877596) (lf 63225610002451))) (node (node (lf 86321394720907) (lf 1630279) (lf 136905573990584) (lf 15369502784)) (node (lf 10404098780955983101962) (lf 1089988771796639890) (lf 3473719) (lf 10404098780955983101962)) (node (lf 1400875) (lf 6376054863) (lf 3391869) (lf 1400875)) (node (lf 101167352135846) (lf 68726792478765) (lf 16241279006) (lf 101167352135846))) (node (node (lf 95667109314694) (lf 14564335817) (lf 1958111) (lf 786510)) (node (lf 2080612377) (lf 999917878962176198) (lf 3260741) (lf 2080612377)) (node (lf 25841409253391) (lf 1089999767986790562) (lf 105562780467216) (lf 25841409253391)) (node (lf 1531963) (lf 16040943791) (lf 1876003) (lf 1531963))) (node (node (lf 12013756563) (lf 6241755211) (lf 3293443) (lf 827488)) (node (lf 10625612833327407104016) (lf 136903762026649) (lf 3375457) (lf 10625612833327407104016)) (node (lf 62125695688721) (lf 1071984270166999238) (lf 15369175064) (lf 62125695688721)) (node (lf 35738222026797) (lf 64329148555315) (lf 136351119769646) (lf 35738222026797))))) (node (node (node (node (lf 1204359) (lf 95509714830349899516968988) (lf 1666395090623021106) (lf 117659958689846)) (node (lf 1237015) (lf 14832771277) (lf 3514795) (lf 16241279072)) (node (lf 811043) (lf 14832787659) (lf 3424615) (lf 811043)) (node (lf 91882494582086001678942224) (lf 66528037642343) (lf 100066027552796) (lf 91882494582086001678942224))) (node (node (lf 1812062219) (lf 680003) (lf 1135043461982748884) (lf 126456320278586)) (node (lf 101715094462613) (lf 132505178546321) (lf 3326245) (lf 138553901154406)) (node (lf 100617059360903) (lf 16980353237) (lf 3391859) (lf 100617059360903)) (node (lf 1089973376418857106) (lf 1630362445917274154) (lf 12482723870) (lf 1089973376418857106))) (node (node (lf 43432789811215) (lf 98531217785703672605851654) (lf 14020102025498824900700) (lf 136352327729216)) (node (lf 1286173) (lf 14564368595) (lf 3391803) (lf 1286173)) (node (lf 58827831861259) (lf 6510321745) (lf 3441023) (lf 58827831861259)) (node (lf 35737953558581) (lf 139104396091627) (lf 12215148598) (lf 35737953558581))) (node (node (lf 936828446616682632) (lf 1663051) (lf 8658067521) (lf 16107044942)) (node (lf 4362330137) (lf 53332287348821) (lf 3244363) (lf 4362330137)) (node (lf 792729753094504590) (lf 958565) (lf 126453501706256) (lf 792729753094504590)) (node (lf 1414163272303001626) (lf 13577380161132188794928) (lf 15704809578) (lf 1414163272303001626)))) (node (node (node (lf 1335443) (lf 1581121) (lf 133605831098546) (lf 126456051843126)) (node (lf 47830836371475) (lf 43435743043599) (lf 3244315) (lf 15436914790)) (node (lf 1859747) (lf 14966939803) (lf 3178857) (lf 1859747)) (node (lf 132503030849681) (lf 108807456308923179341512744) (lf 117658213859356) (lf 132503030849681))) (node (node (lf 5033385995) (lf 1679561) (lf 66527500640313) (lf 136351925076026)) (node (lf 972878684850667668) (lf 63227757748243) (lf 3440943) (lf 138554169589866)) (node (lf 1035923583015338118) (lf 16980353181) (lf 3342709) (lf 1035923583015338118)) (node (lf 7852236853) (lf 1071986469458690250) (lf 14362001438) (lf 7852236853))) (node (node (lf 43433863536651) (lf 1646665) (lf 139104664527037) (lf 786499)) (node (lf 990895282651873420) (lf 16443482325) (lf 3309885) (lf 990895282651873420)) (node (lf 1053937981793255562) (lf 63229100089443) (lf 83572547584016) (lf 1053937981793255562)) (node (lf 66524279136297) (lf 1080994218402152652) (lf 12886237248) (lf 66524279136297))) (node (node (lf 3422740499) (lf 12175328511995280900106) (lf 8657969217) (lf 14362083414)) (node (lf 6510092319) (lf 66526426882073) (lf 3277139) (lf 6510092319)) (node (lf 1450033) (lf 2007269) (lf 10939990040) (lf 1450033)) (node (lf 103916399648923) (lf 132507057856689) (lf 16644333688) (lf 103916399648923)))) (node (node (node (lf 10134610055) (lf 11806492703664571351088) (lf 68727597867093) (lf 136351656640566)) (node (lf 47832446984199) (lf 12322848423038629232654) (lf 3440927) (lf 16242221170)) (node (lf 30239724216359) (lf 122060556288154) (lf 3457387) (lf 30239724216359)) (node (lf 32439284441139) (lf 132506789404873) (lf 126454307012636) (lf 32439284441139))) (node (node (lf 11476885643) (lf 1876173) (lf 13872528070709319761976) (lf 117660629778496)) (node (lf 32437673631771) (lf 14295916691) (lf 3211569) (lf 136355683172466)) (node (lf 3825606697) (lf 6510338135) (lf 3187075) (lf 3825606697)) (node (lf 1396146674501828630) (lf 1071985919098699946) (lf 15435874334) (lf 1396146674501828630))) (node (node (lf 43433863667727) (lf 14027399367) (lf 139104597278908) (lf 16107044931)) (node (lf 2080563215) (lf 12617996333166656897046) (lf 3547567) (lf 2080563215)) (node (lf 7315365933) (lf 133606435250403) (lf 95667175669776) (lf 7315365933)) (node (lf 136902151184567) (lf 16175194343) (lf 14362632278) (lf 136902151184567))) (node (node (lf 10403111059) (lf 128656552321162) (lf 3195139) (lf 133055269191766)) (node (lf 6509764625) (lf 119311441764505) (lf 3490135) (lf 6509764625)) (node (lf 62125695688745) (lf 1612345848116297766) (lf 10201186328) (lf 62125695688745)) (node (lf 102816283967642) (lf 1085498367650955440) (lf 11677491246) (lf 102816283967642)))) (node (node (node (lf 13355901063) (lf 12953551024) (lf 139104933028083) (lf 117660227125306)) (node (lf 118207768879239) (lf 53331750412305) (lf 3178789) (lf 128658296356966)) (node (lf 56628540203047) (lf 68725987057741) (lf 3408241) (lf 56628540203047)) (node (lf 63225878437907) (lf 1117024664621449416) (lf 138548935098396) (lf 63225878437907))) (node (node (lf 112710479126669) (lf 47834058006599) (lf 1121530463204868280) (lf 126456722931776)) (node (lf 10404224881745549475850) (lf 5973385299) (lf 3522871) (lf 10404224881745549475850)) (node (lf 32438747504683) (lf 6376054815) (lf 3416479) (lf 32438747504683)) (node (lf 101167352135830) (lf 68727060930637) (lf 16643981342) (lf 101167352135830))) (node (node (lf 1187857) (lf 15638077641) (lf 1949918) (lf 827470)) (node (lf 2080612369) (lf 999917878962176150) (lf 3293509) (lf 2080612369)) (node (lf 1360113478899417126) (lf 1876069) (lf 9664225296) (lf 1360113478899417126)) (node (lf 33539064487979) (lf 16040911023) (lf 1335397) (lf 33539064487979))) (node (node (lf 14161240211) (lf 7315497035) (lf 3326211) (lf 1876064)) (node (lf 1335331) (lf 136903761928345) (lf 3514795) (lf 1335331)) (node (lf 62126769446957) (lf 1071984270166999206) (lf 126454038577176) (lf 62126769446957)) (node (lf 68723839311931) (lf 63228563054643) (lf 102266795671606) (lf 68723839311931))))) (node (node (node (node (lf 1335431) (lf 106115557187741) (lf 134156727894226) (lf 12214599734)) (node (lf 30238650343447) (lf 15906513101) (lf 3547567) (lf 16643981408)) (node (lf 1368227) (lf 14832787611) (lf 3457383) (lf 1368227)) (node (lf 91882494649641645356941328) (lf 62129454243881) (lf 102265050841116) (lf 91882494649641645356941328))) (node (node (lf 2885804043) (lf 811075) (lf 2039929) (lf 128655343566906)) (node (lf 101715094446217) (lf 114912656949392) (lf 3211559) (lf 131957099724906)) (node (lf 127005875364007) (lf 14832803997) (lf 3424627) (lf 127005875364007)) (node (lf 3825639475) (lf 1630361895557480490) (lf 12885426206) (lf 3825639475))) (node (node (lf 43433863553039) (lf 127008023060679) (lf 14020102025498824900668) (lf 138551351017536)) (node (lf 86322065875085) (lf 16443416787) (lf 3440955) (lf 86322065875085)) (node (lf 90068884532266470469812234) (lf 6510288977) (lf 3473791) (lf 90068884532266470469812234)) (node (lf 66524279136309) (lf 132507057873101) (lf 12482723875) (lf 66524279136309))) (node (node (lf 936845489248256140) (lf 58829174317131) (lf 8658034801) (lf 16241279054)) (node (lf 6509813785) (lf 53332287348809) (lf 3440975) (lf 6509813785)) (node (lf 1071953480082866342) (lf 1876195) (lf 131951059927056) (lf 1071953480082866342)) (node (lf 1414163272302936090) (lf 13577380161131920359472) (lf 16107044899) (lf 1414163272302936090)))) (node (node (node (lf 89070240874630) (lf 4362575929) (lf 2007157) (lf 128655075131446)) (node (lf 47832446984211) (lf 12322848423588720623686) (lf 3277083) (lf 15705350250)) (node (lf 10773348927599370633250) (lf 14161633435) (lf 3309929) (lf 10773348927599370633250)) (node (lf 132504104607889) (lf 108807751456828358694338600) (lf 10469769244) (lf 132504104607889))) (node (node (lf 5033517067) (lf 1745097) (lf 13872528070710125199448) (lf 138550948364346)) (node (lf 972878684850667656) (lf 12470512450370236071954) (lf 3457327) (lf 133057014022256)) (node (lf 3288670247) (lf 139103053717661) (lf 3252619) (lf 3288670247)) (node (lf 1499191) (lf 1071986469458690218) (lf 786462) (lf 1499191))) (node (node (lf 25840603750407) (lf 5436416071) (lf 139104127525053) (lf 1876035)) (node (lf 990895282651824268) (lf 14832803989) (lf 3350935) (lf 990895282651824268)) (node (lf 1053944578863022218) (lf 106993846205060452603936802) (lf 85771570872336) (lf 1053944578863022218)) (node (lf 66524279136281) (lf 1135037413930598604) (lf 1335363) (lf 66524279136281))) (node (node (lf 5570224147) (lf 15772262603) (lf 8657838145) (lf 15369683030)) (node (lf 6509797401) (lf 66526963769429) (lf 3342675) (lf 6509797401)) (node (lf 35737416622125) (lf 1892455) (lf 102264782405656) (lf 35737416622125)) (node (lf 103366643826858) (lf 1085498367919587536) (lf 16912449571) (lf 103366643826858)))) (node (node (node (lf 11208351879) (lf 106115557171377) (lf 68727597867061) (lf 138550679928886)) (node (lf 100615582834835) (lf 1712209) (lf 3490079) (lf 16643981413)) (node (lf 56628003282983) (lf 122059885199514) (lf 3342701) (lf 56628003282983)) (node (lf 32439284424723) (lf 136904835915977) (lf 128653330300956) (lf 32439284424723))) (node (node (lf 13624369291) (lf 1876181) (lf 136905574121688) (lf 12885688384)) (node (lf 32437673615379) (lf 16309215443) (lf 3408183) (lf 138554706460786)) (node (lf 7046832169) (lf 6510338127) (lf 3219847) (lf 7046832169)) (node (lf 1396146674501730326) (lf 1941613) (lf 15704342558) (lf 1396146674501730326))) (node (node (lf 81605370651179753903570950) (lf 14564270279) (lf 139104060407996) (lf 16643981379)) (node (lf 17044242358287) (lf 12617996333166656798742) (lf 3178821) (lf 17044242358287)) (node (lf 1433647) (lf 1053968771944571042) (lf 100065222246416) (lf 1433647)) (node (lf 136901614297241) (lf 16175194287) (lf 786467) (lf 136901614297241))) (node (node (lf 12013723795) (lf 1679437) (lf 3227907) (lf 136353804124246)) (node (lf 6510092313) (lf 119311441666201) (lf 3244381) (lf 6510092313)) (node (lf 35737416622097) (lf 1612345848116068390) (lf 117657945423896) (lf 35737416622097)) (node (lf 1548349) (lf 1085497268139327664) (lf 15369355310) (lf 1548349)))) (node (node (node (lf 13356032135) (lf 12953518256) (lf 136905641320661) (lf 12483035194)) (node (lf 118209782161559) (lf 62128917192781) (lf 3195173) (lf 131956831289446)) (node (lf 56628003266567) (lf 68725987057693) (lf 3457393) (lf 56628003266567)) (node (lf 133602945163411) (lf 1925227) (lf 286750) (lf 133602945163411))) (node (node (lf 112160656171146) (lf 56630687948871) (lf 136904768684216) (lf 128655746220096)) (node (lf 10537361555) (lf 6241820755) (lf 3211577) (lf 10537361555)) (node (lf 58827831877675) (lf 6375989279) (lf 3359103) (lf 58827831877675)) (node (lf 101167352037526) (lf 68727060930605) (lf 16912449566) (lf 101167352037526))) (node (node (lf 5435957263) (lf 15638143177) (lf 8658067577) (lf 1876046)) (node (lf 4362330141) (lf 999917878962077846) (lf 3342661) (lf 4362330141)) (node (lf 1360113478899417102) (lf 827491) (lf 9664315408) (lf 1360113478899417102)) (node (lf 33539064422427) (lf 1974385) (lf 15435874339) (lf 33539064422427))) (node (node (lf 14161436819) (lf 6241787981) (lf 3350935) (lf 15435874400)) (node (lf 319523) (lf 1117012018962530504) (lf 3162467) (lf 319523)) (node (lf 62126769446953) (lf 1071984270166769830) (lf 136349643374616) (lf 62126769446953)) (node (lf 68723570860085) (lf 1666395641519816786) (lf 105565330604086) (lf 68723570860085))))) (node (node (node (node (lf 1204363) (lf 139101174472891) (lf 134156727894194) (lf 12214640694)) (node (lf 47832447000599) (lf 14027432077) (lf 3383707) (lf 16912449632)) (node (lf 1400995) (lf 14967005387) (lf 3506535) (lf 1400995)) (node (lf 106114751783057) (lf 66528037642313) (lf 105563585773596) (lf 106114751783057))) (node (node (lf 5033287691) (lf 630857) (lf 66528306077785) (lf 131953878499386)) (node (lf 119309428007061) (lf 1728595) (lf 3309867) (lf 133056611369066)) (node (lf 127005875298439) (lf 16980353229) (lf 3277173) (lf 127005875298439)) (node (lf 4094107701) (lf 131407546245323) (lf 548894) (lf 4094107701))) (node (node (lf 25840603750411) (lf 117661167575174) (lf 14020102025498824769596) (lf 639043)) (node (lf 121506572181645) (lf 14832836821) (lf 3473723) (lf 121506572181645)) (node (lf 129204361715851) (lf 106390194929471084095537232) (lf 3506559) (lf 129204361715851)) (node (lf 35737953558569) (lf 139104127639757) (lf 12483584058) (lf 35737953558569))) (node (node (lf 936845489248256136) (lf 58829174300683) (lf 8658034785) (lf 16643981390)) (node (lf 4362330129) (lf 66526963769431) (lf 3457359) (lf 4362330129)) (node (lf 1071953480082866318) (lf 1908965) (lf 85772107743256) (lf 1071953480082866318)) (node (lf 1414162721943142426) (lf 132507192107241) (lf 16107462768) (lf 1414162721943142426)))) (node (node (node (lf 1543626759) (lf 4362575921) (lf 68727597867123) (lf 131953610063926)) (node (lf 30238650327047) (lf 12322848423588720623630) (lf 3293467) (lf 16107044965)) (node (lf 1867938) (lf 122060556353738) (lf 3342697) (lf 1867938)) (node (lf 131953275027600) (lf 108807751488355205353373736) (lf 10469810204) (lf 131953275027600))) (node (node (lf 10403045515) (lf 1876169) (lf 13872528070710125199416) (lf 12885450816)) (node (lf 972878684850651272) (lf 14430150867) (lf 3522863) (lf 136355548954736)) (node (lf 3825541159) (lf 139103053652125) (lf 3375481) (lf 3825541159)) (node (lf 31339772796967) (lf 1071986469458493610) (lf 827422) (lf 31339772796967))) (node (node (lf 43432789794823) (lf 7047028807) (lf 139104597410012) (lf 15435874371)) (node (lf 2080595991) (lf 48934106587207) (lf 3375425) (lf 2080595991)) (node (lf 4094009387) (lf 106994141352965631956762658) (lf 9663922192) (lf 4094009387)) (node (lf 94300641436780481642561560) (lf 1135039063399366860) (lf 639011) (lf 94300641436780481642561560))) (node (node (lf 5570256915) (lf 13758980235) (lf 3162371) (lf 126458199326806)) (node (lf 6509797393) (lf 66526963769417) (lf 3424599) (lf 6509797393)) (node (lf 62125695688749) (lf 57731273482279) (lf 105563317338136) (lf 62125695688749)) (node (lf 103366643826842) (lf 1085498367919587504) (lf 16912769148) (lf 103366643826842)))) (node (node (node (lf 13355835527) (lf 106115490054320) (lf 112434528969722038816768052) (lf 105565599039546)) (node (lf 118207768879251) (lf 53331750412361) (lf 3522847) (lf 16644874360)) (node (lf 56628540153895) (lf 1810525) (lf 3285391) (lf 56628540153895)) (node (lf 63225878470707) (lf 136905372803273) (lf 131951865233436) (lf 63225878470707))) (node (node (lf 13624500363) (lf 125358554317000) (lf 136905574121656) (lf 12885729344)) (node (lf 32437673615371) (lf 16309182611) (lf 3424567) (lf 138555109113976)) (node (lf 7046897705) (lf 6510338079) (lf 3375485) (lf 7046897705)) (node (lf 1396146124410372118) (lf 68727060930667) (lf 16107044894) (lf 1396146124410372118))) (node (node (lf 96216999387271) (lf 15638012103) (lf 25636634718) (lf 14362001486)) (node (lf 10551960965571011592206) (lf 12617996332616565440534) (lf 3227973) (lf 10551960965571011592206)) (node (lf 26941189349415) (lf 1089997568963535010) (lf 102264245534736) (lf 26941189349415)) (node (lf 136902151184537) (lf 16040943847) (lf 1335392) (lf 136902151184537))) (node (node (lf 14161207443) (lf 5436448843) (lf 3260675) (lf 138552827412566)) (node (lf 6510092305) (lf 136903762043033) (lf 3318163) (lf 6510092305)) (node (lf 62126769446959) (lf 1612345298024710182) (lf 10201333784) (lf 62126769446959)) (node (lf 35738222026805) (lf 1990771) (lf 131953073193006) (lf 35738222026805)))) (node (node (node (lf 84122371432583) (lf 581699) (lf 1117027414004498644) (lf 12483076154)) (node (lf 963870385950048390) (lf 62128917192721) (lf 3260709) (lf 133056342933606)) (node (lf 56628540137479) (lf 12839366271999003951132) (lf 3482023) (lf 56628540137479)) (node (lf 837769598262853778) (lf 1630362445917470794) (lf 1335326) (lf 837769598262853778))) (node (node (lf 1171471) (lf 47834057990151) (lf 2072701) (lf 131954281152576)) (node (lf 10537361547) (lf 7852433491) (lf 3277113) (lf 10537361547)) (node (lf 32438747488267) (lf 1827031) (lf 3383707) (lf 32438747488267)) (node (lf 100617260679318) (lf 68726792233005) (lf 11678277678) (lf 100617260679318))) (node (node (lf 79724190736521) (lf 15638012041) (lf 8658067569) (lf 15435874382)) (node (lf 6509813789) (lf 999917328870719638) (lf 3211591) (lf 6509813789)) (node (lf 1360113478899384334) (lf 860261) (lf 9664462864) (lf 1360113478899384334)) (node (lf 32439015923739) (lf 13577380161132188991568) (lf 15436374118) (lf 32439015923739))) (node (node (lf 86321931657363) (lf 14832738507) (lf 3449251) (lf 15704342624)) (node (lf 352291) (lf 977398781112287384) (lf 3309923) (lf 352291)) (node (lf 62126769446929) (lf 1071983720075411622) (lf 10469228572) (lf 62126769446929)) (node (lf 68723570860077) (lf 1666395641519816754) (lf 12214362166) (lf 68723570860077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e60bc817f0be1 0x5e42a981770ab1 0xa6419a828c82f3 0x87c112837082ff) (w 0x3f408183728aa7 0x12ae29884aa8be3 0xde2268c48509a1 0xbd411b46b986a6)) (q (w 0x1af61c1842c8d77 0x121e243853d08ad 0x14f235fc53f09f1 0x115c27c86c18a7e) (w 0x141624085048d87 0x1b0429746c586ee 0x1462363c4570d83 0x125a29fc53d0a7e))) (q (q (w 0x46c0ad4497890a 0x1b2e2a384568d93 0x157a366c14102b9 0x6c2073c0eb01ce) (w 0x7ec10946cf8392 0x10540fe84448da3 0x14b426b46d388ba 0xc7e18f822909ea)) (q (w 0x139a36ac2f70879 0x77c0db44e78a3e 0x13a627d84e88daf 0x130a36cc47f096d) (w 0x32248c4910a76 0x172c00644c38bde 0x1b6e2eb800c8b97 0x13722e3c5c70019)))) (q (q (q (w 0x1b76251822908fa 0x1aea2a1c54308ad 0x120425642f385e6 0xda41b5844e8d77) (w 0x13be29884ee8dbf 0x32249c6d90925 0x147c2a245c38b86 0x57c256c457095a)) (q (w 0x12be24284ae8dc3 0x14e2371c327046d 0x120c24a46e58a76 0x125617b84388907) (w 0x181431a81c90d09 0x12f429a849c8dcf 0x17bc08744bd821a 0x1ba610385ef8d32))) (q (q (w 0x174e33685d3021d 0x7b2336c4d50451 0x1142375c1070212 0x43c376c36906d6) (w 0x1bbe2f786eb8dd6 0x11f6086847d0945 0x101a251c41b0871 0x101a378c36506d6)) (q (w 0x140c1ba46f38836 0x1174342447f88fe 0x119c2dd46f588c2 0x11a434246f78b5a) (w 0x119c30946f988ca 0x19ec08746fb8c0a 0x12ac25b45d78bae 0x12de1c183748957))))) (q (q (q (q (w 0x1a822e8c5d10019 0x101237ec67d08ce 0x4aa37fc36506d6 0x2cc2c9412b820a) (w 0x151a380c6230b66 0x119c357454789f6 0x10da357c6f90d02 0xfca381c36706d6)) (q (w 0x1472382c25904ba 0xcf432c44818902 0x14c4292433d8b5a 0x14961da83ee8a3b) (w 0xcf419b83350b51 0xcf62978432866f 0x5821e6c3690799 0x14cc23744ab8956))) (q (q (w 0x434000849b0e0f 0x1c2e20785ba8e13 0x582291c53b0a45 0x1c2c2de470d8282) (w 0x11c423780008e17 0x11c6372851a88df 0x146e31581410bf1 0xdda242c4850991)) (q (w 0xd941ab44c98236 0xc7422143578216 0x1c3e1da84448bf3 0x1692388c3c30759) (w 0xc8c37147138392 0x1c56164841e8dc7 0x7c2130c38104c1 0x147c2894305860a)))) (q (q (q (w 0x144629d85108a27 0x12140f0451f896a 0x138629984e08e2f 0x5dc2fb81750ac9) (w 0xedc224417582aa 0x17de1db83e28acb 0x8da281c5310a05 0xd41394531858e)) (q (w 0xc3618682da806b 0x1c6631d834b0c79 0x13522b5c56b0019 0x135611480010e0e) (w 0x1c1e0c981950e11 0xd5236ec6dd0219 0x9b4189435586ca 0xb2c202471b864e))) (q (q (w 0xc42165c2b10622 0x10c213fc31504fe 0x103c360c4570d82 0xc4401a830e8e3b) (w 0xe7e1db839e806b 0xeca38fc3c70755 0xa641ef472184e2 0x1c9610482188e47)) (q (w 0xb5422b854709e5 0x1c9e2a084568a8f 0x16fe2fa85bf021d 0x1502394c2050431) (w 0x14e622b85390a76 0x1374114453b8886 0x1506048854689bb 0xd1a2a3c5370889)))))) (q (q (q (q (q (w 0x13ca29ec53d0d7e 0x12142a444f389f6 0x1afe22b81e709f7 0x12ea124c24905b1) (w 0x6cc2a484bb89a6 0x6c16d44d388ae 0x12ec0db42d985b2 0x92616c82488e57)) (q (w 0x4aa16cc29907c5 0x1cb60dc81bb0032 0x8a229fc53f08ad 0x7412344d789ae) (w 0x113a397c37906f6 0x136c11447318836 0x1cce136830e89b7 0x115a29ec53d08ad))) (q (q (w 0xf4422d45458a8a 0x1cde17c84388e6b 0x6ca27dc4fb08ad 0x13ec0f147398122) (w 0x1cee10281ee89f7 0xd5239ec23d02fd 0x4240d143558216 0x4a608281288347)) (q (w 0x108220fc36b083d 0x42c1ac442186d6 0x68608481a086b3 0x5320a4c1070291) (w 0x41c0a5414d820e 0x67e084819e8297 0xf2a211c36b0845 0xd9c1cd43cb86d2)))) (q (q (q (w 0xf3e1b483ce8737 0x1c521ccc3670731 0x119435e471586d6 0xe2e1af838a8d7b) (w 0x9a2135c22104d5 0x3fc0a242698442 0xe361af838c828b 0x10621c7c35f071d)) (q (w 0xd8c20b441986c6 0xf061b083c0882f 0x482156c2230559 0x87c121412181fa) (w 0xd3e081834e8487 0xd421a6c1030699 0x1ba437743518206 0x16002810e8ddf))) (q (q (w 0x223cc4790001 0x11cc000447b88f6 0x11d623a800088e7 0x432000c4770001) (w 0x127408644778936 0x127624f810c8937 0x8a2086c4a10219 0x152422b422989b2)) (q (w 0x127e29984fc88af 0x126a239c53508e5 0x14b423a449b8a6a 0x128629684d688eb) (w 0x1272000c5170001 0x145c114449d8a2e 0x123e27b848e8453 0x11e224cc4f70931))))) (q (q (q (q (w 0x13dc26d447989ee 0x11ee266847a89af 0x32082c1050019 0x3ec006410b8216) (w 0x41e083800c81f7 0x32084c1090019 0x176c00644cd8b9a 0x136e2cf800c89b3)) (q (w 0x3227bc5df0019 0x179c00644fd8bd2 0x14b62c0800c8a2f 0x32299c5eb0019) (w 0x154400645358bc6 0x26004810e801b 0xd3a005c00b021d 0x8941a6410f844a))) (q (q (w 0xd3e1128350869b 0xd32087c35d021d 0xd741a7434d86ba 0xd461b28358869f) (w 0x1baa1acc4630da1 0xcec2a04549840e 0x2400281088a83 0x160614483f08aa3)) (q (w 0xf8a019c0330295 0xb14205414b8a7e 0xf4c22d459f880e 0x176e1e683ec8b9b) (w 0x52a2efc13d0db9 0xa9c188414b876e 0x86a2f3c0b10bc7 0xb4a2f4c16b03ea)))) (q (q (q (w 0x135c28645eb810e 0x1b4623d850e8a1b 0x1b761de83bb0db9 0x10a410e816b07c9) (w 0x63c10e44298382 0x14bc2148432831f 0x10a6297842d0a32 0xf7a375c53f07bd)) (q (w 0xf2c227473f876e 0x1d0605883128797 0xb6a3a1c3910e5d 0x74410c4745854e) (w 0x86a3a4c2050e8f 0x107c227474b82d6 0x14f614c853c8e9b 0x8da1c5c1370715))) (q (q (w 0x10ba196c32d065e 0x4ce1c483e50266 0xde2197c3b70885 0x110e12283d30726) (w 0x1d3e1f8825b07dd 0xeaa35cc3d70d71 0x3c23d475186a6 0x13b4148828d004e)) (q (w 0xb4416a806d055a 0x10b41c5843080db 0xf8c0a884448717 0x128427a83208863) (w 0xf1413683aa8643 0x13d60c6821c8943 0xa44146802704d5 0x1d5623e850e8ea7))))))) (q (q (q (q (q (q (w 0x116a3abc33f08b5 0x95c1bd475987ae 0x1ec15c425786fe 0xcc0f7475b8626) (w 0x1d1604187448067 0x1c03d82730625 0x1492139c0350572 0x4e40f042b982d6)) (q (w 0xca419282368a4b 0xeac14483ce864b 0x1d7620684368653 0x1d4e3a984e10cd9) (w 0x4a23afc50d0719 0x761bd8379003a 0xb5a0dfc1a3037d 0xd1a045c2ab0116))) (q (q (w 0x1cba3b0c31905c6 0x8da1bcc37904aa 0x87217cc2fb05f2 0x1d6c187476383ae) (w 0x1d960eb843c8eb7 0x11523b3c0bd0621 0x9b438f44558412 0x7c403c81a08e3f)) (q (w 0x14741fe41a183da 0x98c1d843fd8a86 0x1dae15b840a8ed3 0xa261448281061d) (w 0x49e04c81270379 0x8da39fc2990e7d 0x89c121476d878a 0x90e24d84b2844f)))) (q (q (q (w 0xba42f541838306 0x10f40ea801c8937 0x17ae19283128967 0x11f23b7c40f088d) (w 0x105a0bdc17b02fa 0x10120bec4d70a52 0x8c417e4529883a 0xe4425942fd8456)) (q (w 0x50c1d244b388b2 0x1d9e15b87668287 0x1d3611883c90e99 0x7923b8c1910371) (w 0xb242104773890a 0x104c36e4775886e 0x1dc0824777882a 0x80422447798032))) (q (q (w 0xe1c1c486dc8403 0x2d405b847a8ef7 0x5b40b884768efb 0x2c00485c282db) (w 0x3040f841718c12 0x1dfe0c4816483e3 0x10120b8c00502e1 0xb0e1a982c90586)) (q (w 0x1d420b8c60902e1 0x97411b4751879e 0xd4c1eb82c306f2 0x1e0e077857e8f03) (w 0x102a371c6e30621 0xee42224785833e 0x1e2615a840a8f0f 0xdfa3c5c2b50f09))))) (q (q (q (q (w 0x5241d9478d8252 0x47408a87088f1f 0x1e463818696822b 0x56a200c5230801) (w 0x65c0d84793895e 0x8941ae87088f2b 0x1e5e08d834c8e13 0xdfa3ccc3d10f1d)) (q (w 0x1dc200ac015002e 0x12140ad81e10222 0xac43714017895e 0xe441bd46e3846e) (w 0x64c0fe81e08ee3 0x1c16382876c8f37 0x114418181e90761 0x11341824303889e))) (q (q (w 0xecc22c8312860b 0xe9c183845a889b 0x114c0f5844c860f 0xc0422941eb860a) (w 0x7ac1d481e908b6 0x1f40cf8303060e 0x7ae20d8407080a 0xa061d682810765)) (q (w 0x1a042cb80df0b6d 0x114029854e8603 0x16a4020855c8607 0x8f414840418606) (w 0xc1604882d28607 0x18d42d280e90ab1 0x18e407585b0860f 0x2cc2cb43a78cf6)))) (q (q (q (w 0x10121d4c6270b6e 0xa64147444d856a 0x165e23487228abb 0x8f439e847f09c9) (w 0x1c5e38b845688ff 0x14c2d2472383f6 0x1427e476d8c62 0x171a3cec6930012)) (q (w 0x1e7e3108009000a 0x14083810502c9 0x16c400447a18012 0x1e962d880048f47) (w 0x1e8e3d287a309b5 0x1e823cfc00b0f3d 0x2c3d147a18016 0x2c2e547a38b62))) (q (q (w 0x18e631c80050012 0x108e203859f0845 0xf322cfc3d502c9 0xa161f783f3050a) (w 0x18ca3d2c257048d 0xfba319c63b047a 0x140408747a78786 0x19c143803c8f53)) (q (w 0x2fc189406180c2 0xcdc243428784e2 0x5a4018814c8f57 0x53601080a88063) (w 0xfc41fa83d30731 0x15a407a85a482d3 0x1eb607a85688733 0x15a207bc0f70b59)))))) (q (q (q (q (q (w 0xa8c11b40f381e6 0x117c1db86ea8f5f 0x1ec60a083a08dd7 0x97612e82550d71) (w 0x1ada140c281079d 0xf3e37a868708ce 0x1b161a586c50a89 0xbae17382eb0aed)) (q (w 0xbac2be82e90d09 0x19ac178857485d7 0xf7a175c2eb0cea 0x1d40d145758a32) (w 0x116a37ac1bd0372 0xb2438247b387b2 0xa1621e8285086e 0x14004800b0a69))) (q (q (w 0xbfc21a42c98d1a 0x8bc1b5823506ce 0x1ed61ed845a8e0b 0x1ede23484e70a89) (w 0x9ac35d802d02b9 0x1d8433684e10a8a 0xd7c1dd86c30442 0x14fc23483e507c6)) (q (w 0x1edc14782910476 0xb614c8469066a 0xd7c10f823b0ebd 0x13860eb8728851f) (w 0x39e07380f70a9d 0x180207bc6c70d79 0x9b41d7429b8536 0xf4425043af878a)))) (q (q (q (w 0x1af60e881708943 0x17da073c0e7060d 0x2c2a8430788be 0x17de22e876e8aa3) (w 0xc122b2c45f0ac9 0xf443d343058676 0x1b1e19987608d87 0x1c22045c33b0115)) (q (w 0xd8c0be433b8206 0x1c26234873e82fb 0x3da147c23d051d 0x117438e40f788ca) (w 0x14f6234853c8e3b 0x1b72099c4650265 0xd7c3bd46dd86c2 0x1d7e1b087768e7f))) (q (q (w 0x10a208ac0fd0229 0x1184363442988ca 0xcce199849a8d8f 0x1d4224dc3350ab9) (w 0xcd429e455d87ae 0x14f60c485be866b 0x166a391c4630e45 0x1e7a2cdc68701be)) (q (w 0x48c0df47518c42 0x1d861a58372837f 0xfcc1b387a10b7d 0xc601881648edf) (w 0x4aa1bac23d06e9 0xfba095c1a30006 0xe6a0d1c36706d2 0x16a21cdc37b04ae))))) (q (q (q (q (w 0xdc0a447778532 0x114201bc3ad0756 0x1d541c643ab842a 0xa0614083ac871b) (w 0x14004800b0a65 0x1e941bf47558d2e 0x19cc20786768ef7 0x1e9616282da8f3f)) (q (w 0x1a5c349840f0d31 0x130c207879c8d33 0x14004800b0a66 0x2c08544c38d32) (w 0x1e9e1b280050012 0x10823dbc00b0209 0xe0c21742c5858a 0x60612181808843))) (q (q (w 0x180a0f8c20503e1 0x11c41834243867e 0xbc26d44718aca 0x14c2017c01300e6) (w 0x1ce16d82df04aa 0x95612d82590879 0xcdc22e85390bed 0x96e29b870e84b3)) (q (w 0x6ca036c23d00d9 0x2c2b541b3832e 0x15e400285790012 0x2c002810685b7) (w 0x14c63d3842285bf 0x2c00480050ba1 0x46c30045398cba 0xe4400e456b8cbe)))) (q (q (q (w 0x180e25786cc8bef 0x5841bb828b0749 0x131c35d85050a26 0xd2c08d814103c2) (w 0x16fc27b82c90a72 0x65c1ea83d307a2 0xffc1c0875c8517 0x46c282851d06e6)) (q (w 0x13dc26384c50696 0x5540a085f703c2 0x16fa262c197035a 0x1c4416484c50efe) (w 0x81c3a881f50516 0x1544379879d020e 0x2400281050f4e 0x86421287910016))) (q (q (w 0xa2c0dc81708517 0x15440058005020a 0xa2e21287910012 0x68c1f6818d0549) (w 0x8bc119836706d2 0x1ec428f81b087db 0x1dbc0cb84c58236 0xed40e082070ea2)) (q (w 0xf9c1f581d302e2 0xe4427b834b07d2 0x24005800509fa 0x1e9c1b485510de6) (w 0xf9e14583c30592 0xf9e1f383eb0435 0x4142df853d0b3d 0x2c0048005020e)))))))) (q (q (q (q (q (q (q (w 0xd2c26243e986d2 0xf4c00e44c5832e 0x14f610381ec8a3f 0x147c27b84c50ea2) (w 0x41c1f383e902aa 0x1416486f309fa 0x1e9c00485510016 0xda41da83c302e2)) (q (w 0xf9e14581d30382 0xe3c13d82bf0a19 0x100c1ff824f026a 0x56c1b98377074a) (w 0x1aec1a58141098a 0x148c25c85130a0a 0x46c0cb81b1096a 0xb241e8871087d3))) (q (q (w 0x14f43a884b587d2 0x133427b86f30f3a 0xf74084810709b2 0x74c0b881c1084a) (w 0x1e72083c28b0f4e 0x67c0a486f3096a 0x70421283dd03b2 0xa2c3d381d302e2)) (q (w 0x81c228414982aa 0x1a2c0a4862103b3 0x141b5835b0c9a 0x1b0a083c3e7020e) (w 0x1e741f482c90756 0x7643a8819f0de6 0xd6c1b3864d0d16 0xf74083800906d6)))) (q (q (q (w 0x5c41f381c1084a 0x41e14587a703a6 0xb241f4844d0d25 0x10941ee82150d86) (w 0x1e9c0e981710382 0xbfc345864d06b6 0x8bc1b38435046a 0xdac0ec875103ae)) (q (w 0xa2c1f381070016 0x41c005836b08a2 0xe4428f410787ce 0x1e9c0e98155020e) (w 0x68c3d041078516 0x7660c483d50293 0x41e08382358b7e 0x1429680ef0019))) (q (q (w 0x157a077c0090016 0x32070c0e101ca 0x1427b428b8012 0xbfe34580090016) (w 0x1e721d5c11b0f29 0x98c1d143e78016 0x1e4c22b4451876a 0x184c08d86a0896b)) (q (w 0x13161e9837a8973 0xad413f80730621 0x117c2a24073867e 0x8f4029829284ff) (w 0x133604881b4856b 0x16b2286c1c1042d 0x14c32c40dd81ba 0x6540db45238b5a))))) (q (q (q (q (w 0x4bc0d4810c8a7b 0x74c0dc46c386c6 0x1b2e19b86ca8e1f 0x19aa388c33f0cd5) (w 0x19ae19f85ad0122 0x10d61b583670869 0x5d60ba81790c7d 0x1b34306811b0d35)) (q (w 0xedc3d8417982be 0x1dbe0c3821a8ebb 0x137226bc31909ad 0x135a3bfc31b0632) (w 0xfdc37a44d78636 0x1e7627f810e8f27 0x1ee60e581c508f9 0x95c1bf8015048d))) (q (q (w 0x91e28983a0802b 0x1c8a3ddc0b708dd 0xe042624723866e 0xedc123827e898b) (w 0x1dce3b984568f7b 0x4323dfc3d508b5 0x124406b47c189ae 0x1f0e047846e8923)) (q (w 0x59a20cc2bf0831 0x11942104167807e 0xddc127838e8843 0x3540db47c586e6) (w 0x2d43dd47c782c2 0x79e24881e68f77 0x46408987bb08ed 0x7843cd87c703fe)))) (q (q (q (w 0x121425d84af0d7e 0x2243e1449188ae 0x1c5e0a087168f87 0x100a3e4c1730ebd) (w 0xd3420cc3ff0832 0x11dc23e849f0a56 0x1f361a981ea8f97 0x67a3e7c16b02bd)) (q (w 0x11c23c407d80fa 0x4ec0ad47d1809a 0x1f560fa82188fa7 0x7823d7c2a10f5d) (w 0x9ec1e047d78282 0xe4c15183f284f7 0xe5417d843c8547 0x6743b543c183aa))) (q (q (w 0xa1614283ee8ed7 0x2ee23a848b0175 0xb5a14dc29b0aa9 0x13221f7c21f0446) (w 0xbe421c448b847a 0xb7e00482de8aab 0x1b8229fc53f07c9 0x1bfc34946e18236)) (q (w 0x46c11e86c48dff 0x7b601981ec8fb3 0xeb21f3c69307cd 0x1f6e22c87a705be) (w 0x6e216cc17705b1 0x1f760028009020a 0x7ca3efc1770ed9 0xb9c38e47e185be)))))) (q (q (q (q (q (w 0x14005828a8fc7 0x1f9617080ac8517 0x1e9c00485f709ed 0x17de22c80050016) (w 0x17423eec5510fb9 0x5f22e8c0bf017a 0x3ac2eb47e784a2 0x6600c80ac8fd3)) (q (w 0x13ea255c4ab036d 0xa640a547eb832e 0xde61bc84b28fdb 0x523f7c7e90f45) (w 0x46c1ba401588b2 0x724173843286eb 0xb3405441c988da 0x8f41bb42c7858e))) (q (q (w 0x1fc62a881ec859b 0x1fce33083b70cc5 0x24002800b0a59 0x1400585168feb) (w 0xf1c2aa47f78012 0xda1e3c7030896 0x1f4203455588b2 0x11641bc4405880a)) (q (w 0x7d429243798722 0x101e25e81ce8723 0x12ca25ec7ef0c71 0xe3a17bc37905ee) (w 0xa5c08e81310da2 0x22c362837104ce 0xd2c11e82b50606 0x13bc2a2850509ce)))) (q (q (q (w 0xaa426a43798a86 0x99c1328297023a 0xc0c04586c505a2 0x139c11e82e7056a) (w 0x22e2a184ef0a8a 0x58208ec0df0b0d 0x46c38641df83be 0x1a7c33286a700a6)) (q (w 0xa5e31485b90c22 0x1d4429c805302f1 0x5e610e816b0f46 0x16fc22b84af097a) (w 0xb4610382188553 0x174a154c4bd0552 0x1f64388438f867e 0x19fc30286830cfa))) (q (q (w 0x14c25544b38cb2 0x16dc368c0910a4b 0x5040cb833f0ba6 0x183c08d86630c4e) (w 0x1a7435282d108d2 0x1c4623481070d5a 0xcfc2e986d10b75 0x1bec315851b032e)) (q (w 0x1acc16884670cce 0x119c38884b90d52 0xaa615485bf097a 0x65c33585250b59) (w 0x181408d86590282 0x1494168861c8a4b 0xaa433f86830cfa 0x1a6a154c5bf097a))))) (q (q (q (q (w 0x1496312860d0756 0x168c388c091071d 0x1fbe08d8795036a 0x14c19f808b0ba5) (w 0x17042ff86010c26 0x22e3f785a10c0e 0x16cc30587110365 0xa5c292808b0c46)) (q (w 0x150c22b86d9095e 0x187436c83aa8117 0x150c30286830cfa 0xfa4315408b8116) (w 0x195434a86a90d66 0xeac23385d68757 0x22c37d86f90dfa 0xaa40e081d70a92))) (q (q (w 0x174a154c5bf097a 0x65c19f81b70122 0x18621d5c6250b6a 0x103424583ff032e) (w 0xe0436a84370ba6 0x46c1d5834b06e6 0x150c28e85030db2 0xcfc1bc85d287d3)) (q (w 0xd2c3ae85a100a6 0x17fc300860d0c2a 0x14441f485fb0b82 0x12bc14b84250e4e) (w 0x1f5438b437988ae 0x1a6c34f83e9832e 0xeaa21bc6230c16 0x1c2a292c5430db2)))) (q (q (q (w 0x1afc0db83ff01aa 0x1b640a0819702c2 0x115c25785430a3a 0x18643ec838e81ab) (w 0x46c292834b01aa 0x454029816081ab 0x99c0d2819b0b42 0xe841d283ff0772)) (q (w 0x18540a0834b081e 0x17fc300860d0c26 0x147406a85fb0c0e 0x12bc39385110a86) (w 0xde4045829708ae 0x35622b84af086e 0x4562ca80df0b69 0x4520cdc7750ec9))) (q (q (w 0x150c281811b0ec2 0xdc411e8242834b 0x694300860d0696 0x16ca0d2c5430a06) (w 0x6960d2859301be 0x140c1ba833f0ce5 0x184434f86650a86 0x13840cd8381034a)) (q (w 0xae437042438b7e 0xe0c02985f90ce2 0x16ac2c5879f0cee 0xcfc1c084590cea) (w 0xa5e24385370fb2 0xae62d480df0b11 0x7b21bac729052e 0xffc223819103ea))))))) (q (q (q (q (q (q (w 0x18542c1840f063a 0x90c1a583750c26 0x14742438537034a 0x35439481150a86) (w 0x4562df84bd0552 0x103c18e87d5088d 0x45435086a30b26 0x1ca412184870a6e)) (q (w 0x12f42df82a901aa 0xb9c11e8540822b 0x199419f86730b72 0x45430886b30d3e) (w 0x16fc25e80d50486 0xcc0d040d58552 0x2442d44033840a 0xcc14b833f0cae))) (q (q (w 0x6c40da83730322 0x150c28186d90236 0x75c04582c90696 0x16fc15480d50382) (w 0x12f406a86bd097a 0xb9c19f866e8067 0xcc35086a30e3a 0x3540e081d70552)) (q (w 0x2442dc4033897a 0x1b640da833f0ce6 0x184434f811b0a86 0x16fc06a81c10066) (w 0x16f2019c5bf0966 0x65c19f85d30da2 0x185408d862d0282 0x13842cd85bc8117)))) (q (q (q (w 0x1ad433486ab0116 0x22e1e784610d46 0x16b402987cf0439 0xe041b98509095e) (w 0x19f408d834b0336 0x196433f86050d06 0xcc1e781d70116 0xce2df84bd0552)) (q (w 0x37c0e087250b29 0x174c2da80910366 0x18342a186d9067e 0x14c3d1408b8c4a) (w 0x354366875081ab 0x456104821b02d6 0x66e2c280df0b45 0xd9c3d180b30fe9))) (q (q (w 0x5040cb86bf003a 0xd4422c81150336 0x12bc25e808b0066 0x160a0d2c5bf08ae) (w 0x6942d0811501be 0x115c25784bd0116 0x7040d941158b7e 0x16a42e9809107d2)) (q (w 0x45419f86190c02 0x16fc04585430db2 0x1f9416a408b897a 0x70411c801b0022) (w 0x4440d9837f0ef6 0x174c2da83ab0122 0x1164312860d067e 0x6e2a184ef0db2))))) (q (q (q (q (w 0x1c442dd870b085d 0x75c0d9801d0702 0x16fc22c83e90382 0x150c36c84870a5e) (w 0x22c00d84bd0ea2 0xa6a045c3510066 0x44148829500ce 0xdfc3bd80150472)) (q (w 0x5740b0816b0222 0x16840a08053067e 0x6c04585fb0c02 0x115c2a284af09ce) (w 0xcc1a885bf08b2 0x6841b382de8023 0x81400ac459003a 0x1dec1b380048037))) (q (q (w 0x57c088801d86f6 0x1d52045c45902d6 0x70437485d30fc6 0xcfc045821d0ec6) (w 0x16fc00a87a300a6 0xae422b84af097a 0xd4400884bd0036 0x143bd40118066)) (q (w 0x14c0b080158222 0x115c257833f0b72 0x1994019835108b2 0x1a9c31481410d26) (w 0x16e208ac5bf0022 0xd4400d859901be 0xcc25e8011022a 0x41c35440118bae)))) (q (q (q (w 0x199a00dc6ab0d4a 0x79a08ac663020e 0x174c04887250752 0xcfc0298141032e) (w 0x41c30785b70c4e 0x5425541a583ae 0xcfc2e98091002b 0x1a5c28d8053032e)) (q (w 0x69437b86130c56 0x118400d85bf08b2 0xcc008846908ce 0x12f408a84bd06a2) (w 0x6e008846708d2 0x11a41e782f70d61 0x41c359411588c2 0x119c08a801b0d5a))) (q (q (w 0xcc1a884bd08d2 0x14c00a401b8022 0x116419f866b0b5a 0x65c0a086590cf6) (w 0xbdc34040158d06 0x69634383cf08be 0x19fc30280150c39 0xcc1a885bf0036)) (q (w 0x442a48114802b 0x12f41a88033002a 0x6c2a481a48037 0xd440198011002a) (w 0x106c2024011897a 0x6e17386c0802b 0x12e430984cd0b75 0xe3c2a186d90036)))))) (q (q (q (q (q (w 0x5e40e08405081a 0x541aa8457095e 0x12f42df801106aa 0x45623387548067) (w 0x441aa80150066 0x6e00d87548067 0x22e04580d50a71 0x22c10e81c10035)) (q (w 0x115c257833f0ba6 0x101420685bf097a 0x44202841b0022 0x14094401b8066) (w 0x6a019c4590736 0x3a42a6401b8f4e 0x41c3aa408b81be 0x4a400a86ae8253))) (q (q (w 0x12f400d84670f4e 0x5625e85490022 0x5c42fb80410dc1 0x1d8c0c6816b0b7e) (w 0x154200dc1d70e06 0x1e9c211840506d6 0x4425e801b0253 0x11842f7401b802a)) (q (w 0x6e00a801b02f3 0x1400487ed0a2d 0x14e416485ef0016 0x75c3b1816b0e06) (w 0x69625e80150036 0x79e23484610d61 0x79c0d281290021 0x176a00dc0150036)))) (q (q (q (w 0x8bc1198367054a 0x86c3f8818d034b 0x3ba0f6c459040a 0x75c3818763031a) (w 0x14c20f6c4bd03da 0x11640d182438aa2 0x108c0d28550852f 0x116414b818d0f4e)) (q (w 0x5400884bd03da 0x1fb434841ed8036 0x14dc18e8564852f 0x90c24385910d22) (w 0x7d410286e90592 0xa6e0f387630436 0x1544205830903e5 0x75c38187a705be))) (q (q (w 0x17bc14b824283e7 0x5ac0f385390592 0x6c0f681f30536 0x4625e8011002a) (w 0x175a00ac521060d 0x2cc2c840118022 0x6ec04a87a30fba 0x6e0f281e10322)) (q (w 0x131c35d80d502b9 0xb243a881410036 0x8640fa87250a72 0x6e0e8821d02d6) (w 0x16fa06ac00b0fb9 0x6e25e80110036 0x153a0d2c4590349 0x352045c08b0f06))))) (q (q (q (q (w 0x74400d84f5034a 0x520d2c4bd0022 0x50434880170532 0x35429c82c90bde) (w 0x5ac10c81f50ea2 0x5e0e88015843a 0x79630c80530b45 0x12f400880170b7d)) (q (w 0x22a00bc1a50036 0x440e884f50e52 0xb4200dc017097a 0x5c25e801103a2) (w 0xc7414c8470834b 0xb2429c85910d22 0x7d40b580d50bde 0x7443948219043a))) (q (q (w 0x4400b801b034a 0x157a008c5d7097a 0x1e9c2aa401781b6 0x147c27b401b8786) (w 0x1b84002800b0012 0x118406dc36907d6 0x5c43d385ef0aaa 0x10410e816b0b7e)) (q (w 0x4400d85bf09ea 0x13f20d2c5d7097a 0x1abc20280b30fd6 0x143fa800b0012) (w 0x15541b483c70896 0x5c43d387510f46 0x12f410c872503ea 0xb7a0f3c1a50022)))) (q (q (q (w 0x1e9c2aa828106d2 0x79c0d2801108b2 0x130c243825a834b 0x75c09485ef0fb6) (w 0x68c094c21b03ea 0x4a20f3c18d08b2 0x11640d181d7079e 0x12f400881a50036)) (q (w 0x1e9c06d80368253 0x104094816b02e2 0xf3c2df845903ce 0x440d281d70036) (w 0x5c2c6401b897a 0x174a00bc08b0b5a 0x46c1c1833f08fe 0xecc27b851704c6))) (q (q (w 0x1400580090066 0x175c01b836905be 0x5c429c87a70eaa 0x6940eb801b08b2) (w 0x6e25e85bf0022 0x15441d9830b0fc1 0x6340d187a705be 0x81410d403388b2)) (q (w 0xdc07785d6806f 0xde01984590346 0x6c0198729002d 0x158206dc4bd0022) (w 0x3040f7855101d2 0x8542eb87a30116 0x44019803701b6 0x1642019c01b097a))))))))) (q (q (q (q (q (q (q (q (w 0xa0416f803781be 0x81c3d187a70bae 0x1a42045c20508b2 0xcfc16f85d3005a) (w 0x175c3d1828100a6 0x152437785390f4e 0x22c3a5839d08b2 0x6c25e85bf0022)) (q (w 0x12b40b0401b8066 0x15541b480d4805b 0x4400d81d10f4e 0x7a43964033897a) (w 0xda43ab872f075a 0x3543d3822f06ce 0x44019821908b2 0x4625e801b03a2))) (q (q (w 0x6e07580e50add 0xb6a019c0eb0f59 0x37c2b3408b81ca 0x3b42bf40db81ca) (w 0x1fda06dc0db0ad2 0x8f434e40ed8d22 0x4a62b0828a81df 0x1e8a0d2c18d01d9)) (q (w 0x554008808b8116 0x3ce07480f283cf 0x3cc2a780e50a95 0x7a62a886f281e7) (w 0x1eda0f6c1e70e69 0xcf20f7c009000a 0x81e1c181f3890e 0x90e38a87a5083d)))) (q (q (q (w 0xcd424384410ae9 0x3de14c838301ee 0x16da12dc0e50f45 0x414387428b8eee) (w 0x242a880050016 0xa5e38b8750820b 0x52094c0e90251 0x1d6410e8129031a)) (q (w 0x1c0c082401583ce 0x7b40aa818e820b 0x1a2c1c1853e831f 0x14e43aa85510532) (w 0x8740b581a50e5a 0x63c082801502aa 0x1cb409586f4831f 0x7d414b82c88257))) (q (q (w 0x55439681910432 0x563d1818f002a 0x96c00a81d105b5 0x8243a382da802b) (w 0x1fd200ac01504b6 0x5406f818f8b22 0xedc29d40158f46 0x37c3a4818e83cf)) (q (w 0x563d180150116 0x13dc29982070a2d 0x46198801083db 0x1b0a0bac15502e9) (w 0xce4181421981fa 0xa5e1e982a284b7 0xe3214dc3390569 0x40438342a386be))))) (q (q (q (q (w 0xa160d182848553 0x52a15ac46b05b1 0xce4036414b88be 0xae61db867e80db) (w 0x412060c0c10e75 0x542eb410583a6 0xb661f7864885a3 0x49417bc3db0735)) (q (w 0x186c173861c8607 0x1a1c17386768613 0x36606c858c8617 0x10bc1f287c907bd) (w 0xcc61c185530be2 0x175a168c2d10b7d 0xce62e9875505ce 0x10a2184c3090c55))) (q (q (w 0xe0c24385390532 0x175c3aa80ed05fe 0x12da1afc339067b 0xb740de82390222) (w 0x150c281809d03a2 0xbfc3aa82f105b6 0xcf417080ed0bae 0x1efc168409d86be)) (q (w 0x1ed4168409d813a 0xa6412d409d813a 0x6e00d839885a3 0x5860ad87df02c1) (w 0x16da178c6330c61 0x18c219ec63f01d6 0x4742d2435f8532 0xdd60298662823b)))) (q (q (q (w 0x51e1ec81470e41 0x47407880eb0afd 0xde607584da823b 0xdfe31880eb0b51) (w 0x1e8a1c6c32b0621 0x16ca1c7c63901d6 0x172a1ccc63b01d6 0x2741c7437986f2)) (q (w 0xe6e07585ba871f 0x1e603c807b0815 0x1ee11882b10069 0x21630480850af1) (w 0x3cc2bb80e10b59 0x3ce09485d681c3 0x18f2094c37f0cb1 0xdfe2da867f01d6))) (q (q (w 0xea618385e90ac9 0xb619b811b0059 0x1baa1d5c2830b01 0xa6419a81e7084e) (w 0xae434043ad866e 0x18d406e858c8573 0xf443a740dd823a 0x5dc109411d8786)) (q (w 0x45608a85d68767 0xe82070c76f01c1 0xf0e33486610fe6 0x183a1e3c2b90d0d) (w 0x1a121f4c69d0236 0x1e9c0f4439b8736 0x35e19b80d683d3 0xb521a3c337068d)))))) (q (q (q (q (q (w 0xcdc16b42d5866e 0xb4e19b82d285af 0xa32148c3370521 0xcdc149428d866e) (w 0xfae19b871c8527 0x1b021f7c33709a5 0xcdc22b441f866e 0x10de19b8542884f)) (q (w 0x1512220c3370e4d 0xcdc35f444b866e 0x118619b875288af 0x1b12235c3370dd5) (w 0xcdc1fe4471866e 0x11fe19b853a87fb 0x9fa243c33709f5 0xcdc3de427f866e))) (q (q (w 0x12ce19b8716895b 0x12420a5c3370295 0xcdc25a4491866e 0x12de19b86e0896b) (w 0x1faa25cc3370ee5 0xcdc00a44c7866e 0x81e19b8206802b 0x3da0f3c33703cd)) (q (w 0xcdc0f640f7866e 0x7ce19b81f283db 0x27216cc33705b1 0xcdc1c7409d866e) (w 0xe3e27982d4866f 0x1352269c0530521 0x84a037c2bd00de 0x11e408681c303ee)))) (q (q (q (w 0x44c08c813b027e 0x1344257815f02ba 0x135605880d68427 0x125e06b8497084d) (w 0x115a27bc6e50881 0x11b42eb44fb8282 0x124c0d9446d8c72 0x13f60cb81b68927)) (q (w 0x18d2284c39707e5 0x10da071c01b01c6 0xb5a28dc3ff0a3a 0x1004220451f89e6) (w 0x3fc08183a48803 0x149602980d68a43 0x15e02b801f00cd 0x14c601d82a100d1))) (q (q (w 0x151a299c5130895 0x14ee1db845f0f56 0x112229fc1af0f89 0xe3c36544f789ee) (w 0x7ec27b438f847a 0x11fe207847e89ef 0x11022a1c0eb0d01 0x14cc1d2454588da)) (q (w 0x14ce39c85ac874b 0x115a2a3c72b084d 0x5dc0ad4457832e 0xb5c15d82ac82b7) (w 0xb0420b454b85aa 0x14dc0fd84f7088a 0x14c14944178f56 0x146e1a5851a8a9b))))) (q (q (q (q (w 0x15ea2a7c2990295 0x154e2d9867d01ca 0x6c2bb80e30b59 0x38e1e987708037) (w 0x1c122aac46d0d95 0x5222afc70303aa 0x6240d141498312 0x74407041a388b2)) (q (w 0x352070c6ed01aa 0x74622c87a1042a 0xc5c0d183350d21 0xcfc19c81d10dbe) (w 0x38607081d10cba 0x3560e9855f01a9 0x17bc17f80f70a71 0x3843aa83030672))) (q (q (w 0x3b423487a701aa 0xcfc2eb8155046a 0x16b437b801481ab 0x36606c857681c3) (w 0x38400880e50af9 0x16fc2eb801508ce 0xf7a00ac10501aa 0xb5206ac24d049e)) (q (w 0x452043c2e9010e 0x146c32040e1820e 0x3de236863d0c76 0xfca08ac3270e99) (w 0x48c2df41a38316 0x7461c680dc8247 0x11b20e9c3d1075d 0x11b419b421581c2)))) (q (q (q (w 0x79e22f81e6846b 0xeb2037c22300dd 0x1174198422388ce 0x81e2328206849b) (w 0x13da127c45d08fd 0x1c4c2d042d588c6 0xcc60ff8786864f 0x5404e8215079d)) (q (w 0x1abc00a809c842b 0x36200ac105042a 0xe6c321409d81b6 0x41619385ba81b3) (w 0x198a10ac3750b6d 0xd7c31f40ef81de 0xcde0a084b8864f 0x11da093c1d5024d))) (q (q (w 0x70c0e3816d0fa6 0x4fc025802c86bf 0xe36046853c86eb 0x4de09b812f06e5) (w 0x1e21cdc43503d1 0x6bc1ac43ad86a6 0x1eac25984b5099e 0x1b221d7c1fb0282)) (q (w 0x97411b43cf8282 0x5d4183425d8586 0x150c2db41758c7e 0xe00181be8587) (w 0x6fe18c82ed0669 0xef43af87b9083d 0xe04c8002860f 0x1dfc39f84310f71))))))) (q (q (q (q (q (q (w 0x71414c8335037e 0x10b41c385370a32 0x1e7218cc7ab0a5e 0x50436686c90fa2) (w 0x1f44016810e87bf 0x5cc23b810d093e 0x5043ae83df02de 0x7bc3d380e287bf)) (q (w 0x105e295841681c7 0xe84391817b07f2 0x9fc28983b70f36 0x7ec29d8427090a) (w 0x5ee0bd8416885b 0x10b41fc87e707c1 0x12043cd83a10e46 0x109c242827f0a26))) (q (q (w 0x9f40fd853b0582 0x177a1fcc3b705aa 0x71c13e83f904a2 0x12041ac814b07c2) (w 0xb0421384d104fe 0xedc16a81fb0a76 0x9f615f82ac84a3 0x18e213fc4ed0a95)) (q (w 0x7ac1f342ad802a 0xce019857683d7 0xf7a160c1410921 0x144c0cb8193032a) (w 0x109c22582c1095e 0xfe63c483e687bf 0x65c22b85e70801 0x10b60d38476882f)))) (q (q (q (w 0x191a0bcc1790bad 0x10c610f82210a9a 0x38623680e102f1 0x7820bcc40b07cd) (w 0xfec0bc440b8552 0x175a1fdc2a70692 0x38607080ed08d2 0x3f425543b38766)) (q (w 0x151a21ac0ff0202 0x38422b819702b2 0x102620483e682b3 0xd421a9c35307cd) (w 0x106c1f3435187ee 0x10ce07084328837 0xf9a217c0e1085d 0xadc1f342b18562))) (q (q (w 0xf8e07083e2856f 0xf82224c0e10891 0x38422243e181c2 0xd1e0708346888b) (w 0xf9a223c0e1088d 0x6741f3441d883a 0xf9607083e4833b 0xf9a1abc3f706ad)) (q (w 0x3841f742cb8596 0x117639883e687df 0xf9a22fc0e10a81 0x3843d544638d72) (w 0x107e070841e88cb 0x109a1c5c0e10715 0x38421b442781c2 0x11060708440886f))))) (q (q (q (q (w 0x112a233c0e10d95 0xfdc139444b81c2 0x11a61fb875a84e7 0xf9a236c76707cd) (w 0x15741f3447f8f16 0x127e37183e68923 0x11c2255c78107cd 0x3841fe447181c2)) (q (w 0x108e21183e687fb 0x1a62226c44d07cd 0xfdc26144d187ee 0x13de3c283e68987) (w 0xf9a243c0e1090d 0x384259407380e6 0x128e25183e68967 0x12d2289c7cd07cd))) (q (q (w 0x38425b44b581c2 0x12e607084b8896f 0xf9a0d0c3f70341 0x3842634405880a) (w 0x4ae1fb812a898f 0x7b2121c3f70485 0x3840f941ed81c2 0x806070820083e7)) (q (w 0x45228dc76b07cd 0x1e41f3411587ee 0xb6070802c80f3 0x84a03dc07b07cd) (w 0xfdc162421381c2 0x115e0708456858b 0xe921c7c0e1071d 0x38424b43a581c2)))) (q (q (q (w 0x3de1fb80f6892f 0x100206ac0e101a9 0x1bc41f3440181c2 0xcc607083308a77) (w 0xf9a294c52907cd 0x38427d41e983d2 0xcbe070832e89f7 0xcda1bac0e106e9)) (q (w 0xeb41f3433781c2 0x97612e83e6875b 0xa128c0e104a1 0xe6c1f3400387ee) (w 0xc1e07083068737 0xeba18cc0e10631 0x3840bd43af81c2 0xb0607082c082f7))) (q (q (w 0x105a1efc0e107bd 0xd2c12340e181c2 0x65c07b42478896 0x65c1f743e78bfa) (w 0x105e0cb84fa87ef 0x1422027c04f01ad 0x3c431d45098316 0x2c4263453d8b26)) (q (w 0x13343ca85a28a83 0x143c29f8418899b 0x71c24e847d0a4e 0xefc224450f8386) (w 0xa7614e8346877f 0xde33d80370b61 0x1ebc11b802100d1 0xc8e1918449831a)))))) (q (q (q (q (q (w 0x5a229fc007007a 0x41c11583c90506 0x14fc04e4107831a 0x37400b8107006e) (w 0xc8c06d41698656 0x41c01e81690b5a 0xcac06e8017006e 0x2426d4007800e)) (q (w 0x36e01b8007000a 0x5a636d80df0a59 0x1124163801300c1 0x2401e8169003e) (w 0x63408380db013a 0x1c06e8017006e 0x1b6c074800c800f 0x1e1958006801b))) (q (q (w 0x125a009c2e7040d 0x5cc0af401782b2 0x34c3e184770226 0xf606f85d6806f) (w 0x69c101815102b9 0x8641ff406183ba 0x12cc09d809d869a 0x13fc265806103c2)) (q (w 0x2d408d811908f2 0xfbc0db80b701a2 0x12ec2578197002e 0x10dc28e8427090a) (w 0x1e543cb83fe80c3 0xdc27f81a70356 0x115c09d813f08f2 0x22406784fb098e)))) (q (q (q (w 0x12ec28e8061011e 0x65c2138437095e 0x1e8c01e818e80c3 0x22629e867c807b) (w 0xfe403c807500e5 0x540d0407388fe 0x1594372844080eb 0x23e05985b080f3)) (q (w 0x1bfa069c1910a75 0x164203ec53b00fa 0x7d41048487011e 0x182403e86ed032e) (w 0xe9c00a85490c42 0x13743dc824c811f 0xeec1de85bf05fe 0x1a3412787b30eb2))) (q (q (w 0xbbc1d4844d067e 0xd941a2833905da 0x19342ec835b06d6 0x17bc1d380150c12) (w 0x197206dc697011e 0x14bc28c80db066a 0x10dc28184650a6e 0x15e407285b081b7)) (q (w 0xe9c0eb8702820f 0x5ac18383e282a3 0xe241c3821b0efe 0xd0c2c88429040a) (w 0x1a5c06d831d0682 0x17641ad810702a2 0x17bc00a86090c9a 0x119428c83a7011e))))) (q (q (q (q (w 0xcc43e040db8d22 0x134411186d3070e 0x19342ec835b0d2e 0x165c2a781350a6e) (w 0x188423285190cba 0xe9c00a80db00fa 0x1a4404785ef076e 0x21604285b082b3)) (q (w 0x1c0c0a881c10366 0x182421384bb02b2 0x5406d807d0c42 0x5440834159874e) (w 0xd6c18c83ea820f 0x17bc304864d0bb2 0x23c08384d10d2e 0xe9c00a80db00fa))) (q (q (w 0x165a0b4c6910cba 0x17640e2842b0dba 0x17bc0df86090c9a 0x119428c852f0266) (w 0x36c03e808f09a2 0x197414c83a7002a 0x1a5c0b482ef0d22 0xf5c1bd4133820e)) (q (w 0x10843ca868b0222 0x109c29784bb0266 0x41c34b84d108ca 0x188403e81590d1a) (w 0xd9c1b2869101b6 0x23c1d380150c12 0x36e1d383ed00fb 0x9241a582a707f9)))) (q (q (q (w 0x103c1f582e10672 0x116404785ef045e 0xf4c17f83d10d1a 0x23e212807d01b6) (w 0x12ec04780d30361 0xf4c17f811b084e 0x16fc1d380150c12 0x23e03e80db07aa)) (q (w 0x1141fa816b096d 0x8cc1178561054a 0x54304836906ce 0x17d41e982ff074e) (w 0x11603e80db07aa 0x13d434b81c1011d 0x1141d3807d02a2 0x70404281b4808b))) (q (q (w 0xbfc21384bb0236 0x36c1ea85f507a6 0xe9c00a860900fa 0x734047407d808a) (w 0x1142bc807d0f22 0x19741d380150c12 0x135401740458cf6 0x1b6a017c03f0106)) (q (w 0x147c233407d86f2 0x23e18586b6810b 0x34e2d180e50ad9 0xfe2004c0450011) (w 0x8140cf85c707ee 0x170c08581c10436 0x24041809b002a 0x26c002809e8137)))))))) (q (q (q (q (q (q (q (w 0x3204dc045002a 0x26c0c687a3000a 0x23a006c0450012 0x23e2178433081e) (w 0x11a204dc18d0a61 0x8da06dc23104da 0x1141794107808a 0x2e022800a8217)) (q (w 0xc92002c0450009 0x11417c4133808a 0x566022832c82a3 0x127a0b4c0450aa1) (w 0x114255418f808a 0x68602287a0833f 0x17aa0d5c04505bd 0x1143d741bf808a))) (q (q (w 0x73602281ee838b 0x9720f4c04503d1 0x11407141ef808a 0x116022807281c7) (w 0x119c27484310b4d 0x1cc0ec85f280e7 0x4e40b3829280e7 0x87c23383a509d2)) (q (w 0xa320b3c2250442 0x119c274829300ba 0x62c2ad8221043e 0x169a02ec3d302ce) (w 0x155427481678a9a 0x1742df8221043e 0x18ba02ec64700e6 0x322039c0eb03b2)))) (q (q (q (w 0x192a101c133017a 0x3942b8407380e6 0x1cd432580730022 0x1762d3805d0ca2) (w 0xa541c081a30ab5 0xa4c14683710086 0xb6427884e70a0a 0x894110821f0122)) (q (w 0x169c02e864f0c92 0x13a411081668087 0x17cc08d83770a0e 0x174327821f044a) (w 0x1d5c021405d8c8e 0x10e02e864707aa 0x192a02ec32b0079 0x87c22584e702fe))) (q (q (w 0x10c32986470442 0x18bc07585a68087 0x192c02185ff002a 0x1ce0e283f08087) (w 0x11ba0b3c39306f9 0x12e02180510096 0x3f408182cd0bb9 0x134c274855480a3)) (q (w 0x81e161863e8347 0x6dc10c811f08f1 0x86e02180910e72 0x85a10fc1f503c1) (w 0x41a0b2c1650722 0x4cc18880db0566 0x16dc10a849681b7 0x8860218474842b))))) (q (q (q (q (w 0x11e2000c0430001 0x10c23d42238086 0x8be0218320844b 0x19b2114c0430451) (w 0x10c23742318086 0x8de02184728467 0x11820bec04302f9 0x10c18f42498086)) (q (w 0x93e021877c849b 0x1b212ec04309ad 0x10c3e8406d8086 0xa3602182a88507) (w 0x2ea14ac0430f75 0x10c10940bb8086 0x94602182508427 0x102a152c04307bd))) (q (q (w 0x10c16042a98086 0xde02180368567 0x1d0a021c04300c1 0x7740ae406187a6) (w 0xb06075864483bb 0xf82161c0bf037d 0x119425a851906de 0x50e1338142858f)) (q (w 0xa60f0802903c5 0x13da133c23308ed 0x3ac2d142cd86a6 0xb042de42d98c2e) (w 0x4141f5806c8583 0x117c27484f30b3a 0xb7e11e82e708ce 0x12140d9820d03c1)))) (q (q (q (w 0x65c21b84270db2 0xbbe1e2810685db 0x12bc0fe813f006d 0x5c21384c708ae) (w 0x540b8820b0086 0xdc0ff84c6806f 0x540b8820b0086 0x8cc1b18476806f)) (q (w 0x65c09d813f07fe 0x4fc14642f381fe 0x12140f184b90276 0x22c2eb413f884e) (w 0x5c0f284968117 0x7b417b805883c7 0x2040528069038a 0xba066c1c1019a))) (q (q (w 0x42c05480830926 0x33401d805f018a 0x143a881cd008a 0x75c0e080150f4e) (w 0xbe05f80bd042e 0x74c3cc810b0619 0x105c28b8535001a 0x3ec0b185bf006e)) (q (w 0x6ac0e6804509b2 0x1e8c3d380050ea2 0x30c00a8171067e 0x2fc05e80b10116) (w 0x5c42eb8341005e 0x22c10b8317002a 0x1642cf81ec805f 0xd04129824500ce)))))) (q (q (q (q (q (w 0x7342eb810705ba 0x1fc05180050356 0xe404080a7014a 0xbc06580c90076) (w 0xcfc10b81c103ae 0x1d52017c3170116 0xe60e081d707d6 0x12540cb84c30801)) (q (w 0xc4202fc2a7058a 0xd0401c805f0a82 0x1e9c3a885d7008a 0xbc0fa82090bde) (w 0x540b8833f062e 0x9643aa402f8116 0x17bc3d380450ec6 0x5404581f50412))) (q (q (w 0xb843a2402f805e 0x103c20f83ef0802 0xe63a88197067e 0x145c229800d0485) (w 0xe42f780430656 0x136407d876f0b7e 0x1d440028755008a 0xcfc3d180090f4e)) (q (w 0x30c00a81710416 0xbc10b81d70382 0xbd40a6400d8116 0x3404b807f0406) (w 0x108a006c08b005e 0x1e9c0d5816900ea 0x342708549040a 0x5a4060400d8116)))) (q (q (q (w 0x12dc1eb82fe805f 0x10fc29a80d10502 0x11402182a5006e 0x30c00a81710416) (w 0x1e9c0d5875102d6 0x2c00480fb09b2 0xbc0d287a3000a 0x340c385bf031a)) (q (w 0x3cc3d1400d807a 0x6fa006c00d005f 0x180c213403784de 0x19f201cc67f0c3a) (w 0xb6430e40438732 0xf9411c826080bf 0x1a401f816b0522 0x2403e403f80c6))) (q (q (w 0x18e0e885ee8013 0x962033c2c10d0d 0x62c2df406983f6 0x2e005807c80eb) (w 0x782006c00d0979 0x11dc1af813b035e 0x70c10682130096 0x1fe2578211038e)) (q (w 0x20611084e304d5 0x12fc0ff83bf0451 0x111a04bc1cf080e 0x25e04b81a70352) (w 0x122c0db819107f5 0xac429440a38236 0x12405b8496814b 0x72c09084a5046e))))) (q (q (q (q (w 0x12ec0cb81b3036e 0x1fa415640a7884e 0x2f604884fc8153 0xbc060c1870341) (w 0x4425e8459018b 0x62c03940118116 0x3260bd82508117 0x1402065c41b0809)) (q (w 0x1eca066c34f044a 0x6ac2cf40f38022 0x27a07dc18b024a 0x2bc055801f00ee) (w 0x27e008873480ef 0x65c263820d07dd 0x2be00887be8157 0x16fa085c223094d))) (q (q (w 0x4422d412181e6 0xeb4166414d87ae 0x441a982cb0562 0x1b9c04883f682c7) (w 0x1a4343416982e2 0x36406e80eb0656 0x1dea034c31700be 0x41c0e68005055e)) (q (w 0x110c139418b87a6 0x45401a818b045a 0x23a08ac01106a2 0x1c341088111098a) (w 0x4542df80530072 0x14bc075835101f6 0x3421384af08ca 0x17c0b485d2811f)))) (q (q (q (w 0x5dc01c40fb801a 0x1a0418185bf00a6 0x4a407580fb011e 0x17c06c80e706fe) (w 0xe60a6835100d2 0x18a034c3db0b7d 0x29c20b82b30162 0x117c15382ab047e)) (q (w 0x13cc0cb8091060a 0x4400685d308ce 0x18c156817080c7 0x18c400685d305ce) (w 0x185c321863d0c6a 0xdb401c85c90c6e 0x4f40f04039829a 0x23e00885cc80c7))) (q (q (w 0x16fc053c0110f69 0x3f40ad85e481f7 0xd241cf822e822b 0xc3c27b827504c6) (w 0xc5c15e846d006a 0x8ec047863f066a 0xb9c182845f054e 0x342e980dd01be)) (q (w 0x119c2a284f30a22 0x190c31b80390c62 0x17f431a814d0c7a 0xd600887e90152) (w 0xe609e83b90741 0x76c1d0827b0749 0x11f428a852b0832 0x10dc28e81f703f2))))))) (q (q (q (q (q (q (w 0x98c00887408153 0x62e1ea85be82d3 0x63a057c0af0b7d 0x476008871b023a) (w 0x202045c08b0b7d 0x96c14982770056 0xd8c1b084448103 0x1c4112827e831f)) (q (w 0x35c02782d70092 0x152a024c4f30906 0x20427684e509de 0x33c06880b5049e) (w 0x13e00685d3047a 0xb9c22f823502e1 0xbc42e986430c6a 0x1fa401a8011001a))) (q (q (w 0x1c61948312806b 0xde00880bf006d 0xa9c1e58289089d 0x2061ff8403081a) (w 0x40c2f084ad0bd9 0xf6c06040cf81fe 0x35e00887328183 0x187434382b90f61)) (q (w 0x69612581068343 0x1ea20d3c41d0e6d 0x50429083a5044a 0xda0d7c4410a22) (w 0xbf40f741b38456 0x73636682c88397 0x874017c187005d 0x1b341a682f2830f)))) (q (q (q (w 0x12bc21b851d02ba 0x87c10b41d1884e 0xffa0abc16b02ae 0x1b340e8834d0352) (w 0x44c127850102ae 0x70421a80bd0232 0x1b6428e84af090a 0x109c1f780d1016a)) (q (w 0xdb40cb81e3086e 0x174c00a81710122 0x9e403741d1801a 0xcd411d823f060a) (w 0xac23384f308be 0x664206840080df 0x8fc0eb80bb0872 0x134c1708309059e))) (q (q (w 0x13a424d802b00de 0x37c06981e308ce 0x189c0f2861d0532 0x74430f85c50c32) (w 0x174c00a81710122 0x7040c3402b801a 0x5c4048819707de 0x2ee00685d3002a)) (q (w 0x187407480c10aad 0xae01585bf0176 0x4ec11185010139 0xa40f080b5049e) (w 0x14740cb84c70fae 0x3f42138485086e 0x3440ee409d8232 0x55c04e80170177))))) (q (q (q (q (w 0x2f40c385bf002f 0x1b6425784850382 0x24421b842707de 0x5c40cb800d0ba6) (w 0xc1204ec36d002a 0xd4403083090bc6 0x63414b813309e6 0x155c30c85250162)) (q (w 0x119c241809101d2 0x540b8800d0ba6 0x18740cd80c50b7e 0x4401583d3013a) (w 0x36c00285c680c3 0x14940588061050e 0x16fc04881330c32 0x63414b83d3018a))) (q (q (w 0x120c01580e90aae 0x27430e819b08ce 0x540b8800d0ba6 0x12bc00b402b8022) (w 0xfbc0e08427090a 0x1b6405e81970122 0x5c400685d3086e 0x10b439c4017802a)) (q (w 0x46414682a9052a 0x1c342c7812d02de 0x2cc05b843502ba 0x10dc36c809101a2) (w 0x174c2138485095e 0x8c2030c141001a 0xc14132836105c6 0xf0c0d087b10476)))) (q (q (q (w 0xc54087854b054e 0x93c131850109da 0x1c3408c81af052a 0x34405b80b5086a) (w 0xb240a080910162 0x109c257846709e6 0x342e984410a22 0xa94334409d8022)) (q (w 0x85429280cf0cb6 0x120c1648091013a 0x27600685d308ce 0xc4c19580610601) (w 0x1c3408c81af04c6 0x2c406880b7016a 0x1860088427095e 0x27403085250a71))) (q (q (w 0x16fc015809106da 0x174c23384830592 0x27600a8171001a 0x6da038c01100e1) (w 0x41c12b811103be 0x2c4068807104da 0x10dc36c83d70122 0x342e98427095e)) (q (w 0x5e43bc80ac80e3 0x6dc0da81910382 0x41c12b80210222 0xf5c138826d033e) (w 0x6cc3c740ad86a6 0x16242b980ad0922 0x148c02080df01ca 0x24403884970a4a)))))) (q (q (q (q (q (w 0x120c1a983d70b7e 0x174c21b86d908ce 0x97c00c4071801a 0x8e417584630f1a) (w 0x5e41538085060a 0x6dc0da81910382 0x72c08382570222 0x1b6403885130e3e)) (q (w 0x244233843709e6 0xd4c00685d302e2 0xac04e816307ae 0x4440b24019802a) (w 0x1b641f781b70382 0x1c62138485086e 0x41a00cc0a70031 0xac41d5823902ce))) (q (q (w 0x13b418a83130a96 0x4640d7824f04c6 0x734386816b0222 0x34405b80b5086a) (w 0xf4c048836d0162 0x12bc23384f30592 0x4400685d3084e 0x6fc00285d0813b)) (q (w 0xa5c0d7858904c6 0x11c0ca80df031a 0x14942918041009a 0xdb404e849709f6) (w 0x6401585bf0122 0x174c23384830592 0x4400a8171001a 0x58c2508106800b)))) (q (q (q (w 0x1cd4002409d86a6 0x443da80110032 0xc241ca8764800b 0x98c03781bf05c2) (w 0x174c23384e90936 0x187c00a8171001a 0x1874069819b0b8a 0x125c00880b1000a)) (q (w 0x5c4048861903ca 0x1400685d3002a 0x6600286270b7e 0xdc04d801f0b8d) (w 0x4cc03d846d020e 0x64008818d052e 0x155c069819b0056 0x26e002861d01d2))) (q (q (w 0x640c682970139 0x155c01580150136 0x1ed4002861d01d2 0xcac22a40058022) (w 0x5c08d80bc8033 0x5400685d302e2 0x1a8a00bc4370db2 0xc4a015c689054a)) (q (w 0x44195801908a2 0xae015869c8033 0x26e0a0802d086a 0x46c0b5850d0369) (w 0x7d4015809d879e 0x34427d83370202 0x12bc21b86d90136 0xae00a8171084e))))) (q (q (q (q (w 0x504068802d00c1 0x152c113826880c3 0x13ac27184df035e 0x41108237013a) (w 0x11c080819503ea 0x125c27d8337009a 0x24401580610a4a 0x13cc36c84af02e2)) (q (w 0x119c21b84270906 0xd5400a80450ba6 0x16fc00b82c9000a 0x61c0eb82da8057) (w 0x7040098754808b 0xbfc0c3804501da 0x175c00685d301ca 0x3cc009c0050056))) (q (q (w 0x11608180cc8057 0x540b8802f00e1 0x342e9809107b2 0xbe00a8171032e) (w 0xbc00bc0170b7d 0xb9c037849a805f 0x177434e86a10cbe 0x31c01f40618d12)) (q (w 0xb8403b802104aa 0x1bc18a8313037e 0x75c14c849b04c6 0x154c380865f0ac6) (w 0x5c42e986890d3a 0x13a4232851901d2 0x1400a800d08ce 0x8600880d10162)))) (q (w 0xfe08d86d70059 0x5c42e9802100c1 0x54006846709d2 0x10d401f80d1000a) (w 0x5c42e9809101a2 0xac21b86d90b7e 0x10c015001a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805962143481282566),(1,6863013050369298194547),(2,127006546542623),(3,16980517085),(4,12886098054),(5,12886032518),(6,215),(8,223),(9,8855491103808744284191),(10,1581239),(11,869290393312124959),(12,109417121596906287424954410),(13,1573016),(14,1071983720075542694),(16,72542670457813063333830683),(20,1414163272303001611),(21,8855306452374993199135),(22,463901001343385614),(23,1058452023022149663),(24,8781704123664945242278),(25,10201079832),(26,136352328269855),(27,112713364906123),(28,13356005718149585920045),(30,156),(31,767553956373754371656273543182),(32,9664061455),(33,15436611686),(34,4206335084793312657414),(36,71282163684086375678262412946939527190),(37,14351922699557398528015),(39,2312457169237373635319684411908102),(40,1612415116274950179),(43,7674638264415126954119),(46,2072797),(47,12886425658),(49,11585037196439035723821),(51,16913006716),(52,16040910894),(54,56831271426894235268499945912483307554),(56,589317795864679493029499125782),(57,8892402629995918655633),(58,132503030603822),(60,563012083009683516),(61,1053964373361074290),(62,105562915291270),(63,589421233734336551205171968250938036338706),(64,7505118023555179712303899758837810),(66,47834259308566),(67,12618009843414642122777),(68,126456723374182),(69,8892402629995918401582),(71,1974503),(75,34712057846536005809471313895814696332731686862872),(78,51513710602267471505236364312772468758),(79,1974507),(81,7261870192064704909931283600498710),(82,136904366006386),(84,33067857354168633469377840186987115144480955891746),(85,4243043903368260173846),(87,1974318),(93,91276150149420264703909915),(94,93695994163116321102151711),(100,1393959929388077116456099580447658356863565858),(101,9335174021861546049650),(103,138554169499683),(106,1657386792527667271),(107,129207381934285),(108,16644571256),(110,1573020),(112,67103500078485134052352042),(113,16712081639),(115,1573008),(119,1080990361923018823),(121,1925295),(123,70730646814484620961644594),(125,1892398),(130,1116998272918429726),(131,14228750536),(132,98416089710726),(133,1346594981489491974),(134,14905419600110310195234),(135,194621209362531),(138,11142914320168420458531),(142,9335137998011658092658),(144,1925166),(145,100616522227758),(147,1121523313090437255),(148,1572942),(149,8486340044604436758643),(155,1612345298024603689),(159,247606143921333798935885725702),(161,13355924648407215857675),(162,10994736881380184383498),(163,129207784300683),(164,132507124637871),(165,563012083009585200),(166,1925351),(168,136903761952921),(172,139103053611165),(173,11142342363015744405542),(176,11142698173774585741350),(180,14764564507),(182,117269494144196338226946082),(184,1490998),(186,7464521003396424265348751452274735),(189,170161124192880507379636556270046649131042),(190,36272091640008665385730100),(191,12322934001327489499206),(192,2028399432408039214169089823227920),(193,2271877479334687806636249575604240),(197,16175194158),(199,208915598712892),(206,100617327632498),(209,7083910055710064762911),(210,14228750409),(211,1121513417552896114),(213,171),(226,132505379938449),(228,113643491624268673533354039),(230,11142887295272188502030),(236,16174817455),(243,563013732679901276),(244,16980582514),(245,9335174026812032729202),(248,106115422830749),(249,66527433523256),(256,14020088505352482938909),(259,16107700336),(266,1080925486374404118),(268,1819518574713471015),(269,421969577030705656456758333513648002187274),(281,1751918947952836614),(283,1769933346462318598),(291,517973337956999210),(292,6774587281134231325918179115991110),(294,30226687684108831536250908),(295,15089702383366206349318),(296,170161124172583240076370522944585802842146),(302,14942425704640249831496),(307,247603725516224686323537100806),(318,1522281003132542994),(320,9298240007917839073450),(321,14942074387581001416719),(322,76171514199768713013952688),(324,130307027779789),(325,131947905556510),(327,297137346941367964621597106216),(330,14351832620417824284678),(333,100949106358957323512569887),(334,12987016787981905887309),(337,297137347494716228791800496162),(338,2535581007247792588184223685558303),(345,2535566149850188328264132368547871),(346,111225344855148633803726895),(347,14161174642),(353,999910181373714571),(355,34156139364758386114945066),(356,1917034),(360,100949475365906288218857486),(361,1540279456911474710),(362,563009333223759931),(367,2765553771718065055210284430848821331445276727),(374,4243043903368260304918),(375,1085497818096500936),(376,1035945574924869696),(403,1080969470195408960),(404,76171182144862937690120394),(407,14020088509751939129436),(409,12618009843415447429145),(411,481918149437284378),(413,29922832695026112912244742),(414,131954281152609),(419,1585320401323098192),(426,15705358563),(427,15436898419),(428,11806479192865622130736),(442,3800385095994014294027),(447,15705047146),(453,931039717331005828323848421448),(454,11437373171306787553299),(455,463919145969901590),(461,139104932790386),(471,37782879758955350617096239),(473,11806425149670160793647),(480,1121523314298642585),(483,1135039063197065312),(486,138554371817676),(499,579425458704555253046377447483),(500,8855473083357954695207),(503,30790016974870),(515,2434136759790973803798492227059736),(516,134154512908402),(523,4243233054552609906714),(524,921139219441970303187357696050),(526,136905641074802),(527,66528238829624),(531,432),(538,247723820377620494),(539,420),(544,416),(546,1711436585663037500),(547,1711436585662906428),(549,424),(558,1139547610761887858),(559,396364600662482975),(562,413),(563,428),(565,563012083009781840),(568,517972787932479526),(571,14315123789751604543522),(576,3481969),(577,3514655),(578,3547451),(579,32989308665882),(581,108202661326189092844003375),(583,3318043),(587,17044175241230),(588,3318049),(590,14794739135668052885538),(593,1139547609419415666),(598,563012083009732650),(599,3547439),(601,481918149437308975),(603,463901001410535438),(605,3547447),(606,192),(611,517946946456313882),(612,13208332681418425950255),(614,93698613726890970654892070),(627,3481935),(628,3514703),(633,3514711),(641,3449191),(642,3481959),(644,75264524673625268143120529),(647,276899572657911084732245871725231149004965029429477410),(648,3416427),(653,124257096065138),(654,3449203),(657,6442835983),(658,10551893420373029634070),(664,8892253978219175354504),(665,11437413719096663924786),(674,3408064),(679,4612194984015663063088),(681,15436284006),(693,1035927975088218151),(735,1425454),(745,1753174),(747,96),(796,1572928),(861,3481903),(867,12987070831177098764368),(868,11142297321521979711530),(871,11437526296992653131814),(876,3449143),(882,3416445),(896,1035930179346415643),(900,111225787599529900205940815),(902,11142315338119445266446),(908,8634112159971199967296),(913,562985691509047338),(924,11437373169657520209951),(926,100949475365906288218857546),(936,1523770),(942,109412398870107956040917039),(948,1062978719843696715),(950,105557411618831),(969,837770698042949747),(970,11437499272096421175334),(973,11585118260682304167978),(977,30),(979,227),(995,6288294709540321106910483858055195),(997,4125806661722910743014263376384913609589063714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2497310,get4 s2497310 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2497310 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xdcc09b8383039d 0x64c14180450982 0x15ac0db81b5071a 0x82c10a865f0b9e) (w 0x10dc28186d9002a 0x13423384830a4a 0x840488497008e 0x394017802b0b7e)) (q (w 0x174c0028013073a 0x8600a8171001a 0x174c04880d1007d 0x148c24b402b801a) (w 0x1b6407985bf0056 0x4c010867d086e 0x342e98091000a 0x1a8a009c01502e2))) (q (q (w 0x1a2438082b30032 0x2c43e380fd0236 0x1b640a08417032e 0x144421384af086e) (w 0x862df80050882 0xf54017c18900e1 0x342e980910026 0xb24010801502e2)) (q (w 0x8600a8171032e 0x342e98091005d 0x65c00b801502e2 0x841e8801502e2) (w 0x43c01c40178026 0x1a8c2588501030a 0x46400c8295049e 0x57438687010226)))) (q (q (q (w 0x2c4068802b086a 0x5c42e980910416 0x12bc21b86d90282 0x342208511084e) (w 0x197a00cc005002a 0xcdc29281f5013a 0x120c36c84af0032 0x16fc2338437084e)) (q (w 0x4c1ee82c903b2 0x342e98091000a 0x5c074801502e2 0x861e881488033) (w 0xa14039839705dd 0x6341e881d7034e 0x13b413e838a805f 0x8ec14a824f0a16))) (q (q (w 0xb4c32f80b5047e 0xbc35082e708be 0x154c2b1818d023a 0x14bc27986d90056) (w 0x11942338437086a 0x342e9809107ba 0x16fc074801502e2 0x5c00c80050042)) (q (w 0xbe06880b10026 0x4dc10b81f5027d 0xe340da80450382 0x197c32d856b031a) (w 0x140c36c80150082 0x14c0268047086e 0x342e98091092e 0x16fc017801502e2))))) (q (q (q (q (w 0x5c00c839d0042 0x1d442eb8013000a 0x15411b8488800b 0x143d14013801e) (w 0x24c0518084800b 0x122c1ba838d008a 0x12ec1ce811b047a 0x5621b8503084e)) (q (w 0x5e1db831d0401 0xc4a00cc0110101 0x4418a40218022 0xfe008830e805f) (w 0x1ea020c0110511 0x4407040458022 0x4600882c2808f 0x1da2026c0ef0991))) (q (q (w 0xf642df4055876a 0x1be09285be80c3 0x4aa02cc15500b1 0x51c2df407182aa) (w 0x15e02b85be80e7 0x16fa001c0030b7d 0xc42df40778a12 0x1ee00685d28063)) (q (w 0x72040c397020d 0xd43d1401d8f4e 0xe3403f409b800a 0xd8c1ae83fe813b) (w 0x29e04982328147 0x185c31d80150c61 0x13434e40ad800a 0x10c08d84cc809b)))) (q (q (q (w 0x42a05ac07b000a 0x3fc0a7814500d6 0x6c40da8025001e 0x46c25b86c90f2a) (w 0x7dc08987ca80d7 0x17740cb81f90f2a 0x5dc1d9806b0c46 0x78409d87ca8183)) (q (w 0x18c43b682d0818b 0x1431d86350c7e 0xeca063c46709d2 0x1cf2035c17700d6) (w 0x187430c82b500aa 0x6dc053847680ab 0x65c1c6813b0146 0x1ac0e381c300aa))) (q (q (w 0x1b2401280ff0272 0xd5c1ce811b096e 0x70c062402582ee 0x65c060820d038e) (w 0x9431185dd0d12 0x10fc04d8425073a 0x2743ca402580f6 0x1a3c31383e90cc6)) (q (w 0x6b406380250bca 0x12bc2328519099e 0x13a421384850976 0x48421b851d08ce) (w 0x122c094402580f6 0x1ec21b8503000a 0x117417d815880ab 0xad401983b50736)))))) (q (q (q (q (q (w 0x19f4044865f01ea 0x119428c800500aa 0x7ac1a4807b015a 0xd24026809b035a) (w 0x140c03d802503d6 0x26c0d68121086e 0xca4153803e804b 0x5fc0488263010a)) (q (w 0x13a431a863f0b4a 0x4e4140403388ce 0x4a411e80330e46 0x65c033806100f6) (w 0x94002804300be 0x167403f403f86ae 0xe340518129018e 0x2d408d8197017a))) (q (q (w 0x1ec002804300be 0x147421384850976 0xfba01fc03f086e 0xddc0248117012e) (w 0xd24068834105ca 0xb44363806d0122 0x18fc19385a50066 0x14dc27c86370c6a)) (q (w 0x119c27984e908ca 0x28403384370a06 0x1ec094823d0036 0xb541dd82488067) (w 0x1b1c036834105ca 0x8f4075833d0516 0x35c0d2404980f6 0x111c1dd8317049a)))) (q (q (q (w 0x63c206841d088a 0x6dc08f804e809b 0x1342048191090e 0x117c04282a70576) (w 0x12434085ad0122 0xe7401981fb031e 0x119429b84f9084a 0x13cc27484270976)) (q (w 0x374061806708ce 0x4a40288043047a 0x17c03d84370a06 0x26c01f8025000a) (w 0x54094402580c2 0xfc002804300be 0x10f200ac02500f6 0x960a881a70102))) (q (q (w 0x123200ac09f0029 0x23404980b90002 0x12141f784870052 0x53400a4001884e) (w 0x24c08c81b6802b 0x101c05b80aa8053 0x1ce407e812f0436 0x109c25d8091017a)) (q (w 0x14740cb80a300f6 0x8440004033886e 0x16dc2ce81fb04a2 0xe420880330b4a) (w 0xffc2208511081e 0xd2c20182ab0146 0x1ec0cb84370a3a 0x19c02e8018807f))))) (q (q (q (q (w 0x65c06180a1007e 0x1d4406e801b0696 0x1474002837f0086 0x99a00cc015086e) (w 0xdc41558131023e 0x50c201841108e2 0x1c641f382f10072 0x18ec32286310c7a)) (q (w 0x144428181ad0b92 0x14740cb80a30882 0x3ec00c403f886e 0x114c20680468033) (w 0x19140fa85870656 0x50420b84b30166 0x18f42d28197054a 0x185c2e486370c7e))) (q (q (w 0x11e00a8019000a 0x5d2024c0ff0229 0x13631f8559053e 0x7e4046811304cd) (w 0x8c176815b03ee 0x7340a084170966 0x147405184af0592 0x12ec0cb8029086e)) (q (w 0x5dc03d8015084e 0x83c05d85b68053 0xa435284170966 0x11c0248751032e) (w 0x5400c8427095e 0x21c24c80f88033 0x1401a85a28053 0x1401a85a4808f)))) (q (q (q (w 0x26c00c81e88093 0x7f40ff8180809f 0x11ac0a58079070a 0x117a02ac3450682) (w 0x1d44074805505e2 0x18f431f86370b92 0x3403d86350c8a 0x1431d8015009e)) (q (w 0xa8a02ac0050b4a 0xb9403c81fd03fe 0xa3a02ec07b0682 0x17422f83470636) (w 0x153c38486c7026a 0x10943a88631064e 0x18f431f85c90136 0x13e403d86350c8a))) (q (q (w 0x5402784650a32 0x169402a836d000a 0x9040144055800a 0x5cc0b7833b021a) (w 0xb4163838d004e 0x109c25d807b0236 0x5f2013c46709e6 0x9740f3829d057e)) (q (w 0xba4199808701aa 0x43c27f849901f2 0x1e6c1d1805b004e 0x13cc288804d002e) (w 0x13e428c8537090a 0x119c22082a5095a 0x50403d8465084e 0x191431a83b700aa))))))) (q (q (q (q (q (q (w 0x172431b863f0c7a 0x13c3a88019000a 0x5e04d8425002a 0x8440bd81930001) (w 0xedc03c83430296 0x63c07880eb019e 0x1ec232853703f6 0x9e1648067067a)) (q (w 0x3240e181930a65 0x19e434083c70d0e 0x109c25d80270baa 0x26c212807b0592) (w 0x5400c8751009e 0xc200bc005002e 0x4440c580e700ea 0x5c21384bb0d9e))) (q (q (w 0x1401a85bb002a 0x660238049032e 0xe041f980450389 0x1c173807503e6) (w 0x16b408285bb01ce 0x540d6807b0316 0x6400b8005006a 0xe8c0b483368033)) (q (w 0x113c22983b503ea 0x1c173841f081a 0x6b408285ad00f6 0x14442d181410b76) (w 0x5c00c85b50a8a 0x1e00a8005006a 0xd2c05480630a1d 0x14442818427090a)))) (q (q (q (w 0x14740cb80a30882 0x1a00cc1c7086e 0x782013c01701c6 0x127409e824702a6) (w 0x6a420c81370a4e 0x18f407b863b0e32 0x140c21384850b92 0xa621b851d0146)) (q (w 0x109c25d87390f45 0xc63a8819700f6 0x78407f80190085 0x65c0188029041a) (w 0x1421384850ea2 0x109421f801707ba 0x32c00a82c9000e 0x1c00a81ad06aa))) (q (q (w 0x123c05c4007804e 0x423884c70432 0x50c11e81fb0066 0x103c20882ab00a2) (w 0xffc2018129007e 0xd2c06180a10072 0x19c02180dd0036 0xb2403d800d000a)) (q (w 0x144421b851d0a06 0x65c00a80070882 0x1431c40018ea2 0xee41a182d48033) (w 0x1054209818305be 0xd640948135083e 0x16bc02d81c905ce 0x16b406c81050b3a))))) (q (q (q (q (w 0x6b407380670086 0x119429784cf07ba 0x1c00b82c900f6 0x1401a8019002a) (w 0x8c11940278ea2 0x6540b681b5001e 0x1e6c08d802d066e 0x16bc0fd83af0e46)) (q (w 0x19c02181050b3a 0x109c24284bb035a 0xd43a880270282 0x541648007000a) (w 0xadc03e400f8032 0x15c1e68041006e 0x2940e2808b00ee 0x1d400d80dd0316))) (q (q (w 0x5c002835501ce 0x3c00a80070002 0x6d402580128003 0x6540b6802b0046) (w 0xb419b82110202 0xebc391879b0236 0x10c02d81fb031e 0x119429b80e700ce)) (q (w 0x50421384850976 0xb2400c87510002 0x23c00a8007000a 0xd5c0394001802e) (w 0x40b880030016 0x1e4a001c0050036 0xdfc23880078222 0x8f400d81d50006)))) (q (q (q (w 0x1ec00280430252 0xe00081710136 0x2404c81230379 0x40b8801b03aa) (w 0x6740dd4009800a 0x7540018009012a 0x40b880050036 0x1c40b840038136)) (q (w 0x1400d81d50002 0xc04d800102e2 0x18d419381a28013 0x2e00281290b4a) (w 0x3e14d873d0b59 0x7ec24380b1005d 0xb8415384a300ce 0x20c0c8838f010a))) (q (q (w 0x6c0ea81bd0372 0x4e131807b047a 0xdfc1d883b50569 0x4e40a083490a46) (w 0x17c0b0837702be 0x1ec0028129047a 0x444009401582ee 0x2c0078263002a)) (q (w 0x139c28280030012 0x8f422584810d76 0x14094805f0086 0x26c000817100f6) (w 0x2e00280e68007 0x34034806f0039 0x5c400282070006 0x534001400d8002)))))) (q (q (q (q (w 0x582007c005040e 0x3c1bf8141000e 0x5c400d81d500be 0x112c35d800d0002) (w 0x1e04d8005040e 0xf040d38037020d 0x6f40dc80950212 0x374003812703aa)) (q (w 0x5c400d82070006 0x4e002809b0002 0xc5c21d840d065d 0x44010839505f6) (w 0x98c28d807d017e 0x1b943ae83a30692 0x4440b084a90a22 0xdfc0a083b70026))) (q (q (w 0x75402f8127001e 0x1c0f48067001a 0x6c103800301ba 0x1404d800102e2) (w 0xc07180088007 0x7c02c40078136 0x5ac29880650022 0xa6c131809f039a)) (q (w 0x12bc27380af00a6 0x1ec02184270896 0xec115805f0252 0x6c0ea80250542) (w 0x40b8800501ba 0x26c0058003000e 0xc04d80e30f46 0x12f401e81ab03e2)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2497310 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1510,(R (R Z2935 u59 59) u61 61),(R Z4038 u103 103)⟩,⟨Z498,(R u98 Z1937 98),Z3335,(R Z4137 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2303 109),Z3774,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1203,Z2647,Z3942,Z1203⟩⟩,⟨⟨Z185,(R u34 (R u1 Z1666 1) 34),(R Z3016 u90 90),Z4058⟩,⟨Z565,Z2053,Z3495,Z4156⟩,⟨Z940,(R Z2354 u45 45),Z3832,Z940⟩,⟨(R Z1285 u90 90),(R (R Z2722 u55 55) u61 61),(R Z3964 u79 79),(R Z1285 u90 90)⟩⟩,⟨⟨Z308,Z1766,Z3194,Z4076⟩,⟨(R u109 Z654 109),(R u34 Z2134 34),Z3586,(R u109 Z654 109)⟩,⟨Z1038,(R u16 Z2448 16),Z3882,Z1038⟩,⟨Z1394,Z2779,Z3983,Z1394⟩⟩,⟨⟨(R Z400 u80 80),Z1850,(R u63 Z3267 63),(R Z4109 u103 103)⟩,⟨(R u16 Z782 16),Z2223,Z3661,(R u16 Z782 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),Z3911,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2881 u55 55),Z4007,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1542,(R (R Z2961 u123 123) u125 125),Z4043⟩,⟨Z524,(R u98 Z1948 98),Z3384,Z4141⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2315 109),Z3792,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1217,Z2665,(R Z3949 u103 103),Z1217⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R Z1729 u2 2) 34),Z3086,Z4062⟩,⟨(R Z613 u80 80),Z2067,Z3538,Z4160⟩,⟨(R Z964 u84 84),(R u109 Z2364 109),Z3848,(R Z964 u84 84)⟩,⟨(R u18 Z1303 18),Z2730,(R (R Z3969 u79 79) u103 103),(R u18 Z1303 18)⟩⟩,⟨⟨Z315,(R (R Z1795 u97 97) u103 103),(R Z3201 u61 61),Z4081⟩,⟨(R Z720 u80 80),(R u98 Z2157 98),Z3596,(R Z720 u80 80)⟩,⟨(R Z1070 u86 86),Z2488,Z3886,(R Z1070 u86 86)⟩,⟨Z1401,Z2793,Z3987,Z1401⟩⟩,⟨⟨(R Z405 u80 80),(R Z1874 u45 45),(R u63 Z3272 63),(R Z4113 u103 103)⟩,⟨(R u16 Z786 16),Z2230,Z3686,(R u16 Z786 16)⟩,⟨(R Z1180 u95 95),(R u98 (R u82 Z2586 82) 98),(R Z3919 u79 79),(R Z1180 u95 95)⟩,⟨Z1478,Z2897,Z4012,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u16 Z1623 16),Z2972,Z4047⟩,⟨Z531,(R Z1983 u55 55),Z3462,Z4146⟩,⟨Z917,(R (R u109 Z2325 109) u125 125),Z3803,Z917⟩,⟨Z1235,Z2678,Z3954,Z1235⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1739 98),(R Z3094 u59 59),(R Z4067 u103 103)⟩,⟨Z618,(R u109 Z2096 109),Z3545,Z4164⟩,⟨(R u18 Z974 18),Z2382,Z3861,(R u18 Z974 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2751 u125 125),(R Z3974 u79 79),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z319,(R u34 Z1811 34),(R (R Z3225 u125 125) u128 128),Z4093⟩,⟨(R u16 Z726 16),(R Z2191 u59 59),Z3619,(R u16 Z726 16)⟩,⟨(R u18 Z1087 18),Z2513,Z3899,(R u18 Z1087 18)⟩,⟨Z1426,(R u127 Z2834 127),(R Z3994 u103 103),Z1426⟩⟩,⟨⟨(R u1 Z426 1),(R u109 Z1898 109),Z3318,Z4120⟩,⟨(R u16 Z793 16),Z2242,Z3721,(R u16 Z793 16)⟩,⟨Z1187,(R (R Z2615 u55 55) u59 59),Z3926,Z1187⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2909 u128 128),Z4019,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2991,(R Z4053 u103 103)⟩,⟨Z546,Z2019,Z3473,Z4152⟩,⟨Z934,Z2341,Z3826,Z934⟩,⟨Z1251,(R Z2697 u84 84),Z3958,Z1251⟩⟩,⟨⟨Z275,Z1746,(R (R Z3120 u123 123) u128 128),Z4072⟩,⟨(R Z640 u45 45),(R Z2114 u97 97),Z3577,(R Z640 u45 45)⟩,⟨Z1023,(R u63 Z2399 63),Z3874,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),Z2762,(R Z3978 u79 79),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1836 98),(R u127 Z3260 127),(R (R Z4105 u103 103) u112 112)⟩,⟨(R u16 Z778 16),(R Z2217 u123 123),Z3637,(R u16 Z778 16)⟩,⟨Z1141,(R Z2539 u97 97),Z3903,Z1141⟩,⟨Z1447,(R u127 Z2847 127),Z4002,Z1447⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1910 34),Z3325,(R Z4133 u112 112)⟩,⟨(R u16 Z798 16),Z2265,Z3758,(R u16 Z798 16)⟩,⟨Z1192,(R Z2641 u123 123),Z3933,Z1192⟩,⟨Z1502,Z2921,Z4032,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1526,(R (R Z2938 u59 59) u61 61),Z4039⟩,⟨Z512,(R u98 Z1942 98),Z3337,(R Z4138 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2307 109),Z3787,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1205,Z2652,Z3944,Z1205⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1668 1) 34),(R Z3017 u90 90),Z4059⟩,⟨Z594,Z2056,Z3496,Z4157⟩,⟨Z960,(R u109 Z2361 109),Z3835,Z960⟩,⟨(R Z1286 u90 90),(R (R Z2724 u55 55) u61 61),(R Z3965 u79 79),(R Z1286 u90 90)⟩⟩,⟨⟨Z309,Z1769,(R Z3198 u61 61),Z4077⟩,⟨Z671,(R u98 Z2145 98),Z3591,Z671⟩,⟨Z1043,(R u16 Z2450 16),Z3883,Z1043⟩,⟨Z1395,Z2781,Z3984,Z1395⟩⟩,⟨⟨(R Z401 u80 80),Z1852,(R u63 Z3268 63),(R Z4110 u103 103)⟩,⟨(R u16 Z783 16),Z2224,Z3665,(R u16 Z783 16)⟩,⟨(R Z1176 u95 95),(R u34 (R u18 Z2561 18) 34),Z3912,(R Z1176 u95 95)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2883 u55 55),Z4008,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,(R (R Z2964 u123 123) u125 125),Z4044⟩,⟨Z525,Z1971,Z3445,Z4142⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z2317 109),Z3793,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1218,Z2670,Z3950,Z1218⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1735 98),Z3091,Z4063⟩,⟨(R Z614 u80 80),Z2080,Z3539,Z4161⟩,⟨(R Z966 u84 84),(R u109 Z2365 109),Z3849,(R Z966 u84 84)⟩,⟨(R u18 Z1306 18),(R Z2747 u125 125),(R Z3970 u79 79),(R u18 Z1306 18)⟩⟩,⟨⟨Z316,Z1799,Z3221,(R Z4085 u112 112)⟩,⟨(R Z721 u80 80),(R u98 Z2160 98),Z3603,(R Z721 u80 80)⟩,⟨(R Z1072 u86 86),Z2499,Z3895,(R Z1072 u86 86)⟩,⟨Z1403,(R Z2802 u86 86),Z3988,Z1403⟩⟩,⟨⟨(R u1 Z420 1),(R Z1877 u45 45),(R u63 Z3273 63),(R Z4115 u112 112)⟩,⟨(R u16 Z787 16),Z2233,Z3703,(R u16 Z787 16)⟩,⟨Z1182,(R u98 (R u82 Z2587 82) 98),Z3921,Z1182⟩,⟨Z1479,Z2898,Z4014,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1628 u31 31),Z2977,Z4048⟩,⟨Z532,(R Z1984 u55 55),Z3463,Z4148⟩,⟨Z922,(R (R u109 Z2326 109) u125 125),Z3806,Z922⟩,⟨Z1236,Z2679,Z3955,Z1236⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1740 98),(R Z3096 u59 59),Z4068⟩,⟨Z621,(R u109 Z2097 109),Z3546,Z4165⟩,⟨(R u18 Z981 18),(R u63 Z2388 63),Z3866,(R u18 Z981 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2752 u125 125),(R Z3975 u79 79),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z320,(R u98 Z1826 98),(R (R Z3226 u125 125) u128 128),Z4095⟩,⟨(R u16 Z729 16),(R Z2193 u59 59),Z3620,(R u16 Z729 16)⟩,⟨(R u18 Z1094 18),Z2525,Z3900,(R u18 Z1094 18)⟩,⟨Z1427,(R u127 Z2837 127),Z3996,Z1427⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1901 u97 97) u103 103),Z3319,Z4121⟩,⟨(R u16 Z795 16),Z2253,Z3722,(R u16 Z795 16)⟩,⟨Z1189,(R (R Z2616 u55 55) u59 59),(R Z3928 u103 103),Z1189⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2910 u128 128),Z4020,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2992,Z4054⟩,⟨Z547,Z2020,Z3488,Z4153⟩,⟨Z935,Z2343,Z3827,Z935⟩,⟨Z1254,(R Z2699 u84 84),Z3960,Z1254⟩⟩,⟨⟨Z288,Z1751,(R Z3121 u123 123),Z4073⟩,⟨(R Z643 u45 45),(R u34 Z2119 34),Z3579,(R Z643 u45 45)⟩,⟨Z1025,(R u63 Z2401 63),Z3875,Z1025⟩,⟨(R (R Z1390 u95 95) u123 123),Z2767,(R Z3979 u79 79),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1837 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4106 u103 103)⟩,⟨(R u16 Z779 16),(R Z2219 u123 123),Z3639,(R u16 Z779 16)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2541,Z3904,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1452,(R u127 Z2850 127),Z4003,Z1452⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1911 34),Z3327,(R Z4134 u112 112)⟩,⟨Z830,Z2269,Z3763,Z830⟩,⟨Z1197,(R Z2642 u123 123),Z3934,Z1197⟩,⟨Z1504,Z2932,Z4034,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1529,(R (R Z2959 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨Z518,(R u98 Z1943 98),Z3339,(R Z4139 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2309 109),Z3789,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1208,Z2654,Z3945,Z1208⟩⟩,⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1669 1) 34),Z3071,Z4060⟩,⟨Z605,(R (R Z2059 u103 103) u112 112),Z3500,Z4158⟩,⟨Z961,(R u109 Z2362 109),Z3837,Z961⟩,⟨(R u18 Z1290 18),(R (R Z2726 u55 55) u61 61),(R Z3966 u79 79),(R u18 Z1290 18)⟩⟩,⟨⟨Z310,Z1780,(R Z3199 u61 61),Z4078⟩,⟨Z702,(R u98 Z2151 98),Z3593,Z702⟩,⟨Z1048,(R u16 Z2453 16),Z3884,Z1048⟩,⟨Z1398,Z2782,Z3985,Z1398⟩⟩,⟨⟨(R Z403 u80 80),Z1855,(R u63 Z3269 63),(R Z4111 u103 103)⟩,⟨(R u16 Z784 16),Z2228,Z3683,(R u16 Z784 16)⟩,⟨(R Z1177 u95 95),(R u98 (R u82 Z2577 82) 98),Z3914,(R Z1177 u95 95)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z2884 u55 55),Z4009,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u16 Z1618 16),Z2965,Z4045⟩,⟨Z528,(R Z1979 u55 55),Z3446,Z4144⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2320 109),Z3799,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1228,Z2671,(R Z3952 u112 112),Z1228⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1736 98),(R Z3092 u59 59),Z4064⟩,⟨(R Z616 u80 80),(R Z2089 u45 45),Z3540,Z4162⟩,⟨(R u18 Z971 18),Z2374,Z3854,(R u18 Z971 18)⟩,⟨Z1341,(R Z2748 u125 125),(R (R Z3972 u79 79) u112 112),Z1341⟩⟩,⟨⟨Z317,(R u34 Z1800 34),Z3223,Z4088⟩,⟨(R Z723 u80 80),(R u98 Z2161 98),Z3613,(R Z723 u80 80)⟩,⟨(R Z1074 u86 86),Z2511,Z3896,(R Z1074 u86 86)⟩,⟨Z1404,(R Z2804 u86 86),Z3991,Z1404⟩⟩,⟨⟨(R u1 Z421 1),(R u109 Z1886 109),(R u63 Z3274 63),Z4117⟩,⟨(R u16 Z790 16),Z2235,Z3706,(R u16 Z790 16)⟩,⟨Z1184,Z2594,Z3924,Z1184⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2906 u128 128),Z4015,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1643,Z2978,Z4049⟩,⟨Z541,Z2011,Z3465,Z4149⟩,⟨Z924,(R (R u109 Z2328 109) u125 125),Z3817,Z924⟩,⟨Z1247,Z2681,Z3956,Z1247⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1742 98),(R (R Z3118 u123 123) u128 128),(R Z4070 u112 112)⟩,⟨Z630,(R u109 Z2102 109),Z3574,Z4166⟩,⟨(R u18 Z983 18),(R u63 Z2390 63),Z3868,(R u18 Z983 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2753,(R Z3976 u79 79),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z322,(R u98 Z1827 98),(R (R Z3227 u125 125) u128 128),Z4099⟩,⟨Z735,(R Z2195 u59 59),Z3632,Z735⟩,⟨Z1129,(R Z2537 u97 97),Z3901,Z1129⟩,⟨Z1430,(R u127 Z2841 127),(R Z3999 u112 112),Z1430⟩⟩,⟨⟨(R u65 Z446 65),Z1905,Z3321,Z4122⟩,⟨(R u16 Z796 16),Z2258,Z3745,(R u16 Z796 16)⟩,⟨Z1190,(R (R Z2619 u55 55) u59 59),Z3929,Z1190⟩,⟨Z1500,(R Z2911 u128 128),Z4027,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2994,(R Z4056 u112 112)⟩,⟨Z548,Z2025,Z3489,Z4154⟩,⟨Z936,Z2345,Z3829,Z936⟩,⟨Z1277,Z2700,(R Z3961 u79 79),Z1277⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1763,(R (R Z3122 u123 123) u128 128),Z4074⟩,⟨(R u109 Z651 109),(R u34 Z2122 34),Z3582,(R u109 Z651 109)⟩,⟨Z1032,(R u63 Z2402 63),Z3880,Z1032⟩,⟨(R (R Z1392 u95 95) u123 123),Z2768,(R Z3980 u79 79),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u16 Z362 16),(R u98 Z1839 98),(R u63 Z3265 63),(R Z4107 u103 103)⟩,⟨(R u16 Z780 16),(R Z2221 u123 123),Z3641,(R u16 Z780 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2551 18) 34),(R Z3906 u103 103),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1455,Z2859,Z4005,Z1455⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1916 34),Z3328,(R Z4135 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2270 u112 112),Z3765,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1200,(R Z2645 u123 123),Z3938,Z1200⟩,⟨Z1507,(R (R Z2933 u59 59) u61 61),Z4035,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1530,(R (R Z2960 u123 123) u125 125),Z4042⟩,⟨Z522,(R u98 Z1944 98),Z3341,(R Z4140 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2313 109),Z3791,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1216,Z2664,Z3946,Z1216⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1719 34),Z3085,Z4061⟩,⟨Z607,Z2064,Z3524,Z4159⟩,⟨Z963,(R u109 Z2363 109),Z3847,Z963⟩,⟨(R u18 Z1299 18),Z2729,(R Z3967 u79 79),(R u18 Z1299 18)⟩⟩,⟨⟨Z314,(R (R Z1794 u97 97) u103 103),(R Z3200 u61 61),(R Z4079 u103 103)⟩,⟨Z715,(R u98 Z2154 98),Z3594,Z715⟩,⟨Z1065,Z2456,Z3885,Z1065⟩,⟨Z1399,Z2787,Z3986,Z1399⟩⟩,⟨⟨(R Z404 u80 80),Z1868,(R u63 Z3270 63),(R Z4112 u103 103)⟩,⟨(R u16 Z785 16),Z2229,Z3684,(R u16 Z785 16)⟩,⟨(R Z1179 u95 95),(R u98 (R u82 Z2583 82) 98),Z3918,(R Z1179 u95 95)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2886,Z4010,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u16 Z1620 16),Z2966,Z4046⟩,⟨Z529,(R Z1982 u55 55),Z3447,Z4145⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R (R u109 Z2323 109) u125 125),Z3800,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2673,Z3953,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1737 98),(R Z3093 u59 59),Z4065⟩,⟨(R Z617 u80 80),(R u109 Z2091 109),Z3543,Z4163⟩,⟨(R u18 Z972 18),Z2375,Z3858,(R u18 Z972 18)⟩,⟨Z1343,(R Z2750 u125 125),(R Z3973 u79 79),Z1343⟩⟩,⟨⟨Z318,(R u34 Z1802 34),(R (R Z3224 u125 125) u128 128),Z4091⟩,⟨(R u16 Z725 16),Z2172,Z3614,(R u16 Z725 16)⟩,⟨(R u18 Z1081 18),Z2512,(R Z3897 u79 79),(R u18 Z1081 18)⟩,⟨Z1420,(R Z2805 u86 86),(R Z3993 u103 103),Z1420⟩⟩,⟨⟨(R u1 Z424 1),(R u109 Z1887 109),Z3317,Z4118⟩,⟨(R u16 Z792 16),Z2240,Z3719,(R u16 Z792 16)⟩,⟨Z1186,Z2598,Z3925,Z1186⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2907 u128 128),Z4016,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1653 u80 80) u95 95),Z2989,Z4050⟩,⟨Z542,Z2016,Z3467,Z4150⟩,⟨Z926,Z2329,Z3823,Z926⟩,⟨Z1248,Z2690,Z3957,Z1248⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3119 u123 123) u128 128),Z4071⟩,⟨Z632,(R u109 Z2109 109),Z3575,Z4167⟩,⟨(R u18 Z985 18),(R u63 Z2392 63),Z3873,(R u18 Z985 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2755,(R Z3977 u79 79),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z332,(R u98 Z1828 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4103 u103 103)⟩,⟨(R Z750 u31 31),(R Z2196 u59 59),Z3635,(R Z750 u31 31)⟩,⟨Z1130,(R Z2538 u97 97),Z3902,Z1130⟩,⟨Z1439,(R u127 Z2843 127),(R Z4000 u112 112),Z1439⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1906 34),Z3323,Z4123⟩,⟨(R u16 Z797 16),Z2259,Z3756,(R u16 Z797 16)⟩,⟨Z1191,(R (R Z2620 u55 55) u59 59),(R Z3931 u112 112),Z1191⟩,⟨Z1501,Z2912,Z4030,Z1501⟩⟩⟩,⟨⟨⟨Z172,(R u34 (R u1 Z1663 1) 34),(R Z3015 u90 90),Z4057⟩,⟨(R Z564 u79 79),Z2031,Z3493,Z4155⟩,⟨Z937,(R Z2351 u45 45),Z3830,Z937⟩,⟨(R Z1282 u90 90),(R (R Z2721 u55 55) u61 61),(R Z3962 u79 79),(R Z1282 u90 90)⟩⟩,⟨⟨Z300,Z1764,Z3177,Z4075⟩,⟨(R u109 Z653 109),(R u34 Z2125 34),Z3585,(R u109 Z653 109)⟩,⟨Z1037,(R u127 (R u109 Z2420 109) 127),Z3881,Z1037⟩,⟨(R (R Z1393 u95 95) u123 123),Z2773,Z3982,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z380,(R u98 Z1841 98),(R u63 Z3266 63),(R Z4108 u103 103)⟩,⟨(R u16 Z781 16),(R Z2222 u123 123),Z3644,(R u16 Z781 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),(R Z3909 u112 112),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1464,(R Z2880 u55 55),Z4006,Z1464⟩⟩,⟨⟨Z486,(R u98 Z1936 98),Z3333,(R Z4136 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2271 u112 112),Z3773,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1202,(R Z2646 u123 123),(R Z3940 u79 79),Z1202⟩,⟨Z1509,(R (R Z2934 u59 59) u61 61),Z4036,Z1509⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
