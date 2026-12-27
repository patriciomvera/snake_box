import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (lf 2113546) (lf 5436448781) (lf 3187075) (lf 2113546)) (node (lf 1269907) (lf 6241820755) (lf 3514795) (lf 1269907)) (node (lf 102816082665643) (lf 123709890928797) (lf 138550948364346) (lf 102816082665643)) (node (lf 1532059) (lf 1080995317645164718) (lf 1532059) (lf 1532059))) (node (node (lf 13490266249) (lf 131405666967755) (lf 3408159) (lf 13490266249)) (node (lf 50031738724379) (lf 1777753) (lf 3449251) (lf 50031738724379)) (node (lf 1433647) (lf 123710025212065) (lf 136353267253326) (lf 1433647)) (node (lf 1441222253865271344) (lf 203417436708946) (lf 1441222253865271344) (lf 1441222253865271344))) (node (node (lf 13624500363) (lf 62128917192777) (lf 3391803) (lf 13624500363)) (node (lf 221199) (lf 1558296054712647754) (lf 113259361976336) (lf 221199)) (node (lf 106114751783085) (lf 1071984270166999238) (lf 133056342933606) (lf 106114751783085)) (node (lf 113812943986823) (lf 66528306077753) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 113809185431691) (lf 123709085524113) (lf 3539279) (lf 113809185431691)) (node (lf 1433769) (lf 68725987057749) (lf 131951865233436) (lf 1433769)) (node (lf 8855301943827497320592) (lf 1117024664621220008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8560262142083443769480) (lf 16980484317) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 9799024774) (lf 13758980237) (lf 3350935) (lf 9799024774)) (node (lf 10537312403) (lf 7852433429) (lf 3285391) (lf 10537312403)) (node (lf 3288703019) (lf 9298154428528259072156) (lf 126456722931776) (lf 3288703019)) (node (lf 12550774941) (lf 13577380161132188991568) (lf 12550774941) (lf 12550774941))) (node (node (lf 1812062219) (lf 8781587041621250719886) (lf 3522847) (lf 1812062219)) (node (lf 120407060603027) (lf 8120967257) (lf 3416479) (lf 120407060603027)) (node (lf 1071953480082866318) (lf 123709622460577) (lf 1785946) (lf 1071953480082866318)) (node (lf 12953452704) (lf 2007157) (lf 12953452704) (lf 12953452704))) (node (node (lf 95118293082253) (lf 132505178595533) (lf 3375425) (lf 95118293082253)) (node (lf 15100813469) (lf 122610379350227) (lf 1179664) (lf 15100813469)) (node (lf 97318524493969) (lf 66528037642313) (lf 1982578) (lf 97318524493969)) (node (lf 5436416071) (lf 13872528070709319761976) (lf 5436416071) (lf 5436416071))) (node (node (lf 927837190414786698) (lf 8855378520966094717072) (lf 3490135) (lf 927837190414786698)) (node (lf 1433735) (lf 68725987057693) (lf 105564793733166) (lf 1433735)) (node (lf 1990803) (lf 1639371844329504812) (lf 1990803) (lf 1990803)) (node (lf 1486230763086635018) (lf 1949918) (lf 1486230763086635018) (lf 1486230763086635018)))) (node (node (node (lf 13355835527) (lf 14832738445) (lf 3383707) (lf 13355835527)) (node (lf 14496825492) (lf 14832836821) (lf 3391859) (lf 14496825492)) (node (lf 1417387) (lf 14967070927) (lf 136352327729216) (lf 1417387)) (node (lf 16980123821) (lf 132507057856721) (lf 16980123821) (lf 16980123821))) (node (node (lf 5033385995) (lf 1712209) (lf 3326245) (lf 5033385995)) (node (lf 837755303000948874) (lf 136904298930389) (lf 3441023) (lf 837755303000948874)) (node (lf 35737416622097) (lf 1013431976714698912) (lf 126458870415456) (lf 35737416622097)) (node (lf 1745101) (lf 13724936101522781667380) (lf 1745101) (lf 1745101))) (node (node (lf 1140973579) (lf 114912858284177) (lf 3178821) (lf 1140973579)) (node (lf 12953329809) (lf 990912328639266970) (lf 138548129792016) (lf 12953329809)) (node (lf 132503030833297) (lf 132506789404841) (lf 136355548954736) (lf 132503030833297)) (node (lf 14564270279) (lf 16712007896) (lf 14564270279) (lf 14564270279))) (node (node (lf 114908697059465) (lf 7718264915) (lf 3490139) (lf 114908697059465)) (node (lf 3825606697) (lf 139103322218715) (lf 105565599039546) (lf 3825606697)) (node (lf 66524816023605) (lf 132507057627309) (lf 66524816023605) (lf 66524816023605)) (node (lf 120410282221707) (lf 8658067521) (lf 120410282221707) (lf 120410282221707)))) (node (node (node (lf 11342520455) (lf 1504246261309063238) (lf 3375389) (lf 11342520455)) (node (lf 1269787) (lf 16443416725) (lf 3309941) (lf 1269787)) (node (lf 15906250925) (lf 1585337444088905808) (lf 126457662455886) (lf 15906250925)) (node (lf 138551351525548) (lf 1085498367919390896) (lf 138551351525548) (lf 138551351525548))) (node (node (lf 11476787339) (lf 53331750412305) (lf 3457327) (lf 11476787339)) (node (lf 1279072873654468620) (lf 15101272265) (lf 85771570872336) (lf 1279072873654468620)) (node (lf 62126769446957) (lf 16242229475) (lf 136354475212896) (lf 62126769446957)) (node (lf 56630151028807) (lf 139104933028053) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 3154239499) (lf 132506252353741) (lf 3342667) (lf 3154239499)) (node (lf 1008911880453062800) (lf 53332555817037) (lf 119857237147676) (lf 1008911880453062800)) (node (lf 132504104607889) (lf 136905372803241) (lf 138555109113976) (lf 132504104607889)) (node (lf 15638077641) (lf 1711438235534524508) (lf 15638077641) (lf 15638077641))) (node (node (lf 7674638256168252850316) (lf 119860996235410) (lf 3375457) (lf 7674638256168252850316)) (node (lf 11879653513) (lf 139103053766861) (lf 126456320278586) (lf 11879653513)) (node (lf 21072666650) (lf 16175194319) (lf 21072666650) (lf 21072666650)) (node (lf 119860593516682) (lf 8657969249) (lf 119860593516682) (lf 119860593516682))))) (node (node (node (node (lf 1138823) (lf 7315628109) (lf 3260675) (lf 1138823)) (node (lf 14161240211) (lf 6241853525) (lf 3539297) (lf 14161240211)) (node (lf 96218878664843) (lf 139103322218701) (lf 113262583201856) (lf 96218878664843)) (node (lf 12953542829) (lf 1974385) (lf 12953542829) (lf 12953542829))) (node (node (lf 900812294115631238) (lf 122609573945487) (lf 3440927) (lf 900812294115631238)) (node (lf 3959644171) (lf 6510288981) (lf 3187075) (lf 3959644171)) (node (lf 26941189349391) (lf 123710025179345) (lf 138552290541646) (lf 26941189349391)) (node (lf 175930450911288) (lf 16443662563) (lf 175930450911288) (lf 175930450911288))) (node (node (lf 7453250302387237781643) (lf 53331750363153) (lf 3506491) (lf 7453250302387237781643)) (node (lf 19193348110) (lf 1558296054712647706) (lf 119856431841296) (lf 19193348110)) (node (lf 97318524526737) (lf 1908841) (lf 136354877866086) (lf 97318524526737)) (node (lf 113263121064070) (lf 66528305946681) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 113809185431687) (lf 132505178546321) (lf 3162451) (lf 113809185431687)) (node (lf 15503581353) (lf 53332555767837) (lf 133051376877596) (lf 15503581353)) (node (lf 8855301943827497287824) (lf 1941613) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1663051) (lf 139104597410012) (lf 1663051) (lf 1663051)))) (node (node (node (lf 9597689991) (lf 14832771277) (lf 3482023) (lf 9597689991)) (node (lf 14295474325) (lf 14564368595) (lf 3375473) (lf 14295474325)) (node (lf 3288702989) (lf 9298167940976408625308) (lf 1572928) (lf 3288702989)) (node (lf 16980074669) (lf 13577380161132188991536) (lf 16980074669) (lf 16980074669))) (node (node (lf 2885804043) (lf 8781650092566125297806) (lf 3178789) (lf 2885804043)) (node (lf 120407060603019) (lf 8120901705) (lf 3359103) (lf 120407060603019)) (node (lf 1450033) (lf 1013431976714764496) (lf 131956025983066) (lf 1450033)) (node (lf 178126521466952) (lf 68727597867123) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 112710479126669) (lf 114912858316945) (lf 3473729) (lf 112710479126669)) (node (lf 106113677893777) (lf 999920078253867210) (lf 131951059927056) (lf 106113677893777)) (node (lf 106114751783057) (lf 66528037642281) (lf 2031736) (lf 106114751783057)) (node (lf 5973352521) (lf 136905641238745) (lf 5973352521) (lf 5973352521))) (node (node (lf 927837190414786694) (lf 1728595) (lf 3359067) (lf 927837190414786694)) (node (lf 1892527) (lf 105181121517887267174711324) (lf 123156980039726) (lf 1892527)) (node (lf 16241868946) (lf 1639378441399271468) (lf 16241868946) (lf 16241868946)) (node (lf 1486237360156401674) (lf 8658067577) (lf 1486237360156401674) (lf 1486237360156401674)))) (node (node (node (lf 1630343) (lf 15906480269) (lf 3244301) (lf 1630343)) (node (lf 14496727176) (lf 16443449557) (lf 3424627) (lf 14496727176)) (node (lf 15906218155) (lf 123160269373646) (lf 138551351017536) (lf 15906218155)) (node (lf 16980123805) (lf 132506789224625) (lf 16980123805) (lf 16980123805))) (node (node (lf 10403029131) (lf 53331750412365) (lf 3162411) (lf 10403029131)) (node (lf 981886983751221386) (lf 15101272277) (lf 3473791) (lf 981886983751221386)) (node (lf 62126769446959) (lf 1013431976446263456) (lf 1835104) (lf 62126769446959)) (node (lf 14228750536) (lf 139104933028083) (lf 14228750536) (lf 14228750536))) (node (node (lf 3154255887) (lf 132506252353743) (lf 3227973) (lf 3154255887)) (node (lf 15100813457) (lf 999919527894007962) (lf 102265050841116) (lf 15100813457)) (node (lf 106114751733905) (lf 136904835915977) (lf 138554572243056) (lf 106114751733905)) (node (lf 15638012103) (lf 136905574121688) (lf 15638012103) (lf 15638012103))) (node (node (lf 6493974569610265067656) (lf 1522279352254496851) (lf 3539291) (lf 6493974569610265067656)) (node (lf 1450153) (lf 123709890977949) (lf 113262180548666) (lf 1450153)) (node (lf 66524816023593) (lf 131957301805228) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410416439435) (lf 8658034801) (lf 120410416439435) (lf 120410416439435)))) (node (node (node (lf 13490004103) (lf 1504246261309063182) (lf 3391773) (lf 13490004103)) (node (lf 1946378251) (lf 729171) (lf 3252619) (lf 1946378251)) (node (lf 1417357) (lf 1585337444088873040) (lf 1687630) (lf 1417357)) (node (lf 138550948757660) (lf 1085498367650955440) (lf 138550948757660) (lf 138550948757660))) (node (node (lf 13624270987) (lf 62127843434513) (lf 3506479) (lf 13624270987)) (node (lf 88521223397525) (lf 16711950553) (lf 95667175669776) (lf 88521223397525)) (node (lf 35737416572945) (lf 1982691) (lf 138553498501216) (lf 35737416572945)) (node (lf 6912811079) (lf 136355885498580) (lf 6912811079) (lf 6912811079))) (node (node (lf 5301723147) (lf 123709085556881) (lf 3359055) (lf 5301723147)) (node (lf 160532187676712) (lf 68725987057755) (lf 123155772080156) (lf 160532187676712)) (node (lf 7084346957107568115856) (lf 136904835670185) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14027399305) (lf 1711438235534458972) (lf 14027399305) (lf 14027399305))) (node (node (lf 7674638256168252850312) (lf 133055135768722) (lf 3408225) (lf 7674638256168252850312)) (node (lf 15637815465) (lf 121510733389981) (lf 1523770) (lf 15637815465)) (node (lf 172627285327898) (lf 16175194287) (lf 172627285327898) (lf 172627285327898)) (node (lf 5436448843) (lf 8657969217) (lf 5436448843) (lf 5436448843))))) (node (node (node (node (lf 1204359) (lf 14027432139) (lf 3293443) (lf 1204359)) (node (lf 1728659) (lf 5973385237) (lf 3424615) (lf 1728659)) (node (lf 102816082649227) (lf 123709890863261) (lf 119859653066816) (lf 102816082649227)) (node (lf 12953542813) (lf 62129722695729) (lf 12953542813) (lf 12953542813))) (node (node (lf 1138699) (lf 8781650092566125297862) (lf 3473695) (lf 1138699)) (node (lf 6107127819) (lf 8120901717) (lf 3375485) (lf 6107127819)) (node (lf 166029477404686) (lf 123710025179297) (lf 123159932829786) (lf 166029477404686)) (node (lf 175930450911280) (lf 16443662547) (lf 175930450911280) (lf 175930450911280))) (node (node (lf 9887797121270329483274) (lf 62128917192721) (lf 3522875) (lf 9887797121270329483274)) (node (lf 10805813393) (lf 1558296054712582170) (lf 123154966773776) (lf 10805813393)) (node (lf 132503030849709) (lf 66528037642343) (lf 138553901154406) (lf 132503030849709)) (node (lf 126457260597382) (lf 13872528070710125199448) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 113811198713999) (lf 132506252353681) (lf 3359063) (lf 113811198713999)) (node (lf 1384583) (lf 68725987057741) (lf 136349911810076) (lf 1384583)) (node (lf 1532051) (lf 68727060930637) (lf 1532051) (lf 1532051)) (node (lf 50033081294923) (lf 3129472) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 1122439) (lf 15906513101) (lf 3514795) (lf 1122439)) (node (lf 116558702747794) (lf 14832804051) (lf 3457393) (lf 116558702747794)) (node (lf 7315267629) (lf 15101321435) (lf 131954281152576) (lf 7315267629)) (node (lf 16980074653) (lf 13577380161132188794928) (lf 16980074653) (lf 16980074653))) (node (node (lf 5033287691) (lf 8781650092566125265038) (lf 3227941) (lf 5033287691)) (node (lf 120409073868947) (lf 66526963769429) (lf 3383707) (lf 120409073868947)) (node (lf 35737416622125) (lf 8302034753247350751392) (lf 136354072559706) (lf 35737416622125)) (node (lf 1679561) (lf 66528306159701) (lf 1679561) (lf 1679561))) (node (node (lf 918828892453707914) (lf 123709085573321) (lf 3506497) (lf 918828892453707914)) (node (lf 123705863938193) (lf 999920078253867162) (lf 133050571571216) (lf 123705863938193)) (node (lf 132503030849681) (lf 136905372803303) (lf 2064508) (lf 132503030849681)) (node (lf 7047094345) (lf 16712106216) (lf 7047094345) (lf 7047094345))) (node (node (lf 26939175854093) (lf 6107603027) (lf 3391835) (lf 26939175854093)) (node (lf 1892487) (lf 123709890978005) (lf 1425454) (lf 1892487)) (node (lf 3825639445) (lf 139104396091597) (lf 3825639445) (lf 3825639445)) (node (lf 120410416455883) (lf 8658067569) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 1122313) (lf 8707854109071898132620) (lf 3457297) (lf 1122313)) (node (lf 14496825480) (lf 14564368533) (lf 3506547) (lf 14496825480)) (node (lf 1450157) (lf 1843297) (lf 119860592590926) (lf 1450157)) (node (lf 16979959965) (lf 1085498367919587536) (lf 16979959965) (lf 16979959965))) (node (node (lf 13624254603) (lf 53331750412361) (lf 3359023) (lf 13624254603)) (node (lf 1286173) (lf 16711885013) (lf 3506559) (lf 1286173)) (node (lf 62125695688721) (lf 1013430876934635680) (lf 131956428636256) (lf 62125695688721)) (node (lf 1630279) (lf 136905641320661) (lf 1630279) (lf 1630279))) (node (node (lf 5301739535) (lf 123709085573265) (lf 3293509) (lf 5301739535)) (node (lf 15101075617) (lf 1810525) (lf 105563585773596) (lf 15101075617)) (node (lf 132504104607913) (lf 136904835915945) (lf 136355683172466) (lf 132504104607913)) (node (lf 13490512009) (lf 2072701) (lf 13490512009) (lf 13490512009))) (node (node (lf 7674566190327676371080) (lf 133605361361107) (lf 3244381) (lf 7674566190327676371080)) (node (lf 1384585) (lf 139103053766869) (lf 119859250413626) (lf 1384585)) (node (lf 1531963) (lf 138554371571884) (lf 1531963) (lf 1531963)) (node (lf 113263389532298) (lf 8658034785) (lf 113263389532298) (lf 113263389532298)))) (node (node (node (lf 11342585993) (lf 1504246261309030414) (lf 3490077) (lf 11342585993)) (node (lf 3959660571) (lf 729159) (lf 3375481) (lf 3959660571)) (node (lf 1941677) (lf 123710025212121) (lf 131955220676686) (lf 1941677)) (node (lf 138551351410844) (lf 1085497268139327664) (lf 138551351410844) (lf 138551351410844))) (node (node (lf 11476885643) (lf 62128917192781) (lf 3522863) (lf 11476885643)) (node (lf 121506840682645) (lf 16711885001) (lf 102264245534736) (lf 121506840682645)) (node (lf 62126769446953) (lf 196819561537606) (lf 1884262) (lf 62126769446953)) (node (lf 6912860231) (lf 138554908754132) (lf 6912860231) (lf 6912860231))) (node (node (lf 5301985295) (lf 132505178579089) (lf 3457359) (lf 5301985295)) (node (lf 1417385) (lf 53332555816989) (lf 126454307012636) (lf 1417385)) (node (lf 8855301943827497320616) (lf 1080992019110232232) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15638143177) (lf 16980549869) (lf 15638143177) (lf 15638143177))) (node (node (lf 7674638256168252833928) (lf 1744981) (lf 3440993) (lf 7674638256168252833928)) (node (lf 1400875) (lf 139103053766813) (lf 131953878499386) (lf 1400875)) (node (lf 172627285327898) (lf 16040911055) (lf 172627285327898) (lf 172627285327898)) (node (lf 6241755211) (lf 8657838145) (lf 6241755211) (lf 6241755211))))) (node (node (node (node (lf 1204363) (lf 14832738507) (lf 3326211) (lf 1204363)) (node (lf 151738242203669) (lf 7852499029) (lf 3244397) (lf 151738242203669)) (node (lf 102266259734699) (lf 139103322218653) (lf 123158187999296) (lf 102266259734699)) (node (lf 16980123835) (lf 62129722499121) (lf 16980123835) (lf 16980123835))) (node (node (lf 1006739467) (lf 8191291231262545068174) (lf 3490079) (lf 1006739467)) (node (lf 6107389979) (lf 6510288969) (lf 3391869) (lf 6107389979)) (node (lf 166029410254862) (lf 123710025113761) (lf 126458467762266) (lf 166029410254862)) (node (lf 1441222253865271344) (lf 134156727894226) (lf 1441222253865271344) (lf 1441222253865271344))) (node (node (lf 86321394720907) (lf 123709085573325) (lf 3350935) (lf 86321394720907)) (node (lf 12953329821) (lf 1558295504352788506) (lf 126453501706256) (lf 12953329821)) (node (lf 106114751783081) (lf 66527500755017) (lf 1966192) (lf 106114751783081)) (node (lf 1646665) (lf 13872528070710125068344) (lf 1646665) (lf 1646665))) (node (node (lf 113811198697611) (lf 8265082710607389065360) (lf 3424599) (lf 113811198697611)) (node (lf 1892521) (lf 53332555702301) (lf 138548935098396) (lf 1892521)) (node (lf 1990843) (lf 68727060930605) (lf 1990843) (lf 1990843)) (node (lf 50033081278475) (lf 1958111) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 1171591) (lf 15906611405) (lf 3547567) (lf 1171591)) (node (lf 10738630792) (lf 16443416787) (lf 3482023) (lf 10738630792)) (node (lf 11879686315) (lf 15101321423) (lf 133053792796736) (lf 11879686315)) (node (lf 12953428125) (lf 13577380161131920359472) (lf 12953428125) (lf 12953428125))) (node (node (lf 2885902347) (lf 8781650092016033906830) (lf 3309861) (lf 2885902347)) (node (lf 120409073868939) (lf 66526963769417) (lf 3408255) (lf 120409073868939)) (node (lf 35737416622121) (lf 1013431976714764448) (lf 138553095848026) (lf 35737416622121)) (node (lf 1745097) (lf 66528306159669) (lf 1745097) (lf 1745097))) (node (node (lf 1171471) (lf 132505178595529) (lf 3522881) (lf 1171471)) (node (lf 123708011454621) (lf 999920078253801626) (lf 136349106503696) (lf 123708011454621)) (node (lf 132504104607917) (lf 132506789404873) (lf 133057014022256) (lf 132504104607917)) (node (lf 14027399367) (lf 16712106200) (lf 14027399367) (lf 14027399367))) (node (node (lf 10035389090457605750792) (lf 7718215763) (lf 3440987) (lf 10035389090457605750792)) (node (lf 126455515512966) (lf 123709890977997) (lf 131953073193006) (lf 126455515512966)) (node (lf 7852204085) (lf 139104396091565) (lf 7852204085) (lf 7852204085)) (node (lf 113813212455051) (lf 8658067553) (lf 113813212455051) (lf 113813212455051)))) (node (node (node (lf 9731907719) (lf 1695823) (lf 3227925) (lf 9731907719)) (node (lf 118757994430600) (lf 16443482325) (lf 3277173) (lf 118757994430600)) (node (lf 11879686285) (lf 1585337444088905816) (lf 123159127523406) (lf 11879686285)) (node (lf 105565599924380) (lf 1085498367919587504) (lf 105565599924380) (lf 105565599924380))) (node (node (lf 10403045515) (lf 62128917192783) (lf 3408175) (lf 10403045515)) (node (lf 1279072873654468628) (lf 136904298930377) (lf 3539327) (lf 1279072873654468628)) (node (lf 35737416605713) (lf 1884387) (lf 133055940280416) (lf 35737416605713)) (node (lf 5302198343) (lf 139104664576213) (lf 5302198343) (lf 5302198343))) (node (node (lf 43433863553039) (lf 132505178595473) (lf 3342661) (lf 43433863553039)) (node (lf 123708011454609) (lf 53332555817045) (lf 113260167282716) (lf 123708011454609)) (node (lf 132503030800529) (lf 136905372803273) (lf 138554706460786) (lf 132503030800529)) (node (lf 14564335817) (lf 1711438235534524524) (lf 14564335817) (lf 14564335817))) (node (node (lf 7674638247921714299016) (lf 133605361344659) (lf 3318163) (lf 7674638247921714299016)) (node (lf 1908905) (lf 121510733455517) (lf 123157785346106) (lf 1908905)) (node (lf 21072666666) (lf 16175194343) (lf 21072666666) (lf 21072666666)) (node (lf 119860459298954) (lf 8658034753) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 13490069641) (lf 1504245711217672206) (lf 3359007) (lf 13490069641)) (node (lf 6107144219) (lf 188022394601542) (lf 3424633) (lf 6107144219)) (node (lf 15906218125) (lf 123710025212113) (lf 133054732320846) (lf 15906218125)) (node (lf 1581121) (lf 1990771) (lf 1581121) (lf 1581121))) (node (node (lf 13624369291) (lf 53331750395921) (lf 3359035) (lf 13624369291)) (node (lf 8117288054694580748428) (lf 1794139) (lf 105562780467216) (lf 8117288054694580748428)) (node (lf 62126769446929) (lf 131407277777123) (lf 131956831289446) (lf 62126769446929)) (node (lf 127007486189767) (lf 2039929) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 96216999387275) (lf 132506252353737) (lf 3490127) (lf 96216999387275)) (node (lf 1409192) (lf 68725718605853) (lf 1277980) (lf 1409192)) (node (lf 8855234388183685070992) (lf 1117020816129196200) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15638012041) (lf 16980549853) (lf 15638012041) (lf 15638012041))) (node (node (lf 1220755) (lf 5973385299) (lf 3490145) (lf 1220755)) (node (lf 1342104577746755594) (lf 139103322218709) (lf 136351925076026) (lf 1342104577746755594)) (node (lf 1532075) (lf 16040714415) (lf 1532075) (lf 1532075)) (node (lf 6241787981) (lf 3162371) (lf 6241787981) (lf 6241787981))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ae262813509d5 0x13a609a813f09d1 0x13a425d8133097d 0x13a611b82188977) (w 0x107a2adc1d70365 0x1576224841f895a 0x113a2afc4ad0891 0x128424f444f881e)) (q (w 0x10d625684348ac3 0x11f624f84a108f9 0x13e224fc3450789 0x11e22b1c527014e) (w 0x12ac1f24565883e 0x12b425544118822 0xf942b4c4790acf 0x10fa2b6c31b0ad7))) (q (q (w 0x159c24e443f895a 0xd822b7c3e50acf 0x8142ad436181ee 0x6ca2b9c22d0ae3) (w 0x10a22bac24b04a2 0x126c2434577881e 0xdae0d5836b08a6 0x15e629582dd09c1)) (q (w 0x12da2bdc4b507c9 0x10a621483e5081e 0x30a2bec2450635 0x15cc117457f814e) (w 0x160622481a28ae7 0x104e209849b082d 0xcbc198828b0ae1 0x105e18682cf059a)))) (q (q (q (w 0x160e25384a908f5 0x113423fc48108fd 0x11722c3c3190b0b 0x97c199445d891e) (w 0x117e240845e8b13 0x11aa2c5c5650631 0x163623c846b895a 0x14ea220c4a90881)) (q (w 0x11ac252458f87e2 0x161e2c381a488d7 0x10c40d5840908ad 0xbfc12681b28b23) (w 0x164e19783330606 0xcc2258c4b107c9 0xacc0d98303048e 0x164e18785930572))) (q (q (w 0x165618182ff0365 0x165e092840b0871 0x7122ccc2470365 0x1284233459b86fa) (w 0x1196256846488cf 0xf9421c848f0965 0x103c21e4439824a 0x167617c81b2887b)) (q (w 0x109a2cfc4a9094d 0x3ec06f440d881a 0x168607b80de884f 0x6aa2d1c14101bd) (w 0x102421845a588a2 0x5b422b840981b6 0xecc1e7416d8356 0x168e0a385a28863))))) (q (q (q (q (w 0x6922d3c5a107a1 0x81c0fa45858b0a 0x16ae1bf83e88b53 0xfa22d6c1650011) (w 0x12b422d45af861e 0x12b610e845b88f2 0xcaa2d8c4a908d9 0xd5c2ca81b304b2)) (q (w 0x16ce1e783d10772 0x16d61f783eb0a71 0x14e22dbc0e101bd 0x14422dcc3f307f2) (w 0x14e22ddc50707ea 0x16ee2dd83fd07ee 0xf422dec19101bd 0x6a415d8115084e))) (q (q (w 0x7cc165442781aa 0x8b407581c48b7f 0x12aa2e0c06706fe 0x12ae1f281a50abe) (w 0x14922afc3450679 0xe6a2e1c4db013e 0x7641af45c581ee 0x13722e3c399072e)) (q (w 0x12d22e4c4f9013a 0xfd42a844b58902 0xe6a2dcc5b90a6a 0x12322e5c1d703ba) (w 0xb7c29245cd8816 0x124a2e7c4db0a76 0x8341ba44938942 0xb4a2e8c39b072e)))) (q (q (q (w 0xf222d4c2cd0b52 0x128c1ff45d3893a 0x124625484908bab 0xffe20083ff0001) (w 0x8bc11581cf0389 0x175e06e819a8803 0x11122ecc24f0365 0x102c225440f881e)) (q (w 0xbd42ce440b891a 0x4a2222c2cb05eb 0x4a2246c111022a 0xeec1f1459d81e6) (w 0x177609484ec8bb7 0x8b2147c28f04f5 0x103c0bb45df849e 0x118e251846282ef))) (q (q (w 0xeac29145e188a2 0x1796129832a8bc7 0x13be27781310995 0x13ba2f3c1210266) (w 0x128424244ef8976 0x128617781b2890b 0x89a2f4c2910365 0xd7a2f5c00f0026)) (q (w 0xd7e1ca839901f6 0x128215bc2b70365 0x4741b945ed85da 0x5822f8c3e30bdf) (w 0xf420b0c16301ba 0x9342cc41638686 0x42ea8450849b 0x97c0d944518356)))))) (q (q (q (q (q (w 0x16462c880da8b33 0xcba2eac1150351 0xf8a2f9c33103ae 0xff428945f58526) (w 0xa5c1d345f787de 0x17e62548420852f 0xf1e1f28567078d 0x12ba2b3c56b062d)) (q (w 0xb6c1f282c10b62 0x79c22845fb87de 0x4741f141e783ca 0xb2c01f81f48bfb) (w 0xfc40d145ff859a 0x180e10783748c03 0xe6a302c155072d 0x11b2303c3e7069a))) (q (q (w 0xacc0d9446d8bf2 0xac415b45f98572 0xade12c85988563 0xe6c1ca81190c05) (w 0x180e08180de8b33 0x8e406185650635 0xdfc2ce460980aa 0xfc01b822a8b3b)) (q (w 0xb0c2c683168c17 0x101c22384588b1b 0x8620f4c00103d2 0xc6a22dc31b08b6) (w 0x54c0d4460d846a 0x184607980ee8c1f 0x12d61f284b508d1 0x159a309c4af07c9)))) (q (q (q (w 0xb6c2b3461585d2 0x129c25484ae8c2f 0x115c0d544a787ca 0x11a2257c23308af) (w 0x103c25b44698902 0x5f61f2817d0c33 0x4611580110449 0x440e2461b84a6)) (q (w 0x15940614011844a 0xe3611b838c8c3b 0x187e1f381c50451 0x6aa310c1590351) (w 0x4c0e1445388a6 0x3c11641c38682 0x18961d983e28c47 0xf62313c0f706b9))) (q (q (w 0x29c16246298752 0x115622a81aa8c57 0xf121b5c10d06d5 0x17840d5447d88fa) (w 0x11c624084708357 0xf922f0c0af05a5 0xf8a30cc1790c32 0x18b61db82ff85fe)) (q (w 0x15a61f285690631 0x6f4274462f85b6 0x179618785e489d3 0x232318c0550185) (w 0x67c277463380fe 0x127e1f9849e89df 0x16fa31ac3fd0635 0xc3c30d45bf8622))))) (q (q (q (q (w 0x15f61fc857c8c37 0x231bc3f10955 0x101c0004405880a 0x62018000880f) (w 0x36a201c42b01b5 0x10bc06d442b885a 0x10b625b83e481b7 0x106a1f2c4b307c9)) (q (w 0x123c20a441b8952 0x1076240841c882b 0x10aa217c4a30865 0x126c229442b8936) (w 0x624480008867 0x1152202c4770809 0x111c203445388ee 0x111e1bc861a880f))) (q (q (w 0x185a22ac0030b81 0xfbc317447787de 0xaac15284528903 0xb1c060821e8913) (w 0x184c1f285b108ba 0x126e2088448891f 0xd7a251c1ed0021 0xa3414b44a986da)) (q (w 0x12ce1bb83e8852f 0xe541cd811906e9 0xbfe2f782fe896f 0x9e2205c40b0349) (w 0x3341984279810a 0x17be182825b0b83 0x2224dc49b0345 0x55406f4617801e)))) (q (q (q (w 0x79a317c1a90c37 0xc342ff4639836e 0x18f608a80de8c77 0xd942c8463f82a6) (w 0x4540af436586ce 0xee41f143678352 0x16461a681c287c7 0x190604f82df0585)) (q (w 0x17d62ed82910be9 0xe5a1b4c48706d1 0xec2243c39903b2 0xec61e283c902de) (w 0xf260ff81fd0431 0x87410c802d080d 0x6b41a784b68c87 0x9cc14f434f86ee))) (q (q (w 0x191607980de84e7 0xbae219847505d5 0x87410c802d03d5 0x11d610480748867) (w 0xe241c7820306d5 0x160c18b436b868a 0xadc198438987b2 0x191e0de829e8b07)) (q (w 0xf62324c26b053d 0x78c16743c38786 0x20c0fa82ce8c97 0x19362ff827b000e) (w 0x6ca327c18b01bd 0xf3217dc2fb05ee 0xa841e746518752 0x6ca32ac5670ca7))))))) (q (q (q (q (q (q (w 0x7440e1465786ae 0xad40d946598682 0x18fc0d4465b857a 0xa44105855a8c7f) (w 0x19761ab83d08ab7 0x16c32fc40708b1 0x10ce0de821d0866 0xe6a330c19501bd)) (q (w 0x9c432346638462 0x82c0d944b5896a 0x197e32f81ea8ccb 0x199e0d9836d0c49) (w 0x4213cc279074d 0xf3a008c22503a2 0x18400446698772 0xd34077466b80c6))) (q (q (w 0xf8c0d9466d86b2 0x30c04d840687c7 0xbee17d82ce8cdf 0xf6201cc0390455) (w 0x34431f46718756 0x4e409e84088ce7 0x4f610385e88273 0xe9a2f4c0810599)) (q (w 0x9242ec4675876a 0x93c1ab84b68bb3 0x181233bc3790366 0x114c24c435186a2) (w 0x19e6154831a8933 0xe8223ec47d0635 0xdb42ed467b8752 0x8340d9467d8362)))) (q (q (q (w 0x1a06138829e8cff 0xb32341c345071d 0xe041f446858162 0x1a1e14983bc8703) (w 0x2841614689879a 0x804142816c8143 0x2e405b80f10216 0x5b616d85868217)) (q (w 0xd92142c0fd0251 0x37a1a4c3490696 0x28c203434b8312 0x1a2e0b881a28b0f) (w 0x1a360d1816f07b1 0x1a3e096812f0805 0xc0618283010365 0x1a46096812f01b5))) (q (q (w 0x1a4e149828b074d 0x4a20b6c13102d9 0xa442504695828a 0xb3c04182ca8943) (w 0x126624c83b08107 0x17e234bc18f01bd 0xff42bd46998bde 0x1a760c180de8d37)) (q (w 0x30a34fc1150731 0x18c11646a1813e 0x1a9621e81248d47 0x1a9e06e81450b8d) (w 0x1992354c20504cd 0x199616982cf051a 0x1ea089c113072d 0x73c33246ab82ae))))) (q (q (q (q (w 0xe82356c22f0456 0x43c08346af8922 0x9ec14682ce820f 0xa3413d410f8bc2) (w 0x17861bc83e8851b 0x177e1bc81c10bbd 0x93c25b81d30459 0x4f4198424f86f2)) (q (w 0x12de10381f6827b 0x712358c39f0675 0x7440e241d383a6 0x17402984c0838b) (w 0x1ace11d838e83a3 0x1ad6279809d09ad 0x1ade27e809d09c1 0x147429f81bd043d))) (q (q (w 0x5de0bb842c8d73 0x185a35dc05d0a05 0x163230bc129006e 0x6f428446bd84e2) (w 0x1a9e1bd86a68d7f 0x91428e46c186de 0xb7427346c38472 0xb7426946c585b6)) (q (w 0xba429746c789ee 0x147a362c6c509b2 0x1b142e7451f8bc6 0x96c13081b28b9f) (w 0xf3c0ee86268bc7 0x189c1e846c9879a 0x1b241de8293035e 0x1b2e0d882668527)))) (q (q (q (w 0xce2366c2370631 0xadc1a743398746 0xddc1cb434f835e 0xfc05843a3869a) (w 0x1b4615b832a8d9f 0x2ca131c2630365 0xdf41f446d3807e 0x89c1f382288dab)) (q (w 0x8a61bc839a844f 0x16d429d83f50ab1 0x17dc2c785068b6b 0xde41be835c8b1f) (w 0x1b5e0a381a88bef 0xe9436cc08502d5 0x6bc0d88268874b 0x6b42fc85888db7))) (q (q (w 0x5b61f7816c8b13 0x37a127c1ad049d 0x127a071c33701c6 0xd4026456f8ade) (w 0x105e17984168dbb 0x1b7e22b8059080d 0xd42370c0d10c1d 0xfac338435186ee)) (q (w 0x19c61f5868a86ef 0x15ba345c3f90d99 0x6b4251456f87e6 0x1a361f8868c8947) (w 0x11f2356c3110d59 0xc035447d87ea 0xc44251406980d2 0x5de1f8817680d7)))))) (q (q (q (q (q (w 0x8721b5c3f306d5 0x128e0de823900ae 0x51e0d481470d2d 0x1b36291823909a1) (w 0x1b8e25c823909ad 0x1b960b5800501dd 0x1b9e29181bd0a89 0x185a374c0eb0d91)) (q (w 0x8ec28b403d807a 0xd142a54617898a 0x11ac1ec46eb8a7a 0xca41ce446b8c82) (w 0x16be1bf85ae8653 0x1bb627282df0a59 0x4a2314c629079d 0x37a0a6c37b029a))) (q (q (w 0x4e422b46ef81ca 0x7640eb83d08de3 0x1bce0b383bc83af 0xdda37ac0e701bd) (w 0xf4237bc3eb094e 0x1be61ac86898d12 0xd941a482ab0789 0x3540d4434987d6)) (q (w 0x15ec22f821e8df7 0x1bfe214857e8dfb 0xe5c1cd836d04cd 0x1c0604e84d884cf) (w 0x137a381c0c30afe 0x1c1e0bc8705813a 0x1c0c21084418882 0x6cc12e81d109f6)))) (q (q (q (w 0xdec0eb808309da 0xe742ec857107ce 0xf7c1ee83b90c0a 0x64c0c383cd07a2) (w 0xf7e2de815506b2 0x14ca2b8c3b30799 0x1174264853d0946 0x146c27d8703084a)) (q (w 0xdec27681d106a2 0xf341ee8605030e 0xd462de83590326 0xd4414783e70889) (w 0x18141ce81d70d52 0x15c41ef83cd07ba 0xa3e2de815506b2 0xe5c1ee865b07a5))) (q (q (w 0xa3c1bc82290492 0xa3e2de835902aa 0xe740eb825d0365 0xd640aa83dd0772) (w 0xd6414783cd0b7a 0x29c380428f8b7a 0xf441ee832886a3 0xd640d4828f079a)) (q (w 0x137a147c5bd02aa 0xfd42b6432985ba 0xf7e02984c887a7 0x87a114c2570451) (w 0x692222c1bd00ba 0xea432946058266 0x8a329c3d9062e 0x14f2038c1db00e2))))) (q (q (q (q (w 0x1c2610e8701837a 0x12ee2f384bb0a19 0x1e403a80f902b9 0xb7c1f8846a81f3) (w 0x1c2e0de821c88d7 0x46608f811900f1 0x29c08fc0530185 0x1c3e17084528e1b)) (q (w 0x5260a1814901bd 0x1c4617282e108ad 0x1c3a306c2af0c19 0x2bc004470f85ca) (w 0xe2c1e083d68e27 0xf0616d83188717 0xd9238ac0670251 0x159a157c2ad055e))) (q (q (w 0xf0e20884a50786 0x68c30684090e22 0x1c5e20884790ce2 0xf0e20883c30b01) (w 0x160620884490e2d 0x1c5e03081f30455 0xf3a38cc0a307fd 0x10ac1b4471b8576)) (q (w 0xc3c12a833286d3 0x1a6618786990857 0x1aca176c2ed0ced 0x13c1424677827e) (w 0x1ace1bd83e8850b 0xf02035c24700d5 0x115a123c3ed048a 0x72c22843c18b0e)))) (q (q (q (w 0xf6410080270512 0x2dc06183170632 0x103423f84a50172 0x5e4221843f083a) (w 0x8061f7809d05d2 0x76e0ef81db0735 0xcda144c23d0de1 0x196c1e8441d86aa)) (q (w 0xb32378c36d06b2 0xacc2f1471d861a 0x18c238fc32f0662 0x83c0d947218852) (w 0xac2107c3990b96 0xc161988333060a 0x17022e5c0590809 0xa4410745c184ca))) (q (q (w 0xe6c1b88656841f 0x97413142918732 0x10d4092425d8522 0x4a2131c1a50892) (w 0x8d410c43718c06 0x116422b81eb0372 0x7ae02480788373 0x694224843f02f1)) (q (w 0x58a21ac0a70433 0x1742bf41638542 0x1166158832e887f 0x152a301c0d30e3d) (w 0x113c0d246578552 0x16162c2831a8e3f 0xd2a391c2710741 0x4c4255472581c2)))))))) (q (q (q (q (q (q (q (w 0x142c39284ed0e4f 0x1ca6098871e8e4b 0x12aa392c58f0e49 0x1c9406c472b8256) (w 0x8e429047258992 0x1cb618b83190552 0x1012056c0ad0011 0x152204dc0c30136)) (q (w 0x167c1bb872f82ce 0x137c174831708f6 0x12b21bbc2a90b1e 0x6de0db860d046a) (w 0xdde2a583770a99 0x12b62998725018a 0x19561ec83a90ca9 0x11e4210859f0ca5))) (q (q (w 0x129c32a4653883e 0x74418884c28cab 0x4c4276472580a6 0x90c38847318986) (w 0x69a399c3170636 0x192416841a78276 0x116c23c81e308ca 0x19c2ce42d18636)) (q (w 0x119607b834a88b7 0x11941e8459d879a 0x12b40b3859d0d0e 0x167617484de88cb) (w 0x1194256858f0caa 0x12b600e809288cb 0x15322c7c1330aa5 0x17428d446588ca)))) (q (q (q (w 0xf3c249867a8c93 0x163416182a108de 0xba432a458d84e2 0x163604f858c8cf7) (w 0x1532232c4650a65 0xaa42b347358caa 0x1ce615483168e6f 0x1cb418b82a9099d)) (q (w 0x139437186788e5b 0x156436686788e77 0x19e6396873b05d2 0x1322366c4290d41) (w 0x77c01146c38d86 0x1cee1ac80de8e5b 0x1cfe1e8873d8306 0x1d06270858d0a9d))) (q (q (w 0x1d0e25c858d0999 0x91c150873f0e81 0x91e0b383ef062e 0x11ec2cf83ef0c51) (w 0x3dc34e4247848e 0x1d0c1238687079a 0x34406381670a52 0x19441d0424787de)) (q (w 0x11bc2a984930e7a 0x27c2c682c307f2 0x155c273852f04e2 0x31c2e78167048e) (w 0x1b0c150873e848f 0xf32237c319062e 0x37c1ec83a901ee 0x11bc23d859f0306))))) (q (q (q (q (w 0x16741f7831101a2 0xa7410e446f818e 0x15ec2b6845f08f7 0x91c237854c8927) (w 0x144203424788ca 0x190423985770186 0x14b422b809f04e2 0xaa415184e50aaa)) (q (w 0xc6418b823f0486 0x1af211fc1670ad6 0x130c26682a9013e 0x173c11f84cf0972) (w 0x19e211fc1670b6a 0x16d411f83110ad6 0x34406382470a9a 0xe6a11fc53308ca))) (q (q (w 0x90e12b835902ae 0x14ac123c1330955 0xecc2a4446589da 0x11ce188852888df) (w 0x9e2266c3b304f1 0xc441d98571083a 0xa6c161441d856a 0x63411f455588e2)) (q (w 0x5441b783988aaf 0x16322cec2570ad7 0x143e26a850f05ba 0x91c27082dd0e81) (w 0x143c2ce816709da 0x37a287c16707ce 0x18cc239850f095a 0x12b615083cf0772)))) (q (q (q (w 0xb1c16181fd03d1 0x1b3424a805908e2 0x14dc2e182710742 0xea4256852509b6) (w 0xc4410b82a1079e 0x138a0f4c16709da 0x184c16e84910e46 0x90c36483a90ace)) (q (w 0x59c1f380df0dea 0x11cc299823f0316 0x155c06c823f03d2 0x90c2b580de83d3) (w 0xfe4286849584ae 0x14d2271c3e707fa 0x138c28383fb092a 0xf9c11f855701b2))) (q (q (w 0x91424041e983d2 0x9fc0fd86de892b 0x15dc16182c50d42 0x10b42b385b10396) (w 0x27c16e86130ad2 0x13b423984e389be 0x7a42dd823f031a 0x159c2aa857a83d3)) (q (w 0x7a60f485328a1f 0xf9c1ac8157072d 0x15562a380df0a6f 0x14da2abc1e90625) (w 0x15ae32785378de2 0x16361fe83f90a1a 0x141c1fd856b0a69 0xd0c331456b8b1a)))))) (q (q (q (q (q (w 0x102c099838c8b1b 0x16841e6438d8266 0xc6a205c18b07ba 0x173423f838f02c6) (w 0x8dc0d2844b089a 0x146c2aa81638266 0x142c276840b0316 0x8fc0c680d90a66)) (q (w 0x63406c856b03d2 0x1bc41cb440b847e 0x8c438082d08897 0x152c15485470736) (w 0xf841b183e7071a 0x4cc11b858485a3 0xe5c2a582a90a8e 0x39c07b83e705a2))) (q (q (w 0xb460c580df01e6 0x13b40c0823f0a36 0x102c2dd81e90a16 0x30a0c0c5330aae) (w 0xb6c26141e98ca6 0xa64319436389a2 0x138404f852a871b 0xf862298690872f)) (q (w 0xb9e17382e308ad 0x55e1f381570b89 0x13ea205c0a70a1d 0xff429944538dfe) (w 0x148c33d84d68aab 0x15ae0c084fa8aaf 0x134c2c2c09f0a1d 0x87433784ae8b3b)))) (q (q (q (w 0x10ec14e840d08be 0xa8c153805d024a 0x4cc12e84fc8877 0x3dc06f843b0256) (w 0xa841e883cf0772 0xb9a1dcc4ed07ce 0x19bc31a8317046a 0x69221dc40d08fe)) (q (w 0xd8c20544af889a 0x16ee02987250b43 0x98a2d0c5a10985 0x13b42dd85a10262) (w 0xd6433045c38622 0x48c0be45c587a2 0x1c9405384350c53 0x4c4264443589da))) (q (q (w 0x10d4330c4390ca3 0x14ba21ac56b09da 0x102c331c4d90402 0x27430c466f8b9e) (w 0x19e618884d989b2 0xca633c83290815 0x19e62b58435018a 0x30a343c1d104c5)) (q (w 0xb8417282350782 0x15ec32a8493081a 0x130435ec4d10783 0x1a1e0e886870262) (w 0x30c04e83c109cd 0x155c02e857b081a 0x13b434380c50aaf 0x1b7e0e884388d0f))))) (q (q (q (q (w 0xf2c2fec5fd01bd 0x171415e826706b2 0xbf436f812b09de 0x13b418983e701b2) (w 0x99e2b586790d0e 0x10e210cc6b50431 0x30a10cc21900ba 0x15ec20682bd8e0a)) (q (w 0x3142e2c6490797 0x15ac276867904ce 0x1b1c2c242678a66 0xaa4399456b89a6) (w 0x14b4261852f0b0e 0x107c23f857f0186 0x4c40d28449089a 0x13222c2c5a10b76))) (q (q (w 0x18a42bf45a18e1a 0x72413945bb881a 0x15ec2dd86368d0f 0x19e429946df814e) (w 0x26e2bb809a8cf3 0x8e431a87290905 0x26c24146f1897a 0x1a4420482e7062e)) (q (w 0x4b409781a302e2 0x134c21d844d034a 0x1740db86f1018a 0x26e27f84f30552) (w 0x30c226c7190d1d 0x10b424d857702e2 0x137c17183e08de3 0x5c40ff851b036e)))) (q (q (q (w 0x11e40d183170c6a 0xaf4154841f0892 0x31425586490a96 0x604276809b086a) (w 0x1554299867904ce 0x165c212409b8a16 0x6de1fe82628303 0x1142131c0530262)) (q (w 0x17ec0e581fb0546 0x132413184ec84cf 0xb8e1fe84aa857b 0x5440f544358266) (w 0x7ae12b824301be 0x137a2cbc43509d9 0x7ec16245fb813e 0xb6430985690b62))) (q (q (w 0x19e612180de8c93 0x99a380c0f300e5 0x153c240847704e2 0x99e21a852b0aa6) (w 0x59c02c83e703d6 0x7ae2768311009e 0xbc1a5824304cd 0x10f42bb80c3024e)) (q (w 0x59c1fe83e7085a 0x63427681eb0622 0x1b141fe873483d7 0xc4404d82bd03d6) (w 0x99e25685668487 0x10d62bc818b0cf1 0x165c21a83fd04cd 0x7ac121831107ce))))))) (q (q (q (q (q (q (w 0x1bba0f5c2bd0136 0x3741a542438312 0x10d6154847684cf 0x2402380610e01) (w 0x90c13380df003a 0x7ac1bb824382ca 0x18ca133c09b057a 0xa5604a808f052a)) (q (w 0x8c43554481802e 0x14b4154856d08ca 0xff427684e307fa 0x1840c580df003a) (w 0x90c0b284810012 0x26c0f582670622 0x2bc05641eb857a 0x7ae0f5851a815b))) (q (q (w 0x19820dbc05d036d 0x7ac276805d07fa 0x99e11884928487 0xff4004804700fa) (w 0x5940db812b00ba 0x13b41a5801d01ca 0x90e0f5809b0486 0xe6214ac00d0529)) (q (w 0x13bc02184870d52 0x6dc08e81150236 0xf9c004819d02fe 0x85c189871300d2) (w 0xd64225406989da 0x37c0db812b09de 0x13b41f380690316 0x90c14a816503d6)))) (q (q (q (w 0x99c1cc40698136 0xff433d83e709c2 0x58c08e81150a9a 0x5fe02e83fd033a) (w 0x193c0b185370a8d 0x13b41fe806902fe 0x2b2034c24303d6 0xdda056c09b052a)) (q (w 0xb420bfc24300d2 0x2b40bf84ed07fa 0x7ac10b831300d2 0x1405940698486) (w 0xb542b440ad8006 0x1e608a807882ff 0x163a0cec66b0092 0x2fc16a84ab0caa))) (q (q (w 0x1241fe819d0112 0x5fe0bf80be833b 0x92c0bf808b0365 0xff40ce823104a2) (w 0x4741cc417f8092 0x5fc12b8151033b 0x19740d9415187ce 0xd641e8417f8cb6)) (q (w 0x154c1e084fc83d7 0x12f424a84f48487 0xff42e1850109fa 0x8c04b42678622) (w 0x196c0bf81af0116 0x92408a8290857b 0xf9c06e82bd0362 0xaf2168c311015a))))) (q (q (q (q (w 0x56a15ec65b03d6 0x92430f860701e6 0x99c16882bd035a 0x2cc01b86d3015a) (w 0x242056c3110102 0x9440d9815b8116 0x1e603c82518cb6 0x85416a850f0a51)) (q (w 0xff403c824b0232 0x92c12840798622 0x2b403c867901f2 0x2cc3698033006e) (w 0x26c1f380990102 0x5fa019c31100d2 0x10e203cc65b02b6 0x4ac2e184bd00a6))) (q (q (w 0x1e40d882490522 0x99c1fe84ed07ce 0x54427640798332 0x26c01980790332) (w 0x22c05f403380d2 0xcc28d407985ee 0x2b607b83d08067 0x37c0b580f70ae1)) (q (w 0x37c07a808e8167 0x2260ca80b30112 0xce034809b0066 0x2ce04c81810185) (w 0xff413186bd0979 0x1ca07cc4ed00ba 0x240958017001e 0x12405580a90166)))) (q (q (q (w 0x58c12e824280e7 0xf9c0398079022a 0x124276805d07fa 0xc4c044819901f2) (w 0x1a404d8033042e 0xff42ce84f48067 0x1261fe866f0d8a 0x7a2039c2630979)) (q (w 0x12e4268809d05d2 0x13b40e8807304c6 0x155c279407987fa 0x19b41e8408987fa) (w 0x2a61f3825d056a 0x4ac054873b0ba1 0xf9c0b181b709fa 0x2242ab84ed07fa))) (q (q (w 0x13b4024831100f2 0x15ac27a404987fa 0xff4188832907fa 0xdbc1d180ee80f3) (w 0x13bc044c19701ba 0x13b403982190256 0x22427e407387fa 0x10ec257812b0266)) (q (w 0x13cc269805d0772 0x1714276807307fa 0xcc14a804900f2 0x1a41fe84ed0136) (w 0x30c31484aa8067 0x126053869b081a 0x140427a843509fd 0x1e616d840a80e7)))))) (q (q (q (q (q (w 0x1c3a044c52d0ab2 0x36c1d584630d0e 0x11a424e83c50806 0x15b41a182e102e2) (w 0xf0c24d869b0822 0xff4297852b0452 0x16ec34d409b8552 0x4b4097809b014e)) (q (w 0x224171812b0266 0xc441fe80730b0a 0xe641b780de80e7 0x13f425e825702ae) (w 0xb8c09581330262 0x1ce276807307ce 0x13b4039804908e5 0x126034803307fa))) (q (q (w 0x146c02e83fd0de1 0x12427d854b05c6 0x14cc27680690066 0x1261f886de8067) (w 0xf3a034c3fb048d 0x8d42b640738de6 0xb6c2944089854e 0x3d404a409b8a9a)) (q (w 0xce019850a8153 0x1ad2059c26f08a1 0x74436180c30926 0x10b42bb80c701a2) (w 0x4661f7854c81f3 0x146a0a8c09d0185 0x31c31f415b887e 0x5fe147854a82c7)))) (q (q (q (w 0xfbc0c0c54d0a8e 0x168427d419987ea 0x7a602e8150836f 0x86627d851b09be) (w 0x862114c3f50a95 0x13b4121c42d0aee 0x602123c0330326 0xcc12383f907ea)) (q (w 0x4d4264424787aa 0x61c123424b8a8e 0xfbc2a942518066 0x274304425d87f2) (w 0x152c26484df0552 0x152c1fa84fb0a36 0x99e068862084c7 0x86413182e90ca5))) (q (q (w 0x91c10cc54d09be 0xcc13381a9018e 0xcc1c1819909da 0x9be0a7861a84c7) (w 0x13ca131c03304c6 0x58c0cd429180ba 0xcc06881a9022a 0x3cc1b34163848e)) (q (w 0x86406382958352 0x91c131825d02c6 0x6a20b1c03309da 0x61c1378219847e) (w 0x1a72123c1630066 0x57a12ec0d10c1e 0x86412e818301e6 0xcc0b1824704a2))))) (q (q (q (q (w 0x3440d4415f8a66 0x6de0db852882c7 0x151a10cc2490731 0x18f40d4424787f2) (w 0x31c11f819a84a3 0x9142b6419b8352 0x976205859c847f 0x12e2131c5bd0065)) (q (w 0x103436382dd0e1a 0x13d2137c57b04ba 0xc440c9826f09b2 0xa3c2768229030e) (w 0xcc13186e102be 0x15f42b287028453 0x14ac2618725051f 0x2b4150826f09ea))) (q (q (w 0xaf63708193030e 0x130c39282a9051d 0x9bc27a852b0a5a 0xc4415e81870622) (w 0xcc13181930dc2 0x10c2137c15f0452 0xb0c138854f083a 0x14c35084210b62)) (q (w 0x14ac26584e1072e 0x9bc1fc85b90af2 0x64c13186e10622 0x13b4114815f0066) (w 0x198c27a42298a66 0x1a5c12ec5cf04ba 0x57c18882290066 0x6a20afc0330d3a)))) (q (q (q (w 0x66a131c0c701e6 0xcc0af80dd01e6 0x14cc11481190452 0x57e18a81210067) (w 0x14fa0c0c3bf0301 0xba4291419b837a 0xba4270422989ae 0x32c0d4426f8aa6)) (q (w 0xaf635084d4851f 0x17f2065c0cb0ba9 0x7742fb42d18766 0x126216ec5710862) (w 0x9040ff8561050e 0x159c25883450ade 0x16fc34242e387a6 0xca611b856c85ef))) (q (q (w 0x54e0a9828f0bad 0xa3e28080a70a5d 0x9ba065c0cb01bd 0x9be114831b046e) (w 0x13fc2ac820109c9 0x9be137831686ef 0x241ce81f106e9 0xb3c07280f702ca)) (q (w 0x103402e80c30132 0x8c416a82290b9e 0xc542b685670af6 0x5540c280dd02be) (w 0x8a620885d283e3 0x8a21bac3b30d91 0x3dc3724229868a 0x2142f440f787a2))))))))) (q (q (q (q (q (q (q (q (w 0x1be434e439d82d6 0x14c30e857c8747 0x13ec26f84c9013a 0x1a5c10084de8773) (w 0xf0607384fb0a9a 0x154c27e820109c1 0x107610084b887ab 0x10d6269809f09e9)) (q (w 0x97221cc34d0d11 0x4d41c7425d862a 0x3ba09ac345048a 0x4d42a343458026) (w 0x98c34b438f8992 0x151410084dc84c7 0x178435a420189f2 0x132402984a30186))) (q (q (w 0x15ec22f840d02be 0x6b418582f680a7 0xf3c1ae83b5074a 0xee20d6c16907a2) (w 0x97407c81ad0542 0xc54029836707aa 0x98c090820102be 0xde412140538782)) (q (w 0x37c0a7811d0b8e 0x3e61e0826300a6 0x4d4268841d0979 0x104424580f907aa) (w 0x98c100805306ee 0x14e13185d70782 0x14c2eb80d104a1 0xe3c29e405384c6)))) (q (q (q (w 0x4842eb86e481f3 0x14e13180530782 0xbd416841358326 0xd4c19f82b504f2) (w 0x10c41d9837506aa 0xfa40bf854b0ae2 0x13ea0a7c05302be 0x99c1bc81d10796)) (q (w 0x6b60af83e9026a 0xaa42a386730771 0x53e0d6814f026a 0x90a0d6c4e30a51) (w 0x8060af81350daa 0x90e0d485d50c89 0x152c1dc82a101ed 0x90c06881210a8e))) (q (q (w 0x53c100813502fe 0xb541ce405380a6 0x6b40af82a90ace 0x14e0a78053026a) (w 0x9ba07bc0e70d39 0x14a09ac41108f2 0x3dc029414f8d3a 0x5fe0b3805281ef)) (q (w 0x152c02983a30525 0x191207bc0f702fe 0xaa409a417f8306 0x3dc0c284b30daa) (w 0x7c209ac15f00a6 0x3dc02985e10552 0x122c07c814f02be 0x1b8407b81350822))))) (q (q (q (q (w 0x14e0298187029e 0x185425c824509c1 0x8fc2a940f78ada 0x8a07bc0f709a2) (w 0x1c2054c0950152 0x48425d400b8016 0x3e61fd867680e3 0x183209ac0c50d31)) (q (w 0xedc17f414f87ea 0x6160d786ca82bf 0x14ca0d6c1b503c1 0x7c606a81e180a6) (w 0x160a100c0a70c31 0x1c0a11fc32f0566 0x1c2a128c57b081a 0x454322425d8476))) (q (q (w 0x7c60f88242822b 0x13b2131c2f10661 0xaa427b426781c2 0xb4607584ec84df) (w 0x7c417bc6b309d9 0x8e0ed802285ff 0x7c427685a30351 0x3de07b853283b7)) (q (w 0x3dc06a82a90a65 0x152c06a80c701a2 0x16da07bc2ff03b6 0x9141b141db8306) (w 0xcfe04e817885ff 0x14a20f0c1e109d9 0x7c427643538bf6 0xd560c885b683e3)))) (q (q (q (w 0x14d207bc1f101ee 0x13fa0f8c5510552 0x1b5c06f426f84de 0x3ba1b3c19106c7) (w 0x1a4425540f581ea 0x12aa1bbc5670e1e 0x4e614384570272 0xbea1c7c0690a15)) (q (w 0x3dc28542fb8156 0x184407a8076873b 0x15bc0b8813881eb 0x159c11e82410452) (w 0x142c29e82a907a6 0x4e62a5854701ee 0x152434081bb08a1 0xc5c16c82d708d2))) (q (q (w 0x11420ddc57b08fe 0x6ec2a086810392 0xb6416b83d308d2 0xaa42bd847f062e) (w 0x6ee2948167004a 0x53201cc0410071 0x6ec2d6404180be 0x69e0b981a6829b)) (q (w 0x13ec1f4837902b5 0x13b42bd840d0272 0x12a40d9414d829a 0x4e4359814c82b7) (w 0x6ee0b48008829b 0x8f60d8824902b5 0x147a0a6c14d0a51 0x7341bb42498b02)))))) (q (q (q (q (q (w 0x12742b68249078a 0x5c4255812f025a 0x4be20884490346 0x7cc09786e7053d) (w 0x214004857b08d2 0xb5416682cf04d6 0x37a097c4ed0ace 0x43c01d80e1091a)) (q (w 0x4bc2d6837b000e 0xaa41ce814d0272 0x10240dc851a825f 0x137402e843a8373) (w 0x940f981b90a32 0x9ec13e845f057e 0x24255812d031a 0x126c042817102e6))) (q (q (w 0xb540ff82cd059e 0x142c2b3856d0af6 0x3dc0a6812f09da 0x1b042db40258552) (w 0x9609c812f004a 0x159c16a86d90599 0x961548025029a 0x1cda042c6bf0a05)) (q (w 0x1944092412f85aa 0x10f427680f503a2 0xd40f98085085a 0x11a414f82cf0076) (w 0xb3413580f70af6 0xaa42b682310012 0x53401282cd04ee 0x9609c86b3025e)))) (q (q (q (w 0x100201ac5d90449 0xb2a01bc03f006e 0xa7c18b826b05aa 0x108c20f846708f2) (w 0x26401f805d0186 0x146c0de8009007f 0x9409c83790a7a 0xfa042c2a9029a)) (q (w 0x14f401b851b037a 0x13b415480850012 0x94040814d004a 0x152c012c1390d66) (w 0xde412b8716806f 0x2162218178807f 0x43a07ac1ed0561 0x2be0f98007015e))) (q (q (w 0x43e0d882750bfd 0x1d403d81170099 0x4be1a68658809b 0x5361f983eb0aa5) (w 0x5e61f583ed0aa1 0x13420dcc0a70585 0x162c31841cd80aa 0x17427642258472)) (q (w 0x5360a685588493 0xcca13bc3eb0a95 0x152a13dc26101a6 0xe76285837787ee) (w 0x5ee0bd812b0509 0x151a142c1710805 0x14ca1d1c54b07e6 0x5e40a643b987ea))))) (q (q (q (q (w 0x142c1f8854c829b 0xf2e32084d68783 0x14821eac01d012d 0x3d400844018a3e) (w 0x46186837904a6 0xf3a0dbc40d036d 0x9c41e54253876a 0x8521e5c5230a2a)) (q (w 0x181416841f983f2 0x6942ae80c2883b 0xc42034423813a 0x10ee18c821b0e22) (w 0x1a7a1bdc37b0d29 0x1c01e444386de 0x34c2fc8334807b 0x118e07485ac8897))) (q (q (w 0xf32232c5550a15 0x11a434043cd86b2 0x120613882c688e7 0x121e28583fb0a8d) (w 0xd641ca832307a1 0xf3406f435987ce 0x142c1bb811d07ba 0x96412f83e2879b)) (q (w 0xd6406f8443063e 0x1194285837707ce 0x142c1fd8547079a 0x44c1bd425f8782) (w 0x19c0214113828a 0xe60f9860b0072 0x19f21acc2f10c99 0xaec1ce43778606)))) (q (q (q (w 0x4dc20443cd88ca 0xf8e02a84c887bb 0x121c23285b30739 0x97e12f83c1079a) (w 0xf421cec2310435 0xf061bc84430e76 0xf061e086690bb1 0xd021e6c30f0a35)) (q (w 0x14a20e7c1c3039e 0x10340614341861a 0x184a204c05d0af6 0x35c31f44438d5e) (w 0xc4c06a85d488cb 0x1624180823e890f 0x6600c808e847f 0xc62249c65b0861))) (q (q (w 0xae413d4245848a 0x1256301859504f7 0x8fa24cc2370635 0x117c2bd423f8192) (w 0x129e25383da8947 0x492254c28b0c75 0xb4228424b8496 0x1924050862b04fe)) (q (w 0x15ec20680c308e2 0x15a42b381cb013a 0xa8c15384568143 0xfbc174856884ff) (w 0x67c12f84aa895b 0x4dc09d8284895f 0x6a209bc1a50346 0x175412f413b8296))))))) (q (q (q (q (q (q (w 0xb2c36782cc850b 0x134e12f86128977 0x4f226cc2df09bd 0x4f612a830f0572) (w 0xc3c09e84b70659 0x17e4215413d84aa 0x4f609e81ef0573 0x4f609e81ed0571)) (q (w 0x10ac301827b0941 0x15dc15e41ef861e 0x141412f842d0956 0x7bc095825f0956) (w 0x71209ac04f026a 0x1d4113837d002e 0x17e410881350456 0x954187842b0c06))) (q (q (w 0x53407b4135827a 0x56421582bb061e 0x6a209ac593026a 0x81423a413d82fe) (w 0x5fe00d809282b3 0xcc20e2c0c90be5 0x83a0f7c3070192 0x774039420f8ab6)) (q (w 0x59c344835d035e 0x17bc066845880e7 0x12ac28541dd8602 0x9c4294421184be) (w 0xaf610486dc8573 0x14a196c3790a35 0x15ea123c533048e 0xae41d0433184be)))) (q (q (q (w 0x147430285028573 0x154c099851286bb 0x116618780328743 0x41422d80eb00e5) (w 0xdec06f407388b2 0x1166082806701c2 0xc0b3843901dd 0x1cc22c84398df2)) (q (w 0x59c21c407382ce 0x614319808e8873 0xd4c06140d981b2 0x364186842d0aee) (w 0x474011804f0732 0x60c0a2837b04be 0x41402085b70696 0xf9c0b386f90872))) (q (q (w 0xa4a011c0730006 0xa4a020c16701d6 0x4160b380d98dea 0x4cc019830d072d) (w 0x13b402e86a50186 0x11241ae850b0aee 0x13b412f8411085a 0x4140c480730306)) (q (w 0x362011c0230082 0x1060b380df0df2 0x60c039c5b70065 0xe9c164827881b3) (w 0x52c0b14105852e 0x27411284cf0267 0x14b4188852105d2 0x31e06381468297))))) (q (q (q (q (w 0x2820a5c14b09ca 0x13942ac82db0b6a 0x52c06380d909fe 0x16d406c84ff0ab2) (w 0xf9c24640a186aa 0x16d439b80a0818f 0x46421440a186aa 0x54427341198322)) (q (w 0x13c0a8414b8a02 0x12b20b1c3e7091a 0x13cc06884bd0472 0x52c0a081a902c6) (w 0x63c1f3848d009e 0x34437141638322 0x22422e84790876 0x135c06183e50822))) (q (q (w 0xfbc0a081a902c6 0xf9c246804f0296 0xf42044c191031e 0x18cc15080930e5a) (w 0xa4c1d483b50712 0x88c2e783990dd2 0xfbc044831100ca 0x123402780eb0296)) (q (w 0x6440c780e9023a 0x50406e80d907ce 0xc4404440658232 0xd54050818f0d8a) (w 0x14cc06c811900ca 0x22601980658b6e 0x14a050c24709d9 0x19427685330332)))) (q (q (q (w 0x8ec10e41198706 0x52e15d83d08283 0xdfc2d7806507d1 0x81411641638a36) (w 0xf7c1254185845e 0x63c2208436831f 0x90c06b80cf09f6 0x13b4029853309da)) (q (w 0x11942dc40cf82c6 0x151c1fc853282c7 0x63e067863f01ae 0x38414a80d50a65) (w 0x151c06783f9031e 0xdf416e86e4831f 0x15340c785bc8333 0x33e067854707da))) (q (q (w 0x33a0c7c2770a99 0x63c07b40cf8bc2 0x3bc1a28622831f 0x8962da80f6840b) (w 0x1482067c0cf0a35 0x222117c0f707d6 0x61c067c0cf079a 0x8940c180408473)) (q (w 0x10606780d90472 0x33c07b81870299 0x1042138041079a 0x362112c32d0083) (w 0x169c11283e9064a 0x4f60678183027a 0x10409e85e1045d 0x4f42f08522827b)))))) (q (q (q (q (q (w 0x4f606781870082 0x1bea112c183019d 0x36411280df02aa 0x10602080cf027a) (w 0x127a067c65b02fd 0x3a4276413d8552 0x5fe00b807682ab 0xd2112c0630bbd)) (q (w 0x22412f403586f2 0xfe188803e8113 0x97a117c3b3074d 0x6c40af416382c6) (w 0x8e617c867c82bf 0x912121c30d04c5 0xfe424c424587f2 0x961fa8024848f))) (q (q (w 0xe2057c311015d 0x34c09a403986fe 0x69e1fb81a6826b 0x107211ec3790479) (w 0xff41e1424b87f6 0x9de1fb849a84c7 0xa5e0cf825f0349 0xe2012c3bf0049)) (q (w 0xfcc11440398622 0xb261f884a68453 0xd6216dc3f90651 0xe8427642dd861a) (w 0x23605d808c85d3 0x151a05dc30d0da1 0x3da123c51b048e 0x782044c0890772)))) (q (q (q (w 0x152c04480f700ca 0xfac178854c80cb 0x152c032830d01ee 0x194186818e8113) (w 0x133c1f984ca831f 0x35606a80648653 0xc342c182590951 0x1b5c14a42438486)) (q (w 0x90c0b180df04b3 0x10410b8191065e 0x194186818f01ee 0x133a032c0d50112) (w 0x58a044c4d107d6 0x18ba0b1c0d50c42 0xdec276418f81aa 0x64404480570222))) (q (q (w 0x13c0b18041031e 0x15c1b384ec8113 0x58c0448329029a 0x13b202bc0d50082) (w 0x10410b81d106c6 0x744276848d01aa 0xf9c0278041042e 0x35409d805701ee)) (q (w 0x175202bc0410492 0x22606a862f01aa 0x60c06f860f04b1 0x149a07bc08901aa) (w 0x35414a413b84ba 0x51a090c1210112 0x4ec295414781aa 0x117420686a10986))))) (q (q (q (q (w 0x137209dc3e50af6 0x117427084b904ba 0x10407583e50276 0x194044817900ae) (w 0x18fc09084ed028e 0x18fc264405781aa 0x35427d83510e42 0xe8c020806501ee)) (q (w 0xa3c39041218112 0x1040c9814d09a2 0x15c07b808900ca 0x183c06540578242) (w 0x15e06a812100ae 0x15c032c4270a75 0x2260c883ed07f2 0x492065c42700ad))) (q (q (w 0x10f407084ed09d6 0x85c30b870b08c2 0x3441fc80df0082 0x19140d440d58196) (w 0x22604480d501ef 0x15c21380e70a61 0x64404480df07f2 0xfb41fc805700ca)) (q (w 0x35c0e8826680cb 0x732044c041042e 0x37a06ac53b01ae 0x34426240898112) (w 0x644044804100aa 0x3da044c04101aa 0xfb41fc8089050a 0x85c1c0406580ca)))) (q (q (q (w 0x1942a340898082 0x15ec20681e880cb 0x13b402984db09ee 0x61c065819300ca) (w 0x282068c3550082 0x3a40dd40a18196 0x3ac06882930142 0x972050c0a100ae)) (q (w 0x32c29940d58946 0x3de251870881af 0x19406b82170d86 0x106264804100aa) (w 0x76c06580d90111 0x35e09980408113 0x22406b815301dd 0x28400180d10082))) (q (q (w 0x10407581e08083 0x602020c0cb00ca 0x19602b80410706 0x19429983ef00a5) (w 0x13b408c86b280a7 0x15c213804100a6 0x14cc0b685288083 0xcf2029c54d0992)) (q (w 0x118a02bc51b037a 0x124415c40238046 0x2261bf871480cb 0x286161846d0185) (w 0x32e28a80a709e5 0x34629480a709f5 0x35e38184350185 0x146a06cc3e70225)))))))) (q (q (q (q (q (q (q (w 0x151a077c09b0d16 0xb6c2a8411380d2 0x48608e86248233 0x1bfa099c0eb0065) (w 0x4fc255413b80aa 0xe6407d8394828f 0x17428e414d87ce 0x58e09884c282a7)) (q (w 0x5b6167828d05a5 0x14720bcc1f305f5 0x8404a41818336 0x64611b84fc831f) (w 0x33c00d808d0129 0x2361a1833c8037 0x1c420cdc4ef0955 0x6ee18b831b046a))) (q (q (w 0xf6c346810d0805 0x7360d281a301e2 0x772085c1cb0215 0x7e20e5c30504c2) (w 0x96c2f7804b061e 0x17e40c7859483b7 0x1a0c288418f8606 0x8ec12f850d0a12)) (q (w 0x77628684bf0a06 0x5041a180150359 0x105422e80f900de 0x5609f823b0b9a) (w 0x1be18e83210129 0x115c0d3817107b9 0x13842a881a30846 0x4ac21184de81f3)))) (q (q (q (w 0x18ac0f280f90736 0x16c400a844904da 0x1084212841f0142 0x13240e3863100aa) (w 0xc7418f82d507ce 0xc1c1a080a704be 0xf34037801f03be 0x1bc18e81df07a2)) (q (w 0x56285859509f6 0x542ca80210c9d 0x121c06f401580de 0x540c7830d061e) (w 0xd4421a40158642 0x9440bd81a4803f 0x86216840f089e 0x84276805d04a1))) (q (q (w 0xf9c1e6850b09f6 0x7e186801f04be 0xf9c027805d0bb9 0x1be2f1844a8043) (w 0x7a07cc2650895 0x10fc133401f8082 0x5ee0c9801e8283 0x83410980f300f9)) (q (w 0x1f407c837280fb 0x7c0ca80c9002a 0xec10a407d803a 0x178c02581db00ea) (w 0xc3403e862d00de 0x7400f80c9002a 0x122c0d281dc8077 0x1c412f84110892))))) (q (q (q (q (w 0x13e42bf85268097 0x97c2bd80d5081a 0x804261406f80aa 0x97c03784bd00e3) (w 0x14ac09d84ca80df 0x39c12f806f09fa 0x1be0bd830d079a 0xcd40a6836d0bf1)) (q (w 0x1f600f80c9002a 0x38c27681b70af5 0x97c02a80f7039e 0x35626483910462) (w 0x32e27980cb0c31 0x1f415b862d01aa 0xf9c06f803b00de 0x5ec12f830d061e))) (q (q (w 0x32a01dc01f032a 0x504294406f84be 0x32e12f857b081a 0x87410d827d0c71) (w 0x12f403e8055056e 0xc3c03780cb09ea 0x97c186857b08be 0x5433e80f902f6)) (q (w 0x8c403e406f8076 0x7c0ca80df00de 0x20403f80be80df 0x176c2f8821302d6) (w 0x7c06480150776 0x9a201dc03b00de 0xacc045833507aa 0xc3c01d81af0362)))) (q (q (q (w 0x1bc00f80c9002a 0xee00f819501be 0x1be06f82bb0159 0x7e00f81950076) (w 0x13b200ec01d011d 0xee07080e70096 0xdcc0d88633003a 0x63406f83250bea)) (q (w 0xc3c0378015003e 0xee187803a803b 0x96c2f8829907a9 0xec06983350bc6) (w 0x5403780df003a 0x12e200ec01f030e 0x12ac350813102ae 0x8c402e857b081a))) (q (q (w 0x39c276805d01ee 0xc3c28d825f01c2 0x3e4398403b8a16 0xec28284ab01c2) (w 0x61c0c680df04be 0x7433e830d003e 0x7c0b3806f002a 0x58200ac01f0316)) (q (w 0x14e200ec11700ea 0xc5a00fc5210232 0x6940d183190216 0x107c20d844908f2) (w 0xa9c173403b8842 0x15b2025c3190c6a 0x9ec2f6406f8552 0x1f6020850a80eb)))))) (q (q (q (q (q (w 0x154429a81f107a5 0x3a408984ec80ff 0x23e18885e08103 0x1c7a032c0650c25) (w 0x10b403e84ef04be 0x1784020825f01d2 0xc3c0748032815b 0x97c24d40ad815a)) (q (w 0x95c009822c817f 0xcc056837900c6 0x8fc0ac804c8197 0x32c18780d3088e) (w 0x5c031800304ae 0x4d403d404d815a 0x572065c25501a6 0x5c03d801d01e6))) (q (q (w 0x1f200ec04100c6 0x17aa03dc25f0e56 0x5c0658033057a 0x45403b811b00c6) (w 0x5c026801d018a 0x1fa00ec0ad00c6 0x32c00e823100d2 0x18c03e8017009a)) (q (w 0x7607484ed015a 0x24c062838d079d 0xcc2b9404d812a 0x18c02682bb056a) (w 0xc23180ad002e 0xa4a00bc01d0026 0x37c00b83790316 0x7407280ed02ce)))) (q (q (q (w 0x7631b854c802f 0x4ac2f3806302fd 0x33c05e8094809b 0x196c0d9830b03be) (w 0xf3c14c81b280ff 0x61432d809303ae 0x3c0748033040a 0x3400980e501da)) (q (w 0x82c1658052801b 0x8840eb85750366 0x72007c4ed0462 0x824276807d009a) (w 0xa4c1da800f0bd6 0xde436483a50332 0x5c072800d01da 0x4e074803300fa))) (q (q (w 0xf4400d807f0599 0x4c32d81b303ee 0xa4c1da800f0bd6 0xde436483a50332) (w 0xcc07680e5001a 0x5c001800500fa 0x81c184400d81d2 0x17ac199832b0192)) (q (w 0x5ac1178675049a 0x1c6c15d8339074a 0x3e18780ed000a 0x17aa009c0e909dd) (w 0x84200dc32b01ea 0xf64174401d8082 0x12941e783a90b5e 0x74020825f0822))))) (q (q (q (q (w 0x5c00782f105aa 0x5c00782ef0562 0x5c007830f0036 0x6c12a80128037) (w 0xbb2009c07d003a 0x442f283c100d6 0x5c007801306f2 0x1252006c00d01da)) (q (w 0xe1c164400f802a 0x142a008c6370ad2 0x11f2009c4c9027e 0x5e1c28387055e) (w 0x83a00dc30d0065 0x34c301842b026a 0x4341b4401d861e 0x14e1e4827e809b))) (q (q (w 0x1ae16d823708f5 0x1fe07480eb0049 0x712049c19f017d 0x4fc31b4095860e) (w 0xb5c16c85a4815b 0x133c02a8520817b 0x33e020825e817f 0x972069c2f10e39)) (q (w 0x12ac28640d580aa 0x33c30c40e3819e 0x5cc1b2838a81cb 0x3ce06781a102e2) (w 0x1b404384130089 0x1a34136810d004e 0x12ac05c80b707b6 0x106422482df0c82)))) (q (q (q (w 0x184c2d88411094a 0x27c2bd840d0d42 0x7941624027819e 0x153416f809f004e) (w 0x184c2d884df0a52 0x54186850b019e 0x1022013c30f0a36 0x1242794045819e)) (q (w 0x12602285230a2a 0x8c41e583e30e11 0x15ec22f84d30b62 0x33c00a830f061a) (w 0x2e005809680db 0x140a043c0c701bd 0x74438484c10e4e 0x22c005808709da))) (q (q (w 0x16442bd845f00da 0x8c41f385490676 0xc3c36d81eb035e 0x33c19381a90646) (w 0xf42005c32304a6 0x1b6c00583230726 0x3b4054400b861e 0x189c0ec83270646)) (q (w 0x2c15b814b03b2 0xef414c80908017 0xc8c38d8327002a 0x1c6c1da85e280db) (w 0x9a005c06d0016 0x15ea036c1890306 0x2b42954087819e 0x246282852f0986))))))) (q (q (q (q (q (q (w 0x244067805508a5 0x13241e6830d002a 0x168c14a4091856e 0xc9c04882b70352) (w 0x25e06787208123 0x10442248719026d 0x33c04b80a70a5a 0x2c03880410a16)) (q (w 0x4da038c0cf061a 0x1bfc224805107fe 0x148426085030822 0x2c02080710a2a) (w 0x1c6067830f061a 0x117c10e86390435 0x13d425e857b00aa 0x8c4187807109e6))) (q (q (w 0x33c048827d061a 0x137a048c18900e3 0x27c050409788d6 0xeac05f84e50dda) (w 0xc341878091012e 0x2462a482710016 0x132402a86f501ed 0x24406783cd0462)) (q (w 0x1c202ac0150a9a 0x33c0a3407182ce 0xc3402a85288123 0x156020850b00e2) (w 0xd0c0e786eb0a8d 0x994005830f07ce 0x121419e407180aa 0xf3429e84b1037a)))) (q (q (q (w 0x73a038c0cf00e2 0xc3c1f3807106c2 0x15413282610016 0x39c03680de8017) (w 0x13ea005c00b066e 0x2c02ac0cf0402 0x1522005c30d0a52 0x33c18d406d874e)) (q (w 0x25e067831680e3 0xf12050c3b70a91 0x9d42a440a9819e 0x2e606783d6816f) (w 0x152205fc0cf0631 0x33c2b340c782d2 0x3b60af854881cf 0x104207ac0cf091d))) (q (q (w 0x33c1e340f7819e 0x42e067842c81f3 0xf9208ac0cf0961 0x33c1d84117819e) (w 0x4d6067817c8233 0x12d209dc2790a91 0xe7c2fa4141819e 0x5363498548828f)) (q (w 0xa4a0abc0cf0ad9 0x33c2b44159873e 0x57e2b8854882bb 0x15220b0c0cf0df9) (w 0x33c20541678862 0x5ae06782e282d3 0x4e20bdc3750a91 0xe7c11c4139819e))))) (q (q (q (q (w 0xde067803682fb 0x1522057c39f015d 0xe7c200410f821e 0x60e1cf837682ff) (w 0xb720c2c0cf0e3d 0x13342a44187873e 0x63e3338548831b 0x108a0c9c4930a91)) (q (w 0x33c09b4199819e 0x67e06786cc826f 0x1e20d0c0cf0e71 0x4142a44079819e) (w 0x68e0678442820b 0x15220b6c39f02d9 0x33c0cd41218242 0x69606786fe8337))) (q (q (w 0x12a0d3c0cf0375 0x33c01d404b819e 0x6a606781cc8077 0x420d6c0cf0e4d) (w 0x33c0324011819e 0x6be067872880cb 0x180a037c0cf00dd 0xaa4296407580ea)) (q (w 0x90414440cf8a4a 0x30c01684808363 0x72405e83ff014a 0x11c420683d301ce) (w 0x9ac036402d810e 0x6de2bb810a8367 0x112044c1030111 0xdb410c409f813e)))) (q (q (q (w 0x1644097865c8207 0x1842ba8226825f 0x716127819a8377 0x91424181af00f9) (w 0x4ea0d7c2cf05aa 0x4ee2378337029a 0x30a0a6c0c70011 0x131a052c05b014a)) (q (w 0xcd20e3c5190c62 0x20c05841cd85e6 0xd6c1804083859e 0x9c15d83d1066a) (w 0x39c17f85528163 0x3dc23c807108ee 0x73e070803280e3 0x131429d80ad0a69))) (q (q (w 0x1c603880ad8a0e 0x1bec01380c90161 0x2c15d83d101f6 0xcdc0824027839e) (w 0x1142058c46f0242 0xb0416380290792 0xaac15281e702c2 0x103c19f402984e2)) (q (w 0x840a840fb8216 0x4d4206812b01fa 0x8604e8087095e 0x4d4206812302a1) (w 0x138427e808701c6 0x3f607284fc81c7 0x3f203ac30d00e9 0x6b427640fd8d6e)))))) (q (q (q (q (q (w 0x48e0a984ec820b 0x720a9c01503dd 0x5404a401d86f2 0x73e00a85b2812b) (w 0x137c26481310331 0x66628584ed09f6 0x1cbc02081bf02f2 0xb4c05b8035007e)) (q (w 0x1ab4033804f0622 0x5420bcc1f306f2 0x6de27884d5036e 0x16620dfc1ad0971) (w 0x5e40e9819905fa 0xd4356804f00ce 0xc01f83790bb2 0xb4c05b872f0082))) (q (q (w 0xd618881f3059e 0x10c01c810700ed 0x15d40dd804703aa 0x4e201cc1f300c2) (w 0xdf41d280ad0d92 0xbf402080350d5a 0xb4c05b8039059e 0xfe188872f03e6)) (q (w 0xe401f80670335 0x2dc03e80350e5e 0xe618881f305a6 0x13c01fc0670331) (w 0x10a023c72f0082 0x1040cb81110236 0x11a021c1f30e5e 0xe601c804300c2)))) (q (q (q (w 0x151c26481af0a65 0x13b418881f300c2 0x1ab42cd82268087 0xe433284550086) (w 0xc440f980350006 0x75406581c4806b 0x934356822706fe 0x1f42f682d3016e)) (q (w 0x7cc167803505e2 0x18401f40398622 0xd41798039009e 0x1cbc02081f3059e) (w 0x39427d40358622 0xd601a872f0132 0x1041bf807b0079 0x23c03480e28073))) (q (q (w 0x10401c84ed0132 0x1041c7403980fa 0x1c188816c807b 0xe4003c03503e6) (w 0xe405580068073 0xbaa003c035015e 0x18d41e482a70546 0x11e408b845d02ba)) (q (w 0x8c00d403581ee 0x143406a84be8037 0x112412540238a12 0x29c072403981ee) (w 0x191c1d481b2807f 0xa8c0f34043893e 0x50413880f5054e 0x6f40b04047837a))))) (q (q (q (q (w 0x86c0fe815c80c3 0x19e043845f0466 0x22034c4d90ded 0xa743214077800e) (w 0x6e4238808480f7 0xb42394085814e 0x50c038402d8d36 0x6ac1394071828a)) (q (w 0x11741e482e1046a 0x45c073815708ce 0xc4030408f822a 0x191c059805b0186) (w 0x119c22e83c9046a 0x45c07381570aee 0x2ae0de810b022a 0x10ca056c3ff026d))) (q (q (w 0x13a4345823703fa 0x2ce099853c815f 0x6f4385858d0679 0xd0c06c40cb87ce) (w 0x6f4065833d009e 0x2cc28d80d9828a 0x21c22f803300e6 0x212071c115090a)) (q (w 0x196a042c5290136 0x21436083c10206 0x51427d852904e2 0x4cc01983e700e6) (w 0x21629980e30622 0x62c08e801b0d4d 0x6e01980730626 0x40409482230339)))) (q (q (q (w 0xf9c00d8073028a 0x6e09980850066 0x21628c82db0a7d 0x38e04280ab0a35) (w 0x8426e819502b1 0x142428c84f90a86 0x1ec029868a8043 0x148411b829d00a7)) (q (w 0x117c07b847903e2 0x15a07ac2a9010e 0x15e07a83d10686 0x121415082a90042) (w 0x91c099801b022a 0x1cc00d80f708f2 0x8dc03d804a8043 0x142428c808509ba))) (q (q (w 0x21c22f80f708f2 0xf4414e808c80f7 0x12141508056811b 0xd2c03d80e3022a) (w 0x842a3807301ba 0x195a010c1330036 0x45424282a1011a 0x142a02bc1330a7a)) (q (w 0xb61888529005a 0x152c37483a900c9 0xc440198057005a 0x6e299801b0042) (w 0x4ac1cc811d0de9 0x13b41f3805d024a 0xcd2010c10b087a 0xc0406480a90542)))))))))) (q (q (w 0xc341e5817f0a42 0x8418780150016 0x3dc043849d08e2 0x4bc07581c30686) (w 0x5400583e7069e 0x2e358801b061e 0x8618680550a51 0x3642db402d8036)) (w 0x21c22f853d00af 0x1ce0058115090a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3285002),(3,14698537099),(5,1085494518756147315),(6,16711803015),(7,16980385937),(8,563012082338594881),(9,105562780868657),(10,16980386015),(11,2535600817008984088950525611352104),(12,92919471177863),(13,123160269160563),(14,132506252337297),(15,9150666047629634240600),(16,15101321402),(17,100954161410910393748545600),(18,1035949969079476321),(19,16711934121),(20,856755456956051001594893426758),(22,122608432922739),(25,15034212526),(26,307038449514674227605785813020),(27,1117019166324342881),(28,15503073345),(29,10588867998055034757146),(30,925743),(31,745531),(32,193),(33,7627032830268672713277070407041103),(34,5301985306),(35,517970588506742863),(36,76170370343981557553160218),(37,15054128484547511722013),(38,4132561606655254863912),(41,871610737132246593820921815110),(42,1523803),(43,108211184366040666604363855),(48,56630151036942),(50,14630682739),(51,53331616178190),(52,702630269467648091),(53,1504264404458921998),(54,134155586912370),(55,8120967248),(56,5111721883151362313152809543622744),(57,8892335051809768759375),(58,15101288593),(59,120410415972486),(60,68725987041339),(62,64),(63,122057535725665),(64,16107233345),(65,67103500542403732950974602),(66,8855473096551423549528),(67,428),(68,932341891634405515),(71,37783138157504615271751750),(72,7583834129),(73,532536),(74,139103322054813),(75,193520556802136),(77,138553095626845),(79,50033081049117),(80,139104664330354),(82,157236270325771),(84,1693419988130267224),(85,517970588506718287),(86,1441218405574254602),(87,106397795060091994606616655),(88,9335174024063052259442),(89,15034212454),(91,120410819158130),(92,208915598835820),(93,8892344074405139906772),(94,1747449987975569480),(95,193520556802128),(99,1204338),(101,886466022326605141372704514062),(103,1117015867520663641),(104,14631256091),(105,1139534415481421978),(106,1504264404861575185),(107,1288149352678916110),(108,886466022326605140827646517327),(109,222104838832168),(114,483354),(115,6510313560),(118,1139542662221308018),(119,12987642854858214482017),(121,63145794518837056316774199828863787056),(123,413),(124,66528238829624),(125,483357),(126,131953878859888),(130,11677474833),(133,432),(135,8191345281055881543794),(137,16106659887),(138,420),(139,424),(140,931043344219167655751412547668),(143,157233317101585),(144,1139547609687761010),(145,1080977171944439823),(153,15503982815),(154,3959767066),(156,1117024664420073569),(157,9335174024062717075570),(158,13872496542763753201761),(160,517970588104065103),(163,9335169523761758806131),(164,11879702673),(165,16712007905),(166,9262121074),(167,1585333595798102089),(168,157234122432526),(169,139103322112157),(170,1105966),(171,6510280784),(172,1135044011403034739),(173,626472622171621152805172674760),(175,139104932921458),(177,8043428983966091583535),(179,139104932790386),(180,53332488708155),(181,37481165033591828967596120),(182,8191340768106445422707),(187,68723839295530),(189,1139547611030405234),(190,9335169526510470668403),(192,1080990368231456839),(193,9335169526510873321587),(194,29058670640),(195,76472860111863345051172979),(198,9335174021863693779058),(199,76473745654662473360932978),(200,8855274878243026100282),(201,139104932692082),(207,6107144206),(208,193522167455836),(209,7785570386),(210,6107389966),(211,15054128499941815550031),(212,14316384944987262648385),(214,4362461201),(216,34155733450810477121011761),(219,864793393506025486),(223,702640711069458460),(227,10552573551335520911386),(229,9187491980680044454033),(230,8302021240248908120221),(231,1139547611097473240),(274,8892330556458223673479),(276,544997684231733304),(286,76473708761179823164465352),(287,132506252460189),(305,563016480385105985),(307,1384494),(311,1117015865373171770),(315,8120705080),(319,224306882355276),(328,927843781712404495),(331,21475369008),(360,1892398),(365,62128917250127),(373,37480131907821365445066780),(378,139103053766856),(379,16175054894),(408,3506368),(420,7626495532557135621407211329585192),(421,12550733981),(424,119857236893723),(431,74962293218737005958660296),(436,4132561606655254822952),(437,7464233779847732961745848897241160),(440,8781442908838706659467),(455,12885827631),(462,1504317179809054734),(486,15101321294),(496,25390246441301327309316143),(511,3186698),(514,3317770),(515,3350538),(518,3514655),(519,3547451),(523,1013430323420307610),(535,3186987),(542,3547439),(543,1288079526509109295),(546,1504258905692782639),(550,2398342470550847610907),(551,3547457),(555,224306009833544),(558,3481935),(559,3514703),(564,3514711),(568,3514715),(571,68725987041368),(575,3514721),(578,3449191),(580,222659225526348),(591,13872496542763753201752),(599,532528),(601,16175128798),(605,67103500542408130997485714),(617,3408064),(687,1612355194636263494),(689,1035947773545725979),(699,3547423),(703,157236270161934),(707,27448008731),(719,3416445),(724,8191340772507981660298),(725,14899863727),(727,15101190319),(731,1433772),(736,8892344075504718160017),(740,1035930179346415643),(741,27179474959),(751,8892330556458223648903),(753,123709286916241),(759,1013431975707648145),(764,15101272268),(768,175930249584696),(792,157235464585233),(795,8389140528),(797,8302025745497937526988),(800,1558314196654506013),(803,1540287703315791951),(805,999920078253408331),(811,16643792985),(815,49483124137994),(824,1441220608355999797),(831,130306356682952),(837,1585329197751697487),(839,1747432393037717551),(840,1819489987075645487),(849,71939277558301698171216007),(850,238047489024014),(857,16175055023),(858,927843788289327131),(859,1080966175620202523),(860,100954161410918088182415374),(861,927847080649941007),(891,68727597850716),(897,1288149350664855566),(898,10469466139),(899,21073461307),(901,1504258905759932430),(919,1532018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x174352812b0195 0x12141e6807309da 0x21c085811508be 0x2e00d800b0a7a) (w 0x9c4320818909bd 0x11c42db830d0a52 0x6c00a854d010e 0xe3c2764015805a)) (q (w 0x1040058547002a 0x56044814c8017 0x38406f814501d2 0x1e40b5401b8016) (w 0x51400a402d8552 0x151c23b816a802b 0x13d427c84ff04de 0xfc039c00b09ee))) (q (q (w 0x3ca03dc0330036 0x5bc14382410362 0x1bc0d0816b0452 0x14b4067852b027a) (w 0x127403d85250a4e 0x167c22484790916 0x4cc00d84d301ee 0x1ee019800b0626)) (q (w 0x1432046c2a902d5 0x14142848511005a 0x6c039807b0a0e 0x2c18981330066) (w 0x3400a80328037 0x56005802701be 0x224203827f00e1 0x31c09a80090056)))) (q (q (q (w 0xb5416c8121034a 0x37c006803302d2 0x6c27d80a7004e 0x42006c00b0626) (w 0x14ac058852f0136 0x37c00a80550a4a 0xc4c099801b004e 0x3428240118016)) (q (w 0x3602080110a0e 0x34008c00b0e5d 0x23c07d82ea801b 0x53c11984fd0502) (w 0x55c07382db0c8e 0x6f402b8657003e 0x11fc234845f057e 0xc4408a8485010e))) (q (q (w 0xcc00580b3001a 0x14cc00683110a36 0x5240708370802b 0x23a00dc3e700be) (w 0xd0c2a683d10542 0x37c06c833d02f6 0xcc05981bd01c2 0x21c22f800b057e)) (q (w 0x4cc0068115090a 0x34188851b002a 0x37c06c8534802b 0x117c24280e101aa) (w 0x6c0438115098a 0x5429885170012 0xcc00580c701d2 0x44099800d0622))))) (q (q (q (q (w 0x12cc005c0110042 0x4600586b2801b 0x151a00ac00f0979 0x130200dc039001a) (w 0x6c285401f801e 0x8cc17280be8043 0xae13f81a6804f 0xa5a016c00b07d1)) (q (w 0x37a019c0c3089a 0x178c26440198032 0x20c0f685f88073 0x55202ac00b000e) (w 0x146c2a58025087e 0x21c20685290a66 0x15e27d80210016 0xbdc28d87050089))) (q (q (w 0xda02fc00b09f6 0x26416781f50006 0x14cc28d800b008a 0x17c17e801109da) (w 0xde010805702fa 0x7dc115823100dd 0xc1bc85df047a 0x58c25740578016)) (q (w 0x15c02780630afe 0x3a42768331081a 0xdc010854b004a 0x15e299800b09f6) (w 0x12ec062808b0031 0xaa41b7829f04d6 0x56c17a835f036a 0x95c0318225045a)))) (q (q (q (w 0x3a427681ad0992 0x11a41bc8025000a 0x152c010800b010e 0x16299803700ae) (w 0x1a2c0a782ad06d5 0x4e200cc23705b6 0x14cc0058021000a 0xde02680b8800b)) (q (w 0xda026c0050a99 0x1294172817102e6 0x3dc31b82630126 0x1342a583ab0706) (w 0x2e400b8546806f 0x3c42a583ab0ce2 0x12942a686370c02 0x1401b80f70892))) (q (q (w 0x3c25c40058a66 0xde00585c0802f 0x136085840f0e0d 0x2c00284fb047e) (w 0x12bc09f801480af 0x138409f8016802b 0x51a00bc4af01f6 0x54c19782b30cfe)) (q (w 0x5c18380c9012a 0x2c02b800509f6 0x2c11f40058a9a 0x36c24480a8802f) (w 0x17e086853f070a 0xda424f82830691 0x5c4078849d00be 0x43437b82030126)))))) (q (q (q (q (q (w 0xeac07b84a50172 0x8402b86370a96 0x1a8a002c50b000a 0xa7c27981b506f2) (w 0xb3c13581e3088a 0xb5411884bd059a 0x13b404b8157035a 0x13e401286b30552)) (q (w 0x11a422f80f708f2 0x8427f800b010e 0x191c02a84f280af 0x9ac05b80bb0542) (w 0x13dc00b80d305e2 0x11a427c800500ae 0x5aa02ac021010e 0x15e27f831504de))) (q (q (w 0x13f402b801509ed 0x8428084f900aa 0x442764015800a 0x15e005807e80ab) (w 0x3e40b8803309da 0xa7c0e482eb050e 0x7fc06082cd04d6 0xaa403781a105aa)) (q (w 0x11e4224809d057e 0x21c234840d01ee 0x34404c80150a96 0x32420b40338016) (w 0xcc04c87050a66 0x560688099002a 0x13da019c0c100c1 0x46400e8347017a)))) (q (q (q (w 0xffc14084970536 0x78c16282c70002 0x12f41bc82570456 0x127408f829100b2) (w 0x30c027847101ee 0xbdc0058087081a 0x13fa000c00b09f2 0x13da00cc4f90032)) (q (w 0x18c425e8019001e 0x6627e850109e6 0x16bc00781050979 0x13e400c808d09ee) (w 0x3dc24584790a02 0x427e8087081a 0x5400284ff09ea 0x3c26340018042))) (q (q (w 0x14405640198a62 0x540728000803b 0x7600e801e8003 0x5c400fc691095d) (w 0x148406185cb04ee 0x13b40438045081a 0x56a028c00b0d66 0x1b400480a10bbe)) (q (w 0x2202cc00b06f2 0x16405b815b0382 0x13c2648257045a 0x21c20680c3023e) (w 0x1c1bc8337018e 0x2c35984ed00a2 0xa8401c832a800f 0x2c31880190c8e))))) (q (q (q (q (w 0x2140b581228013 0x157a01cc2a900ae 0x145c29a8531037a 0x10c2f784ca809f) (w 0x9ac14d863b0976 0xcdc31880090032 0x7400580ed05e2 0x31c2a58039009e)) (q (w 0x11a407b849d0892 0x10340618115090a 0x1da004c007010e 0x1c00480c70102) (w 0x5400280210a9a 0xb540d440018002 0x78c01882cf07fe 0x3dc25284490066))) (q (q (w 0x7a002c00b0132 0x3dc22486710b96 0x7ec018865e800f 0x36a004c70b043e) (w 0x3c420281770212 0x28c04981710c6e 0x39400084fb0a96 0xec061400189f6)) (q (w 0x6000850a802b 0x117c0a081bd0051 0x13ca00cc08708e2 0x11c279401d8322) (w 0x59a00fc03f09f2 0x13ec03c854d0276 0x14a4000801b003e 0x54270401f8a66)))) (q (q (q (w 0x8616a82fd0d6e 0x154c01385870055 0x13742e480148053 0xc613f80e6802b) (w 0x18429e403385aa 0x101c01982cf03c6 0x11403380990146 0x13ec35984ed00ba)) (q (w 0xac2a240398016 0xee06080e48057 0x18201fc27f0155 0xac16a80438c96) (w 0xe400f402b8062 0xbf400a40318036 0x117c035401585aa 0x14fc01d8039810e))) (q (q (w 0x30c2c3803e808f 0x13e043840d00ce 0xfc05a82330069 0xd2028c1bd01fa) (w 0x11e402882370096 0xfa01ac1bd01ee 0x16c2038035004e 0x11c07b8479009e)) (q (w 0x7c15f803109f6 0xb6a013c51b0036 0x13f400e81bd00a6 0x117c07b847909f2) (w 0x84167401d810e 0x1ae404c802903c6 0x3dc23c80390186 0x2c043845f081a))))))) (q (q (q (q (q (q (w 0x6c00e803b0043 0x64a008c01f0022 0x14167850105f2 0x18402281e30132) (w 0x16005805d09f2 0x43c0c7835702bd 0x10a00ac00b002a 0x8403380150066)) (q (w 0x2642c3802b0016 0x3dc022806708f2 0x13b4005805d000a 0x9c00d80010022) (w 0x16299851b003e 0xcaa008c28101cd 0x2c2d440158016 0x7600580248037))) (q (q (w 0x5b200fc00b0b55 0x2c0e540218016 0x7e00f84ec8017 0x2005c0cd0015) (w 0xc1c01b40258082 0x15340098636804f 0x1f4089801e8027 0xa41bc802c8053)) (q (w 0x104002850a8053 0x1d4011402b8052 0x8e01480410a06 0xb604880750979) (w 0x1322018c00b0099 0xc4019c51b01aa 0x45c22e8023005a 0x8e01580250052)))) (q (q (q (w 0x142403a8091098d 0x8e01580410046 0x35425e800f02b1 0xa408b845d09e6) (w 0x2c1a880e4801f 0x8c012802d8056 0x117401480328063 0x3c0188033822e)) (q (w 0x71a007c0250056 0x3c27c8563005a 0xa408585770046 0xaa007c547004a) (w 0x14f4019802380ea 0xaec06481cc8063 0x87431882310d6e 0x8c22e85770996))) (q (q (w 0x60401d81170216 0xc427e851d0002 0x6014802b0082 0x3b40c64023805a) (w 0x9401184fa805b 0x10403e802d0026 0xac01283370002 0xf41688547001e)) (q (w 0x3e02a80018a8e 0x1601480410009 0x9fc22b80110c8d 0x28c3858407046a) (w 0x114033845d08d2 0x1aec2848117010e 0x1427885030a0e 0x6da002c0290082))))) (q (q (q (q (w 0x4601480410d76 0xa4425e807501ad 0x4e00080170052 0x1ad426080750091) (w 0x8e00080170052 0x5443818075037d 0x4c4009802300ba 0x73c08584af0aee)) (q (w 0x1400b82bb0022 0x160008025001e 0x141a6814b0055 0x5d4000c0250002) (w 0x1cbc000400581fe 0x460c58000801f 0x2009c34b0001 0x2bc29e400182ca))) (q (q (w 0xafc29985470a36 0x45c22e80f708f2 0x440ac4017803e 0x15400b402381be) (w 0x99c00880de802f 0x3dc23c80ee8023 0x7c00b85470022 0x14f4203803e802f)) (q (w 0x15400b401f814a 0x1a42a640178a66 0x4fc03a84c8804b 0x10400b850b095e) (w 0x4c01240178a8e 0x44294800f04ce 0x3a008c0170a96 0x15400882670046)))) (q (q (q (w 0x4e00c85288023 0x42a008c2d10021 0x4200bc05d0d4a 0x3400cc547007a) (w 0x6f400f8008801b 0x1034299853d00ce 0x174022808708be 0x67c26f401f8a36)) (q (w 0x13240de800b0012 0x174022808708be 0x5c098853d0022 0x7c28d801100fa) (w 0x49a004c011001a 0xeb41f04005800a 0x68c00b800b875e 0x53c001801b04d6))) (q (q (w 0x21c23f801d00ce 0x14cc022809900ba 0x2c03240038a96 0x11fc033814f030a) (w 0x14cc085805d010e 0x52001c54b0006 0x8414581e3073a 0x60c06982f1030e)) (q (w 0x131c01384dc8017 0x4c29381ad013e 0x117c00080030016 0x11404c805d010e) (w 0x146c2a680110a96 0x1f4004800d0032 0x1a3c21780048003 0xe21e8185025a)))))) (q (w 0x30c001802f024d 0x19c421e8087081a 0x152c001c10b089e 0x1c001400580ba) (w 0x1f400080050a42 0x3c01480110012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h11 h16 h31 h53 h55 h59 h61 h79 h92 h94 h95 h107 h117 h123 h125 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u12 := (R u43 (R u15 (R u11 Z519 11) 15) 43)
  have u9 := (R u43 (R u15 (R u11 Z525 11) 15) 43)
  have u3 := (R u43 (R u15 (R u11 Z530 11) 15) 43)
  have u27 := (R u43 (R u15 (R u11 Z531 11) 15) 43)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u76 := (R (R (R Z3935 u12 12) u53 53) u117 117)
  have u91 := (R (R (R Z4045 u27 27) u53 53) u117 117)
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u19 := (R u83 Z917 83)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u94 (R u89 (R u82 Z1319 82) 89) 94)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R u34 Z1918 34),Z3318,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u89 (R u65 Z449 65) 89),(R u34 Z2122 34),Z3763,(R u89 (R u65 Z449 65) 89)⟩,⟨Z1051,Z2368,Z4064,Z1051⟩,⟨(R u94 (R u89 Z1479 89) 94),(R Z2855 u117 117),(R u94 (R u89 Z1479 89) 94),(R u94 (R u89 Z1479 89) 94)⟩⟩,⟨⟨(R u76 Z187 76),Z1987,Z3462,(R u76 Z187 76)⟩,⟨Z628,Z2223,Z3861,Z628⟩,⟨Z1129,Z2465,Z4112,Z1129⟩,⟨(R (R Z1628 u30 30) u31 31),(R (R (R Z2935 u25 25) u59 59) u61 61),(R (R Z1628 u30 30) u31 31),(R (R Z1628 u30 30) u31 31)⟩⟩,⟨⟨(R u65 Z239 65),Z2028,Z3591,(R u65 Z239 65)⟩,⟨(R u15 (R u11 Z735 11) 15),(R (R Z2297 u47 47) u61 61),Z3906,(R u15 (R u11 Z735 11) 15)⟩,⟨Z1210,(R Z2641 u123 123),Z4155,Z1210⟩,⟨Z1779,Z3086,Z1779,Z1779⟩⟩,⟨⟨Z330,Z2055,Z3688,Z330⟩,⟨(R u91 (R u83 Z948 83) 91),Z2341,Z3957,(R u91 (R u83 Z948 83) 91)⟩,⟨Z1232,(R Z2699 u114 114),Z1232,Z1232⟩,⟨Z1850,(R u94 Z3223 94),Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1938 98),Z3328,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u76 Z486 76),(R u34 Z2137 34),Z3823,(R u76 Z486 76)⟩,⟨(R u18 Z1077 18),Z2380,Z4073,(R u18 Z1077 18)⟩,⟨(R u94 Z1534 94),(R Z2880 u55 55),(R u94 Z1534 94),(R u94 Z1534 94)⟩⟩,⟨⟨(R u1 Z205 1),Z2007,Z3467,(R u1 Z205 1)⟩,⟨Z651,(R u43 Z2229 43),Z3875,Z651⟩,⟨(R Z1179 u95 95),Z2479,(R (R Z4128 u53 53) u117 117),(R Z1179 u95 95)⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),Z2965,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z1657 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z287,Z2040,Z3614,Z287⟩,⟨(R u76 Z816 76),Z2303,(R (R Z3913 u53 53) u117 117),(R u76 Z816 76)⟩,⟨Z1214,Z2664,(R (R Z4159 u53 53) u117 117),Z1214⟩,⟨(R u34 Z1800 34),(R Z3096 u59 59),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R Z350 u79 79),Z2060,Z3722,(R Z350 u79 79)⟩,⟨(R u91 (R u83 Z960 83) 91),Z2345,Z4019,(R u91 (R u83 Z960 83) 91)⟩,⟨(R u91 (R u89 Z1277 89) 91),(R (R Z2776 u50 50) u53 53),(R u91 (R u89 Z1277 89) 91),(R u91 (R u89 Z1277 89) 91)⟩,⟨(R (R Z1875 u33 33) u53 53),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1875 u33 33) u53 53),(R (R Z1875 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1949 98),Z3341,(R u65 Z127 65)⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),(R u98 Z2154 98),Z3835,(R (R u76 (R Z614 u75 75) 76) u92 92)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u127 Z2422 127),Z4077,(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u94 Z1541 94),Z2897,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨(R u1 Z212 1),Z2011,Z3496,(R u1 Z212 1)⟩,⟨(R Z665 u79 79),Z2261,Z3883,(R Z665 u79 79)⟩,⟨Z1190,(R Z2485 u128 128),Z4135,Z1190⟩,⟨(R u98 Z1739 98),(R Z2990 u50 50),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u15 Z302 15),Z2044,Z3632,(R u15 Z302 15)⟩,⟨(R u76 Z820 76),(R Z2327 u125 125),Z3917,(R u76 Z820 76)⟩,⟨Z1224,Z2680,Z4163,Z1224⟩,⟨(R u98 Z1827 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z386,(R u43 Z2076 43),Z3739,Z386⟩,⟨(R u18 Z981 18),Z2358,Z4050,(R u18 Z981 18)⟩,⟨Z1407,Z2795,Z1407,Z1407⟩,⟨Z1887,(R u63 Z3268 63),Z1887,Z1887⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z1979 u47 47) u55 55),Z3451,(R u76 Z175 76)⟩,⟨Z618,(R u98 Z2163 98),Z3848,Z618⟩,⟨(R u82 Z1115 82),(R (R Z2459 u16 16) u47 47),Z4108,(R u82 Z1115 82)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z2909 u128 128),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩⟩,⟨⟨(R u65 Z232 65),Z2020,Z3540,(R u65 Z232 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R u76 Z2267 76),Z3896,(R (R Z695 u16 16) u30 30)⟩,⟨Z1197,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4139,Z1197⟩,⟨Z1752,Z3003,Z1752,Z1752⟩⟩,⟨⟨(R u15 Z314 15),Z2051,Z3670,(R u15 Z314 15)⟩,⟨(R Z827 u79 79),Z2331,Z3951,(R Z827 u79 79)⟩,⟨Z1228,Z2691,Z4167,Z1228⟩,⟨(R u98 Z1837 98),(R (R Z3200 u30 30) u61 61),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z403,(R (R Z2112 u97 97) u107 107),Z3758,Z403⟩,⟨(R u82 Z1008 82),Z2363,Z4059,(R u82 Z1008 82)⟩,⟨(R (R (R (R Z1470 u25 25) u30 30) u31 31) u61 61),(R u127 Z2840 127),(R (R (R (R Z1470 u25 25) u30 30) u31 31) u61 61),(R (R (R (R Z1470 u25 25) u30 30) u31 31) u61 61)⟩,⟨(R (R Z1904 u97 97) u117 117),(R u63 Z3272 63),(R (R Z1904 u97 97) u117 117),(R (R Z1904 u97 97) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1922 34),Z3323,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u34 Z2128 34),Z3764,(R u65 Z450 65)⟩,⟨Z1052,Z2369,Z4067,Z1052⟩,⟨(R u94 Z1528 94),Z2859,(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩,⟨⟨(R Z190 u66 66),Z1993,Z3463,(R Z190 u66 66)⟩,⟨(R u15 Z632 15),(R u43 Z2224 43),Z3866,(R u15 Z632 15)⟩,⟨Z1132,Z2466,Z4113,Z1132⟩,⟨(R (R (R Z1629 u16 16) u30 30) u31 31),(R u89 Z2947 89),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R (R Z1629 u16 16) u30 30) u31 31)⟩⟩,⟨⟨Z244,Z2029,Z3595,Z244⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z2299 u47 47) u61 61),Z3908,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1211,Z2647,Z4156,Z1211⟩,⟨(R (R Z1794 u97 97) u107 107),Z3087,(R (R Z1794 u97 97) u107 107),(R (R Z1794 u97 97) u107 107)⟩⟩,⟨⟨Z333,Z2056,Z3697,Z333⟩,⟨(R u83 Z950 83),Z2342,Z3958,(R u83 Z950 83)⟩,⟨Z1233,Z2753,Z1233,Z1233⟩,⟨Z1852,(R (R Z3224 u125 125) u128 128),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1942 98),Z3335,(R u65 Z115 65)⟩,⟨(R u76 Z498 76),(R u98 Z2145 98),Z3826,(R u76 Z498 76)⟩,⟨(R u18 Z1088 18),Z2381,(R (R Z4074 u53 53) u117 117),(R u18 Z1088 18)⟩,⟨(R u94 Z1535 94),(R Z2881 u55 55),(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩,⟨⟨(R u1 Z206 1),Z2008,Z3488,(R u1 Z206 1)⟩,⟨Z653,(R u43 Z2231 43),Z3880,Z653⟩,⟨Z1182,(R Z2482 u128 128),Z4129,Z1182⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2966,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z288,Z2041,Z3617,Z288⟩,⟨Z817,(R Z2323 u125 125),Z3914,Z817⟩,⟨Z1216,Z2665,(R (R Z4160 u53 53) u117 117),Z1216⟩,⟨(R u34 Z1810 34),Z3111,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R Z351 u79 79),Z2064,Z3733,(R Z351 u79 79)⟩,⟨(R u91 (R u83 Z961 83) 91),Z2354,Z4025,(R u91 (R u83 Z961 83) 91)⟩,⟨(R (R u89 (R Z1286 u81 81) 89) u90 90),(R (R Z2778 u50 50) u53 53),(R (R u89 (R Z1286 u81 81) 89) u90 90),(R (R u89 (R Z1286 u81 81) 89) u90 90)⟩,⟨(R (R Z1877 u33 33) u53 53),(R u63 Z3265 63),(R (R Z1877 u33 33) u53 53),(R (R Z1877 u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R u98 Z1950 98),Z3375,(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R u98 Z2157 98),Z3837,(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨(R u82 Z1109 82),(R (R Z2430 u79 79) u107 107),Z4078,(R u82 Z1109 82)⟩,⟨(R u94 Z1542 94),Z2904,(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩,⟨⟨(R u65 Z225 65),Z2013,Z3517,(R u65 Z225 65)⟩,⟨(R Z670 u79 79),(R u76 Z2262 76),Z3884,(R Z670 u79 79)⟩,⟨Z1191,(R Z2486 u128 128),(R (R Z4136 u53 53) u117 117),Z1191⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2992,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u15 Z308 15),Z2045,Z3635,(R u15 Z308 15)⟩,⟨(R u76 Z821 76),(R Z2328 u125 125),Z3945,(R u76 Z821 76)⟩,⟨Z1225,Z2681,Z4164,Z1225⟩,⟨(R u98 Z1828 98),(R (R Z3123 u92 92) u128 128),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z400,(R (R Z2089 u9 9) u33 33),Z3741,Z400⟩,⟨(R u83 (R u82 Z997 82) 83),Z2359,Z4053,(R u83 (R u82 Z997 82) 83)⟩,⟨Z1412,(R (R Z2802 u114 114) u117 117),Z1412,Z1412⟩,⟨Z1893,(R u63 Z3269 63),Z1893,Z1893⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z1982 u47 47) u55 55),Z3452,(R u76 Z176 76)⟩,⟨(R u15 Z620 15),(R u43 (R u11 Z2174 11) 43),Z3854,(R u15 Z620 15)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2460 u16 16) u47 47),(R (R Z4109 u53 53) u117 117),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z2910 u128 128),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩⟩,⟨⟨(R u65 Z233 65),Z2021,Z3542,(R u65 Z233 65)⟩,⟨Z698,(R u76 Z2268 76),Z3900,Z698⟩,⟨Z1199,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4140,Z1199⟩,⟨(R u43 Z1754 43),(R (R Z3015 u90 90) u114 114),(R u43 Z1754 43),(R u43 Z1754 43)⟩⟩,⟨⟨(R u15 Z315 15),Z2052,Z3680,(R u15 Z315 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2332,Z3952,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1229,Z2693,Z1229,Z1229⟩,⟨(R u98 Z1838 98),(R (R Z3201 u30 30) u61 61),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z404,(R (R Z2114 u97 97) u107 107),Z3759,Z404⟩,⟨(R u82 Z1009 82),Z2364,(R (R Z4060 u53 53) u117 117),(R u82 Z1009 82)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R u127 Z2841 127),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u34 Z1906 34),(R u63 Z3273 63),(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1932 98),Z3325,(R u65 Z25 65)⟩,⟨(R u89 (R u65 Z452 65) 89),(R u34 Z2132 34),Z3787,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1063,Z2370,Z4069,Z1063⟩,⟨(R u94 Z1529 94),Z2872,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩,⟨⟨Z194,Z2005,Z3464,Z194⟩,⟨(R u15 Z633 15),(R u43 Z2226 43),Z3873,(R u15 Z633 15)⟩,⟨(R (R (R Z1154 u19 19) u31 31) u55 55),Z2468,Z4124,(R (R (R Z1154 u19 19) u31 31) u55 55)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u31 31),(R u89 Z2948 89),(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R (R Z1630 u16 16) u30 30) u31 31)⟩⟩,⟨⟨(R Z270 u2 2),Z2031,Z3596,(R Z270 u2 2)⟩,⟨(R u76 Z814 76),(R (R Z2300 u47 47) u61 61),Z3909,(R u76 Z814 76)⟩,⟨Z1212,Z2652,Z4157,Z1212⟩,⟨(R (R Z1796 u97 97) u107 107),(R Z3092 u59 59),(R (R Z1796 u97 97) u107 107),(R (R Z1796 u97 97) u107 107)⟩⟩,⟨⟨Z336,Z2057,Z3716,Z336⟩,⟨(R u91 (R u83 Z951 83) 91),Z2343,Z3959,(R u91 (R u83 Z951 83) 91)⟩,⟨(R u91 (R u89 Z1273 89) 91),Z2767,(R u91 (R u89 Z1273 89) 91),(R u91 (R u89 Z1273 89) 91)⟩,⟨Z1854,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R u98 Z1943 98),Z3337,(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z2148 98),Z3829,(R (R Z510 u66 66) u90 90)⟩,⟨(R u18 Z1089 18),(R u127 Z2411 127),Z4075,(R u18 Z1089 18)⟩,⟨(R u94 Z1536 94),(R Z2883 u55 55),(R u94 Z1536 94),(R u94 Z1536 94)⟩⟩,⟨⟨(R u1 Z207 1),Z2009,Z3491,(R u1 Z207 1)⟩,⟨Z663,Z2235,Z3881,Z663⟩,⟨Z1184,Z2483,Z4131,Z1184⟩,⟨(R u98 Z1735 98),Z2968,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z298 u66 66),Z2042,Z3618,(R Z298 u66 66)⟩,⟨Z818,(R Z2325 u125 125),Z3915,Z818⟩,⟨Z1218,Z2678,(R (R Z4161 u53 53) u117 117),Z1218⟩,⟨(R u34 Z1811 34),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z356,(R u43 Z2065 43),Z3735,Z356⟩,⟨(R u91 (R u83 Z963 83) 91),Z2356,(R (R Z4029 u53 53) u117 117),(R u91 (R u83 Z963 83) 91)⟩,⟨(R u18 Z1302 18),Z2793,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z1880,(R u63 Z3266 63),Z1880,Z1880⟩⟩⟩,⟨⟨⟨Z141,Z1955,Z3395,Z141⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),(R u98 Z2158 98),Z3840,(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2435,Z4104,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u94 Z1546 94),(R Z2906 u128 128),(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩,⟨⟨(R u65 Z227 65),Z2016,Z3536,(R u65 Z227 65)⟩,⟨Z671,(R u76 Z2265 76),Z3885,Z671⟩,⟨Z1192,(R Z2487 u128 128),Z4137,Z1192⟩,⟨Z1746,Z2994,Z1746,Z1746⟩⟩,⟨⟨(R u15 Z309 15),Z2046,Z3639,(R u15 Z309 15)⟩,⟨(R u76 Z822 76),Z2329,Z3946,(R u76 Z822 76)⟩,⟨Z1226,Z2682,Z4165,Z1226⟩,⟨(R u98 Z1829 98),Z3177,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z401,Z2096,Z3745,Z401⟩,⟨(R u83 (R u82 Z999 82) 83),Z2361,Z4055,(R u83 (R u82 Z999 82) 83)⟩,⟨Z1447,(R (R Z2804 u114 114) u117 117),Z1447,Z1447⟩,⟨(R (R Z1901 u97 97) u117 117),(R u63 Z3270 63),(R (R Z1901 u97 97) u117 117),(R (R Z1901 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z1983 u47 47) u55 55),Z3456,(R u76 Z184 76)⟩,⟨(R u15 Z621 15),(R u43 (R u11 Z2179 11) 43),Z3858,(R u15 Z621 15)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2462,Z4110,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z2911 u128 128),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩⟩,⟨⟨(R u65 Z237 65),Z2025,Z3543,(R u65 Z237 65)⟩,⟨Z710,(R u76 Z2269 76),Z3902,Z710⟩,⟨Z1200,(R (R (R Z2619 u19 19) u55 55) u59 59),(R (R Z4153 u53 53) u117 117),Z1200⟩,⟨(R u43 Z1763 43),(R (R Z3016 u90 90) u114 114),(R u43 Z1763 43),(R u43 Z1763 43)⟩⟩,⟨⟨(R u15 Z320 15),Z2053,Z3684,(R u15 Z320 15)⟩,⟨(R u82 Z906 82),Z2333,Z3955,(R u82 Z906 82)⟩,⟨Z1230,(R Z2696 u114 114),Z1230,Z1230⟩,⟨(R u98 Z1839 98),(R u94 Z3221 94),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z405,Z2117,Z3760,Z405⟩,⟨Z1023,Z2365,Z4061,Z1023⟩,⟨(R (R (R Z1473 u25 25) u31 31) u61 61),(R u127 Z2849 127),(R (R (R Z1473 u25 25) u31 31) u61 61),(R (R (R Z1473 u25 25) u31 31) u61 61)⟩,⟨(R u34 Z1910 34),(R u63 Z3274 63),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1936 98),Z3327,(R u65 Z28 65)⟩,⟨(R (R (R Z483 u2 2) u9 9) u12 12),(R u34 Z2134 34),Z3813,(R (R (R Z483 u2 2) u9 9) u12 12)⟩,⟨(R (R Z1071 u81 81) u117 117),Z2371,Z4070,(R (R Z1071 u81 81) u117 117)⟩,⟨(R u94 Z1530 94),Z2875,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨(R u1 Z195 1),Z2006,Z3465,(R u1 Z195 1)⟩,⟨(R u15 Z634 15),(R u43 Z2228 43),Z3874,(R u15 Z634 15)⟩,⟨(R (R (R Z1155 u19 19) u31 31) u55 55),Z2470,Z4127,(R (R (R Z1155 u19 19) u31 31) u55 55)⟩,⟨(R (R Z1631 u16 16) u31 31),(R (R Z2959 u123 123) u125 125),(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩⟩,⟨⟨Z275,Z2039,Z3613,Z275⟩,⟨(R u76 Z815 76),(R (R Z2302 u47 47) u61 61),Z3912,(R u76 Z815 76)⟩,⟨Z1213,Z2655,(R (R Z4158 u53 53) u117 117),Z1213⟩,⟨Z1799,(R Z3094 u59 59),Z1799,Z1799⟩⟩,⟨⟨Z342,Z2059,Z3719,Z342⟩,⟨(R u91 (R u83 Z952 83) 91),Z2344,Z3960,(R u91 (R u83 Z952 83) 91)⟩,⟨(R u91 (R u89 Z1274 89) 91),Z2768,(R u91 (R u89 Z1274 89) 91),(R u91 (R u89 Z1274 89) 91)⟩,⟨Z1867,(R u127 Z3260 127),Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R u98 Z1948 98),Z3339,(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u98 Z2151 98),Z3830,(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨(R u82 Z1103 82),(R u127 Z2416 127),Z4076,(R u82 Z1103 82)⟩,⟨(R u94 Z1540 94),(R Z2884 u55 55),(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩,⟨⟨(R u1 Z211 1),Z2010,Z3495,(R u1 Z211 1)⟩,⟨Z664,Z2240,Z3882,Z664⟩,⟨Z1187,(R Z2484 u128 128),Z4132,Z1187⟩,⟨(R u98 Z1736 98),Z2969,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z300,Z2043,Z3619,Z300⟩,⟨Z819,(R Z2326 u125 125),Z3916,Z819⟩,⟨Z1223,Z2679,Z4162,Z1223⟩,⟨(R u98 Z1826 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z378 u16 16),(R u43 Z2067 43),Z3737,(R Z378 u16 16)⟩,⟨(R u83 (R Z966 u81 81) 83),Z2357,Z4030,(R u83 (R Z966 u81 81) 83)⟩,⟨(R u18 Z1303 18),Z2794,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1882,(R u63 Z3267 63),Z1882,Z1882⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z1958,Z3415,(R u76 Z172 76)⟩,⟨(R (R u76 Z617 76) u92 92),(R u98 Z2160 98),Z3847,(R (R u76 Z617 76) u92 92)⟩,⟨(R u82 Z1114 82),(R (R Z2458 u16 16) u47 47),Z4105,(R u82 Z1114 82)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z2907 u128 128),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩⟩,⟨⟨(R u65 Z231 65),Z2019,Z3538,(R u65 Z231 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z2266,Z3886,(R (R Z694 u16 16) u30 30)⟩,⟨Z1196,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4138,Z1196⟩,⟨(R u43 Z1751 43),Z2997,(R u43 Z1751 43),(R u43 Z1751 43)⟩⟩,⟨⟨Z310,Z2047,Z3641,Z310⟩,⟨Z823,Z2330,Z3949,Z823⟩,⟨Z1227,Z2690,Z4166,Z1227⟩,⟨(R u98 Z1836 98),(R (R Z3199 u30 30) u61 61),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z402,Z2109,Z3756,Z402⟩,⟨(R u83 (R u82 Z1000 82) 83),Z2362,Z4056,(R u83 (R u82 Z1000 82) 83)⟩,⟨(R (R (R (R Z1469 u25 25) u30 30) u31 31) u61 61),(R u127 Z2837 127),(R (R (R (R Z1469 u25 25) u30 30) u31 31) u61 61),(R (R (R (R Z1469 u25 25) u30 30) u31 31) u61 61)⟩,⟨(R (R Z1903 u97 97) u117 117),(R u63 Z3271 63),(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z1984 u47 47) u55 55),Z3460,(R u76 Z185 76)⟩,⟨(R u15 Z622 15),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3860,(R u15 Z622 15)⟩,⟨(R u82 Z1121 82),Z2463,Z4111,(R u82 Z1121 82)⟩,⟨Z1606,Z2912,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z238 65),Z2026,Z3589,(R u65 Z238 65)⟩,⟨Z719,Z2276,Z3903,Z719⟩,⟨Z1202,Z2621,Z4154,Z1202⟩,⟨Z1778,Z3071,Z1778,Z1778⟩⟩,⟨⟨Z329,Z2054,Z3686,Z329⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),Z2339,(R (R Z3956 u53 53) u117 117),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114)⟩,⟨Z1231,(R Z2697 u114 114),Z1231,Z1231⟩,⟨(R u98 Z1841 98),(R u94 Z3222 94),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),(R u34 Z2119 34),Z3762,(R u89 (R u65 Z440 65) 89)⟩,⟨(R (R Z1048 u17 17) u53 53),Z2367,Z4063,(R (R Z1048 u17 17) u53 53)⟩,⟨(R u94 (R u89 Z1478 89) 94),(R u127 Z2852 127),(R u94 (R u89 Z1478 89) 94),(R u94 (R u89 Z1478 89) 94)⟩,⟨(R u34 Z1916 34),Z3317,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
