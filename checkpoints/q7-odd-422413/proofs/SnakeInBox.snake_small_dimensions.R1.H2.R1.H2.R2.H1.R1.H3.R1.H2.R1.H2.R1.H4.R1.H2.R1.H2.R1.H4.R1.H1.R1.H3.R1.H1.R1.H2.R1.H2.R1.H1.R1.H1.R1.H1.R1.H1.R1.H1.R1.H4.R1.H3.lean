import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2084361 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094107701) (lf 1876069) (lf 3359079)) (node (lf 47832447000599) (lf 68723839311931) (lf 139104127639757) (lf 10201284632)) (node (lf 417827) (lf 47834057990151) (lf 136905641107641) (lf 11677581358)) (node (lf 129205167022219) (lf 16443449557) (lf 3326251) (lf 16107044931))) (node (node (lf 13355835527) (lf 101167352037526) (lf 1612345298024710182) (lf 3244397)) (node (lf 828750302635278484) (lf 139100906021021) (lf 132506990739632) (lf 13087506460)) (node (lf 30239724199943) (lf 58829979607051) (lf 139104664527037) (lf 12214517814)) (node (lf 15906218125) (lf 48934106603545) (lf 3211577) (lf 16643981390))) (node (node (lf 11476885643) (lf 66524816023577) (lf 136904835915945) (lf 3342709)) (node (lf 50031738707979) (lf 106115557171377) (lf 134156727763122) (lf 12482723875)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 3187075) (lf 12483076154)) (node (lf 132503030849709) (lf 1558295504352788506) (lf 3227973) (lf 16241279066))) (node (node (lf 10403111059) (lf 33539064487979) (lf 130307900334251) (lf 3441023)) (node (lf 8117414155484147122316) (lf 1663171) (lf 139104933028053) (lf 15436374118)) (node (lf 58827831877675) (lf 63227757748243) (lf 3391773) (lf 128655746220096)) (node (lf 63225610002451) (lf 139103053717661) (lf 3490135) (lf 131956831289446)))) (node (node (node (lf 1335431) (lf 30239992635415) (lf 958565) (lf 3506535)) (node (lf 5838659591) (lf 68723570860061) (lf 139104396091565) (lf 128653061865496)) (node (lf 1466531) (lf 126457193447558) (lf 136905573990584) (lf 15369355310)) (node (lf 8633913991695749628042) (lf 16443416725) (lf 3457327) (lf 16643981379))) (node (node (lf 204807) (lf 31339772813337) (lf 127558852821158) (lf 3375473)) (node (lf 972878685320454292) (lf 139100905906333) (lf 1990771) (lf 10469810204)) (node (lf 88859811084653856798556166) (lf 128656552321218) (lf 139104597409980) (lf 126456051843126)) (node (lf 20267261994) (lf 136903762026649) (lf 3473723) (lf 1876054))) (node (node (lf 112161729912970) (lf 136902151184567) (lf 136904835670185) (lf 3424633)) (node (lf 102265051635858) (lf 869298094524989600) (lf 68727597867123) (lf 1597475)) (node (lf 7046766631) (lf 183623744045126) (lf 3326211) (lf 131953878499386)) (node (lf 132504104607917) (lf 68725718605901) (lf 3342667) (lf 15436914790))) (node (node (lf 14161240211) (lf 1414163272302936090) (lf 129758144315562) (lf 3309953)) (node (lf 19193348118) (lf 1646787) (lf 1135043461982748884) (lf 16107462768)) (node (lf 58827026554891) (lf 116562394103954) (lf 3473695) (lf 138551351017536)) (node (lf 102816619585683) (lf 1810593) (lf 3440987) (lf 131957099724906)))) (node (node (node (lf 1597579) (lf 1396146124410372118) (lf 2007269) (lf 3260777)) (node (lf 83573018345606) (lf 68723839311901) (lf 8855504637150434525356) (lf 138548666662936)) (node (lf 1417379) (lf 127557845983430) (lf 70926889492573) (lf 133052584837166)) (node (lf 11879686315) (lf 47834326425623) (lf 3309875) (lf 704590))) (node (node (lf 5033517067) (lf 66524816023607) (lf 66528037642343) (lf 3359091)) (node (lf 3959660571) (lf 1135012671898615964) (lf 1666395641519816754) (lf 131951865233436)) (node (lf 127005875314855) (lf 630859) (lf 8658067577) (lf 136351656640566)) (node (lf 97318524510351) (lf 136903761928345) (lf 3375425) (lf 16241279062))) (node (node (lf 1812127763) (lf 106115288604825) (lf 9150666052578913616040) (lf 3219847)) (node (lf 1279055281468424212) (lf 106115221553312) (lf 68727329415221) (lf 1335374)) (node (lf 15637749927) (lf 925773) (lf 3482023) (lf 12885450816)) (node (lf 1080961229026328744) (lf 12839492372788973043788) (lf 3539279) (lf 16108003440))) (node (node (lf 46731190542357) (lf 103366643826858) (lf 68727060930667) (lf 95667712540696)) (node (lf 106113677893785) (lf 1745097) (lf 70926621024345) (lf 16644333688)) (node (lf 96218878664843) (lf 6241853525) (lf 3195173) (lf 1597526)) (node (lf 837769598262853778) (lf 63229100089443) (lf 3178845) (lf 133057014022256)))) (node (node (node (lf 1105927) (lf 100617327796375) (lf 56631493189671) (lf 3441003)) (node (lf 10330573028832560988180) (lf 106115557187741) (lf 7584194665) (lf 100066027552796)) (node (lf 125355869667490) (lf 58829979623499) (lf 14020102025498824900668) (lf 105565330604086)) (node (lf 12685025453) (lf 1540279456911376406) (lf 3473719) (lf 15435874382))) (node (node (lf 13624254603) (lf 35737953542169) (lf 136905372803303) (lf 3506547)) (node (lf 6107127827) (lf 1441222253865304120) (lf 134706483585203) (lf 11677319203)) (node (lf 127005338427527) (lf 893005) (lf 8658034753) (lf 13087752250)) (node (lf 96768768688270) (lf 51133398212635) (lf 3522881) (lf 1876058))) (node (node (lf 82814444134824463330082835) (lf 864792845495894168) (lf 1630362445917470762) (lf 3539325)) (node (lf 6936696433977169445004) (lf 614467) (lf 112434676557187076642734132) (lf 1335386)) (node (lf 1044936280432255142) (lf 63227757764691) (lf 3457291) (lf 12885639232)) (node (lf 63225610018867) (lf 14832803997) (lf 3359063) (lf 16644874360))) (node (node (lf 116558702747794) (lf 1548349) (lf 110016824881924623227781164) (lf 10201096216)) (node (lf 105563922071704) (lf 1876181) (lf 13872528070710125068344) (lf 102266258800686)) (node (lf 129204227498123) (lf 14832804051) (lf 3326245) (lf 1597541)) (node (lf 3825639475) (lf 133606435250403) (lf 3162467) (lf 138554706460786))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852204085) (lf 827491) (lf 3408231)) (node (lf 3691175955) (lf 68723570860085) (lf 139104127639725) (lf 10201374744)) (node (lf 811043) (lf 56630687883271) (lf 136904835801273) (lf 11677646894)) (node (lf 6862972516324592599178) (lf 14564368533) (lf 3359023) (lf 16107724912))) (node (node (lf 11208417415) (lf 100617260679318) (lf 128108608643239) (lf 3309933)) (node (lf 972865490711134356) (lf 106115557073053) (lf 16175169712) (lf 10469621788)) (node (lf 56628540203047) (lf 99740291179273090748661770) (lf 139104664395965) (lf 12214550582)) (node (lf 1433647) (lf 66526426882073) (lf 3359035) (lf 16912449614))) (node (node (lf 13624369291) (lf 94298575369917379513745432) (lf 136905372803273) (lf 3252619)) (node (lf 102814874558611) (lf 106115557171361) (lf 1099011914909499570) (lf 12483584058)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 3260675) (lf 15369453626)) (node (lf 106114751783081) (lf 1810525) (lf 3293509) (lf 16643981402))) (node (node (lf 12013723795) (lf 33539064422427) (lf 130307900137643) (lf 3473791)) (node (lf 8117414157133615890572) (lf 1728707) (lf 1135043461982863588) (lf 15704342563)) (node (lf 58826892337163) (lf 102157552558725185994768402) (lf 3359007) (lf 131954281152576)) (node (lf 63225878437907) (lf 139103053652125) (lf 3539287) (lf 133056342933606)))) (node (node (node (lf 1597575) (lf 1396146674501828646) (lf 1876195) (lf 3539303)) (node (lf 5838921751) (lf 68723839311925) (lf 132507057627309) (lf 131951596797976)) (node (lf 1859747) (lf 14564270279) (lf 136904768684216) (lf 126455514972206)) (node (lf 1417261) (lf 9003002018649834406036) (lf 3506479) (lf 16644595832))) (node (node (lf 1138699) (lf 66524279136309) (lf 127558852591782) (lf 3408241)) (node (lf 1269787) (lf 864795044787617948) (lf 64329148424243) (lf 15369207836)) (node (lf 100617059377319) (lf 112163810721930) (lf 139104597278908) (lf 128655075131446)) (node (lf 20267261990) (lf 16711885001) (lf 3506491) (lf 15435874390))) (node (node (lf 9597698182) (lf 101717107875993) (lf 9150666052579048063176) (lf 3449251)) (node (lf 102265051635850) (lf 106115490054320) (lf 66528306159701) (lf 1335363)) (node (lf 7046897705) (lf 7583948877) (lf 3350935) (lf 133053390143546)) (node (lf 132504104607913) (lf 51133398229021) (lf 3440975) (lf 15704342629))) (node (node (lf 14161436819) (lf 1414162721943142426) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 2342938) (lf 1679555) (lf 2039929) (lf 16241279011)) (node (lf 58827831861259) (lf 1744981) (lf 3490079) (lf 639043)) (node (lf 133603213631667) (lf 1777825) (lf 3473755) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 101717107957927) (lf 1892455) (lf 3309929)) (node (lf 100065692762246) (lf 68723570810909) (lf 9298226494919463764140) (lf 10469269532)) (node (lf 1417385) (lf 1663051) (lf 70926889361469) (lf 136351119769646)) (node (lf 12684992683) (lf 1540279456911474758) (lf 3359031) (lf 737358))) (node (node (lf 1197998185629564939) (lf 31339772715033) (lf 66527500754985) (lf 3391859)) (node (lf 6107144219) (lf 1581121) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 127004935774343) (lf 6241755211) (lf 8658067569) (lf 138550679928886)) (node (lf 97318524477583) (lf 1117012018828214424) (lf 3440961) (lf 16643981398))) (node (node (lf 3422740499) (lf 136902151184553) (lf 1925227) (lf 3375485)) (node (lf 1279072873654468628) (lf 869298094524989600) (lf 68727597867093) (lf 704547)) (node (lf 12416589993) (lf 184725470298188) (lf 3514795) (lf 13087801408)) (node (lf 1080969475564863656) (lf 12839352759550854397980) (lf 3211601) (lf 16241279077))) (node (node (lf 86321931657363) (lf 103366643826842) (lf 62129722712109) (lf 100065759117336)) (node (lf 10805813401) (lf 1876169) (lf 66527500640313) (lf 16912449571)) (node (lf 129204361732267) (lf 7852466261) (lf 3227941) (lf 737347)) (node (lf 1089973376620322978) (lf 106993846205060452603936802) (lf 3244381) (lf 136355548954736)))) (node (node (node (lf 2617434119) (lf 101167352135846) (lf 1612345848116297798) (lf 3457387)) (node (lf 119307280507029) (lf 139101174472891) (lf 1657395039200706664) (lf 102265050841116)) (node (lf 1368103) (lf 58829979639883) (lf 14020102025498824769596) (lf 12214362166)) (node (lf 11879686285) (lf 1540278906820018198) (lf 3506487) (lf 15704342606))) (node (node (lf 10403045515) (lf 66524816023605) (lf 132506789404873) (lf 3539315)) (node (lf 3959644171) (lf 1441222253865304120) (lf 133605898215603) (lf 11678277678)) (node (lf 127005875298439) (lf 14832738507) (lf 8657969217) (lf 12482887738)) (node (lf 96768768655502) (lf 1558296054712647754) (lf 3547567) (lf 15435874394))) (node (node (lf 10134659219) (lf 1116994424628641944) (lf 1630362445917274154) (lf 3359103)) (node (lf 8117288054694580748428) (lf 680003) (lf 139104933028083) (lf 1876003)) (node (lf 1400875) (lf 47834460741651) (lf 3424531) (lf 12885729344)) (node (lf 63225878454323) (lf 16980353229) (lf 3408215) (lf 16912449637))) (node (node (lf 1237015) (lf 35738222026805) (lf 139104396091627) (lf 13087473688)) (node (lf 1335331) (lf 1026937276964864194) (lf 13872528070709319761976) (lf 105564793733166)) (node (lf 102816082649227) (lf 16443416787) (lf 3309863) (lf 1876163)) (node (lf 4094074931) (lf 8634112179769926238370) (lf 3260771) (lf 138555109113976))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 860261) (lf 3424615)) (node (lf 5838659603) (lf 33539064438813) (lf 130307900154029) (lf 15369175064)) (node (lf 1368227) (lf 12027736550504384708614) (lf 136905574121688) (lf 11677679662)) (node (lf 8633859947400709554314) (lf 16443482325) (lf 3408175) (lf 16241279043))) (node (node (lf 13355901063) (lf 1515577) (lf 128108608413863) (lf 3342701)) (node (lf 7969822190145161576596) (lf 139101174472877) (lf 16175136944) (lf 10469687324)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 139104127525053) (lf 12214640694)) (node (lf 166029410254886) (lf 16711885013) (lf 3391803) (lf 737366))) (node (node (lf 13624500363) (lf 106115288719529) (lf 136905372803241) (lf 3375481)) (node (lf 102814874558603) (lf 106115557105825) (lf 133605831098546) (lf 12885426211)) (node (lf 1384489) (lf 1062970472097464460) (lf 3285391) (lf 126456320278586)) (node (lf 132503030849705) (lf 68725718605909) (lf 3342661) (lf 16912449626))) (node (node (lf 14161207443) (lf 1414163272303001642) (lf 129758144512202) (lf 3506559)) (node (lf 19193348118) (lf 1859779) (lf 1117027414004498644) (lf 15704809578)) (node (lf 32438747488267) (lf 102158438002440724053245970) (lf 3408159) (lf 133053792796736)) (node (lf 92484965266054652776169490) (lf 1135028616360984732) (lf 3359067) (lf 136354877866086)))) (node (node (node (lf 1204363) (lf 1396146674501828630) (lf 1908965) (lf 3178857)) (node (lf 100615582834835) (lf 35738221912093) (lf 139104127393965) (lf 133051108442136)) (node (lf 368681) (lf 15638012103) (lf 1121530463204868280) (lf 128654538260526)) (node (lf 4094009387) (lf 48934106587207) (lf 3522863) (lf 16912449603))) (node (node (lf 2885902347) (lf 35737953558569) (lf 127008761233574) (lf 3457393)) (node (lf 1946378259) (lf 1135012671898730668) (lf 63228563054643) (lf 126454307012636)) (node (lf 127005338443943) (lf 128656485138570) (lf 139104060407996) (lf 131953610063926)) (node (lf 166029410254886) (lf 14564270233) (lf 3522875) (lf 15704342614))) (node (node (lf 3422724115) (lf 136901614297257) (lf 8855486620552901755048) (lf 3539321)) (node (lf 102264984453258) (lf 106115490054304) (lf 66528306159669) (lf 1597603)) (node (lf 11879653543) (lf 647245) (lf 3416479) (lf 136351925076026)) (node (lf 864788446912544936) (lf 68725718605853) (lf 3457359) (lf 15705350250))) (node (node (lf 7748434236364146507923) (lf 103916399648939) (lf 129207784521898) (lf 10200834072)) (node (lf 2342934) (lf 1745091) (lf 66528306077785) (lf 16241680498)) (node (lf 90068884478223274941366282) (lf 6241820755) (lf 3522847) (lf 1597518)) (node (lf 133602945163411) (lf 14765719712) (lf 3490139) (lf 136355146301546)))) (node (node (node (lf 1597587) (lf 101717107957911) (lf 57731273482311) (lf 3342697)) (node (lf 1253401) (lf 68723570745373) (lf 9298240007367613317292) (lf 10940022812)) (node (lf 1876137) (lf 50033081294923) (lf 68726792364093) (lf 138550143057966)) (node (lf 11611234445) (lf 12617969311018801217558) (lf 3408183) (lf 827470))) (node (node (lf 10403029131) (lf 66524279136297) (lf 13282160193960349040680) (lf 3424627)) (node (lf 50031738724379) (lf 70922862567481) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 100617059360903) (lf 7315497035) (lf 8658067521) (lf 105565599039546)) (node (lf 96218744414351) (lf 51133398278219) (lf 3473729) (lf 16912449622))) (node (node (lf 5570224147) (lf 136902151184537) (lf 59930565173291) (lf 3391869)) (node (lf 1279072875734867994) (lf 1597507) (lf 68727597867061) (lf 1335382)) (node (lf 15637815465) (lf 1728595) (lf 3547567) (lf 12885540928)) (node (lf 1466419) (lf 12839492372788570325020) (lf 3162451) (lf 16242221170))) (node (node (lf 117108525703317) (lf 103366643761306) (lf 68726792478765) (lf 102264782405656)) (node (lf 12953329821) (lf 1745101) (lf 13872528070710125199448) (lf 16912769148)) (node (lf 102815948431499) (lf 7852499029) (lf 3260709) (lf 1597530)) (node (lf 1089971177395601554) (lf 106994141352965631956762658) (lf 3318163) (lf 138554572243056)))) (node (node (node (lf 10134610055) (lf 101167352135830) (lf 1612345848116297766) (lf 3506539)) (node (lf 119307817394325) (lf 103916399599773) (lf 132507057856689) (lf 105563585773596)) (node (lf 30239724216359) (lf 50033081278475) (lf 14020102025498287898684) (lf 13087719478)) (node (lf 15906250925) (lf 1777753) (lf 3522871) (lf 16107044942))) (node (node (lf 11476787339) (lf 35737953443865) (lf 132506789404841) (lf 3178869)) (node (lf 6107127819) (lf 175930450911292) (lf 134156727894226) (lf 12214255651)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 14167680481138641338432) (lf 12482953274)) (node (lf 96218677297294) (lf 1558296054712647706) (lf 3178821) (lf 15704342618))) (node (node (lf 12013707411) (lf 1116998273120665752) (lf 1630361895557480490) (lf 3383707)) (node (lf 8117414157133615939732) (lf 811075) (lf 136905641320661) (lf 1335397)) (node (lf 32438747504683) (lf 63228026216531) (lf 3522841) (lf 15369502784)) (node (lf 32439284424723) (lf 14832738461) (lf 3424599) (lf 16913309820))) (node (node (lf 3691192343) (lf 35738222026797) (lf 132507057873101) (lf 10201186328)) (node (lf 319523) (lf 1630279) (lf 136905641238745) (lf 11677491246)) (node (lf 129205167055019) (lf 14295916693) (lf 3244331) (lf 15436636262)) (node (lf 3557187605) (lf 8929260084949279064226) (lf 3309923) (lf 3557187605))))) (node (node (node (node (lf 1204359) (lf 31339772796967) (lf 893029) (lf 3457383)) (node (lf 3691175943) (lf 68723570860077) (lf 139104396091597) (lf 126454038577176)) (node (lf 1400995) (lf 109964519030918) (lf 136905574121656) (lf 11677769774)) (node (lf 8633913990596238000266) (lf 14832803989) (lf 3440943) (lf 16241942642))) (node (node (lf 13356032135) (lf 35737953558581) (lf 127558852821190) (lf 3285391)) (node (lf 972878685320454294) (lf 139101174472861) (lf 132506990739632) (lf 10469720092)) (node (lf 88858040197222780681601030) (lf 129206375243915) (lf 139104597410012) (lf 15369420854)) (node (lf 166029410254886) (lf 14564368537) (lf 3440955) (lf 827478))) (node (node (lf 112711552966797) (lf 106115288719513) (lf 132506789159081) (lf 3408249)) (node (lf 85772310036618) (lf 106115288670369) (lf 2007157) (lf 12886237248)) (node (lf 3825541159) (lf 5302214727) (lf 3293443) (lf 128655343566906)) (node (lf 132504104607919) (lf 51133398294557) (lf 3162439) (lf 15435874405))) (node (node (lf 12013756563) (lf 1414163272303001626) (lf 129758144512170) (lf 3539327)) (node (lf 19193348118) (lf 1459221260487196738) (lf 1135041812513980628) (lf 16107044899)) (node (lf 58827831894059) (lf 133604958691475) (lf 3440927) (lf 136352327729216)) (node (lf 92487031319405306755432466) (lf 1810649) (lf 3391835) (lf 138553901154406)))) (node (node (node (lf 1335435) (lf 1396146674501730326) (lf 1941733) (lf 3228009)) (node (lf 100615582834823) (lf 68723839311917) (lf 9298240007368016167116) (lf 136349643374616)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 2072701) (lf 131953073193006)) (node (lf 7315234859) (lf 48934106587159) (lf 3277107) (lf 16913031292))) (node (node (lf 5033385995) (lf 35737953558553) (lf 1908841) (lf 3482023)) (node (lf 1946378251) (lf 1135011022429847708) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 100616656707719) (lf 1679437) (lf 3129472) (lf 133053121708086)) (node (lf 97318524510375) (lf 16711884953) (lf 3350935) (lf 16107044950))) (node (node (lf 5570207763) (lf 136901614297241) (lf 9150634525732254580904) (lf 3187075)) (node (lf 1286173) (lf 106115489988768) (lf 68727329415253) (lf 639011)) (node (lf 12416524455) (lf 925775) (lf 3449251) (lf 138550948364346)) (node (lf 8855301943827497320616) (lf 68725718556701) (lf 3490127) (lf 16107044965))) (node (node (lf 15944596496403) (lf 102816351084699) (lf 1941613) (lf 10939990040)) (node (lf 19193348118) (lf 1679561) (lf 66528306077753) (lf 16643981347)) (node (lf 102816082665643) (lf 7852433491) (lf 3178789) (lf 704579)) (node (lf 133603213598867) (lf 1859683) (lf 3539291) (lf 138554169589866)))) (node (node (node (lf 873787397950750854) (lf 101717107859607) (lf 57731273482279) (lf 3391851)) (node (lf 48932092846103) (lf 106115557187757) (lf 1974385) (lf 95667980976156)) (node (lf 1876141) (lf 58829174317131) (lf 14020102025498824900700) (lf 102266795671606)) (node (lf 15906218155) (lf 1540279456911474710) (lf 3424567) (lf 1876046))) (node (node (lf 11476770955) (lf 66524279136281) (lf 13282196226605860028456) (lf 3473779)) (node (lf 3959644179) (lf 175926223011896) (lf 134706483716275) (lf 138548935098396)) (node (lf 127005875364007) (lf 761933) (lf 8658034801) (lf 12482797626)) (node (lf 96768768688294) (lf 51133398278171) (lf 3506497) (lf 827482))) (node (node (lf 5570453523) (lf 136901614182553) (lf 1630362445917470794) (lf 3416479)) (node (lf 121508719730837) (lf 581699) (lf 112434676543674628493180980) (lf 737315)) (node (lf 15637881001) (lf 50033618231379) (lf 3383707) (lf 12885606464)) (node (lf 32439284441139) (lf 16980353237) (lf 3277139) (lf 16643981413))) (node (node (lf 116558434312338) (lf 102816283967642) (lf 68727060930605) (lf 105563317338136)) (node (lf 12953329817) (lf 1876173) (lf 13872528070710125199416) (lf 100067235512366)) (node (lf 129205167038635) (lf 14564368595) (lf 3309861) (lf 1876035)) (node (lf 1089973376418857106) (lf 106994141370980030466244642) (lf 3514795) (lf 136355683172466)))) (node (node (node (lf 11208351879) (lf 828762948696850582) (lf 1612345848116068390) (lf 3539307)) (node (lf 119309428007061) (lf 139100906021037) (lf 16175169768) (lf 10469531676)) (node (lf 56628003282983) (lf 58829174300683) (lf 139104664527069) (lf 12214452278)) (node (lf 15906349229) (lf 66526426882133) (lf 3178809) (lf 16241279054))) (node (node (lf 13624270987) (lf 66524816023593) (lf 136904835915977) (lf 3277173)) (node (lf 6107389979) (lf 175930450911288) (lf 134156727894194) (lf 12215148598)) (node (lf 8486322024707362447522) (lf 13758980237) (lf 3162371) (lf 12482986042)) (node (lf 106114751783085) (lf 1558296054712582170) (lf 3195205) (lf 16107044954))) (node (node (lf 14161191059) (lf 1531963) (lf 130307900334283) (lf 3408255)) (node (lf 8117414157133615939724) (lf 1630403) (lf 139104664576213) (lf 15435874339)) (node (lf 58827026571307) (lf 50033618214931) (lf 3375389) (lf 126456722931776)) (node (lf 63225878470707) (lf 16980353181) (lf 3473751) (lf 128658296356966))) (node (node (lf 5838675991) (lf 35738222026781) (lf 132507057873069) (lf 10201251864)) (node (lf 352291) (lf 56630687948871) (lf 136905641238713) (lf 13087653934)) (node (lf 129204361715851) (lf 14832836821) (lf 3309867) (lf 15705071722)) (node (lf 7852171315) (lf 8929278099347788546210) (lf 3342691) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16c42b1c65d0ac5 0x1ffe32585868ffb 0x19742d848018c0a 0x201605f80e89007) (w 0xafc2dcc5550b71 0xafc2a985b6900f 0x2ac13945b78ad6 0x192632586489013)) (q (w 0xafc405c4f70b66 0x203e1fc8426901b 0x13d2408c65d0b05 0x196c29748138862) (w 0x197432d48158aae 0x168e32e85a2902f 0x108440cc5510c0d 0x20760a7821c9037))) (q (q (w 0x205c322481f8446 0x204c410c52f102f 0x209632284f69047 0xafc413c8030b05) (w 0x5442284829835a 0x20b62aa856c9057 0x69a417c17d0379 0x56c13a48318246)) (q (w 0x204640886289067 0x14ba41ac1eb04e1 0x155433348378cca 0x15a241cc56d0a5e) (w 0x87241dc5890c5e 0x2fc075483d80f6 0x21060b381a8907f 0x210e08481ef002d)))) (q (q (q (w 0xae2422c2310415 0x9e440448478502 0x15a415d80eb1013 0x16242ab85510b62) (w 0x65c29445838b06 0x168c2d848498326 0x213615d82651097 0x127a427c5870355)) (q (w 0x190c2e0485188f6 0xf4e1e982e70be6 0x3b2429c1370851 0x215e15e88558ffa) (w 0x21663b482990e9d 0x216415382a10e69 0x216e221850490b3 0x21763b886d5002d))) (q (q (w 0x173242fc5570ca5 0xebc28648618c5e 0x103420887d904aa 0x21960e582d090c7) (w 0x165a433c5f70b9d 0x31400b454f8a9e 0x19742f248698186 0x21ae2a985aa8bcb)) (q (w 0x1594436c6570b49 0x21ae43585ec90df 0x1b663ba86d9002d 0x5a438c5e50ca5) (w 0x5a439c6f50f1e 0x5a363c7530d8e 0xaba361c7390d86 0x21d616682d10332))))) (q (q (q (q (w 0x15e4173854b0b89 0x21e6330852e90ef 0x21ee1ed83d705f5 0xa94296819d059d) (w 0x21fe128811890fb 0x1622440c137036d 0x22160d588838aa2 0x3406448878b6a)) (q (w 0x19742c940c98196 0x100c20384568197 0x222e2a9859a9113 0x149a446c56b041e) (w 0x1772447c40f0822 0x224e2b388918c96 0x19742ec48958732 0x22662a78566912f))) (q (q (w 0x77c2b5888b0421 0x1c7435f80169137 0x227631786628d7f 0x6ac44fc52f0b12) (w 0x16362aa858c9143 0x22962f188a38356 0x1eca453c1bf059d 0x22a63ab87210462)) (q (w 0x1952455c1370445 0x154c2b548ad8cae 0x22be0a881188aa7 0x462458c8030bb1) (w 0x1ea436a87030386 0x1bd443f48b38332 0x22d614b829b0fba 0x163a45bc89501cd)))) (q (q (q (w 0x15162ba81e70a8a 0x1b563d486d50231 0x9c245cc5bd05cd 0x14a245dc1070212) (w 0x21fc45ec40f0822 0x1bd408c487f9176 0x94443f86f58fba 0x43c2a585789177)) (q (w 0x15e601d81bc8a97 0xebc45fc4db0a11 0xb2c0c882709183 0x104445748c3852e) (w 0x22be08285090a16 0x9ca462c411097d 0x10413848c78536 0x71c16548c984e6))) (q (q (w 0x233643685949197 0x12fa467c21104ce 0xfe423348d189b6 0x235632b85e691a7) (w 0xfe426248d78bb6 0x236e44c80e491b3 0x237629a85310ecd 0x237e3f384390fe9)) (q (w 0x1412470c82d01c9 0x14ec3b348e389b6 0x21842b448e58a6e 0x1ebc21c87aa91cf) (w 0x23ae40c85de91d3 0x4622cbc7ff0b2d 0x1ffe0cc850b02aa 0xa94476c1c9059d)))))) (q (q (q (q (q (w 0x1a44299868a91df 0x414084821a91e3 0x13ac1d788630ffe 0x91c07b82cd05a2) (w 0xe1c06b80788fff 0x15442b480ec81af 0x225407645898b12 0x35e02d80d690c7)) (q (w 0x6f244ac1370855 0xd743dd48f3826e 0x9fc35b48f58fc6 0x200c32d48f78502) (w 0xa44401c52f057a 0x1d641ae876491f3 0x1a5c148871491f7 0xb7c172842c91fb))) (q (q (w 0x24062db80ec91ff 0x15e60bd857904e9 0x240e35d86ff002d 0x1b463b686d1002d) (w 0x241620584110979 0x127a2c4c5890355 0x4140a049078916 0x24260a884a48283)) (q (w 0x242e09581c30375 0x15ac332c5f70cc9 0x243e41c80ec921b 0x244620684110a0d) (w 0x244e04681e90439 0x18b248ac30f0949 0x67c234462d8aa2 0x10bc25249178326)))) (q (q (q (w 0xa240b382689233 0x2476089825a9237 0x155e2ab85b1057d 0x18d2408c8110935) (w 0x24862d3891f8c96 0x128a491c65d0c61 0x55c252492588de 0x4fe0a7813e924f)) (q (w 0x24a631986570b29 0x18c2495c1d504e1 0x191427d463190be 0x24b6207849290bf) (w 0x462323c8ad0c8d 0x16c415d492f8322 0x6b42cb820a9263 0x24d62cb81ac9267))) (q (q (w 0x9cc13b81930309 0x24e6327853e926f 0x24ee08780030ade 0x13da49ec15f02d2) (w 0x9e4139493f885e 0x250e32b86329283 0x180a4a2c9290419 0x392301c6330cae)) (q (w 0x9e428c49478aa6 0x252e2d882bc9293 0x14fc001494d8522 0x22b4315453f8a82) (w 0x18ae26385188a83 0xaf24a7c4c90965 0x6440c3484b9096 0x254e32b858492a3))))) (q (q (q (q (w 0x164a4aac2810579 0x9e415d45578aae 0x8bc118868e8b27 0x72c15782ca92af) (w 0x59c38949598226 0x8c437d495b8e9a 0x15542d6495d8dee 0x16b6264851a8aab)) (q (w 0xff24afc1230841 0x16621fec10b0816 0x10c23645518aa2 0xfc23649618082) (w 0x10c442f4963807a 0x259623d846690bf 0x14aa4b3c4c70961 0x82a4b4c4c704f2))) (q (q (w 0x11ec293496b919a 0x204640881a892db 0x18ca4b7c8db0419 0x2334132463392a6) (w 0x186e317861a92e3 0x6640dc49738b52 0x154430349758326 0x25de0ef82668aa3)) (q (w 0x9a24bcc16708b5 0x185a4b9c45b12e6 0x914165497b8cae 0x18d4325861892fb) (w 0x99231ac4af08ae 0x10ec24f497f8aaa 0x185e4a986169303 0x17524a9c3850a59)))) (q (q (q (w 0x6a22eac5bd0c9e 0x1e8a2a6c54d0b0a 0x10bc27d49838992 0x9dc0838936930b) (w 0x261e14d852a926f 0x1da24c4c2370ecd 0xd3c3b1498b8a5a 0x263e3258604931b)) (q (w 0x1d9a40ec81d0281 0x264626384c90a0a 0x127c2518155089d 0x265649a820e9327) (w 0x16924cbc3ab05f5 0x139c282454d8a9a 0x26661d184f88b4b 0x48c20e898f109d))) (q (q (w 0x266e0658628909f 0x107c2a8c551041d 0x267e217850a933b 0x141428481570899) (w 0x268e0aa850a9343 0x6a24d2c61b08b5 0x207411149a79106 0x19ec3378016903b)) (q (w 0xc49c85bc8cdf 0x77449d45bd85ce 0xa641f2493983ae 0x54c12d49a98536) (w 0x16924d5c2cf059a 0x12fa4d6c5050822 0xd3c3df49af87de 0x26ce0f582229363))))))) (q (q (q (q (q (q (w 0x9da4dac42f0a0d 0xa5c13a49b783d6 0x21de43b810e9373 0x26ee16881990599) (w 0x9a24dec34f0f5d 0x14b24dfc1670a9a 0xe0429349c184f2 0x1e9405a86a49387)) (q (w 0xfee20583fa938b 0x1c3a4e3c30b060d 0xe1425e49c9869e 0x14140ab85089397) (w 0x15162a2810e939b 0x3a22afc55f01a9 0x7ac26249cf80fe 0x274e32b856493a3))) (q (q (w 0x99c4eac86f01d5 0x14bc40b84f893af 0x197a4ecc4c9102f 0x14bc1dd89db91aa) (w 0xc5418e85bc93bb 0xa44059855e93bf 0x278e1fc84bc93c3 0x273c4f2c86f04d1)) (q (w 0x226407649e78162 0x67c08c49e9841a 0xaea4f5c9cd0a4e 0x124a4f6c5350522) (w 0x131c27a44938682 0x72c25049ef885e 0x27ce238845693e3 0xb324fac4390949)))) (q (q (q (w 0x274c2f349f781e2 0x2fc1df880513a7 0xd7c1ab85bc93f3 0xeb41d382fa93f7) (w 0x27fe12082be93fb 0xefa4cbc3a5132d 0x124a500c31b0166 0x124e252849f033a)) (q (w 0x462501c6290935 0x4e4096801702e2 0x281e05880e8940b 0x2436297890d01d5) (w 0x1252504c1eb097d 0x53413a84a50a42 0x282e09e81f10226 0x142c506c48309d1))) (q (q (w 0x282c09882130232 0xda421484bd098a 0xc1c4e382f1061a 0x1142505c3f908ce) (w 0x137408c8a0f88fe 0x4642848a0e9423 0x12f425f83770426 0x283e0a882fb1422)) (q (w 0x462509c6ff06d1 0x10fc50984bd141a 0x54409e8a0f05e2 0x1c2435d8427085a) (w 0x10c50583f90dfe 0x1aec2368467064e 0x341fc86ff0e12 0x13140c081f0864f))))) (q (q (q (q (w 0x3435d83f9064e 0x28360ea84c09417 0x2832445c88b0bc1 0x166c27c820d098e) (w 0x178432e85f70c8a 0xbfc1d183990bb2 0x282c385807d0e06 0x176637b8671046e)) (q (w 0x177432585cb0691 0x283613986f88b97 0x283e1a784a50e1d 0x25ba44cc8990419) (w 0x1a5c26080b303aa 0x28c11280750712 0x11ec38a40a3814e 0x1bec4ae89009427))) (q (q (w 0x22c1d380a301ee 0x176437b800d0126 0x28e38087030e0a 0x26842ecc47f0231) (w 0x8941064a15939a 0x182420d842f0a0e 0xe642f085f70b36 0x19c250bc1d50dee)) (q (w 0xbfc50b83a90102 0xfbc50a839d0e06 0x1aec26e84bd0982 0x285e38586f70e12) (w 0x14dc2988a130e1d 0x285c38980a31427 0x3b2051ca0b0e02 0x285e1cb8a0b9126)))) (q (q (q (w 0x22da50cc83901d1 0x22c50c4a1b8116 0x287e0c089b6943b 0x4c4510c43d0851) (w 0x137c08c84951447 0xfe419384bd02f2 0x5e617a87090d76 0x28522e2c5c505cd)) (q (w 0x1aec512c4dd132e 0x289e37f82f50e12 0x49a514c0a302f2 0xfdc20d84210866) (w 0x151c2fa85fd0af6 0x3a404480850006 0x16ec325856d0c0a 0x14bc05f86670cc2))) (q (q (w 0x1c1c35c86fd0e0a 0x1be401584530952 0x1c4c381870105fe 0x28ae0a681408867) (w 0x81450f8a290865 0x10ce05181790e16 0xb4410e80f70121 0x125408c81cb048a)) (q (w 0x9c426f89170562 0xbd443481eb0982 0x151c2fa857a90d3 0x106c0018149024e) (w 0x181404480850842 0x19842b5864b100a 0x1be441b852f0bee 0x1ae437e870510d2)))))) (q (q (q (q (q (w 0x3437f87090d76 0x11b41f782050056 0x1c0c38082ff0082 0x28c21981790e16) (w 0x284c5128712824f 0x28c0bc81270867 0xbd437f87090d76 0x49e32f852e8147)) (q (w 0x1a5a0bcc6550cae 0xf3413c856b81c2 0x194c434c5170a32 0x284c297865b0cba) (w 0xe241c287130e2a 0x12f426384dd09be 0xe4021845f0e0a 0x1782051c46f0146))) (q (q (w 0xe6422fc52f0cca 0x131423082768ccb 0x20e44024a1f9086 0x1be4382808b144b) (w 0x287e38186ff143e 0x287c514c0ab1439 0x60a50fc0a30e06 0x13142368843032e)) (q (w 0x1c2435d8432945b 0xe62219c2f50dfe 0x19c42fb83a30bc2 0x1b403d808d106e) (w 0x1aec37f801703da 0x1b4030881c80db 0x1c4c381870105fe 0x7b426084dd0712)))) (q (q (q (w 0x1c2c2198a1f0dee 0x28c00b8a2d07f2 0xcaa036c6bb0dfe 0xbd40368a1f8dfe) (w 0xa8434b406d8146 0x4bc12582208147 0x28be14c89f6945b 0x195632a86570cbd)) (q (w 0x462518c1790a2d 0x11840978271122e 0x28ce4e881eb1366 0x88423f812f0231) (w 0xe64112870f00f6 0x19142ee84f91026 0x196c330865d0c96 0x1c2435d84c70a5e))) (q (q (w 0x28de15389f6946b 0x19c43878a2d0bb1 0x106c03d807f0862 0x192c2ee86050732) (w 0x14bc25e866107de 0x176638486bb146a 0x68428c82890ad5 0xe1408c8715122e)) (q (w 0x1aec26384df0712 0x1c3a2b5c46f0e12 0x106c08c843108fe 0x18142b584bd07de) (w 0x198432e864b0ca6 0x1be4066852f0cb6 0x19c40478a2d1466 0x1c2435d85d90746))))) (q (q (q (q (w 0xd222b5c007000a 0xe6c1af85d993be 0x20dc2fb85cf0bc2 0x1c142b586f70116) (w 0x1c4c380870305fe 0x1c1c35c86fd144e 0x1c2c036801906d6 0x15ac17a8a1e8ad7)) (q (w 0x28822b5c06d000a 0x4ce08c84950266 0x109c2e7c0270851 0x137c09981131422) (w 0x284617a83f9097a 0x1b450884330ad5 0x181a036c7090d76 0x10ce20d852f113a))) (q (q (w 0x2276387856b8862 0x19922f0c5f70bc1 0x2240774a118116 0x14bc32a851c944f) (w 0x28ce0c088428cab 0x60a51ac3cd0d2d 0x199a51cc1f1001a 0x14bc1358a3b8aaa)) (q (w 0x18bc2e68348947b 0x1672520c663147f 0x834333859d8b76 0x20411b8a438a5e) (w 0x291e1448266948b 0x29261cc862f0bbd 0x292e0e589270595 0x14aa526c0f70599)))) (q (q (q (w 0x29042974a4f90f6 0x29460e582ca9483 0x2682529c59d0421 0x295637f8709132e) (w 0x86c10e80230281 0x29661a7870094af 0x145c07483b70735 0x192c329856d0bba)) (q (w 0x199c330865d0b76 0x296e045852f0cb6 0x7ac37c80bf1479 0x131c0ad8a5b0dee) (w 0x29760ea84bd08da 0xebc338807f0cc9 0x297e38489a1073a 0x1c4a530c6630a5d))) (q (q (w 0xfbc25b8a5f0ad6 0x1c2c387853314ba 0xe7452486068ad7 0x46c457807b0842) (w 0x464126821b043a 0xfbc52d86f709d2 0x15ac26084c5098e 0x1aec380870305fe)) (q (w 0x14cc242833d08de 0x1c2c24087150e1e 0x1bfc03682fb08fa 0x28e22b5c7050e12) (w 0x10a401381311466 0x4642748441084e 0xfe425e84c508da 0xcf424084850ad6)))))))) (q (q (q (q (q (q (q (w 0x1c2435d806d05f6 0x22c074406d8dfe 0x265c1bd89a08ad7 0x10c420d460785f6) (w 0x12fc38983ef1467 0xe4c263839d1342 0x194c2ee860510d2 0x196c330865d0c96)) (q (w 0x1a4035805f0a5e 0xd041a183690e2a 0x1bfc38482f50902 0x1c3c036835508de) (w 0x1c0c38082ff0e0a 0x283c380465b8e16 0x143c24a819d10d3 0x54c11049a18e12))) (q (q (w 0x46c1f682c5039e 0x1974300841f10d2 0x22c37b849b0c52 0x14ac22f839b00f6) (w 0x10c44d087150906 0xdec1bc87130896 0x196c17d860706ee 0xd5423786ff0e12)) (q (w 0x1c0417f870f00da 0x181a0e7c70b0e06 0x14cc38987150902 0x1c2438781cf1426) (w 0xe5a0e7c06d0dfe 0xfbc219444b9122 0x181e122821a8c03 0xe6c04480850bb1)))) (q (q (q (w 0x192c31785dd0b9a 0xfb22e6c6610cc6 0x173429745d981ee 0x1bf42e6c70105fe) (w 0xdac1aa87070d72 0x11f417d87030e0a 0x1b438486ff039e 0x285438945dd8e16)) (q (w 0xddc1bd85dd1426 0x1aec0e7847d05f6 0x73e03686ff0e12 0x142a2eec0650439) (w 0x196e2208429029e 0xdec17d84850231 0xde44f5852a8cbb 0x120426d82fb06ee))) (q (q (w 0x17062e082e68cc7 0x1972434c08b0419 0xc1c25f84270882 0x19761fc800700d6) (w 0x11b41958005064d 0xda417a8495032e 0x198c0e783f90cba 0x1aec38486ff00da)) (q (w 0x10a40138306864f 0x198e217865d884e 0x20ae213882b0859 0x7c24d0c0bf04d1) (w 0x12fc236852b04da 0xdec1bc832b0266 0x44c110836905ea 0x55c0028007004a))))) (q (q (q (q (w 0x1974183845102a2 0x20ac03686ff0d76 0x1c240e783f9064e 0x4ce21c850480db) (w 0xfe432e843d0231 0x1c2435d806d08fe 0x149a036c1cf0dfe 0x2fc13541cf89b6)) (q (w 0x1c5443d81ce864f 0x27ae37f87090a66 0x3b2507c1510899 0x106a2b6c5bb0ada) (w 0x1fc3384a1587de 0xebc524c3991473 0x29643874a5b873a 0x170e2e182e694bb))) (q (q (w 0x12f252fc3ef0979 0xbfc2194a6389d2 0x299641084f48867 0x106c2108149086d) (w 0x127c22281188293 0x73c294833b122e 0xfac1664a6789b6 0x29ae0e4811894d3)) (q (w 0x106c1f7892f08cd 0x14bc330864b0c0a 0x111453586fb0a6a 0x127c25182ff085e) (w 0x299c38a87030e02 0xbec385806d0d76 0x181652e87090dfe 0x2fc05980a30df1)))) (q (q (q (w 0x1b430289928147 0x128a302ca5d0e12 0x175417346618322 0x17b62fb85ec8bab) (w 0x11a22fbca3b0a5d 0x10bc21946618cc2 0x1c244cb85050e02 0x12f41f782f50dfe)) (q (w 0x1c2c381860509ba 0x273453584a28867 0x1aec29a86fb132e 0x137417a86ff0e12) (w 0x1c541eb81ce925f 0x137417a8a55125e 0x10ce302806d0866 0x1c2a497c8230e1d))) (q (q (w 0x24bc385489d913a 0x1194022832a925f 0x17dc1334a3b88ce 0x299e1eb85268bef) (w 0x14c438a8a6b89be 0x227617f889c94db 0xfbc4c9870b0e02 0x1c4c37f87091476)) (q (w 0x1c4c53682f50e06 0x10ce03686050866 0xef2536c2790595 0x149a4edc52f13b6) (w 0x64c0c14a6f90f6 0x11450f4a7184da 0x212c1354a1f85ea 0x1be437d80bf0502)))))) (q (q (q (q (q (w 0x4640c881770596 0x298c32e844109fe 0xcec382852d0e2a 0x1bfc3848a1f05f6) (w 0x29c425e81d502b6 0xfe42628465008a 0x1aec036843311a6 0x29ce21784f49097)) (q (w 0x1c3c53ac439093d 0x14b438a8a630a66 0x1c2450f82fb0676 0x13140228a710dfe) (w 0x234c232884b0d76 0x10ce036843307f2 0x195c2f380b30779 0x3aa32fc52f0cbe))) (q (q (w 0x179c32b86bb8aca 0x212e05983bd0bcf 0x2cc0754a1f8d2e 0x874011821a94e3) (w 0x27ac29b871294ef 0x29e6124850893d7 0x1bf417d836b0b99 0x1bfc38487070d72)) (q (w 0x1c2c381843306aa 0xb941fe45cd8e0a 0xfee08583fa87fb 0x4f20fbc10903ed) (w 0xb8c1b4413d820a 0x139620884e486d3 0xffa273c41109cd 0xb7c18443ff8216)))) (q (q (q (w 0xc1e16f83068613 0x60a0fac10903e9 0x41c0c34183820e 0x6160838184830f) (w 0x50a195c2e10655 0x10442714143820a 0x7ce08481f289c7 0x13a20f8c10903e1)) (q (w 0x41c0c444e98822 0x124620784908313 0xcb2194c2e10651 0x1034226432d85c2) (w 0x11462068450889b 0x123a24ac40f0929 0x1034227448f881e 0x4fe082813e889f))) (q (q (w 0x271a4a8c10712a1 0x3fc0b649c785be 0x204e29b881282db 0x135a21ac4050869) (w 0xb5c18244d78812 0xc9616c8324860b 0x10da191c2d90645 0x102426c4405880a)) (q (w 0x79e08081e6886f 0x11e20f2c10103c9 0xb6c1b14479880e 0xd9616d836486c7) (w 0xfd2094c0fd0251 0x40c1f943f58206 0xfde08183f687e7 0x22ea26cc08f1459))))) (q (q (q (q (w 0x41c50248b5916a 0x24f607f893c9177 0x27ea4efc2d913bd 0x14d447c49fb85b6) (w 0x151e2a3800291f3 0xa2a4c5490005 0x156401940038a86 0x1662ad80588067)) (q (w 0x43a2a1c56f021d 0x15cc08745598ae2 0x15be2ba810e8ab7 0xb9a087c577021d) (w 0x199c29742e78b7e 0x14f6334853c8a5f 0x1622b0c6570ac1 0x18bc01940598c96))) (q (q (w 0x15762dd855c8067 0x171a2b8c64f0bf1 0x19442ac45738c9e 0xb9e32882e68ab3) (w 0x156a2bac6430c1d 0x190c2e0455b8c86 0x16ee31385fa8aef 0xa2dfc6270c21)) (q (w 0x189c2b740038c4e 0x151e2fa85468adf 0x16022e0c5f50b85 0x16bc2a445818b5e) (w 0x41608280168a93 0x5a085c10b002d 0x41c00b40fb81f6 0x4260848016820f)))) (q (q (q (w 0x5a088c111002d 0x1b7400b45af8d96 0x171e37080168b87 0x5a2fac6ed002d) (w 0x1a5400b45f98dd2 0x183e37880168bf7 0x46200bc6e5002d 0x3c08c40098012)) (q (w 0x4e0098118801f 0xfd208cc6cd0231 0xb741f943f585ba 0xfde16e83f687e7) (w 0xfca1fac40307e9 0x100c1fb43f38806 0x184617283fa87ef 0x42a1ffc40b07fd))) (q (q (w 0x1b2407d410b85ca 0xb5616a85ae81f7 0x4622d7c7790b85 0x1df42e341198ef6) (w 0x171e3c385f48b87 0x17ea2fac7830bf1 0x1e2c30745f98d42 0x5e3bf80168bf7)) (q (w 0x21fa307c535108d 0x23ac20d46278536 0xfbc040839b0c5f 0x28ec33886f705fe) (w 0x10bc12a82490e02 0x1c4c37d85050a12 0xd542e685310a6a 0x1c54385870306ee))))))) (q (q (q (q (q (q (w 0x10cc17d837b14de 0x173638486ff00da 0x1bda321c39f0b81 0x16e415e464b843e) (w 0x173417a86048c9f 0x14b40c980128b9b 0x4f410e84ff09d2 0xc1c25f842d02a2)) (q (w 0xda4003806500d6 0x197419582f50676 0xfe44698465008a 0x1bfc03684330b9a) (w 0x21b413345cd8e12 0x194605a8a468c0b 0x42232bc06b097d 0xda2333c00f0012))) (q (q (w 0x273a32bc4bd0cae 0x3cc3388669817e 0x1b2646a81268d2b 0x128a365c31b13b9) (w 0x1f44f446cd8682 0x1b8602081848dbb 0x1b9600380651039 0x24da374c0c704e5)) (q (w 0x16c2376c00d00d2 0x20241de46f1902a 0x194c46a87798a36 0x116a3bdc815024e) (w 0x154c41f426384c6 0x88243fc8371013 0x154c4e748eb8236 0xe5a502c83713bb)))) (q (q (q (w 0x291e22f8a2d80fe 0x159253dc07f01d9 0x2cc2b546058c0a 0x29fe243899294fb) (w 0xde44e54a818e1e 0x12fc1bd84c49397 0xf74500869686f7 0x2a0e38287010786)) (q (w 0x2902542c6ed06d1 0x1c0c38082ff0636 0x173438687050e16 0x1c542988712950f) (w 0x99a544c4df09ba 0x28c37c83c110d6 0x1bec29582790536 0x2a2e29885390e2a))) (q (q (w 0x1bdc546c08b13d1 0x199a547c2250492 0x14d438a8a670912 0x27342848a8f0df6) (w 0xddc545871314aa 0x2a2425e835506ce 0xbec4e5837b03aa 0xc6c37f83fb0e12)) (q (w 0x1c3438287030e02 0x17aa1b3ca870b9a 0x1c1418d8a83147e 0x1c0417f85cd0e1a) (w 0x28fe1b3870b0e06 0x13ac29b8a8114c5 0x3aa52ac2f50e12 0x2cc540c34911ce))))) (q (q (q (q (w 0x296a545c0f50d2e 0x1bec54583ed0b96 0x1c4c26d87150a6a 0x1bfc1fd84bd14aa) (w 0x173438687050636 0x1c2c381870105fe 0x28fe51f8a8706ce 0x2fc1cd88d70781)) (q (w 0x1bb437b86f90116 0xd541b4806b0dca 0xbfc1b382f5147e 0x1c0c38087050636) (w 0xd9e2e6870d0e16 0x127c252819d1259 0x14ac0cf84908dcb 0x152252aca67147f))) (q (q (w 0x296e0768089010a 0x20aa543c28f0a95 0x13740994a8f85fa 0x2a4e18085bc9523) (w 0x1a5c54ac6c91401 0x280254bc3c307b2 0x27fc3384a99879a 0x1a5c07a80f30df6)) (q (w 0x23542d883ed1532 0x1c4c54b8127102a 0xbec1b38a5d1522 0x1c1438086ff0e12) (w 0x297a54bc5cd0e1a 0x25ec1e0845706aa 0x28c237812711aa 0x21ec26f852b14ce)))) (q (q (q (w 0x1c2417d8a970e2a 0x1c14380831b0dfe 0xefa52fc5cd0e1a 0x2fc13387150a2a) (w 0x7ac23786f914ce 0x23544bd86f708ae 0x7540938a4510da 0x1304338871307de)) (q (w 0xe9c4cb8381097a 0x1c1418d8a5f06ee 0x1bfc17d87030e02 0x14562e6870d0e12) (w 0x291605985e71401 0x2a52327c64f0bdd 0xfbc3314a5f879a 0x1c343648a828cc7))) (q (q (w 0x2a5603f890e9507 0x1a5c54bc0f30ce2 0x1c0454183ed14be 0x173438685150e06) (w 0x2a6e2a485fe9507 0xafa2a0c5410a31 0x158c0754a9d8de2 0x2a8615d8a9f8b62)) (q (w 0x2a8e13c80ab01bd 0x3c00980091205 0xb3c12881c91207 0x1302552c709059a) (w 0xf040ea8aa786aa 0x1be427480bf04ce 0x235455282790532 0x2aa61d9812710da)))))) (q (q (q (q (q (w 0x1fc22b856d0c3d 0x1974338846f07de 0x2aa421c83af093e 0xc6c38183eb0dfe) (w 0x2a0c3808a5f0d2e 0x297428a82f50a1e 0x2aa62e6870d06ce 0x10bc555c11b0855)) (q (w 0x284427d820f05fa 0x257637b895d0116 0x2a14556c4e90981 0xd545564a8583d6) (w 0xa0413383c103aa 0x257454286f9017e 0x21b446a86450a9e 0x1c4c093881510f2))) (q (q (w 0x257637d87030a1e 0x20b415e8aa3139d 0xfbc22b861f0b72 0x1974338846f0686) (w 0x257421c83af093e 0x297c34b8aa90df6 0xf9c38187010636 0x2a0c1ce8a5d07d6)) (q (w 0x145417a83670dfe 0x21da4aec5cd0e1a 0x9a41b681f902c2 0xefc1e0814b04ce) (w 0x28c40b84f50df2 0x14b426382790536 0x1c1c38486ff14de 0xf6c19786b90dfa)))) (q (q (q (w 0x235443687130636 0x1c5440a8645024e 0x1c34380851512ba 0x136437b41f98b9a) (w 0xbf44e384511422 0x115c1f7882b0cba 0xe741d981f908de 0xbd41b387090dfe)) (q (w 0x49c4bd831b0e06 0x173438687010a2a 0xece05989ce83f3 0x3dc07a86710d2e) (w 0x29bc4f7849e9507 0xfb41ce81f9090e 0xf6c38486ff1506 0x19142a987130e06))) (q (q (w 0x257438a8837102a 0x11cc22b41f98a2a 0x19742e083ef021e 0x8fc11d842f06da) (w 0x205c27a83bf0782 0x29bc29684c70146 0x1bf438387090dfe 0xf6c19783670d72)) (q (w 0x25ec46a87130636 0x1c5440a8645024e 0x1c34380851512ba 0x7e60fc86fb0b9a) (w 0x28c1e0838f01d1 0x2354381852d03f2 0xf6c3878553024e 0xc6c4ae8715106e))))) (q (q (q (q (w 0x145438085cd0e1a 0x19742178a0283f3 0x7e4237845707de 0x20541b386ff0e1e) (w 0x1c3418d812712f6 0x240a0fcc7010b9a 0x128c24f819902aa 0x1c240fc84870a5a)) (q (w 0x14544ae871507b6 0x115c0ea89ae83f3 0x1594436897b04ce 0x9e414d86f9139e) (w 0x73c2438a5c871f 0x1c5428a83db03f2 0x11c432a41f992ba 0x124a28ac70d0e1e))) (q (q (w 0x11c438744938872 0x159c1d1844a8cab 0x257614d852c8897 0x1c124d7c22514d9) (w 0x53410d41f983f2 0x1c3c548871293df 0xf5c38a85330a62 0xe945484a0386fe)) (q (w 0x14c4387871314bb 0x27f42ec4a6d8a66 0xc6c051838f0ce2 0x11bc38687030e02) (w 0x1c4c29c86fb14de 0x14ac2e68a5514ba 0x29b438a8a891406 0x7e437f870905f6)))) (q (q (q (w 0x1c4a1c7c70506ce 0x1c5438785310926 0x1bfc1a0887b13d6 0xe3c1b385cd0e12) (w 0x10f448145d983f2 0x121c296849f054a 0x14dc38a86fb0e1e 0xd9c38485310a72)) (q (w 0x27ae2ec81f9071e 0xfb41d78a7b0ce1 0x187c37d882d1506 0xfbc38a84570a6a) (w 0x127c32e846f090e 0x1c4c52c870f0872 0x1c04382831b13d6 0x173438686ff0e06))) (q (q (w 0x17640fc838f06ce 0xe3e237851683f3 0xef42e6c8d7072d 0x17661ae83a300fe) (w 0x145c1f7846f1475 0x179448f8653095e 0xb324f5c3bd0bd2 0xd7432f4a03844a)) (q (w 0xf6434b83c30e06 0x1bfc38482fb0e0a 0x182252ac1f90e22 0xbfc20d83bb0bda) (w 0x94c4814a6d8636 0x1bc415d4a858e12 0x273c4e983bc9513 0x2a4607b86710166))))))))) (q (q (q (q (q (q (q (q (w 0x12ca551c47f0945 0x1dec4a18aa983aa 0x22c415f477b824e 0xe8c120807f072e) (w 0x3d407986fb0ce2 0x39e44980e69163 0x1a5c557c0b31219 0xfb4458c8b11563)) (q (w 0x1c441ae871314aa 0x77c4b74ab383f2 0x2ace559870292df 0x2ad623681970929) (w 0xfb255bc82b0e15 0x2cc34b4ab994aa 0x112e03f844a9577 0x3dc338835d1506))) (q (q (w 0x2afe00f8104957b 0x291a41ec1d51079 0xe9c560c671073a 0x1c2417d870306ba) (w 0x2acc0fc87110dfe 0x2b0e26384ae9567 0x17043094ac587de 0xe8c03f8a168c27)) (q (w 0x2b264a184ae958f 0x198e257866309e9 0x19c4565c0f31561 0x9044ec4acd8746) (w 0xaec4b484f8959f 0x178c44b85b90c8a 0x9045678715145a 0x1bec5668acb0ce2)))) (q (q (q (w 0xfca44bc35d157a 0x225c3814a9b9536 0x115c30d85de912f 0xc6c17f83f10726) (w 0xbfc45b4acb86ba 0xbf417f8ab6959b 0x2b1c3384ab78e12 0x2ace5598704959f)) (q (w 0xb44166819903a1 0x72414b82ce95a3 0x2acc1d28ab895a7 0x2ae637f870905f6) (w 0x273429384831205 0x2a4256ac70909c2 0x2b5e07a8697079a 0x2a5c38a88f90d2d))) (q (q (w 0x1c0c1ae8ad70df6 0xe9452a8ad50e2a 0x1bfc38482fb1566 0x7e438887051572) (w 0x22e41a5870e94ab 0x2e432e853f0872 0xbfc1e0870b017a 0x20dc52085ed0602)) (q (w 0xffc18d870306ba 0x1bf43838a550e1a 0x1c2417d836b0d72 0x1c443828ab30dfe) (w 0x149a1b5c70103f2 0x29562708a3f947e 0x195254bc47f0941 0x119437d870d154a))))) (q (q (q (q (w 0x146c1f7827911fa 0x247c32984af0a2e 0xef433885e90bca 0x1c5405984c90bb2) (w 0xcec1ee887b0d2e 0x1c2437f83c30682 0x7e4388835d06d6 0x2cc1e683bc8bcb)) (q (w 0x1c0c2f283ec8cab 0xf7455845e58e26 0x2b3a47ec70506d6 0xf3450f4ab181e6) (w 0x23f444b4a1f8d2e 0x17940fc87110e26 0x247c2f445e58e0a 0x23f612389f6912f))) (q (q (w 0x21e448f86490cc5 0x2992497c6ff125e 0x132423e849f085e 0xbfc331870a93ef) (w 0x21e4520891f0c92 0x24bc4fb870d0636 0xdac37f870306ba 0x1c44264839d0e02)) (q (w 0xe4a331c71303f2 0xffc43c8891156e 0x7e437f8481090e 0x1394293492f86d6) (w 0x1c0c1ae892e93ef 0xbd44fb81f90e22 0x1c541b583db03f2 0xe7438287010cc6)))) (q (q (q (w 0x1c2448145e58bca 0x240e21e849e8cc7 0x10d21b2c5d506c9 0xfc422b44358296) (w 0xf841f182fa8bab 0x24be1aa83ba87c3 0x299623283130775 0x2ace21983f906aa)) (q (w 0x270a312c54b0c49 0x2d4506437f86fe 0xdfc4fb49c38156 0x2836238851686ff) (w 0x28ea55bc3550779 0x1bfc1fc8ab305de 0x2ae61fc8a629567 0x1192567c3010691))) (q (q (w 0x80c26b4ad587f2 0x882101c4f509f6 0x10bc10144d78262 0xfd42b884270c7a) (w 0x13e2101c3ef0e16 0x188221ac4f5086a 0xbc421944f98aea 0x1252219c7091572)) (q (w 0x11b4036819705de 0x10a2036c3f915aa 0x4f22bac42d061a 0xa6c13a46218226) (w 0x2b5e04580ec8c7b 0xfe456a833b1475 0x2b6e0fa827695b3 0x9d256ec30f10a1)))))) (q (q (q (q (q (w 0x2b860c08adf818a 0xe741d68a470ce1 0xbfc044839a948f 0xf041f981e313be) (w 0x247c46a84af0966 0x17f443c81271122 0x27ac1e483c50b82 0x1bfc2f282ef017e)) (q (w 0x114c35c86fd0e0e 0x1c141ae87150992 0x27ae38887130e06 0x2b8e18d80bf0781) (w 0x23543828ae586ba 0x1c0c4f5870d024e 0x1c2a4f5c6f90e22 0xa04401489d913a))) (q (q (w 0x53423f801295cf 0x15d451d8369094a 0x1bfc1fc84330876 0x2ba617882ef0e12) (w 0x19c41ce807f0731 0x1bec34a8aa507da 0x9e414482810d2e 0xe741d68a48954b)) (q (w 0x1a5c1e6855e9493 0x1c0c55283ed0d2a 0x289c4fd455f817e 0xefc1de8315063a) (w 0x2354524855f0786 0x49c40a882d1122 0x1c2c17f852f10f2 0x1ae438380bf15d2)))) (q (q (q (w 0x1c1437c87030e2a 0x298a2afc9eb03f2 0xfec1e0869586aa 0x2354372843b017e) (w 0x157c386831b024e 0xbbc37c87090dfe 0x1c144f581f905e2 0x10cc189892e87f7)) (q (w 0xc54321455f80da 0x298c1aa83930776 0xbfc1f783f70bfa 0x114c2af870b113a) (w 0x1c4c37e87070e12 0x7e417884a90e06 0x21e4448870513d6 0x157e1fd812711aa))) (q (q (w 0xc6c2388263077d 0x1c542af870d0a2a 0x25ec46a87050df2 0x98e1fd870f024e) (w 0x10cc195800d06d1 0x114c1fb889d00da 0xbbc25487030e26 0x17042fe83fb05e2)) (q (w 0xf2437e8707078a 0x7e4382871504c6 0xfbc34a406d93d6 0x2fc18d89f30782) (w 0x23544bd806d0e1a 0x1c141fd870f024e 0x1be44f581f905e2 0x1dea036c7150e12))))) (q (q (q (q (w 0x2ac450f42638786 0xfee381835d0e26 0xfb2219c08913bd 0x179452383fb04c6) (w 0x1c44264870506ba 0x1b438187150e26 0xfee17f839284c7 0x3cc34b83cd13c1)) (q (w 0x2a0c37d89ff0ce2 0xd540f58aac8a2b 0x1c0c50883930dee 0xeec05c84328abf) (w 0x127a219c3bd0736 0x106c21784ed071e 0x10cc1aa8a6307de 0xfb41e1855f073e))) (q (q (w 0x23544568a490a2a 0x16e44168891131e 0x14bc43c8127102a 0x1c1c384870b05fe) (w 0x1c0c38a87130d72 0x98c0fc82f100da 0x2ba4372406d8e0a 0x7e4177806d0876)) (q (w 0x1ac376406d84c6 0x1b603689c884c7 0x11b423281770929 0x29c06b80a8871f) (w 0x10ec37240d7859a 0x29c434b443385de 0x28ec21d83fc8a2b 0xe5a2afc47b10a2)))) (q (q (q (w 0x190e1ce83ad1472 0xf0c1ef8abb0779 0x17842f6864307da 0xd7403685e5106e) (w 0x22c438887050e06 0x1c44381870506ba 0x7ac10d45e58e26 0x1c2c1808a148d2b)) (q (w 0x2acc4ef8465085e 0xd7c189847b10a2 0xef41df870d06ae 0xf7c34b80b31402) (w 0x1c0c35c87070786 0x80c22b46b98e0a 0xd5c17f846f0636 0x190c524849f0e1a))) (q (q (w 0xe74185830f15ba 0x23544bd86b907da 0x49c448898f0c92 0x12a4287871310f2) (w 0x17940fc87050e06 0x16c03c406d80da 0x272202dc0a70152 0x3cc28a406d80da)) (q (w 0x2a0c37d89ff0ce2 0x20dc29785530b72 0x1c14381806d0e26 0x80e11282ba80db) (w 0xb2a28ac44310a1 0x9c09e45e58492 0x1ae624385268c87 0x190e2148643084d))))))) (q (q (q (q (q (q (w 0xafa376c1f70445 0xbfc1a446fd844a 0x227622182fa8ef7 0x22c6213830b0cb9) (w 0x24be1d883a905f5 0x16924f0c25505a1 0x110c2d249eb870a 0x11f424f49ff85e2)) (q (w 0x120c48b852c943f 0x28e612a850a944f 0x291e241829f0a59 0x9c413a806703e9) (w 0x21e448f84ae9493 0x2ab60a984a4954b 0x2ac624f847f0cc6 0x14b2559c65b0cc5))) (q (q (w 0x196a55dc4830552 0x131c257866307de 0x2ba6126850a95bb 0x54c2854aeb8882) (w 0x2bb623d84450942 0x119c25181910cc5 0x732577c47b15da 0xfb454184670322)) (q (w 0x17b453284a30786 0x11141fe88370aa6 0xbd423e85a50872 0x1b438489ff06d6) (w 0x736382871106ba 0x299617882f506d5 0x73638181cd1391 0x12bc0c983ef08cd)))) (q (q (q (w 0x14b429384c715ba 0x1bfc1b5887b0902 0xfbc51d4a838e12 0x131c56e84af0906) (w 0x2a0c177843f0a0a 0x1b437f8879123e 0x1c14388835d039a 0x19c404086f69477)) (q (w 0xdac22486628def 0x192a1b5c4810906 0x13fc25981d50412 0x192e08d807b098e) (w 0xeec424831308d5 0x149c4e683c30cc6 0x107c1ae836b0c96 0x95c37b436b885e))) (q (q (w 0xc4c1e0464b849a 0x1a5c37c846b016a 0x14b455d8a470326 0x270c34b446b8906) (w 0xf0c1ef8523077a 0x754325866308d6 0x141428584c70966 0x247c1cd836b06ba)) (q (w 0x21e42f085ed131e 0x1c2c1fe82ff106e 0x1c44382835d1476 0x73638181cd00da) (w 0x27221b5c4891565 0x1c242d2846b8872 0x1c0a2d2ca6500da 0x10bc4d6464b85fe))))) (q (q (q (q (w 0x21e44c7864b0836 0x1c442d2870b07e2 0x299403681cd0e1a 0x11ae235806c8b4b) (w 0x11ac4e4836b093d 0x1bfc0e683ff0b4a 0x13e423c436b80da 0xce424c818f0292)) (q (w 0x25ec20d845708ba 0x192c43c8127131e 0x143c1b5870b07e2 0x734386831b0b4a) (w 0x1c1403684eb0e0e 0xd741fd41498e22 0xd741d78ac0839b 0x1c440a4806d0e06))) (q (q (w 0x117c0e641498e0a 0xfee0bb827086d7 0x14aa235c65b0c85 0x1f407444f9833e) (w 0x192e0f582728b4b 0xaea37bc31b0691 0x122429446f98516 0x26b614b82ca8e0f)) (q (w 0x129a4e1c1eb14ad 0x2ac437249c9858e 0xd3c38784430a16 0x5240fc83ab05de) (w 0x180432b4a3b80da 0x10bc532870305fe 0x136c282843f0e16 0x5240fc83ab1476)))) (q (q (q (w 0x554226406d80da 0x180626385068293 0x106a51dc1970305 0x7fc21b4a6587e2) (w 0x14a2541c4af096a 0x93c2354ab18906 0x295417d446b8a16 0x2ace561850c94ab)) (q (w 0x2b0617d848113ed 0x9c2561c2a50cc5 0x9241664add8536 0x2bce27e865695e3) (w 0xb3a57ac08b1009 0x2bde0e484a3033e 0x9da57cc43d13e1 0x163c0f24afb83de))) (q (q (w 0x25060f5894095fb 0x20aa57fc43f0a09 0x18e2580c427061e 0x131c2594b038bc2) (w 0x2c1e2448662960b 0x2c2622082570a15 0xe5a585c2f50921 0xd741c94b0d86ba)) (q (w 0x285e1ae8a16961f 0x205442f4b1180fe 0x21ae435826890bf 0x2b02036c06d0e01) (w 0x208427d4ac190f6 0x2c5628f86569627 0x27c629689f11585 0x1c32548c35d1521)))))) (q (q (q (q (q (w 0x265c23e87031596 0x1c3c38486ff073a 0x11bc29887130a66 0x2c662408526962f) (w 0x2a6258dc15505a1 0x2b242ed4b1d8bce 0x2c7e522870c9593 0x142a590c55504d1)) (q (w 0x2a4434b4b23858e 0x94c2854a9181ea 0xb3405189ce964b 0x1c5437d887d150a) (w 0x198a051c5330a76 0x140c1688b278392 0x22c43854b29888a 0x127c50f8b1707fe))) (q (q (w 0x1c0429a86fb1652 0x1c3c37f8709132e 0xe5c2f1882d0146 0xeac0fc871106ba) (w 0xebc338807f073a 0x1b41f383eb0e06 0x149c27e849e962f 0x2c5c38a8b29890e)) (q (w 0x178c41680a30e1e 0x1c4403f835d072e 0x265c1d781f90ce2 0xe7438486ff0756) (w 0x1b438183eb07ce 0xb3c0ab8ac28147 0x7e41bf849d05a2 0x72c331437f861e)))) (q (q (q (w 0x1c3c43e837f094a 0x14e429b87150df6 0xfac05187130a62 0x28e382806d07ce) (w 0x2a421bfc19d0a51 0x1c441f680f5146a 0x28c21c844306ce 0x14d437d8a590e1e)) (q (w 0x28d603687050e06 0x142c54281c90949 0x14241c284e69523 0x2c5c57b8a84962f) (w 0x110c51a836707d2 0x14d437d8a910872 0x1c3c051806d0e2a 0x219c1a44a3594b2))) (q (q (w 0xfc4304c41b0c12 0x1c44577870d0636 0x1c2c1b383fd05fe 0x1c0421784390886) (w 0x1c3c51a87050e06 0x2c1a1b3c0a314b2 0x142c252849f02a6 0x29643878a3506ce)) (q (w 0x10ec38543678146 0xe8c05981f9159a 0x19c434b871100fe 0x1bec07b80f5157a) (w 0x1c0429b870f0a72 0xd9c38987050e06 0x2c9c167467180da 0xfb443d84471586))))) (q (q (q (q (w 0x28c38486ff0ce2 0x14e437d85310e2a 0xd9c38985370e1e 0x28c1f6467180da) (w 0xbf418881f88dff 0x1bfc55e8a8b0e22 0x27c4509870d0636 0x1bec29887150146)) (q (w 0x1c0429b870f0a72 0xd9c38987050e06 0x1a5a051c67100da 0xf0c1ef8851163e) (w 0x1c0438286710146 0x14c429b87150e1e 0x1b603683670e26 0x141c051c38109cd))) (q (q (w 0x19c619f804886cf 0x20aa34bc0b50779 0x5ec13a46ff87f2 0x1c2e1a7872c8e13) (w 0x1c7a389c15b0351 0x9043984715869e 0x27c60be82769057 0x183a509c3f908d9)) (q (w 0xa2428e4a358de2 0x209e41381a894b3 0x2a1605b80bb0a91 0x151a37cc23b0df1) (w 0xbea545c0b9017a 0x11e2548c3dd07b2 0x3c35f43398672 0x6da55ec7270026)))) (q (q (q (w 0x2455e4ac3838e 0xe041bb84bc957b 0x2c1e0be827495df 0x6e258fc3f915dd) (w 0xddc1b44b278382 0x6ec4a881bc86ef 0x2cae03f886292a3 0x10a2596ca1f132d)) (q (w 0x172c0e64b2f825a 0xcf419545cb85fe 0x2af2598c46d08ce 0x7bc1394abd8e4e) (w 0x2cd61518abc9667 0x2cde0cc819d0a59 0x2ad259cc1510285 0x6da55acad507f2))) (q (q (w 0xa5c55e4b3b825a 0x9d40338270967b 0x2d062c681a8967f 0x6aa5a1c9470b55) (w 0x27ac2824b458236 0x2d1e0ef84b093d7 0x83a5a4c603095d 0x131c11284af1252)) (q (w 0x128a494c5050a16 0x180c2584b4b8382 0x2d3603181088c07 0x14625a7c1f10989) (w 0x63449d447588ea 0x2d4e09b822096a3 0x2d5608381050379 0x109c21681510279)))))))) (q (q (q (q (q (q (q (w 0x2d66403861e96af 0x99a5adc1a10091 0x28ec232496b92d6 0x185c22d4a3b88da) (w 0x49408f893a8c2f 0x2d7e0ef84b296bb 0x10bc26385410935 0x1f622a0c50b0a12)) (q (w 0x250c2594b619222 0x2d960ef820a96c7 0x24ee16e84031275 0x82a5b3c1c91359) (w 0x9625b4c5b10196 0x2dae28489cd0586 0x10b25b6c19f0929 0x14625b7c01f0042))) (q (q (w 0x184425f46478c8e 0x2dce21c842896e3 0x9925bac11b034d 0xd4a0ebc1d70506) (w 0x14b25bbc2e70ba6 0x299c32b4b79891a 0xfc42584a6789b6 0x2df6221849e96f7)) (q (w 0x14a25bfc4db0cad 0x11b25c0c483053e 0x1cea19ec467067a 0x14ec4084b83869e) (w 0x227e44f81a69023 0xe5a5c2c1231141 0x2bbc32b4b878116 0x1cec05886a29713)))) (q (q (q (w 0x1d2405886b09717 0x2e3e0a98506971b 0xcaa5c8c47f08cd 0x67c23682750086) (w 0x199c0bb833d08ce 0x12fc03581f1139a 0x2e24282840d05c6 0x14ec3fa4b89897a)) (q (w 0x1e743bd87e09727 0x2e5e41680ea972b 0xcf42338b6d04e9 0xa044bf852e96db) (w 0x3c00485c692ff 0x6fc0044b998faa 0x6fc3334b9b8386 0x243614b9d8386))) (q (q (w 0x1d225cfc743001e 0x4140db4ba1869e 0x4640078009020e 0x6dc01d8abe9747) (w 0x4c5cf4abf8372 0x2e9659f8abe973f 0x9d25d1c0131745 0x2e9e0b78ba5974a)) (q (w 0x14b4294838509c9 0x191e32384f6870b 0x2400780130d8d 0x70455f4ba98eba) (w 0x12fc1bd84e8957f 0x2eb60cb84a29757 0x2ebe13b819304e5 0x10b25d8c575060d))))) (q (q (q (q (w 0xbfc3ab4bb387f2 0xfe42144bb58ebe 0x2ee603484c0976f 0x2eee0a9814f036d) (w 0x29225dec2fd0859 0xde41b44bbf853e 0x254e4a984e486f3 0x254227cc4f90a4d)) (q (w 0x2d2a5e0c1bd02e6 0x120c2334bc38912 0x1225e3c173178b 0x254c2714bc98686) (w 0x254e082822289c7 0x12825c1cb830e91 0x94c0044bcb88f6 0x2f3e0fa8272979b))) (q (q (w 0x1e7a0bac17504e9 0x136c29449839306 0xc7418a89fa97a3 0x2f561a0849097a7) (w 0x6ea5ebc34f0d15 0x5f45984bd9829e 0x2f760be846c97b7 0x1ac2553c4c7154d)) (q (w 0xd3c3c94bdf869e 0xbc41f24be18f7e 0x94c1684be385de 0x2cce5dc8b3297cb) (w 0x2ee62948bd50a55 0x2f565b781390375 0x6ea5b4cb690571 0x2d345f3c01d0046)))) (q (q (q (w 0x2fae110821b17d3 0x283a5f6c1731721 0x2fbe2838509061e 0xe041788a0f0a15) (w 0x6da1c0cbef09ce 0x61a507c197033a 0x2eec5f7c1bb007a 0x2fc60a9814f0226)) (q (w 0xff25f9c4310935 0xa6c1654bf5896e 0x53c0a682d297ef 0x2fe621c84a085a7) (w 0x12925fdc313122d 0x158406a4bfd888a 0x300618d83be97ff 0x106a440c15b1101))) (q (q (w 0x209c15c4b499692 0x300e0b38458904f 0xc2e187830b101d 0xda2602c4410851) (w 0x7c2603c307000e 0x84c2854c098442 0x14b2605c43f0aea 0x9244d64c0d8786)) (q (w 0x3046124821a981f 0x206e1f8881b14c1 0x304e3a683a30ce9 0x305639883a30ce5) (w 0x142a60bc19f0945 0x9141684c198492 0x1ac0fb4c1b8386 0xc6c3f74c1d8972)))))) (q (q (q (q (q (w 0x18c63188518983f 0x30860df82a50595 0x7da01ec03d036d 0x308e110821b00c6) (w 0x2f2201ec03d0375 0x374071852d006a 0x2c3458184b4984b 0x9545264c2786ba)) (q (w 0x18440968ba29853 0x5ec5a64c2b8816 0x17225a6c27304ea 0x72455e45818b02) (w 0xb941ff4c2d8396 0x19c601c867087ff 0x199a4aac53512a9 0x14c42d646678026))) (q (q (w 0xbce17989fe8b5b 0x24ea37cc5310df1 0x14dc5f9493b8206 0x298e4828a6293ff) (w 0x208a1b2c2db06c9 0x14c44ec48238a6e 0x157e174855e93b3 0x15025aec0fd16b9)) (q (w 0x11419545418a66 0x199a5f9c46508ce 0x7bc59946678232 0x157e177855e9667) (w 0x25fa573c53515cd 0x9fc401497f8a6a 0x30c60cb8490985f 0xc1a3a1c743173d)))) (q (q (q (w 0x173e40783f90b9e 0xb2a5cfc3f10839 0x109459c4c33923a 0x65c0c34425804e) (w 0x87261ac1b7007a 0xbbc4964c378122 0x4400a86c6925b 0x30ee17f841e9873)) (q (w 0xbdc61ec40f17e5 0x502620c40b187f 0x1282621c1f7000e 0x1f9a622c40d081e) (w 0x128a623c7a305fe 0x741104c49986a 0x24b6496844e9897 0x7b45d481710221))) (q (q (w 0x15d422841119872 0x16841214c398852 0x1140c145598ab2 0x60a2d0c46708ca) (w 0x234c56a80450322 0x313e1c48076989b 0x3146233833d0929 0x3c5aac01316a9)) (q (w 0x6fc0e181191736 0x3c00985fa98a7 0x10b22fdc7d90012 0xc6c1e04bb19762) (w 0x1ec426487b498ab 0x316618d845c98af 0x31a62dc4890945 0xa5c5d14c5d80c2))))) (q (q (q (q (w 0x31860e48c0e98bf 0x9ca631c06104e5 0x11ec4ae46e18dc2 0x25f60e5897c98cb) (w 0x14b2633c47b0945 0x4c43084c698912 0x31ae0f586951756 0x1292636c35d095d)) (q (w 0x138c3834c6f888e 0x65c1384c718912 0x2cc1e685d898e7 0x270c0a686948bb3) (w 0x31de109827098eb 0x1fc463cc34f0f3d 0x3c009810a98f7 0x41263ec40b0012))) (q (q (w 0x4640078c7f8026 0x320e0df89ac9903 0x321635a83cd0f85 0x1cc2643c1af0595) (w 0x70c1654c898992 0x31a646c2531917 0x323e59f82750086 0x1c82648c07f1619)) (q (w 0xbac1c74c15982a 0x1312649c2e505c2 0xa743334c9580d2 0x88264bc27704ea) (w 0x8c10e4c99804a 0x87264dc1eb0d2a 0x3276011812f0cce 0x2c3264fc27904e1)))) (q (q (q (w 0xf7c0634ca18746 0xe1458584e49947 0x7c6254b0b9772 0x32961d780909897) (w 0x25d2653c1eb09cd 0x6f2654c2770076 0x180c20e4cab826a 0x32a665482708c07)) (q (w 0x9da656c1990079 0x18410e4caf80c2 0x32ce0f482709963 0xe1265ac963105d) (w 0x119a65bcb0b033a 0x29b265ccc51033a 0x24b42524cbb86ba 0x32f609b821a925b))) (q (q (w 0x87411081310ccd 0x33060988bb0997f 0x330e29881790b59 0x194c1de8aa70a35) (w 0x146e41b88150bda 0x3062553c1cb0949 0x331e2228cc586ce 0x142a0acc43d02b1)) (q (w 0x1104664c5070146 0x3dc1684ccb84a6 0x141a667c251199b 0x77c1064cd184a6) (w 0x18c631884b099a7 0x31f2668ccd118f9 0x77c3184cd5849a 0xae2318c5350502))))))) (q (q (q (q (q (q (w 0x4c3374887910e 0x1a140048685001e 0x335e13184c08d0b 0x4c0078009002d) (w 0x4ac1104cd98f9a 0x5bc59f4cdb8496 0x4c004810699bb 0x3c00486d099bf)) (q (w 0x1c7a368c7970026 0x141a670c7990246 0x2102671c529093a 0x2c43534ce59106) (w 0x33a6075883f19cf 0x210265dc3f11975 0xb2a30bc1670c2e 0x86c6164ce399c6))) (q (q (w 0x33b621c864299d7 0x48c2588633034d 0x77c67685c307e2 0x41463e8ceb040a) (w 0x72433181670232 0x259466c82710d86 0x3c0048b99020e 0x31f433381190026)) (q (w 0x338c263841109b6 0xb2c0e48a511196 0x12c421786008c67 0x48c40c891f083a) (w 0x170c2d485a707e2 0x68c0b38ced04ca 0x198a300c1df040a 0x259466c86011586)))) (q (q (q (w 0x41c14d874304f2 0x31f433388d11732 0x4c0078009020a 0xa9408c84eb16c2) (w 0x86c55e46018c66 0x4c00481050c02 0x13ac5b0800f0cce 0x180631982a50232)) (q (w 0x198e206840f093d 0x11142838521094d 0x180630081cb0c66 0x25ca319c4db0a0d) (w 0x184c202497382ce 0x294605f8ce68c27 0x13fc561c44314dd 0xb0408c84a7081a))) (q (q (w 0x338e3008253054a 0x338c24f84ff0a51 0xb1c1f64ce38c02 0x265c282851f094a) (w 0x122408c840f090e 0x339e300825319c6 0x293c43d82c307d9 0x265c67384ff0886)) (q (w 0x103c24484870232 0x1806300825319c6 0x6da527cc451745 0x19fa671c11b02b6) (w 0x2672673c08b00fa 0x2334135499d8246 0x59c39548cd841a 0x61c0dc4ceb8e2e))))) (q (q (q (q (w 0x1a6a677c005003e 0x33bc0a14cf18166 0x1cf209fc14f027e 0x1c82679c67500fe) (w 0x33d6673867300fe 0x33de0d4883b107d 0x3c00980090b85 0x4c5cc47c98f92)) (q (w 0x33e61d18b109733 0x1fda67dc123113d 0x48c3f24cfd83be 0x59c67b4cff8e62) (w 0x332680c7eb19ef 0x83a681c011002a 0x2c42d24d058116 0x24ce09189329a0f))) (q (q (w 0x20d25e2c1771789 0x1ff42b54d0982ee 0x8bc15d47fd857a 0x99c016816c9a17) (w 0xd0c24a4d0d84ca 0x34462208b249a1f 0x19524d3c9a70ad1 0x220c3894d1393a6)) (q (w 0x2d7e1ae8b5e8e27 0x167427b841716c9 0x345640a852f0c8a 0x345e208840d0a09) (w 0x210439581230fbd 0x14d451a4d198356 0x14ec29c87f2946b 0x34762388c029a37)))) (q (q (q (w 0x2a7268fc00d03e1 0xbb45314d218462 0x1b42176c2e505c6 0x7ac2604d2384ae) (w 0x21ae43583be9a4b 0x25ba2dbc5b7139d 0x283a4b7c72119ea 0xa2c5434a0f826e)) (q (w 0x4ec04782208517 0x34340868128950f 0x334c0ef8b650036 0x1e92086c5a30196) (w 0x8ac2a54129907e 0x5ec6544d27846a 0x34a6061885c9953 0x2d1a695c57505f5))) (q (q (w 0x2ec25a3c7b118ae 0x2fc3d24d2d96de 0x34c60a686429a5f 0x48c3d583f91441) (w 0x2ec29f4a218236 0x1e9443689a09a67 0x141a69bc1271a6b 0xebc2844d398872)) (q (w 0x30160968c049a77 0x1d5c14085351a6d 0x2b9c3ab4d3782b6 0x1ebc47484a49a7b) (w 0x2c86590852e9a7f 0x1b5269bcd370e79 0x350e0e28d418382 0x28d20bcc1790a31)))))) (q (q (q (q (q (w 0x2d2a6a2c7571152 0x111436a8b4b88fe 0x8bc33f83af0a16 0x34326a3ca35044a) (w 0xfbc2be841d040e 0x11bc23b84670ab6 0x194c2aa88190a32 0x14d440a852f14c2)) (q (w 0x10bc113822d0502 0xebc284850b098e 0x28d4112822f0cfe 0x1e9c3d58d470f5e) (w 0x351e3d681a30da6 0x2e246a4c4c702f1 0x351c46983f908de 0xa0429a87211a8a))) (q (q (w 0x2d926a2c7ad0eae 0x15fc0864d478b3a 0x20c01685470af6 0x334c13282670036) (w 0x77c06585a30416 0x14d4369876f1262 0x351c32c410d8502 0x191c28c8631082e)) (q (w 0x143c3d988a918ae 0x1ec43ab82810a6a 0x352428444178e42 0x894117867f125e) (w 0x119c2378417146a 0x1ea43d583fd067a 0xa0429a87210ee2 0x4343ab44178eae)))) (q (q (q (w 0x3432086c7210f62 0xfbc2be84b11242 0x11bc23b84670ab6 0x131c40a86530a32) (w 0xebc285850911d2 0x8b4113822f0cfe 0x104c08682251152 0x14d436987a7082e)) (q (w 0x77c3d687570502 0x68c6a287210f62 0x105e2378a74821b 0x1ebc2228d410945) (w 0x194c28c846f08e2 0x131c1d7850b102a 0x22a4117867f097e 0x1c843088a35044a))) (q (q (w 0x114c3ab82810a6a 0x15ee67a80e88ab7 0x142c47484710a81 0x22a4117867f075e) (w 0x15062098a35044a 0x1d5c14087210ab6 0x175c1b1455b821a 0x12c425a856f099e)) (q (w 0x250c0b080b7017e 0x14d4093897f0bee 0x28d411682270502 0x1b4c3d387ab07e2) (w 0x1c843d881df0eae 0x34dc086855b0a82 0x1cf43ab82810e42 0x252c2b1883e821b))))) (q (q (q (q (w 0x16aa0b0c2810a6a 0xd8e05f82671012 0x133e3d280bf0bed 0x1506262837b06d1) (w 0x3d43d781c7059d 0x15f615186d48ab7 0x83c0a18ccf19e9 0x6dc4fa811b003e)) (q (w 0x1ecc3d781c70372 0x56c43f85310a66 0x159c436854f04d2 0x2fc390883f0aca) (w 0x21fc299855a8aff 0x15fc13c82890d4a 0x94436a455b8f4a 0x3c416782d10546))) (q (q (w 0x175e5f78b3a8aff 0x156e39e855b0219 0x83a318c11b036d 0x21b42a7826919c6) (w 0x1b52323c5650ace 0x142c2518445033e 0x71c46582d107d6 0x14c429987b30f5e)) (q (w 0x43439e87a510fe 0x15f2086c55b044a 0x156e07a82cf17ca 0x15f60e181bf0da9) (w 0x3d4166457f8afe 0x24c65a182689013 0x27a24a5c34f0f21 0x10ec252497f845e)))) (q (q (q (w 0x2d0e043853e946b 0x16c42d18d2f04cd 0x14d408681d5057a 0x338e3ab873d0502) (w 0x1816697860501d1 0x1812686c57d059d 0x3d467a8d0d04f2 0x4340ea873d0afe)) (q (w 0x2c44eb457f99c6 0x15fc35282890c0b 0x43608681d50e7a 0x1eca2bfc2a90da9) (w 0x131c49f49d79a42 0x2ade55b84c0927f 0x350c671c94b0f5d 0x30d461584be9a1b))) (q (q (w 0x1ed4251852108f6 0x14942514d37821a 0x1ed41548d369a83 0xfe40c34d37821a) (w 0x2cec0968429007a 0x13dc21784310f56 0x22a415d85b30c92 0x149c0e784c70f66)) (q (w 0x1d5c29d810d0f6a 0x5442408c349a8b 0x95c4e68633125e 0x35264548a889a8f) (w 0x1ea46a285211a8e 0x15fc15482790ee2 0x1ebc29d810d0f6a 0xf7c3ab8d0d1a6e)))))))))) (w 0x2bfc10d0f6a 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125355869667463),(7,125355869667467),(9,125355869667475),(11,1053922586415644778),(25,1914070526381473803),(30,96768768655499),(44,127242468005662085500534803),(45,7969948304129337295001),(54,1425454),(81,138554908754137),(100,12483526811),(101,3383607),(107,8154433764214355263641),(115,23018553366),(125,80273610948643),(130,873790146729820294),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(134,837769597994115158),(135,14905419600110310195234),(136,4929100957977402469016370397888576),(140,13087637672),(147,3408000),(148,19193839675),(153,1121530463808970968),(158,819750800968704134),(159,579425458483207871248723181735),(160,1035923583082487942),(161,1035927981128999046),(164,1080992019110232241),(172,8892371076208808763558),(176,68725584175163),(182,10994736874783114616842),(186,846779545893945483),(188,576529479565672508),(193,837765199746654346),(194,1053937981860438154),(195,1053944578930204810),(196,1053944579064422538),(230,103367400792108542938767439),(231,1139547611231781084),(235,11585118260682304167978),(242,11289668611578937106450),(243,11289920815357093109778),(248,102266796662930),(249,133053390700723),(250,133053122240658),(251,133053390676114),(252,133604085973038),(257,1441253594174595132),(305,1053958323832209555),(325,123617277192009961460531234),(361,869298093518282912),(362,80273610948675),(371,1769969634775760962),(374,138555110088899),(377,9298280542513911234761),(386,1468229559387742214),(387,13423403142),(388,15436669062),(389,1094503917571219657),(401,12175328513094859710474),(402,12175328519691929477130),(403,1414180314733232170),(404,15705145547),(405,13691871370),(406,15705137290),(412,1639378441600868396),(414,129207784546474),(433,50031806079026),(434,34458075595187426402336786),(435,9298280542513307263160),(436,14228807826),(437,38689869442725882091987023),(443,14564352146),(444,14832787602),(445,133605831123122),(447,1139544858761240749),(448,623997044361407791260415492263),(450,1139547061408858300),(455,76171182131347189529133243),(473,1288079527045734425),(489,30226576990133590396780572),(496,9335079443521531822237),(505,194620672491619),(506,194621209362531),(507,194621209395299),(509,1058449279075893421),(510,16242229475),(511,16242262243),(514,1621361844068098088),(523,136905372786797),(530,128106460790951),(537,1135039612953878729),(538,931039717589282765553613455448),(539,13724936103172250435636),(549,1292599619347955737),(550,1080992019110232232),(551,1117020816129196200),(552,1117024664621220008),(559,2809984),(565,75264192600716640590872729),(570,114852675792886373519163437),(572,13429788193594314162220),(583,1135039063399416012),(584,1080994218401956012),(585,76171514199766513923948765),(586,1135039063399170220),(615,576508035330433074),(619,1040432681274646678),(620,100616656593031),(625,1117027414004564156),(626,136355885498580),(627,138554908754132),(628,138555110105300),(636,139104597278893),(650,1139547611097555145),(653,601692661014597148005957599258),(663,3539072),(670,14905550244087023403072),(671,14351864145614343323654),(672,133605830836370),(673,14315123789751604543522),(674,2312442300355490579888528234397714),(675,14942159955973048975366),(676,15089733908562725388294),(677,15089887040847405711394),(678,21139677226),(679,3449143),(680,1616823056242884630),(681,3514655),(682,3547451),(683,170982648586296),(684,2028399433919380983149711151349784),(685,1121502421899780182),(686,3547417),(687,1139543762806857929),(688,3416349),(689,3383583),(693,157236001693722),(694,3547158),(695,14794739135668052885538),(696,3187043),(697,3187015),(698,127008761258150),(699,1787984033285242946),(700,846779546028261515),(701,157242377830426),(702,106114751782998),(703,40379195062608277376076941278508687446),(704,2711851),(705,11179569179663431901240),(708,3154427926),(710,3547439),(713,1441255793197850680),(715,2548015),(718,3547447),(720,8707921672960638042284),(721,3383611),(722,157233853972505),(726,14020088512500852293692),(727,80273610948709),(731,4722758331775112658969),(732,3547457),(733,3285347),(734,247613398103490317664657686534),(735,3285353),(736,1824012830304206914),(737,1035908187906162790),(738,1837523629186318402),(739,1089951383434608754),(741,34760417753075723381891146),(742,1562797455048327190),(743,1094503917638443208),(746,13355960682703672369226),(747,579425760714622238660811366566),(748,37783396492986990186438681),(750,950360688727310483),(752,3514711),(754,1121502422705299632),(755,2842650),(758,3514715),(762,1080944184179867760),(763,576493741612089370),(764,702641815480746012),(765,136350985945208),(768,139104932995265),(769,35063091988392191935791142),(770,32989308665885),(771,869295345343209638),(772,3837386691974577864774),(775,1441220604597854264),(776,15705358563),(777,297139463225707137219013656616),(779,486447588594638895),(781,3481963),(784,819750801304248454),(786,13466573562360965169186),(787,9334921798841869369497),(789,14020628948305098670140),(790,3481969),(791,1544791853705740358),(792,96768768688167),(793,1139547611231748280),(794,35063092006408789468790858),(798,1139516821147566234),(801,8560329705972183711912),(803,5821487364034576348701665182040086),(804,3449209),(805,1094478076094898330),(807,190773857886268),(808,11585118278274758623261),(810,1558314196654506013),(811,134156727894228),(813,1121523315976634537),(814,1044962122311205058),(815,576511335945879581),(816,1085497268340605101),(817,1974501),(818,576509136654090262),(819,125356339462312),(820,1288079527045980185),(823,684627416971264024),(824,13624508557),(834,94569275523096),(842,1094477526137757862),(843,12765561280206010277917),(860,1139544862318362829),(861,3407898),(863,819735405792378934),(865,837749804301860922),(867,864771402066083904),(868,2842752),(869,4722848418613416312911),(870,132505983885488),(872,11544100942),(874,11544100950),(876,80273610948698),(878,30790016974873),(880,70729097265498520043225259),(882,1135039612953886924),(884,6936818042712114741386),(886,8929061901822569136274),(888,2629760),(890,138550009200764),(891,1504261105521385542),(892,1441220608355999797),(894,175934276632641),(895,614091710584585833374241325254),(899,1139544862318100653),(900,846779546028163211),(901,131953609793590),(905,28522668079),(906,12214738998),(929,102266125484090),(956,63145347976549744055532091523723911250),(957,1504258906229694538),(996,126455381295206),(1022,4722758331775381331994),(1023,136902151168153),(1024,2941231),(1025,8590467132),(1026,157236270161942),(1027,238052857880632),(1028,106115490054301),(1029,11843386222602074521656),(1030,4722911482203211309112),(1031,1094503917638443206),(1032,4169450606597081784362),(1033,13872496542763753201752),(1034,3383424),(1035,576527280542253112),(1036,3481959),(1037,4722884455657577693222),(1038,8486326530506415587462),(1039,100617260703894),(1040,3088512),(1041,544999334170386520),(1042,15200693644017212915768),(1043,4722659249834531610666),(1044,4722659247634904334374),(1045,9150404751430072582169),(1046,3547423),(1047,1058448728514674830),(1048,1360143716006092842),(1049,103366643630123),(1050,1094478076094898346),(1051,3506304),(1052,2351232),(1053,2482463),(1054,101167351095319),(1055,19193880635),(1056,166033436925999),(1057,8965991420966902775942),(1058,11437526296992653131814),(1059,11806492736650255753272),(1060,139104596893867),(1061,50583642456093),(1062,38688024574646132826062890),(1063,468430992672481327),(1064,139104396075240),(1065,1044962122311065775),(1066,2629654),(1067,70373106745366),(1068,851266649557827642),(1069,1121530463808848073),(1070,80273610948694),(1071,4722911480553876947000),(1072,3481935),(1073,48384350666774),(1074,1085473625417785504),(1075,3514703),(1076,1396163716999209010),(1077,27808651491857247890653210),(1078,3416379),(1079,2580767),(1080,3121499),(1081,1134987379708313724),(1082,9298028310144627245212),(1083,247613398103490327562007412770),(1084,3440768),(1085,1139536064882999490),(1086,1139531664957218976),(1087,8590680123),(1088,1040432131049119787),(1089,3481903),(1090,28521652262),(1091,4722659249834531610662),(1092,199018786103370),(1093,2810167),(1094,1292563883072208918),(1095,16980418780),(1096,3449175),(1097,2810143),(1098,1044962120432017583),(1099,3039579),(1100,1292563883072307222),(1101,10588949044705714552854),(1102,75264524651118265860980930),(1103,70371898638374),(1104,8590319654),(1105,29058523174),(1106,23018725414),(1107,869298093920985248),(1108,1116998272918667321),(1109,1040432131183337622),(1110,3416445),(1111,1121515066820493479),(1112,1044962122311344322),(1113,869298643810304046),(1114,7121285487298574753916),(1115,396364600662245398),(1116,1747451636638908482),(1117,69823878671836992849109138),(1118,16980418748),(1119,1139547611231617208),(1120,1139547611231355033),(1121,869297544769192109),(1122,133606032556210),(1123,1139516821147631770),(1124,103366643826827),(1125,1085473625686343855),(1126,17833722122377505911554070),(1127,18136064257745605194104854),(1128,1139547611231699122),(1129,1094504467595583658),(1130,3416411),(1131,2842967),(1132,1094503917571162290),(1133,20871069718),(1134,136352327803005),(1135,9298280537558256320614),(1136,29058351126),(1137,1139547611231748312),(1138,136352327802993),(1139,2744607),(1140,1121524407836917846),(1141,101167351906343),(1142,1085473625686253728),(1143,1139543209829310624),(1144,1135039057694302232),(1145,1040432130981970062),(1146,1089997560506671187),(1147,1134992872366907451),(1148,8389140509),(1149,1089976668779077696),(1150,869298094457725081),(1151,15503745190),(1152,70373106712598),(1153,132506990731433),(1154,16309330130),(1155,132506722082989),(1156,132502963691687),(1157,869295345141883022),(1158,1048602),(1159,1048598),(1160,16711983288),(1161,842274297670213779),(1162,132505715417264),(1163,129206173802669),(1164,16174678121),(1165,94905289007684416478355482),(1166,1116994424628682904),(1167,3449203),(1168,3039547),(1169,3383667),(1170,16174678125),(1171,132503567728809),(1172,5050894460773731803735194545209366),(1173,103366643761203),(1174,5111781311226231937892171847663784),(1175,9187505488733100589209),(1176,270248416054034454),(1177,3800281511003225972778),(1178,170977212579878),(1179,8633918497494601515146),(1180,16616688732438838669006218255830958086),(1181,29922832695026112912244742),(1182,2170465435547780508135207559380998),(1183,13873055053439984148536),(1184,1094477526070411325),(1185,3416435),(1186,1670866251771428886),(1187,28789915670),(1188,14020376746725965987948),(1189,925782),(1190,1855553423609962525),(1191,13651153631026661179442),(1192,8633913992245169733770),(1193,58639654561363699512197254),(1194,175930249584699),(1195,1116976274834137143),(1196,76171218835662161023672476),(1197,9150422825756194070571),(1198,1139540462862344379),(1199,13208332681418425950255),(1200,129207784136843),(1201,129207784038539),(1202,1139543212648317098),(1203,1666466560019808306),(1204,139102985822269),(1205,18136064262251954405949466),(1206,1139544862318485724),(1207,55011733120625275260305434),(1208,1400652473420890154),(1209,32644945066126123295170586),(1210,103915594293390),(1211,11585073225236054728730),(1212,13355929156954310008879),(1213,3416427),(1214,1085473625686335657),(1215,292764215704494102),(1216,132506990731465),(1217,1135040155125456974),(1218,13873000952519625211960),(1219,1139544860908855483),(1220,9150449786876590481433),(1221,8707854100274663620672),(1222,131954280882240),(1223,3449191),(1224,70125667395848190443806784),(1225,9150670557827942875336),(1226,2066283060076317294614),(1227,1121521666105114818),(1228,113643749955257344492765209),(1229,3023159),(1230,31435871654542306642878486),(1231,136903694680169),(1232,1414180314800414762),(1233,1121515066820534441),(1234,1914089222441615402),(1235,19260629034),(1236,8154415755863763951803),(1237,9150454358654328242328),(1238,869297544769175725),(1239,106114683740217),(1240,16106864719),(1241,1094477526070509718),(1242,136905573728361),(1243,1094477526070542490),(1244,869297544030929050),(1245,106115221528736),(1246,16106831951),(1247,481918149437284378),(1248,139104060407869),(1249,73450729886136926427529384),(1250,85767678812187),(1251,14564253830),(1252,8892393620596365664417),(1253,133605831188693),(1254,136905573990569),(1255,157236001456153),(1256,1094498968359362743),(1257,2842911),(1258,2580506),(1259,1116963082103955511),(1260,563016481593032760),(1261,576511335945879578),(1262,235851082842137),(1263,247615514018881117781284241414),(1264,1121502421899804825),(1265,1099011915513651410),(1266,1292566082363932698),(1267,3210003717241516040217),(1268,30790016974870),(1269,76171514204269013838307544),(1270,1441220604597829661),(1271,828762948696940713),(1272,1058448728716075162),(1273,13356005721448725102666),(1274,136905372786864),(1275,9335169527061367455956),(1276,414381198463688726),(1277,247615514129579597171806781446),(1278,1026940025743884441),(1279,1657391190910009447),(1280,12765628834750780792861),(1281,106115489857593),(1282,70374582861849),(1283,157234122432534),(1284,1099011914909311159),(1285,2809878),(1286,114852675792886373922201692),(1287,1067480117562171565),(1288,576509136654090295),(1289,1094503917571096746),(1290,1612413468148555846),(1291,517963990832963606),(1292,8590147606),(1293,396364600662482970),(1294,70374583099418),(1295,132506923630797),(1296,601711705544057465271956660263),(1297,1085494518957400233),(1298,70374851567638),(1299,1139539913106604205),(1300,85220741799991),(1301,1035925232752582790),(1302,1540279456911474713),(1303,869297544769020057),(1304,576529479565672540),(1305,13208413754460270772294),(1306,132506654941360),(1307,1139516820946133145),(1308,1121523865061171353),(1309,8670987639222433071242),(1310,576493191252230170),(1311,9335151511563212128460),(1312,70374046384198),(1313,576491542320398358),(1314,481935743771074589),(1315,1139539913106481325),(1316,1089974476467519658),(1317,132504104698025),(1318,106115490054297),(1319,1085464278964994216),(1320,10469466139),(1321,1950088878576943126),(1322,5132066196407620016681475903127746),(1323,8486331036855090659496),(1324,114852675792881974466011165),(1325,15090724729621026455562),(1326,1121529914053157077),(1327,4722929491653046165533),(1328,3473536),(1329,9298276039463033012434),(1330,13208386729564038815814),(1331,1139547611231781090),(1332,119309965164728),(1333,139104530301141),(1334,2170475350252355925755882562535503),(1335,9335151509363786055874),(1336,19193880605),(1337,13873000952519625441368),(1338,136905372827879),(1339,101167352135815),(1340,1121530462130938039),(1341,19193847833),(1342,1288079527045947421),(1343,76473708761179824573751496),(1344,43435675926554),(1345,921139219441970303187357958226),(1346,15089733922307694616582),(1347,1040432681274515591),(1348,70373106745400),(1349,14942272563556993163270),(1350,47832514355250),(1351,74962256293719262832951367),(1352,1026942224498704541),(1353,16617114724944771795730637837180223498),(1354,8590647321),(1355,1085496718383251629),(1356,12765709907790410670109),(1357,262474119589653374185372729350),(1358,8590467128),(1359,2629658),(1360,576496490458316826),(1361,132506923172013),(1362,576524531696156754),(1363,132506721984681),(1364,1666430276203339858),(1365,127558852591655),(1366,132506721919145),(1367,8590680093),(1368,1139544861915447469),(1369,916150893263714542975009439826),(1370,76171292834334579537576138),(1371,104581086502245966033936410),(1372,623996742166823858302160109778),(1373,1139539913106366621),(1374,100067102228534),(1375,72844938756707061037490322),(1376,626472622208501129054197973186),(1377,626472924513770035003550105794),(1378,1666466567536140370),(1379,66526292623385),(1380,1544798451580813394),(1381,284758853980834210783664201807),(1382,3800425643785433858070),(1383,1504250109599760391),(1384,8855306451275415355552),(1385,1085473625619144864),(1386,1094504467595583690),(1387,19193847863),(1388,8966180598543021744322),(1389,8929066404872709161106),(1390,1139516821147631786),(1391,846779545692643467),(1392,1058449279075721355),(1393,12765628834200420999227),(1394,104576326629737570555781179),(1395,8389140539),(1396,1121523865061089449),(1397,1121523315305275561),(1398,9335174030111171870889),(1399,133605831155925),(1400,1121502422705299616),(1401,9187573051525080752340),(1402,1288079527045980215),(1403,132504104575136),(1404,1085497268072095913),(1405,1094477525197996179),(1406,14757656497436332810258),(1407,1121530463137759433),(1408,74962256293719262833090758),(1409,3039575),(1410,1666466560019677234),(1411,1058449279075868826),(1412,1121523315305160857),(1413,76473708765688922161774764),(1414,12618090910408166268950),(1415,12618090910408166268998),(1416,517963990832963609),(1417,576527279736946744),(1418,9335147006313780453588),(1419,9298280542512569057464),(1420,1139544861915709645),(1421,1049444828398821536),(1422,4612167953620597448730),(1423,1094503917571219669),(1424,576493741612023834),(1425,9187523502581115920545),(1426,1121523865061171369),(1427,1085463729074946190),(1428,9335174030110165246157),(1429,48384350666777),(1430,75264524660127665212825794),(1431,1044962122311000233),(1432,129207784259722),(1433,1099011912359174291),(1434,7121294492848293650486),(1435,139102986313901),(1436,1049465169229701254),(1437,1040428282691272873),(1438,7121294495598012334134),(1439,103366643761299),(1440,29058523178),(1441,117570471175457089647689738),(1442,20268245039),(1443,916151800326586246175534833719),(1444,35063091988392191936053318),(1445,132506923163821),(1446,58639839069350577686372486),(1447,8966135548799832473746),(1448,16616688737389691836617105506075492358),(1449,1040432681274695830),(1450,564559297273519852171732009094),(1451,8523413684433464967302),(1452,199569950908472),(1453,130305819254922),(1454,2089335797133173826439968242941962),(1455,111829918476942290041921591),(1456,15369437304),(1457,1878064824006098994),(1458,11437499272096421175334),(1459,1085473625619234989),(1460,38688024574644483491512358),(1461,75264635255000071962632344),(1462,76171182131347188388020378),(1463,127008760782983),(1464,1099011915446534322),(1465,1121528813870399654),(1466,166037463359530),(1467,4132521078658400092226),(1468,1139531665762648237),(1469,13651113095330943262770),(1470,136905372827849),(1471,1139547611231699156),(1472,1139544861915439277),(1473,16107651130),(1474,70375656841263),(1475,1540279456911474743),(1476,9187577560622870315190),(1477,102265051004955),(1478,1080966175620202523),(1479,1121530463204548777),(1480,1085496717980573866),(1481,1135039056150757441),(1482,12323506031599903498314),(1483,3547162),(1484,1089996465693327474),(1485,1026926829792256135),(1486,68915929924027608517173394),(1487,13208386729564038815782),(1488,131953878229050),(1489,1026917483809177768),(1490,7158183480145401471146),(1491,7158183480145401471149),(1492,105564660367424),(1493,1135043461848514738),(1494,132502963724459),(1495,102816283992218),(1496,127008760971398),(1497,1094503917571063974),(1498,1035933472713662528),(1499,1094503917638443174),(1500,9335151511563211866284),(1501,101716571013289),(1502,127008760971335),(1503,9335142475223409205418),(1504,6862977020473640075402),(1505,139104395583661),(1506,1139539913509134509),(1507,1139539913509036205),(1508,130303671771274),(1509,1139543212648366256),(1510,9187505475537685807239),(1511,8929070911221920907410),(1512,1139547611231781052),(1513,247615514129579598823825883142),(1514,1040455770549117063),(1515,131951596527640),(1516,833262699832221838),(1517,1058470169796796554),(1518,1058470170803527855),(1519,131951864963100),(1520,1966170),(1521,138553297805468),(1522,1121502421899878560),(1523,96768768532615),(1524,7158142941701373878410),(1525,58639691477384140665700490),(1526,1085496717980590253),(1527,70729023428980979902275750),(1528,1053944579802652841),(1529,129758144512204),(1530,134705611301043),(1531,1139516821147680944),(1532,1121528814205984944),(1533,129205301256267),(1534,136905372336297),(1535,1878051626175143962),(1536,12765628834750780792858),(1537,13355929156955920621615),(1538,1121523315976298665),(1539,116562394153159),(1540,6863017556168821358738),(1541,75264155684704996470218931),(1542,139104060145757),(1543,9187347846252058771629),(1544,1121502422369714342),(1545,9150422813659485626426),(1546,1116992773347287094),(1547,132503836164269),(1548,1121523865061171383),(1549,869295345141883040),(1550,134704335896755),(1551,9298212923638247186507),(1552,1139516820946280621),(1553,1089973376754573478),(1554,76472675504789026187223188),(1555,34760233285634986286137366),(1556,136902151209113),(1557,8634098640380251963559),(1558,1085473625283633206),(1559,70373106737181),(1560,1080994218401956011),(1561,74960522106096258035064984),(1562,8744810635517526139046),(1563,6789226075723660411014),(1564,9150666051479267508390),(1565,13208337187767973437478),(1566,129207986045132),(1567,15772459234),(1568,1925349),(1569,73148498426726920123383975),(1570,16175112368),(1571,1135033558256771143),(1572,8892384588107202551974),(1573,101167351849095),(1574,73450951463264431780536494),(1575,134700376170642),(1576,9298240006267967209642),(1577,1026926829792256142),(1578,12765628834200420999194),(1579,1135040155125456982),(1580,13355924648408021327914),(1581,139104395591853),(1582,85772310077578),(1583,68915893012529460567990440),(1584,9187564022332975931565),(1585,846779546229465235),(1586,9335137998014611202235),(1587,139104396075184),(1588,1139543211641372845),(1589,623996742166819330510323900585),(1590,13651113095330339184727),(1591,132504641470633),(1592,9335169527061702738093),(1593,1067456478330634413),(1594,73450729886136926427553966),(1595,6936818046562217574567),(1596,16241279089),(1597,16242311282),(1598,15235121320),(1599,68915929829445968357048454),(1600,1026915284316119174),(1601,869297544769167533),(1602,1116978477884440669),(1603,7121289990348647784615),(1604,9150404784419448447030),(1605,869298094524981417),(1606,1121502422705234089),(1607,914334090999971996),(1608,12618090910408166268953),(1609,1135039063264878779),(1610,1094498966211616915),(1611,8412557564211637756058),(1612,896317493198766215),(1613,1094477526137757831),(1614,8412544060559849742471),(1615,102816283967549),(1616,103367622207080622914215958),(1617,1139532212162674826),(1618,1121515614361501830),(1619,9298262511619103187123),(1620,842270998598623371),(1621,824254950485901447),(1622,851276548451647627),(1623,842270998262898835),(1624,828762948696760467),(1625,846779546565165203),(1626,8670987630975357599883),(1627,76473708765688922161774769),(1628,9298240006267967250602),(1629,284758551638698843234070356047),(1630,1040432681274720431),(1631,8523422683936205406358),(1632,1040455771018829958),(1633,563016481593065532),(1634,76171514204269011489194167),(1635,623997044361412274516124950697),(1636,1135044011537268920),(1637,9298280542513239957673),(1638,106115221553305),(1639,106114684625049),(1640,9187577554575019221164),(1641,11437499272096421175318),(1642,1121521114201645228),(1643,73753441168057331587858579),(1644,128654404550762),(1645,824254950418882710),(1646,846779546028318867),(1647,8412589090508742393994),(1648,1035927975088218151),(1649,1966166),(1650,233653402034223),(1651,10200997911),(1652,19194413115),(1653,8633913996085943459883),(1654,75264524642109965081100456),(1655,70729023428980979902242951),(1656,837755298705260571),(1657,102264782405655),(1658,12215058455),(1659,58829979476015),(1660,544998782938046489),(1661,576517380843626538),(1662,9150674997644418801715),(1663,9150620988537844391975),(1664,8929278036666497851439),(1665,13087752347),(1666,1396163716999208998),(1667,1288061932712206361),(1668,8966176069101918019757),(1669,11806492703664571342873),(1670,11879702614),(1671,1135039063398908045),(1672,1121523315305357481),(1673,1292601818639646749),(1674,2596448045820012860178164420640823),(1675,16711983320),(1676,11142887389289425362991),(1677,136355549028417),(1678,109412398870107956040917039),(1679,102266796662923),(1680,70376864882743),(1681,1121498023584800846),(1682,1099011913835569335),(1683,123617129618052973334986786),(1684,6899789433930282745942),(1685,69823878815972524104892582),(1686,127008760971407),(1687,5771845659),(1688,70126220951324129169359015),(1689,117570471193471488425607174),(1690,1878048327640506410),(1692,1121530463808970936),(1693,136905573728409),(1694,105561505579067),(1695,1121493071755526230),(1696,1139543211708489904),(1697,132503030849622),(1700,74960485185556819997106236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084361,get4 s2084361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c05480730125 0x30d45f8891519de 0x121c23d82fb0daa 0x316c295852d09be) (w 0x1ea43b8810d0f6a 0x245659c84a48153 0x11ec61a8cef146a 0x316c05483e10946)) (q (w 0x4343da87710f52 0xf864fe83ec8153 0x1ecc40b839d07d9 0x1ed429584c709b6) (w 0x14ac26d88a9021a 0x1ebc29d810d0f6a 0x2f444eb4a358eae 0x34de3ab853b0e42))) (q (q (w 0x20fc2b288d5156d 0x1e9469b851f017e 0x2a43d78a350786 0x1cf40798d0d0afe) (w 0x3482054c10d0f6a 0x2a7c15e457f8a72 0x2a7e3d7853b146b 0x2ade3d7853b185d)) (q (w 0x1ed4293819f0555 0x14842514d37821a 0x350408687b51a6e 0x343454f810d0f6a) (w 0x2a4352827f0162 0x2ce254fc73d0eae 0x319c3084b39803e 0x22a431988d10872)))) (q (q (q (w 0x4cc09f4d37844a 0x1424383847b186a 0x1ecc26d8bd1075e 0x1d5c69b8aa10a72) (w 0x2a7c55b810d0f6a 0x1a9413f80b11a1a 0x2a63ab873d0152 0x16c42b188050f49)) (q (w 0x8bc13c82b7027f 0x4fc15f4a9f8e42 0x14ac26d87b30a72 0x8bc3da83df153e) (w 0x158c072413f8e42 0x9fc05882b70b62 0x1c84117813f0d4a 0x43439e867f19ea))) (q (q (w 0xbea054c7570152 0x2a7e243813f98de 0x1592072c0ab01c9 0xebc1f64aa197fe) (w 0x2ffe29c87b3156f 0x4a21b7c36f086d 0x3cc5ff88370aa6 0x142a094c73d0eae)) (q (w 0x95c2438445125e 0x2ffe24486d4886f 0x10de3b887a9086e 0x1812637c55301d5) (w 0x1d5c09486a504fe 0x1c8405487b103be 0x3cc1f64d0d8e7a 0x4a430286a49a6f))))) (q (q (q (q (w 0x4a668681d50e7a 0x17407081a11791 0x30745a7800d00ce 0x7cc295852d096e) (w 0x4a413c827f0d4a 0x4343da873d1a1a 0x2a43d841298eae 0x1c8439e81d503be)) (q (w 0x1c8467a897e8153 0x2a409487570cfe 0xd8e1b187a48253 0x1a92302c4430949) (w 0xd8c13f897f87be 0x1cf405481290eae 0x22a2054c10d0f6a 0x14aa094c2251182))) (q (q (w 0x3dc33f436389b6 0x23061128237059a 0x2ffc0ab8bcb17e1 0x8dc3238d069797) (w 0x1a94667867f19ea 0x9e415282a70daa 0x14dc48646478e42 0x14b45e587af17ff)) (q (w 0x15f469786470596 0x2a408687b50e7a 0x27144864bcb8f66 0x71c3d7853707be) (w 0x191c1674c1d8f66 0x30741ef83e9138a 0x1ed439e87b31796 0x25da323c0a9021a)))) (q (q (q (w 0x22fc2b287b110da 0x94c33f83eb1a0e 0xa9436a8ccf17ca 0x1a94058872104f2) (w 0x1ed4323857d0ab6 0x271639e80a9021a 0x30a4112896f0f61 0x2c44e282cb06c6)) (q (w 0x191c2be855b0d4a 0x2a439e810d0f6a 0x15f615286d48ab7 0x1b5412984490a19) (w 0x21ec1d582a50a46 0xb3a4b7c7a90ee2 0x1b540df89c587d2 0x4343da896f191a))) (q (q (w 0x2a62ad86470152 0x234c5c4846f0c55 0x1cf469e87b4821b 0x1016202841c8ab7) (w 0x432315c34105f5 0x25c4105410d87f2 0x25c605f82668c8f 0x190a5e5ccf513d1)) (q (w 0x30761fc8c4d093a 0x323611a811d0415 0x28f2686c8410f59 0x24ea69ec0b703ba) (w 0xa1c0d68121023a 0x34f451e82650176 0x14bc2aa858d03ae 0x146423784668177)))))) (q (q (q (q (q (w 0x24ea0ebc8150ca6 0x84411a8083010e 0x14bc2ce81231a2a 0x4745b24d1583be) (w 0xfcc2ff8d270a96 0x114c0eb82831a2a 0x14bc2ce86d30f4e 0x5740b2815b07de)) (q (w 0x3ba05dc1df0176 0x34ca0ebc1ad0412 0x2cb428540b7816e 0x154c2c681d68507) (w 0x34bc298890c83af 0x2d0e0418b429a2b 0x1cf43da8d150f65 0x20dc0eb852e9a2b))) (q (q (w 0x349e0e486d483af 0x95451c82c902aa 0x154c0778cf5075e 0x14cc3d781a90b16) (w 0x1a9407a872103ae 0x9ac13482790512 0x10720ebcd2f0a9a 0x10bc164c5fd07ee)) (q (w 0x1eac1d78a390a8e 0x43467a80870412 0x154c329898f01de 0x1dbc41b881510f2) (w 0x1eb425487210da6 0x48408e8938821b 0x6ac699c15d02ca 0x1c8436987a70ede)))) (q (q (q (w 0x35060e48aa29a7b 0xebc51c84450daa 0x1ebc2a980ef19ea 0x17dc13385330b56) (w 0xb244744d459a5e 0xebc51c8547085e 0x154c0778cf5010e 0x161c2c58533131e)) (q (w 0x7746998d3d021a 0x1b4c3d3876f1a8a 0x56c69784a90e42 0x4360b387ad02ca) (w 0x33d41d78255014d 0x288460e41dd80f6 0x48c3d787ab1a7e 0x153c41b82110a66))) (q (q (w 0x77407785670aa6 0xa2413086a501ea 0x1eb46978721021a 0x156c68a81d702ce) (w 0x2a4381873d0f6a 0x34bc2a6826a81df 0x4363d8872103be 0x21e405d891f168d)) (q (w 0x315c3da85310f62 0x75e6148cf48177 0x1c840eb8a0319a5 0x9e414486a501ea) (w 0x159c436854f04ce 0x1ed469780eb0aca 0x2ec3d987b103be 0x4340b387ad0e42))))) (q (q (q (q (w 0x2a439e80ef0e06 0x15c41f940bb8ab6 0x12c41b784b481df 0x152c2b8864107e6) (w 0x24fc214410d8a86 0x34340ebc3f9097e 0x27fc4cd884483bb 0x24d442242c98246)) (q (w 0x30606087a486df 0x11bc217849b0f5d 0xfe4469842912ca 0xfcc26684b08a9b) (w 0x3342266c5fd021e 0x1ac0f846418882 0x2a40d68702926b 0x77249fc52f0b1a))) (q (q (w 0x46c3d581d5040e 0x266e6978a3c83bb 0x56c0b3854d0f59 0x16343d581dd1336) (w 0x18a443c86490a5e 0x221a0eec11b102a 0x280e091899b8a72 0x48c29c82611051)) (q (w 0xb243d74a219406 0xb26296846f08f6 0xb243d681671061 0x288442285991106) (w 0x9e413f86a507be 0x266a164c1231406 0x1c0c3d987571152 0x34cc41348458152)))) (q (q (q (w 0x1b4c3d3876f108a 0x1ecc3ab88a90a72 0x1cf439080a90e06 0x13342a687b0904f) (w 0x56c0b2815d0a8e 0x834133826500a2 0x32c2d189230c5a 0x1eb415c85b10b6a)) (q (w 0x1eac36987a70ede 0x474090811b0592 0x2132065c53916d2 0x14e441380cb02ce) (w 0x2ec3d987571152 0x1cf439080a90e06 0x15d408d893e8197 0x1ea41fc848105f6))) (q (q (w 0x1eac13085390ee2 0x1c0c3d988a90592 0x14ac26f852d0152 0x1d5c13f86a507be) (w 0x77c3d880cb04f2 0x153605d873d0e42 0x300a2dac5391051 0x150c2b883f516b2)) (q (w 0x15343d685b5023a 0x77c130852d08de 0xb2429c86d30f4e 0x2a438187b31152) (w 0x9ec13e82790e42 0x32c13f86a507be 0x153605d87570e7a 0x16d61fc84df1a55))))))) (q (q (q (q (q (q (w 0x1ec425888070c75 0x150c2b883f30b6a 0x1e9c1b7811b023a 0x14e43b886d30f52) (w 0x201e26387ad0f56 0x834413cb430a85 0x201c0b28557191a 0x1eb4296852b0902)) (q (w 0x14e436987a70ede 0x151a164c3df0592 0x290c51e80510182 0x47408786d30ede) (w 0xb240b3836f0242 0x9fc13d86a50a9a 0x14e4065827904fa 0x1b4c3d387571152))) (q (q (w 0x2a438187210e7a 0x1612060c7b30176 0x75a065c1ad1a6a 0x46c09187ab1042) (w 0x3dc67a427d8f62 0x148436a82d30593 0x75c46984bf0906 0x19243d5820f07f2)) (q (w 0x14bc43c8b850b3a 0x75e390827d0f62 0xb4e0e481cb0da9 0x56c0eb436f98ce) (w 0x7543d6827d0196 0x32a0ebc72103be 0x34bc49840cb82ce 0x32e0b380cb0412)))) (q (q (q (w 0x1eb20ebc72103ae 0x14dc3d7836f0196 0x227a065c72103ae 0xdbc3d7853704fa) (w 0x48c0ee41d78e42 0x9843d8889f03bb 0x9f639081df0196 0x1c842a6ccf51329)) (q (w 0xb3c1288d268aaf 0x155c403c0f7059a 0xc844fc455784f2 0x1a943d282851272) (w 0x1e9c3b783c307be 0x10ec55348218da6 0x121c26f82fb0daa 0x1ea4296852b0912))) (q (q (w 0x8243d588210ee2 0x155c0918121023a 0x1eb413e85370f5e 0x32c13c826103ae) (w 0x77c3d881d50f66 0x72c67140cb8e42 0x89446082d10afa 0x75e11b867f01ee)) (q (w 0x1c0c390873d0196 0x3043d980bb0152 0x72c12881588197 0x1ebc67a88070afa) (w 0x1eac10681270a6e 0x21b408d81230a9e 0x1c8413286470b4e 0x1ebc29b84ce82b3))))) (q (q (q (q (w 0x5640b387ad06de 0x14ba0acc72103ae 0x77410541d78b3a 0x23320eec1d70e42) (w 0x59c3908d2f19ea 0x1ebc1b788070f5a 0x56413c81dd0a6e 0x1cf40ac82791182)) (q (w 0x2ec05487030e42 0x56606580c10f66 0x82c2a381230999 0x59c0b2815d191a) (w 0x250c2ce80870106 0x49c2978a43147a 0x333c2be82ce8107 0x33d4043c2d301ee))) (q (q (w 0x169c2a781dd841a 0x20c29b87af12ee 0x1b4c39087b11a5e 0x9863d9876f0f4e) (w 0x14a413ec3ef12cd 0x59c3d6847b12ca 0x21b44a1826b02b6 0xdbc2ca81dc86df)) (q (w 0x14dc3d7826104f2 0x1e9c3b78d2f0106 0x1ec43d987210da6 0x57441340838e06) (w 0x1dbc51e8a1902ca 0x1eba0eec6d30f4e 0x34bc0ee8537010e 0x8dc33f82350456)))) (q (q (q (w 0x32c0ac80830f66 0x1c0c390873d0182 0xd8a041c0bb0152 0x21e13c827f12fe) (w 0x1dbc4438d331641 0x34bc39086d30f4e 0x10dc56140c1810e 0x1dc43d483af0a0a)) (q (w 0x166c10740cb89b6 0x3a449885531a66 0x14ec3d780cb19ea 0x1b4c3d3876f0182) (w 0x3060438d2f0e42 0x1c8411781290cfd 0x32c67a41298eae 0xae429d820d0f5e))) (q (q (w 0x169c2d1854f0b62 0x21c09480c104ce 0x3063ab87211a5e 0x2d9405f811d03b9) (w 0x77c297859d0f4a 0x32e3908a8904f6 0x23a4214827d0265 0x46c091891f0f56)) (q (w 0x34bc4bb896b0b4e 0x4a63d781df075e 0x56639081df1795 0x4a413c836f0d75) (w 0x14ec3d781591a5e 0x32e39081df0196 0x1c843d881df03b9 0x27544bb41299a5e)))))) (q (q (q (q (q (w 0x89c6978129056a 0x3043d880cb045a 0x2a438187210e7a 0x3063ab80830176) (w 0x1842065c2551a75 0xf5c32b899715fe 0xd8c241848d10f6 0x94c2be86d517a2)) (q (w 0x4a626d87710f52 0x15f422086110cad 0xf6c53783630902 0x18cc4cb83ab074a) (w 0x1ea426d8129117e 0x30404180bb0ee2 0x30a44b783ec8253 0x154c2bd83af01ee))) (q (q (w 0x34bc39089770b56 0x220c420810c82b3 0x15942b482851286 0x1e9c07a80e90d4a) (w 0x8cc09182cd0da6 0x334c10882250402 0x30a433f8cf511b6 0x143c697815904f2)) (q (w 0x1ec439081df09d6 0x1cf404180c10252 0x20e05d80a90e06 0x882054c3f91761) (w 0x93436a40bb968a 0x43622286d48183 0x4a60c8819d08d1 0x128c252848b1139)))) (q (q (q (w 0x86c01e8be882b3 0x2faa0eec13716a6 0xfc425a4227807a 0x8d6046885c8457) (w 0x22fc319830f0291 0x9860aa88508293 0x16d213dc43d10a1 0x189423c427d8902)) (q (w 0xad61c484e4850b 0x93c21f83b10a15 0xec622382fa86df 0x184221bc87f0e79) (w 0x136c5338a6f1302 0x1e92266c7710f52 0x1ecc29c8437886e 0xc6c4bc44cf8eae))) (q (q (w 0x29bc28a84cc8aaf 0x13363b887a909b6 0x142428584e11139 0x121c24489970182) (w 0x308a28ac7710f52 0xf9c42d457b8256 0x128a2bec52710f6 0x14ec3d785151a86)) (q (w 0x156c3ab8083086e 0x46c6114437899e 0x6ac11280870b47 0x1d5c04182bf057a) (w 0x158c2d885691106 0x21e39e8d2f01d6 0x127c27f85a30355 0x14ec3d784cd0afa))))) (q (q (q (q (w 0x20c3b887a9010e 0x220c2ad84cf0eae 0x10dc38180eb0ad2 0x267a043c73d1a5e) (w 0x120424d8225132e 0x1ebc3d6853b057e 0x21c23785150aae 0x158c4bd862d0b62)) (q (w 0x1c0c07585650ad2 0x1e943c884cf086e 0x1cf43b887a91a5e 0x21e2ad87570106) (w 0x295a21bc53b1005 0x13361248439038e 0x2af2267cad70e31 0x2f240704515853a))) (q (q (w 0x15f61ae84b28ab7 0x254a2d3c17b15bd 0x4640098009001e 0x64c15845b58cce) (w 0x6b2312c27304ee 0x9d20d6c0ed1076 0x201e0cf8647832e 0xb6e16b82db0735)) (q (w 0x15aa410c9a715ad 0xcf2413c08b1132 0xbfc4af482987f2 0x5f415882749077) (w 0x12e425d8b88908b 0x67c0cc8bf8909b 0x227601089c6910f 0x29c2460cc5f1195)))) (q (q (q (w 0x2b5c39948cd905a 0x26b40c889b89247 0x254e0a88220927f 0x15924afc35d0ca9) (w 0x259e538835d16c6 0x19ca4b5c4410855 0x19da415c9571056 0x2e424abc9571312)) (q (w 0x3c66f496f82ee 0x273463e49798232 0x31a4bfc4db11a2 0x2c324c4c013001e) (w 0xa7c00749959126 0x11ec3f6499b9192 0xa342a5499f8fe6 0x26b612585b4851b))) (q (q (w 0x8724eac29f18e5 0x224c56b49ad935a 0x1b86370827093f3 0x119a501c7d51731) (w 0x191a510cc7d12f2 0x111424f4647853e 0x2a9e14f8c6894cf 0x86a56fc43d0cb9)) (q (w 0x2bfe004800f020a 0x199c0f586470709 0x44c14f88bd04e6 0x2d0e4c687548c8f) (w 0x1efa5a3c31b1501 0x9da5acc6b10166 0x9da5b2c66712f2 0x26b24c4c9791312)))))))) (q (q (q (q (q (q (q (w 0x7542fb4b698cce 0x2f260988c229733 0x2fa63ce8c670f35 0x8824bfc66712fd) (w 0xafc5f5c11b044a 0x10e42854bf98356 0x1504464810a983b 0x1c8a634c1eb1936)) (q (w 0x16f2639c7a50116 0x11fc24f45bd8172 0x244e4898c68991b 0x25e266fc56314e1) (w 0x109a671c27113aa 0x1502686c2e505be 0x34560f58c9b0216 0x34a2695c66714ad))) (q (q (w 0x1c0634d29818a 0x5dc2334d2f800a 0x199c4c44d35900e 0x5d614e81749313) (w 0x34f61398ae11085 0x3325b2c29f16c9 0x1c5a69fc005000e 0x11142854d45817e)) (q (w 0xaa41f18b789a8f 0x22fc0a88c2287c7 0x199c57f4d4b8a16 0x256e4ad87ec95ff) (w 0x12926a6ca710d45 0x92c65f4d4f887a 0x7ac4d64d5196d2 0xb5c16c8a80935b)))) (q (q (q (w 0x135e12584d69aa7 0x33026aac9a701d5 0x329c2844cc187f2 0x55c0a784289aaf) (w 0x2fae5f5860e9ab3 0x2fe2684cd091359 0x351a5fcc5b90b1a 0x48c61d4d4784ae)) (q (w 0x108617f84209877 0x356e00880150b85 0x35763cd84710f39 0x357e38f82310f41) (w 0x3c00480130bf1 0x358e15487429ac3 0xea61d480750149 0x3c00480130be9))) (q (q (w 0x77c1ae84b49acb 0x35a60cc8c5a9acf 0x35ae23381930b41 0x24d625e8935097d) (w 0xbea660c4d91981 0x92c0534d6d867a 0x35c642c869c9adf 0x35ce13881d50421)) (q (w 0x15a25dec11b1779 0x59c1934ce599ca 0x35d60cf84a0864f 0xc8605e83210781) (w 0x25e2438c8710a2d 0x35e60aa8d778322 0x31c26bdc123173d 0x23342f74d7d854a))))) (q (q (q (q (w 0x199c0098540919b 0x360641f87469aff 0xb440aa814d0851 0x199c2a04d8384a2) (w 0x1cec420879a9b0b 0x1d240b387e89083 0x4640098afe9b0f 0x362605880ea95ff)) (q (w 0x1e8c6c5c34f0fe9 0x31f461f89889b1b 0x2cc461f89789b1f 0xa5c1664c3f98fa) (w 0x1c4e38985689b23 0x86c53b808d0209 0x36043de4d93843a 0x9cc46480c69b03))) (q (q (w 0x365e0ea8adc9b2b 0x36126ccc1c90595 0x1b626c2c01318fa 0x366e009800f0012) (w 0x1f826b2c7d11ac9 0x1ee46cd4d9d85fe 0x199c4bc8adc9b37 0x65c56a4d9f917a)) (q (w 0x2e2c4e74ad59426 0x1a546624b8b8cfa 0x3686122814d02aa 0x21926d1ca710d6d) (w 0x201c2514865848a 0x1e8c6ae851c9b4b 0xc6c56a87608a3b 0x29c434e4da78626)))) (q (q (q (w 0x37c1c380769b53 0x2d843334dab81b2 0x234633388d09b5b 0x16826d7c2ff1655) (w 0x224c40245a188f6 0x36ce00e89b29b63 0x36d63a780bf0f89 0x36de3a781670fdd)) (q (w 0x9244888c611a55 0x36e620684269a57 0x11b2663c245198d 0xa946cc4dbb8302) (w 0x4640048c7e9b33 0xdfc5dc4c7f801e 0x2ac61528ab086ff 0xb2a5dcc4831819))) (q (q (w 0x303610d8a57029a 0x30426dec1cb1a9d 0x7426dfc013020a 0x2cc39f4dc1833a) (w 0x30626e2c69b1b87 0xe046114c198872 0x310c6114dc79222 0x37042964c4394ae)) (q (w 0x281c40286a69b93 0x37362388a309b97 0x10a2337c0c30cdd 0x35826e7c13102aa) (w 0xa449e46ab8d56 0x7246ba82ce9ac3 0x23b615188ec9aeb 0x5d2687c1a11a1d)))))) (q (q (q (q (q (w 0xa846b14175818a 0x3746208800e9ac7 0x318a6bec6011af9 0x11142664c6380c6) (w 0x331e3008cc6899b 0x34ca66bc1ef19ad 0x104413e4d338202 0x352e1268d4a84fb)) (q (w 0xa12671c40f19c5 0x40449c4285880e 0x56608b8158880f 0xe0249cc2491989) (w 0x65c4bc43819222 0x1a446238b2a998b 0x375617184bc9ba7 0x32826ebcc130e79))) (q (q (w 0x368c3e24dd980fe 0x1f0453886b29b47 0x1d3c33487c49bb7 0xa5c2fd46698d22) (w 0x377e14b8a029bbb 0x36b4004800f1b7d 0x24442758da10232 0x24e26d0c1990492)) (q (w 0xb6c3b74dbf82aa 0x37860cf8c508edf 0x3c00981051761 0x378e63e81190012) (w 0x37963d683a30d11 0x20d416781911b3d 0xbe432b4de78536 0x2cc0734de98822)))) (q (q (q (w 0x37ae0f4810881cf 0x2e926f6c1371871 0x2bf26f7c17d1926 0x2c44e74afd8006) (w 0x4dc47f81dc9be3 0x24b649684a283bb 0x1ed252cc8ad14b1 0x37ce1d18dd39ba6)) (q (w 0x219403681c7149d 0x229e15188a6949f 0x2b42624c1371891 0x9145e44df5829a) (w 0x37e603d890e9bef 0x1a6a268c4d103c9 0x298a6fdc73f14e2 0x27bc52b4dfd9396))) (q (q (w 0x2fbe5f781b693df 0x2e8a073c0e71941 0x70c1684dff848a 0x32dc1228de69c03) (w 0x32de14d82cf059a 0x24400a80611699 0x86c0d782709bcf 0x4ac01e4e038cce)) (q (w 0x9cc0f481069c0b 0x28943c94e0784ea 0x31543aa4e098e76 0x80a705c7610eb2) (w 0xbfc3cf4e0d84f2 0x8ae1ae822a9c1f 0x2c341cc8e0f0fc5 0x29fe53f82fa9c1f))))) (q (q (q (q (w 0x2662702c1c51c09 0x5ac13449998482 0x71409581b69c23 0x1c263848e069c27) (w 0x1d522eec06b0bb9 0x19c64a4e15976a 0x385e1f88c58992b 0x29ba70cc5e71801)) (q (w 0x2c02537c2ef0902 0x24844bb4b019b72 0x36e61f88b489243 0x327e0ad8c9f0a31) (w 0x11b270dc1c912f1 0x1c543964e1d991e 0x11cc0ff88769c3f 0x11ce1a787e083ff))) (q (q (w 0x21de28489cd04b1 0x388608a82591221 0x10e4214814d17f9 0x2dac1b14ced99da) (w 0x1e0c17d4b6b89b6 0x545a74e238fa2 0x2fca712c2e505c6 0xb7454d4e2788f6)) (q (w 0x2a6e4ab871885bb 0x38a629b85310fe9 0x1fbc3d18c010f89 0xca619d83289c57) (w 0x38b629885330fe5 0x274c717c0bf0779 0xa244354e31900a 0x146a435c31b016a)))) (q (q (q (w 0x21bc6744e339732 0x30f2437ca511236 0x72c5f2491b8816 0x38d63648e2e987b) (w 0x38de19d81290d99 0x38ca71cc44515d1 0x300271dc289016a 0x1d8a438c47110e2)) (q (w 0x2f9271ec5330a6a 0x1fea4d1c2531346 0x9447004be59c52 0x3c44538c7d1c03) (w 0x38a618d89f281e3 0x1d6271fce310f25 0x1d8a720c7c30a72 0x190a472c8e51a36))) (q (q (w 0x346e2058115081a 0x1e72721c88d01d1 0x1fa2722c7a10a6e 0x1efa723c7ed0a6e) (w 0x1f82724c7c30a6e 0x39363f28e4b8a6e 0x23743fd85390ed1 0x233646686549c9f)) (q (w 0x1fba5f2ce2d17c9 0x39463d186b71402 0x1e6438f823710bd 0x1d8242fc7a10cfa) (w 0x1d6237bc7550dee 0x37ea729c7c50a6a 0x1cfc3a7869b1a26 0x395e32a86a29cab))))))) (q (q (q (q (q (q (w 0x2c763f48b591639 0x35743ce85330a2d 0x39660b786668a2f 0x396e3d0857f0e3d) (w 0x396613a8e5904e5 0x41a72ec843126d 0x20d432580410186 0x3986061810a9cbf)) (q (w 0x1e8c3cd8d5d08b1 0x25ae096896a9cc7 0x210c061810704e1 0x39860628e609ccb) (w 0x3a732c0c51cc9 0x2e4c3b44e6782ea 0xa644044b939c7a 0x39a6670889e9013))) (q (q (w 0x1de646a88ad0ef1 0x39ae3f08cfb0e59 0x1d82446c88d01d9 0x39b634e8a45948a) (w 0x189a446c07d1119 0xa6c46581c7174e 0x386e0e58e1a9cdf 0x2b745d281c30ccd)) (q (w 0x39c614d88bd02fa 0x2342739c1530291 0x10441a48d198fa 0x260c3d04e758c96) (w 0x4ac5dd82209307 0x740de4e778b6a 0x4260f482190212 0x15e2655c01d1955)))) (q (q (q (w 0x14d452f4cad995a 0x2ca659489969cf3 0x17ba73dc1230b11 0x54c50148e191c2) (w 0x2df4221819d0a16 0x280a73ec3ab0c0a 0x122417d84e1139a 0x39fe3c387d5090e)) (q (w 0x14b422281991405 0x21ec73f849f0946 0x22da73fc7d50f0e 0x2ca473f4e8180fe) (w 0x1e1c3ea8e7d10f6 0xffc16382829cfb 0x1f8c21c8427094a 0x1f545958acd05fa))) (q (q (w 0x1a3403f879f0f0e 0x1fe429a876501ee 0x19543e042839cfa 0x2f4a1c6c7f9071a) (w 0x1e7c37587d30052 0x1f04448807f0736 0x1a343cf838d0692 0x1fe429a876501ee)) (q (w 0x2cc3e0438d9cfa 0x2354430838d0506 0x3b42b285670ad2 0x1d9407b868d00fe) (w 0x1ec473e87f90a6a 0xebc740868c8507 0x11fc61a438d873a 0x390c251806d0236))))) (q (q (q (q (w 0x33d40e48ad3133a 0x9542178a030e5e 0x2c5c4f582250492 0x1f5417f838d07da) (w 0x1d9461e87b10f3e 0xe3673e87f90a6a 0x1f8c21c8d751405 0x30f43e080b3071a)) (q (w 0x39f43fc85350eca 0x23b450142838506 0xa0c35980f5187a 0x39f43fc85350eca) (w 0xe362228b248507 0x1804222825306ce 0x28e61d78a3886cf 0xbec592c2e51ba9))) (q (q (w 0x223c0e784db090e 0x33540a982589bab 0x10e469c84a519a2 0x39f6245847d0c22) (w 0x48c0408a530c15 0x1d5c38c875f0836 0x2672529ce150cee 0x1ccc3f38081045e)) (q (w 0x14d43da8691188e 0x2cac33b499d94a6 0x374c29a8a539c2a 0x7e44ce89c3010e) (w 0xebc1ce8c7d0382 0xfbc0ea83ab1baa 0x270e29a8dd2933b 0x140c4ce81c90ccd)))) (q (q (q (w 0x29d424f842f088a 0x12f44cb8e7d0946 0x2c941d789050982 0xbfc53d86868a07) (w 0x338423483130692 0x21840d481ab02b6 0x178c2ef858d105a 0x39ec4744905872e)) (q (w 0x7e467a89050e42 0xe7424b81c7099a 0x1d5a266c3af0756 0xe4a482c7b50a6a) (w 0x311c3f3862f8c5e 0x3854317875e933b 0x1334482899d0a6a 0x2cb423e842f0946))) (q (q (w 0x265c1f7839d0c22 0xc6c72944cd8816 0xe5c2ef861b08ae 0x1d5438c862f8102) (w 0x1e8a4cec6770ec2 0x1fbc34887330c5e 0x2414317c99d0a6a 0x11bc2458cd119aa)) (q (w 0x29d421c8d3907f2 0x102c25d8997099a 0x37541d7839d07de 0x140c1aa8b250756) (w 0x103c4e48e208977 0x1ccc29a8718899b 0x19dc29a86908a07 0x1f9c29a875e933b)))))) (q (q (q (q (q (w 0x178c4168a7a9393 0x12ee25d865699a3 0x1f763ee85350eb9 0x374e3c785350ea5) (w 0x185a64cc0271931 0x1cd472987550636 0x7140e581f90ec2 0x375425288b118fa)) (q (w 0x13f424f846f0756 0x87c3994e218976 0x22441cc807b0102 0x12dc17e84590c32) (w 0x10a4215816707de 0x1bd40e2814d03f2 0x24143f786910e9e 0xe7471082b30a6a))) (q (q (w 0x37542528501075e 0x13f424f846f0756 0x13449e421f8976 0x11640fd80291c43) (w 0x186c15b8099041a 0x177c2dc855d0b3a 0x20411783990bc6 0x1a541f782fd0a06)) (q (w 0x5340fc84290856 0x1a4437a8145038a 0x24143c687db0fde 0x7ee25282b30a6a) (w 0x83401481fd1c41 0xd6c31740998132 0x43c01485470b82 0x16742ae80990452)))) (q (q (q (w 0x11640af81690bc6 0x2041cc85df0c36 0xbf438c849f08de 0x1d4433b876107de) (w 0x1a54482875b0d8a 0x72c0fc84290856 0x36140a281c5029a 0xcbc237821f03f6)) (q (w 0xebc1ce8997093e 0x13f425285010822 0x241c1d58dd50976 0x13f42088d0d132e) (w 0x22941cc40998976 0x2412087c0810246 0x1afa0fdc1cb14a6 0xbfc0fc8c11021e))) (q (q (w 0x199c36881c7020a 0x1f243428013001e 0x7ec5d486d50012 0x129424f848b1386) (w 0xebc1d5839d132e 0x7e417586e483f3 0x10441d58dd50132 0x129204cc4bb09fa)) (q (w 0xb846e9846d1c36 0x13f404c8b2d05ca 0xeac6ea84bb0822 0x131423f86668133) (w 0xb9417182eb17e6 0x18142218b2283f3 0x128c0e48a2083f7 0x7e40fd82fb08fa))))) (q (q (q (q (w 0x7e61c68d1707da 0x7ee6c281c902b1 0x128c27f819f0595 0x4640e486010dca) (w 0x7ec175838d164a 0x2640fc838d1a2e 0xba46ea8dd283f3 0x136c42d8dd483f7)) (q (w 0x142c0a98d8483fb 0x18145be8443033a 0x122c6c2421f9a2e 0x1294285849f02a6) (w 0xade68b821f05f6 0x1b44f7884f0a05 0x31f425b81590382 0x37ea175c9c907de))) (q (q (w 0xd6e2c58553107e 0x210407688e70ef5 0x1ec04880f306b6 0x28ac1b48b4f0442) (w 0x10c002800d04ea 0x1b41a28313065a 0x6640e0819b067a 0x35fc24581590322)) (q (w 0x10e427f89c905d6 0xfb415b842f088a 0xbec0fe8e53120a 0x345c0fc81fb043e) (w 0xbfc30442b78132 0x1e8c29a875485d7 0xbae18982ea86b7 0x11f42518a210252)))) (q (q (q (w 0x272421783ef0c22 0x4cc28289cd0cae 0x345c10f82fb056e 0x7f41ad890503f6) (w 0xbaa04cc09903f2 0x11fc33041f987de 0x7e630881f918fa 0x1fc281824f1339)) (q (w 0x282c1cd41fb8116 0x12f41aa81fb03fb 0xd6c4e482ff03f2 0x12244bf42b7920a) (w 0x235454c42eb839e 0x1c8c399872b0e3e 0x3a441385650d32 0x19fc36e87208917))) (q (q (w 0x75413a80ab0916 0x11fc30884bf126a 0x33d42518cc51b0a 0x29e416382c301ea) (w 0xfb417582b70196 0x10bc4e68a5d05f2 0x137428482250a0a 0xa0c04cc099074a)) (q (w 0xf940fc89ca856f 0x1d84500869c83f3 0xbae1ad8e510a6a 0x38dc5338c7d08c9) (w 0x2732245c3410676 0x7e61f281f909ba 0x218437b85351b45 0xbac2f785eb105a))))))))) (q (q (q (q (q (q (q (q (w 0xd6c4e482ff1ca6 0xf0c0fc848b120a 0x7e6482835b1392 0x141424f84dd0c55) (w 0x10bc21c81f885d7 0xf9c10f8a9105d6 0x1f746e982b70506 0xbae4c78a1483f3)) (q (w 0xe6a1adc8930735 0xc24188448b85fe 0x21ec4cb821e8613 0xf5c1ed86570816) (w 0x1c7a10fc4db164a 0x23b225dc791151a 0x2a8c308450381ea 0x36140e48a5d1396))) (q (q (w 0x87c0fc8d17071a 0xf922aec2b70506 0x1b341f4855d11da 0xe3468b8d850392) (w 0xa0c15b821f03f2 0x3b210fc2b707ce 0x7c0a142838aa6 0x43e17f810e871b)) (q (w 0x310a2aec2ff10c5 0x2302304c2491832 0x6e45d68cef179a 0x27d46228143003e) (w 0x2eb45d1414397fa 0x31145fe8143036e 0x18ae1f585088287 0x232c16880f5055d)))) (q (q (q (w 0x18be0a1817d0c02 0x2452330c2531745 0x1b360db81b9003e 0x27d462286610c5e) (w 0x6dc59c81b88c5f 0x11fc0b984a10dcb 0x50e4fa81430c5e 0x1e8c3c9835d1cad)) (q (w 0xd740fe462f8f22 0x366c36886d505fe 0x34ac5b38cf50f92 0x38c237bc4a906ce) (w 0xd74420c07f079a 0x1bd435586850e86 0xe74304484f9b36 0x18261cd839319ea))) (q (q (w 0x2fc3048b970bc5 0xd9c300835d1caa 0x11a2304c1a30952 0x1ef40ad831308fe) (w 0x21bc05889e71502 0x1f14340873f0512 0x182630086090d4e 0x1d1435688f51081)) (q (w 0x311c17f86870f76 0x182630084a90c12 0xf341ae807f1c7d 0x1a8c3c9867d0e76) (w 0x180442786090f46 0x20a304c4a906ce 0x68c37b86091886 0x30da304c4a906ce))))) (q (q (q (q (w 0x312c025800d03ee 0x232c641814312ea 0x182403681c71746 0xd9c48880f701ea) (w 0x92410f8c190952 0x25dc391814387d6 0x37c4144856510da 0x180435387c50d02)) (q (w 0x3d407b821f14a2 0x3a44028cf08c13 0x4cc56284268def 0x2c341cd839d05fa) (w 0x15942b389431122 0x10e40a18cf50dee 0x87c1ae80f501ee 0xbfc32a86ac9083))) (q (q (w 0x213e1ae862f188e 0x2354448885b8736 0x210437b85650ace 0x3d410f860106ba) (w 0x1826304873e9083 0x7542f785550ca1 0x19ac348821d0caa 0x33d4679807f0492)) (q (w 0x18241ae884100f6 0x180410f80f701ea 0x18240a180828c13 0x327400980908287) (w 0x2444333821d1822 0x18261248c61198e 0x87c25483670025 0x1946488814316ce)))) (q (q (q (w 0xfac2848dd10dd1 0xd9c5b380f50ca2 0x36b40a1821f0952 0xd9c0a18b6709d6) (w 0x344a328c21f0952 0x1aac420ca7d06ba 0x2cf436a8d9b0dea 0x180407a83670ca2)) (q (w 0x3dc10f84a90c12 0x13321b3c14316ce 0x331425144cd881a 0xb1c16184cd1492) (w 0x50c304836704a6 0x50e07b821f0952 0xd9e6b285330de9 0x244462f44cd84a6))) (q (q (w 0xd7446646518596 0x14cc3df86b10f5e 0xe744a18ab290df 0x29c458883f10aca) (w 0x1ed43f387ef06ba 0x31443e286b70d22 0x19440a88ccb07fa 0x194643781b7099a)) (q (w 0x1942437c29b1491 0x21bc0a180f701ea 0x194414b8a488ca3 0x1cb442087ae8ca3) (w 0x210629987bf0d62 0x12d41e5837503fd 0xfc41de8459095e 0x1f9c46a897b1286)))))) (q (q (q (q (q (w 0xecc0a28ccb0aca 0x1fbc37a835d0166 0x1adc34887b50fea 0x1bcc3c687db0f8a) (w 0xa6c45e8660828b 0x21040a241ff97ee 0x1bce08d8404828b 0x5f40b781ff0289)) (q (w 0x50c07a865102b6 0x5bc0ff414581ee 0x1fc429987f910de 0x6da0a2c143028a) (w 0x5f41618297115e 0x2c743df41ff9bde 0x14cc358879d0ca3 0x2dac0ff8d8d0f1b))) (q (q (w 0x3d40a283e907d6 0x21ca0a2c14301ee 0x3c0098add0a66 0x2e6c6d689791aca) (w 0x38720ffc1c3037e 0x345c4c4484182fa 0x5140df81c307d6 0xd3c3f8414581ea)) (q (w 0x180455682589127 0x23364d380ec9183 0x239e002800d0121 0xb400d814716a1) (w 0x3ac0d581a900a2 0x804416858d01da 0x29d40ce89f48037 0xafc00d82bc805b)))) (q (q (q (w 0x332c3f141478b72 0x24161288a0291db 0x38a483cbd3077d 0x245624a8d0f033e) (w 0x16224bfc15b1641 0x27403b499d8116 0xdc07080df0706 0x276062800d04ea)) (q (w 0x29321c1c2791005 0x2c343ac49c3848e 0x282e02589749393 0xf0250ac1e9195d) (w 0x84c6544a5391aa 0x238454c4a5d995a 0x225c1e04a798166 0x4d40f481049547))) (q (q (w 0x872559c221043a 0x4dc2164ac5849a 0x2ce61ae89da9647 0x2d465f983db0a59) (w 0x169e5ed85a71081 0x3a2420ce651a79 0x2ef41cd435b86b6 0x2dae2a788910422)) (q (w 0x2c1c5cbc1a900d9 0x2c1e13a815b0b0e 0x11bc1e185111315 0x1d8418d845b0776) (w 0x1d643aa835d160e 0x17a430c87650eae 0xeca30cc27502b6 0x2e3c252498b905a))))) (q (q (q (q (w 0x2c44134b07888a 0x209a5cdc1df171f 0x109c5da4bbd83be 0x24bc6a34bcd85fa) (w 0x2ab6556850a9833 0x111457488c10a15 0x23041f38b289183 0x2ca60518b069183)) (q (w 0x30de1cd83ef1799 0x12a44608b291559 0x1d4c3ae821f088a 0x196c70a4b29812a) (w 0x2244257839b07de 0x131c2b285671286 0x1d643ab835d139a 0x273426d876501da))) (q (q (w 0x2ca45c9875700fe 0xfbc22b8760993b 0x195c4f18bd308de 0x385418081cf09b6) (w 0x2c341cc83550eca 0x159c4bd8891072e 0x1d5c362875b0aca 0x1bea654c7550eb2)) (q (w 0xc6c4b9863317e2 0x18443b080bf0882 0x120413c88590542 0x136c1b1865708de) (w 0x382a0e7c759039e 0x14ac2408859017e 0x2162657c7590a4e 0x2d440ad82791342)))) (q (q (q (w 0xfc43b08481067a 0x12bc1f788b10ebe 0x250c65784c709fa 0x178c2ed855511aa) (w 0x73c3b2835d161a 0xe9465483b30d3a 0x32741ce83e7132e 0x1fc5948b931c7a)) (q (w 0x1d643ab87530eba 0x351c4c641cf8eaa 0x1d540e78677075e 0x287c21e8a7e839f) (w 0x21424d0c2ef05ea 0x9ec1fe43b18762 0x26845f983b114d6 0x393c3a9875d08f6))) (q (q (w 0x2c3a13dc1cf11ca 0x2d2431c84f10bc2 0x2f343af83f1095e 0xd743aa87530cba) (w 0x36e24d0c7590eae 0x10bc21e875f1c2a 0x1d941ff835d1342 0x1d643ab82f109be)) (q (w 0x73c4728e4f0ece 0x2686263827b0ec2 0x174434a882d099d 0x33dc17e83490e6a) (w 0x7140a9806d0622 0x1d5c22384a5029a 0x1d6413d87610636 0x23944d084e50eaa))))))) (q (q (q (q (q (q (w 0x121c481427b839e 0x268413d82fb14fe 0x239472787530eba 0x10ac70a427b839e) (w 0x2cc540831185fa 0x1b467b88590d3a 0x2374252814d038a 0x25b43b0831b0a56)) (q (w 0x73c72788e504f6 0x35c2267c7550eb2 0x1d7a2e8c0bf0166 0x2184267843d0ef6) (w 0x25b43b0831b0eae 0x73c72788e504f6 0x133a42cc7550eb2 0x1d9425e8611087a))) (q (q (w 0x17ac1e0835506ba 0x1d8418d85d110b2 0x1d5c13d896d0a56 0x237472787550eb2) (w 0x291213dc1cf11ca 0xf5c1ed869d0762 0x1d7413d83c307be 0x393c3aa87590ea6)) (q (w 0x2caa13dc1cf11ca 0x5344fe86770622 0x1d7424f84a5090e 0x239472787570ea6) (w 0xc4613d839d039e 0x18445658aef0ec9 0x29fc633846f0ec2 0x111c0aa875f1326)))) (q (q (q (w 0x9ec1ce8311087a 0x1d740e78e4f11ca 0x1d543ac87570ea6 0x9ee1ae83c0839f) (w 0x128c188c4891751 0x35a45d443b1839e 0xec424e84cf8a5a 0x172a1d8c3e7039e)) (q (w 0x1d8423e84650626 0x177c40c841b07e2 0x1d7c70a83fd0726 0x10e44cb809906ba) (w 0x1d741d88e4f03f2 0x1d543ac87570ea6 0x2661f3839d085e 0x265c293848d1751))) (q (q (w 0x2644728b9309fa 0x73c3a9875d07ce 0x382c5fd83c08133 0x73c26743b18eb2) (w 0x159c1758bf2899f 0x2cc3aa80eb1cda 0x1d7c70a87590d3a 0xf7c43d83db0876)) (q (w 0x1d4c3ae84cf0786 0x73c1888b43085e 0x34d43b042eb9686 0x131c5a48ba907e2) (w 0x1d5c1ae842f039e 0x12a41fe8e150ebe 0xbac727843903f2 0x2fc39a80ab1686))))) (q (q (q (q (w 0xa7430c44cf8eb2 0x7ec1cd8ba91122 0x2fc39a84cf0a12 0x12a404c81cf0156) (w 0x1d643ab81f906ba 0xbac72784391c2a 0xd741ad44cf9686 0x38543ac875703f2)) (q (w 0x2d0c1758e4f0872 0x3cc1d484e68b97 0x1fc0fd86770a12 0x1d5c26785cb00f6) (w 0x2d0c0fc84a90132 0x1c6204cc2eb1c9e 0x22c0fd841f11d6 0x17ac2e5881900f6))) (q (q (w 0x26434e86550166 0x10e41ae875f1c2a 0xbac3b48e4f03f2 0x1d643ab842f1686) (w 0x12bc0fd8c368133 0x19dc1d789910a16 0x20b4448891f0766 0xd741de85ef0bd2)) (q (w 0x2e4c72781f9079a 0x1d543ac87570ed2 0x262c33b42eb8132 0x1c64257824f0c76) (w 0xea62828929098e 0xf9c4cb85011631 0x1d7425483ff0752 0xfbc3ac87570ea6)))) (q (q (q (w 0x10ac08d8755179a 0xea670a809905fa 0x1414705839d0b99 0xea43b284db101e) (w 0xbf417580990eae 0xebc12c43a99c2a 0x136c26085050426 0xea41aa835d0eca)) (q (w 0x1d5c17e8e150856 0xbac04c81cf0eb2 0x1d5c1ce88b68753 0xef41d88bb8899f) (w 0xe6c2ed88d51c16 0x136c5d4876506ba 0x1d5c1d484cf0a0a 0xbac04c81cf0eb2))) (q (q (w 0x93c38c43a98d3a 0xec603f808b0cee 0x127a1d4c7570752 0x2394188c3110132) (w 0xbac0e783a9099f 0x235c70543a98d3a 0xffc1ae8bcd0736 0x1d543ac87570eca)) (q (w 0x73c18845cb8132 0xeca188c69d05d6 0xe9433b807f1952 0x142c1ce83e7075e) (w 0xbac1d4831111ca 0x2643ac87570d3a 0x265c1f18ba885d7 0x1d4c3ae850b0623)))))) (q (q (q (q (q (w 0x1d4c3ae83108753 0x2aec1d885ca8623 0xc4428284db1752 0x2640e787570752) (w 0x73c26782eb07be 0x172c6468ba885d7 0x7e42548cc903f6 0x1d5c1758b931c9e)) (q (w 0x1282175c099039e 0xa7440382750322 0x2640e78b931752 0x1a7405f87350156) (w 0x2663ac82eb0166 0x358c2968cc504e9 0x1cd434e809907be 0xbac05580bf0166))) (q (q (w 0x2663ae8759039e 0x1fc41ae8aa30965 0x1e743d7831b06c6 0x12243f488e50f7e) (w 0x2ac0ea86671576 0x26429d827519c6 0x223c662852b098e 0x1f820e7c3df0a5a)) (q (w 0xfc4036872d141e 0x247c22b855716be 0xf042f585e90c36 0x1fa43f8831b06ba) (w 0x1e743a48abb06c6 0x26429d8d6511ca 0x14ac263852d08de 0x2fc0e7808707be)))) (q (q (q (w 0x26429d87bf0e92 0x110c18441cf839e 0x265c08282fb0aea 0x4c004800f09c2) (w 0x122408c8c7d0bf6 0x26429c81cf090e 0xf7c295852d111e 0x73e60c88c0820b)) (q (w 0x18d468683f11ab5 0x1db43bf835d0636 0x73c00587710eea 0xbae4478445056e) (w 0xbc41f88adf0fc9 0xd741ff84e50c6a 0x1ecc3c584c70952 0x1f92184c7a10636))) (q (q (w 0x12dc540857505fe 0xc4613a82710156 0x22c188815b1199 0x185c3a686950e62) (w 0x5340e2815300da 0x137c17d8447094a 0x1e8418d83090fee 0x1e2c3d9899f0f86)) (q (w 0x14e4243847b05d6 0x14b4237888f0a76 0x1972184c52b098e 0x18d41f887e10882) (w 0x1fa41ff82ef0636 0x1e0c089846f0922 0x1ebc3f8835d0f3a 0x12bc581839a8623))))) (q (q (q (q (w 0x196c21583ef05fa 0xe6a1d4c50b029e 0x1f8417f83b193f2 0x2ba4396808b0752) (w 0x12044cb8e230892 0x13843f8835d0622 0x1e0c3ce87af06c6 0x41418488e50f7e)) (q (w 0x14ec296852b098e 0x4161ef888f0132 0x1a2a267c92116bd 0x352c1ce83af1622) (w 0x136c3f884cf0e5a 0x1efc3a480bf098e 0x1b44b587e08b97 0xc6c4b982fd05fe))) (q (q (w 0x120403f87e9116e 0xebc4cb846f0d16 0x172c4e68527073a 0x1e0c3ce8749017e) (w 0x14ec6b288e50f7e 0x172e043888f0132 0x1414036849d1745 0x33644cb831b12e6)) (q (w 0x11bc58381190da2 0x22c67e88ce8b9b 0x4ac6158731126a 0x1b40e28c350236) (w 0x267c3d0831b12e6 0x11bc05f85cd0bf6 0x1d3439c81ce8b9b 0x73c72046178e86)))) (q (q (q (w 0x185c2e687751b36 0x14ec4b686b90a4e 0x14e42e58087111e 0xebc6a341cf8132) (w 0x1dd46cd85cd9182 0x2af427f8afe8c2f 0x358c05f84cf093e 0x223c15b861714ce)) (q (w 0x131c154827907be 0x55425142b78a42 0x18662fd84cf893e 0x172c0e78521056e) (w 0x9e415082a9010e 0xf7c04c8539020a 0x73e2f383c0820b 0x9a41e0816b13f5))) (q (q (w 0xc041e5886d11aa 0x3ac5408e190aca 0x1fda0b5c31b0166 0xd541ae83ef097a) (w 0x23544bd83c108ae 0xc241e18e18856f 0x14ec244899f0bf6 0xc2629c87a10f86)) (q (w 0x386418981290fd9 0x1f946c282ff1502 0x128c24f8981088e 0x14b427183c310f6) (w 0x1e2c3ec83090a52 0x14e43d087c30f66 0x111e6b486188613 0x148418d82b70d75)))))))) (q (q (q (q (q (q (w 0xc24223846f133e 0x1ecc3e187a10166 0xade29d85390d6a 0x73a184c9d30781) (w 0x138e1ae81cf8636 0x223c155c9890555 0xf9c68b82aa8a73 0x299a155cd690a72)) (q (w 0xadc1558b070a42 0x29b2155c099020a 0x32ec00b453987e2 0x1dd43b68b511ab6) (w 0x2c00880150ee2 0x127c43d83fd085e 0x14b41e18b7d14ea 0x1dfa2e5c8bd0952))) (q (q (w 0x10bc221887b0a72 0xf0c1f3851f0a0a 0x138a29cc35d08f6 0x1aac66c84e38166) (w 0x11bc29584c705d6 0x172c244847b090e 0x1ab2175c2b7043e 0x14e409987df09c6)) (q (w 0x22f417583e70a3e 0xadc10f85cb08f6 0x21c2e6898885d7 0x173436844e38ee2) (w 0x185a29cc4890eda 0x1224271853905d6 0x87c15588bd0b96 0xaae0828099056e)))) (q (q (q (w 0x35942418e190fd1 0xf0c1f3851f139a 0x359215bc79d0f7e 0x12f43f842eb939a) (w 0x115c586835507de 0x23544bd88910782 0x1fa42b285670636 0x1a2c240807f0766)) (q (w 0xbac1ce83af132e 0x1f443df852b033e 0x11bc3d7879d0f06 0x12341888d6485d7) (w 0x224424543118902 0x15ac1d485670fc2 0x1124574872d0116 0x120c0e787e88917))) (q (q (w 0x388c4cb848b1aca 0x136c3f8835d0622 0xadc17584c709c2 0x1e743c187d10f7e) (w 0x11943f441cf8f5e 0x12bc189831b07de 0x1aec46a89430782 0x131c26d87f106ba)) (q (w 0x9e455080ea856f 0xadc29385290786 0x1efc3ce87af039e 0xaac5ac86b111ca) (w 0x41604c853b020a 0xaae21c8b2d0265 0xe6c1ce81fb0a11 0xaac3f3884f039a))))) (q (q (q (q (w 0xd743ee8dd30f46 0x393c29d87f503f2 0x14d408287c50f6a 0x33d442d41cd8132) (w 0x1bd460c8e390cb6 0x119423f847d132e 0x73426384af07de 0xf04189831b0fde)) (q (w 0x159c46a89431122 0x1f746e987a30aca 0x14ec3fa81f906ba 0x4143e287b51c9e) (w 0x73607580990a6a 0x1ed403f8d370d21 0x7e425482f31522 0x14d429d87f51c9e))) (q (q (w 0x4143ee8dd30132 0xfbc46f842683f7 0x12bc17e82ff188e 0x3a42b2894306b6) (w 0x7e41ae87a303f6 0x1ed4727853b0fea 0x26429a81050f8a 0x12a426380a3039a)) (q (w 0x14d429d87f503f2 0xaae0828e4f0132 0x1a4403f8995139d 0xd6a175c39d075e) (w 0xbac09981fb188e 0x7e41ae81cd0556 0x1ed4727853b0fea 0x26429a81050f8a)))) (q (q (q (w 0x1fbc40c8a64839b 0x1bd41cd8d350bbe 0x10bc46f8c4707fa 0x1fd458385050266) (w 0x1f143da835d0952 0x14d462381fc8267 0xea401686f48557 0x4cc26382ab0872)) (q (w 0x1fd40fc835d03f6 0x2ac3da8e4f0a76 0x2fc3a780b30d6e 0x26429a87c5039a) (w 0x2c443484133820a 0x7e4099839d075e 0x1fd43da87c51c9e 0x26429a853b020a))) (q (q (w 0x41617e8b2a8133 0x1b2099c33b0655 0x245aa41cd8356 0x17543f241f9801e) (w 0x1a5a0fdc7ed0fee 0x29f2155cb5f112e 0x2a6a175c0b30612 0x225c1de43099056)) (q (w 0xc460ea80ab0966 0x19aa1d4cd0d0cb9 0x1236352848b94f6 0xffa271c0ab01d5) (w 0x1114471865b15da 0x147c01686d08a3f 0x14d61128a9c8a3f 0x243a2e5ccf5121d)))))) (q (q (q (q (q (w 0xd741cd45d58132 0x179e045890e8bbf 0x185e6e586f70e7d 0x141230cc6fd0a11) (w 0x12243cb876d1586 0x227a31ace390da2 0x117419a8285023e 0x49c4bd81671806)) (q (w 0xa160e08ba6823f 0x259471b81930a59 0x21ec29643358912 0x1db471c86d10912) (w 0x89428584430f2e 0x197604c8755153a 0x1c044c786f3044d 0xa7c39d811f10f2))) (q (q (w 0x1e6c1f8865d0332 0x110c30a82fb066a 0x8f411c850b0a96 0x143c2758a9d044a) (w 0x1b3c3ca876d092e 0x13840c587990f2e 0x18d426d83fd0f3e 0x38e436880990eaa)) (q (w 0x168c20e411f8a3e 0x1e7c1f88879131e 0x12c448f88788473 0xa7c1428a5703aa) (w 0xcd43cd83f10472 0x142c217844305f6 0x1db408f867d049e 0x38e436887990f2e)))) (q (q (q (w 0x1e7c1fe84e1098e 0x26428f863509b6 0x1e441ae8792823f 0x1e7c04c84c7154a) (w 0x1d5440a85b10c32 0xa7c0f842398132 0x12fc691806b0e0e 0x22fc26d8877097a)) (q (w 0xfc411c406b823e 0x114c308806b0f3e 0x25b2035c51f0f32 0x11ec23280450266) (w 0x47e035879b12ca 0x1db419d8b7d05f5 0x299c36842398f2e 0x138411c852d0326))) (q (q (w 0x11ec4b28465023e 0x2f4208fc06b0f36 0x47c1fe88bf1c1a 0x16c4035879b08f6) (w 0x26428f8755102a 0x11bc4e08b2080d7 0x347460181670f46 0x8e60b98978823f)) (q (w 0x1c7a11ecce11a09 0xcd608d81371a0a 0x2c5219dca9107d9 0x12fe1fc8ad907ae) (w 0x260c1ae8aa90ef1 0x1c7a28fc7a30f3e 0xef45c380ab0c96 0x754434871e8a97))))) (q (q (q (w 0x152c1aa84c11a4a 0x126c26384ed09de 0x1e443ce8d5d0a2e 0x1c7a276ce450f42) (w 0x1fc045867d135a 0x1d52277c79700f6 0x2aac68245179abe 0xe8c38f885f046e)) (q (w 0x15022a5c7a10cfa 0xe8c51645a38186 0x1e8c32384ee8c33 0x22e426584d30f3e) (w 0x2fc05e873b0a7e 0x1dac3ca8c6f0156 0xd443d087930d9e 0x2240428b870e3e))) (q (w 0x2d1403644cb872e 0x8945a984d38442 0x220c41188170f32 0x1c7c3d084cb14c2) (w 0x1e441cb807b170e 0x265c45f106e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125355869667463),(7,125355869667467),(9,125355869667475),(11,1053922586415644778),(13,130869909619369464408956962),(22,136905372786861),(25,1914070526381473803),(30,96768768655499),(44,127242468005662085500534803),(45,7969948304129337295001),(53,9335174030109896605774),(54,1425454),(65,12483739734),(67,12886425686),(76,1572993),(78,8117544776917985763467),(81,138554908754137),(84,1094503917570801798),(91,14351864159359312551942),(93,1360188254817796143),(96,1121498024323154006),(100,12483526811),(101,136905573802137),(107,8154433764214355263641),(114,19194404886),(115,36574249204354882524618774),(119,213862125977699),(120,1022423230030520473),(125,80273610948643),(130,109407313256473),(131,873792345753075846),(132,480377259277109102104450097290),(133,124804368777350),(134,1121528814004174934),(135,31133086873890276111671321),(136,4929100957977402469016370397888576),(140,13087637672),(143,60152029256327052775896628943569412122),(147,3408000),(148,129206173704365),(153,14832722058),(158,819750800968704134),(159,72846193301954303540723881),(160,1035923583082487942),(161,1121528811319730305),(162,75262753556496315634163841),(163,130870942790162728790384674),(164,76473745663680668939780273),(172,9187564032778806100141),(176,68725584175163),(181,2170465443104858296936334769799197),(182,10994736874783114616842),(186,102815948316811),(188,576529479565672508),(193,837765199746654346),(194,1053937981860438154),(195,1053944578930204810),(196,1053944579064422538),(214,25841342136342),(230,20268302374),(231,76473745650168212870111258),(235,2547840),(238,1040432681274704047),(242,11289668611578937106450),(243,11289920815357093109778),(248,102266796662930),(249,133053390700723),(250,133053122240658),(251,133053390676114),(252,8412589092158076944526),(253,896343550772709526475916542026),(254,47834259308566),(255,4868342863871885742601769321504888),(257,1441253594174595132),(271,136905371951218),(275,7158165463547868733606),(277,111829881547431942942285874),(282,6752197464743073595478),(284,1058471268503085224),(286,767592344306570310497572675631),(304,1139543212647915689),(305,1053958323832209555),(317,12765664862997775466522),(318,626471715551038917278556504230),(321,3514390),(322,8892204445222357557421),(325,123617277192009961460531234),(326,1012665177679282908346349535261),(341,2353044268041280957057245622231069),(346,136355885498517),(347,42041886293352437252899329580781395994),(356,106115087212567),(361,132504104607830),(362,80273610948675),(365,188022327369750),(366,32040297801453765893636102),(371,1769969634775760962),(373,3357699279667662872605),(374,138555110088899),(377,9298280542513911234761),(386,1468229559387742214),(387,13423403142),(388,1116998272919207993),(389,1094503917571219657),(392,54105149440898290397438034),(400,1558304301049856011),(401,12175328513094859710474),(402,12175328519691929477130),(403,11585037213481465954351),(404,15705284811),(405,13691871370),(406,15705137290),(410,93700274204117564702441528),(412,1639378441600868396),(413,8412688185095250772125),(414,129207784546474),(429,391858252255805462),(433,1139547611231649980),(434,34458075595187426402336786),(435,1135039059036799105),(436,14228807826),(437,38689869442725882091987023),(439,1121523314298642585),(443,14564352146),(444,14832787602),(445,133605831123122),(447,9335151511563211866289),(448,76171514204273412018733223),(449,12684623937),(450,1139547061408858300),(454,1035927981128999055),(455,76171182131347189529133243),(468,127558852821192),(472,391858252256043030),(473,1288079527045734425),(489,30226576990133590396780572),(496,8412706201692783509657),(497,139101979648157),(505,194620672491619),(506,194621209362531),(507,194621209395299),(509,1058449279075893421),(510,16242229475),(511,16242262243),(514,891425031574052344718489354278),(515,2028404386284037923462673126735878),(523,136905372786797),(528,13208332681419566997542),(530,128106460790951),(537,1135039612953878729),(538,931039717589282765553613455448),(539,7583834172),(547,9335169526511611388024),(549,1292599619347955737),(550,1080992019110232232),(551,1117020816129196200),(552,1117024664621220008),(559,2809984),(565,75264192600716640590872729),(569,131956831207503),(570,114852675792886373519163437),(572,13429788193594314162220),(581,1288115265536188444),(582,157240632999964),(583,1135039063399416012),(584,1080994218401956012),(585,76171514199766513923948765),(586,1135039063399170220),(605,100060793077810),(607,9335147005214604370114),(613,9150161583440554246222),(614,76171514195240371220742273),(615,16175169705),(616,757657087291571744494617780242),(617,1360188254817992854),(619,1040432130579177622),(620,100616656593031),(625,2343067),(626,136355885498580),(627,138554908754132),(628,138555110105300),(630,2329668624017437160809994068514640867550850382554553081934),(631,8965959887516999467031),(636,139104597278893),(641,132504104575133),(650,6973711533059362496566),(651,1116998272918601785),(653,601692661014597148005957599258),(654,940910601039015798629649203260),(655,567652469930711720942648887203753020285006),(663,3539072),(666,12416188481),(668,9335174030111306186830),(670,14905550244087023403072),(671,14351864145614343323654),(672,133605830836370),(673,14315123789751604543522),(674,2312442300355490579888528234397714),(675,14942159955973048975366),(676,15089733908562725388294),(677,51512615448711222461074494551489175630),(678,55011732854895854009794598),(679,3449143),(680,1616823056242884630),(681,3514655),(682,3547451),(683,109411771653779054783848495),(684,2028399433919380983149711151349784),(685,586850076478099532079491612810),(686,463919145969901590),(687,1139543762806857929),(688,3416349),(689,3383583),(693,157236001693722),(694,3547158),(695,14794739135668052885538),(696,3187043),(697,3187015),(698,127008761258150),(699,1787984033285242946),(700,846779546028261515),(701,8929061902373466005673),(702,13651113095329869389874),(703,8120705079),(704,2711851),(705,11179569179663431901240),(708,3154427926),(710,3547439),(713,1441255793197850680),(715,2548015),(718,3547447),(720,76473450479738993033724076),(721,8966135536154911678619),(722,157233853972505),(723,1058470169864003759),(726,14020088512500852293692),(727,80273610948709),(730,1026921331898515606),(731,4722758331775112658969),(732,3547457),(733,3285347),(734,2028466290842563395867442206031878),(735,3285353),(736,1824012830304206914),(737,1035908187906162790),(738,1837523629186318402),(739,1089951383434608754),(741,12215058560),(742,9335174030110701928617),(743,1094503917638443208),(744,7084400972809869197339),(746,1572886),(747,579425760714622238660811366566),(748,37783396492986990186438681),(750,116010826260627),(751,12618090910408099020822),(752,3514711),(754,1121502422705299632),(755,8590647351),(758,3514715),(762,1080944184179867760),(763,576493741612089370),(764,702641815480746012),(765,136350985945208),(768,139104932995265),(769,35063091988392191935791142),(770,136905372541104),(771,869295345343209638),(772,75264561580615967167668376),(775,1441220604597854264),(776,15705358563),(777,297139463225707137219013656616),(779,157242646298646),(780,1540297598853333017),(781,3481963),(784,819750801304248454),(786,9298023807094353002650),(787,9334921798841869369497),(789,136905573728417),(790,3481969),(791,1558384020005216334),(792,96768768688167),(793,1139547611231748280),(798,1139516821147566234),(800,75264635322574957832405161),(801,8560329705972183711912),(803,9335169496821240537242),(804,3449209),(805,1094478076094898330),(807,190773857886268),(808,72544182955734515415900189),(810,1558314196654506013),(811,134156727894228),(813,1121523315976634537),(815,576511335945879581),(816,75264044855604722401665196),(817,1974501),(818,576509136654090262),(819,125356339462312),(820,10552672619532743835735),(823,56523075042764573104979992),(824,13624508557),(834,94569275523096),(842,1094477526137757862),(843,12765561280206010277917),(853,94569275555868),(863,819735405792378934),(865,837749804301860922),(867,864771402066083904),(868,2842752),(869,4722848418613416312911),(870,8892366571509669814442),(872,11544100942),(874,11544100950),(876,80273610948698),(878,30790016974873),(880,8633923006042299809964),(882,8597218666330316988586),(884,6936818042712114741386),(886,8929061901822569136274),(888,2629760),(890,138550009200764),(892,1441220608355999797),(895,614091710584585833374241325254),(899,1139544862318100653),(900,58639839069354977142194310),(901,131953609793590),(905,19261644847),(906,12214738998),(929,102266125484090),(951,22951780374),(957,1504258906229694538),(966,1080992563899408509),(996,126455381295206),(1022,4722758331775381331994),(1023,136902151168153),(1024,2941231),(1025,8590467132),(1026,157236270161942),(1027,130304678666394),(1028,106115422945437),(1029,11843386222602074521656),(1030,4722911482203211309112),(1031,1094503917638443206),(1032,4169450606597081784362),(1033,13872496542763753201752),(1034,3383424),(1035,576527280542253112),(1036,3481959),(1037,4722884455657577693222),(1038,8486326530506415587462),(1039,100617260703894),(1040,47832447180842),(1042,15200693644017212915768),(1043,391843957598208026),(1044,1094503917571121322),(1046,3547423),(1047,1058448728514674830),(1048,1360143716006092842),(1049,103366643630123),(1050,1094478076094898346),(1051,3506304),(1052,2351232),(1053,108202661326189092844003375),(1054,101167351095319),(1055,19193880635),(1056,73450914385105060206190726),(1057,8965991420966902775942),(1058,623992811276126011666770133146),(1059,11806492736650255753272),(1060,139104596893867),(1061,50583642456093),(1062,9187573052623585460403),(1064,139104396075240),(1065,1044962122311065775),(1066,2629654),(1067,70373106745366),(1070,80273610948694),(1072,3481935),(1073,48384350666774),(1074,1085473625350676640),(1075,3514703),(1076,1396163716999209010),(1077,309517351981630540618521722909),(1078,3416379),(1079,9335142478522279706794),(1080,2596457949340253374254621141884954),(1081,1134987379708313724),(1082,9298028310144627245212),(1084,3440768),(1085,1139536064882999490),(1086,1139531664957218976),(1087,8590680123),(1088,1040432131049119787),(1089,3481903),(1090,28521652262),(1091,1121528813870096557),(1092,199018786103370),(1093,2810167),(1094,30790016876569),(1095,16980418780),(1096,3449175),(1097,133057014022223),(1098,1044962120432017583),(1099,3039579),(1100,1292563883072307222),(1101,10588949044705714552854),(1102,14564253839),(1103,70371898638374),(1104,8590319654),(1105,29058523174),(1106,23018725414),(1107,869290946961080477),(1108,1116998272918667321),(1109,1040432131183337622),(1110,3416445),(1111,1121515066820493479),(1112,1044962122311344322),(1113,869298643810304046),(1114,7121285487298574753916),(1115,396364600662245398),(1116,1747451636638908482),(1117,69823878671836992849109138),(1118,16980418748),(1119,1139547611231617208),(1121,869297544769192109),(1122,133606032556210),(1123,1139516821147631770),(1124,103366643826827),(1125,1085473625686343855),(1126,3154460694),(1128,9335174031210213376168),(1129,1094504467595583658),(1130,3416411),(1132,1094503917571162290),(1133,20871069718),(1136,23286988822),(1137,1139547611231748312),(1139,10201784459),(1140,1121524407836917846),(1142,76171514204247569401266278),(1143,1139543209829310624),(1144,1135039057694302232),(1145,1040432130981970062),(1146,1089997560506671187),(1147,1134992872366907451),(1148,8389140509),(1149,1089976668779077696),(1150,869298094457725081),(1151,15503745190),(1152,70373106712598),(1154,8929093428119875035250),(1155,57491139286466450171145564504941871110),(1156,132502963691687),(1157,869295345141883022),(1158,1048602),(1159,1048598),(1160,16711983288),(1161,8965964399369474465945),(1162,623994324093756131316914692244),(1163,129206173802669),(1164,16174678121),(1165,15772459212),(1166,1116994424628682904),(1167,3449203),(1169,1288168044107890775),(1170,16174678125),(1171,132503567728809),(1172,5050894460773731803735194545209366),(1173,103366643761203),(1174,623996742093032377854448730280),(1175,9187505488733100589209),(1176,270248416054034454),(1177,3800281511003225972778),(1178,1099011914909302966),(1179,8633918497494601515146),(1180,9298280542513307066551),(1181,29922832695026112912244742),(1182,2170465435547780508135207559380998),(1183,869297544769151130),(1184,1094477526070411325),(1185,3416435),(1186,1670866251771428886),(1187,28789915670),(1188,14020376746725965987948),(1189,925782),(1190,1855553423609962525),(1191,13651153631026661179442),(1192,8633913992245169733770),(1193,1049439880529387670),(1194,175930249584699),(1195,1116998270905163831),(1196,76171218835662161023672476),(1197,9150639005139001606187),(1198,1139540462862344379),(1199,12765709912188457246749),(1200,129207784136843),(1201,129207784038539),(1202,1139543212648317098),(1203,4280162589091381526557),(1204,139102985822269),(1207,1085496717980688557),(1208,1414180314800414770),(1210,103915594293390),(1211,11585073225236054728730),(1212,125355869692072),(1213,3416427),(1214,1085473625686335657),(1215,770185909051547674),(1217,1135043461780512846),(1218,13873000952519625211960),(1219,1139544860908855483),(1220,1026923530921771164),(1222,131954280882240),(1223,3449191),(1225,9150670557827942875336),(1227,1121521666105114818),(1228,113643749955257344492838937),(1229,9335079424828357542027),(1230,47832447180838),(1231,9335169524304802873450),(1233,1121515067424448672),(1234,1914089222441615402),(1235,19260629034),(1236,8154415755863763951803),(1237,9150454358654328242328),(1239,106114683740217),(1240,16106864719),(1241,1094477526070509718),(1242,136905573728361),(1243,1094477526070542490),(1244,869297544030929050),(1245,106115221528736),(1246,16106831951),(1247,481918149437284378),(1249,106115490046105),(1250,121508988420272),(1251,14564253830),(1252,103370241644737440403423254),(1253,133605831188693),(1254,136905573990569),(1255,157236001456153),(1256,1094498968359362743),(1257,2842911),(1258,1139541010403442861),(1259,1116963082103955511),(1260,563016481593032760),(1261,576511335945879578),(1262,235851082842137),(1263,247615514018881117781284241414),(1264,1121502421899804825),(1265,1099011915513651410),(1266,1292566082363932698),(1267,3210003717241516040217),(1268,30790016974870),(1269,76171514204269013838307544),(1270,1441220604597829661),(1271,8486331036855090684078),(1272,1058448728716075162),(1273,13356005721448725102666),(1274,136905372786864),(1275,9335169527061367455956),(1277,247615514129579597171806781446),(1278,1026940025743884441),(1279,1657391190910009447),(1280,12765628834750780792861),(1281,133052451061874),(1282,70374582861849),(1283,157234122432534),(1284,1099011914909311159),(1285,851276548451418246),(1286,114852675792886373922201692),(1287,1067480117562171565),(1288,576509136654090295),(1289,1094503917571096746),(1290,842273747041968275),(1291,517963990832963606),(1292,8590147606),(1293,396364600662482970),(1294,70374583099418),(1296,1062978719977930920),(1297,1085494518957400233),(1298,70374851567638),(1299,1139539913106604205),(1300,85220741799991),(1301,1035925232752582790),(1303,869297544769020057),(1304,576529479565672540),(1305,13208413754460270772294),(1306,70373106745370),(1307,1139516820946133145),(1308,136904768495769),(1309,8670987639222433071242),(1310,576493191252230170),(1311,9335151511563212128460),(1312,70374046384198),(1313,576491542320398358),(1315,1139539913106481325),(1316,1089974476467519658),(1317,132504104698025),(1318,106115490054297),(1319,8892199938872944361518),(1320,10469466139),(1321,1878051077896093722),(1322,5132066196407620016681475903127746),(1323,8486331036855090659496),(1324,126035239624317294332043293),(1325,15090724729621026455562),(1326,6899915550115495256203),(1327,4722929491653046165533),(1328,3473536),(1329,9298276039463033012434),(1331,136905372827817),(1332,119309965164728),(1335,9335151508814030282946),(1336,19193880605),(1337,13873000952519625441368),(1338,136905372827879),(1339,101167352135815),(1340,4612167953620597448726),(1341,19193847833),(1342,1288079527045947421),(1344,43435675926554),(1345,921139219441970303187357958226),(1346,15089733922307694616582),(1347,1040432681274515591),(1348,70373106745400),(1349,14942272563556993163270),(1350,47832514355250),(1351,74962256293719262832951367),(1352,1026942224498704541),(1353,16617114724944771795730637837180223498),(1354,8590647321),(1355,1085496718383251629),(1356,12765709907790410670109),(1358,8590467128),(1359,626470506403817828721353949353),(1362,576524531696156754),(1363,1139543211641364653),(1365,127558852591655),(1366,1121528813937426601),(1367,8590680093),(1368,1139544861915488429),(1369,58639802162356030840946826),(1370,76171292834334579537576138),(1371,136903962919065),(1372,623996742166823858302160109778),(1373,1139539913106366621),(1374,100067102228534),(1375,72844938756707061037490322),(1376,626472622208501129054197973186),(1378,1121496924475957398),(1379,66526292623385),(1380,1544798451580813394),(1382,3800425643785433858070),(1383,1504250109599760391),(1384,8855306451275415355552),(1385,1085473625619144864),(1386,1094503917571096749),(1387,19193847863),(1389,8929066404872709161106),(1390,1139516821147631786),(1392,1058449279075721355),(1393,12765628834200420999227),(1394,104576326629737570555781179),(1395,8389140539),(1396,1121523865061089449),(1397,1121523315305275561),(1400,1121502422705299616),(1401,9187573051525080752340),(1402,1288079527045980215),(1403,132504104575136),(1404,1085497268072095913),(1405,1094477525197996179),(1406,1338782651207984607975840436797446),(1407,1026921882392559784),(1408,9150666051479267909830),(1410,1666466560019677234),(1411,136905574195369),(1412,1121523315305160857),(1413,76473708765688922161774764),(1414,12618090910408166268950),(1415,12618090910408166268998),(1416,517963990832963609),(1417,576527279736946744),(1419,9298280542512569057464),(1420,1139544861915709645),(1421,1049444828398821536),(1422,594281946773377150287860064285),(1423,1094503917571219669),(1425,1040455772025577647),(1426,16376553667),(1427,1085463729074946190),(1429,48384350666777),(1430,75264524660127665212825794),(1431,1044962122311000233),(1432,129207784259722),(1433,1099011912359174291),(1434,7121294492848293650486),(1435,139102986313901),(1436,4722884447410435317786),(1437,1040428282691272873),(1438,7121294495598012334134),(1439,103366643761299),(1440,29058523178),(1441,16107700288),(1443,481935193209880602),(1445,132506923163821),(1446,58639839069350577686372486),(1447,8966135548799832473746),(1449,1040432681274695830),(1451,8523413684433464967302),(1452,131951865233435),(1453,130305819254922),(1454,2089335797133173826439968242941962),(1455,111829918476942290041921591),(1456,15369437304),(1457,1878064824006098994),(1458,9335079425928473149594),(1459,1085473625619234989),(1460,8412539550912639869078),(1461,1042415336882693115867868577814),(1462,76171182131347188388020378),(1463,127008760782983),(1464,1099011915446534322),(1465,1121528813870399654),(1466,166037463359530),(1467,4132521078658400092226),(1468,1139531665762648237),(1469,13651113095330943262770),(1470,136905372827849),(1471,1139547611231699156),(1472,1139544861915439277),(1473,16107651130),(1474,70375656841263),(1475,1540279456911474743),(1476,9187577560622870315190),(1477,10552375365464662663246),(1478,1080966175620202523),(1479,3209999211993493815325),(1480,1085496717980573866),(1482,12323506031599903498314),(1483,20268302378),(1484,806214706070511642),(1485,4243142982560129671197),(1486,68915929924027608517173394),(1487,13208386729564038815782),(1488,131953878229050),(1489,1026917483809177768),(1490,7158183480145401471146),(1492,105564660367424),(1493,1135043461848514738),(1494,132502963724459),(1495,102816283992218),(1496,127008760971398),(1497,1094503917571063974),(1498,1035933472713662528),(1499,1094503917638443174),(1501,101716571013289),(1502,4243142982560129671194),(1503,9335142475223409205418),(1504,6862977020473640075402),(1505,139104395583661),(1506,1139539913509134509),(1507,1139539913509036205),(1508,8929264565456276480169),(1509,819738698823688242),(1511,8929070911221920907410),(1512,1139547611231781052),(1513,247615514129579598823825883142),(1514,1040455770549117063),(1515,131951596527640),(1516,833262699832221838),(1517,1058470169796796554),(1518,1058470170803527855),(1519,131951864963100),(1520,1966170),(1521,138553297805468),(1522,138555110064257),(1523,96768768532615),(1524,1139507470265040974),(1525,96720817753109979617255463),(1526,1085496717980590253),(1527,8633913992795529773222),(1528,1053944579802652841),(1529,129758144512204),(1530,134705611301043),(1531,1139516821147680944),(1532,15975704609036243050543),(1534,136905372336297),(1535,8121098266),(1536,12765628834750780792858),(1538,1121523315976298665),(1539,116562394153159),(1540,6863017556168821358738),(1541,75264155684704996470218931),(1542,69520355917831526730317998),(1543,9187347846252058771629),(1544,1121502422369714342),(1545,9150422813659485626426),(1546,1116992773347287094),(1547,132503836164269),(1549,869295345141883040),(1550,1121528813870317752),(1551,9298212923638247186507),(1552,1139516820946280621),(1553,1089973376754573478),(1554,76472675504789026187223188),(1555,34760233285634986286137366),(1556,136902151209113),(1557,8634098640380251963559),(1558,1085473625283633206),(1559,70373106737181),(1560,1080994218401956011),(1561,74960522106096258035064984),(1562,8744810635517526139046),(1564,9150666051479267508390),(1565,108202698242195238399959087),(1566,1121528811319795872),(1567,129204160364682),(1568,1925349),(1569,73148498426729669506482344),(1570,16175112368),(1572,72846414748441684632535215),(1573,101167351849095),(1574,73450951463264431780536494),(1575,134700376170642),(1576,9298240006267967209642),(1577,1026926829792256142),(1578,12765628834200420999194),(1579,1135040155125456982),(1580,13355924648408021327914),(1581,139104395591853),(1582,85772310077578),(1583,68915893012529460567990440),(1584,9187564022332975931565),(1585,103366643605651),(1586,9335137998014611202235),(1587,139104396075184),(1588,8965964399369474465938),(1589,623996742166819330510323900585),(1590,13651113095330339184727),(1592,9335169527061702738093),(1593,12214550551),(1594,73450729886136926427553966),(1595,6936818046562217574567),(1596,16241279089),(1597,16242311282),(1598,15235121320),(1599,125355869667495),(1600,1026915284316119174),(1601,869297544769167533),(1602,1116978477884440669),(1603,7121289990348647784615),(1604,9150404784419448447030),(1605,869298094524981417),(1607,914334090999971996),(1608,12618090910408166268953),(1609,1135039063264878779),(1610,133605830647955),(1611,8412557564211637756058),(1612,109413756493959),(1613,1094477526137757831),(1615,940890953706573412557417971755),(1616,103367622207080622914215958),(1617,1139532212162674826),(1618,1121515614361501830),(1619,9298262511619103187123),(1621,824254950485975175),(1622,842269349196906635),(1624,828762948696760467),(1625,846779546565165203),(1626,8670987630975357599883),(1627,626472622134709629916601049248),(1628,9298240006267967250602),(1629,284758551638698843234070356047),(1630,1040432681274720431),(1631,8523422683936205406358),(1632,8966176092741149466777),(1633,563016481593065532),(1634,130307430113448),(1636,1135044011537268920),(1637,9298280542513239957673),(1638,106115221553305),(1639,106114684625049),(1640,23019053081),(1641,11437499272096421175318),(1642,1121521114201645228),(1643,9003105611335123452051),(1644,128654404550762),(1645,824254950418882710),(1646,846779546028318867),(1647,27716706333),(1648,1035927975088218151),(1650,157787099717679),(1651,10200997911),(1652,19194413115),(1653,8633913996085943459883),(1654,9187564043226314096814),(1657,102264782405655),(1658,12215058455),(1659,58829979476015),(1660,544998782938046489),(1661,576517380843626538),(1663,9150620988537844391975),(1664,8929278036666497851439),(1665,13087752347),(1666,1396163716999208998),(1667,1288061932712206361),(1668,601709891897159250223108923542),(1669,11806492703664571342873),(1670,15571148995),(1672,1121523315305357481),(1674,8965959894120512241802),(1676,11142887389289425362991),(1677,127008962429102),(1679,102266796662923),(1680,70376864882743),(1681,1121498023584800846),(1682,1099011913835569335),(1683,1085473624948015190),(1684,842259452384034902),(1686,127008760971407),(1687,10470252679),(1688,70126220951324129169359015),(1689,247607957310063223079140941863),(1690,1058470169796780186),(1691,120960775856281),(1692,1121530463808970936),(1693,136905573728409),(1695,12483518599),(1696,132506923311277),(1697,132503030849622),(1698,837769592356388891),(1699,1121528812863299737),(1700,74960485185556819997106236),(1701,9335174016363987919017),(1702,157240632500302),(1703,132506654736553),(1704,8523422683385711239318),(1705,5302149146),(1706,3154460698),(1707,623997043402050974995499638963),(1708,127008761127081),(1710,1080992561818869838),(1712,2170465435547780508135207559438354),(1713,1139514620849135674),(1714,131952939434096),(1715,111829881506892948957519927),(1717,8707921672960839467182),(1718,71032804635587153011163306),(1719,7969817691493806317718),(1721,93698687838172068329078806),(1722,1085495066498539680),(1723,125356205236392),(1724,128108406907051),(1725,108203104088588605979025455),(1726,1139543762806513837),(1727,1094500068944609448),(1728,157245867769962),(1729,8523413681683813367961),(1730,133605965004968),(1731,8855491099955487432747),(1732,19193618461),(1733,138554572243023),(1735,1058448728313364636),(1736,869297544769151136),(1737,7158165463548002771082),(1738,846779546229506194),(1739,1139516821147566131),(1740,1139543209829400749),(1741,11544100954),(1742,8855473044873370263623),(1743,9334921799391759401128),(1744,76171513983568989845381297),(1745,157247075483772),(1746,1085470326346064026),(1747,601708681643106455508897849408),(1748,1288135057013956672),(1749,56825417187140972361957516),(1751,463919145969901593),(1752,188572351553558),(1753,8965959893569615552647),(1754,138550948364315),(1755,9298212957725321977899),(1757,1058470170803527819),(1758,132506654875817),(1759,76171514204247570341306537),(1760,1080994214576505000),(1761,102258473934875),(1762,102265050841115),(1763,623997044361407791257596919991),(1764,76473413518675959879155880),(1766,4722929496602325114972),(1767,1040455771018895529),(1771,1116994972370542650),(1772,12618117945200271351833),(1773,157246404395122),(1774,9150454359204419666040),(1775,8929093430319905046642),(1776,76171182140359338062487722),(1777,127008895238312),(1778,1053925883809448025),(1779,6936818041062578905222),(1780,16309330146),(1781,7158178974346951868550),(1782,74962256293718160435437736),(1783,76171182131326297667141807),(1784,1288077326143430681),(1785,76170812822610865602355225),(1786,72542670448849852262834336),(1787,8929264569304701395113),(1788,1237120),(1789,157242646298682),(1790,9298276039463033086162),(1791,68915892994512863035252908),(1792,869290946692645017),(1793,4624854911611423452702424729747624),(1794,1085468127255666827),(1795,58639839069354975732777094),(1796,102263171956758),(1797,12766200846878434131994),(1799,103372086837060417840930838),(1800,11585037196439035527179),(1801,1085468127255675049),(1802,126456722677824),(1803,109412029908202684592807978),(1804,481935743771074586),(1806,8670987631525918752924),(1807,16107618358),(1810,133603750527158),(1811,1139543212648317132),(1812,109412398870107956041179215),(1813,12766281934764289785882),(1814,136355549028477),(1815,1558296054712647739),(1816,414381199000559638),(1817,601677549331022881359477039130),(1818,576511335945879611),(1821,73446966471072129072193565),(1825,252231818252861462),(1826,136355549028430),(1827,1117024664687747178),(1828,136355549028442),(1829,1080990363064148070),(1830,1117024664419311718),(1836,8412562077157583814810),(1837,136351656296513),(1838,601709588411321238805166506118),(1839,73449401725068868234485894),(1840,1022419930287661190),(1841,109417084915129649931599914),(1843,1026923530653245579),(1844,8486321999412554227754),(1845,72544035498877165318299690),(1846,70729244699792236700360768),(1847,76473450295073266436792473),(1848,76473228934144381922173100),(1849,76473745663680668939722921),(1850,1094478076094898315),(1851,8412539552562175885462),(1852,4612167953620597743645),(1853,56628540203030),(1856,396364600662245401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084361 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200c11f82010519 0x1e541a885c5153a 0x1e441cf86cf0ed6 0x1d5407986a30f42) (w 0x132c1ce83ed01ee 0xa3605589408403 0x276c401891f0a3e 0x1a8a1a8c879024e)) (q (w 0x1e4c1a883df0cbe 0x1cea1a8c3c30f22 0x396a265c7931c6a 0xd461e184cb06a2) (w 0xfa41f3824701ad 0x35c2f3871e81af 0x8043c883510eaa 0x1b44f1823c8403))) (q (q (w 0x13a438f822509da 0x35c517829901e2 0x20dc2f685e10786 0x49c45688790a9e) (w 0x298c3d18a610c5a 0xd743cf835507b2 0x1e443ce8e450402 0x9e448940f18f26)) (q (w 0x2a744018e5b044a 0x29f4351423d8eaa 0x8f406b80f10e3e 0xd743cf88370aa6) (w 0x1e443ce8e450402 0x287438f40f18f26 0x2cc3c880d706a3 0x8f43c983df0d46)))) (q (q (q (w 0x8041ae879f01e2 0x1e4c3c8879d1c8a 0x1e4c1ef8d4c81af 0x290a078c8370aa6) (w 0x894260808b03aa 0x270c16684e90e3e 0x9e414083d90eaa 0x1e8c71d8e330d46)) (q (w 0x35c39d80bf01e2 0x1e7c1aa83c307d2 0x391433e820106ba 0x35e3c987910f3a) (w 0x1c0444a889d11e5 0x398c228811f02b6 0x1e6455c84d70f36 0x22c1c8871f1466))) (q (q (w 0x298c1f78e0900f6 0x3cc1f683ad074e 0x1e7c1aa87a10f2e 0x1e7433e820106ba) (w 0x1cec05f80d70f22 0x25ec43c898f0f26 0x38ea078ce45024e 0x3c4351811f879a)) (q (w 0x8041ae879f0f46 0x1e443ce8e450cfa 0x1e4a078c73b0f26 0x8f641b855314e2) (w 0x1b441258cdb09a5 0x3a403d808b0e3e 0x3cc1f689fd07c6 0x220c078823d0d46))))) (q (q (q (q (w 0x20dc53080bf0aa6 0x19f43cb876d0e76 0x35c3c987911c8a 0x31a428b881681e3) (w 0x131c04f8073145e 0xa841f1852b184a 0x27f41ce80f30f42 0x1d5211ec76d0f2e)) (q (w 0x94436844518afe 0xa3438f44cb945e 0x1d5422888031432 0x1142146c4ef0996) (w 0x349404f871f145e 0xa7402384e901c6 0xe9c4fe823d051a 0x1e5c3b680f307da))) (q (q (w 0xd743cf83550f42 0x11e3c987910402 0x3c40238aaf0d45 0x1e4c3ce867d01ae) (w 0x204c3cc40479c8a 0x34944e884c707f2 0x1e4c0598a0481af 0x9e4150851c81e3)) (q (w 0x1e843ce864b01ae 0x8dc4c240d79c8a 0xbf406b871f0a96 0xe641aa83b70f3e) (w 0x22b405586191942 0x28642f086490a9e 0x1a8c41b8879024e 0xe8c03f8e0901e2)))) (q (q (q (w 0x1e4c3ce8047012a 0x11e72287a10f22 0x32d44ba812d001d 0x284c59885a7007e) (w 0x251a06bc17d07f2 0x34b40de40f1817e 0x12d408d815b07de 0x16ac31c821104d6)) (q (w 0xd740ef80f10b36 0x1e440458793017e 0xc8c2c0816c8403 0xf040c680310666) (w 0x17b413582671c5e 0x12d431d86390aaa 0x32ac0254031817e 0x93c0b988e7037a))) (q (q (w 0xffc1118cbd19aa 0x5b40ef871e82db 0xffc229803103aa 0x1e443cf835d07de) (w 0x80438f40318346 0x2ec400380250dda 0x11c3c98031085a 0x842018c79f0e76)) (q (w 0x5b604581df11b6 0xc408d81370e3e 0x1e443cf873b017e 0x2fc0b640318f26) (w 0x1194662846c82db 0x18ac578418d8256 0x26413c84c70492 0x247c09382670966)))))) (q (q (q (q (q (w 0x17bc2f488d50aaa 0x8f61f5850a8403 0x9e4217824915e2 0x49c133841d0132) (w 0x18dc4a185551032 0x1e6c1f884b50c76 0x8041e08313031a 0xd7405f80470f2e)) (q (w 0x1cec08d816d0e3e 0x1e8a0c6c7930f22 0x6cc62942018a66 0x19f20d9c7970596) (w 0x93c146c099140a 0xa9400943238492 0x1ffc0d987a30122 0x3c441b80990a66))) (q (q (w 0x754191821d00f6 0x1c7c09a812b031a 0x11c3cb811b02da 0x1e443c9873b017e) (w 0x18e20c6c7990f3a 0x1e4c39d8b5f01e2 0x10641ad40f18f22 0x131c284839d184e)) (q (w 0xd7405f804701e2 0x1cec3cc816d03be 0x1c7c04587930f22 0xff40c687911846) (w 0x1c7a018c79f0062 0x6361128323177a 0x1cec05f80470062 0xc63c8879f0f26)))) (q (q (q (w 0x5b638f8ce102d9 0xfac1d782d10519 0x308c6e3814d1a96 0x11c0b683231886) (w 0x1e7c3c9873b017e 0x5b6018806d0f22 0x17940d9c3e91b91 0x14cc3d182a5059a)) (q (w 0xa36023879d0132 0x19f40ea8b051a75 0x247c03d807f043a 0xd7402388791c12) (w 0xcce3c987910f3e 0x2f24199828d0da1 0x1b42018c16d0062 0x1e8c1668441054a))) (q (q (w 0x264299862b0a0e 0x22c0788e09098e 0x1e443ce80310e3e 0x6340b6879f008e) (w 0x2fc02387910f3e 0x2712018c7930e76 0xa94558836306fe 0x94c3d186d109b6)) (q (w 0x11c3ce80990a66 0x2ac41bf82ce81e3 0x172a0b6c4db054a 0x636023824904aa) (w 0x1e8a146c03101e2 0xaec423827906c6 0x1c7c127867c8667 0x1a8a1bfc56b139e))))) (q (q (q (q (w 0xccc13f87a307be 0x158c2d882bb108e 0xa343aa822506fe 0x1cec05f80470f22) (w 0x9fe01880f10f26 0x1e42146cc530375 0x1e4c39d80bf140a 0x136c315816c8667)) (q (w 0x268c0cc86d082db 0xebc07b8c2905a2 0x18ac58d86d086ff 0x1e8c26d863302da) (w 0xdfc33e83330a66 0x9fc01880470f3a 0x5b404c833282db 0x1a8c1e18d368667))) (q (q (w 0x1e8c140811f1c66 0x19f469d83af09b6 0x1cec05f80470666 0x26413f80310f26) (w 0x19f2018c16d0eaa 0x80c285416d939e 0x29ec33e4203875e 0x14bc41685b90406)) (q (w 0x2a543c842038f22 0x9fc51c867c84ff 0x5bc3804333808e 0x34140ea8ce104e2) (w 0x348c38f808b1486 0xebc2858225049e 0xdfe3c8852f0b3a 0x1c7c0ea822f10d1)))) (q (q (q (w 0x273c055864b04e6 0x80c13c837f0cfa 0x20b42ce83330eaa 0x1e4401880470a5e) (w 0x3c431987a28407 0x11c3ce82030a66 0xede534850a8407 0x65c16783e912b9)) (q (w 0x9243688a490322 0x1e8c14d83b704a6 0x348a228c0990a66 0x29ec33e837f053e) (w 0xdfe3c8852f105a 0xebc586807f0cf9 0x2fcc3cd44cb873a 0x19f407983f1122a))) (q (q (w 0x18bc25782f50712 0x131c2738a7b13d6 0x132c285850506fe 0x20b446a89430bc2) (w 0x11442978127106e 0x80c3cf83fd06ba 0x1e4c3ce87970f32 0x80e01880470f22)) (q (w 0x10ac1f7811b1251 0xfbc214437f884e 0x250c68284af0236 0xe6c2f185db0b3a) (w 0x131c045837f05fa 0xebc12785050e3e 0x1e443cf835d044a 0x117c1cd437f8f26))))))) (q (q (q (q (q (q (w 0xe263c8842705fa 0x131c1c483ef1549 0x117c26543898f3e 0x1fc1c4850509a7) (w 0x11441ae837f0cfa 0x1e443c9879d0f3e 0xdfe1018031008e 0x349444a8cd706ed)) (q (w 0x2e1c1ca871f05fa 0x1c7a1bbc39d0f22 0x130469281d51486 0x1fc22f837706aa) (w 0xeac280867d0b9e 0x80c0188791075e 0xdfc0788047044a 0x27cc1dc89ce86ef))) (q (q (w 0x49c6e6882d12f6 0x1e443c9879d0a5e 0x1e8c28284c701e2 0xfbc023837711c6) (w 0xdfc10183f90f36 0xe5664f8e628713 0x1e8c6ae861f0cb2 0xed42f0839a88a3)) (q (w 0x25ec21589f305fa 0x49c41b8dcd0236 0x93c38f808b1a0a 0x11442ce83890cfa) (w 0xfbc1fc84b70f36 0xc43c887930f3a 0x131c07882250406 0xddc47187a30a0a)))) (q (q (q (w 0xcd21c4c04706fe 0x8943c8846b03ae 0xddc1bf80f1008e 0x75e10183890852) (w 0x3c4102833304b1 0xdfc10183891ab2 0x34d413140f183ae 0x214c4e8854100d2)) (q (w 0x1b44078871f03d6 0xc41bf83891ab2 0x18472e40f18406 0x32f410e88e70122) (w 0x75e2e784b71936 0x98e1ae8ac90995 0x17844f983b5170d 0x3734093883712f6))) (q (q (w 0x1e8c3cd871f0a66 0x1e7c31985cf03ae 0x22c426383ef04c6 0x141c1ce83af0756) (w 0x1db410180f10a16 0x11c3c887930f3a 0x364404c40f18062 0xfac22086d104fe)) (q (w 0x3c401883af0cfa 0xb4404c41d7808e 0x75c226827f02aa 0x19f407883ab07d6) (w 0xe520ebc047075e 0x3574093897b115a 0x80e3ce87a30a66 0x22c38080e513e1))))) (q (q (q (q (w 0x46c34a871f19c2 0x21e4416898f083a 0x80c1fc87990a5e 0x131c25b87a30a66) (w 0x1e740eb8509117e 0x3c41f7842f008e 0x2bca072c7910062 0x1a5473441d7874a)) (q (w 0x35fc457806d0882 0x1e5c0ad817702fa 0x75c45f87a30a66 0x2db44b08b308407) (w 0x22fc018879d0406 0x11c07880e503ae 0x15040f583508407 0x14cc3c880ab192a))) (q (q (w 0x9d413c817884c7 0x116c1dc8a1884ff 0x22c0938dcd12f6 0x17741b443338a66) (w 0x56c199871f13a2 0x1e6c6ae826304fe 0x13743d185330406 0x75c28488bf098e)) (q (w 0x1e443c9879d01ca 0x3960788031008e 0x9cc07980ab02d9 0xf0c0ea827907da) (w 0x131c6e684b30a32 0x178431784cb0a12 0x23544a188ad0aa6 0x14cc6ae8127106e)))) (q (q (q (w 0xc4023879d0f46 0x1e44072879f06ba 0x2de20b6c79b0f26 0x29543688203853e) (w 0x1db421f844110f6 0x3c401880470f2e 0xfa46e0895c84c7 0x2fdc166815503fe)) (q (w 0xfc455280990536 0x1e5c26382630f32 0x3c4018804709d6 0x1e44072879f06ba) (w 0x7fe0b6879b0f26 0x178413fc099106d 0x14241f384cb130e 0xc4023816d03fe))) (q (q (w 0x1e44072879f0f26 0xf9c58c899682db 0x9e421b41ff8a12 0x2fdc24087550a5a) (w 0x11240aa887b05f6 0x2f140ff84e10da2 0x139a199c7970eda 0xccc5f9833585ea)) (q (w 0x1e7401880e502da 0xcd21a8c04701e2 0xc4072816d0666 0xcd602380f10f3a) (w 0x125419589611a69 0xccc1a88335071e 0x11c01880f102da 0x134c28443358f3a)))))) (q (q (q (q (q (w 0x1e8c299833506a3 0xc4023879d0666 0x3943cf879301e2 0x11a199c16d0f22) (w 0x3943cf879306a2 0x131c55243358f22 0x1e743d18533066a 0x1e4c3c8879f06ba)) (q (w 0xcd619980e507de 0xcd443d8a470da1 0xccc1fe843f0882 0x1e5c3b680e502da) (w 0x3960788031008e 0x3920b6cb810da1 0x6363ce8533031a 0x2ac43483230e3d))) (q (q (w 0x164c138827503aa 0x153c2dc818d0eaa 0x5dc11288790a5e 0x5b43d185330da2) (w 0x11c3ce879109fe 0xc407880e502ae 0x1e8c6ae849a82db 0x3c4217879d04c6)) (q (w 0x63640a862902da 0x63429982630f45 0x2efa0c6c16d0f3a 0x14cc3d186d11092) (w 0x2a0c18c89f284c7 0xc29f863f1172 0x383c1cd83730606 0x25ec4a185e10642)))) (q (q (q (w 0x20dc55281e111aa 0xfc41318a43024e 0xbc432b879f06ba 0x6343cc8611089a) (w 0x1dac3ca871f0116 0x1e443c9879d0d9e 0x55c112803109d6 0x3c402380e509fe)) (q (w 0x1752001c16d0f36 0x93c33e807f0492 0x1e4402380e50006 0x2ac1e183bc8007) (w 0xa7c4ea82730a5a 0xc6c32783c08063 0xa5c3f780990ed2 0x3452023c279053e))) (q (q (w 0xf02072c1eb1962 0x2ebc0558031183e 0xf0c72389da8063 0x31643f7852d17a2) (w 0x65c01885eb0c36 0xc023827102b6 0xfbc0f58baf0156 0x26cc5ba870c8063)) (q (w 0x56c0b78c5d18b2 0x2754296827107be 0x45c001829f1336 0x17bc2c681eb175e) (w 0x1da2023c5eb0c36 0x9e414b8099057a 0x1fbc62c815b04e2 0x17ac2dc861b008e))))) (q (q (q (q (w 0xfbc0f580030bde 0x2644018768808f 0xd22078c279052e 0x5b643380e90722) (w 0x316430f861d105a 0x2ac078827102b6 0x1ed43f7831b175e 0x692078c3ef0006)) (q (w 0x369c4d9811b0b06 0x32dc62e870d1c8e 0x5bc1128c01077e 0xf0c1f483df02b6) (w 0x14b45e8827101ca 0x3c414f899b13aa 0x45c0018031008e 0x18440f58baf0156))) (q (q (w 0x11e54e87588063 0xfa47248225196e 0x27542968bd101ca 0x45c3e2829f1336) (w 0x1502072c1eb175e 0x2ebc0728031192a 0x227c036403183d6 0xe140ad82490132)) (q (w 0xa7c4ea8b3f19ba 0x184111811b043a 0x1860018d8b175e 0x2645f282491185) (w 0xd741e088d5024e 0x1ed43f787f90636 0x3965d780ab0006 0x266c4ea8ca30a59)))) (q (q (q (w 0x45c03080e5053e 0x228a030cbaf0062 0x88c072c52f0236 0x2bc462e87050132) (w 0xe141f483df02de 0x266c4ea852d04e2 0x2ebc03087c5053e 0x2432030c031022e)) (q (w 0xfa457880f18132 0x14ba0c6c3850a5a 0x2643ac81a5828e 0x98e3db86d70ee6) (w 0x98c6078e491219 0x6340ce8ba50e0a 0x1dd414f80ab04de 0x1c142f28262831b))) (q (q (w 0x191c13a816f0322 0x184018829f031a 0xf7c07a887c831b 0x391c18d81fa84c7) (w 0x154c4bd88370a6e 0x3ac1098c390aca 0x201c1658c0f0156 0xffc296846f033a)) (q (w 0x2bc465b41fb853e 0xfa40fd8002857b 0x1fc20fdc29f057a 0x7ec3d786b112ce) (w 0x261c263826303aa 0xc414f82bd07d2 0x17e2018c18d00c2 0x2c008877f1402)))))))) (q (q (q (q (q (q (q (w 0x636055890c80c3 0x7ee14f852d100e 0xd7415ecb63024d 0xc404c81fa8607) (w 0x16f20fdc1130a1e 0xf241e283c10642 0x49c365830111aa 0x322a18cc31b1482)) (q (w 0xb947384321848a 0xc8e14d8a470b4e 0x320c1908e030595 0x4ac01e804a8643) (w 0x297c66c43339216 0x20246cd8d8f0d56 0xc641ae87d4866b 0x1ddc48d87cd0cae))) (q (q (w 0xbdc17c84010db6 0xd7418c42f78822 0x5c07d85af05aa 0x3c0048a0318a2) (w 0x3ee6c289790026 0x31f436a850f05ee 0xb566cd8d650a66 0x31f436a850f01f5)) (q (w 0x3ee6cd8d650a66 0xbde20484031549 0xd4607f810308b9 0x290417b82d70631) (w 0x49c4bd835106ba 0x3dc24542f78636 0xd4607b89ba8633 0xacc1bbc099057d)))) (q (q (q (w 0x108c54b86d486ff 0x5f46a181b71676 0xe564d28a608713 0x1b521dac251145d) (w 0xe1c03c43b9853a 0xe1e14c827480f3 0x19fa200cd4313e9 0x8bc2858451875e)) (q (w 0x6fc5d2445f844a 0x1b52235c16f052e 0x964285448b852e 0x126e443828484b3) (w 0x5e2265c61b14c1 0xda20bcc4710a66 0x6746f7447180d2 0x6da269c19f178a))) (q (q (w 0x14ba1c6c1b9071a 0x13be0ad84ed9682 0x259228ec57f0e41 0xc6c3d2451f82fa) (w 0x298430d845b88b6 0x56c28f87ad0f22 0xe142378771174a 0x1d5c275829b038e)) (q (w 0x20c4a587af0a3a 0x15944bd845a8a97 0x147c3d6879101da 0x71c3b88ba502b6) (w 0xe1467a846f0536 0x1dc404c8e6f0536 0x13ac041894b0f5e 0x434250445b8a96))))) (q (q (q (q (w 0x56c0b7845908de 0x19fc497850c821b 0x128411784870a42 0xe3437282bf1776) (w 0x1c843b8810d174a 0x16c43ab80830f52 0x264530861b102a 0x350c4a587af0c02)) (q (w 0x1ebc3d687ab07e2 0x126c36a410d9296 0x116c3d9810d180a 0x20c3d887710a3e) (w 0x1eca086c94b0f5e 0x28c60e44018802 0x252c20087ae8147 0x116e2bf87568803))) (q (q (w 0x252c3d78721038e 0x1d5c454880c8937 0x22a440589ec8943 0x143629884eb0eae) (w 0x128228fc8151049 0x89428f44a189d6 0x10bc250848b1196 0x315c24d8d4f094a)) (q (w 0x1ebc04184010a62 0x100608687b51296 0x14c4252842f0a3d 0x1b3224dc1c70f6a) (w 0x333c33f44a1838e 0x126c496851f846e 0x71c250817d02de 0x252c3d780830e42)))) (q (q (q (w 0x434390845b09d6 0x81c202445b8802 0x8b414584b10c2a 0x2a744018819123e) (w 0x1eb41f88a6110f2 0x8b63d586d30f4e 0xe32202cd430f5d 0x126e4a587af17fa)) (q (w 0x101424d817d0459 0x1ec439080990eae 0x4343da894b0106 0x8b622d87b30802) (w 0x2ff4330848b0595 0x12840e387a902de 0x116c3d9822d080b 0x10044a587af0106))) (q (q (w 0x1ebc2028082845b 0x249422c44059296 0x1eb41f88a610c36 0x20c24d815b02fa) (w 0x2643d5894b0f5e 0x1ed426487b3080a 0x434200822d1a86 0x4363d8894b0f5e)) (q (w 0x4341ff838907f9 0x4364a587af0106 0x1ecc454842f1019 0x8dc40b422d893e) (w 0x28e0518d388713 0xa64200c0f51355 0xb2c62b8948880b 0x1b5422281570f66)))))) (q (q (q (q (q (w 0x13bc38144598f6a 0x9e4524445b821a 0x20c22d87571006 0x11bc24e845888b7) (w 0x252c16987ae88b3 0x67c0cb8a488937 0x126c25284a308b2 0x2054329894b0f5e)) (q (w 0x138c31e44598106 0x20c22c81a902b6 0x1c0c297882d0b1a 0x1eaa22cc45b021a) (w 0x2e14390445b970a 0x2b4c61e86d48937 0x26429887b30286 0x340208bce8943))) (q (q (w 0xe14524847b030a 0x1ed43008d7d0536 0x43422c80990942 0x4364a587af0106) (w 0x20c36a829b1495 0x247222cc94b0f5e 0x20c5698d9901ee 0x12c64a587af0c02)) (q (w 0x261c2608b3306f1 0x1166258845889df 0x275a1cac31b0729 0x264086872109b6) (w 0x1eca258c4590eae 0x1ebc04c8d21160e 0x11643ab87211296 0x8b2258c6d50962)))) (q (q (q (w 0x12243838bd1098e 0x252c3d784b1053e 0x1d5c04c8083021a 0x11146a4422d88b2) (w 0x1ebc11687b50942 0x11663ab80831296 0x79c1fb85bb0b1d 0x82c107841d00a6)) (q (w 0x1bc44f640538246 0x1a943ab87b50942 0x114428441e78772 0x79c11288a9045e) (w 0x8b4390875708b2 0x9e4041894b0f5e 0x111428f87b283cf 0x1c844a587af0396))) (q (q (w 0x13dc26a80528417 0x14e324854f131e 0x97c390820b10f2 0x1ed4250810d0952) (w 0x11143d9842f045a 0x1ebc21e87ab0106 0x10f422d420b9296 0x128439081e70916)) (q (w 0x252c3d7822d0f6a 0x9b45b841e78106 0x122c21e86e502fa 0x252c3d7810d1166) (w 0x79e04181e700da 0x8b43da84a11005 0x20c13c894b0f5e 0x33ea0f3c1e70eae))))) (q (q (q (q (w 0x206428c841d08aa 0x114640a8a610ca6 0x122c1dc850d0d49 0x1eac474843d0f66) (w 0x1ed44a587af0106 0x79c263842f045a 0xaec02985b28773 0x97c39087571152)) (q (w 0x1ed4250810d0952 0x20c4a587af045a 0xbc4227820b0f66 0x9e4217822d09d2) (w 0x14e1dc841303ce 0x137436a819902b1 0x1ebc3b88053088a 0x11440f3810d1296))) (q (q (w 0x1ed425087210246 0x20c4a587af045a 0x79c2638279085e 0x11145d540538772) (w 0x5f413686d50c22 0x1b46a186e502de 0x1ebc116810d00a6 0xee420980831296)) (q (w 0x436271883280a7 0xb3c16580f704b5 0x1d5a105c05303cf 0x82c15dc7b30a3a) (w 0x55c16582ba8417 0x126a105c0530416 0x1ebc11687b50942 0x82c4a588e90106)))) (q (q (q (w 0x1b414286d48773 0x1dc410584450772 0x14c041894b0f5e 0x350c5c2870280a7) (w 0x1ed4250872111d2 0x1ebc0298083045a 0x349c15d420b9296 0x14c0aa894b0f5e)) (q (w 0x117c3d940538416 0x14c390857f153a 0x20c4a587af0942 0x1d5a041c22d0f6a) (w 0x252c3d7808305a6 0x252c25287ae8107 0x382a029c08300a6 0x31cc074408391f6))) (q (q (w 0x8b61ae8c548417 0x1cbc391871f0e56 0xaee5868722850b 0xb3c16681531aed) (w 0xee617f866485a7 0xe4a227c4c91461 0x5a462c445193f6 0x5a62b8853f07ea)) (q (w 0xf0c3df8b59077d 0x115c0b1833888ab 0x17043f4862318b2 0x1fc419b83f913f6) (w 0xfbc0738357077e 0xe5c58087bf16b2 0x1f8446a897b1122 0xbfc1a385650ace))))))) (q (q (q (q (q (q (w 0x2cac07682fd0602 0x1f3c37387810d62 0xe8c03f8e2d0f3a 0x54c6b243378fe6) (w 0xa9c13182cd059e 0x235422a44598132 0x3b41f683470aca 0x1fc1d183371656)) (q (w 0x2f9422c87f30f3a 0x13c420d87e0866f 0x15c41cc84bf07ee 0xd7445c80890fe2) (w 0xcc47238bd306ae 0x115460083bd068e 0x159c46a8891131e 0x1efc5ac80eb0aca))) (q (q (w 0x1f3c37387810786 0x2f9422c87f30f06 0xfe44f7872c87ef 0x34cc5608a6f096e) (w 0x1d246c3833d04ce 0x6ac13c829b02b6 0x220c38782cd1aaa 0x333c700825110da)) (q (w 0x3ac6b285650ad2 0x27f41d6887d16b2 0x1a2c1fb83ed074e 0x1e045f28459066e) (w 0x2643e887830f9e 0x148c1f643378f3a 0x2640658c29075e 0xa944d18d648197)))) (q (q (q (w 0xadc293852907ce 0x2643df8b59039e 0x245c16743f78d62 0xe744d18d650252) (w 0xefc18983471d02 0xecc58e856511aa 0xf345ac80990d16 0x3ea22dc6b10f7e)) (q (w 0x9541d783511346 0x1fd404c87d108b6 0xfde3ce833707ee 0x1fa42e783f903ad) (w 0xefc1fa851108ae 0x27ec45c80bd0ae2 0x22443f0839706ae 0xd1c3f888d512f6))) (q (q (w 0x15942b3830105fe 0x1e040768b2b1622 0x1efc3ce87cf0dce 0xcbc1d5839d00fe) (w 0x75e3e88783132e 0x3ee04c82a301f5 0x23341388d330e91 0x27a4107870f03aa)) (q (w 0x89426681bf1aee 0x2bc416682cf0e5a 0x159c4d1854f01f6 0x1e0403f80ed03ae) (w 0x1fd43ce80990f9e 0xcdc1fb84590fa2 0xd444d182d481f7 0x3ec3458255075e))))) (q (q (q (q (w 0xcdc1fb84590fea 0x26207dc79d0132 0x3ec3d741d79376 0xcde1fc8b3081f7) (w 0x1fa422b816308f1 0xac019815b066e 0x15c429f862307ea 0x170418083470fc2)) (q (w 0x2b344bd87f11172 0x39c1ab835f1656 0x2b1c1d185650ad2 0x1ebc075834d00fe) (w 0x1e0400187bf16b2 0xae35887cf0dce 0xaa092c125083d 0x1a2c07a87f31c5a))) (q (q (w 0xae04c80fb01ee 0x58e038836d01a5 0x1efa1a8c3bf0f7d 0x1ac40578351079a) (w 0x149a1a8c09901ea 0x73c3d787bf056e 0xd443fa84550006 0x2bc075856511aa)) (q (w 0x26407d80f50d62 0xd3400140af8056 0xe840b18396839f 0x1fc0e785c1056f) (w 0x1f3c3c0853d0f5e 0x1a2c07a86b10566 0x158401584eb01ee 0x3ac2b388910aca)))) (q (q (q (w 0x34a1a8c09901f6 0x3d435883cf00e2 0x15942b080f70d16 0x342038c09901d6) (w 0x14fc03780d30a26 0xd4c54087af0602 0x1e0417388b90ba6 0x3d435887cf0dce)) (q (w 0x158405780f70d16 0x1c404c80eb0aca 0x2d640e780fb06a2 0x1c604c80fb01ea) (w 0x26407d80f516b1 0x1b9c01489fa815f 0xd6c3df87af0f9e 0x1e741a387af00fe))) (q (q (w 0x1c419880f70d16 0xa604c80fb015e 0x1ebc03f82b716ed 0x3dc34587cf0f02) (w 0x15942b080710662 0x2bc07585671122 0x26407d80f50d62 0x2bc18e87be815f)) (q (w 0x1eba014c02900e2 0xfc448f84b506ba 0x1efc04c87e910f2 0xff40218c2108da) (w 0x75410986670fe2 0x2cfc13888350bea 0x4dc3f0812b0fa2 0x10e09a87830e12)))))) (q (q (q (q (q (w 0x1f44021816f12f1 0xa7c6b240438256 0x3592021c12b0086 0x23e43fa40718256) (w 0xa5c14e87630d62 0x1c22038c04300e2 0x2be03881350f06 0x73e04c824917c9)) (q (w 0x31606180c50be9 0x1d8a15bc16f18ed 0x1ac43e8832111f2 0x4d405780c5056e) (w 0x359402187f500e2 0x321c65940438256 0x2641c1876280e3 0x3160218220815f))) (q (q (w 0x6dc5dd81991ac9 0x89c2358dfe856f 0x1f4402181e9173a 0x26454e42e78f06) (w 0x89417387630643 0x10e0218223018a 0x10c062c07b0ba9 0xf2173cd65048a)) (q (w 0xadc13841d383a6 0x85c10a82e702de 0xade10d82178086 0x3592173c0991431) (w 0xadc09582e71186 0x85c03d82770156 0x2641c142b78086 0x26442b876285cf)))) (q (q (q (w 0xadc10c81b7173a 0x1ec3e8878304f2 0x42215bc043142a 0x9d410c81bd0076) (w 0x10c3c182b704e2 0x2bc48581f88213 0x4240b787d10f06 0x6d40d88226815f)) (q (w 0x42410b8783015e 0x17d40468de6815f 0x6c6021817b003a 0x86c0f48b9d0ba9) (w 0x1e0c03d87d10376 0x2bc0d88043042e 0x1c42ea41b18212 0x2bc0d881350bea))) (q (q (w 0x10c10b817b00f6 0xbdc3df40438212 0x2be04c812680e3 0xe62084c4cb08b9) (w 0x1cd20d8cb0f18e6 0x1cba10bc74d0462 0x1aa400d42199436 0x16340d580fd0d3e)) (q (w 0xa4453887c48037 0x20b44018a9d0036 0x20b46d4401b8a5e 0x1d6404c852f0036) (w 0x1d2200dc0990036 0xb4215bc7bf017e 0xd1e1248af11b42 0x334a1a8c1c51675))))) (q (q (q (q (w 0xe8c04083991116 0x1fc410f87f686a7 0x3821b6c5330a62 0x984633437d86fa) (w 0x6e40a6882e84c3 0x98451043cf82fa 0x23c11a43f788f6 0xe9c1d68ac0846b)) (q (w 0x11661228d9a88ab 0x355a1d8c08b0761 0x332422682f1061e 0x704333430f83d6) (w 0x12cc4a180ae88b7 0x24442e835d0ffe 0x142426385c70db2 0x7ac10a81d5194a))) (q (q (w 0xc42ea445f83d2 0x143c00483fd178a 0x329c2248443087e 0xbc44cb85090a16) (w 0x2c03d81eb05de 0xc610a891108be 0x7ee5238aa703f5 0xa6c5fb8155076d)) (q (w 0x7ec33385d508d7 0x2444005807b10f6 0xff41c74479842a 0xbd4333832b0882) (w 0x18ac0638ca7127e 0x314304834701ea 0x3324488808f03d2 0x7ac22f803108f2)))) (q (q (q (w 0x194435840c7842a 0xc07a834f0fea 0x31c2ea8609068e 0x23c03d81eb08f2) (w 0x177a018c03108be 0x27243ab40c785fe 0x80a1c7c765042b 0x2dec3de420387b6)) (q (w 0x23d41cb445f8f82 0x1404844798772 0x3143ff81e90062 0x6044b08b6c8063) (w 0x88405181408913 0x9342228cc88147 0x198c733801a8917 0xc4051824900da))) (q (q (w 0x6e0f5848b000a 0x39dc55f81c11b49 0x7a400d817b0cc6 0xe0200dc0110062) (w 0x28e6568a5d026e 0x244449c821303a5 0x28c73b8115081a 0x28e01881eb02f6)) (q (w 0x73c3338a9d0eb9 0x884112824d0492 0x32fc1c0417b8062 0x5ec109891103a7) (w 0x2fe20bdc03103d6 0x1e3429743818132 0x228c2c585531b46 0x108c244806d0356))))))))) (q (q (q (q (q (q (q (q (w 0x46c10981411992 0x5d4089800503d6 0x28e00d80a302f6 0xafc33b8a7b0ead) (w 0x205429785b1105a 0x93c12481cf044a 0xc400d80a30442 0x122c0e982208037)) (q (w 0xc40f58667049a 0x5066fc82208147 0x2bfa0bac17d08cd 0x5ee12484eb16c2) (w 0x89a0e7c9cb0cad 0x74e0e1812b048a 0x89e0a68e731845 0x1942748ac51afd))) (q (q (w 0x27442a0837b0822 0x25e21bdc1eb1412 0xebc285448b829e 0xa6c1a3449b849e) (w 0x265c285434795e2 0x320c09586668943 0x2fba258c221043a 0x2bc2259cba30256)) (q (w 0xb42265c0f5054e 0x8043ce44d59bea 0x13c61ae8e308403 0x17ec27bc5310de9) (w 0x14466c4848c8a1b 0x33ca1b6c36d0ff1 0x1e82288c0ed0a22 0x20f42fb45138a62)))) (q (q (q (w 0x29642b2451d9432 0x270c3d08b8b0a62 0x128c237819f0bca 0x1e4c39d87a3079a) (w 0x316c28186a30f22 0xabc6728be88a3f 0x333c03680f51716 0x1b440e9897d10ca)) (q (w 0x1cec3b684970a3e 0x72c368451f8f22 0x147e001851f0392 0x303463a8dbf061d) (w 0x3202187c2490bca 0xc410d812b026a 0x9244888c830962 0x152e01882208963))) (q (q (w 0x22ba2bfc2491822 0xd1c2c0c24907d6 0x147c0018c610afe 0x13de27b8ddc8b07) (w 0x1a443e28cf90f69 0x25f436845938ff6 0x147c001829b1afa 0x1a8c2ec867c8b4f)) (q (w 0xc569850301ee 0x160c3d0879f0f22 0x147c2d387a30f26 0x333c563867c8a07) (w 0xd7428186d10396 0x1e443cf87a10f26 0x181a281c5830006 0x20d22c1c1cb1212))))) (q (q (q (q (w 0x1b440e48297175a 0x140c0f580030b06 0x7c6d945038a3e 0x147e63e88c4803f) (w 0x7ac4db81930916 0x874111864b029e 0x8ac3ac448b83d6 0x1d843af87570eca)) (q (w 0x169e0e28d4e8b07 0x16ae6188bbf0921 0x9342a5c54b0435 0x22c48045af825e) (w 0x16f61a780428b67 0x25e22e3c40f1989 0x15b4326451f8a3e 0x174e128805a8adb))) (q (q (w 0x262035c60100d5 0x133404c41438286 0x17662058de8899b 0x5d22edc3cd10d5) (w 0xa6c27b417589a6 0x13de331899289a7 0x7e229dc53b1201 0x51404c41198232)) (q (w 0x18600a8060828b 0x11520fcc23706a5 0x16ac2474353875e 0x123e2998dcc88ab) (w 0x10a2073c07f01cd 0x2f922d5c4410262 0x25bc0ba44cd899a 0x134e269809882eb)))) (q (q (q (w 0x14e22e6c1150b99 0x14c4227440f881e 0x14e62998870889f 0xcca2efc1c700d9) (w 0x39ec03643338386 0x17ae17f83b08bc7 0x31f2277c29b09dd 0xd045e845f9853e)) (q (w 0x10fc2fc82fb0a56 0x1c2a1a0c4db0882 0xa1c23a45f98116 0x1a446f987b4850f) (w 0xaa23ac0f70a62 0x18562818609869e 0x12ce0e38bc30965 0xc6607a83190d49))) (q (q (w 0x18763d28a950d01 0x20e418cca710631 0x29e2314c0f70c3a 0x1fb43d987c300fe) (w 0x11d43fd868f0d6a 0x3dc2818a0f08fe 0x2f940e384a301ea 0x74c286462f8c52)) (q (w 0x18bc31484750f16 0x18d66a7850c83a7 0x2f940e3862f03a6 0x18d45f241d38c52) (w 0x72c57f462f8c52 0x18a45f28663058e 0x263c0928bd2858f 0xbfc2b3835b1502)))))) (q (q (q (q (q (w 0x1f0c03f8a7b0166 0x1a3c35a87e50f66 0x10bc23a86ef0fae 0x3dc16384a50c5e) (w 0x74c0368be501ea 0x1fb2092c5030c52 0x1fec35a87c31532 0x155c41a874e858f)) (q (w 0x1f142c987ef06da 0x23544bd82c70a62 0x144405589b8858f 0x67c163856501d6) (w 0x128c237819708fe 0x74c03681250392 0x2f9407a80f70a06 0x39c3da41258c52))) (q (q (w 0x74e3fd86910d6e 0xb1e3e185310f89 0x164e1e583c70b81 0x117422b818f0671) (w 0x17042fe862307ea 0x34a0c7c34d02c6 0x17cc29f83d1009e 0x1dcc36b85771172)) (q (w 0xc7c18b81630f6e 0x1edc3b98537031e 0x1cfc14d864a809f 0x25ec02780ab14a2) (w 0xbfc18085650ac2 0x1fc5638b2b01da 0x1a9c3de87c10746 0x3dc28187a50d02)))) (q (q (q (w 0x13e092850f01ea 0x158418d8889031d 0x2cc6a9856512f6 0x58e14d883481a7) (w 0x59403685df1891 0xcc0ad81630e8e 0x1f7c5e9834d13f6 0x34c37187cb0fd6)) (q (w 0x186459582ff0602 0x14dc28785030746 0x2cc2b388910ad2 0x1b42ef888081a7) (w 0x22e434381690066 0xbfc180835f13f6 0x2a041e083cb078e 0x1a24341831b1402))) (q (q (w 0x23542b480d30cda 0x2cc6a9856512f6 0xc9c03640d38a06 0x18444e8873d0966) (w 0x402b83050826 0xd5445c83650ae6 0x2a041e083cb078e 0x1ec43d6831b1402)) (q (w 0x2cc6a980d30f4e 0x235443683e9111e 0x49402783190aca 0x3862000c50301ee) (w 0x15dc05e85f307aa 0xd5c567834d13f6 0x19ac3578ac70636 0x1a7c34986a90d4a))))) (q (q (q (q (w 0xc642b488610002 0x143c07a80f70a06 0x14dc015804f024a 0xb141f4852c8003) (w 0x140c3048c6708f6 0x1a12000c001024a 0x1b546cd86ab01ce 0xa6c4848c22809f)) (q (w 0x13c122897d0396 0x49407a80f71afa 0x14dc01580010952 0xae12285fa8003) (w 0x15e05985931c31 0x267c1f484470a59 0x185424b853d00ae 0x1e243eb86b50f86))) (q (q (w 0x3d428182b30002 0x140a000c1250a1e 0x7246c24057869e 0x1a02069cc6704c2) (w 0x3dc076831900fe 0x6000862881cf 0x88a027c04f1405 0x31fc00486670122)) (q (w 0x1d3a048c6630026 0x2bda092c74d0a62 0x5a615781638002 0x1bd43a1811f009d) (w 0xb3401584590d56 0x40b1886502d2 0x31f41bd804e82d3 0x2194166802b009f)))) (q (q (q (w 0x3772015c1630002 0x21940b4802b009e 0x1bd2015c1630002 0x270c12382af066a) (w 0x40b188650056 0x2194286402b8a06 0xae01581630002 0x1d0c2d08cf719b1)) (q (w 0x367a027cc7d0346 0x366c02781698536 0x58c52788650056 0x33dc527402b8002) (w 0x58c00088651b36 0x30fc620800e809f 0x44328163031f 0xc140278cd8860b))) (q (q (w 0x58c00088650e86 0xa6447e8090809f 0x21940b1802b009e 0xb5437a402b8002) (w 0x13e015850302d2 0xe145f2818d04e9 0xb4c1678835033a 0x40158117052e)) (q (w 0xa6c5f281408123 0x91460d82cd09aa 0xac0008091009e 0x1fc716890e809f) (w 0xd3c15b409197ae 0x7545d08e2d0bee 0x9e456884d50c0e 0x26f404889c3048e))))))) (q (q (q (q (q (q (w 0x68c027802b0002 0x229c16a40918a06 0x460d802b0a06 0x26c45578bde8283) (w 0x140c048806d0282 0x370a048c02b1c5a 0x182441b414194a2 0xac0a080eb0aa6)) (q (w 0xac5ef8503009e 0x36d448641638a06 0xad2123cbe5048b 0x14ac61281531b0a) (w 0x98c16782cd117a 0x412382a707be 0x58c048804f0056 0x1d2429b874c8003))) (q (q (w 0x412482268057 0x6ac095806c809f 0x11043198df68123 0x2095c0010492) (w 0x4ac027416382f6 0x308c26d862a809f 0xa20bdc0010492 0x2d64075422780ae)) (q (w 0x1adc29986b0848f 0xb2c6e08bd0856b 0x44c1528c211846 0xb56000857f0492) (w 0x58a07dc34f01f5 0x924182c2d10332 0x1f8218cc00115e2 0x16ac02b87af0772)))) (q (q (q (w 0x30440aa8507096e 0x534110807b1b7e 0x268c1ce824905a2 0x140c11380010632) (w 0x2e34144851c8633 0x15c35887490fea 0x3d411380010492 0x5dc59840578632)) (q (w 0x154c1a782468513 0x46c07a81ab0b16 0x15c2a5813700da 0x140c18c80010492) (w 0x46078162848f 0x4258830e863f 0x2ba2123c24700ae 0xb1418f815107d6))) (q (q (w 0xc6402b854b048e 0x5ea02bc0010492 0xb445fb82a50b02 0x402b82490bca) (w 0x58c6108c4282f7 0x41248149009e 0x18f46978a2a8293 0x5340b18d771842)) (q (w 0x2d840bd81490a96 0x15c265824909d6 0x4dc0d941498002 0x152c1a3829b029a) (w 0x52402b80010492 0x1b411388a082f7 0xb540e841b38236 0x15c0bd804f0366))))) (q (q (q (q (w 0x6cc61081628367 0x4124817b009e 0x4ac0b1404f80ae 0x13c2f28bf7054a) (w 0x412480570292 0x232c60b8162809f 0x4124804f038e 0x41248c4b0666)) (q (w 0x2bc461e830480af 0x4ae02780010492 0x4ac00081431bf1 0x3941104149809e) (w 0x9240e3806d0292 0x13c09580010286 0x13c02b8b2681cb 0x407285e50326))) (q (q (w 0x20dc2a9851080af 0x4ac07a81430ffe 0x28a095c001009e 0x9242758b6118c2) (w 0x4ac000804f0c02 0x394252804e8147 0x4ac22281628257 0x295a095c001009e)) (q (w 0x27d4095811300ae 0x92402780e50146 0x258c1e740018002 0x10f4597404f97b6) (w 0x2eaa02bcbed031e 0x5d45e383371a3e 0x15c0c78ded02e6 0x12545f9405787f2)))) (q (q (q (w 0x258c65c81b88147 0x128c6bc849e81cb 0x52619e847d0257 0x58e5db814d1a9d) (w 0x5d6598896104e9 0x38aa0bdc2311485 0xd407141b39b6a 0x9d201ac0cd0192)) (q (w 0x275429640c989c6 0x2fc39d41d1853e 0x5cc19b42478f26 0xd0c19f84648493) (w 0xc166748dfa85ab 0x2cc2066c9610199 0x1f40d640e581ca 0x5c40de430f8246))) (q (q (w 0x34025417192a2 0xb4a18fc0070633 0xb4e08b89b9052e 0x1f12193c0b30d31) (w 0x1f450c4333983e 0x243a19ac68b0e5a 0x2fe4297433980fa 0xd1e41c8304867f)) (q (w 0x1fca10bc2170e2d 0xd7e39687630462 0xd963a4887f0f7d 0x322a0a4c1491c4d) (w 0x1d621bdc113116a 0x21fc39a438595ce 0x1c5a1dcc0990eb2 0xf1e391872b19ee)))))) (q (q (q (q (q (w 0x261c14d84b70dc1 0x184461585d68797 0x1d3a1e8c1c30226 0x111e47b869b0522) (w 0x116a01ac03501b9 0x171c23640dd838a 0x36743ce445988ca 0x1176045872888b7)) (q (w 0x21c24ac00100a5 0x12c61aa8396810f 0x1cb439489ff0e61 0x39d40c288348967) (w 0xa8464d8e5e8997 0x130e27e84c289ab 0x34ea271c15b0729 0xacc1904503849e))) (q (q (w 0x14f64e983b28a23 0x45412889fd00b5 0x15ce1ed83d707be 0x2cda2bbc099068d) (w 0x13fc0eb457f87d2 0xd7400185290d96 0x1e1c3bf857f0ee2 0x29d421f82fb0eea)) (q (w 0xf6c1eb83c3022e 0x6640ce8bd1166e 0x113465d806a8aff 0x1e1c3bf87710efa) (w 0x1ae21782e90eea 0x10bc0018cbb08e5 0x15fc035887b0886 0x45c59b81130786)))) (q (q (q (w 0x11360cc819d17a2 0x2ac05a82750e8d 0x20b45df8d8088e7 0xef404c82270bde) (w 0x113435784731672 0x110c1ef819106ba 0x2f442bf806b10f6 0x44c1e18199033a)) (q (w 0x178a226c117166e 0x89c0df872318e6 0x30bc3ac42278132 0x1a9c6f886811852) (w 0x292427f854a88e7 0x46c239873f0a52 0x29844168819083a 0x10bc0c882270a5e))) (q (q (w 0xf7c0cc819d17a2 0x2f44035887b0886 0x44c1e18199033a 0x15fc3dd83f1022e) (w 0x89e59b844d0f7a 0x6640ce8bd118f5 0x1ac43d8443044e 0x6640ce8bd10afe)) (q (w 0x45c59b81130786 0x75408d860280d7 0x131c27f82710a96 0x1eb4029852907e2) (w 0x1ec421780870f56 0x2f440c8857f00d6 0xaaa035c199033a 0x1cec351871f06ba))))) (q (q (q (q (w 0xff423342278f26 0x11a4170887b087e 0x2f440c8811700d6 0x1ae59b8199033a) (w 0xefc2f7882d1bb5 0xaae3e086b3016a 0x6fc04c8c2f0ec9 0xc4c2348d00883b)) (q (w 0x64420e87110556 0xf7c35987c10786 0x6640ce8bd1166e 0x26454e87648557) (w 0x2efa20ec50b044a 0xaac3a5841d0002 0x6640ce8bd10322 0x25145af42ab80d6))) (q (q (w 0x1a9c34c808103be 0x2d7c385441d8cd6 0xd7434b85e9123e 0x131c20e82271362) (w 0x89412a825f0a0a 0x1ac59b83df0786 0x1c8a113c6010002 0x89c285441d9736)) (q (w 0x1a72113c2ab00d6 0x26459b83df153a 0x110e035850b044a 0x11c1e180b51671) (w 0x26428582250886 0x2cdc155806b044e 0x1d6404c85b6808f 0x1cfc34082750156)))) (q (q (q (w 0x424d81990322 0x2d6035850b044a 0xafc2be892b0e69 0x17bc2f485b9123e) (w 0x2d41ae80b3077a 0x14a426383c30322 0x2640cc819d166e 0x1ac28582250002)) (q (w 0x9c41ae8310816b 0x2d434d86a704ea 0x131c1ef83c30322 0x6640ce8b370a52) (w 0x89e5df869a816b 0x89c1ae83c31095 0x2cdc1ef819d17a2 0x89e05a81990322))) (q (q (w 0x2d41138bbf0e7d 0x2f440c882ab008e 0x1d5a023c199033a 0x89402980010642) (w 0x11e03580470a16 0x28ca035c6c91801 0x366a113c2ff07e2 0x562155c4f9139a)) (q (w 0x1dd42e68d9b166e 0x21f2155c2ab09c2 0xaac5f0431181ee 0x31c405a81588557) (w 0x122c5b28b690f82 0x1ec63980ab1ade 0xc1467480ed01d6 0xf9c1f483d707be)))))))) (q (q (q (q (q (w 0x2d63ba87b90f4a 0x1d6415f822500b5 0x2d42b185b10132 0xfa41eb834f0f7e) (w 0x2d61ef879307ce 0x106a0accc631b29 0xfbc217875f1c2a 0x389c428898f097e)) (q (w 0x29c473685670abe 0xf7c1ed83c30eaa 0x1a743aa898d10f6 0xafe1ef87530eba) (w 0xafc378822506ed 0xfa41f3805b0132 0x16e05a83df07ae 0x2d605980bf0d35))) (q (q (w 0x3362030c45900c1 0x63c3688d9b1c32 0xc863048002857f 0x243406582bf11de) (w 0xfa402d85730786 0xafe5288dc48197 0x2ac15f82d302d1 0xfa41ef85730196)) (q (w 0x235403040cb80b6 0x15ac052856504a2 0x1c7404980790166 0xb843ba86a10eda) (w 0x32c172800b002a 0xf9c1f483df0786 0x16e02d800100a6 0xa9416780471355)))) (q (q (q (w 0x23841de40618002 0x16c0008cf50786 0x2354180890680f3 0x15ac1d185651436) (w 0x1f4c375872f0d1a 0xf0c03c835d0f3e 0x1e602d800100a6 0x185a052ce310e99)) (q (w 0x130427783550896 0x754065c00100a6 0x1cfc20e8b8f0f82 0x1f0c29189a9046e) (w 0x366c34089a31356 0x33d402986a70e46 0x8dc43442d38002 0x21b42a789710e2e))) (q (q (w 0x32c2b2856703aa 0x32e00080530c2e 0x33d40658bff0d15 0x1ad2065c0b50002) (w 0x15942b080cb01aa 0x26a426780b50c2e 0x26ac13c85230a4a 0xf0c2ec8d851346)) (q (w 0x184169800119ea 0xf6c1f483e700b6 0x292065c3df07ae 0x2d403c87f706ba) (w 0xf0c4d189ab1352 0xb4c0008cf500a6 0xfa41f3805b00c2 0x32c1ef83d707b6))))) (q (q (q (q (w 0x280c278874280f3 0xb4c065807902d2 0x40298cf500c2 0xf6c1eb83df0786) (w 0x18602d83e707d2 0x16c03080990c39 0x296538848c80f3 0x18404c88370aa6)) (q (w 0x16e03c83df00b6 0x1a32030c4db1399 0x172a03cc72f0672 0x281404340b58132) (w 0x3561a983ec8197 0x20e04c86c90105 0xe520b4c55302d9 0x1db439c877f02ce))) (q (q (w 0x223c069416d8eea 0x2fc416540d380b6 0x67461942d38386 0x16c29680010622) (w 0xac2ab8e4686ef 0x286403683bd9c92 0x18241a342d385a6 0x55c25283d78006)) (q (w 0x136c1bb8d850596 0xf6e02d8577111e 0x12cc1a381231c99 0x18b42c482d304fa) (w 0x15942b48cf512f6 0xc16680e701ee 0x72c0a6815300da 0xddc6c283db0386)))) (q (q (w 0x21c447852d08de 0x136c02d8e25057e 0xcd213ec5770002 0x20da169c34f0c12) (w 0x416943359c9a 0x133c1eb42d3857e 0x9f415285211b0a 0x16c2bb888f09b6)) (q (w 0x36f432083bc84fb 0x22c50c856512f6 0xf4403683c7060a 0x24d415f808707f2) (w 0x3058002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,1966158),(4,125355869667463),(7,125355869667467),(9,125355869667475),(11,1053922586415644778),(13,9298280512273448853643),(15,1094477526070321287),(20,16107184240),(21,1117024661466521658),(22,136905372786861),(24,1121499123834839191),(25,1914070526381473803),(26,66497856892333821558685842),(30,96768768655499),(33,1080966727188471920),(35,1139547609419358381),(39,1058470169796796585),(41,1491030),(43,9150679564477508477096),(44,127242468005662085500534803),(45,2072797),(48,1139547611231617193),(53,4722848418613416288282),(54,1425454),(56,594249909095414194049538252879),(60,1089971175583383666),(65,8929278079547182940186),(67,1523798),(72,1360187704122597414),(76,1572993),(78,8117544776917985763467),(81,9298240006267967471788),(82,157240633000027),(84,1094503917570801798),(87,3408064),(90,12886392984),(91,14351864159359312551942),(93,1360188254817796143),(96,1121498024323154006),(98,1573015),(99,103367400792108542871592982),(100,157242780770474),(101,102263171530777),(102,1058470169729523858),(105,1139544312562671809),(106,626470808561485760481855799449),(107,8966176092744169513135),(110,1085492866535792815),(114,9298240006267967234218),(115,157243116101719),(119,213862125977699),(120,1572890),(125,131952133808207),(130,109407313256473),(131,873792345753075846),(132,576519582752784426),(133,124804368777350),(134,157242780770347),(135,31133086873890276111671321),(136,4929100957977402469016370397888576),(140,1026916933852004494),(143,8965694149300729634845),(146,1135043458022514746),(147,3408000),(148,129206173704365),(149,132506990706859),(153,14832722058),(158,819750800968704134),(159,72846193301954303540723881),(160,102265050603547),(161,136905372213377),(162,9187320821904978485377),(163,130870942790162728790384674),(164,1139543212648333538),(172,846779546229506199),(176,68725584175163),(177,8966203116541225787561),(180,15827698274045411278874),(181,2170465443104858296936334769799197),(182,8633954530686579605551),(184,8633913992245639692430),(186,1058470169864003754),(188,563013732679901244),(189,4722911454162376343574),(193,837765199746654346),(194,1053937981860438154),(195,1053944578930204810),(196,1053944579064422538),(198,1269888),(199,15771992232),(210,4722816879120628441122),(214,25841342136342),(216,12618392664777339625542),(217,12766281934768450797660),(230,20268302374),(231,134156727894237),(232,1139531664554606765),(233,76171476923427311020040283),(235,101166680899713),(238,1040432681274704047),(242,11289668611578937106450),(243,9150454358654328373416),(248,102266796662930),(249,133053390700723),(250,133053122240658),(251,133053390676114),(252,36574249186331140179812377),(253,1139531664554647725),(254,47834259308566),(255,76473745668181519653945528),(256,138554572283982),(257,139101979762861),(261,157242377322522),(266,12618437700773613142038),(267,9150449853955188408377),(268,73146727214986637217415194),(271,136905371951218),(275,886401642377635721902182555727),(277,111829881547431942942285874),(278,104576326629737570555781146),(282,824242854582894678),(284,1058471268503085224),(286,136904768422049),(290,138550948397180),(291,12482887707),(292,8966176092740612628618),(300,75264192533143952200892568),(304,139104396075177),(305,139101174341789),(317,12765664862997775466522),(318,1139545412208115868),(319,3506368),(321,3514390),(322,104581012674739473236803610),(323,114852675792886373519155245),(324,1058470169796780170),(325,123617277192009961460531234),(326,1026926829657964686),(341,1139547609688113242),(346,1135039057962737692),(347,131953878499355),(349,103369872709855966212309014),(350,576524531696025650),(351,12483526683),(355,138555109154906),(356,106115087212567),(361,74962256122559382550675535),(362,129207784546445),(365,188022327369750),(366,32040297801453765893636102),(371,12886450241),(373,3357699279667662872605),(374,138555110088899),(377,9298280542513911234761),(379,38690238431659348105814095),(385,4722888963654446407730),(386,40546383068960257163084734856751317071),(387,13423403142),(388,1116998272919207993),(389,1094503917571219657),(391,463901001343385625),(392,1139531664957218969),(396,9866174598),(399,1204367),(400,16644964481),(401,9335110968168697782447),(402,12175328519691929477130),(403,819740900195745819),(404,15705284811),(405,13691871370),(406,15705137290),(409,1135035757279961163),(410,1927676996064428134),(411,1094503917570834570),(412,8590385177),(413,8412688185095250772125),(414,129207784546474),(415,824241203771351087),(416,42041886288398561291628534474988863675),(424,1085494515534741673),(425,76473487373228242044993689),(429,391858252255805462),(431,9150666030035837517881),(433,1139547611231649980),(434,131953878630512),(435,1135039059036799105),(436,14228807826),(437,38689869442725882091987023),(438,138554706501746),(439,1121523314298642585),(443,1139547058120130733),(444,14832787602),(445,58337607614446921399345276),(446,66498779342142890883367052),(447,21475369016),(448,15975745159576307638319),(449,12684623937),(450,105561505611835),(451,869297543829495962),(452,4722911482202137485337),(454,8486322025807343861928),(455,12618662923086179336214),(458,4722852930459380867114),(468,127558852821192),(472,47834259308599),(473,1288079527045734425),(474,869297543762387097),(475,1121523863517626552),(476,12886425664),(485,5132051339313501572235559850852524),(487,1058448728514699406),(488,8634098649726839021737),(489,30226576990133590396780572),(496,8412706201692783509657),(497,139101979648157),(505,194620672491619),(506,194621209362531),(507,1139543212648333484),(509,1058449279075893421),(510,16242229475),(511,16242262243),(512,9150454358654328217752),(514,9150454358104572403864),(515,2028404386284037923462673126735878),(519,1139547611097571406),(523,136905372786797),(528,13208332681419566997542),(530,128106460790951),(537,1135039612953878729),(538,931039717589282765553613455448),(539,7583834172),(547,1135009371148263485),(551,563016481593196636),(552,56826525286097205461726659307928371206),(554,73148867591322213893497014),(556,129207784521896),(557,1080990361923018823),(558,1035927976699158551),(559,111834567592390965475360818),(565,9335174003719671316649),(568,14228807835),(570,9298194947177586892921),(572,846824135369365576139118600214),(580,9298240006267967332491),(581,1094477526070411414),(583,563013732679901276),(584,1080994218401956012),(585,76171514199766513923948765),(586,1581142),(589,136904768413849),(592,9187523509178924023992),(600,1540347076943732758),(605,100060793077810),(609,75264598438093461523153074),(613,73450877464594764998754476),(614,1135039059909247105),(615,16175169705),(616,757657087291571744494617780242),(617,9150436343705391923329),(618,76473524082046262538854557),(619,1040432130579177622),(620,100616656593031),(625,6309362993341779370063),(626,136355885498580),(627,138554908754132),(628,138555110105300),(630,8590319658),(635,1117025214578606280),(636,139104597278893),(641,136905573720217),(646,1135043457083310209),(648,532536),(649,136348099911758),(650,6973711533059362496566),(651,1116998272918601785),(653,601692661014597148005957599258),(654,6789226048229694988314),(655,1094472577530028200),(663,3539072),(666,12416188481),(668,309520072839559989372977274906),(669,62126769504278),(670,1562799104315334681),(671,14351864145614343323654),(672,133605830836370),(673,14315123789751604543522),(674,2312442300355490579888528234397714),(675,14942159955973048975366),(676,15089733908562725388294),(677,1121499123901980838),(678,55011732854895854009794598),(679,3449143),(680,1616823056242884630),(681,3514655),(682,3547451),(683,109411771653779054783848495),(684,2028399433919380983149711151349784),(685,586850076478099532079491612810),(686,463919145969901590),(688,3416349),(693,157236001693722),(694,3088406),(695,14794739135668052885538),(696,3187043),(698,127008761258150),(699,12886425756),(700,846779546028261515),(701,8929061902373466005673),(705,111834567592453643610619954),(708,3154427926),(710,3547439),(715,2548015),(718,3547447),(721,8966135536154911678619),(722,157233853972505),(723,132506654728361),(726,14020088512500852293692),(727,1121499123834757255),(729,576508585421766711),(730,1026921331898515606),(732,3547457),(733,3285347),(734,1080966727188471887),(735,3285353),(736,1824012830304206914),(737,1035908187906162790),(738,1837523629186318402),(741,12215058560),(743,1094503917638443208),(744,7084400972809869197339),(745,65289816547964875837767833),(746,1572886),(749,37782879876059936313393181),(750,116010826260627),(752,3514711),(755,8590647351),(757,463918595878543415),(758,3514715),(762,1080944184179867760),(764,1080963971966165015),(765,136350985945208),(768,139104932995265),(770,136905372541104),(772,136355549028431),(775,1441220604597854264),(776,15705358563),(777,297139463225707137219013656616),(779,157242646298646),(781,3481963),(784,819750801304248454),(786,9298023807094353002650),(787,9334921798841869369497),(789,136905573728417),(792,96768768688167),(793,1139547611231748280),(801,8560329705972183711912),(804,3449209),(805,1094478076094898330),(810,1558314196654506013),(811,134156727894228),(813,1121523315976634537),(816,75264044855604722401665196),(818,576509136654090262),(819,125356339462312),(820,10552672619532743835735),(823,56523075042764573104979992),(824,13624508557),(834,94569275523096),(842,1094477526137757862),(853,94569275555868),(863,819735405792378934),(865,837749804301860922),(867,864771402066083904),(869,4722848418613416312911),(870,8892366571509669814442),(872,11544100942),(874,11544100950),(876,80273610948698),(878,30790016974873),(880,8633923006042299809964),(882,8597218666330316988586),(884,6936818042712114741386),(886,8929061901822569136274),(890,138550009200764),(892,1441220608355999797),(895,614091710584585833374241325254),(901,131953609793590),(905,19261644847),(906,12214738998),(929,102266125484090),(951,22951780374),(957,1504258906229694538),(996,126455381295206),(1022,4722758331775381331994),(1024,2941231),(1025,8590467132),(1026,157236270161942),(1027,130304678666394),(1031,1094503917638443206),(1032,4169450606597081784362),(1034,3383424),(1035,576527280542253112),(1036,3481959),(1037,4722884455657577693222),(1038,8486326530506415587462),(1039,100617260703894),(1040,47832447180842),(1043,391843957598208026),(1044,1094503917571121322),(1046,3547423),(1047,1058448728514674830),(1048,1360143716006092842),(1050,1094478076094898346),(1051,3506304),(1053,108202661326189092844003375),(1055,19193880635),(1056,73450914385105060206190726),(1057,8965991420966902775942),(1058,623992811276126011666770133146),(1062,9187573052623585460403),(1065,1044962122311065775),(1066,2629654),(1070,80273610948694),(1072,3481935),(1073,48384350666774),(1075,3514703),(1076,1396163716999209010),(1078,3416379),(1079,9335142478522279706794),(1081,1134987379708313724),(1082,9298028310144627245212),(1084,3440768),(1087,8590680123),(1089,3481903),(1090,28521652262),(1094,30790016876569),(1095,16980418780),(1096,3449175),(1097,133057014022223),(1098,1044962120432017583),(1099,3039579),(1100,1292563883072307222),(1101,10588949044705714552854),(1103,70371898638374),(1105,29058523174),(1106,23018725414),(1107,869290946961080477),(1109,1040432131183337622),(1110,3416445),(1111,1121515066820493479),(1115,396364600662245398),(1116,1747451636638908482),(1117,69823878671836992849109138),(1121,869297544769192109),(1123,1139516821147631770),(1124,103366643826827),(1125,1085473625686343855),(1126,3154460694),(1128,9335174031210213376168),(1129,1094504467595583658),(1130,3416411),(1132,1094503917571162290),(1142,76171514204247569401266278),(1144,1135039057694302232),(1145,1040432130981970062),(1146,1089997560506671187),(1148,8389140509),(1151,15503745190),(1154,8929093428119875035250),(1158,1048602),(1159,1048598),(1164,16174678121),(1167,3449203),(1169,1288168044107890775),(1171,132503567728809),(1174,623996742093032377854448730280),(1176,270248416054034454),(1177,3800281511003225972778),(1178,1099011914909302966),(1179,8633918497494601515146),(1181,29922832695026112912244742),(1182,2170465435547780508135207559380998),(1183,869297544769151130),(1185,3416435),(1190,1855553423609962525),(1191,13651153631026661179442),(1192,8633913992245169733770),(1193,1049439880529387670),(1194,175930249584699),(1195,1116998270905163831),(1196,76171218835662161023672476),(1197,9150639005139001606187),(1199,12765709912188457246749),(1200,129207784136843),(1203,4280162589091381526557),(1204,139102985822269),(1207,1085496717980688557),(1210,103915594293390),(1211,11585073225236054728730),(1212,125355869692072),(1213,3416427),(1215,770185909051547674),(1217,1135043461780512846),(1220,1026923530921771164),(1222,131954280882240),(1223,3449191),(1227,1121521666105114818),(1228,113643749955257344492838937),(1230,47832447180838),(1233,1121515067424448672),(1235,19260629034),(1237,9150454358654328242328),(1239,106114683740217),(1241,1094477526070509718),(1242,136905573728361),(1243,1094477526070542490),(1244,869297544030929050),(1247,481918149437284378),(1251,14564253830),(1253,133605831188693),(1254,136905573990569),(1255,157236001456153),(1256,1094498968359362743),(1257,2842911),(1260,563016481593032760),(1262,235851082842137),(1263,247615514018881117781284241414),(1264,1121502421899804825),(1266,1292566082363932698),(1267,3210003717241516040217),(1268,30790016974870),(1270,1441220604597829661),(1274,136905372786864),(1275,9335169527061367455956),(1278,1026940025743884441),(1281,133052451061874),(1283,157234122432534),(1285,851276548451418246),(1286,114852675792886373922201692),(1288,576509136654090295),(1289,1094503917571096746),(1291,517963990832963606),(1292,8590147606),(1294,70374583099418),(1297,1085494518957400233),(1298,70374851567638),(1299,1139539913106604205),(1300,85220741799991),(1303,869297544769020057),(1306,70373106745370),(1307,1139516820946133145),(1309,8670987639222433071242),(1310,576493191252230170),(1311,9335151511563212128460),(1312,70374046384198),(1313,576491542320398358),(1315,1139539913106481325),(1316,1089974476467519658),(1317,132504104698025),(1318,106115490054297),(1321,1878051077896093722),(1325,15090724729621026455562),(1328,3473536),(1329,9298276039463033012434),(1331,136905372827817),(1336,19193880605),(1337,13873000952519625441368),(1338,136905372827879),(1339,101167352135815),(1341,19193847833),(1346,15089733922307694616582),(1347,1040432681274515591),(1348,70373106745400),(1349,14942272563556993163270),(1350,47832514355250),(1351,74962256293719262832951367),(1352,1026942224498704541),(1353,16617114724944771795730637837180223498),(1356,12765709907790410670109),(1359,626470506403817828721353949353),(1362,576524531696156754),(1363,1139543211641364653),(1365,127558852591655),(1366,1121528813937426601),(1367,8590680093),(1369,58639802162356030840946826),(1370,76171292834334579537576138),(1371,136903962919065),(1372,623996742166823858302160109778),(1373,1139539913106366621),(1374,100067102228534),(1378,1121496924475957398),(1382,3800425643785433858070),(1383,1504250109599760391),(1384,8855306451275415355552),(1385,1085473625619144864),(1386,1094503917571096749),(1387,19193847863),(1389,8929066404872709161106),(1390,1139516821147631786),(1392,1058449279075721355),(1393,12765628834200420999227),(1394,104576326629737570555781179),(1395,8389140539),(1396,1121523865061089449),(1397,1121523315305275561),(1402,1288079527045980215),(1403,132504104575136),(1404,1085497268072095913),(1405,1094477525197996179),(1406,1338782651207984607975840436797446),(1412,1121523315305160857),(1413,76473708765688922161774764),(1414,12618090910408166268950),(1416,517963990832963609),(1417,576527279736946744),(1419,9298280542512569057464),(1423,1094503917571219669),(1425,1040455772025577647),(1426,16376553667),(1430,75264524660127665212825794),(1432,129207784259722),(1434,7121294492848293650486),(1436,4722884447410435317786),(1437,1040428282691272873),(1438,7121294495598012334134),(1440,29058523178),(1441,16107700288),(1443,481935193209880602),(1445,132506923163821),(1446,58639839069350577686372486),(1447,8966135548799832473746),(1449,1040432681274695830),(1451,8523413684433464967302),(1453,130305819254922),(1454,2089335797133173826439968242941962),(1455,111829918476942290041921591),(1459,1085473625619234989),(1460,8412539550912639869078),(1461,1042415336882693115867868577814),(1463,127008760782983),(1465,1121528813870399654),(1470,136905372827849),(1471,1139547611231699156),(1473,16107651130),(1475,1540279456911474743),(1476,9187577560622870315190),(1479,3209999211993493815325),(1480,1085496717980573866),(1482,12323506031599903498314),(1483,20268302378),(1484,806214706070511642),(1485,4243142982560129671197),(1487,13208386729564038815782),(1492,105564660367424),(1493,1135043461848514738),(1495,102816283992218),(1496,127008760971398),(1497,1094503917571063974),(1498,1035933472713662528),(1499,1094503917638443174),(1501,101716571013289),(1504,6862977020473640075402),(1507,1139539913509036205),(1509,819738698823688242),(1514,1040455770549117063),(1516,833262699832221838),(1517,1058470169796796554),(1518,1058470170803527855),(1521,138553297805468),(1522,138555110064257),(1523,96768768532615),(1525,96720817753109979617255463),(1526,1085496717980590253),(1529,129758144512204),(1530,134705611301043),(1536,12765628834750780792858),(1539,116562394153159),(1540,6863017556168821358738),(1541,75264155684704996470218931),(1545,9150422813659485626426),(1546,1116992773347287094),(1547,132503836164269),(1553,1089973376754573478),(1554,76472675504789026187223188),(1556,136902151209113),(1558,1085473625283633206),(1562,8744810635517526139046),(1564,9150666051479267508390),(1565,108202698242195238399959087),(1566,1121528811319795872),(1567,129204160364682),(1568,1925349),(1570,16175112368),(1573,101167351849095),(1574,73450951463264431780536494),(1575,134700376170642),(1580,13355924648408021327914),(1583,68915893012529460567990440),(1586,9335137998014611202235),(1589,623996742166819330510323900585),(1590,13651113095330339184727),(1593,12214550551),(1596,16241279089),(1597,16242311282),(1598,15235121320),(1599,125355869667495),(1602,1116978477884440669),(1604,9150404784419448447030),(1607,914334090999971996),(1608,12618090910408166268953),(1609,1135039063264878779),(1610,133605830647955),(1611,8412557564211637756058),(1612,109413756493959),(1616,103367622207080622914215958),(1628,9298240006267967250602),(1630,1040432681274720431),(1632,8966176092741149466777),(1633,563016481593065532),(1637,9298280542513239957673),(1638,106115221553305),(1639,106114684625049),(1640,23019053081),(1641,11437499272096421175318),(1642,1121521114201645228),(1644,128654404550762),(1645,824254950418882710),(1647,27716706333),(1651,10200997911),(1653,8633913996085943459883),(1654,9187564043226314096814),(1657,102264782405655),(1658,12215058455),(1663,9150620988537844391975),(1665,13087752347),(1666,1396163716999208998),(1667,1288061932712206361),(1668,601709891897159250223108923542),(1669,11806492703664571342873),(1670,15571148995),(1672,1121523315305357481),(1676,11142887389289425362991),(1677,127008962429102),(1684,842259452384034902),(1686,127008760971407),(1687,10470252679),(1688,70126220951324129169359015),(1689,247607957310063223079140941863),(1690,1058470169796780186),(1691,120960775856281),(1692,1121530463808970936),(1693,136905573728409),(1695,12483518599),(1696,132506923311277),(1698,837769592356388891),(1699,1121528812863299737),(1704,8523422683385711239318),(1705,5302149146),(1706,3154460698),(1712,2170465435547780508135207559438354),(1713,1139514620849135674),(1714,131952939434096),(1715,111829881506892948957519927),(1717,8707921672960839467182),(1718,71032804635587153011163306),(1721,93698687838172068329078806),(1722,1085495066498539680),(1723,125356205236392),(1725,108203104088588605979025455),(1726,1139543762806513837),(1729,8523413681683813367961),(1730,133605965004968),(1737,7158165463548002771082),(1738,846779546229506194),(1739,1139516821147566131),(1741,11544100954),(1749,56825417187140972361957516),(1751,463919145969901593),(1752,188572351553558),(1755,9298212957725321977899),(1757,1058470170803527819),(1758,132506654875817),(1767,1040455771018895529),(1771,1116994972370542650),(1772,12618117945200271351833),(1775,8929093430319905046642),(1776,76171182140359338062487722),(1777,127008895238312),(1778,1053925883809448025),(1781,7158178974346951868550),(1783,76171182131326297667141807),(1788,1237120),(1790,9298276039463033086162),(1794,1085468127255666827),(1795,58639839069354975732777094),(1799,103372086837060417840930838),(1800,11585037196439035527179),(1801,1085468127255675049),(1803,109412029908202684592807978),(1806,8670987631525918752924),(1807,16107618358),(1810,133603750527158),(1812,109412398870107956041179215),(1815,1558296054712647739),(1825,252231818252861462),(1829,1080990363064148070),(1836,8412562077157583814810),(1837,136351656296513),(1839,73449401725068868234485894),(1840,1022419930287661190),(1843,1026923530653245579),(1845,72544035498877165318299690),(1852,4612167953620597743645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084361 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c447899700c1 0x154c17f8334868f 0x27f467a8617116e 0xef604382bf073a) (w 0xe2c16980f70ba5 0xd5426081f100ba 0x224419a82ff0736 0x430b85670aa6)) (q (w 0x12041a383bd0bf2 0x21c182861101a6 0x11bc00089351c4a 0x9f427c8d850a4e) (w 0x34e02d8577111e 0x1b40b389e70cf9 0x72c1e8879b199e 0x1a8c001873b08f6))) (q (q (w 0x24d46c2827901a6 0x9f429384f90a56 0x4043805b111e 0x8dc3d040d38aee) (w 0x1c7c33e86011736 0x1a8c001873b0f3e 0x34c2bb8001010e 0x334c4d7897684fb)) (q (w 0x159c2a7856510da 0x1c8c650873085a7 0x159c448800105a6 0xbf421e8aaa860b) (w 0x8dc10c8e0f1a0a 0x1f0439787f70746 0x159c2a78891060a 0x3a210cc001140e)))) (q (q (q (w 0x86610c86b3060a 0x19cc34682d30c2d 0x34c15f80870432 0x1804667800119ea) (w 0x304c58842198aee 0x86433a873f0e96 0x333c06980870c02 0x34443a242198aee)) (q (w 0x2c341cd839d05fe 0x159c06588910056 0x1d2c34d83b306ba 0x34c15f86750e7e) (w 0x9f40008cf5010e 0x32e10c8577199e 0xafc30b82d30e15 0x31ec0008ccf19ea))) (q (q (w 0x333c13e82190196 0x1c8a065c0d30aee 0x9e463d8b0d12ee 0x182428583b7073a) (w 0x22442b2886d010e 0x467a80e90ace 0x33d44878b830006 0x2c2210cc2bf0002)) (q (w 0x17ac0158745075e 0x1c5c1ae808b1432 0xffa015c73f0e96 0x223c6868d8301aa) (w 0x1ca2182c0f700b6 0x76c0f1872516ba 0x31e45ca41e392ee 0x3464236831303c6))))) (q (q (q (q (w 0xb6c0d5830507fa 0x2244441886104ce 0x56c0ae816510da 0x24c42b285670ad2) (w 0x3dc166827901d2 0x54c0aa82190056 0x72c00181c300da 0x415f80d30196)) (q (w 0x1caa0aec0870aee 0x22c053871d06a6 0xac4df815d00f6 0x86407b82cd04f2) (w 0x54c0aa806d0006 0x223c06581c30396 0x15dc000808700b6 0x2b8a015c0d3057e))) (q (q (w 0x32e1ae822b112e 0x33645d885c303be 0x2455e87431b36 0x1b440c7800f0026) (w 0xc445018c7f18fa 0x4043805b111e 0x57601580d30aee 0x1f0c1ce80471b35)) (q (w 0x281c0fc88b705a6 0xbfc06586a70d02 0x33d40158087057e 0x57413e85770002) (w 0x274c571404783be 0x1a1c47a87bb0b4a 0x11c5a387c08197 0x21c06982bf05fe)))) (q (q (q (w 0x1f02023c15d04fa 0x9ac1a481df0636 0x15942b4886d10c2 0x2544036816701d2) (w 0x2ec4216800505fa 0x21c02380cb1a5a 0x15dc0008cf5057e 0x34c1ff815d04fa)) (q (w 0xe6c17f87de808f 0xd742b3889116d6 0x1fac3de85a503be 0x21c15f80470d12) (w 0x9f42bb800119ea 0x11e06983ff02ba 0x1c8c34c853d0509 0x404380470ce6))) (q (q (w 0x57406982bf0aee 0xc4c513818e808f 0xd742b288d50782 0x1cbc39186990766) (w 0x25a45af40cb8ce6 0x5964a1886d12ee 0x78e2968483031d 0x5940f182a51405)) (q (w 0x9e40f141f98aca 0x32c0fc87c112ee 0xafc043805b008e 0x1594436802b01a6) (w 0x5740008cf50c2e 0x289c3a340478aee 0xbac189831b0e86 0x1d2c34d871706ba)))))) (q (q (q (q (q (w 0x21c02d80470e7e 0x15dc000802b01a6 0x31fa023c15d04fa 0xc4c18d8747144e) (w 0x1a6c38b835d05d6 0x16c447873f0e96 0x4015808701a6 0x11c0ae827d0aee)) (q (w 0x5942ca821083c7 0x1804449416583be 0x1a3472182370fee 0x34c15f805b02ca) (w 0x15dc0008cf5010e 0x11c08d815d04fa 0x226c503416583c6 0x34c0b286a70f82))) (q (q (w 0x15dc000815d19ea 0x11e0f180470236 0x32c50389d30509 0x33d40f180470d32) (w 0xafc069802b02ba 0x21c02d85770002 0x11e000827e8057 0x23542a98087050a)) (q (w 0x54c0c740cb8aca 0xa9c07a82cf059a 0x32c55d88370132 0x32e2a9802b00b6) (w 0x32c05f80470e45 0x2a92065c0ed0aa6 0xdd41b8836b07e6 0x151c2f885fd07aa)))) (q (q (q (w 0x38bc18a831d0a7e 0x11c2f68ae30782 0x1a3404c80bf06ba 0x19f4340866d0cf2) (w 0x22403f80850002 0x33c28780cb19ea 0x26aa023c0870056 0x21a065c001054e)) (q (w 0x20fc34040d394f6 0x34e41b855301a6 0xa9c07a83630195 0x264069415d80b6) (w 0x11e015804702ba 0x20dc2a988050d01 0x57404c8ce70672 0x1e2069c0470056))) (q (q (w 0x2641028a4303be 0x11c673895700f3 0xa9c200416581a6 0x11c102802b02ca) (w 0x14ac28083ec82cb 0x16c15380f5059a 0x339c112807883c7 0xbec512877483f3)) (q (w 0x11c673888f0902 0x138401581e30132 0x86602d852d02ca 0x20c133c22f0d19) (w 0x1d62135c0bf16be 0x9ac117c681045e 0x339c05780791286 0x11c043821904d7))))) (q (q (q (q (w 0xac0b281e301a6 0x2aec0c74219898e 0xbbc250844904d6 0x223c0fc821905d2) (w 0x34c023808700b6 0x594263802b03c6 0x1a3468587648433 0x250c2dc822f16be)) (q (w 0x339c057852f00f2 0x131c10c82790132 0x78c0698047010e 0x99a10cc02b02ca) (w 0x1784117838f161a 0x14241ce883700f2 0x78c04c821903f2 0x11c67380d302ca))) (q (q (w 0x1752023c02b010e 0x32a023c04719e6 0xac02380f503c6 0x139403a8034808f) (w 0x9442958d850026 0x28dc13182a703c6 0x11c079805b111e 0x345ad40798056)) (q (w 0xbd403a803501c6 0x16c612407589ca 0x34e015804701e6 0x34c04fc09f07d9) (w 0xac02380f30226 0x27c07140d380b6 0x1d40698d850342 0xac02380f30a5a)))) (q (q (q (w 0x27e02d852b111e 0x68406f8d0307c1 0x11c079888f07c6 0x34e02d852d0056) (w 0x46c4ad8a730855 0x163432481ab0352 0x34fc183852f10f2 0xd0c1f680df073a)) (q (w 0x264079849105de 0xf82071c1a3098e 0x223c0b680e3090e 0x14b423780790132) (w 0x16c02380f30a56 0x34fc06f40e38056 0x12441d683070686 0x5540e283ed0856))) (q (q (w 0x38c036812d186a 0x14b4015804701e6 0x33045a740e380b6 0x1cc1b480e307f2) (w 0xac02380f3184a 0x38e02d852b09be 0x59666d809b07d9 0xfb4023809b0175)) (q (w 0x18445a7816500da 0x137c612807306d2 0x264071852f0b1a 0x27c0698d8500f2) (w 0x3cc296852b00ea 0x16c447802b008e 0x12401b846c8137 0x2ee06680df0ce2))))))) (q (q (q (q (q (q (w 0x24610d811b0121 0x1469f804901bd 0x27f404880a70126 0x120405d82e5096e) (w 0x264297858d0136 0x3614612807300f2 0x14ac03a809f01a6 0xac02380f30a5a)) (q (w 0x2e62024c05b111e 0x1dd439c84c5017e 0xd9203ac2e505c6 0x1e40018099069e) (w 0x133c24389fc8123 0x3cc02d888f07da 0x244049c02b008e 0x16c4478d8500ea))) (q (q (w 0xaa413c80790132 0x1ce203ac02b0092 0x1dd43b6878715ca 0x235413080930efe) (w 0x21c03a8079015e 0x2fc1168cd88123 0x1b440c78d631406 0x2bc46a80911b36)) (q (w 0xac02482a900f2 0x352048c08700ea 0x11c079805b111e 0x25fa049c0750056) (w 0x1dd439c8b31017e 0x26404982e50022 0x24e024827900f2 0x1ec045881f0509)))) (q (q (q (w 0x19c02e80da8137 0x2a3c332406783ee 0x27e41b85e108f2 0x26c05dcd450e45) (w 0x27c03d881f0116 0xd0c1f6839d00ce 0x13944fb8a3f05de 0x11c079805b111e)) (q (w 0x24400180990056 0x21c03c80af11aa 0x19e03a809307fe 0x16c03383a707d9) (w 0x19e015804701e6 0x336461c82270b85 0x2463e8a031aca 0x63c63f800f0026))) (q (q (w 0x21e44c780670bf6 0xaa403a80910006 0x21c02d888f0092 0x2adc03c80990056) (w 0xac02380f300b6 0xae03088d08027 0x1172023c34f08b5 0xaf41cd8209083e)) (q (w 0x387c023889306ba 0x152c2f0898f00a6 0x10bc0a8883710f2 0x142c00184c70132) (w 0x2c246a389cd08d6 0x16c155801304ae 0x25e46b18270808f 0x97c44789890cce))))) (q (q (q (q (w 0x9344a9850a8093 0xc61388a490062 0x142c0a8854b0b95 0x1742ad40618132) (w 0x18412681f5001a 0x634139406184de 0x14b404c803100c2 0xac02382a103c6)) (q (w 0x16c0098049111e 0x11c07c83ec8063 0x223c009802b0092 0x11aa015c03100b6) (w 0x93405a403184a6 0x11e1d780130062 0x18cc0ff83410c21 0x223c26d8b7f164a))) (q (q (w 0x11e2030c01300b6 0x20dc0298cf50bc2 0x19e22081510a96 0x1e9442e809d0149) (w 0x1a341b5868680eb 0x7a403a807f0d02 0x1ec67a8ac50b5e 0x16c41b8553121e)) (q (w 0x18403385070a42 0x2641ce83af074a 0x1d602380130062 0xea44cb848107fd) (w 0x16c44780751a1a 0xe9403080670756 0x2641ce83af008e 0x1a02033c0130062)))) (q (q (q (w 0x20dc2a98a7b014a 0x14c098854a80eb 0x1efa03ac3af00ea 0x119c2c18437014a) (w 0x33d456281d504da 0x250c2a9890f00f6 0x1d41fe80af106e 0x19c29682790542)) (q (w 0x4c018809900b6 0xe940238061075e 0x19c20740478006 0xc4015804714ce) (w 0xae009805b0092 0x42c01d85bd15b5 0x2cec0aa842b0042 0xf3c1fe831f025a))) (q (q (w 0x2d0a018c17d009e 0xa01dc0991006 0x2640a34047869e 0x1d8c37387cf0f02) (w 0x1b404c852f008e 0xc02d80490062 0x443740478026 0x14ba023c013008e)) (q (w 0x56c0368b410c12 0x16c0248031008e 0xc6001802b0026 0x11e3df83950fd1) (w 0xc458582790075 0xa6c585403b8056 0xac00980310076 0xc7c5ec825a8063)))))) (q (q (q (q (q (w 0x1b846ca88cb038e 0x292c333403b8002 0xea030c05b111e 0x232c3138001080a) (w 0xc400980610dc2 0x2874142403b8056 0x186024824b00a6 0x1dd43b683950efd)) (q (w 0x14c2b5828480cf 0x56c03080671b26 0x9cc13888c90156 0x16c296846f0026) (w 0x20dc2a980af11aa 0x1faa030c03b0132 0x19e1ca87ad0606 0x243c3dd8a2318e5))) (q (q (w 0x2641ff806708be 0x1e7a033c0af1286 0x1d63c887930606 0x199c03a810d00cd) (w 0x4c447806103aa 0x14ac263852d08de 0x26441b855300b6 0x4a030c0310076)) (q (w 0x26441b85530192 0x266434040678076 0x2643d287590f86 0x3794648868880eb) (w 0x1e63f687ad0fd6 0x14b423784e300cd 0x2054322807500f2 0x18402d852b098e)))) (q (q (q (w 0xec04c88370bc2 0x376433e40678056 0x19c3c8879f0f42 0x19142f0806100ea) (w 0xec04c8815106e 0xac02d852b098e 0xb9c2e880828077 0x184173875680c3)) (q (w 0x184401875880c3 0xec13c829b0132 0xc41fb80130a1e 0x5ea018c05b111e) (w 0x131435f81d50116 0x1dc43a9878b13a2 0x2c1718011002a 0xb9a01dc09905ca))) (q (q (w 0x1a72030c0130536 0x2640308759155e 0x186009829b0542 0x22c639832701d5) (w 0x1a62033c05301da 0x2d0a03cca7115ae 0x16c030852d08f6 0x9d451487188123)) (q (w 0x1d841ca815b106a 0x1d5c3ac87550122 0x11bc01880130132 0x24602d80610a5a) (w 0x15e40ea831f0dd1 0x8940a789e9051a 0xdec0e1815d0596 0x184024888f0a1e))))) (q (q (q (q (w 0x22c02d80130062 0x20da049c00100a6 0x154c67f81231c96 0xb3421480e70b12) (w 0x54c0aa81cb029a 0x26e00080530116 0x26c165822513d1 0xf2c370806d03aa)) (q (w 0x184024802b0126 0x22c02d80130062 0x4fa049c00100a6 0x1db404dc4870396) (w 0x137c296888f0006 0xc4030852b0092 0x32a04fc05b0026 0x12401583b501ea))) (q (q (w 0x1c2a052c05b0026 0x223c049871d0136 0x12400084df0a5a 0x4c01880610a56) (w 0x3872049c09f00b6 0x1c2a04dcadd096e 0x26c0ad80011042 0x24c632832300da)) (q (w 0x4029809f014a 0x4c01880610a56 0x56440f409380b6 0x269c033409b83d6) (w 0x264735409f8136 0x22c39840a58826 0x29440888cd0862 0x10a40138840814b)))) (q (q (q (w 0x10bc22e8d0d101e 0x1cb205ac811119a 0x29405a835f0b66 0x27c23080530132) (w 0x11ec0ad817d00da 0x11bc02480930122 0xac01880610a5a 0x192a052c05b0026)) (q (w 0x27c05281eb0b46 0x56c0be846100da 0x14b400980310092 0x5d204fc05b00c2) (w 0x27c052c271096e 0x16c030852b0026 0x165c106409f8062 0x1cac118808b0352))) (q (q (w 0x5a452940b58fda 0x2be18d80af04fe 0x31cc10582311131 0x14c05787c30e46) (w 0x1cac11888268193 0x32602980c90fda 0x9d40ea80ab1cb6 0x27c030809104e2)) (q (w 0x32e009802b0126 0x11e001834f008d 0x2a7c29640cd838a 0x14ac024803b09be) (w 0x24c02d888f00c2 0x34e009802b0062 0x14b423780cd008e 0x27c37080cb02b6)))))))) (q (q (q (q (q (q (q (w 0x16c00980610092 0x4c13780930132 0x31cc14140cd8196 0x2d40d483950b16) (w 0x145c25d40b580a6 0x34a05ac099016a 0x16c0098049038a 0x75405a806d008e)) (q (w 0x32c0ad80cd04e6 0x24404c852d08de 0x24c04f805b00c2 0x2f9a023c0130056) (w 0x26c26a8e5f02a6 0x11c0f5881f0996 0x124049809f0076 0x16c015803100c2))) (q (q (w 0x4c0fd802b8026 0x2bc3b0403180b6 0xd8c1bb80c90eb2 0xc101805308aa) (w 0x7440ea8a47154e 0xa7c29688070156 0xc4009802b00b6 0xc600083808057)) (q (w 0x1ef43d282270f75 0x50c15a403b8f86 0x1261278a86808f 0xbca02dccdb16d1) (w 0xfc43a240618952 0x2ed452040918e8e 0x1f42c440938132 0x1ec245409b8246)))) (q (q (q (w 0x1d8418d8092813f 0x131c24740938eb2 0x2c7c18582fa815f 0x32600080c4816b) (w 0x51a065c08501d1 0x16e41bf40cd8f0a 0x1f4c63687a681a7 0x35620484030f6e)) (q (w 0x404c85350441 0x404c833e81b7 0x88c0ab866681c7 0x1a3a07cc40d0442) (w 0x1ecc3fb87c31922 0xadc4e7868a821b 0x51e2f08396827f 0x150403480650915))) (q (q (w 0x6da034c1eb13a2 0x53e09a816f0382 0x35b20accde108cd 0x57608d815b0aea) (w 0x59663f8c7d16e5 0x109a0b4c4451559 0xb1462f416d8986 0x5ee0e384a482eb)) (q (w 0x63616881570bf5 0x170454583c51801 0xc0417f83f50bfa 0x29043e987850dd6) (w 0x1ec418d8e290696 0x186c41b85ed0006 0x1fe43f8836d14c2 0xf141ab86ca8343))))) (q (q (q (q (w 0x56465c8dee83a3 0x1f446641e382fa 0x154c10f883683d3 0x1b7411b80ed0fee) (w 0x1cbc07b868d00fa 0x31e43f881d50002 0x377c09188ec83f3 0x153c16682110536)) (q (w 0x3b411287f70ace 0x1cbc03e86dd046e 0x2b4c63d41fb8002 0x7ec34680a1120a) (w 0x18c0ea871103f2 0x18e00081f500ba 0x20b43fb85370a5d 0x35f43138a4c8143))) (q (q (w 0x14c429741f58536 0x2843f881f50ff2 0x286075882d0fee 0x56c3fb853109d9) (w 0x231c3fc871104ee 0x18e03180a10156 0x1f8c091899d0f61 0xb3414d8ddf1996)) (q (w 0x18c12a80010e5e 0x1cba031c0f70e22 0x18c34680010672 0x18c015836c80c7) (w 0x18c009836c80c7 0x1d2c43f87c08027 0x14ba009c0630026 0x2643e986eb019a)))) (q (q (q (w 0x4e38880130eca 0xcea031c11d0355 0xf02050c3af05e6 0x17b405c8a1900aa) (w 0x13cc3094055906e 0x7441740cd8296 0x93c10e40238046 0xe54237812a823b)) (q (w 0x56c0be87eb0342 0xdb43cf80130faa 0x1f0405f874b0056 0x9d41c187648027) (w 0x1acc3a58013070e 0x1f0405580b3017e 0x154c075802b06da 0x4e015836d106e))) (q (q (w 0x41a881c11751 0x5f45a18137036e 0x4a45d4412b8002 0x2eec09b81b70002) (w 0x1b1c479803f197a 0x36c41c7403f8002 0xc6401f41298eb2 0x3354696403f91e6)) (q (w 0x1d5c09b83a30ece 0x236409441a18002 0x32f409587350342 0x19dc032817300f6) (w 0xfc0bf86c7011a 0x25e2094c0011156 0x5cc09481bb02a6 0x409b875d007e)))))) (q (q (q (q (q (w 0x15b427d403f997a 0x10bc66a87670746 0x10ac21686770eae 0x9400e808f1782) (w 0x1ec112803f000a 0x404c88ab197a 0x225201fc12b026e 0x308c12e8157020a)) (q (w 0x25409581370002 0x41627580010eae 0x6dc094c0dd1685 0x9340a9cba902e6) (w 0xfc09b875d1846 0x408287670256 0x1d9c5758152820b 0x1d74082839d0746))) (q (q (w 0x43ab803f026e 0xfc3ae8128820b 0x8e2095c0010df6 0x4ac0ee81b70496) (w 0x4dc3ae81050cee 0x442082c0010df6 0x7740db8bd502ae 0x234a095c1370002)) (q (w 0x5546bb8ba9033a 0x1d745db83f90256 0x41401f81370002 0x2ec201fc0010df6) (w 0x2dbc00086fb026e 0x1bb2082c03f07fe 0x4144a8800d1bf2 0x1bec01f81370132)))) (q (q (q (w 0x373c5f341058002 0x9bc33380f9169a 0x1d4c082816f04da 0xffc42981370eba) (w 0x3e600086fb007e 0x1bec07c80c51155 0x4a445540c58002 0x1d7406281b70192)) (q (w 0x31600086fb026e 0x934016c02d02c9 0xf40e0800e81f3 0x743ae804b020b) (w 0xc5c2e241298002 0x2c4c0848a85073e 0xfbc00c8757147a 0x6dc095815b0222))) (q (q (w 0x22ac39a81d501ba 0x10bc0ab81291366 0x1d44362875d0132 0x1d5401f87610eb6) (w 0x1d9c37d8137018a 0x41201fc2250002 0x2254010804b1c0a 0x1bec09b875d007e)) (q (w 0x3740ee40218002 0x3e4010403f997a 0x437d875d007e 0x860008755131a) (w 0x2ea201fc0011685 0x6ec0c8803f038a 0x1bec09b802111e6 0x13240bc40218002))))) (q (q (q (q (w 0x3161f88e28807f 0x2f7207ccbb30025 0x2332082c2e505c2 0x153c6b9410999ea) (w 0x3b40d6856702b6 0x20439641118246 0x220c03141298d16 0x180458b40638ad2)) (q (w 0x26412a821f0952 0x50c1d783ed075e 0xbfc05f835a8257 0x14c3cd8cf506ba) (w 0x33b43ef80990002 0x12a41ff812b0f7a 0x26400081a3043e 0xac6db412b8fd2))) (q (q (w 0x1d1c095895b0a62 0x2b4c66c41538346 0x14c43f68143187a 0x1fa40a9802b0fde) (w 0xac3f741538132 0x8020a9c1530a66 0x72c4934165869e 0x2645f28ad30a1a)) (q (w 0x206441d86d082f3 0x48c1f8820f0b32 0x2af467680810f92 0x87c5698c7d0d0a) (w 0xebc0d180990002 0x3ee07d800282ff 0x8940bc825302fe 0x264000805302a6)))) (q (q (q (w 0x43c36841798056 0x31f43428ced0f92 0xebc07d8c3d185a 0x4029839d0346) (w 0x2640bc82d103ae 0x2f940e5850c821f 0x5e416881d7021e 0x1e8a087c02b0132)) (q (w 0x249c16841798a26 0x14320bfc0990396 0x68604c819195a6 0x48c04085511075) (w 0x2af43e4868507e2 0x264000822504aa 0x7d658b83ec83bb 0x12a404c8ad303ba))) (q (q (w 0xffc67686d1043e 0x5fc0d0821f0952 0xac0a981a30002 0x14c087809915a6) (w 0x2620bfc0990002 0x14cc39641a1892a 0x77604c80010e66 0x7e610689dd0b35)) (q (w 0x7740d086910102 0x75c11282971852 0x2645f289a306ce 0x1a2c09481f883f7) (w 0x2ac0ea81fb0a66 0x26e46148271044a 0x268c1b3829703ae 0x5fc5f281a103ba))))))) (q (q (q (q (q (q (w 0x56c04c8001021e 0x20ec39d410f8056 0x3582094c5991032 0x844114823303c2) (w 0x1d040408129041e 0x4a609181670e6e 0x19d412a83af03e9 0x87c25480990252)) (q (w 0x14c0b38745024a 0x12a41ff8ced0122 0x4942998749043e 0xac0878ceb1b6e) (w 0x59c0d180990002 0x14cc3c1409182a6 0x14cc3ed410f8f1e 0x59401441298f9e))) (q (q (w 0xac09241658056 0x2440a981670286 0x14c43f3417f82ca 0x50c2698dbd19fe) (w 0x48c56e8271052e 0x436e820f03aa 0x2640bf816502b6 0x24407685670a9e)) (q (w 0x13405680d08343 0xb2c10882790a8a 0x17ec6de81cb19fe 0x15840b380010952) (w 0x3b42b3854f0aca 0x3fc0b2817f16ce 0x3d435a815302be 0x14a026c0910132)))) (q (q (q (w 0x1bc056805906c2 0x16240908207127a 0x3d435a804d0026 0x24407685670002) (w 0x8a404c8225046e 0x50c0d0823302a6 0x1dba026c1650122 0x1b7202cc5671122)) (q (w 0x14c411b87db1b2e 0x50c3eb406f8132 0x5940ad804d00de 0x5fc04880ed00b2) (w 0x5940a18090809b 0x1a44298868e80b3 0xac037c09901ee 0x136048804d00b2))) (q (q (w 0x14c402cc02b0e65 0x26400081430e62 0x1340458052815b 0x40488165015a) (w 0x20046bd404d8132 0x199a048c9b51062 0x24cc3e440d18822 0x30b463e850d19da)) (q (w 0x1340d18001044a 0x2640e481cb03aa 0x1ccc298873081ff 0x1bc466807d02a7) (w 0x57e04c80010286 0x26401580ff059a 0x21a402940ff809a 0x40d485870a9e))))) (q (q (q (q (w 0x30a408441678132 0x13404c800117ca 0x54a07fc02b01fe 0x264000806f0dba) (w 0x50c0b381dc82ff 0xb2c112816782fe 0x7540268099059e 0xffa07fc02b01fe)) (q (w 0x5fe6768d39096e 0x26400080f70211 0x1f9c29987e08213 0x14c41081dc8343) (w 0x13404c80010056 0x48c0598e4283eb 0x1f246cd8cf5044a 0x27841688b3d0d56))) (q (q (w 0x33b414c8297187a 0x87c25483ff03e6 0x68c04c80010286 0x14320f9c1f501fe) (w 0x7cc0fa80ff182e 0x8dc67f81ac83f3 0x59c03780ad00fa 0x54a03ec0990002)) (q (w 0x2f2a056c0990002 0x403e82d1044a 0x13404c8ccf015a 0x2640fc8dbd03aa) (w 0x1f2203ec1f303ea 0x34410f817f0122 0x72c616850d19b2 0x403e82c10332)))) (q (q (q (w 0x3fc02681a30132 0x1346aa407d83ea 0x1f414d82a7057e 0x20c203ec09901fe) (w 0x77c13285a91106 0x2c44f28d068123 0x54e5d5801281ff 0x1f402680ad0122)) (q (w 0x1c7a0b3c4130c22 0x2cd434c87230bb6 0x94c09580910e66 0x1340008167043e) (w 0x24604c8279092e 0x4941298c170e85 0x2b2048c0990122 0x4ae0a1806f061e))) (q (q (w 0x4ac04c809105a1 0x33d40d64091809a 0x2cf409180990002 0xb44000825504a6) (w 0x264026812b0122 0x48c667854c82cf 0x8940b380ad09a6 0x4ac048829705a2)) (q (w 0x24602680990002 0x4ae3f385310fc9 0x26414b84d31b7a 0x1f2463e8cec82cf) (w 0xa5c0b38143187a 0x1f220b3c0990002 0x11bc15184a7088a 0x1e642ed85570d5a)))))) (q (q (q (q (q (w 0x1eec13285a90c36 0x1d1439487df03be 0x12a41ff8ced0fce 0x13404c8001043e) (w 0x68c048816704f2 0x305c0c6809882ff 0x6360bf8531094a 0x3d403780ff0d69)) (q (w 0x13404c8531031a 0x5fc09280ad04f2 0x6360d1809102ce 0x3d403780ff0d6d) (w 0x143207fc0ad0132 0x49407f809915ee 0x5fc0958dbd031a 0x68c04c809102ce))) (q (q (w 0xb3a048c279009a 0x244026809902be 0x7240e587c88123 0x87c25483ff19da) (w 0x26404881a30002 0x3fc0918c2c81ff 0x3fe04c80010122 0xfc43688c591b35)) (q (w 0x69c2c2897b043e 0x33b407f8cd90f92 0x410f84a907fe 0x2440e481cb0346) (w 0x1fb207fc04d0132 0x1b820b3c7ef0a62 0x72c03e81a309a6 0x3fc04c80910392)))) (q (q (q (w 0x246262801280fb 0x14c1638af50159 0x40d4858b0aa6 0x1f40928099009a) (w 0x26203ec02b01fe 0x40f340ff9b7a 0x14cc3f4417f8132 0x1f4014418d8fde)) (q (w 0x66629987be8053 0xd541f784ad0121 0x4260268108834f 0xebc12a89a315a1) (w 0xa429981e90d22 0x2f9402681a30132 0x42403e802b03ba 0x45408b83668053))) (q (q (w 0x1d24299874e809b 0x4260cc87c480fb 0x34cc203831d0065 0x354c2b480630242) (w 0x774075888d171e 0xad410081090252 0xa46a0818e8067 0x3ec090c099187a)) (q (w 0x50c01588f081f7 0x574108419981f6 0x68c0148d1b119a 0x57608780990002) (w 0x24ea04dc09b0341 0xc740ec81e10602 0x9ec4b383b1095e 0x63c009818b06ba))))) (q (q (q (q (w 0x131c21f82fb09ba 0x774087862b0a16 0x2cc1f58d11009a 0x235407a82b50212) (w 0xac07385651286 0x402981430006 0xfec03e410f8132 0x2a340c581d50066)) (q (w 0xa411282c3099a 0x77400080530332 0x3d415a81090166 0x3ec0a180990056) (w 0xfe46b582ca8067 0x121446184e7189a 0xbd401481a30132 0x75425b815c8317))) (q (q (w 0xbd41b3818b09ce 0x153c019862b021e 0x39c68880630ace 0x14c67a81dd0136) (w 0x50c0cc802b07d6 0xa404c800101f6 0x32846b3874c8067 0x11a400983ef191e)) (q (w 0x57c0ad8829067a 0xa423e84a3058a 0x3d403782c7015a 0x159c44885651286) (w 0x264000805301ce 0x63a031c02b17ca 0xa41fc8bf308fe 0x328432a86b48137)))) (q (q (q (w 0x26a07dc35d03a6 0x2645f28dbd00c6 0x33472140638056 0xd5c18a8cff159a) (w 0x32140598655077e 0x43fd87d70d6a 0x125c16380ad0132 0x30ec23a812b17ca)) (q (w 0x3ec00980630256 0x2354448898f0ede 0x3d407385650ace 0x467a805300de) (w 0x5e416380ad0132 0x2292031c0330056 0x3fc5f2406f8246 0xcc05681230256))) (q (q (w 0x96c0eb409b8056 0x26c04c80010a1a 0x1624019802b00c6 0xce04c800119ea) (w 0x642031c355028d 0x143204dc09901ee 0xac190809915f2 0x3340e484a2819b)) (q (w 0x333a066c3210132 0x11fc28680e78396 0x2640198029019a 0xfb2014c02b0642) (w 0xe741f780131bfa 0xe6441d835506ba 0x2fc037860b06b6 0x22c09181251146))))))))) (q (q (q (q (q (q (q (q (w 0x26c163817905fe 0xac02980ad0256 0x4190802901ce 0xa604c803301ee) (w 0xac09089a306cd 0xa412a81d7075e 0xa604c803301ee 0x71c07a892712b1)) (q (w 0x264014806d17ca 0x2fc16340338056 0x2eec13c815b04d2 0x2f940e382d1059e) (w 0x49404c802900da 0x159443680330056 0x1b40bd8be48067 0x1be01580990052))) (q (q (w 0x159c4c78b9f02a5 0x232c136812b085e 0x5f4308816702ae 0x26400081c70dca) (w 0x10f4019802900da 0x26e0158be500de 0x3360158c59058d 0x10641a4831b058d)) (q (w 0x15944bd809b019a 0x56c095856910c2 0x10f4372817d02ce 0x2640008be5038e) (w 0xcc014806d00de 0xce01581790056 0x333c0568ce701d9 0xa40368be5038e)))) (q (q (q (w 0xce01580330132 0x71c286819f02fd 0xa4036802b17ca 0x71c25180330132) (w 0x264014806d17ca 0x436640338056 0x264014806d038e 0x1b40e3803313ea)) (q (w 0x390a037c0990052 0xad403e80b10c62 0x133467388a7052e 0xb4416789e1044a) (w 0xcc04c802900da 0x26e015806f03ba 0x1b400082530719 0x2b604c80330052))) (q (q (w 0xe340898145055d 0x1b400080ad0596 0x26c07a80330052 0x802056c02b0132) (w 0x67c469818d02d6 0x3d40238129115e 0x14c08482790202 0x5d403e81df0026)) (q (w 0xb2c1088b3b009a 0x159c2a7820f044a 0x3dc673811b01da 0xac037809b03ba) (w 0x2b40db80010066 0x11e04c802900da 0x11c1ce84b102d9 0x75444884250846))))) (q (q (q (q (w 0x1f40ef801300a6 0x84459d804d02ea 0x153c10782250596 0x339c08d80ed0ace) (w 0xcc0db81dd01ee 0x26c014806d015a 0x264000802b00de 0x153c1078225047a)) (q (w 0x6dc08d80ed0ace 0x1b404d80f719ce 0x77401980990052 0xd9a023c02b00de) (w 0x70c037802b037e 0xa40368099008e 0xb3c0c98660808f 0x3114023803305a2))) (q (q (w 0xa40368099038e 0xa60b280330286 0x11e13c80339006 0x2432026c029121d) (w 0x2bec009406f8052 0x266045804c80fb 0xfb41e180af039d 0x298430d8e2907de)) (q (w 0x9e428d409b8052 0x1c6433b81eb1a12 0x1cd403d808b00fe 0x1d5c3ae811f1432) (w 0x1d6401483cd0166 0x1d82056c02b0ed2 0x2cc1e680ad00d6 0xac3aa87590ed2)))) (q (q (q (w 0x2aba035c69d0052 0x122c63940ad8052 0x2ac0a0890f00f6 0x2be056806f0052) (w 0x154c487809f00f1 0x2ac15f8029106e 0x2bc35380f100f3 0x1ed473c87a4813f)) (q (w 0x27c35287910f5a 0x253204fc02b00d6 0x1892057ccdf0052 0x21544f640b183d6) (w 0x2c43918c730462 0x1f0c07880ab0282 0x2be015806b015e 0x3ac35380790d49))) (q (q (w 0xa405788370aa6 0x1c8c3fe806a80f3 0x1b2057c02900a6 0x34d442282b10222) (w 0x8bc69d862517ea 0x2a243dd802b044a 0x31cc05780ab0282 0x1ac14880ad0e46)) (q (w 0x1e60148079013e 0x14c03c85e70d31 0x2cc50e40798052 0x1e435b87c50e66) (w 0x1e601480530056 0xac05580b1057d 0x28d203cc0f100f2 0xafc015806b088e)))))) (q (q (q (q (q (w 0x27c03c83f900d2 0x4b402b406b8052 0x5cc07240578152 0x2be15f806e8153) (w 0xfe44b7843d1b09 0x19c38983368163 0x1b41fc802b0912 0x3612059cc4101ae)) (q (w 0x2cc4b780b102c6 0x1ac1fc8c41015e 0xae2035c09f00f2 0xa5c03540798052) (w 0x5dc05280af853a 0x1d8403f853a814b 0x3362059c6890fd2 0x63c37a8d9b05ee))) (q (q (w 0x1fd2066c0290056 0x1c601487e900e2 0xd615680770069 0x1de20584110cad) (w 0x2ea072c0290489 0x20dc2a9890d15ae 0x26c00940bb8052 0x39e1cf89de8137)) (q (w 0x3c6043806900a5 0xa41ae84c91549 0x2f418e83c081ef 0x2e605c80ca81f7) (w 0x4a065c8d30025 0x130400940ff897a 0x4261fc80128203 0xffa087c8430025)))) (q (q (q (w 0x12dc00941118952 0x48601484f4823f 0x1462091c4b90025 0x7ac00941258052) (w 0x4ae0f780128253 0xff20a0c1ed0025 0x298c00941438952 0x55e4d98012828b)) (q (w 0x4a0aec0291421 0x203c009415f9572 0x5960148a4082c7 0x205a0b3c0291029) (w 0xa421a416b8052 0x5ce014852e82db 0x49a0bac02910f1 0xa441b41278052))) (q (q (w 0x5e60148a6082ef 0x4a0bdc0290d95 0xa450c417d9396 0x62e32b801282ff) (w 0x4a0c6c02906d5 0x2e2400941918dfe 0x67e55a80128333 0x2a920d0c0291035)) (q (w 0x173c00941a98052 0x6de41a8012835b 0x4a0dfc6950025 0xbb400941c398d6) (w 0x7265a78012838f 0x4a0e5c5410025 0xa444f41d39426 0x76656a801283af))))) (q (q (q (q (w 0x28920eec4a90af5 0x325400941e18052 0x7a672f801283cf 0x4a0f5ce250025) (w 0x12a44c141ed909a 0x7ce0148b3883df 0x4a0fac9b70025 0x35c00941f99b0a)) (q (w 0x7ee5db801281af 0x160a0ffc02905ed 0x73c00942018952 0x80e014851c839f) (w 0xaf2103c51f0025 0x7c00942098052 0x82e0148286803f 0x20a106c2490025))) (q (q (w 0xa454440838952 0x8660148a0c841f 0x21fa10dc0290711 0xa40d2421f8052) (w 0x2d605a8012834b 0x43206ac4a901a9 0x12a4050410d8952 0x7de25481f68143)) (q (w 0x742034c0690025 0xa402a41d18052 0x15604f80128053 0x4a02bc0570025) (w 0x1ac009409f8162 0x2be057801280d7 0x4a052c0a50025 0x3c4009407780ee)))) (q (q (q (w 0x1e62dc80788027 0xaea058c3af19e9 0x14c1ce81770bc2 0xf3439140b18162) (w 0xa542ac40f18b5a 0x1fc47c80f10526 0x194c34c86bd0e4a 0x59c32281210296)) (q (w 0x1cc44ec80531912 0xe7401587330162 0x2dc07440b1809a 0xe5c18083591172) (w 0x5dc2f0855310c6 0x89e2f081b081e3 0x15642cf820b01dd 0x253c0d481db0486))) (q (q (w 0x3c4113839105fe 0xacc517871f0e2e 0x5dc38d86bd0e4a 0x5d448f8653044a) (w 0x59c32281210296 0x2541ce89d90992 0x27f419780b100a6 0xfca04ac71d0e4e)) (q (w 0x15c429f80b71c22 0x150c23b816c816f 0xa0409280b70c1a 0x5b4147803e816f) (w 0x16ec2df856f07e6 0x105405b81e50b1e 0x1c941c8894f0352 0x247c329871b0d7a))))))) (q (q (q (q (q (q (w 0x52c0b9855502ea 0x13240b386450242 0x2241ce89d90476 0x6c4029403f810a) (w 0xf4c1458cc2810b 0x2c341cb83590b8a 0x25438c8085007e 0x1c944fe8053065e)) (q (w 0x1c74393871b0d7a 0x5dc2f080b1019e 0x59c32281210296 0xfe1ce89d90992) (w 0xb4461684990e59 0x3d41668279024a 0x194c090803f0612 0x27640b382250c8a))) (q (q (w 0x2c41ce84eb0992 0x21667a804c807f 0x16401f8731075e 0x16605e80ea807f) (w 0x96204ac1d50201 0x3cc04240b1914e 0x1cc407383ba816f 0x2e41ae818d0112)) (q (w 0x154c2f6805300c2 0x2a44026872302ee 0xfb438f83c307be 0x1c943948e1f016e) (w 0xfc38e87270d7a 0x1cc41f980f6807f 0x296c07980a10bfe 0x1ccc0298cf503fe)))) (q (q (q (w 0x1c9c38d86bd0056 0x3b401f84130e3a 0x5dc2a980eb017a 0xfe70f871f0e46) (w 0x612030c0bb00a5 0x37c72c82750336 0x133c04f8515013a 0x1c9c27b84a3093e)) (q (w 0x2761f6803f00c2 0x11f439581d11171 0x14fc38a872d013a 0x14404480ab017a) (w 0xac399804d00de 0x27f4029832f0e3e 0x1c941f683af075a 0x1c74391871b0d7a))) (q (q (w 0xd540a2409d8e4e 0x1cac219817b0c22 0x11441cf85c48143 0x22444880bd0a92) (w 0x5d4037834d00a2 0x7ea05dc2ff009a 0x35c08484a51a62 0x28405d87290876)) (q (w 0x1c6c35e87250e62 0x1c7c39387230786 0x67455e40a180a6 0x2846a3860516fa) (w 0xf641ef803f00c2 0x1c7404e8a91075a 0x190a01fce1f0e4e 0xfc042409d83c6))))) (q (q (q (q (w 0x2d040b9403f816e 0x2de0ad81d68143 0x25205dc05f0121 0x8dc4ec4095898e) (w 0x20450b87c50f86 0x39e03d8030819f 0x80a075c35d0411 0x33403b40ef844a)) (q (w 0x45c36a879705f2 0x1ec0264077822a 0x3de120851081e3 0x22ea080c07705f5) (w 0x1dc0af411580ee 0x48603b8492822f 0x22007c077001d 0x1dc596400980ee))) (q (q (w 0x52e03b8190824b 0x35420afc077192d 0x1dc72c416d80ee 0x64603b8e6682f7) (w 0x16d20cec0771521 0x1dc08c41a980ee 0x6c603b81f88233 0x35da06bc07701ad)) (q (w 0x1dc63f41d180ee 0x16e03b805a83af 0x3720edc0770941 0x1dc0a440dd80ee) (w 0x2d603b80b48293 0x378a04fc077013d 0x1dc01641e580ee 0x1de493892c805b)))) (q (q (q (w 0x1dac16c82d702c9 0x7ee5708e0683f3 0x7c606880a503e1 0x52c195809f1475) (w 0x7c40c582f105ea 0x58c0a881090396 0x1c07c81390276 0x7c40e54139800a)) (q (w 0x54408481390332 0x3e409d800702c6 0x72c0f680568273 0x63a02bc1090392) (w 0x35c02b800d041a 0x58c0a8810916ae 0x38202bc13901f2 0x35ac0a081e70176))) (q (q (w 0x4cc231810705aa 0x28ec59882e10656 0xde41be40bb80d2 0x3cc62740d786d2) (w 0x13a206fc0df01c2 0x37c0be819d087e 0x2e440ac80d701fe 0x11640eb8039008a)) (q (w 0x2ec008800d12c2 0x544084802b00d6 0x4dc000813902c6 0x45a01cc0f900ae) (w 0x84c06881db0906 0x4042ba80cb0262 0x272022c109067a 0xac08b865b005a)))))) (q (q (q (q (q (w 0x72c1b480450392 0xc34195818b001a 0xcf405a81d30202 0xb601c82df0212) (w 0x74c1958005060d 0xb41788039067a 0x64c156402d8212 0x45c27e81ac808b)) (q (w 0xe40848c0701fe 0x13fc60440578056 0x2440038027004a 0x301c18381ad014a) (w 0x42432d81b10316 0x45a012c0570072 0xbbc012c025180e 0xac01c810917e6))) (q (q (w 0x15c17a8bf280af 0x6ec51d40578212 0x2dbc013849d013e 0xe418381ad000a) (w 0xac17a819f05e2 0x424016805708c6 0xac0128038813b 0x340c14025813a)) (q (w 0x34432181cb00d2 0x12940c5814d035e 0xbbc2ba830d033e 0x118c01580390212) (w 0x2740168057032e 0x1a43104025804a 0x196a016c189030a 0xe65ab813d138e)))) (q (q (q (w 0xfa40ce836f1b55 0x1a4022806b01be 0x51408a80390002 0x34020803706d2) (w 0xde0c580050022 0x10603481370311 0x24fc1a2819d00d5 0x190c21f84ff0202)) (q (w 0x44c0cb81950016 0x1040c58185005a 0x4b40bd4045804a 0x724137826d008a) (w 0xcb40e58369028a 0x11601280370082 0x79c0958baf040d 0x674165806a80af))) (q (q (w 0x4041d4834509fe 0xfa406c83e4813b 0x1ac16481fc813f 0x17c04f83ed01c2) (w 0x27a4385405f86aa 0xfb4070806b0592 0x2440ea805d013e 0x142c17e822500be)) (q (w 0xbbc1d5843f084e 0x13a453a8003013a 0x61c0cb819512ea 0x4b40d781b500ae) (w 0x1c00a81e7005a 0xdc1968041008a 0xb60c58013004a 0x5c36180bf0a71))))) (q (q (q (q (w 0x4ec2fa88730db2 0xc7c0dc40378392 0xf74039809f0336 0x4f4080843f0162) (w 0xdc00380150282 0x196c09080d10006 0x131c0128091028a 0xf741f383e90786)) (q (w 0x13fc1d4401584ea 0x1ac5f1887509d2 0x4fa020c1cf07d2 0x22b42a981b30432) (w 0x2cc2c2858b11aa 0x47403682250356 0x409b81530bba 0x1040ce843300c2))) (q (q (w 0x2ec408d802d00fa 0x48c0328471000e 0x5f41e182e306d2 0x940e784c70026) (w 0xb45058014808b 0x4ac5d880390082 0x1c00681e70282 0x196c0e7809103ca)) (q (w 0xf9c0be8045028a 0x23fc2ba809c801b 0x201c01681d1032a 0x560f280af04ea) (w 0x15d45d8819d1a5d 0x13fc166806a805b 0x73c1f483a9033a 0x109c013810e8073)))) (q (q (q (w 0xe45f1843f0322 0x196c0f280af005a 0x14e43c7402787ce 0x9c3ba877f0f06) (w 0xf0c0e480150156 0x73c04884c70652 0x48400183e70cb6 0x940be8045028a)) (q (w 0xdc47f4015801a 0x302c035819d0022 0x3400a800100d2 0x2440a281210006) (w 0xf9c01284c7008a 0x360be83c3039e 0x22008c08b0ba9 0x39840e540158b5e))) (q (q (w 0x55a013c1290186 0x9c004812f0192 0x1d22004c1b7053a 0x254c24d40278086) (w 0x29ec03d8c730d02 0x5dc2a987a5009a 0x94c0698758805b 0xb60b9802d044a)) (q (w 0xde222812502d1 0x142c1f684490339 0xe612b806b075e 0x1e3c051809b0efd) (w 0xe41ee82e50f06 0x333403580f307da 0x5a4285800302aa 0x44c12b802b075e)))))))) (q (q (q (q (q (w 0x88467a402d805a 0x1a401a403980f6 0x1ec67a881f0282 0xd6035802b0226) (w 0xd2020c0010109 0x141c1f383a5023e 0x93401c8151115e 0x175403d8cf5158a)) (q (w 0xe201ac02d0226 0x44c67a824d115e 0xb401a83eb009a 0x132016c02d0082) (w 0x1e430f403580fe 0x108436f403998b2 0x6c2021c0fd0206 0x83a022c1e9053a))) (q (q (w 0x7fc3f3405781de 0x1e643dd87ab0056 0x5442a5405d8fbe 0x2a4a02fc24d15d2) (w 0x34dc343406583f2 0x7f41c9807f073a 0xf0c1e283c900ca 0x178405c87c70dbe)) (q (w 0x195435680fb0aa6 0x1f92039c1770bda 0x30fc2378037089e 0xc4c69a8dbb08ca) (w 0x38bc1dd80ab0e8a 0x5dc2f6807303e6 0x1eec3be87ab06ba 0xde0a181490fce)))) (q (q (q (w 0x1ce0bc8883172d 0x151a03cc2250a21 0x7e42a4407d83f2 0x26e0fc853e8123) (w 0x2bf204ec1f90349 0x240fa409f83f2 0x5ac04a89e88013 0x28e6948086812b)) (q (w 0x83a052c22506fd 0x12ac0a340af84f2 0x20410d89e902ee 0x7843e140b1846e) (w 0x1f140008384816b 0x30e015821f0177 0x1444147823f0a85 0x59c2d886f90066))) (q (q (w 0x6402c80338136 0x154c05c81770aa6 0x1cfc39a874d02ee 0x30c3a086c10e9e) (w 0x26e043802b0002 0x7dc03580f3014d 0x93c04783af14ee 0x1e04d80070002)) (q (w 0x2ea04dc88502f1 0x9fc2a9866902c2 0x1c01580870002 0x29c53d8674814f) (w 0x1c000827f0aa6 0x7843ac40a7810e 0x29c39a867700fe 0x1e0008087000e))))) (q (q (q (q (w 0x29e0948025126d 0x277c03283c90775 0xd7410a81fd0742 0x3a405580bd014e) (w 0x1c00c800500fe 0x2e40d1875b0d8a 0x154c3ab85e10bda 0xac3b4875902ee)) (q (w 0x6600087550042 0x55c26481d501d5 0x12404787670446 0x1d5c3ac80190cee) (w 0x1c01580010ed2 0x7fc16e40198276 0x2e407d84b50dde 0x154c2f6891f0992))) (q (q (w 0xd740bb817501d6 0x12bc26884b48043 0x1f42ff859107e6 0x2e407d866d0122) (w 0x154c1ae8a7b03fe 0x5d448f81770bda 0x13403d80e28093 0x44421640658032)) (q (w 0x4ec5a98c990046 0x1c032806d00f2 0x1e40df40238032 0x1c09d80190046) (w 0x8e0ad80a08033 0x1ac004811b016d 0x3c4003800102ae 0x140118b3080cb)))) (q (w 0x8e00c80650286 0x754112837f0401 0x6a4097881f0442 0x16c407880010046) (w 0x640ba891f02ce 0x2380ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,1966158),(3,12483747975),(4,842273747042017394),(6,1135034114858786930),(7,11544101003),(8,12885614647),(9,15167537238),(10,1121499123834781831),(11,1053922586415644778),(12,15503646855),(13,9298280512273448853643),(15,842273745229897842),(16,5030347101475816469794668769853446),(17,100616857772079),(18,15772475506),(19,1080964527627829306),(20,6107512851),(21,253),(22,16711491698),(24,1950159254032228399),(25,309521583517029978667911036934),(26,712729),(27,8892389115891991494735),(28,264948790447315178767048441898),(29,886440030163260501476472733775),(30,96768768655499),(31,12215099446),(32,1581208),(33,1612415116274950179),(34,58639802157844183668277362),(35,1548353),(36,25257867505870898045712241839812558854),(38,22),(39,1058470169796796585),(41,1491030),(42,128655746629746),(43,824194469963718682),(44,19193880587),(45,824254950620209302),(46,128658296430694),(47,1121515067021910185),(48,1523894),(49,1932160244524965910),(50,100614374572079),(51,19194626204),(52,124257364795506),(53,12886179954),(54,1425454),(55,26),(56,76171182126782560831463503),(57,1425450),(58,13873068541700488462426),(59,623996742093032377855052742828),(65,8633940980852282884122),(66,1491096),(67,1523798),(72,1841990940500246534),(73,1053968769527439424),(74,63473070155292609173970966),(76,712759),(77,385062),(78,54979943850018),(79,143617366974359995321851920390),(81,86322065752150),(82,21476352065),(84,9298240006267967234221),(86,745501),(87,12684107832),(88,4464630028179209642009),(89,72544183117878945005625400),(90,136347495391254),(92,157236270391315),(96,1121498024323154006),(98,896306371617738378730550288463),(99,103367400792108542871592982),(102,774711502602690639),(103,76171476738744539442241561),(105,29058670648),(106,24831221861),(109,100616455241793),(110,132503165083823),(114,16912957564),(115,1950159248327827479),(117,522480784801194034),(120,151),(123,8120705049),(128,116561924391106),(130,129205704024239),(131,873792345753075846),(133,124804368777350),(134,12618689922695858905176),(136,15705333875),(140,96218811531406),(147,416),(148,102816619585650),(161,15436898419),(167,8892172917275381571719),(174,48384350666807),(175,842266600082219162),(178,5302206534),(179,413),(182,1040432130780504214),(184,8633913992245639692430),(185,432),(186,420),(187,428),(188,424),(191,213014),(193,837765199746654346),(196,1053944579064422538),(198,4243215057748501389391),(200,102815612772491),(208,517972787932479526),(211,97863179329587),(216,11544100978),(225,623996741834566266351730892914),(227,138555109695602),(230,20268302374),(235,11544101031),(236,1058472919582482546),(238,6863017558368448749683),(240,6107389974),(241,9298240006267967332527),(242,15503556776),(244,58639839069354975934070898),(245,107214867447922),(247,1135043453391888462),(253,581890458303198084178522620038),(255,4612203991214515216463),(256,111834272426513169860001842),(263,4362567736),(267,9150449853955188408377),(271,745531),(277,111829881547431942942285874),(282,824242854582894678),(291,12482887707),(319,3506368),(324,1058470169796780170),(349,103369872709855966212309014),(402,12175328519691929477130),(409,1135035757279961163),(439,1121523314298642585),(476,12886425664),(506,194621209362531),(523,136905372786797),(556,129207784521896),(580,9298240006267967332491),(619,1040432130579177622),(620,100616656593031),(641,136905573720217),(679,3449143),(681,3514655),(686,463919145969901590),(710,3547439),(718,3547447),(723,132506654728361),(732,3547457),(737,1035908187906162790),(752,3514711),(758,3514715),(775,1441220604597854264),(776,15705358563),(781,3481963),(792,96768768688167),(810,1558314196654506013),(820,10552672619532743835735),(823,56523075042764573104979992),(834,94569275523096),(865,837749804301860922),(874,11544100950),(876,80273610948698),(892,1441220608355999797),(957,1504258906229694538),(1036,3481959),(1038,8486326530506415587462),(1047,1058448728514674830),(1070,80273610948694),(1075,3514703),(1164,16174678121),(1167,3449203),(1169,1288168044107890775),(1185,3416435),(1194,175930249584699),(1199,12765709912188457246749),(1213,3416427),(1223,3449191),(1260,563016481593032760),(1263,247615514018881117781284241414),(1270,1441220604597829661),(1291,517963990832963606),(1309,8670987639222433071242),(1356,12765709907790410670109),(1369,58639802162356030840946826),(1383,1504250109599760391),(1387,19193847863),(1395,8389140539),(1425,1040455772025577647),(1445,132506923163821),(1451,8523413684433464967302),(1475,1540279456911474743),(1495,102816283992218),(1496,127008760971398),(1507,1139539913509036205),(1517,1058470169796796554),(1525,96720817753109979617255463),(1526,1085496717980590253),(1546,1116992773347287094),(1573,101167351849095),(1598,15235121320),(1609,1135039063264878779),(1640,23019053081),(1645,824254950418882710),(1657,102264782405655),(1658,12215058455),(1670,15571148995),(1722,1085495066498539680),(1737,7158165463548002771082),(1751,463919145969901593),(1771,1116994972370542650),(1781,7158178974346951868550),(1794,1085468127255666827),(1801,1085468127255675049),(1803,109412029908202684592807978),(1812,109412398870107956041179215),(1840,1022419930287661190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084361 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x88c0ea80db0401 0x5d448f800101e2 0x26a03cc01900ca 0x8c14480790236) (w 0x1940a18007000a 0x29404940238032 0x5bc00181bd1896 0x1b409a8001029e)) (q (w 0x1c0b385b10046 0x8ac05940658032 0x88c02d822503aa 0x4063807b1566) (w 0x2e09a800b000a 0x2c3da80c50f59 0x97c00180270076 0x178402e802300da))) (q (q (w 0x5e430d881902ee 0x18440348175123e 0x19400a802b0032 0x71408c400b800e) (w 0x1da01dc1350376 0x74625822301ba 0x19400a800b0076 0x4d400c80070056)) (q (w 0x7a005c02300da 0x2c5ed882f0286 0x64011806d026a 0x1162002c005000e) (w 0x7ac083400798fa 0x84404580868017 0x1b0c0ef81750a9e 0x41c16f842d0236)))) (q (q (q (w 0x28ec0c440158216 0x42c00a871d1646 0x5608382e105be 0x2c8c0c481d90305) (w 0xb7c08580150016 0x1ca005c10705c2 0x56c08582df1646 0x5440eb4015820e)) (q (w 0x2d5c686842d02de 0x41c005810b05be 0x56c039400b802a 0x663b68106802b) (w 0x217400ec2ff02c9 0x1b6408280170636 0x170c00c8107002a 0x87c361400b8016))) (q (q (w 0x2a2005c6d90016 0x2fc39a4015978e 0x46c10840178eb2 0x6e00d8dea8033) (w 0x1a140c8866f175d 0x7618d801c803f 0x2fc011c28100ad 0x134044809e8077)) (q (w 0x1fc05a405781d6 0x8c33b40658746 0x2fc67a80738002 0x194340807783c2) (w 0xac6eb80870cd2 0x1d5a032c1770aa6 0x1e63d9867f01ee 0x2e402c86f900ad))))) (q (q (q (q (w 0x1a0434886770992 0x1e401a866d0d1e 0x154c01582050002 0x97c0b385b102ee) (w 0x83a02bc08500ca 0x1a94148804d012e 0x6c36a8baf0146 0x1dc43da875700be)) (q (w 0xac1ce80870cfe 0x1e6002800100ae 0x2fc039407d806a 0x17c00d801e80e7) (w 0x195433580730cea 0x19ec340869106ba 0x1e40bb85ed00fa 0x15c015839d000a))) (q (q (w 0x904057401f810a 0x14035875703d2 0x14c3d980870002 0xd4015801f038e) (w 0x14022806a80af 0x14c04387710002 0x7c02b802d006a 0x6c47308bae80af)) (q (w 0x14094806900d6 0x69a02fc02d0002 0x11c0f4407983aa 0x4002806b0cee) (w 0x15c032867b003e 0x11c56b8c14808f 0x15c33f81770aa6 0x1a0403b8674808f)))) (q (q (q (w 0x15e02b802b0d22 0x11c02b805f0109 0x2c415d401f803e 0x5dc2f0810d19ea) (w 0x5dc0318094808f 0x27643da4057846e 0x2bc0f4405f8056 0x1d5c120805f00d6)) (q (w 0x21c3b88001000a 0x432031c0530f66 0x132403a406599a2 0x59c00087c50c8a) (w 0x1940158047142e 0x18c03f801f00c6 0x36bc3f24047803e 0x15743af40658f42))) (q (q (w 0x157439440758eaa 0x3dc03a40778e3e 0x1dc00f80250002 0x19403f8025003e) (w 0x7c0318047004a 0x11c01580ce808f 0x19203ac01f00c6 0x20403a802500ae)) (q (w 0x11e00f8063008e 0xfbc0ad82790071 0x4c02a800903d2 0x143ab824100be) (w 0x1e943c887ad0002 0x14c3d980870ee2 0x4e00f8047006a 0x183c13c81e919e5)))))) (q (q (q (q (q (w 0x59c2d88cf5041e 0x4a410f86748073 0x33d403d8225043a 0x285c01240478026) (w 0x1a0402ac55d0d0e 0x8740ea802080af 0x8411289d88043 0x19fc347801f031a)) (q (w 0xe2010c0130d22 0x1ac009867b008e 0x33d404480050042 0x1a4433e805700f6) (w 0x19fc00f86810056 0x152010c0130cee 0x433f801f19ea 0x19f400986810042))) (q (q (w 0x2b3c01940218026 0x5dc2a9886700b2 0x1a0433e831b0052 0x19fc347866d0d06) (w 0xac34886770d12 0x4e02080210026 0x27b45d780a30d49 0x1ec10e82250182)) (q (w 0x4c002801b009a 0x1ed43b8808700a6 0x1d5c01581670b62 0xb40f2401b806a) (w 0xce01f806a8043 0x10b200dc0410035 0x661f780790032 0xb421c8d750361)))) (q (q (q (w 0x2240398048806b 0x1a4450b8cf50116 0x19f433f818d0056 0xe600d8681003e) (w 0x38a422b84170d15 0x2b3c04885ff07ea 0x154c433897b00b2 0x4c0bb81270052)) (q (w 0xac348867f0cda 0x94344831b0826 0x6c340867d0072 0x11403986748053) (w 0x1a1c2ae8cf5000a 0xe4035802d0052 0x19fc33d8013003e 0x19f401586910d02))) (q (q (w 0xd434540298036 0x19ac00c80f51c52 0x25ec2ce8a99170e 0x1a2417e85e10bda) (w 0x5740bb812702e6 0x15743438039004a 0xa4000867319ea 0xac34086910cfa)) (q (w 0x7c009801b0cfe 0x4c11a805a8027 0x92c0ee401980a6 0x246420f401b8026) (w 0x79200fc1c105fe 0x9a014c5a71696 0xc1a787bf043e 0x3b2014c029004f))))) (q (q (q (q (w 0x7ea016c3b901ce 0x2b40b6869d053a 0xc43a98759002e 0x1bc07680ab00f6) (w 0xa403680050026 0xa60bb855302e6 0x64007c04f001d 0x6c0664019810e)) (q (w 0x2f6a00cc0190037 0x2fb400c800f801e 0x1e8a00cc0290286 0x1cec12387550046) (w 0xac5f6800f0032 0x1d5a007c0290286 0x277a00cc6d3013a 0xc940c680eb06e6))) (q (q (w 0xbc04883310b92 0x64021877b0112 0x1ec028881d03aa 0x1401b806f01da) (w 0x5dc433855308a6 0x250c06a8175131e 0x3c0368029024e 0x1d54367809c8033)) (q (w 0x354007806d0032 0x21a007c1271286 0xac0f180150036 0xc400b40158006) (w 0x324c2448dea8033 0x3b403d881d0032 0x5dc2a9817300de 0x50c007801500da)))) (q (q (q (w 0x3e002802b0052 0x4dc0b9858d0399 0x4440028bb10236 0x28c0af4015801e) (w 0x2a640ad86a51c26 0x1eb43d287b51c2e 0x66002802b010e 0x1d1a00dc33302c9)) (q (w 0x682011c1ff0076 0x8c3de873f17d6 0x8e17f81670b62 0x6c01180170105) (w 0xac007805d05fe 0x704318801e8037 0x1ec00d805b02de 0x1740098019009a))) (q (q (w 0x25ec0bb85ed001e 0x540ba898f024e 0x131c28181ee8033 0x1e6c1ae83f1095e) (w 0xac00987910f26 0x3b407380928037 0x250c00d801900da 0x5dc09381730aa6)) (q (w 0x66007801500ba 0x1e943da80c50f5d 0xd3c038401b8f5a 0x174093897b0036) (w 0x3c00a80190006 0x2b5c01f40038056 0x14c0bb855300ce 0x1a62001c003001f))))))) (q (q (q (q (w 0x2b5c01f872312be 0x154c2f6802b1246 0x3a00ac05302ee 0x400a400f8002) (w 0x23400540038006 0x336c26c8e051c26 0x264043400b8026 0x79407884d6802b)) (q (w 0x70401340198026 0x640b8804b007a 0x4dc0028003004a 0x85c11880b48033) (w 0x5cc0bf801701a6 0xc01980870116 0xb40b940178032 0x66036827f0aa6))) (q (q (w 0x440194017802e 0xc04380170023 0x4041b78010802f 0x341ec83dd05ca) (w 0x21c00b83af07da 0xc03580f30056 0x2d2c003400d8026 0xd243a483130016)) (q (w 0x1cec3a282ff069e 0x25540bb8867010e 0x5cc2dc83b901ca 0x1e00c802b001a) (w 0x1d1a005c02b01c9 0x1cfc39d8745003a 0x2b9c1dc4017810e 0x1c005800d002e)))) (q (q (w 0x1c00a8032800f 0x403040078006 0x440294001800e 0x8412581c2800f) (w 0xb947308baf008a 0x4c00280690252 0x1c00180250056 0x2e001806b0002)) (q (w 0x604022824b1b25 0x4a400482e50c22 0xc009800500d2 0x2c000806b000e) (w 0xf0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h61 h79 h90 h95 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have good : Claims4 f s2084361 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1299 18),Z2541,Z3784⟩,⟨Z522,Z1504,Z2787,(R Z3930 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,Z3113,(R Z4022 u103 103)⟩,⟨Z1069,(R u98 Z2157 98),Z3525,Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨(R Z612 u68 68),Z1536,(R (R Z2907 u119 119) u128 128),Z3948⟩,⟨Z934,Z1872,Z3221,(R Z4039 u107 107)⟩,⟨(R u82 Z1121 82),Z2227,Z3582,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),Z1413,Z2682,Z3849⟩,⟨Z638,Z1643,(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z966,(R u98 Z1948 98),Z3318,Z4057⟩,⟨Z1212,(R (R Z2302 u47 47) u61 61),Z3635,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z443 65),Z1452,Z2733,Z3883⟩,⟨Z722,(R u98 (R u65 Z1692 65) 98),Z3003,Z4006⟩,⟨Z1032,Z2080,Z3452,Z4074⟩,⟨Z1251,Z2374,Z3722,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1355,(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨(R u15 Z530 15),Z1510,Z2794,Z3935⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1798 u103 103) u107 107),(R (R Z3120 u123 123) u128 128),Z4027⟩,⟨Z1075,(R u98 Z2163 98),Z3540,Z4099⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1397,(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨(R Z617 u68 68),Z1546,Z2912,Z3953⟩,⟨Z940,(R (R Z1899 u103 103) u109 109),(R (R Z3225 u125 125) u128 128),Z4044⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2265,Z3594,(R Z4117 u107 107)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1427,Z2693,Z3860⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1653 u95 95),Z2966,Z3990⟩,⟨(R u18 Z974 18),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3327,Z4061⟩,⟨Z1223,Z2337,Z3670,Z4142⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3891⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1730 98),(R Z3017 u90 90),Z4010⟩,⟨Z1039,(R (R Z2112 u107 107) u109 109),Z3464,Z4078⟩,⟨Z1273,(R u112 (R u111 Z2465 111) 112),Z3737,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3797⟩,⟨(R (R Z560 u79 79) u107 107),Z1516,Z2802,Z3939⟩,⟨(R u82 Z902 82),(R (R Z1850 u68 68) u104 104),Z3191,Z4031⟩,⟨(R u82 Z1103 82),Z2185,Z3560,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨(R u1 Z213 1),Z1401,Z2652,Z3833⟩,⟨(R u15 Z621 15),(R Z1552 u90 90),(R (R Z2934 u59 59) u61 61),Z3957⟩,⟨Z952,(R u40 (R u34 Z1906 34) 40),(R u63 Z3265 63),Z4048⟩,⟨Z1158,Z2269,Z3614,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z417 1),Z1437,Z2699,Z3868⟩,⟨(R (R Z692 u6 6) u16 16),(R (R Z1657 u95 95) u128 128),Z2972,(R Z3994 u103 103)⟩,⟨(R u82 Z1000 82),(R u40 (R u8 Z2027 8) 40),Z3335,Z4065⟩,⟨(R Z1231 u72 72),(R Z2350 u48 48),Z3688,Z4146⟩⟩,⟨⟨Z472,(R (R Z1495 u95 95) u125 125),Z2755,Z3922⟩,⟨Z815,(R u98 Z1736 98),Z3088,Z4014⟩,⟨Z1052,(R u34 Z2128 34),Z3489,(R Z4082 u107 107)⟩,⟨(R Z1282 u90 90),Z2499,Z3742,Z4162⟩⟩⟩,⟨⟨⟨Z88,Z1381,Z2610,Z3805⟩,⟨(R Z588 u16 16),Z1529,(R u40 Z2871 40),Z3944⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z1860,(R Z3199 u61 61),Z4035⟩,⟨(R u82 Z1113 82),(R (R Z2195 u47 47) u59 59),Z3577,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z1406,Z2678,Z3840⟩,⟨(R u15 Z631 15),(R (R Z1628 u24 24) u31 31),Z2948,Z3981⟩,⟨Z962,(R u40 (R u34 Z1917 34) 40),(R u63 Z3271 63),Z4052⟩,⟨(R (R Z1179 u95 95) u119 119),Z2285,Z3619,(R Z4126 u109 109)⟩⟩,⟨⟨Z429,(R Z1441 u90 90),(R (R Z2722 u55 55) u61 61),Z3879⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2991,(R Z3998 u109 109)⟩,⟨(R Z1021 u68 68),Z2067,Z3366,(R Z4069 u109 109)⟩,⟨Z1239,(R u112 Z2368 112),Z3716,Z4150⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z1500,Z2779,Z3926⟩,⟨(R (R Z824 u72 72) u79 79),(R u98 Z1742 98),(R Z3094 u59 59),Z4018⟩,⟨Z1059,(R u98 Z2148 98),Z3496,Z4089⟩,⟨(R u18 Z1290 18),Z2525,Z3765,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1303 18),(R u34 (R u18 Z2551 18) 34),Z3786⟩,⟨(R u15 Z524 15),Z1507,Z2788,Z3932⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,Z3117,(R Z4023 u107 107)⟩,⟨Z1070,(R u98 Z2158 98),Z3536,Z4096⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),Z2624,Z3816⟩,⟨(R Z613 u68 68),Z1540,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3949 u103 103)⟩,⟨Z935,Z1875,Z3222,(R Z4040 u109 109)⟩,⟨Z1129,Z2233,Z3589,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),Z1415,Z2690,Z3854⟩,⟨Z650,Z1644,(R Z2962 u123 123),Z3986⟩,⟨Z967,(R u98 Z1950 98),Z3323,Z4058⟩,⟨Z1213,Z2329,Z3639,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z446 65),Z1455,Z2736,Z3884⟩,⟨Z723,(R u98 (R u65 Z1694 65) 98),(R Z3013 u90 90),Z4007⟩,⟨Z1033,Z2086,Z3460,Z4075⟩,⟨Z1254,Z2375,Z3724,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨(R u15 Z531 15),Z1513,Z2795,Z3936⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),Z4028⟩,⟨Z1076,Z2166,Z3542,Z4100⟩⟩,⟨⟨Z194,Z1398,(R (R Z2645 u119 119) u123 123),Z3827⟩,⟨Z618,(R Z1547 u90 90),Z2922,Z3954⟩,⟨Z948,(R (R Z1900 u103 103) u109 109),(R (R Z3226 u125 125) u128 128),Z4045⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u112 Z2266 112),Z3595,(R Z4118 u107 107)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1428,Z2694,Z3861⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1654 u95 95) u128 128),Z2968,Z3991⟩,⟨(R u18 Z985 18),(R u40 Z2014 40),Z3328,Z4062⟩,⟨Z1226,Z2338,Z3683,Z4143⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),(R Z2751 u125 125),Z3918⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1731 98),Z3071,Z4011⟩,⟨Z1043,Z2117,Z3465,(R Z4079 u103 103)⟩,⟨Z1274,(R u112 (R u111 Z2468 111) 112),Z3738,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1369,Z2594,Z3799⟩,⟨(R (R Z564 u79 79) u107 107),Z1519,Z2804,Z3941⟩,⟨(R u82 Z906 82),Z1852,Z3193,Z4032⟩,⟨(R u82 Z1107 82),(R (R Z2191 u47 47) u59 59),Z3572,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),Z1402,Z2656,Z3835⟩,⟨(R u15 Z622 15),Z1606,(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨Z953,(R u34 Z1910 34),(R u63 Z3266 63),Z4049⟩,⟨Z1161,(R Z2273 u107 107),Z3616,(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z420 1),Z1438,Z2700,Z3873⟩,⟨(R (R Z693 u6 6) u16 16),(R Z1658 u128 128),Z2977,(R Z3995 u107 107)⟩,⟨(R u82 Z1007 82),(R (R u40 (R Z2032 u36 36) 40) u48 48),Z3337,Z4066⟩,⟨(R Z1234 u72 72),(R Z2351 u48 48),Z3690,Z4147⟩⟩,⟨⟨Z486,(R (R Z1496 u95 95) u125 125),Z2757,Z3923⟩,⟨(R u112 Z816 112),(R u98 Z1737 98),Z3091,Z4015⟩,⟨Z1053,(R u34 Z2131 34),Z3491,(R Z4083 u109 109)⟩,⟨(R Z1283 u90 90),Z2511,Z3745,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z595,Z1530,(R (R Z2881 u24 24) u55 55),Z3945⟩,⟨Z917,Z1866,(R Z3200 u61 61),Z4036⟩,⟨(R u82 Z1114 82),(R (R Z2196 u47 47) u59 59),Z3578,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1407,Z2679,Z3841⟩,⟨(R u15 Z632 15),(R (R Z1629 u16 16) u31 31),Z2958,Z3982⟩,⟨Z963,(R u98 Z1936 98),(R u63 Z3273 63),(R Z4053 u103 103)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3620,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1444 u90 90),(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),Z2992,Z4002⟩,⟨Z1023,Z2068,Z3405,Z4071⟩,⟨Z1242,(R u112 Z2369 112),Z3718,Z4151⟩⟩,⟨⟨Z512,Z1501,Z2781,Z3927⟩,⟨Z830,(R u98 (R Z1745 u66 66) 98),(R Z3096 u59 59),Z4019⟩,⟨Z1063,(R u98 Z2151 98),Z3505,Z4090⟩,⟨(R u18 Z1293 18),Z2537,Z3771,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨(R u15 Z525 15),Z1508,Z2789,Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1770 u36 36),(R (R Z3118 u123 123) u128 128),(R Z4024 u109 109)⟩,⟨Z1072,(R u98 Z2160 98),Z3538,Z4097⟩⟩,⟨⟨(R u65 Z129 65),Z1394,Z2630,Z3817⟩,⟨Z614,Z1541,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3950 u107 107)⟩,⟨Z936,Z1877,Z3223,Z4042⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R u112 Z2261 112),Z3591,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1425,Z2691,Z3858⟩,⟨Z652,Z1646,(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨Z970,(R Z1955 u104 104),Z3324,Z4059⟩,⟨Z1215,Z2335,Z3641,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u98 (R u65 Z1695 65) 98),(R Z3015 u90 90),Z4008⟩,⟨Z1037,Z2088,Z3462,Z4076⟩,⟨Z1256,(R Z2380 u109 109),Z3733,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z541,Z1514,Z2799,Z3937⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),(R Z3123 u128 128),Z4029⟩,⟨(R u18 Z1081 18),Z2172,Z3543,Z4101⟩⟩,⟨⟨(R u1 Z211 1),Z1399,(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨(R u15 Z619 15),(R Z1548 u90 90),Z2932,Z3955⟩,⟨Z950,(R (R Z1904 u103 103) u109 109),(R (R Z3227 u125 125) u128 128),Z4046⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u112 Z2267 112),Z3596,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z414 1),Z1429,Z2696,Z3864⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1655 u95 95) u128 128),Z2969,Z3992⟩,⟨(R u82 Z997 82),(R u40 (R u8 Z2015 8) 40),Z3331,Z4063⟩,⟨(R Z1229 u72 72),Z2339,Z3684,Z4144⟩⟩,⟨⟨Z455,Z1478,(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1732 98),Z3085,Z4012⟩,⟨Z1046,(R u34 Z2122 34),Z3467,(R Z4080 u103 103)⟩,⟨Z1277,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3739,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1370,Z2597,Z3800⟩,⟨Z565,Z1520,Z2805,Z3942⟩,⟨(R u82 Z909 82),Z1854,Z3197,Z4033⟩,⟨(R u82 Z1108 82),(R Z2192 u47 47),Z3574,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),Z1403,(R Z2670 u36 36),Z3837⟩,⟨Z628,Z1619,(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨Z960,(R u34 Z1911 34),(R u63 Z3268 63),Z4050⟩,⟨Z1167,Z2281,Z3617,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z421 1),Z1439,Z2707,Z3874⟩,⟨(R (R Z695 u6 6) u16 16),Z1659,Z2978,(R Z3996 u107 107)⟩,⟨(R u82 Z1009 82),Z2064,Z3339,(R Z4067 u103 103)⟩,⟨Z1235,(R Z2355 u48 48),Z3697,Z4148⟩⟩,⟨⟨Z498,(R (R Z1497 u95 95) u125 125),Z2762,Z3924⟩,⟨(R u112 Z819 112),(R u98 Z1739 98),(R Z3092 u59 59),Z4016⟩,⟨Z1057,(R u34 Z2134 34),Z3493,(R Z4084 u109 109)⟩,⟨(R Z1285 u90 90),Z2512,Z3756,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨Z604,Z1534,Z2898,Z3946⟩,⟨Z922,Z1867,(R Z3201 u61 61),Z4037⟩,⟨(R u82 Z1115 82),Z2223,Z3579,(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1411,Z2680,Z3842⟩,⟨(R u15 Z633 15),(R (R (R Z1630 u16 16) u24 24) u31 31),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z964,(R u98 Z1937 98),(R Z3290 u48 48),(R Z4054 u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3632,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1446 u90 90),(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),Z2994,Z4003⟩,⟨Z1025,Z2076,Z3439,Z4072⟩,⟨Z1247,(R u112 Z2370 112),Z3719,Z4152⟩⟩,⟨⟨(R u15 Z518 15),Z1502,Z2782,(R Z3928 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z3111,Z4020⟩,⟨Z1064,(R u98 Z2152 98),Z3521,Z4092⟩,⟨(R u18 Z1296 18),Z2538,Z3773,(R u18 Z1296 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1343,(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨(R u15 Z529 15),Z1509,Z2793,Z3934⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1794 u103 103) u107 107),(R (R Z3119 u123 123) u128 128),Z4026⟩,⟨Z1074,(R u98 Z2161 98),Z3539,Z4098⟩⟩,⟨⟨(R u65 Z130 65),Z1395,(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨(R Z616 u68 68),Z1542,(R (R Z2911 u104 104) u128 128),(R Z3951 u109 109)⟩,⟨Z938,Z1888,(R (R Z3224 u125 125) u128 128),Z4043⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u112 Z2262 112),Z3593,(R Z4116 u107 107)⟩⟩,⟨⟨Z293,Z1426,Z2692,Z3859⟩,⟨(R (R Z666 u79 79) u109 109),Z1649,Z2965,Z3988⟩,⟨(R u18 Z972 18),(R u40 Z1959 40),Z3325,Z4060⟩,⟨Z1217,Z2336,Z3642,Z4141⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z3016 u90 90),Z4009⟩,⟨Z1038,Z2100,Z3463,Z4077⟩,⟨Z1260,(R u112 (R u111 Z2462 111) 112),Z3735,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3795⟩,⟨Z546,Z1515,Z2800,Z3938⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z3177,Z4030⟩,⟨(R u18 Z1083 18),Z2174,Z3559,Z4102⟩⟩,⟨⟨(R u1 Z212 1),Z1400,Z2647,Z3830⟩,⟨(R u15 Z620 15),(R Z1551 u90 90),(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨Z951,Z1905,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4047⟩,⟨Z1156,(R u112 Z2268 112),Z3613,(R Z4120 u107 107)⟩⟩,⟨⟨(R u1 Z415 1),Z1430,Z2697,Z3866⟩,⟨Z671,(R (R Z1656 u95 95) u128 128),Z2971,(R Z3993 u103 103)⟩,⟨(R u82 Z998 82),(R u40 (R u8 Z2021 8) 40),Z3333,Z4064⟩,⟨Z1230,Z2348,Z3686,Z4145⟩⟩,⟨⟨Z460,Z1490,Z2753,Z3921⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 Z1735 98),Z3086,Z4013⟩,⟨Z1051,(R u34 Z2125 34),Z3488,(R Z4081 u107 107)⟩,⟨Z1280,Z2488,Z3741,Z4161⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1375,Z2598,Z3803⟩,⟨Z575,Z1528,Z2859,Z3943⟩,⟨(R u82 Z912 82),Z1855,(R Z3198 u61 61),Z4034⟩,⟨(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3575,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z1404,(R Z2673 u36 36),Z3839⟩,⟨(R u15 Z630 15),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2947,Z3960⟩,⟨Z961,(R u40 (R u34 Z1916 34) 40),(R u63 Z3269 63),Z4051⟩,⟨(R (R Z1177 u95 95) u119 119),Z2283,Z3618,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z426 1),Z1440,(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨Z716,(R u34 (R u1 Z1663 1) 34),Z2990,(R Z3997 u109 109)⟩,⟨(R u82 Z1011 82),Z2065,Z3341,(R Z4068 u107 107)⟩,⟨Z1236,(R u112 Z2367 112),Z3703,Z4149⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R (R Z1499 u95 95) u125 125),Z2768,Z3925⟩,⟨(R u112 Z822 112),(R u98 Z1740 98),(R Z3093 u59 59),Z4017⟩,⟨Z1058,(R u98 Z2145 98),Z3495,Z4088⟩,⟨(R Z1286 u90 90),Z2513,Z3763,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1391 u123 123),(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z607,Z1535,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3947⟩,⟨Z924,Z1868,Z3220,(R Z4038 u103 103)⟩,⟨(R u82 Z1120 82),Z2226,Z3581,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z1412,Z2681,Z3847⟩,⟨(R u15 Z634 15),(R (R (R Z1631 u16 16) u24 24) u31 31),(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨Z965,(R u98 Z1938 98),Z3317,(R Z4055 u109 109)⟩,⟨Z1210,(R (R Z2300 u47 47) u61 61),Z3633,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z441 65),Z1447,Z2732,Z3882⟩,⟨Z721,(R u98 (R u65 Z1689 65) 98),Z2997,Z4005⟩,⟨Z1027,Z2077,Z3451,Z4073⟩,⟨Z1248,(R u112 Z2371 112),Z3721,Z4153⟩⟩,⟨⟨(R u15 Z519 15),Z1503,Z2783,(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,Z3112,Z4021⟩,⟨Z1065,(R u98 Z2154 98),Z3524,Z4094⟩,⟨(R u18 Z1297 18),Z2539,Z3774,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
