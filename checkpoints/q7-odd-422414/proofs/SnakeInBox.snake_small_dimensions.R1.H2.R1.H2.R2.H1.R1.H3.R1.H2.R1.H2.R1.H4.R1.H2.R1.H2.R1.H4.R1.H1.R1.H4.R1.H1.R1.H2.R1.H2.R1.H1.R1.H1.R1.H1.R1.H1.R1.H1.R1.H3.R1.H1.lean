import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2082677 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10469810204) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913990596238000266) (lf 120410282221707) (lf 13577380161131920359472)) (node (node (lf 113811198697611) (lf 131953610063926) (lf 113811198697611) (lf 113811198697611)) (lf 63225610002451) (lf 133605092925651) (lf 8658034753)) (node (node (lf 5972893719) (lf 15435874400) (lf 5972893719) (lf 5972893719)) (lf 101717107974297) (lf 51133398278171) (lf 3178821)) (node (lf 6509797401) (lf 12953551024) (lf 128108608643239) (lf 3252619))) (node (node (node (lf 11208351879) (lf 14630469662) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 14832771277) (lf 134706483716307)) (node (node (lf 1204243) (lf 113262583201856) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 14295916693) (lf 3383707)) (node (node (lf 32437539397643) (lf 131957099724906) (lf 32437539397643) (lf 32437539397643)) (lf 33539064422427) (lf 1810525) (lf 3293523)) (node (lf 1417379) (lf 1630279) (lf 136905372803303) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 1335363) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 14027448463) (lf 136905641320629)) (node (node (lf 117108257235091) (lf 15704342595) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 119311441748119) (lf 3309861)) (node (lf 120409073868947) (lf 33539064438813) (lf 70925010313305) (lf 3514795)) (node (lf 127005875364007) (lf 127007486173319) (lf 130307900334283) (lf 85772107743256))) (node (node (node (lf 1171471) (lf 105564793733166) (lf 1171471) (lf 1171471)) (lf 132503030849709) (lf 132505178595473) (lf 136904835801273)) (node (node (lf 47832446984199) (lf 15369683030) (lf 47832446984199) (lf 47832446984199)) (lf 100617260679318) (lf 66526426882073) (lf 3473719)) (node (lf 2080595991) (lf 12953559197) (lf 827491) (lf 3178861)) (node (lf 58827831894059) (lf 15638143177) (lf 132507057873069) (lf 128653061865496)))) (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 981897982156300426) (lf 132506990739664)) (node (node (lf 927837190347636870) (lf 113262180548666) (lf 927837190347636870) (lf 927837190347636870)) (lf 102816485367955) (lf 133605092909203) (lf 3162371)) (node (node (lf 101715094446217) (lf 16643981408) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 1558296054712647706) (lf 3162439)) (node (lf 6509764625) (lf 614467) (lf 127558852821158) (lf 3473785))) (node (node (node (lf 13356032135) (lf 15435874334) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 14832738445) (lf 134156727894226)) (node (node (lf 5570256915) (lf 12885729344) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 16443482325) (lf 3277079)) (node (node (lf 32437673615371) (lf 136355548954736) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272302936090) (lf 14832853205) (lf 3473751)) (node (lf 1876149) (lf 56630687948871) (lf 1117024664621465828) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 53331750412365) (lf 16712114357)) (node (node (lf 954862087519248530) (lf 119860592590926) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828646) (lf 14430134471) (lf 3326251)) (node (lf 981886983818403986) (lf 106115557187757) (lf 8657838161) (lf 3342691)) (node (lf 1035927981531652258) (lf 1035945575462789254) (lf 129758144512202) (lf 95667712540696))) (node (node (node (lf 25840603750411) (lf 136351119769646) (lf 25840603750411) (lf 25840603750411)) (lf 106114751766673) (lf 941365585509941392) (lf 136904768684216)) (node (node (lf 118207768879251) (lf 133055269191766) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136309) (lf 66526963769369) (lf 3277113)) (node (lf 1288046537603203086) (lf 1581121) (lf 1876195) (lf 3285391)) (node (lf 102816082665643) (lf 1663051) (lf 16175177933) (lf 10469228572)))) (node (node (node (node (lf 1105927) (lf 1335326) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 114910844559501) (lf 12483076154) (lf 114910844559501) (lf 114910844559501)) (lf 133603213631667) (lf 1089990970819895442) (lf 3260675)) (node (node (lf 972878684850667668) (lf 16241279077) (lf 972878684850667668) (lf 972878684850667668)) (lf 136902151184537) (lf 14832853195) (lf 3342667)) (node (lf 352291) (lf 11953940565911115726914) (lf 66528037642343) (lf 3359103))) (node (node (node (lf 110511187435657) (lf 16643981342) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899417102) (lf 1504246261309063238) (lf 133605831098546)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 1761367) (lf 3440927)) (node (lf 50031738707979) (lf 103366643826858) (lf 14832853149) (lf 3440987)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 1925227) (lf 117657408552976))) (node (node (node (lf 13624500363) (lf 1335392) (lf 13624500363) (lf 13624500363)) (lf 35737416622121) (lf 62127843434513) (lf 2039929)) (node (node (lf 47830836387863) (lf 126457662455886) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 972895731106496662) (lf 3457327)) (node (lf 121506572230797) (lf 12685107381) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 7046766631) (lf 7047094345) (lf 129207784521898) (lf 10201096216))) (node (node (node (lf 43433863536647) (lf 113261912113206) (lf 43433863536647) (lf 43433863536647)) (lf 1080969475564880044) (lf 63227757764691) (lf 16376496348)) (node (node (lf 118209782145171) (lf 15369715802) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 119311441666201) (lf 3506491)) (node (lf 6509813789) (lf 4362543153) (lf 1892455) (lf 3482023)) (node (lf 129205167038635) (lf 58829979639883) (lf 8855504637150434525356) (lf 100066027552796)))) (node (node (node (node (lf 4764917767) (lf 12885426206) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 7315628109) (lf 1666395641519816786)) (node (node (lf 7674638247921714299016) (lf 131953878499386) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929061901273753084066) (lf 7852466261) (lf 3449251)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 1116998273120764056) (lf 14698569931) (lf 3457359)) (node (lf 1400995) (lf 1745101) (lf 66528037642313) (lf 3473791))) (node (node (node (lf 2885902347) (lf 12482723875) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 14027448523) (lf 13724904574675183108148)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 1540279456911474710) (lf 3178789)) (node (lf 120407060603027) (lf 1548349) (lf 1794263) (lf 3318163)) (node (lf 56628003266567) (lf 127008023060679) (lf 1630362445917470794) (lf 128652524994576))) (node (node (node (lf 112710479126669) (lf 15704809578) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688721) (lf 132505178595533) (lf 13872528070710125068344)) (node (node (lf 47832446984211) (lf 136353267253326) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 53332287348809) (lf 3309873)) (node (lf 990895282651873428) (lf 106115557138589) (lf 1053968771944571042) (lf 3441003)) (node (lf 1400875) (lf 13490512009) (lf 13429720636300764741676) (lf 10201333784))) (node (node (node (lf 113809185431691) (lf 12214640694) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 63227757748243) (lf 134156258083004)) (node (node (lf 963870386017198226) (lf 133055537627226) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524816023593) (lf 1117012018962530504) (lf 3350935)) (node (lf 4362330129) (lf 106115557171377) (lf 1612345848116297766) (lf 3539315)) (node (lf 129204361715851) (lf 99740291179273090748661770) (lf 70926084186193) (lf 113260167282716))))) (node (node (node (node (node (lf 1138823) (lf 15369207836) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 129207314800843) (lf 132507057856721)) (node (node (lf 113811198697607) (lf 133053121708086) (lf 113811198697607) (lf 113811198697607)) (lf 102816619602099) (lf 133605361361107) (lf 8657969249)) (node (node (lf 5973155865) (lf 15704342624) (lf 5973155865) (lf 5973155865)) (lf 136901614297269) (lf 51133398212635) (lf 3227973)) (node (lf 4362313745) (lf 12953518256) (lf 128108608413863) (lf 3375481))) (node (node (node (lf 13355835527) (lf 786462) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 15906513101) (lf 134706483716275)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 14832836821) (lf 3211535)) (node (node (lf 50031738724379) (lf 133056611369066) (lf 50031738724379) (lf 50031738724379)) (lf 32439015923739) (lf 53332555817045) (lf 3342675)) (node (lf 1482915) (lf 47834058006599) (lf 132506789404873) (lf 9663922192))) (node (node (node (lf 11476770955) (lf 13825064995) (lf 11476770955) (lf 11476770955)) (lf 96768768688270) (lf 13893197967) (lf 16443662549)) (node (node (lf 99516339658901) (lf 16107044931) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796967) (lf 14564384967) (lf 3326245)) (node (lf 120409073868939) (lf 11658617006051033448476) (lf 6510321753) (lf 3162467)) (node (lf 127005338427527) (lf 127008023044231) (lf 130307900334251) (lf 10200793112))) (node (node (node (lf 25840603766799) (lf 117659421818926) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783057) (lf 132505178579089) (lf 136905574121688)) (node (node (lf 84023517438318590189256710) (lf 126458199326806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1515577) (lf 66526963769429) (lf 3506487)) (node (lf 2080595983) (lf 12685058205) (lf 860261) (lf 3244397)) (node (lf 58827026554891) (lf 14564270217) (lf 15906726093) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 133051376877596) (lf 1335435) (lf 1335435)) (lf 4094042157) (lf 1053955576194228362) (lf 132506990739632)) (node (node (lf 97316511015053) (lf 117660227125306) (lf 97316511015053) (lf 97316511015053)) (lf 133603213615283) (lf 133605361344659) (lf 3187075)) (node (node (lf 119307280490633) (lf 15436914790) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703129) (lf 1558296054712582170) (lf 3211591)) (node (lf 6510092313) (lf 680003) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 15704342558) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189316623) (lf 15906480269) (lf 134156727894194)) (node (node (lf 10134659219) (lf 15369502784) (lf 10134659219) (lf 10134659219)) (lf 7852236853) (lf 14832803989) (lf 3293463)) (node (node (lf 50029859659787) (lf 136355683172466) (lf 50029859659787) (lf 50029859659787)) (lf 1414162721943142426) (lf 121510733455517) (lf 3490135)) (node (lf 125356406571170) (lf 47834057990151) (lf 1080992019110461640) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 14630469667) (lf 13624270987) (lf 13624270987)) (lf 35737416622125) (lf 53331750412361) (lf 136905641074869)) (node (node (lf 1237015) (lf 13825212494) (lf 1237015) (lf 1237015)) (lf 1396146674501828630) (lf 14430134423) (lf 3359023)) (node (lf 981886983818403978) (lf 106115557187741) (lf 12987084341976316444752) (lf 3424615)) (node (lf 1035923583015338118) (lf 1646665) (lf 129758144512170) (lf 100065759117336))) (node (node (node (lf 43432789794827) (lf 102266795671606) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607917) (lf 1080978823225868432) (lf 16443613405)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558569) (lf 136903762043093) (lf 3391803)) (node (lf 2080612377) (lf 4362575929) (lf 1908965) (lf 3375473)) (node (lf 96218878664843) (lf 50033081294923) (lf 16175177901) (lf 10469269532)))) (node (node (node (node (lf 1543626759) (lf 11677319198) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 6241755211) (lf 1990771)) (node (node (lf 114910844559497) (lf 15369453626) (lf 114910844559497) (lf 114910844559497)) (lf 133602945163411) (lf 1089990970954113170) (lf 3293443)) (node (node (lf 7969822186296669536392) (lf 16242221170) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845495992472) (lf 14832853147) (lf 3359055)) (node (lf 417827) (lf 1679561) (lf 62129454243913) (lf 3383707))) (node (node (node (lf 1138699) (lf 11678277678) (lf 1138699) (lf 1138699)) (lf 1360113478899384334) (lf 1504246261309063182) (lf 2007157)) (node (node (lf 12013723795) (lf 133053792796736) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 48934106587159) (lf 3473695)) (node (lf 85231410240267290920763402) (lf 103366643826842) (lf 14832803997) (lf 3473755)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 59930565173323) (lf 119856431841296))) (node (node (node (lf 7453250302387237781643) (lf 1335397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688745) (lf 62128917192781) (lf 66528305946681)) (node (node (lf 47832447000599) (lf 128656685744206) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 1777753) (lf 3506479)) (node (lf 121506572181645) (lf 103916399599773) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 3825606697) (lf 14027399367) (lf 1941613) (lf 113259898847256))) (node (node (node (lf 43433863667727) (lf 117659958689846) (lf 43433863667727) (lf 43433863667727)) (lf 1080961229026328720) (lf 63228026200147) (lf 16376496316)) (node (node (lf 118209782145159) (lf 126458467762266) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136297) (lf 136903762043033) (lf 3522875)) (node (lf 2080579601) (lf 8657575993) (lf 57731273482279) (lf 3391859)) (node (lf 129204227498123) (lf 50033081278475) (lf 1974385) (lf 102265050841116)))) (node (node (node (node (lf 9597689991) (lf 548894) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 14027432139) (lf 1666395641519816754)) (node (node (lf 936845489248256140) (lf 133053390143546) (lf 936845489248256140) (lf 936845489248256140)) (lf 8929043885775664726162) (lf 14564368595) (lf 3482023)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 14698569883) (lf 3490127)) (node (lf 1466531) (lf 1876173) (lf 66528037642281) (lf 3506559))) (node (node (node (lf 5033385995) (lf 12483584058) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 114912858300559) (lf 13724918087123332661300)) (node (node (lf 14161436819) (lf 14630469699) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 1540279456911376406) (lf 3195173)) (node (lf 102814874558603) (lf 35738222026805) (lf 1794255) (lf 3375457)) (node (lf 56628540137479) (lf 118210990497927) (lf 1630362445917470762) (lf 131951059927056))) (node (node (node (lf 112711552966797) (lf 16107462768) (lf 112711552966797) (lf 112711552966797)) (lf 91882494649641645356941328) (lf 114912858316945) (lf 13872528070709319761976)) (node (node (lf 30238650327047) (lf 119861129461846) (lf 30238650327047) (lf 30238650327047)) (lf 101167352135846) (lf 66526963769431) (lf 3359031)) (node (lf 990895282651873420) (lf 12953559221) (lf 1089997568963535010) (lf 3457387)) (node (lf 32438747504683) (lf 14564335817) (lf 13429734148748914294828) (lf 10201374744))) (node (node (node (lf 96216999387271) (lf 15369420854) (lf 96216999387271) (lf 96216999387271)) (lf 63225610018867) (lf 63228026183699) (lf 3129472)) (node (node (lf 963870386017198214) (lf 136354072559706) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524816023577) (lf 977398781112287384) (lf 3375425)) (node (lf 6509813777) (lf 106115490054320) (lf 1612345848116068390) (lf 3277173)) (node (lf 129205167022219) (lf 129206509478091) (lf 13577380161132188991568) (lf 117658213859356))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 129206509461643) (lf 132507057856689)) (node (node (lf 783705509597364358) (lf 136351656640566) (lf 783705509597364358) (lf 783705509597364358)) (lf 100617462112403) (lf 133604958691475) (lf 8657969217)) (node (node (lf 101715094462613) (lf 16107044960) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719513) (lf 50033349713947) (lf 3293509)) (node (lf 6509797393) (lf 106115490054320) (lf 127008828350631) (lf 3424633))) (node (node (node (lf 11208417415) (lf 827422) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488486540) (lf 14027432077) (lf 134706483585203)) (node (node (lf 5570224147) (lf 119859653066816) (lf 5570224147) (lf 5570224147)) (lf 7852171315) (lf 16443449557) (lf 3326223)) (node (node (lf 32437673615379) (lf 136355146301546) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001642) (lf 53332555817037) (lf 3408215)) (node (lf 1482925) (lf 56630151028807) (lf 136904835915977) (lf 10939924496))) (node (node (node (lf 13624254603) (lf 13825761358) (lf 13624254603) (lf 13624254603)) (lf 96768768655502) (lf 936862535504150670) (lf 16443662517)) (node (node (lf 117108525703317) (lf 16643981379) (lf 117108525703317) (lf 117108525703317)) (lf 31339772698647) (lf 14564384919) (lf 3211559)) (node (lf 837755303000948874) (lf 11658630518499183001628) (lf 6510288977) (lf 3260771)) (node (lf 127005875298439) (lf 963883583378350214) (lf 130307900137643) (lf 10200834072))) (node (node (node (lf 43432789811215) (lf 11677728814) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607919) (lf 132505178546321) (lf 136905574121656)) (node (node (lf 84023517546404981246148614) (lf 128657222615126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 35737953558581) (lf 66526426865689) (lf 3522871)) (node (lf 2080563215) (lf 12684992669) (lf 893029) (lf 3309933)) (node (lf 58827831861259) (lf 15638012041) (lf 15906726061) (lf 133051108442136)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 1053962173263995018) (lf 132506990543024)) (node (node (lf 97316511015049) (lf 119859250413626) (lf 97316511015049) (lf 97316511015049)) (lf 133602810945683) (lf 981902380739747986) (lf 3195139)) (node (node (lf 828746454143238280) (lf 15705350250) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184565) (lf 1558295504352788506) (lf 3342663)) (node (lf 6510092305) (lf 811075) (lf 127008761233574) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 16107044894) (lf 84122371432583) (lf 84122371432583)) (lf 25841409253391) (lf 1695823) (lf 134156727763122)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 16443416725) (lf 3244315)) (node (lf 50031738740763) (lf 103916399648939) (lf 14832853197) (lf 3539287)) (node (lf 1368103) (lf 56630687883271) (lf 1117020816129425608) (lf 105562780467216))) (node (node (node (lf 11476885643) (lf 14631067738) (lf 11476885643) (lf 11476885643)) (lf 26941189365777) (lf 62128917192783) (lf 16443416757)) (node (node (lf 30238247673875) (lf 13825253454) (lf 30238247673875) (lf 30238247673875)) (lf 1396146674501730326) (lf 118211661586583) (lf 3408175)) (node (lf 981886983751221386) (lf 12953559227) (lf 1859683) (lf 3457383)) (node (lf 1035927981061849222) (lf 5436416071) (lf 129758144315562) (lf 102264782405656))) (node (node (node (lf 43433863536651) (lf 105565330604086) (lf 43433863536651) (lf 43433863536651)) (lf 132503030833297) (lf 1728595) (lf 16443613373)) (node (node (lf 118207768879239) (lf 14630518874) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558553) (lf 119311441764505) (lf 3440955)) (node (lf 2080612369) (lf 4362575921) (lf 1941733) (lf 3441009)) (node (lf 129204361732267) (lf 58829174317131) (lf 132507057627309) (lf 10940022812)))) (node (node (node (node (lf 4764852231) (lf 12214255646) (lf 4764852231) (lf 4764852231)) (lf 11611234445) (lf 7315497035) (lf 64329148424243)) (node (node (lf 792713258540826760) (lf 126456320278586) (lf 792713258540826760) (lf 792713258540826760)) (lf 133603213598867) (lf 6241820755) (lf 3326211)) (node (node (lf 972878684850667656) (lf 16643981413) (lf 972878684850667656) (lf 972878684850667656)) (lf 1116998273120780468) (lf 121510733439179) (lf 3408207)) (node (lf 811043) (lf 1745097) (lf 62129454243881) (lf 3408255))) (node (node (node (lf 2885804043) (lf 12214255651) (lf 2885804043) (lf 2885804043)) (lf 1360112928808026126) (lf 1504246261309030414) (lf 66528306159701)) (node (node (lf 14161207443) (lf 136352327729216) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 48934106488855) (lf 3490079)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 14832738461) (lf 3490139)) (node (lf 30239724199943) (lf 127007486189767) (lf 59930564976683) (lf 9664462864))) (node (node (node (lf 86321394720907) (lf 15435874339) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622097) (lf 62128917192777) (lf 13872528070710125199448)) (node (node (lf 30238650327059) (lf 131955220676686) (lf 30238650327059) (lf 30238650327059)) (lf 101717107859607) (lf 53332287348821) (lf 3522863)) (node (lf 846763051944411276) (lf 12685107373) (lf 106994141370980030466244642) (lf 3342697)) (node (lf 7046832169) (lf 14564270279) (lf 62129722712141) (lf 117657945423896))) (node (node (node (lf 81605370651179753903570950) (lf 119858981978166) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1080969475564863632) (lf 63228026216531) (lf 16376365244)) (node (node (lf 819738705199775878) (lf 128657491050586) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279136281) (lf 136903762026649) (lf 3277117)) (node (lf 4362330137) (lf 8657575985) (lf 57731273252903) (lf 3424627)) (node (lf 102816082649227) (lf 58829174300683) (lf 70926084186217) (lf 105563585773596)))) (node (node (node (node (lf 11208302727) (lf 13825064990) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 14832738507) (lf 1666395641519685682)) (node (node (lf 936845489248256136) (lf 136351925076026) (lf 936845489248256136) (lf 936845489248256136)) (lf 8929061900174174208146) (lf 14832804051) (lf 3514795)) (node (node (lf 50029859676187) (lf 133056342933606) (lf 50029859676187) (lf 50029859676187)) (lf 33539064487979) (lf 14698504347) (lf 3539279)) (node (lf 1859747) (lf 1876181) (lf 108807751456828358694338600) (lf 3539327))) (node (node (node (lf 5033517067) (lf 12885426211) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 14027448519) (lf 16712114419)) (node (node (lf 7748434236364146507923) (lf 786499) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154581) (lf 1540278906820018198) (lf 3227941)) (node (lf 120407060603019) (lf 35738222026797) (lf 1761487) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 127007083520135) (lf 1630362445917274154) (lf 133050571571216))) (node (node (node (lf 918828891648401546) (lf 16241680498) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783085) (lf 132505178595529) (lf 136905641238745)) (node (node (lf 47830836371463) (lf 14362083414) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135830) (lf 53332287348761) (lf 3408183)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 1089999767986790562) (lf 3506539)) (node (lf 58827026571307) (lf 15638077641) (lf 16175177963) (lf 15369175064))) (node (node (node (lf 113809185431687) (lf 126456051843126) (lf 113809185431687) (lf 113809185431687)) (lf 32439284424723) (lf 102157552558725185994768402) (lf 8658034801)) (node (node (lf 963870385950048390) (lf 827488) (lf 963870385950048390) (lf 963870385950048390)) (lf 94300641436780481642561560) (lf 1117012018828214424) (lf 3522881)) (node (lf 6510092319) (lf 106115490054320) (lf 1612345298024710182) (lf 3309941)) (node (lf 6862972516324592599178) (lf 113813212455051) (lf 13577380161132188991536) (lf 119857237147676))))) (node (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 129207314768011) (lf 132506789224625)) (node (node (lf 927820697673220230) (lf 105565599039546) (lf 927820697673220230) (lf 927820697673220230)) (lf 133602945179827) (lf 133605361377491) (lf 8657838145)) (node (node (lf 101715094462601) (lf 16241279072) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184567) (lf 1558296054712647754) (lf 3342661)) (node (lf 6510092317) (lf 581699) (lf 127558852821190) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1875998) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 15906611405) (lf 133605898215603)) (node (node (lf 3422773267) (lf 12885688384) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 14564368533) (lf 3211543)) (node (node (lf 50029859659795) (lf 133057014022256) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272303001626) (lf 53332555816989) (lf 3424599)) (node (lf 1876141) (lf 56630687899719) (lf 136905372803273) (lf 95667175669776))) (node (node (node (lf 10403045515) (lf 14362001443) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 1712209) (lf 16712114389)) (node (node (lf 954862087250813074) (lf 117661569302606) (lf 954862087250813074) (lf 954862087250813074)) (lf 30239992635415) (lf 119311441649815) (lf 3260711)) (node (lf 981870491076804746) (lf 106115557187765) (lf 8657838169) (lf 3309923)) (node (lf 819750800901554310) (lf 1035941177416278150) (lf 129207851638955) (lf 10939990040))) (node (node (node (lf 43433863553039) (lf 15369355310) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849681) (lf 1080978823360118984) (lf 136905573990584)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 31339772813337) (lf 66526963769417) (lf 3211577)) (node (lf 17044242358287) (lf 7084401006900703232156) (lf 958565) (lf 3342701)) (node (lf 90068884478223274941366282) (lf 8560262142083443769480) (lf 130307900154029) (lf 136349643374616)))) (node (node (node (node (lf 89070240874630) (lf 286750) (lf 89070240874630) (lf 89070240874630)) (lf 7315365933) (lf 1679437) (lf 132506722107568)) (node (node (lf 97316510998665) (lf 12483035194) (lf 97316510998665) (lf 97316510998665)) (lf 102816619585683) (lf 1089988771796639890) (lf 3227907)) (node (node (lf 972861642219094152) (lf 16108003440) (lf 972861642219094152) (lf 972861642219094152)) (lf 136901614280857) (lf 14832853203) (lf 3162443)) (node (lf 319523) (lf 696393) (lf 1908841) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 16241279006) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417126) (lf 44535523139655) (lf 1099011914909499570)) (node (node (lf 12013707411) (lf 128655746220096) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 9003002018649834406036) (lf 3408159)) (node (lf 50031738707987) (lf 102816351084699) (lf 121510733389981) (lf 3391835)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 1117024664621449416) (lf 113259361976336))) (node (node (node (lf 13624369291) (lf 786467) (lf 13624369291) (lf 13624369291)) (lf 62125695688749) (lf 53331750412305) (lf 9150688575524852891828)) (node (node (lf 30238650343447) (lf 15369617486) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 14430036119) (lf 3440943)) (node (lf 121506572230805) (lf 103916399665309) (lf 63229100089443) (lf 3506535)) (node (lf 3825541159) (lf 7047028807) (lf 1062978719843958954) (lf 105563317338136))) (node (node (node (lf 25840603750407) (lf 12214362166) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607889) (lf 50033618231379) (lf 16443482301)) (node (node (lf 118209782161559) (lf 14630559834) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 136903762043081) (lf 3473723)) (node (lf 4362330141) (lf 8657575997) (lf 2007269) (lf 3457393)) (node (lf 102815948431499) (lf 58829979623499) (lf 15906480301) (lf 95667980976156)))) (node (node (node (node (lf 2617434119) (lf 12482723870) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 7315529805) (lf 63228563054643)) (node (node (lf 936828446616682632) (lf 128655343566906) (lf 936828446616682632) (lf 936828446616682632)) (lf 6863008549520194945170) (lf 7852433491) (lf 3350935)) (node (node (lf 972878684850651272) (lf 16644874360) (lf 972878684850651272) (lf 972878684850651272)) (lf 1116994424628740248) (lf 121510733439131) (lf 3440975)) (node (lf 1368227) (lf 1876169) (lf 66527500754985) (lf 3441023))) (node (node (node (lf 5033287691) (lf 12215148598) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 1504245711217672206) (lf 66528306159669)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 1540279456911474758) (lf 3522847)) (node (lf 102814874558611) (lf 102816283967642) (lf 995415378645057692) (lf 3539291)) (node (lf 56628540203047) (lf 113812943986823) (lf 58830516477995) (lf 15369109520))) (node (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 62128917192721) (lf 13872528070710125199416)) (node (node (lf 47830836371475) (lf 133054732320846) (lf 47830836371475) (lf 47830836371475)) (lf 100617327796375) (lf 66526426882133) (lf 3178801)) (node (lf 990878240020267148) (lf 12685107357) (lf 133606435250403) (lf 3391851)) (node (lf 7046897705) (lf 15638012103) (lf 62129722712109) (lf 119856968712216))) (node (node (node (lf 96216999387275) (lf 12214599734) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 50033618214931) (lf 15839494332)) (node (node (lf 963853893275631750) (lf 131956025983066) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524816023605) (lf 136903761928345) (lf 3309885)) (node (lf 6509813785) (lf 11806492703664571351088) (lf 1612345848116297798) (lf 3506547)) (node (lf 129205167055019) (lf 58829979607051) (lf 62129722695729) (lf 10469531676)))) (node (node (node (node (lf 10134610055) (lf 14362001438) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 15906480331) (lf 1666395090623021106)) (node (node (lf 936845489248239752) (lf 12885450816) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 16443416787) (lf 3547567)) (node (node (lf 32437539397651) (lf 136354877866086) (lf 32437539397651) (lf 32437539397651)) (lf 33539064487963) (lf 990912328639266970) (lf 3162451)) (node (lf 10773348927599370633250) (lf 125358554317000) (lf 108807751488355205353373736) (lf 83572547584016))) (node (node (node (lf 9597722763) (lf 12886237248) (lf 9597722763) (lf 9597722763)) (lf 792729753094504590) (lf 114912858267791) (lf 136905641320661)) (node (node (lf 86321931657363) (lf 1876035) (lf 86321931657363) (lf 86321931657363)) (lf 9002857885867424759956) (lf 14564384979) (lf 3260709)) (node (lf 120409073885339) (lf 33539064504349) (lf 14631485646) (lf 3490145)) (node (lf 100617059360903) (lf 127008023109831) (lf 1630361895557480490) (lf 136349106503696))) (node (node (node (lf 918828892453707914) (lf 16644333688) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524526737) (lf 114912858284177) (lf 136905641238713)) (node (node (lf 47832447049751) (lf 14362124374) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 66526426882121) (lf 3424567)) (node (lf 990895282651824268) (lf 12953559213) (lf 1876069) (lf 3539307)) (node (lf 32438747488267) (lf 14027399305) (lf 132507057873101) (lf 126454038577176))) (node (node (node (lf 113811198713999) (lf 128655075131446) (lf 113811198713999) (lf 113811198713999)) (lf 63225878470707) (lf 102158438002440724053245970) (lf 8658034785)) (node (node (lf 1253401) (lf 1876064) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 1794139) (lf 3547567)) (node (lf 4362313753) (lf 12953551032) (lf 128108608643271) (lf 3342709)) (node (lf 8633859947400709554314) (lf 129207314784459) (lf 13577380161132188794928) (lf 10469769244))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10c2496c5650bb1 0xf6c1cf492f889a 0x24ce3c386ce9263 0x164448449358e96) (w 0x13a43f149379202 0xcca49cc929120a 0x1a7c37e493b8162 0x24f63c387848dfb)) (q (w 0x1db63c287870ed9 0x161a49fc12d111d 0x13c41cf49418aae 0x1b2e3c986ca9287) (w 0x1cf63c287870e79 0x19ea3c2c5910ca9 0x1e0a350c6a10f22 0x1e4c3c849458f26))) (q (q (w 0x252633d873b128f 0x252e41684570f45 0x67c38287390d81 0x1a6c3a6494d8722) (w 0x1e0a4a7c57d0e9b 0x254633d8947928e 0x251436d49538f0a 0x255620d8930928b)) (q (w 0x1e444abc7930ed5 0x25661c9840c8f23 0x256e22d845f073d 0x1ada39ec73d0cb1) (w 0x1e043b146b78d3e 0x17661c885d90e06 0x8ba381c1f7048d 0x6fc16f495d836e)))) (q (q (q (w 0x1b2c3b5495f81d6 0x258e148833092c3 0x259647b85271011 0x1e724b3c79b0cf5) (w 0x205a4b4c67b0d3e 0xb724b5c81303ee 0x784118496d8196 0x25c6409881712df)) (q (w 0x25ce0be81790f69 0x25d60cd8295001d 0x16b24bbc2ef0591 0x17f24bcc3d70b06) (w 0x72a4bdc2530b36 0x17324bec0290772 0xa5a4bfc2430096 0x85c3394981855a))) (q (q (w 0x177430449838426 0x261e0e08588930b 0x218443688ad0b42 0x19a24c4c8b51162) (w 0x18f4316498b89e6 0x263e18581aa931b 0x26461b08357110d 0x20624c9c849001d)) (q (w 0x1d0439f499586c2 0x1c663b887188e7f 0xc8c16749978f32 0x1c6e3a0871a8647) (w 0x1bc24ccc6990dbd 0x1e3c375499b8d3a 0x1cd24cfc6af133b 0xd5c447499b9336))))) (q (q (q (q (w 0x2136426800e9343 0x3a41fc83f001d 0x20ec00749a390a2 0x1e5e3cb867a9077) (w 0xe024b4c9690dc9 0x26961af8677043a 0x9024a1c4ed1285 0x1a6c36849a78382)) (q (w 0x52c00481489353 0x52e3c986da8293 0x1b6e2b6856f0ce1 0x1ac2393c7870e4d) (w 0x2c407e46b19332 0x20de41b800e8f27 0x19ec36887710f31 0x1b524d5c2330da3))) (q (q (w 0x1c9c38b46d58d3e 0x26be21a84bb135b 0xe024d8c1eb0485 0x26d61af89b384ba) (w 0xe7a4dbc1c105c1 0xc4408b49b98a5a 0x1a7634e86b49377 0x21dc45382ef1211)) (q (w 0x1b9c3c686ba8d6b 0xc2416e46bb833e 0x26f612e81aa8dcf 0x212647088490355) (w 0xcc24dfc7010721 0x19ca4e0c1990336 0x263c4e1c56d0ade 0xd7c1c0498f9382)))) (q (q (q (w 0x67c34b86c29383 0x3c02382468d2f 0xcd419880b705a2 0x18f433346c383d2) (w 0x271e0a18334938b 0x15a44e4c56f0c55 0xccc02683309397 0x273e0fb8240939b)) (q (w 0x1b724e8c26506f9 0x18f431549d3933a 0x275e2ab85ca93ab 0x1c944ecc78f0e5d) (w 0x276e3a5857a8e4b 0x276a4eec63d0cc5 0x168441646998d32 0x276e41188290d06))) (q (q (w 0x277e411867f1061 0x278633e86831211 0x22d24f1c5e90c19 0x24224f2c8a70cfe) (w 0x27964f286870d02 0x279e43b867f1109 0x21940d589bd1381 0x1b7a428c85111fe)) (q (w 0x24ce11986df9266 0xd7c4dec26b0701 0x27a60e0858a9383 0x20ba4f5c1c1048d) (w 0x164445849ed88ea 0x16442bd49ef916a 0x20ce419800e93e3 0x2b4255814f0191)))))) (q (q (q (q (q (w 0x228c4d788a093e7 0x2116422800e935f 0x27d6417854f1055 0x3224fbc54f1205) (w 0x14bc0ab49f98562 0x1ffc08e88ec93f7 0x240433f891e93fb 0x15a42b7862893ff)) (q (w 0x2040fa82429403 0x14d41b2815c9407 0x72e0cb81ca940b 0x183430583dd0b59) (w 0x1e6e3a0879a940f 0x2784482867f1251 0x15ac2b786649413 0x39c14782dc9417))) (q (q (w 0xf6c1f0860e941b 0x1a6e34d876e941f 0x1dbe02785cd0ab9 0x284622e85a307cd) (w 0x284e10982210b99 0x11ae1ca839908d5 0x1dd250ac1a5062d 0x12404a4a178f0e)) (q (w 0x9dc1984a198086 0xcca50ec1d91437 0x8d250fc2ad056a 0x1e2c34446df8dbe) (w 0x67c00086b91443 0x28960ee81e31447 0x1962513c58f0cad 0x1e3c3b94a2989d2)))) (q (q (q (w 0x28b6124860c9457 0x2517c1e10469 0x802344c68b0d12 0x1e3c366468b8422) (w 0x1f9a375c6eb1463 0x21a2176c2ed05de 0xe7a434c89d03c2 0x1a7c3794a3388ba)) (q (w 0x1bce17a8a288d3f 0x156a514c1b70af9 0x17422adc19d0ad2 0x174251ac04d009e) (w 0x172a51bc0490096 0x18cc30d4a398bba 0x1c4e4ab87129477 0x12a429b49578c02))) (q (q (w 0x28fe19c8674947b 0x19c2520c9d30591 0xbbc40c4a438bba 0x26e629489b8948b) (w 0x1ae2523c4a50c9d 0x29260cf871f0f16 0x1dca525c2b30ce9 0x18cc33a47739462)) (q (w 0x1dc43ad4a4d8a42 0x19dc15d8670949f 0x84c10c824294a3 0x29561ad867494a7) (w 0x16f252bc27f064d 0x1e3c3ab4a5983c2 0x19ca52ec6dd14b7 0x29862e98a5f8c66))))) (q (q (q (q (w 0x19da531c49f091d 0x1e1c3ac4a658ba6 0x1a7c19247598eea 0x299e2d186088eeb) (w 0x1d5a4b0c9610461 0x12a433b47579462 0x1c043c5871e9463 0x29a631986588e3f)) (q (w 0x1c3a535c58f0aed 0xd3433a470f8f16 0x29be12485fe94db 0x161a538c2f51169) (w 0x1e1c3a54a73876a 0x1e1e251839e8e97 0x182253ac1a504e9 0x9dc1704a778b5a))) (q (q (w 0x29ee0f0888694f3 0xe7a53ec5cd115d 0x163c3344a7f893a 0x2a0e15683129503) (w 0x16f2542c5ab0cc5 0x25842ff4a87949e 0x2a260e582e092c3 0xe023e3c7c7001d)) (q (w 0x1c02545c383056a 0x1c061c880011442 0x288613c827d1445 0xb82546c31706fd) (w 0x163c3324a8f8522 0x2a4e14883369523 0xdfa54ac3490669 0x19c254bc3830432)))) (q (q (q (w 0x15a42ac4a99894a 0x2a6e1ea83c48ab3 0x18c254ec4a90c51 0xa1416e4a9f8522) (w 0x1abe3c786ae9543 0x1e3e33d89470cb1 0x141c4a3c9d90f29 0xfcc3804aa38cf6)) (q (w 0xf4c2c54aa587d6 0x155c3144aa787ba 0x2aae11086709553 0x2ab615986250c9d) (w 0x183a557c6330ca9 0x1abc3974ab18b42 0x11dc23787008d5f 0x2ace2c7860e8e5f))) (q (q (w 0x2ad61f8811d0a15 0x1cce3ad87710e65 0x70c00781eb0355 0xacc15d83308eb7) (w 0x2ade17186588ee3 0x1cd430c87410eed 0x1a5437c87109573 0x172255dc00107f2)) (q (w 0xa443154abd8bc6 0x2b064b482ca957f 0x17ea561c36106fd 0x7ec5494ac5889a) (w 0x2b263218628958f 0x1e6e33d879b0e55 0x1e5433d4acb8976 0x2b361a5837e8f2b))))))) (q (q (q (q (q (q (w 0x1742383c7070721 0x1d043954acf8a9a 0x2b4606f8aca8e57 0x1e72569c1fb12e9) (w 0x19ec1958ad58d3e 0x1b9637f86e495af 0x11342ff46ff859e 0x14f41e4844495b3)) (q (w 0xb7401281ca95b7 0x4b456b4add85b6 0x2b862f1839e95bf 0x21823c8c7910cf5) (w 0x15da571c17d0702 0x2d416e4ae58b22 0x1904143862a95cf 0x162401483c495d3))) (q (q (w 0xf042c64aeb8b0e 0x2bbe2d7858695db 0x18a2578c5a10cc5 0x25242a54af38c7a) (w 0x2bd631e86709293 0x2bde0ec83e90b99 0xb7a57cc12d0655 0xa1c3164afb8612)) (q (w 0x4b42854afd8c82 0x1c16382839095ff 0x19c2580c54d0c51 0x1c7c1c84b038a42) (w 0x1c7e3a087348723 0xb2a39acad50cf5 0x314257474181be 0x2b561578672895f)))) (q (q (q (w 0x1022582c5290ce1 0x2c1e2e585c900a2 0x142239ac735064d 0x24ba4a3c67b128e) (w 0x107433b4b098752 0x2c362d086089617 0xb6a4cbc9970cf5 0x199a587c2dd004a)) (q (w 0x2bc4fc4b11860e 0x15660ce855893f3 0x71a14ec19b0539 0x15bc32741c7832e) (w 0x15760ce855c8c9f 0x7f214dc19b0535 0x66410041fd8332 0x7fe0cc81fe8403))) (q (q (w 0x25e20e6c1970399 0x66c14c49798ad6 0xa5e0cd82968533 0x16a22f8c56d0be1) (w 0x15ac2d545a98ad6 0x16be2b585ae9627 0x26022d6c56b0b59 0x65c0e449818336)) (q (w 0x291e2b78a468393 0x2ab2345c1990d15 0x6440f34aad8ade 0x25f60cb897c83cf) (w 0x18e23c2c67d0f09 0xe1c1d946398ace 0xfe61c483f88767 0x167a2cec5630b39))))) (q (q (q (q (w 0x159c31d459f8ac6 0x176e2b285da8c77 0x11fa23ec38b08f9 0x63c0de447f8716) (w 0xec61c383b0837b 0x154a1d7c387075d 0x6542a84553832a 0x15560ca85548aa3)) (q (w 0x284202dc05b1409 0x276c4ef4a05876a 0x1bce33f86f293b7 0x263a4bdc67d12f5) (w 0x6643ad498f869a 0x28461c48aba8eb7 0x28923b7c19d0edd 0xe2455241918322))) (q (q (w 0x1cbe1c5872e944b 0x2361c1a10d85 0x1a5400046938d26 0x1a3634680008d2b) (w 0x2347c68f0001 0x1ae40cf40018d22 0x1ae635e819e8d23 0x67a35ec6bf033d)) (q (w 0x1e7433d419f8d82 0x19ee3cc867a8d7f 0x1c22360c78b0e85 0x1e3434647098f16) (w 0x1a3e3c0868e8d1b 0x1d1235cc7810d71 0x1da436347438ed2 0x63b480008d8f)))) (q (q (q (w 0x1aaa35ec7690d79 0x1ce439046ab8e72 0x1a4e39c86928e43 0x1a92382c7390e09) (w 0x1be436446a58df2 0x1a5637c86948d93 0x3a0cbc197001d 0x67400741a38346)) (q (w 0x6660cc800e833b 0x3a0cdc19b001d 0x210400741a18342 0x1ce6429800e8df3) (w 0x3a3a2c811001d 0x2174007476990ae 0x1e2e42d800e8f03 0x3a3c6c7ed001d))) (q (q (w 0x2164007479990be 0x3e3d2800e8f3b 0x6aa003c0070355 0x340d5400b8016) (w 0x6ae1c68552801b 0x15522a8c38d0aa1 0x15840d54553871a 0x15462b085508357)) (q (w 0x15722a9c5610aa5 0x127c55645558ad2 0x1dbe026876e8abb 0x26023d2c1c5052d) (w 0x1c0cd47ed85a6 0x109c30648118016 0x214e02681fe9083 0x215e00280b51511)))))) (q (q (q (q (q (w 0x2166199804d028d 0x10da42dc1ad05bd 0x127454e485d935a 0x18ac24f863090bf) (w 0x19d411085f0935b 0x2a9631f8af0953b 0x2532556c35d0701 0x27643ca4abb8b32)) (q (w 0x2c062368b00962b 0x123258bc0b50919 0x1a543a44b198176 0x20ca58ec1ab1637) (w 0x20ce005800d000e 0x2c7e332858105b5 0x12f2512c47b1449 0x20ca590c3a10196))) (q (q (w 0x29ba591c867061a 0x174c2e44a6f8ba6 0x2c9e1ab8674964b 0x12e2594c2e306f9) (w 0x840cb4b2b81a6 0x25b613b896c965b 0x1d523a9c7050ea5 0xd241c04b2f8d2a)) (q (w 0x1c341d84b3184d6 0x2a743384b338d2a 0x182a59ac647153b 0x2ec42b4b378bc2) (w 0x2ce615d864e90af 0x141a59dc2770665 0xc141bf4ab99572 0x19c459c8676967b)))) (q (q (q (w 0x20ce43388329673 0x141a1c8c39108fd 0xfc4551486787e2 0x2cfe00a83b29547) (w 0xe7a4a4c44d1291 0x19dc5a0c5330a6a 0x2d1610c86769687 0x2d1e3218481095d)) (q (w 0x2a625a4c6970ecd 0x74c32b4a998946 0x161a5a5c59b0c02 0xcca5a6c3b90b46) (w 0x9bc1c04b4f8566 0x21825a9c36116a3 0xee42c34b5586c2 0x2d66185883296af))) (q (q (w 0x2d6e1eb83d30c11 0x2d7630683dd0c15 0x2cfe2198b3f0861 0x18e25afc5570b91) (w 0x18a25b0c65b0552 0x19525b1c6430902 0x19143154b6196c2 0x1a525b3c28716cb)) (q (w 0x10d421880370026 0x2dae1d0858696d3 0x182a5b6c41f0815 0xffc2e44b6f8432) (w 0xd640054b718bbe 0x106420985b896e7 0x1fbc0b8881296eb 0x2de64c7837e96ef))))) (q (q (q (q (w 0xf5c2c44b7b869a 0xd3419a4b7d8b1a 0x2e0609f833296ff 0x2c1a535ca6b1309) (w 0x2e0e2ab8b5f083a 0xccc5c2c6230ce5 0xcd4157829a970f 0xf844c24b89866e)) (q (w 0xa2c3154b8b87b6 0x18843394b8d8c8a 0x2e4609d8334971f 0x2e3c5834b9383f6) (w 0x2e562fb8656971f 0x2e5e20480090919 0x214a5ccc3a9096d 0xcd25cdc3330422))) (q (q (w 0x2e7e1a48b9d83e2 0x156a5d0c6330f1d 0x17744c28b070b46 0x2e9614882da9747) (w 0xe7a5d3c1d90649 0x71a297c52f0a56 0xa62c485870052 0xb8416f82ad0539)) (q (w 0x2eae26986669753 0x35c25e4bad85c6 0x177c2e44baf88f2 0x2ece2d3839e9763) (w 0x2ed627784eb073d 0x2d5a5dbc5a50b0d 0xf545754b578b4a 0x13d41cf4bb98b0e)))) (q (q (q (w 0x10844984bbb89ee 0x284c33b49318946 0xc441bf4bbd8bca 0x2f061248382977f) (w 0xe125e1c3110709 0x19921c2c67714de 0x2af2537c6490606 0xd5433b4abd87fe)) (q (w 0xd4433a4bc58bca 0x2dc14d4bc78c92 0x2f2e1988bc9866a 0x2f363cb8a170c31) (w 0x2ac2592c3e91649 0x160c2684bcf888e 0x19a433382df093e 0x199a5e8c30901de))) (q (q (w 0xa0c1994bd38606 0xd9433b4bd5869e 0x17bc33b4bd78bca 0x11ce2398a2497b3) (w 0x2896330858105bd 0x1e6c5edc4751731 0x2f7e50b879697bb 0x2f4a5f0c4470c19)) (q (w 0x122c3184bd38c82 0x2f964dc8af497c7 0x19d25f3c26d0c21 0x10841cf4be98442) (w 0x2fb6184866697d7 0x18b25f7c2910665 0x2525f8c6410516 0xd5c29b4bf380ae)))))))) (q (q (q (q (q (q (q (w 0x2fd631e8af50ce6 0x2bd25fbc5eb0ce5 0x120c4dc839f0bd2 0x18a458c862a97f3) (w 0x2fee1a4837c9633 0x19925fec29115b9 0xfec1cf4bff8c66 0x300e10b81fc9803)) (q (w 0x1c3e4df870f07f1 0xe7a602c5a10395 0x17943394c078c8e 0x302e02b81549813) (w 0x1784606c26d0c19 0x2cae26e8b2a981f 0x304633483090051 0xcca59acb35073d))) (q (q (w 0xec2609c2b30576 0x305625c84b70032 0x2ec260bc12d02d1 0xe5429b4bb187f6) (w 0x165c0d985789833 0x306e1a683308367 0x1fba60ec6150595 0x12141cf47ef96aa)) (q (w 0x307e20e878696ab 0xdfc1c08269131d 0x1c7c2854c21869a 0x11645194c2392ce) (w 0x2e2c54c839e9467 0xe6427c4a998bba 0xabc14b44f98726 0x29ce2d18a72984b)))) (q (q (q (w 0x29fa357c6af02d1 0x254432d4a7f883a 0x309e2d08c1092a3 0x2b8c1bf826916b1) (w 0x5ec3d381770f92 0x1df23d3c17d10c2 0x1fbc3d347058e0a 0x2194409817d02e2)) (q (w 0x7960f285be8f4f 0x1fbe2c383e115dd 0x2ce2571c72b0eed 0x2eda577c3990bd2) (w 0xe642f84b59876a 0x30a61558656976f 0x12da615c4750971 0x25d41994c2d88ea))) (q (q (w 0x266e4cd8328985f 0x199a618c27705b5 0x109c3394c338c92 0x20cc3248664986b) (w 0x198a591c26b1646 0x19ca61bc6711262 0x1a7c1944c398c8a 0x30f6349877c9877)) (q (w 0xdf261fc21d0ce5 0x48c2844c418492 0x311635a86569887 0x2212623c1d90461) (w 0x7dc19b4c4985f6 0x31362ab85d09897 0x313e09281290d29 0x49e093812b0d25))))) (q (q (q (q (w 0x278a628c4170bb5 0x9440cf49e388c6 0x2c41b4c538496 0xcd241bc87b001a) (w 0x9941204c55827e 0x3166157867498af 0x18a241bc007106d 0x912252c4a50936)) (q (w 0x7e40294c5b80f6 0x31760fb833480a7 0x123262fc2610485 0x7341234c618936) (w 0x319617d865898c7 0x1a2e122868b048d 0x912633c3630ce9 0x126c58b4c6984ce))) (q (q (w 0xea442e8bda8937 0x2c5e145833090bb 0x17442e5841f0811 0x1c163828b6097b7) (w 0x21da41bc87b106d 0xdfa635c81502ee 0x31be1ac8c6d8616 0xcca556c2691559)) (q (w 0x4dc0ac4c71852a 0x2b40af4c7386ae 0x87433b40ad82b6 0x2dc1984c758432) (w 0x8643064c77866a 0x31ee185883698f3 0x1fa263ec1ad048d 0x9fc30d4c7f830a)))) (q (q (q (w 0x320e159829a9903 0x1ffa642c5d30bfd 0x1b541184c8782d6 0x322e0b687fe9913) (w 0x66a234c41b08d1 0xacc14b4c8d8166 0x288a647c6310c52 0x7d45c44c91840e)) (q (w 0x324e0e082de9713 0x32560cc8197048d 0x163264bc2170c15 0x62c3eb4c99838e) (w 0x1bae37583289937 0x327644781e11205 0x1722520ca41064d 0x16f2601c5d11806))) (q (q (w 0xf842c547578eae 0xefe1df858c993f 0x19d2650c3b9073d 0x6c45114c35986a) (w 0x109c29b4ca38372 0x329e33a8673194b 0x1732654c27f0c39 0x282c48b4cab8ba6)) (q (w 0x32be36a822e995b 0x19ca658c27f0591 0x15845114cb38566 0xfa42df438d871a) (w 0x1bec0a582c8996b 0x32de0db85508df7 0x1962525c2af1495 0x8c2c64cb994be)))))) (q (q (q (q (q (w 0x163c2fe4cbb8042 0x31962708c64997b 0xc94618c1ad1861 0x32fe36a869f045e) (w 0x2aca660c1b71201 0xed464f4ab3888e 0x29e60d68a789987 0x2afa2c1c5830395)) (q (w 0x169c3044abf8c7a 0x173c1968296998b 0x19c4339841d055e 0xcb42e74cc78bc6) (w 0x145633886730a2a 0x1744196850f0ce9 0x2c6433289810a32 0x331c1cf8bb507c2))) (q (q (w 0x18f431586290176 0x14545fa45cf894a 0x173c0d4856d052e 0x18a405d8cc7094a) (w 0x19ca28ac63d0c56 0x15ac40885e506aa 0x199c3318981055a 0x18ac31480bb0a2a)) (q (w 0x107c2e845158c7a 0x1cc3d1441f8b96 0x18c3d745cf80ce 0x10d22e7c5cf103a) (w 0x11443004cc78752 0x330666088769993 0x1eb2665c0df0971 0x3336453881902f6)))) (q (q (q (w 0x2264416811b1011 0x33462f085ca999f 0x334e04f89731999 0x228266ac44d0865) (w 0x17ec2fe844d04ae 0x33660c387e899af 0x1c5a562c6831589 0x1a661d48b090d32)) (q (w 0x206238bc7750d7d 0x1e023bac8a100e6 0x336e489800b000e 0x204266ec25d000d) (w 0x1c41d4cdf84ba 0x90241dc8930016 0x2c0038199032e 0x338e413800a99c3))) (q (q (w 0x1d12672c827000d 0x2cb2671cce519c6 0x2cb61218241008e 0x19da41dc00d1075) (w 0x31dc5964ce58a42 0x33860068ce099cf 0x7a4673cce70669 0x145c24e849099d3)) (q (w 0x209c0068ce28923 0x19cc254864e99c7 0x20fa676c67719d7 0x7d40038cef801a) (w 0x33ba678c8ab03d2 0x33be45580070016 0x33ce0df80eb05c1 0xcca67ac3f11149))))) (q (q (q (q (w 0xc5267bc3370426 0xaa67cc2ad05a2 0x2df41e24cfb8782 0x22b41d488a299fb) (w 0x340615a833099ff 0x2f12681c0b90c59 0x33ae1aa85e519d6 0x22ca682c3a10b19)) (q (w 0x2f2a683c46d0c62 0x12742464d0986aa 0x28c6518864e9a17 0x1a2a5f4cbe90ce1) (w 0x19c2686c24703da 0xe6c1ce856d0a6e 0x17942e54d0f8ade 0xcd2689c1ed1a23))) (q (q (w 0x340268ac1e914a6 0x115c46a4d01855a 0x65c1704d17889e 0x23ec27487d69a33) (w 0x32e649e8cb89a37 0x6aa68ec5dd0c15 0xfc42184d1f8e92 0x348e0df82e09a43)) (q (w 0xcd2692c30d000d 0x18f433941ef83de 0x34a61d488709a4f 0x25404e842500bd) (w 0x34ae1a68380884b 0x17c2696c34706fd 0x19cc0fb8d2f884e 0xae46808d318cea)))) (q (q (q (w 0x34d60fb85d09a67 0x19d2638cd0318e1 0xae4681c6731a5e 0xd1c699837e9a5f) (w 0x34de28b8d0a9a67 0x32ec69cc1c30489 0x1ec03b87449a77 0x1bee37d83769a7b)) (q (w 0x108c1ee860308cd 0x7c01282448847 0xb6c69fcc8d08cf 0x12a45f54d4185be) (w 0x85c33b898317d7 0x7b46684d438426 0x199c1f085aa99a3 0x191c33345ab8cca))) (q (q (w 0x1dc402683329a8b 0x9026a3c2b30576 0x1d126a4c217043a 0x8026a5c07900fa) (w 0x17f26a6c2450092 0x354612b8d4f8b22 0x156a6a9c26d19c5 0xc40874d558c46)) (q (w 0x31561ab8c549aaf 0x14da6acc34d06f9 0x2fac33b4d5b8842 0x16843054beb8ce6) (w 0x9ac0c688189abb 0x2d7423287a31046 0x1c6c2194d5f8bd6 0x358e1f88d6192ce))))))) (q (q (q (q (q (q (w 0x35963f481830f45 0x1fa440c81871045 0x357c5f5836506be 0x19ca6afc5eb104e) (w 0x20626b3c64906a2 0x62c40c4d69830e 0x62c3e14d6b8f86 0x35be1ab8cd89adb)) (q (w 0x20643e1818b1045 0x19ca6b8c30d061e 0x35c43334d738bba 0x20626bacce30c92) (w 0xd8c1ad87e902fe 0x17a45dd87c30cea 0x35de32e88270ce2 0x17a4339835b1ad1))) (q (q (w 0x2d0425187e9073e 0x197467188231aee 0x35a66ba88270b4e 0x338c3248d710cc9) (w 0x6344114d699ad2 0x35d60c487c29ae3 0xe7a6bbc3f10a15 0xf842d74d7988ca)) (q (w 0x7842dd46618cc2 0xf841ea89409af7 0x35fe3208ce29afb 0x36061fd85e316bd) (w 0x18ac28a828719c5 0x2d526bfc5571afe 0x7cc5af874507f6 0xf044138d7f042e)))) (q (q (q (w 0x12143a24b55876a 0x174420f8405073e 0xf042ab882716aa 0x179c6714b55876a) (w 0x19041cf83fb16be 0x209c5aa86290c7e 0x57231fc3b50aae 0x48c19287e90672)) (q (w 0x19f43ca8ad7133a 0x10c40b85dd105a 0x17440ec8ad3009a 0x20843a2840516be) (w 0x217c24184a1090a 0x2b242ab89ad04ee 0x18fc4188d81073e 0x155c41383c1076a))) (q (q (w 0x2b4e5c186768c7f 0xa41eb83c50a72 0xa4c671821303da 0x18fc2ab8005051a) (w 0x8646714b558b8a 0x19142d786770c1a 0x10241cc841b1632 0xf0c57585c51706)) (q (w 0x1445aa8745077a 0x2b226bfc5570c7e 0xffc241c39f0906 0x2d543a283bd1afe) (w 0x2b260288557104e 0x2d561e280050919 0x35fe1e184890e89 0x2d561cf83ff16a9))))) (q (q (q (q (w 0xef4583848b0e89 0x26b46bf8b550726 0x17140288ac90c62 0x2b2631f8557104e) (w 0x2e5c24584070e89 0x2e5e2f28ce296ab 0x2d5431486310566 0x18fc1ca83b9077a)) (q (w 0x155c564841f0b96 0x2b2420f848316ab 0xf12241c557104e 0x120c204800316c6) (w 0x2b2420f8b55073e 0xf1631f8557104e 0x209c570855716c5 0x16ba241c3c516be))) (q (q (w 0x155c2418aeb0bba 0x120e1e28b5f0c7e 0x7e46718b670051 0xf142e88b5f042e) (w 0x18fe2ab848307ae 0x18c405b866b0a3d 0x338a564c48b0c52 0x17445af82170c8a)) (q (w 0x1d145648b190aae 0xe541dc83bd0c7e 0x155c1e28b5f0906 0x17944c189d6877b) (w 0x1454315828719c6 0xef41e2c5570c7a 0x32645b38ce2877b 0x155c00181f903e6)))) (q (q (q (w 0x70c0fe41f3877a 0x18ac05d828b0e8a 0x338c241c6450c52 0xef42ab858d042e) (w 0x694241463f83e6 0x7cc1de85570b1a 0x1e963d287448907 0x3262564c6d50e6d)) (q (w 0x16343d280050526 0x1c7c67285068f4b 0xfa4416867d12ce 0x11b4109863f16be) (w 0x2084315863d1062 0x7b43d286310916 0x120c67181f103e6 0x1832245c3bd0aae))) (q (q (w 0x115c4114ae19abe 0x8bc365876b0c02 0x32ec04c87a304b2 0x19f41ee83e50e8a) (w 0x2b8441685af0916 0x1e94315863d1062 0x8540f681f11026 0x18fc2418ce30422)) (q (w 0x6b42c781d903e6 0xef44a085570b1a 0x13943bf863883e7 0x196c32b824f0d2e) (w 0x1a6c3c185fd12f6 0xbd416486e10296 0x326401281130f86 0x6b4412880f044e)))))) (q (q (q (q (q (w 0x96640a867d0b1a 0x92422880990f45 0x1a843b585fd0bf6 0x28dc2028045103a) (w 0x96440981c30e8a 0x9dc14382ad0562 0xf9414f86450c56 0x1fbc671867d07ba)) (q (w 0x1794418882d0b5e 0x184c41383c50bba 0xef44a0858d0b1e 0x7cc2e585d30ba2) (w 0xa345cb40998aae 0x2642ab81f30b96 0x18ac3228b968133 0x155c0f985cb0132))) (q (q (w 0x7ce1348ce28133 0x9665a083650cf1 0xef62a7894f0cf5 0x16ba1e2c1231845) (w 0x13843ec448387ba 0x1374484448b89b6 0x1f52245c48b0fce 0x1f0a272c8dd09d2)) (q (w 0x2ec14e463f89d2 0x23aa33cc2b30c4a 0xb6a245c48b09ca 0xd7c1be44e58566) (w 0x12412046cb84ba 0xb6c059829c8f4b 0x298432b494f85be 0x298626d88b4946f)))) (q (q (q (w 0x2d561ae835919c5 0x9124bfc1f912fd 0x10ac02e47a58f4a 0x5640af86770082) (w 0x10cc57b882a8857 0x173c22789710462 0x2bde40987a3103a 0x338a5cbc26b19c5)) (q (w 0x2644174c23861a 0x30ac571861e9aff 0x343ce4ae388ea 0xc344868d250016) (w 0x360614483329a4b 0x2b32364c6c90e21 0x35c43d147118622 0x29942ff497392e6))) (q (q (w 0x1a844a4876b0a42 0x9ac41b4d71889a 0x3616325839e9b07 0x45a6c3c269106d) (w 0x2eec1878d898186 0xf841f281169b17 0x130424d4d8d8b5a 0x124605c84908937)) (q (w 0x3332260c30518f5 0x190c5824c7b92e6 0x20460068810960b 0x348a22ec45d1989) (w 0x15a43b74ccd81e6 0x2d1e2768b468edf 0x33aa1c6c1950719 0x19f46a84ceb834a))))) (q (q (q (q (w 0xe461c583909a47 0x34ca387c3890e1d 0x282c2d54d33834a 0x9660d382588b57) (w 0x362a4a9c67d12a5 0x1a0c4a44d518352 0x2d2e33e8b4a9293 0x335a275c4eb17a1)) (q (w 0x63c6514bd18d06 0x3e400280fa9947 0x3ee2998b4681f3 0x2e225a3c29518e1) (w 0xe4c5d14b898012 0x2c8e1328b229747 0x17c2638c6831ae1 0x19c21a4cd7842e))) (q (q (w 0x2fea6b8c3a9089e 0x224c41d4d8b942a 0x363e0df8ba89077 0x51600180050289) (w 0x15e26c8c35b06fd 0x33844194d938a9e 0x183c306856b0442 0xbfc1ad837c9b2b)) (q (w 0x366610b82009b2f 0x36626cdc5c500a2 0x15ea6ccc2410f4a 0x1d242a94d9d8752) (w 0x368615782dc9b3f 0xe6c6d1c56d160d 0x72a6d3c5691b4b 0x182a6d4c29d000a)))) (q (q (q (w 0xb7a6d5c56b0ada 0x18f43324dad803e 0x33bc0f581a09b5f 0x2cb26d8c2870526) (w 0x2df42d74db3809a 0xe844f44db58b12 0x85404d4db78b1e 0x36e61af8848842b)) (q (w 0x338a6ddc85f1631 0x14ec4104dbd86b6 0x172402881fc9b7f 0xde43394dc18b96) (w 0x371631186709b87 0x232a6e3c3a70e5d 0xdfa6e4c7b508a2 0x16444954b5596aa))) (q (q (w 0x3464a4dcb923a 0x97466e800b1b9b 0x2c006879899bb 0x373e48b8799800e) (w 0x29f267eccfd0b19 0x237253ec3e907e2 0x241c6e8c8ed1856 0x37561f8850c9ba7)) (q (w 0x339a6ebc3f10b7d 0x17ac5704dd983ee 0x376e0238b7e95c3 0x37761a4834719c1) (w 0xb726efc8530665 0x190c6ad4de181de 0x1ccc2df4d5b8c1a 0x378e2f586768e67))))))))) (q (q (q (q (q (q (q (q (w 0x2fda6f2c4750c31 0xcc26f3c5eb1462 0x340ce4de9842e 0x37ae2b480070016) (w 0x65a6f6c2831021 0x9745fd4def801a 0x37ce35e86f49be3 0x31dc19a804f028d)) (q (w 0x37de2c886569beb 0x12f2243c4870c51 0x99c1214df98e56 0xcd41a98dec9bf7) (w 0x1ec1234dfd866e 0x38061348dec9bff 0xa445d2802505b9 0x380e6f682dc974b))) (q (q (w 0x2edc3274e05804a 0x162a5dbcd0319da 0x199a703c5590786 0x36b2704c6470946) (w 0xf6c3344dad8042 0xedc22243db87ba 0x382e0df8246876f 0x2edc706c21d19d9)) (q (w 0x383e10e85ca976f 0xdf2708c1c105b5 0x5045964e13865a 0x385e1d4881c9c2b) (w 0x37aa70cc27f0595 0xc346f54e1b9a02 0xc0c6f54e1d8cca 0x38861a883329c3f)))) (q (q (q (w 0x388e4b3871b086d 0x1f74005800d0f8d 0x1e72712c7dd000e 0x2434006800b000e) (w 0x389e0f48c768f3b 0x38a600680070331 0x38ae29c853d1191 0x3400580071089)) (q (w 0x6dc4384845919e 0x2fac3064e2d91a2 0x38c608d87fc9c5f 0x1d5e0f0875712dd) (w 0x153c6bd87590c35 0x1684014475984fe 0x186c3b9822e9c67 0x2ffe2c78bfe8ee7))) (q (q (w 0x1d3450b85790c36 0x1bbc376854f036e 0x78471983250ed2 0x38d613f82c1044e) (w 0x1e7471a8c571065 0xd3441d83391472 0x20444ea8cdb0332 0x2c00381971bd6)) (q (w 0xd7c3288cad001a 0x20da62bc37f06b6 0x1c0cb8c5705b6 0x32b40058811001a) (w 0xdfc1ad835f0ca2 0x232c1f888ec98af 0x38de231839e9c6b 0xb22718c12d1c61))))) (q (q (q (q (w 0x29760db8d7b14ba 0xd3441d8d9504fe 0xc1c41b85d305c6 0x1da42a786030c0a) (w 0x3400387810b42 0x15b440889d50016 0x17742f5879d1bd6 0xe02301cc57061a)) (q (w 0x902301c6030c0a 0x6640cb88331646 0x17ac006800b000e 0x180c62b830d0ada) (w 0x9fc2a78a5c9647 0x297460d883a94bb 0x2c8c11380290ed2 0x27543c081990c06))) (q (q (w 0x204400680070f3a 0x17ac41b8deb0016 0xb8c2b685d30bba 0x180e62b8307061a) (w 0x167c20a84970ea5 0x187c30d83cf03aa 0x8bc2bc857d0b7e 0x26a42a781e114ba)) (q (w 0x28ac3708a4f0e9a 0x6dc13f82c90dba 0x1b7451c8d248dbb 0x336c60d883b0ea7) (w 0x1ce437c876913aa 0x19442f9819b0332 0x37ac183883705c6 0x336a37ccc57061a)))) (q (q (q (w 0x26040fe89d50ea6 0xb8c32885f30636 0xc346f58307106e 0x19ca39cc22718ae) (w 0x1ce44498753869a 0x15bc2af88bf1216 0x315c18686f9000e 0x370c68e46f98c06)) (q (w 0x275466d86dd1a4a 0x242c3a9883b1302 0x15bc2af856b117e 0x19442f986f90016) (w 0xc1c41b860305c6 0x1be662b830d1bd6 0x1b7429b84871225 0xde468e879d0ce2))) (q (q (w 0xb8c32885f306c2 0xe6c6f58307106e 0x13ec48588bf0abe 0xe5c2b58663073a) (w 0x15bc3a9883b0622 0xc3430186f9001a 0x342b7867318ae 0x315c18686030df2)) (q (w 0x37ac18382271c66 0x33821cecc57061a 0xe7441982651b56 0x1f521cecc57061a) (w 0xe72243c0df019e 0x1c4d1439d9382 0x3a2afc00b001a 0x34003878d030a)))))) (q (q (q (q (q (w 0x4b43f441858016 0x34443946038246 0x1f7a068c4870f96 0x1ed2243c1b7019e) (w 0x3a37cc17302ee 0x19fc2a547398016 0x23fc2af483389d2 0x3400387688abf)) (q (w 0x32c245fc90b0016 0x3466d490b836e 0x2c8e65786be94bb 0x6dc48f4c57836e) (w 0x11843074caf910a 0xea403984369a4b 0x370e06f82cc9b2b 0x8cc11780351921))) (q (q (w 0x34460f88d109923 0x258a71cc1751045 0xfa45674e3b83e2 0x38f61d48d950afa) (w 0xb7a71fc2190481 0x9f41674e059c0a 0xaa40cf4e418146 0x662721c567039e)) (q (w 0x2792722c0e901da 0x19144834e478c92 0x392e72389669c93 0xaec6a3893b032d) (w 0xae416d82dd004a 0x1cc4654e4d8566 0x1434209870e9c9f 0x11d426f84d70a12)))) (q (q (q (w 0x237447e89071ba6 0xdfc7254dd391da 0x3922725c2b90576 0x57c290850908ea) (w 0x1ffc07389a300aa 0x229c0ba816f0fb2 0x5a4031837f0f6a 0x208c46e88ed025a)) (q (w 0xaf415d853d0a76 0xb6c16e80250196 0x562724c2b30572 0x46408d87ff0a62) (w 0x208c29f807302d2 0x32c15e82bb1196 0x394615c82b305ba 0x208c4768073182d))) (q (q (w 0x10a40ac4c178a72 0x232c60b8e509ca7 0x392c34e871f1c92 0xb740658e4d111e) (w 0x305e43282b90566 0x2b02724c6b51c31 0xdfc43b8e470d6a 0x1914324890704fe)) (q (w 0x305c43b82b90576 0x168c7174e4b8196 0x229c2e18257120a 0x24041be858d0b16) (w 0x8d411881b70492 0x1cc0b486b31352 0x46401380251046 0x24ec0ff81d90332))))) (q (q (q (q (w 0x223c6a387710666 0xacc0d288ff1c96 0x21dc43282b90576 0x5a2359c0cb182e) (w 0x4642d88dd300d2 0x351c3b8833303fe 0x285c30e827f111e 0x1e5c34e872b0e3e)) (q (w 0xacc31981a512ce 0x305c43b88650576 0x192448488230196 0x2374322890708ea) (w 0x232c29d88ed0a7a 0xdfc4f246b38d66 0xae415d86490d66 0x351e15c837e8d67))) (q (q (w 0x38e43ec4dd38576 0x1e3c26981111c5f 0xaf431989090d6a 0x229c3598c170572) (w 0xaf63248dd31c8e 0x14e441180df11b9 0x305e23a8ca88d67 0x198a5d5c6331755)) (q (w 0x2462654c56f0ad6 0x8cc4b7887f036e 0x38e6138809a9ba7 0x18b2725c2630701) (w 0x9a41c04e518522 0x395e0d283189cab 0x35224cdc99b0a15 0x87404d4e598382)))) (q (q (q (w 0x100c4634e5b8446 0x397e20385d09cbb 0x39860e280eb05bd 0x2bb2731c613129d) (w 0x5c0de4aed8386 0x114c104892c802f 0x1a5a496c6010bfa 0x552732c2f305d2)) (q (w 0x4dc1994e6780aa 0x271e0fd89c69cd3 0x39ae00583551399 0x1762736c12d08f9) (w 0x7e412144198832 0x1dc02a80529cdf 0x90a029c13d080e 0x32ec67e4e718102))) (q (q (w 0x2926524847c9ce7 0x1a2a73ace650e0d 0x4a43444e778106 0x39ee2d086649cf3) (w 0x173261dcc3b0d7d 0x23722efc5df07f6 0x4b439a4e7d82fa 0x123273fc81f11b6)) (q (w 0xb3a740c631135a 0x9941c04e83835a 0xe041ae88489d0b 0x6b41204e8798de) (w 0x31bc12e88489d13 0x5dc3fd87d51d0e 0x267c0b44e8782e2 0x199a745c329133f))))))) (q (q (q (q (q (q (w 0x1c1a746c641061a 0x36c3444e8f989e 0x2eec552839e9d23 0x2a96558846308ca) (w 0x3a4e15782ad13a1 0x17ac33b8b5d1681 0x289e3198a269d2b 0x73274bcb5d1371)) (q (w 0xc7c56040218042 0x3a6e0ea86569d33 0x18ea74ec5271885 0x2eec3344e9f892e) (w 0x228c73e881e9d43 0x3a8e0988ad69cfb 0x1cd2752c63d0ce9 0x3a1c46e4ea784fe))) (q (q (w 0x37da743c81f1cfa 0x390439a4ea98cfa 0x390635f86e504fa 0x18345078427073d) (w 0xbcc0d782c89d57 0x8d416381689d5b 0x39e60928e789d5f 0x3a424cfc99f0655)) (q (w 0x154c2bc4e9181aa 0x6d40d78a209d63 0x152a759c1db03be 0xc341bf4eb589ce) (w 0x1c5e0f087169d6f 0x6ca75cc1af1445 0x9f451086951b3e 0x239413b87168367)))) (q (q (q (w 0x15e42a6851513aa 0x6dc31e86650b1e 0x367e43987970e96 0x2f9275dcd1d11cd) (w 0x2f9627b8bbb0bc6 0x3a7e30d8e9f0c3d 0x1b0475ec77f0aa2 0x145275fc6910d2e)) (q (w 0x289c2c44ec18aae 0x3a8a513c5570c56 0x29423e869303be 0x28ac30d861f0c6a) (w 0x299223ec7210f2a 0xec46d85bd0a62 0x59c40f46358262 0x1fec08d881e8e43))) (q (q (w 0x3a8e1be836114cb 0x92439082cd05c6 0x3b0e194822f046a 0x164475d4ec5836e) (w 0x8cc2bd82490b1e 0x347275dc0130032 0x5447382330492 0x15e42be858f0b22)) (q (w 0xb3473287490aa6 0x77c0ed81b31d76 0x237c45c88e51d8a 0x3b0a00ac1b7108e) (w 0x3aec51141b383c2 0xb3c0ef81db05d2 0x22e41928ead0592 0x288e0db884711be))))) (q (q (q (q (w 0x2394511827f0029 0x1b54372874b0366 0x1afc3cb8e41133a 0x36e200ac1b70f2a) (w 0x17944244a2386b6 0x2d9476181d913ae 0x6cc472855704ee 0x1b943ca899d0daa)) (q (w 0x19fc00a88e30d7e 0x8cc1248ea28367 0x2d9616782e30e42 0x1b540d987350592) (w 0x6ce33f86bf0dca 0x239c5a08aa714cd 0x35ec2e985d70cee 0x1a4c51087470356))) (q (q (w 0x239453283610c6a 0xb0c7598a270652 0x237c45c827704fa 0x238c309884711c2) (w 0x175e0d781b5035a 0x174c2c785fd11cd 0x155c4eb85891472 0x23940ec822914cb)) (q (w 0x6b42eb8717064a 0x267400a88e30366 0x1e5c49e879514b6 0x6ce33f86a10ed6) (w 0x175e13f8b651961 0x67c2a886370c35 0x49440f419f8e8e 0x175c0da819f0d26)))) (q (q (q (w 0xc9475681df03b6 0x23a413f8a570e2e 0x28ac36a86e50366 0x543ca86bf133a) (w 0x222c42388df1172 0x39f4743886310e6 0x5646e88eb0cfe 0x18345ae8b051c6d)) (q (w 0x93447387b10bba 0x6ce12488e1049e 0x2c6a126c069103d 0x15e42bd85530032) (w 0x21242ee8c38849f 0x175e2c888e71446 0x138c3a1877b0c71 0x15e432b865b0aa6))) (q (q (w 0x9ac68e45538cfe 0x163c2c885d711ce 0x1d0e12482328baf 0xb3412680131441) (w 0x1dee42388df1172 0x1c464c83b5118d 0x300a58dc8630022 0x2884019806d1cba)) (q (w 0x8d411781b31636 0x222c42388df1172 0xe7c743886310e6 0x155c55e8277135a) (w 0x17942ac41b391c2 0x212413b8d2713aa 0xb8c18682c91446 0x1b940db85711b3e)))))) (q (q (q (q (q (w 0x231a58dc8730d7e 0x100e1f4840319aa 0x23940ec8e7f0ba2 0x1c5c19282cf0e42) (w 0x23a42ad827f14ae 0x1c6c4ce86e51636 0x6dc4b387950d7e 0x239c34188730ae2)) (q (w 0x174c69348c7873a 0x2c6e2a68a231af6 0xe541cc885f1669 0x16944dc8674966b) (w 0x260414b8daf06b6 0x18a459a80bb1632 0xc943778a4f1636 0x18f41ce88e104ee))) (q (q (w 0x222c76088e503c2 0x1e525b2ce8710c6 0x2d944ea8b1b14b6 0x239c3418ec111ca) (w 0x39f446388e3073a 0x222c743886311ba 0x125c5244b65802a 0x153430d861f0552)) (q (w 0x39fc27f84030ba2 0xb3c390823304a6 0x211c46f8cb11c82 0x28ac4b3871b0e6a) (w 0x239435f86e50daa 0xc940ed81d90e2e 0x9fc3418795133a 0x24b42c78e1c8807)))) (q (q (q (w 0x1a4c33987650bca 0x187c31980a91446 0x211c45c854d0c36 0x23941ce88e70d06) (w 0x16242e98cbc8ecb 0x6d411487650b96 0x7640ef8403035a 0x28ac3b588e5064a)) (q (w 0x1a8438b8735133a 0x2d94474827f0f2a 0x21cc44588c711c6 0x239c3418e8710c6) (w 0x237473e8015073a 0x1bc0348692802b 0x82c0ed822e8807 0x1df427186388ecb))) (q (q (w 0x75434986570cb6 0xb34009877b049a 0x8d411782491652 0x22e413c827d063a) (w 0x19fc3098339108e 0x1d9449e88dd11d6 0x175c758424d836e 0x8d22ebc6130b62)) (q (w 0x78431ccad70e42 0x39943a485d711ca 0x1d9412682c9059e 0x1e5c36a86e50e96) (w 0x237c475867f0d7e 0x9360db88dd108e 0x163c6d7830d1091 0x14542f2854d0af2))))) (q (q (q (q (w 0x1dee05d82968baf 0x17c44ea8629034a 0x1d2c2eb85590be3 0x239c21386830f2e) (w 0xe7431e8d271d4a 0x39f446e888b049a 0x6dc2b880150672 0x936743886310e6)) (q (w 0x175e35f86d50c71 0x175c0ef8e91103d 0xb3c75682e90d22 0x1b943b28cb10c73) (w 0x23ac33f86bf0daa 0x9fc42388df1172 0x1d8438483ae918f 0x1804496844d08aa))) (q (q (w 0xbf21d7c6830af6 0x1af464886e9019a 0x8cc00983af0b2a 0x78462082a7036e) (w 0x32c416782e30bae 0x1b943a5876b0eca 0x1afc3cb86a10daa 0x19441ce88e70d06)) (q (w 0x934474827f118e 0x211c46f88b9036e 0x3a1c43188731116 0xce473e836911ba) (w 0x15fc22240cd802a 0x1432024c1fd0092 0x6cc51088db006e 0x18cc236865703aa)))) (q (q (q (w 0x22e42ab862b0c62 0x259c38f884711be 0x8bc13b8797127a 0x21cc37282cd0026) (w 0x1b547438863046a 0x3a6a0d9c88b0d7e 0xdc3398a210c66 0x7566bd85bf0ba6)) (q (w 0x1aac20186f301c5 0x6ac31587470c66 0x6cc47281d50a9a 0x92459482cd0026) (w 0xc7c18e8235045e 0x237c45c827704fa 0x1e5452d8339108e 0x1d943cb893d0dca))) (q (q (w 0x23ac33f86bf0daa 0x33447188c711d2 0x218c46e8e7d002a 0x6ce44588731d0e) (w 0x1d940d986390591 0x21cc42388df1172 0x1b5400a8e8710c6 0x23ac33f86bf0dca)) (q (w 0x2c720d9c88b11ba 0x25bc2de8d7b006e 0x2e520eac20b041e 0x19cc2ed896f0c66) (w 0x16fc2e98415006e 0x1b043b381ab1af6 0x75451086910d2e 0xc741618a2711ca)))))))) (q (q (q (q (q (q (q (w 0x22e413b827904fa 0x238c19c884711be 0x184c0d781b5035a 0x7f63218674806f) (w 0x236c55e89b9073e 0x155c5be881f025a 0x17dc2ed424d91c2 0x1a5431987670cae)) (q (w 0x174c20a803b0ce6 0x1fea13ccd7b0b7e 0x9e2090c1210c6a 0x25bc0ea86951a3e) (w 0x22e416587210146 0x75619c8121108e 0xd1213cc33906fd 0x9e208fc6f5023e))) (q (q (w 0x23940ea827d85c6 0x238c19c8ad7049a 0x1b9436a879514b6 0x184c3cb893d0d7e) (w 0x8a453288e483ab 0xdc0ea81d903c2 0x1b543ca8a5b11c6 0x1dac3cb893d0d7e)) (q (w 0xde0da81ad0d42 0x38c34b82ab0de5 0x1a4c2a881290e92 0x82c0cf86ab08fa) (w 0x22e439080a30462 0x1e54515884711be 0x1e5c49e86bf0daa 0x75633f827f15ae)))) (q (q (q (w 0x16c40ea827d1d31 0x75633f827f15ae 0x1bcc2718e6d01c5 0x1a44155878f0c3a) (w 0x1a2410587230d52 0x28c4b786950002 0x237c45c8e190e42 0x1b543ca8a2b108e)) (q (w 0x1e5c49e86bf0dca 0x48413e827f0cfe 0xce456b81d511ca 0x9fc33f879514b6) (w 0x18dc34b400191d2 0x2942a8861d0e92 0x1e54515819f08fa 0x38c0b4881e81c7))) (q (q (w 0xc84116819f0d26 0x40f081df03b6 0x6bc01b88e904fe 0x1a7451581b3036a) (w 0x23ac33f89670f2a 0x222c42388df1172 0x2374743886310e6 0x606680151cfa)) (q (w 0x3b044ea8b1b11c9 0x21cc13b827f11d2 0x109c58d85f0806f 0x18f46938ea511ca) (w 0x3a1c431888b1d82 0x39f41ce80150672 0x38e06688e30002 0x1d20cfc7491d79))))) (q (q (q (q (w 0x115c3b080131d22 0x8cc300892d089a 0x1a9434b81d303ae 0x175c0f081df033e) (w 0x1d9416482cf054e 0x28ac42388df1172 0x1afc37286d50f2a 0x4e34186a10ed6)) (q (w 0x92440f8bc301a1 0x207a0d9c7210462 0x75642388b9189e 0x17fc2fe83d10b39) (w 0xe320ebc20b041e 0x4840eb86bd023e 0x1d543bf819f1d3e 0x6cc74c82a703aa))) (q (q (w 0x21cc42388df15ae 0x239c328833906d2 0x1afc36a8a2b073a 0x296c01b86a10ed6) (w 0x386208fc8e30f2a 0x1d2434a82a7014a 0xaac30d861d0aa2 0x7840ef81db1d7e)) (q (w 0x4c0da81af023e 0x1b9401b80e311d2 0x1e5435f8a5b1456 0x222c42388df1172) (w 0x1944471801510e6 0x1a0c7438863019a 0x39f4000839d11ce 0x30a42a9400191ba)))) (q (q (q (w 0x1b840a5874d0f06 0x177430640138592 0xde068881e802b 0x1a42052c4a31d55) (w 0x153451d40cd9d22 0x47e0ed80cc81c7 0x2bfa090c9331961 0x8742e6419f87e2)) (q (w 0x17b45d941b38422 0x35e20eac60d0c1e 0x9360ea81d788c6 0x34fa13ec0570135) (w 0x70464982db0f4a 0xae415a8672863f 0xebe3d28d40871b 0x2faa1e8c54f0c3d))) (q (q (w 0x6b46cc441596ba 0x11f6073899288af 0x36bc75283e11681 0x155c5b34553938a) (w 0x16762328a668b2b 0x176a2ebc44d0c01 0x119430745db9692 0xfa422245ed8b46)) (q (w 0x17de3248d028be3 0x2d0a31ac7910c01 0x13dc33446398b3a 0x16fa352c3090b4a) (w 0x1802354c79514b6 0x31c43b584d31502 0xb6a355c44d0d42 0x15da35ec2af056a)))))) (q (q (q (q (q (w 0xa4c5f146e1874a 0x1bd62908afe8de7 0x2c62390c3f114b1 0x1bac4b74755966a) (w 0xc046c446eb83c2 0x3952049c0930ecf 0x39f417f88491446 0x288c1bf477f8002)) (q (w 0x2e423bfce7d0efe 0x32c615479183ea 0x1c0058d18908f 0x4d2431cded001a) (w 0xcd209ac68f0d5a 0x12f2439c221042e 0x147a463c3870716 0x20c69c448f891e))) (q (q (w 0x23961d0844491c7 0xd0a473cc890d7d 0x179c2e643439be6 0x23a61d48a288bcf) (w 0x199a475c1f71bfd 0x8646ae49339776 0x20c12349938442 0x12e45d5861c9447)) (q (w 0x1e5c171872b142e 0x3a0a513cac112ce 0x3ac4d14a2984ee 0x1ebc22687ba9477) (w 0x7645674a499a2e 0x365411a857d07d2 0x13ea52cc1b70752 0x199c33284a307c2)))) (q (q (q (w 0x299e12f824294cb 0x31243e54acf83d2 0x29c43e74b1b85da 0x34c3e142ed85da) (w 0x38a2538c4b101a2 0xc3c3334b1d8016 0x7644734b298c92 0x2d2631e8b1891cf)) (q (w 0x2d967528ca51a4d 0x51a5c8cdeb13a9 0x17225cac00d0016 0x2f7c30e4bab9802) (w 0x208441784751767 0x2f7e33386331787 0x2c3c19889cd0331 0x17946fa85cc97c7))) (q (q (w 0x2eea600c53b03e2 0x26344594c298bc6 0x157a624c46d08ea 0x26aa627c35506a2) (w 0x239c19a4c91836e 0x32961d08c2c91cf 0x37a265ec30110c5 0x39343394d1786aa)) (q (w 0x32f416e4d1986a2 0x347e5008912997b 0xcd269cc3010abd 0xd5410b8be90a26) (w 0x69410b8bc89a7f 0x240ff8c769793 0x2f2468186490536 0x35e66ef83309a83))))) (q (q (q (q (w 0x367e33b85130665 0x172a52ec91314b9 0x2e726dccdeb163a 0xa2c4084b9d86aa) (w 0xa6a6f4c56d1bbf 0x17a40048bbb1652 0x15b419a8d4103fe 0x10540ea4d4190e6)) (q (w 0xcd45fb82110c8e 0x378a0eac35510e6 0x7542898df386aa 0x2ca427b89b89bff) (w 0x17140ff4e1d978e 0x1574439851f00a2 0x4fc33a83330cee 0x157662a853106ae))) (q (q (w 0x147c02885c516d9 0x19d4752867714c6 0x31542988357027e 0x20b412b86aa80a3) (w 0x2b6612b8ad88d57 0x2c5b6c19705b5 0x3ac7024c55800e 0x1eb2702c3091416)) (q (w 0x33b2714c8a100ce 0xccc408829110e6 0xc0443183551386 0xa6c31185d09c83) (w 0x37d61988c771bea 0x2d3a726c4ad13f1 0x2c7419b4b4f869e 0xf1c2684e5d9022)))) (q (q (q (w 0x39fe0f88cee9cdb 0x19ca743c5eb0abd 0x37d62f281f11bea 0x3a6e30684630a6d) (w 0x2fdc2f5826d0c8e 0x2e5419b4ea39be6 0xd547514b95963a 0x3a5e74b86769d47)) (q (w 0x17ac6f984a91d35 0x14fa74dc26d17ee 0x157429f4eb180a2 0x3af668b8cbc9d77) (w 0x2612761cded1979 0x2b846b44ec588c2 0x3b1e1248257105a 0x33ba764c1df1441))) (q (q (w 0x2fdc2138bbb1652 0x3b2e45586750ce6 0x1cd2766ca0b0aa5 0x78456b4ecf84ee) (w 0x3b4e5f488109da3 0x2b826f1c3651bc5 0x158c32a4ed584da 0x30342af4ed78ace)) (q (w 0x17a456a4ed99d0e 0x2ca473d8bbb15ba 0xc242308ed90c92 0x2f965f289c495ab) (w 0x173400a8b5d08d1 0x20445c84edb8bba 0xcec75f89069723 0x3acc48083271d82))))))) (q (q (q (q (q (q (w 0x23f443b81b7035e 0x76c48188bd109e 0x3bc57d4edd8ca2 0x67257dc1ad1dba) (w 0xa445d28e81139a 0x236c06f88749dbb 0x3b862ee86769dbf 0x3942623cc470669)) (q (w 0x3b8e31e89c518c2 0x3b961988d171639 0x270c7728bc91021 0x36e40f88bca9793) (w 0x3b9e7608ee59792 0x2f22774c3570661 0x3bae5e386771d4a 0x199a13ec26d04f9))) (q (q (w 0x2ca47734eed969e 0xa2c6bc4eef9386 0x199c2148bba9de3 0xd3c5a7815902aa) (w 0x25a214c0c3061e 0x13d45b24b4f80b2 0x10442854b65938a 0x2e940ce8e809de7)) (q (w 0x116c04b4ef58522 0x381408a80571776 0xc24505802d01d6 0x9f44084e0580fa) (w 0x71467d4ef788c2 0x33ee01680eb00fa 0x1c2ac83531c75 0x15a40ce830119f6)))) (q (q (q (w 0x14ec1488e811dea 0x25a77cc1370276 0x15c0ad4efb888e 0xc00281469dfb) (w 0x43425389f8828f 0x20445ca44a7822a 0x15c108809493f3 0xb46d680071bfa)) (q (w 0xd4c0f74b9597aa 0x1c006873883df 0xd441aa8e5c8e73 0xb7c00e84a69bfb) (w 0x532253c0eb161e 0x9f272ec003000a 0x38cc3b4427d88c2 0x1c0068deb0016))) (q (q (w 0xb45a78d509dff 0x36143334b4f8346 0x36166a88bbb0062 0x355a59bc26d166d) (w 0x2b429a8b411776 0x15c1b281a7017e 0x361429a86749e03 0x3616187864906c6)) (q (w 0x116c1cf8bbb1a89 0xd9477e445b88be 0xe7c2d386689a8b 0x9fc3c04efd9776) (w 0x3c16062839e9e07 0x2b72783c031013d 0xc2450586a51022 0x14ac06281569e13))))) (q (q (q (q (w 0x3c2e061810c8a57 0xf9456e82d70229 0x199c323839f0d4a 0xc245058bbb0cd2) (w 0xd9429a8bd89e1b 0x3b34786894e97b3 0xc240d2836517b2 0x199c7848c069d9b)) (q (w 0xc245058bbb1652 0x30c1b1842a980f 0x31564088c548857 0x3c2600683091416) (w 0xb7c003801d1e15 0x66c5b64f0f81d6 0x4e609e813916db 0x3c261848a0b1e11))) (q (q (w 0x3b347848d850855 0x10ae29883091416 0x10ca784c8691249 0xc1e34bcf979e) (w 0x8d21e3c40909a2 0x38ea788c2c9143a 0x3a5474d4f1386aa 0x39635380e49e2b)) (q (w 0x1342353c2911979 0x45433c801d0b06 0x262c6f0866705be 0xd9469345838612) (w 0x13cc2c14f178bca 0xa1c6f0458381de 0x30c0884f198602 0x8bc53c832a9e37)))) (q (q (q (w 0x1ffc09f88e694f3 0x1cc0b7836f06da 0x5f43d3853b1196 0x118476c48e78672) (w 0x1a78ec8ff1b0a 0x111c5a7809d0422 0x163c2d089050c02 0x1f401683c10b16)) (q (w 0x6dc09b81991202 0xccc19889cd035a 0x1b943b58277059a 0x37c35f86a11582) (w 0x116c71c4b4f91fe 0x4ec0f7805515aa 0x283422dc9a300f2 0x2d3c43b83091c0a))) (q (q (w 0xdbc1b5836d0ffe 0x239c29f816f12e6 0x237447f87a70672 0x21ca1b7c17d1212) (w 0x18430681690232 0x239e230827d04da 0xddc2af8257120a 0x2c8a56ac2e3061e)) (q (w 0x9dc161833103b2 0x95c23a8377144e 0x3c742a98905120e 0x1a7437e8ad51342) (w 0x14fc47689670d7e 0x242418d88ff0f4e 0x157a161c8dd01be 0x8c40ec833506a6)))))) (q (q (q (q (q (w 0x2b5635f86d50ffe 0x4d4480803b179d 0x241405381b5036e 0xdc412b8ac11b86) (w 0x1b940b48ad50492 0x259c35f869d0e36 0x4fc465842900e6 0x1e9c16184ff0a76)) (q (w 0xc6c47f88bd109e 0x5bc3ff89731212 0x3baa01dc8dd01be 0x241478e853f0a62) (w 0x21dc01d868506ae 0x1ffc4b9836f1212 0x116a01dc17d02de 0xc2450688ff1c0a))) (q (q (w 0xec1848a0d1d62 0x24240b789730ffe 0xa3c734403b82fa 0x157a053cb931346) (w 0x19445068edd1bce 0x17f41078342826b 0x11142e38d78841f 0x83c482846111ce)) (q (w 0xf042c6858b0b1e 0x4dc0b489a300c2 0x273419983310232 0x23f419c836d0546) (w 0x25cc340831b109e 0x83e13b816f0ffe 0x49c2af829f18a5 0x8ac482816911ce)))) (q (q (q (w 0x2404107837704ae 0x6b40da81b7035e 0x1bf4372876b1b86 0x1afc3508ac10d3a) (w 0x1e9c29f88ed12ce 0x1a0445e884f11fa 0x37c0b787ff12e6 0x157a107c8dd10ee)) (q (w 0xccc151c353069e 0x83c09f8ac104ee 0x194443b86b501be 0x1ffc46e803b0d02) (w 0x353a107c17d02de 0x19444808937146e 0x4dc4d142c38672 0x341425e436f8276))) (q (q (w 0x8c423a81ad02ca 0x7644838555045e 0xdbc19983350522 0x14ec4768cfb014e) (w 0xa0c1808adc814f 0x349401885ac88b7 0x157c02b826d19a6 0xb0c482846108b6)) (q (w 0xce41b5836d014e 0x1b544b3872b0ca2 0x1a843c1876b0d7e 0x83c0b787ff12e6) (w 0x237401d86810f4e 0x174c67642c382fa 0x3b74480845b1a9e 0x1cac29d8651014e))))) (q (q (q (q (w 0x1dac35f86d512ce 0x283446e87a70d42 0x95c1bb82e31342 0x25cc35f86fd0636) (w 0x1a043d3816f0ffe 0x4d41418be2814f 0x21ca09ac53b141a 0x9f4306807d06de)) (q (w 0xc041bb855f0492 0x4d22d6c46105c6 0x29c48285ad0546 0x1a0435f86fd0586) (w 0x5bc3ff89730076 0x311a053c20f02fa 0x3aea09ac33906da 0x19440b787ff014e))) (q (q (w 0x157a01dc17d0076 0x349c18780a78bca 0x240a107c8ff0aa6 0x1b7c16742c38bba) (w 0x2d0422f8e5a8b5b 0x18f41078ea51a06 0x83e78e88ff1a4e 0x241c23a827f144d)) (q (w 0x1a740b48061041e 0x3c74482868512ce 0x37c29d88ed025a 0x30ec19e8a20841f) (w 0x1bc0348eb3035e 0x1a7437281691b86 0x1ad44b386bf1582 0x37c4b9820f13ca)))) (q (q (q (w 0x213c47e87a710ee 0x23b409688dd117a 0x5f401d888f0a76 0x19d415e855e841f) (w 0x1a067668c070a6a 0x3a0236fc2bd1461 0xf22473c2dd01ce 0x174422280310b0a)) (q (w 0x18402a8405012e 0x32c07381691346 0xf2658782db05ba 0x1a7c5918c310655) (w 0x28dc69149cd8d7e 0x28de4848901126e 0xa4c62684051345 0x1874526850895ab))) (q (q (w 0x2b544734a4d88ea 0x33ec52689070aae 0x23741b5831d146e 0x240c0ec853b11da) (w 0x32145f5431d83c2 0x25a56ac44708be 0x41c4d18b4f80aa 0x273403080eb01ce)) (q (w 0x1b540f0896f14f2 0xf22083c6bf0d3e 0x27340ec831d1d9e 0x1e0c4b3871f0d3a) (w 0x41c4818797142e 0x23fc350876b15aa 0x23b4096897304ae 0xfa45af431d8a76)))))))))) (q (q (q (q (w 0x14843398aff1462 0x28dc2af8bd70bca 0x240c18e82e30602 0x23fc12b8ad5020e) (w 0x25cc29d88ed025a 0x1e0c3b589670e3e 0xdb461d431d8d42 0x36e2083c1e1020e)) (q (w 0x303c2ee8673057a 0x241423081071206 0x25cc34089e5063a 0x4b447f87a7041e) (w 0xec447853b11da 0x5bc3ff410782fa 0x41e0be8107041f 0xc761b283630abd))) (q (q (w 0x5f4107817d020e 0x3afc0ed8230820f 0xb9436a8a170e2e 0x1e5c648836b05d6) (w 0x1a1412b8ac10d7e 0x3a1c483890504fe 0x23f43288d851d4a 0xf2633b88ff109e)) (q (w 0x6bc1bb824b1441 0x370c0948e99036a 0x1a7437e86e502d2 0x1ad44b386bf1582) (w 0x22f442788fd13ca 0x157a340c87701be 0x36141e48a7986ca 0x25cc3ff85310d02)))) (q (q (q (w 0x23fc43b80df02de 0x25b40b443c980e6 0x1a064b3869d0e6a 0x1c5c5afcc310469) (w 0x2f3e35f86d503c2 0x3c125afcb5f0649 0x14bc0ad815900b2 0x8a471e89010bda)) (q (w 0x2f3c4818b5f03b2 0x1cc47f86810232 0x1a7c36a89670e36 0x92433d874d0d7e) (w 0x8942f089028a5f 0xb825afc1d903c2 0x9dc0d68155020a 0x30ec19282350232))) (w 0xc042af805716be 0x1a7c36a80730a5e 0x82c2490d7e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227911766),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,657604719695413264),(9,1427412408315198748150302098860955677034430502),(10,132506923434160),(11,10847144907794660253719),(16,126456052375695),(20,1044962122311057582),(27,963870386016665623),(29,64684615741375763412688927),(36,38718451175941767950235793873742168235),(40,75263712908798533414658194),(41,8670956099179688108171),(45,923333041904107668),(73,534853270097682722958366417041),(76,133606435250206),(82,8892357585753643548848),(83,130307899949152),(86,990895282651816076),(102,16616688722534411402086030355577626634),(104,963870386016215063),(113,1666466567536140338),(114,118477903405421912725274630),(124,117659959230615),(125,1094492921246490777),(130,12103594752614338310032462404744347116148596223292312887091231),(131,64685169166215972836089887),(143,1115127104275570415033066199727847730701328394),(144,284744042757759839633534140430),(147,122407096840658888262115334),(154,91280799156778150899605518),(156,8080502667232071082118),(162,102265051635847),(163,119857237680263),(164,119859250954395),(165,3383607),(194,8412526040112952377441),(200,2170465435547780508135207559380998),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,104576031414278396255363103),(208,95117554827398),(209,99515601338502),(213,194621209362531),(217,129206173704365),(222,10847144907794660253702),(227,100067236438150),(228,126456052433063),(229,126455515504774),(230,126456052375686),(234,9187564041574429335706),(235,1085492868750647441),(242,13355924648406880313355),(243,10994736874783114616842),(247,842268248611438731),(249,869293696008462366),(254,133605428469948),(255,1053937981860438154),(256,1053944578930204810),(263,85768349949983),(266,7674638263316823285902),(294,75264524628591469214933137),(295,487303293079916755378264737578398718771210),(300,1099008064873668765),(316,12953518141),(318,8892262983769162653838),(331,837769598330101906),(332,1089973376620331187),(333,1089971177462849682),(334,1089973376486105234),(337,103916399468640),(350,134702322532448),(353,132507056816224),(374,1116998270905163831),(398,12684861536),(399,1040432681274704047),(401,93693927983656080322551830),(417,247606446115881701997610811420),(439,842259452384034912),(450,911190366955408677275857461328),(454,15839207605),(456,282280555275775397087943393298),(462,16712081601),(471,828762948562706598),(472,12027736546106405347334),(473,12027736550504451858438),(475,7674777890850203615367),(478,4722884455657577693222),(479,1040455773166624934),(482,4722780864068108902429),(483,38219726978965011892785803203463151766),(484,298119258586418318508920951042228852482079),(488,13651108587333000773682),(493,136903225057464),(508,12175328513094859710474),(513,122406174417886809864421391),(522,8892393618398416175280),(524,269902968788200383292715319340),(527,129207784546474),(529,130307765969102),(530,53199082445646305766228104),(532,75264044828580924338946201),(533,75263712782685098592149657),(555,8744810635517526138919),(557,8486344547654174097561),(558,1121528814205788361),(563,96768768532615),(564,941365585442832528),(565,131955691233424),(569,2332724719933924086383570313297926),(574,64684283546847403920375894),(575,12470512451469814947858),(577,136355549880529),(579,69518842685763405895426071),(581,136353804386393),(583,599229478014840648822615654546),(584,133055739748507),(589,119861331779735),(594,133605831155925),(595,828762947220349063),(599,73752592536779443454320793),(608,869296444452053046),(626,1103483076057931942),(629,9187518998433074962585),(636,136354006221005),(650,1121529913650462902),(661,8080633257327412322444),(680,194620672491619),(681,9187573048773751275677),(682,16242262243),(684,15705358563),(685,16242229475),(686,1117013116661907613),(687,12081004640),(705,9187446924894105092249),(714,1094503917570941109),(718,1085497268072161425),(719,13282196226605859799080),(724,136355549880550),(725,1121530463741853880),(726,16624574905800796888285198),(727,136355549880520),(743,113259361722383),(747,111225898279992692725899312),(748,269902968788159846498022473772),(749,277331515718200797126260490274),(751,1085496716705767594),(755,1058458625931321514),(758,1085494517279621265),(760,936862535235256395),(763,9187559541273404022956),(769,85768014356507),(794,576522881690370096),(796,72846488535441069550313617),(797,1675405039931916340),(799,684613670324084766),(807,1117027414004367540),(816,131957033476281),(828,134704335896755),(829,3473536),(832,455617247535904041732581572622),(836,14351864145614343323654),(837,8633913992245169733770),(838,14499438098204019736582),(839,14647012050793696149510),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,279805884750272098667825020966),(845,3481969),(846,3514655),(847,3547451),(848,3383424),(850,1121523314298642585),(851,73450656099160081095139478),(852,576519582752784426),(853,41377089612631453026841373864213471262),(855,1562766114872803342),(856,2547999),(857,120402966142999),(858,1116998272918749241),(859,3547423),(860,14647165183078376472610),(861,11548112178695171801122),(862,103916131229862),(863,3539072),(864,3187043),(865,56826413437437686706446470),(867,3285287),(868,2711851),(869,106115221545133),(872,2482304),(874,3547439),(877,1876188),(878,163354646046384696539016463816118745096239),(879,74962440810703991325704288),(880,13208337187768711635017),(882,3547447),(883,1121496924475826326),(885,32340979549718945017839630),(889,1094498968963309715),(890,12766142244557404200991),(892,9663930393),(893,316932297315487608762469318694),(894,3547457),(895,1950088878576943126),(896,2028448957264014187361744988487686),(897,1058448728514674830),(898,511805949951477851509452113648690531991618),(899,15052993570294320398402),(900,3187015),(903,262473514573395310948597170186),(904,1121502422637977753),(905,3023183),(907,4722848401019082522671),(908,3481935),(909,3514703),(911,3514715),(912,109411771653779054783848495),(914,2842967),(915,3449175),(917,3514711),(919,2028466291749516060052333485178886),(921,1562807901146923050),(922,576493741612089370),(924,1026919682630877200),(926,13023977843319485694008),(927,3514721),(928,11437373169657520209951),(929,1360184397399375886),(930,80273610948638),(933,3449191),(934,3481959),(937,134156257861819),(938,5050924179499536233848791589667030),(939,32644945066125572801159182),(940,287236849716500806075570118703),(941,69823878608786598065922194),(946,11142108172536586280998),(947,7969817698090674757768),(948,1035908187906162790),(950,3088753),(951,1090000867430719627),(952,134702725243050),(953,287236849347309189185243791398),(954,927847080649941007),(957,950361788171845811),(959,117660227608662),(960,1089951383434608754),(962,13872496542763753201752),(963,1026942225639637192),(965,1080944184179867760),(966,702641815480746012),(967,576527280542253112),(968,846779546028187787),(969,963870386218524806),(970,3408000),(971,3440768),(972,1117018063994454136),(973,2809984),(974,128654941454442),(978,96768768655499),(979,1425454),(995,684627416971264024),(1014,837771247530205330),(1015,74962256293719262833090758),(1032,125356406628524),(1049,12987052816778924785689),(1051,100067639132214),(1053,102266662387770),(1055,864771402066083904),(1056,1085489020191482032),(1058,113261778665550),(1059,12618253053189092474967),(1060,117659825176662),(1062,981864992377716826),(1064,106114952462382),(1065,1053937981860438171),(1067,1035943925054292115),(1068,65893393987040003142942866),(1069,101167351906343),(1070,284757342233196325944452268046),(1071,133605831188693),(1073,8412557571359268765846),(1075,12765628834750780817487),(1076,9150422825756194070571),(1081,130304678666394),(1119,126455918198886),(1123,188022327369750),(1137,1040445325188653191),(1138,936862535503691847),(1139,601707171445247327774319198361),(1140,108202661326189092844003375),(1141,8670811983992216232071),(1157,93695994235173915207327791),(1174,7464827993182210142120248600821803),(1175,12322934001327489499206),(1176,125359158403281),(1177,9187577552374452387993),(1178,2941231),(1179,1117019159009239136),(1180,1117024659184681049),(1181,846779546229465235),(1182,3449209),(1183,837722313356206107),(1184,1094503917638443206),(1185,1026940026482163865),(1186,3088695),(1187,576511335945879578),(1188,508960090381549647),(1189,1080943081916342302),(1190,2028448957264014187371642338213922),(1191,8929061902373466046630),(1192,576527279736946744),(1193,544999334170386520),(1194,1026940026280878283),(1195,12359895052267089952816),(1196,1053962173196869770),(1197,1026937277300465809),(1198,11142297321521979711530),(1199,828762948495417479),(1200,316946806196318497931247566862),(1201,1094478076094898346),(1202,8855419025868775497821),(1203,3506304),(1204,2547840),(1205,1058439924568932382),(1206,101167351095319),(1207,11142315338119512449038),(1208,91280762353385084899541006),(1209,1179713),(1210,1094477525801844870),(1211,11437526296992653131814),(1212,136355079839911),(1213,13577348635934796931113),(1214,968384434159337639),(1215,1062978716488294539),(1216,837771247731761298),(1217,16375980203),(1218,132506923630800),(1219,1044962122311065775),(1220,559606930624056423382736355374),(1221,1121523864993988761),(1222,136905506832562),(1223,869297544836251801),(1224,103914385440826),(1225,1121528813870096557),(1226,103914385440798),(1227,2744448),(1228,3449143),(1229,27808651491857247890653210),(1230,3416379),(1231,17833500702891379806879758),(1232,103914385702970),(1233,80273610948704),(1234,14765531309),(1235,1040432131049119914),(1236,3481903),(1237,576487143736918030),(1238,133605831123122),(1239,4340945744509329376183600873127950),(1240,792729753295634571),(1241,106115489980589),(1242,12953444525),(1243,1040432131183337622),(1244,125359158419656),(1245,9187451432340009681032),(1246,132504104698029),(1247,14315123807345938333762),(1248,16174817453),(1249,1876156),(1250,136905506881720),(1251,1058466321573306507),(1252,133606032556210),(1253,16309330098),(1254,455617247535899532086714122266),(1255,1058448728581857446),(1256,1085473625686343855),(1257,2580791),(1258,136905506963634),(1259,1094504467595583658),(1260,3416411),(1261,128101762514974),(1262,136905507012824),(1263,16644055070),(1264,16644055153),(1265,132504909906065),(1266,16644571265),(1267,136351656714294),(1268,1044962120432017583),(1269,1040432130981970062),(1270,1089921143441874974),(1271,9150666030030670061632),(1272,13208413754460270542886),(1273,121508115734677),(1274,1089999759597133854),(1275,1053905541636317280),(1276,8412697185146740506780),(1277,8080597228530393317516),(1278,981870487116439579),(1279,136354877939814),(1280,16309330130),(1281,932347939015483531),(1282,8892371093803075444872),(1283,9150670557827942875312),(1284,16644964481),(1285,16711983288),(1286,842274297670213779),(1287,132505715417264),(1288,262466865186225991416331452422),(1289,129206173802669),(1290,1116994424628682904),(1291,3449203),(1292,792727552393306248),(1293,103366643761203),(1294,103366642786347),(1295,102816753819802),(1296,16616688732438838669006218255830958086),(1297,932341341542989959),(1298,75264229494205337832972438),(1299,616532829433490040237800701974),(1300,1396214301983170582),(1301,3416435),(1302,132506990542897),(1303,11142315338119445266446),(1304,9150688575525389566132),(1305,1085492868750647503),(1306,129207784136843),(1307,511845829367504646126990922097503871893551),(1308,132506923581610),(1309,6752197464743610499168),(1310,1103503419372044444),(1311,16376365117),(1312,18136064262251954405949466),(1313,134156593750236),(1314,864757652734271518),(1315,1117027414004408500),(1316,1080977169931051089),(1317,14765433011),(1318,916180208091071804554520969242),(1319,3481963),(1320,15839494325),(1321,103915594293390),(1322,134155184119989),(1323,11585073225236054728730),(1324,487339850825477463171564712908468257021966),(1325,3416427),(1326,133052987965554),(1327,15839232117),(1328,9150449805020680085568),(1329,1103514963975757970),(1330,9187577548526832779416),(1331,788225053955334286),(1332,13873054995715153657912),(1333,108207753244613107694452806),(1334,134155184119995),(1335,136904768413877),(1336,819738700904062999),(1337,1085494518957596873),(1338,1080969475833340048),(1339,74962293209726508034818248),(1340,103915929706592),(1341,7084387452663326171179),(1342,71333707672649395509747776),(1343,1026942225236975816),(1344,136903694680169),(1345,864792845495984280),(1346,75264635363109006095352008),(1347,1914089222441615402),(1348,8486326530506415587462),(1349,12953493680),(1350,9150454358654328406168),(1351,1094477526070509718),(1352,136905573728361),(1353,1094477526070542490),(1354,869297544030929050),(1355,12953518253),(1356,1085496718115152076),(1357,977398780709625990),(1358,1099010266179010764),(1359,1094498968359362743),(1360,828762948898046099),(1361,4722848418613416312911),(1362,616567590700032066020191707281),(1363,127007620407462),(1364,1099011915513651410),(1365,134155184087213),(1366,106114483200145),(1367,13873054995715153789016),(1368,1121528813870252208),(1369,132502963167313),(1370,104576031414278396255133725),(1371,13872784779737511657560),(1372,35063091961364546388115530),(1373,164715443065075300034506961113725666656290),(1374,129207784661197),(1375,1121529913046163639),(1376,576491542320398358),(1377,12953518237),(1378,13577312604388730871887),(1379,8966176068551893532811),(1380,2842927),(1381,576509136654090262),(1382,106115422945437),(1383,842269349196734606),(1384,4722762847470307696671),(1385,73450951463264433928257724),(1386,7464491297975740723085285736194096),(1387,576493191252230170),(1388,911162558709718153209076785199),(1389,69520909405732027682111622),(1390,1035929081647349934),(1391,4722776342874684735519),(1392,132502963724318),(1393,34760233285634986286137366),(1394,13208413754460270772294),(1395,950360688727310483),(1396,1121529913046130869),(1397,8560329705974331457736),(1398,1040455772629491847),(1399,1117025764669882573),(1400,1121530463808970968),(1401,136905506963666),(1402,136905507045596),(1403,55501394696090505583584120917939585054),(1404,11584965138294637936671),(1405,33800726919230262850406003751590338140195971719194),(1406,1121529911972389045),(1407,12765561280205473407007),(1408,134156726853715),(1409,16376496221),(1410,133606502260949),(1411,8707921672962785788108),(1412,100949475365906288218857546),(1413,129756131057852),(1414,1121528814205984976),(1415,101167352135815),(1416,1121530462130938039),(1417,131957033582792),(1418,2842752),(1419,1094478076094881962),(1420,9003105606939157643476),(1421,1116992773347090489),(1422,125356406571179),(1423,75264635322574957228515506),(1424,1540340484101824594),(1425,576487143736950822),(1426,129207783759947),(1427,134155184070813),(1428,136903694655641),(1429,12618009843415447429145),(1430,792729753094414482),(1431,13318846477486608433158),(1432,132504104689837),(1433,2068998919981883390543564107759622),(1434,75264598469623057699586261),(1435,1085496718383227025),(1436,1117025764334338260),(1437,103366643630131),(1438,106115490046105),(1439,827042477460455760500823244872),(1440,125359158263965),(1441,1062974869808316573),(1442,129757137477805),(1443,1099011912359174291),(1444,9187573047676253159636),(1445,113652604392412726822567977),(1446,1085494518957662409),(1447,7674552679528794251400),(1448,132504104698001),(1449,132504104444049),(1450,106115221397534),(1451,1121523315976626377),(1452,1121523315976560841),(1453,132506990485703),(1454,132506990485680),(1456,931043344366741608341088960596),(1457,133605831139541),(1458,75264598370518574176632985),(1459,133605830877365),(1460,8296332496021207130562548075782162),(1461,127558852821063),(1462,828762946549137542),(1463,1085497268139172013),(1464,1085496717980950733),(1465,8412584596255030878347),(1466,1630361895557636173),(1467,95667981393966),(1468,869298094726283417),(1469,106115422847129),(1470,127008761258150),(1471,106115422830746),(1472,986391685037965469),(1473,73450951463264434129682638),(1474,1094504467058360499),(1475,8966180594142089273498),(1476,8929066404873044705419),(1477,132506923507913),(1478,133605830910133),(1479,601710194387003692096840892604),(1480,1121529913180324012),(1481,1058449279075721355),(1482,4624852434824613506636519459397767),(1483,1085473625149415454),(1484,12618036865563303231567),(1485,70729097265498520244568235),(1486,129205167038618),(1487,1058452027854921882),(1488,1103452285570842680),(1489,73148904475794366233428169),(1490,1094477526137757831),(1491,1414224295265525810),(1492,8929061901822569136274),(1493,71335294353922738880110792),(1494,136905572950073),(1495,12618090908207934595091),(1496,1085496717980852429),(1497,576524531696025650),(1498,1121521666105204940),(1499,74962330121231250302075057),(1500,8560329705974532849870),(1501,1121521666105114777),(1502,129207381868717),(1503,136902151209113),(1504,12953518129),(1505,73148055443625732250943518),(1506,129207381745837),(1507,136903963140277),(1508,8929291588153753649332),(1509,8929070911221921120426),(1510,576524531696156754),(1511,455617247536115711466703020046),(1512,911186135677808726171221499951),(1513,1121529912375042229),(1514,842273747780214938),(1515,129207381631133),(1516,13758734493),(1517,8670987648019868237962),(1518,38689869442725882091987023),(1519,5050919220182707050785755313356830),(1520,132506990280785),(1521,6936818046012461826194),(1522,75264598447101760423526553),(1523,8892393620597372199057),(1524,16376365229),(1525,1062974870412394684),(1526,1121530462130856089),(1527,1094478076094898330),(1528,1121529911972421813),(1529,6494033123002691993736),(1530,75264598451599862023159995),(1531,134156593365165),(1532,75264598474123358187970760),(1533,869297544769175725),(1534,8966153550553824026798),(1535,136901546647657),(1536,8670902063132998738076),(1537,8670987639222433071242),(1538,9187564044322335940742),(1539,9187397383648332578969),(1540,134156190711981),(1541,6936754980772325261457),(1542,1085497266528428177),(1544,75264192600716640590872729),(1545,134702725243034),(1546,846849518089030855946956030024),(1547,111829918476942290041921591),(1548,995415378108162204),(1549,106115422896298),(1550,93696068076206599713513494),(1551,1026942225639629000),(1552,106115422691473),(1553,1121502422503882782),(1554,851282596369686674),(1555,75264524642109967362801817),(1556,9187546031026962374809),(1557,12618090910408166268950),(1558,12618090910408166268998),(1559,8965964399367460831366),(1561,136903694680245),(1562,16376242364),(1563,9187577556774378307793),(1564,133606502006965),(1565,576493741612023834),(1566,13761568335255637671942),(1567,134153036505261),(1568,106115490054193),(1569,12765561280206010277917),(1570,7626800087267668160892827654226016),(1572,75262716622425737883443264),(1573,1058448728716075162),(1574,1094503917571096746),(1575,12685107296),(1576,1639371844329545772),(1578,8412544060560386654354),(1579,4722830383871055749162),(1580,134155184021683),(1581,792729752825897095),(1582,1058449279075868826),(1583,1085463729074946190),(1584,981904030141407378),(1585,8486322025257252274310),(1586,113643749955257344492838937),(1587,134155184021661),(1588,1085463728604979342),(1589,12214255641),(1590,106115490029721),(1591,106115020071065),(1592,6936484731804904448048),(1593,990894732896010387),(1594,14765400237),(1595,103366643761299),(1596,1085497266528559277),(1597,1573008),(1598,96218677100583),(1599,85768416772113),(1600,13651113095330338922551),(1601,1103514961828012178),(1602,13577871061738244931632),(1603,85768349671449),(1604,1950085030084952078),(1605,85768349671441),(1606,98416425255046),(1607,8966135548799832473746),(1608,4722830383871055749134),(1609,1040432681274695830),(1610,788210208669253766),(1611,1085495065357689003),(1612,8523413684433464967302),(1613,981868288160776257),(1614,1053944573828915243),(1615,1040450824424702118),(1616,8523422700980582056135),(1617,2089335797133173826439968242941962),(1618,12618469225971206258775),(1619,1098998170074448028),(1620,16711983320),(1621,129206173646957),(1622,15369437304),(1623,9150620988537844391975),(1624,11437499272096421175334),(1625,129754990026931),(1626,1630414672719790122),(1627,13060772240176380764199),(1628,127248150224389618356912184),(1629,127008760782983),(1630,68915671624574030218207382),(1631,1072111691360620170398830813226),(1632,1035927976296177703),(1633,1040450824827379878),(1634,1121528814205796553),(1635,12322888959833724805134),(1636,111225898279992691517685777),(1637,12617969311018801094687),(1638,968374537145409671),(1639,1080966175620202523),(1640,1085496717980590253),(1641,7674710322558048206879),(1642,12322934001327489499150),(1643,1080994218401956011),(1644,85768417058846),(1645,1089970077414080626),(1646,8412584591307564245134),(1647,68915892971992665942253714),(1648,1026919682899566764),(1649,12081004574),(1650,15839232093),(1651,846779546095444138),(1652,846779546095444141),(1653,1117025764266959021),(1654,1117025764334076084),(1655,105565197271104),(1656,7084391996402578055232),(1657,824256600088977543),(1658,8043645166094993940544),(1659,102816283992218),(1660,1116998273120755879),(1662,8523413693231168536710),(1663,8486466149785069477952),(1664,102816753819818),(1665,1099010266178748588),(1666,127008760971335),(1667,8338793110309358428224),(1668,8929066404873380405418),(1669,995415378779332754),(1670,6862977020473640075402),(1671,15369715868),(1672,129207784399021),(1673,129207784300717),(1674,842269349196808334),(1675,130304678707373),(1676,129754922934453),(1677,9150566928848098377817),(1678,132506923630768),(1679,15369650290),(1680,12322906976431257542726),(1682,1085495067438088337),(1683,136905507045564),(1684,7600878270131204579382),(1685,12953542832),(1686,106115422945461),(1687,8855491101059899105452),(1688,73753330280427306270163115),(1689,1080970025991839919),(1690,1058470170803527855),(1691,995413179554291858),(1692,833266547921461344),(1693,1040455770549117063),(1694,788210208870621214),(1695,1099008615904665773),(1696,338961451407637692144921321534454697771161),(1697,1026935627428765867),(1698,990887036314665105),(1699,134703127953589),(1700,130303873360038),(1701,932325396946477086),(1702,70729023428980979902275750),(1704,9187397382547679944840),(1705,1085466478122246174),(1706,134705611301043),(1707,7969898747490334834833),(1708,106115422945456),(1709,606664070385771537973663629468),(1710,1121528814205984944),(1711,132505178316830),(1712,576504738070741006),(1713,4722848418062922276878),(1714,85771571175454),(1715,136905036882101),(1716,136905372303390),(1717,105563317608478),(1718,83569393803294),(1719,851283140420313118),(1720,100949106403997718168330257),(1721,134156593750204),(1722,83569393516561),(1723,12765628834750780792858),(1724,8633923006042299809964),(1725,13355929156955920621615),(1726,1094503917571219657),(1727,129208119345182),(1728,846779546430816403),(1729,8892199938323725557814),(1730,9187505468938736836753),(1731,7121262966551994310710),(1732,7969822201690302128264),(1733,74960522101592658407694488),(1734,9150634525729301405844),(1735,73146875099735434166681735),(1736,12953518261),(1737,13208386729564038815782),(1738,100949106358957323512569887),(1739,106115154485424),(1740,8744810635517526139046),(1741,130305752514731),(1742,13208337187767973437478),(1743,1062969921200677042),(1744,851281496925184150),(1745,8671001163217602461900),(1746,1058471821681836238),(1747,129207985979598),(1748,73148498426727470214791335),(1749,16175112368),(1750,101167351849095),(1751,136905507012792),(1752,601696894284350887331099623488),(1753,792729752087707787),(1754,1117024664487215270),(1755,1040432130981437511),(1756,1062978719977996460),(1757,9003105606939359002838),(1758,106115557064734),(1759,13892272158),(1760,8707921672960638042284),(1761,11437373169657520111647),(1762,1094504467058622643),(1763,17115838912022541379696567684838801414),(1764,927820695659610193),(1765,9150675058121249792105),(1766,68915413334124900717248646),(1767,136351522848888),(1768,103371201321300480420937750),(1769,747786514375139103323181146126),(1770,12765628834200420999194),(1771,13355924648408021327914),(1772,1058449279075877039),(1773,869297543829381259),(1774,8412584596256037666991),(1775,1094500066327421100),(1776,968375087236792473),(1777,132505916514461),(1778,13651113095330339184727),(1779,9150675064173530349741),(1780,1094505014129746092),(1781,15235186860),(1782,1026923531660058796),(1783,8412526040113690525830),(1784,869297544769167533),(1785,132505916629165),(1786,581897711858115771405358702748),(1787,113643749955257346237980728),(1788,1932092074401251350),(1789,1085463728873414798),(1790,125357010673818),(1791,9187564041576576934061),(1792,68915893003520062491336849),(1793,8412557571909225906326),(1795,8634121186418619629703),(1796,136904030462136),(1797,824254950485901447),(1798,9150675035035935318189),(1799,1058470169125691562),(1800,1040432681274720431),(1801,7121285486749288890539),(1802,8080516174183870578843),(1803,927798153926205470),(1804,11437499272096421175318),(1805,1022419932166848682),(1806,9187505489831471259801),(1807,1121521114201645228),(1808,102816485359770),(1809,576504187979350030),(1810,98967590469656),(1811,846779546028318867),(1812,7600923328665922953231),(1813,14429143118),(1814,8486430115490425069607),(1815,10201333825),(1816,981870484633411611),(1817,9187564043226314096814),(1818,981897975645864011),(1819,8892357580805304287377),(1821,8966176069101918019757),(1823,851276548451680422),(1824,614087175157182200327009673366),(1825,14905496164052754554914),(1826,968367938397724810),(1827,134703060787329),(1828,6288161053426657854351766192578582),(1829,106115489980561),(1830,134702188167317),(1831,927794302950825999),(1832,1099011913835569335),(1833,7564011833272860573837),(1834,106115489964177),(1835,1116998273120706712),(1836,1067480117562171565),(1837,1067467472507117710),(1838,119859250946183),(1839,1058470171944239243),(1840,1040432681274515591),(1841,6863017558368784269427),(1842,123617129618052973334986786),(1843,6936682921528617214091),(1845,1026923531458723979),(1846,569517707998579937309006938246),(1847,1058442681200525451),(1848,932341891634380939),(1849,8523413693231168536719),(1850,20106601885204116591857456178595725346),(1851,70729798237268071574225031),(1852,117570471193471488694116358),(1853,1121530463808970936),(1854,14362869846),(1855,8670834508588362588224),(1856,8966135553199758000274),(1857,1396207697397170198),(1858,132504104698031),(1859,132507057422432),(1860,96768768688167),(1861,18136064199188363872485390),(1862,1121529912375124149),(1863,16617053857906804222980013733877866502),(1864,117570471175457090184601610),(1865,1085473625216540847),(1866,8892357567608949940381),(1867,8892393618399087263920),(1869,72845824258977091034513553),(1870,12765583798204147130397),(1871,112443752355270242096021554),(1872,9187523509178923942041),(1873,75264524583541728844415121),(1874,136905506914492),(1875,4722884429816101527578),(1876,13872496542763753201720),(1877,72846193342493848220860592),(1878,11437526291494759424041),(1879,6125995818629887504838256025092110),(1882,106390195037559124419805257),(1883,136902151209141),(1884,136123914015001899112730721856100543578118),(1886,71637267369738137735733398),(1888,1121529913650503862),(1889,8412557571358731739286),(1890,1085496718383505553),(1891,1121432044631875614),(1892,136123914096138966376609638435557791252486),(1893,75264635367591712316923968),(1894,75262495284060487010197657),(1896,4722848400468722704410),(1897,1099003668169392307),(1898,132502762168350),(1899,1693423836756484184),(1900,1085481871486361696),(1901,8892389102701946159248),(1903,8043744286519219970071),(1904,132506923532476),(1905,616567589851405254896435781778),(1906,73148683083323790243315892),(1907,616565172479444422499275030708),(1908,102816283967645),(1909,1121517266112307382),(1910,75263602106724806187786394),(1911,616565172479390379303746584729),(1912,73450877464594764864536748),(1913,12765561280205943316506),(1914,601704753445912548736354107530),(1915,596756015345034119229845151886),(1916,4929155434592981127362519925727377),(1917,653100020690649169),(1918,75264524628591471094071449),(1919,616566985757286210019001729126),(1920,75262015551609433834545297),(1921,73145399157525008074858547),(1923,7674750854955567030412),(1924,9150639005139001606187),(1925,6789217056979600720008),(1926,9187397383648332538009),(1927,68915560944106288419381383),(1928,6288294749742159057512644410130446),(1929,1094503914618151085),(1930,596756015750898522047796060305),(1931,1121529913650028701),(1932,1094492919233421465),(1933,7969822201690302128278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082677,get4 s2082677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf44818bd70abd 0xce41b6867512de 0x1b540b787ff0f4e 0xd8c14e42bd8d7e) (w 0x101c480815b189a 0x39c6468ca300aa 0xb7c08c812501d6 0x76c0d6868105b6)) (q (w 0xbdc48181d903be 0x25bc118823305c6 0x223c45e88fd06ee 0x1afc36a86fd0a62) (w 0x241418e81048a5f 0x242415e852f04ae 0x1cc215853113ca 0x41c29f88cb0792))) (q (q (w 0x1e9c46e803b111e 0x5f40b787ff12e6 0x4162a68ae48077 0x232c03982a31e21) (w 0x41e0b787ff0a7a 0x10dc151c54d1a09 0xaf64658e350b7e 0x13421e4caa717d5)) (q (w 0x195c313890909e6 0xd0c14f82ab0536 0x16341bb858f040e 0x3b41e182c50b16) (w 0xcc408c836f02d2 0x6b40d7833518ee 0x1e0c118823303b2 0x240434e86fd0daa)))) (q (q (q (w 0x32444b386bf0d42 0x232c039884f11fa 0x268443b888f0a7a 0x11945a042c58ffe) (w 0x241474386771db2 0x27943428d850687 0x25cc3ff89a1058a 0x157a162c8ff02de)) (q (w 0x23fc5948c4f1e2a 0x18e415e82c28a5f 0x6dc11489a11202 0x5bc08387ff035a) (w 0x1c6c36a86e5149e 0x1ad44b386bf0cf6 0x278c4a1852f13ca 0x95c12a89050f6a))) (q (q (w 0x23fc43b82c50492 0x14f446580730a72 0x5f444787a70076 0xb7c00e8c04820f) (w 0x262c48282c3822a 0x279434284f30612 0x111c6b142c581de 0x874111890319a6)) (q (w 0xb4676855f0bca 0xb7c141836f0612 0x6b44b18331066a 0x1cc118823303b2) (w 0x25cc3ff89a10da2 0x232c29c88ed02de 0x3bc44787a70a7a 0x5f401d8107058a))))) (q (q (q (q (w 0x6c09d80888a5f 0x183404f809b10e6 0x313c78a401b80ae 0x95448287b51d86) (w 0x3bc297824904ae 0x14e447f87a7020e 0x41e0be888f0076 0x7c42f284090b99)) (q (w 0x14be29c853d17b2 0x30ec39a80db1d91 0x174c71a87568c4f 0x2d7e7608d271206) (w 0xcf419d81df1d71 0x8c411980d501b6 0x1bf436a816906ee 0x1ad44b386bf0d3a))) (q (q (w 0x21dc45e884f11fa 0x78457d8232980b 0x2b5c36a869f142e 0x241c13f86bf0f2e) (w 0x32444808c0516be 0x4b429e88cb00e6 0x2bee43b853911da 0x2c32090c3730241)) (q (w 0x6b40db89010792 0x3a1c69389070242 0x1a142798b29120a 0x1cc47f8afb13ca) (w 0x48643b853d1196 0x3a9c4808ec1120d 0x240c43b8c91180a 0xd9410743738dd6)))) (q (q (q (w 0x13cc594820f8abe 0x48419c837313ca 0x4b429e88cb00e6 0xd0a090c53911da) (w 0x6b416f82e3146e 0x5bc4b982330ffe 0x1a8436a876b0f06 0xd0e03988ff0d7e)) (q (w 0x27641b9c6f50ced 0x25bc3ab86cd0ba6 0x232c03988ed1c6a 0xd0c0538ad28793) (w 0x14f446585391e32 0x302c00640a781de 0x2ea418080bf016e 0x1ffc0d682e105be))) (q (q (w 0x1b540b789730466 0xf2448180a70d7e 0x14f4465807311fe 0x29e07785390636) (w 0x29c0b7831d0ffd 0x1e9c0908583058a 0x5f401d81070636 0x5a41b68626814f)) (q (w 0x4b403989670d3a 0x3b62090c2510496 0x23fc5948e87082a 0x213c47e81208497) (w 0x3a5469c4121917a 0x5bc1b687ff0d02 0x92c4f2812110ee 0x4b429e88cb00e6)))))) (q (q (q (q (q (w 0x278c4a1853911da 0x1ed41248257120a 0x83a125c8ff04aa 0x48443b86810602) (w 0x4b429e88cb00e6 0xce43d3853911da 0x41c053824b06ea 0xee3d3817d0076)) (q (w 0x642053cdbf1039 0x41e17582e501b2 0x41a090cbb9184d 0x9dc16782c901c2) (w 0x1b9459181d90662 0x1a3435141078d7e 0xb3c07080d900ea 0x76401a833104ee))) (q (q (w 0xd635f86e51646 0x1d634786ad0265 0x7fa099c13f19b1 0x18f46938d3f0016) (w 0x33f2107c9c31c3a 0x83c2aa829b000a 0x38740998333066a 0x6b44108dbf1386)) (q (w 0x3362107c1b71052 0x41c107824b8aba 0x209440d881f0d0e 0x338a107c82b1042) (w 0x3874099820f173a 0x20544e188210496 0x170c6f483308267 0x83e69385150bca)))) (q (q (q (w 0x9466b38c291651 0x4ce01d81331025 0x2eec2a68af10ea9 0x3a942e984270b76) (w 0x141a162c63d1a4e 0x14842fe861f0b66 0x12f4775882d058e 0x16241d0858f0b42)) (q (w 0x20bc2aa84750b1a 0x20b2175c1ad1056 0x198c578858f0bfa 0x3a942e984271776) (w 0x20a4175863d1a4e 0x1c7c3b58a17036e 0x1a843cb81070e56 0x206c4e1882b12ce))) (q (q (w 0x94477242eb904a 0x207c4e182eb041e 0x330c1da83e6841f 0x2d042c7845f0062) (w 0x6dc33a865b1052 0x41c3198783035a 0x206c4e1878f0d42 0x3472083c2ef104a)) (q (w 0x163c2c8882d1aa6 0x9dc14586fb0026 0x20a430982ef0d0e 0x32e2009c82b0132) (w 0x8bc74086cf0b86 0xcc419981d9026e 0x26441481b70026 0xbbc40f84db0d0e))))) (q (q (q (q (w 0x162c41440139056 0x3c42117c1ad036e 0xe842c7822f006a 0x1cac3c18c2d0cb6) (w 0x259c35086d50dca 0x41c009882f0d7e 0x61c0c689730fd2 0x83c41884db05de)) (q (w 0x203c40d853f085a 0x4e27f8687103e 0xd633b8d410665 0x19cc33a85c31b75) (w 0x6366598cec820f 0x4cc01d80131025 0x2a8a009c03b102a 0x174c29085b91602))) (q (q (w 0xfc431e8d271d4a 0x2eec5948dea8267 0x349c28a85e50bc6 0xec0098816841f) (w 0x18743198c348027 0x20845ef84751776 0xa4441782771386 0x8be1848a0d17c6)) (q (w 0x29c3558dff1ad1 0x1e5c50b822f09fe 0x207c4e186870612 0x25cc77c87e885d7) (w 0x345c6cf853f030e 0xc7614883331af2 0x9dc2908ebd0ced 0x11d44e18a4d0a12)))) (q (q (q (w 0xdd60d68b228687 0xcd472081d905be 0x30ac06583430232 0x259c38f872b1386) (w 0x20821a1c797142e 0x92e41783430496 0xbac41884db063a 0x8ba175c81f0d0e)) (q (w 0x1d12117c797142e 0x14ec02884a7138e 0x207c1848a0d045e 0x3ac0738744845f) (w 0xa440fd8cbd063b 0x33b20fdc9631c76 0x7ec12543439a32 0xbac117883109b6))) (q (q (w 0x8be4e18687103e 0x204a125ce3b0d4d 0x4c40b803b045e 0x84410a40138076) (w 0x20a45ab8ce31a86 0x8c40db80610b9e 0x15545e581d91646 0x209c27981331652)) (q (w 0x293c35f86d5102a 0x20ac29e881d0cf6 0x19d2099c5391042 0x85629085431742) (w 0x4d4036807100e9 0x2a8c28581190152 0xbbc1bb8187042a 0x1bf436a81331062))))))) (q (q (q (q (q (q (w 0x1a1c4b386bf0e3e 0x205440d880f102e 0x14e4410882b07e2 0x2c8a099c53d103a) (w 0x1afc3728977143a 0x20a40ec8c56845f 0x83c1288eef1796 0xbae40a882709e6)) (q (w 0x14221dac44b1d69 0x1d21e4c50b08e6 0x9dc0368ac10146 0xf2408c8333026a) (w 0x20a404c882f076a 0x8540da81b706ee 0x1cfc37e86d5030e 0x259c35f822f0e3e))) (q (q (w 0x206c40788170d0e 0xbac41882ef104a 0x205c34388150266 0x14f440e85391042) (w 0x3c345ec8ce280eb 0x4446f082df1c9a 0x13cc1848b290cce 0x7641ba40a381de)) (q (w 0x218a099c963151e 0x2b64141882d1bce 0x4cc1a185d31d7a 0x209c34386a10ed6) (w 0x14f440e88170146 0x204c009807501de 0x2acc2a540138076 0x1cfc3c182150cb6)))) (q (q (q (w 0x136c03ac9670d42 0x20c4099c2ef0147 0x20b412486871d8e 0x4d640a881f04ae) (w 0x8be18786410ccd 0xec40981350025 0xbae0db8d9c826b 0x1a1c17784db0cb5)) (q (w 0x4ce343813286eb 0x105625184ab021d 0x2faa22fc3a90af9 0x347400a85dd07ba) (w 0x199c25681108b67 0x18761848bbb1dfa 0x189e4138ded1af1 0x189c0fd85dd0685))) (q (q (w 0x209c4168ec715c2 0x4d412b8249102e 0x4d6009803b1026 0x16fc21b82a31051) (w 0x6b4114822b036e 0x1c6c3728a4f0592 0x9dc4b386bf0cf6 0x16cc4158d7907e2)) (q (w 0x3b1c78a883105de 0x209c1248687102a 0x9543d18257105a 0x14e4410853d103a) (w 0x3bc5708ec283f7 0x205c413882d03f6 0x4c1248257026a 0x338a009c03b1026))))) (q (q (q (q (w 0x236209ac353069e 0x35ba0fdc87105de 0x343c642298076 0x205a115c00b000e) (w 0x4e009803b0452 0x29a114c30f19c5 0x13fc416876b0bae 0x9fc5e18efd0d42)) (q (w 0x20bc31986470b1e 0x2eec2a986670cd2 0xc45a142a3904e 0xd0e02b80971cb6) (w 0x2fc780879302a9 0x2b541a1807d1a96 0x1a843b5897300ae 0x3b421a1c827103a))) (q (q (w 0x20bc415811904fe 0x14c47528bd71a8a 0xd0c216853f12e6 0xd0e76388150d0e) (w 0x2fdc2f5865f0c11 0xa8c1a1882d1abe 0x3b1c40a868717b2 0x2b6460b80a68687)) (q (w 0x18cc2e9876b142e 0x19d433b86a10f2e 0x154c151882f0a6a 0x8a476388270d0e) (w 0x20541a18d69105a 0x874783422999b2 0x2b5433a86731682 0x1a843c7876b0c66)))) (q (q (q (w 0x31c402b8827103a 0xa8c76a882c8547 0x3052151c68712e6 0x1a5c384870708de) (w 0xd0e2c8859b0d22 0x1154229833d0676 0x1e0c2a5837706ea 0x854395873f0dfa)) (q (w 0x29c4b386bf0d42 0x166e17784db0d0e 0x174c32c876d15b1 0x14c433a86770c66) (w 0x1a1c2cd842d0a7e 0xbbc412881b101e 0xa4414459b89b6 0x35ec591854d0ae6))) (q (q (w 0x174c2ee882b03c2 0x18cc1ba86730b1e 0x19ec3c78783149e 0x205417786870d42) (w 0x20542cd882d09b6 0x95c099882c8b37 0x205473e859b0492 0x204c1148cd91062)) (q (w 0x4ce0098e7d0076 0x1e2a114c1e11bad 0x166e0058007001a 0x175e13f84750c3d) (w 0x23bc42588bb1299 0x19d43248ce28c4f 0x33647668c070a6a 0xd0c32d468f8636)))))) (q (q (q (q (q (w 0x152c1b5845508a6 0x259c39f872b09b6 0xd0e34386a10f06 0x174c32a897b1575) (w 0x148c33a86770c66 0x136c1a185210a4a 0x1a1c35087830ed6 0x352c0188b4e8687)) (q (w 0xa145a08f0f0336 0x19d418080c3057e 0x1e3c03a86331aa6 0x25cc1b584470546) (w 0x259c39f88270a96 0xa8e0c387e90d0e 0x7842de85031399 0x17743c7882b05c6))) (q (q (w 0x19d433b86330ba6 0xd0c41682a30a42 0x206c407842d1b7e 0x19ec52784db104a) (w 0xa8e19d833d0d0e 0x19d4319836b0f1d 0x136c151853f0a62 0x1fa4343868f1062)) (q (w 0x2644f642a3830e 0x16442cc8829182a 0xcee41584db125a 0x19cc31c8d5515b9) (w 0xcec41685dd1472 0x764413842d1b7e 0x3b84416433b9056 0x207429f8c710a62)))) (q (q (q (w 0x1ae438487630676 0x7840ed882b0d22 0xb8c17b82f9197e 0x1fa4151837712e6) (w 0x136c412880f030e 0x259c395868f1062 0x1a843b586bf0dfa 0xdc403a42a38d0e)) (q (w 0xa8c1248257105a 0x1a3c41884db0d0e 0x4c73e803b1026 0xd8c67140758266) (w 0x4ce0c387e906ca 0x183203ac03b00ea 0x178c49942a388c2 0x370217bca0b0cda))) (q (q (w 0x260217cc5cb0426 0xcee314862b0176 0xcf6314877b0c55 0x2d742548b410a6d) (w 0x20aa1a1c6730cee 0xd0c2e985dd0e42 0x95441687a313c6 0x2084413824904ae)) (q (w 0x20c4271865484ab 0x15cc3918d2708fe 0x20a434a89f50a9e 0x2a8c2858b7d0152) (w 0x153431985211682 0x16fc0d686730cee 0x2c8c03680710ba6 0x7844b8872107e2))))) (q (q (q (q (w 0x206c407831b1056 0x1b544b3871f104e 0x293c35087830d7e 0x9b457b406d8cf6) (w 0x209c6b485dd1d2a 0x186c2a68b0680e3 0x19cc33b86330a6a 0x1c44168ad90ba6)) (q (w 0x2054107882f04fe 0x209c18d86870b06 0x1c629c853d103a 0x11946a986451745) (w 0x19dc57b8b4116ba 0x95e41385dd0ce6 0xc451882b91b11 0x19dc4148b410132))) (q (q (w 0x134c4b985910ce6 0x2b6463886010ba6 0x20c412b882d089a 0x61c3f4806d00e2) (w 0x12c418d813304aa 0x1b544b3871b104e 0x293c350876b0d7e 0x20843cb8a170cf6)) (q (w 0x14f440e86870a72 0x4c01d881300ea 0x1c663086288027 0x172203ac1310d25) (w 0xbe458380999616 0x4862d081208267 0x2fac2e68339174d 0x191c33483db12aa)))) (q (q (q (w 0x1b7c3394255986e 0x26617c809884af 0x174c1bbcb850661 0x15542df85b903b2) (w 0x2b4c12b44538a9a 0x33ac1aa824a88ab 0x140e11085ca88ff 0x4e01d80131045)) (q (w 0x275476582af0679 0x4bc03a403b8c7a 0x3b2c4c98cee80eb 0x15ce6d7863d061e) (w 0x114c2ccc3551bd5 0x15342dc85d31ace 0x177461b898488a7 0x26443fa45bd8b42))) (q (q (w 0x1a3e29085270cea 0x11a234bcec11165 0x6b459b81b3154e 0x9541718cb11dfe) (w 0x35742d0857104fe 0x3b9a12ac5dd161a 0x11a62b88eff06aa 0x74c61d87651441)) (q (w 0x37c6e1812d059e 0x14f429d88a3114a 0x8d4037877500d2 0x20f445481e11646) (w 0x1b540db8819113e 0x8d2351c6bf0dca 0x1dd46ca88e90b6e 0x16de0db88191142)))))))) (q (q (q (q (q (q (q (w 0x153c33386331799 0x275466588b309a6 0x1a9e4b3872b1892 0x136c6658c2b1a0d) (w 0x14ec45286a7116a 0xb3c17182770b6e 0x6dc40c80df1b86 0x1b544b3872b0e36)) (q (w 0x19ec3a686bf0dca 0x22cc5c68cee8b6f 0x174c2f585b90a9e 0x92445884470c1a) (w 0xfc46488cd50866 0x14e44508775114a 0x1c6c2db88a30a7a 0x221c33d8a4f12ce))) (q (q (w 0x16de45788610d46 0xb3c2368df90dc5 0x275431e82770c52 0x22b42ac85b68d47) (w 0x22843ba8a588b6f 0x178c5d546a79032 0x1ab66888cee8d57 0x134c26d88b51652)) (q (w 0x229413f8c2b110e 0x136c25c46b98a76 0x145431888b508da 0x9dc43686b91166) (w 0x22c47628c7a8d73 0x163c6d788b50b22 0x1ae42a6855b0af2 0x1d344b3872b114e)))) (q (q (q (w 0xb8c06f82cf0cf6 0x22b435f86e51b86 0x6dc353881910da 0x1afc36a89670e36) (w 0x22b4436867b0e9a 0xfa466a88b08d73 0x2772367c5d11472 0x34744f746df89e6)) (q (w 0x156c2bc858f0dbe 0x228445686cf0a9a 0x8d412481d90a7a 0x228c29e87751922) (w 0x1c6c36a874d0d72 0x229c4b386bf0cf6 0x1ae643688ad036e 0x1b5438c874d0d4d))) (q (q (w 0xdda353c72d0e52 0x33ba2e3c5c70b82 0x22ac128820f06aa 0x1fd41ab8b868dd7) (w 0x1bee0b481710232 0x218445386b90b6d 0x1eb22dbc01310da 0x111c227860d04da)) (q (w 0x221c1aa8bea8d73 0x9240f0860d16ba 0x1c7436a8233046a 0x33bc2f586b90866) (w 0x229427983f11652 0x228445388ab0a7e 0x152466346fd8eea 0x153c474874f0e36))))) (q (q (q (q (w 0x33fc06f86a31166 0x1dd437e85391146 0x22b40db88191142 0x229c34188b113ca) (w 0x141a2a4c559115e 0x12f42a083a10be2 0x1c7c39584751856 0x2e341aa88108a83)) (q (w 0x18f401d89d51d96 0xb8c5ff403b9156 0x1ddc6e185790c32 0x153c2a086e30e9e) (w 0x118401d88b308ea 0x6dc03080630f5a 0x14ec45286831162 0x21b429e88a301be))) (q (q (w 0x30ac01d88b28a83 0x22c44f2872b0a8e 0x206406f88a70d06 0x1aec17e403b90da) (w 0xb3c10281d30542 0x1b8c11982351b86 0x37c2a0803b0da6 0x14f429d88a3114a)) (q (w 0x3fc45785590a92 0x6dc40c883d1152 0x19fc4f2886d115a 0x3444099403b914e) (w 0x263413b8a4083a7 0xce45098a7f025a 0x2bd444385a705c6 0x1bac36f89c5041e)))) (q (q (q (w 0x2ca467781d30ab6 0x22ac27f853f09e6 0x21b445681b71032 0x12ea0e9c5dd10c2) (w 0x33fc06f86a70a8e 0x74c45285391146 0x21b445688191142 0x229c34188b113ca)) (q (w 0x4c43085b70076 0x2ca41088cee83a7 0x2ec421c8bbb002a 0x17744558a390b92) (w 0x83e0b887f4840b 0x8142ad8af51682 0xec2ee81d308ba 0x16dc4f286831162))) (q (q (w 0x206443088a71156 0x265c66a403b8026 0x74e4508c271162 0x296c2298a7b0b7d) (w 0x2bc44588cd50e2a 0x74c2a685550c7a 0x13fc1f8853f09e6 0x2284457803b114e)) (q (w 0x74e00988610eea 0x14c46c28d4519dd 0x31ec0b487f50232 0x22ac4b3869d02e2) (w 0x228c06f88610eea 0x229c29c886d1032 0x4c0e988a50026 0x6b43a1809c83a7)))))) (q (q (q (q (q (w 0x32642c68cbb003a 0x1d8474886fa803b 0x78c2e98c51110e 0x16fc2dc81e103ba) (w 0x1eb400e854d0aaa 0x10dc223844f0742 0x1b545278cd50866 0x1afc33d869d0e36)) (q (w 0x227c41e83f112ce 0x77643088af10da 0x351433882bb19dd 0x14c41ee842317d6) (w 0x1fd42c3801d0232 0x5c463d83a102d2 0x1afc568869d0daa 0x1dd445388ab12ce))) (q (q (w 0x14e445180df10c2 0x1eb20f1c86d1032 0xe84223844f003a 0x228c26d81e28543) (w 0x78e45388b50a72 0x221c28f81e11969 0x464236855d0a62 0x5c40b484b90fea)) (q (w 0x19ec34e872b149e 0x21843ba881912ce 0x22d429c88a309b6 0x37c0f1854d0847) (w 0x77445285391146 0x206443688a703a6 0x1dd445088af0076 0x10ca0e9c01310c2)))) (q (q (q (w 0x77643084370542 0x152c1f485210a3d 0xa0459941e38866 0x30ac51384bd09b2) (w 0xa864b3872b08ea 0x2ec6308c271669 0x18f44ea86291632 0x1a415088b30873)) (q (w 0x227c41e88ab00de 0x37c21688610ae2 0x2294436853d1146 0x2d0401a45418a76) (w 0x1fd4443843906ae 0x5a40b88119025a 0x229c4558b590a82 0x206445180df0076))) (q (q (w 0x22944b3869d10da 0x4c0e9853d0a76 0x16345148630806b 0x30ac1d0846d1166) (w 0x22d426d8ad10972 0x37c01d88a7006a 0x1cac43688191146 0x229435f86e512ce)) (q (w 0x4c0e9853d0a76 0xb1419c8c3a806b 0x19ec52781e1025a 0x3bac1e58b40858b) (w 0x1fd428483570e5e 0x114c1f7817102c6 0x18f416288870d1e 0x228c41e88a91156))))) (q (q (q (q (w 0x19ec52789670e3e 0x22bc29e853b114a 0xb16034806f0aaa 0x33bc18786410cc9) (w 0x22ac2d08aa504da 0xd5c4398d0288a7 0x4642aa86fb0c7a 0x1fd4229888702d2)) (q (w 0x5a40b88c7b025a 0x228c06f88a7058a 0x259c34e886d1032 0x155429e853b114a) (w 0xec41e78b60858b 0x100c346877d0e16 0x2b021d8c06f00d2 0xcdc38382771cca))) (q (q (w 0x105c10481d9079a 0x221c2dc85bf0a96 0x46409685050a02 0x11bc23b83b102d2) (w 0x22d426d8ad10972 0x15342aa8613058a 0x1cfc3c18a4f006a 0x1a8433d869d0e56)) (q (w 0x228c45280df12ce 0x74c216853d0a76 0x227c41e88a9115e 0x20644368861114e) (w 0xd601d85710026 0x1dac0ee8b2517a1 0x1afc350871b0daa 0x74e450886112ce)))) (q (q (q (w 0x3044613858f1162 0x229c27f853f09e6 0x21843ba80350076 0x2ee460842098026) (w 0xb142c781d2858b 0x229429c81211162 0xd401d88a70412 0x82600988610eea)) (q (w 0x22ac2348255110d 0x320444343cd90da 0x17344c181f10c66 0xf344588cd507d2) (w 0x229c5948cef0bca 0x13cc1e6c86d1142 0x21843ba84ff0a7e 0x1b944b3871b0a9a))) (q (q (w 0x1e5c50b86bf0d3e 0xec10485571166 0x147a20bc013006a 0x2eec25c83ff08da) (w 0x22ac29883cd09a6 0x37c43087750076 0x21b440c85391146 0x5c408c87f50026)) (q (w 0x14e445180df02d2 0x1a7c50b8417114a 0x1a7438d872b0dca 0x229c4b386bf0f2e) (w 0x153443087751032 0xec10485571166 0x826009886d006a 0x22c2128c25108d1))))))) (q (q (q (q (q (q (w 0x163c0e983cd8bba 0x76411a81ad0b12 0x7741f485d10b92 0x259c38d88a110c2) (w 0x19ca0e9c6bf0daa 0x186c75386330672 0x186a0eec27f025a 0x18cc08c81d91d5e)) (q (w 0x6343398e210662 0x221c6758cef06a2 0x259c34e881903ba 0x1e5c50b86bf0daa) (w 0x26420c6c5dd1166 0x78c31c84491d1e 0xe8c23684710fea 0x5c463d81190756))) (q (q (w 0x136c0b48ad10972 0x229429c88a301be 0x22a445585dd031a 0x2064453889f107a) (w 0x1cac38d869d116a 0x63645989670e7e 0xcac0b48637023d 0x9fc0968ead0c36)) (q (w 0x187c4c88b3a823f 0x5c408c85050fea 0x21843ba881902d2 0x1e5c50b89670d3a) (w 0x2abc34741dd910e 0xecc27383b5079e 0x35406d86950e1a 0x14fc258811f03ba)))) (q (q (q (w 0x20f445484ff07e6 0x228440c88a7113e 0x1cfc34e88610eea 0x1afc34f86e512ce) (w 0x1e5c50b86a10f06 0x46423681e2823f 0x37c26d81690972 0x47c45285391146)) (q (w 0x22c42268cd5086a 0x15c440c88a7031a 0x22d443087751142 0x1cfc395871b0d3a) (w 0x15342ab88b312ce 0x1dd443688a703a6 0xec009820910c2 0x20f4150411f806a))) (q (q (w 0x10b42b8886d113e 0x14ec452853d1146 0x1e6c615418d8d2e 0x229429e88a303a7) (w 0x11bc1d841dd8a76 0x1cac3c184b908ee 0x37c4b386a115a2 0x136c0ee81e389b6)) (q (w 0x227c41e818d116a 0x14ec452842d0ae2 0x21b429e88a301be 0x218440c806900de) (w 0xcdc2148e7e831b 0x5a43fa88870232 0x1a740b8827704fe 0x37c4558967144e))))) (q (q (q (q (w 0x228c29d88a508ea 0x20640c6886d0a7a 0x229c01d8035023e 0xec01a86970026) (w 0x74c45241dd8026 0x206443680df0a76 0x228c0ee88b509b6 0x4c453811f0a7a)) (q (w 0x74230848283a7 0x1b5463d83a11282 0x22cc2ab86bf15a2 0x77445a84db03a6) (w 0x47c29e88a3031a 0x21b443088a7006a 0x7601d80131032 0xd609084f3184d))) (q (q (w 0x95208fc5a10ae5 0x186c3bc86e50d3e 0x18cc719854d04fe 0x26142de86471466) (w 0x94444341218b42 0x15542de8e470242 0x22c408f88b31c66 0xec00e89e50d06)) (q (w 0x4c45388ab10da 0x744597859e803b 0x15dc1fa844b0372 0x36546638baf077a) (w 0x1d3438c854f0752 0xee3cb87270cf6 0x14e4077885b0df9 0x17cc01d88a30243)))) (q (q (q (w 0x1944453889f107a 0x228418487751032 0xee0098861003a 0xfc445185391149) (w 0x113466a8cc7031b 0x19ec38c803b1162 0x228443088a70eea 0x1dd4430403b8026)) (q (w 0x32c73c816883a7 0x6c412d82df0dae 0x8d410581ad0372 0x26a40f08bcf12de) (w 0x6c64b3869d0cf6 0x11340d88abf110d 0x227c41e8cc71ae2 0x19ec38c8559115e))) (q (q (w 0x27120eec861115a 0x946184820989e6 0x206412881dd1145 0xc2401d88b303a6) (w 0x22bc456801d114e 0x1c0201dc0131142 0x112c0dc81dd88e2 0xef425b83f507da)) (q (w 0x136c6ca8cc7175e 0x1c9c33d87190752 0x1ae476141b98f2e 0x22c40f085d3110e) (w 0x358c66a85bf0b72 0x14e407788a507e2 0x1c6452781b91146 0x153c40c87750cf6)))))) (q (q (q (q (q (w 0x227c41e88a91156 0x6c2128c8a110c2 0x18a44438633156e 0x12dc226846d153e) (w 0x1c6439384351ae2 0x1a8433d87970f06 0xea440c889f107a 0x94445981d309b6)) (q (w 0x22d400e8559114e 0x218445788a10076 0x221a0d8c013115a 0x88410b872112c6) (w 0x22c467786b90ba6 0x1c64527843319aa 0x3c6445283f10cf6 0x21840d888a30a72))) (q (q (w 0x94445981d31142 0x22bc01d88b5114e 0xee009801d115a 0x6420d8c30915b9) (w 0xeb432d82350b2e 0xb8417181ad02ca 0x30ac06580d705ba 0x6c445a84db185a)) (q (w 0x2f3430f8277054a 0x227c454854f08ea 0x19ec4d486a10f06 0x21843cb8a170e4e) (w 0x78456f4251915a 0x95613b8291110e 0x95431888571d01 0x229440c82511166)))) (q (q (q (w 0xec29e853b1146 0x7445388af0ab2 0x172201dc01310c2 0xfa42268251879a) (w 0x265c1d48d95086a 0x21844508819114e 0x344462a42a18026 0x228c2c1845b141a)) (q (w 0x22ac18481d30542 0x4c01d88ad003a 0xcc60141d38ab6 0x178434a8ec30543) (w 0x11c42e488b10e0e 0x112422580cb01ba 0x12ec25b83e9089a 0x1c9c6ca8435175e))) (q (q (w 0x22ac33d87970e32 0x218444f883d1152 0x136c3ba88190752 0x22cc45088ad10c2) (w 0x1b3a152c8b50ab6 0x221a1d9c9670e36 0xc0440881f115be 0x6b417082df04ee)) (q (w 0x1b541d981d9046a 0x20643ba88a50d7e 0xa94451853901de 0x229c455855b03a6) (w 0x228401d8861003a 0x2f9429f41d38026 0xa9618488ab0962 0xc2415282091145))))) (q (q (q (q (w 0x22c2104c01d0026 0x101c12842a5966e 0x39c4d7883f089a 0x94645080cb01d6) (w 0x1c6411a81d90d9d 0xf7c08a43b59352 0x22c42c78b8b130a 0x190c3c28655073e)) (q (w 0x12dc23686290c66 0x6b41da87890e52 0x22ac55e825105be 0x228445683a90962) (w 0x29ac458425189b6 0x1ca4223844d0e9a 0xea425884bb135e 0x22c21e6c8a1115a))) (q (q (w 0x924223844d002a 0x1b5438d8233198e 0x6b42be87510e9e 0x15341e680cb05be) (w 0x228445683a904a2 0x144433b425189b6 0xf7e2e482f9079b 0x331c57286b91161)) (q (w 0xfce1d487190e9a 0x260c33885110b99 0xfcc3c486590c66 0xc6c2f283df0a9a) (w 0xcda1f9c4db115a 0x38ec0f88a130a3a 0x33bc1f988870522 0x14fc12882e30602)))) (q (q (q (w 0x22d445088a70962 0xec0e982090eea 0x8260098861003a 0x188c268897d05c1) (w 0x19cc4a18b8f073e 0x3ec1b28bd90266 0x1fd407785390bca 0x2064455831b02e2)) (q (w 0x3ee4518f1919de 0x2a241a98147066d 0x221c1488e3b03e2 0x3bc29c8cef01f6) (w 0x74c10488a31e32 0xec009801d114e 0x28441d38bae81f7 0x143429185250e1e))) (q (q (w 0x20fa0e9c4750a12 0x26445ca8a0d1726 0x298444388ab0612 0x4b40b387f51856) (w 0x1eb40e98119023a 0x22a4034806300de 0x1e5c39385b1107a 0x74a08ec79513b2)) (q (w 0x143406e83e90542 0x16c418d812d02d2 0xe64355416788ea 0x74e6888c070726) (w 0x4740b388871156 0x1e544ec89670d3a 0x156c43087970e4e 0x14ec45288191166))))))))) (q (q (q (q (q (q (q (w 0x22b4216853d1146 0x33ba104c8a9107a 0x136c61580cb08fe 0x221c22d8209116a) (w 0x276434e811d02ce 0x1e5c3ca89670e4e 0x22a445588b30ab6 0x22942168861107a)) (q (w 0x14f445188190a76 0xce439a411d915a 0x6c42f182771a4e 0x4b418489c51776) (w 0xc245fe41679156 0x8240b388868413 0x371c25d4209914a 0x1bc03481650972))) (q (q (w 0x1a63cb872709b6 0x14942a581631de5 0x1e5439d89d900d2 0x82445a84db0d42) (w 0x2294430883d1152 0x3b8a034c8ad1146 0xc240b38887141a 0x165c12d406f914a)) (q (w 0x1a4c12786d90b22 0x2b5c119876503be 0xb7416f8277035a 0x19ec3a689a90d02) (w 0x259c34e81690196 0x163c2c882a482cf 0xb8c180865b19de 0x31ec06e80d702ce)))) (q (q (q (w 0x20f4096816902f6 0x1e0c40c85b1113e 0x136c4b3869d0d42 0x4645634167914e) (w 0x28340658ef502d2 0x281a104c29105ba 0x38ec45882210432 0xb8c32d8cef0b22)) (q (w 0x59c443845b0412 0x1a7403788b509b6 0x22ac35089670f06 0x22b445188a510c2) (w 0x206408e80690c26 0xec07d853d0a76 0xee00988a7003a 0x1a618d842b041d))) (q (q (w 0x14b42008143091d 0x129c603883f0732 0x221c50680511bfe 0x22ac40c853f00d2) (w 0x22c400e89e50612 0x4c453803b0d06 0x18a45fc8b1880a3 0x271431e84f709ea)) (q (w 0x279418488ab00a2 0xec34188b1003a 0x4842ac8013114e 0x27941848861115e) (w 0xec34188b1003a 0x301a028c013114e 0x28e41ef8abd03e2 0x17741848be50ab6))))) (q (q (q (q (w 0x3bc161898a80d3 0x14fa037c30909e6 0x1bc455805100d2 0x4c45386831162) (w 0x14600e803b13ca 0x37b2034c1e115f1 0x18c3d68ef71d46 0x206429d88ab00c2)) (q (w 0x4762a38ae281f7 0x17a422c8a2d0465 0x32c16f861d035a 0x221c22d80fb023a) (w 0x1de436a869f00d2 0x22b42a784750c3e 0x1bc451830910c2 0x9dc40c853b114a))) (q (q (w 0x1a0c45880510362 0x7401d89e5114e 0x1c207dc0131156 0x22cc4e2863d0526) (w 0xc24457855901f6 0x1440d8853b00de 0x279445386831162 0x1be009801d0076)) (q (w 0x382475581b306cd 0xa1c4988b41183e 0x2bd469389c50522 0x8142ee855b08ba) (w 0x22c402881b100de 0xec4f286830612 0x7400988a71156 0x28345ec80c88077)))) (q (q (q (w 0xe7c59481111c06 0x13ac27980ef0b06 0x14fc028c6a50612 0x7401d80131156) (w 0x8d42da8cd480df 0x6b436a871917a2 0x19ec3b588b10b1e 0xd41628cfd0d7e)) (q (w 0x228443085550d42 0x36143fa4071915e 0x2fa4677817118f6 0x229c45589b90c7a) (w 0x14e43ba80711032 0x1a9443088a700de 0x7401d83091cc2 0x155401a40718026))) (q (q (w 0x1c434188b1023e 0xd601d8013114e 0x398455e8f0d19f9 0xabc33b40718612) (w 0x2ef46038cef0bc6 0xb7c16d8c8d080e 0x1a944dc83091cc2 0x2ef467740c99156)) (q (w 0x3c342c083ff14de 0x1444dc80710192 0x2c7a038c6a51156 0x32630f863304ee) (w 0x4c01a807100dd 0x329201ac01d0076 0x1684613858709a6 0x163459082de80df)))))) (q (q (q (q (q (w 0x134c4238da080e3 0x6943248b291a06 0x2f6410740fb8612 0x3c3407d811d99de) (w 0x1e5c393806f00e2 0xc24459855508ea 0x1be45580511146 0x289424d8afd0239)) (q (w 0x27146d784391776 0x22ac028830900de 0x7401d88a7114a 0x4c01a853b1032) (w 0x28cc2f48b0c80df 0x39ec33486471776 0x22ac34188b10b42 0x26207dc309114e))) (q (q (w 0x1c9c0388f0d0bc6 0x11d418481d30f2e 0x228c29d88a51166 0x32204cc8ab00a2) (w 0x15343cb8bcd142e 0xc2445984750132 0x14ec45280511146 0x13d458c40999156)) (q (w 0x2642ab89c50c7a 0x14ec45580510612 0x4c01a80fb00de 0xcd201ac03b003a) (w 0x283441f81431bfa 0x8d40ec81e1110e 0x14fc3ba86bf0daa 0x22ac2aa8cfd035a)))) (q (q (q (w 0xd443088af13ca 0x7401d8e610026 0x7844c88e9480a3 0x31ec11a87f504da) (w 0x22ac35f86d502e2 0x3512037c819114e 0x31ec29087f50272 0x206426d894902e2)) (q (w 0x1bc4588099914e 0x2d9c67e8cef035a 0x1dd473088a31142 0x6b40378cee8193) (w 0x1be16e82df050e 0x33ba07dc0cb0845 0x1bc14388b10132 0x3242a680fb05ba))) (q (q (w 0x3984028853f0eea 0x279401d801d114e 0x228c4508861115e 0x1460098035116a) (w 0x18ac2c782d10b11 0x1e3c3c186330cb6 0x2fda037c2e30d42 0x852064c5eb16de)) (q (w 0x22c44a485211556 0x18cc32d858f0192 0x326350878f0f06 0x3ee171830119de) (w 0x229c45184db00a2 0xd445a89e5003a 0x3a6a028c0131142 0x221c70183550036))))) (q (q (q (q (w 0x22c411980690492 0x113436a869f0f5a 0x358c35f8447089e 0x206445088a71156) (w 0x6b445288610eea 0x27946f0827705be 0x14e400e80ef006a 0x17ac35c401b8026)) (q (w 0x2ad208ec44d1162 0x4746b1411f8a4e 0x229400d830119de 0x229c02885390eea) (w 0x22bc01a89e5003a 0x6e00988a110c2 0x1460f0873315fd 0x1a3c090c1610a11))) (q (q (w 0x9dc32a80690c66 0x32c2c382dd0b1e 0x11d46168c2b0742 0x1e0c26d88b30aaa) (w 0x26743cb87270d42 0x4e6457879513b2 0x191411a8e6b14f5 0x11dc237862d0762)) (q (w 0x12e425d883f08da 0xb6c06580e7035a 0x4e4309825505ba 0x15c444f883d1156) (w 0x1c9c350878309b6 0x22bc35f86d50f2e 0x48461541399cc2 0x10b409c412188ea)))) (q (q (q (w 0x14f445188a71032 0x30b209cc53b114a 0x59e459855516d6 0x4ae09583f70a19) (w 0x35c09583cf1665 0x11b425c84b701ba 0x163c0b382550c5a 0xb8c3c7865b0c66)) (q (w 0x1e0c39389d90272 0x136c35087970f2a 0x14ec45188a51032 0x22bc00d842d0a7a) (w 0x2184453889f107a 0x279401d8571003a 0x6e0098035116a 0x101c3fa85310a3d))) (q (q (w 0x20fc0b8846d0232 0x32c07384b902d2 0x1c9c43087751032 0x4e635f86b70f2e) (w 0x2524677852118b1 0x347431988b10132 0x15342c082490c36 0x9dc0d683b50466)) (q (w 0x6c09c82dd05be 0x228c26d88b31142 0x14fc3ba88a7116a 0x7401d8e6110c2) (w 0x1b543cb8a170cf6 0xd400989e50d7e 0x229c45184db01f6 0x228445a89e5003a))))))) (q (q (q (q (q (q (w 0x173204cc0350026 0x13c42f18b39183e 0x11b4268894309da 0xecc2a685850c3e) (w 0x9dc0d6823503b2 0x3bc4558de105be 0x1e5c50b86bf0daa 0x641e440fb9166)) (q (w 0x10d409681690a86 0x33ac08e84e7110e 0x1a7441e88a90192 0x22cc4b3871f0e36) (w 0xb8c1808cef116a 0x20643ba88a501f6 0x218445380990a72 0xd44f2803b003a))) (q (q (w 0x26600988a10036 0x1794064c3df0265 0x155c2ca8cef1a22 0xec04c801d0026) (w 0xf411a40998036 0x49c34984030a1a 0x9dc30f85510e8e 0x6406580d705ba)) (q (w 0x1c46168c2b035a 0x1c9c50b89d90daa 0x15c43cb87950d7e 0x218444f883d08ea) (w 0x229429e88a30b62 0x187a038c8190a76 0x1c9c50b8c2b12da 0x1c42a6879708ea)))) (q (q (q (w 0x22d429e88a309b6 0x1c629d88a51166 0x27643198b030a11 0x221c09687950f1e) (w 0xc046778ceb0bca 0x136c40c807105c6 0x14f44518475116a 0x1c629d88a51166)) (q (w 0x1c207dc13b107d 0xec00d809913ca 0x4c4538035003a 0x31340ec8ad680e3) (w 0x221c41f812d080a 0x239c13b82910526 0x14ec452853d1cc2 0x136c03785571032))) (q (q (w 0x1c42ab853d1146 0x279445a801b0132 0x229c00e803b006a 0x48c19440138026) (w 0x20ec3ce822b03c2 0x338c78180688037 0x1c005879d001a 0x2c7200ec8371076)) (q (w 0x9fc03440358422 0x1cc0db8a2e8077 0x220c48e88d71246 0xdfa037c89b105e) (w 0x1cc6e94071869a 0x338c41d88450133 0xdfc1c1835b0492 0x4c08ec37f06be))))) (q (q (q (q (w 0x49e3d386bf0daa 0x49a099c1b71b25 0x1a2093c01300e2 0x1d7c41681398d3e) (w 0x153c46a83f10b7e 0x1a0c440827f03c2 0x6c603985ac82cf 0x441681d381be)) (q (w 0x9fc0b388f70a72 0x6dc46a889903c2 0x248403886831102 0x1a0c1ce89271236) (w 0x1d7c09c883082cf 0x19fc46c83f10b7e 0x8164f3827f0a9e 0x14e400081d31061))) (q (q (w 0x21a413f820511f6 0x19fc46c89e7113a 0x32bc492892b00e2 0x4c33f816713fe) (w 0x208a093c1270f4e 0x59e47686b30362 0x208a0d8c071111d 0xfc42df875f0272)) (q (w 0x9fc0f0854f1196 0x78413f816710ee 0x6c443b81b71196 0x49c48189071202) (w 0x2462093c7a70026 0x4e644b887f1216 0x165c1f881910b7d 0x2224448889d0032)))) (q (q (q (w 0x15e41c3828104f6 0xef41648cb1059a 0x1e5c3a58999036e 0x59e2a7879514b6) (w 0x59c435822910e1 0x59e3ca8a5b0a9e 0x2254414803b10f9 0x2664037813902ce)) (q (w 0x1b543ca899d0f2e 0x14e400041678d7e 0x223440b819181be 0x6c60db8cb1059a) (w 0x1cc29c81b90001 0x20d44378871110a 0x6c440a887510f2 0x23cc0c88e188363))) (q (q (w 0x6c444a882910fa 0x1b540b3806f0272 0x1be3cb86bf1332 0x4e61a68bc919d9) (w 0x240444789991215 0x1bc3cb8877120e 0x24ac36e889c80df 0x59e4628915124a)) (q (w 0x157c0c8c35f1bcd 0x28244ff81670cfe 0x4e403789e713c2 0x49c17183110616) (w 0x72037c7a70026 0x1ee41c08c6f04d2 0x5c40bd8339100e 0x2434415812d0e6a)))))) (q (q (q (q (q (w 0x1e544ce889704fe 0x2b0c403412790fe 0x37c70c817105c6 0x23d429c80011056) (w 0x21fc3cb8999024e 0x383400e4127912e 0xe0418880290ad6 0x1554637836106fe)) (q (w 0x205c29383c4803b 0xec3f941678fd2 0xfc400e8167023e 0x27644ce87a70026) (w 0x1a440e403b8f2a 0x1bc01d888904fe 0x1e544ce8013024e 0x47c3f8403b8f4e))) (q (q (w 0xec4388815003a 0x1bc3ca899d13b2 0xee00987a7024e 0x6c62e7807303e5) (w 0x20ec44685311349 0xe0412481b112de 0x1c5a0dccc6f06c2 0x205a0e9c27f04f2)) (q (w 0x8263f9820582e2 0x338c10ac11b0455 0x6b42b58db51bce 0xc2c19c8cb10052) (w 0x1c5c56b82e30622 0x8240f0827f03a6 0x49c03785550372 0x1e5c4cc803b0026)))) (q (q (q (w 0x8a63d386bf0daa 0x20540dc81710fe1 0xec00981270452 0x6e63d386bf0daa) (w 0x74e0e982e31c31 0x21c4053800101be 0x26640dc8e2b1112 0x4c3d381270f2e)) (q (w 0x379c5db403b8076 0xdfc188830b131e 0x4c093c34d0702 0x15ac01a403b8076) (w 0xdfc18580291796 0x1a0dcc34b0702 0x6b42c48cfd0ad6 0x202a114c2490466))) (q (q (w 0x4c417801d023e 0x248c3d389d9133a 0xd74003424f8f2a 0x202c1c08a8b19fa) (w 0x8d40b88249035a 0x14e4417807312de 0x1afc36a824f11f2 0x235c03785550026)) (q (w 0x248c44d81e11226 0x20ba127c7a70076 0x15540dc880b02e2 0x1bc009803b049e) (w 0xdfc18882568077 0x6e619c87210ba6 0x6e447686b303a5 0x4c447827f0e2e))))) (q (q (q (w 0x296c3cb89991196 0x21dc3d389030f2a 0x4c093803b120e 0x24841ce89248077) (w 0x48c0f0899a8373 0x13fc40489651132 0x48c293899a83a7 0xe7444e880d10d2)) (q (w 0x23620e9c7a703a6 0x25ba127c8d5073a 0x9244ef889d00e6 0xdfc1c089a90622) (w 0x6e400e83610dde 0xcaa00ec6830cfe 0x47c13f87370d3e 0x22744068869025a))) (q (q (w 0xce45df89df110a 0x1e9c1f8801d03a6 0x4c341867f0372 0x4c341867f049e) (w 0x267a00ec06f0076 0x406f8ac3199e 0x14e403981e104fe 0x220447b882d1132)) (w 0xe9c311073a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,657604719695413264),(9,12886327449),(10,132506923434160),(11,10847144907794660253719),(13,52176945482962082108701687822789607471),(14,40213893466428477597806674031141462107),(16,126456052375695),(20,1044962122311057582),(26,125356406612139),(27,963870386016665623),(29,73148646090753151614525568),(36,38718451175941767950235793873742168235),(40,264948790484262715057731133471),(41,8670956099179688108171),(45,923333041904107668),(52,94904624852840169098043423),(54,21376557952875733130083261721778502163397991587870),(55,73148646198852737347993753),(56,12953542840),(58,122407096840672632358789126),(73,534853270097682722958366417041),(76,6125867125761139624501539877806111),(81,596743924942905621297618411576),(82,8892357585753643548848),(83,6040436766),(86,990895282651816076),(100,8707921672961980317870),(102,16616688722534411402086030355577626634),(104,963870386016215063),(113,1666466567536140338),(114,118477903405421912725274630),(124,117659959230615),(125,58035339130936131205513280),(130,13208891140419489685574),(131,73753441172577976061493419),(142,6125867125762025581697263572795439),(143,104576031436796394391986205),(144,856757874586225719177231654943),(147,1089999765637652633),(149,12765628834200420605963),(153,108203104088588605979025455),(154,103916399468574),(156,9150675037785184190644),(162,102265051635847),(163,119857237680263),(164,119859250954395),(165,3383607),(179,56220806572745338728824862),(194,8412526040112952377441),(198,7084031656748898672704),(200,9150675064173865894061),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,104576031414278396255363103),(208,95117554827398),(209,99515601338502),(213,194621209362531),(216,62266800964111099392024591),(217,129206173704365),(220,1053948423730757738),(222,10847144907794660253702),(227,100067236438150),(228,126456052433063),(229,126455515504774),(230,126456052375686),(233,338953308851631863404121346480129729749039),(234,9187564041574429335706),(235,1085492868750647441),(238,156546505898354161178027518096747805097990),(241,95792025181531696241400230115251324571130567489478671),(242,13355924648406880313355),(243,10994736874783114616842),(247,842268248611438731),(249,869293696008462366),(253,9150512902143969075257),(254,133605428469948),(255,1053937981860438154),(256,1053944578930204810),(258,102261091418141),(260,102265051160634),(263,864776896872185887),(266,68915413320605300171202587),(276,50183042637112600627197218875465129998),(277,1026919682630975516),(279,1121529912375025817),(293,601709891897159250223108923542),(294,75264524628591469214933137),(295,927847634164383822),(300,1099008064873668765),(318,8892262983769162653838),(331,837769598330101906),(332,1089973376620331187),(333,1089971177462849682),(334,1089973376486105234),(337,1085497266461343889),(350,60154341706069255114639766889825648654),(373,108202698242195238399959087),(374,1116998270905163831),(379,9187546031024344858777),(380,8707921672960839467182),(398,824242854582894622),(399,1040432681274704047),(401,93693927983656080322551830),(413,9003105606937009922230),(414,9003105606937009897652),(417,72846488521924774184059056),(439,842259452384034912),(441,104580791106594977211703327),(442,113643491624268673533354039),(443,8966180594142089273514),(450,911190366955408677275857461328),(454,15839207605),(456,282280555275775397087943393298),(462,16712081601),(471,828762948562706598),(475,7674777890850203615367),(478,4722884455657577693222),(479,1040455773166624934),(483,38219726978965011892785803203463151766),(486,129757070581948),(488,13651108587333000773682),(493,136903225057464),(495,8707921672962852733102),(508,12175328513094859710474),(522,995412625906122888),(524,269902968788200383292715319340),(527,129207784546474),(530,53199082445646305766228104),(554,5030621960437072244648169614721120),(555,8744810635517526138919),(558,1121528814205788361),(559,13208332681419566997542),(563,96768768532615),(565,131955691233424),(569,2332724719933924086383570313297926),(574,64684283546847403920375894),(577,136355549880529),(579,69518842685763405895426071),(581,136353804386393),(584,133055739748507),(589,119861331779735),(594,133605831155925),(599,73752592536779443454320793),(608,869296444452053046),(626,1103483076057931942),(636,136354006221005),(641,1058470169930997930),(650,1121529913650462902),(661,8080633257327412322444),(663,8670938091379322232970),(680,194620672491619),(681,9187573048773751275677),(682,16242262243),(684,15705358563),(685,16242229475),(687,12081004640),(714,1094503917570941109),(716,124807254859956),(717,1080989266975490160),(718,1085497268072161425),(724,136355549880550),(725,1121530463741853880),(726,16624574905800796888285198),(727,136355549880520),(729,1085496718114914480),(739,8966176090543468544187),(743,113259361722383),(747,111829881506892948957519927),(748,269902968788159846498022473772),(749,277331515718200797126260490274),(751,1085496716705767594),(755,1058458625931321514),(758,1085494517279621265),(763,9187559541273404022956),(769,85768014356507),(787,539769061058762446553242501160),(794,576522881690370096),(797,1675405039931916340),(799,684613670324084766),(807,1117027414004367540),(816,131957033476281),(828,134704335896755),(829,3473536),(836,14351864145614343323654),(837,8633913992245169733770),(838,14499438098204019736582),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(844,279805884750272098667825020966),(845,3481969),(846,3514655),(847,3547451),(848,3383424),(852,576519582752784426),(854,8670987633724942090304),(855,1562766114872803342),(856,2547999),(857,120402966142999),(858,1116998272918749241),(859,3547423),(862,103916131229862),(863,3539072),(864,3187043),(865,56826413437437686706446470),(867,3285287),(868,2711851),(869,106115221545133),(872,2482304),(874,3547439),(877,1876188),(878,163354646046384696539016463816118745096239),(880,13208337187768711635017),(882,3547447),(883,1121496924475826326),(889,1094498968963309715),(890,12766142244557404200991),(892,9663930393),(895,1950088878576943126),(896,2028448957264014187361744988487686),(897,1058448728514674830),(898,511805949951477851509452113648690531991618),(899,15052993570294320398402),(904,1121502422637977753),(905,3023183),(907,4722848401019082522671),(908,3481935),(909,3514703),(911,3514715),(912,109411771653779054783848495),(914,2842967),(915,3449175),(917,3514711),(922,576493741612089370),(924,1026919682630877200),(926,13023977843319485694008),(927,3514721),(928,11437373169657520209951),(930,80273610948638),(933,3449191),(934,3481959),(937,134156257861819),(940,287236849716500806075570118703),(941,69823878608786598065922194),(947,7969817698090674757768),(948,1035908187906162790),(951,1090000867430719627),(952,134702725243050),(953,287236849347309189185243791398),(957,950361788171845811),(959,117660227608662),(960,1089951383434608754),(962,13872496542763753201752),(963,1026942225639637192),(965,1080944184179867760),(966,702641815480746012),(967,576527280542253112),(968,846779546028187787),(969,963870386218524806),(970,3408000),(971,3440768),(972,1117018063994454136),(974,128654941454442),(978,96768768655499),(979,1425454),(995,684627416971264024),(1014,837771247530205330),(1015,74962256293719262833090758),(1032,125356406628524),(1049,12987052816778924785689),(1051,100067639132214),(1053,102266662387770),(1055,864771402066083904),(1056,1085489020191482032),(1058,113261778665550),(1060,117659825176662),(1062,981864992377716826),(1064,106114952462382),(1065,1053937981860438171),(1068,65893393987040003142942866),(1070,284757342233196325944452268046),(1071,133605831188693),(1075,12765628834750780817487),(1076,9150422825756194070571),(1081,130304678666394),(1119,126455918198886),(1123,188022327369750),(1137,1040445325188653191),(1138,936862535503691847),(1141,8670811983992216232071),(1175,12322934001327489499206),(1176,125359158403281),(1178,2941231),(1179,1117019159009239136),(1180,1117024659184681049),(1181,846779546229465235),(1182,3449209),(1183,837722313356206107),(1185,1026940026482163865),(1186,3088695),(1187,576511335945879578),(1188,508960090381549647),(1189,1080943081916342302),(1191,8929061902373466046630),(1192,576527279736946744),(1193,544999334170386520),(1195,12359895052267089952816),(1196,1053962173196869770),(1197,1026937277300465809),(1198,11142297321521979711530),(1199,828762948495417479),(1200,316946806196318497931247566862),(1201,1094478076094898346),(1202,8855419025868775497821),(1203,3506304),(1204,2547840),(1205,1058439924568932382),(1207,11142315338119512449038),(1209,1179713),(1210,1094477525801844870),(1212,136355079839911),(1215,1062978716488294539),(1217,16375980203),(1218,132506923630800),(1219,1044962122311065775),(1220,559606930624056423382736355374),(1221,1121523864993988761),(1222,136905506832562),(1223,869297544836251801),(1225,1121528813870096557),(1226,103914385440798),(1228,3449143),(1230,3416379),(1231,17833500702891379806879758),(1232,103914385702970),(1233,80273610948704),(1234,14765531309),(1235,1040432131049119914),(1236,3481903),(1237,576487143736918030),(1238,133605831123122),(1240,792729753295634571),(1241,106115489980589),(1242,12953444525),(1243,1040432131183337622),(1244,125359158419656),(1245,9187451432340009681032),(1246,132504104698029),(1247,14315123807345938333762),(1248,16174817453),(1249,1876156),(1250,136905506881720),(1252,133606032556210),(1253,16309330098),(1255,1058448728581857446),(1256,1085473625686343855),(1257,2580791),(1258,136905506963634),(1259,1094504467595583658),(1260,3416411),(1261,128101762514974),(1262,136905507012824),(1263,16644055070),(1266,16644571265),(1267,136351656714294),(1268,1044962120432017583),(1269,1040432130981970062),(1272,13208413754460270542886),(1273,121508115734677),(1275,1053905541636317280),(1276,8412697185146740506780),(1277,8080597228530393317516),(1278,981870487116439579),(1280,16309330130),(1281,932347939015483531),(1282,8892371093803075444872),(1283,9150670557827942875312),(1284,16644964481),(1285,16711983288),(1287,132505715417264),(1289,129206173802669),(1290,1116994424628682904),(1291,3449203),(1292,792727552393306248),(1293,103366643761203),(1295,102816753819802),(1297,932341341542989959),(1301,3416435),(1304,9150688575525389566132),(1305,1085492868750647503),(1306,129207784136843),(1308,132506923581610),(1309,6752197464743610499168),(1310,1103503419372044444),(1311,16376365117),(1312,18136064262251954405949466),(1313,134156593750236),(1314,864757652734271518),(1315,1117027414004408500),(1316,1080977169931051089),(1317,14765433011),(1319,3481963),(1320,15839494325),(1321,103915594293390),(1322,134155184119989),(1323,11585073225236054728730),(1325,3416427),(1326,133052987965554),(1327,15839232117),(1329,1103514963975757970),(1330,9187577548526832779416),(1331,788225053955334286),(1332,13873054995715153657912),(1334,134155184119995),(1336,819738700904062999),(1337,1085494518957596873),(1338,1080969475833340048),(1339,74962293209726508034818248),(1340,103915929706592),(1342,71333707672649395509747776),(1343,1026942225236975816),(1344,136903694680169),(1345,864792845495984280),(1346,75264635363109006095352008),(1347,1914089222441615402),(1349,12953493680),(1350,9150454358654328406168),(1351,1094477526070509718),(1352,136905573728361),(1353,1094477526070542490),(1354,869297544030929050),(1355,12953518253),(1356,1085496718115152076),(1357,977398780709625990),(1358,1099010266179010764),(1359,1094498968359362743),(1360,828762948898046099),(1361,4722848418613416312911),(1364,1099011915513651410),(1366,106114483200145),(1368,1121528813870252208),(1369,132502963167313),(1372,35063091961364546388115530),(1375,1121529913046163639),(1376,576491542320398358),(1377,12953518237),(1378,13577312604388730871887),(1380,2842927),(1381,576509136654090262),(1382,106115422945437),(1383,842269349196734606),(1384,4722762847470307696671),(1387,576493191252230170),(1389,69520909405732027682111622),(1390,1035929081647349934),(1394,13208413754460270772294),(1395,950360688727310483),(1396,1121529913046130869),(1397,8560329705974331457736),(1398,1040455772629491847),(1399,1117025764669882573),(1401,136905506963666),(1402,136905507045596),(1403,55501394696090505583584120917939585054),(1406,1121529911972389045),(1407,12765561280205473407007),(1410,133606502260949),(1411,8707921672962785788108),(1412,100949475365906288218857546),(1414,1121528814205984976),(1415,101167352135815),(1416,1121530462130938039),(1417,131957033582792),(1418,2842752),(1419,1094478076094881962),(1420,9003105606939157643476),(1421,1116992773347090489),(1422,125356406571179),(1425,576487143736950822),(1427,134155184070813),(1428,136903694655641),(1429,12618009843415447429145),(1430,792729753094414482),(1432,132504104689837),(1436,1117025764334338260),(1438,106115490046105),(1439,827042477460455760500823244872),(1440,125359158263965),(1441,1062974869808316573),(1442,129757137477805),(1443,1099011912359174291),(1444,9187573047676253159636),(1445,113652604392412726822567977),(1446,1085494518957662409),(1448,132504104698001),(1449,132504104444049),(1450,106115221397534),(1452,1121523315976560841),(1453,132506990485703),(1454,132506990485680),(1457,133605831139541),(1458,75264598370518574176632985),(1460,8296332496021207130562548075782162),(1462,828762946549137542),(1464,1085496717980950733),(1465,8412584596255030878347),(1466,1630361895557636173),(1467,95667981393966),(1468,869298094726283417),(1469,106115422847129),(1470,127008761258150),(1471,106115422830746),(1472,986391685037965469),(1473,73450951463264434129682638),(1476,8929066404873044705419),(1477,132506923507913),(1478,133605830910133),(1480,1121529913180324012),(1481,1058449279075721355),(1483,1085473625149415454),(1484,12618036865563303231567),(1485,70729097265498520244568235),(1486,129205167038618),(1487,1058452027854921882),(1490,1094477526137757831),(1492,8929061901822569136274),(1494,136905572950073),(1496,1085496717980852429),(1497,576524531696025650),(1498,1121521666105204940),(1501,1121521666105114777),(1502,129207381868717),(1503,136902151209113),(1504,12953518129),(1506,129207381745837),(1507,136903963140277),(1509,8929070911221921120426),(1510,576524531696156754),(1513,1121529912375042229),(1514,842273747780214938),(1515,129207381631133),(1516,13758734493),(1517,8670987648019868237962),(1518,38689869442725882091987023),(1520,132506990280785),(1523,8892393620597372199057),(1524,16376365229),(1525,1062974870412394684),(1526,1121530462130856089),(1527,1094478076094898330),(1528,1121529911972421813),(1529,6494033123002691993736),(1530,75264598451599862023159995),(1531,134156593365165),(1533,869297544769175725),(1536,8670902063132998738076),(1537,8670987639222433071242),(1540,134156190711981),(1542,1085497266528428177),(1545,134702725243034),(1546,846849518089030855946956030024),(1547,111829918476942290041921591),(1548,995415378108162204),(1549,106115422896298),(1550,93696068076206599713513494),(1551,1026942225639629000),(1552,106115422691473),(1553,1121502422503882782),(1554,851282596369686674),(1557,12618090910408166268950),(1558,12618090910408166268998),(1559,8965964399367460831366),(1561,136903694680245),(1564,133606502006965),(1565,576493741612023834),(1566,13761568335255637671942),(1567,134153036505261),(1568,106115490054193),(1569,12765561280206010277917),(1570,7626800087267668160892827654226016),(1573,1058448728716075162),(1578,8412544060560386654354),(1581,792729752825897095),(1582,1058449279075868826),(1583,1085463729074946190),(1584,981904030141407378),(1585,8486322025257252274310),(1586,113643749955257344492838937),(1587,134155184021661),(1588,1085463728604979342),(1589,12214255641),(1590,106115490029721),(1591,106115020071065),(1593,990894732896010387),(1594,14765400237),(1595,103366643761299),(1596,1085497266528559277),(1597,1573008),(1598,96218677100583),(1599,85768416772113),(1601,1103514961828012178),(1602,13577871061738244931632),(1603,85768349671449),(1604,1950085030084952078),(1605,85768349671441),(1606,98416425255046),(1607,8966135548799832473746),(1608,4722830383871055749134),(1609,1040432681274695830),(1610,788210208669253766),(1611,1085495065357689003),(1612,8523413684433464967302),(1613,981868288160776257),(1614,1053944573828915243),(1615,1040450824424702118),(1616,8523422700980582056135),(1619,1098998170074448028),(1620,16711983320),(1621,129206173646957),(1622,15369437304),(1623,9150620988537844391975),(1624,11437499272096421175334),(1627,13060772240176380764199),(1629,127008760782983),(1632,1035927976296177703),(1634,1121528814205796553),(1635,12322888959833724805134),(1636,111225898279992691517685777),(1637,12617969311018801094687),(1638,968374537145409671),(1640,1085496717980590253),(1641,7674710322558048206879),(1642,12322934001327489499150),(1643,1080994218401956011),(1645,1089970077414080626),(1646,8412584591307564245134),(1647,68915892971992665942253714),(1648,1026919682899566764),(1649,12081004574),(1650,15839232093),(1651,846779546095444138),(1652,846779546095444141),(1654,1117025764334076084),(1655,105565197271104),(1656,7084391996402578055232),(1657,824256600088977543),(1658,8043645166094993940544),(1659,102816283992218),(1660,1116998273120755879),(1662,8523413693231168536710),(1663,8486466149785069477952),(1664,102816753819818),(1665,1099010266178748588),(1668,8929066404873380405418),(1669,995415378779332754),(1670,6862977020473640075402),(1671,15369715868),(1672,129207784399021),(1673,129207784300717),(1674,842269349196808334),(1675,130304678707373),(1676,129754922934453),(1677,9150566928848098377817),(1679,15369650290),(1680,12322906976431257542726),(1682,1085495067438088337),(1683,136905507045564),(1684,7600878270131204579382),(1685,12953542832),(1686,106115422945461),(1687,8855491101059899105452),(1688,73753330280427306270163115),(1689,1080970025991839919),(1690,1058470170803527855),(1691,995413179554291858),(1693,1040455770549117063),(1694,788210208870621214),(1695,1099008615904665773),(1699,134703127953589),(1700,130303873360038),(1701,932325396946477086),(1702,70729023428980979902275750),(1704,9187397382547679944840),(1705,1085466478122246174),(1707,7969898747490334834833),(1708,106115422945456),(1709,606664070385771537973663629468),(1712,576504738070741006),(1714,85771571175454),(1716,136905372303390),(1717,105563317608478),(1718,83569393803294),(1720,100949106403997718168330257),(1721,134156593750204),(1722,83569393516561),(1723,12765628834750780792858),(1724,8633923006042299809964),(1725,13355929156955920621615),(1726,1094503917571219657),(1727,129208119345182),(1728,846779546430816403),(1729,8892199938323725557814),(1731,7121262966551994310710),(1732,7969822201690302128264),(1733,74960522101592658407694488),(1734,9150634525729301405844),(1735,73146875099735434166681735),(1736,12953518261),(1737,13208386729564038815782),(1739,106115154485424),(1740,8744810635517526139046),(1741,130305752514731),(1745,8671001163217602461900),(1746,1058471821681836238),(1747,129207985979598),(1748,73148498426727470214791335),(1749,16175112368),(1750,101167351849095),(1751,136905507012792),(1752,601696894284350887331099623488),(1753,792729752087707787),(1754,1117024664487215270),(1755,1040432130981437511),(1756,1062978719977996460),(1758,106115557064734),(1760,8707921672960638042284),(1761,11437373169657520111647),(1762,1094504467058622643),(1764,927820695659610193),(1765,9150675058121249792105),(1766,68915413334124900717248646),(1767,136351522848888),(1768,103371201321300480420937750),(1769,747786514375139103323181146126),(1770,12765628834200420999194),(1771,13355924648408021327914),(1772,1058449279075877039),(1773,869297543829381259),(1774,8412584596256037666991),(1775,1094500066327421100),(1776,968375087236792473),(1777,132505916514461),(1778,13651113095330339184727),(1779,9150675064173530349741),(1781,15235186860),(1782,1026923531660058796),(1783,8412526040113690525830),(1784,869297544769167533),(1785,132505916629165),(1786,581897711858115771405358702748),(1787,113643749955257346237980728),(1788,1932092074401251350),(1789,1085463728873414798),(1792,68915893003520062491336849),(1795,8634121186418619629703),(1797,824254950485901447),(1799,1058470169125691562),(1800,1040432681274720431),(1801,7121285486749288890539),(1802,8080516174183870578843),(1803,927798153926205470),(1804,11437499272096421175318),(1805,1022419932166848682),(1807,1121521114201645228),(1808,102816485359770),(1809,576504187979350030),(1810,98967590469656),(1811,846779546028318867),(1812,7600923328665922953231),(1814,8486430115490425069607),(1815,10201333825),(1816,981870484633411611),(1818,981897975645864011),(1819,8892357580805304287377),(1823,851276548451680422),(1825,14905496164052754554914),(1826,968367938397724810),(1827,134703060787329),(1828,6288161053426657854351766192578582),(1829,106115489980561),(1830,134702188167317),(1831,927794302950825999),(1832,1099011913835569335),(1833,7564011833272860573837),(1834,106115489964177),(1835,1116998273120706712),(1836,1067480117562171565),(1838,119859250946183),(1839,1058470171944239243),(1840,1040432681274515591),(1841,6863017558368784269427),(1842,123617129618052973334986786),(1843,6936682921528617214091),(1845,1026923531458723979),(1846,569517707998579937309006938246),(1847,1058442681200525451),(1848,932341891634380939),(1849,8523413693231168536719),(1850,20106601885204116591857456178595725346),(1851,70729798237268071574225031),(1853,1121530463808970936),(1854,14362869846),(1856,8966135553199758000274),(1857,1396207697397170198),(1858,132504104698031),(1860,96768768688167),(1861,18136064199188363872485390),(1862,1121529912375124149),(1864,117570471175457090184601610),(1865,1085473625216540847),(1866,8892357567608949940381),(1867,8892393618399087263920),(1870,12765583798204147130397),(1871,112443752355270242096021554),(1872,9187523509178923942041),(1874,136905506914492),(1875,4722884429816101527578),(1876,13872496542763753201720),(1878,11437526291494759424041),(1883,136902151209141),(1888,1121529913650503862),(1889,8412557571358731739286),(1896,4722848400468722704410),(1897,1099003668169392307),(1899,1693423836756484184),(1901,8892389102701946159248),(1903,8043744286519219970071),(1908,102816283967645),(1910,75263602106724806187786394),(1912,73450877464594764864536748),(1917,653100020690649169),(1923,7674750854955567030412),(1924,9150639005139001606187),(1925,6789217056979600720008),(1929,1094503914618151085),(1931,1121529913650028701),(1932,1094492919233421465),(1933,7969822201690302128278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31bc1b08de7000d 0x298c51f8e8a84a3 0x514406851f0236 0x14577840b04a2) (w 0x2df467e89b90006 0x406f85ad035a 0x21a4039827f0a72 0x227447d8a09122e)) (q (w 0x1e9c0e989df110a 0x74341867f0372 0x4c2aa806f0076 0x19fc3418013049e) (w 0xe74495401d8076 0x1a0c33f801d124e 0x262a00ec03b0026 0x10cc46e807313b6))) (q (q (w 0x1c8428685f908ea 0x1bc438c8a4f0e3e 0xfc4091832b0dde 0x46c4cf414583c2) (w 0x1acc411807303a7 0x24143ff814511da 0x784188839d1586 0x6b415e414584fe)) (q (w 0x26a438c8a4f046a 0x208c03980690dde 0x93e0f088cb09fe 0x33f412881d30ffd) (w 0x208c03985ad035a 0x93c47685390d66 0x23fc2b881451412 0x241c13f81e11196)))) (q (q (q (w 0x744818877111e 0x1bc2aa87a70026 0x7600981270076 0x27146d784f71625) (w 0x6a01dc311073a 0xdfc19c835f06b6 0xce41af801a80df 0x49e26d878e8037)) (q (w 0x9bc41d85cf1ba5 0xd841c0824904d6 0x9bc0c2414598de 0xc2c00d838104d6) (w 0x51400dcd0f00de 0x1e5435f899d0daa 0x1b440a2406f89fe 0x20ac0b88806828b))) (q (q (w 0x20840b887fc830b 0x22146e1883083a7 0x1e5c4cc8127195e 0x429c81d2849f) (w 0xb8c19d8633049e 0x156435f86d5023a 0x1be037803b028a 0x24644908df71249)) (q (w 0x1e9c04c806c823b 0x22646fb889c80db 0x1b44104099912a 0x374c5918e2d00e6) (w 0x14e408e809903c2 0x18cc124824f0002 0x2b0c19e838105c6 0x1a843c18c6f06c2))))) (q (q (q (q (w 0xec3d386bf0daa 0x3354404406d8ab2 0xfc40b38073023e 0x5160b887f8823f) (w 0x1e544ec811f103a 0xbaa08fc67b0e32 0x20a441688310b22 0x29a419d4167902a)) (q (w 0x32bc1c184db05c6 0x1cc6e982350492 0x1e9c10481e102ce 0x1d2c35087830ab2) (w 0x59e35f86d50f2e 0x40b38145014d 0x61408f81d30a72 0x74037803b00da))) (q (q (w 0x373a036c0130f4e 0xd841c0806f84d6 0x5c440640a798de 0x19fc50489df014e) (w 0x74009803b00da 0xdfc1ad833c8077 0xd7c1ad8dea80db 0x946319812682cf)) (q (w 0xa42d186051685 0xd8419e83810ade 0x173c114425598de 0xe0c1af835b04de) (w 0x26e44d2425786fe 0x15bc2d181271b9e 0xc2c19d80290c66 0x429f825705c6)))) (q (q (q (w 0x1b54009839d0f4e 0x6c0e942578d7e 0x1e544ce82570a72 0x7401d82550f4e) (w 0x59c1bf401b8026 0x59c4de8dea84ab 0x6c12bc2550616 0x6c4422401b8026)) (q (w 0x49c6e741b18452 0x40d8838305c6 0x61408f81d30a72 0x1e9c00986bf0daa) (w 0x18f400e833d0c66 0xd841af835b067a 0x6c01d801d0026 0x9a42e789aa823f))) (q (q (w 0x15bc0d681c7000e 0xc2c19d82491b6a 0x47c1bf83810622 0xec00e87a70026) (w 0x1c0e3401b8036 0xc4412a403b9b6a 0x4c0b3801a823f 0x1eac0f087b8830b)) (q (w 0x173c57b823102f6 0x9246f58269043a 0x6141bf83810616 0x1afc33d86d50e32) (w 0x6e00987a70036 0x6160b8817b0f41 0x6c61af835b1b9d 0xdfc1c0830b00dd)))))) (q (q (q (q (q (w 0x1b2037c39d0362 0x1bc50483110c7a 0x95c08f8a0880db 0xd6c681406d80da) (w 0x19fc036406f834a 0x6e00e80130036 0x38b40db8d7711e5 0x35dc43a406d8592)) (q (w 0x276408e806d10e2 0x1e5c3ca87831332 0x94087406d8d42 0x16bc0e383e5023f) (w 0x1b40148db50cc2 0x27cc13b86330c46 0x306c3a981190a26 0x84410e8a950a42))) (q (q (w 0xc2c4c78b31134a 0xdfc1c082e30622 0x35e2036c34d0f4e 0x9ac778826b1022) (w 0x2d9469f8d028363 0x72114c63d1a4e 0x1b6009801b00da 0xd344e181b10701)) (q (w 0xc4438882288363 0xd3403681b11412 0x6e00e80130036 0x18aa036c8111d01) (w 0x234a0d8c2af0576 0x2482114c88912de 0x246212ac89903c2 0x16d42c785750b16)))) (q (q (q (w 0xe8412a85ff0c02 0x8c40d68433086a 0x1b5438c82330452 0x1a8435f867b0ed6) (w 0x27e429c88488453 0x9e61a38c6c84b7 0xe04545835f0abd 0xa861ad8c6c84f7)) (q (w 0xa9613d826b0abe 0x349c0338a090451 0x9a410e87b51b92 0x924150855f06be) (w 0x8a648288cb04f6 0x8a215ec2690abd 0x743d38013054a 0x38d46b0401d8036))) (q (q (w 0x37245bf80670a26 0x269413482110f6a 0xdfc188898f1412 0x9ec152834d120a) (w 0x240c3d380131196 0x200a00dc01d0036 0x39c6718c550236 0xca4192827705ba)) (q (w 0x8c40398ce2803b 0x78400e86ef1352 0x2b0c422879d1076 0xdfc1af83390542) (w 0x7618283830492 0x1e9a114c00d18a9 0x76009801b003a 0xb0e0c28c7f0f45))))) (q (q (q (q (w 0x4c00d830500e1 0x15b417c401b803a 0x177412b80c8803b 0x1e02064c0130036) (w 0x282419e811b1d4e 0x1c115800d0016 0xbe42b682f70cda 0x361c0b3883b19c6)) (q (w 0x2b0c1c182190672 0xb0c009837f06b6 0x4c56180c90036 0xdfc10c835b0abe) (w 0x246a12bc0130706 0x174c2ff88811922 0xe840ec858b0b9a 0x10cc21a823107d2))) (q (q (w 0x19ec38d86d50d36 0x336a162c9670d7e 0x15b4336800d067a 0xd6c1af816705f2) (w 0x3a9c2b6821485d7 0x20ec41b8ce305f2 0xd7c1b0816705d6 0xc2c00d83810672)) (q (w 0x95c18880c91412 0x107451e42158026 0x2175c9a50ce6 0x6dc2c885390d32) (w 0x1da43c58bdb07d2 0x34005803b0ba2 0x37042b68b1d000e 0x21146f58dcf0abe)))) (q (q (q (w 0x1eba01dc2691b0e 0x173c162881d02f6 0x155c0e485a91492 0x92450486731462) (w 0x87410885cb06f2 0xc2c10a803b04e6 0x6c3d382570622 0x56a17bc0c90026)) (q (w 0xb121b3c5110a3a 0x11546e481c90b52 0x282417b88cb120a 0xd9c10e85cf0492) (w 0xec139821b0366 0x6c3d383110616 0x4c10a83790192 0x144417541c984ae))) (q (q (w 0x8740d981c9134a 0x8541bc803b04e6 0x95c188830b0192 0xee00987a70036) (w 0xea064c34b0701 0x27e2038c01300e2 0x2c720e4cdeb1b4a 0x8566f58bdb1b4a)) (q (w 0x4fc5e585c717b5 0x263c5cf81f10366 0xc2c1a68b930192 0x4c00d803b00e2) (w 0x95e1858df483e3 0x2e7c12b85131789 0x1c41a681f1131e 0xee01d80130036))))))) (q (q (q (q (q (q (w 0x1c60ec85d312c1 0x766f5801d1021 0x59c1ef856d0451 0xec182853f06b6) (w 0x7c610c80130036 0x7c46f082af0039 0xec182801b0432 0xec18283830026)) (q (w 0xec182837f0026 0xcb456e401d8026 0x15b429c8aeb0b96 0x37ac0e483970ad6) (w 0xdfc1a383490452 0xc1400d801d159a 0x1ed200dc0130076 0x7616188231916))) (q (q (w 0x338c68781710455 0xd7c1ad83610abe 0x20240b8882c8077 0x14ec01d80128393) (w 0x1164306403b8036 0x14ec3cc85eb0686 0x19fc05141f19b56 0xdf4171830b03e2)) (q (w 0x78c47c40a3873a 0xe1c0db896f067a 0x1b54319819304fe 0x1e3c5608ad11646) (w 0x136c06f81e10d7e 0x1e746f582e30cfe 0x29c5cb8d831076 0x9241ce8c6f1586)))) (q (q (q (w 0x153c6bd40a784d6 0x9bc05382c283c7 0x43d3842d0146 0x14f4009803b0a76) (w 0x28e00982a50036 0x20c410e8a5f024d 0x9446e740a799c6 0x5ec3df41f19a06)) (q (w 0x19cc3198251824e 0x29c0f8821d04d2 0xe0417183111412 0x95e0008c6f1586) (w 0xb0a162c37f0025 0xc4418581f104d2 0x4c1c082c505c6 0x7c434181c883e3))) (q (q (w 0x14f4000801304ae 0x726051803b0036 0x1ed435f80631911 0xc4413482491412) (w 0x31bc561855f0702 0xa8415e87b484af 0xaf63ff816d0702 0x223c41181e104ae)) (q (w 0x4c3d381c91206 0xbe2051c0a30076 0x1242ef41c982ce 0x191429b855b07f6) (w 0x9ac6e08db918de 0x15bc5198015130a 0x72433b86730952 0x6c009853b0bba))))) (q (q (q (q (w 0x372c48d40158146 0x18cc6da846d0c5e 0x6b40db865b1996 0x136c0938e1904ee) (w 0x373c06f8ac11b86 0x1cac41b883b1bd6 0x1e0c35f86e512ce 0x275c12740498d42)) (q (w 0x87433986331462 0xe0405380490422 0x148438f8afe8093 0x6cc4d2896707d2) (w 0x223c41188ed0abe 0xe04000853b0092 0xb8c3d38a090a7a 0xec1bf83110616))) (q (q (w 0x54009801b0146 0x2b34598898e8003 0xe0413782c2802b 0x4c0008015069a) (w 0x1fec0b8881e802b 0x4c00a82a48077 0x12612880a6802b 0x12440f817b0f61)) (q (w 0x9a433986330a7a 0x2824171898f043a 0x31bc3888acd0192 0xd345df4049869a) (w 0xd340f8803a8147 0x1240518a090a7a 0x5400980010036 0x6943228d028077)))) (q (q (q (w 0x6cc2e38d108093 0x2b340648139131e 0x28e1a68c6f0e22 0xd340518c0116f1) (w 0x84450d8ac08147 0x3242af8a0905c6 0xaf46378711159a 0x21dc41188dd01be)) (q (w 0xd3400a80a30076 0x4009801b0a7a 0x561a48e548003 0xdfc1af835b0451) (w 0x41828ac31a1e 0x600d853b0026 0x1f3a009c26b06f9 0xee0be801b82ee))) (q (q (w 0x2062051c17d1ad9 0x89c00080a78076 0x346f5806c824f 0x2c003884c80db) (w 0x9a47124139801a 0x7260bd81770f3e 0x7c60bb81710f81 0x7c43e181810fd1)) (q (w 0x946487859a849f 0x93a12bc5eb1d2d 0x4e2152c2270002 0xbfc0e4413991e2) (w 0x89c000837f0702 0x7ca15ec2a506c2 0xdfc1c087a305fe 0xd8415e87c30312)))))) (q (q (q (q (q (w 0x49c1138001054a 0x6261818c32824f 0x306a0f9cd5b0ced 0x270c6f682a5963a) (w 0xb160bd8d74857b 0xb143d181770f3d 0xbde35e894e85d7 0x2752196c53d1145)) (q (w 0x6940c843439022 0xd9e1ae8b728323 0x4a1bec56b0b0d 0x1c6f7401386be) (w 0x30fc68143978016 0xece1af8c088763 0xa721dac59112a1 0x2b0c12743c58566))) (q (q (w 0x2ab43d143c981fe 0xbfc671824f058a 0xb160bb80ff0792 0x2a6a1e4c2110701) (w 0x1ce21e7c027098e 0x5ec0c287b718de 0x9ce10e8272830b 0x253a1efc0e71541)) (q (w 0x1e7a1f2cadd1b52 0xbfc7128aad02f6 0xd8459e87c31586 0x7c43e143f3858a) (w 0x8aa162c3f3058a 0xdfc54b880306b6 0xb1418283f302e2 0xdfc1af8dbc87e7)))) (q (q (q (w 0xb1418283f307ff 0x8ae401822a858b 0x29c21f9c18f1c85 0x4ec0f744018582) (w 0x6461ce819083df 0x14ba201c0b31275 0x72401d440783de 0x102e6d58a068393)) (q (w 0x106220bc1a51bcd 0x69c0ea44198aca 0x108e2b285da83ab 0x3a52126c1a70499) (w 0x3b5c3824429834e 0x2966d580a48857 0x10a2126c26d0499 0x66c19b442986ca))) (q (q (w 0x85e10b8b1c8873 0x7fa152c8110549 0xbfc6c844498422 0x23b471a885c8897) (w 0x385c41444539196 0x116646388b888ab 0x258c1c082110579 0x66a15ec44b069a)) (q (w 0x7046da445b851e 0x222c26d888e88d3 0x11c61ae89b288df 0x18aa23bc27700d1) (w 0x19cc6f5856d1022 0x3534120447f8766 0x373c26d855e891f 0x11bc44e44a79092))))) (q (q (q (q (w 0x139e3658810898f 0x13ae3018e311041 0x39ba276c35f1ca9 0xec6b5450180ee) (w 0x221c0c587cc8a0b 0x149e0be882c8a3f 0x5c43fa813701f5 0x3bc23e40fb9032)) (q (w 0x149e29388b088fb 0x2062296c0bf0219 0x7e472f420f841e 0x1206240862c8a5f) (w 0x15060fb828f066d 0x83c0c3817d0fd1 0x151e0be8744841f 0x1526450817d1039))) (q (q (w 0x1576456817d1051 0x151a2b2c547107d 0x3ee10780fb026e 0x20c22a3c031012d) (w 0x1dc6fd457382fa 0xf4623a83d08aeb 0x10e62a081f70871 0x150640e8aa31055)) (q (w 0x44a2bec0bb15cd 0x22ca089c3d507b2 0x22bc456888703c6 0x2dc05c863083c7) (w 0xf6621d8408816f 0x10ee4158d771039 0x3ea2c1c17d19dd 0x375a07dc20f0276)))) (q (q (q (w 0x22bc45085978a9e 0x22aa2cdc8b3114a 0x38da2cfc82702fa 0x2864295809b0062) (w 0x99c2ba805500ee 0x77623c81dc8a57 0xcda2bac1bf1ced 0x190c240433783ea)) (q (w 0x33744d8800a8903 0x16b624486308b53 0x395c16f45b58526 0xdf61be87ee8b6f) (w 0xda11ac6d50469 0x31042fe40378802 0x199c541862a8803 0x38644e98a568b73))) (q (q (w 0xbb6176886c8b7b 0x5e60bc816f0f41 0x14222a0c5411041 0x1be441145c7825a) (w 0x232a175c2eb0fb2 0x5f445745498a92 0x5f445245cb9206 0x172c41545cf9042)) (q (w 0x177e1ac8eb68bb7 0x1fd43e7816b1031 0x17c60ba87c08bc3 0x67e47b819f1059) (w 0x23b22fcc5691b45 0x108442045fd8b9e 0x1e9c032896e8c33 0x92413782650f6a)))))))) (q (q (q (q (q (q (q (w 0x29da30ec8231196 0x1862317c421084e 0x2a2a31bc41d0366 0x177c2af463984de) (w 0x140598e6c8cb7 0x19a62e385408cc3 0x1f4a336c489052d 0x1a06465881d02ee)) (q (w 0x1fb2347c2c51201 0x32a454246978166 0x198c2bf86288d33 0x1a7c23b862a8d37) (w 0x35dc02887370a9a 0x19b2028c12d07e2 0x199c314862b061a 0x2c542e344779622))) (q (q (w 0x17c2351c81d0cdb 0x219c41545f182de 0x1f8c0bb882c8d4b 0x11c46f546a79292) (w 0x67c49046ab98de 0x1bc438f8e9c833f 0x23b2194c32908da 0x208a35cc8a51936)) (q (w 0x83c45387ff02de 0x38d457f88228d77 0x2cc31846cf9206 0x171c35246d1991e) (w 0x19ca36bcb150d4b 0x188c72c89831c7e 0x7042348deb05c2 0x11a60008f1901de)))) (q (q (q (w 0x17b236ccb150d9d 0x13242c346df84ce 0x15ae2b4856b1402 0x97c6f583630091) (w 0x159402a8077012a 0x134407480ed191e 0x1e544ec866908da 0xc6c1dc86df08d2)) (q (w 0x141401880010d76 0x1b7e63d89e50db2 0x43a375c26716b9 0x68237cc0bf01d2) (w 0x33e41dd825f0f4a 0x3bc08a84d11022 0x18c432286f9191e 0x2764334846d0c52))) (q (q (w 0xc436f85590f2a 0x167c2828b410002 0x279418d85210db2 0x1b7e2fe86bb18f6) (w 0x14da37dc5dd16b9 0x2e0c2ab842716c6 0x2aa4236866c8dfb 0x1c162908b830cd6)) (q (w 0x20b21c9c3931831 0x37aa384c81d089a 0x2c54621470f8c8a 0x1dc2b247158ffe) (w 0x8341f585d88e3b 0x138c562860115fe 0x25242c8876b0e3e 0x22c43508967089a))))) (q (q (q (q (w 0x22a444f8819116a 0xfae2ee86ea841b 0xeec03d81ad0055 0x7e40cc85791c8a) (w 0xc458385cd0a9a 0x18a421781048777 0xeec2e9866b0bf6 0xfa41f58905126e)) (q (w 0x1d2c2e38aff08da 0xc437c876b0e3e 0x1a844b387970002 0x1c140ba89010fb2) (w 0x23b448488a71046 0x31ec2a489e50a42 0x14cc36f85f9073e 0xcf2082c6bb0a6a))) (q (q (w 0x11a4335833b1b12 0x1022217cb830aae 0x174c12483bb0a02 0x1dac3a58ac50c02) (w 0x1c2435087970b22 0x8340be8831105a 0x1be41f5842f0aba 0x173c28280010062)) (q (w 0x17e41cf83cb020a 0x31ec35d85350a66 0x1b7c2d889e50a92 0x22c2082c31b0a42) (w 0x19b2106c6830d0e 0x229c48288230d0a 0x1a5c4c643bb91da 0x1a6c26843eb8996)))) (q (q (q (w 0x232c0288822885f 0x1414234c90311da 0x260c1d882410f4e 0xab4408830906ca) (w 0x1564315833b05a2 0x1aec5a085a70b4a 0x2714654831b0a42 0xb46082863d0cc6)) (q (w 0x284c20e8a7f078d 0x1774693838d1b72 0x27141c986fd0d32 0xeea1e3c63d1952) (w 0x3c5c5c88b290a0a 0x169c1eb84d108da 0xfac16883c71682 0x18f44e28ca90cc6))) (q (q (w 0x41618d8521020a 0x277c46c80510371 0x11a433f88fb0cfe 0x249433e892080a3) (w 0xeee1d8838085a3 0xf1e465867f11b1 0xf5e2af867f1b9d 0x8ac2ecc1710abd)) (q (w 0x17ee30c826b172e 0x23b234bc26f0039 0x19fc481469b83a6 0xc6c3d381e11e12) (w 0x1a8e35188c88dbf 0x1abe352812d0d5d 0x1bae0d4856f08fd 0x1614390cd990c15)))))) (q (q (q (q (q (w 0xa5c05984d10afe 0x14dc42f84811d26 0x1b62391c2650c32 0x17ec29b4729849e) (w 0x74a2fdc6430c8a 0x17ec23480510e52 0x148439187a70002 0x18c20e9c31b0be6)) (q (w 0x74c2ac8c8f0cc2 0x18620e9c3930636 0x74c24e85370d2e 0x198414b41d3820a) (w 0x2fac24e848106b6 0x17743178a770a6e 0x41418d81d30dfa 0x33820e9c3931a1e))) (q (q (w 0x7415089b504c6 0xa5e5048d0f0e52 0x1a6c14b80010e51 0x5ac3ec42979412) (w 0x93c234c7ff1046 0xa844da8ce08bf7 0x1c242c886010492 0x20c441688291046)) (q (w 0x2824350876b1a1e 0xa8442846978dfa 0xa844da822a8e47 0x1a5c39181710543) (w 0x89c29082970bf6 0x1a5e0bb87d6852f 0x1ca647687239042 0x74c14b80010bf5)))) (q (q (q (w 0xd8474241d3820a 0x1cbe08281d3052f 0x13442c58025038d 0x1342399c5a30772) (w 0x18c433580b316b6 0x1ccc2ac8629191e 0x1a8a399ca011682 0x1cbc399846d0dae)) (q (w 0x1a8e18d81d30a42 0x2d3439b84870469 0x188435286af1682 0x144039846d0ade) (w 0x1e9c00087330dbe 0x279c1e389df052e 0x74c08285210d46 0x1eca11ac5f30636))) (q (q (w 0x23b4410817b16a2 0x4140e98361046a 0xa5e72582ea846b 0x1aac4da88110c61) (w 0x19a42368a01052e 0x28241b089670e3e 0xf1c0008a8c878f 0x1eca243c3610092)) (q (w 0x346c0bd80011c96 0x23b447b88211292 0x148411a84871192 0x8d608281d306c2) (w 0x2c1c339826b0e1d 0xcea243c5dd0df6 0x1aac1bf8b070cd6 0x14d41b0831b052e))))) (q (q (q (q (w 0x1cc06781688cd3 0x21dc41187d9025a 0x924642838c8d47 0x24e41c0837f151a) (w 0x1a0435186a70a8a 0x1a844b3876b0d3a 0x19a43d380011412 0x17e45a084870a42)) (q (w 0x4e22a2c53506c2 0xd8414b8c6f136a 0x19a400086968cd3 0x8d42a288ed1042) (w 0x23b20e9c10503a6 0x139c16e4235858a 0xc1607783051e32 0x4140e98d0f0bf6))) (q (q (w 0x4093846889cf 0x74c1b484e70f4e 0x10a46704469820a 0x139e1328d971b56) (w 0x14842a2c1270db1 0x74c27387a706d2 0xbaa334c10508d2 0x19ac5a08b5d04de)) (q (w 0x148433480510ade 0x139c3d385f3167a 0x414234836103a6 0x17e42438b4080a3) (w 0x8d2243c3610a6a 0x74c082848700a2 0x14841e3405188d2 0x41423483610092)))) (q (q (q (w 0x15143d3423580a2 0x4141b48521046a 0x8d60288a0903a6 0xd841e3cb3d052d) (w 0x5a408083b4890f 0x1afc1bf86b705c6 0x4b403987050d1e 0x232c48288230fb2)) (q (w 0x121c3d381271212 0xd8459e8369046a 0x282408281d308d2 0xd8459e872900a2) (w 0x14608281d308d2 0xe7c24e83eb09a1 0x156421385a50afe 0x37ac0b383b31a4e))) (q (q (w 0x32a43318477061a 0x414028863d138a 0x1bf431740518636 0x17e454c41018726) (w 0x74e29086d8820b 0x243a11ac3b51201 0x8d448243eb9292 0xbec36c8b8b1afa)) (q (w 0x134c48488a70fb2 0x14d44a1850513ca 0x12fc50086bb1682 0x250c35c852100a2) (w 0x12fc50086bb0a6a 0x994000423580a2 0xe4c29b84fd0c32 0xbee11a80510946))))))) (q (q (q (q (q (q (w 0x283c3678ac90c39 0x14d447f8903073e 0x144251852105f6 0x28240e94469846a) (w 0x14d408041d388d2 0x153437044699532 0x1e0c3a586290856 0x1a843cb8633092e)) (q (w 0x24dc207846d12a6 0x1bf429b87151202 0x128c26986130a42 0x241450488bd1212) (w 0x74c46588ff08d2 0x174c200442b80a2 0x18cc171876b0ce6 0x24dc4a983b50d42))) (q (q (w 0xd845a08d7d1202 0x11a450489050856 0x134c0e988ff1212 0x20220e9c23500a2) (w 0x10060b887f91292 0x1e544ec86030876 0x134c29082fb1412 0xbaa17dc1d300a2)) (q (w 0xbec215c36116a2 0x270c29a8943046a 0x14417d823506c2 0x11a635386808877) (w 0xd844e189430876 0x134c29082fb0a6a 0xbee0e9823500a2 0x1cfc2a584010e11)))) (q (q (q (w 0xe6c0808a0912ce 0x128c26985210a6e 0x40617d81d300a2 0x414375894308d1) (w 0xbec080853506c2 0x144269852103a6 0x41634d8101846a 0x41429a89430e51)) (q (w 0x406080805111e2 0x270c1b0818b1155 0x4165a088ff0fba 0x14408084f30bf5) (w 0x40427984ef020a 0x5fc3f4405180a2 0x4062f085f10f86 0x1f9c406816b1061))) (q (q (w 0xa2c0f48810820b 0x62e3c88c2e82ff 0x5fe19a817f0665 0x2cb20e9c1c318b5) (w 0x8d609d81370332 0x7160e280f3151d 0x2fbc02681370331 0x3ec1b742fb92c6)) (q (w 0xf0c0e1858c8737 0x4dc0cc83308787 0x62e3c8818b12ea 0x229a0f7c1ef0015) (w 0x7d40cc44019c5e 0x11a628f888e8877 0x11de24e84a91ca1 0x223c243c17d102d))))) (q (q (q (q (w 0x139e0288497910e 0x4277c1770f99 0x205c0bd87ab1c96 0x121c44344f386c2) (w 0x1fcc102888e890f 0x139c2798051040b 0x2422279c051111e 0x5f440a451f8ae6)) (q (w 0x35241bb454590ee 0x168c024800703d2 0x62c0e183c31c0e 0x1a1bbc3571386) (w 0x1ec2ac8acf171a 0xd5c4e1818b06ee 0x40518e2e86ef 0x2d0463d83770ae7))) (q (q (w 0x1aec27983571386 0x7dc6ef83308bc3 0x101c2b983570be3 0x13cc1ab89c30bc2) (w 0x428245738d76 0x5ec3d683770bc3 0x17821bbc819114e 0x229c1bb84070be2)) (q (w 0xd5c4e18b410ae6 0x362a1bbc4f30d76 0x15ce1a68d030762 0x17861a688591835) (w 0xe0454682651de1 0x17c61a6837f142a 0xd342f880491519 0x263a2f8c4f306ee)))) (q (q (q (w 0x274413285f399d2 0x97412d4603869a 0x18742f98d588c3b 0x17c400086030092) (w 0xddc1a689c30962 0x11c44c745f389e6 0x17cc2f88acd0002 0x18722f8c37709e6)) (q (w 0x7dc60d8ce70516 0x39b22f9c34d1386 0x13f40a384890806 0xd3424083330bc2) (w 0x13f61458a8c8903 0x41c9834d0902 0xddc25886fd0be6 0x306a240c5f109e6))) (q (q (w 0xd344e181f71bbe 0x2e342e1838c8bc3 0x306c1bf8a8d0be7 0x17c41a684fd069a) (w 0x178400084f306ee 0x13cc2f88481080e 0x51c07a437786ee 0x329c34c849d085e)) (q (w 0x85c5bf8c770726 0x2ed44e2830d0622 0xd343a989c3084e 0x18f427986bb073a) (w 0x339c000414786ee 0xec466b85590b72 0x2ed433185a50b4e 0x101e31e83571386)))))) (q (q (q (q (q (w 0x14542f285c31c35 0x2d0429a8553080e 0xeea203c3571386 0x169c203830d08fe) (w 0x2d045da85530cc6 0x14cc1ab8bf51386 0xddc31e81470a6a 0x1344b1414789e6)) (q (w 0x472b437797de 0xddc6668ba503fe 0x1aec1ab82fb12c6 0x7fe0a384e70522) (w 0x96a1ddc09518f5 0x343c29b84271a32 0x51c78984770962 0x92c2f98318880f))) (q (q (w 0xbec4b180f3174a 0x101c29a83570bf2 0x7fe0a381ff09ce 0x13ba125c67f111d) (w 0x205c09387a7060a 0x7fc4498369111e 0x7fa17dc051028e 0x7fe0a382fb057a)) (q (w 0xddc15ec3510b31 0x122455f81c5033a 0xb720e2c63d1ca2 0x3c4c70f89c50936) (w 0xa4472881c50ab2 0x223a0e2c63d157e 0x7fc0e284e7058a 0x3592028c051028e)))) (q (q (q (w 0x3c40cc414782f2 0x91a0bcc2e1199a 0xa3c16b819b003e 0x7fe00f8e0a838b) (w 0x19c17dc2430f4d 0xdc40a406780c2 0x5cc3d6403781a2 0x111c0308cc681a3)) (q (w 0x9040108242860b 0x109e0f48224880f 0x1062217c05502ad 0x139433344198a46) (w 0x7b42aa44778606 0x97c0e9824119fa 0xd4c02b84268903 0x126e29e8660884f))) (q (q (w 0x3da272cb4102bd 0x1c0207bc0030012 0x31e2054c4950152 0x87455844e78bd6) (w 0x75c2a344ef961a 0x20ba279c5331682 0xc2c52e44fd82fa 0x24c404f45379586)) (q (w 0x2ab429b4553821e 0x5ec0b887bd1016 0x13f641784fd1166 0x13f43f28177105d) (w 0x246048815e89fb 0x14de0b486b70d7d 0x36ca27ec4fd120d 0x74c11a45998012))))) (q (q (q (q (w 0xf6620d83d88b73 0x17940d982190799 0x106e61588a4879b 0x38822f0c077159d) (w 0x2040cd45f18162 0x3cc41f45f39446 0x6fc147819681e7 0x16322fcc2df05ba)) (q (w 0x287c18c46038382 0x49e09388a68c3b 0xb72317c475128d 0x50429f46618602) (w 0x33bc13083e48cc7 0x183458686090cbe 0x38a44b743e58c92 0x92467782610f4e))) (q (q (w 0xf940eb8beb16ba 0x1924453820d1156 0x221c4f286730c8e 0xc4c13080008cd3) (w 0x2fac5ae83db19de 0x1a0633986491156 0x1f3c17382f10845 0x436e81e305cf)) (q (w 0x80c13088af0f4e 0xe7c677840f0c6e 0x18345868cc5115a 0x22ac328886d0d02) (w 0x22cc44f883d1152 0x19dc453820d0d06 0x279433986470c92 0x35c445141e3910e)))) (q (q (q (w 0x1b4c2cd871b0a72 0x161c33481e1115a 0xf4c4438555115e 0x22841ee81d70f5a) (w 0x9843d386471466 0x2fac5ae864919de 0x279433981e307ca 0x786453820d1156)) (q (w 0x11b423a84d11145 0xfa42c58ab905aa 0x6cc2a6855b114a 0x8440f08a39079a) (w 0x2d741ee83db19de 0xf945f583d31262 0x83445988ab03c6 0x19cc3248633114e))) (q (q (w 0x78633b852113ca 0x1e9c1f48e290865 0x33bc45782610366 0x1c6c5ae88a10cd2) (w 0x75c5f58a330daa 0xf943af875d088e 0x229c10688ab03c2 0x19cc32386491a4e)) (q (w 0x1dbc20441e193ca 0x2e7468883cd0366 0x10845198b5d19de 0x19dc69388ab17d6) (w 0x78e33986470c92 0x78c586855b0d59 0x78e33986491a4e 0x142445084750659))))))))) (q (q (q (q (q (q (q (q (w 0x186c3bb871f1aee 0x754198811904ee 0x153c67788a50422 0x2c3466288ad1372) (w 0x349c45988ab0c1a 0x148433986490c66 0x7840f188af0cee 0x78e4f288a7041a)) (q (w 0x144c16984d10a7d 0x8440ea83310922 0x24c45ae83db19de 0x78c5f583d31466) (w 0x229c10688ab03c2 0x191c32486771a4e 0x1d620eac9e50ce6 0x22bc44386dd05ce))) (q (q (w 0x18dc5e587a70002 0x103c101821104c2 0x3314456839f19de 0x21b4340860d161a) (w 0x18cc324864703aa 0x349c33986771166 0x22a445589e50ca2 0x834341889f107a)) (q (w 0xfdc61e41d5914e 0x142c74f81bb08f6 0x1c7c50b85791d3a 0x1bbc37886ed0e9a) (w 0x22cc13f8a570a9e 0x194445785590362 0x229c44f883d13ca 0x48c14f88ad0672)))) (q (q (q (w 0x18b20f0c3630fea 0x17342ad81d90652 0x229409181e10b92 0x1fd429089b9183e) (w 0xd8c1578a510cce 0x163c67782bb056a 0x2c343048cc509ce 0x229c10688ab13ca)) (q (w 0x199a091c1d50672 0xaec15a8a511262 0x295c08d881883c3 0x153c30d87790d3e) (w 0x22cc76d827f115e 0x191c31e81d71466 0x83445589e50c66 0x8412041e3914e))) (q (q (w 0x199c189800118be 0xb040f186711262 0x84c45581e10672 0x22b41aa88870432) (w 0x2794453820d1326 0x860ea83650fea 0x199c18481810f9d 0x229c45586711262)) (q (w 0x7541b287f513ca 0x10ca0c0c02110da 0x1d3c38d8cc7031a 0x19c457854f0af2) (w 0x1eb44508edb035a 0x75c51988b3129e 0x604323863d0cbe 0x22b42c7802110da))))) (q (q (q (q (w 0x8641aa89930c16 0x111c453820d0426 0x279445581d503c2 0x22ac4f281e119de) (w 0x2b6c29f402183aa 0x2b7416e823b098a 0x307c43686bd161e 0x221c33389b90246)) (q (w 0xaec15a82af14a2 0x33142738cef06a2 0x754010860d161a 0x279445588a7041a) (w 0x19c45a086ba8043 0x1a144828cc511fe 0x19e4f280210d0e 0x2f643da81830ffd))) (q (q (w 0x191c2af839f049a 0x279466280670c92 0x1a1c342890511fe 0xd9435d40678042) (w 0x391c0f086728247 0x8434388ff13ca 0x75c63d418180ce 0x1a1448288ff0c8e)) (q (w 0x8434389e500ce 0x19c091867280cf 0x8434381810abe 0x2eec594855e8043) (w 0x24142f585e91c5e 0x842b688a70d0a 0xc3c01d406793ca 0x1a1c40c806713ca)))) (q (q (q (w 0x2eec053403b80ce 0x2794723803b0cce 0x8410685e90ada 0x17ac67780670d0e) (w 0x84033820d0d0e 0xee15a86748043 0x27a033c6490cce 0x20c2053c219043e)) (q (w 0x107420441819ad2 0x2c0038dcc8307 0x98464b8c5e831b 0x7861878b1c83ab) (w 0xcaa0f1cd011795 0xd5c35d420d84ee 0x6dc13f8772843f 0x1f3c069886c853f))) (q (q (w 0xb5658d82ec8577 0x2902173c3a1086d 0x2c441f42ed84fe 0x14140ba88a685e3) (w 0xca600082ea82eb 0x199a196c26119d1 0x7b458e43d39a02 0xf760738ec287b7)) (q (w 0x22220fdc1fb1141 0x79a1f2c8c90cda 0xf420983f90d92 0xc9c2e3850d040e) (w 0x1ddc34f871f0656 0xf6096861f0ef2 0x16220f3c1ed14cd 0x140a195c1ad0a9a)))))) (q (q (q (q (q (w 0xe842c543f783da 0x10261a58e4a87f3 0x104e03d802d0139 0x1f5446e8177103d) (w 0x1dfc1a3837f0616 0x10763bf80151092 0x39f2211ca870cf5 0x5ec40f441d883a)) (q (w 0x107620e87b111ba 0x3bea248c01f021d 0x9c1f344c580c2 0xd2412e8ce68a07) (w 0x427d450983d2 0x27145dd8a6489f7 0x2e428d848c8a17 0x6c41998631135a))) (q (q (w 0x349c0f145798516 0x288a2c4c211043a 0x11ac222459b8386 0x17de0d285f688d7) (w 0x10f64bc843d0c1d 0x214a11ec23d19cd 0xe346808a1f0bba 0x5fc69b862c8c17)) (q (w 0x108a31bcb470516 0x25a4164442387e2 0x145c05c848c8cd3 0x7dc2ac4517893a) (w 0xd3c670466d8662 0x194c60b468186a6 0x1b9406f8ccb1c32 0x1cc450b87270e6e)))) (q (q (q (w 0x5ec40a465388ea 0x135426c87068d0b 0x136601a838089ab 0x1392343c3a91595) (w 0x2047c031011e 0x20243f188b10812 0x5c40bb817d0f76 0x27aa204c90502f6)) (q (w 0x1dc13a44e59976 0x712347c7a5048e 0x71616b8247008e 0x30b425d8edf1041) (w 0x9c60d082708d2f 0x5be45a816f1019 0x282234cc6ff0d7d 0x105a34dc0210322))) (q (q (w 0x17ac20544178c26 0x1a9613f8ad68d47 0x101620281f90ba1 0x11f201fc03f00bd) (w 0xc408b447d81d6 0x4441f187868d4f 0x12c1ec43e3821a 0x17162e2844487b3)) (q (w 0x212052c9310149 0x37c41088e011bb6 0x7c141881117f6 0x2042042c2d31416) (w 0xa0c120821184c2 0x20b434188228d5b 0x1ae67008d588d5f 0x1ae4200c5050801))))) (q (q (q (q (w 0x1b2650586b985d6 0x116e22d82d301d6 0x1b22367c9f71201 0x384c11f46c985a6) (w 0x106c451423f99be 0x2ddc432441b9166 0xa3c0428711047e 0xb4c50582d70506)) (q (w 0x1e4435d40858d92 0x87c04287a708b6 0x435c4085810a 0x21411382d31416) (w 0x33f4267858c810b 0x31ec09d842e843f 0x167c47f413b8d76 0xb4e1328daa847f))) (q (q (w 0x10be29c853d00a1 0x217c314850f1631 0x33841bc822888b7 0x148416983ea86f3) (w 0xd7c1ad83790db6 0x14ec4678539094e 0xd841ad83791a1e 0x1982169c3c706be)) (q (w 0xa1c3304379855e 0x95e1af8256878f 0x10a42f581f317ed 0x157a0f9c69b06be) (w 0xdfc1f5c9b506b6 0xbfe4da855f05fe 0x8a2106c1d90419 0xb4c3288307195a)))) (q (q (q (w 0xb4e22582ff136a 0x1f6217fc2c51045 0x2ab41754307990e 0xb142af8001060e) (w 0x7ca162c2d305fe 0xb120f9c26b04ae 0x18e417542578896 0x3c2436f824a858b)) (q (w 0xb4e22884348497 0xec217fca1f1639 0x21416f44298c7a 0xbfc6f589c8810b) (w 0xad41488a930426 0x258c201819885bf 0xb7416f8bee85ff 0x69468442df8522))) (q (q (w 0x18e626d87848897 0xbfa042c08505b5 0x15b410b42ff86ee 0xdde0008318842f) (w 0x5a234dce110001 0x2e0235bc72d0d6e 0x5b43d646b986ae 0x51e0a387f51032)) (q (w 0x116a0b6c0ff02e9 0xc041ef4175885e 0x2966d580a487bf 0x126a22dc9c317d5) (w 0x694305449b8176 0x71619781c48c17 0x7ca197c2190b11 0xe2c05441f3834e))))))) (q (q (q (q (q (q (w 0x162625886968153 0x90a0eec38b03b9 0x19f41da438b83ee 0x7ce0f98020876b) (w 0x14aa08ec2d10239 0xc2c003413d827a 0x14ae1f4892e85a3 0xccc53685170c59)) (q (w 0x50c19b467d869a 0xcde52288148287 0x136234bc2bd0ce9 0x14433846c998de) (w 0x15be2b7856d1226 0x1b4e12e8a530701 0xa961a689c30549 0x85610a8da70015))) (q (q (w 0x31ea36bc1d7010d 0x95c35d46d984ae 0xc1e12783068db7 0x85236fc24f1045) (w 0x402370c5571a26 0x33c56046eb82b2 0x1f6448482f50ddb 0x1040af46ef9046)) (q (w 0x2a32020c14d0292 0xa44282824f0696 0xee41be84d08de3 0x10bc54e839f0c4a) (w 0xbd43c7437d8ad6 0x1bfe1ab818a8dfb 0x1976314865d09a1 0x197425f86250ccd)))) (q (q (q (w 0x161c64c85090626 0xa4407a856b1022 0x132457940f5852a 0x33a207ac6f101ea) (w 0x10bc1aa8677043a 0x12fe2b588110002 0x7bc18340f581ea 0x12fc14a89a30ad6)) (q (w 0x5b207ac0f51046 0x5ac3ff82eb155a 0xbaa0b5c8230fb2 0x93c1a9815f00ae) (w 0xa545b180c7085e 0x42b5881102d6 0x20c207ac0f50786 0x1b9416482f51d4a))) (q (q (w 0x345c33b416b8d7e 0x16341cb83c386aa 0x10bc07a86310992 0xd7c35d40f58ad6) (w 0x2f6425fc5ef0cee 0x26dc1bb82dc8a13 0x28243ca437784ae 0x14341cf89d90b46)) (q (w 0x240c0968e350a12 0x161c41188ed111e 0x18960968dd48a1b 0xba427185d50c4d) (w 0x19542268b4b158a 0x23ec43a88f70cae 0x106456244e38c4a 0x230447a89210b8e))))) (q (q (q (q (w 0x148c73a441989c6 0xf94271c6570a4a 0x2334421887111b2 0x276420c88b71192) (w 0x1dac3cb893d0f2a 0x138c2a043e58d42 0x209441088151062 0x1c3220cc81b101e)) (q (w 0x195c2268b3f1cca 0x2274435889907e2 0x223441c8891112e 0x24f420c83e51112) (w 0x28244b387970e36 0x163c2b883cb0b46 0xf94284839e87cb 0xe5c28682030962))) (q (q (w 0x11b4264858d0b0e 0x132c1bb853d0a72 0x179417c867687cb 0xe5c4ea83e50dc2) (w 0x18ac26486330b1a 0x10bc29c853d0c62 0xbe607a856b16c6 0x15ac21786791da5)) (q (w 0xdf21f2c2f901ea 0x17bc2f28db505ae 0xd9436d42d78bd6 0x18f416b86770833) (w 0x15ac5b18811085e 0xb5e1f2862905f2 0x1aea264c6ef10ed 0x204402d8db50026)))) (q (q (q (w 0x4e5be839f0c7a 0xc542f7835f0ced 0x2df41cf80131022 0x2dc2b58b63085e) (w 0x3d416b8c8f015e 0xf94314863d05f2 0x139c36b8a528027 0x17a433b8811038e)) (q (w 0x12fa271cb4d073e 0x71c689837d00b6 0x18f400984e31022 0x15ac5b1842f0a7a) (w 0x2dc00480050c52 0xb5c64780b3015e 0x4e17c80f507ca 0x85402dc1ed080d))) (q (q (w 0x122414a863081eb 0xb5e02086ea852b 0x86c10c815f0db5 0x98400080c7085e) (w 0xbe6023814c8437 0xdf634581eb048d 0x16b205bc0b705f1 0x20b2063c0c7015e)) (q (w 0x276431243e58812 0x323c33f846d0f2a 0x338c422883b1b9e 0x1e7400681390abe) (w 0x14f4309856f0273 0x122619e863d0a72 0x122435185eb1689 0x4c217833d0c7a)))))) (q (q (q (q (q (w 0x86c57a840a8913 0x4c5b1842f0bd6 0xc64114421b8b6a 0x3bc175422984ae) (w 0x8a423e82e08633 0x11f61cb88110016 0x14e4309856f0962 0xd0c244821b0a7a)) (q (w 0x184c2b784890436 0x204210dc53d0a72 0x27547528af50442 0x12260ad86ba8687) (w 0x31c72e815d0db5 0x2d8c12180010396 0x87411182170026 0xd0c23e84190cee))) (q (q (w 0x14e4309856f085e 0x12220aec4b10a7a 0x19dc1118257016e 0xd0c258847d0832) (w 0x14e421786130ade 0x42db40b78a7a 0x95c05b824302ba 0x106433b821d042e)) (q (w 0x15bc217834308fa 0x12c429e85390c26 0x3bc06382d6816f 0xd0c23e8419016e) (w 0x10bc25882570b6a 0x14e4309856f16c6 0x132c36840b78a7a 0x242449b8c44818f)))) (q (q (q (w 0x22d20aeca09120a 0x150c0cf41cb8a3e 0x276404c878f1bee 0x10663cb893d0f2a) (w 0xfc44a9854315fd 0x5f42e588b1110e 0x173c0e58419066e 0x1e544ec85490aba)) (q (w 0x28243cb893d02ba 0xe440508c8e82bb 0xcde19b88308143 0xe464148df71061) (w 0x11f64688df711b1 0x4c319853d02b9 0x86c05b833d0c7a 0x37dc484415d8a72))) (q (q (w 0x150c6bb44bf9202 0x1e3c6fb88f3025a 0x1e5c49e879513b2 0xe9429280a08997) (w 0x34846bb846d092a 0x245447d812d0c4a 0x12fc22684cb123e 0x2764309839108fa)) (q (w 0x24f44b3871b0f2a 0x106449440a18f2e 0x28448288d51236 0x1e5c49e811d0132) (w 0x2b0c4b240999412 0x241444c88d5033e 0x436581388143 0x18cc31e809905c6))))) (q (q (q (q (w 0x5c4402411d867a 0x2f0430085911052 0x1dac226838506c2 0x4e61718a090d42) (w 0x2b0c72681130935 0x1f643188c8f09a2 0x254c17a846d09a6 0x240c43b888f0c4a)) (q (w 0x4e441188ed1202 0xb8c05080c7085e 0x1e544ec84b10132 0x14e4319863d1412) (w 0xd8408240c78a7a 0x2424226811d070a 0x184c2b7842f018e 0xb8c05086a10ed6))) (q (q (w 0x27640ae84b10132 0x18f450480130f2a 0x86c05b833d0c66 0x512050c53d0a72) (w 0x28440e88cb1586 0x18f40ae809905c6 0x86c05b833d0c66 0x4c29c853d0962)) (q (w 0x2861b08a8c8133 0x14e458385e50429 0x84c10a40b78a7a 0x2dc20f85e30cee) (w 0x14f429c8099085e 0x15bc21783428133 0x2de29e85390c26 0x1f7c3e581b70cd1)))) (q (q (q (w 0x2214274878e818f 0x20a40db816a820b 0xb5406381050dda 0x31e01084c90042) (w 0x22fc039867f1921 0x373c1148ce3106e 0x37cc3d3855f108a 0x1c13841058002)) (q (w 0xd473583c31836 0x44c63a88108227 0x31a082c249020a 0x1e9c5fd86750c66) (w 0xa44408831706aa 0x13a437e40c784ee 0x8a471288370cfe 0xf0c319855f1b9e))) (q (q (w 0x408280c70c56 0x2c74774825a818f 0x87420341059022 0xd540f482910cee) (w 0x2dc06381050786 0x4c2b78099052a 0x14e429e86130962 0x188c34b4013885e)) (q (w 0x10bc1e18013085e 0x3d204cc0131bd6 0x11c419440b78aae 0x10bc4d240c7955a) (w 0x2bd207ac0131bd6 0x1222082cea50442 0x161426880e9165a 0x88c6a486211286)))))))) (q (q (q (q (q (q (w 0x19dc33a85ef042e 0x407a85690246 0x10bc0098deb0ab2 0x4c6f5842f18ea) (w 0x44c63a80b68227 0x10bc29c853d0002 0x3d420080131bd6 0x39646e289b6816f)) (q (w 0x44e0778001085e 0x21c05e8109014d 0x294c4bf83d9032e 0xb7466682e10432) (w 0x188c31081490cee 0x2fa45de8bd70bca 0x407781130ab2 0x26407a80b70802))) (q (q (w 0x10bc29c853d1bd6 0x3a429640138026 0x18342e184068133 0x2de4a186f8814f) (w 0x295205ece4f1045 0x4c3228013085e 0x191463340f58d76 0x10602081588213)) (q (w 0x4c217810901e9 0xee15c803a8027 0x7207ac5f3048d 0x1742089c2eb18de) (w 0x2db208ec5c9042e 0x4e618083df12be 0x51643e80df1051 0x20a4c5951d81)))) (q (q (q (w 0x34a40a2415d880e 0x115425c84b71996 0x7e43474145896e 0x67e12f8ce282d7) (w 0x86e1a683570201 0x86e10d8e4b0801 0x207c23a807f0a81 0x24c44a18821013a)) (q (w 0x20bc29085310a6a 0x100c37f8c73021e 0x37644138005017e 0xd24671422186ae) (w 0x8a61318381068e 0xcdc3c7425b8d76 0x43431984d301d6 0x20c401082bf022e))) (q (q (w 0x17dc0d28d2f04e3 0x4340658ac0852b 0xab415fc815066e 0x1d1414a82770506) (w 0x30c3c88021026e 0xafa14ac1350bee 0x388450f82770506 0x4d401085f7052a)) (q (w 0x9447542838186 0x31dc6808745021a 0xa0c18d822712d6 0x8a44138267011e) (w 0x23e06181350f22 0x388411a802d04e1 0x17dc06182b30572 0x69468182291bb2))))) (q (q (q (q (w 0x391407e42359bb2 0x355c3b384130442 0x2d0405281d70062 0x8a401088270a66) (w 0x75c20942218186 0x2c9c639864d0e8a 0x23c11a8ce70442 0x4d43c888270186)) (q (w 0x1ec0168bf2811f 0x338c71387450443 0x4d43c8808f033e 0x35da047c21b04b6) (w 0x153c5724135962a 0x41c198421b8752 0x41e1a8828b0092 0x8a608a82b7021d))) (q (q (w 0xbea01fc03f0139 0x28211ac06100e6 0x31943eb40a184ae 0x8446d88a511f6) (w 0x9c6358816884b7 0x632141c3091cc1 0x310a14aca5306f2 0xafe23a8c2b0e4a)) (q (w 0x1362028c53900a1 0xb5619983350516 0x271465482b51721 0x2c44db42e19d4a) (w 0x14cc0fe42fb8526 0x3a4076883e83fb 0x8467f8e22862f 0xd0e1808cee8653)))) (q (q (q (w 0xca2170c10505c1 0xca645288af07e2 0xb3c17482070199 0x32c475386a51d5a) (w 0x1afc372827f025a 0x81e1a38b16819b 0xd1e31e867d1022 0x17421a4c63d0a15)) (q (w 0x171a038c5c900e2 0x47a1bcc4750ca6 0x4e400d411f805a 0x6fc5118245006a) (w 0x49c40c88a70f4e 0x6e03e82571156 0x20fa1c2c2570801 0x6e36c82570036))) (q (q (w 0x23bc4888de511bd 0x20c21c8c5670ac2 0x41c243a582ee 0x37b418082d88787) (w 0x129c61642d9806a 0x6a4470891311e2 0x2a3c01583a105b2 0x1cac1c280eb005a)) (q (w 0x288c1228acf12ce 0x95c01083c3037e 0xb6636c807d0a76 0x45427b84f509f5) (w 0xc2fc86d9005a 0xe1416c830901d6 0xb6639584b8822b 0x3c2a1e1c0051b1d)))))) (q (q (q (q (q (w 0x128c04843d98602 0x25c4ad80c5021e 0x1c5f980570432 0xb435d823f07b2) (w 0x3ac12b86d900fa 0x25e00185748123 0xb7a048c0910709 0x2a7c74080b9016a)) (q (w 0x19fc0dc44038522 0x3ac1e141b98042 0x3094337862c8787 0x8ec1fc84348833) (w 0x1c4c664423b80c2 0x107e6ee838087f3 0x4d648181351195 0x12ea217ceb709b1))) (q (q (w 0x312a22ac3a909b6 0x7c381447d991a 0xc3c7504495804a 0x129e0fb87708937) (w 0x116e5ae845b0c19 0x33ba25bc2191c35 0x1ab41308e111a02 0x70412082571156)) (q (w 0x384425b8330897f 0x255a25bc1c10482 0x11442c584330b1e 0x1b0c1f487ad0046) (w 0x37b410c81b304be 0x1c0c03088ab0042 0x3d445082410492 0x12fc45881c1051e)))) (q (q (q (w 0x51a011c25703ee 0x2db462e807706ae 0x8c6498dad038a 0x95c0e08703051e) (w 0x7fc51a883e8047 0x26dc62584b70162 0x8e12b81f70046 0x3da023c04705e1)) (q (w 0x181418089e9099e 0x17340d9827519de 0x70412089b704ae 0x27ac02580771c22) (w 0x7162c7823a8097 0x12e12b804b107d 0x7fe40c825f01a1 0x229420d812d0d6d))) (q (q (w 0x22c0aa81008477 0x138411d853b010e 0xae435e88b50c5a 0x1f3c0ff8cef0606) (w 0x39c05588191146 0x12c00480b501e2 0x27ac1208061008e 0x95c01188870382)) (q (w 0x11e4db80cb1c22 0x7e441f80e70801 0x11e12b89b7008e 0x387c45a84e112a1) (w 0x16343e788a30b1e 0x3ac6668d0d0b16 0x11c0018027003e 0x844db8e1105c6))))) (q (q (q (w 0x11e01181c104ae 0x95c40c825702d9 0x1c640e286008097 0x1144350867b0ed6) (w 0x11d401e40ab8492 0x228429d8819114a 0x97c2a687ad0156 0xc244588db513d6)) (q (w 0x253c108803519de 0x7044558021050a 0x11c13b88870b62 0x95c430802309fa) (w 0x2ae6b9816a807b 0xa740cd81a5055e 0x11c0e0803d078a 0x12c3e783c31146))) (q (q (w 0xf612b88610046 0xc7c12082ad07b5 0x704455803d0097 0xf612b8861008e) (w 0x95c1208d3b1b61 0x8744eb416b8382 0xa1c0b5803519de 0x11c12b88ab0aae)) (q (w 0x36b40558c8c82d7 0xacc15782ad1752 0x7044558811050a 0x95c011816b008e) (w 0x157 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,657604719695413264),(9,1990871),(10,106115422855313),(11,10847144907794660253719),(13,932345737978658880),(14,1278096),(16,1572993),(17,8671010148974031396928),(20,1044962122311057582),(26,125356406612139),(27,117659959230487),(29,14765465781),(30,73148683096848882507186222),(31,515044718053547159299254493320),(32,66498963705999737037684882),(35,8671010146774672597056),(36,1094506666551378101),(37,581901642342751028798895284390),(40,133605495595214),(41,8670956099179688108171),(45,8671005642625155195053),(51,136903963377845),(52,94904624852840169098043423),(54,8966144560399012757676),(55,1099010266178789557),(56,4766925866811376307484243003826190),(58,122407096840672632358789126),(66,1121499123901980838),(71,102816082436126),(72,13893034119),(73,534853270097682722958366417041),(75,8634008573885799587975),(76,7932928700348475007112),(80,1116998822540845208),(81,10201342017),(82,132505983983792),(83,596758131813980357348623253679),(84,2028471242300489109506482273075206),(85,71032915122376468446961728),(86,990895282651816076),(91,68916704736806203980669064),(94,113256140496911),(99,12953428125),(100,106115422879901),(102,11693362450278240427771246065422248019435872051210),(104,864770297587556377),(113,1666466567536140338),(114,118477903405421912725274630),(121,64986847178252377344000064),(122,7637758287067730985106),(123,117657945956491),(124,117659959230615),(125,864793943195304033),(128,12886179992),(130,136905506914477),(131,73753441195095974198337717),(132,133605428207773),(137,12953493648),(138,963884132261617799),(142,129207784521908),(143,7969745625102869995655),(144,856757874586225719177231654943),(145,12886450349),(147,105565397712943),(149,12765628834200420605963),(153,108203104088588605979025455),(154,70729761082527710091894810),(156,824258249356419210),(157,990897483688345739),(158,596756015787733446905841197195),(161,986391134678147211),(162,103371644007166285533864018),(163,12886179984),(164,1121529913650503861),(165,3383607),(174,1035927981665894553),(179,15235293373),(181,8966176092741149515840),(183,1116998271174115359),(186,134156727894237),(188,64986515114354248252702858),(191,8966144543904526360730),(192,132502694854686),(193,995415378242396298),(194,7121217915710098645023),(196,136903694672053),(197,8965964399368870273158),(198,1026919682832433294),(200,133057081778349),(203,91819019944070),(204,94018043199622),(206,124804368777350),(207,810745251450986526),(208,95117554827398),(209,99515601338502),(213,194621209362531),(216,133605830926517),(217,129206173704365),(220,1053913238821748833),(222,10847144907794660253702),(227,100067236438150),(228,810745249907089439),(229,16644571256),(230,126456052375686),(233,1040428282691068039),(234,1085495065290580110),(235,1085492868750647441),(238,2332724718724998253256490438705158),(240,9187505471138766872729),(241,8929070911222122463402),(242,13355924648406880313355),(243,1058442131310518414),(247,1026923531458551947),(248,85772108308511),(249,136355616497793),(253,9150512907648506642489),(254,133604958503069),(256,1053944578930204810),(258,12483526714),(259,1094480824873951402),(260,102265051160634),(262,1414228700761120794),(263,12886179937),(264,8892357563211104788655),(266,1058465773025394860),(267,15906275499),(269,886401642377635721902182555727),(271,8523413688830437548166),(272,53199193202678539496857735),(276,972877035583225992),(277,98967590502428),(279,1121529912375025817),(282,792726998207422479),(286,6936818041613878354063),(287,1876160),(293,9150639005139001679915),(294,1121528812594897041),(295,10470228065),(296,131953476337776),(298,8855491099955487432747),(299,1581239),(300,1099008064873668765),(301,931005870987166365753912754266),(312,1400636528287465486),(313,1080994214576504976),(316,106115422920857),(317,12953452640),(318,8892262983769162653838),(321,1121523313090437255),(330,68915745411548674513879182),(331,106115489980568),(332,1089973376620331187),(333,1089971177462849682),(334,1089973376486105234),(335,2353044271366085089298874074783786),(336,869290945820172316),(337,1085497266461343889),(338,106115422912684),(349,7084369463005371957271),(350,15235260603),(351,284754017687192385712879280150),(353,10470162529),(354,132504104640664),(360,8412584594056007590023),(361,12322933991431280402446),(362,8966144546653372637338),(363,544759510827132821544832762002),(364,1932092624492707862),(367,1094477526070411414),(368,136905506914520),(371,1504311682250915854),(373,1245328),(374,34758831188952601950732314),(379,8929075414271926919334),(380,981886983751221391),(381,8966158051953823932563),(383,8965964399369407094918),(386,12323366372182095224911),(387,10470227999),(395,7932964726946336424000),(396,118209782145168),(398,824242854582894622),(399,1040432681274704047),(401,93693927983656080322551830),(404,579425459663930101846375923726),(405,127558851780647),(406,1085470876840091821),(407,9187320823554715820205),(411,1116998272918429726),(413,9003105606937009922230),(414,9003105606937009897652),(417,7084382990852389281856),(419,616567590220340139669362933930),(420,75264598415572714405855416),(435,1026926830597415051),(439,842259452384034912),(441,104580791106594977211703327),(442,113643491624268673533354039),(443,9150625492691255181462),(444,299616249518986732075724759071),(446,8633913992245639692430),(450,1499288),(453,1058448728581857422),(454,15839207605),(456,1666464917665529957),(457,121510666248348),(459,125356406571175),(461,864793943329693830),(462,16712081601),(466,136347495702553),(471,828762948562706598),(472,1099010266178748593),(473,134156190752941),(474,544997684231733304),(475,7674777890850203615367),(477,864787895008985224),(478,4722884455657577693222),(479,1040455773166624934),(481,8929061901823173140615),(482,1103514962096447634),(483,1094475326912929942),(484,106115489964203),(486,129207314555053),(487,119310837670039),(488,111829881547431942942285874),(489,9187577545776241746090),(491,136351522848897),(492,6752323568832181616776),(494,8412557571358731739283),(495,100617461899411),(497,68916926097749931902288020),(498,16107659376),(501,106115557089376),(505,1819518574713471015),(507,1058470169931014317),(508,101252260268172000826359825),(511,12953518110),(512,1573016),(513,8966135553199758074039),(514,1058470171138973835),(515,1035927981665935530),(516,131953945608223),(517,1117025214578606256),(521,7674638264415126954119),(522,995412625906122888),(523,1117025211356913779),(524,73450397948329140065583250),(526,1753174),(527,1026926830463353007),(529,4722852930459380867114),(530,53199082445646305766228104),(531,71333523232276441975726225),(532,9187573055373908082865),(533,132504104444056),(535,1121521664494370987),(540,71031291808897980798419078),(541,842269349062525062),(542,9150670541882943471783),(548,1053939631262097546),(549,1089973926376087722),(553,4422075359652815110169665919967246),(554,103367622153040725921095702),(555,8744810635517526138919),(556,188030850195478),(557,132506990379184),(558,1121528814205788361),(559,13208332681419566997542),(563,96768768532615),(564,105565599760442),(565,72543408422209337580191886),(567,963872582959571002),(568,106114617548957),(569,2332724719933924086383570313297926),(571,1121515066753458342),(574,71031291772857638706036870),(575,9003105611885282033844),(576,599232802376341099175820443793),(577,136355549880529),(579,105565599309882),(580,990897483755503756),(581,136353804386393),(583,8633913992795529773222),(584,7969682571958972121223),(586,1058448728514551943),(587,12886425658),(589,9187523509178923917465),(594,133605831155925),(595,1103511113872875695),(599,73752592536779443454320793),(603,69823841746828046554751146),(608,869296444452053046),(610,653098920910135311),(611,1117010367815032890),(618,123314123386405015691821122),(620,1026926830530494635),(626,8523413676186657964167),(627,132505111339181),(629,119857236893723),(630,12953428113),(631,1121528813870252205),(633,596756015861439356207826583692),(636,136354006221005),(638,1982578),(640,1058442681200550027),(641,70125667467947568205463687),(642,12886147169),(650,1121529913650462902),(651,121510397894811),(659,131954281152609),(661,12323339334091253866566),(662,6789108968389319221384),(663,1058470171944280203),(667,576477796478664718),(672,70730204155683842242002974),(674,12214345782),(675,7674750842310646415500),(676,13825998926),(680,194620672491619),(681,4624936612328326437093035213947016),(682,16242262243),(684,15705358563),(685,16242229475),(686,126456722931809),(687,12081004640),(690,864771402066083937),(697,614092012816036212538435092632),(700,1094498968627798197),(702,116010826260627),(705,864790096045154335),(708,103371201177185291808202822),(715,109412029908202684592807978),(716,96768768565387),(717,1040445325121503367),(718,1085497268072161425),(719,15369502817),(724,8412584591307429757067),(725,1121530463741853880),(727,136355549880520),(729,1085496718114914480),(732,69822365957758154433585297),(734,34758831188952601950634006),(738,71637525718743957326094478),(739,12765561280206010277919),(741,128655746220063),(743,119859653124186),(747,111829881506892948957519927),(748,98967589478429),(749,15705047146),(751,136902151151773),(752,842269349196734603),(755,1058458625931321514),(758,1085494517279621265),(760,842272648067211411),(763,1121528264315601077),(765,1278104),(766,14631305306),(769,1040455772025577647),(773,1085470326950109358),(780,132505983885488),(782,9150449854505146335384),(786,104576031409769848825667615),(791,4722884447410435317786),(794,576522881690370096),(795,4949509651067026421044859769364655),(796,113643491678320666228826199),(797,1675405039931916340),(799,684613670324084766),(807,1117027414004367540),(813,1121502421631344736),(816,824258249557745814),(817,963883582505574547),(822,8486524694388450672815),(829,3473536),(830,9003105600340409934002),(832,8412566580757278351517),(834,100062068129809),(835,4722830402015615115286),(836,14351864145614343323654),(837,8633913992245169733770),(838,14499438098204019736582),(840,14315123789751604543522),(841,14942159955973048975366),(842,15089733908562725388294),(843,134155654103227),(844,576490992228941846),(845,1040432681274720409),(846,3514655),(847,3547451),(848,3383424),(850,4722884429266077171738),(851,7969898764532966391953),(852,576519582752784426),(853,1022423230030520473),(855,16107184158),(857,120402966142999),(858,1116998272918749241),(860,120409074057373),(861,1573020),(862,103916131229862),(863,3539072),(864,3187043),(867,3285287),(868,8412584595705207955609),(871,1053968764360220768),(873,106114617548942),(874,3547439),(876,1499280),(877,1499292),(878,163354646046384696539016463816118745096239),(879,10470227998),(882,3547447),(883,1121496924475826326),(889,1094498968963309715),(890,12766142244557404200991),(893,132506923376816),(894,4722911482202137485337),(897,1058448728514674830),(900,1080977166776803358),(907,4722848401019082522671),(908,3481935),(909,3514703),(910,58034896359533268515733601),(911,3514715),(912,72846414752945283790135462),(913,119856968769626),(915,3449175),(917,3514711),(922,576493741612089370),(926,13023977843319485694008),(928,11437373169657520209951),(930,80273610948638),(933,3449191),(941,69823878608786598065922194),(947,7969817698090674757768),(957,950361788171845811),(962,13872496542763753201752),(963,1026942225639637192),(966,702641815480746012),(967,576527280542253112),(968,846779546028187787),(969,963870386218524806),(970,3408000),(971,3440768),(978,96768768655499),(979,1425454),(995,684627416971264024),(1032,125356406628524),(1049,12987052816778924785689),(1055,864771402066083904),(1081,130304678666394),(1137,1040445325188653191),(1138,936862535503691847),(1141,8670811983992216232071),(1175,12322934001327489499206),(1176,125359158403281),(1178,2941231),(1182,3449209),(1183,837722313356206107),(1185,1026940026482163865),(1186,3088695),(1187,576511335945879578),(1188,508960090381549647),(1189,1080943081916342302),(1192,576527279736946744),(1196,1053962173196869770),(1197,1026937277300465809),(1198,11142297321521979711530),(1199,828762948495417479),(1201,1094478076094898346),(1203,3506304),(1209,1179713),(1210,1094477525801844870),(1217,16375980203),(1219,1044962122311065775),(1220,559606930624056423382736355374),(1226,103914385440798),(1228,3449143),(1230,3416379),(1232,103914385702970),(1233,80273610948704),(1234,14765531309),(1235,1040432131049119914),(1238,133605831123122),(1240,792729753295634571),(1242,12953444525),(1243,1040432131183337622),(1244,125359158419656),(1245,9187451432340009681032),(1247,14315123807345938333762),(1248,16174817453),(1249,1876156),(1250,136905506881720),(1253,16309330098),(1255,1058448728581857446),(1262,136905507012824),(1269,1040432130981970062),(1272,13208413754460270542886),(1276,8412697185146740506780),(1277,8080597228530393317516),(1278,981870487116439579),(1281,932347939015483531),(1282,8892371093803075444872),(1284,16644964481),(1289,129206173802669),(1291,3449203),(1295,102816753819802),(1297,932341341542989959),(1301,3416435),(1306,129207784136843),(1309,6752197464743610499168),(1313,134156593750236),(1315,1117027414004408500),(1317,14765433011),(1319,3481963),(1320,15839494325),(1321,103915594293390),(1323,11585073225236054728730),(1325,3416427),(1330,9187577548526832779416),(1334,134155184119995),(1337,1085494518957596873),(1338,1080969475833340048),(1340,103915929706592),(1342,71333707672649395509747776),(1344,136903694680169),(1349,12953493680),(1350,9150454358654328406168),(1351,1094477526070509718),(1352,136905573728361),(1353,1094477526070542490),(1359,1094498968359362743),(1361,4722848418613416312911),(1364,1099011915513651410),(1366,106114483200145),(1368,1121528813870252208),(1369,132502963167313),(1376,576491542320398358),(1377,12953518237),(1381,576509136654090262),(1383,842269349196734606),(1384,4722762847470307696671),(1387,576493191252230170),(1396,1121529913046130869),(1398,1040455772629491847),(1401,136905506963666),(1406,1121529911972389045),(1407,12765561280205473407007),(1410,133606502260949),(1412,100949475365906288218857546),(1417,131957033582792),(1420,9003105606939157643476),(1422,125356406571179),(1425,576487143736950822),(1429,12618009843415447429145),(1430,792729753094414482),(1432,132504104689837),(1436,1117025764334338260),(1440,125359158263965),(1444,9187573047676253159636),(1448,132504104698001),(1449,132504104444049),(1450,106115221397534),(1452,1121523315976560841),(1454,132506990485680),(1460,8296332496021207130562548075782162),(1462,828762946549137542),(1464,1085496717980950733),(1466,1630361895557636173),(1468,869298094726283417),(1469,106115422847129),(1476,8929066404873044705419),(1477,132506923507913),(1478,133605830910133),(1480,1121529913180324012),(1481,1058449279075721355),(1483,1085473625149415454),(1484,12618036865563303231567),(1485,70729097265498520244568235),(1492,8929061901822569136274),(1494,136905572950073),(1496,1085496717980852429),(1497,576524531696025650),(1498,1121521666105204940),(1501,1121521666105114777),(1507,136903963140277),(1509,8929070911221921120426),(1510,576524531696156754),(1513,1121529912375042229),(1514,842273747780214938),(1515,129207381631133),(1516,13758734493),(1517,8670987648019868237962),(1518,38689869442725882091987023),(1520,132506990280785),(1523,8892393620597372199057),(1524,16376365229),(1526,1121530462130856089),(1528,1121529911972421813),(1537,8670987639222433071242),(1542,1085497266528428177),(1545,134702725243034),(1546,846849518089030855946956030024),(1547,111829918476942290041921591),(1549,106115422896298),(1550,93696068076206599713513494),(1551,1026942225639629000),(1552,106115422691473),(1553,1121502422503882782),(1554,851282596369686674),(1557,12618090910408166268950),(1558,12618090910408166268998),(1561,136903694680245),(1564,133606502006965),(1565,576493741612023834),(1584,981904030141407378),(1585,8486322025257252274310),(1588,1085463728604979342),(1589,12214255641),(1591,106115020071065),(1595,103366643761299),(1596,1085497266528559277),(1597,1573008),(1598,96218677100583),(1601,1103514961828012178),(1606,98416425255046),(1609,1040432681274695830),(1610,788210208669253766),(1612,8523413684433464967302),(1614,1053944573828915243),(1615,1040450824424702118),(1616,8523422700980582056135),(1621,129206173646957),(1624,11437499272096421175334),(1627,13060772240176380764199),(1629,127008760782983),(1632,1035927976296177703),(1635,12322888959833724805134),(1637,12617969311018801094687),(1638,968374537145409671),(1640,1085496717980590253),(1641,7674710322558048206879),(1642,12322934001327489499150),(1648,1026919682899566764),(1649,12081004574),(1650,15839232093),(1651,846779546095444138),(1652,846779546095444141),(1654,1117025764334076084),(1655,105565197271104),(1656,7084391996402578055232),(1657,824256600088977543),(1658,8043645166094993940544),(1659,102816283992218),(1662,8523413693231168536710),(1664,102816753819818),(1665,1099010266178748588),(1669,995415378779332754),(1672,129207784399021),(1673,129207784300717),(1674,842269349196808334),(1679,15369650290),(1682,1085495067438088337),(1683,136905507045564),(1685,12953542832),(1686,106115422945461),(1688,73753330280427306270163115),(1689,1080970025991839919),(1690,1058470170803527855),(1694,788210208870621214),(1699,134703127953589),(1701,932325396946477086),(1704,9187397382547679944840),(1705,1085466478122246174),(1707,7969898747490334834833),(1716,136905372303390),(1717,105563317608478),(1721,134156593750204),(1727,129208119345182),(1728,846779546430816403),(1732,7969822201690302128264),(1734,9150634525729301405844),(1737,13208386729564038815782),(1740,8744810635517526139046),(1741,130305752514731),(1751,136905507012792),(1754,1117024664487215270),(1755,1040432130981437511),(1760,8707921672960638042284),(1761,11437373169657520111647),(1768,103371201321300480420937750),(1772,1058449279075877039),(1777,132505916514461),(1781,15235186860),(1782,1026923531660058796),(1788,1932092074401251350),(1789,1085463728873414798),(1799,1058470169125691562),(1800,1040432681274720431),(1802,8080516174183870578843),(1804,11437499272096421175318),(1807,1121521114201645228),(1809,576504187979350030),(1810,98967590469656),(1811,846779546028318867),(1828,6288161053426657854351766192578582),(1829,106115489980561),(1833,7564011833272860573837),(1835,1116998273120706712),(1841,6863017558368784269427),(1843,6936682921528617214091),(1848,932341891634380939),(1849,8523413693231168536719),(1851,70729798237268071574225031),(1853,1121530463808970936),(1857,1396207697397170198),(1858,132504104698031),(1860,96768768688167),(1862,1121529912375124149),(1864,117570471175457090184601610),(1875,4722884429816101527578),(1876,13872496542763753201720),(1888,1121529913650503862),(1889,8412557571358731739286),(1896,4722848400468722704410),(1910,75263602106724806187786394),(1923,7674750854955567030412),(1931,1121529913650028701),(1933,7969822201690302128278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14004853d010d 0x2ac0d2825f053a 0x8c0b5804713d6 0xa140798ba8810f) (w 0x22ac04381f9006a 0x11c01181c104ae 0x5ac01e804b02d6 0x21840e088ab008e)) (q (w 0x10fc306402384ae 0xf60e08db50c06 0x19ec38c8be10869 0x846da803d1142) (w 0x18430183a10382 0x95c43080230aaa 0x10dc29c8cf4807b 0x22bc0e088a119fa))) (q (q (w 0x218430183a10046 0x5cc40c404784ae 0x11c025c07f0f5a 0xc243e7867b0e32) (w 0x32ec0308021007a 0x218418f80230aaa 0x70411c8d9904ae 0xf612b88610046)) (q (w 0x11e30183cf0311 0x228c56584d308ed 0xe840108047077e 0x70401185550c06) (w 0x11e065825710c2 0x21e40c81730f9d 0x11c6da826718f5 0x1a2c01a80091752)))) (q (q (q (w 0x704455803d048a 0x95c43080230aaa 0xf40f48dec807b 0xf612b88611156) (w 0x7d467885f10345 0x39c72b404784ae 0x2ae12b82010342 0x99c18080870f59)) (q (w 0x36d405587a5006a 0x384401380471156 0x1554301803d136e 0x95c43081c10046) (w 0x33f403f80d0808f 0x9143d281791032 0xc2418187cf006a 0x26dc01381c11156))) (q (q (w 0x155401e8e110c06 0x11c12b88610046 0x20418c8cfc807b 0x36d413384e513d6) (w 0xf412080230aaa 0x11e12b88610382 0x11c0d180e7010d 0x99c13087ad19de)) (q (w 0x13940e082411b6a 0x218401e80230aaa 0x12c3e7404784ae 0x95c07880e719fa) (w 0xfe4169404b8382 0x20403b88a10f5a 0x19444c4804b107e 0x15c401082c1008e))))) (q (q (q (q (w 0x180c1d089870b1e 0x184011855509ca 0xf4120824913d6 0x11e12b88610382) (w 0x36d43d68309010d 0xab4677821104be 0x9040238c93136e 0x7044558555007a)) (q (w 0xf612b802310c2 0x11e10b82131a4d 0xd0a025cdb70975 0x14416b408784ae) (w 0x3c417f85390a7a 0x21c4db86bd199a 0xa1c70881c1056e 0x218412f8cef007a))) (q (q (w 0x12a028c6d904ae 0x13844b389510e56 0x1f3c45a80511146 0x32c17180870606) (w 0x33bc14389b71c22 0x95c430802104be 0x2aa025c6d9007a 0x387a028c2570c3a)) (q (w 0xc7c0288303008e 0x26dc073802305f6 0x20fc149817919fa 0x1fc12087a5007a) (w 0x12c0e981c1048a 0x8e12b88610db2 0x1f6201ec1c10109 0xe743f140478146)))) (q (q (q (w 0x12e33f86830fce 0x19d4028c2b90391 0x14c41b08ac30702 0xdfc0288380810f) (w 0x1f6404387c280a3 0x1f6412780470f9e 0x2ab42ef8e24810f 0x3461b082968157)) (q (w 0x1f1c2ff802f0989 0x174c5a081510462 0x29b45c981d9026e 0x34041248a1f071a) (w 0x1443e48d030fc6 0xdfc1c080ab0142 0xbac14b801516a2 0x1f6402587dd03e2))) (q (q (w 0x81c3228d30805f 0x34ac132825d054a 0x34cc152404b869a 0x1461a6838104ca) (w 0x12c02881e90895 0x1a0c43b404b84ae 0x270c26c40519102 0x95c1e4844a81e3)) (q (w 0xcbc54640f3869a 0xd3412b837f0702 0x5ec4844137834a 0x1d020a8c8310f7e) (w 0x136c3d48659128a 0x18c138416b82f6 0x21dc3da874101be 0x1cf42a5406382d6)))))) (q (q (q (q (q (w 0x18c411894b09b6 0x19cc13b863302a2 0x46429083311412 0x13641718311043a) (w 0x2cc416a8015134a 0x270c20e837f0702 0x1e9c07981a5069a 0x18e09b804b04ae)) (q (w 0x340c28a85c3068d 0x270c12b863d1a4e 0x3ce1ce8063069a 0x95c0a8c4d91795) (w 0x5ae1a689c301e6 0xab4532416d8c92 0xcc20b5c16d02d6 0xd344e1816b085e))) (q (q (w 0x23dc34188ec82d7 0x5ac5e3815082db 0xd344e1825701e6 0x23dc1da88fa82a3) (w 0x13f4317851311e6 0x29b433e81190a42 0xae41568a1f1412 0xdfc54682e30c16)) (q (w 0x12c1a68257083a 0x1e9a0b5c1510916 0x5ce1c082491646 0x28240b981ad1b69) (w 0x170c30581d902d6 0x1341c0804b0892 0x2a341c68d01143e 0xd341bf815104ae)))) (q (q (q (w 0x12e1a6806316f2 0xe7412a86831939 0x6e2031c7a70496 0x820a8c9030d06) (w 0x82031c22700c6 0x3404152416b873a 0x84598834d06fe 0xe042148bca82e7)) (q (w 0x5cc504834d0bee 0x764010825700c6 0x257449a813280c7 0xdfa0b9ca910267) (w 0xe741eb8021055a 0x11220bcc02104d6 0x17dc5e58c830012 0x10a401082570762))) (q (q (w 0x6242fb82988313 0x8412b8a090852 0x820bcc179044e 0xf5a0bcc1790702) (w 0xabc010835f073a 0x37ac579418982f2 0xd7c61282990176 0x8412b8a09069a)) (q (w 0x2ee0bc8189055e 0x13f20bcc63109f9 0xd6c1eb41898c8a 0xf5a0cdc02106be) (w 0xe7400081f3058a 0x33b20dcc2270042 0x2e6c60d41c58c26 0x2264341888e8393))))) (q (q (q (q (w 0x7ce21484fc83e3 0x11b42a6861702f1 0x944341855e83ff 0x8460108269040f) (w 0x841c0835f040d 0xb8c31981728473 0xe242fa86dd053e 0x158c52d85bf0b76)) (q (w 0x25742a781330d9a 0x1a0c48d41338ca2 0x197c1bf41739202 0xa40dc83b10042) (w 0x95c0f8813302e6 0x155427e824900c6 0x2ec0e481b90852 0x841c08021044e))) (q (q (w 0x8412b805102a2 0x6e410340298372 0x84014835b06be 0xb62014c1b91412) (w 0xc34103406388da 0xf842f187868177 0x192433286730cea 0x4ce010830d06b6)) (q (w 0x5460b581a50471 0xe0c05dc0bb0041 0x546010816b02a2 0x2ec5da8c33040d) (w 0xa42b685e50bc6 0x844175417382d6 0x6e60b586730c92 0x6e41af835b0429)))) (q (q (q (w 0x4014802102e6 0xc1a0b9c53d044e 0x840b586af06c2 0x89c00081730702) (w 0xe020b9c5390042 0x84014835f079a 0x1c7c2e386ae8373 0x5b423a8c170eee)) (q (w 0x19dc27e85210372 0xecc2f286330c7a 0x1074014805106be 0x5cc02581f104ae) (w 0xbf2028c16b0042 0x84400e416d8dd2 0xdfc1c1836106b6 0x840b580510176))) (q (q (w 0xf5c6a38d7280a3 0x66c4e185b304d6 0x14450480290042 0x1e9c7428a088053) (w 0x81a028c0210052 0xa43d3825d0bee 0xe040108051073a 0xe7405d416b8042)) (q (w 0x30ca05dc02100a2 0x5ac4e180510266 0x1441ce82070176 0xa43d389b50042) (w 0x5441eb40518042 0x84028835b06be 0x2ec13282068177 0xd6c1af80290f4e))))))) (q (q (q (q (q (q (w 0x13f2010c02100a2 0x8435f4029867a 0x2ee0b7883080a3 0x2942099c01309f9) (w 0x2b3c76141518a42 0xd24000831282d7 0x19cc10e85ef19d2 0x15a46f582bd0d2e)) (q (w 0xaea009c01301e6 0x1f3a079c0d3008e 0x308c5aa4047808e 0xbac06380ab02ee) (w 0x160c0cf40ab849e 0xc8c0b4416f84be 0x90c1208061035a 0x1fc29f417383b2))) (q (q (w 0x97c0c6419b8002 0x72608f81cc8373 0x37aa0f8c0210c69 0xae40374207869e) (w 0x9fc116869880df 0x34b2108c0210d4a 0x18fc4184215861a 0x8e614384fc845b)) (q (w 0x13f211dc28b09f9 0x190427e424b851a 0x95631484fc84a3 0x13f2134c62d09f9) (w 0x184c32742718aae 0xa164ba84fc84eb 0xa6a143c6130aa9 0x18f427e428b8c26)))) (q (q (q (w 0xa3e32184fc851b 0x13f214cc0210cb1 0x184c249429b890a 0xa7e01085fe853b) (w 0x13f2156c0210a95 0xa4c27e42918522 0xaee01086008527 0x291a162c6130ab5)) (q (w 0x2a7c27e42d38c26 0xb5e0108ac085ab 0x13f2178ca8f09f9 0x8456842fb95fa) (w 0xbfe3098b3885fb 0x1e3a186c0210d41 0x843cb43118042 0xc6601087948627))) (q (q (w 0x19ea191c02112cd 0x84551432f8042 0xd0e0108ad6867b 0x13f21a3c9ad09f9) (w 0x2c6427e434d960a 0xefe5e984fc8767 0x13f21e4c02117b9 0x184c5c443cf894a)) (q (w 0xef601083bc87af 0x13f21edc0211799 0x36bc27e43f992c6 0x10a65f884fc8837) (w 0x13f2219c0210e69 0x847114435971a 0x11260108716887f 0x13f2225c9c509f9))))) (q (q (q (q (w 0x3b0427e445195d2 0x12160108c3a88ef 0x13f2249c6131795 0x6c427e433b8676) (w 0x12960108ea68363 0x13f2024c04909f9 0x184c17b44bb9552 0x646309819085ef)) (q (w 0x13f225fc6f309f9 0x62c27e447f88fe 0x5fe0bf84fc8317 0x251a262cf1709f9) (w 0x842a044c98042 0x133e54984fc8997 0x78a036c06d09f9 0x2d2427e41e38c26))) (q (q (w 0x138657984fc89a3 0x13f2271c9dd09f9 0x184c24044e59d1a 0x13a62bc84fc8903) (w 0x1a1a27dc0210d49 0x8435445098042 0x143631b84fc8a17 0x14da211c0210845)) (q (w 0x8456545138042 0x5d60ba84fc8a2b 0x2eca16fc2df09f9 0x272c27e451f8042) (w 0x41608284fc8a47 0x13f2083c10709f9 0x42427e45259722 0x14de0108ed08213)))) (q (q (q (w 0x13f22a0c0210df9 0xd2427e41fd83fa 0x106620c84fc8693 0xe4209ac0210269) (w 0x8406643918c26 0xf0e30983c2819b 0x1c2170c2e109f9 0x184c1e240218042)) (q (w 0xf1620184fc80e3 0x13f2201cc3909f9 0xf1c27e422f845e 0x4e00984fc878f) (w 0x2a0a4c14909f9 0x4b427d44fd84be 0x2b40a6815a8a97 0x155e2c88d928aab))) (q (q (w 0x30ac2adc7270625 0x159e63587ca8ac3 0x15ae40a817110ed 0x13022b6c68510ed) (w 0x21b41b0837f155a 0x1fc42b687a90a8a 0x27e2260c5670ad6 0xf8a00ac01504f2)) (q (w 0x9a22a2c3990956 0x9c40ba456784ee 0x15b623682548ad7 0x14c4136826b028d) (w 0x69c4dc85eb16ba 0x139c0eb814684d7 0xd7c6f181a7069a 0x9ae2f5826b0cee)))))) (q (q (q (q (q (w 0x169c0a3846517cd 0x14c42f581a71372 0x51a1a6c26b0322 0x9ac0c88de3049a) (w 0xd361a68be90c8e 0x105c1b281910d75 0xc420c8c26b069a 0xb5c13f889d08de)) (q (w 0xc5408880cb04d7 0x96a1a6c2c1034a 0x52c39587831856 0x122c0798e190dc6) (w 0xb0420e834d08d2 0x52e1b2839281e7 0x3ce4e0819101e5 0x17ac20b814b05fd))) (q (q (w 0x96e0c8814b872a 0x9640a384631819 0x69c0d28275073e 0x147a13ac9c10bd6) (w 0x9ac23784b304fe 0x12b412c80bb0622 0x17ac079825b04ea 0x1aea05dc9c1083a)) (q (w 0x18cc4e085eb04b2 0x2ee0c8814b0176 0xf843088219082d 0x24c425184f9073e) (w 0xb4c5f485eb034e 0x71205dc1a50176 0x17ac05d81a506aa 0x3ce2f5845a8177)))) (q (q (q (w 0x3ca0a5c9c118f5 0x402079c14b04da 0x106413480b30a8a 0x75c1478671093a) (w 0xd7c18a814718f2 0x2ec079835506ca 0x17ac0d381a50582 0x2ee1af81228167)) (q (w 0x2ec079c4170265 0x6ac28540b38166 0x1424360856107e2 0x20f434888af03b2) (w 0x16cc11281fb1152 0x37c17982e909b6 0x15c13682a302fa 0x31ec19b81cb0b9e))) (q (q (w 0x17ac10181a70d76 0x1ad40c880f3083a 0x2ec16089c10166 0x370c65888168167) (w 0x3ce0f58e708177 0x5e16580170591 0x1582080c11318f5 0x14b420e84d30196)) (q (w 0xe3420180991b12 0x172a04cc3630062 0x44e2a484cb067a 0x11b423a824b04d1) (w 0x2642ee866b0226 0x107429885fd0a42 0x8fc5a08031016e 0x26629a840118f6))))) (q (q (q (q (w 0x44e1ea819b0889 0x48e000819b18d1 0x44c50287670392 0x17742f5840d001a) (w 0x14cc0eb85310012 0x14d401880b7017e 0xe3400640b79682 0x182422e826d1b1a)) (q (w 0x2d0405b859d0546 0x14cc63d823f03ae 0x26604c8401017e 0x2de1368057013d) (w 0x75c0188099001a 0x31ec11f84011682 0xc2c00640998a66 0x2c44e1811387c6))) (q (q (w 0xbac02e80bf02aa 0xd8426080b316a6 0x14d404c8257073a 0x5c440140998012) (w 0xe7a058c8ff104e 0x51e13781d71e0e 0x9a20a5c5dd0815 0x12c3f9819186f2)) (q (w 0x323407480b50ff6 0xe744068009000a 0x6ac06081128357 0x51c25485290ffa) (w 0x6ae004852100be 0x8120e2c26f0c31 0x3a420e804b0322 0x23b44848113191a)))) (q (q (q (w 0x30424e84a90a52 0xc1c0d5814702e2 0x17c05880050a42 0x2cc004801d038a) (w 0x1aec12b84c1073a 0xafc13441918132 0x1074025820509b6 0x20840658c8d01d2)) (q (w 0x127425485290226 0x1fa412781470182 0x17c0c881811046 0x130405980b1038a) (w 0x1aec00e8257073a 0x148400280090132 0xb4401681168133 0x44e185800a8183))) (q (q (w 0x44c1bd835b0015 0x12ac0608745022f 0xc401f40c18946 0x3040eb839f028e) (w 0x2c404c8823049e 0x2cc00e81c504de 0x1aec12b84c1073a 0x268c0b8878c807f)) (q (w 0x105400f84248183 0x17c060802d028e 0x2cc01f8307022e 0xe7413781c50982) (w 0x1aec00e80b104ae 0x5ec007403f8132 0x30c003800f9346 0x5345a8805d02aa)))))))) (q (q (q (q (q (q (q (w 0xd8429a85310132 0xe74059803f16f6 0xdfa02ec2570982 0xfc1b0805d0226) (w 0x95c260839d0166 0x17e215803e80bb 0x13c4194405d80ba 0x1f400f85491aae)) (q (w 0x54c02a80610aca 0x17b437d8cd3013a 0xc401f85310132 0x1f60be8c7b0802) (w 0xb341dc81b70ab9 0x14401386e501fa 0xe34065860507ce 0x44e13380008183))) (q (q (w 0x1f663d840100fa 0x43c0a3c0ed1345 0xbe20a6c15300aa 0x8a40aa80ed06de) (w 0x13cc2af83630186 0xc405b8531029a 0x31ec0eb807d0802 0x14cc29a8099073e)) (q (w 0x140a0a6c05d007e 0x36241c680fd0c0a 0x2642af87670452 0x64601f8031016e) (w 0x154087801f1345 0x644669809d02a6 0x1f42008031029a 0x2641cf8c7b03ae)))) (q (q (q (w 0x17401f85330a6a 0x19ac22983b2821f 0x34942ac890100c2 0x134c2f6809d0c22) (w 0x10740898b8b07c2 0x43c5c584f10b96 0xe7c0eb803100fa 0x14cc02e8c7b0802)) (q (w 0x17601f85350a62 0x1f6200811318f5 0x19ac2a483c90765 0x184469285590aba) (w 0xf8420e807d0bda 0x208c2698b8b09e2 0xe7c20085311042 0x31ec29981d70a6a))) (q (q (w 0x22203ec05d007e 0x1546a58d3d0922 0x22604f809d02a6 0x362426083370181) (w 0x354c3d387670452 0x35a403e808904ce 0x10040eb8031016e 0xe7c411809918f6)) (q (w 0xfc299853500ba 0x2266378b9680fb 0x45c1bd82d10e89 0x17c26080b30112) (w 0x1f412b839d06c2 0x17601f809900ba 0x167c02fc3611385 0xfe01f805d11fe))))) (q (q (q (q (w 0x338a02ec05f0161 0xdfc1d882b9018e 0x17e01f83610702 0x338a03ec5a509c5) (w 0x136c1da408988e2 0x20c42628c228133 0xb8c099841d0132 0x35fc414836106fe)) (q (w 0x404044409d905a 0x2261b088131c96 0x1c243e188331061 0x14f4000837f1846) (w 0x1cec1138521018e 0x43e1409f861a 0x27c20e84751656 0xc8c39582271042))) (q (q (w 0x2c62e18db4813f 0x17c04e809f0111 0x14c412b84c1007e 0x170c010405f86c2) (w 0x60c1c68073089a 0x41f284d90fa6 0xdfc12481e30a7a 0xfc0258b930702)) (q (w 0xd84298805d04ae 0x86113805f02ee 0x1b24391854b0f99 0x328464c408983b2) (w 0x14f40c1409d8006 0x141a04ec09d1806 0x9ac3a0888d0c2a 0x2d641bf82e31c32)))) (q (q (q (w 0x300c1f48183073e 0x1c7c02886e50a42 0x37c12b809d0646 0xdfc15b800a813f) (w 0x2de12b81c68167 0x37040598e6704e5 0x2247078381146a 0x27420e809f0702)) (q (w 0x1f4a044c17704ae 0x6d4239841d0a7a 0x3342e38aff06f2 0x1f343e887c50fb6) (w 0x405587230fce 0xcc191871f044e 0xce0bb82570982 0x1f3204ec3d5193d))) (q (q (w 0xca04fc7d70bae 0x841cf83cb0a42 0x14cc29a853100be 0xb8c353402180ba) (w 0xce2eb8e190f66 0x48401889bb098d 0x2fc019888d0f56 0xce20e80df013e)) (q (w 0x1f8c226824903e1 0x43e9858f0702 0xcc1dc853d0b16 0x5dc0ce80b7013a) (w 0x1f4a019c54d02f6 0x2bfc008853d08e6 0x1cac38f8a170066 0xc4c01084c90dca)))))) (q (q (q (q (q (w 0x4b43d380510646 0x2d043eb82970796 0xc1c04387d906c2 0x1f6c3e6803f0802) (w 0xa1c2b485210f8a 0x8610885128023 0xd8409682970f4e 0x14c420088ed111e)) (q (w 0x330405885728067 0x10bc1c682b9035a 0x78c372855f059a 0x4dc1bf805105c6) (w 0xfc06781770066 0xa5c3d384c100ba 0xc1c200825706c2 0x14cc0088088810f))) (q (q (w 0x1f843ec805d0a6a 0x1f5c34f827f00d2 0xc343b5802f0f9a 0x14c426080510daa) (w 0x95c14b87a7007e 0x21c183840106c2 0x4416285d08023 0x13ec1f487e103b2)) (q (w 0x9fc0968aff00d2 0x1dac38f802f0f9a 0xc3419186d50d3e 0x148404387d700a2) (w 0xa5c3d384c10a62 0xc1c200825706c2 0x11d409684c88023 0xcc0bb87d70f9a)))) (q (q (q (w 0x4420e804b006e 0x14c420082570982 0x208a008c521060e 0x1b7c200801100be) (w 0xfac72540118022 0x6bc1298232805f 0xce0b28e910d22 0xd0419f81df0042)) (q (w 0x14425284fb0daa 0x223c08d802f10ca 0x213c47e88bd120a 0x308412b84c102e2) (w 0xd141058230805f 0x186a02ec321054e 0x11240ed855107e6 0x1d1c37b805d064a))) (q (q (w 0x4940db81b50d26 0xb5c167812902c6 0x1b9436a827f0042 0xc4c50b80510d3e) (w 0x32c465b861a8043 0xcc3a382a70556 0x13ec0ed81df0d26 0x3540b08537094a)) (q (w 0x1b9450b802101b6 0x9fc02883130daa 0x8415087a68043 0x20043fb87f31012) (w 0x13041b4802f0fd6 0xffa010cc2104ae 0x1aec01f80210616 0x338a017c011003a))))) (q (q (q (q (w 0x1aec010802f09da 0x8600e8011007e 0x3052017c6330acd 0x1540cb403388ea) (w 0x99c63484130136 0x76463e82c880bb 0x266452b84fb06d6 0x9fc18c899d0626)) (q (w 0xac4057828a80bf 0x3862034c33302b2 0x21e43b888f01a6 0x90473981ed050d) (w 0x7dc1434089848a 0x27e73d8a74813b 0x325467e81f9050d 0x8e0938022815f))) (q (q (w 0x9140fb82871ce5 0x27457640b18482 0x4b4252409d8b36 0x148c3bd8d1e8167) (w 0x46c41340b78352 0xce41b084331006 0x21ec05b89c304fe 0x8fc12b82a51126)) (q (w 0x268a05bc1a9034e 0x31ec03c80c18aca 0x3562ad84b8819b 0x36e41182571ad5) (w 0x207c41884db01a9 0x127c06d8bed1046 0x32c29d8c61091a 0xe1206ac0b508da)))) (q (q (q (w 0x35606a80db81de 0x43e03c895b0889 0x6c0be8a3b0801 0x6e06a8257016a) (w 0x13e022804f02ad 0x294c2cc80930015 0x111402a804102ae 0x40668c7b0276)) (q (w 0x123425086bb009e 0x95c29d8c611a16 0x6c07b80b70006 0x43a00dc0b501b6) (w 0x37e4191404f816e 0x10741d0846d0127 0x6e00d84cd0196 0x288c24a8d9b0ce1))) (q (q (w 0x3e4235840d0002 0x7c01380250006 0xe64685801b01fa 0x2d429d848d093e) (w 0x3562ac84e8819b 0x39dc30380350b16 0x111400084671446 0x9c0128003081a)) (q (w 0x33452180b7003e 0x342c00d80fd01f2 0x123424f8399053a 0x48a066c0b50a76) (w 0x35473b40db804a 0x292c1a340038006 0x3542e1867081ab 0xc05b80010372))))))) (q (q (q (q (q (q (w 0x6e411785af0b16 0x36c00084671446 0xa741ca849f019a 0x14ec6308d0b091a) (w 0x3e40128027003e 0x2dc00d80b501fa 0x3e00787448007 0xff40228547073d)) (q (w 0x2dc4ad8079009e 0xe29e80028037 0x338200fc0b706cd 0xe7a013c0b708e2) (w 0x2dc4a14045816e 0x1e605b875a809f 0x2a006c0b70019 0x2dc003400b816e))) (q (q (w 0x2d605b8bba800f 0x2042066c0b71681 0x2dc60f40d5816e 0x3de05b8ce081b7) (w 0x2c7207cc0b71d85 0x2dc09e40fd816e 0x44e05b85a8821f 0x7ba08bc0b702fd)) (q (w 0x2dc0f0411b816e 0x49605b85528243 0x1b2093c0b70319 0x2dc340406d816e) (w 0x4ee05b83dc826f 0xf8a01ac0b70069 0x2dc4ad413d816e 0x54e05b850c829b)))) (q (q (q (w 0x14920b0c0b7072d 0x2dc14a417b816e 0x60e05b834882ff 0x126a0c6c0b7083d) (w 0x2dc0dc4191816e 0x5ae05b816a834f 0x520d4c0b709f9 0x2dc2a24015816e)) (q (w 0x6ae3198254816f 0xcea0d7c25f084d 0x31bc67141b58ab2 0x23c4b941b788e2) (w 0x22e406f84588373 0x31bc1328026838b 0x5f40bb889f0fa2 0x5c43fb4027917a))) (q (q (w 0x1f42013c8bd004e 0x22f4013800102ee 0x24bc45e40279036 0xe241c3832f0e32) (w 0x712013c0271186 0x22dc40d855b0a7a 0x5846da4027804e 0x9c423b84351a22)) (q (w 0x227c0be881a82e3 0x9c43788bd04ae 0x7161e783b2804f 0x65a0e3c44d0575) (w 0x6fc29784390282 0xd1c14981968283 0x1340218154837f 0x1361a78d808087))))) (q (q (q (q (w 0x13467783531c4d 0x15843198bac8393 0x45a0ebc51f05ae 0x4cc29f41db840e) (w 0x786325804483bf 0x1120f5c1cd0e05 0xf3c26841ef8536 0x4cc0e241f18266)) (q (w 0x10ec02680d48267 0x71619983351a2a 0x15641f080db0bcd 0x106c22589830306) (w 0x36e146810502ea 0x16a0c1c1890975 0x117c42a405b879a 0x13820c7c18f032a))) (q (q (w 0x16c2ac82e10a1e 0x16e26980010b9e 0x134c02d822f02f5 0x5ee13188b080b7) (w 0x6561de82c70979 0x4940fdc0310199 0x80e0138694824b 0x1a22102c027137d)) (q (w 0x9c3464207804e 0x8460138b688417 0x135203ac02700e9 0xbc16b4027804e) (w 0x95c011402f8622 0x86612b8a8c8047 0x1562083c189020d 0x2bc11c40a7814e)))) (q (q (q (w 0xc7c34d80e7006a 0x27ac0e082831926 0x2be00085390612 0x3182112c2070409) (w 0xefc17d83030afa 0x2044f582c48467 0xb620fcc1f9080a 0x150416b83230c2a)) (q (w 0xa6211fc2f501a6 0x31a2125c2ef183a 0x15b2127c1c100fe 0x94e3c28b990c66) (w 0xc9a0f2c3f503c9 0x5ea01cc3250072 0x1ec38e417b84ce 0x15c1b2815e84b3))) (q (q (w 0x1414062853304b7 0x1542b24265841e 0x83c282809b0826 0x472107cc7b04b2) (w 0xdac166426b9bd6 0x9b618984851332 0x1a7c70c836b0649 0x9fc18980511332)) (q (w 0x9ce1d4843e84df 0x4d2072c20b01c9 0x240c21185d302a2 0x27f209ac8ed03b2) (w 0x157c09a8119009a 0x142c36781d31346 0x7a40fa890307e2 0x8d41c587b503b2)))))) (q (q (q (q (q (w 0x196476806100ca 0x70c09b823d0389 0x16341f882e6826b 0x4d44e782871206) (w 0x4b450f888e826b 0xd64289837f0232 0x98c3d3855f017a 0x4b42de40bd9046)) (q (w 0xe0c19c888f05c6 0x33c05e83810192 0xbac12b8aad0982 0x208c20085fb0fb2) (w 0x32619c84a4817b 0x4b429e84a503bd 0x33e411853911da 0x1b940ec8e891961))) (q (q (w 0x33c1b5805109f6 0x229c0008823025a 0x77c47680bd04f6 0x4d2067c5390a7a) (w 0x142c38d86cf0b72 0x176c1f8832300ca 0x208c6738dd903b2 0x23b405e80011196)) (q (w 0xd5c63d86bb03be 0x9ec35d80cf111e 0x29e2032c53d0a72 0x40bf80770272) (w 0x23b405e80ef0db6 0x31ec29e853903be 0x33e032887704ae 0x5a421b801901c9)))) (q (q (q (w 0x165c0f281d9046a 0x4b442789010d9e 0x8344db401987e2 0x11ec00c40e5934e) (w 0x95c41185db0c4a 0x7b42af401990ee 0x642808bdb0272 0x1a7c52780e5058a)) (q (w 0xcbc34e871b0e3e 0x3fc465832300a2 0x31ec0ef80bd0002 0x23b4096887704ae) (w 0x33a407c40199046 0x3bc0678019111e 0x4258806510ee 0x14e40ef88ed017a))) (q (q (w 0x7ec02040198a7a 0x198406183d9055e 0x97c07c855f07be 0x95c36d80ef18f6) (w 0x77c47680bd0002 0x19600c853d0a72 0x8a42aa84f10199 0x17c046808b00ee)) (q (w 0x40413188a70d76 0xc6c00c80bd0002 0x19426084a50672 0x77c41188ed025a) (w 0x31ea067c5390a7a 0x3862072c25f04ba 0x1b9406780cb06d6 0x1942608051094a))))) (q (q (q (q (w 0x157c0808263114e 0x77c05e800101ca 0x23b409680190a7a 0x51a067c8230a72) (w 0x8dc015413581d2 0x43411481e30986 0x30c032807b005a 0x223c1a78791026a)) (q (w 0x40413186bb019e 0x6400080e50abe 0x14e40ef88ed017a 0x1344d140658a7a) (w 0xd3c3c8806506de 0x98c35d80cf111e 0x64072855f0202 0x77c47680bd0002))) (q (q (w 0xcca00cc5390a7a 0x1413c828901f6 0x6463b8e2701fa 0x88400340058002) (w 0x1aec63d856502de 0x3c4249404d8002 0xeea032c04d04ae 0x13c0158059046e)) (q (w 0x43411481e30986 0x30c076802d0272 0x9e412c86bb0aca 0x14f40ef80650202) (w 0x1400080190a72 0x1aec00a801c800b 0x429c80050f22 0xb0c0c281b6800b)))) (q (q (q (w 0xe0400ac26301ca 0x3b401682288057 0x3a41c68110805b 0x2524269802d0e8a) (w 0x1dac14f85d319ca 0x5bc0618249061a 0x99c293844d0d76 0x4015854918f6)) (q (w 0x2522032c0190a7a 0x3bc180811109a6 0x148408c805f102a 0x15403b804102aa) (w 0x77c40c80650012 0x30c00284870a72 0x99c29386bb02de 0x4015854918f6))) (q (q (w 0x1bd2032c53d0032 0x24021804114fa 0x76453e8372817b 0x2f409c84c109f6) (w 0x1dac38f829f0ba6 0x5f4096830d0646 0x149c061844d00ca 0x77c124826702de)) (q (w 0x14f42a485390b9e 0xac2438c7b0d76 0x19600280190002 0x16401d804f0221) (w 0x1429080bd8aaa 0x1aec0618c7b0a72 0x64000802b062e 0xae42578044819f))))))))) (q (q (q (q (q (q (q (q (w 0x2e402781111aae 0x1429c80bc8173 0xc5c35d80c318f6 0x2f600c80010056) (w 0x31ec076cd570199 0xac18b86bb0186 0x640be80bd0002 0x2944a4852681df)) (q (w 0x33c05e80ef09a6 0x4015854902fa 0x296032853d0032 0xb43a280e901d9) (w 0xfc293894909a6 0x30c63d85490a42 0x400c802b0d76 0x2e2016c53d014a))) (q (q (w 0x1040ac805901d2 0x14e4061802d0aaa 0xac63d86bb000a 0x3da016c0190002) (w 0x19463d86bb00ae 0x64000802b005a 0x1940748124807f 0xfc2aa8c7b017e)) (q (w 0xb40268539000a 0x64000802b0d76 0xc40628044800b 0xeec0aa84890842) (w 0x15403b8599041e 0x31ec03280050012 0x400c802b0d76 0x1540fd83ba800b)))) (q (q (q (w 0x463d80770d76 0xb61b1816e8057 0x6435d8c7b0056 0x8400f80050002) (w 0x1429c853d03be 0x55c06180fc8043 0x15403b85990486 0x294c01686bb18f6)) (q (w 0x6435d8c7b00ee 0x8601080050002 0x98c03b8a8b0225 0x4010801f003a) (w 0x13ac176401f800a 0x84c12081ad0412 0xe0c07b82e306ba 0x130419c818d1516))) (q (q (w 0x56000801504ae 0x31ec35d802d0001 0x77c00c8005002a 0x1aea010c5390a7a) (w 0x64002801506c6 0xae29c853d03be 0x4440278bd901ed 0xac02680e9017e)) (q (w 0x5435d801f0002 0x14f40ef8019000a 0x3da00fc0210a72 0x5435d800106ca) (w 0x14e429e81df0032 0x1400f82b50042 0x561d287e6800b 0x1420080d10bf5))))) (q (q (q (q (w 0xd2c05987cc803f 0x32ac03740218672 0x33540ec829f07d2 0x9243f18231089a) (w 0xe045a8837f0432 0x7c3d380730042 0xc3436a871b0ed6 0x1c8c2fd80510646)) (q (w 0x77c12b84c105d6 0x1f4c20080ab0a72 0x1400c81770a7a 0x18cc4ca8674803f) (w 0x1f0c11685410022 0x95c2608015003e 0x10042fd80ab0146 0x14e40ef8019000a))) (q (q (w 0xec05040058a7a 0x2fc12d800c8033 0x8ac2ec8ce2803f 0x1c005800e8043) (w 0x3e23681788017 0x91a015c55d1201 0x322016c245006a 0xd3c0aa40318232)) (q (w 0x2a0415d403b8186 0x122c008828c807f 0x26940234041800a 0x122c3248e250082) (w 0x2fa47124041800a 0x104008804580ce 0x4626980050916 0x59c1c0847f03e5)))) (q (q (q (w 0x5d402384e5073a 0x85c1fc4045808a 0x145c214404d8606 0x19cc0268013143e) (w 0x1360ba8005057a 0x10426980110089 0x3bb2008c0050916 0x8542af4041943e)) (q (w 0x17ec12b80c7010e 0x122c02886e50802 0x107400884dd0206 0xa340264045800a) (w 0x1420e404d8896 0xb82008c01109ba 0x31c2af404d809a 0x4420085fb09ca))) (q (q (w 0x1424584d3008a 0x287c60986668023 0x7dc25383d2808b 0x15613b81fe809f) (w 0x130411f80151211 0x4420e840104ae 0x18c0174065800a 0x18e008802f8646)) (q (w 0x12a033c2f5005d 0xd4c08b404b800a 0x19c00a406f83b6 0x130406980650022) (w 0x560028385083a 0x6656185310031 0x1074069806500c5 0x5448482f5000a)))))) (q (q (q (q (q (w 0x11c00ac3850982 0x1c9c12584b8808f 0x17ea031c93d1332 0x158401740198032) (w 0xdc2fd8ac305c6 0x1f9c00880190fae 0x95c3e580050faa 0x8ca008c015008e)) (q (w 0x110c0934015800a 0x1632017cd350033 0xde2a680551d06 0x2ac2fd80c70cb5) (w 0x49a008c4010022 0x157a023c0451a2a 0x24fc4764045808a 0x1961f7850680ab))) (q (q (w 0x1c47318d3d013d 0x384418f808501ce 0xc240e080af1926 0x99c3d140678022) (w 0x111c384844f1562 0x4a42894071903a 0x6f4362820b00d6 0x9fc70c82cf05e6)) (q (w 0x65a035c0510dca 0x71a039c1c30392 0x162c124817b0b1e 0x4fc1eb80730162) (w 0xeac23c806b092e 0x37c17e8ccb0742 0x5f441e802310da 0x44000822709b6)))) (q (q (q (w 0x1dac63d86bb0ae2 0x1074191872b061a 0x1ae002853f0a92 0x14e09c8053050d) (w 0x14fc1e1855f19fa 0x4400081c10902 0x67410f4087800a 0x4ec5ea81a901d6)) (q (w 0x21c09f80b101f2 0x4400081c10902 0x131a043c0050a7e 0x386403182770d72) (w 0x130435a80df05ae 0x31ec03588a7010e 0x14437283130d76 0x72c002853f083a))) (q (q (w 0x33f40298ce280d7 0x140e083c30902 0xce401c40538022 0x14c436286750416) (w 0x3640708633002e 0x9fc658831103a2 0x130419b837500c6 0x6e426d849700a6)) (q (w 0x1ac40788191046 0x4400082270396 0xc4c63d86bb0ae2 0xc644ce830d0f06) (w 0x14fc20e80510dca 0x5f40434017800a 0x192467740538046 0x18e17184d30cce))))) (q (q (q (q (w 0x186c36382a902d9 0xe841d58037037a 0x120403182fd1996 0x386416781ad039e) (w 0x89c00880ff04fe 0x28ac191872b0ae2 0x194402886e50632 0x5f4002841d01be)) (q (w 0xec72980b4806f 0x5bc02080c3069e 0x4fc1eb80730162 0x40be8037092e) (w 0x1429f85490022 0x31ec02984c1002e 0x30c4fd40378d76 0x234045855f1aa2))) (q (q (w 0x129412380e50232 0xdac0ec8173035a 0x9fc70c826f059e 0xc8c34e80110002) (w 0x107406f80510dca 0x21cc0d74041800a 0x16401d855e80c7 0x4fc0318045016a)) (q (w 0xdc4538041092e 0x4400080530982 0x1429f8c7b0d76 0x38c7394037802e) (w 0x7640d68667048e 0x386413782cf05c6 0x14437283191456 0x154201dc27f000a)))) (q (q (q (w 0x10c43a4802707da 0x12d406c82110c3e 0x15c4269803b0966 0xc6451583230e36) (w 0x11613f8005083a 0x129401c840f0151 0xdac05a83ab0746 0x386401d85150972)) (q (w 0x2674191872b0022 0x107402886e50632 0x3c6a01cc27f000a 0xdc401f403b861e) (w 0x6b429380bb05c6 0x338c1328089049a 0x1dac008803b02de 0x107402886e5061a))) (q (q (w 0xfe0388819000a 0x1640af803113f5 0x5bc69e80948063 0xc406180bf0216) (w 0x32c01f80b500b2 0x11415685210072 0x19c03884970982 0x203c40c88230372)) (q (w 0x14fc00b8037104a 0x1aec00880010a92 0x14186873b18f6 0x332c011886c802f) (w 0x1420e84db02fa 0xa1c0fc81388063 0x27ac1228db5006a 0x1fc00881c1049e))))))) (q (q (q (q (q (q (w 0x1c0c143858c806b 0x24c26381ad0742 0x37c6658dc31c32 0xc401a84c10d6a) (w 0x1b94191872b0396 0x44000807f00a2 0x14ec2fe847518f6 0xc6002841d002e)) (q (w 0x9dc24b80550685 0x38440be808503b2 0xc2401181c113d6 0xe6a011c0110002) (w 0x9fc24b8047013a 0x37c66581d709a6 0x1aec01880230982 0x403f83230e56))) (q (q (w 0x17f423a8c7b0022 0x1420e80170a76 0x32c42c7832a8047 0x130419b83750bae) (w 0x1420e81cb006a 0x208c29d85fd18f6 0x440c81b9092e 0x30c02140318022)) (q (w 0x324c73182f7063a 0x4418481c113d6 0x150c0328026806b 0x2ec172863a804f) (w 0xe841c7858d035a 0x15440138c2d0066 0x80c3a3877d0e16 0x75c07080750416)))) (q (q (q (w 0x9fc09781310a9a 0x130402f85d7182e 0x125c0188651006a 0x203c40c88230372) (w 0xe442fe84750046 0x5c216853b00fe 0x1cac38f8a2b0dca 0xc8c18c80510f06)) (q (w 0x15c40088001061a 0x1420e8c7b0d76 0x91c22181b2802f 0x294a011c1ed0482) (w 0xf2018ca130886 0x10f42e240338612 0x118409182a31bf6 0x1fc29d800504ce))) (q (q (w 0x3da01ac0110002 0x14bc01bc0110272 0x1474475847c8073 0x344469a814101f2) (w 0xe201ec52f0022 0x78201cc26719a2 0x4840c886670b4e 0x405a815d01ee)) (q (w 0x6408e403f8022 0x6620280110272 0xea46638ab30af5 0x1842c781d48087) (w 0x9841d480430af6 0x19941598e628087 0x163c022c30905b6 0xef42bb8909035a))))) (q (q (q (q (w 0x237400883a90436 0xc240424047800a 0x86c1de8909035a 0x14ac08e40538752) (w 0xe409c83a90a4e 0x14fc63d85490a5e 0xb1400880010aba 0xe6002841d002e)) (q (w 0x401c8d130031 0xe600b82c50022 0x72a02cc2670e41 0x164293821b008a) (w 0x6b463d80110002 0x1420e83a9077a 0x1162ed80170aba 0x5f45ea806319dd))) (q (q (w 0x163c022808f027e 0x15242a783a90aee 0x157429f86bb18f6 0x107400b80110002) (w 0x11601c85db000a 0x9f402e80090401 0x260088dfb08c2 0x134c26d8bed0395)) (q (w 0x176002841d0022 0x2640b580090a4d 0x1b9c16e81cb05c6 0x18cc02e85610196) (w 0x153c0cd83db04ee 0x1aec63d847507a2 0x11429d85fd0aba 0x28ac3a580390bb6)))) (q (q (q (w 0xc8c18c83130e36 0x107400b80110002 0x79c00c4039800a 0xfdc02b80ac8033) (w 0x4742af80c10a22 0x14bc01e81390786 0x5c16280110002 0xf663d86bb0072)) (q (w 0xf429f819b0031 0x44000800518f6 0x241200cc017058a 0x44000804700b2) (w 0x99c01b403d9206 0x4fc2048063021e 0x6b42c7803d00a6 0x14fc1d483bd0aee))) (q (q (w 0x107400880011196 0xf64118903000a 0x6b42d585570395 0x240c00b890105b6) (w 0x11601c89050032 0xb40e581ad0aad 0x241402283010612 0x5c48080110002)) (q (w 0x11601c80191206 0x9f40048a03006d 0x9dc319804504ce 0x17f423a83d107b6) (w 0x31ec01e853b00fe 0x107400880010d76 0x6436789031202 0x1d2c18c8a2b0072)))))) (q (q (q (q (q (w 0x6600280170626 0x99c5b8803f0295 0xb14008800119a2 0x1429f8c7b0032) (w 0x58c40c4037802e 0x9fc27d832506da 0xe469a84968073 0x17442e981d9053e)) (q (w 0x11341f48cc70b92 0x152401b85271612 0x107416280110002 0xc343b580190982) (w 0xc644ce83230e36 0xde00b855d000a 0x2ec4133803f0069 0x44000807f03ce))) (q (q (w 0x26466583368073 0xf626081cb09b6 0xee008803b024d 0x16240a683fb11c9) (w 0xfe26984f5016a 0x9fc0eb80cb0075 0x13c017403b88ea 0xf401f803b092e)) (q (w 0x79c23a80390a4e 0xdc29d807f0bfa 0x42ae86bb18f6 0x130420e82c50022) (w 0x5c191872b0032 0xc143074037800a 0x187a01cc26718d2 0xfb41fa81dd032a)))) (q (q (q (w 0xe42938b090b26 0x6b40dd85630b1e 0x63c1d483bd0aee 0x130420e80110002) (w 0xc8c395871b0032 0xc4c3a583191456 0x15742a78c7b000a 0xe601b85db002e)) (q (w 0x332c0958203004d 0x65424b83ad011e 0xf442eb81930502 0x14ec2fe839108ea) (w 0x31ec2a780390a92 0x107400880010aba 0xdc2ed80190982 0x28ac191871f0e56))) (q (q (w 0x9e00280170632 0x1b9445380411c91 0x37c63d86bb00a2 0x1420e80271046) (w 0x1a201bc0190982 0x125c09f89a10a62 0x9c35d853f006e 0x17a01bc019000a)) (q (w 0x64260849700aa 0x14ec0138823114e 0x44000803700fe 0x30c08f403998f6) (w 0x79c38181eb005e 0x141a017c07f0022 0x126410283ef16ea 0x4ac1ed8281040e))))) (q (q (q (q (w 0xbc48186cf07a2 0x24c1d383ad0072 0x17f46e8847509a6 0x31ec06f80370a76) (w 0x4400088230d76 0x64260841d058a 0x9c48088fd109e 0x296c191871f0e56)) (q (w 0x1400b83191456 0x2a2c27680f6802f 0x1c0b08cfc8033 0x31bc23886ab000f) (w 0x2a013c011000a 0x40400e8471001a 0x2c13180188017 0x1e0028006801b))) (q (q (w 0x44000800d002d 0x57410980f6801b 0x2c1318e4b1516 0x5e008800104ae) (w 0x704180823905b5 0x39ea00cc00d0022 0x34008830f04a2 0x168422081d4803b)) (q (w 0x624134402f89de 0x441e382390006 0x39c1bb4003801a 0xdf404081a10526) (w 0x140368023012e 0x40e08019001a 0xc2406d40238022 0x29cc0f781a2806f)))) (q (q (q (w 0x60c2028bb115da 0x12201cc00d04e2 0x4241b181890ad6 0xbc036403b801a) (w 0xbe0068005003a 0x29d40cd801b0d15 0x19942bf8581091e 0xc3c0a484f50266)) (q (w 0x140d2822f04a2 0x400681df005e 0x2d403e401b8022 0x440828bd9019a) (w 0x6e00d806d001a 0x36c14684c50369 0x532017c00d000a 0xf604d8559037e))) (q (q (w 0x15c0f380f3048a 0x8c001806d034e 0x1aec0ef80010122 0x1463d819b001a) (w 0xe400440038022 0x1aec0ef80010076 0x4463d819b001a 0x2dc0a64023800a)) (q (w 0x5540af809b0f26 0x2fc18a805714a6 0x90c122807902c2 0x401181a711c6) (w 0x66c00686bb03be 0xc008800518f6 0x401a80088047 0x170c63140098022)))))))) (q (q (q (q (q (w 0x5d40a685c1076e 0x6240fe8403019a 0x124006810906c6 0x1b201ac00d06c6) (w 0x69c121800d03da 0x1463d819b0002 0x18e445840398022 0x9b43198783114e)) (q (w 0xe42ac8029061a 0x90c12281d9035a 0xac0048035034e 0xc26080df0046) (w 0x77c20e80010396 0x31ec0cd800d0d76 0x17f40968011000a 0x6c35d4023892e))) (q (q (w 0x34011801b800a 0x2c4c13380a6806b 0x13d40998665029a 0x8bc128830f09ee) (w 0x560068011002a 0x79c079803d0399 0x1b4122822100ae 0x8c01a8015034e)) (q (w 0x1435d8c7b0336 0x340ef80110002 0x90c4c18dea802b 0x18cc01d819f0052) (w 0x20b404c83110056 0xc0cd83370012 0x20c426d86bb18f6 0x1420e80110002)))) (q (q (q (w 0x54411800d03be 0x26006801b0007 0x13dc33281811625 0x6941178251061e) (w 0x6e00686510022 0x6c6718005006d 0x1fa2011c00d0022 0x338c0118187005e)) (q (w 0x208c40c80090036 0x3da001c003002a 0x98c0cd8a8b0da6 0x4400080050016) (w 0x5d433a40038006 0x2600681b10312 0x12dc07380810331 0xa4408a82f1005a))) (q (q (w 0x140e08019078a 0x1a5a00ac00d0022 0x10d41a8818902a6 0x4001800d000a) (w 0xd4c19640198022 0xc006801900da 0x1aec00280110002 0x16bc4ac84448033)) (q (w 0x20c0e1858b0906 0xd3c3c8818b0782 0x56006801502e2 0x7a41a9859b0315) (w 0x54006800500da 0x340ef86bb0032 0x5600180110002 0x66006806f0869))))) (q (q (q (q (w 0x134146801303e1 0x740834013801a 0x4c0018005001a 0xc00080150066) (w 0xc42ac40158022 0x3400283c507f2 0xd3c336401b83d2 0x7600684350476)) (q (w 0x2f6433b814f0279 0x3d401283530022 0xcc408b83150342 0x87408d83531c4e) (w 0x7a40ef801b080e 0x1aec00e800500da 0x440008003002a 0x1b400d8013001a))) (q (q (w 0x5435d801d000a 0x77c00880010006 0xe001804b001a 0x422003cdeb000d) (w 0xc35d800d0a62 0x7c596815a8027 0x31ec33b82170022 0xd9433b821d0446)) (q (w 0xc00880010a62 0x4c001853b000e 0x14640bc40078d76 0x346f580d504d6) (w 0x1aec298810917ae 0x10a009c003001a 0x99c07b840b08ae 0xf1c00ac005083a)))) (q (q (q (w 0x115412980cb0a4e 0x1074008800109b6 0x72c63d800d0ab2 0x1cac38d802b0a92) (w 0x1d2c18687830646 0xc29d80130626 0xeba00dc007000a 0xb8c4af8b6d0352)) (q (w 0x24144f88ea9035a 0x95411c8633002a 0x12fc008800102f2 0xea4001800d0ab2) (w 0x89200ac005083a 0x9cc66383f50822 0x35c06e84d709be 0x11b40498b9902ca))) (q (q (w 0x63c00d88fd002a 0x1c6c39587830e96 0xea4191830d0626 0x72c2a4802b0bb6) (w 0x14ec009841d18f6 0x5600380050006 0x5600a801b1045 0xcdc23681ab0621)) (w 0x14ec00682fd028a 0xdc3230e56 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,218),(2,215),(3,1892544),(4,1851573),(5,12953444496),(6,115),(7,124256760250451),(8,152),(9,1925312),(10,136352328270007),(11,1884353),(12,842272647865933978),(13,337598327874816618284652608726751657902135),(16,12081004700),(19,1040444776573690013),(20,9003029023752843591794),(21,15436611686),(45,5050889501762491855947771490811993),(71,102816082436126),(73,47834259308566),(147,98967791960206),(161,986391134678147211),(204,94018043199622),(206,124804368777350),(212,810745251450986635),(229,16644571256),(322,842271545871089778),(326,16712114290),(328,102816619585650),(362,1017928977057505394),(363,30790016974870),(367,842273745968218226),(526,1753174),(552,1121520564311597170),(607,1017933924591100018),(608,1490998),(615,842273747041992818),(644,463919145969901590),(676,13825998926),(684,15705358563),(687,12081004640),(752,842269349196734603),(817,963883582505574547),(857,120402966142999),(858,1116998272918749241),(861,1573020),(1199,828762948495417479),(1240,792729753295634571),(1242,12953444525),(1349,12953493680),(1383,842269349196734606),(1462,828762946549137542),(1597,1573008),(1657,824256600088977543),(1659,102816283992218),(1802,8080516174183870578843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082677 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xb5c0498277001d 0x6c26d86b50d66 0x13042a4802b0752 0x107400680150396) (w 0x14ec0098559000a 0x49a007c0070006 0x2db403b81a91362 0xc2422884bf12be)) (q (w 0xc0088001001a 0xa340048028802b 0x3c63d8015001a 0x2600380130ab2) (w 0x66416a851b099d 0xb7a007c00d033a 0x33cc00780e70cc6 0x3400282910286))) (q (q (w 0xc29d80110002 0x38541428cf6801f 0x1784567825f00f6 0x44000800d03d2) (w 0x136c28440138006 0x130406f853b0a92 0x23c002800f083a 0x44000800918f6)) (q (w 0x157c00180070056 0x6463d80130396 0x2400186bb027e 0x142200ac0110002) (w 0x130406f84ff00b6 0x23c002800f083a 0x4004800d18f6 0x1524003802b0022)))) (q (w 0x157c00a80030a76 0x31ec09f80130032 0x4400080090d76 0x26d401040058006) (w 0x5c13180271516 0xc29d80050016 0x110002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h79 h84 h95 h97 h112 h119 h123 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082677 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3953,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1074,Z1887,(R Z2884 u55 55)⟩,⟨⟨Z342,Z4046,Z342,Z342⟩,Z1251,Z2093,(R u63 Z3271 63)⟩,⟨⟨(R u16 Z572 16),(R Z4135 u112 112),(R u16 Z572 16),(R u16 Z572 16)⟩,Z1423,Z2283,Z3632⟩,⟨(R u16 Z790 16),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2624,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3971 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),(R u98 Z1942 98),Z2946⟩,⟨⟨Z406,Z4067,Z406,Z406⟩,(R u18 Z1290 18),(R u98 Z2152 98),Z3341⟩,⟨⟨Z626,Z4158,Z626,Z626⟩,Z1455,Z2329,Z3704⟩,⟨(R u82 Z902 82),Z1746,Z2678,Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3991,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1177 u95 95) u119 119),(R u111 Z1993 111),Z2995⟩,⟨⟨Z489,Z4093,Z489,Z489⟩,Z1341,Z2200,Z3495⟩,⟨Z663,Z1508,Z2447,Z3763⟩,⟨Z961,Z1791,Z2732,Z3918⟩⟩,⟨⟨⟨Z300,Z4019,Z300,Z300⟩,Z1212,Z2047,Z3117⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,(R (R Z1393 u95 95) u123 123),Z2233,Z3577⟩,⟨(R u16 Z725 16),(R u126 Z1542 126),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z1038,(R u98 Z1839 98),Z2783,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3957,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z352 u79 79),Z4053,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1267,Z2106,Z3317⟩,⟨⟨Z605,(R Z4139 u112 112),Z605,Z605⟩,Z1430,(R (R Z2299 u47 47) u61 61),Z3642⟩,⟨(R u16 Z795 16),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3975 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4071,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3427⟩,⟨⟨Z632,Z4163,Z632,Z632⟩,(R (R Z1471 u31 31) u61 61),(R u126 Z2361 126),Z3721⟩,⟨(R u82 Z914 82),Z1763,(R Z2695 u84 84),Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3996,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,Z2013,(R u126 Z3004 126)⟩,⟨⟨(R Z510 u66 66),Z4104,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1363 u31 31) u59 59),(R u111 Z2207 111),Z3525⟩,⟨(R Z667 u79 79),Z1528,(R u16 Z2455 16),Z3774⟩,⟨(R Z965 u84 84),(R Z1796 u97 97),(R (R Z2747 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨Z314,Z4032,Z314,Z314⟩,Z1222,(R Z2059 u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z542,Z4121,Z542,Z542⟩,Z1398,Z2242,Z3585⟩,⟨(R (R Z750 u31 31) u47 47),Z1606,(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨Z1051,Z1852,(R u126 Z2793 126),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3962 u79 79),Z88,Z88⟩,(R u82 Z1103 82),(R u34 Z1906 34),(R Z2911 u128 128)⟩,⟨⟨Z395,Z4057,Z395,Z395⟩,Z1274,(R Z2115 u97 97),Z3323⟩,⟨⟨(R Z614 u80 80),Z4147,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1439,(R u111 Z2304 111),Z3670⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2652,Z3880⟩⟩,⟨⟨⟨Z185,(R Z3979 u79 79),Z185,Z185⟩,(R (R Z1153 u31 31) u55 55),(R (R Z1979 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4075,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),Z2170,Z3463⟩,⟨Z638,(R (R Z1495 u95 95) u125 125),(R u126 Z2365 126),Z3737⟩,⟨Z924,Z1769,Z2700,Z3907⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4000 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1187,Z2021,Z3071⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,Z1369,(R Z2220 u123 123),Z3540⟩,⟨Z706,(R u126 Z1533 126),Z2511,Z3792⟩,⟨(R u18 Z974 18),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨Z319,Z4038,Z319,Z319⟩,(R Z1230 u84 84),Z2067,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,Z1402,Z2258,Z3595⟩,⟨(R u16 Z781 16),(R u16 Z1623 16),Z2594,Z3830⟩,⟨Z1058,Z1866,Z2802,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3966 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z402,Z4061,Z402,Z402⟩,Z1283,(R u34 Z2131 34),Z3333⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R Z1446 u84 84),(R u111 Z2313 111),Z3684⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2664,Z3884⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3985,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R u111 Z1986 111),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨Z651,Z1500,(R u127 (R u111 Z2420 111) 127),Z3756⟩,⟨Z936,Z1780,(R (R Z2721 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨Z288,Z4008,Z288,Z288⟩,Z1192,Z2040,(R Z3094 u59 59)⟩,⟨⟨Z528,Z4112,Z528,Z528⟩,(R Z1388 u95 95),Z2228,Z3550⟩,⟨(R Z720 u80 80),Z1538,(R Z2537 u97 97),Z3805⟩,⟨Z1023,(R u98 Z1829 98),(R Z2778 u62 62),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z330,Z4042,Z330,Z330⟩,Z1236,Z2080,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R Z561 u79 79),Z4130,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1412,(R Z2270 u112 112),Z3613⟩,⟨(R u16 Z785 16),Z1643,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z1065,Z1875,Z2873,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,Z1892,Z2897⟩,⟨⟨Z345,Z4047,Z345,Z345⟩,Z1262,Z2096,(R u63 Z3272 63)⟩,⟨⟨(R u16 Z584 16),(R Z4136 u112 112),(R u16 Z584 16),(R u16 Z584 16)⟩,Z1424,Z2285,Z3635⟩,⟨(R u16 Z791 16),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2630,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3972 u79 79) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1121 82),(R u98 Z1943 98),Z2947⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R u98 Z2154 98),Z3384⟩,⟨⟨Z628,Z4159,Z628,Z628⟩,Z1464,Z2330,Z3706⟩,⟨(R u82 Z903 82),Z1751,Z2679,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3993,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1179 u95 95) u119 119),(R u111 Z1999 111),(R u126 Z2997 126)⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,Z1343,(R u111 Z2201 111),Z3496⟩,⟨Z664,(R Z1525 u62 62),(R u16 Z2448 16),Z3765⟩,⟨Z962,Z1792,Z2733,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z308,Z4023,Z308,Z308⟩,Z1216,Z2053,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z534,Z4118,Z534,Z534⟩,Z1394,Z2235,Z3578⟩,⟨(R u16 Z726 16),(R u126 Z1545 126),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z1039,(R u98 Z1840 98),(R u126 Z2787 126),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3958,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1087 18),(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z382,Z4054,Z382,Z382⟩,Z1268,Z2109,Z3318⟩,⟨⟨Z606,Z4142,Z606,Z606⟩,Z1432,(R (R Z2300 u47 47) u61 61),Z3644⟩,⟨(R u16 Z796 16),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨Z139,(R Z3976 u79 79),Z139,Z139⟩,Z1135,(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3428⟩,⟨⟨Z633,Z4165,Z633,Z633⟩,(R (R Z1473 u31 31) u61 61),Z2362,Z3722⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z1764,(R Z2696 u84 84),Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3997,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1184,Z2016,Z3007⟩,⟨⟨Z512,(R Z4105 u112 112),Z512,Z512⟩,(R (R Z1364 u31 31) u59 59),(R u111 Z2209 111),Z3536⟩,⟨(R Z668 u79 79),Z1529,(R Z2456 u47 47),Z3787⟩,⟨(R Z966 u84 84),Z1799,(R (R Z2748 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z315,Z4034,Z315,Z315⟩,Z1223,(R Z2063 u112 112),(R u126 Z3220 126)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,Z1399,Z2252,Z3591⟩,⟨(R u16 Z778 16),(R u16 Z1618 16),(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨Z1052,Z1854,(R u126 Z2794 126),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3963 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),(R u34 Z1910 34),Z2912⟩,⟨⟨Z398,Z4058,Z398,Z398⟩,Z1277,(R Z2116 u97 97),Z3325⟩,⟨⟨Z615,Z4148,Z615,Z615⟩,(R Z1441 u84 84),(R u111 Z2306 111),Z3680⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2653,Z3881⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,(R (R Z1154 u31 31) u55 55),(R (R Z1982 u47 47) u55 55),Z2965⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),Z2174,Z3464⟩,⟨Z639,(R (R Z1496 u95 95) u125 125),(R u126 Z2374 126),Z3738⟩,⟨Z926,Z1770,Z2706,Z3908⟩⟩,⟨⟨⟨Z244,Z4003,Z244,Z244⟩,Z1189,Z2025,Z3087⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1370,Z2223,Z3542⟩,⟨Z715,Z1534,Z2512,Z3799⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),Z2753,Z3928⟩⟩,⟨⟨⟨Z320,Z4039,Z320,Z320⟩,(R Z1231 u84 84),Z2070,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z558,Z4127,Z558,Z558⟩,Z1403,Z2259,Z3596⟩,⟨(R u16 Z782 16),(R u16 Z1625 16),Z2598,Z3835⟩,⟨Z1059,Z1867,Z2859,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3967 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1114 82),(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z403 u80 80),Z4062,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1285,(R u98 Z2145 98),Z3335⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,Z1447,(R u111 Z2315 111),Z3686⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2665,Z3885⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,Z1988,(R Z2991 u62 62)⟩,⟨⟨(R u65 Z452 65),Z4083,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨Z652,Z1501,(R u127 (R u111 Z2422 111) 127),Z3758⟩,⟨Z937,Z1781,(R (R Z2722 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨Z293,Z4010,Z293,Z293⟩,Z1208,Z2041,(R Z3096 u59 59)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,(R (R Z1389 u95 95) u123 123),Z2229,Z3572⟩,⟨(R Z721 u80 80),(R u126 Z1539 126),(R Z2538 u97 97),Z3806⟩,⟨Z1025,(R u98 Z1836 98),(R Z2779 u62 62),Z3932⟩⟩,⟨⟨⟨Z332,Z4043,Z332,Z332⟩,Z1239,Z2083,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z563 u79 79),Z4131,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1413,(R Z2271 u112 112),Z3614⟩,⟨(R u16 Z786 16),(R (R Z1653 u80 80) u95 95),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z1069,Z1881,(R Z2880 u55 55),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z1894,Z2898⟩,⟨⟨(R Z347 u79 79),Z4048,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1264,Z2100,(R u63 Z3273 63)⟩,⟨⟨Z594,(R Z4137 u112 112),Z594,Z594⟩,Z1426,Z2294,Z3639⟩,⟨(R u16 Z792 16),(R (R Z1658 u80 80) u128 128),Z2636,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3973 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1126,(R u98 Z1944 98),Z2948⟩,⟨⟨(R u1 Z421 1),Z4069,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1297 18),(R u98 Z2157 98),Z3390⟩,⟨⟨Z630,Z4160,Z630,Z630⟩,(R (R Z1469 u31 31) u61 61),Z2331,Z3718⟩,⟨(R u82 Z910 82),Z1752,Z2681,Z3899⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3994,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2007 u119 119),(R u126 Z2998 126)⟩,⟨⟨Z498,Z4099,Z498,Z498⟩,Z1349,(R u111 Z2203 111),Z3500⟩,⟨(R Z665 u79 79),(R Z1526 u62 62),(R u16 Z2453 16),Z3771⟩,⟨Z963,(R Z1794 u97 97),Z2736,Z3920⟩⟩,⟨⟨⟨Z309,(R Z4025 u112 112),Z309,Z309⟩,Z1217,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z536,Z4119,Z536,Z536⟩,Z1395,Z2239,Z3579⟩,⟨(R u16 Z729 16),(R u126 Z1546 126),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z1043,(R u98 Z1841 98),(R u126 Z2788 126),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z385,Z4055,Z385,Z385⟩,Z1271,(R Z2112 u97 97),Z3319⟩,⟨⟨(R Z612 u80 80),Z4144,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1433,(R (R Z2302 u47 47) u61 61),Z3651⟩,⟨(R u16 Z797 16),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z172,(R Z3977 u79 79),Z172,Z172⟩,Z1141,Z1958,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4073,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3445⟩,⟨Z634,Z1478,(R u126 Z2363 126),Z3724⟩,⟨Z917,Z1766,(R Z2697 u84 84),Z3903⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1185,Z2019,(R u126 Z3010 126)⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,(R (R Z1366 u31 31) u59 59),Z2211,Z3538⟩,⟨(R Z670 u79 79),(R u126 Z1530 126),Z2488,Z3789⟩,⟨(R Z967 u84 84),(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z316,Z4035,Z316,Z316⟩,Z1224,Z2064,(R u126 Z3221 126)⟩,⟨⟨Z547,(R Z4124 u112 112),Z547,Z547⟩,Z1400,Z2253,Z3593⟩,⟨(R u16 Z779 16),(R u16 Z1620 16),(R u98 (R u82 Z2586 82) 98),Z3828⟩,⟨Z1053,Z1855,Z2795,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3964 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1108 82),(R u34 Z1911 34),Z2922⟩,⟨⟨(R Z400 u80 80),Z4059,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1280,(R u34 Z2122 34),Z3327⟩,⟨⟨(R Z616 u80 80),Z4149,(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1442 u84 84),Z2307,Z3682⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2654,Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3983,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z1983 u47 47) u55 55),Z2968⟩,⟨⟨(R u65 Z447 65),Z4077,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),Z2179,Z3465⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R u126 Z2375 126),Z3739⟩,⟨Z934,Z1778,Z2710,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z275,Z4005,Z275,Z275⟩,Z1190,Z2028,(R Z3092 u59 59)⟩,⟨⟨Z524,Z4110,Z524,Z524⟩,Z1375,Z2224,Z3543⟩,⟨(R Z718 u80 80),(R u126 Z1535 126),Z2513,Z3800⟩,⟨(R u18 Z983 18),(R u98 Z1827 98),Z2756,Z3929⟩⟩,⟨⟨⟨Z322,Z4040,Z322,Z322⟩,(R Z1234 u84 84),Z2076,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R Z559 u79 79),Z4128,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1404,Z2265,Z3602⟩,⟨(R u16 Z783 16),(R u16 Z1626 16),Z2604,Z3837⟩,⟨Z1063,Z1868,Z2870,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3969 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z404 u80 80),Z4063,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1286,(R u98 Z2148 98),Z3337⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,Z1452,(R u111 Z2317 111),Z3688⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2671,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3987,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,(R u111 Z1989 111),(R u126 Z2992 126)⟩,⟨⟨Z455,(R Z4085 u112 112),Z455,Z455⟩,(R u82 Z1334 82),(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨Z653,Z1502,(R u127 (R u111 Z2425 111) 127),Z3760⟩,⟨Z940,Z1782,(R (R Z2724 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4012,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1210,Z2043,Z3111⟩,⟨⟨Z530,(R Z4115 u112 112),Z530,Z530⟩,(R (R Z1390 u95 95) u123 123),Z2230,Z3574⟩,⟨Z722,Z1540,(R Z2539 u97 97),Z3808⟩,⟨Z1027,(R u98 Z1837 98),(R u126 Z2781 126),Z3933⟩⟩,⟨⟨⟨Z333,Z4044,Z333,Z333⟩,Z1247,Z2086,(R u63 Z3269 63)⟩,⟨⟨(R Z564 u79 79),(R Z4133 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1420,(R Z2275 u112 112),Z3619⟩,⟨(R u16 Z787 16),(R (R Z1654 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z1070,Z1882,(R Z2881 u55 55),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),Z1898,Z2904⟩,⟨⟨(R Z348 u79 79),Z4050,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1265,Z2102,(R u63 Z3274 63)⟩,⟨⟨Z599,(R Z4138 u112 112),Z599,Z599⟩,Z1427,(R (R Z2297 u47 47) u61 61),Z3641⟩,⟨(R u16 Z793 16),(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3974 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u98 Z1948 98),Z2958⟩,⟨⟨(R u1 Z423 1),(R Z4070 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),(R u98 Z2158 98),Z3424⟩,⟨⟨Z631,Z4162,Z631,Z631⟩,(R (R Z1470 u31 31) u61 61),Z2333,Z3719⟩,⟨(R u82 Z912 82),Z1754,Z2690,Z3900⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3995,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),Z2011,(R u126 Z3003 126)⟩,⟨⟨(R Z509 u66 66),Z4103,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1355,Z2205,Z3503⟩,⟨(R Z666 u79 79),Z1527,(R u16 Z2454 16),Z3773⟩,⟨(R Z964 u84 84),(R Z1795 u97 97),Z2745,Z3921⟩⟩,⟨⟨⟨Z310,Z4027,Z310,Z310⟩,Z1218,(R Z2058 u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,Z1397,Z2240,Z3582⟩,⟨Z735,Z1547,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨Z1046,Z1850,Z2789,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3961 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1094 18),Z1905,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z391,(R Z4056 u112 112),Z391,Z391⟩,Z1273,(R Z2114 u97 97),Z3321⟩,⟨⟨(R Z613 u80 80),Z4146,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1436,(R u111 Z2303 111),Z3661⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),Z2647,Z3875⟩⟩,⟨⟨⟨Z174,(R Z3978 u79 79),Z174,Z174⟩,(R (R Z1151 u31 31) u55 55),Z1959,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),Z2166,Z3462⟩,⟨Z637,Z1490,Z2364,Z3735⟩,⟨Z922,Z1768,(R Z2699 u84 84),Z3906⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3999 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1186,Z2020,Z3015⟩,⟨⟨Z518,Z4107,Z518,Z518⟩,(R (R Z1367 u31 31) u59 59),(R u111 Z2214 111),Z3539⟩,⟨Z704,Z1532,Z2499,Z3791⟩,⟨(R u18 Z972 18),(R u34 Z1802 34),(R Z2751 u125 125),Z3925⟩⟩,⟨⟨⟨Z317,Z4036,Z317,Z317⟩,Z1228,Z2065,(R u126 Z3222 126)⟩,⟨⟨Z548,Z4125,Z548,Z548⟩,Z1401,Z2257,Z3594⟩,⟨(R u16 Z780 16),(R u16 Z1622 16),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨Z1057,Z1860,(R u126 Z2799 126),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3965 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R u34 Z1917 34),Z2932⟩,⟨⟨(R Z401 u80 80),Z4060,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1282,(R u34 Z2125 34),Z3328⟩,⟨⟨(R Z617 u80 80),Z4150,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1444 u84 84),Z2309,Z3683⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2656,Z3883⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3984,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,(R (R Z1984 u47 47) u55 55),Z2969⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R Z2377 u112 112),Z3741⟩,⟨Z935,Z1779,Z2719,Z3911⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,Z1191,Z2031,(R Z3093 u59 59)⟩,⟨⟨Z525,Z4111,Z525,Z525⟩,Z1381,Z2226,Z3545⟩,⟨(R Z719 u80 80),(R u126 Z1536 126),Z2525,Z3803⟩,⟨(R u18 Z985 18),(R u98 Z1828 98),Z2757,Z3930⟩⟩,⟨⟨⟨Z329,(R Z4041 u112 112),Z329,Z329⟩,Z1235,Z2077,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4129,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1407,Z2269,Z3603⟩,⟨(R u16 Z784 16),(R Z1628 u31 31),(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨Z1064,Z1872,Z2872,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z3970 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1119 82),(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z405 u80 80),Z4065,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1288,(R u98 Z2151 98),Z3339⟩,⟨⟨Z624,Z4156,Z624,Z624⟩,Z1453,(R Z2327 u125 125),Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2673,Z3895⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3988,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1176 u95 95),Z1991,Z2994⟩,⟨⟨Z486,Z4088,Z486,Z486⟩,Z1337,(R u111 Z2197 111),Z3493⟩,⟨Z654,Z1506,(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3762⟩,⟨Z960,Z1789,(R (R Z2726 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4014,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1211,Z2044,Z3112⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,(R (R Z1392 u95 95) u123 123),Z2231,Z3575⟩,⟨(R Z723 u80 80),(R u126 Z1541 126),Z2541,Z3809⟩,⟨Z1037,(R u98 Z1838 98),Z2782,Z3934⟩⟩,⟨⟨⟨Z336,Z4045,Z336,Z336⟩,Z1248,Z2088,(R u63 Z3270 63)⟩,⟨⟨Z565,(R Z4134 u112 112),Z565,Z565⟩,Z1421,Z2276,Z3620⟩,⟨(R u16 Z789 16),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2623,Z3849⟩,⟨Z1072,Z1886,(R Z2883 u55 55),(R Z3952 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
