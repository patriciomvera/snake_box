import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3391835) (lf 141838208024582) (lf 141838208024582)) (lf 12416524455) (lf 1663051) (lf 66527500755017)) (node (node (lf 5301723147) (lf 3506559) (lf 5301723147) (lf 5301723147)) (lf 133602945179827) (lf 53331750363153) (lf 1657386792527921200)) (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 66526963769369) (lf 1693419988130267192)) (node (lf 2214813719) (lf 139100906021045) (lf 123709890863261) (lf 3522847))) (node (node (node (lf 13355901063) (lf 3539303) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 1053955576194228362) (lf 1117024664621465768)) (node (node (lf 114909770817679) (lf 85772107743256) (lf 114909770817679) (lf 114909770817679)) (lf 3825639445) (lf 132506252353737) (lf 135806129692899)) (node (node (lf 7969822190145161576584) (lf 1917034) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 1794139) (lf 68727329235005)) (node (lf 4362346521) (lf 9298023808193998979228) (lf 14967070927) (lf 3277107))) (node (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (lf 15906218155) (lf 14027432077) (lf 129758144512170)) (node (node (lf 12013707411) (lf 105563585773596) (lf 12013707411) (lf 12013707411)) (lf 31339772796951) (lf 133604958691475) (lf 68727329415253)) (node (node (lf 102814874558603) (lf 136354475212896) (lf 102814874558603) (lf 102814874558603)) (lf 1414162721943142426) (lf 999920078253867162) (lf 2015454)) (node (lf 123705863905425) (lf 14228750536) (lf 1013431976714764496) (lf 3244349))) (node (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 122609439694991) (lf 139104127639757)) (node (node (lf 99516339658901) (lf 105565599039546) (lf 99516339658901) (lf 99516339658901)) (lf 828762948696850582) (lf 14832804051) (lf 1135043461982863540)) (node (lf 86322065875085) (lf 68723570860085) (lf 68725987057693) (lf 3326221)) (node (lf 1324087979945549830) (lf 7047028807) (lf 1612345848116297766) (lf 3211591)))) (node (node (node (node (lf 9799024774) (lf 3318163) (lf 9799024774) (lf 9799024774)) (lf 15637881001) (lf 58829174300683) (lf 13282160193960348811304)) (node (node (lf 9731956871) (lf 100065222246416) (lf 9731956871) (lf 9731956871)) (lf 133603213631667) (lf 123709085573325) (lf 132506990739664)) (node (node (lf 101715631349911) (lf 1687630) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 136904298930389) (lf 136905775554745)) (node (lf 6375563287) (lf 106115557138589) (lf 8265136760400524181660) (lf 3260709))) (node (node (node (lf 9740205152083657170950) (lf 3391851) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167022219) (lf 7315497035) (lf 1925227)) (node (node (lf 936828446616682632) (lf 113259898847256) (lf 936828446616682632) (lf 936828446616682632)) (lf 12685058227) (lf 8265082710607389065360) (lf 134706483585203)) (node (node (lf 3959660571) (lf 2064508) (lf 3959660571) (lf 3959660571)) (lf 9150449853405433594024) (lf 12765570287955624935450) (lf 1711436585126035516)) (node (lf 6510092321) (lf 1441187618913452064) (lf 12986944728738600452128) (lf 3408183))) (node (node (node (lf 2885902347) (lf 3359091) (lf 2885902347) (lf 2885902347)) (lf 1062952877763674252) (lf 1695823) (lf 1941613)) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 133055135768722) (lf 13724918087124272185396)) (node (node (lf 120409073868939) (lf 133056342933606) (lf 120409073868939) (lf 120409073868939)) (lf 102816351084699) (lf 1810525) (lf 3227907)) (node (lf 1008894837687255184) (lf 1468216364308684806) (lf 1013430876934635680) (lf 3408193))) (node (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 999913480378728590) (lf 139104396091565)) (node (node (lf 954862087519248530) (lf 123157785346106) (lf 954862087519248530) (lf 954862087519248530)) (lf 1107986125593821334) (lf 16443449557) (lf 16712130803)) (node (lf 121506840682645) (lf 35738221977629) (lf 123709890978005) (lf 3178773)) (node (lf 15503532199) (lf 7047159881) (lf 135805324288167) (lf 3359055)))) (node (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 13892706439) (lf 119856431841296) (lf 13892706439) (lf 13892706439)) (lf 1089973376620331187) (lf 132505178595529) (lf 1990771)) (node (node (lf 119307817394325) (lf 128656685744206) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184567) (lf 123709622395033) (lf 1121531563521933528)) (node (lf 1288081172622131214) (lf 139101174472861) (lf 6510338139) (lf 3211559))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 5436448781) (lf 1630362445917470794)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 12416622741) (lf 8855446076609772716176) (lf 1108019665061036242)) (node (node (lf 3959644179) (lf 131956025983066) (lf 3959644179) (lf 3959644179)) (lf 9150449853405299277976) (lf 122610379350171) (lf 139104127525053)) (node (lf 53330676293657) (lf 12953551032) (lf 123710025212065) (lf 3211577))) (node (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (lf 11409866894) (lf 12322848423588720590862) (lf 68726792478765)) (node (node (lf 7748434236364146507923) (lf 133051376877596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957927) (lf 6241820755) (lf 136905641320661)) (node (node (lf 981886983818403978) (lf 136355146301546) (lf 981886983818403978) (lf 981886983818403978)) (lf 103366643761306) (lf 53332555816989) (lf 3326211)) (node (lf 160532187676712) (lf 127007486173319) (lf 194621209395299) (lf 3522881))) (node (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (lf 32439284424723) (lf 53331750412365) (lf 1080994218401956012)) (node (node (lf 3691192343) (lf 136351925076026) (lf 3691192343) (lf 3691192343)) (lf 35737953558569) (lf 16443416725) (lf 16577880247)) (node (lf 121508719730837) (lf 68723839311901) (lf 139103053766869) (lf 3293467)) (node (lf 15503646887) (lf 13490512009) (lf 1108013067185963174) (lf 3211601)))) (node (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (lf 12550774955) (lf 120410416439435) (lf 136905372803273)) (node (node (lf 82209907429036952849055752) (lf 131951059927056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 132505178595473) (lf 1666395641519816786)) (node (node (lf 6789122479188201341064) (lf 138552290541646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 1008925627771322520) (lf 1121530463204868280)) (node (lf 2214830097) (lf 9298023808194401697964) (lf 778331) (lf 3309867))) (node (node (node (lf 900803498022609030) (lf 3285391) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315267629) (lf 15906480331) (lf 130307900334251)) (node (node (lf 3422773267) (lf 136349643374616) (lf 3422773267) (lf 3422773267)) (lf 16443154581) (lf 1522266157712302098) (lf 1099011914909499570)) (node (node (lf 6107389979) (lf 126458870415456) (lf 6107389979) (lf 6107389979)) (lf 32439015923739) (lf 122610245066955) (lf 139104060407996)) (node (lf 106113677893777) (lf 178126521466952) (lf 123709890961617) (lf 3440955))) (node (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (lf 35737416605713) (lf 122609573945543) (lf 13429788191944845393964)) (node (node (lf 86321931657363) (lf 1490998) (lf 86321931657363) (lf 86321931657363)) (lf 135802102669479) (lf 5973385237) (lf 139104933028053)) (node (node (lf 85837127537679366701088780) (lf 138554572243056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738222026797) (lf 68725987057749) (lf 3514795)) (node (lf 12081004712) (lf 126457663250566) (lf 16242262243) (lf 3227973))) (node (node (node (lf 1140973579) (lf 3383707) (lf 1140973579) (lf 1140973579)) (lf 11289920813158069854226) (lf 62127843434513) (lf 62129722695729)) (node (node (lf 100615582834835) (lf 119859653066816) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 53332287332377) (lf 66528306077785)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 139103053766813) (lf 3408159)) (node (lf 1384489) (lf 15638143177) (lf 1908841) (lf 3342675))))) (node (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (lf 11342766217) (lf 50033081294923) (lf 66527500754985)) (node (node (lf 5301723143) (lf 3539327) (lf 5301723143) (lf 5301723143)) (lf 102816485367955) (lf 62127843385361) (lf 1657386792527724592)) (node (node (lf 48932092846103) (lf 133053792796736) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 66526426767385) (lf 1693419988130136120)) (node (lf 6375612443) (lf 103916399599773) (lf 139103322218653) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (lf 12550758539) (lf 1053962173263995018) (lf 1080992019110232232)) (node (node (lf 114908697043081) (lf 100065759117336) (lf 114908697043081) (lf 114908697043081)) (lf 7852204085) (lf 123709085524113) (lf 135806129692883)) (node (node (lf 7969822190145161560200) (lf 1966192) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 52233044189267) (lf 1711436585663037532)) (node (lf 6509830169) (lf 1581121) (lf 123160269373646) (lf 3309875))) (node (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 15906611405) (lf 129758144315562)) (node (node (lf 14161191059) (lf 113260167282716) (lf 14161191059) (lf 14161191059)) (lf 31339772698647) (lf 133605361344659) (lf 68727329415221)) (node (node (lf 120407060603019) (lf 138553498501216) (lf 120407060603019) (lf 120407060603019)) (lf 103916399648939) (lf 999920078253801626) (lf 3162371)) (node (lf 123708011454617) (lf 1630279) (lf 1013431976714764448) (lf 3277117))) (node (node (node (lf 15944059559947) (lf 3473785) (lf 15944059559947) (lf 15944059559947)) (lf 62125695639569) (lf 122609439662223) (lf 139104127639725)) (node (node (lf 117108525703317) (lf 113262180548666) (lf 117108525703317) (lf 117108525703317)) (lf 1107986675685277862) (lf 16443416787) (lf 1117027414004367540)) (node (lf 103914386186389) (lf 33539064438813) (lf 68725718556701) (lf 3211535)) (node (lf 1324114368224616454) (lf 5973352521) (lf 1612345298024710182) (lf 3342663)))) (node (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 58829979607051) (lf 13282196226605859799080)) (node (node (lf 113809185431687) (lf 105562780467216) (lf 113809185431687) (lf 113809185431687)) (lf 133602945163411) (lf 132505178595533) (lf 16175169768)) (node (node (lf 119307817394327) (lf 119860592590926) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297269) (lf 123709622493337) (lf 136905641238745)) (node (lf 1288047087359016974) (lf 139101174472885) (lf 9298154428528259072156) (lf 3309861))) (node (node (node (lf 84122371432583) (lf 3441003) (lf 84122371432583) (lf 84122371432583)) (lf 1053944578930204810) (lf 5167996941) (lf 59930565173323)) (node (node (lf 936836693155233932) (lf 1245208) (lf 936836693155233932) (lf 936836693155233932)) (lf 12148170901) (lf 8855378520966094717072) (lf 135805995344083)) (node (node (lf 6107144219) (lf 123159932829786) (lf 6107144219) (lf 6107144219)) (lf 9150449853405433594008) (lf 12765570287405265141786) (lf 139104664527069)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 12986944728738332016672) (lf 3424567))) (node (node (node (lf 5033517067) (lf 3391859) (lf 5033517067) (lf 5033517067)) (lf 11476983951) (lf 44535523106831) (lf 68727060930667)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 133055538421906) (lf 13724936101522781667380)) (node (node (lf 837755303000948874) (lf 136354877866086) (lf 837755303000948874) (lf 837755303000948874)) (lf 846779546229620890) (lf 53332555817045) (lf 3260675)) (node (lf 1008911880453062800) (lf 1468229558448218118) (lf 1859683) (lf 3440961))) (node (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (lf 32439284441139) (lf 999913480378695822) (lf 132507057627309)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 14564368533) (lf 16712130791)) (node (lf 103914654638221) (lf 68723839311925) (lf 123709890977997) (lf 3162391)) (node (lf 100616656707719) (lf 14027399367) (lf 128108608413863) (lf 3457359)))) (node (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 58827831861259) (lf 129206509478091) (lf 136904835915977)) (node (node (lf 927820697673220230) (lf 123154966773776) (lf 927820697673220230) (lf 927820697673220230)) (lf 1089971177462849682) (lf 114912858284177) (lf 64329148555315)) (node (node (lf 119307280490633) (lf 131955220676686) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 136904298930329) (lf 1121531563521933496)) (node (lf 1288081172219478030) (lf 139100905971869) (lf 6510338127) (lf 3309863))) (node (node (node (lf 110511187435657) (lf 3244397) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 7315628109) (lf 1630362445917470762)) (node (node (lf 1543675923) (lf 128653061865496) (lf 1543675923) (lf 1543675923)) (lf 16443187381) (lf 1728595) (lf 1108019665061036210)) (node (node (lf 6107127827) (lf 133055537627226) (lf 6107127827) (lf 6107127827)) (lf 1531963) (lf 121510733439179) (lf 139104597410012)) (node (lf 88521223381137) (lf 106115490054304) (lf 123710025179345) (lf 3326265))) (node (node (node (lf 13624254603) (lf 3277173) (lf 13624254603) (lf 13624254603)) (lf 1392782) (lf 12322848423038629232654) (lf 68727060930637)) (node (node (lf 15944596496403) (lf 136349911810076) (lf 15944596496403) (lf 15944596496403)) (lf 101717107957911) (lf 7852433491) (lf 136905641320629)) (node (node (lf 981886983751221386) (lf 138554169589866) (lf 981886983751221386) (lf 981886983751221386)) (lf 102816283967642) (lf 68725718605909) (lf 3350935)) (node (lf 1417385) (lf 113263121064070) (lf 133606435250403) (lf 3547567))) (node (node (node (lf 918828891648401546) (lf 3506557) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 53331750412361) (lf 1135037413930401964)) (node (node (lf 3691175955) (lf 138550948364346) (lf 3691175955) (lf 3691175955)) (lf 35737953558553) (lf 9003002018649834406036) (lf 16577781943)) (node (lf 121508719730829) (lf 95507501207548606221221916) (lf 121510733455517) (lf 3391773)) (node (lf 15503515783) (lf 14564335817) (lf 1044962122311188646) (lf 3162451)))) (node (node (node (node (lf 11208351879) (lf 3359079) (lf 11208351879) (lf 11208351879)) (lf 11611234443) (lf 129206509461643) (lf 136905372803241)) (node (node (lf 79724190736521) (lf 133050571571216) (lf 79724190736521) (lf 79724190736521)) (lf 3825639475) (lf 132506252353741) (lf 1666395641519816754)) (node (node (lf 7969714099905612644488) (lf 1785946) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184565) (lf 1117015867454554264) (lf 2072701)) (node (lf 4362346525) (lf 9298023808194401697948) (lf 778319) (lf 3326251))) (node (node (node (lf 900812294115631238) (lf 3375473) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 13758980237) (lf 130307900137643)) (node (node (lf 5570453523) (lf 138548666662936) (lf 5570453523) (lf 5570453523)) (lf 9002857885867424759956) (lf 1522279351851835410) (lf 1108019114164240562)) (node (node (lf 85232590957988797898440714) (lf 128657893703776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272303001642) (lf 122610245066907) (lf 1139544861982818492)) (node (lf 123705863938193) (lf 1679561) (lf 123709890961569) (lf 3473723))) (node (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (lf 62126769446957) (lf 114912858267791) (lf 139104396091627)) (node (node (lf 99516071190675) (lf 119858981978166) (lf 99516071190675) (lf 99516071190675)) (lf 100617327796375) (lf 7852499029) (lf 139104933028021)) (node (node (lf 85837127663781805736280084) (lf 136355683172466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026781) (lf 53332555767837) (lf 3547567)) (node (lf 1368103) (lf 1646665) (lf 1892455) (lf 3293509))) (node (node (node (lf 1140973575) (lf 3408255) (lf 1140973575) (lf 1140973575)) (lf 11289920815357093109778) (lf 62128917192781) (lf 62129722499121)) (node (node (lf 100615582834823) (lf 123158187999296) (lf 100615582834823) (lf 100615582834823)) (lf 35737953542169) (lf 66526426865689) (lf 66528305946681)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 139103322218709) (lf 3440927)) (node (lf 3288670247) (lf 14564270217) (lf 66528037642343) (lf 3211609))))) (node (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 58829979639883) (lf 66528037642313)) (node (node (lf 9961593089371192508422) (lf 83572547584016) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133603213615283) (lf 62128917192721) (lf 1657386792259289136)) (node (node (lf 84628054252200188107194376) (lf 136352327729216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 94300641405253634983526424) (lf 12691792317210304249880) (lf 1693419987324829752)) (node (lf 2214780943) (lf 139100906021037) (lf 139103053717661) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15772115115) (lf 5436448843) (lf 1117020816129196200)) (node (node (lf 720655664502898824) (lf 102264782405656) (lf 720655664502898824) (lf 720655664502898824)) (lf 7852236853) (lf 132505178546321) (lf 135806129692851)) (node (node (lf 1269787) (lf 1982578) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 12765570287955625001034) (lf 1711436585663037500)) (node (lf 4362346513) (lf 35738222010417) (lf 1843297) (lf 3326259))) (node (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 14832738445) (lf 1062978719843958954)) (node (node (lf 10403111059) (lf 1277980) (lf 10403111059) (lf 10403111059)) (lf 30239992635415) (lf 133055538430163) (lf 68727597867093)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 990912328639266970) (lf 3187075)) (node (lf 123708011454609) (lf 56630151028807) (lf 1013431976714698912) (lf 3350935))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446929) (lf 999913480378728646) (lf 130307900154029)) (node (node (lf 810733705035423890) (lf 1523770) (lf 810733705035423890) (lf 810733705035423890)) (lf 1107986675685277846) (lf 14295916693) (lf 1135041812513849524)) (node (lf 121506572230805) (lf 68723570860077) (lf 68725718491165) (lf 3375377)) (node (lf 12282306727) (lf 7047094345) (lf 128108608643239) (lf 3162443)))) (node (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (lf 1044936279962468488) (lf 12175256455500821782538) (lf 136905372803303)) (node (node (lf 13892722831) (lf 113259361976336) (lf 13892722831) (lf 13892722831)) (lf 133603213598867) (lf 114912858316945) (lf 16175169744)) (node (node (lf 119307280507017) (lf 123159127523406) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 136903762026649) (lf 136905641238713)) (node (lf 1288081172622163990) (lf 106115557073053) (lf 9298167940976408625308) (lf 3326245))) (node (node (node (lf 92919001325703) (lf 3457387) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 6241787981) (lf 59930565173291)) (node (node (lf 936836693155233928) (lf 119856968712216) (lf 936836693155233928) (lf 936836693155233928)) (lf 16443154611) (lf 8855446076609906966672) (lf 135805995344051)) (node (node (lf 50029725442067) (lf 126458467762266) (lf 50029725442067) (lf 50029725442067)) (lf 9150418326558640242840) (lf 122610379350227) (lf 139104664527037)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 123710025212121) (lf 3506487))) (node (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (lf 11409866894) (lf 12322848423588720623686) (lf 62129722712141)) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 1744981) (lf 13724936103172250435636)) (node (node (lf 981870491076804746) (lf 138553901154406) (lf 981870491076804746) (lf 981870491076804746)) (lf 103366643826858) (lf 53332555817037) (lf 3285391)) (node (lf 368681) (lf 127007486189767) (lf 63229100089443) (lf 3473729))) (node (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (lf 63225610018867) (lf 999912930287337614) (lf 139104127393965)) (node (node (lf 1677910035) (lf 128655343566906) (lf 1677910035) (lf 1677910035)) (lf 35737953558581) (lf 16443482325) (lf 16712130743)) (node (lf 121508719763613) (lf 35738221912093) (lf 139103322218715) (lf 3424537)) (node (lf 127005875314855) (lf 14564270279) (lf 135805189808295) (lf 3490127)))) (node (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 1342104577746755594) (lf 129207314784459) (lf 136904835915945)) (node (node (lf 1187857) (lf 126453501706256) (lf 1187857) (lf 1187857)) (lf 1089973376486105234) (lf 132506252353743) (lf 64329148424243)) (node (node (lf 101715631349897) (lf 133054732320846) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297257) (lf 136903761928345) (lf 1121531563521802424)) (node (lf 1318945) (lf 139100905906333) (lf 794719) (lf 3162411))) (node (node (node (lf 110512261243017) (lf 3309933) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 14027432139) (lf 1630362445917274154)) (node (node (lf 3422740499) (lf 131951596797976) (lf 3422740499) (lf 3422740499)) (lf 12685058197) (lf 63228026200147) (lf 1108019665060905138)) (node (node (lf 3959644171) (lf 136354072559706) (lf 3959644171) (lf 3959644171)) (lf 33539064487979) (lf 121510733439131) (lf 139104597409980)) (node (lf 106113677893785) (lf 12953551008) (lf 123710025179297) (lf 3359035))) (node (node (node (lf 10403045515) (lf 3309941) (lf 10403045515) (lf 10403045515)) (lf 1360014) (lf 114912858300615) (lf 68727060930605)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (lf 135802102669491) (lf 6241853525) (lf 139104664576213)) (node (node (lf 1286173) (lf 133057014022256) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 68725718605901) (lf 3449251)) (node (lf 1482921) (lf 1035941177416278150) (lf 15705358563) (lf 3178821))) (node (node (node (lf 918828892453707914) (lf 3539325) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610002451) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 3691175943) (lf 113262583201856) (lf 3691175943) (lf 3691175943)) (lf 66524816023607) (lf 1777753) (lf 1117028513516142774)) (node (lf 6936696433977169445004) (lf 95509714816837451367415836) (lf 139103053766861) (lf 3490077)) (node (lf 127005875298439) (lf 15638077641) (lf 1108013067185733798) (lf 3277139)))) (node (node (node (node (lf 13355835527) (lf 3424615) (lf 13355835527) (lf 13355835527)) (lf 15772000427) (lf 129207314768011) (lf 132506789159081)) (node (node (lf 114908697059469) (lf 136349106503696) (lf 114908697059469) (lf 114908697059469)) (lf 4094074931) (lf 123709085556881) (lf 1666395641519685682)) (node (node (lf 7969822190145161576596) (lf 1835104) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 1117012018828214424) (lf 68727329366109)) (node (lf 6509830173) (lf 9298023808194401632412) (lf 15101321435) (lf 3244337))) (node (node (node (lf 900812294652502150) (lf 3408241) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 14832771277) (lf 129207851638955)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 133605361361107) (lf 2007157)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001626) (lf 120410684874907) (lf 3129438)) (node (lf 123708011454621) (lf 1745097) (lf 123709890896033) (lf 3506491))) (node (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (lf 62125695672337) (lf 122609573945487) (lf 132507057873101)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (lf 135801968418983) (lf 7852433429) (lf 136905641074869)) (node (node (lf 85837127663781805736280076) (lf 138555109113976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311931) (lf 68725987057741) (lf 3383707)) (node (lf 56628540153895) (lf 5436416071) (lf 57731273482279) (lf 3342661))) (node (node (node (lf 43431850270727) (lf 3441023) (lf 43431850270727) (lf 43431850270727)) (lf 102816619602099) (lf 62127843418129) (lf 62129454063665)) (node (node (lf 83573018345606) (lf 126456722931776) (lf 83573018345606) (lf 83573018345606)) (lf 66524816023605) (lf 66526963769417) (lf 66527500640313)) (node (lf 8117414155484147122316) (lf 139101174472891) (lf 123709890928797) (lf 3473695)) (node (lf 3825606697) (lf 15638012041) (lf 62129454243913) (lf 3293529))))) (node (node (node (node (node (lf 1204363) (lf 3244381) (lf 1204363) (lf 1204363)) (lf 12416524425) (lf 50033081278475) (lf 66528037642281)) (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (lf 102816619585683) (lf 101553901283135817486237712) (lf 132507057856721)) (node (node (lf 101715094462613) (lf 138551351017536) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719541) (lf 12691900403601361141784) (lf 13872496542763149099064)) (node (lf 6375612439) (lf 139100906021021) (lf 139103053652125) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3359083) (lf 22541666230281) (lf 22541666230281)) (lf 15771984011) (lf 6241755211) (lf 1117024664621220008)) (node (node (lf 7674566190327676371080) (lf 105563317338136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622771) (lf 132506252353681) (lf 134706483716275)) (node (node (lf 1946378251) (lf 2031736) (lf 1946378251) (lf 1946378251)) (lf 7084382990303170461848) (lf 12765570287955625000986) (lf 1711436585662906428)) (node (lf 6509830161) (lf 1441187618913452080) (lf 12986944728738600517664) (lf 3359031))) (node (node (node (lf 5033287691) (lf 3539313) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 15906480269) (lf 129207784521898)) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (lf 11437233557518980268054) (lf 119860996235410) (lf 68727597867061)) (node (node (lf 120409073868947) (lf 131956831289446) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 999919527894007962) (lf 3195139)) (node (lf 864779649611399312) (lf 56630151012359) (lf 1013431976446263456) (lf 3375425))) (node (node (node (lf 9887797121271134789642) (lf 3187075) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11216124826914660876304) (lf 936862535504150670) (lf 139104396091597)) (node (node (lf 954862087250813074) (lf 119859250413626) (lf 954862087250813074) (lf 954862087250813074)) (lf 1107986675685179542) (lf 14832836821) (lf 1135043461982617780)) (node (lf 121506572230797) (lf 68723570860061) (lf 105181121517887267174711324) (lf 3457297)) (node (lf 11342766215) (lf 5436416009) (lf 135805324288199) (lf 3342667)))) (node (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 12175328519691929477130) (lf 132506789404873)) (node (node (lf 13892706443) (lf 1179664) (lf 13892706443) (lf 13892706443)) (lf 837769598330101906) (lf 123709085573321) (lf 16175136976)) (node (node (lf 101715631349909) (lf 126457662455886) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719513) (lf 136904298930377) (lf 136905641107641)) (node (lf 1288081172622163982) (lf 139101174472877) (lf 1826911) (lf 3162407))) (node (node (node (lf 110511187370119) (lf 3539307) (lf 110511187370119) (lf 110511187370119)) (lf 3288703019) (lf 7315529805) (lf 58830516477995)) (node (node (lf 936836693155217544) (lf 123155503644696) (lf 936836693155217544) (lf 936836693155217544)) (lf 12685090997) (lf 8855446076609906933904) (lf 133605898215603)) (node (node (lf 50031738724379) (lf 128657491050586) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405433495704) (lf 122610379350219) (lf 139104664395965)) (node (lf 53330676293661) (lf 106115557171361) (lf 123710025212113) (lf 3522871))) (node (node (node (lf 10403029131) (lf 3539315) (lf 10403029131) (lf 10403029131)) (lf 1392806) (lf 12322848423588720623630) (lf 68726792478797)) (node (node (lf 14161436819) (lf 131951865233436) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 5973385299) (lf 139104933028083)) (node (node (lf 981886983818403986) (lf 131957099724906) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366643826842) (lf 68725987057755) (lf 3293443)) (node (lf 434221) (lf 113812943986823) (lf 194621209362531) (lf 3506497))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 63225878454323) (lf 1712209) (lf 1135039063399416012)) (node (node (lf 1677910023) (lf 131953878499386) (lf 1677910023) (lf 1677910023)) (lf 31339772813337) (lf 14832803989) (lf 16577880295)) (node (lf 121506572181645) (lf 68723839311917) (lf 123709890977949) (lf 3244315)) (node (lf 12282290311) (lf 15638012103) (lf 1108013067185963206) (lf 3539279)))) (node (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (lf 1342130966025822218) (lf 129207314800843) (lf 128108608430249)) (node (node (lf 82209907356971112272592904) (lf 128652524994576) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1089973376620322962) (lf 123709085573265) (lf 63228563054643)) (node (node (lf 119309428007049) (lf 136353267253326) (lf 119309428007049) (lf 119309428007049)) (lf 136901614297241) (lf 1117015867454554312) (lf 1121531562716496056)) (node (lf 2214830105) (lf 7084401006900703232156) (lf 6376087631) (lf 3244331))) (node (node (node (lf 756688309946753158) (lf 3342701) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288702989) (lf 14832738507) (lf 1630361895557480490)) (node (node (lf 5570224147) (lf 133051108442136) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 63228026183699) (lf 9076897096180008894642)) (node (node (lf 6107127819) (lf 138553095848026) (lf 6107127819) (lf 6107127819)) (lf 33539064487963) (lf 121510733373595) (lf 139104597278908)) (node (lf 123705863938201) (lf 12953518240) (lf 123710025113761) (lf 3391803))) (node (node (node (lf 11476787339) (lf 3342709) (lf 11476787339) (lf 11476787339)) (lf 11409866894) (lf 114912858300559) (lf 13429734148749316948012)) (node (node (lf 10182981059645553156114) (lf 105565330604086) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107859607) (lf 7852466261) (lf 139104664576181)) (node (node (lf 33537051025421) (lf 136355548954736) (lf 33537051025421) (lf 33537051025421)) (lf 35738222026805) (lf 68725718605853) (lf 3482023)) (node (lf 1482925) (lf 126457260597382) (lf 16242229475) (lf 3195205))) (node (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (lf 11289668611578937106450) (lf 53331750412305) (lf 1974385)) (node (node (lf 10256632912558071889926) (lf 1572928) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 31339772715033) (lf 66526963769429) (lf 2039929)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 121510733389981) (lf 3359007)) (node (lf 1035927981128999046) (lf 14027399305) (lf 1108012517094375590) (lf 3293523)))) (node (node (node (node (lf 11208417415) (lf 3457383) (lf 11208417415) (lf 11208417415)) (lf 102815948431499) (lf 981897982156300426) (lf 136904835670185)) (node (node (lf 114908697059465) (lf 138548129792016) (lf 114908697059465) (lf 114908697059465)) (lf 4094107701) (lf 132505178579089) (lf 1666395090623021106)) (node (node (lf 7969822186296669536392) (lf 1884262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 1117015867454455960) (lf 68727329366077)) (node (lf 2214797329) (lf 9298010295745849426076) (lf 15101321423) (lf 3162419))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (lf 11611234445) (lf 15906513101) (lf 129758144512202)) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (lf 31339772796967) (lf 120410819158163) (lf 68727597867123)) (node (node (lf 120407060603027) (lf 133055940280416) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272302936090) (lf 999920078253867210) (lf 2023647)) (node (lf 106113677861009) (lf 1745101) (lf 123709622460577) (lf 3522875))) (node (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 122609439695047) (lf 132507057873069)) (node (node (lf 117110136283283) (lf 136351656640566) (lf 117110136283283) (lf 117110136283283)) (lf 135801968320663) (lf 14564368595) (lf 139104664330421)) (node (lf 103914654638235) (lf 33539064504349) (lf 53332555702301) (lf 3293449)) (node (lf 56628540137479) (lf 5973286983) (lf 1612345848116297798) (lf 3162439))) (node (node (node (lf 5301739535) (lf 3473791) (lf 5301739535) (lf 5301739535)) (lf 100617462112403) (lf 62128917192777) (lf 1657386792527921232)) (node (node (lf 100065692762246) (lf 128655746220096) (lf 100065692762246) (lf 100065692762246)) (lf 66524279119897) (lf 53332287234073) (lf 1693419988130267224)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 139103322218701) (lf 3490079)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 62129454243881) (lf 3359067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11a24afc3f30781 0x206a4b0c46d07d6 0x21e43bb481b90f2 0x6344b1c7c70eef) (w 0x24e42fd894092cb 0x25a628088b092cf 0x22d24b5c8790f8d 0x25b64ab893d0a02)) (q (w 0x1f424b7c1390319 0x25a449c47d18eb6 0x1d643e749699296 0x217a4b8c77f075a) (w 0x25d63e5897390c2 0x218441f49778e02 0x9941d6497990be 0x1c0c3ad886492f7))) (q (q (w 0x174c2f7497d8f02 0x217c430880e92ff 0x1c0c4c1c5ab1303 0x261e2ca85aa930b) (w 0x17ec37f49898352 0x26363bb880a9317 0x263e3ae88770e79 0x217e3aa885f0e05)) (q (w 0x202c4c8c87910ed 0x26562d589938e7a 0x22524cbc8790f69 0x1e2a44ac947090a) (w 0x26660e887db1012 0x1d5c40f499b8772 0xb924cec5e3103f 0x216a4cfc2e90402)))) (q (q (q (w 0x268639e89919322 0x216c38049a39316 0x269e20b853e934b 0x257a4d4c2050c4d) (w 0x26b623589ab886a 0xf024d7c8791075 0x1e02246c48d0926 0x216441944938eb6)) (q (w 0x74432c87871363 0x19644d887d89367 0x89412b49b18772 0x26de1078350936b) (w 0x233a4dcc2890699 0x1cf24ddc9310aa2 0x1d6c44148819102 0x1e063c089bd8e7a))) (q (q (w 0x63a4dfc0eb05c9 0x26b423649c18272 0x6a40d28892935b 0x16ac37e86849387) (w 0x1f1c405883b075a 0x271614680088dfb 0x1e0c3cfc8670f3d 0xb224e3c1d104f2)) (q (w 0x17ac31249c985ea 0xd741d345eb87de 0x273615986e69397 0xfac1ea848b0781) (w 0x94c02c864287ab 0x274610e865f139f 0x274e0d180f10321 0x1cd24eac2a7051d))))) (q (q (q (q (w 0x1f1a4ebc23d0482 0x15b448349d9932e 0x1a224edc8f911f6 0x183434549dd8cb6) (w 0x171426f89aa93bf 0x16742a185410b86 0x27860f885f09357 0x6424f1c6cf0d69)) (q (w 0x23ca4f2c3ab12c6 0x762479c90706f6 0xe1c47049e78632 0x2032470c8f30722) (w 0x171a479c86d10de 0xe1c1a749e9892a 0x27b63ae886a93d7 0x204a4f7c3130231))) (q (q (w 0x27ce3e789f1902a 0x210c3f549f58b52 0x27e625085c693ef 0x1eaa3f6c8150fd9) (w 0x26342d449fb8eaa 0x21b443787c893fb 0x4fc0a1800893ff 0x1ffe43c87fe8287)) (q (w 0x1d643de4a019016 0x1ede43787b69407 0x280c4014a058ef2 0x4f40a080089407) (w 0x27d64fa83aa940f 0x15ec504c48f0781 0x282e2e185c70afe 0x1cf2504c56b1411)))) (q (q (q (w 0x12242e2487d90fa 0x144428583c10afe 0x1eba506c59f1416 0x15ec1e049bd937a) (w 0xc7c4f34a0f8afe 0x28460f8824e93cf 0x53a509c5971235 0xf020a7c151000e)) (q (w 0x166c48441518912 0x1e9e43c87a6942b 0x1f1a50bc9750e05 0x286e1668a198f4e) (w 0xee43fd88690fad 0x9a419e45058a0a 0xb343ac87ac943b 0x27ec3bd4a1f8efe))) (q (q (w 0x1b8c21f87329443 0x31407f4a238782 0x289e1c783b4944b 0x23dc46c82f5124d) (w 0x28ae2ba83c09453 0x1dfa516c86f10d9 0x8140ec47598eb2 0x1ec443487848eff)) (q (w 0x1d343d047b183a2 0xee23a6c78904f6 0xc7c0ec4a2f8faa 0x7443a9878c9463) (w 0xee415089988ea7 0x1e3637887408543 0xb44004805504ad 0x8641a8834d0196)))))) (q (q (q (q (q (w 0x28ce36787149333 0x1b4c3bf4a358a26 0xd323bfc7150e2e 0xeaa51bc34f00b6) (w 0x88c0044a3993e6 0x28f6112824e9477 0x1ea251fc2250c85 0x290e19e8a418f6e)) (q (w 0x1902522c6cf0d65 0x167c3a04a478ba6 0x1fa643c87e89493 0x1c42525c86f1001) (w 0x247a526c6e90d9e 0x17d2527c9230c1a 0x762528c1e90c22 0x70c1db4a53944e))) (q (q (w 0x3a252bc30f14ab 0x5c615a84ef02e2 0x14fa52cc5991235 0x7c42fa4a5b8832) (w 0x297e0f8825694bb 0x1cf41d5896b10ed 0x25ae120824e90ef 0x642530c4950d1a)) (q (w 0x1ec4182497192e2 0x13bc0b280e88f63 0x165448e4a63817e 0x299e2e6893a94cb) (w 0x94a534c2ab01d1 0x29b60478a6b8446 0x18921eac3d50d1d 0x29be346868b07ea)))) (q (q (q (w 0x642538c1e504a9 0xa1c1724a738f02 0xfe43474a7581f2 0x210253cc3f314ef) (w 0x155c4954a7b8eae 0xffa53ec8c91286 0x190a53fc4910c1e 0x19d2540c23d048a)) (q (w 0xefc2584a83887e 0x21e441344b1877a 0x1c12543c85b150b 0x11aa544c67f12f2) (w 0x1ed419f4a8b87a2 0x754195475d8eba 0x75c196432b865e 0x2184426432f83a6))) (q (q (w 0x108a426c7b90f6b 0x2a36235846d086a 0x2a3e02880570149 0x2122413c9af104d) (w 0x1924345487990f2 0x1a2c21f8672935f 0x2a4e1048a918d1e 0x2a560e981d70651)) (q (w 0x15042a384370841 0x1c9c4ff83a8952f 0x18c4542886a9533 0x2a7643c883a9537) (w 0xe7a424c9ed1091 0x1bbc49249ed855e 0x17ec5444a9f923e 0xabc1a74a898c96))))) (q (q (q (q (w 0x28b442e4aa1854e 0x2a963e383a89547 0xea4553c9d90679 0x2aae43387429553) (w 0x2ab60e880010f06 0x1c0a557c5f90e01 0x21bc4254ab18a02 0x249c375891e9097)) (q (w 0x2ad637489249567 0x1bc44924ab7924e 0x255dc8d91573 0xf5a3a1c7450e86) (w 0x9cc55b474587d6 0x2af616682cf05f2 0x11a255fca2d1079 0xea23a2c46d0e8a))) (q (q (w 0xd3c3e38ac186aa 0xbcc17a88b89587 0x27664ec833e9173 0xec2562c35d0752) (w 0x74c0ea8ac7873e 0x2b2e24883c09593 0x1c9a3adc75b0f7d 0xbe455847bf8d7e)) (q (w 0x16c02e86469563 0x2b3e20b846c959b 0x2b4602b80590c8d 0x1902569c5fb0e09) (w 0x1d5c3e64ad58cb6 0x2b5e35e87328eaf 0x2aa256cc02304a9 0x8941294aa986b6)))) (q (q (q (w 0x1d5e3ab884095b7 0x2b7635e83550e6d 0x236256fc65b0e65 0x1ba42eb4ae18dda) (w 0x1bcc2eb4ae38dd6 0x15c45154ae58de2 0x2b9e27486e29457 0xea450cca190595)) (q (w 0x1a643248ad695d3 0x2bae35e873695af 0x20b2576c1470a81 0x904129482d9086) (w 0x2bc611e825295df 0x95a579caef0e72 0x9cc19e4af580b6 0x20a6437882895ef))) (q (q (w 0x2be632486bd0e69 0xec257dc4e30991 0x173455b4afd861a 0x192439c4aff9566) (w 0x2c0e3ad833a9603 0x1d563aa87ab0591 0x1fca3d5c4ed0e71 0x12e43f9c7d510ce)) (q (w 0x1af43814b058772 0x1f9643387e4960f 0x2822584c6bf1231 0x170c2e38a098ad2) (w 0x12542e04b0b8e7e 0x2c3e1be8736961b 0x2c461f883ef0419 0x2412589c64b0e51))))))) (q (q (q (q (q (q (w 0x192c3414b1585f2 0x2076430881c962f 0xf0258cc56b0781 0x15ac29f4b1b89ce) (w 0x2c7e2c78740963b 0xf02590c4950d19 0x74c1984b238a1e 0x2c9e32188fe964b)) (q (w 0x1c4438b82b30dc9 0x2cae15483969653 0x23fa596c5691631 0x18c2597c8fd0b9a) (w 0x8243114ad795ae 0x1c02598c7110e2a 0x2a6c3944b338d7a 0x2cd641686349537))) (q (q (w 0x11920a8c48f02a1 0xabc1da4b37892a 0x21ac3944b39876e 0x455587d49677) (w 0xadc37347d58772 0xf0259ec72f1557 0xfd41e044a18942 0x2d062e586b2967f)) (q (w 0x2d0e2e3843d0b85 0x2d161dd83bf0a3a 0xd4a509ca131211 0xfcc2e14b478512) (w 0x13a43994b498b8a 0x246c09788c49697 0x2c4658883d6969b 0x169a5a7c3ed07a5)))) (q (q (q (w 0x12142d54a399472 0x2d4e40a884496a3 0x2d5614486f105d1 0x1192519c6e91465) (w 0x15b439b4b57882e 0x1c44104871496b3 0x1d363a681d096b7 0x2d760c6898d0b4d)) (q (w 0x2d7e06583450295 0x1de25b0c2890d75 0x28140c74b6390de 0x2d961ae81a5067a) (w 0x2d9e0e2849d0b89 0x264639e89910e05 0x264c2d34b698d7e 0x2db6525887a96d7))) (q (q (w 0x1f525b7c73d0a4a 0x17d2201c403080e 0xcfa5b8c3f507d6 0x1742104b73940a) (w 0x6425bac5410a7e 0xea25bbc2cb1442 0x285c1d44b7986e2 0x2dee3258630942f)) (q (w 0x1a3a59bc59f166d 0x6d41d94b7d8c1a 0x20065b1880096ff 0x2d8e09c852912de) (w 0x210c43fc87f0e79 0x2e0e37587129703 0x2e16288850b0781 0x1c145c3c5f90d1d))))) (q (q (q (q (w 0x14245914b898606 0x128624d84a09647 0x2e2e202812b0a51 0x1a2c5c6c66b0781) (w 0xadc1a64b8f94f2 0x26342d54b91855a 0x1fc23b818f131b 0x2e56094818c9727)) (q (w 0x17ec28089830e09 0x2ac00b803c9307 0x153c2944b97815e 0x17402a84689733) (w 0x149c50085a69737 0x2d4e5a988129403 0x19fa5cec2890d65 0xea25cfc5fd08fe))) (q (q (w 0x26f41654ba1832a 0x114c5c087ea937b 0x2e963c0818c9747 0x28860c68a210595) (w 0x6325d3c07f14e5 0x11d433f498d931a 0x2eae1148b469753 0x2daa5d6c4730b55)) (q (w 0x21ec39e4baf8a92 0x21b6436886f10f7 0x15845b54bb18e4a 0x2ed643687229767) (w 0x153c5b54bb78a9e 0x2dfe1bd8b7e9773 0x1ca23eec7dd0771 0x70c5064bbb93fe)))) (q (q (q (w 0x2efe3438710977b 0x19fc420cb811081 0x2f060e085c69703 0x220a01cc0390419) (w 0x1cf41a08bc38eb6 0x25e64bc867e978b 0x2f1e40b87d116f1 0x19fa3d7c7d30f5d)) (q (w 0x6c45b547d388de 0x11a400e84649793 0x2f361b3833c9797 0xeca5e7c4951795) (w 0x21cc3944bd18386 0x1c5a409c813102a 0x2f2c1eb487389ea 0xf5c2334bd388ca))) (q (q (w 0x110c21f85c097ab 0x2f662fd85de97af 0x1c5a5edc0c905c9 0x2f7630a85f10402) (w 0x2f7e36982810d65 0xf4a3ecc7d90771 0x17bc5f0c5f10046 0x17bc4d485f697c7)) (q (w 0x2f9609c833e9353 0x1c425f3c2b7069d 0x1b3c3994be98c1a 0x5442098bd297d7) (w 0x105458e4bed8782 0x2fbe1028622963b 0x1af43934bf18e2e 0x1b4c14086b497e7)))))) (q (q (q (q (q (w 0x2fde09c852897eb 0xf143edc7db0771 0xea25fcc5df1012 0x8e44d84bfb8356) (w 0x210c3be818e9363 0x1fcc1dc47eb8fd6 0x200e40a88028fe7 0x1cf25fec1490a8d)) (q (w 0x2f1c2d34bc39786 0x18fc02f841e978f 0x2f0c19e4bff8c82 0x300e2bd87329803) (w 0x264c2d44c058daa 0x149a603c5491327 0x171a5b6c73d16da 0x1a2a604c5c509ce))) (q (q (w 0x16743a04c0b8bf2 0x303e2cf8b0c981b 0x63a608c6ef0e81 0xbcc1d64c1380fe) (w 0xb9400f82e2982b 0x29a60608a68982f 0x2d8252ec6f314b9 0x13b459e4b618de2)) (q (w 0x2fa63758be8967b 0x29fa4e9c59513a5 0x168452d4a7f879a 0x25be2cc896e94b7) (w 0x2e625e7c59f179d 0x16844d34b998b22 0x282e2cf8a0a934f 0x2f723bfc6e90efd)))) (q (q (q (w 0x166c5c94bdd8dd6 0x2ee62c88bb89727 0x28024c6c5951319 0x1d3c0004a018b22) (w 0x1d463a880008e9f 0x23a3c7470001 0x1d2c00047498e92 0x1d2e3c181d08003)) (q (w 0x7423c1c78503a1 0x1e240e847858f0e 0x7463c581d08f0f 0x1cf21dcc7d70771) (w 0x21bc3b9473d9106 0x1db6430876c8ee7 0x1dd23b3c8430ecd 0x219c3ef4775902a))) (q (q (w 0x1dae433876a8f13 0x1e523c5c8670f1d 0x21a43a3478f90ce 0x1e0e43487828e8f) (w 0x1d221dcc8690771 0x21643c2474990b2 0x1e5642c87d88f0b 0x1e1a000c8390001)) (q (w 0x20243af47879072 0x1dc640487708ebf 0x1ff23ebc8090fed 0x20243a747d99012) (w 0x1f6e40487da8e9f 0x1e6a3b0c7c50ec1 0x1f143d2479b8f8a 0x1ece3e287b28f4b))))) (q (q (q (q (w 0x17aa3a8c7c50ea1 0x16645b145eb840a 0x1f7e0d38b928f8b 0x1a3a3fbc7b70679) (w 0x1ff633981d30c4a 0x4bc5e648098d1a 0x20e61d28700902b 0x28b442d86810e4a)) (q (w 0x21fc43d898f14f6 0x21661ad83a89087 0x2dba430ca4b10f5 0x33c3594867880a) (w 0xf8c4cd4869898e 0x1804301899a90df 0x220e4c787c68c03 0x1e8a420c8410d05))) (q (q (w 0x10445e947a38e9e 0x1fde3fb877896c7 0x1aea5b7c7af0595 0x108a5c9c6b309c6) (w 0x2f36235846500b2 0x306639b82450ce1 0xdbc3a94c039806 0x30763688be89837)) (q (w 0x2e2a60fc38d0769 0x3242634c218aae 0x30960fa82e69847 0x160424e81bb0b89) (w 0x30a655f8724984f 0x1ad2615c8830759 0x1fac2274c2d8966 0x2d023f5c07f08f2)))) (q (q (q (w 0x17941714b4184d2 0x30c61be8738985f 0x3042420c64b1081 0x12cc2a04c338b3a) (w 0x14262848c1c986b 0x1f603e83c708a1 0xea261bc4b70805 0x1bac3a04c398fa2)) (q (w 0x30f644183a89877 0x1c8a61fc6490d19 0x28b429286990c56 0x205434a85268a4b) (w 0x138c39b462b8e4e 0x28861398a20902b 0x191c620c2410ce9 0x192433f4c438c7e))) (q (q (w 0x311e00d8008988b 0x30f24dfc269137d 0x196c5ff4c4986aa 0x313637987409897) (w 0x20d632b87db1069 0x18263c188230c11 0x17344c58a8716f5 0x192c5d848238d7e)) (q (w 0x2ec601d811e950f 0x1712627c7811825 0x194c4cd4c5188de 0x192c33f4c538caa) (w 0x306660c873298ab 0x4942a14c578db2 0x316e36c873298b3 0x317625984010a7d)))))))) (q (q (q (q (q (q (q (w 0x2f8a621c4171885 0x197c3454c5f8c1a 0x318e1ae887698c3 0x18ae2ab812f0c55) (w 0x31961d687570d09 0x1b8a633c2b70e71 0x9a41a74c69856e 0x2fc0734c6b824a)) (q (w 0x1ce2636c17f02f6 0xf2a634c73318d2 0x113a1e5c3b90fc2 0x10dc31f4c6f80ee) (w 0x1fcc25d4c7197fe 0x1f8e3a887e298e7 0x31d62c285870781 0x2d2a63bc3bf0a2d))) (q (q (w 0x31e66348b4b89ce 0x181c34281fd0e01 0x31f6325872298f7 0x195a63fc1fb03a1) (w 0x12cc29348339066 0x1a341fa868a9903 0x321636b86b29907 0x1134023800d0ea1)) (q (w 0x10e42104c8788a2 0x1e5440385669913 0x1a6405d84b88acf 0x105431f47958d36) (w 0x11c20748078cba 0x26c2645c451089a 0x17ec33f86850866 0x10cc21386309363)))) (q (q (q (w 0xea44f985a6884f 0x30e661c881693e7 0x31f23cac7f30f29 0x10742a147f38d7e) (w 0xfbc2f84c7d8292 0x1aa41a74c8d8bee 0xaa41494c8f8e6e 0x324e4fe818c9923)) (q (w 0x32561f983f913b9 0xd4264bc2f90595 0x1f1c1d64c998282 0x150c06684c89937) (w 0x15ac20a8b1d193b 0x171264fc59d077e 0xc044e54ca18942 0x1bec3934ca384c2))) (q (q (w 0x25fe377897e8df7 0x314c1808261074d 0x1ca439386c70d8a 0x18fc1108674994b) (w 0x8841a84ca78c8e 0x32ae307868e9953 0x14fa656c4010a85 0x32be21c8c9d993a)) (q (w 0x150a658c66718d1 0x1c0668cb38842 0xb8a65acb750992 0x3a265bc6f10512) (w 0x2f60908123017a 0x2b764c88add0751 0xf0265cc75310ad 0x31022bbc5770ae6))))) (q (q (q (q (w 0x310631f86470886 0xec265dc797042d 0x100456b4cbd8622 0x2b5e2a085430966) (w 0xba417382a70529 0xbac27a8714997f 0xf02660c3a916d6 0x184c2f74cc38c32)) (q (w 0x17bc1f68be2998b 0x145428683c0998f 0x139c21e895e9993 0xef430c8b289997) (w 0x333e094833e999b 0xeaa668c13f0a81 0xc2c3894cd386ba 0x13443ee4cd58db6))) (q (q (w 0x198c1c2873899af 0x1b6c1c0873699b3 0xd44065829299b7 0xfd45944cdd869a) (w 0x19ec3944cdf877a 0x1d2c3c7821499c3 0x21f43da86988f1f 0x339614382e899c7)) (q (w 0xd3a673c30b0e29 0x2772674c37f04fa 0x12d461b49dd8942 0x2d3e0108b4e986f) (w 0x339e37486d319cd 0x1cda675c4c30d75 0x3c40c64ced848a 0x309607d8c2499df)))) (q (q (q (w 0xd3a678c43d0781 0x11d462a4cf38512 0x1b4c14286b498ab 0x33de334873499eb) (w 0x28ac1e0866717d5 0x21a43584cf9897a 0x33ee1bc83b090d3 0x3272315c3670c55)) (q (w 0x31066218c41077e 0x33f64d384df1939 0x1c4a67fc65d0781 0xfb45e94d018d7a) (w 0x137c4d34d0388ca 0x341e3338cc89a0b 0x266a684c4111939 0x1b645984d0b83f6))) (q (q (w 0x198c39a4d0d877a 0x13b427189a69a1f 0x315e62b83c09a23 0xf02689c3bf1a11) (w 0x310262dca2b18b6 0x139c6824c41882e 0x26064c085a69a0b 0x1d4a3f0c3b90fc1)) (q (w 0xd3268ac25b04c2 0xa6c4e34d1786fa 0x1f6c42a86c89a33 0x346e21b8b1a90ab) (w 0x215265cccb90d91 0x11ec1528d1d89ae 0x119268fc7290e46 0x51c2a34d2187de)))))) (q (q (q (q (q (w 0x122c5654d238986 0x124430c868e9597 0x2e43a14d258782 0x2d2c1e04d278e96) (w 0x31da5a5c65b192a 0x10e43fe4c778776 0x1af435a47fd8d1a 0x34a61468352992b)) (q (w 0x9da695c9a10e09 0x1d2465d47a18f42 0x19fc5a985aa9977 0x34b61e8846c96a7) (w 0x32c2668c4c319a1 0xc9438b4cb1877e 0x3312697c6eb0c2a 0x16843a04cc5879a))) (q (q (w 0x34ce23789949a63 0x1d0a69ac43f0781 0xefc3384d3780f2 0x1c1433e83ac9a73) (w 0x27c44b987c70b56 0x19f6440887d131e 0xcfa69dc9c5069d 0xfb45e64d3d9406)) (q (w 0x9dc3d287dc9a7f 0x35063778a4884ef 0x2dda6a1c0f10f89 0x175435c4d4581e2) (w 0x1d6c19f4d479822 0x1a2438587329a93 0x33c2644d4b8cce 0x353e2448b229a9b)))) (q (q (q (w 0x169a6a8c3210e2d 0x13a437248139026 0x1d026aac7131aa7 0x83c3194d578dda) (w 0x1b1c3628c529ab3 0x4be09785269ab7 0x226aec6ed0e2d 0xd426afc01f0192)) (q (w 0x13641504d618446 0x56c0fe82370862 0x15845e342a182ba 0x237e18188de89b3) (w 0x272a5e3c22506a5 0xd9c3944d639106 0x359e10782529acb 0x1816302860718a5))) (q (q (w 0x27ca303c757162d 0x1d424f9c5010606 0xea26b4c131026a 0x1c9a6b5c2fd06d6) (w 0x35b61b583a90546 0x27661ae89d919a5 0x1d3a6b7c08d04a5 0xf026b8c133026e)) (q (w 0xea26b9c5810afa 0xd4217dc35705f6 0x17a41274d7586fe 0x13a426f86b09aef) (w 0x2d5e2d08b569af3 0x9526bdc205049d 0x89c0304d7d8112 0x35fe577868a80c3))))) (q (q (q (q (w 0x131a6c0c08f08d9 0x105c67e4d8389be 0x2c662738b189b0b 0x361e2a180cd0a7d) (w 0x1c926c4c22b049d 0x1502479c5ab11e6 0x362e39f84e709be 0x36362ea86b90de9)) (q (w 0x191c3208439083d 0x146c1de851e9b1f 0x147e24b85c48a37 0xeca6c8c31f076d) (w 0xd3a6c9c3890632 0x309c5c24d95851a 0x366609e81789b2f 0x9526cdc3890765))) (q (q (w 0xe240ec4d9d811a 0x3746cc4d9f871a 0x5ec05f817e81bb 0x368610281f69b33) (w 0x368e14286d30d65 0xd326d2c1e9049d 0x1a326d3c3510196 0x90c0394da98886)) (q (w 0x63a6d5c17702f2 0x1b8a6d6c12b0b32 0x15026d7c6a309c6 0x29dc3fe4db19456) (w 0x2a7654e867e9b67 0x29ba6dac49108c9 0xbcc5744db783a6 0x36e6063800895d3)))) (q (q (q (w 0x151c2a184e119e1 0x1ac4156828e99e3 0x286c1d44dbb8d76 0x36f61ad82f31437) (w 0x181e132860719a5 0x286a6dfc1f105cd 0xd3c4724a1b9172 0x36f26e0c35506ba)) (q (w 0x6b41d541ab8356 0x15e446241ad86b6 0x370e1e185e29b7b 0x11b423483eb19e1) (w 0x1cd4221858899e3 0x173434c4dc58e6e 0x372632486429b8f 0x17e435e8c290d01))) (q (q (w 0xf22614c7170e2a 0x13d438847e18fc2 0x17e42f04dcb8d7a 0x373e13982c89b9b) (w 0x17da6e8c2450ce9 0x1c026e9c01b003a 0x13842a14dd58d7e 0x1c925fecbfd0992)) (q (w 0x13842644aa39546 0x376618188aa9baf 0x124434783ef08d5 0x15c440a8db09bb7) (w 0x11bc5c34571877a 0x2e1e2be8150902b 0x171267fca7919fd 0x29942c785c31a9e))))))) (q (q (q (q (q (q (w 0x377e1f783d69bbb 0xa526f0c64b0e49 0xfb41eb4de38552 0x18c0328aac9bcb) (w 0x4b4069815a80c7 0x34e2e6869a80cb 0xa3a096c6190d11 0x10dc15486450686)) (q (w 0x1a2633087330e6a 0x1cda6f3c5390e81 0x191c1a187410a5a 0x21a438989d51bce) (w 0x33c34483c107f2 0x35e436786b30d62 0xe1439a46898dd2 0x275415381d90cc6))) (q (q (w 0x33c344871516b6 0x1ba436786b30d62 0x190421c86468d13 0x37ae23c86849bd3) (w 0x188c0ea8225051d 0x1acc35880cf07f2 0x11d45a94ded8dd2 0x23ec0d3888a96a7)) (q (w 0xf046f68de8834f 0x37b63748d7907f2 0x1912606c6e91819 0xc940ec86650442) (w 0xa9c1dd84150a32 0x19146f38ca68c8b 0x27546bc8689181a 0x1ac40678ded0e26)))) (q (q (q (w 0x35e443486e90d66 0x15842d346458dd2 0x329e0f98254981b 0x89c0048ded9ba6) (w 0x304443485390c8e 0x35e435986b1019e 0xf0229cc6450dd2 0x14e4434880714f2)) (q (w 0x190229cc6e91af2 0x374c12946458cbe 0x191c1a8805d0012 0x19145988641048a) (w 0x2d6c15381d90442 0x1acc067871513aa 0x37be37486b10a72 0x21a20d3c9c3034d))) (q (q (w 0x37bc1de86b11bce 0x7644ea82210c8e 0x14e45ad8715054e 0x1ba435986b1019e) (w 0x270e23a844e8a73 0x37a43208dd106a1 0xd74581873c93ab 0x8543a787989607)) (q (w 0x93c02a8c46842b 0x369c10c8c4784a6 0x8641a88dd18432 0xd446d38c469bcf) (w 0x1cd427686e29bdf 0x1c026f9c7391be3 0x8640ec4aa39546 0x7bc07d82e89beb))))) (q (q (q (q (w 0x1acc5c989cc9bef 0x37ee27a811a9bf3 0xd3a4c0c9810e05 0x151a6fec353047a) (w 0x1bcc2fb4dff819e 0x380e64683d29c03 0x93a702c2af0699 0x37c466c4e078402)) (q (w 0x337266cc3850cc6 0x13842634df1870a 0x1eae3d586e29c13 0x36da676cced0e65) (w 0x2bc41a84e0b8cd2 0xa9c7024e0d8432 0x383e100824c9c0b 0x244a370c7ab0dc1))) (q (q (w 0x23523d5c477090a 0x22b2708c54f0aa2 0x1a3a456c9350a02 0x154445f4e138942) (w 0x196c3454e1591d2 0x386602d822a9c2f 0x386e18d832103b1 0x38444638561126d)) (q (w 0x245658489149c23 0x226e44f86bf1135 0x1cd2584c6bf1265 0x110403a4e1d8d9e) (w 0xeca70fc0a5015a 0x110c3384e2186ee 0x1cdc39a82251c47 0x363a712c2b31c0a)))) (q (q (q (w 0x8943234d8f844a 0x38a63778d8c9c4f 0x762616c6bd1859 0xde41bb8e2b9c0e) (w 0xeec1de858a9c5b 0x29f67088a7c9c5f 0x1752718c321076d 0x1ae435a82250dde)) (q (w 0x38ce6ca80cd1b4e 0x388e39a8e230e6d 0x13d42e14e358566 0x38e63818e378a92) (w 0x93c71dc2251521 0xddc71283b29c7b 0x38fe29a8e089c4b 0x35f2720c59d098d))) (q (q (w 0x2241264e4383ce 0x128c1e04e4583ce 0x7c12a4e47893a 0x392e6dc8e498032) (w 0x393639f82e705c6 0x283c2c4ca2b0b11 0x393e2768c75087a 0x175c322c21d0c89)) (q (w 0x3946145827f03b2 0x1c4c38a83f917dd 0x13a41de8bf09ca7 0x21ba5f8ce530dca) (w 0x8d40fe829f085a 0x1a0439287230cfe 0x12b41dd84ae853f 0x12be1df84a8895b)))))) (q (q (q (q (q (w 0xadc5c8805b069d 0x11d42d4486f855a 0x95402b822a9cab 0x395e10081d31c0e) (w 0xec272cc5fb0d01 0x12846554e5b86fa 0x2b7a72ec3bd1957 0x1ce2633c65b18ce)) (q (w 0x93a727c7351c9e 0x1fb42274e5f8bca 0x39862cb84051102 0x94a731c59d16e9) (w 0xe0439a4e6580ee 0x29945e44e678db6 0x11bc4c94bc98b4a 0x39ae1908e5a9cd3))) (q (q (w 0x3572736c4a10b81 0x10142944e6f862a 0x39ce25283c09ce3 0x2e0273ac1450a81) (w 0x18542f84b818c96 0x197430783c09cef 0x39ee2a487389cf3 0x11a273ec41708d1)) (q (w 0x39fe2cf8497011a 0xe6e1cd81d70739 0xe7663a83950e75 0x3a060d882f31855) (w 0x26762e6899d10fd 0x29ba741c3f50c4d 0x14044554e85848a 0xc341db4e87923a)))) (q (q (q (w 0x1aa406782949d13 0xefc25546a9855a 0x3a1c4934e8b877a 0x3a3e20289529d1b) (w 0xec2424c8490e49 0x15c1274e91871e 0xb8c06382949d27 0x7c4537429585ce)) (q (w 0x74c11e8245049e 0x273e11389ce9d2b 0x1ca749ce9304a9 0x2e144fc4e97888e) (w 0x13a467f4e998776 0x33fe38b8a910e26 0x258274dc20504a9 0x1aea74ec3bb0846))) (q (q (w 0x186c5484e9f8dd2 0x33be0cb8cee9d43 0xd4a751c32317a1 0x7a40ec4ea58496) (w 0x88c6dc4ea78baa 0x2e42754c34f06a2 0x2c043414eab844a 0x15bc4d54ead8a92)) (q (w 0x3ac607081229d5f 0x27d2759c6df0781 0x3ac24fac35b035e 0x335275accc9063a) (w 0x1bac6624cd58dda 0x364e0da8d92998b 0x291275bc1bf1b21 0x1bb45fa4a458dd2))))) (q (q (q (q (w 0x2fde2cc8bf697eb 0x4b206ec37f01b9 0x165c5c5412d8922 0x304e2cd8c129717) (w 0x2702610c5971841 0x165444045998b32 0x2d4e2c98b529383 0x389266cc1d719b1)) (q (w 0x74c7504e2583ae 0x2fb62cf8bec9d43 0x1faa5b1c3bb16c5 0x168467847eb8b36) (w 0x2c762ce8b1c99e3 0x270a6d1c6e91b45 0x164c72a49c38b26 0xa361468e329cab))) (q (q (w 0x219a5b1c5a116c5 0x6c44f948678b2e 0x27ce2d08c408363 0x108a620c2410ce1) (w 0x1aca719c05d0a6e 0x52a75ccb930dce 0x39fa75dc003000a 0x174c5f04ebd882e)) (q (w 0x266a5f0c97f0dde 0x17342f04ebf8476 0x3b0e19783b09d83 0xec20f0c01503c1) (w 0x3b1e1838ec58716 0x11dc44f4ec983b2 0x11dc4614ecb9232 0x9041154ecd910e)))) (q (q (q (w 0xec2767c24f1d26 0x3b4e0ec8ed1860e 0x3b56186830703b1 0x95276bc3bb0ce5) (w 0x174276cc07703b6 0x10d420f4edb9032 0x7c40f28a6e9dbb 0xb843788de29dbf)) (q (w 0x378e002801905ce 0x394a76bced70c49 0x311a770c6ed03e2 0x32343134ee380b6) (w 0x152462846278be2 0x25342fd895c98a3 0x3b9e2a888909dcb 0x1c4a774c2d90e81))) (q (q (w 0x160c39b4eeb856e 0x36fe3798dbe9ddb 0xa043698ee105c5 0x19046f486749dc3) (w 0x25242fd895a9ddf 0x380e70185f69de3 0x2c9e2008405164d 0x3bce001841b0e89)) (q (w 0x24a277ac4050a55 0x3be64928ef78d7e 0x37ba77dc4050c6d 0x3140a64efd844a) (w 0x3c0610e824e9dff 0x722781c59d0a85 0x1d2782c499092a 0x2340544f07888e))))))))) (q (q (q (q (q (q (q (q (w 0x9542f5846a8153 0x3c2e09e834e9e13 0x3c361bc837703b1 0x18fa787c1e505c1) (w 0xd3a788c68d08ae 0xa246fc4f13818a 0x3c5e33487389e2b 0x3c6633486e119ed)) (q (w 0x1ce278dc2410699 0x25e43804f1d8ada 0x3c7e112864092f3 0x2552790c27d03b1) (w 0x1e3a791c9590d7e 0x1e1c3e142318462 0x24456c846c8f1f 0x2b6619083b08f87))) (q (q (w 0x369c1a8805d0299 0x188c1fa8d209e4b 0x167c2df8d029a43 0x3ca639f87c29e4f) (w 0xd3a795c5fb0e01 0x34b26ffc1471bfe 0x151a696c73f0122 0x5142a14f2d8b42)) (q (w 0x3cc657f87409e5f 0x2c5a799c6f10d69 0x3c8255fcb13157e 0x3cd61a983510706) (w 0xa2465b801f05c9 0x7ac79082e49e6f 0x34543ee4f39803e 0x38d60eb8e349e77)))) (q (q (q (w 0x53279ec535098d 0x34e43714f3f8b06 0x261269cce231be6 0x139c38a4f41890a) (w 0x641734f438db2 0xfcc38b4f458036 0x9f43724f4787ea 0x1545784f498512)) (q (w 0xd4a7a5c34d06a6 0x3d3614382e5018a 0x26d27a7c0c505c9 0x3b5c5484f5195a2) (w 0x3d4e0f882e29daf 0x7b47904f558de6 0x3d5e37982e505ce 0x1c9a7acc86d0f7d))) (q (q (w 0x21ac616c527185a 0x3d6e440898f1006 0x1c927aecf050d1d 0x12543474f5f987e) (w 0x2b4422b80929ec3 0x51c6234f638c8e 0x3d9e1128da49ecb 0xb2a7b4c31f14a9)) (q (w 0x2840494f6b84e6 0x2126424869a9edb 0x762715ce051c55 0x21227b7c30b062a) (w 0xd3a424c35d04e6 0x2f9c5ce4f718702 0x3dce3758a4897cf 0x263c51687c71949))))) (q (q (q (q (w 0x4945e24f7590f6 0x3dde29f85450b1e 0x21ec1a0858f18b1 0x1a74427884b0eb6) (w 0x10043178f770966 0x213e39f8dec8c5f 0xc4c62cc1e505cd 0x8646d34ded8e7e)) (q (w 0x3de60f3824e9eef 0x1a2c34786670951 0x9fe13f82e28953 0x63c2cc8129118d) (w 0x34062fc8d009ef7 0xec41c5838f03b1 0x3dfe396868a9efb 0x3e0637486cf0e25))) (q (q (w 0x3dfc38c85150951 0xec471883910392 0x1c62254cf7d0c36 0x1a2c3968f839992) (w 0x724254868f0916 0x186c1d88e310722 0x1734496448b9efa 0x2434202892a8953)) (q (w 0x3e1e24f83c09f0b 0x3df430d8f7f0761 0x186c70b89209eff 0x15446a14f899efa) (w 0x231448d8ae1080a 0x239448488ab123a 0x1cc428c84df16ea 0x1a2c53c8f5d0cce)))) (q (q (q (w 0xdf438987190e7e 0x6fc0ca8e170722 0x3df430d8e310916 0x122e7bf8f890762) (w 0x1a3c39685bf0e31 0x186c718848b0d16 0x762245c3b11efa 0xc8418d8ae18cd2)) (q (w 0xdf439a4d438916 0x3df670d848a9ebb 0x3dfe0ed820f049d 0x122c345870d19ed) (w 0x122e6a18f7d071e 0x1ca078c0f11155 0x350e0bf8179009e 0xc00d822b04a5))) (q (q (w 0x3c607888d89efb 0x1a3a7c4c38b0765 0x25f46774f8b8932 0x3e360948cee92fb) (w 0x27242f086bd1681 0x25cc4fd881d0e02 0xbcc0d083a89683 0xcf402482169f1f)) (q (w 0x18546a84f918676 0x3d4e39f8f529aa3 0xadc4378f130011 0xacc17182e5003e) (w 0x373a437c2ad0e7e 0x216c3d787010bba 0x30027c9c98f0e7a 0xea7caca150252)))))) (q (q (q (q (q (w 0x272a7cbc3f7013e 0x16045c24bbb9776 0x30aa7cdc8c51f33 0x7141da4c2b85ea) (w 0x3e7e168824e9f3b 0x3e8618e832503b1 0x2c92799c2891e65 0x11e44204b2583ae)) (q (w 0x34f669e85289f47 0x246a73ec5a11cf9 0x28741744fa58272 0x1ddc4cb818d01d6) (w 0xbec19887c70402 0x1cfc2c7829906ae 0xe8c080832b0342 0xf9c06b81049f4f))) (q (q (w 0x1d443a187dd0ed2 0x63c19f85ab008a 0x1ddc4cb876d13e2 0x1f3c2a8854d0a96) (w 0xea40d887c70f96 0x35e07780ed0342 0xcc41f281f91335 0x1cdc35e82b30e0e)) (q (w 0x16ac2a4854d0a96 0x1f3c4b989f10b4e 0x1bdc175858f0f96 0x2c1c39b41058746) (w 0x2120d8c2eb0a92 0x1d1c3a5876304be 0x3b407780470e86 0x1ffc0c6818f17ee)))) (q (q (q (w 0x169c40b880b0926 0x1dc12a40858342 0xcc40c7820107cf 0x1cdc43282b30926) (w 0xeb404285490362 0xd741ac8929020a 0x1bdc175858f06aa 0x11240d081010746)) (q (w 0xea406b8964810b 0x163c48e891b010a 0x168c0808e870342 0x1bdc1758fa51f4e) (w 0x24a477688c4810b 0x288206bc35d06b6 0x25aa082c8d901e2 0x334c49441b183e2))) (q (q (w 0x205c46287d118ea 0xe8e2a485a913ea 0x952383c1f30be5 0xfbc347474783ce) (w 0x1d8e2508b370782 0x1f6a3b4c9a10e01 0xdac60d476d8ab2 0x1c144ba83a692cb)) (q (w 0x1a0423d8ebe9337 0x3d1400449a18d0a 0x29644f98a1493eb 0x11ec4d885a89443) (w 0x2c1e27b84fd0fba 0x306e27b84fd0fb5 0x1f6a75fc2451bdd 0x18d4382842507c6))))) (q (q (q (q (w 0x210c41689730d8a 0x3bb6325887f10fa 0x1b2c7d3cd1510ad 0x1c1438084f7054a) (w 0x193460d46cb8752 0x21fc53d867f132a 0x21ac67089929837 0xa8c42a4ce1931e)) (q (w 0x1c941d4855d0ab2 0x1f727d4c64b1626 0x34727d5c55d0ab2 0x264c5da8b6b08f6) (w 0x3ea41b58d151f56 0x1f1c41d886b173e 0x1b2268ec64b131e 0x1c942ac82a31f4e))) (q (q (w 0x20f44f88a2d0b52 0x191a422c67f108a 0x13f45d64fa7883a 0x1db62ae876c975b) (w 0xea27d4c28103b1 0xf9437f4fad9452 0x3ec6141834e9f5f 0x447c881cd03c5)) (q (w 0x1e9c7b582731b9e 0x7940ec41cd932e 0x3d2e1118f4a9f67 0xf027dac13d0011) (w 0x12f41e04fb7991a 0x223c0468e7c9f73 0x11bc23a84851212 0x148c2688b049f77)))) (q (q (q (w 0x2c161808c528a47 0x246a7dec4c315d9 0x7842f04fbf880a 0x19fa0f0c5fb17b2) (w 0x356c65287dd085a 0x1b1c36283df1a2a 0x25cc5ec87010e0a 0x29ec40f87d1145a)) (q (w 0x21fc39e887b10fa 0x32962fd835d04c2 0x78e3a5878b03c5 0x7826adc22704a5) (w 0x3f063a5881b0f16 0x1b2a7e1c08d1429 0x21c5354fc590b6 0x3f1e416863294d7))) (q (q (w 0x94a7e4c1b51189 0x374c7014fcb811e 0x3f3e5e580089f9b 0x2c4c7e8c5611189) (w 0x3ae27e9c35506f6 0x24412a4fd583ae 0x3f6604780089faf 0x7bc12a4fdb8122)) (q (w 0x21ac37d8b6a9fbb 0x1d4c7d586fb931e 0x202c6b583a9175a 0x1bec5524fdf931e) (w 0x1f1c7ef46fb931e 0x18f42a34aa5931e 0x130c35a86b90e7e 0xf8c11c88348c7b))))))) (q (q (q (q (q (q (w 0x169c39484cf084a 0x27c443585270b52 0x34f43de89971006 0x153c09c89d9067e) (w 0x34f60d4859506ba 0x12ea7efc13f0c79 0x1fe429385a7099e 0x153c69e89d91a2a)) (q (w 0x27c440185950352 0xd7409c833f0f7a 0x1edc52c887a8ff3 0x3f7c48d8139067e) (w 0x248410788f706ba 0x1a2c15f8dcc93b3 0x2c0c3e3881f0752 0x174c48f898f10fe))) (q (q (w 0xd7435985cb0c72 0x28a461e4fdf841e 0x248c7ef86e91fc3 0x1654490835d11b2) (w 0x1d0a7efc8f70352 0xcfc3a58fe3826a 0x1d6c12d826104e2 0xd7439e8c631606)) (q (w 0x23dc46c81a90b2a 0x3f7e005820f1fbe 0x21ec48d87b717c9 0x1d0458f8be58b3a) (w 0x3c0c31d8a6e9fcb 0x4e448d856f024a 0x83c1ae8bc3067e 0x296420b8bce9fcf)))) (q (q (q (w 0x1bbc3748fe7142a 0x83c47b835d1fca 0x345476d8ca4979f 0x105c7944edb9ac6) (w 0x28a476d8a1514b2 0x3f9454f86e9156e 0x3f7c48e8bcf1246 0x248411389d90012)) (q (w 0x1a4410788f706ba 0x2f3e3068b8293b3 0x23dc0d485951fc1 0x2d4c67889089fc3) (w 0x293c27a8d830c96 0x3f845c187150bf2 0x1acc35a85d50bb6 0x23dc0d4862906ba))) (q (q (w 0x1bbc0fb8e929fd3 0x1c0018fe91fd7 0x3fb60788ba49fd3 0x5dc09c8195036e) (w 0x39042ce857d1236 0x3fac35a87410b1e 0x14402d8fe9123a 0xc003805700be)) (q (w 0x23944ec86290456 0xabc14c81d50736 0x1c6c1cc82b7056a 0x12f45f649d9847a) (w 0x258650a8a5912c2 0x3fa63a0858f1605 0x23dc46c892504e6 0x23dc2ca8b029fd7))))) (q (q (q (q (w 0x3be471c87be9fdf 0x249438d89271452 0x3fc628987149c73 0x171c2be83f70781) (w 0x144c5a185c31d62 0x3fbc48e81b71c72 0x1ee44b98feb0e7e 0x1f1c7c788ab10d6)) (q (w 0x2494139833b132e 0x2d0e46c88f706ba 0x6dc0bb8f9b0239 0x29945814feb82aa) (w 0xabc4ec8b429fe7 0x1c6c1cd823d0732 0x30f21cdc20f11ca 0x27660d4859506ba))) (q (q (w 0xaec0618fdf0011 0x23dc14c89d905d6 0x2d0e49086b5044e 0x246c7facfbb1329) (w 0x13d43fc89231fef 0x1c4c38a82710c36 0xbac51482ed1fde 0x23645a181d913b2)) (q (w 0x1654490821d041e 0x1fe634888f70352 0x3d4166800f0321 0x1e9c4cb833f1ad2) (w 0x13f43e38fab0eee 0x28a450b83a91532 0x16541ae88d9124e 0x39da50bc8f70352)))) (q (q (q (w 0x39de2e98b4383d2 0xd742a781391eb5 0x20c5564fef8b2a 0xcfc0c88239026a) (w 0x1d6c13882c10e4a 0x2c0c631875910d6 0x24244e0898f0e7a 0xbb40d4859506ba)) (q (w 0x3fbc48d8d311ff3 0x7640fc820f13b2 0x1fe435e8a170da6 0x87410788f711b2) (w 0x1e1441947f99242 0x24941398b029067 0x23dc46c85950ff2 0x9ac58147f9841e))) (q (q (w 0xd747f249d99db6 0x1d027f2c20f11ee 0x333c4624be597ca 0x2f92667cfe71786) (w 0x2c7c7f3c20f06ba 0x170c0ca8c3c9fdf 0x28a437384e909da 0x3fee47b835d0e36)) (q (w 0x1fe63fc8fe51239 0x38e27f2ce7703b1 0x2e8647b8a291742 0x2419f81250c79) (w 0x1f1c7ef891b132e 0x27641d486c71a7a 0x23642ca81a9142e 0x89c10788f706ba)))))) (q (q (q (q (q (w 0x18f651486911242 0x23143e381290eb9 0x171c0ca81b70752 0x15dc4d5475d970a) (w 0x4e474c88c51236 0x22ac0ca819b024a 0x1d6c7c783a9067e 0x15de4c7873d0f8e)) (q (w 0xd7446c89d91246 0x38e6514820f11ee 0x150c7efc56f1189 0x69456281250252) (w 0x296420b8e7f111e 0x18f448e8e39142a 0x1cfc490820f11ee 0x28a43488ab7153e))) (q (q (w 0x231231ec7f90dd2 0x333c4914e398252 0x23647fd89d903aa 0x28a449088f706ba) (w 0x83c35e8a17123a 0x2c743b18c4293b3 0x285452c8d11082e 0x1a8450b891d13b2)) (q (w 0x2adc31e86bd0d46 0x1a4437786e9153e 0x1cfc490820f0e36 0x15a43b1463d8ff2) (w 0x288464f8417181e 0x144c39e8a1514b2 0x22ac38d85d70dea 0x1a8646c835d1f1e)))) (q (q (q (w 0xd7435086eb1741 0x21ac7f9873f11ee 0x265c3ad89730f8e 0x2494139833b0f72) (w 0x236449087f90c7a 0x18f610788f706ba 0x1a8647b835d1fc1 0x293c4ef82411521)) (q (w 0x21fa3fcc5db1246 0x1fe44ecc64b1f8e 0x83c38d85950d42 0x352439e46a18c52) (w 0x1a847f7891c963b 0x18a42ea85cb11ee 0x333e0db89aa8d43 0x34462a4891b118a))) (q (q (w 0xe6c31e86a10d65 0x2b2c34646a191ca 0x248c1788ff90c92 0x21ac68e83a90e4a) (w 0x247c4c78c630f8e 0x35260d4859506ba 0x1b446a48a870ff1 0x23642ca8a170dee)) (q (w 0x83c47b835d0e36 0x285e35e86910c52 0x2a64543c19b1189 0x39042a185490ade) (w 0x1c02f805b098e 0x1aec75c81d70456 0x23941ae871b1726 0x3f9c2c78c109f8f))))) (q (q (q (q (w 0x23dc5148fc70baa 0x285c48e86bd0c52 0x23941cd863d0d42 0x29645b18d249f8f) (w 0x3f9e2508fe7142a 0x1c944358b1f131d 0x3f9c4918fef8c96 0x3fbc3fc4fe786ba)) (q (w 0x24747e386d11fce 0x23dc1ae871b142e 0x23941cd863d0c52 0x30f2350c6a10d7a) (w 0x24723fcc5950352 0x303a2bbc7f90aee 0x1d8c34783f90a66 0x125425e8b630782))) (q (q (w 0x24742bb8a1514b2 0x74250bc35d0ff2 0x2e04130825b1dda 0xd7455186c71ac6) (w 0x10943ee4eed8c96 0x35a431a867f1f8f 0x1f340ef8a8514f6 0x3e3c50d8ac50f8e)) (q (w 0xf6c45580f10342 0x5445b183c10eba 0x3bb450a8a59097a 0x192c2fd8aa30d8a) (w 0x247446c8a171246 0x8aa3aec35d0ff2 0x376c373805703ae 0x12545b18809077a)))) (q (q (q (w 0x1c6c2bb8a1514b2 0xd743fc891d041e 0x17ec551457791ca 0x1af42bb89230c96) (w 0x1754514875d0d72 0x1bbc3748a9f156e 0x236434886a10e7e 0x18a410788f706ba)) (q (w 0x15de472839b0c7a 0x3dac1d481870e79 0x249447b835d1452 0x83c7f4418791b2) (w 0x6dc02d814a8d43 0x10046ee85431b0e 0x163c5328a1514b2 0x2c4c58186350a92))) (q (q (w 0x21ac3dd882d0c96 0x83c1ae833b132e 0x4b45e9414b91ca 0x28542008649092a) (w 0x2c0c31b863314ca 0x1a8439f86eb15fe 0x61c37b814b1246 0x27ec3e38f8f1156)) (q (w 0x1ee44cb875b105a 0x2494139833b0f76 0x83c1cd863d0aee 0x239447b835d11b2) (w 0x246c09c8b98825b 0x1d8a0a5c401082e 0x167c24a8bd3077a 0x25fc1f5868e830f)))))))) (q (q (q (q (q (q (q (w 0x19745c983c11cf2 0x17821cdca470ba6 0x9ac2aa85530c02 0x93c6008f5b03b6) (w 0x246c40f822f0272 0x167443f8d6317ca 0x1acc2e587410b1e 0x1fe448e891f124e)) (q (w 0x26ba135c35d0736 0x21ac38087250bf2 0x1d042c7898f10b6 0x249c1ae826b0d7a) (w 0xe6e7ea8eee84d7 0x222bbcca51ac5 0x3f6c4b0463d8122 0x296420b858f0986))) (q (q (w 0x2a8c64a86a1942a 0x296420b86430c92 0x1fe448e8577142a 0x172c2e9891f0bf6) (w 0x28a413589230736 0xd7438d88d9124e 0x104c321426b91ee 0x197c0ec439b8cba)) (q (w 0x2d6c253831d0d1a 0x694289888f0e2a 0x1f1c7c783a91156 0x247435a86a1131e) (w 0x2a62209c35d0ff2 0x171c2e081950a92 0xe6c2cf8b230aef 0x263c4358f5e8737)))) (q (q (q (w 0x1b44250839b142a 0x1fe448e84130d7a 0x105448d439b86ba 0x19740d48bb90c86) (w 0x13d42898cc9123a 0x190c21a868c8827 0x18640ec83c10cbe 0x1c5c36986d10c36)) (q (w 0xbcc45584130e2a 0x7621cdc39b05d6 0xc74057841380de 0x1c445ad83f50066) (w 0x144c4628b310e2a 0x223c45581950336 0x1f1c1328f8f0752 0x1ad4350898f1ac6))) (q (q (w 0xd743fc891d1246 0x54428785768ebb 0x17223b1c59f17da 0x6542a48e470a26) (w 0xea4393888f1156 0x1f1c43582651f1e 0x1d8c50a898f1ac6 0x24743ae86bd0da2)) (q (w 0x1d76491835d0ff2 0x26545dc8fbb1235 0x144c532891d0352 0xf7c2ef476389ea) (w 0x3eac4c485d10f77 0x1c9c68a867b1032 0x21ac40f8c630e4a 0x263c43f81a91016))))) (q (q (q (q (w 0x17461ae8a65123a 0x1e5c2f082bf1f21 0x195432087850b96 0x1d6c40f87250c92) (w 0x263c39e887f10d6 0x258617682f106ba 0x2fb40a883ef16ad 0x17444b08a1514b2)) (q (w 0x1c5c35e86d10bf2 0xbcc45587630e2a 0x248c3ae82eb05da 0x1a44490891f0736) (w 0x174650a898e8737 0xf043928cc510d6 0x14e46f48b930d7a 0xe6c52385d30c92))) (q (q (w 0x23dc1ae88d904d6 0x2446d0426b9242 0x125412782530d1e 0xe6e1ae87f9123a) (w 0x223c6d084a70d1d 0x93c12981a50036 0x28544c787c70752 0xd743fc891d0736)) (q (w 0x216c36387008737 0x14e62fd898f1db6 0x192444782651775 0x269c3218e7f0a92) (w 0x285452c86a1082e 0x24741cd89230a72 0x2a7c55b8a290ff2 0xd7413586ef0dd2)))) (q (q (q (w 0x9ae348892111ee 0x73229cc7af1b9d 0x1243a787930f32 0xcec19e801101e6) (w 0x1e9c4cb82c91ed6 0x14e443a404984e6 0x2a8c39288490bba 0x1c6c4938a291df2)) (q (w 0x236449288f706ba 0x3dac0c4833c839b 0x1e9c4cb898f0313 0x14e6492827306ba) (w 0x2d6c66f8bbf0c45 0x1af42a485c90e22 0xea43928729032a 0x2c8c29c87c710d6))) (q (q (w 0xd7438d87f9123a 0x105c52c45dd8c92 0x21ac4c786a1942a 0x332438a86bd0e4a) (w 0x177417582f31156 0x19043238649039a 0x236448f85d71bd2 0x20d20e6c8f706ba)) (q (w 0x10cc58186790466 0x163c39284d507d2 0x3be438187010f7e 0xd7438d89271742) (w 0x272c46c892504e6 0x125c2e345dd91ee 0x6044de46798b3e 0x19e450a875d9802)))))) (q (q (q (q (q (w 0x69444785dd0a26 0x3e3c1d488ab032a 0x24743e3885b10d6 0x23dc1ae87f90092) (w 0x12646c892504e6 0x17763c287971f21 0x6a43ad8c63045e 0x299448e873d1606)) (q (w 0x172c510476386ba 0x1e4e43c898f0d36 0x1e5c34d884d1f21 0x195432087850b96) (w 0x1e4c43587250c92 0x1c543068a4f0d7a 0x22ac3b185130e2e 0x28a417882ed05e6))) (q (q (w 0x7342ed804905d6 0x248447b835d0e36 0x73646c892504e6 0x1f1c510875d0751) (w 0xd7438d85390736 0x175c46c892504e6 0x4a468887288737 0x300443581250272)) (q (w 0x1d8c45586a1131e 0xe6c17882ed05e6 0x175c32086470c92 0x2494139892106ba) (w 0x28a4024439b91b2 0x7341cd85db0dd6 0x1ae2024c8f704d6 0x15242998a990d7a)))) (q (q (q (w 0xfe44fc8c0f032a 0x2d8c40481870d1e 0x17541ae871b092a 0x26b420c863c839b) (w 0x2d8c1e083ed1a06 0xe6e132888e84d7 0x15242998bbb1cfe 0x12f40a8826b0b82)) (q (w 0x2a8c35e8d470986 0x734491864b0bf6 0x247c314835d124e 0x5441358576839b) (w 0x1acc5c984c30d7a 0x29640e686e91d3e 0x17541ae858f142a 0x365c33c41cd8c52))) (q (q (w 0x15f472345778b3e 0x309c5c285c70b86 0x12cc09c8ef48cab 0x1cfc2ce86bb1236) (w 0x23142bb89090caa 0x6540d2819b111e 0x292c7c783a91156 0x7344c7887b0f8e)) (q (w 0x17541ae87f9123a 0x1eec4ca41cd8c52 0x1a2c13384810bf2 0x18b4491879d1f56) (w 0x34743c287530c92 0x318c10887250e4e 0x6a46a4886b103e 0x299448e898f10fe))))) (q (q (q (q (w 0x3482240c91f06ba 0x34941e085330c3e 0x29640a88b630b82 0x1a32316c58f142a) (w 0x192c491875d8942 0x263c43587250c92 0x120428987170c5a 0x22ac3598b930d7a)) (q (w 0xbb417986e91d3e 0xbac51482f505e2 0xd7446c85d5039a 0x736348862911ee) (w 0x2b2c4c484f51839 0x277a240cb7d08de 0x2fa435e87250c92 0x2df4237898909ea))) (q (q (w 0x17e46e589888c5b 0x192c62a84750e4a 0x18b6377862d1246 0x31ca3c9c7f91239) (w 0x113c07983dd87ba 0x154c166852b08a6 0x4e42028bf70aaa 0x94c48d81db00ee)) (q (w 0x15dc2ce8909049e 0x66c44788c50caa 0xea44558195034a 0x1ebc4fb8a4b1f1e) (w 0x1cf443f887b0f8e 0x223a2a9c35d131e 0x350450a45778cf2 0x181a2a9c6910aa6)))) (q (q (q (w 0x11bc24b888f034a 0x223c32a88c48c0f 0x23642a987928f2f 0x215c364455386ba) (w 0x338468a87250ab2 0x242424089230c96 0x27c441d886b0c5a 0xd744e0898f18c6)) (q (w 0x24740d48a650d22 0x18b617682f50903 0x24245bd859d1f7d 0x70433c85cf0b8e) (w 0x223c40c8a851c8e 0x1c941328d1510d6 0x1b44527864b1852 0x144c38a87170d7a))) (q (q (w 0xbb417988ab0c5a 0x1bbc2a982eb1452 0x236434881cd0bb6 0x73602488f706ba) (w 0x163c2ce8fa51801 0x223c46286550aa7 0x22ac0ca81a50336 0x1f1c48e8f8f0752)) (q (w 0x9cc1ae85390ff2 0x1fd425c4539924a 0x1a6c34f87870d82 0x212c10881310272) (w 0xd7443d8b031802 0x173e2b48d248973 0x18b624a8c0f16c6 0x2c4c13289ff0359))))))) (q (q (q (q (q (q (w 0x6dc2a4888f118a 0x181c2e385c10382 0x2964289862d1246 0x12e42c78a65142a) (w 0xbc417682f31156 0x247c2e685391452 0x249413988f706ba 0x6041d441ad91b2)) (q (w 0x263c60089bd0f8e 0x1e9c4cb81888303 0x144c2bb418984e6 0x2e844558195034a) (w 0x216c4358f8f0752 0x163c50a81890f8e 0xd743fc891d0302 0x2364492827311ee))) (q (q (w 0xb3c0078a728313 0x8440988aad01ea 0x30040d487af0426 0x299448e873d1606) (w 0x2852109c27306ba 0x21ac0e0898f0cf2 0x30a41328725111e 0x1c5452786bd0c96)) (q (w 0x22ac10985130e2e 0xbc417682f30dd6 0x176c0c482eb1452 0x1240e68925035a) (w 0x23dc1ae88d9025a 0x1e5c48e404991ca 0x6540d481a50336 0x30041608ba4825b)))) (q (q (q (w 0x68409688aa835b 0x296409c8c00825b 0x9946f541cd9236 0x14e602d80088583) (w 0x15de35d8b93098d 0xb3a303cd671605 0x392429c462d83b6 0x191a29cc0c504a6)) (q (w 0x1dc6b34793844e 0x16643ddc33f0f2f 0x4e439e84930eb6 0x3c40da83b49013) (w 0xd9c4628139174a 0x2152404c80906aa 0x128240cc4cf07c6 0x292c61645098a12))) (q (q (w 0xe340ec4849945a 0x246c52c8808909b 0x1eee3dd818e92c3 0xed41db838d1461) (w 0x274a4bfc1b51b26 0x22ac0788abd1db2 0x1eec09488c512fe 0x1cf43ad87af0926)) (q (w 0x6f44d549af91b2 0x49409488c50ade 0x26bc48e87bb1357 0x1cf4249875b0e82) (w 0x270655b8740935f 0x2ce41c6820103b1 0x223c0dc83b5076e 0x272e03b807f04aa))))) (q (q (q (q (w 0x23144bf80f114e6 0x27e602488e50252 0x21524ffcbc30f75 0x1c9c21783e309ba) (w 0x169c39485a902b6 0x1e044ff4a178ac2 0x168448489f90f03 0x23940248961135e)) (q (w 0x286e2448b6293ff 0x28c60e18b851615 0x76c19f8a411579 0x29061298255041e) (w 0xb32562c1db049d 0x1edc4fd833f1efe 0x62c5d0c7790ef6 0x22ac0788a4100ee))) (q (q (w 0x26ac5248a1b1462 0x163c5328a151822 0x1244b088d913fe 0x10403349ff91ca) (w 0x7443b08027012e 0x113c3b68fab0aba 0x1f7c23b84ff0b52 0x223c3b389f71016)) (q (w 0x6e4455877d0eee 0x272c1da897f031e 0x168448e890913f2 0x231402487410b3a) (w 0x2ac43908b6a804f 0x24744bf88ab1d1a 0xed2020c87d12e6 0x2adc0208067837a)))) (q (q (q (w 0x12446c80270dd2 0xd841b283550d22 0x9e4728367118a 0x2314013806714c9) (w 0x25844ff835506ce 0x6b2020c04911ca 0x26bc2d0890913f2 0x12447288d9004e)) (q (w 0x1244728961163e 0x9c4d740678082 0x12447288091236 0x296450d8a30804f) (w 0x22ac0138a65142a 0x1cfc3778ab705f2 0x12446c804100ce 0x1d6c3dd40278d22))) (q (q (w 0x38c442640418926 0x19e0de83b51672 0x25fc1db8af113d9 0x25fc7f64097876a) (w 0x4e40e68367118a 0x2364139891b14b2 0xefc2b58d08835b 0x76c12647218b3a)) (q (w 0x274c167876180ee 0x25fc10788ab01e2 0x1ebc3ad88c50676 0x300439e81290926) (w 0x24941398a65123a 0x1dc0c5476791b2 0x28c445580f11482 0x300450a8a490e42)))))) (q (q (q (q (q (w 0x26ac19e87bd0eb2 0x23640d682730ece 0x26f20d6c8e5124a 0xec40de82eb14ca) (w 0x23144bf80f1076a 0x9cc0d6835506ce 0x6b647288d9124a 0x27b4164823d1589)) (q (w 0x1d9e1da83b705d6 0x9e02480270359 0x68c462897f1155 0x28140c947df833a) (w 0x4a45214809867e 0x239438d88c50ece 0x246a3b3c3b506aa 0x200c490859d1842))) (q (q (w 0x22044848a471822 0x3f0c046808903ee 0x23147b48097049e 0x25fc4f68245047a) (w 0x24741da871b076e 0x66444781950fbe 0x9c024897f118a 0x4e44d5891a812f)) (q (w 0x1dc7e18808909b 0x21341278255041e 0x223c4628d9f0402 0x22ac078819f032e) (w 0x1f7c48e88e5012e 0x1241da8355076e 0x1d9a04bc027032a 0x60c4de476792fe)))) (q (q (q (w 0x3dac3d487b7067a 0x2494139876701e2 0xedc1aa82eb012e 0x23640138195076a) (w 0x264a013c04911ca 0x299448e84850ac2 0x24747468f408093 0x60e2ab891a812f)) (q (w 0x29943748e8d16d5 0x25863748a289013 0x3c41798a191f1d 0x2ab24d5c8d91156) (w 0x3cc17882ed04b2 0x1f1c0c683a90756 0x265c03d80790eb2 0xd7419e8b650f7a))) (q (q (w 0x4e4757891a935f 0x195444789af024a 0x27b607a87429397 0xbb403b874b14e6) (w 0x1fe4303825f04b2 0x4d4098835d18c6 0x2994447891d135e 0x29ca303c8d904d2)) (q (w 0x1d2c3a180f500f6 0x1fe412f825905da 0x181a12cc35d18c6 0x239401381b70366) (w 0xd744d54607832a 0x27fe2ca8a1693f3 0x248c39385491cd9 0x99435e86d10b1e))))) (q (q (q (q (w 0x144c4478715135e 0x1ba44ff891d0382 0xbac51482f505da 0x1f1c43583a90756) (w 0x1ef44cb877513e2 0x181c4628129067a 0x9a446c819513f2 0x1a4447b835d004e)) (q (w 0x3474133460791ca 0x964240879d123e 0x4c409a87630f0a 0x28a417a82f105da) (w 0x2c0c3fc8c01045e 0x23dc1ae88d918c6 0x9a42ca85a50d22 0x2e1212cc8e5004e))) (q (q (w 0x171450a84818912 0x16742b789cb0b86 0x1c542a48bf2935f 0x28a437485130b86) (w 0x1f1c43583a905d6 0x2314094833d132e 0x96448e89af0b3a 0x9c13488d9039a)) (q (w 0x181c47288f706ba 0x4b42a9891c84b3 0x9c13482590352 0x27e447288f706ba) (w 0x23dc013826911ca 0x84e109876284b3 0x1c641fe81c10075 0x84c289811f023a)))) (q (q (q (w 0x31c06081d5055a 0x28a417882ed000a 0xa5c14889ab05d6 0x236412c89250312) (w 0x23dc1ae802704d2 0xf8c3ea418991ca 0xfc26e80b3001a 0x169c2d487270862)) (q (w 0x5740ad818f031a 0x1dd43ac89f110d6 0x158419e87bd132e 0x2ce2ca83670252) (w 0x23644de82f91381 0x25fc07888ab0b2a 0x1fc48442138d22 0x3c40e68a730b42))) (q (q (w 0x23142ca821312fe 0x9a40c487df0166 0x26f2109c8e5004e 0x23640dc83b705d6) (w 0x1ec0988aac84b3 0x29cc5d282f70086 0x84c1b28361137a 0x165446c8259111e)) (q (w 0x23144bf80f11156 0x9c13487df0166 0x1f7c0d6818911ca 0x1fdc0c640b38312) (w 0x32c7574213909a 0xe24109828f14b2 0x6f407883b506aa 0x9c13488e512fe)))))))))) (q (q (q (w 0x966059891d0312 0xed41548af1073d 0x63c07880770386 0x24740c4871b0426) (w 0xcf43de87590166 0x96446283670252 0x84e013826911ca 0x28c445580f1192d)) (q (w 0x30443a08a1b156e 0x84c2c78a1514b2 0x4a419e87b913f6 0x1a4412c88c506ce) (w 0x9c13488e511b2 0x6b4059891d0312 0x3c416541ad8312 0x96646c897f0427))) (q (w 0x23140cb87671155 0xcf43dc89fb04b2 0xedc1aa82eb109a 0x24740d68195076a) (w 0x9a447288d90166 0x13c189004e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(19,12483739773),(28,574464631308560197743736389766),(32,15975303739186753044506),(36,8264704357099855126545),(48,8670879526440144044171),(49,15717511525130361974661126),(50,703177750965524787600633831443),(51,136904298733725),(62,100949106390483070995275783),(66,554664543257907527324541607961),(75,41210611505453956263145512694161080337),(84,936862531678470280),(94,534854176828936409132123234440),(105,13651113095330943262770),(107,9003024521244875137083),(110,8117409665079062012051),(120,12215058455),(130,450656117724198283729441128474),(150,14898700321),(151,104575551798932480008347677),(161,120407060603014),(165,104580754298736798786658363),(167,119859250954395),(168,123709286916303),(184,121508719665298),(192,28412155107921784841101362),(193,119855156797469),(195,8892366595151250424010),(211,123158188392481),(213,19647221532257293988732950),(216,130307631538349),(230,119850794442802),(232,222104838832168),(240,886453928640694981299144146984),(241,3763370002409312280582),(265,11437801064398745690162),(266,2140020494574620327942),(280,2250764014361141116938),(309,569519521534914840338909225106),(315,207996898847108949220239237138),(319,9076626847213997572243),(326,1099011912359174291),(330,74357866968202067710476454),(335,63145794036037720617211347521329856569),(336,386576056749472643801173466243810168381466),(352,13577312602188029632529),(381,11806208973589042167833),(405,1116998273120780440),(407,1116994424628682904),(461,79172421034033),(462,9335151509361906786461),(465,4482907727742652789666625343586336),(476,216059672625224),(485,3763514135191721926662),(490,8892375605099619737734),(494,34457485285864619077328914),(499,1359887),(513,27506161805062804009533446),(521,810740302440702093),(531,1630361895557636173),(576,1013429227197423769),(581,139104932995265),(582,116562259992721),(585,3547423),(592,132506252378321),(596,8486484121854260568154),(598,1080987069898670224),(599,8265100726655300206736),(600,1080987070167130256),(604,20771520176192521014153328766229037096),(620,309514329740854961844758249501),(642,3542175728703659114520),(644,9187573055923462873297),(653,136354476007576),(655,8302034753246746378385),(657,3505300254404993679378),(658,567652471836953652352421959925243681923154),(668,10403111054),(691,37480131907821365445066780),(696,9335052420825128337562),(699,9076892583233995554962),(708,76472823227382396752560284),(716,1288079525166710798),(743,75264524615085621021106380),(744,3383502),(750,777458383419313630123598905384),(757,136355079839911),(768,36573880323514957748928556),(770,37783396483989687744757812),(772,33853797224871843798024232),(787,74962477695182193261084838),(789,7708172398800109287982643586490397),(790,1396207697397170198),(791,4462672365603666491729591350550578),(798,113809252540554),(802,132506923581613),(810,8302034720258042044561),(828,1013428677307007121),(830,299615645240557876847273508896),(836,9335174031210683580598),(848,15772246111),(852,134704335896755),(869,4192975679358904340354670985716179862699778080),(880,9150688575525389566132),(893,309521583406480150503839203360),(894,8356652372349728772538716756770848),(899,1044962122311188615),(912,1089994819580321997),(926,3539038),(929,213856219643910),(930,8486502186836680622214),(931,11342561415),(932,218254266155014),(933,213308745809960),(934,34456525915544702910005266),(935,222652312666118),(936,224851335921670),(937,224853617901608),(938,1896046233139953702),(939,3023169),(940,3514655),(941,3547451),(942,132506990682324),(943,3318025),(944,11408826383),(948,544999333566332984),(949,3186967),(950,1824026575072108616),(952,3318043),(953,3416349),(954,3514653),(955,3383583),(959,9187573042176412975271),(960,423371354281345050),(961,216057524879400),(962,218256548134952),(963,220455571390504),(964,3187015),(965,3186983),(966,16309272759),(967,174276083023912),(969,129207784521867),(970,916110692163142766871758602312),(971,352271),(973,3350827),(975,3186995),(976,14757656497436332810258),(977,168776242905094),(978,3350835),(979,3383607),(981,1080977166776803345),(983,3547447),(984,36269877760486248263516184),(985,3350841),(986,3449203),(987,3416379),(989,94911228800729906359304218),(991,14020088512500852293692),(993,122059683872903),(994,3394610777814538125334),(1000,3547457),(1001,1657439569421631592),(1002,3099395317538511470598),(1003,3318099),(1004,3318105),(1005,222656742391880),(1006,224306009833544),(1007,12952805409),(1008,3099404326940413845510),(1009,179771359182854),(1010,3187019),(1012,3383631),(1013,4169319985712998858769),(1014,3514703),(1017,114852565094406983399596124),(1019,1292566082363998234),(1020,53330676514872),(1022,623996742093032377856596467912),(1023,3383643),(1024,2842911),(1025,3514715),(1027,1085496717980950733),(1028,74660135487713060305207328),(1033,309517654397566402960564912160),(1034,16174096465),(1036,297140974714973508686932705332),(1037,3383655),(1038,3449191),(1039,3481959),(1041,309521584070648513799190675530),(1043,3023211),(1044,3416427),(1046,3481963),(1049,33853944816841031007174696),(1050,33853944816845430664527916),(1052,113643491678315715876069425),(1056,4612194984015461744688),(1057,309521584107542002496432750657),(1058,93547067322754070429703694067033260066164569752870944),(1060,69290999354743899089812306016181125146),(1061,3416435),(1062,123708010618907),(1063,127008761438343),(1066,36272091640008665385730100),(1068,11806208973589243494429),(1071,1896081971361808440),(1072,2842718),(1075,481935743771099215),(1076,9076897096180008960212),(1078,3121246),(1079,1103504516803125429),(1081,1121531562716233817),(1083,423374103127654432),(1084,3383667),(1085,3407966),(1086,3440734),(1087,3473502),(1088,3506270),(1089,2629726),(1098,8855473062466563088465),(1101,9298248963432396005392),(1110,9150566928848098377817),(1116,1116976274834137143),(1135,9150404751430072582169),(1136,851266649557827642),(1145,2535588435190149232549219231301664),(1162,9298248997517256466510),(1199,119311240405196),(1200,1112522711509680185),(1201,2629919),(1202,1842040971433844776),(1203,9150621011627119288416),(1204,9150621011629736509529),(1205,15906218150),(1206,9150666047626010296409),(1207,1288079525166710806),(1208,28412155089901337406783502),(1209,3449209),(1210,3088705),(1211,1445722008624889912),(1212,36574286196933771651579960),(1213,11806425149669892161553),(1214,2454458792543969969653970137989145),(1215,12953297049),(1216,299616551934922590019721297952),(1217,2454451367624149564049094705676313),(1218,299616551934922587820161171488),(1219,1585320401054597152),(1220,1585320401054597185),(1221,13872496542763753201752),(1222,3579064711049474424854),(1223,3383390),(1224,544999332895195192),(1225,436900847076114464),(1226,436900846807679008),(1227,3383611),(1228,6936818046562217599110),(1229,36573843362462369485094960),(1230,4243233078744483151910),(1231,1107986125593845910),(1232,61146779975912190514195079843765682216),(1233,4464634545523806421080),(1234,1855549574715605048),(1235,1058466873409683663),(1236,74962477695182193261347014),(1238,8191331766408306016398),(1240,61147003124512628533347499552801423432),(1241,37480722275684918531293224),(1242,129205166981262),(1243,103366643630123),(1244,1094478076094898346),(1245,8855419025868775497821),(1246,423369154989801494),(1247,1107986675684237335),(1249,12322934001327489499150),(1250,1094477525801844870),(1251,34456378341592113233592338),(1252,11437526296992653131814),(1254,1135043461982617785),(1255,15839617163),(1256,132506923147403),(1257,1288082823433101326),(1258,76171182131347188388020378),(1259,139104596893867),(1260,4612194984015730294826),(1261,8154325639884241059904),(1262,9335137998015416770772),(1263,136905372827879),(1264,1108013067185963191),(1265,9335174032860487762098),(1266,28412155107915735916265486),(1267,106115288629401),(1268,8892344075504450134176),(1269,1139513522008596634),(1270,1751930493160538122),(1271,55314591967526261657600136),(1272,3514721),(1273,76171255940846431783051471),(1274,9076626847211648573578),(1275,3481935),(1277,3449143),(1278,10588867999156358742048),(1280,29319845736440270149648410),(1281,2842939),(1283,102814874558598),(1284,1013431426891784399),(1285,1139534415280070816),(1286,1139534414675706009),(1287,139103322218696),(1288,15503646890),(1289,14631419999),(1290,1687647),(1293,1035951624051876045),(1294,1414228693312036890),(1295,1292563883072208918),(1296,9298249016216605442143),(1297,626472622208433566263493066932),(1298,100065961238662),(1299,139101174341792),(1300,136352328237113),(1301,139103053766856),(1302,3416445),(1303,213310893555784),(1304,74659471382438652375736473),(1305,1139547611231617208),(1306,76473745677193116753789081),(1307,103366643826827),(1308,240188780772721979183956623392),(1309,102815814008966),(1310,15772115110),(1311,129758144315579),(1312,611585298487449206597345288214),(1314,1139547611231699122),(1315,1094504467595583658),(1316,16510623951),(1317,3416411),(1318,1139547611231748312),(1319,136904834941030),(1320,1108018014988058793),(1321,1139516820677787808),(1322,123708011643033),(1323,123708011634841),(1324,1785951),(1325,990912328639307915),(1326,127558852591799),(1327,127005875323022),(1328,1085491219147366566),(1329,121508115734677),(1330,1835103),(1331,8634085096041432768608),(1332,116560246309013),(1333,12550545547),(1334,13893066891),(1335,1117025214578606248),(1336,12282306702),(1337,51679194169358),(1338,9076640358562769608851),(1339,132505715474633),(1340,16175014089),(1341,3481969),(1342,1135030266030686301),(1343,8892371093803075444872),(1344,129206173802669),(1345,1135039063399211180),(1346,3383659),(1347,10469515297),(1348,309521583996834513706558292024),(1349,8523395675534191083655),(1350,70730351783723065270190218),(1351,770203506942501000),(1352,1135039612953886892),(1353,9298244509315087302825),(1354,1116998273120780461),(1355,70730351788228314701971594),(1356,37783211921949166198521888),(1357,37782916841616125345742908),(1358,1670897591410032720),(1359,16576823398),(1360,102816753819802),(1361,37783396497499936803749944),(1362,20771641845890132659246330660511875104),(1363,1445688469694595098),(1364,19647221536767490887229466),(1365,1135043461982617789),(1366,1918659564040838266886),(1367,1693481561117065272),(1369,16576872550),(1370,16712130674),(1371,16576872562),(1372,16577388658),(1373,16576823350),(1374,93700863977448790693191702),(1375,37783101309053563100954672),(1376,1441255788969918496),(1377,124526259304315772796862496),(1378,1392679),(1379,76169447916704787735085212),(1380,9298028310144627318940),(1381,132505379938511),(1382,129207784136843),(1383,8670969634171181908110),(1384,129207784038539),(1385,13872496541113814548536),(1386,1139543212648317098),(1387,61484137663793644405439341881795108962),(1388,136902151209129),(1389,15772115086),(1390,6490997537323797552339409535696928),(1391,1139544862318485724),(1392,1139543212782157992),(1393,16712130787),(1394,16577749175),(1395,1117027414004408500),(1396,19647258425752038678929430),(1397,139102986403957),(1398,8191345281055680061587),(1399,15906218126),(1400,12684992654),(1401,139102986281102),(1402,91269868142731),(1403,11585073225236054728730),(1404,139100838338669),(1405,134706416476306),(1406,106115490046121),(1407,135797739970659),(1408,139102986403949),(1409,4612109392530448465962),(1410,2535600816102142037683230346780724),(1411,4549852974632901875234301402582292941962420256),(1412,8929205985121787617370),(1413,9113705002739697311904),(1414,8892344075504718643407),(1415,1139544860908855483),(1416,8486398591398652985478),(1417,14020088508102268911676),(1418,9150449786876590481433),(1419,13577366650333239574576),(1420,1013431426891849928),(1421,121510599164104),(1422,423371354281426970),(1423,2015327),(1424,132506990682319),(1425,136904298930380),(1426,1116998273120706712),(1427,71333707672649395509747776),(1428,76171514222288910174322900),(1429,7084401006900636123292),(1430,123709890977992),(1431,8634112159971199967296),(1432,75264709168105197135397064),(1433,1693488158186733624),(1434,1914089222441615402),(1435,1085491219147604166),(1436,12953493664),(1437,1855551773201891388),(1438,136355885326525),(1439,128107333427404),(1440,69955613352619129058611967535671074854),(1441,1121531562649469097),(1442,9150598492535645274264),(1443,1094477526070542490),(1444,1013431976714641568),(1445,1139543212648243404),(1446,119857236893723),(1447,119310837670039),(1448,106389641527148872540094481),(1449,34156139369260888915304480),(1450,1094477526070509718),(1451,1058466322915647686),(1452,1139544861244612796),(1453,1121531563521802409),(1454,29319919527920161259733014),(1455,851278746333962378),(1456,1094498968359362743),(1457,1035948324778795213),(1458,309513421976448481960178884622),(1459,8302034753246612430993),(1460,4612231017210527285304),(1461,436900847076180000),(1462,423388948615282714),(1463,1950089428668399638),(1464,1108012515953549478),(1465,1292566082363932698),(1466,70730351792736862400528588),(1467,28411823044005510519111694),(1468,11806479192865420607517),(1469,13356005721448725102666),(1470,136905372786896),(1471,869297544769020057),(1472,4612194984016132948048),(1473,1121530463204991160),(1474,123709622419609),(1475,1013431426220679325),(1476,113647919311233919278915609),(1477,12765628834750780792861),(1478,1085497816552898733),(1479,1085495068109471917),(1480,134702725243050),(1481,1108019114164265138),(1482,10551960980964577091606),(1483,62871522074282909435568268),(1484,12765709902292852490266),(1485,999913480378343563),(1486,9076897096180008706231),(1487,13577312604388663763017),(1488,86742641432381656462999574),(1489,423381800648753166),(1490,51679194202134),(1491,423381797829787665),(1492,13577312604388730871887),(1493,8966176068551893532811),(1494,106389936675054051289276448),(1495,995348850271780896),(1496,4381495706021261461097490666356870),(1497,4612122919274195189789),(1498,563013732344250460),(1499,4612208495364301111387),(1500,563003285842886688),(1502,1139534414675976345),(1504,8302034751047790174353),(1506,423370803921633306),(1507,129205167079578),(1508,436899747295928345),(1509,999913480378728583),(1510,70730351783723615630491846),(1511,1121530463808970936),(1512,1013416031648415897),(1514,69520909405732027682111622),(1515,1067476821644869837),(1516,13208413754460270772294),(1517,9076748444953826705555),(1518,1121523315976634537),(1519,9187586567821520724149),(1520,8966176093294126809288),(1521,9076843046387410649288),(1523,609139949910719279037230235802),(1524,1121530463808970968),(1525,1139547611231781084),(1527,1080992019110232231),(1528,5111783788617652277633343510970535),(1529,1711502556964552764),(1530,1121529911972389045),(1531,1558296054712582203),(1532,1002839634519400223954340274252),(1533,11806208974138999283737),(1534,599230082477696399194557923467),(1535,8707921672962785788108),(1536,423371354281492506),(1537,626471413208890032881827225804),(1538,1139544312227045589),(1539,995348850271715360),(1540,1013431976244936864),(1541,16175169641),(1542,106390084249006641569333277),(1543,1085491220020134095),(1544,16309346526),(1545,1288072926284955665),(1546,11806208971389683367961),(1547,1107986675685277831),(1548,9335151511563212128460),(1549,8214675505124536059497904257761312),(1551,106114483224733),(1552,12765709907790410670109),(1553,119860996235415),(1554,9076838516946373910663),(1557,4464535439940503601184),(1559,74357535129494363737350322),(1560,1139540462862344379),(1561,133606166765787),(1562,999920078253408339),(1563,34759974995184208725999622),(1564,1589806406616678432),(1565,16711999710),(1566,423374103127719968),(1567,16174940269),(1568,1080994218401956011),(1569,76171182131347190535807180),(1570,1657454962584387664),(1571,11409776786),(1572,851232010982064160),(1573,76473450479738995181469900),(1574,15503966391),(1575,423381797829820433),(1576,1013431972687224913),(1577,37783101318056363772248104),(1579,76473745650166570851860680),(1580,1107986675685204118),(1581,9335174027361318961352),(1582,999920078252826699),(1583,75264709154589450182443208),(1584,132506923630765),(1585,4612109392530448449568),(1586,34155991687204313848217632),(1587,1139543212648267957),(1588,9335169527061367455956),(1589,103366642786331),(1590,544757697290793403921059741836),(1591,12323069107667110322250),(1592,8707921672962987213006),(1593,4206235996809310306322),(1594,139103053611165),(1595,136354476007629),(1596,9335169527061367455961),(1597,113652604392412726822567977),(1598,8670969634721742938251),(1599,1819482840048697383),(1600,12766097210211606159386),(1601,16175169737),(1602,9335160520411197120690),(1603,1012735900909727103666564030482),(1604,1067481768373346442),(1605,6775141880085588885621298107613254),(1606,1108012517094400166),(1607,76473524199153047258488986),(1608,1089975025887764626),(1609,29319919527915763213221910),(1612,846779545692643467),(1613,1855518784363036704),(1614,8929224051753676865738),(1615,1090000317541212365),(1616,8892344075504718610592),(1617,96718677800186443045756969),(1619,15503310983),(1620,1058449279075852442),(1621,1085494518890528969),(1622,999920078253408331),(1623,73148756843296081651073229),(1624,9335169527061703000269),(1625,579423041886100374585972310154),(1626,599233709365916789913710870732),(1627,1094477526137757862),(1628,36272091640008663774887976),(1629,3910907925650737283078),(1630,136902151209143),(1631,74357866968201516813566098),(1632,53174170760528191564583172153333481504),(1633,1121528814004502732),(1635,9076843046387410739406),(1636,136903761952921),(1637,14832836817),(1638,76171514222288910778302665),(1639,8302025745494380331161),(1640,8966117539901095518355),(1641,11806479192865622065184),(1642,1139547610493149365),(1643,1837519780828512328),(1644,9335169527061300076717),(1645,1139547609687875765),(1646,8929070911221921120426),(1647,76171514222288909100523721),(1648,309519165554840921245154156576),(1649,522480785271013458),(1650,9076640358011872919699),(1651,1121529912375042229),(1652,842273747780214938),(1653,9076892583234062663827),(1654,139104597278893),(1655,10551960978765352484889),(1656,986402131404865678),(1657,1094478076094898330),(1658,9187586567820447015093),(1659,1139544862318100653),(1660,76473745663681217957617864),(1661,106115422945453),(1662,599234011597371693571340099786),(1663,623997044508986251298278408364),(1664,1121531559494459497),(1665,8486502192334641946826),(1666,1058466323519676623),(1667,9335174030111306096793),(1669,25390246441294180282368039),(1670,76473745677191467822153941),(1671,1139544861915447469),(1673,8929224051753676824781),(1674,1842034374364004401),(1675,1139516821147631786),(1676,34456489031063754745643026),(1677,121510599155912),(1679,517249969341432040698140380590894528208968),(1680,72544146395566073112510632),(1681,8966117539350199099539),(1683,15717917421066073294323718),(1684,1094477525197996179),(1685,544992735825428536),(1686,1112516115446710407),(1687,1121523315305160857),(1688,16510574799),(1689,941305654743334944),(1690,130306356682952),(1691,1751910151792746502),(1692,626472622208523650349258932396),(1693,8965964399367460831366),(1694,309518863655440921164094332970),(1695,579423041812304392191592726729),(1696,133606166765775),(1697,544755279439118145865691332752),(1698,28411823044005510519136270),(1701,76473745654662473696542925),(1702,133055135768755),(1703,1121520016837714127),(1704,9187586561223779950761),(1705,1135041812513890484),(1706,623997044508990752148120076468),(1707,16711925943),(1708,1630397080600928354),(1709,15771746443),(1710,1121523865061097655),(1711,116009685147786),(1712,103366643630219),(1714,14020088505352482938909),(1715,1163307),(1716,224854087524358),(1717,11806479223652350337056),(1718,114859759342597481028821024),(1719,13892927633),(1720,222657211752454),(1721,123709890822301),(1722,842272647530389658),(1723,135805324288170),(1724,1108019114164297941),(1725,15637758121),(1726,11141259399),(1727,132506721820814),(1728,999912930287337611),(1729,119861331779730),(1730,73148683056319786812907727),(1731,999920078253801619),(1732,1053944578930163850),(1733,1112509519048122522),(1734,614092919657974896442501152946),(1735,8670987648019868377226),(1736,106114214789273),(1737,106115020071065),(1738,1094478076094660755),(1740,8117414157133615882380),(1741,869295895300276381),(1742,13892894865),(1743,106115557032093),(1744,1049465169229701254),(1745,1121529913046163637),(1746,15503540393),(1747,103366643761299),(1748,132505983910093),(1749,544755278406032920444406988938),(1750,1288079523354746894),(1751,1117028513717313716),(1752,9335052420824927109274),(1753,623996742093032377857200488651),(1754,8892330556458291241158),(1755,1117025214578606253),(1756,98416425255046),(1757,74357904041848494076903570),(1758,139103053766684),(1759,127005942538390),(1760,801725404456427581),(1761,1612398074918617126),(1762,76473561110659443088392348),(1763,13651113095330943262802),(1764,129206173646957),(1766,1612416766616289318),(1767,11437499272096421175334),(1768,103366643785883),(1769,1108012517093924999),(1770,13872514559911175979064),(1771,133055739748498),(1772,83571004416057),(1773,1085489569880154254),(1774,1121517267387154527),(1775,128108541304966),(1776,14020088509751939129404),(1777,57128607994349596349423751),(1778,126458401448070),(1779,12617998509),(1780,129207784546474),(1782,1004403333560213654),(1783,12617998506),(1784,76473487157030168680571050),(1785,9335169527061367193780),(1786,102816418193576),(1787,1107986125593714823),(1788,76171477328801312108126386),(1789,5903647236803349512281),(1790,102816283992218),(1791,8191340768108727459987),(1792,1040455772025577638),(1793,9076838540037661704326),(1794,102816753819818),(1795,12416532649),(1796,121510666330258),(1797,1139547061341700269),(1798,102815948292238),(1799,101716235460750),(1800,1135026963334570077),(1801,132506722246868),(1802,8264979100320718872634),(1803,139104396075240),(1804,1053944578930204827),(1805,136902151184556),(1806,1139547611231781052),(1807,51989713904173907562283144),(1808,869297544769216672),(1809,9335151511563211866284),(1810,9335133471323024957600),(1811,129207784521915),(1812,614092919658015431038170742962),(1813,102816753746090),(1814,869298644482203818),(1815,1135028616763613340),(1816,136902151053472),(1817,1053963822531436699),(1818,9335133493863080468661),(1819,1013431972687224921),(1820,10469466139),(1821,9298244508215709892779),(1822,9298244508215709892774),(1823,121510196109458),(1824,1013432525933666450),(1825,11342585991),(1826,93469830946951),(1827,123709286916241),(1828,1237127),(1829,12013723786),(1830,1004403884255658122),(1831,1139540462124204220),(1832,72846451637424582888325267),(1833,75264709168105197135134887),(1834,12987016787981905813536),(1835,128655344214185),(1836,13577348635934797389872),(1837,139101174456504),(1838,132506655137993),(1839,128108608643242),(1840,481935193277063182),(1841,70730462473201304657838284),(1842,1392655),(1843,1139547610761617589),(1844,941305654743367712),(1845,1139547607875936425),(1846,8892344075504718643412),(1847,1121523865061089449),(1848,104576031423286146071388186),(1849,1085484072456257681),(1850,8191345281055680061597),(1851,9187586567822125097129),(1853,139104060145757),(1854,1058466322915647630),(1856,3579091724402445123609),(1857,1117024664621293736),(1858,9150670554526656077992),(1859,123155503849561),(1860,106115154387104),(1861,1080981022584717456),(1862,136354475475033),(1863,9298212923638247186507),(1864,139101174431917),(1865,1360011),(1866,1117025211424104621),(1867,1067447679351627914),(1868,8892344075503443116185),(1869,15637749902),(1870,70730351783723065471516810),(1872,1135044011470176425),(1873,1121520015226929305),(1874,842270998061596815),(1875,1053967119455453351),(1876,846779544618852486),(1877,134705946517685),(1878,111230510303786039700488240),(1879,1013430323420307610),(1880,65288783476248604570755208),(1881,1139545409590984885),(1882,75263159357832243644145800),(1883,106114214731921),(1884,76171477328801312108085426),(1885,102265051635847),(1886,1058469622188728465),(1887,130304678666410),(1888,13208386729564038815782),(1889,9150454358654328348824),(1890,139101174431925),(1891,139101174423733),(1892,1139516820879147176),(1893,9298086833846011830353),(1894,7600761199081552486428),(1895,130307832889510),(1896,106115490046133),(1897,869298094457847976),(1898,106115288719532),(1899,623996742093045890855977975976),(1900,319503),(1902,981899631557959818),(1903,1117025214578221223),(1904,75264709163601594420748469),(1905,10403070091),(1906,9298276032309361516649),(1907,8043428987816261165072),(1908,122058207322279),(1909,9187586561771723751605),(1911,9298240006267967209642),(1912,9150675058121249792105),(1913,8671005664617467854987),(1915,138546586230899),(1916,138554706436213),(1917,13355924648408021327914),(1918,15772123323),(1919,981870491076845706),(1920,15772000422),(1921,1013430877135913114),(1922,8892272009660383592600),(1923,1067447680156934282),(1924,9150634521332865949838),(1925,846779546229514387),(1926,106115557187752),(1927,828762948696875158),(1928,8892393622247847878799),(1929,846779546229465235),(1930,623996742277540348789905629367),(1931,1139543211641372845),(1932,76473708765689468830515373),(1933,1067456478330634413),(1934,1139540463198101692),(1935,129758144512187),(1936,842273747646120104),(1937,9298249016208954138736),(1938,8043694750228364476572),(1939,8486515703133456908449),(1940,135803579220103),(1941,13872496542763753201720),(1942,986403781008244890),(1943,8191345281055143190685),(1944,122053844623459),(1945,1099011913835569335),(1946,6899906535768945041562),(1947,9076892561791237152903),(1948,74355837817346209910939783),(1949,34155253799430815851380785),(1950,995412080042664082),(1951,76472860120873839417770122),(1953,9335174032859011391672),(1954,1107986675684991111),(1955,1121531561172869304),(1956,9298262511619103187123),(1957,102816283992203),(1958,9076640358562769748115),(1959,9076626847213796155539),(1960,1058470169796722827),(1961,1040454121818611890),(1962,127005942538418),(1963,8523238036351483216022),(1964,4612231017210527318076),(1965,4990074455159214701362999068164122),(1966,1139544861982597307),(1968,132506722246863),(1969,71032730772026571004960902),(1970,120409073991835),(1971,129208119943337),(1972,123708011520153),(1973,11437499272096421175318),(1974,7711666852854114631814),(1975,136901614297260),(1976,1139513522210095258),(1977,136904701649103),(1978,309521583996775960863014658108),(1979,103366643785875),(1980,11409891463),(1981,86446239585475346231984142),(1982,1053944578930172039),(1983,352295),(1984,1139547611231748280),(1985,9187577554573475643545),(1986,8265123242997524987979),(1987,1085484072456224913),(1988,1139516820946329760),(1989,132506722099345),(1990,10551960980966120595481),(1991,1441187618913443865),(1992,94911671576630870917136428),(1993,2454458798891384118629211058929719),(1994,927774512546988061),(1995,941344690694856838),(1996,1013431426757140633),(1997,1013431426757107740),(1998,123708011675793),(1999,101717107957930),(2000,136901614207129),(2001,37783101309054662545375249),(2002,14630215707),(2003,1058470171944239243),(2004,1094475326778867880),(2005,1837537373954220104),(2006,96723216019022082289926176),(2007,13872496542762075299913),(2008,846779546430816403),(2009,100617394946215),(2010,842259452384067718),(2011,9076838540038064668838),(2012,1094495120135913672),(2014,8966117539901095764115),(2016,8376934781953601821891652508549160),(2017,9731956831),(2018,4594389092932455556902313914623850369807425568),(2019,1837514832891961416),(2020,106113677860892),(2021,13892927627),(2022,9076838540037661704335),(2023,8191291231262544642186),(2024,85770296369245),(2025,940892767501396916500603691105),(2027,13892894855),(2028,113809252540550),(2030,12282085511),(2031,123709890977820),(2032,1116998272918757436),(2033,1751932692452229126),(2034,75264709163598848795771052),(2037,557128634059094674256763715724),(2040,9187586568371209437337),(2042,71032472085223839313362976),(2043,71028561303420969314615328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce15482a70761 0x6261c9839503b1 0x9947c0861b1245 0xea41d582eb1452) (w 0x184470b41ad91ee 0x3874683892284b3 0x99436786e90e2a 0xea41d582eb1452)) (q (w 0x320c63a42f791ee 0x17da1b0c6690e72 0x39ea1b2c25508c6 0x27c434185a90c92) (w 0x10c63e687cf14f6 0x387439b84431991 0x28a436786e90e2a 0x121421883ad05d6))) (q (q (w 0x62444181ac89bb 0x6b6013892906aa 0xbda2a9c2eb0ff1 0x304c48446079106) (w 0x1a3c4e48acb066e 0x764767861d03b6 0x124c3d789270782 0x1b5436b86670cb6)) (q (w 0x1cdc39c873d0d9e 0x9c49488d911ca 0x304453f85a28ec7 0x75415d81f7022a) (w 0x1ae4611811e822b 0x76475380351cae 0x196c7678f7d022a 0x5a453c8c830e56)))) (q (q (q (w 0x1d8c2bc858518ea 0x9c49483610c0e 0x6cc44781ad11ee 0x137208ac1b714ca) (w 0x6b408a892304ca 0x6cc532891d111e 0x9c49488f7036e 0x5a664086b4822b)) (q (w 0x6b61fe83f70d1d 0x127c0908e490125 0x2b2c25083c10a2e 0x3a6c10586d51d26) (w 0x1ccc5f58209040a 0x1376346868b1906 0x1fe448e8b850b85 0x1acc522873f1452))) (q (q (w 0x199c32d8ecf1d4e 0x24a447b84dd0e5a 0x320a26ec355004e 0xe4c26e8c750e62) (w 0x9c4948189072a 0x3a4c2e9822a89bb 0x2a7c6d281e90be2 0x1c042fc85fb123e)) (q (w 0x28a41d487cb12e6 0x1ccc5f586bd124e 0x23dc34880271252 0x8143308ece8be3) (w 0xc945ad8f811992 0x28342e846078dd2 0x3f841d4891d0f8e 0x17c439686071452))))) (q (q (q (q (w 0x24a40c4839506aa 0x45426e8923004e 0x1094639439591ee 0x2fdc2d385a9099e) (w 0x9c440288170a4e 0x247409c81cd0082 0x160c48d8a5907b6 0xe542a4857918ea)) (q (w 0x24a446c88e506aa 0x3fa0e6c691004e 0x3df4090812301b2 0x3b3c72b8a79006a) (w 0x199c32d83c103b2 0x1cdc39c86d50dae 0xe56013892906c2 0x183c2d18acb0d1d))) (q (q (w 0x39a434744dd9822 0x3b3c7be84dd1b42 0x2964641891d0cb6 0x15e42c28c750b06) (w 0x24a41b083950a92 0x36646234361804e 0x1376120824702f6 0x2a7c0f485d31919)) (q (w 0x1da22c2c691123e 0x19841e085850bf6 0x289409045d194ca 0x31dc7be820302f6) (w 0x19c472b8ecf088e 0x13740ec86d50ba2 0x1ce435e86cf124e 0x24a439b86d71246)))) (q (q (q (w 0x11bc4bc45d1804e 0x2e142c285c90bf6 0x17c632486610782 0x10fc4c884f50b91) (w 0x283450a85f10ce2 0x13740ec86d50ba2 0x1ce435e86cf124e 0x24a439b86d71246)) (q (w 0x1cdc3678a29004e 0x3cea26ec0271252 0x264c27b835708f6 0x1af44c88c2b0ff2) (w 0x387439a89271452 0x1f722e8c8f711b2 0x2dac68a847b09ee 0xc744938c2b1326))) (q (q (w 0x236414c80e10576 0x5a652581688be3 0x16640fb87790dde 0x94c12780770036) (w 0x1d8e09c81d913ae 0x263c2fd87c71f89 0x249c51485851856 0x1d8c0e986070ce2)) (q (w 0x24742e8872b0be2 0x160c48d8a5907b6 0x15242bc8c750b0e 0x7341b0892309ba) (w 0x24a446c88e5022a 0x45634888f7004e 0x1e020e6c8011715 0x1616094836186b6)))))) (q (q (q (q (q (w 0x23dc53288e5118a 0x4a41b088f68b0f 0x1d721b0c8e5118a 0x2c322e8c6d50e5a) (w 0x199c2c78a15170a 0x24a42e8873306c2 0x16f434645f1804e 0x24a42c385f10e62)) (q (w 0x29942c245f1804e 0x161a2c2c8f7118a 0xf8c2824607822a 0x1a0434284d7085e) (w 0x17ec51487011336 0x292448f86e9156e 0x29ec60989091a82 0x1f2c3e6877712e6))) (q (q (w 0x223c13283ab0f8e 0x248c30385a50382 0x4a408086910be2 0x23dc08a88c506b6) (w 0x320c51544d791ca 0x17c633181d88a0b 0x2994303c1290f01 0x1d9e00d8da08ec7)) (q (w 0x1a34784865b1d9e 0x167c24a86e90d1e 0xbda3b4cd411492 0x242460987770f8e) (w 0x223c01389290ed2 0x2be434047698382 0x2adc2fd8a290e02 0x3504524891f0dd2)))) (q (q (q (w 0x25cc53d8c131212 0x1f1c3e587cd0eee 0x1da4491826505ee 0x135c2c281c1111e) (w 0xd6c01389290d22 0x454462812911ee 0x14b435a42f791ca 0x283450a836089af)) (q (w 0x45401389290b0e 0x2994624411585ee 0x3a344c842f791ee 0x299435e86cf124e) (w 0x20240b4877886c3 0x15e448d813912de 0xbdc1b087370a92 0x24a44728a65123a))) (q (q (w 0x22ac17980f1004e 0x9520b4c8d911ee 0x263c50a8e930c7a 0x167466882cd03b6) (w 0x1ddc3d3896f1236 0xbcc07883a90f8e 0xd5417bc8d91156 0x9c494858311ca)) (q (w 0x2e9419b89bc8a5b 0x54413585c0866f 0x285452c8c1119a2 0x1b5417b83370b1e) (w 0x5a42c1852d0e6e 0x3c446c82f31252 0x9c47b81151156 0xbcc5d0416991ca))))) (q (q (q (q (w 0x62c76c81aa84d7 0x23141ad812904d6 0x45445580f102d2 0x45647b88d911ca) (w 0x17520b4c0330159 0x35463941ab8cc2 0x56c032812f0856 0x1963b98a4b02ba)) (q (w 0x1b320adca6510ed 0x1e2c3a5426b89a6 0x28540db8a0c85ef 0x1b6c0ec433794ca) (w 0x440fd81e28857 0xd6413989c91ed6 0x3d4167401186ae 0x1d2c48f874303be))) (q (q (w 0xcec107822f1b4a 0x1ebc1768131026a 0x21dc0c08c010f6e 0x2494139887b0e7a) (w 0x62439b41e383f2 0x3d4316452d83c6 0x8bc0ec8aad12d6 0x62419d86db0e72)) (q (w 0xbc41768131026a 0x78c3db87af1452 0x1cf443b81811802 0x249413988f710f6) (w 0x23dc19b852d11b2 0x239446c80271252 0x83c732859883c7 0x4e44408bc50eb2)))) (q (q (q (w 0x30ac7c980108a5b 0x1ebc47b89271452 0x21ec425869b0e7a 0x4646c892504e6) (w 0x150431d813f188d 0x2484296891b0a7e 0x18bc63745859e62 0x248c490825308ea)) (q (w 0x1fb433486630482 0x21ec425869b1102 0x186c66487168b0f 0x2652316c3250cce) (w 0x2ea423a85f910e6 0x764192862d1246 0x21fc53d86490b0e 0x161c2ce891c8b0f))) (q (q (w 0x14b448d85a11212 0x1bdc36d85850e7e 0x1a6c34e84b30022 0x1af439c887b1096) (w 0x236449282730e6e 0x2394013892906aa 0x14b60ed82c88023 0x24a419b801103c5)) (q (w 0x248a008c115004e 0x283460781c10736 0xeac5328a290a26 0x1edc43d8f950752) (w 0x4a419e89970f8e 0xd6c46c892504e6 0x44462858591ee 0x239408a80271252))))))) (q (q (q (q (q (q (w 0xaa415687368023 0x239451481808b0f 0x18b613488f711b2 0x332435886150355) (w 0xc945ad80cf1f02 0x1cdc1c98189051e 0x18b436786e917d6 0x44494833703c6)) (q (w 0x28a455441ab804e 0x2caa0f1c12911ee 0x1b3c5f58737048a 0x6ac462858503c6) (w 0x9c00882691252 0x6cc74b41ab91ca 0xab40bc817d0e76 0x1c06580c103ae))) (q (q (w 0x3a5a0f1c2970522 0x5f40d98291848e 0x1c06580c102f2 0x1a9c35286a91b76) (w 0x23140f187370e72 0x440d5835506b6 0x23dc013892911ca 0x9cc08a89248023)) (q (w 0x6ae46c88e504d2 0x22ac46c80f115d1 0xd840dd829083c7 0x32c060817902fa) (w 0x1a943548dbb000e 0x45439b87390d4e 0x236445582f31252 0x78c1ad88c506aa)))) (q (q (q (w 0x9c0d5801111ee 0x7cc128411591ca 0x173403b820f123e 0x24840c583410012) (w 0x106420b8125027e 0x163c50a85410a7e 0x1502128c96f1236 0x9444de42918b3a)) (q (w 0x1af434d869d0966 0x1d643db884b0e6e 0x24947b587ad0f52 0xd541ad88c5022a) (w 0x22ac07882f303c6 0x24a446c88e50022 0x460d588f7004e 0x45626784250fa9))) (q (q (w 0x16a407980f5008e 0x16645fb85270b4e 0x1d6440189f112de 0x247409c833d0f7a) (w 0x31d42c1891b07b6 0x78e2a483370af2 0x1d0a128c129154d 0x63c07980f5007e)) (q (w 0x296201fc129172a 0x1d2a14bca650ada 0x1d640ae8237007e 0xbb419e87bd0eea) (w 0x23641d583a905e2 0x944094854911ee 0xa5c46c81e3118a 0x3d40228114807f))))) (q (q (q (q (w 0x149c2d385a901e6 0x6340c7834117ee 0x1ddc4cb87ff13e2 0x45609c87c70f9e) (w 0x11c1a08a0317ed 0x3cc07a8743008a 0x11609c818d031e 0x149c2d384b50a0d)) (q (w 0x1de43bb8a4b1016 0x1f645198925008a 0xbc428a874b03a2 0x23641758a2905ea) (w 0x23dc09c83db0202 0x6cc252816882bb 0x97c130888f1246 0x63c02280770e96))) (q (q (w 0x101424340458272 0x34543f8821704be 0x1f741dc879903a2 0x12c26784250fb6) (w 0x2fdc29385a70b52 0x1edc525880b0682 0xeb402287790eee 0x247409c811502ba)) (q (w 0x31d42c1891b07b6 0xd6c1ab88c50af2 0x23dc46c803f06b2 0x342a01fc2970a92) (w 0xb1c2d38359099e 0xbec1d684250a4e 0x292c4fd880b1f1e 0x1dec3bb81151926)))) (q (q (q (w 0x4e44b787c50ef2 0x160c48d83db123a 0xbcc2a4857918ea 0x4a43fb8f8c808b) (w 0x3c402288c506b6 0x4414b803f1156 0x24a446c88e50356 0x32ea008c8f7004e)) (q (w 0xf7201fc405080e 0x113c22984d1085a 0x8bc01f8bf70a56 0x1fb4401875b067e) (w 0x3d40c288810e7a 0xfe13882730272 0x1dc129820f1639 0x1f1c1d3803f0326))) (q (q (w 0x167c484858f131e 0x4b42ce891b0272 0xfe0d4891d11b2 0x1161758a351451) (w 0x163c4408759007d 0x9cc4928045025a 0x68445588d911ca 0x9c494812d0e7e)) (q (w 0x23dc00881a9123a 0x163c0c088d8807f 0x23dc008812d007e 0x391c2e4403f91ca) (w 0x3fc4022c5130db2 0x137208ac2eb1452 0x45401f8355072a 0x1cfc0cd88c50b06)))))) (q (q (q (q (q (w 0x22ac0d2888f025a 0x23dc0d4891d0342 0x9c4948011032a 0x83c5628dce807f) (w 0x9cc39e8bc50f5e 0x4e408a803f124a 0x1cfc2ce85831236 0x22ac44788c50b1e)) (q (w 0x6940cd812d123a 0x440ca81a90342 0x9c49488d911ca 0x142c723401191ee) (w 0x1cda01fc5c30b8a 0x284c4c741158d9e 0x5a655a874082bb 0xecc0c0c1c31155))) (q (q (w 0x2f420c2c2eb05f2 0xacc39b41ab8632 0x82470b8e5683c7 0x248c5758096842f) (w 0x223c0f181d9042e 0xec40dc82eb065e 0x24a41c8897f076a 0x1f7c4938a65004e)) (q (w 0xec204bc011123a 0x23920f1c38b03c6 0x1e0447242378c0e 0x1f7c1aa876284a3) (w 0x4404b88c5123a 0x85c57042c791ca 0x63c69b8a2e865f 0x1d6407980f50abe)))) (q (q (q (w 0x2e944c984fd09ee 0x223c24289951102 0x299446c832d037e 0xcde0948927123a) (w 0xc7c4558e8d12f9 0x1af41978923066e 0x249c46c87370e72 0x25c462812903c6)) (q (w 0x24a4532891d0fbe 0xbac1da88e5004e 0x25e16380110762 0x3a4c2e88adf0455) (w 0x11bc62242c7849e 0x13d435e85c10e66 0x248c2fd87050e02 0x247c16681db058e))) (q (q (w 0x30444b989fb14f6 0x33bc492877b0efa 0x3c44728129020a 0xbe41c888c5032e) (w 0xe3c0ec8f691156 0x25c01389290716 0xb1e46c89270022 0x1a84166822b1589)) (q (w 0x243bd8d8713f6 0x1dc04780910316 0x285452c8a491482 0x23940948355058e) (w 0xe44462819701e2 0x7647b488ab05f2 0x9c494838b071e 0x23644938011012e))))) (q (q (q (q (w 0x248c35e8f2a858f 0x25cc39b891f067b 0xcb43bd8c11042e 0x4140f18cef124a) (w 0x6141d880271252 0x22ac0ca88d9124e 0x6f446281290386 0x25c00882c7076a)) (q (w 0x269c72b41e391ca 0x1d041598daf065a 0x78c50a8a5916b2 0xb1c1da83b10386) (w 0x25c00880271252 0x24743ef876283c7 0x23941aa8391118a 0xb1e00880271252))) (q (q (w 0x25bc7c68dbd1235 0x3a342d388170926 0x152446c88ab01e2 0x1a32196c91d14ca) (w 0x19a41a0cc831c9e 0xd8419b892286c3 0xc7c462833783b2 0xec4196897f0632)) (q (w 0x23943ef82c7076a 0x78c00880271252 0x4140324361923a 0x3c40cb87790f8a) (w 0x152446c829719de 0x22ac17c80659156 0xe2c1c781d91ed2 0x249c00888d906aa)))) (q (q (q (w 0x246c50783db118a 0x160c472856d169a 0x78c013892906c2 0x1f5c06a84ba872b) (w 0x77403181d102b2 0xb3448f827103be 0x27ec608812f0596 0x1dec49287731496)) (q (w 0x4141af83630ef2 0x22ac4478cef01e2 0x70c0e2829700ca 0xe541da8185032a) (w 0x23141ed891b169a 0xd842c18a0f0ada 0x236447281e30a92 0x249c00880271252))) (q (q (w 0x1f7c2c7823680c7 0x3e32032c8c506aa 0x22ac07882f91742 0xe440ec88c51ed2) (w 0x23641aa838b071e 0x654627888e81ab 0x213406a83b51f3a 0x239404b859f1212)) (q (w 0x249c00880271252 0x19204bc0630b1e 0xc7c19b406592fe 0x1941da83b10632) (w 0x1f7c196897f118a 0x24a40088063012e 0x19648e88e5004e 0x16c45a680d50769)))))))) (q (q (q (q (q (q (q (w 0x25c032859d0b06 0x239449380630b1e 0x18e00880271252 0x249407882731379) (w 0xec408a82eb0646 0x299447288d9058e 0x44013892900c6 0x25e2a8899280cb)) (q (w 0x23644728af702d1 0x1d0206ac35500c6 0x1d640c580771482 0x4a446c80d50f7a) (w 0x22ac1aa8067118a 0x6540328f6901e2 0xe2c1c781d91c62 0x2394013892900c6))) (q (q (w 0x1edc57b40d58022 0x3e345198779124a 0x22ac06a858f0b6a 0x7647b48e310642) (w 0x23641aa838b071e 0x19403388c50252 0x44013892900c6 0x1c243a040d591ca)) (q (w 0x4142c78a5916b2 0x3a8c0ca82eb124a 0x3541da83b1022a 0x19403388c50252) (w 0x2394013892900c6 0x121464940658022 0x6e448d888f0272 0x19e14b85490af2)))) (q (q (q (w 0x1b3c48489d71add 0x414649892508ea 0x19c46281c90252 0xc6c19181d901e2) (w 0xed41d88ad905d6 0x239448e87df058e 0x44031848b1246 0x24a403282970a92)) (q (w 0x187c38c4067804e 0xe3c39781d90642 0x356507850f0716 0x34840ef84031211) (w 0x2acc55e84b5096e 0x1c642d889250dd6 0xc6c1d98a330e2a 0xf6c24586f70db6))) (q (q (w 0x15b448d8a0f0a1e 0x100406a8ea31156 0x4142d8816882b3 0x76474882eb076a) (w 0x292c4fd812f02b2 0x3e343e287790ef6 0x3a8c45580f1032e 0x246c5a680d515b2)) (q (w 0x19c2c1856d118a 0x24a446c88e5052e 0x15240318011004e 0x13a45c7401180ca) (w 0x277c5e78cff0e2e 0x2acc48f8923149e 0x167448d40278dee 0x1cf43e88cc080c7))))) (q (q (q (q (w 0x178c1f0860a80cb 0x110c1e040678bc2 0x2aba06ac68d14f2 0x113c484410592e6) (w 0x5a60988fe282b3 0x19243258b211245 0x62e07989ec830b 0x171a0efc59f13d1)) (q (w 0x15f42c081511646 0x171c2c08b2283c7 0x9ac34f42378b8a 0x174c344426b8d36) (w 0x105c4e1890884e3 0x33c14742738802 0xb1e36a8736851f 0x3eda196c65b0d19))) (q (q (w 0xcde37785d30daa 0x3521afc1c50a3d 0x160c46240d589ce 0xd861aa835b022a) (w 0x231448d8583199d 0xd8e09281290272 0x21221cac78d0021 0x1cf21d3c54f0272)) (q (w 0xea41eec7d114ca 0x2474472835d0352 0x6440418d688807 0x100c4944407831a) (w 0x4c43d282788807 0x2eb43dd8b031f56 0x202c249875b045e 0x263c39e8c63154a)))) (q (q (q (w 0x24241ae81a90df6 0x1bec2a7891b0b42 0xd7453282bd072a 0x249c17e830111ca) (w 0x24740d480110d22 0x2652117c4031252 0x1d4c7d584fd1f5e 0x216c43587250472)) (q (w 0xd747ac898f18c6 0x239448e8a650352 0x8bc77c8925124e 0x249c201830105fa) (w 0x28741d3422f9252 0x355c11742798272 0x265c13c43958022 0x206213cc7c70f92))) (q (q (w 0x1c9c3948d6d0852 0x2fdc29385a70b52 0x104402881710ea 0x246c2a7813904f2) (w 0xd7453283950b42 0x1bb437b88e51252 0x24740d48691045e 0x186c0ec42798022)) (q (w 0x190c03b8272874f 0x1dfc726427384a6 0x273c139821d1ede 0x101c0778d688853) (w 0x2fd2243c4ff1f56 0x18641e081d9097a 0x1a3c32f865d0c36 0x87432144dd8d1a)))))) (q (q (q (q (q (w 0x1a1c1e081d9082a 0x1c546ae86d10c36 0x10563768f4719ce 0x35b411c89c70bb9) (w 0x143e669835d0e52 0xf142c2c7e51915 0x8e432b88351062 0xf142c288508ba3)) (q (w 0x1c9415188550d92 0x143c2ae85590ba2 0x1043f48a2d0262 0x205c405880d0eb6) (w 0x11bc20a84f50b56 0x1bdc15e862909ba 0x7f429080110d22 0x100c1758677004e))) (q (q (w 0x9e4484888319a6 0x6a44948a6506ba 0x105611788e5123a 0x1c543bf86d11719) (w 0x1acc3358fa889bb 0x13746bc870b0782 0x1a343478ecf0c32 0x2d9226ec0110dda)) (q (w 0x3eac3a98d690536 0x1fc03e8451078a 0x151435482e48537 0x1040c8812501d6) (w 0x1fc14d87ef0926 0xf0421a849f111e 0x1c540ec86d1045a 0x16ac2a484f519ce)))) (q (q (q (w 0x3d1c23781fd0b52 0x9c2ed85d509ba 0x334c20a8ea10cee 0xd7413c89091106) (w 0x24740d4892914ca 0xbac00886ed11ca 0x99a228c22f0806 0x1e143a7879d00fa)) (q (w 0x1ca46b6865103a2 0x16163768bde8a1f 0xf043688d790e29 0x8b414d888f093e) (w 0x4c4287858503b2 0x1043f48a2d026a 0x114440b880b101a 0x175426e846f1e8e))) (q (q (w 0x176c20a89211d42 0x443768677004e 0x220c66981fd05d6 0xd7411782791212) (w 0x24740d4892914ca 0x141a098c40311ca 0x121c14dc3b90ff6 0x2fbc249804107b6)) (q (w 0x10a472687ef03e2 0x17e44228649139e 0x15742ac84f51aba 0x1a4437b85a90b56) (w 0x334c20182eb0022 0xd7411783951106 0x23940d4892914ca 0x2474098892308ea))))) (q (q (q (q (w 0x3eca1dcc2791212 0x273c1398e4d043a 0x2ea4680872484e7 0x29ec51682730c92) (w 0x202c408880d0fd2 0x9e448483950772 0x239448e892906ba 0x1bb40988ee11246)) (q (w 0x4420182eb045e 0x13d435e88f284e7 0x21142fc8d5d0e26 0x11d413989210c96) (w 0x220c66981311246 0xe542d1840305d6 0xd7453282791212 0x1bb437b88e51252))) (q (q (w 0x6a43488011045e 0x19ac6614131923a 0x39ca139c68d0d1e 0x2e468c4279893e) (w 0x1ca219dc33f0676 0x201443a814b1b92 0x4e469e8041041e 0x2994698891b0a9e)) (q (w 0x106314835d123a 0x1132032cbf300c9 0x1f7420783c508e6 0x73c7c8414b8fce) (w 0x3bc172830504d2 0x1ecc2038d6901d6 0x15742ac814b0f36 0x1fb409a813900ca)))) (q (q (q (w 0x1e0443584930eb6 0x24244c7873d1102 0xbac0fe80270082 0x18a41ee83a919a6) (w 0xd7448e8a65057a 0x1bb437b88e51252 0x10633b8011045e 0x19c1f0876d1049)) (q (w 0x19e2e6899d0bc2 0xa54749827f13e9 0x19403381db04aa 0x263c43e886b103a) (w 0x334c17581fd004e 0x10449083dd0752 0x24a41ae891d14ca 0x8bc37686f711ca))) (q (q (w 0x19dc0088131124a 0x29941758c3c804f 0x106472892906ba 0x19603b820f14bd) (w 0x2394494835d02b5 0x34541378f9080cf 0x34c4484814b0f36 0x4e42ae85591236)) (q (w 0x33844fb875b026a 0x299443f873d0f02 0x18a4492835d123a 0x3924004413584b6) (w 0xa54749827f0297 0x4d448f81f11b7e 0x2394494804100ce 0x44098822f0dda))))))) (q (q (q (q (q (q (w 0x154a020c0271246 0x392a09ac8e506ba 0x7c46df82e31d26 0x1c9436184b882b7) (w 0x27643c0886b0672 0x56c48f85cd131e 0xd7448e8a65026a 0x249411786ed11ca)) (q (w 0x248432581310022 0x19c13089290082 0x9e47b80271246 0x10672982ad17e1) (w 0x247447b81a9004d 0x1664032833e804f 0x273c72640658272 0xabc39a40679dbe))) (q (q (w 0x34cc5c441318566 0x216c49388ab1d1a 0x4d6532891d131e 0x320c2fc8b330739) (w 0xc240ec832f0d16 0x216c1ad88c5026a 0xbac10b898f0ff2 0x4448e8a6511ca)) (q (w 0x196c0334135924e 0x1752033c0110e82 0x73e1408c851ea6 0x79410bce931c99) (w 0x56c70581d9045f 0x5a20e7c741039e 0x1d2c0c8818f0026 0x1784129860300ee)))) (q (q (q (w 0x76c1078211133a 0x29bc3248ecf0c66 0x1cf424981d50532 0x21f440e887b1052) (w 0x3ecc14a40138b9a 0x247c705801302d3 0x24840e7892502b6 0x2994472813500ce)) (q (w 0x562033c9270022 0x11bc74d807708ae 0x10041968e1714de 0x22043f6865b0c7e) (w 0x7947498d88826b 0x4c0e7c1d902b3 0x247c70581351242 0x19c3798ae51576))) (q (q (w 0x4453282bd11ca 0x393a009c9271246 0x4c47b40679906 0x15246764013804e) (w 0xea43e789f10b52 0x11bc1ce88c506b6 0x1a2c3468c830e1a 0xbac1858f6f065e)) (q (w 0x316a108c01111ca 0x28cc48d85d7100e 0x263464984f50aa2 0x394409482e501d6) (w 0x7bc0c48009118a 0x11bc30d8e4d1c9e 0xcb470b89cf1906 0x23943a0865b02b6))))) (q (q (q (q (w 0x9fe10880110dda 0x1ccc2f081db1d9d 0x2dac43e8549103a 0x1c5449284f50b9a) (w 0x335436d85850bf2 0x1bb40ad891f0baa 0x131a182c9210022 0x35e41458a7919f2)) (q (w 0x1b3c3598a330d62 0x19a4605432f8dda 0x79440e81d90bc2 0xa542e6887d03b6) (w 0x1754182832f124a 0x44376815b123e 0x248c108827f1242 0x23dc48e8a650026))) (q (q (w 0x3a345d74013804e 0xacc15783090e6e 0x84648e8a650022 0x1f1c42d86cb0759) (w 0xd5c3a98b0684ff 0xc16382826104b6 0x20ec42d83ad0752 0x17ec4c787c71016)) (q (w 0x2994472832f923e 0x18a4175871b123a 0x3fd40424339924e 0x76418988ab1d1a) (w 0x7c4127821d0422 0x247453288e50672 0x2160088741124e 0x18a404286f3065d)))) (q (q (q (w 0x2474532801111ca 0x21617589270e36 0x37dc108c0f90011 0x8f439a86a705d2) (w 0x189c11585d9164a 0x7c4749824f1d9e 0x782197c0111cae 0x98412d835705ee)) (q (w 0x20741d683a90b9a 0x263c43e87c704fe 0x4415e891f0bf6 0xcba13fc8e5124e) (w 0x214490827f0de6 0x247453288f705d6 0x19dc00880270e36 0xc044d940858026))) (q (q (w 0xd5c1d68e5908f6 0x1f1c41d86fd06b2 0x18a4472898f10ee 0x17ec18287f885ef) (w 0x263c42d883b1016 0x2c1c09c8ff6860b 0xbf41d28d150f02 0x20ec4058629060a)) (q (w 0x247c4938305931e 0x249c472891f05ee 0x4448e8a6502b6 0x247c18282f68673) (w 0x299447283390de6 0x249c008871b123a 0x13dc35e89a285ef 0x11fc32489a10e6a)))))) (q (q (q (q (q (w 0x21dc37e8e5906aa 0xc164c7883b0bf6 0x17340468d670675 0x1e4423a81e11212) (w 0x7443c1888f1836 0xaf412d8265074a 0xbf418085fb0022 0x21f440e873d0eb6)) (q (w 0xc1448e88e514ca 0x247c13f830105fa 0x249c38d891d14ca 0x1bcc0ad801083c3) (w 0x21417b892103c2 0x4c01388f70022 0x273c230841e810b 0x2fac578852f086e))) (q (q (w 0x198c10e86431c3a 0x78450885d683c3 0x3dbc331821d0c82 0x9fe00886ed0e82) (w 0x794729821d0855 0xbde376825504a6 0x92c36d85f10c81 0x2b4472681e51ca6)) (q (w 0xbde17b86ed0e82 0x1b3c182ce53042d 0x1d0433b82f70bae 0xbde13f80110dda) (w 0x1d0477081e11fc9 0x31d42c441e18dda 0x1cd439b86611e86 0x335436d82a90c26)))) (q (q (q (w 0x7c47a981e1052a 0x19dc3a0827f05ee 0x3e7a0f0c0110dda 0x9fe3678a4513ae) (w 0x192433d8c070e71 0x215c13583350c66 0xea417d8d1506aa 0x1f1c414884b075a)) (q (w 0x24942e6898f10f6 0x22ac37b871b04fe 0xbac0088f6f062e 0x248448f85d511ca) (w 0x99424283a284ff 0x380c39d808d111e 0x27846468dd30e1a 0x3b3c11e8e1d0bb2))) (q (q (w 0x9fc0f88255049e 0x4437688e51ede 0x188c1fc871484ff 0xbde3768cd50db6) (w 0x1bb436783050e81 0x2dac23d8cd685f7 0x9bc27a8753132a 0x8b434d8ce31aba)) (q (w 0x1af42fc85fd0bfe 0x79472985e103b2 0x1bb433b829503b6 0x21ec42589250022) (w 0x239448f887d103a 0xc140ea82f6860b 0x247c17d89250b9a 0x19dc48e8a650022))))) (q (q (q (q (w 0x784490827f02b6 0x4400980850dda 0x9c47b891d14ca 0x9e1408c848027) (w 0x9a042c661066d 0x20a431b40278de2 0x4a0f0c5cd10f6 0x4e47b891d0352)) (q (w 0x167448d81390f75 0xc0c455865504ff 0x1edc44783a90376 0x21ec13287c70eb2) (w 0x4c631898f1102 0xbee47b88e506ba 0x1c9421982391065 0x1e344928ef91eb2))) (q (q (w 0x35ac1d4830104fe 0x1f1c43587590f6e 0x318c4c7888110f6 0x24a41ae80130cee) (w 0x18a400888f711ca 0x3d6471b89a2860b 0x22ac4928ef90382 0x223c13f83030f1a)) (q (w 0x1f1c3ac87b716f2 0x220443d88c504ca 0x248c17d8c63131e 0x24a41ae8013060a) (w 0x247c00888f711ca 0x4413f878c85f7 0x18045fc427f91ca 0x1944268890903a2)))) (q (q (q (w 0x1c942138699030a 0x249477c8f590b9a 0x35ac1d4830104fe 0x1edc414884b103a) (w 0x21f43e3886b0eb2 0x24844c7888110f6 0xd74009891f05f6 0x249c47b88e51252)) (q (w 0x4403288e484ff 0x1963e389970eee 0x56a17dc59d1899 0x1bcc1ae83a905d6) (w 0xbec032891a860b 0x4c13f83050022 0x23dc472892906ba 0x1a8431f40658022))) (q (q (w 0x1a840c38a1484ff 0x1e340098a59193e 0x175c51080110b1e 0x1942c780110f1a) (w 0xc162c7878c85f7 0x148c2ef83df0dfd 0x9bc21386510c02 0x1efc39284d10176)) (q (w 0x28b44b98dc701a6 0x1f2c40d8a8510f2 0x2ee2e687c70f92 0x303c20085491535) (w 0x286c0c28b85030e 0xc0c4558a59142a 0x3be42e680bb0752 0xd740098305124a))))))))) (q (q (q (q (q (q (q (q (w 0x249c47b88e51252 0x248448f80650022 0x96c7e0418585f6 0x35ac6698ca310d6) (w 0x3be42e680bb0e4a 0x248c325878d124a 0x247c17d8921030a 0x2394494835d057a)) (q (w 0x163c008892711ee 0x313400840bb80ca 0x19603280bb0b1e 0x4205dc59d1f49) (w 0x61e03281859aae 0x4c0c380bb0f01 0x23dc472892906ba 0x4403286ed163e))) (q (q (w 0x196c33084aa80cb 0x28342e28b490caa 0x22ac2c181b70e72 0xd541ad8303118a) (w 0xcf20c3c3ab075a 0x160c39c87370cb6 0xd541ad83a5118a 0x1f1c42d81870f02)) (q (w 0x1d04379891f131e 0x23dc49380650026 0x44472891b0272 0x10143a2890884df) (w 0x7bc10781e10802 0x166403b825504a6 0x239448f88810eb2 0xbee008878d124a)))) (q (q (q (w 0x374c34684951c05 0x56c12a8ecf065e 0xbec2ec86f303e2 0x4413789210f1a) (w 0x9be48d80650026 0x1e041d483631bb1 0x2d6217dc98f0f8e 0xbec1aa83a51666)) (q (w 0x247c09a89230bf6 0x4c032898f10b6 0x61c47b892711ca 0x2b94137898f0f8e) (w 0x23dc00987410de6 0x23940088065124e 0x94c5798e18826b 0x2b5c092818f00ee))) (q (q (w 0x21ec3ac88291096 0x1bcc48f85cd1102 0x2484137856d0e82 0x443c68925026a) (w 0xf0209ac0650026 0xf9c2cc426f8c3a 0x4d60c2813485f7 0x33540ec86690d15)) (q (w 0x247c2e685e10bf2 0x6160ed81f103ca 0x9ac202833503c1 0x1d4c3c488570792) (w 0x17842ff83e10e96 0x247c49185cd133a 0x340ed81f1030a 0x212c40e859905f6))))) (q (q (q (q (w 0x21ec43e8ba50926 0x249437b871b0e7a 0x239409c80111242 0x239405d8250830b) (w 0x18d2128c1350026 0x1d6441485990f2e 0x2484202888110f6 0xbee32488e50cb6)) (q (w 0xcbe2fd88391cb1 0x440f880851d9d 0x3040658178810b 0x223c1748cbf0376) (w 0x2145d28c4f01d6 0x248c197891f03e2 0x246c484801105f6 0x249c0ae885b1076))) (q (q (w 0x1cfc2ce859f0176 0x1ce432480d70d7a 0x23941ad88c50b06 0xd54032801311ee) (w 0x5a2042c13504a2 0x61205dc0111ede 0x160c39c80bb0cc6 0xd8406b88c50db6)) (q (w 0xd541ac835b06ae 0x19447b88e504a2 0x4d42ce891b0e7e 0x9fa042c0850026) (w 0x2ee0088b1f15ca 0x31a460784e31cc5 0x15b463c87331962 0x1e3400980bb14b2)))) (q (q (q (w 0x21205dc0110b1e 0x115c74540c194b2 0x57c1cb8af31f86 0xadc27185410a7e) (w 0x1ccc63485c10b86 0x3042b68c790e72 0x4c008878d0176 0x2ee042858f00ca)) (q (w 0x18c441589731711 0x340c5c284011156 0x285424a8c0f09ea 0x196c33389210b9a) (w 0x2ec324892711ee 0x1e3449280130ada 0x163c3a086f3123e 0x4403280c1010a))) (q (q (w 0x39643ab818681af 0x4d675e888f04ca 0x2b9c6c384570b81 0x23c0488b590012) (w 0x19c40eb8aef048a 0x19244938721026a 0x35c50a89230ada 0x1e343a086f3123e)) (q (w 0x4c47b801111ca 0x30405d80850b1e 0x2142c78d5700ca 0x70401f40658022) (w 0x4c2cf812c807f 0x192042c8f700ca 0x189205dc8f7025a 0x2bc105811702b6)))))) (q (q (q (q (q (w 0x2e1428880710d1e 0x1cfc0ca80110a26 0x684455819b118a 0x23dc0d2888f094e) (w 0x2cea060c01300ca 0xf04641864902ba 0x17242a4857d0b02 0x231444784a70182)) (q (w 0x4c05d819b034a 0x24a41ae8065032a 0x21604288f711ca 0x194042859d0259) (w 0x1a32042c8f70026 0x129c2e48b850cce 0x231444788ab0b06 0x2140cd81a50342))) (q (q (w 0x1940ca801311ee 0x3fac0658008810b 0x434089808705ca 0x2bc05581170056) (w 0x3062e48b8500e2 0x27c051853902ed 0x46a04fc11d0246 0x2247cb824f05ae)) (q (w 0x1bc0bf8af1047a 0x27c189830903b2 0x3042d98e4701c6 0x231439f81950022) (w 0x22ac0d2888f0336 0x19400980bb0342 0x3dd4493409f91ee 0x2ba06bc92906ba)))) (q (q (q (w 0xc5c091810d82de 0x21449188e501ae 0xcc1ed85af0a92 0x223c2c0857d0782) (w 0x22ac04f85ad034a 0x2ec0cd88c50342 0x1940ca88f70026 0x1bc0bf40858022)) (q (w 0xc4c184818903b2 0x28c0c4817e813f 0x38c04f81230062 0x22ac06085b31c8e) (w 0x6940d088c5111e 0x4405d873f0336 0x1940ca801311ee 0x160c543409f810a))) (q (q (w 0x4c47b8085013e 0x163c096401380ca 0x4e03288f70026 0xed2032ccff0d15) (w 0x44009830d1b3e 0x2352042c013076e 0x22f204fc8d10d7e 0x1e8c13d40bb85ea)) (q (w 0x1ddc1348ac28183 0x45e10c8a9081af 0x85a09ac0791559 0x88c64c415d83de) (w 0x61663582ca82d3 0xd3c1a9823d0741 0x1d243b7813a830f 0x6ee12083508313))))) (q (q (q (q (w 0x7c47014251848a 0x30605c80c084ff 0x1c8a17dc091194d 0x97c1d6432f885e) (w 0x1e3c1ba425f85e2 0xcde30d8064866b 0x95a19cc24513bd 0x4ac443433b8122)) (q (w 0x223423a8898867b 0x4ac5ae433f8f56 0xd6630a85f486af 0x16ac2a784771215) (w 0x186c347435b8b4e 0xd8610c825286bb 0xd8e45c88df1145 0xdd645c8b15114d))) (q (q (w 0x1c521cac73f182d 0xe7639f86db063a 0x47a1d1c6cf10d1 0x3c9432143b981d2) (w 0xf762d082210cc6 0xf8651b838503b1 0x100e1c2838103b1 0xc26189830903b1)) (q (w 0xf72203c3851e35 0xc2417243dd870a 0x15441ab43098e7e 0x33b4298835086af) (w 0x2faa207c3850482 0x105639f86cf09ae 0x6ea214c3851951 0x19c13941bb870a)))) (q (q (q (w 0xe140dd8cf70db2 0x9ce1c28f1680cf 0xbd4444442b8a62 0x18743474433913a) (w 0x17c31d8c88889b 0xa240dd8df288a3 0x74c1c2834f03b2 0x227c2a788908377)) (q (w 0x121e02a814c88e7 0x12ae467812b1261 0x36b225cc035023d 0x156c3ee41cd839a) (w 0x3c8418444d18abe 0x135e30687168613 0x14a226ec7591b59 0x21ec4c98a4b084a))) (q (q (w 0x3cdc00445078a9a 0x1cfc612450f8e7e 0x14be10f83508a47 0x3dc229cc46f014d) (w 0x5d22a9c1d91e42 0x15661c18351047e 0x278a297c3830a5d 0x140a9455d8e7e)) (q (w 0x1c40bb457d8006 0x162630d87168b0b 0x2ba2e8c03b0245 0x38c0bb45dd8066) (w 0xa522b9c5730be3 0x1cfc6ae8a33040a 0x180e10182e68c03 0x181e18483131ead))))))) (q (q (q (q (q (q (w 0x1c92305c2871e15 0x1cfc7e642a38546 0x14a461b85268c4f 0x1cfc19285888c5b) (w 0xc7436987148b13 0x195e4db86348c5f 0x1976488864b1225 0x762335cccb02ed)) (q (w 0x2ec469469d86fe 0xcde39f83368177 0x1aa634582451521 0x1b264a9854f125d) (w 0x1cfc358828f0d65 0x180e3018120851f 0x91432046cb8626 0x1b4e47088c08d9b))) (q (q (w 0x230237dc6bf19c5 0x154446046fd833a 0x1c2e1c78f188e13 0x1c4e2a889fd1b59) (w 0x1cfc15482b70d65 0x1d260df83b68e77 0x1d5e77786a706a5 0x1cfc17283950421)) (q (w 0x1d8e71c88e48eb7 0x1da60eb86d71c45 0x5323b7c3790769 0x229a3b9c34f146e) (w 0xa523bfc1a90346 0x1cfc0f686151f02 0x68c0ce88a08f03 0x22a428089168347)))) (q (q (q (w 0x1e2628088f08f07 0x11dc44e85011109 0x1e2e2d385a90f06 0x1e3e45d850112b9) (w 0x3a323c4c7891149 0x3f4449447918b4a 0x1e662b088d28f2f 0x16ac2d3854f1d95)) (q (w 0x1e2c2a7878e8b57 0x1e663cc895c8f37 0x1a322d5c79b0b55 0x11d44b6479b9e0a) (w 0x197448c47838f06 0x249c77c87268cbb 0x75c38547a39252 0x1e965688ef28e17))) (q (q (w 0x35323d4c01916a9 0x15e473a834f0ae2 0x11d44ca4571828a 0x2160dc80848f57) (w 0x11cc49b88ad06b5 0x5f21adc78b0b56 0x307a2d5c38d00da 0x3be44d1478b8372)) (q (w 0x1ece491891f0f5b 0x25523dcc9271d1a 0x232a3ddc95916d2 0x1f723dec09f1316) (w 0x1efe23d847f09f2 0x5e23e2c6bf0e49 0x1eec4ab47cd86aa 0x226444d898a8f77))))) (q (q (q (q (w 0x343a3ebc89d112a 0x1b3c72947d9871e 0x1f962fd8d2a8fbf 0x1fbe49187ab1211) (w 0xe3c33186e10fb1 0x1f6670a88e68dc3 0x7623f8c6111521 0x4ac47347f79b26)) (q (w 0x121458b47fb917e 0x201e3258bb49003 0x24a2404c5610fe5 0x223c49188c50092) (w 0x20662378fce9023 0x265476585611d99 0x1214467482596d6 0x1afc4d14831910e))) (q (q (w 0x484301803a9067 0x2ac1fb803c8c07 0x18ac49a403d814a 0x23c44ae88d312b6) (w 0x20d621b8e328c57 0x354241cc2471e0d 0x50429748458dd6 0x21604280128a5f)) (q (w 0x38d2426c5a1159d 0x167c1af4851855e 0x21563758e7686bf 0x1b82385c48b0e15) (w 0x6c6f146e183ae 0x22360638f1290e7 0x2eb244ac27d17cd 0x75c0dd45938b26)))) (q (q (q (w 0x22662bd8c028377 0x180232ac1b30ca9 0xc543c04601862a 0xcde0e983368f03) (w 0x324a3efc6e90fbd 0x167c0f145958b2a 0xd5e2c8835683c7 0x15c22c8c5910e25)) (q (w 0x165c5d14571870e 0x166e2cd8c4e8e27 0x2e7244dc6f11e6d 0x1ba467a48a38de2) (w 0x22563788894914b 0x39c20adc6f302b5 0x1b5444c48a98b2e 0x22b61f98cde9133))) (q (q (w 0x180245cc6f11e29 0x7543c0460183aa 0xd5e0ce83568f03 0x164226cc1af09b1) (w 0x165c3164591833a 0x18b623b844e8b2f 0x262a257c3bd095d 0x22f6489890f122a)) (q (w 0x32ca3ebc4850fad 0x2a5c26484e1077e 0x237e12081d891ab 0x26ec41884851dcd) (w 0x3aca418cb6b132a 0x238651587371962 0x1c92478c3071f11 0x28b42b186ff0c0a)))))) (q (q (q (q (q (w 0x21ec7ac82ff12e6 0x1afc1b38b6910fa 0x292c42585248c0b 0x1bfe1838e208a4b) (w 0x1472479c2d50699 0x3b92485c5c71812 0x762489cd2b16d2 0x12cc73a4915861a)) (q (w 0x391c5c285c6922f 0x246601f85690ad6 0x142e2e1850b1941 0x256e44087591ef5) (w 0x2d142e38d3f1215 0xb840758a729217 0x1dc115896f8686 0x7945388e93049e))) (q (q (w 0xc341d881d3032a 0xe7c0da87b892f3 0x7540f2824f044a 0x25f618683b103a6) (w 0xe7c4cbc1e51479 0x74c0ea897d037a 0x313418683b112f2 0x25f6143800892f3)) (q (w 0x266e4a18b69127d 0x244e69589131de1 0x247c2fd8ef90e01 0xbac4c7885b1246) (w 0x1e8a4d0c9270762 0x152449488c506ce 0x21ac342846f0b82 0x13d42fd898f1076)))) (q (q (q (w 0x23943d9891f1246 0x268662689a08f67 0x3bba14fc29f0e01 0x20424d5c379044a) (w 0x367c0ca87b9037e 0x1ee64d08979189a 0x248477c8de11251 0xd54491898f10d6)) (q (w 0x18144584811924e 0x1ef43d6894d1292 0x314a302c98f10b6 0x98c17f84fb0a06) (w 0x223c45587250e02 0x247c2fd8ef91252 0x263c42d886b0c0a 0x249c3d9892311ca))) (q (q (w 0xd542eb88111356 0x6f40e181c502b6 0x98e4d083af0f72 0xec217fc8f30e81) (w 0x26544cd4605861e 0x34ac2fc868f08de 0x6541d882eb124e 0x181613186051d1a)) (q (w 0x29c4127807712dd 0xebc0ca8f0d03ca 0x3b5c53747ad8c0a 0x250c3e2893e8f67) (w 0x1ee64c7882510d6 0x25044ae87991025 0x21ac04f87248f7b 0x192448e898f1766))))) (q (q (q (q (w 0x19243de8929032a 0x3a341aa819514de 0x18141d787ad1592 0x124401c47c584c6) (w 0x3c4431d84650d0e 0x21cc049822b1622 0x794538824f1d26 0x6e41c4838d03b2)) (q (w 0x1eb462685d70f8a 0xe61318605075e 0x3a4c17088730421 0x18ec3a2449184aa) (w 0xef4262463b84a6 0x53c34780d10c4a 0x3e4323841708ae 0x92c04780090bae))) (q (q (w 0x12440f787b90c76 0x1ecc32483550f7a 0x29bc122839f056a 0x6b401d44c5989a) (w 0x47c16f8740835b 0x13d424881ef035a 0xe7c05982b5098a 0x6d45648a6f048a)) (q (w 0x1eb46268039037e 0x98c0ca8605075e 0x76410c82fe8073 0x2ce57e83b11da2) (w 0x24c59b8f050ff9 0xd0c1708e491622 0x2a441278e930c3a 0x31344cb81e514e2)))) (q (q (q (w 0x2cc1d783791e1a 0x2ce0e281c3037a 0x36dc2ec86f31ba5 0x2984120821d0126) (w 0x3ba412782551d26 0x2bf41d88ed103b2 0x12461318039038a 0x263c4358ef90e49)) (q (w 0x1c942ab809e898b 0x27e3928b090e52 0x192449384c51251 0xebc6268ac914de) (w 0x6f4059849106aa 0x245201cc2630072 0x2ce41da83b706f2 0x1e6458942638072))) (q (q (w 0x244c4a0895d12a2 0x19044c787bb10d6 0x8f412283550bae 0xc3c11e8a111d1a) (w 0xed41db839f05d6 0xe3448a44919672 0x124459c83b5076e 0x1e8a131c03904c6)) (q (w 0x21b427a85c30a92 0x131648987ba8923 0x98c49383550922 0xe41db82eb076a) (w 0x2ce40ec4263989a 0xed2302ce890923 0x98c31dc6051d2a 0x1f6a01cc78d0072)))))))) (q (q (q (q (q (w 0x314433f42638906 0x28b453d83551626 0x1c1442e8863076a 0x1eca241c5fb0c96) (w 0xec456487999d0a 0x178400a87e08f5b 0x11ce2428472802b 0x1b1636285630e45)) (q (w 0x98e0e8847d04c5 0x366a1c6c38d0761 0xc3c1db447d860e 0x1eee07d80088f73) (w 0xbfa3dec5fb16a5 0x3b441868df311be 0xbfe01c837d1cb6 0x1f1657e8e0b1da5))) (q (q (w 0xec217fc78d05fd 0x3b140ec43918722 0xbfc01c8e9102b2 0x249c3f2891e8fc3) (w 0x204674687fd9246 0x3b403c87e30791 0x140c5ec859b01de 0x17343b18b951ef6)) (q (w 0x231444788ab16b2 0x248438086bd124a 0x247c3fe85fb11ca 0x6f40e28923124e) (w 0xbac18783af1022 0x1d644b9881d0fc2 0xbfc01c888110fa 0x1fbc48e4079832a)))) (q (q (q (w 0x6540ec81e51b3a 0xec41c581c91d1a 0xe4401c80790dc2 0x1e43708ed50072) (w 0x361c40c40ed8072 0xcfc2a484170f4a 0x175c4ca8b6b1062 0x6fc03c81b5123a)) (q (w 0x264a0dac19501da 0x247c44784851362 0x29ec49384f709fa 0x248c0ca891d10fe) (w 0x1c6c07681bf036a 0x3b603c80390c52 0x63c03b8a711d91 0x6543b188810eb2))) (q (q (w 0x1e437080ed037a 0x1e63c682ff0072 0x289c076ce8903b1 0x1e601c807911e2) (w 0x3db20dac1db1d81 0x21cc32d832d1e22 0x79453881591d26 0x18143e285d7061a)) (q (w 0x382c763878d03b2 0x313401c82ff00f2 0x25cc3eb89948073 0x794749407990fa) (w 0xbfe0438d5a82b3 0x216c45b85fb1ba9 0x14044b4878f12da 0xf2196c4c5131e))))) (q (q (q (w 0x240a1c8c253047e 0x23f448089071066 0x22dc35f898a875f 0x216c45a88bb1162) (w 0x1b861228da68793 0xcb44c783030791 0x3a341d785a51d1a 0x3ae2196c0390b4a)) (q (w 0x1bc45d585d5112a 0x1e3419643c98512 0x216c53688bc865b 0x27523d2c98f0f56) (w 0x36c08f47d7959a 0xf5c1f683f103b2 0x2340f2836108d6 0xbac23788bd05c2))) (w 0x265403c87ab10b6 0x3e4143898f098a 0x6a419687a50012 0x3cc039075e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(8,1523894),(9,1573050),(10,7261360160768925166130698052501575),(19,1139544311555612853),(28,1117014766332076126),(30,50780788066544879878111366),(31,1013431976714248337),(32,5111783788617652277633343510962343),(34,626472924550591456755938697361),(36,8264704357099855126545),(48,8670879526440144044171),(49,15101321306),(50,76171514222288360418246828),(51,9335174030107950293146),(60,188591443229077925427801926815269563399048754935611480),(62,100949106390483070995275783),(66,12483534993),(75,3579091738697773875229),(79,7707939644315490162489976549113916),(84,936862531678470280),(89,5111781311225789161970867063152801),(93,9150404801458388541468),(94,534854176828936409132123234440),(96,34456525915544701768908806),(105,13651113095330943262770),(106,132505983983824),(107,86747327333223291158945824),(110,8117409665079062012051),(118,869295345477451936),(120,12215058455),(130,1896143544348737592),(134,66800826099905187118456968),(138,1139547611231649980),(139,9298244509318241542315),(150,14898700321),(151,104575551798932480008347677),(152,139104060121269),(154,15717659148622547552165894),(161,120407060603014),(165,10134634634),(167,119859250954395),(168,123709286916303),(172,12282306699),(173,15503655095),(174,122607896027271),(180,103366643654795),(184,121508719665298),(192,123708011454488),(193,119855156797469),(194,93698687838109396166205462),(195,76169411027718040785748122),(196,27202970889757340920266758),(197,213858702778378),(209,85772108308513),(211,123158188392481),(213,1013416031648391321),(214,1085459878837821574),(216,130307631538349),(218,13208620921142909927527),(221,9335169496821240537242),(230,32342160285471891928621070),(231,1053944579668476076),(232,222104838832168),(239,1085491219751624864),(240,4243233078744483184682),(241,9187491980133442781341),(264,824242854582894726),(265,11437801064398745690162),(266,2140020494574620327942),(267,122607896027302),(279,122607896027305),(280,2250764014361141116938),(283,9187491980683265704093),(296,130304678666394),(300,1139543212648358057),(303,11806208971389213605905),(305,34155253821937817462571025),(309,921139219441970303187357696050),(311,1085495617529675945),(312,9335174031210683621558),(313,1139543211641364653),(315,207996898847108949220239237138),(316,132505379938449),(319,9076838540037661843590),(326,1099011912359174291),(327,73753441132048326315131060),(328,1013430877135978650),(330,74357866968202067710476454),(331,16980353119),(333,4427619444241717592088),(335,517291678899864611238278140243205763571796),(336,386576056749472643801173466243810168381466),(337,14020088505350335438901),(352,13577312602188029632529),(355,1139544311153205436),(379,626472924366146514227314466984),(381,15503843463),(383,15771771019),(386,16308953183),(388,67404514350052444946505878),(405,1116998273120780440),(407,14020088509750529630285),(410,37478951172067865624117276),(411,9298280541962947199145),(412,1121528813870096557),(413,113810863341703),(414,702640712814125072),(415,1080977169931051089),(416,139104396083388),(427,436899197539819542),(428,9187586561222571794598),(429,58491143595840572172175143682689450016),(430,136905372598441),(431,1013430876330533009),(432,12550774926),(433,1116992773347090489),(434,9076838540038802890918),(442,1116998270905163831),(454,106115221528733),(456,52292240525000991210324102),(458,1004403884255756423),(461,79172421034033),(462,9335174020214291865753),(465,76473745677193116821176532),(467,1121528814004240556),(471,5111766455643270614797070593884224),(476,4381525416582647045594305558364296),(484,623996742166801316111747072139),(485,3763514135191721926662),(490,8892375605099619737734),(494,76473229064756467697295516),(496,9334894773395344654475),(499,1359887),(513,139100906021032),(515,1139541010403442861),(519,76473561169208987493032109),(521,810740302440702093),(522,76473745663678469447049394),(531,1630361895557636173),(532,1139539910891774106),(533,76473450425691949281681563),(536,6511279937255747531455242460069920),(537,9150404794861318774800),(550,132505111437481),(552,130305953980587),(569,76170370064718250629636177),(574,869295345544462493),(576,1013429227197423769),(577,306291020220628880633250424832889486770232),(579,981870491076804751),(581,139104932995265),(582,116562259992721),(584,106114416181408),(585,3547423),(592,132506252378321),(596,8486484121854260568154),(597,1080983767806246939),(598,1080987069898670224),(599,1008923428546789520),(600,1080987070167130256),(604,65289410679062857111486612),(610,5111781311528574055185944001839160),(616,1837521980522823709),(619,9187586566722344911032),(620,37782510954694209209565213),(622,1932094270068727822),(642,1139543212715385051),(643,3579091738697572548634),(644,9187573055923462873297),(645,8892344075504718184601),(647,73450471631719894493577354),(653,136354476007576),(655,8302034753246746378385),(657,8523400165938068398215),(658,8458074324795659913752771180585042),(662,1396207697464320050),(663,102815948316811),(668,5903611203607747166289),(681,9334894775044209442970),(684,6899861494274374975636),(686,9335174031209878143154),(691,37480131907821365445066780),(696,9335142494467345834141),(697,66196547657538609962229900),(699,9076892583233995554962),(702,119859250946183),(706,66498483964537087903039633),(707,139102986346675),(708,9187564038827596390553),(712,436899197002948622),(713,12987052816778052313120),(714,3579082725447983906838),(715,856689267197407851383156326406),(716,1288079525166710798),(717,43432856993809),(725,66498041301226114029617291),(743,75264524615085621021106380),(744,4381495706021261492624337325392006),(750,7674750846159474008204),(757,136355079839911),(760,66498779112442267255906444),(768,76473745573595479300038825),(769,40878142366092184906687013652366753926),(770,106115154411680),(771,69823694172875456475504790),(772,33853797224871843798024232),(773,846779546565058707),(787,8523413698178970861711),(789,517286693199944774364586859855298941616222),(790,100948885029553636389298190),(791,9187586567820849619097),(797,1117025211692540064),(798,113809252540554),(802,132506923581613),(810,1013431972486389905),(811,109414723493153455064571978),(814,9298240005716868702286),(821,65591937173778705698422924),(828,1013428677307007121),(830,299615645240557876847273508896),(836,9335174031210683580598),(846,851283145454321821),(848,15772246111),(852,1135039612953886909),(866,14020088512500382474269),(868,9298212975316300472413),(869,74356907723991188050747542),(870,1058470169930997930),(873,7084400972808057208860),(880,1067455927635230867),(893,4612231017210795769938),(894,864776896872185889),(895,869297544702107808),(899,1044962122311188615),(900,7084252339178893434944),(901,1139543762806513837),(905,409871001766641678),(912,1089994819580321997),(925,1094498969231794357),(926,3539038),(929,213856219643910),(930,8486502186836680622214),(931,11342561415),(932,106115221364881),(933,213308745809960),(934,34456525915544702910005266),(935,222652312666118),(936,224851335921670),(937,224853617901608),(938,1896046233139953702),(939,5111773884190569820362239156502682),(940,3514655),(941,8228076619823156764810),(942,132506990682324),(943,3318025),(944,11408826383),(945,12483526683),(947,1049465169229701263),(948,9335147007963584495797),(949,3186967),(950,1824026575072108616),(951,106115422855328),(952,3318043),(953,8043627195683594010770),(954,3514653),(955,3383583),(959,105563317608481),(960,76473745609628124609700009),(961,614090803299794664214959431761),(962,218256548134952),(963,220455571390504),(964,9150422813660022513722),(965,106114483200145),(966,16309272759),(967,9298275989428407902297),(968,136349643186265),(969,129207784521867),(970,916110692163142766871758602312),(971,138548934877277),(972,76171477306278366437417128),(973,8892393606850322595992),(975,3186995),(976,14757656497436332810258),(977,14020660539481039536188),(979,3383607),(980,8965959893569615552647),(981,4169401061505166336032),(982,5111781311226121239392990786945180),(983,3547447),(984,36269877760486248263516184),(985,76171477306278366437277864),(986,3449203),(987,3416379),(988,106115154313369),(989,824242854582960266),(990,299615645646426783814875996192),(991,15053052124237174284313),(993,122059683872903),(994,76473708761179822224801975),(998,8117288054694580748349),(1000,3547457),(1001,1657439569421631592),(1002,3099395317538511470598),(1003,76171182131347188388020363),(1004,8265123232005697019962),(1005,222656742391880),(1006,224306009833544),(1007,76473745663680668939780263),(1010,4464621029226762141752),(1012,3383631),(1013,4169319985712998858769),(1014,3514703),(1016,9298244509318174310569),(1017,114852565094406983399596124),(1019,869289297358069913),(1020,53330676514872),(1021,981886983817609243),(1023,3383643),(1024,111225787599529899735777297),(1025,3514715),(1027,4612208498113751269468),(1028,940872213253382008009491488797),(1034,16174096465),(1037,3383655),(1038,3449191),(1039,3481959),(1041,309521584070648513799190675530),(1043,3023211),(1044,3416427),(1046,3481963),(1050,128657693171867),(1052,130302598029450),(1056,4612194984015461744688),(1057,309521584107542002496432750657),(1058,1121523315305357481),(1060,69290999354743899089812306016181125146),(1061,3416435),(1062,1058466322848465038),(1063,127008761438343),(1064,1139542662825058485),(1066,1121529913650503849),(1068,11806208973589243494429),(1071,1896081971361808440),(1072,2842718),(1075,481935743771099215),(1076,9076897096180008960212),(1079,1103504516803125429),(1083,423374103127654432),(1084,3383667),(1085,3407966),(1086,3440734),(1087,3473502),(1088,3506270),(1089,2629726),(1094,103366643605651),(1100,76473524289237686672859340),(1101,1094477526137757831),(1105,1099011914909311159),(1106,1121529911972421813),(1108,12765628834750780792858),(1110,9298280544713001541833),(1116,76171477315281164759933111),(1130,599233709365912279163365113994),(1135,130304208887976),(1136,626472622208528145703354466485),(1144,1139516820879220896),(1157,5030617005654268512698271096111256),(1162,869296445190471852),(1163,8191345281054136311891),(1164,8302034752693836390545),(1197,8043483029360240492558),(1199,119311240405196),(1200,1112522711509680185),(1201,2629919),(1202,1842040971433844776),(1203,9150621011627119288416),(1205,15906218150),(1206,9150666047626010296409),(1208,28412155089901337406783502),(1209,3449209),(1210,3088705),(1211,1445722008624889912),(1213,11806425149669892161553),(1214,842273747645841542),(1215,12953297049),(1216,299616551934922590019721297952),(1217,2454451367624149564049094705676313),(1218,299616551934922587820161171488),(1219,1585320401054597152),(1220,1585320401054597185),(1221,13872496542763753201752),(1222,3579064711049474424854),(1223,3383390),(1224,544999332895195192),(1225,436900847076114464),(1226,436900846807679008),(1227,129205167120553),(1228,6936818046562217599110),(1230,4243233078744483151910),(1231,1107986125593845910),(1233,4464634545523806421080),(1234,1855549574715605048),(1235,1058466873409683663),(1236,74962477695182193261347014),(1238,8191331766408306016398),(1242,129205166981262),(1244,1094478076094898346),(1246,423369154989801494),(1247,1107986675684237335),(1250,1094477525801844870),(1252,11437526296992653131814),(1254,1135043461982617785),(1255,15839617163),(1256,132506923147403),(1257,1288082823433101326),(1259,139104596893867),(1260,4612194984015730294826),(1261,8154325639884241059904),(1262,9335137998015416770772),(1263,136905372827879),(1266,28412155107915735916265486),(1267,106115288629401),(1269,1139513522008596634),(1271,55314591967526261657600136),(1272,3514721),(1273,76171255940846431783051471),(1275,3481935),(1277,3449143),(1280,29319845736440270149648410),(1283,102814874558598),(1284,1013431426891784399),(1285,1139534415280070816),(1287,139103322218696),(1288,15503646890),(1290,1687647),(1293,1035951624051876045),(1295,1292563883072208918),(1297,626472622208433566263493066932),(1298,100065961238662),(1299,139101174341792),(1300,136352328237113),(1301,139103053766856),(1302,3416445),(1303,213310893555784),(1304,74659471382438652375736473),(1305,1139547611231617208),(1308,240188780772721979183956623392),(1309,102815814008966),(1310,15772115110),(1311,129758144315579),(1314,1139547611231699122),(1315,1094504467595583658),(1316,16510623951),(1317,3416411),(1318,1139547611231748312),(1319,136904834941030),(1320,1108018014988058793),(1321,1139516820677787808),(1322,123708011643033),(1323,123708011634841),(1324,1785951),(1325,990912328639307915),(1326,127558852591799),(1327,127005875323022),(1329,121508115734677),(1330,1835103),(1331,8634085096041432768608),(1332,116560246309013),(1333,12550545547),(1334,13893066891),(1335,1117025214578606248),(1336,12282306702),(1337,51679194169358),(1338,9076640358562769608851),(1339,132505715474633),(1340,16175014089),(1341,3481969),(1342,1135030266030686301),(1344,129206173802669),(1345,1135039063399211180),(1346,3383659),(1347,10469515297),(1348,309521583996834513706558292024),(1349,8523395675534191083655),(1350,70730351783723065270190218),(1351,770203506942501000),(1352,1135039612953886892),(1353,9298244509315087302825),(1354,1116998273120780461),(1355,70730351788228314701971594),(1356,37783211921949166198521888),(1357,37782916841616125345742908),(1358,1670897591410032720),(1360,102816753819802),(1361,37783396497499936803749944),(1365,1135043461982617789),(1369,16576872550),(1370,16712130674),(1371,16576872562),(1372,16577388658),(1375,37783101309053563100954672),(1376,1441255788969918496),(1378,1392679),(1379,76169447916704787735085212),(1381,132505379938511),(1382,129207784136843),(1384,129207784038539),(1385,13872496541113814548536),(1386,1139543212648317098),(1388,136902151209129),(1389,15772115086),(1390,6490997537323797552339409535696928),(1393,16712130787),(1394,16577749175),(1395,1117027414004408500),(1398,8191345281055680061587),(1400,12684992654),(1402,91269868142731),(1405,134706416476306),(1406,106115490046121),(1407,135797739970659),(1408,139102986403949),(1410,2535600816102142037683230346780724),(1413,9113705002739697311904),(1415,1139544860908855483),(1417,14020088508102268911676),(1419,13577366650333239574576),(1420,1013431426891849928),(1421,121510599164104),(1423,2015327),(1425,136904298930380),(1427,71333707672649395509747776),(1428,76171514222288910174322900),(1430,123709890977992),(1431,8634112159971199967296),(1432,75264709168105197135397064),(1434,1914089222441615402),(1435,1085491219147604166),(1436,12953493664),(1438,136355885326525),(1439,128107333427404),(1440,69955613352619129058611967535671074854),(1441,1121531562649469097),(1443,1094477526070542490),(1444,1013431976714641568),(1445,1139543212648243404),(1446,119857236893723),(1447,119310837670039),(1448,106389641527148872540094481),(1450,1094477526070509718),(1451,1058466322915647686),(1452,1139544861244612796),(1453,1121531563521802409),(1455,851278746333962378),(1456,1094498968359362743),(1457,1035948324778795213),(1459,8302034753246612430993),(1460,4612231017210527285304),(1461,436900847076180000),(1462,423388948615282714),(1463,1950089428668399638),(1464,1108012515953549478),(1465,1292566082363932698),(1466,70730351792736862400528588),(1467,28411823044005510519111694),(1468,11806479192865420607517),(1469,13356005721448725102666),(1470,136905372786896),(1471,869297544769020057),(1472,4612194984016132948048),(1473,1121530463204991160),(1474,123709622419609),(1475,1013431426220679325),(1477,12765628834750780792861),(1480,134702725243050),(1481,1108019114164265138),(1483,62871522074282909435568268),(1484,12765709902292852490266),(1485,999913480378343563),(1487,13577312604388663763017),(1490,51679194202134),(1491,423381797829787665),(1492,13577312604388730871887),(1493,8966176068551893532811),(1496,4381495706021261461097490666356870),(1497,4612122919274195189789),(1498,563013732344250460),(1499,4612208495364301111387),(1500,563003285842886688),(1502,1139534414675976345),(1504,8302034751047790174353),(1507,129205167079578),(1508,436899747295928345),(1509,999913480378728583),(1510,70730351783723615630491846),(1511,1121530463808970936),(1512,1013416031648415897),(1514,69520909405732027682111622),(1515,1067476821644869837),(1516,13208413754460270772294),(1517,9076748444953826705555),(1518,1121523315976634537),(1520,8966176093294126809288),(1521,9076843046387410649288),(1524,1121530463808970968),(1525,1139547611231781084),(1527,1080992019110232231),(1528,5111783788617652277633343510970535),(1531,1558296054712582203),(1533,11806208974138999283737),(1534,599230082477696399194557923467),(1535,8707921672962785788108),(1536,423371354281492506),(1538,1139544312227045589),(1540,1013431976244936864),(1542,106390084249006641569333277),(1543,1085491220020134095),(1544,16309346526),(1545,1288072926284955665),(1546,11806208971389683367961),(1548,9335151511563212128460),(1551,106114483224733),(1552,12765709907790410670109),(1557,4464535439940503601184),(1559,74357535129494363737350322),(1560,1139540462862344379),(1561,133606166765787),(1562,999920078253408339),(1563,34759974995184208725999622),(1564,1589806406616678432),(1565,16711999710),(1567,16174940269),(1568,1080994218401956011),(1569,76171182131347190535807180),(1571,11409776786),(1573,76473450479738995181469900),(1574,15503966391),(1577,37783101318056363772248104),(1579,76473745650166570851860680),(1580,1107986675685204118),(1582,999920078252826699),(1583,75264709154589450182443208),(1584,132506923630765),(1585,4612109392530448449568),(1586,34155991687204313848217632),(1587,1139543212648267957),(1588,9335169527061367455956),(1589,103366642786331),(1590,544757697290793403921059741836),(1592,8707921672962987213006),(1594,139103053611165),(1596,9335169527061367455961),(1597,113652604392412726822567977),(1598,8670969634721742938251),(1599,1819482840048697383),(1603,1012735900909727103666564030482),(1606,1108012517094400166),(1607,76473524199153047258488986),(1608,1089975025887764626),(1613,1855518784363036704),(1614,8929224051753676865738),(1621,1085494518890528969),(1622,999920078253408331),(1623,73148756843296081651073229),(1624,9335169527061703000269),(1626,599233709365916789913710870732),(1627,1094477526137757862),(1628,36272091640008663774887976),(1630,136902151209143),(1635,9076843046387410739406),(1636,136903761952921),(1637,14832836817),(1638,76171514222288910778302665),(1644,9335169527061300076717),(1645,1139547609687875765),(1646,8929070911221921120426),(1649,522480785271013458),(1650,9076640358011872919699),(1651,1121529912375042229),(1652,842273747780214938),(1653,9076892583234062663827),(1655,10551960978765352484889),(1656,986402131404865678),(1657,1094478076094898330),(1661,106115422945453),(1662,599234011597371693571340099786),(1665,8486502192334641946826),(1666,1058466323519676623),(1670,76473745677191467822153941),(1673,8929224051753676824781),(1674,1842034374364004401),(1675,1139516821147631786),(1677,121510599155912),(1679,517249969341432040698140380590894528208968),(1681,8966117539350199099539),(1683,15717917421066073294323718),(1684,1094477525197996179),(1685,544992735825428536),(1686,1112516115446710407),(1687,1121523315305160857),(1688,16510574799),(1690,130306356682952),(1692,626472622208523650349258932396),(1693,8965964399367460831366),(1696,133606166765775),(1697,544755279439118145865691332752),(1698,28411823044005510519136270),(1701,76473745654662473696542925),(1703,1121520016837714127),(1705,1135041812513890484),(1706,623997044508990752148120076468),(1707,16711925943),(1708,1630397080600928354),(1710,1121523865061097655),(1711,116009685147786),(1712,103366643630219),(1714,14020088505352482938909),(1717,11806479223652350337056),(1718,114859759342597481028821024),(1719,13892927633),(1720,222657211752454),(1721,123709890822301),(1722,842272647530389658),(1723,135805324288170),(1724,1108019114164297941),(1725,15637758121),(1726,11141259399),(1727,132506721820814),(1728,999912930287337611),(1729,119861331779730),(1730,73148683056319786812907727),(1731,999920078253801619),(1733,1112509519048122522),(1734,614092919657974896442501152946),(1735,8670987648019868377226),(1736,106114214789273),(1737,106115020071065),(1738,1094478076094660755),(1740,8117414157133615882380),(1742,13892894865),(1745,1121529913046163637),(1746,15503540393),(1747,103366643761299),(1748,132505983910093),(1749,544755278406032920444406988938),(1750,1288079523354746894),(1751,1117028513717313716),(1752,9335052420824927109274),(1753,623996742093032377857200488651),(1754,8892330556458291241158),(1755,1117025214578606253),(1756,98416425255046),(1760,801725404456427581),(1761,1612398074918617126),(1762,76473561110659443088392348),(1763,13651113095330943262802),(1766,1612416766616289318),(1768,103366643785883),(1771,133055739748498),(1773,1085489569880154254),(1774,1121517267387154527),(1775,128108541304966),(1778,126458401448070),(1779,12617998509),(1780,129207784546474),(1782,1004403333560213654),(1783,12617998506),(1784,76473487157030168680571050),(1785,9335169527061367193780),(1786,102816418193576),(1787,1107986125593714823),(1788,76171477328801312108126386),(1789,5903647236803349512281),(1790,102816283992218),(1791,8191340768108727459987),(1792,1040455772025577638),(1793,9076838540037661704326),(1794,102816753819818),(1795,12416532649),(1796,121510666330258),(1797,1139547061341700269),(1798,102815948292238),(1799,101716235460750),(1800,1135026963334570077),(1801,132506722246868),(1805,136902151184556),(1806,1139547611231781052),(1807,51989713904173907562283144),(1809,9335151511563211866284),(1810,9335133471323024957600),(1811,129207784521915),(1812,614092919658015431038170742962),(1813,102816753746090),(1814,869298644482203818),(1815,1135028616763613340),(1816,136902151053472),(1821,9298244508215709892779),(1822,9298244508215709892774),(1823,121510196109458),(1824,1013432525933666450),(1825,11342585991),(1826,93469830946951),(1827,123709286916241),(1828,1237127),(1831,1139540462124204220),(1833,75264709168105197135134887),(1834,12987016787981905813536),(1836,13577348635934797389872),(1837,139101174456504),(1838,132506655137993),(1839,128108608643242),(1840,481935193277063182),(1841,70730462473201304657838284),(1842,1392655),(1843,1139547610761617589),(1845,1139547607875936425),(1846,8892344075504718643412),(1847,1121523865061089449),(1850,8191345281055680061597),(1854,1058466322915647630),(1856,3579091724402445123609),(1857,1117024664621293736),(1859,123155503849561),(1860,106115154387104),(1861,1080981022584717456),(1862,136354475475033),(1863,9298212923638247186507),(1864,139101174431917),(1865,1360011),(1866,1117025211424104621),(1868,8892344075503443116185),(1869,15637749902),(1870,70730351783723065471516810),(1872,1135044011470176425),(1873,1121520015226929305),(1874,842270998061596815),(1875,1053967119455453351),(1876,846779544618852486),(1877,134705946517685),(1878,111230510303786039700488240),(1879,1013430323420307610),(1880,65288783476248604570755208),(1882,75263159357832243644145800),(1883,106114214731921),(1884,76171477328801312108085426),(1885,102265051635847),(1887,130304678666410),(1889,9150454358654328348824),(1891,139101174423733),(1892,1139516820879147176),(1895,130307832889510),(1896,106115490046133),(1897,869298094457847976),(1900,319503),(1902,981899631557959818),(1903,1117025214578221223),(1905,10403070091),(1909,9187586561771723751605),(1911,9298240006267967209642),(1915,138546586230899),(1916,138554706436213),(1917,13355924648408021327914),(1918,15772123323),(1919,981870491076845706),(1920,15772000422),(1921,1013430877135913114),(1926,106115557187752),(1927,828762948696875158),(1934,1139540463198101692),(1935,129758144512187),(1936,842273747646120104),(1937,9298249016208954138736),(1939,8486515703133456908449),(1940,135803579220103),(1942,986403781008244890),(1943,8191345281055143190685),(1945,1099011913835569335),(1946,6899906535768945041562),(1948,74355837817346209910939783),(1950,995412080042664082),(1951,76472860120873839417770122),(1954,1107986675684991111),(1955,1121531561172869304),(1956,9298262511619103187123),(1957,102816283992203),(1958,9076640358562769748115),(1959,9076626847213796155539),(1960,1058470169796722827),(1962,127005942538418),(1964,4612231017210527318076),(1965,4990074455159214701362999068164122),(1966,1139544861982597307),(1968,132506722246863),(1969,71032730772026571004960902),(1970,120409073991835),(1971,129208119943337),(1972,123708011520153),(1975,136901614297260),(1976,1139513522210095258),(1977,136904701649103),(1979,103366643785875),(1980,11409891463),(1981,86446239585475346231984142),(1983,352295),(1984,1139547611231748280),(1985,9187577554573475643545),(1986,8265123242997524987979),(1987,1085484072456224913),(1989,132506722099345),(1996,1013431426757140633),(1997,1013431426757107740),(1999,101717107957930),(2000,136901614207129),(2001,37783101309054662545375249),(2003,1058470171944239243),(2005,1837537373954220104),(2006,96723216019022082289926176),(2008,846779546430816403),(2009,100617394946215),(2010,842259452384067718),(2012,1094495120135913672),(2014,8966117539901095764115),(2017,9731956831),(2019,1837514832891961416),(2020,106113677860892),(2021,13892927627),(2023,8191291231262544642186),(2025,940892767501396916500603691105),(2027,13892894855),(2028,113809252540550),(2030,12282085511),(2031,123709890977820),(2040,9187586568371209437337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c498891719c5 0x2ecc5dc85cd0a92 0xcb64a3894f16d6 0x221f8c2230fad) (w 0x8943208eef0dc2 0x6a419643f187e2 0x2564791895507e2 0x175c01c83af00f2)) (q (w 0x210c582870080f3 0x247c77c8d6b0bf6 0x1f1c42d88f71252 0x13f427b8039131e) (w 0xcb409688f6865b 0x1e3403c89230072 0xcb601c801280f3 0x1cbc2a1407980f2))) (q (q (w 0x175402f88a30aee 0xebe5d5834f06a6 0xfc61a883850aa5 0xe1c0b4860b0011) (w 0x7947078cb68c17 0xe041c2805503b2 0xa2411189b906a6 0x1bc414483ae8dc3)) (q (w 0xfc410f8552875f 0x67450388c087e3 0xebe00383ae8aa7 0x4623d2c97d069d) (w 0x1a7a3ebc0d90366 0x154442588f9186a 0x17344c9887b0a92 0x3d4447a88ff08ea)))) (q (q (q (w 0x76448181e51f96 0x175c13488fd1182 0x1f8611183530512 0x246c46285511ca9) (w 0x345426847e39212 0x2dac461847f0fdf 0x39523fec7ab132a 0x13f448488c50fde)) (q (w 0x29b41d482fd0ffa 0x21dc4c787c71016 0xe1c1c083850fc2 0xe4111835106aa) (w 0x21dc11d8e588fc3 0x136c3ee8d150ea6 0x1f944d1830105fa 0xcb217ec98f1076))) (q (q (w 0x89c7d343018fc2 0xc061808078844f 0x2dac23d847f05f9 0x1d143f142fd932a) (w 0x5040a4898f1016 0xe4009805500ba 0xbac78743018602 0xd541c283a903b2)) (q (w 0xa1c3d282111ee2 0x14043f0c0091156 0x263c3e388f705fa 0x1e4196891f0072) (w 0xa1c1a947e38602 0x1c2447c47ef844a 0x3da17ec2fd16d6 0x2e94517800d0ed6))))) (q (q (q (q (w 0x246c46285071b5a 0x13f407bc8810eb2 0xaf417e850109ee 0x4940a3813d123e) (w 0xe418080090162 0xbf601c80130fc6 0x182c180c1a90df9 0x1bf62bc85408c17)) (q (w 0x23f2305c60b0025 0xe1c3d247098352 0x1e401c860a8ed7 0x6a42a9407985fa) (w 0x5641f842fd8026 0x249c03c89228aa7 0xa8e15183a880f3 0x182e378828b19d5))) (q (q (w 0x1f721d7c3af0791 0x192431a43c98a9a 0x12dc21782768fc7 0xdac2928bb50d36) (w 0x21ec3d189291df2 0x263c435887d0f6a 0x19245db4277924a 0x3a4c76f89291df2)) (q (w 0x246c1d780790aa6 0x14960438252875f 0x264a2a9cbb91251 0x9de2a785cd04ee) (w 0x24823fec7ef0011 0x23dc48f892504ee 0x154c27b84fd1252 0x154e2a888c484ef)))) (q (q (q (w 0x1ff413b876b16d6 0xaf401c8333075e 0x140444187e09023 0xaf413b88f71022) (w 0xebc3fe83330072 0x3e417042778f1a 0x9de13b891a875f 0x2f3423284390d19)) (q (w 0x9de13b832c8873 0x36da3f0c1e5049d 0x1f1c56e48118cbe 0x35843d24813931e) (w 0x1ff420e8bfc8f4b 0x30d4671441d8fde 0x24847ac85cd0a92 0x24a448f89251df2))) (q (q (w 0x206613b87a506aa 0x20643fe82251f4d 0x141240cc2770bae 0x2b2c22645058e62) (w 0x32c425f84210782 0x2428285410a86 0xe0420e81d902b2 0x9dc40c8e0b0f4a)) (q (w 0x33c5ed427780f2 0xe413b8012883b 0x11361c9817c84ef 0x9da2b3c1290acd) (w 0x52400442778f1a 0x51c0044731828e 0x2dac2a9891a9033 0x9dc00481410aa7)))))) (q (q (q (q (q (w 0x209409e8552904b 0x2dc293455384ee 0x3dc2a88ba51006 0x3de48d88c51102) (w 0x49415e80090282 0x13f427b850104ee 0x4f407b48258aa6 0x9dc09282bd104a)) (q (w 0x154c27e84f70a02 0x3de19682770e62 0x9de02e80550e89 0x154e06580cd0d75) (w 0x23da412c457083d 0x173477d48318352 0x23fc421c8f51067 0x1e340d4890311f2))) (q (q (w 0x2ac24c887b1052 0x1a404382ff041e 0x1c2418081950a4a 0x12662d28039034e) (w 0x23fc48385cd0df5 0x34425981a91206 0x1c243fe82870ed6 0x1dfc00480d901f2)) (q (w 0x126419686fb8602 0x1e3401c807901ee 0xbf607b803905fa 0x15cc05580331f0d) (w 0x14940348087151e 0x12643c686fa8933 0x1dfc2d281a70602 0x3dc0ca82fd0072)))) (q (q (q (w 0xc040a1832d00f2 0x3de01c80f705fa 0x23c3a24143924e 0x12f40a842fd8832) (w 0x12662088b22865b 0x28542b9c1ef1fad 0x1c2645c889a8df7 0xe046d783bd1b61)) (q (w 0x1ce43998c69068e 0x2d6242ec58f052e 0x105c3238c43068e 0x163c0a88bca90db) (w 0x88c1a9487394ca 0x225641189249107 0x3a44458c2d91d9d 0xe3c0e748b58ce2))) (q (q (w 0x1ccc39c8c690dbe 0x217245ac6ed116a 0x51c14383531882 0x29645328a150e42) (w 0x22d4009485d8dda 0x2854390829710ba 0x2c7c52c8a65060a 0xa7a42ec6fb0012)) (q (w 0x2a144b9883b10d6 0x208c5bd84fb1056 0xa7e2e6864b0bf6 0x21ac1e1881b17b1) (w 0x152450487f308ca 0x1734532858f1b0e 0x1c941d288f6916b 0x21ac51887011cb2))))) (q (q (q (q (w 0x2a1445589731076 0x10045bd829f1056 0x249477c85cd116a 0x17ec42e89290c96) (w 0x248458f86ed124e 0x29941828a150e42 0x24491891f14b2 0xa5c6c3429f8df6)) (q (w 0x2414f841713e6 0xc142eb86fb0b1e 0x306214fca1514b2 0x1c8414b8a5b15f6) (w 0x1c52c8a65142a 0x1c0a48bfc852f 0x150c2b484c890bb 0x22d6532858f0a8e))) (q (q (w 0x2964003841904ee 0x163c37d829f060a 0x29ec3e9429f942a 0x262c20088631a06) (w 0x192c2c784f51046 0x209c33f43058bf6 0x2a746e347d38c62 0x2b9c5ac48238c96)) (q (w 0x15b463c81d7048a 0x209c6c28670904f 0x1c842b6858f18f2 0xefc657486394ca) (w 0x2e6c3c688b49173 0x1bec2c780090832 0x296414f8a65092a 0xdf41c581ce916b)))) (q (q (q (w 0x11340ec41cf8f8a 0x8ac37e87e10186 0x73c0e38571027e 0x37942358fc300e6) (w 0x2d2c2ea860b104e 0x303c2e28b23170a 0x2d8c37d858f0ada 0x296414f8a65092a)) (q (w 0x36ca09fc8b5000e 0x2d8c5918f270d42 0x73e52c8a65092a 0x77c2e28a771631) (w 0x296453284950b1e 0x1eb4458879a8457 0x12545b18a310166 0x8ac0e78c0f0ade))) (q (q (w 0x1bb452c858f027e 0x2ce532829f1492 0x34410c80db03b1 0x3e4009828706a6) (w 0x14cc29b80b3038e 0x377c30e8fc31b6a 0x22d437d868f1bb6 0x303c2b483c10ade)) (q (w 0x2d8c09f822b039e 0x299452c858f092a 0x377c70940b3853e 0x303c2b480b316ae) (w 0x1bec09f822b039e 0x296414f8a65092a 0x340c20b8db28167 0x2ce0598a14827f))))))) (q (q (q (q (q (q (w 0xa7e20c8b9b0a85 0x2ce05986f3163d 0x244545444d91b2 0x242c781cf0c17) (w 0x182e2c7860a839f 0x248c3058895123d 0x249c27a8009039e 0x248449487211646)) (q (w 0x285452d8a650b8a 0x73e2c7853f0802 0x73a305c0b30021 0x73e2c7860b15da) (w 0x33c2f98ea508d5 0x33e1f683f9019a 0x247c09f88951245 0x327428e8401019e))) (q (q (w 0x182c0e784df0992 0x2c8c4938b8509ea 0x299450a87210b1e 0x33e49085d91252) (w 0x28542c786a119f9 0xe4c1c08eba839f 0x183c30881d911c2 0x2a2c1e8801b0be6)) (q (w 0x1bee37a8b1e8727 0x209c2ec80b30726 0x2c8c0e780cf10c6 0x150450a8a650e42) (w 0x2bb400843938b1e 0xa7c05983930012 0x14721c9c58f142a 0x218c1c984df14f2)))) (q (q (q (w 0x2e1459181cf019e 0x17045328a150e42 0x1f4a067ca650b1e 0x19c20e7c64b0b9a) (w 0x71c1be8c311d86 0xbac1d983748727 0x25cc392870306aa 0xece41e883f145a)) (q (w 0x19fc37ec5f90e0d 0xecc383c9230c96 0x248c3258927089a 0xc1449243b389ea) (w 0x2bb400483b3123e 0x296c29f84550c16 0x11bc5c285bf09be 0x54424a89230912))) (q (q (w 0x163c50a8a65019e 0x17644938ef91252 0xaac27943059242 0xd541a682931722) (w 0x28b431a8725041e 0x1c1c41d883d150a 0x2bb420084550012 0x11bc0598a5b0a7e)) (q (w 0x192c2ec858f02a2 0x33c24a89231242 0x221d9ca1514ca 0x163c1e8845510ba) (w 0x16fe20c885c87a3 0x12542478d2d1351 0x14f432b472194ca 0x1c941aa87210802))))) (q (q (q (q (w 0x20ec41e8a85145a 0x12fc1e880090e0e 0x17640a8846f0766 0x125449189210c96) (w 0x28542df8a65019e 0x317441143b38b1e 0x163c2fd8925039e 0x33c24a892308de)) (q (w 0x3be44948a1514ca 0x182a32bc921124e 0x195c48f83050766 0xc164938ef91252) (w 0xf4400480911099 0x361c067860b18fa 0x175c50a858f0d42 0x33c24a830513e6))) (q (q (w 0x2992182ca1514ca 0xece50a83051ee6 0x1f6c3e0856506e5 0x99412e81d10f0a) (w 0x2c5c392872304da 0x1ed441d886b01a6 0x17fc2fe882b150a 0x192c2e681cf16f6)) (q (w 0xac408780e484db 0x17e435e871909e6 0x2c7c55a81cf04da 0x182c199814515da) (w 0x11bc2a0853f0802 0x133424a8923089a 0x24a424b888f02a2 0x163c6ee80cf1a9e)))) (q (q (q (w 0x24845328305142a 0x1032087c3b3123e 0xd543f38abf084e 0x9a413a834d0ea2) (w 0x18cc34f820f0096 0x20ec542887916f6 0x1c62025c64b162e 0x38343a38e1b0c46)) (q (w 0x3ca447b84570a7a 0x24005804b04ca 0x2ad42e6860b0b7e 0x12cc25f8afb1662) (w 0x24841d9891f021e 0x123c23784490a42 0x54424a8923089a 0x353c4948497111e))) (q (q (w 0xc1450a858f019e 0x30ec2eb404b94ca 0x1254182804b13e6 0x285453280cf0b1e) (w 0x99437e8c648097 0x245de88f705ea 0x182c2b88aed0726 0x11bc059853f08aa)) (q (w 0x223c491844d0912 0x282c0ca8927092e 0xa5c2ec858f10c6 0x299406784950096) (w 0x306427186fb142a 0x12540a884890166 0x2854532804b019e 0x31f43e18008821f)))))) (q (q (q (q (q (w 0x43c3508d870c16 0x1d02087ca150b1e 0x150c305886d15c6 0x43c62b86d90d42) (w 0x123c24481510096 0x163c50a80cf092a 0x23da025ca5914ca 0x299417c82f50302)) (q (w 0x361c7e740cf889a 0x43e2c78a15053e 0x2440048fbd0021 0x18d410782530303) (w 0x192c569885b150a 0x4fc06784011246 0x171414f810f123e 0x2cc5328b1f0dde))) (q (q (w 0x248450a858f0096 0x4fe27a8929124e 0x2a240e7c2f91155 0x2e1458f86ef123e) (w 0x11bc24a84891246 0x12c53284f5027e 0x249c490844d142a 0xaac072413f9252)) (q (w 0x70c2798d8d017e 0x1c0447b86bd037a 0x20fc3e8897312f6 0x247c2fd867f108e) (w 0x12f42a08b1f0dde 0x5440ca80cf111e 0x17042e1846f092e 0x249c2c7804b0166)))) (q (q (q (w 0x4fc60789230c96 0x24844948a65142a 0x36340af8b5e81cb 0x12f436a8d8b0e6e) (w 0x163c0c0413f8dde 0x26b450a804b0166 0x286c09f83c107da 0x171458f86ef053e)) (q (w 0x12c2c780b30b82 0x4fe50a8a6501ca 0x1254244889902a1 0x29940728a15027e) (w 0x126408740e58096 0x3942c78a150b82 0x3504598413f94ca 0x123c0a88d4f0da2))) (q (q (w 0x1ba450a813f092a 0x3960258a6501ca 0x1a844d3832d021d 0x12c53280e5142a) (w 0x3f7c532404b94b2 0x33c2e340e58096 0x28540258a090b1e 0x73c38140cf94ca)) (q (w 0x43e53284f5170a 0xd4c2f982690a59 0x33c380860b0bf2 0x25cc31a820f021e) (w 0x21ac43887af150a 0x248c325872310ea 0x248472e84010a6e 0xf345ab84650bb2))))) (q (q (q (q (w 0x163c49386f51df2 0x24a422685490166 0xf0450a8a090ada 0x299402585690ad6) (w 0x15ac2e7810f963e 0x4fe5328a150096 0x100415f8dc308c9 0x2a1443c8b7b0d36)) (q (w 0x163c391886b1036 0x23da0c0c64b0b9a 0x2a6c1aa83710762 0x1c641f784650802) (w 0x163c17581810d7a 0x220c0c64b0b9a 0x23941aa85bf1bfe 0x15242c78d651626))) (q (q (w 0x27cc490864b01ca 0x2c7c0878ae3142a 0x15b4494813f1246 0x18ca0e7c04b14ca) (w 0x206c54285e31efe 0x248432585cd10d6 0x4fc4918ae313e6 0x24a455a86eb123e)) (q (w 0x12c1e18a150ada 0x9b60878b1f14ca 0x20bc13480f116dd 0x23dc5bd834f0386) (w 0xd541b884010a6e 0x359458981cf11ca 0x2c2c05983cf04da 0x24840c0864b0b9a)))) (q (q (q (w 0x4fc4918ae313e6 0x2ad459186eb123e 0xf040728b1f021e 0x24a450485690ad6) (w 0x28542268a650ada 0x84a0e7c04b0a92 0xd3c0e1821384d2 0xdc43d788e511ee)) (q (w 0x2a6c417835506ce 0x1194200853716f6 0x17343258181039e 0x4fc49189f31242) (w 0x2b8c3758b0b123e 0x2c7c0878ab51646 0x11342a480b30b1e 0x2854504856d1252))) (q (q (w 0x12c2b4856b0782 0x22aa087c0e514ca 0x15ac17c80cf170a 0x33e226804b14ca) (w 0x163c1e782fd0011 0x15a42b583c1142a 0x239209fca650096 0x163c09f8d651a46)) (q (w 0x29942b689290a92 0x60608780e50096 0x239435c80911389 0x73e3918d650d7a) (w 0x175407289290a92 0x163c6ed810f0dde 0xfbc59b84190a66 0x28242b68b1f0d1e)))))))) (q (q (q (q (q (q (q (w 0x12c2b4856b0782 0x1ae2136ca1514ca 0x23dc35e8a310426 0x1ebc4b98b790e02) (w 0x2cc43a88710fa2 0x24a42268a150ad6 0x3940258a650ada 0x2c7c49380cf021e)) (q (w 0x84c61f826c8427 0x17e41f78b370a66 0x2824115868f032a 0x15a42b583c1142a) (w 0x1bbc2ea8a650096 0x2392115c10f163e 0x35941aa85371b2a 0x6541098b130302))) (q (q (w 0xfb409f8b0b0986 0x15ac1e08a150a92 0x17ec2ea80e50ad2 0x43c58f86ef123e) (w 0x8ac491864b124e 0x29942b689291242 0xdc45fd413f8096 0x22ac43288f70fa2)) (q (w 0x16ec5c28ad30906 0x606532858f09ea 0x2c2c0ca8213039d 0x11ac29984190302) (w 0x17ec325813f08ca 0x24842ea822b1246 0x24a42b585490b1e 0x28540258a090ada)))) (q (q (q (w 0x249c06780e514ca 0x43c58f86ef123e 0xfbc43983d4819f 0x15a42b583c116ae) (w 0x43c37780cf082e 0x299450a804b1412 0x348c00840e5963e 0x1aac7968b9b0012)) (q (w 0x105c43980e51886 0x2cc2c78b1f019e 0x28242b685690ad6 0x43c5328a150096) (w 0x43c3748b1e8097 0x2dd2025ca590096 0x2c4a059c3bf097a 0x2484491892906e2))) (q (q (w 0x13b435b40cf918a 0x10d421040e589c2 0x4fe71486b4821f 0x46c09082b101d1) (w 0x73e1ba88d68303 0x84e0d2819b110d 0x8ae47d81a1115d 0x22a4136c04b10c1)) (q (w 0xa5e0cd88c684eb 0xa7e4608197114d 0x2daa17ec1a11141 0x12c63143058096) (w 0xdce21e8da8865b 0x264a1bac04b131d 0x66c17e43938096 0xece2028b7a85fb))))) (q (q (q (q (w 0x235a1e6c4a31781 0xf3e02581cf137a 0xc0447d819b1191 0x12c50f818c8603) (w 0xf560ca83b487a3 0x1aca14fc2fd053d 0xa146fa42fd8686 0x10360e987f087df)) (q (w 0xd3a213c1691a75 0x390c1f7c35107de 0x7cc6be443d884e 0x33cc02d8fb4889b) (w 0x7a41ac44559372 0x5a47da842686b3 0x120e29781d8884f 0xea4244c3551bdd))) (q (q (w 0x126617a8b40891f 0x12c03f826512e1 0x1f2c2fd84988967 0x14860258b6c89db) (w 0x14b61d88de713cd 0xdf477e453d86fa 0x33cc02d89b88a7f 0x6443b082cc8acb)) (q (w 0x15a602584930f5e 0x6322b5c04b1301 0x12c0c8418d8096 0x15c602585a68323) (w 0x64a0c7c04b031d 0x12c29441938096 0x149e02585268a53 0x14aa2c7c04b0b51)))) (q (q (q (w 0x12c227452b8096 0x114e0258452889f 0x29ca2d3c04b13c9 0x12c4b845a98096) (w 0x173e0258b768b77 0x2d422f1c04b1471 0x12c5b445ff8096 0x195e02589828c17)) (q (w 0x264234fc04b1379 0x12c39e46a18096 0x1ade025887c8d57 0x220237ac04b10f5) (w 0x12c43f46fb8096 0x1c1e0258c868dfb 0x1f2390c04b1749 0x12c4ca407d8096))) (q (q (w 0x4be025812e8e7b 0x26723b0c04b1701 0x12c4c2479b8096 0x1f060258e808f5b) (w 0x33ba3e1c04b1345 0x12c5da47c58096 0x1f9e0258f7a8fa7 0x30023f8c04b1eb1)) (q (w 0x12c7ad481b8096 0x209e0258c2a9047 0x2762415c04b1f45 0x12c420482f8096) (w 0x20fe0258876907b 0x25a420c04b1091 0x12c21840978096 0x78602581e08863)))))) (q (q (q (q (q (w 0x141a26cc04b09b1 0x12c5d345078096 0x21260258d44908f 0x1f92262c04b0989) (w 0x12c40347e58096 0x2136025895a900f 0x18aa316c04b0c59 0x12c606462b8096)) (q (w 0xd6e025835a90bb 0x2eca430c04b1a55 0x12c01c48638096 0x3de02580f68073) (w 0x1eaa03cc04b00f1 0x12c33e47ab8096 0x204e02588128cfb 0xb92025c04b0285))) (q (q (w 0x50e0ec8f211c0a 0x50c0f28e0705cd 0x137626e86fa8287 0x2c8a436c26d1841) (w 0x124c0c648719a96 0x21d615781d890e7 0x2d6a43bc19f1115 0x73445f48798da2)) (q (w 0x73647388e311da 0x7de129801b03ed 0x21ee24d868717fd 0x21f639f85b50e29) (w 0x1d9e127876704a5 0x224243fc4051241 0xc6c66e4881867a 0x396a18dce5b06fa)))) (q (q (q (w 0x24a418d82191c36 0x224603f81908637 0x169a44ac2190491 0x384a2d3c07f04ca) (w 0xbac0ad48998db2 0x8742ec48a18752 0x22be226824f1c06 0x163a06ac0d50b8d)) (q (w 0xeb2458c4710a9a 0x51479a44318862 0xc00380fc916b 0x111c221817e9177) (w 0x42e28c83c10216 0x3eac3a989650545 0x22f60928f348547 0x59408d8ccb014d))) (q (q (w 0x332c09148c382ce 0x4940c948c782ee 0x232624986aa8327 0x235e2e18a630235) (w 0x3b8a470ca2d0de9 0x44c05748ed800e 0x1aaa089c07102ee 0x124c0c848f38fa2)) (q (w 0xaac08880e69207 0x1440be817b09d6 0x5040038351069e 0x7045c285c880a3) (w 0x5f621a88248223 0x2d5a155c46304a9 0x2592275c3f307da 0x20961d683a903f6))))) (q (q (q (q (w 0x3d32489c08706c1 0xb447a549178e7e 0x2a5a4a3ce931283 0x1fbc4a4c1470192) (w 0x7bc4be47ef828e 0xb924a7c2e705ca 0x168a4aac6ed062a 0x175c43d495b828e)) (q (w 0x16744ef868b0d1a 0x2264388487b8b3e 0x16cc43848998c36 0x21c639f88990b5a) (w 0x175a137c26f13b9 0x1874709425984b2 0x4e409586d29133 0x25a612180ae8da7))) (q (q (w 0x76244cc8990781 0x107a4b7c01319b6 0x8f40ec4437886e 0x25c638a82af16b6) (w 0x4fa0fbc1f7049d 0x4fe35c86b515ca 0x32c20e7c363039d 0x1ba41d149798afe)) (q (w 0x2606074811a8747 0x326a4c1c54912dd 0x494390498586ea 0x14cc41a80d09317) (w 0x263e47983a88a67 0x10d631f843517fd 0x379a4c8c355131d 0xc541174993870a)))) (q (q (q (w 0x266e112848e932b 0x26765f183eb0bdd 0x268634283751075 0x2f2303c0f90c0d) (w 0x24224d1ca0f0066 0x189c12a49a78b3e 0x21062ab88409353 0xd544d5c8e10e49)) (q (w 0x1cfc7a7850e935b 0xe147bb450f8512 0x1ce24d8c929135f 0xe141f084071e7e) (w 0x37f42ce89b11252 0x53410c835087c3 0x4944548920880f 0x1bd4525840707e2))) (q (q (w 0xe144d385490b06 0x18c1f082870b3a 0xf860e981d70e36 0x1b32203c87f089d) (w 0x6f423e46cd843a 0x26c609587c49153 0x166a4d9c0eb0e41 0x67c45549b78332)) (q (w 0x23944bf8599033f 0xdec47b49bb8026 0x192434182651bde 0x24844dd8225147e) (w 0x11e42278401080a 0x3bf404249bb80fe 0x281c69485d6937b 0xbfc72280091b1e))))))) (q (q (q (q (q (q (w 0xdfc1c181d91b4a 0x26f60428225137a 0x27061738b4f0e2d 0x8946f78e2d076d) (w 0x258637889609387 0x271e37986eb1451 0x36942f28c6103b1 0x2b24e5c225049e)) (q (w 0x3ec24eac0890056 0x27544ecc009140e 0x8243eb49dd82d2 0x3aa400481d90062) (w 0x1a3c0b489dd1bce 0x2a1c0ca89d5140e 0x1f5e0ca83b511ee 0x19ca4eecd911e19))) (q (q (w 0x2bc1278447044a 0xe1c0ec8031040a 0x23dc0cd88c506fe 0x6543eb824513ba) (w 0x423ebc68f0d1a 0xed24efc0130f72 0x129c48e883113ba 0x1f5e0ca89df0fae)) (q (w 0xedc70382091c75 0xed4786837906fa 0x22ac0ca81a111ee 0xc4474a47d78fae) (w 0x441da83b70c0a 0x18160ca87d70026 0x231418f81971155 0x20c60cd88f68faf)))) (q (q (q (w 0xc402b8d7503b1 0x2ae03480af0156 0x44475881671541 0x24724eec071170a) (w 0x295c45541a98352 0x440ce8197123a 0x2ce2042c085118a 0xdec3eb4197832a)) (q (w 0x65c0ec83b5076e 0x2160ca80850ede 0x26c08d41979062 0x1bf20cecea902ea) (w 0x381c10787d7966a 0x24a4018864b0246 0x6741bf838703b2 0x4c3028923032a))) (q (q (w 0x6760cb88c5010a 0x18162d685851709 0x26f449084050339 0x2406c85591236) (w 0x23140ca81a11156 0x21400988f7032e 0x16062c08584833b 0x5dc6b985af0bb9)) (q (w 0xcc754811a8b0b 0x48a0b9cd7302e6 0x28c2eec2550402 0x5cc06e811103b2) (w 0x67400985590b0a 0x16744d3859f0c0a 0x2406c8581025a 0x21447b81a11156))))) (q (q (q (q (w 0x28e0ca8197118a 0x68445581950b09 0x4b40cb88c500d2 0x2aa06ec08511ee) (w 0x14bc06e80e31c8e 0x231400981950146 0x23dc0d088ab032e 0x22405340a3810a)) (q (w 0x391c06ec02b0157 0x23dc0d088ab01c6 0x6540cb88c5010a 0x5bc08841738146) (w 0x38c723817300e2 0x6844558197118a 0x46a0b9c08511ee 0x5cc302819d9c92))) (q (q (w 0x68445580a30056 0x21447b8195025a 0x672051c197118a 0xac09681950b66) (w 0x281c47b81a11156 0x4c0cb88c50146 0x1c40554173810a 0xac0ca81730222)) (q (w 0x281c47b81a11156 0x4c0cb88c50146 0x640534173810a 0x16bc0b385598236) (w 0x4b40ca81731f36 0x23dc0d088ab0056 0x65c46280a3140e 0x2aa096c0850026)))) (q (q (q (w 0x4b407181611c8e 0x281c0d088ab0056 0x23dc00981950146 0x6a40cb88c5010a) (w 0x23da042c08511ee 0x21444781a512fe 0x28c0cc88c48147 0x223c0cf8085111e)) (q (w 0x35cc2854085810a 0x25fc00940a39d32 0xb407d89ee8157 0x5ce7038118825b) (w 0x5cc00f80190499 0x58c1a381d9005a 0x5ce503838306fe 0x2920cbc54f0ae1))) (q (q (w 0x1014316419f82c2 0x643a341a99242 0x25ea285c0ab140e 0x144c44789231452) (w 0x65c48e86550146 0x1f1c47b808509ea 0x25947e345819016 0x249c27b84fd0b1e)) (q (w 0x65c2a78b990752 0x48448e82eb064a 0x1f1c405858111ae 0x2143bc87771496) (w 0x7540a2891b024a 0x2ac503802d03f2 0x1d1a2c2c8f70a16 0x494316c18f00ee)))))) (q (q (q (q (q (w 0x281c2c28831810a 0xc7c5bf45858156 0x18b6042862c92cb 0x20c60558831140d) (w 0x24432d81a91211 0x2141d682651246 0x223a0d4c07711ee 0x1ce43a381a90112)) (q (w 0x46c46b8165123a 0xcd4152870309ea 0x1f1c1d483ad046a 0x1df43bb897313ee) (w 0xc9449388310ef6 0xccc0aa808505d6 0x7540b981451236 0x142c503802d03f2))) (q (q (w 0x25942c2892911ee 0x17fc49141a98156 0x144c664891d0cce 0x1c0a152c4f5010a) (w 0xa9615289271452 0x25cc4058089111e 0x1dc0c7877b0eee 0x48427a8125010a)) (q (w 0x59439c87370d7a 0xb428581a90232 0x25942c28929140e 0xa923bec0ab02e6) (w 0xa9627a880b10b6 0x223c15287770c59 0x1af439c8121024a 0x6a408c81650e6e)))) (q (q (q (w 0x5cc503802d0a16 0x2ac4b285851252 0x29c1f98d34854b 0x59439c877d054a) (w 0x46409080e302c2 0x25942c289290352 0x5cc503802d0a16 0xacc194402d8156)) (q (w 0x257c05741a98e1e 0x3840b081d90cda 0x249c514885e854b 0x42c0c685150ef6) (w 0x6a4152811901d6 0x49404286bd09d2 0x59c057410b89ea 0xac08587371996))) (q (q (w 0x1a54164410b940e 0x1d2c1d684bb03f6 0x134c1b782eb0fea 0x67c08c80010316) (w 0x11c3918d6d0e52 0x28b403b80eb01e6 0x63c0c685290fa2 0x1e9c3ff8817101a)) (q (w 0x16040cb8a010eee 0x13d408589290a9e 0x51448d8125010a 0xb446c81730016) (w 0x24740558a070056 0x632488f70caa 0x1dc075819f0235 0x494042818f031a))))) (q (q (q (q (w 0x163c23789d48217 0x6408d42a58a9e 0xac05780ad02c2 0xac044819e8977) (w 0x5fc1598412833f 0x152439b819f0246 0x21425d846f0b1e 0x202c15289290056)) (q (w 0x214000810b0eee 0xb40b981451236 0x24740558a070056 0x14e42ca40018caa) (w 0x14e2085c0eb0032 0x27c40c7858f00ee 0xeb43e387cf0eee 0x153c085812105d6))) (q (q (w 0x5840b287391252 0x51448d8125010a 0x632085ca070056 0xbac07583ad12c6) (w 0x21408581230236 0x42e503802b024a 0x1f3c49489f1032d 0xbac0d483ad0e6a)) (q (w 0x67e27a88f7010a 0x29c49481670e71 0x26343bb846f0b02 0x2140758019031a) (w 0x5cc0a2891b024a 0x24740558a070056 0xa9627a80010caa 0xeb40c582f10e95)))) (q (q (q (w 0x6345cc87d1008e 0x1ffc40b836b031e 0x16040cb85e30eee 0x1ce411689290a9e) (w 0x464070816503b2 0x42c27a819f054a 0x51448d8125010a 0xac01688d902e6)) (q (w 0x195448e80ab140e 0x762085c00111ee 0x5860708161112a 0x33240ff8705124d) (w 0x62c1b780710e96 0x11c1d48d6d014a 0x1f44516897300ee 0x203c0c7818d1732))) (q (q (w 0x1ddc3ff8817101a 0x24a42a78581032e 0x46417581a90e6a 0x49404284f5054a) (w 0xac46c81451236 0x58432a891d140e 0xb447b80010216 0x24a2085c0ab02e6)) (q (w 0x16540b3854f0e72 0x3ac00c846f014a 0x584085811b0976 0x246c09280850002) (w 0xac0168173028a 0x195448e80ab140e 0x43c587f68003 0x391c0564001805a))))))))) (q (q (q (q (q (q (q (q (w 0x38c06c80ff0032 0x6cc19281230242 0x5bc053402d8062 0x391c07f85c90032) (w 0x29e0d980e301b2 0xf9c0c880d70b9d 0x3ac05381230402 0x1722053c0310366)) (q (w 0x46c0718e47021a 0x2140168a29014e 0xc40d9801111b2 0x2e12016ceb711ee) (w 0xb42d685b30226 0xe0c0ec402d8366 0x6cc302817b01c2 0x2e1403886550b5a))) (q (q (w 0x29c06e8a06814f 0x6cc2d98b8500e2 0x672053c6550022 0x6cc2e48e4701c6) (w 0x16bc2ac40ab8056 0xac055816702ca 0x2ae32a81b3140e 0x76206bc3830d39)) (q (w 0xcc057806f13ba 0x19540d98d730b5e 0x17240718e4681bb 0x2ac06b80dd02f2) (w 0x29e00881b3014e 0x16cc5c28071015d 0x29c018802d0156 0xb600881b30caa)))) (q (q (q (w 0x42d1808d0e8d 0x6cc0088145140e 0x27433540a7805a 0x1afc19787dc8157) (w 0x163c13d84fd09ee 0x1d4c2a4879f0ae2 0x8d40bc83350e96 0x202c1d48355053a)) (q (w 0x1ddc0588a2d0f8e 0x173c2dd80ff0ef2 0x3ac00c89270322 0x48c08d82eb064a) (w 0x55419988d9010a 0x444b288f703f2 0x21c00440dd80ee 0x374086c0d90217))) (q (q (w 0xb448e8031014e 0x1a3a06ec0890366 0x38c28b41138c22 0x58610483f90232) (w 0x596038849f015d 0x6cc05580e304f1 0x5be481886482cf 0x17e40b0870501d6)) (q (w 0x249c51481670d1e 0x6cc04281651992 0x444b28031005a 0x37427a8077014e) (w 0x28a4042867c82c3 0x24740388cc9124e 0x444b288f7005a 0x58449180dd09ea))))) (q (q (q (q (w 0x2bc08680aa82c3 0x29c01881b302c2 0x832055c0dd0112 0xfac0f38025020e) (w 0x3641e0800907ea 0x19f449340dd81c6 0x37409182eb064a 0x444b288f7010a)) (q (w 0x38c3e683a881bb 0xfcc66483c11452 0x205c3e880dd1996 0x11bc03480711312) (w 0x6cc04280ad014a 0x23dc018802d123a 0x2ac053801112ca 0x5e45148ac081bb))) (q (q (w 0x23dc0428ccb1992 0x38c40b87d10bba 0x2b423782791312 0x6cc06e892302ca) (w 0x23dc018802d123a 0x2ac053801112ca 0x10c14e8d2681bb 0x64416582cd001e)) (q (w 0x165440b84930f5e 0x8d40bc85490b1e 0x4361d683a906aa 0x2e40c487510791) (w 0xb342c7800f0086 0x27c40c8818d0596 0x1f1c3e787770f4e 0x13f427b846f021a)))) (q (q (q (w 0xc940758927015a 0x214091811b05d6 0x6cc0aa833311b2 0xc40fc802d123a) (w 0x29c008896511ee 0x29e06e84f50156 0x241e083eb0049 0x804052806900e2)) (q (w 0x38c01881b3020e 0x1c459f402581b2 0x3fc00f80a5041a 0xc40d980250242) (w 0x38c06e84f50156 0x2ac05680a701b2 0xc1200fc0310366 0x5e4758854909ea))) (q (q (w 0x4406b80851542 0xac4c5802581c2 0x6cc016891d010a 0x7c008836103b2) (w 0x281c754406981d6 0x4400f80d700d2 0x153c77c856a80d3 0x246c6c189290d6a)) (q (w 0x5144618737124e 0x2a840d482a7063a 0x46c08c84f505d6 0x1a44ec80050056) (w 0x5a41b081d901c2 0xb448e80850e7e 0x7c06b81b3076a 0x9414940698022)))))) (q (q (q (q (q (w 0xb448e834f07de 0x4400f80d70366 0x1a4000802b000a 0x27646fa40258366) (w 0x4012816906a2 0x7c06b81b300d2 0x11ec13340258022 0x7443c287db0f3a)) (q (w 0xea4166823503f6 0x163c27e84f7075a 0x23dc4938a290ae2 0x7641da82991d6a) (w 0x1524222806f0136 0x1f1c405817902ea 0x1dec3bb80d913f6 0x640c88a0701fe))) (q (q (w 0x236404a808501d6 0x35c016891d0366 0x9403b8011003e 0x1e7433e826680d3) (w 0x1c1411a81ff0f0a 0x1f444b983ad0752 0x23dc2b88817101e 0xc6427a82eb124e)) (q (w 0x46c08c82991d6a 0x1114037809b03b2 0x2140bc81750a92 0xb448e81b3012a) (w 0x94008801f01ae 0x22c2d1401f80d2 0x6cc0a28a070002 0x60128011005a)))) (q (q (q (w 0x7c06c80890215 0x3a2000c0250002 0xfcc4c0401f89de 0xabc7754025877a) (w 0x24a41c28e1c805b 0x261a034c6490c96 0x29341ae84f508de 0x1c6042827312de)) (q (w 0x1a44948e6703b1 0x22aa034c6490c96 0xbac17987170a26 0x8641bc8dee8117) (w 0x29600e83d28137 0x9541f680a788c6 0x7a41ac88450157 0x366608809b03b2))) (q (q (w 0x1bf206ec3391bcd 0x41e31980e1905a 0x172c142834d041e 0x368c2e9892100d2) (w 0x93a086c01103aa 0x179437e882d1ab2 0x2484034810d005a 0x7546d185cb0ba6)) (q (w 0x32e2016c6ef0022 0x33c39282ed0ac6 0x1f44435826116f2 0x24a43558375107e) (w 0x1a41168385118a 0x1a4404281d901ae 0x24841aa86f70cee 0x18cc1078da480d3))))) (q (q (q (q (w 0x43632586fd105a 0x43449480ab1499 0x2d0c0f483590b96 0x304449080690c2a) (w 0x1a637780d911ee 0x9c411286cd1ddd 0x4446c80690ba6 0x21e2034c02d0cee)) (q (w 0x192c4d540ab9af2 0x24a43678e2281b3 0x2d0c49085cb021a 0x74c377867710aa) (w 0x37441f7410d80d2 0xb4034810d03b2 0x1be4403402d8022 0x34c448d854f032e))) (q (q (w 0x202c04284751212 0x192c340883d06ea 0x1712034c6fd14f6 0x23142a4855700c6) (w 0xed41aa837b1626 0x2424415888f038a 0x11bc034891d1492 0x214413883d11ee)) (q (w 0x1a6490837510d6 0x23142ab8c331235 0x3eb447b410d86f6 0xd54589810d02c3) (w 0x21ac35587d1010a 0x44016892106ea 0x23142268426821b 0x28a41328b79111e)))) (q (q (q (w 0xb4008808511ee 0x223c078884682cb 0x5941da81c3038a 0x2145248909021a) (w 0x249c03486ab0fa2 0x4446c86ef005a 0x23144bf8e8c821b 0x202c04280490bfe)) (q (w 0x23120b3c91d06ea 0x6fc0dc8e8d10c6 0x5941da8167111e 0xb435587d1010a) (w 0x3f4c0b04165923a 0x43448e816506aa 0xdd43e8886b00d2 0x4446c80850d56))) (q (q (w 0x248401689270dde 0x3c42d440699252 0x396c03b89e7021b 0x1da40ec81e904aa) (w 0x441be80850136 0x9520b0c67700d2 0x86404681d903d2 0xd54247888f0ed2)) (q (w 0x209c3fc87d104ca 0x214524891d0d56 0x249c377801111b2 0x28a447b867700d2) (w 0x37ea0b2c02d02c2 0x1a846ca80c5017e 0x113435e80310012 0x223c3b48e2303b2))))))) (q (q (q (q (q (q (w 0x209c13282190446 0x223a0b3c677010a 0x256c1328009089a 0x1a9c23a834f0862) (w 0x7a42ce89a9123a 0x24240428c110446 0x37bc0b3892682d3 0x4446c80851322)) (q (w 0x58451488f700d2 0x3b641664167805a 0x2143bb87a70322 0x244c58d9482e7) (w 0x123c1aa8223089a 0x223c0b987c70752 0x23dc46c80850966 0x4401681611452))) (q (q (w 0x2474746867c82eb 0x2146088175134e 0x58451488f7124e 0x7620bac0f1005a) (w 0x8643b48e2302d2 0x5a61d4848f06aa 0x62633b80850f8e 0x5a633b808502d1)) (q (w 0x157c26883cb0e0d 0x5cc46280f501e6 0x10c20b9c7e90366 0x223c0e58265070e) (w 0x164c4c384d502e6 0x5a43e789f11caa 0x167448e84750312 0x249c47b89091822)))) (q (q (q (w 0x209a0b4c0850bb6 0x5a42d181c10736 0x5d40b281671822 0x249c00888d9010a) (w 0x58451488f700d2 0x14ec263402d805a 0xd3c35d8b93019a 0x3bf2034c2850e76)) (q (w 0x36940ec4161848a 0x1a41128a4702c2 0x1bbc01685d31822 0x2b1424c402d8022) (w 0x28a42fd848f0f96 0x1a2429f892711ee 0x236404282251dde 0xb448f86770022))) (q (q (w 0x24419f41658e7e 0x109c000891d0e8e 0x17e446288ab0116 0x1a041aa837105e6) (w 0x21441e883f130a 0x1cfc33b801111b2 0x1bf453d88f70c96 0xc1468f83928117)) (q (w 0x1aac3e88b9f0546 0xdd443586fd14f6 0x1c94107848882cf 0x21a420286bd0c6a) (w 0x24744d3859d1236 0x2ac045825b02ce 0x4434880850dee 0x23dc32581f90e7e))))) (q (q (q (q (w 0xdd443586fd105a 0x231421e888e8117 0x2de41a482650686 0x28a475c8827091e) (w 0x1aac3e8808b124e 0x4446c808511ee 0x1a7a045c9290e7e 0xbac18f80ab81e2)) (q (w 0x18a0b3c8d90762 0x2c4c462891d0aae 0x59c1aa837b1fa6 0x9a4008837510d6) (w 0x1af44d641679252 0x59c75c86b315b2 0x247c494864b0116 0x1a40e981651242))) (q (q (w 0x22e01680110e7e 0x1dc38080f102dd 0x249c12a86bd0bf6 0xbac18f82011c46) (w 0x4472d837d1cd6 0x59e0e98677010a 0xd0c70387df049d 0x74c3678a451c46)) (q (w 0xd5435e8e2282d3 0x1f444b983a90e02 0x28a42fd86ab0d6e 0x59c47b8169124e) (w 0x2140e981650116 0x44016891f0cee 0x76410c81f68117 0xb400880690116)))) (q (q (q (w 0x155c411408b8e7e 0x2f1c0928f651236 0x8946f783550e7e 0x178440f86fc82cb) (w 0x59450388c482cf 0x249c72986a7178e 0x247c33b81670bf6 0x93c0ed85cb0e7e)) (q (w 0x123a0b2c5d5044a 0x23dc514892709da 0x594494853f0fbe 0x247c33b88d9010a) (w 0x79c10081db0e7e 0x175411281f7049e 0x22e01680110116 0x163a0b2cc311251))) (q (q (w 0x6dc11b41698f7e 0x15b472a891c82df 0x163a0b9c0850a92 0x14441e64175890a) (w 0x67601f8a0f0313 0xb3414e80b50e99 0x1f443d783a90592 0x2614355826104b6)) (q (w 0x261a05ac333010a 0x13d4289891d08ea 0x25843a0419f810a 0x2364492808b016a) (w 0x4205ac8f70022 0x2e440ec41a995b6 0x175c5718d2f0e2a 0x271c38b41b39dde)))))) (q (q (q (q (q (w 0x93c0fb86410bca 0x75c0e98cdd048a 0x4433b82250366 0xbcc4558a2905d6) (w 0x37320d9c8f711b2 0x1c5438c8ab315fe 0x247439f816e8373 0x17e41f2876d0e2e)) (q (w 0x1a0446281d108de 0xe941b8836f0d06 0x6e435e88070e4a 0x248432586b7103a) (w 0xbd451482eb0366 0xbcc45582ed05e2 0x21ac41d88f711b2 0x2d4348892906ea))) (q (q (w 0x16842088f2e8367 0x15c448d88c50a92 0x2474484819710ba 0x13d42898cc9033e) (w 0x21400889290366 0x236417988ab1452 0x6ce1ba880b11ee 0x76448d81e916c5)) (q (w 0x231412a83610aa2 0x11bc66d8001011a 0x17fc4c38549111e 0x67c48e89090ae2) (w 0x21427a85131992 0x1684689419f8022 0x315c04881a88373 0x32746c383bd0012)))) (q (q (q (w 0x6e42d085bf0cee 0x1ed43ca41a98022 0x2bfc35b83db0d7a 0x105c4908c571832) (w 0x16843a081b90352 0x6a648d86910cee 0x25bc3cd8d2f123d 0x1ce441b83850cb2)) (q (w 0x1a1432482391a2a 0xa6c1f483df1752 0x6a44848475130e 0x15242ad85510abe) (w 0xbb417a80850022 0x6cc0cf871b1076 0x22ac05a83751016 0x28a447b88d905e6))) (q (q (w 0x2acc1e1879a8353 0x39f43a0846b1242 0x4ac29042378b42 0x23426782371236) (w 0x11fc23d888f0536 0x5d42b8890908de 0x24740d48e550b1e 0x236417a82f3010a)) (q (w 0x2d41ba880b11ee 0x4d46d641a9918a 0x3d4079849306da 0x99439086ab107e) (w 0x282c0e0888f0256 0x55c04c40f3810a 0x1f42fe85970052 0x74455985490ebe))))) (q (q (q (q (w 0x8ec38b83550e72 0x1a0c2fc883f0c92 0x27dc23c82c104ca 0xa637a8a4b0dfa) (w 0x1c5436c89a30089 0x7040ce873f073a 0x24242fc82c0808b 0x2c0203eca490e2e)) (q (w 0x11e448d868302e6 0xa613280850052 0x170439b86d902a1 0x15b4079891a8133) (w 0x1cfc01489090132 0x9941d5835500fa 0x23140d48045111e 0xbc417a82eb010a))) (q (q (w 0x20ec3b287c705da 0xdd440581b3033e 0x236417988ab016a 0x170a014ca2911ee) (w 0x6dc2c1807d0e7e 0x247424286828133 0xeac19a823b0132 0x554000888f04ca)) (q (w 0x6cc38d819f0052 0xdd43e3880b1076 0xbcc17882ed1156 0x236404282eb1452) (w 0xa647b80110666 0xcd435b829d0ea9 0xea41d6823504c2 0x2140aa83750f8e)))) (q (q (q (w 0x1f6a04cc71b0666 0x163c293847f096a 0x1bd452585510a0e 0x784226891e81e7) (w 0x240c7818b008e 0x3d60928085028e 0x101477d86970a55 0x3cc48e819d134e)) (q (w 0x83c07880f51236 0xd3c1a6812500b6 0x1d6416482cd04d2 0x1bec4fd882d1496) (w 0x223c35b86fd0dea 0x99449081d10e96 0xd5411a836904c2 0x202c1d483ad1336))) (q (q (w 0x26446280850f8e 0x236447b80b50052 0x266a04cc3750022 0x407840b591e6) (w 0x1ebc462888f059a 0x26143558b7904ca 0x26449483750f8e 0x236404288f70052)) (q (w 0x2664bf80f08053 0x249c21f860b02c9 0x171427a8513170a 0x3a8a079c1c30b86) (w 0x1fcc589892706aa 0x38947518d3881eb 0x4d60e1837d144e 0x15242ab806301e5)))))))) (q (q (q (q (q (w 0x19dc09a892901ea 0xed2079c6911242 0x1247e9888f037e 0x396a024c91d010a) (w 0x24a468b821913ce 0x231407880f30092 0xb2416682690132 0x27ec01488d90022)) (q (w 0xdd443589210d6e 0x4d61758e5a81eb 0x4d44948fd30761 0xb3a09ac2eb1242) (w 0x21f4656415798d6 0x152435e869316f6 0xc6c3258b130e4a 0xb3c493891b024a))) (q (q (w 0x231417c89b10f8a 0x6f41aa88ab01e2 0x24741db83b10386 0x21ac07a82eb026a) (w 0xdd44fd882d0eb2 0x236435b86fd0df6 0x248434880290022 0xed429681c881eb)) (q (w 0x2560aa85a5012a 0xc844938e8d15a5 0x4943d383ef10b6 0xbac07883d1059a) (w 0x2141da83b1037e 0x2494016891f11b2 0x169401480f50022 0x249c1758656826b)))) (q (q (q (w 0x5560428ad90762 0x3c40aa898b07dd 0x254462897f1156 0x21409a888f090a) (w 0x44492802d123e 0x3f4a04ac02901ea 0x2541be892911c2 0x25601489210022)) (q (w 0x2d9c0598b490781 0x302059c35f038a 0xb3c093807b05de 0x3c43e285a9059a) (w 0x155c48d80b3111e 0x1d644358b130a92 0x1adc37d837513f6 0x24a44628f691156))) (q (q (w 0xd541be837b1e1a 0x248419988d9010a 0x3d400889250116 0x1ee04a891d0052) (w 0x1adc39089fb02ad 0x25448e81c301e2 0x21446c802900f6 0xa403d83b50022)) (q (w 0x2566d6891a80f7 0x3d94462849300ee 0x17841bd882104a6 0x172c2fd8bc7069a) (w 0x247c7778ab70d5a 0x22c016853f0e82 0x89433b80850d22 0x44014807b0136))))) (q (q (q (w 0x3bbc7b385d68183 0x26c112837d1e1a 0x19dc03d80c11dfa 0x42014c0290022) (w 0x1ee01481db147a 0x246c0a289b71189 0x223c48487eb080a 0x32c00480890676)) (q (w 0xa40ed80110692 0x49402a807b1242 0x3c439040c1810a 0xd3410c83b113ce) (w 0x49400880850182 0x3c443988648183 0xec417589e70e02 0x388c49386bd0bf6))) (q (w 0x247c33b8085148a 0x86403d802d0baa 0x2f4207ac011069a 0x21ac462804913ce) (w 0x1c841ba809901e2 0xd3410c80f51252 0x1ec4908011010a 0x133))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100066095472785),(8,1523894),(9,1573050),(10,7261360160768925166130698052501575),(15,995394484165582994),(18,4239521313466557384883049461858440),(19,1139544311555612853),(20,12214738982),(22,133606166413425),(28,136354341593271),(30,50780788066544879878111366),(31,1013431976714248337),(32,5111783788617652277633343510962343),(34,626472923812681141619432562833),(36,7707870304862805179272005396815901),(37,9150621010532305518689),(40,8117544776917985763467),(48,8670879526440144044171),(49,15101321306),(50,76171514222288360418246828),(51,9335174030107950293146),(52,9076892583234331173045),(56,58491163880733612980421334529757110369),(60,74962256289212361784475745),(61,15772074097),(62,7464543302640618749401033945391121),(66,33),(69,133605629542513),(74,1288149342343110670),(75,436899197002973213),(76,73449364831577971700408346),(77,12953542829),(79,7707939644315490162489976549113916),(81,8892344075500691628185),(82,113263121064079),(83,122608969900175),(84,936862531678470280),(85,819738698823688242),(89,601709589555177022655246639249),(90,1058448721131798560),(93,9150404801458388541468),(94,534854176828936409132123234440),(96,7121289989247793750129),(103,114857251103395485110206529),(105,13651113095330943262770),(106,8892344075504785686688),(107,103916399558813),(108,563013732679901244),(110,1121528813870080173),(112,363),(114,9076892583234197168306),(118,869295345477451936),(120,12215058455),(121,63143076440762113702798966122265116701),(123,74961887318280646809296993),(130,1896143544348737592),(131,59380809351210),(133,80274080784518),(134,100065758937102),(135,1053957225595887754),(136,8302025739450220486801),(137,132506654998697),(138,1139547611231649980),(139,9298244509318241542315),(150,6752269527285920596103),(151,12765561280206010277917),(152,139104060121269),(159,9150684072475383972018),(161,9076640358012275736726),(165,10134634634),(167,119859250954395),(168,123709286916303),(172,12282306699),(173,15503655095),(174,122607896027271),(176,130307900006573),(179,57181517660198),(180,1010265461698397452090780942361),(183,9187491980683265679513),(184,121508719665298),(186,12987016787981905428497),(190,981899631356141706),(192,534854175943384603354314457224),(193,119855156797469),(194,93698687838109396166205462),(195,76169411027718040785748122),(196,1013431975439179921),(197,213858702778378),(198,157232310468630),(199,157232310468622),(200,157232310435854),(201,157240564826126),(203,12987070831177367224352),(206,1139534415682281617),(207,106394807300104280849195121),(209,85772108308513),(211,123158188392481),(213,1013416031648391321),(214,1085459878837821574),(216,130307631538349),(218,13208620921142909927527),(220,1089992070801252557),(221,9335169496821240537242),(230,4746623651378161906564458566909966),(231,1116998272919207993),(232,222104838832168),(239,1085491219751624864),(241,9187491980133442781341),(251,126456052400296),(264,824242854582894726),(265,85771571175457),(266,2140020494574620327942),(267,122607896027302),(275,129207784661131),(277,1008911879848591393),(279,122607896027305),(280,2250764014361141116938),(296,130304678666394),(300,9335142504913780367529),(303,11806208971389213605905),(305,34155253821937817462571025),(309,921139219441970303187357696050),(310,347),(311,76473450479738445022986409),(314,481935743771074586),(315,8486502186833526481030),(316,132505379938449),(319,9076838540037661843590),(326,1099011912359174291),(327,73753441132048326315131060),(328,1013430877135978650),(330,74357866968202067710476454),(331,981870486714064929),(335,105563586494497),(336,386576056749472643801173466243810168381466),(337,517282369375226485924072545058861231702048),(341,122609439662246),(355,1139544311153205436),(379,626472924366146514227314466984),(381,15503843463),(382,74357941011906631455695019),(383,15771771019),(384,123158188490785),(386,53332488683552),(388,67404514350052444946505878),(405,1116998273120780440),(406,562985691509030944),(410,37478951172067865624117276),(411,9298280541962947199145),(414,702640712814125072),(415,1080977169931051089),(416,139104396083388),(427,436899197539819542),(428,1121531562649239721),(429,7140032177226632345236223594078240),(430,136905372598441),(432,12550774926),(433,1116992773347090489),(434,9076838540038802890918),(441,16175046861),(442,413),(454,106115221528733),(456,52292240525000991210324102),(457,53332488618016),(458,1004403884255756423),(465,9335174031210079535316),(467,1121528814004240556),(471,6789226075724599992467),(473,109412398870107956041179215),(476,4381525416582647045594305558364296),(487,74960485185570012660121622),(490,12953550881),(494,76473229064756467697295516),(496,626468390340889132300464742573),(499,1359887),(503,1094478076094775450),(504,9334894775043940892811),(513,139100906021032),(515,12323478933583933595662),(518,1135039612953878697),(519,76473561169208987493032109),(522,76473745663678469447049394),(526,1108001519159402643),(532,1139539910891774106),(533,76473450425691949281681563),(537,9150404794861318774800),(538,8707921672962785812686),(539,995415378242396298),(540,72846414707926881850220742),(550,15503335559),(551,1504246261309063182),(552,130305953980587),(553,1504245711217672206),(554,8965964399369407144070),(569,76170370064718250629636177),(574,869295345544462493),(576,1013429227197423769),(577,842272097640358027),(579,981870491076804751),(581,139104932995265),(582,116562259992721),(583,11806758473767282212896),(584,106114416181408),(585,3547423),(592,132506252378321),(596,8486484121854260568154),(597,1080983767806246939),(598,1080987069898670224),(599,1008923428546789520),(600,1080987070167130256),(601,34155069282441684546928657),(604,65289410679062857111486612),(610,623996742129952887595940380728),(616,1837521980522823709),(619,9187586566722344911032),(620,4612122915974116999197),(622,50029926785038),(629,1058466323519627465),(642,1139543211708735677),(643,436899196801646618),(644,9187573055923462873297),(647,73450471631719894493651082),(653,136354476007576),(655,8302034753246746378385),(656,50583642456090),(657,8523400165938068398215),(658,11409694859),(660,1558296054712582170),(661,1558295504352788506),(663,102815948316811),(665,579422739617679909790434885779),(670,139101174456473),(681,1108019114163789971),(686,9335174031209878143154),(690,1094478076094898315),(691,307037240588872625725987315739),(692,15975646010559141511190),(693,36574286124867380446691360),(697,13893034119),(699,9076892583233995554962),(702,119859250946183),(707,139102986346675),(708,9187564038827596390553),(711,1585320401323032608),(712,436899197002948622),(713,12987052816778052313120),(715,856689267197407851383156326406),(716,1288079525166710798),(717,43432856993809),(723,34155069282443883570184209),(724,2147663886),(725,66498041301226114029617291),(735,8929224051203115540619),(744,4381495706021261492624337325392006),(757,136355079839911),(760,66498779112442267255906444),(768,76473745573595479300038825),(769,40878142366092184906687013652366753926),(771,69823694172875456475504787),(772,33853797224871843798024232),(773,563016481593032760),(787,8523413698178970861711),(789,63145348291008883589427106915930046584),(791,9187586567820849619097),(797,1117025211692540064),(798,113809252540554),(802,132506923581613),(814,9298240005716868702286),(828,1013428677307007121),(830,36574175444400737622622240),(848,66528238829624),(852,1135039612953886909),(853,432),(859,420),(866,14020088512500382474269),(868,9298212975316300472413),(869,74356907723991188050747542),(870,129207784415405),(873,7084400972809869197339),(880,1139544308938367115),(890,416),(893,428),(894,424),(895,869297544702107808),(900,76171477315281164759916679),(901,1139543762806513837),(905,409871001766641678),(912,2147696662),(920,120409073868934),(925,1094498969231794357),(926,53332220182560),(929,213856219643910),(930,8486502186836680622214),(931,11342561415),(932,106115221364881),(933,213308745809960),(935,222652312666118),(936,224851335921670),(937,224853617901608),(939,5111773884190569820362239156502682),(940,3514655),(941,8228076619823156764810),(942,132506990682324),(944,563012083009781840),(945,12483526683),(947,128108541165738),(949,76471457997153916479946886),(951,106115422855328),(952,3318043),(953,8043627195683594010770),(954,3514653),(959,105563317608481),(960,76473745609628124609700009),(961,614090803299794664214959431761),(963,220455571390504),(964,9150422813660022513722),(965,106114483200145),(966,16309272759),(967,9298275989428407902297),(968,136349643186265),(969,129207784521867),(971,138548934877277),(972,76171477306278366437417128),(973,517972787932479526),(976,14757656497436332810258),(977,14020660539481039536188),(978,846779546565034118),(980,8965959893569615552647),(981,508960090113040416),(982,36574286124865180886564896),(983,3547447),(984,36269877760486248263516184),(985,76171477306278366437277864),(986,3449203),(987,3416379),(988,106115154313369),(989,824242854582960266),(990,299615645646426783814875996192),(992,436884901674221593),(993,544999334170386520),(994,1288059731944095769),(1000,3547457),(1001,68727262249052),(1002,3099395317538511470598),(1003,59380809154602),(1004,8265123232005697019962),(1005,222656742391880),(1006,224306009833544),(1007,76473745663680668939780263),(1008,12282314921),(1009,1630433364417265706),(1010,544997684231733304),(1011,10552519480646496944142),(1014,3514703),(1015,549711573732233575116628451466),(1016,563016481593065532),(1017,114852565094406983399596124),(1020,53330676514872),(1021,981886983817609243),(1022,8670811988389457379462),(1024,111225787599529899735777297),(1025,3514715),(1028,940872213253382008009491488797),(1032,1117025214511497389),(1033,76472675203001665288863776),(1034,16174096465),(1036,986391133134340230),(1037,32989308665882),(1038,3449191),(1039,3481959),(1041,609139948139552574750396481562),(1042,123624471534788698534371360),(1043,544971292731113504),(1044,3416427),(1045,4612194984014454849553),(1046,3481963),(1047,563012083009732650),(1049,109412029908202684592807978),(1050,128657693171867),(1052,130302598029450),(1055,35738154827808),(1056,8458373944670886119360202346307610),(1057,7342742365850772844723108072390698),(1059,43432856961041),(1060,2066283061724913541134),(1061,3416435),(1062,981870484633419790),(1063,127008761438343),(1064,1139542662825058485),(1066,1121529913650503849),(1068,11806208973589243494429),(1071,1896081971361808440),(1072,66527433523256),(1073,563003285641101341),(1075,481935743771099215),(1076,9076897096180008960212),(1078,563008783400951837),(1079,1103504516803125429),(1080,9335174030110500839593),(1082,103916265373864),(1083,864770297587572761),(1085,75264561580639609889235167),(1086,9187577550726460014753),(1087,128648968003659),(1088,981870490337632272),(1089,102816283836555),(1094,103366643605651),(1096,1288072926284922897),(1100,1085491219483164841),(1101,1094477526137757831),(1104,11806956639297712128032),(1105,1099011914909311159),(1106,1121529911972421813),(1108,1013416031312847005),(1110,9298280544713001541833),(1111,74357867170876144898850961),(1112,12986944727088460570656),(1114,8080516178031825715357),(1116,8929291606847666217165),(1117,10201784459),(1118,6899906535768945041435),(1123,4239479217460481894408915371786376),(1124,287),(1130,599233709365912279163365113994),(1135,130304208887976),(1136,381),(1142,1269899),(1144,1139516820879220896),(1145,321),(1157,5030617005654268512698271096111256),(1161,102815948218507),(1162,869296445190471852),(1163,8228090131172130373779),(1164,8302034752693836390545),(1184,6899915550115360989323),(1187,842274847426191499),(1188,579423041849148329194480099466),(1191,9076640358562769584266),(1194,1121496924475957398),(1197,8265145761001031032979),(1200,135805995057209),(1203,9150621011627119288416),(1204,7674696810111240904840),(1205,15906218150),(1206,9150666047626010296409),(1207,9335174018563413737640),(1208,9187586568370605498539),(1209,3449209),(1210,3088705),(1211,1445722008624889912),(1212,9335169527061703041229),(1214,842273747645841542),(1215,12953297049),(1217,9335174003168908738653),(1218,35737886392352),(1219,1585320401054597152),(1223,35738154893344),(1224,103908211359776),(1225,16980074669),(1226,136904164434089),(1227,129205167120553),(1228,6936818046562217599110),(1229,11806974655895244832800),(1230,9076843046387410673870),(1231,1107986125593845910),(1232,62129386946608),(1234,1855549574715605048),(1235,15101321294),(1239,139100771688595),(1241,10133700634),(1242,129205166981262),(1244,1094478076094898346),(1245,911224824772222441293718609937),(1247,1107986675684237335),(1248,616568497062242777732235059366),(1249,129205569806496),(1250,1094477525801844870),(1252,11437526296992653131814),(1253,8892389116449264197812),(1254,1135043461982617785),(1255,15839617163),(1256,132506923147403),(1257,1288082823433101326),(1259,139104596893867),(1260,6936818044361449226374),(1261,8154325639884241059904),(1267,106115288629401),(1269,1139513522008596634),(1272,3514721),(1275,3481935),(1283,102814874558598),(1287,139103322218696),(1288,15503646890),(1293,1035951624051876045),(1297,626472622208433566263493066932),(1298,100065961238662),(1299,139101174341792),(1300,136352328237113),(1301,139103053766856),(1302,3416445),(1303,213310893555784),(1305,1139547611231617208),(1309,102815814008966),(1310,15772115110),(1311,129758144315579),(1316,16510623951),(1317,3416411),(1318,1139547611231748312),(1319,136904834941030),(1320,1108018014988058793),(1321,1139516820677787808),(1322,123708011643033),(1326,127558852591799),(1327,127005875323022),(1329,121508115734677),(1331,8634085096041432768608),(1332,116560246309013),(1333,12550545547),(1334,13893066891),(1335,1117025214578606248),(1336,12282306702),(1338,9076640358562769608851),(1340,16175014089),(1341,3481969),(1342,1135030266030686301),(1344,129206173802669),(1345,1135039063399211180),(1350,70730351783723065270190218),(1351,770203506942501000),(1352,1135039612953886892),(1353,9298244509315087302825),(1354,1116998273120780461),(1355,70730351788228314701971594),(1356,37783211921949166198521888),(1360,102816753819802),(1361,37783396497499936803749944),(1365,1135043461982617789),(1369,16576872550),(1370,16712130674),(1372,16577388658),(1379,76169447916704787735085212),(1381,132505379938511),(1382,129207784136843),(1384,129207784038539),(1386,1139543212648317098),(1389,15772115086),(1395,1117027414004408500),(1398,8191345281055680061587),(1400,12684992654),(1402,91269868142731),(1406,106115490046121),(1407,135797739970659),(1415,1139544860908855483),(1417,14020088508102268911676),(1419,13577366650333239574576),(1421,121510599164104),(1425,136904298930380),(1427,71333707672649395509747776),(1428,76171514222288910174322900),(1430,123709890977992),(1431,8634112159971199967296),(1432,75264709168105197135397064),(1436,12953493664),(1438,136355885326525),(1441,1121531562649469097),(1443,1094477526070542490),(1446,119857236893723),(1450,1094477526070509718),(1452,1139544861244612796),(1453,1121531563521802409),(1456,1094498968359362743),(1464,1108012515953549478),(1465,1292566082363932698),(1468,11806479192865420607517),(1470,136905372786896),(1473,1121530463204991160),(1474,123709622419609),(1475,1013431426220679325),(1477,12765628834750780792861),(1480,134702725243050),(1481,1108019114164265138),(1483,62871522074282909435568268),(1496,4381495706021261461097490666356870),(1500,563003285842886688),(1507,129205167079578),(1508,436899747295928345),(1510,70730351783723615630491846),(1511,1121530463808970936),(1514,69520909405732027682111622),(1515,1067476821644869837),(1516,13208413754460270772294),(1518,1121523315976634537),(1520,8966176093294126809288),(1524,1121530463808970968),(1525,1139547611231781084),(1527,1080992019110232231),(1528,5111783788617652277633343510970535),(1531,1558296054712582203),(1535,8707921672962785788108),(1538,1139544312227045589),(1540,1013431976244936864),(1543,1085491220020134095),(1544,16309346526),(1545,1288072926284955665),(1546,11806208971389683367961),(1548,9335151511563212128460),(1551,106114483224733),(1552,12765709907790410670109),(1559,74357535129494363737350322),(1560,1139540462862344379),(1563,34759974995184208725999622),(1564,1589806406616678432),(1568,1080994218401956011),(1571,11409776786),(1573,76473450479738995181469900),(1574,15503966391),(1577,37783101318056363772248104),(1580,1107986675685204118),(1583,75264709154589450182443208),(1587,1139543212648267957),(1588,9335169527061367455956),(1590,544757697290793403921059741836),(1592,8707921672962987213006),(1594,139103053611165),(1596,9335169527061367455961),(1597,113652604392412726822567977),(1599,1819482840048697383),(1606,1108012517094400166),(1607,76473524199153047258488986),(1608,1089975025887764626),(1621,1085494518890528969),(1624,9335169527061703000269),(1626,599233709365916789913710870732),(1627,1094477526137757862),(1630,136902151209143),(1635,9076843046387410739406),(1636,136903761952921),(1637,14832836817),(1638,76171514222288910778302665),(1644,9335169527061300076717),(1645,1139547609687875765),(1646,8929070911221921120426),(1650,9076640358011872919699),(1651,1121529912375042229),(1652,842273747780214938),(1656,986402131404865678),(1657,1094478076094898330),(1661,106115422945453),(1666,1058466323519676623),(1670,76473745677191467822153941),(1674,1842034374364004401),(1677,121510599155912),(1681,8966117539350199099539),(1684,1094477525197996179),(1686,1112516115446710407),(1687,1121523315305160857),(1688,16510574799),(1692,626472622208523650349258932396),(1697,544755279439118145865691332752),(1705,1135041812513890484),(1706,623997044508990752148120076468),(1707,16711925943),(1710,1121523865061097655),(1711,116009685147786),(1717,11806479223652350337056),(1719,13892927633),(1720,222657211752454),(1721,123709890822301),(1723,135805324288170),(1725,15637758121),(1726,11141259399),(1727,132506721820814),(1728,999912930287337611),(1729,119861331779730),(1734,614092919657974896442501152946),(1735,8670987648019868377226),(1736,106114214789273),(1737,106115020071065),(1738,1094478076094660755),(1740,8117414157133615882380),(1742,13892894865),(1745,1121529913046163637),(1746,15503540393),(1747,103366643761299),(1749,544755278406032920444406988938),(1750,1288079523354746894),(1751,1117028513717313716),(1756,98416425255046),(1760,801725404456427581),(1762,76473561110659443088392348),(1771,133055739748498),(1775,128108541304966),(1779,12617998509),(1780,129207784546474),(1782,1004403333560213654),(1783,12617998506),(1784,76473487157030168680571050),(1785,9335169527061367193780),(1787,1107986125593714823),(1788,76171477328801312108126386),(1790,102816283992218),(1791,8191340768108727459987),(1792,1040455772025577638),(1794,102816753819818),(1795,12416532649),(1796,121510666330258),(1798,102815948292238),(1800,1135026963334570077),(1801,132506722246868),(1807,51989713904173907562283144),(1809,9335151511563211866284),(1811,129207784521915),(1813,102816753746090),(1815,1135028616763613340),(1816,136902151053472),(1822,9298244508215709892774),(1823,121510196109458),(1824,1013432525933666450),(1825,11342585991),(1826,93469830946951),(1827,123709286916241),(1828,1237127),(1831,1139540462124204220),(1833,75264709168105197135134887),(1834,12987016787981905813536),(1836,13577348635934797389872),(1837,139101174456504),(1839,128108608643242),(1840,481935193277063182),(1841,70730462473201304657838284),(1842,1392655),(1843,1139547610761617589),(1846,8892344075504718643412),(1847,1121523865061089449),(1850,8191345281055680061597),(1857,1117024664621293736),(1859,123155503849561),(1860,106115154387104),(1861,1080981022584717456),(1862,136354475475033),(1863,9298212923638247186507),(1864,139101174431917),(1865,1360011),(1869,15637749902),(1870,70730351783723065471516810),(1872,1135044011470176425),(1875,1053967119455453351),(1877,134705946517685),(1878,111230510303786039700488240),(1879,1013430323420307610),(1884,76171477328801312108085426),(1887,130304678666410),(1891,139101174423733),(1892,1139516820879147176),(1896,106115490046133),(1897,869298094457847976),(1900,319503),(1902,981899631557959818),(1903,1117025214578221223),(1911,9298240006267967209642),(1915,138546586230899),(1916,138554706436213),(1917,13355924648408021327914),(1918,15772123323),(1919,981870491076845706),(1920,15772000422),(1921,1013430877135913114),(1926,106115557187752),(1927,828762948696875158),(1934,1139540463198101692),(1935,129758144512187),(1936,842273747646120104),(1945,1099011913835569335),(1946,6899906535768945041562),(1948,74355837817346209910939783),(1950,995412080042664082),(1954,1107986675684991111),(1955,1121531561172869304),(1956,9298262511619103187123),(1962,127005942538418),(1966,1139544861982597307),(1968,132506722246863),(1969,71032730772026571004960902),(1970,120409073991835),(1972,123708011520153),(1975,136901614297260),(1976,1139513522210095258),(1979,103366643785875),(1980,11409891463),(1984,1139547611231748280),(1985,9187577554573475643545),(1986,8265123242997524987979),(1989,132506722099345),(1996,1013431426757140633),(1999,101717107957930),(2000,136901614207129),(2009,100617394946215),(2012,1094495120135913672),(2020,106113677860892),(2021,13892927627),(2025,940892767501396916500603691105),(2028,113809252540550),(2030,12282085511),(2040,9187586568371209437337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4404c83490499 0x304092802903b6 0x95c0dc8c408133 0x15242a88c311236) (w 0x223c03f81751212 0x12449483b5037e 0x25fc46280f3123a 0x1d6407882c3031e)) (q (w 0x1bec390880b10d6 0x30404c892506ea 0x4433b88d9010a 0x1ec490802903b6) (w 0xf9c4244049824a 0xec417589e71156 0xa40ed88d9010a 0xd4410c834f04d2))) (q (q (w 0x18ca024c0110092 0x21f4107874115fe 0x1c9448e86bd049e 0x24a432583551fa6) (w 0x76c03d892106fa 0x38419086f70052 0x440248f0d1c62 0x974131409991c2)) (q (w 0x223c2fd8e590ec2 0x22c01680b3123e 0x155c77c86c71236 0x1c94362891d0a92) (w 0x29ec4358fd31626 0x26449386fd06ea 0x24a446281f90c96 0xd541be837b1e1a)))) (q (q (q (w 0x4403d89210092 0x155c031803e8093 0x24a403dc0cf0a92 0x1164628513008a) (w 0x23144948561019d 0x247c2e6826a8117 0x7645198d2f124a 0x1c6c1c28381033e)) (q (w 0x4022891d0116 0x3454455888f10ae 0xbd417682bf04ca 0xeac1758a2905e6) (w 0x21400883550752 0x23dc014867711b2 0x21ac40587c70c52 0x26602486b70f6a))) (q (q (w 0x388c48f86bd01a5 0x2ce31481d31a5e 0x214c711822d0f0d 0x1c6c34d826b0d7a) (w 0x95405387408183 0x2bfc48f8c8d0bee 0x176449286f70b9a 0x19ec2c740a78c52)) (q (w 0x1ce415f8549130a 0x18cc0ec86490166 0x21466e820f0432 0x23dc014867711b2) (w 0x1adc3da86fd105a 0x2494024819f0022 0x75c36d8e228167 0x76c05380b2819f))))) (q (q (q (q (w 0x19dc31480cf0052 0x131c29a83ee814f 0x1ac46868325051a 0x28cc08a86cf0baa) (w 0x67c053802d0dd2 0xb600886290cee 0x1f6c268847b0725 0x13f41b481d10ea6)) (q (w 0xea4130825b09ee 0x249c51488270cfa 0x12447b88d9010a 0x2ce0b48bc8814f) (w 0x33e23f84ff130d 0xda43a980b309a2 0x1f041d4826104b6 0x29c01688ab05e6))) (q (q (w 0x12447b88d9010a 0xb604c880b0f8e 0x29e19a829d0155 0x1f041d4826104b6) (w 0x231400088ab05e6 0xccc46c8085005a 0x1f1c02488f70022 0x3ab40ba402d8e36)) (q (w 0xb44478265090a 0x202c02488f7010a 0x2002016c0991076 0x33c15140ab84ca) (w 0x2094130825b0166 0x445582f30f82 0x22c32580ab111e 0x2364042802d1252)))) (q (q (q (w 0x12447b80290cee 0x20ec40587c70c52 0x10c09d402d90d6 0x1c8400780b91ae2) (w 0x1dc407881910596 0xea45bc836b03a2 0x236404288ab05e6 0x1d6401480110666)) (q (w 0x98435587af0df6 0x3e02488f704b6 0x19dc000807b1189 0x10e494804911ee) (w 0x10c455800f1829 0x12447b88d9010a 0x247443587c70c52 0x2312007c929005a))) (q (q (w 0x11bc4d388ab02de 0x20ac51482f306e2 0x9941d683ab162e 0x214494800f111e) (w 0x1f1c02488f711b2 0x3e016891d1076 0x1f455a8aff0181 0xbb415f88ab033e)) (q (w 0x209c1758a2905e6 0x214132825f075a 0x23dc014867711b2 0x20ec40587c70c52) (w 0x26402486b70f6a 0x10e007802d123a 0xbcc45580010089 0x19dc46c82eb1452)))))) (q (q (q (q (q (w 0x252022c04911ee 0x674462859d1db2 0x601480850002 0x236407881850f89) (w 0x29c00088ab0022 0xea4130825b0002 0x10c4478045130a 0xb448e800f0e36)) (q (w 0x1aac3ac87af0132 0xccc46c80850df6 0x18a402488f70022 0x61ba886b0f8e) (w 0x449081db1479 0x63a000c0110052 0x17ca007c085024a 0x7a412a868f08b6))) (q (q (w 0x209a014c1d90c22 0x2e4439a402d810a 0xb446c40438702 0x1161128ad4805b) (w 0x41a024c1311be5 0x249448f807b8b9a 0x2054430407d9242 0x21448e8e870e7a)) (q (w 0xacc6d787408117 0x15b45ac859d1cc6 0x18d4202891b0116 0x248448486fd105a) (w 0x83c175853d008a 0x12433386491bde 0x26637b837d0762 0x29e507860f1ec1)))) (q (q (q (w 0xa41598b0f0116 0xbac29e870b0132 0x192403e837d0762 0xec46f7820f0092) (w 0xb447b804986fa 0x440008923008a 0x114024402d8dee 0x1bdc00880011246)) (q (w 0x92c2f6846c8093 0x6b408d407d8e7e 0x139c03e8d9d0396 0x276451281471b8a) (w 0x44918d2d0012 0xe0439b81d514da 0x1164347407d8022 0x1a1c233408b8bd6))) (q (q (w 0xd94125808b0bde 0x1cdc41a807d0e82 0x381455082b30562 0x2a5401483810262) (w 0x449180450656 0x100c727407d8022 0x92c6f740998d0e 0x108c01484670702)) (q (w 0x26434686670cd2 0x7a404585ef0c1e 0x1143a08d3106ca 0x37c15d408b94da) (w 0xa41c082830dbe 0x1a3c3458acb0cd2 0x29b40f985e90012 0x1af4743885e8133))))) (q (q (q (q (w 0x3c15d81190ef6 0x72c1a78a25017e 0xe044ec8283035a 0x244014800903aa) (w 0x9546ce821900ee 0x28a403e8099049e 0x248c37b808b14da 0x2d62007c0110002)) (q (w 0xf045e684e90702 0x35dc2f38c0f11be 0x29c34681130c1e 0x3c4bc84951ec2) (w 0x248c022808b0e7e 0x12437b80110002 0x283c2bd8caa801f 0x13d436f8e6c80fb))) (q (q (w 0xd5403e88130e6e 0x22e1ba87c70752 0x272204cc1ff0c11 0x11c434987db18fe) (w 0x152432483930c66 0x13dc35e87370e6a 0x164c04c88610e02 0x248c14c808b123a)) (q (w 0x1ebc42d880b0bb6 0xd5437e882d0d56 0xdd43e383a9046a 0xfac052408b810a) (w 0x7a408982550be6 0x10143f140998c22 0x51c03e891b0e72 0x24141834f12b6)))) (q (q (q (w 0x2640ec808b109e 0xd5410782190446 0x1f1c41683a9091e 0x3c48483750dfa) (w 0x248449288d9010a 0x440008923008a 0x12451488f7005a 0x19241a0400f8dee)) (q (w 0x123c1aa820f0c66 0x1bf43e3882d0752 0x3c48f85cd06ea 0x1bdc02488f71452) (w 0x1144908925010a 0x3e00880011246 0x192473383a70d15 0xb610782190c66))) (q (q (w 0x199c3968f831155 0x123c703868b05e6 0xb46f781f70ece 0x23dc00888d9010a) (w 0x1bf441683750f8e 0x173400089230916 0x1462016c921123e 0xc742d683ed09ce)) (q (w 0x76436d8b8317d2 0x3743a085ef12de 0xb43758b430c1a 0x11400789270916) (w 0x44918011124a 0xb60eb8a90801f 0x2df410c845b04a5 0x176c55985ef0052))))))) (q (q (q (q (q (q (w 0xb4014c9270c1a 0x176c5598be9198e 0x317a016c9270c1a 0x1c3c1598ccd0052) (w 0xa62ed8ab3124e 0x135c6a981d700c9 0x3c008802d0052 0x249c30685db1566)) (q (w 0x2f3a014c0011246 0x8940ec8e051722 0x2acc5a180290c8a 0x440008923124e) (w 0x1a3c49140298bb6 0x28a4551402d8002 0x17e46f783551e1a 0x12632486f70022))) (q (q (w 0x17bc016845f1339 0x4411286470e82 0x33429b8aec805b 0xaa4004841f178e) (w 0x37bc00d8ad108ae 0x37a43238adb147a 0xb4347873f044a 0x19046d281d90092)) (q (w 0x248c0088645044a 0x3afc548402d8002 0x25d424740498d16 0x17e447b8a290e02) (w 0x37bc6d280491e1a 0x44918011010a 0x1f6494802d0dee 0x23dc514897716f1)))) (q (q (q (w 0x28a045c6f7010a 0xdd44d24099836e 0x29e37b8a290147 0x3c341d882eb0145) (w 0x103454885f9014e 0x3be4016807d0432 0x449180110052 0x28a014c00f1252)) (q (w 0x89410c8a910bf2 0xedc0508f62805b 0x3de4703868f1522 0x7dc3b3825303a6) (w 0x24742b087f080fb 0xd541bd8f69118a 0xbac17c83b11156 0x89410c802d0f66))) (q (q (w 0x248c00888d900fa 0xb637b89290002 0x86454885f9014d 0x44918011044a) (w 0x74c05a8a9080fb 0x21403e81f70ece 0x23dc00089230022 0x249401686f71452)) (q (w 0x1bea016c029001e 0x242422780a38fda 0x191c23784570802 0x94c750868f00ee) (w 0x449181f70ece 0x3b641628190814f 0x207c3da85e10d36 0x1bf435b85f90926))))) (q (q (q (q (w 0x248454885cd0d56 0x21405382250432 0x248c008892511b2 0xa448f800f0002) (w 0x2472016c02d124e 0xf141c98909092a 0x1a343a987dd08de 0x1924328871d0c9e)) (q (w 0x177c2f0863303ba 0x1bf42fc881f105a 0x8644908a910b9a 0x44053820f044a) (w 0x449188d9010a 0x249c36086c3123e 0xa401689290d7e 0x60a007c925001e))) (q (q (w 0x23145e38a991eca 0x35c15488f71452 0x3be46f783551e1a 0x249c0ea80851252) (w 0x272c7028b91179e 0x89400089230bae 0xa6008800f0bb2 0x894014865b0085)) (q (w 0x3c2ec85d71396 0x3e00089230022 0x3c2014c1050f95 0x2140c88dad1f92) (w 0x205c24989d2805b 0x21448e8e8d130e 0xb1a021c0771156 0x11bc0218e130b7a)))) (q (q (q (w 0xed424582550d1e 0xec41008209063e 0x3c46c81d906fa 0x29e00089230022) (w 0x2ae008837d1bcd 0x196c09f828d1c7d 0x1b5c7b88f5d161e 0xdf405580a7050a)) (q (w 0x3c00089230916 0x38fc09f40a78022 0xa340ea828507de 0x2ce20287d68157) (w 0x29e423b811b0085 0x28ac48e801f0396 0x2cc48d8b590af2 0x5c048888f1212))) (q (q (w 0x2472487470112 0x7646f7820f0446 0x192432d89210156 0x10e39b8735051a) (w 0x961fb81cb0049 0x92055cc8f0a89 0x2ac0a281470296 0x108474680b31236)) (q (w 0x2b2c13c87ad1212 0x384c347891d08de 0x199c39583c10c3a 0x1af449380850c92) (w 0x2484111820f0daa 0xd0436b8def044a 0x28a402186d703b2 0x29c008800f11b2)))))) (q (q (q (q (q (w 0xd72012c0011246 0x3822021cb5b1996 0x7641f788a50a62 0x4543a0828d0086) (w 0x248c01286e90d9e 0x96008800f0002 0xbac48e8c3900e1 0x1d047c088710086)) (q (w 0x23dc04286e90c36 0x1c6514898e8087 0x4491800f0086 0x23dc04283550022) (w 0xa41d44043814e 0x1cb44938a290d16 0x76402186bd0d9e 0x4401283550702))) (q (q (w 0x3c0008923010a 0x3cf2012c0a711ee 0xa61a786bb0aa6 0x9600889930049) (w 0x138429a80cd098d 0xb6464802c8087 0x12f47b485170771 0x246c07580f10986)) (q (w 0x1acc6c6802d0b52 0x1dc11283430baa 0x187474d8767076e 0x186c30882090416) (w 0x214786837706f6 0x440008923001e 0x21430d8070805b 0x1c647b80011246)))) (q (q (q (w 0x2f3c0fb85d505f9 0xea41758a2912c2 0x214314807111e6 0xd540008923001e) (w 0x29e01688f70022 0x29c490822503ed 0x1cec1d040ab8022 0x2ac60885d30d9a)) (q (w 0x44012800f01ae 0x35ec0538921005a 0x440538921044a 0x35c04588c4805b) (w 0x293c30889271e1a 0x44918011123e 0x1af42fc80251252 0x60c393408b805a))) (q (q (w 0x1cfc462886b0a82 0x3ae41bd837509c6 0x186c03886e7167a 0xd0c1a381d90baa) (w 0x3c3b38219044a 0x449180251252 0xadc35e83550022 0xb604585db005a)) (q (w 0x22e03b88c9031d 0x1a42f280a784aa 0x4943d986ef1822 0x37bc1f7822503b2) (w 0x9400780851bce 0xb400880011246 0x211c204818a8157 0x2440448909111e))))) (q (q (q (q (w 0x20b4004874b0c6a 0x1bf4146836f0e3e 0x248435e86c700e2 0x3a6c107807d11ee) (w 0x37bc1d88223044a 0x24a400788d9010a 0x249c0168011004a 0x1c6055820903f2)) (q (w 0x3bf40ec85d51b45 0x1c430d860d1bce 0x4400780011246 0x8942ea402d805a) (w 0x10042274071869a 0x12608b804880fb 0x270c1a9813d0741 0x2840ea89c50012))) (q (q (w 0x2f8417f81f703ce 0x3bf43478f8b094a 0x94c127868b0cbe 0x940168049044a) (w 0x440008923001e 0x94c47680928143 0x16dc090810c8157 0x1dc34780850b66)) (q (w 0x93c1018e0704a6 0x248c0168049044a 0x2e601280110002 0x205c51480f10ad1) (w 0x5b42c7837b118e 0x15142a4858d02e2 0x2e448e84af0b46 0x1abc07f874100ca)))) (q (q (q (w 0x2b4402c804d0d5a 0x2ac5e38d29138a 0x11bc21f88d9010a 0x1a2c32f8efd0d1e) (w 0x381c129801b0142 0x89412781f70406 0x3c012802d0092 0x28600880011246)) (q (w 0x4f448d85911189 0x2448e8d2306a6 0x3d8422e8457138a 0x1dc347846f14da) (w 0x89412782530036 0x3c012802d0092 0x2ae00880011246 0x28437785d31339))) (q (q (w 0xb434780490156 0x4491800f004a 0x2dc405240018022 0x7647538a5104aa) (w 0x133c02387d4801f 0x141c0978bf7016e 0x1d640c7800d1006 0xf8c09487210df6)) (q (w 0x23f2008c393060a 0x15841c9402597b2 0x11e35f87d2805b 0x11a423583ed1a35) (w 0x2864eb8e228093 0xd4a052c19b10b1 0x26c48a40ab85ba 0x214469c40b9842e)))))))) (q (q (q (q (q (q (q (w 0x357c2ea8b608183 0x88c1128cb703e2 0x3766aa8d5c819f 0x19e206fc29711f1) (w 0x167c24b808d0092 0x1262cf84970b8a 0x234a070c0e10c6d 0x6aa079c9050336)) (q (w 0x14a207ac1d906ee 0x2cf42a0410584da 0x1cfc35286a3069e 0x1afc34d41078dd2) (w 0x45e7868ed2821b 0x45c0ea81e50171 0x1bb444440b98136 0x45e18182f3113a))) (q (q (w 0x842093c41b0f25 0x32c24340fb81f6 0x4741fd8b1a8197 0x1640be412f8232) (w 0x4d63f081d88263 0x37209dc1a50b4d 0xb6c74940dd8dda 0xb4c0ae897c8297)) (q (w 0x55e541843482ab 0x24e20aec77f0455 0x5546ab416594ce 0x5a636988f882ab) (w 0x24ba0b6c223049d 0x23320b7c93301a6 0x5bc09588d101a6 0x52e0a5815481a7)))) (q (q (q (w 0xf20aac6ed1491 0x37201ec00300d6 0x1462035c3150c36 0x3d2453487150232) (w 0x52c37681cb095e 0x34c43f892c82df 0x1fb40c78909089e 0x1bd437d84931096)) (q (w 0x1c5414f86bd0d56 0x2c8c2ce85b70c06 0x1a34237816f0936 0x9440d680770c32) (w 0x311c4e8825301ba 0x120c0f882d119f6 0x88c292816d0286 0xa2413486ed00d6))) (q (q (w 0xc0a5827d050e 0x7c45f8406b94da 0x50c3768e93128e 0x9f414486ed0446) (w 0x762035c06b0296 0x1af42b540d39d22 0x3a341ea80d305d6 0x152476380d3061e)) (q (w 0x34e57e87350e72 0x3760f2830d042d 0xe3c1c5816d83b2 0xc12069c0d302df) (w 0x2bf476441719d1a 0x1e4439e417382de 0x19a4047833f02eb 0x289c1208253032a))))) (q (q (q (q (w 0x1cdc35e86a082fb 0x146c74683ff18ea 0x5f4049845d08c6 0x3a4417580370392) (w 0x90412986690c42 0x1ef4471417d944e 0x60e47588ef0f12 0x63c1f284db0acd)) (q (w 0xc1421687030b32 0x25cc249878310c2 0x60c35b86ab02ea 0x94c03b817d011a) (w 0xbac187819503de 0x25ac33481b10482 0x2bf40b98e91144e 0x2e4069864902de))) (q (q (w 0x762069c9270e36 0x6543dc416f983e 0x11f40b741738346 0x5d60ca8e8902e6) (w 0x5c46c980111189 0x24a2008c17502da 0x239406980110a9e 0x2e447240118172)) (q (w 0x8742ea8df882e3 0x95412981f105a2 0x1fcc459417d8e7e 0x25b4435854f116e) (w 0x13141ba878f0a02 0xbac187817d1dbe 0xec40f88241043a 0x249c578825504a6)))) (q (q (q (w 0x1d642cc417d81a6 0x3c020c1c0770df6 0x60c0be418583e2 0x460ba801102e2) (w 0x8f41da81950609 0x7c4187824f0f22 0x1e443f2417182b6 0x29bc175830f1262)) (q (w 0x5d6496896b042e 0x17540238df91265 0x24c476f88110c92 0xc3c16887910fca) (w 0x24b449b873f05d6 0x1dc426404782e2 0xe341d8817315e2 0x239c0b88175008e))) (q (q (w 0x307c0b9404781ba 0xc3c3a44171832a 0xc1423b8791111e 0x16840b889090726) (w 0x2e40698927008e 0x15141df8420808f 0xba409f80c5139a 0x4fe39f84c30516)) (q (w 0x261c237868d067d 0x17e43828973101e 0xbac044801d14ba 0x22ba00ec1f1042e) (w 0x24c3c58e11027e 0x6c42a4801d0012 0x87439f82171d26 0x760f88255049e)))))) (q (q (q (q (q (w 0x1a342e5882f1261 0x11741b289370d92 0x6c40b8801d0b42 0x93c10e820f04aa) (w 0x1cfc10b830f0f22 0x3ee42a2401d83e2 0x273c02c83ff0cca 0x24c256803711da)) (q (w 0x2263c58796806f 0x175c2a4851b006e 0xf6406e88110c42 0x175410e824f03de) (w 0x34c4938047003a 0x9144e78092806f 0xc3c1db83b1037e 0x87412781ef006e))) (q (q (w 0x249c023801d0baa 0xcfc39e403781a6 0xe343cb413f94de 0x13942644173861e) (w 0xb440e48eb90b56 0x4fc12283b1076a 0x3a4c47680590a8a 0x75c06e873f000e)) (q (w 0x34c0b9854902e2 0x7bc4b5813e82eb 0x5c406e81750126 0x7401b81730f22) (w 0x760698927008e 0x2bc403b8763031d 0x32f40b88037871a 0x37646480b90622)))) (q (q (q (w 0xde0b880370761 0xd6a09fc5a11235 0x3b7a0b9ca7d0f16 0xcfc12a82530482) (w 0x5cc3c88987003a 0x27c44648037061e 0x5c400880470df6 0x22406e80d30172)) (q (w 0x440698047027e 0x3b42008c91d01ba 0xc1c39f82e50552 0x2e43b18720803b) (w 0xe240ca801d01d6 0xc1c1db83070762 0x74008816c803b 0x760f68cb68023))) (q (q (w 0xde1008aa103b1 0x11e18b85131ab9 0x9da044c1c5076d 0xe202dc05b14be) (w 0x1d04069c73f0dda 0x4fe4788a5281bb 0x5b639089bf1035 0x5c606e89a70021)) (q (w 0x2e606980b90e81 0x2d52069c14b05cd 0x1ea2011c0230042 0x8f401b401b8036) (w 0xb941748cf3168e 0x37c20a5c2890de2 0x29e4736417383ae 0x34c17141758782))))) (q (q (q (q (w 0x5f60f280d38dda 0x34a0c1c287075d 0xe20c5c1eb062a 0x664445419f8022) (w 0xd620ccc2131182 0x15d465841a38dd6 0x6c622188b88353 0x25220d9c5a10b7d)) (q (w 0x1cfc03441b9800e 0x1260e0804880d3 0xf20b0c1611e3d 0x1cfc0a1403d83a6) (w 0x6fe00387ee8287 0xa202dc05500b5 0x74c1c8402981ca 0x72637689c081cb))) (q (q (w 0x12ca07bc6f701ed 0xc02d41dd834a 0x78618582f680b7 0x1ae20f5c2450ce5) (w 0x220a083c6bb020e 0x167401c41f38292 0x6f446241f9833e 0x1fc46481951b5a)) (q (w 0x7e40b8891b111e 0x2492105c19f038a 0x101c48d42118f1a 0x8ae57883b4842f) (w 0x82c74480770922 0x8de105863a845b 0x1bfc076820b0edd 0x26ec42640ed8416)))) (q (q (q (w 0x223c49188e5010a 0x22a40b742399236 0x5be1058e89033e 0x29ec4fb87590471) (w 0x7e40b886fd0df6 0x8b611b80ed045a 0x1b3404f864b1241 0x1edc1aa85d70c56)) (q (w 0x1c6c37a8a2d1496 0x107c1dd8b96813f 0x3ae42ea8a810262 0x7c41688923013e) (w 0x8f4115824f010e 0x2ce41cf8243061e 0x11241da808902de 0x8dc0cf873f02e2))) (q (q (w 0x3a240fc80ed0e36 0x4fc494820b045a 0xe601c820b1d12 0xa54367887d0f19) (w 0xe476386ed0622 0x2261c781d903ca 0x27e01c8311076d 0x5c42cd81bd0ec5)) (q (w 0xd9c0b640ed832a 0x3b4443889f0252 0x7140de83110dda 0x239401c809f032a) (w 0x3b60f880d2813f 0x22204fc0b9013d 0x32f41db8ec71cb6 0xe601c809f0622))))))) (q (q (q (q (q (q (w 0x4601c801101b9 0x59a01cc0a3042d 0x22649c893f02ca 0x27e6c78ad115b5) (w 0x27443468edd0c85 0x2ffa051c65f043a 0x13c0bf40b98cea 0x1f9a06ec153029e)) (q (w 0x63a094cb4d16e6 0x54a09fc7e70ff6 0x1c049414f80aa 0x3a3c49b4167800a) (w 0x240417a895682db 0x1dc538416f91ba 0x190c21d841e82e3 0x2faa027c247009e))) (q (q (w 0x263a08ac115048a 0x3740bc419f85d6 0x150c6eb854681bb 0x18fc46f864682f3) (w 0x71663885c8837b 0x20fcc0350179 0x4e009820b8022 0x8ae2e98bdd0379)) (q (w 0xa82116c6e90c5d 0xe1c14f423787c6 0x514757423986fa 0xd1c41c87388477) (w 0x16b42d98e07015e 0x31405f811b0232 0x4660038031027a 0x3fc211ec20f0165)))) (q (q (q (w 0x6aa128c6ed062e 0x7e450741ab8716 0x160c0ea831f170a 0x1dca0fcc57f0af6) (w 0x2f40918a6901b6 0x484158811a84bb 0x986446877284bf 0x66c0528de70399)) (q (w 0x4165938104814b 0x41405282751199 0x4e41a888be814b 0x190c05281250256) (w 0x20e44b4823f134e 0x167c026843700ea 0x15fc2c185490b3a 0x13603b85b10b5e))) (q (q (w 0x1d61a880cb0699 0x16c42d7804d015d 0xbac1ba87c700c6 0x1362d885af015a) (w 0x36c05680190215 0x1340918121017a 0x16c42d7857b0b06 0xad412e404d8b5a)) (q (w 0xd3a052c123017a 0x46c12f8a6914c6 0x2b477f8036815b 0x8641118875014a) (w 0x29412a82530402 0x16c42bd859d0026 0xd4a01bc5830b5a 0x15c00980a505a6))))) (q (q (q (q (w 0x6407f809300aa 0x167c01b81670302 0x15ec2d885ad009a 0x283a00cc59d0b06) (w 0xde2c181990066 0xbc00489af03b1 0x640098a0f006a 0x6b44cd80a0809b)) (q (w 0xbac15983750f8e 0x36c4468da7023a 0x16c4004804d0702 0xd401b80130b5a) (w 0x64507802f0066 0xa9c07f812e8067 0xe043b98a691e42 0x33641f0403783ae))) (q (q (w 0x4bc38b80ff1372 0x7c1fe85ad0e7e 0xdc0ec821f070a 0x15fc2d8802f000e) (w 0x160c01a859d0af6 0x7e00c8013141e 0x7641c2802f1331 0x640098a0f006a)) (q (w 0x5cc5268328809b 0x76410f801f009a 0x16740198007006e 0x16c42bf857b0b06) (w 0xff401a80130b5a 0x23dc00c8a0f005e 0x7642d88a268033 0x640fc80190356)))) (q (q (q (w 0x2d343fd40198b62 0x23140958720803f 0x64105802f853e 0x1dc1b040338b06) (w 0x165c4028493031e 0x283c09580ef07b6 0x4c0ec89251156 0x15242cf88c51212)) (q (w 0x160c00c820b053e 0x86403a40338066 0x49400f8e0d070a 0xcc48d401f8e42) (w 0x6401740338b3a 0xbe10580630b06 0xd0c112868f1a71 0x93c09f8209062a))) (q (q (w 0x79403b82e705d2 0xde39f81d314e2 0x1d6401780eb01e2 0x82c14f85af0df6) (w 0xcc2ce85830032 0x8840278248805f 0x16742cf86630852 0xa7c00f4033870a)) (q (w 0x160c014828901e2 0x64105802f070a 0x7a014c73f0b3a 0x1594287401f81e2) (w 0xa7c198801f0376 0x184c526401f870a 0x160c01485d5003e 0x7640198a0f0b5a)))))) (q (q (q (q (q (w 0xbc2ce80190416 0x1b3c5ad401f8026 0x131c0648b548053 0x276a019cf3303da) (w 0x1aac3e883a90da6 0x1c6c71183550e42 0x74c2c1829f0b4a 0x82c00c81cf01e2)) (q (w 0x4c43485d50066 0x7c014859d0af6 0x226439f85ad005e 0x13600f857f0af6) (w 0x88c0048e431101 0xd4413483cf03ba 0x4942558d95069e 0xa7c07881cf0e42))) (q (q (w 0xa24130899e809f 0x1cbc34689a7009e 0x1674009804d0e56 0x82c00c85af0b06) (w 0x16b4017801f0052 0x265c00f404d8e7e 0x381c20e404f809a 0x1ad439a84c70c72)) (q (w 0x15ec2ce873f10d2 0x13c1cb804d005e 0x82c00f81d30b06 0x39241ec83fe809f) (w 0xb8c17482070412 0x174c507873f03ca 0x167c027872b038a 0x16b401785b10b3a)))) (q (q (q (w 0x1362d7801f009a 0xa244648171027d 0x82c14f859d009a 0x7c01785830032) (w 0x8941a640198002 0xe04000827d003f 0x2e2c49040198032 0x200c462891b1212)) (q (w 0x15242ce859f0df6 0x6600980190b06 0xbe0cc8e470221 0x267a026c4a70221) (w 0x3014137404f8e7e 0x79417140558cb6 0x1d610485f480af 0x2050c3150001))) (q (q (w 0x286050801302fa 0x762052c1ed01a5 0x4c00c8cdb0142 0x27c6d285d68143) (w 0x167400981d9044a 0xe0400f40ad8b3e 0x4c00c80ad0b0e 0x246c0598920803f)) (q (w 0x34e43248b91041e 0x26ca056c7390e6e 0x214462804f0256 0x76448d80bd8002) (w 0x4c05683870702 0x2844d3801f0032 0xc405740cb8b3a 0x248c09d888e815f))))) (q (q (q (q (w 0xdc00040db91ee 0x3ac0cc86fb0eb2 0x147405780db006f 0x19c41dd83bf088e) (w 0x7642d985b518f2 0x2b41aa83870702 0x269c00f80190026 0x3062057c59d0142)) (q (w 0x3a2c51186e30776 0x634448833c81b7 0x640cc80db006e 0x269c48d86fb0eb2) (w 0x16a201bc59f0b3a 0x50c07840db9cca 0x70406d80ef81d6 0xc408d40f1832a))) (q (q (w 0x3242077c0eb01de 0x46c09180c70626 0x8e406d40c78062 0x306427880ef018e) (w 0x3c42e48e47093a 0x32c1a180af006e 0x2b41c0838703b2 0x7c4d3859d0026)) (q (w 0x7e10580190142 0x337201bc75b0001 0x1cdc0098b91026a 0x1ce4324823d0032) (w 0x167400c891b1242 0x662056c59f1212 0x36b2026c29f009a 0x1341d480bb1cca)))) (q (q (q (w 0x1f1c1aa83430fc2 0x2f437d875906ea 0x8bc46d404d91ee 0x37c1d482eb05ea) (w 0x1f1c02688f9126a 0xdf41c381d906ea 0x4c05683550702 0x6400f8cb10b3a)) (q (w 0x9640ec404d8142 0x32c40268c4b18ce 0x642ce859f003e 0x228c000401f8142) (w 0xe040ec88990daa 0x44a026c013003e 0x15402685d5001e 0x76400f859f0e7e))) (q (q (w 0x1d72007c0130702 0x3e00783bf0cce 0x32da011c02307a5 0x15a026c1ed00ea) (w 0x15639f8289033e 0x2714125811906a5 0x29ac7218e1f0012 0x73c13284330382)) (q (w 0x2841d483ab02de 0xdf41c38355003e 0xe040ec8203001e 0x15400040758026) (w 0x7c1aa838103b2 0x1f0c46540558026 0x2ea056c8cf11a6 0x2405686a10c0e))))))))) (q (q (q (q (q (q (q (q (w 0x29ac721819b01e6 0x66472385c909ea 0x28402a8195053e 0xdf41c081d9070e) (w 0x1af41df800f0026 0xdf447b80190e66 0xcc00040558026 0x198439688690baa)) (q (w 0x7c39f83bf00aa 0x4c2ce838103b2 0x1564cb80008067 0x76400780330ce2) (w 0xa7a007c0130702 0x2e1425c402f805e 0x324061841d039e 0x1d410640ad85d6))) (q (q (w 0xbac1e080350eb6 0x76435587d10752 0x301401783550702 0xe1c019801f001e) (w 0x2be00c801306fa 0x185c057801d06c5 0x2405686bb0baa 0xea417583c1138a)) (q (w 0x76439f86ab0fa2 0xbc1aa80a10702 0xcc00f800f180a 0x64009837d070e) (w 0x22ec144804e803b 0x1b8407f40ad86c6 0x2b45c28035023e 0xf0400e800701d2)))) (q (q (q (w 0x1aac3e883a905d6 0xd54050838103b2 0x7c0078c05005e 0x4c1be83870066) (w 0xf9c04a401d8032 0x7444d80750176 0x1d643e883a905d6 0x301401786fb0d56)) (q (w 0x641be800f0066 0x7c1aa8013070e 0x76402a859d0142 0xdf447b80130702) (w 0x984027400f8026 0x894009401d8512 0x747248454805f 0x7640008289009e))) (q (q (w 0x7c00787370dae 0x3e00980190b3a 0x3c00cc9930025 0x7608b8884801f) (w 0x26e200ac0150bbd 0xc2200fc243047e 0x10bc31840339bda 0x13ac1e04035884a)) (q (w 0x27145e3404f9a0a 0x2560c48b2c80eb 0x52a050c01111ed 0x2d842bb80cd0192) (w 0x93a056c2890de2 0x662057c1ef0432 0x2ee14f83010092 0x3c0ce40bd8022))))) (q (q (q (q (w 0x8940b08eee8187 0x171424085c2818f 0x36e14085768197 0x14aa06ac0d50b89) (w 0x200c0998721016e 0x1dd411b40b78df6 0x1bec431802d131e 0x11d401640df8ac2)) (q (w 0x3a603b818e805b 0x191a077c5491025 0x25a078c25308c2 0x1bcc6724097835e) (w 0x7c407b40f383e2 0x7c407f410583de 0x3fe17d80071d26 0x362085c6d11c8d))) (q (q (w 0x69419640d98d7e 0x17341d9411184ca 0x152c2a68a2e8227 0x4662b68290822f) (w 0x249208dc5d30c45 0x364480411f9726 0x2462090c90711fe 0xa7c0cc81950b3a)) (q (w 0x24a4436891a825f 0x167c46289091242 0x208a099c00f0b3a 0x155c00980010512) (w 0x246c1b8873f0256 0x24a4462859d11ee 0x100c6f34135801e 0x42c598413983b2)))) (q (q (q (w 0x128c253873f0456 0x391c02e85f08277 0x14e24e841f00a6 0x14bc0718af101b9) (w 0x8b45ad81d90266 0x16cc2d7873f0da2 0x376003859d0b6e 0xc47f886dd03b1)) (q (w 0x94c10d8a8f1f42 0xc672385b70e7e 0x4ce18e86dd1fe1 0x4a018c0870061) (w 0x1dc0ec8af11bce 0x1fb42378909042e 0x21e2cf859d0df6 0x3a2c2c4873f0266))) (q (q (w 0x76209fc5b30b3e 0x4cc2ce813f0146 0x167c74585890e7e 0x1a9c61741338b66) (w 0xb6c700413f8e7e 0x3e4720813f0d76 0x1cfc29183d30c06 0xfd42db85b30b3e)) (q (w 0x4fc4ca8622827f 0x944099800f0dca 0x4fe02383f5062e 0xab415c83950ba1) (w 0x128409f414383aa 0x94418b83f50286 0x4cc2d985b7008e 0x1dc10b40478002)))))) (q (q (q (q (q (w 0x6f410b413384aa 0x11bc2ce80770262 0x50e18b8000827f 0xac0188db9006d) (w 0x1b94278811d0246 0x3fc402385b7001e 0xae39f85b30286 0x3fc401586dd1c8d)) (q (w 0xae023873f0286 0x11c39f810b1fe1 0x3740a940318056 0x5fc2608383029e) (w 0x1b4407184f302ee 0x14c037813b1c8e 0xc9419181d9026a 0x11c015822d0062))) (q (q (w 0x16dc2d7859d0b3e 0x25c472f402b8b66 0xc9c3b783b5051e 0x2cc4388802b0b6e) (w 0x2d6c0ec84a70946 0x2842018c5b30e7e 0xde2d9873f12e2 0x5ec0a7857d01c9)) (q (w 0x16bc2ce80371b32 0x128c598802b0b6e 0x1bc2d9873f094e 0x5fa01bc011026a) (w 0xdc1c18f3309ca 0xc4008813500de 0x1cfc3688b5b03b2 0x391c2d985b70b5e)))) (q (q (q (w 0x167c0518e8a8063 0x1cfc5ad81d90062 0x46a01bc5b30b3a 0xfd401b88690942) (w 0x167439f871116b6 0xed409a40378b66 0x1b40bd40478b6e 0x190a029cedd00ba)) (q (w 0x14c636823f048e 0x16bc2ce859f008e 0x273c76e40478b6e 0x16740238a81048a) (w 0xde409a40478b3e 0xac02340538706 0x1c07340478da2 0x31b42208d4300e6))) (q (q (w 0x167c0b389b4800f 0x1284541405d8402 0x3b746d583470c86 0x16bc007859d0b3e) (w 0x384c3ab406d8b6e 0x1be00782290282 0x1bc02e80e700d9 0x16bc01580070732)) (q (w 0x16dc7188135001e 0x1c34018804703b2 0x28fa02ec0370da2 0x1bc76e805d087e) (w 0x38c409a80070732 0x1b44386804703b2 0x3c2ce859f006e 0xc401585b70b5e))))) (q (q (q (q (w 0x1bec3f68132800f 0x76410089a7006f 0x11e2ce800708de 0x17542848e8b18d9) (w 0x4d419380ad003e 0x16dc2d7859d0b3e 0x74c00380310056 0x14c1da804700a6)) (q (w 0x1e00985b7008e 0x8045948e3d1d15 0x16cc2cf81d30412 0x4c007873f000e) (w 0x93c4a08092803f 0x8642cf80af04a6 0x4c00f832703b2 0xf200fc20b0056))) (q (q (w 0x4fa018cedd0262 0x2bc40e989a70fda 0x39201ec5d90df6 0x4a023c5b71fba) (w 0x27412480538432 0x19bc0e98327008e 0x82c01e84a7093a 0xac003800f003e)) (q (w 0x6f40c285d6807b 0x74c193803d0062 0xac2db859d0b3e 0xae105801f000e) (w 0x175c2fa844d07a5 0xda018c59f0e7e 0x82410080310172 0x12744d3802b03b2)))) (q (q (q (w 0x1c456801f094e 0x3c2ce859f0e7e 0xc2c000400788de 0x21ec0434007800e) (w 0x1c5425086dd0da2 0x16cc38b861b0d0e 0x2fba00fc0070e7e 0x1c5c7a380d303e2)) (q (w 0x7c39f85b3000e 0x2212003c0130002 0x22f200fc1a50342 0x3ac60982250d96) (w 0x13742d48759118a 0x1fc73089210df6 0x1cfc042891b111e 0x4c2db85b308de))) (q (q (w 0xae2ce89a70002 0x22ac18180b50071 0x7c009807f124e 0x1c00089a70142) (w 0x223c015859d08de 0x4c05680008057 0x6f4732807c8063 0x55c0eb81d30482)) (q (w 0x3c2ce859f086a 0xac25389a708de 0x2041188634806f 0x101473080d90c96) (w 0x35ac63d80371242 0x1f1c41d885b0fda 0x1bd41ba86fb1052 0x444928ef911ee))))))) (q (q (q (q (q (q (w 0x249c49180310666 0x21400089291236 0x11bc007859d0026 0xac25389a7000e) (w 0x155432987d2806f 0x960128900807b 0x19fc1e281fb18a5 0x17ec5ec85e11342)) (q (w 0x1adc40e83751076 0x1e1c25b87a0808f 0xdbc63d86990d36 0x174c45089251df2) (w 0x23dc6b58047123e 0x248c19982bd0022 0x2140008929124e 0x20ec42d87b50026))) (q (q (w 0x18c1ba86b70f8e 0xdc72384cd0b96 0x1c01584a7134e 0x2972023c00f08de) (w 0x4011804d1d06 0x129c251873f0026 0x17642cf80070056 0x1e01b80470baa)) (q (w 0x2492011c2811249 0x1acc492402b850a 0x11e35a8924806f 0x1762026c9c51249) (w 0x1b3c492405d8d22 0x1b634884ca80c7 0x2492037c4c31249 0xa2449240738d46)))) (q (q (q (w 0x21e145892480fb 0x2b9a049c6910bad 0x2d54492409d8d22 0x28e3488c688143) (w 0x249205ac6911969 0x348c49240b999ce 0x38e3488c7881bb 0x2492072c69117e1)) (q (w 0x26e449240e79136 0x46e3488d388217 0x249208ecf811249 0x28cc4924131914a) (w 0x9e01389248267 0x10209dc5771249 0x215449240418d22 0x50e20a8924827f))) (q (q (w 0x1e8a0a7c55d1249 0x1f7c49241538d22 0x59e34881b082af 0x24920b7c6910351) (w 0x1a440d941718e12 0x5de2a9892482e7 0x25e20bdc4551249 0x2d1c492417d8d22)) (q (w 0x60634888d482ff 0x24920c2c3a31249 0x33c492406980d2 0x6264208924819f) (w 0x2220a5c14b1249 0x41c49240898d22 0x6e00d8924820f 0x24920bcc69102f1))))) (q (q (q (q (w 0xa44924115822a 0x36e06d89248053 0x249203ac0751249 0x1a4406040ad815a) (w 0x4d609a89248183 0xfa018c0311249 0x210c47c403f812a 0x74c549409591fa)) (q (w 0x6862ab8274833b 0x696487807b1221 0x20b405984a90c65 0x7540f040b38dfa) (w 0x23a43ec83048353 0x6b610d8fca8357 0x954112805d0c4d 0x48448241af849e))) (q (q (w 0x1ee325807a8243 0x6c62ce856f1ce9 0x64e03b80eb0325 0x5ce108817300d9) (w 0x1eec064857301f9 0x175406d41b38192 0x6b417f80ff03b2 0x3fe0478ab914e2)) (q (w 0xec09182d704a9 0x360c00180ff02b2 0x1b426384e5077a 0x6cc45d808f0192) (w 0x5ac0af80608077 0x8c06d82bb0baa 0x56c3128d7f03b2 0x4425881cb02b2)))) (q (q (q (w 0x4ea011cab9077a 0x56c030c2db0baa 0x1c540118e9305fe 0x360c233803b0212) (w 0x2ae426384e309ca 0x22ec04780c900da 0x95a011c1b30b3e 0x106c02f8a5f00c2)) (q (w 0x2ae40d9808f0046 0x94a011c0c900da 0x36040d9805900be 0x3602011c1b30046) (w 0x6cc01185a10832 0x16840b980128047 0x7c412a403b8192 0x131c1de83d7011e))) (q (q (w 0x8c06480210076 0x32401180210012 0x6743d940218002 0xc2c79c80d28047) (w 0xe8201dc1d70dda 0xf9c0c8405f940e 0x1ff2036c49300c3 0x3260f782271032)) (q (w 0xee01d818b03b1 0x36e007872b0b81 0x2060408137031d 0x3fe3148b2f01c1) (w 0xe0c5038e2b01cd 0x187c6b941098216 0x4d428987170b92 0x229a091c3250e7e)))))) (q (q (q (q (q (w 0x256200fc01f10ee 0x261c5dc830508e6 0xc209bc3751016 0xaac0d140318baa) (w 0x10ec054413b83d2 0x2342468bd51992 0xc2054c5150a1a 0x2b1a09dc5a30276)) (q (w 0x56e0e981d512fe 0x250c49e811111d1 0x56c09b88fb1126 0x79c27a80a900ca) (w 0x2b6c38b811d0406 0x74c39f8e9b04aa 0x168c19280851236 0x1d2032c13b027e))) (q (q (w 0x74c0ea8efd00be 0x24409d820b0026 0x17e2d18065011e 0xd5463a81290355) (w 0x83c31c87350e66 0x14541278a3d030a 0x18c0ab84f50a1a 0x11741ae805f0052)) (q (w 0x21439f806500ee 0x4ec09f85a3064a 0x4d40db81228053 0xc94014800714aa) (w 0x7b40e485f48053 0x430a873f062a 0x4a018c59f0062 0x3162018c03100aa)))) (q (q (q (w 0xc5439f808701fa 0xc42d185730052 0xc5439f80570002 0x35c0bd40298002) (w 0x39bc10280d280ab 0x167401f4057862a 0x17e7cc80ca807f 0x1962e38b870b85)) (q (w 0x147a02fc1b700be 0x4240bf40758b3e 0x2461998012810f 0x4a054ca070025) (w 0x2bd467840cb81ae 0x23c3a28d810bda 0x34c42d084190006 0x35e2fc81b4811f))) (q (q (w 0x3bec31882330429 0x167c0d74109880a 0x282088c1f50026 0x44400981f51c92) (w 0x47605780128223 0x246c49481131241 0x20b448f89a71246 0x4442ea80ad0dfa)) (q (w 0x48e009800f0b3a 0x48c7ee80231e89 0x3c39f811d0076 0x6a091c1110026) (w 0x48c6c789b50126 0x167c009811103de 0x4a00dc0030b3a 0x20fa088c1ef147a))))) (q (q (q (q (w 0xcda06fc37101be 0x102c3a84123862a 0x14a400684b70fba 0x137439085210a0e) (w 0x4a637d88030256 0x2963c083150149 0x4de04183c708a5 0x231209dc0570c01)) (q (w 0x4c209fc7f10aae 0x10e09c8aa10086 0x1c52035c06b12f9 0x4c639f830b10de) (w 0x51406fc0df1189 0x4e603e8dfd024a 0x4c600981310001 0x4c000899901d9))) (q (q (w 0x10a405483dc81db 0x120c3b541578026 0x56e00980010152 0x56c46285510251) (w 0x168c2b981571242 0x246c00084f909fe 0x3a34455813103b2 0x37a094c92909ea)) (q (w 0x1ac6fe81250152 0x400888f70026 0x76409480af0e36 0x3a3409880010026) (w 0x10ac03340af89ea 0x37e0a483f080cf 0x4c40ec89931251 0x3a34000801300ae)))) (q (q (q (w 0x1cc46fe412989ea 0x474000415f80d6 0x2bc094871b02be 0x4c098805703b2) (w 0x247474684f50002 0x10c09940af810a 0x15c05c81d9022a 0x632021c0010026)) (q (w 0x1f243bc83a90206 0x15446283710312 0x21439f85a30ae6 0x37f4092801111ee) (w 0x1f402b80b903b2 0x10c49480130002 0x22ac48d84f51d1a 0x76402189290272))) (q (q (w 0x4405c805711ee 0x13d404280010026 0x3832021c0af1d1a 0x1c842d4812500ee) (w 0x10e021891c815f 0x1a3c3ee803d1245 0x8d40ff85f90ea6 0x35ac4c2898f0e02)) (q (w 0x140c27d8ef70606 0x22ac48d892911ee 0x1f1c0078007124e 0x10c2ce837510b6) (w 0x263a003c0010022 0x23141b880af0206 0x1ac0ec8dfd0152 0x4c449488f700ae)))))))) (q (q (q (q (q (w 0x3c27a80131156 0x10c00d8011000e 0x2642003c0850002 0x4d447b817b0606) (w 0x249c00980110036 0xf602180070002 0x4400d80550269 0xc402bc0010026)) (q (w 0x1c021859d007a 0x24a2003c0851156 0x2ee4182830301de 0x249c48e891b11ee) (w 0xc12018c0070022 0x182c494803d81de 0x249c48e88f70606 0x21400080070022))) (q (q (w 0xf6181803c8087 0x23140a28dc10ff1 0x1c01e892909b2 0x10c009807d0062) (w 0x249c00888f70606 0x4008815d123a 0x3c30589288063 0x4d44c8817a807b)) (q (w 0x6c47b8303007a 0x449380130022 0x22ac0428031000e 0x168c2b980ec8063) (w 0xe1400780310002 0x1364462403d8026 0x2a405cc2eb0087 0x24740358dfd05ca)))) (q (q (q (w 0x1c39f859f0ae6 0x24a400980010062 0x56c028813a81db 0x336c028c76b070e) (w 0x15cc2a48125118a 0x168c182872106ae 0x401880071236 0x3be007891d0026)) (q (w 0x29418280af1305 0x4c0008031000e 0x1e6a052c00f123a 0x248439e85a90896) (w 0x3dbc06981db008a 0x4018800700ce 0x2424007891d0026 0x24c48f80ef0b42))) (q (q (w 0x40e3d58922808b 0x168448480a5008a 0x3c48e800701de 0x23140548050808b) (w 0x15cc2a4855119b6 0x1c48d85a3060a 0x247400980010062 0x11bc1ae4051801e)) (q (w 0x3dbc172873d1e42 0xc4003873f00ce 0x3c48e80130002 0x242408180eb00a2) (w 0x247402280510b42 0x32a022c007001e 0x1dc1a788c514e2 0x1c842d481250256))))) (q (q (q (q (w 0x2312028c0130002 0x3dbc5bc8dfd0152 0x14407582e505d6 0x65c48e801b00d6) (w 0x401880070e7e 0x1bec4f889290026 0x1a32028c3750f8e 0x51445a8ce911be)) (q (w 0x248c462846f0246 0x24743d588630e7a 0x246c2d0859d1212 0x23dc022892900a2) (w 0xc400380010026 0x15cc02a88c4808b 0x15c48e85a306ae 0xc4003891b0052))) (q (q (w 0x3f2014c0130002 0x1bc207814b0076 0x18c0a781430a76 0x4009807d0062) (w 0x3f4067891680a3 0x1cfc7b7803b05ca 0x4009807d0062 0x39c0a280b880c7)) (q (w 0x24a4031815f1bfa 0xa42ce891d00a2 0x4c03e8031000e 0xf42ea40298002) (w 0x168c2b980ed02ae 0x3dbc4aa8057015a 0x1cfc01480eb05ca 0x4018801300fa)))) (q (w 0x5140218928807b 0xbac48e803d00a2 0x52c4aa82e500ae 0x23dc03e802901d6) (w 0x1c39f80010026 0x82c04280450062 0xf 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,182),(3,1826968),(7,16980386015),(8,1581239),(9,186),(10,886396504000112935318688727112),(12,2072749),(13,123710024900743),(14,9113376198725078556688),(15,105563317993505),(16,14161666199),(17,76171477306278366437384364),(18,886437612163876186140134916160),(19,1139534962821079154),(21,102816485367922),(22,4612194978516896579613),(23,1925291),(25,8228090130621636223126),(26,1630361895557537869),(27,1108019663919792242),(28,1053962164941479950),(29,1121499123834781831),(31,123709756219537),(32,5111783788617578445595763295969395),(35,1108019662846050418),(36,123708950913169),(37,9150621010532305518689),(38,842271545871089778),(39,1058466323519627468),(41,1417387),(42,6899906534668695027826),(45,999912929011916939),(46,15705333875),(47,1013431975841865881),(48,157241303105558),(50,8302034751047723122845),(52,1017936123883069554),(54,238055407747094),(55,120410684416114),(56,1035952721482965170),(57,135806129430642),(58,1013430876330262673),(60,74962256289212361784475745),(61,4612203994514123972650),(62,102816619585650),(64,1288079526508888075),(66,33),(67,842273747042017394),(68,70730646958599258543751206),(69,9596829722),(71,14698537099),(72,59),(73,15436898419),(74,7342801794834034060705374474338346),(75,436899197003243549),(76,1085491220153868441),(77,12953542829),(78,1117027412326383731),(79,1058470171877425339),(80,842273746773524594),(81,9335169523761758765171),(83,11140333594),(84,10537361542),(85,9113533846159560597658),(86,1017933375104016498),(87,102815947292694),(89,69521277926230652866912298),(90,579423041886100377884641820787),(91,50032745381907),(93,113812339654689),(94,113811735674913),(96,626472622134709627167687671923),(97,139103321661585),(99,1135039063265132731),(100,8670987648568349089959),(101,12684951709),(105,1121499123901980838),(106,1085491220154286240),(107,13208918187306155597927),(108,4612231017211802509372),(109,9335156013512968044752),(110,8191340768108660023410),(111,9335038892432046751883),(112,58830449360938),(113,9335169523761758806131),(114,5111783788617578445595763363078259),(116,157239759601690),(120,1058470172212977834),(121,1040434330541932691),(122,8301904130713262031001),(123,8486502173637977514081),(125,100615582834826),(127,69520318695538267999698986),(130,999899733798363233),(131,68312389427989571186147442),(132,7342497225312352008643820904333318),(133,846779546565165170),(134,13651153631026661310514),(135,1053957225595887754),(136,15772082311),(137,896306371617738378730550288463),(139,1747449987975569480),(140,1139534415481421978),(141,626472622134709627167352127603),(143,1108009767442727026),(144,623996742056138868812214173756),(147,129207784562827),(150,6752269527285920596103),(151,1013430325567782945),(154,1013432524591038578),(155,1504258905692782599),(159,5755947167478973161532),(165,842273745968218226),(168,123709286916303),(169,14020660539472516710460),(170,136904298848439),(172,12282306699),(176,129207784399021),(178,8634112177563386011744),(179,1067475172176011379),(180,8043645211177990488091),(182,9298212975317508284491),(183,9335169526510470668403),(184,76171477238698530349047922),(186,8892344075504718610636),(187,1108009763550158962),(188,8191340768106445422707),(190,9335169526510873321587),(191,842273747041992818),(192,579423041849148311052202623091),(193,6899911046515263742099),(195,76169411027718040785748122),(199,157232310468622),(200,157232310435854),(201,157240565883023),(204,105563586428961),(207,101709188136992),(208,4612167953620597448730),(210,70730646877534465519370282),(211,123158188392481),(212,9335174029561080242357),(215,8523400178032964845683),(216,1013430326775996573),(220,70730351788226114403623059),(223,67103463590360543837479059),(232,222104838832168),(239,1085491219751624864),(241,9187491980133442781341),(245,1135037413930401981),(249,120409074057355),(251,126456052400296),(261,193),(264,14899667058),(265,85771571175457),(275,129207784661131),(284,1139514622124163105),(285,1013430325232271517),(319,9076838540037661843590),(384,123158188490785),(416,139104396083388),(441,16175046861),(442,413),(499,1359887),(540,72846414707926881850220742),(552,130305953980587),(583,11806758473767282212896),(585,3547423),(622,50029926785038),(642,1139543211708735677),(656,50583642456090),(660,1558296054712582170),(663,102815948316811),(665,579422739617679909790434885779),(697,13893034119),(713,12987052816778052313120),(798,113809252540554),(814,9298240005716868702286),(852,1135039612953886909),(853,432),(859,420),(890,416),(893,428),(894,424),(905,409871001766641678),(912,2147696662),(926,53332220182560),(929,213856219643910),(931,11342561415),(935,222652312666118),(936,224851335921670),(940,3514655),(941,8228076619823156764810),(949,76471457997153916479946886),(971,138548934877277),(972,76171477306278366437417128),(978,846779546565034118),(984,36269877760486248263516184),(985,76171477306278366437277864),(986,3449203),(993,544999334170386520),(1006,224306009833544),(1008,12282314921),(1014,3514703),(1022,8670811988389457379462),(1025,3514715),(1028,940872213253382008009491488797),(1038,3449191),(1039,3481959),(1044,3416427),(1046,3481963),(1049,109412029908202684592807978),(1055,35738154827808),(1075,481935743771099215),(1100,1085491219483164841),(1112,12986944727088460570656),(1114,8080516178031825715357),(1157,5030617005654268512698271096111256),(1161,102815948218507),(1191,9076640358562769584266),(1197,8265145761001031032979),(1203,9150621011627119288416),(1214,842273747645841542),(1223,35738154893344),(1227,129205167120553),(1235,15101321294),(1241,10133700634),(1269,1139513522008596634),(1287,139103322218696),(1293,1035951624051876045),(1309,102815814008966),(1316,16510623951),(1333,12550545547),(1334,13893066891),(1338,9076640358562769608851),(1344,129206173802669),(1350,70730351783723065270190218),(1352,1135039612953886892),(1355,70730351788228314701971594),(1360,102816753819802),(1365,1135043461982617789),(1372,16577388658),(1382,129207784136843),(1384,129207784038539),(1389,15772115086),(1400,12684992654),(1430,123709890977992),(1431,8634112159971199967296),(1474,123709622419609),(1496,4381495706021261461097490666356870),(1507,129205167079578),(1515,1067476821644869837),(1540,1013431976244936864),(1552,12765709907790410670109),(1563,34759974995184208725999622),(1568,1080994218401956011),(1571,11409776786),(1574,15503966391),(1656,986402131404865678),(1707,16711925943),(1719,13892927633),(1726,11141259399),(1735,8670987648019868377226),(1736,106114214789273),(1742,13892894865),(1775,128108541304966),(1779,12617998509),(1780,129207784546474),(1787,1107986125593714823),(1791,8191340768108727459987),(1794,102816753819818),(1795,12416532649),(1809,9335151511563211866284),(1811,129207784521915),(1815,1135028616763613340),(1825,11342585991),(1826,93469830946951),(1833,75264709168105197135134887),(1834,12987016787981905813536),(1865,1360011),(1869,15637749902),(1870,70730351783723065471516810),(1877,134705946517685),(1879,1013430323420307610),(1919,981870491076845706),(1921,1013430877135913114),(1927,828762948696875158),(1934,1139540463198101692),(1935,129758144512187),(1936,842273747646120104),(1946,6899906535768945041562),(1962,127005942538418),(1970,120409073991835),(1976,1139513522210095258),(1979,103366643785875),(1986,8265123242997524987979),(1999,101717107957930),(2009,100617394946215),(2021,13892927627),(2028,113809252540550),(2030,12282085511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3ac0798e930011 0x4c2b981f100da 0x7c40d740298002 0x1aac01480010026) (w 0xca018c0850053 0xf6003801301f6 0x10e540846115e1 0x89c01ec03d0001)) (q (w 0x58447240458126 0x2442d18093008a 0x87407840458062 0x144093803c80a3) (w 0x1160188093008a 0x56479081f30b45 0x35c3544051807a 0x379c10c824f070a))) (q (q (w 0x207448f892100a2 0x29b401e40518d6e 0x91422e868c80af 0x15c10c8de704a6) (w 0x114018801300a2 0xb6c03640318002 0xf401981f301d6 0x253a019c013000e)) (q (w 0x3ac3cb82eb01be 0x86405788b5091e 0x248c72a803303a6 0x1cfc00988f71212) (w 0xdd440587c70d56 0x25a019c0310b46 0x14bc44788c5090a 0xbac53a80091226)))) (q (q (q (w 0x246c02b8219091e 0x1f1c003873f11ee 0x4c49185a106ea 0x247401880330ae6) (w 0xce23f873c8063 0xc604280310001 0x167c2ce809f0025 0xa601880290126)) (q (w 0x9fa01ec0c70025 0xc400d859f0e7e 0x3cd2022c02900ba 0x83c46287e10152) (w 0x246c49488331842 0x3c2ce80131242 0x200c014891f0036 0x11437a88290df6))) (q (q (w 0x401889a70062 0x26c07a400f810a 0x3e105800e8053 0x28412a80f91fb1) (w 0x3c00381f10ae6 0xc600985a30002 0x11c0668a6d0299 0xac2ea8eab178e)) (q (w 0x116007873f00d2 0x2b408580430ba9 0x8640fb8219001e 0x116022804383b2) (w 0x3c05689970ba9 0x168c02280478002 0x1c2022c0310026 0x3c034802b06fe))))) (q (q (q (q (w 0x4c01880450086 0x4c01880470b46 0x3e44ad814a8057 0x1f40f98df70012) (w 0x1684003800f0e7e 0xae00980010056 0x1f47aa831300a9 0xac00780070036)) (q (w 0xac09a80130002 0xc4c3ad4031801e 0x21c2ea822900aa 0x1c00d80ad00fa) (w 0x4015859d001e 0x4c007802b026a 0x3644014400f8062 0x3c01580070386))) (q (q (w 0x3e10880078026 0x6e00080071899 0x7a014c0070e81 0x1c0ca805f00ea) (w 0xc605981a48057 0xd601a864d0cfd 0x63a021c0070131 0x1c6ab404587ce)) (q (w 0x146003805e808f 0xca00ac4f70029 0x1c2e0403389fa 0x15e003846480ab) (w 0x171202ec00708d5 0x1c2a1405f800e 0x19e003854680c7 0x372034c0070169)))) (q (q (q (w 0x1c5eb406b800e 0x1d60038a9680e3 0x3a72043c0071bfd 0x1c6044097800e) (w 0x26e003890a8133 0x1e204fc00701ed 0x1c21c4079800e 0x2a60038166814b)) (q (w 0x602025c0070095 0x1c54640af800e 0x2d600381b88167 0x16a05cc007037d) (w 0x1c0bc405b800e 0x3360038174818f 0x412067c00701a9 0x1c03240d5800e))) (q (q (w 0xdcc027858a800f 0x12540ef805f0132 0x6540f1802a809f 0x44c47f405f8176) (w 0x241c48088f511f2 0x129c067406591fa 0x10e02181988133 0x25e059809707ad)) (q (w 0x35f204ec09d01b5 0x18f2059c09f01aa 0x29b420b825300d6 0x93a035c013044a) (w 0x411280930192 0x405dc00f0026 0x389c049806a8193 0x1cf2035c013082e)))))) (q (q (q (q (q (w 0xd402b846f002a 0xcc2fd84010786 0x23f459780ff004a 0x23fc482890111f6) (w 0x20b440f83751076 0x257200ac4490dfa 0x4a012c94b00f6 0xe04009403384fa)) (q (w 0x15e1bf8012806b 0x4a026c04d0025 0x51c00940cf8292 0x36e0a2801281af) (w 0x4a06ec3490025 0x50400940df868a 0x3b609e801281cf 0x4a077c34d0025))) (q (q (w 0xd3c00940f186a2 0x3d61c3801281e7 0x4a07bc3530025 0x1f400940f98696) (w 0x3ee111801280fb 0x4a07ec2870025 0xe1400940ff8686 0x4161c180128207)) (q (w 0x4a085c3470025 0x2a84009411394da 0x2860508012822b 0x4a08ecd8f0025) (w 0x3c8400941239c0a 0x21e04380128253 0x4a095cf710025 0x3d9400941319eee)))) (q (q (q (w 0x4d60b880128267 0x4a09cc7a50025 0x1dac009413b8ffa 0x5060c38012827b) (w 0x4a0a1c17f0025 0x2d40094145978e 0x2e605c8012816b 0x4a0a3cf1f0025)) (q (w 0x34c00940ab8156 0x41e083801281a7 0x4a0a4c1830025 0x8ec009414b94d6) (w 0x55e11c8012829f 0x4a056c0ad0025 0x6c400941599476 0x5764be801282b7))) (q (q (w 0x4a01dc03b0025 0x244084415f95b6 0x4e4f580128123 0x254c466802d1221) (w 0x1340378106805b 0x84170404d82b2 0x10044c7806705d6 0x3cc07081db06aa)) (q (w 0x24ec4b381650112 0x56403c815d01ae 0x4400780150ae6 0x5607d820f1246) (w 0x1e400280fb015d 0x1be06082e080cf 0x49406e810b1366 0x1e40f7805300ce))))) (q (q (q (q (w 0x24a440480248113 0x19c06d88c5005a 0x248c1ba886b0112 0x5448e800f041e) (w 0x3da00ac0010192 0x15cc0ae800901ae 0x22c12b402d811e 0x7bc057812500cf)) (q (w 0x247403c8003000a 0x400a802d001e 0x79406940158192 0x11c00a402d862a) (w 0x10406940158002 0x56042801480f3 0x5bc210850500c5 0x2472031c0fb005e))) (q (q (w 0x2262b98927013e 0x2ba045c001008e 0x3ec0318421010e 0x2ac127406382de) (w 0x2ec023802900c6 0x1ecc0118f0e80c7 0x8e05780fd016a 0x11c05d805301f6)) (q (w 0x4344a1408780c6 0x93c06a826902ca 0x18c043892701ee 0x2ec02386b70f6a) (w 0x400a808b001e 0x5640f78044802b 0x36c1808125188e 0x35c35584930022)))) (q (q (q (w 0x47200ac001002a 0x2dc0484063959a 0x22e32e81a4810f 0x254c0b685cd010d) (w 0x20437e882d129a 0x12a043c6ab0926 0xc02540ab8ae6 0x24c48e80ab023a)) (q (w 0x40078001002a 0x12e04480008007 0x1f7408b84b510cd 0x164c05b87510e86) (w 0x242420288b10102 0x1aac24989211236 0x27c00583751016 0x22607680088017))) (q (q (w 0x249c05981a70015 0xc0008011002a 0xf1c389400b8096 0x2dc04080910106) (w 0x5947c2890d010a 0x2c49c892b1276 0x1aac37e8493105a 0x3c00a80030096)) (q (w 0xe00080470002 0x2e029803b02b1 0x560ec81030261 0x10142e681370121) (w 0x3ec026403b8102 0x13602c82528097 0x246781810f00a9 0x23fa04fc0ff0235))))))) (q (q (q (q (q (q (w 0x1ec4974095812a 0x137203dc92d126e 0x3a6c3d940ab80ee 0x1ec49840b39522) (w 0x3bc555803680f7 0x1442dc809a806f 0x1e0ca802b000e 0x65404c8043003d)) (q (w 0x10e06d812e8057 0x7640f28e0705c1 0x3bc07a80351dfe 0x38bc5d84099805e) (w 0x76402a80bf0246 0x2e140248eff029a 0x13a024c49500a2 0x1246b780cb038e))) (q (q (w 0x91404c803d0fc2 0x49c0ae813b01de 0x3c04981471bd2 0xc088801100d6) (w 0x2b4201ec02f0002 0x5140a1815d0126 0xbc000811102be 0x18c049800e805f)) (q (w 0xbc01e80010192 0x4840cf82e0805f 0x56c0f2802d0042 0x44001813d0196) (w 0x23c0ae813906aa 0x86000800f0ae6 0x15b408c84bf0145 0x14cc1f68054807b)))) (q (q (q (w 0x5441e08cf100ba 0x34417084bf0496 0x57407b81591436 0xad408a8003011e) (w 0x12600085730272 0x12407582df00c1 0x50400080031492 0x286c6208011007a)) (q (w 0x56437d87590006 0x15cc047815d01ee 0xbc0108001001e 0x65475780bc8043) (w 0x400181550042 0xf607a81388043 0xb8c0a48d9d0039 0x44c0f2800902ba))) (q (q (w 0x20fc175826503b2 0x15c0828121131e 0x3c2b9801106aa 0xbc01e81391246) (w 0x5a200ec0010ae6 0x3ac17082eb131e 0x25c03b818f0322 0x15cc00880fb01fe)) (q (w 0xf61aa86fb0eb2 0xf407b8fcb02b9 0x6401a81d903ca 0x4e4010802f0e36) (w 0x25a01ec0010ae6 0x3dc107807b0156 0xf4462811302ba 0x3c010802f0ae6))))) (q (q (q (q (w 0x4023801d0002 0xf61688040803b 0x7402f80070179 0xbc00880030042) (w 0x12fc44c40078002 0x5608c8035002a 0x56400a81eb0d19 0x4e40ae80f71436)) (q (w 0x12540008573011e 0x377c34740158006 0x125405280010ae6 0x4a407b401d8006) (w 0x1c00a801c8043 0x37dc28e4007805e 0xeec07f80730096 0x137c39c873301c6))) (q (q (w 0x3c0c04884510842 0x175400080030ada 0x225a00ac0fb00ea 0xfc3d8889f01b2) (w 0x1474048401d8202 0x15240a9403f965a 0x7401f83bb00d2 0xb840f281d90532)) (q (w 0xbac0fe825b04ca 0xaf4001898f107e 0x14c1ba886b1246 0x56425f80b502ba) (w 0xd5409080fb00ea 0x5400080110272 0x4ba00ec5d50096 0xc00e8195029e)))) (q (q (q (w 0xbc00380010022 0x140578134803b 0x407d8015003a 0x1601780070baa) (w 0x3f4063804d015d 0x1c002814301ee 0x1f2002c001005e 0x18200ec033013e)) (q (w 0x263c17582e101d6 0x84a01fc6fb0eb2 0x25401f81570186 0x79405686fd105a) (w 0x4ac009835503b2 0x44001801d01e6 0xbc00380010baa 0x4e029820f000a))) (q (q (w 0x74426e80830e9d 0x7640658299118a 0x20fc0f281fd04b6 0x248c040803f131e) (w 0x25437d875900a6 0x22c37e882d0022 0x2141aa820f00f6 0xfa00ec5d5015a)) (q (w 0x2c40ac808503de 0x2540798355003a 0x4410786fd105a 0x762ea8001015a) (w 0x10603f84790071 0x12617480eb00d9 0x1c00280130039 0x390c447401d805e)))))) (q (q (q (q (q (w 0x10400e812902ba 0x3ec00980ad0116 0x1c2ea820f00a6 0x140008923005e) (w 0x93c0f7815c8027 0x2424020888f0296 0x1c002801301ee 0x160008923005e)) (q (w 0x214490803b123d 0x1d643f6882d00f6 0x22c37d86fd0172 0x3c18581a905ca) (w 0x2c0ec81290162 0x1bb4017820f00a6 0x932005c001005a 0x31c0578059007a))) (q (q (w 0x3dc07e81290032 0x4e0a1802d0dda 0x39200ec0190041 0x1241758e53056e) (w 0xd5435586ed131e 0x1e2010c14301f2 0x2140108f9f0dda 0x7437e882d00ca)) (q (w 0xb400581430026 0x1c0008011000a 0x79401f4005805e 0x4ac07981d906aa) (w 0x1a1c04e400b80a6 0x5c2bd820d0e6e 0xb741a088990e8e 0x3fc094815d05aa)))) (q (q (q (w 0x5404a800b0066 0x44015817d0052 0x1400786fd105a 0xbc00380010006) (w 0x2e07d8053041e 0x14c0008023001d 0x7943d9401381f6 0xc4490401580a6)) (q (w 0xe4237868d0c92 0x4c05980771212 0x3c10780530016 0xbc0038001000a) (w 0x743cc80f0800f 0x1401780070fc2 0x1600080470002 0x2a428e8ab91bed))) (q (q (w 0x19c41dd83bf00e2 0x406b8f1d02b2 0x42c06e8053005e 0x1ba003c003000a) (w 0x56406280970496 0x14c01780010ae6 0x1408580dd01f6 0x30dc484400b800e)) (q (w 0x283c294852107b6 0x4e37d88030a92 0x25444a284f50f85 0x1924338803100e2) (w 0x63c0068720802f 0x214006c6fb0eb2 0x246c00b87390026 0x248c10781250016))))) (q (q (q (q (w 0x14c0178e230d7a 0x1c00180050216 0x112003c001001e 0x35c0ac81ef0086) (w 0x1409280110006 0x2e00086fb0eb2 0x63a009c02512a1 0x1dc04680ed0332)) (q (w 0x442b9809702b2 0x14092802f0002 0xdc409f401781f6 0x3f740ac401d918a) (w 0x1dc043801d01da 0x22c042818f001a 0x1ec0098017012a 0x1bf43ac882d0016))) (q (q (w 0x83c09280110df6 0xbc0008923000a 0x5dc004400b800e 0x1c0058ab9026a) (w 0x3ec01785d50002 0x1cac0664007800a 0xd0405f82bb0dbe 0x7bc16c81d902b2)) (q (w 0x63c03b825503ca 0x4940be86fb0eb2 0xac08580dd00a6 0x1c014800f0022) (w 0x2e00080050006 0x440158125014d 0xc0058015000a 0xe000802f000e)))) (q (q (q (w 0x46a003c0050266 0xb82005c03301be 0x7941298e070326 0x2c077803503b2) (w 0xc00286fb0eb2 0x2e0008019005e 0x2147d989b30141 0x175400c800b004e)) (q (w 0xbc0008005024a 0x1d6407482528017 0xc00281250df6 0x16c04480bc801f) (w 0x40028573001e 0x3914096801e8027 0x15c08281d90012 0x654000801102c6))) (q (q (w 0x3bc00280e701da 0x194007819b118a 0xc00880070026 0x437e882d0016) (w 0x16c0ae4007805e 0x400380050ae6 0x3e0f780668013 0x242404381a11241)) (q (w 0x33c07388c51236 0x494006800f02ba 0x1c00480050006 0x214000802f0016) (w 0x1f408f8036800f 0x400580071572 0x1e001802f0baa 0x64077803503b1)))))))) (q (w 0x3bc3f087988013 0xc00387e10012 0x311a003c001005e 0x4001800701fa) (w 0x6c0008047000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h43 h55 h59 h61 h64 h79 h88 h95 h97 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3970 u43 43) u79 79) u107 107)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u87 := (R (R (R Z4023 u23 23) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3735,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z998 82),Z1852,Z2655⟩,⟨⟨(R u15 Z315 15),Z3885,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1265,Z2029,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z565,Z4075,Z565,Z565⟩,Z1412,Z2242,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u15 Z725 15),Z1533,Z2370,Z3467⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3792,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,(R Z1901 u97 97),(R Z2695 u114 114)⟩,⟨⟨Z388,Z3918,Z388,Z388⟩,(R u18 Z1302 18),Z2054,Z2940⟩,⟨⟨Z616,(R (R Z4119 u43 43) u107 107),Z616,Z616⟩,Z1438,Z2276,Z3196⟩,⟨(R u15 Z783 15),Z1552,(R u127 Z2422 127),Z3559⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1109 82),(R u98 Z1944 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z440 65),Z3946,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1344,Z2100,Z2971⟩,⟨⟨Z652,Z4139,Z652,Z652⟩,(R (R Z1473 u31 31) u61 61),(R Z2325 u125 125),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z821,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2482 u128 128),Z3601⟩⟩,⟨⟨⟨Z244,Z3861,Z244,Z244⟩,Z1200,Z1999,Z2787⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,(R Z1388 u95 95),(R u98 Z2148 98),(R Z3013 u114 114)⟩,⟨Z702,Z1507,Z2345,Z3380⟩,⟨(R (R Z938 u17 17) u23 23),(R u34 Z1802 34),(R (R Z2616 u55 55) u59 59),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3756,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1011 82),Z1868,(R Z2670 u50 50)⟩,⟨⟨(R u87 Z332 87),Z3901,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1274,Z2039,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z597,(R (R Z4103 u43 43) u107 107),Z597,Z597⟩,Z1423,Z2261,Z3101⟩,⟨(R u15 Z737 15),Z1538,Z2377,Z3493⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3803,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1069,(R u34 Z1911 34),Z2700⟩,⟨⟨(R Z402 u88 88),Z3928,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u82 Z1319 82),Z2059,Z2948⟩,⟨⟨(R u15 Z621 15),(R (R Z4123 u43 43) u107 107),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1442,(R Z2300 u61 61),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u15 Z787 15),(R (R Z1629 u31 31) u64 64),(R Z2459 u64 64),Z3574⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3833,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1126 u88 88),Z1958,Z2753⟩,⟨⟨(R u65 Z447 65),Z3952,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2114 u97 97) u107 107),(R Z2989 u50 50)⟩,⟨⟨Z664,Z4155,Z664,Z664⟩,Z1490,Z2329,Z3321⟩,⟨(R Z825 u79 79),(R (R Z1768 u33 33) u43 43),(R Z2487 u128 128),Z3615⟩⟩,⟨⟨⟨Z275,Z3868,Z275,Z275⟩,Z1235,(R Z2008 u119 119),Z2794⟩,⟨⟨(R Z510 u66 66),Z4056,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1393 u95 95),(R u98 Z2157 98),(R u127 Z3045 127)⟩,⟨Z710,Z1512,Z2356,Z3412⟩,⟨(R u87 Z950 87),(R u34 Z1813 34),Z2629,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,Z1880,Z2680⟩,⟨⟨(R u87 Z345 87),Z3908,(R u87 Z345 87),(R u87 Z345 87)⟩,(R Z1283 u81 81),Z2043,Z2912⟩,⟨⟨Z604,Z4109,Z604,Z604⟩,Z1427,Z2267,(R Z3118 u128 128)⟩,⟨(R (R u15 Z749 15) u31 31),Z1542,(R u63 Z2385 63),Z3500⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,(R u18 Z1081 18),(R u34 Z1918 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z406,Z3934,Z406,Z406⟩,(R u82 Z1328 82),Z2063,(R Z2959 u125 125)⟩,⟨⟨(R u15 Z630 15),Z4129,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1446,Z2306,Z3223⟩,⟨Z796,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2465,Z3582⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R u87 Z1178 87) u88 88) u119 119),(R Z1983 u55 55),Z2762⟩,⟨⟨Z455,Z3958,Z455,Z455⟩,Z1369,(R u34 Z2122 34),Z2994⟩,⟨⟨(R Z668 u79 79),Z4160,(R Z668 u79 79),(R Z668 u79 79)⟩,(R (R Z1497 u95 95) u125 125),Z2333,Z3327⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1791,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3619⟩⟩,⟨⟨⟨Z288,Z3876,Z288,Z288⟩,Z1247,Z2013,(R Z2802 u114 114)⟩,⟨⟨(R u15 Z518 15),Z4063,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1399,(R u98 Z2163 98),(R u127 Z3057 127)⟩,⟨Z716,Z1516,Z2361,Z3447⟩,⟨(R u87 Z961 87),(R u98 Z1829 98),(R Z2642 u119 119),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1051 87),Z1893,Z2690⟩,⟨⟨Z379,Z3914,Z379,Z379⟩,Z1288,Z2047,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z612,Z4113,Z612,Z612⟩,Z1432,(R Z2271 u107 107),(R Z3123 u128 128)⟩,⟨(R u15 Z779 15),Z1548,(R u63 (R u15 Z2398 15) 63),Z3524⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3823,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1089 18),(R u98 Z1937 98),Z2733⟩,⟨⟨(R u1 Z423 1),Z3938,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1334 82),(R (R Z2086 u33 33) u43 43),(R Z2963 u125 125)⟩,⟨⟨(R u15 Z634 15),Z4135,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1464,Z2313,(R (R Z3227 u125 125) u128 128)⟩,⟨Z817,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2472,Z3593⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1196,Z1989,(R Z2778 u50 50)⟩,⟨⟨Z486,(R (R Z4039 u43 43) u107 107),Z486,Z486⟩,Z1376,(R u34 Z2132 34),Z3003⟩,⟨⟨Z693,Z4164,Z693,Z693⟩,Z1502,Z2341,Z3337⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1798 u97 97) u107 107),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3635⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3881,(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1259 u17 17),Z2021,Z2872⟩,⟨⟨Z541,Z4069,Z541,Z541⟩,Z1404,Z2236,Z3085⟩,⟨Z720,Z1528,Z2365,Z3462⟩,⟨Z970,(R u98 Z1839 98),Z2647,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z999 82),Z1854,Z2656⟩,⟨⟨(R u15 Z318 15),Z3886,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1267,Z2030,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z575,Z4076,Z575,Z575⟩,Z1413,Z2243,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u15 Z728 15),Z1534,Z2371,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z1063 87),(R Z1903 u97 97),(R Z2696 u114 114)⟩,⟨⟨Z392,Z3923,Z392,Z392⟩,(R u18 Z1303 18),Z2055,Z2941⟩,⟨⟨Z617,(R (R Z4120 u43 43) u107 107),Z617,Z617⟩,Z1439,Z2277,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u15 Z784 15),Z1606,(R (R Z2430 u79 79) u107 107),Z3560⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3830,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),(R u98 Z1948 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z441 65),Z3949,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1349,Z2109,Z2972⟩,⟨⟨Z653,Z4140,Z653,Z653⟩,Z1478,(R Z2326 u125 125),Z3317⟩,⟨Z822,Z1746,(R Z2484 u128 128),Z3602⟩⟩,⟨⟨⟨Z249,Z3862,Z249,Z249⟩,Z1201,Z2002,Z2788⟩,⟨⟨Z498,Z4053,Z498,Z498⟩,(R Z1389 u95 95),(R u98 Z2151 98),(R Z3015 u114 114)⟩,⟨Z703,Z1508,Z2348,Z3384⟩,⟨(R (R Z940 u17 17) u23 23),(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3651⟩⟩⟩,⟨⟨⟨⟨Z88,Z3758,Z88,Z88⟩,(R u82 Z1012 82),Z1872,(R Z2673 u50 50)⟩,⟨⟨Z333,Z3903,Z333,Z333⟩,Z1277,Z2040,(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z598,Z4104,Z598,Z598⟩,Z1424,Z2262,Z3111⟩,⟨(R (R u15 Z745 15) u31 31),Z1539,Z2380,Z3495⟩⟩,⟨⟨⟨Z172,Z3805,Z172,Z172⟩,(R Z1074 u81 81),(R u34 Z1912 34),Z2706⟩,⟨⟨(R Z403 u88 88),(R (R Z3929 u43 43) u107 107),(R Z403 u88 88),(R Z403 u88 88)⟩,(R u82 Z1322 82),Z2060,Z2952⟩,⟨⟨(R u15 Z622 15),Z4124,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1443,(R Z2302 u61 61),Z3220⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),(R Z2460 u64 64),Z3575⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3835,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z1167 87),Z1965,Z2755⟩,⟨⟨(R u65 Z449 65),Z3955,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2116 u97 97) u107 107),(R Z2990 u50 50)⟩,⟨⟨(R Z665 u79 79),Z4156,(R Z665 u79 79),(R Z665 u79 79)⟩,(R Z1494 u95 95),Z2330,Z3323⟩,⟨(R Z827 u79 79),(R (R Z1770 u33 33) u43 43),Z2488,Z3616⟩⟩,⟨⟨⟨Z276,Z3873,Z276,Z276⟩,Z1236,(R Z2009 u119 119),Z2795⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,Z1394,(R u98 Z2158 98),(R u127 Z3049 127)⟩,⟨Z711,Z1513,Z2357,Z3422⟩,⟨Z951,(R u98 Z1826 98),Z2630,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1043,Z1881,Z2681⟩,⟨⟨(R Z348 u79 79),Z3909,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1285 u81 81),Z2044,Z2921⟩,⟨⟨Z606,Z4110,Z606,Z606⟩,Z1428,Z2268,(R Z3119 u128 128)⟩,⟨(R (R u15 Z750 15) u31 31),Z1545,(R u63 Z2390 63),Z3505⟩⟩,⟨⟨⟨Z185,Z3813,Z185,Z185⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u1 Z408 1),Z3935,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1329 82),Z2064,(R Z2960 u125 125)⟩,⟨⟨(R u15 Z631 15),Z4130,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1447,Z2307,(R (R Z3224 u125 125) u128 128)⟩,⟨Z814,(R (R Z1655 u95 95) u128 128),Z2466,Z3587⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3847,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R Z1984 u55 55),Z2767⟩,⟨⟨Z460,Z3959,Z460,Z460⟩,Z1370,(R u34 Z2125 34),Z2995⟩,⟨⟨(R Z670 u79 79),Z4161,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1499 u95 95) u125 125),Z2335,Z3328⟩,⟨(R u82 Z906 82),(R (R Z1794 u97 97) u107 107),Z2525,Z3620⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3878,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,Z2016,(R Z2804 u114 114)⟩,⟨⟨(R u15 Z524 15),Z4064,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1400,Z2166,(R u127 Z3062 127)⟩,⟨Z717,Z1521,Z2362,Z3452⟩,⟨(R u87 Z962 87),(R u98 Z1836 98),(R Z2643 u119 119),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3784,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1052 87),Z1894,Z2691⟩,⟨⟨Z380,Z3915,Z380,Z380⟩,(R u18 Z1290 18),Z2051,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z613,(R (R Z4114 u43 43) u107 107),Z613,Z613⟩,Z1433,(R Z2272 u107 107),Z3177⟩,⟨(R u15 Z780 15),Z1549,(R u63 (R u15 Z2402 15) 63),Z3525⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3826,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),(R u98 Z1938 98),Z2736⟩,⟨⟨(R u1 Z426 1),Z3939,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1337,(R (R Z2088 u33 33) u43 43),(R Z2964 u125 125)⟩,⟨⟨Z643,Z4136,Z643,Z643⟩,(R (R Z1469 u31 31) u61 61),Z2315,(R Z3229 u128 128)⟩,⟨Z818,(R u98 Z1735 98),Z2474,Z3594⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3858,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1197,Z1991,Z2781⟩,⟨⟨Z488,Z4040,Z488,Z488⟩,Z1381,(R u34 Z2134 34),Z3004⟩,⟨⟨Z694,Z4165,Z694,Z694⟩,Z1503,Z2342,Z3339⟩,⟨Z917,Z1799,Z2594,Z3639⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3882,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1260 u17 17),Z2025,Z2875⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,Z1406,Z2239,Z3087⟩,⟨Z721,Z1529,Z2367,Z3463⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),Z2652,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),Z1866,Z2664⟩,⟨⟨(R Z323 u23 23),Z3895,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1268,Z2031,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z591,Z4077,Z591,Z591⟩,Z1418,(R Z2245 u43 43),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u15 Z729 15),Z1535,Z2374,Z3489⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,(R u87 Z1064 87),(R u34 Z1906 34),(R Z2697 u114 114)⟩,⟨⟨(R Z400 u88 88),Z3924,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u18 Z1306 18),Z2056,Z2942⟩,⟨⟨Z618,(R (R Z4121 u43 43) u107 107),Z618,Z618⟩,Z1440,(R Z2297 u61 61),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u15 Z785 15),Z1617,Z2435,Z3561⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R u98 Z1949 98),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z443 65),(R (R Z3950 u43 43) u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1355,(R (R Z2111 u97 97) u107 107),Z2977⟩,⟨⟨Z654,Z4153,Z654,Z654⟩,Z1479,(R Z2327 u125 125),Z3318⟩,⟨Z823,Z1752,(R Z2485 u128 128),Z3613⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,Z1202,(R Z2005 u119 119),Z2789⟩,⟨⟨(R Z506 u66 66),(R (R Z4054 u43 43) u107 107),(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1390 u95 95),(R u98 Z2152 98),(R Z3016 u114 114)⟩,⟨Z704,Z1509,Z2349,Z3392⟩,⟨(R u87 Z948 87),(R u34 Z1811 34),Z2624,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1021 u88 88),(R Z1874 u33 33),Z2678⟩,⟨⟨(R u87 Z336 87),Z3906,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1280,Z2041,(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨Z600,Z4105,Z600,Z600⟩,Z1425,Z2265,Z3112⟩,⟨(R (R u15 Z747 15) u31 31),Z1540,Z2381,Z3496⟩⟩,⟨⟨⟨Z175,Z3806,Z175,Z175⟩,Z1076,(R u34 Z1916 34),Z2707⟩,⟨⟨(R Z404 u88 88),Z3930,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u82 Z1323 82),Z2061,Z2953⟩,⟨⟨Z625,Z4127,Z625,Z625⟩,Z1444,Z2303,Z3221⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),Z2462,Z3578⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3837,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z1979 u55 55),Z2756⟩,⟨⟨(R u65 Z450 65),Z3956,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),Z2117,(R Z2991 u50 50)⟩,⟨⟨(R Z666 u79 79),Z4157,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R Z1495 u95 95) u125 125),Z2331,Z3324⟩,⟨(R u18 Z890 18),Z1778,Z2499,Z3617⟩⟩,⟨⟨⟨Z281,Z3874,Z281,Z281⟩,Z1239,(R Z2010 u119 119),Z2799⟩,⟨⟨(R u15 Z513 15),Z4060,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1395,(R u98 Z2160 98),(R u127 Z3051 127)⟩,⟨Z713,Z1514,Z2358,Z3434⟩,⟨Z952,(R u98 Z1827 98),Z2640,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1044 u17 17) u23 23),Z1886,Z2682⟩,⟨⟨Z353,Z3912,Z353,Z353⟩,(R Z1286 u81 81),Z2045,Z2922⟩,⟨⟨Z608,Z4111,Z608,Z608⟩,Z1429,Z2269,(R Z3120 u128 128)⟩,⟨Z777,Z1546,(R u63 (R u15 Z2392 15) 63),Z3517⟩⟩,⟨⟨⟨Z187,Z3816,Z187,Z187⟩,(R u18 Z1087 18),(R u98 Z1932 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u1 Z420 1),Z3936,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1331 82),Z2070,(R Z2961 u125 125)⟩,⟨⟨(R u15 Z632 15),Z4131,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1452,Z2309,(R (R Z3225 u125 125) u128 128)⟩,⟨Z815,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2468,Z3589⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3848,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z1985,Z2768⟩,⟨⟨Z472,Z3960,Z472,Z472⟩,Z1371,(R u34 Z2128 34),Z2997⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,Z1500,Z2337,Z3333⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3632⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3879,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1251,Z2019,(R Z2805 u114 114)⟩,⟨⟨(R u15 Z529 15),Z4067,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1401,Z2223,(R Z3068 u107 107)⟩,⟨Z718,Z1525,Z2363,Z3456⟩,⟨Z963,(R u98 Z1837 98),(R Z2645 u119 119),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3787,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u87 Z1053 87),Z1898,Z2692⟩,⟨⟨Z383,Z3916,Z383,Z383⟩,(R u18 Z1293 18),Z2052,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z614,(R (R Z4115 u43 43) u107 107),Z614,Z614⟩,Z1436,(R Z2273 u107 107),Z3194⟩,⟨(R u15 Z781 15),Z1550,(R u127 Z2411 127),Z3547⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3827,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z2745⟩,⟨⟨(R u65 Z434 65),Z3944,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2096,Z2965⟩,⟨⟨Z650,Z4137,Z650,Z650⟩,(R (R Z1470 u31 31) u61 61),Z2320,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z819,(R u98 Z1736 98),Z2476,Z3595⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3859,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1198,Z1993,Z2782⟩,⟨⟨Z491,Z4046,Z491,Z491⟩,Z1382,(R u34 Z2137 34),Z3007⟩,⟨⟨Z695,Z4167,Z695,Z695⟩,Z1504,Z2343,Z3341⟩,⟨Z926,(R u34 Z1800 34),Z2598,Z3641⟩⟩,⟨⟨⟨Z307,Z3883,Z307,Z307⟩,Z1262,Z2027,Z2878⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4073,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1407,Z2240,Z3091⟩,⟨Z722,Z1530,Z2368,Z3464⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),Z2653,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3745,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1010 82),Z1867,Z2665⟩,⟨⟨(R u87 Z329 87),Z3896,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1273,Z2034,Z2897⟩,⟨⟨Z594,Z4078,Z594,Z594⟩,Z1421,(R Z2247 u43 43),(R Z3097 u64 64)⟩,⟨(R u15 Z731 15),Z1536,Z2375,Z3491⟩⟩,⟨⟨⟨Z158,Z3801,Z158,Z158⟩,(R u87 Z1065 87),(R u34 Z1910 34),(R Z2699 u114 114)⟩,⟨⟨Z401,Z3925,Z401,Z401⟩,(R u82 Z1316 82),Z2057,Z2947⟩,⟨⟨(R u15 Z620 15),(R (R Z4122 u43 43) u107 107),(R u15 Z620 15),(R u15 Z620 15)⟩,Z1441,(R Z2299 u61 61),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u15 Z786 15),(R (R Z1628 u31 31) u64 64),(R Z2458 u64 64),Z3572⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3832,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R u98 Z1950 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z446 65),Z3951,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1362 u31 31),(R (R Z2112 u97 97) u107 107),Z2978⟩,⟨⟨Z663,Z4154,Z663,Z663⟩,Z1481,(R Z2328 u125 125),Z3319⟩,⟨(R Z824 u79 79),Z1765,(R Z2486 u128 128),Z3614⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3866,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1205 u23 23),(R Z2007 u119 119),Z2793⟩,⟨⟨(R Z509 u66 66),Z4055,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1392 u95 95),(R u98 Z2154 98),(R Z3017 u114 114)⟩,⟨Z706,Z1510,Z2354,Z3395⟩,⟨(R u87 Z949 87),(R u34 Z1812 34),Z2628,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R Z1877 u33 33),Z2679⟩,⟨⟨(R u87 Z342 87),(R (R Z3907 u43 43) u107 107),(R u87 Z342 87),(R u87 Z342 87)⟩,(R Z1282 u81 81),Z2042,(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨Z603,Z4108,Z603,Z603⟩,Z1426,Z2266,Z3113⟩,⟨(R (R u15 Z748 15) u31 31),Z1541,Z2382,Z3498⟩⟩,⟨⟨⟨Z176,Z3809,Z176,Z176⟩,(R u18 Z1077 18),(R u34 Z1917 34),Z2719⟩,⟨⟨(R Z405 u88 88),Z3931,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u82 Z1325 82),Z2062,Z2958⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,Z1445,Z2304,Z3222⟩,⟨Z793,Z1644,Z2463,Z3579⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3841,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R Z1982 u55 55),Z2761⟩,⟨⟨(R u65 Z452 65),Z3957,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),(R u34 Z2119 34),Z2992⟩,⟨⟨(R Z667 u79 79),Z4158,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R Z1496 u95 95) u125 125),Z2332,Z3325⟩,⟨(R u18 Z894 18),Z1779,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3618⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,Z1242,Z2011,(R Z2800 u114 114)⟩,⟨⟨(R u15 Z517 15),Z4061,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1397,(R u98 Z2161 98),(R u127 Z3055 127)⟩,⟨Z715,Z1515,Z2359,Z3445⟩,⟨(R u87 Z960 87),(R u98 Z1828 98),(R Z2641 u119 119),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1046 u17 17) u23 23),Z1892,Z2683⟩,⟨⟨Z375,Z3913,Z375,Z375⟩,(R Z1287 u81 81),Z2046,Z2932⟩,⟨⟨Z611,Z4112,Z611,Z611⟩,Z1430,(R Z2270 u107 107),(R Z3122 u128 128)⟩,⟨(R u15 Z778 15),Z1547,(R u63 Z2396 63),Z3521⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3817,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1088 18),(R u98 Z1936 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u1 Z421 1),Z3937,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),Z2083,Z2962⟩,⟨⟨(R u15 Z633 15),Z4132,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1453,Z2311,(R (R Z3226 u125 125) u128 128)⟩,⟨Z816,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2470,Z3591⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3849,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z1988,(R Z2776 u50 50)⟩,⟨⟨(R Z484 u2 2),Z4035,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1375,(R u34 Z2131 34),Z2998⟩,⟨⟨Z679,Z4163,Z679,Z679⟩,Z1501,Z2339,Z3335⟩,⟨(R u82 Z910 82),(R (R Z1796 u97 97) u107 107),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3633⟩⟩,⟨⟨⟨Z300,Z3880,Z300,Z300⟩,(R Z1256 u17 17),Z2020,Z2859⟩,⟨⟨(R Z536 u43 43),(R (R Z4068 u43 43) u107 107),(R Z536 u43 43),(R Z536 u43 43)⟩,Z1402,Z2235,Z3071⟩,⟨Z719,Z1527,Z2364,Z3460⟩,⟨(R Z967 u81 81),(R u98 Z1838 98),(R Z2646 u119 119),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3789,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1057,(R Z1900 u97 97),Z2693⟩,⟨⟨Z386,Z3917,Z386,Z386⟩,(R u18 Z1299 18),Z2053,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z615,(R (R Z4118 u43 43) u107 107),Z615,Z615⟩,Z1437,(R Z2274 u107 107),Z3195⟩,⟨(R u15 Z782 15),Z1551,(R u127 Z2416 127),Z3553⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1108 82),(R u98 Z1943 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z437 65),Z3945,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1343,Z2097,Z2966⟩,⟨⟨Z651,Z4138,Z651,Z651⟩,(R (R Z1471 u31 31) u61 61),(R Z2323 u125 125),(R u127 Z3258 127)⟩,⟨Z820,(R u98 Z1739 98),Z2479,Z3596⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1199,Z1995,Z2783⟩,⟨⟨Z495,Z4048,Z495,Z495⟩,Z1387,(R u98 Z2145 98),Z3010⟩,⟨Z700,Z1506,Z2344,Z3357⟩,⟨Z937,(R u34 Z1801 34),(R (R Z2615 u55 55) u59 59),Z3642⟩⟩,⟨⟨⟨(R u15 Z309 15),Z3884,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1264,Z2028,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4074,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1410,Z2241,(R (R Z3092 u59 59) u64 64)⟩,⟨Z723,Z1532,Z2369,Z3465⟩,⟨(R u18 Z983 18),Z1850,Z2654,Z3733⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
