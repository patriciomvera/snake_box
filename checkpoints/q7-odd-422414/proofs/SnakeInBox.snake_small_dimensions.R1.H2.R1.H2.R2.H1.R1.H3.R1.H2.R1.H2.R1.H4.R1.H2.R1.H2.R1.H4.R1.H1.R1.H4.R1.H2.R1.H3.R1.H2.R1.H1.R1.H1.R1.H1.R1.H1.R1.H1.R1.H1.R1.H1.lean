import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2047224 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136354877866086) (lf 141838208024582) (lf 141838208024582)) (lf 96768768655502) (lf 5436465169) (lf 13872528070710125068344)) (node (lf 113811198697611) (lf 16443154611) (lf 8120901719) (lf 3244331)) (node (lf 120409073868947) (lf 68723839311901) (lf 16242262243) (lf 3309929)) (node (lf 3825606697) (lf 7047159881) (lf 139104396091597) (lf 1425454))) (node (node (lf 13355901063) (lf 106114751783085) (lf 63228026200147) (lf 14020102025498287898684)) (node (lf 6493974569610265067656) (lf 101167352037526) (lf 1794139) (lf 3522871)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 127008761233574) (lf 3424627)) (node (lf 58827831894059) (lf 12175328513094859710474) (lf 132507057856721) (lf 126455514972206))) (node (node (lf 9597722763) (lf 7084346957107568115856) (lf 1744981) (lf 1056889)) (node (lf 12013756563) (lf 136901614297257) (lf 8389369947) (lf 3342661)) (node (lf 105563922071696) (lf 106115288670369) (lf 132506789159081) (lf 3359103)) (node (lf 1053937981860438154) (lf 5436448781) (lf 134706483716307) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 133602810945683) (lf 1761367) (lf 3293453)) (node (lf 100065692762246) (lf 102816351084699) (lf 1794255) (lf 3359067)) (node (lf 127005338443943) (lf 12027736546106405347334) (lf 129758144512170) (lf 126453501706256)) (node (lf 15906349229) (lf 1504246261309030414) (lf 136905641320661) (lf 131955220676686)))) (node (node (node (node (lf 9799024774) (lf 138554169589866) (lf 9799024774) (lf 9799024774)) (lf 62125695688749) (lf 7583965201) (lf 136905641107641)) (node (lf 927837190414786698) (lf 16443154581) (lf 8120901717) (lf 3440943)) (node (lf 981886983818403978) (lf 139101174472891) (lf 1612345848116297766) (lf 3457387)) (node (lf 11342766217) (lf 13490512009) (lf 1135039063399416012) (lf 1687630))) (node (node (lf 110512261111943) (lf 97318524493969) (lf 12470404365078758055954) (lf 139104127525053)) (node (lf 7674638256168252850312) (lf 66524279136309) (lf 1558296054712582170) (lf 3522875)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 66528037642281) (lf 3252619)) (node (lf 10994736881380184383498) (lf 129206509461643) (lf 132506990739664) (lf 102266795671606))) (node (node (lf 10403045515) (lf 8855301943827497287824) (lf 6241820693) (lf 1056833)) (node (lf 1220629) (lf 1116998273120780468) (lf 8389369933) (lf 3359055)) (node (lf 160532187676712) (lf 106115221553312) (lf 1080992019110232232) (lf 3473791)) (node (lf 4094009387) (lf 15906480331) (lf 134156727894226) (lf 113262583201856))) (node (node (lf 918828891648401546) (lf 133603213598867) (lf 14564384979) (lf 3522841)) (node (lf 5973155861) (lf 102816283967642) (lf 1585337443753328720) (lf 3539291)) (node (lf 100617059360903) (lf 118210990497927) (lf 1941613) (lf 136349106503696)) (node (lf 26941189316623) (lf 14027448519) (lf 134706483601589) (lf 128657222615126)))) (node (node (node (node (lf 9597689991) (lf 138555109113976) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 132505178579089) (lf 136904768684216)) (node (lf 44533509398537) (lf 1396146674501828630) (lf 729161) (lf 3211569)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 128108608643239) (lf 3375473)) (node (lf 15637815465) (lf 15638143177) (lf 1135039063399170220) (lf 1917034))) (node (node (lf 109962438246537) (lf 132503030849681) (lf 133605361361107) (lf 139104060407996)) (node (lf 5570453523) (lf 8120639543) (lf 121510733439131) (lf 3440961)) (node (lf 270365) (lf 35738222010417) (lf 136905372803303) (lf 3539321)) (node (lf 102815948431499) (lf 1053962173263995018) (lf 132506722107568) (lf 128655075131446))) (node (node (lf 13624369291) (lf 63225878454323) (lf 14295916693) (lf 3293443)) (node (lf 98966516703378) (lf 1531963) (lf 139103053766813) (lf 3490127)) (node (lf 12081004712) (lf 1745101) (lf 1630362445917470794) (lf 1179664)) (node (lf 11879686315) (lf 15906611405) (lf 133605831098546) (lf 128655746220096))) (node (node (lf 43431850270727) (lf 1482805) (lf 14430134471) (lf 3178789)) (node (lf 50029725442067) (lf 68723839311931) (lf 1585337443484827680) (lf 3440993)) (node (lf 819750800968704134) (lf 127008023044231) (lf 68727060930605) (lf 102265050841116)) (node (lf 1360112928808026126) (lf 13893165199) (lf 1117027414004367540) (lf 126458467762266)))) (node (node (node (lf 10134610055) (lf 62126769446953) (lf 1080978823360118928) (lf 68727329235005)) (node (lf 114909770817679) (lf 101717107957911) (lf 119311374647496) (lf 3359031)) (node (lf 121506840682645) (lf 106115557073053) (lf 127558852821158) (lf 3482023)) (node (lf 8560118009301034123400) (lf 1663051) (lf 13577380161132188991568) (lf 2064508))) (node (node (lf 5033287691) (lf 106114751733905) (lf 133605361344659) (lf 8658067569)) (node (lf 14161191059) (lf 106115288719541) (lf 990912328639266970) (lf 3547567)) (node (lf 270353) (lf 11806492703664571285536) (lf 136904835915945) (lf 3391869)) (node (lf 129205167055019) (lf 6241755211) (lf 1666395641519816786) (lf 105565599039546))) (node (node (lf 86321394720907) (lf 102816619602099) (lf 16443482325) (lf 3482023)) (node (lf 3691175955) (lf 1414163272302936090) (lf 995415378645057692) (lf 3424599)) (node (lf 56628003266567) (lf 56630151028807) (lf 130307900334251) (lf 105562780467216)) (node (lf 12685025453) (lf 1695823) (lf 13724918087124272185396) (lf 117661569302606))) (node (node (lf 96216999387275) (lf 7852236853) (lf 972895731106496662) (lf 3309861)) (node (lf 10404224881745549475850) (lf 35738221977629) (lf 194621209362531) (lf 3539297)) (node (lf 1384489) (lf 1035945575865442438) (lf 132507057873069) (lf 119857237147676)) (node (lf 96218744414351) (lf 62127843434573) (lf 66528306077785) (lf 136354072559706))))) (node (node (node (node (node (lf 1138823) (lf 138553901154406) (lf 1138823) (lf 1138823)) (lf 96218677297294) (lf 62127843434513) (lf 13872528070709319761976)) (node (lf 113811198697607) (lf 12685090997) (lf 729175) (lf 3309867)) (node (lf 120409073868939) (lf 106115557187765) (lf 1892455) (lf 3342697)) (node (lf 7046766601) (lf 14027399367) (lf 139104396091565) (lf 1490998))) (node (node (lf 13356032135) (lf 97318524526737) (lf 63228026216531) (lf 139104664527069)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 51133398278171) (lf 3359035)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 1908841) (lf 3506547)) (node (lf 58827026554891) (lf 12175328519691929477130) (lf 132507057856689) (lf 131953073193006))) (node (node (lf 10403029131) (lf 8855301943827497320616) (lf 5973385299) (lf 8658034753)) (node (lf 14161240211) (lf 136902151184565) (lf 6241869853) (lf 3162439)) (node (lf 10805805200) (lf 106115490054320) (lf 136904835670185) (lf 3383707)) (node (lf 1053944578930204810) (lf 7315628109) (lf 134706483716275) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 102816619585683) (lf 1540279456911474758) (lf 3522833)) (node (lf 117657878806662) (lf 103366643826858) (lf 1761487) (lf 3391835)) (node (lf 100616656707719) (lf 127007486189767) (lf 129758144315562) (lf 128652524994576)) (node (lf 15906218125) (lf 1504245711217672206) (lf 136905641320629) (lf 136353267253326)))) (node (node (node (node (lf 1105927) (lf 133057014022256) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 132505178595533) (lf 136905574121688)) (node (lf 927837190414786694) (lf 9002857885867424759956) (lf 729173) (lf 3457327)) (node (lf 981886983751221386) (lf 103916399665309) (lf 1612345848116068390) (lf 3506539)) (node (lf 15637749927) (lf 14564335817) (lf 1135039063399415980) (lf 1753174))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 12470512451469814947858) (lf 139104597410012)) (node (lf 7674638256168252833928) (lf 4362543159) (lf 1558295504352788506) (lf 3350935)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 13282160193960348811304) (lf 3375481)) (node (lf 102816082665643) (lf 129207314768011) (lf 132506990739632) (lf 105565330604086))) (node (node (lf 11476787339) (lf 8855301943827363070096) (lf 14564368595) (lf 3162371)) (node (lf 1946329107) (lf 1116994424628740264) (lf 8389369885) (lf 3408207)) (node (lf 1417385) (lf 178126521466952) (lf 1117020816129196200) (lf 3506559)) (node (lf 3020251149) (lf 13758980237) (lf 134156727894194) (lf 117660629778496))) (node (node (lf 918828892453707914) (lf 837769598330101906) (lf 119311441748119) (lf 3244315)) (node (lf 10330573028833030750228) (lf 1548349) (lf 1585317652275527712) (lf 3318163)) (node (lf 127005875364007) (lf 127007083520135) (lf 68727060930667) (lf 138548129792016)) (node (lf 1360113478899417126) (lf 14027448463) (lf 139104933028053) (lf 131955757547606)))) (node (node (node (lf 10134560903) (lf 62125695688721) (lf 132505178546321) (lf 2072701)) (node (lf 82209907429036952849072140) (lf 1396146674501730326) (lf 991321) (lf 3277107)) (node (lf 121506840682651) (lf 139100906021021) (lf 128108608413863) (lf 3408241)) (node (lf 12416524425) (lf 14564270217) (lf 1974385) (lf 1966192))) (node (node (lf 1138699) (lf 106114751766673) (lf 133604958691475) (lf 1139544861982818492)) (node (lf 10134659219) (lf 4362543157) (lf 121510733373595) (lf 3473729)) (node (lf 35736342732817) (lf 35738221944865) (lf 132506789404873) (lf 3187075)) (node (lf 129205167038635) (lf 1053962173398212746) (lf 1085497268139327664) (lf 131953610063926))) (node (node (lf 13624500363) (lf 63225878470707) (lf 14832836821) (lf 3326211)) (node (lf 116558702747794) (lf 33539064422427) (lf 139103053717661) (lf 3539279)) (node (lf 1368103) (lf 14228750536) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 12684992683) (lf 14832738445) (lf 2007157) (lf 131954281152576))) (node (node (lf 43433863553039) (lf 7852171315) (lf 14430134423) (lf 3195173)) (node (lf 50031738724379) (lf 68723570860085) (lf 12987084339227268874272) (lf 3473761)) (node (lf 1035927981531660455) (lf 963883583378350214) (lf 13429734148749316948012) (lf 105563585773596)) (node (lf 97318524510375) (lf 936862535504150670) (lf 1135041812513849524) (lf 128657491050586)))) (node (node (node (lf 11208351879) (lf 62125695639569) (lf 1080978823360086160) (lf 14020102025498824900700)) (node (lf 97317584773261) (lf 100617327796375) (lf 136354006221012) (lf 3424567)) (node (lf 121508719763613) (lf 139101174472877) (lf 1044962122311188646) (lf 3506545)) (node (lf 1400875) (lf 58829979639883) (lf 13577380161132188991536) (lf 105564793733166))) (node (node (lf 2885902347) (lf 132504104607913) (lf 981902380739747986) (lf 1056893)) (node (lf 10403111059) (lf 136901614297269) (lf 1810525) (lf 3178821)) (node (lf 532513) (lf 11806492703664302850080) (lf 128108608430249) (lf 3416479)) (node (lf 129204361715851) (lf 5167996941) (lf 1666395641519816754) (lf 113262180548666))) (node (node (lf 95117487743115) (lf 100617462112403) (lf 14832803989) (lf 3514795)) (node (lf 5838921751) (lf 1414162721943142426) (lf 1135028616763703452) (lf 3473751)) (node (lf 10847144907794660253702) (lf 56630687899719) (lf 130307900137643) (lf 113259361976336)) (node (lf 11879686285) (lf 44535523139655) (lf 13724936101522781667380) (lf 119860592590926))) (node (node (lf 113809185431691) (lf 12416622771) (lf 1777753) (lf 3326245)) (node (lf 102814874558611) (lf 68723839311925) (lf 133606435250403) (lf 3342691)) (node (lf 3288670247) (lf 1646665) (lf 139104127639757) (lf 131951865233436)) (node (lf 792729753094504590) (lf 5436465225) (lf 66527500640313) (lf 138553095848026))))) (node (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 7583965261) (lf 136905641238745)) (node (lf 783705509597364358) (lf 16443187381) (lf 66526426882121) (lf 3326251)) (node (lf 981870491076804746) (lf 106115557187757) (lf 57731273482279) (lf 3359083)) (node (lf 11879653543) (lf 14564270279) (lf 132507057627309) (lf 1523770))) (node (node (lf 7305658333200028598407) (lf 132503030849709) (lf 63227757748243) (lf 139104664527037)) (node (lf 7674638247921714299016) (lf 1515577) (lf 1558296054712647754) (lf 3391803)) (node (lf 8117414157133615939732) (lf 9298023808194401697964) (lf 66528037642343) (lf 3309941)) (node (lf 10994520702001000833034) (lf 129206509478091) (lf 132507057660081) (lf 133052584837166))) (node (node (lf 11476770955) (lf 8855234388183685070992) (lf 7852433491) (lf 1056881)) (node (lf 14161436819) (lf 136902151184553) (lf 68725718605853) (lf 3162443)) (node (lf 12886220956) (lf 106115490054304) (lf 1117024664621465800) (lf 3408255)) (node (lf 1417261) (lf 14027432139) (lf 134706483585203) (lf 136351925076026))) (node (node (lf 112711552868493) (lf 133603213631667) (lf 1540279456911474710) (lf 3375385)) (node (lf 3825475607) (lf 103366643826842) (lf 14631485646) (lf 3473755)) (node (lf 127005875314855) (lf 113812943986823) (lf 1062978719843958954) (lf 131951059927056)) (node (lf 8707709976289488486540) (lf 114912858300615) (lf 139104664576213) (lf 138552290541646)))) (node (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 132505178595529) (lf 136905574121656)) (node (lf 927837190347636870) (lf 1499191) (lf 8120901717) (lf 3506479)) (node (lf 1286173) (lf 139100906021045) (lf 1612345298024710182) (lf 3539307)) (node (lf 12416589993) (lf 15638077641) (lf 1080994218401956012) (lf 1785946))) (node (node (lf 92368641532038) (lf 106114751783057) (lf 12470512453668838203410) (lf 139104597409980)) (node (lf 5570224147) (lf 66524816023607) (lf 14832853203) (lf 3375425)) (node (lf 1318945) (lf 9298023808193998979228) (lf 13282196222757367775272) (lf 3424633)) (node (lf 96218878664843) (lf 981897982156300426) (lf 1085497268139327664) (lf 113261912113206))) (node (node (lf 13624270987) (lf 1466419) (lf 14832804051) (lf 3227907)) (node (lf 3557007381) (lf 1116998273120780456) (lf 139103053766869) (lf 3440975)) (node (lf 1482921) (lf 1679561) (lf 1117024664621220008) (lf 3539327)) (node (lf 4094042157) (lf 14832771277) (lf 134156727763122) (lf 119859653066816))) (node (node (lf 1171471) (lf 1089971177462849682) (lf 14564384967) (lf 3391773)) (node (lf 10330573028833030750216) (lf 35738222026805) (lf 1585337443753328672) (lf 3375457)) (node (lf 127005338427527) (lf 127008023109831) (lf 68726792478797) (lf 1277980)) (node (lf 1360113478899417102) (lf 113813078204559) (lf 139104933028021) (lf 136353804124246)))) (node (node (node (lf 11208302727) (lf 62126769446957) (lf 1080978823360118984) (lf 68727329366109)) (node (lf 82209907429036952849072136) (lf 1396146124410372118) (lf 136903762043093) (lf 3309875)) (node (lf 121508719730843) (lf 106115557138589) (lf 127008828350631) (lf 3441009)) (node (lf 15637881001) (lf 15638012041) (lf 62129722695729) (lf 1982578))) (node (node (lf 1812062219) (lf 132504104607917) (lf 133605361377491) (lf 3129472)) (node (lf 10403094675) (lf 4362543145) (lf 14698569931) (lf 3506497)) (node (lf 2214830097) (lf 11806492703664571351088) (lf 132506789404841) (lf 3219847)) (node (lf 129204227498123) (lf 1679437) (lf 1990771) (lf 136351656640566))) (node (node (lf 7453250302387237781643) (lf 11289920813158069854226) (lf 16443449557) (lf 3350935)) (node (lf 116560313360530) (lf 1414163272303001642) (lf 139103053652125) (lf 3162451)) (node (lf 56628003282983) (lf 1630279) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 11611234445) (lf 15906480269) (lf 68727597867123) (lf 136352327729216))) (node (node (lf 43433863536651) (lf 7852204085) (lf 118211661586583) (lf 3227941)) (node (lf 50031738707987) (lf 68723570860077) (lf 1859683) (lf 3490145)) (node (lf 1035923583082487942) (lf 1035941177416278150) (lf 139104396091627) (lf 113260167282716)) (node (lf 97318524510351) (lf 1712209) (lf 1135043461982617780) (lf 131956025983066)))) (node (node (node (lf 13355835527) (lf 62126769446929) (lf 1080978823225868432) (lf 14020102025498824900668)) (node (lf 114910844559501) (lf 101167352135846) (lf 136354006221000) (lf 3473719)) (node (lf 121508719730837) (lf 139101174472861) (lf 1044962122311188646) (lf 3539313)) (node (lf 32438747504683) (lf 50033081278475) (lf 13577380161132188794928) (lf 117659421818926))) (node (node (lf 5033385995) (lf 132503030800529) (lf 1089988771796639890) (lf 8658067521)) (node (lf 12013723795) (lf 106115288719529) (lf 6241869909) (lf 3227973)) (node (lf 4362346513) (lf 106115557171377) (lf 136905372803273) (lf 3473789)) (node (lf 129205167022219) (lf 6241787981) (lf 1666395641519685682) (lf 119859250413626))) (node (node (lf 95118293049483) (lf 133602945179827) (lf 16443416725) (lf 3547567)) (node (lf 118209782145171) (lf 103916399648939) (lf 1135028616763637916) (lf 3490135)) (node (lf 100617059377319) (lf 56630687948871) (lf 129207851638955) (lf 117657408552976)) (node (lf 15906250925) (lf 1504246261309063238) (lf 13724936103172250435636) (lf 126457662455886))) (node (node (lf 96216999387271) (lf 12685058227) (lf 66526426882133) (lf 3162407)) (node (lf 102814874558603) (lf 35738221912093) (lf 15705358563) (lf 3424615)) (node (lf 2751782921) (lf 5436416071) (lf 139104127639725) (lf 136349911810076)) (node (lf 96768768688294) (lf 62127843434569) (lf 13872528070710125199448) (lf 128658296356966))))) (node (node (node (node (node (lf 1204363) (lf 136355146301546) (lf 1204363) (lf 1204363)) (lf 35737416622125) (lf 7583965257) (lf 136905641238713)) (node (lf 927820697673220230) (lf 16443220149) (lf 8120901719) (lf 3359023)) (node (lf 981886983818403986) (lf 106115557187741) (lf 1612345848116297798) (lf 3391851)) (node (lf 12416524455) (lf 15638012103) (lf 139104127393965) (lf 1572928))) (node (node (lf 92918464454791) (lf 106114751783081) (lf 63228026183699) (lf 139104664395965)) (node (lf 7674638256168252850316) (lf 35737953558581) (lf 1558296054712647706) (lf 3506491)) (node (lf 8117414157133615939724) (lf 9298023808194401697948) (lf 62129454243913) (lf 3342709)) (node (lf 10994736874783114616842) (lf 129207314784459) (lf 132506789224625) (lf 136351119769646))) (node (node (lf 13624254603) (lf 8855301943827497320592) (lf 7852466261) (lf 8657969217)) (node (lf 7748434236364146507923) (lf 864792845495992488) (lf 8389369941) (lf 3244363)) (node (lf 12886220944) (lf 106115489988768) (lf 1117024664621465768) (lf 3441023)) (node (lf 3288703019) (lf 14832738507) (lf 133605898215603) (lf 138550948364346))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 1540279456911376406) (lf 3490073)) (node (lf 5973155863) (lf 103366643761306) (lf 5973352481) (lf 3490139)) (node (lf 127004935774343) (lf 127008023060679) (lf 129207784521898) (lf 133050571571216)) (node (lf 1433647) (lf 14027448523) (lf 139104664576181) (lf 119861129461846)))) (node (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 132505178595473) (lf 136905573990584)) (node (lf 44531361898505) (lf 1396146674501828646) (lf 8120901705) (lf 3522863)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 128108608643271) (lf 3309933)) (node (lf 11879653513) (lf 14027399305) (lf 1135037413930401964) (lf 1884262))) (node (node (lf 109962438189190) (lf 132504104607919) (lf 133605092925651) (lf 139104597278908)) (node (lf 5570256915) (lf 66524279136297) (lf 14832853147) (lf 3408193)) (node (lf 4362346525) (lf 1581121) (lf 13282196226605859799080) (lf 3449251)) (node (lf 129204361732267) (lf 1053955576194228362) (lf 132506990543024) (lf 119858981978166))) (node (node (lf 11476885643) (lf 63225610018867) (lf 16443416787) (lf 3285391)) (node (lf 5704491029) (lf 1116998273120764072) (lf 139103053766861) (lf 3457359)) (node (lf 1482925) (lf 1745097) (lf 1925227) (lf 85771570872336)) (node (lf 7315365933) (lf 15906513101) (lf 1099011914909499570) (lf 126456722931776))) (node (node (lf 43431850270731) (lf 1089973376486105234) (lf 14564384919) (lf 3522845)) (node (lf 1269787) (lf 35738222026781) (lf 1585337443753263136) (lf 3408225)) (node (lf 127005875298439) (lf 127007486173319) (lf 68727060930637) (lf 100066027552796)) (node (lf 1360113478899384334) (lf 13893197967) (lf 1135043461982863540) (lf 138552827412566)))) (node (node (node (lf 13355786375) (lf 62125695672337) (lf 941365585509941392) (lf 68727329366077)) (node (lf 88520417992845) (lf 101717107957927) (lf 136903762043081) (lf 3326259)) (node (lf 103914654638229) (lf 139101174472885) (lf 127558852821190) (lf 3457393)) (node (lf 15637749897) (lf 8560262142083443769480) (lf 62129722499121) (lf 2031736))) (node (node (lf 2885804043) (lf 132503030833297) (lf 133605092909203) (lf 8658067577)) (node (lf 12013707411) (lf 8120705081) (lf 14698504347) (lf 3522881)) (node (lf 4362346525) (lf 11806492703664571351072) (lf 136904835915977) (lf 3375485)) (node (lf 102816082649227) (lf 5436448843) (lf 64329148424243) (lf 138550679928886))) (node (node (lf 9887797121271134789642) (lf 11289920815357093109778) (lf 14564368533) (lf 3449251)) (node (lf 1237015) (lf 1414163272303001626) (lf 1135028616763703500) (lf 3359063)) (node (lf 56628540203047) (lf 47834058006599) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 15906218155) (lf 8707854109071898132620) (lf 68727329415221) (lf 138551351017536))) (node (node (lf 43433863536647) (lf 4094074901) (lf 14430036119) (lf 3260709)) (node (lf 50031738707979) (lf 68723570860061) (lf 63229100089443) (lf 3514795)) (node (lf 1035927981128999046) (lf 1035945575462789254) (lf 132507057873101) (lf 117658213859356)) (node (lf 97318524477583) (lf 5436465229) (lf 2039929) (lf 133055537627226)))) (node (node (node (lf 11208417415) (lf 91882494582086001678942224) (lf 1728595) (lf 14020102025498824769596)) (node (lf 114910844690577) (lf 101167352135830) (lf 136354006204616) (lf 3506487)) (node (lf 121508719730829) (lf 139100905971869) (lf 127558852591782) (lf 3391859)) (node (lf 58827831877675) (lf 58829979607051) (lf 13577380161131920359472) (lf 119858445107246))) (node (node (lf 5033517067) (lf 132504104607889) (lf 1089990970819895442) (lf 8658034801)) (node (lf 14161207443) (lf 136902151184567) (lf 6241869901) (lf 3293509)) (node (lf 106113677893777) (lf 106115557105825) (lf 136905372803241) (lf 3539325)) (node (lf 837765199746654346) (lf 7315529805) (lf 1666395090623021106) (lf 126456320278586))) (node (node (lf 112711552835723) (lf 133603213615283) (lf 9003002018649834406036) (lf 3383707)) (node (lf 118209782145159) (lf 103916399648923) (lf 1794263) (lf 3539287)) (node (lf 96218610196615) (lf 56630151012359) (lf 129758144512202) (lf 119856431841296)) (node (lf 12684992653) (lf 1504246261309063182) (lf 139104933028083) (lf 128656685744206))) (node (node (lf 113811198713999) (lf 12148170901) (lf 5973401673) (lf 3162411)) (node (lf 120409073885339) (lf 68723839311917) (lf 16242229475) (lf 3457383)) (node (lf 7046766631) (lf 5973352521) (lf 130307900154029) (lf 138548935098396)) (node (lf 96768768688270) (lf 7583965263) (lf 13872528070710125199416) (lf 131956831289446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6e109821d0f35 0x1e6c3a982110eb1 0x1e6e1ff83dc8ea7 0x1ab2409c38b06a5) (w 0x124c40648158e86 0x20660258084902f 0xcec35bc65d0d6d 0x200624988009037)) (q (w 0x1ac440ec72f0e59 0x1cb43978714903f 0x208627d85168e2b 0x1bc2411c7430d0d) (w 0x1cb639688258e5e 0x20a6300882789e2 0x18d2415c5250bf9 0x1caa32fc65f0e82))) (q (q (w 0x1d0c3a0482d8e86 0x20c631a86ed105f 0x1d0c351483389e2 0x1d8241ac6ed0d47) (w 0x1d4241bc7ff0812 0x20ee3c988398812 0xa7a37fc6590dfd 0x99c004483d830e)) (q (w 0x20be417872a907f 0x1a1a420c82b0c6a 0x20b434c4687902a 0x210e0c5854c905b) (w 0x1c42422c3c51025 0x167c3a088478e86 0xf5c1a948498c6a 0x21360dc82029097)))) (q (q (q (w 0x3bc427c19b05cd 0x17042af485183da 0x2156411871090a7 0xcea42bc26505c5) (w 0xb3c14f48598422 0x21763a5863490b7 0x1e1442fc1a103d9 0x17ec2cf48618f02)) (q (w 0x1c4419d84f110c7 0x22432c6ad0dda 0xab4147486784d2 0x21ae14285f490d3) (w 0x14a610685290b35 0xe0c1ba840b06a5 0x7fc026856290db 0x6bc112857910df))) (q (q (w 0x21ce13d826a90e3 0x21d60e981d70c59 0x173243bc5750b51 0xc1c3e348798bbe) (w 0xc4c3dc487b8fae 0x1bba43dc87b063a 0x182a43ec7390e76 0xc743cc487f8a7a)) (q (w 0x1bdc37a48818f0e 0x13bc442c6b51107 0x1b3e38c86ce910f 0x1e1a444c23b0691) (w 0x1bdc368488b8c92 0x1a6a446c68d0da3 0x1cec357469b8cae 0x3f4004488f8e72))))) (q (q (q (q (w 0x1d0c370489181f6 0x1a9a449c6ed0dc3 0x1cec35248958cb6 0x225644a86e6912f) (w 0x1b0244cc6e10e6d 0x226e33d834b0caa 0x7f23a3c7470c69 0x221419c489d82d6)) (q (w 0x228632c868a913f 0x41a451c6b303de 0x1a62083c109000e 0x196c34f41098e86) (w 0x1a6639786d88cb7 0x1cac36bc7430dad 0x1a2c38c8748914b 0x229e0f7868b8c6a))) (q (q (w 0x1b32347c65d0d1d 0x22a61f084670d32 0xc6c455c221068d 0x133e2678352915b) (w 0x1ce2457c6d70dd9 0x64430648b18e76 0x22d611381509167 0x1a4a45bc22102a1)) (q (w 0x193e33b82570c9e 0x19ea33bc6bb0695 0x80a32ac1490caa 0x177c307467b8092) (w 0x22de11388b68d27 0xc141a181d105c5 0x22ee18482e49173 0x22f6172804f05c5)))) (q (q (q (w 0x158a45fc1b903f9 0x8bc1a148c18372 0x23162ef85ca9187 0x1b22463c4fb0ac1) (w 0x232e37688c98e86 0x1f52371c73b0dc5 0x1e5a466c63d0c6e 0x142a467c7870c86)) (q (w 0x177c30548d18dfa 0x195e32b88d091a7 0x1e3c32285310f25 0x2356320879691a3) (w 0x147a46bc5810b5d 0xd1a46cc1610a6a 0x9f414e48db846a 0x1e2c454878891bb))) (q (q (w 0x5ac46e88b69153 0x237e0b5851e91bb 0x1dfa470c16b0405 0x1d02471c2f105de) (w 0x1d0631a8339102a 0x19ee0db867b05cd 0x1e5440ac4f70f21 0x2040db81fe91cb)) (q (w 0x23a643685b091cf 0x16bc2d5838d0a95 0x1d2e37b874a91d7 0x23b632286411019) (w 0x23be181825905c5 0x23c61c583910b61 0x1e9a479c6590e2d 0x158a47ac79d0902)))))) (q (q (q (q (q (w 0x164247bc1d303c2 0xd4420e48f9879e 0x1d0c382441d869e 0xbdc0d082d88e0b) (w 0xb340a682c88e87 0x52c0a782ca8593 0x23ee107833a859b 0x1c8247ec8550b35)) (q (w 0x12c05047218e5e 0xf3c2c748ff808a 0x5ca480c5b10b56 0x1cac3014903830e) (w 0x241e351872a920b 0x242613d828305c9 0x702485c1d102a1 0x243617282e903a6))) (q (q (w 0x19c4325c7330c95 0x1802487c1490002 0x17543cb49118926 0x1c7e39d871e9227) (w 0xce2489c9130f31 0x13ca343c1ed0d0e 0x22c438944f38926 0xa4c41686028e27)) (q (w 0x24560e881c2905b 0xd4a48bc2ab066d 0x19743544919881a 0x1aa62b486208cbb) (w 0x244248dc5d50c3d 0x1a8c39b49118562 0x13c0288566923b 0x16bc1c68416923f)))) (q (q (q (w 0x1342b349218b56 0x149448249238096 0x1b2642386c8920b 0x196638b86590d65) (w 0x211e2e982eb0c5d 0x18aa492c4090b3d 0x1b40f649278aea 0x133e26684ce9253)) (q (w 0x24ae25d85d30c5d 0x7fa496c7190e11 0x7fa497c1d303b2 0xc5c3174931830a) (w 0x24d60d085549267 0x18b2383c73b0e0d 0xaf41a149378ba6 0x24ee2d2858c9273))) (q (q (w 0x7b249ec5690c61 0x55c147485590aa 0x250622c8630927f 0x1aec36ac7330da9) (w 0x1b1639986c49287 0x16724a2c3090c5d 0x16c43c94947840a 0x1e8c10787649293)) (q (w 0x18824a5c1e70422 0xac43ea494d8ad6 0x25462b5859c929f 0x7ba37ec72f0df9) (w 0x114c1a9472f91fa 0x16bc0c8854a91fb 0x52c16749538b52 0x255e226835292ab))))) (q (q (q (q (w 0x182c30882850be5 0x9240a5824692b3 0xa942918610848f 0x256e13d82c68493) (w 0x182c30781950a91 0x257e0c8861092bb 0x15524b0c1bb0405 0x61c0ba4963925a)) (q (w 0xa0c1a34965853e 0x192c35d49678692 0x17d2325c34b0002 0xb2a35dc627050e) (w 0x25a61a38345031a 0xba24b5c4f50b95 0xc14173496d84ca 0x226e44d814892df))) (q (q (w 0x18aa4b8c4550c55 0xac1a949738bbe 0x18ec32487d68057 0x25de1c2837292eb) (w 0x13724bcc89f09d9 0x13c226dc4db06a2 0x1bdc38d44dd8812 0x25ee13282a28e37)) (q (w 0x13b24bec4590b91 0x125c305497f8906 0x65430749818a86 0x193c0a449838c16) (w 0xf341e980a48c9f 0x37406f8008930b 0x262613285d0930f 0x20be31a882f0c01)))) (q (q (q (w 0x20c4276498b8baa 0x263e3718744931b 0x13044c8c635094a 0x7840a849938c76) (w 0x18f41808336932b 0xa042e285f0932f 0x266e1e8858e9333 0x15424cec23b0b55)) (q (w 0x14c42d8499f8ad6 0x119c45784f09343 0x1d263a48634915f 0x148c2d849a38e32) (w 0xadc19d8603040a 0x16a40ee899a934b 0x1c64372499b8b62 0xe6c2ab84a50e12))) (q (q (w 0x16ac2c283528e13 0xa1c171471991e2 0x209c30149a78502 0xba413c5250926) (w 0x4605580a70022 0x80a4d4c4c10951 0x1c6c37a49319262 0x1c6e13285ca8deb)) (q (w 0x101e29384070b31 0x149e0a8857d0be9 0x54232dc65b0db9 0xb140a849ab8af2) (w 0x1b6441284ec935b 0x20961ff85988db3 0x25b24d7c4c31319 0x14d428c49b1837a))))))) (q (q (q (q (q (q (w 0x26d625d898c9367 0x1cec4dbc7450c69 0x1b724ddc7391373 0x26323a5c6350e96) (w 0x75c0df49bd8996 0x27061ba8478937f 0x1d124e1c4c11319 0x186a39cc7390e76)) (q (w 0x1b041a547459376 0x16440b389b28d83 0x223c31049b382a2 0xbc409d8337138b) (w 0x272643e861a938f 0x272e06d813b115d 0x188236ec6f70db9 0x219a39cc6350e72))) (q (q (w 0x1c0df49cd837a 0x19743a649cf84d6 0x265a4e8c63505b6 0x1a824cbc6f90d6e) (w 0xa443a686a18d72 0x4ec4c649d38c6a 0x275e41884e893ab 0xd224ecc2f705ad)) (q (w 0x268c38b49db832a 0xd0a4d1c5990e2f 0x8415049dd8476 0xb0430849df8046) (w 0x278e1ff859c93c3 0xdde271837707e5 0x5d24f2c9cd037d 0xa7414f89e7803e)))) (q (q (q (w 0xa7c0a689e693d3 0x149428349e7853a 0x27b60c682a093d7 0xa7a4f7c74b08c5) (w 0x61c30849f1817e 0x14624f9c5390a32 0xd2a4fac53902ca 0xffc4eb46bd8d7a)) (q (w 0x1664389861a93ef 0x1464011837293f3 0x210c29049fb8a2e 0x26e435248438a2e) (w 0x9aa4dcc2d90d4b 0x14c430549fd85ba 0x66c1cc856293ff 0x280e304829e9403))) (q (q (w 0x1522502c35508f1 0x9742e64a078316 0x1afc1a54a098bc6 0x282e27a85c88d7f) (w 0x17242e882810be9 0x283e39685fc941b 0x141c286817f0a5d 0x143641884ee82ff)) (q (w 0x1b9a1a5c9430695 0x20d416b452f8dee 0x20d64cb84ec8dcf 0x15842af80530759) (w 0x1a9635282d69287 0x129a4cbc23502a1 0xd0a4c7c635131e 0x74c0df4a11832a))))) (q (q (q (q (w 0x2f40044a1385ba 0x285e29885a8942b 0xa7250cc2ab0675 0xeb250dc29f003e) (w 0xafc3074a1d80a2 0x1aee22c86ba943f 0x2352415c63f1055 0x190448848d191a2)) (q (w 0x14a631f85289223 0x237226ec64509b9 0x19244bc433d867a 0x209e320882691bb) (w 0x21924bcc4831395 0x194400048658c86 0x194e32980008ca3 0x522000c64d0001))) (q (q (w 0x19cc0a4464d8ce2 0x19ce33a81488ce3 0x18d20a4c6790291 0x1cec33646358e9a) (w 0x199e37b86668cdb 0x19a2331c6b90cc5 0x1ae433746698d72 0x19d639986c28cdf)) (q (w 0x19fa33cc7330cf9 0x1cd4338467d8e66 0x639480008ce3 0x1af2339c7290ce5) (w 0x1bac330467f8e52 0x194637586508cc3 0x1a1235cc6eb0d7d 0x1aac34b46858d56)))) (q (q (q (w 0x194e35586528d2f 0x24ea355c44f1331 0x18ec4e146bd879e 0x1b0e13f80d48d7f) (w 0x10ea375c16f04d5 0x1bde062800906e2 0x16c2365c6e30d95 0x163c0ee814b0a96)) (q (w 0x3cc4ec454b92a6 0x1ca614c88728b1f 0xdd2399c01502e9 0x3142e54735803a) (w 0x26da39dc5c90876 0xe6c4c8474d8dc6 0x26461e885ae9277 0x4124ccc04f0381))) (q (q (w 0x24324e1c2e5009e 0x1ab24e5c0070186 0x1c5c2ce49d98cbe 0x288e11d81509443) (w 0x119234ac6510d29 0x288a452c601114a 0x16044a94a25846a 0x25f6226897c944f)) (q (w 0x28a62e5844f0ba1 0x28ae31781e10b19 0x12a2516c2ff0ca9 0x131407986211132) (w 0x17844ff4a2f85ee 0x28ce18c83469463 0xcea505c41f1415 0x271419c4a3593b2)))))) (q (q (q (q (q (w 0x28de05f843a938b 0x28e615081950a99 0x28ee19d881f0c05 0x16bc2d482050a46) (w 0x28fe20f85cc947b 0x5941674a41849a 0x25aa521c97b053e 0x1d34254496b849a)) (q (w 0x291e298899a948b 0x16c42b482051389 0x18c24e2c5310b52 0x15ac5104a498612) (w 0x29360c2829c9497 0x293e038835f07c1 0x2292528c9bb0c3d 0xb0c4d648a581b6))) (q (q (w 0x294e4ec8336935b 0x187c2c785b7094d 0x295e12685bc94ab 0x157a4a3c569128d) (w 0xc4c3174a598ad2 0x29760eb859094b7 0x36c2324a5f8ace 0x298e00d800894c3)) (q (w 0x250a452c2b11149 0x1ae43874a658aea 0x73e0e785738ae6 0x226a387c31502a1) (w 0x167a2b8c5710ade 0x7641224a67840a 0xd1a534c349068a 0x1662535c235060a)))) (q (q (q (w 0x19742c74a6d8ad6 0x28ae515862a94df 0x17ac3154a718bd6 0x29d629889fa94e7) (w 0x295253bc2f10e81 0x167a52ac4c501e6 0x54253cc33b0cb2 0xd2c2154a7b83b2)) (q (w 0x29f61cd84a48857 0x29fe26984d506a5 0x25c2540c1d90c61 0x8dc0a8497188a6) (w 0x6142d84a83847a 0x4ec19b4a858a32 0xd9c2998516950f 0x2a2e20f84a69513))) (q (q (w 0x145a546c23f068d 0xe0c2d44a8f86ce 0xe342d54a91870e 0x81419d4a938b5e) (w 0x2a5e11f85b0952b 0x176a54cc4fb0abd 0x172254dc60304ea 0x17f254ec5e5085e)) (q (w 0x179c2e54a9b9536 0xef41dc83dc953f 0x119c056842c9543 0xf241d7442d88c6) (w 0x2a960c281509547 0x10a2553c23902a1 0x10a62dd85b90162 0x2aa62bb83a70abd))))) (q (q (q (q (w 0xf841ee80390745 0xf0c1dc85508073 0xee632a87028747 0x187c1e1c87d09d9) (w 0x2ab644284ec9557 0xe641ef4aaf866e 0x14841c385189563 0x2ad618482e69567)) (q (w 0x279e2fa886b13cd 0x214e2ba8853124d 0x13ec54c83c71285 0xe2c1c88876956f) (w 0x2aee07e82e69573 0x107c5064abd837a 0xeb4003843a957f 0x2b0e1ae84629583))) (q (q (w 0x16424e5c0c51395 0x2b162b3855f0366 0xc14563c1b305cd 0x15be2b785989593) (w 0xcda565c2650539 0x2b364178847908e 0x157c2b383d114b9 0xa942e9860c94bb)) (q (w 0x1adc45883370c3e 0xfd427786f90dde 0x1a040d349c5938a 0x14c44e241a78ce6) (w 0x1a061ff850c8ce7 0xd0a364c6c90b39 0x8c0b849c5857e 0x1832567c5190a2e)))) (q (q (q (w 0x15dc2af4ad1854a 0x2b5629e835295a7 0x2b5e24b849506a5 0x27ea547c537151d) (w 0x263256cc517070a 0xf344094adb88f6 0x14f44ac481388a6 0x17cc3074add869e)) (q (w 0x2b862bd835295bf 0xce2571c2f1066d 0xaec3064ae585e2 0xc443184ae78bda) (w 0xc343174ae98afa 0x7c0704aeb8bda 0xb9c060826c95db 0xe344ac4aef85c6))) (q (q (w 0x165c3104af1869e 0x193433e81a48b2f 0x2bd6291851695e7 0xa8a52cc39914b1) (w 0xaec3074af784c6 0xc2c12c82e495f3 0x2bf64f9815095f7 0x2bfe2be83210c61)) (q (w 0x2782580c2c102a1 0x6343084b038a72 0x2c162ba853f0b56 0x17ca583c5ed02a1) (w 0x542584c549029a 0x844bb4b0b8642 0x2c36236851692ef 0x1d2e3a584231585)))))))) (q (q (q (q (q (q (q (w 0x172a561c7210e8d 0x178c57c4a039406 0x9940d982e2961f 0x2c4e4f98ace9623) (w 0x18ba58ac2f10ce5 0xd3424c4b1783c2 0x2c6e441870a9633 0xd3458ec3510931)) (q (w 0x2c8606a8128963f 0x29b2591c26505c9 0x97c2e64a6d87fe 0xc4c26c4b258bc6) (w 0x2c9e2ef89730c5a 0x25ca594c5830c59 0xd0a595c3530b02 0x9944f44b2d860a))) (q (q (w 0x295617b8a54965f 0xd4a598c1910a91 0xe941a94b338aee 0x2cde0bd889a966b) (w 0x87e10f86710d21 0xe82338c44f06a5 0x17721d0c6770d8a 0x16e62dc85bf04e6)) (q (w 0x16ba348c57d0c59 0x2982362c579046e 0x29c41a94a618906 0x133c539835294e3) (w 0xf601e83a094e7 0xd821d0c6f50b39 0x3e2328463001e 0x13b21b0c3a515a5)))) (q (q (q (w 0xc5c0a8472d8e5a 0xd3c26c4ad38636 0x85410c86549673 0x2cee2db8290842b) (w 0xd1259ec43306a5 0xafc1a24b3f827e 0x1ae439285d89683 0x23f61e388fc9687)) (q (w 0x2d1613c84471685 0x2d1e21785e10b91 0x2d163108b450c35 0xd4a205c40b1231) (w 0x24662ba8ab912e2 0x16c240dc81b0df1 0x14d44ce4ab9831a 0x255e1e389569693))) (q (q (w 0x13c25a5c6b90e49 0x13c25a6c5990dea 0xe444214b4f8902 0x283c2784b518a2e) (w 0x1c8e36e8722941f 0x16325a9c3f51065 0x1bd42cf4b5586a2 0x2d6620484dd16af)) (q (w 0x118a5adc42308c9 0x219c1724b5d8846 0x241632f890496bf 0x183a44ac89505b1) (w 0x17b43174b618bda 0x2d964d6860c96c7 0x182a5b3c6250685 0x179c3174b699026))))) (q (q (q (q (w 0x2db62c189ac96d7 0xd1a5b7c2c50c21 0x7743164b718286 0x2dd622a85f296e7) (w 0xe8426e4b778c1a 0x3cc2534b798812 0x23cc291859e96f7 0x2dfe27d884296fb)) (q (w 0x2fe00f80bf0011 0x43a5c0c1b705cd 0x1adc337833701d2 0x1ed2074c2ef0df2) (w 0x132c41a4b838926 0x2e1615b87b4906b 0x2b925c3c4930d7d 0x2aba443c4c1110e))) (q (q (w 0x187a557c493056e 0x9d617d833704ea 0x52246bc41111ad 0xba25c4c2070416) (w 0xb9a5c5c2e704fa 0x13d457a4b8d81fe 0x115422585c895eb 0x2e4603e8200971f)) (q (w 0xb9a5c9c23103fd 0x13ec5c74b958372 0x14442d38200972f 0x2e6e11281fe9733) (w 0x18ba5cec44b0875 0x24541014b9f84fa 0x58428c4ba18402 0x2e962258a369747)))) (q (q (q (w 0xeb25d3c25f05c5 0x2ea62b385610792 0x1272465c8cb07bd 0x2a6a24dc49b069e) (w 0x8cc519449d9696 0x2d2e13482e49537 0x28ea5d5c3190e1d 0x4aa51dc2110a4a)) (q (w 0x425d6c127016a 0x2ebe0558197072a 0x2ec60ec81dd0c61 0x297a5d9c18b02ed) (w 0xd4a52fca9909f6 0x178c2e54bb58722 0x17e430d4bb784be 0x282e505899e9773))) (q (q (w 0x2eee182830302a1 0x2ef617380c105c5 0x26325dfc1d90b5d 0x77c0344bc18c76) (w 0x1db25e1c123024a 0x11644ae4bc5826a 0x2f2617b876c978f 0xbdc3a1891d1299)) (q (w 0x2564584895c8e87 0x25662b4859c923b 0x148429181531059 0x8944754b098a2e) (w 0x68442a4bcb8296 0xf1420b485592a2 0x1724140826a979b 0x5ac1504bcf8ba2)))))) (q (q (q (q (q (w 0x2f4e0eb85aa97a3 0x145c290818b02e1 0x157a5ebc36717ab 0x147a4dfc567137e) (w 0x5544874bd98722 0xf4426c415582b2 0x243e317862d02b3 0x7aa326c67d0c99)) (q (w 0x94c147467d8d1e 0x2f76140862c97b7 0x2cb250cc2111431 0x7842c84bdf846a) (w 0x6c00e852097c3 0x2f961078ae497c7 0x2cca5f3c5870c61 0x32c0874b3391e2))) (q (q (w 0x13dc2dd40cb81e2 0x2fa62ef871a81e3 0x2fae4398bb50c19 0xf1c13e89fd0ac9) (w 0x15962bd862b0c5a 0x159c16e84ad0c5d 0x1cec3068873096a 0x15941a98ad70722)) (q (w 0x177c2e585c9018a 0xc443164565971e 0x21cc13d81510afa 0x3142b2860f1306) (w 0x15962ef85cb0b92 0x27f62b083c90acd 0x1d425f6c4690e75 0x2fc63c48bef80e6)))) (q (q (q (w 0x17245c784690931 0xf825fac39117e7 0x100c2cf4bf786ba 0x2fee34581f097f3) (w 0x2d3632283ff1699 0x13c2453c157114d 0x232e32283ff1196 0x2b1250cc6471431)) (q (w 0x159421a8b19096a 0x2fd43068873171e 0x2b162e585c9018a 0x1e3458cc4c10f31) (w 0x17245628bec97eb 0x6343064ac5971e 0xd4c2a188f117db 0x159c5db81b302a2))) (q (q (w 0x1cec55484b517d6 0x3145c78ac508d2 0x1582562c5cb0b92 0x264c3c64beb8af2) (w 0xe6420f85650f32 0x27f41a984310ace 0x260c13d81510366 0x172c062860f10e6)) (q (w 0x1cea5fec5c9158a 0x203a5ffc5c9096a 0x138c50e4c018c8e 0xd3c5ff843505ce) (w 0x159c2b081e117fa 0x54443981b313fa 0x2b144c1860f04f6 0x10d62e585c9018a))))) (q (q (q (q (w 0x1f2250ec3ff07bd 0x16642cd83ff0422 0x2ff609b876c958b 0x19144124bff8f0e) (w 0x15845f082e6904b 0x195c3664be193fa 0x15a4364879a8caf 0x19142b385610732)) (q (w 0x194434146c987fe 0x12ec5244651834a 0x12453146838ad2 0x2ef4366c1ff03fa) (w 0x300e0d58a6385ce 0x11642f84c0582a2 0x542603c6310c5a 0x8943664c098356))) (q (q (w 0x172c514886a9817 0x1cb63968600981b 0x303e17481d305c9 0x1462608cab306e5) (w 0xa0c1714c1389f6 0x6340c381fc982b 0x30661888aee982f 0x18aa4a0c9410be1)) (q (w 0x6bc5d04b17962e 0x160c5e54c1b8406 0x307e2be8560983b 0x9ec60a4c21835e) (w 0x6340c381fa982b 0x17be4a085ee9847 0x250620084090fc1 0x1dfe26084c30efd)))) (q (q (q (w 0x1fe2612c4930ef9 0x10244134c278926 0x106c4254c298272 0x1dc626187709857) (w 0x16aa616c8c907bd 0xe6c1ee4c2f8aea 0x30ce0b482a29863 0xb9261ac40109e1)) (q (w 0x6c4173426d84da 0x9b6484826c986f 0x1dfc3bc84cb0ff5 0x1dac2ea87669873) (w 0x30ee2ef862c8ecf 0x163236cc6d916b5 0x18b40dc8c3d87a2 0xa1460a8c3f8c5e))) (q (q (w 0x310e0dc8ba89883 0x28fa622c1b90acd 0x6e460b4a3f8ba6 0x31261628348988f) (w 0x18ba625c56b0f21 0xa1461ec62d187a 0xc0c6208344989b 0x313e265876c9883)) (q (w 0x240a8815f1721 0x22628c1ab036e 0x315603e8c5380f2 0x1e42628cc5103fe) (w 0xf7c0cd839b0ac6 0x315e3c0807303da 0xf3c1c685a10829 0x6400f820098b3))))))) (q (q (q (q (q (q (w 0x18c42f68b0a98b7 0x130426187990eda 0x31760eb81509617 0xa7462fcc5b1429) (w 0x8940a84c618542 0x1362632c22b18c7 0x116453f83cd099e 0x7840ee8c0298cf)) (q (w 0x31ae0d78bea98d3 0x18343078391140d 0xd3c503861098db 0x281e63685f308aa) (w 0x106a637c4830f15 0x2a4a20cc419069a 0x22c430d8569152a 0x13bc37c86ef0d6e))) (q (q (w 0x10fa20dc6490982 0x13943cc84790bbe 0xd3c2e984a10836 0x1e2c1ae89788837) (w 0x6420d878d09be 0x1e3c0258087000a 0x61c46c87830402 0x19243c48c170582)) (q (w 0x1d441078781040a 0x2b8c3c2441b8c12 0x160c0f08799180a 0x105c1c1841b02a2) (w 0xfd430385ab079e 0x1e0410286490832 0x106e1428751041e 0xfd432484931051)))) (q (q (q (w 0x2a561a88416887f 0x31ba21fc5d3087d 0x28d2602c78d09be 0x276420d4c718c92) (w 0x192421f879718e2 0x269c02782e48837 0x7f221fc281050e 0x13ba4d3c1d703ba)) (q (w 0x12c0e14c7387fe 0x52c60b8c758402 0x166a63bc18d030e 0x170c27f4c798a4a) (w 0x2e361898b8c98f7 0x2a9263ec3090685 0x2a962d485b10b06 0x18c263fc3cd09b1))) (q (q (w 0x16aa633c62d18ce 0x2ac462b4c818a62 0x1be4376868f1192 0x2fc409e864909de) (w 0x89411a87810f0e 0x10343c483f5040a 0x12ec54984130ea2 0x1e1a206c5830c62)) (q (w 0x4d4286864916e2 0x1432558c7510eda 0x2ac411a87870c92 0x1e34268876d026a) (w 0x160c31884bb081a 0x1036209875107ea 0x160c20681d91525 0x13bc2618c04881b))))) (q (q (q (q (w 0x192442e88331106 0x1db43a8813307ea 0x319c18d87870642 0x2632099c583081a) (w 0x130c07984ef01d2 0x283a074c649026e 0x1e5c2d585230926 0x29cc266862b0ba6)) (q (w 0x4dc32480e90f1a 0x1e1c099841106a6 0x76418d87850eda 0x103463383110642) (w 0x18b2074c58307ea 0x2cda099c5ed061a 0x14242a881cd076e 0x24b419d833709de))) (q (q (w 0x124435b86ed0dfe 0x263431a865f0e92 0xb0c3c381370c92 0x2edc30788e5054a) (w 0x182c291879104e2 0x114c4ff878f09fa 0x12ec25084d90882 0x29fc3c6876d021a)) (q (w 0x17b42d8853d099e 0x15d42b48aeb07a2 0x16845b4440d8266 0x275632489d494e7) (w 0x192409d881b09d9 0x11ec15282c30f0e 0x12ec2f6860b0c1a 0x29cc20682050b46)))) (q (q (q (w 0x10362f68aeb0266 0x143240dc18d0b65 0x192409d8a7387ea 0xb140c687870b66) (w 0x14fc4c186110c46 0x14fc55c4ab18976 0x188c2d44ab99026 0x2ac44098ab90c1a)) (q (w 0xb1463e4ab18a7e 0x13c41fa85b09573 0x4ec19b86b51106 0x63417587870c92) (w 0x183431782a5058a 0x226a59bc47b0a7e 0x7342248277077a 0xcec07584f109da))) (q (q (w 0x1ab433286ed066e 0xaac06d813b0cbe 0x2b5c1a9878b06f6 0x1e0c324847b0b02) (w 0x11264ec891684ef 0xbac189876d026e 0x19243c182770c62 0x8145a985b284ef)) (q (w 0xc4c3b681370672 0x1996324863105d6 0x16ea48bc8f106a5 0x9345a9c8e51586) (w 0x61428c829d0f1e 0x15d42c08501122e 0x199248bc7950a7e 0x174c23d891713b2)))))) (q (q (q (q (q (w 0x17ac13b86490c12 0x14fc5588b370bbe 0x11bc150427782f2 0x1e1c11d8c7c8ccb) (w 0x2ac459b860904ee 0xd4c209841a84ef 0x16ac2d885810816 0xb140c687870276)) (q (w 0x260c30885eb054a 0x10340a8853f04ee 0x1e3c1298b5284ef 0x61c16085190f06) (w 0x14fc58286110a02 0x1e142ef87950ba6 0xb145b3440d84ee 0x19243c3899d0476))) (q (q (w 0x10364c1853f081a 0x10aa20dc5ed0c15 0xf04067837f0906 0x43c27784ed04a6) (w 0xb5c5bd80cb0222 0x1a8c370866d1106 0xcdc35686af0d6a 0x1e343b682ef01e6)) (q (w 0x18bc25d84cf14fe 0x1e1c3c186490276 0xa9414182c30576 0x106c307853d0bda) (w 0x1e1420681510bda 0x4dc4c640cf84ee 0xd6c44d41118c92 0xcdc283819f056a)))) (q (q (q (w 0x1c1c35686ff0aa6 0x197c3a4898d077a 0x4bc3248833136e 0xc5c472876d0f0e) (w 0x18bc5c782eb063e 0x2b5c1a9878b0882 0x11ec31585690b02 0x13f429e82710a46)) (q (w 0x1e3c30289270f22 0x4443c3412f8a62 0xd4c2c0862d062e 0x12ec53f84530eda) (w 0x14f43028151025e 0x11ec13b87850a7e 0xa0c3064111819e 0x12ec23d89d4825f))) (q (q (w 0x17b430682c30f0e 0x67c5588150833f 0x294a0cfc111019e 0xb143c386490276) (w 0x18bc175860d054a 0x26dc3838552877b 0x1e1c47286490342 0x319411d878f0f02)) (q (w 0x16c455285190ad2 0xef42ef85010b52 0xef63c288770f22 0x4f4324889f09e1) (w 0xfd423d8c6705d6 0x16943a887870716 0xef41028a830476 0x1adc56883368783))))) (q (q (q (q (w 0x192409d84f10df2 0x1e1c162860c881b 0x17ac31782eb081a 0xf042d5858106a6) (w 0xef41c583f508f6 0x444067827702a2 0x4bc31740cf833e 0x4440cf80cf0bda)) (q (w 0x4462078142819f 0x1e3a097c39b0f19 0xe6c254419f91ca 0xef6209835284ef) (w 0x268a1e0c5d314a1 0x18ba206c6390ad6 0x2b5c5ce441b863e 0x1696098876c8a0f))) (q (q (w 0x1abe1c883851041 0x5841358007137d 0x27340a8891782ca 0x13ec2e485d10bc6) (w 0x3142708b9c9347 0x268c20f89ee954b 0x1e2c27d89fd08f6 0x15ec3cc86390afe)) (q (w 0x2e5c1a983a51532 0x2a942e549ef8f26 0x27bc28c4aa58b92 0xd4c1b08aa50c0a) (w 0xdb41aa84fb172e 0x2bf24f7c36306de 0x1cea552c4fb0bc6 0x2ac627d835109c2)))) (q (q (q (w 0x159412e89f502a1 0x241d48ab114be 0x2a942e589ff018a 0xdbc1b684fb13de) (w 0x241d28b3c93df 0x27bc0eb81b51532 0x224f7c36306de 0x27f41d483530866)) (q (w 0xdbc27d89ef0ace 0x14e428c49ef86c6 0x15fc4d18151154b 0xd4c4fe83a51532) (w 0x27bc2e485e10bc6 0x27be1b1836f09f6 0x129c23e84850079 0x1b5c3708463094a))) (q (q (w 0x1db4262861b0e6e 0x10e4061878d0252 0x10ea01ec41f0f16 0xa1c01e4ab189c2) (w 0x2e439d85d30bea 0x1e645068ab10872 0x15a41e883d50af6 0xe943c98a990c7e)) (q (w 0x153c1a883b506c2 0xf63cb83d909f6 0x13b43b6812d0245 0x1b5c32e86ed0b1e) (w 0x130424084630dbe 0x4a205cc7990c6e 0xb54558c76d05d6 0x26dc4e8889701e6))))))))) (q (q (q (q (q (q (q (q (w 0x2e42ba87930c7e 0x273402780450f0a 0xea454c85670336 0x1144219878d0012) (w 0x25f43c5841f0862 0x2e627d8a29049a 0x54429a89170a31 0x159c52f81d7139a)) (q (w 0x17f2219c4fb1532 0x1db4291858f120e 0x52c0ea8129159e 0x18dc12681bf1426) (w 0x14d42d649078f0a 0x241c6358c6502a2 0x14d454245ad8ab6 0x12042d68beb02a2))) (q (q (w 0x4a43b645ad8752 0x164451781e303c2 0x2b3a483c7990ad2 0x245e0a581af0a9a) (w 0x58428c81910401 0x231c48b8151037e 0x3043c285ad120e 0xea4004886704ce)) (q (w 0x10cc1cc83ed07ca 0x17943c687990c6e 0x13842e985e908ba 0x25f451480b90b92) (w 0x27bc3cb803d06a6 0xdb41b783630f16 0x17fa01ec35509f6 0x197c39580b98562)))) (q (q (q (w 0x18fc27d85c90ba6 0x148c29a87930f2e 0x5440df81610a32 0x28321b1c05309f6) (w 0x2adc1d6863106a2 0x2b3c1c3837309be 0xd8c0a581d3035e 0x31413082670f06)) (q (w 0x156c01e84fb000a 0x29ec2d7436380a6 0xa821b6c5350c62 0xdb451c436f832a) (w 0x283439d85e704d6 0xeb41a883c50dee 0x84011855b156e 0x241b5837113f6))) (q (q (w 0x13ec01e805306c6 0xf960948bc886db 0x274444b80ef05aa 0x5440ea81d3136e) (w 0x9ac3cc863706de 0x17242f4845d0bca 0xe9c1a9897d0862 0x8c01089fb06da)) (q (w 0xd8c004837106d6 0x1e5c01e84fb0f0a 0xd8e12680530336 0xd0c3c383ff12f1) (w 0xf43c5878906aa 0x6540c887930c7e 0xdac0a889fb0a6a 0x219c0d9878306e2))))) (q (q (q (q (w 0xd8c12f826505ba 0x14c3cb803d09f6 0xdcc002843a86c7 0xdc421b800886db) (w 0xd4c1d3836c87db 0x250c21c80088b5b 0xfb42d6834d06d6 0x14c1b185d11452)) (q (w 0xd8e01e84fb0ab6 0x2b0421c83ab0011 0x1e1c10886c88def 0x6140b087810686) (w 0x18943c98151030e 0x283414085750afa 0x2acc37b85c90ba2 0xd541a7836706d6))) (q (q (w 0x27f42b0803d0f12 0xdca364c4fb06c6 0x153248bc00509be 0x26cc4fd814b17d6) (w 0x179448b800906e2 0xeac21885c90bd2 0x1b241a98561007a 0x245e27d836313fa)) (q (w 0x186c30e84c51561 0x117431b865f0e6e 0x2a742e487990ba6 0x11c0288373085e) (w 0x245c3c683ad0006 0x15a4364835312fa 0x13ec1b1856113fa 0x10ca1b1c797007a)))) (q (q (q (w 0x10bc54e85c90bd2 0x10ce27d83511452 0x2b3c12e8c0d053d 0x1462364c14d0a9a) (w 0x172c135816506de 0x11d436485f502a2 0xd4c2bb857b141a 0x6ec0de83730866)) (q (w 0x75c01e8003000e 0x13ec1b185671532 0x10cc5708a0c88eb 0x2a6427d837107da) (w 0x15ec506443386c6 0xdb627d835306da 0x168c12f8201037d 0x2a640eb8a5f1366))) (q (q (w 0x28a41a88be30ace 0xfe424e46c989f6 0x23cc395859907fa 0x121c23186db0dae) (w 0x1e4c2e4863f083e 0x1b2430985750bca 0x148c289836d0882 0x10cc3c589fb06e6)) (q (w 0xd5427d85b508ea 0x15a43cb803d0f12 0x26ca1b6c3631532 0x10c42e485e90bca) (w 0x121433f43f986a2 0xe423186c708fa 0x166438888c90dae 0x107c05287510806)))))) (q (q (q (q (q (w 0x1534506863f0322 0xf541e7857b0f26 0xfe41a983b51552 0xdcc2918be3002e) (w 0xd542a7878b13f6 0x15a43cb803d0f12 0xd8c2b38a9903ae 0x137c1b684a109f6)) (q (w 0x814052401786da 0xe60f881eb17e2 0x2fbc1f084031291 0x1d221b6c0a50ea2) (w 0x172c2f387990c6e 0x6140a88acf04ba 0x1a3445086d106da 0x6ec02287810072))) (q (q (w 0x1e5c3c483551246 0x159c0cd8a9903ae 0xe241c3838306c6 0x5c5598153007a) (w 0x188c25c438989f6 0x17242e88a0d0182 0x121c45243f98872 0x9a42e8841f07fb)) (q (w 0x5940b08783137e 0x179c3c981510c7e 0x159c54c81d70aea 0x1e0a219c5d309f6) (w 0x2fc24388a5053e 0x21ac31b841f018a 0x174c2198799141a 0xe2400483f90e76)))) (q (q (q (w 0xd9c1b58ab30f16 0xd8c54c8017069e 0x2bf200bc4fb0f2e 0x1bdc54c856703ae) (w 0x13ec1a6838506d6 0x5c2f185e1007a 0x2a6429c8c5c86c7 0xd4c2d689fb13fa)) (q (w 0xf427d83ed06c6 0xd8e00b85e30bc2 0x14e428c80231345 0x13ec54c81d702a2) (w 0x5844f24389802e 0x54429c85190046 0x20fa1fcc01709f6 0x10ce28c8acf0046))) (q (q (w 0x1e6c3b68a6f0da5 0x2406080b70252 0x118e126878906aa 0x1401082a104d5) (w 0x10cc289860708c6 0x74c0d981af0f0a 0x285c3c983f90296 0xf1c1e483cb0f1a)) (q (w 0xe241cc83a7078a 0x178401e835313fa 0x13ec2e880170bc6 0x187425d83e48713) (w 0x78c0f087370c36 0x158431c865f0ad2 0x10cc63581af0f26 0x1e1457e84fb0296))))) (q (q (q (q (w 0x2443380c1016e 0xe241c2853706d6 0x174c2f183630ba2 0xd8e3cc801709f6) (w 0xe262e5825d0869 0xd441d643e589f6 0x306c4df85ad096a 0x10d21fcc4fb0b92)) (q (w 0xf940a883f904ca 0x2f8c01189fb0a72 0xfb4062800906d6 0x13ec1b185c90b96) (w 0x231a1b1c017007a 0x27d40a8857d10ea 0x177c2b285cb04ba 0x14dc1b9436b89f6))) (q (q (w 0x1724283860b08e2 0xeac4fe80070006 0xdac1b181b50ace 0xdce01e84fb002e) (w 0x14dc55982970c21 0xdcc2f08353070a 0x27d40a881b513fa 0x5c1b5836304ba)) (q (w 0x31a40a8437389f6 0xe1429b89f31626 0x27342b089fd06a6 0x13ec2f085e304d6) (w 0xdac1b180070006 0xdcc21a8373002e 0xe21b9c01709f6 0x6140c4836d111a)))) (q (q (q (w 0x1140a888f90f02 0x1e240cd81d70376 0xd9c37b436d82a6 0xf42b389fd06a6) (w 0x5c1b583630006 0x13ec1b98a290ba2 0xf41aa836c8757 0x14640298a991246)) (q (w 0xeac0da81510a72 0x172c2f1836b06c6 0xf627d801706e6 0x15dc1a988f113e5) (w 0x14e428c8185007a 0x14c0da8a9902a2 0x172c51485e30756 0x5c1b5836306e6))) (q (q (w 0x14cc1a9401789f6 0xd3452f403d8aee 0xd8e2f3803d0a9a 0x9742e58a290bc6) (w 0x6d454c8bd502a2 0x62c00180530376 0x5c41084fb0a42 0x3140b6800886db)) (q (w 0x2edc2e485cb037e 0x5b40df43738bc6 0x172c062825f0012 0x17a41b143ab8b92) (w 0x156c0a883730756 0x13ec290818b03ae 0xd8e1b680171042 0x82410680d90c9d))))))) (q (q (q (q (q (q (w 0x1a840f58293051e 0xb442ff87310d1e 0x1e0c3c081bf0562 0x66c0a9816f02da) (w 0x1a2c01c40d98f2e 0xd4c1b083c50796 0x3643c9420d8a66 0x2f545f18015041a)) (q (w 0x208429185b50f02 0xd8c54c819b02a6 0x1e6431b85d304e2 0x283405f829f0f2e) (w 0xa0414285e70bd2 0xdb40a783730756 0x36627d80170a42 0x2421b83fd0f15))) (q (q (w 0xa7c3c180d902da 0x1e6420f80bf0c6e 0xa0414285e7141a 0xeac3cb85d30bd2) (w 0x13ec290814f06e6 0x2f5206cc36d002e 0x17d40028607053e 0x6bc22785c50876)) (q (w 0x20840c580d902a2 0x13ec00b8521017e 0x1bac00440bf86da 0x1ba21b0c0c5041b) (w 0x5425280390d1e 0x10dc0048b0b17c6 0xf141d3878d017e 0x14dc1a98957074a)))) (q (q (q (w 0xd842e58a290bea 0xdb40cd8153083e 0x7541b18a990732 0x184c0d981af0f02) (w 0x14840c580d902a2 0xe600b882109f6 0x834002826717a9 0x12ec31840bf8a42)) (q (w 0x217429784a5041b 0x2a641cc87930c7e 0x1e5c20f81d306c6 0x172c01c87990bbe) (w 0x2fc2e884390f1a 0x5440d9836d035e 0x13ec290818b01b2 0x16ba1b0c0171042))) (q (q (w 0x207405c437381d2 0x1d4410981eb0d12 0x2f8c0b780a50f06 0x18fc1c683950012) (w 0xdcc3c9854d06c2 0xe43cc85df0f2e 0x2fc2e585d10ba6 0x7540d781b30f02)) (q (w 0xd8c06c815103a2 0x54c291819b06da 0x208427d85210316 0x1c9c2ed4039802e) (w 0x17fc1048655091a 0x1cac2cd85290c06 0xa3c34e810911e6 0x18fc29081530562))))) (q (q (q (q (w 0x2943a840b98f06 0x166c2cc82050806 0x11c3c4865f0e22 0x5b400489230752) (w 0x93412e80b90f02 0xe5413885e70b96 0x15340a8863f071a 0x15d42be87970f26)) (q (w 0x148c2da861306d6 0x5c41085210316 0xe42b085690ace 0x31a413540b989f6) (w 0x1cba06cc14f02d6 0x2943a88bf10426 0x148c05f89230752 0x5c29081531042))) (q (q (w 0xe42b085690ace 0x1932104c78109f6 0xdc0d482a9055e 0x1a840f581ef051e) (w 0x84c2cd871d0d1e 0x2f545f180a50ea2 0x82416882650f06 0x172c12680d90f02)) (q (w 0xd3c1c683950bea 0x148c2a787970a9a 0x2084290818b02a6 0x1e4c31c8569002e) (w 0x7740e2814f0f32 0x2e44fe859103c6 0xde27d80390ac2 0x14dc1a985e10869)))) (q (q (q (w 0xe44fe80171042 0x14448341a989f6 0x6a41328785017e 0x36421884510f1a) (w 0x17844be8a290b92 0x53c01b853706a6 0x20843c985910c72 0x27f42b080170a42)) (q (w 0x13ec01c85670732 0x2c2201bc0b90f32 0x1e0c24082b101b6 0x9742e4842f0f16) (w 0x54451485e90c6e 0x14c45f5803d0f2e 0x62c05c8799006e 0x158400b88210a42))) (q (q (w 0x28a201bc4fb0072 0x2fac01e815104c2 0x5c41085210316 0xdc27d80390ac2) (w 0xd3c2f08b7e807b 0x283429b83528173 0x17240a8857d0172 0x14840c580c504c2)) (q (w 0x27f42b080171042 0xf401b84fb0072 0x53c2f38590806f 0x28a41a985370a4e) (w 0x27f401e80370b96 0x14840c580390ac2 0x5e27d80171042 0xca201bc6110f2d)))))) (q (q (q (q (q (w 0xd2201cc327029e 0xafc596403d825a 0x18ec32088108173 0x36615f829c817f) (w 0x4ec32482ab1469 0x7ae0798a448353 0x1842104c38d0a99 0xaf41a44327857e)) (q (w 0x3141374329844e 0x17421b0c2810b8a 0x124c3f64363883e 0xa0414e436b8906) (w 0xe961b0829e86db 0x221d5c7110b31 0x22dc1a143e581ba 0x88418d834287db))) (q (q (w 0x10ce02581fc87f3 0xa8414e80bd04dd 0x118e0dd886e889f 0x1a2219c4330401) (w 0x18c4021847587aa 0x1e4223ec1250256 0x21840f683df1402 0x1d443c48bf10802)) (q (w 0x5c3ca44858f02 0x183422a8b32891b 0x16fa24ec6111202 0x141e2118b5b0e46) (w 0x149e0c8818b0401 0xdaa294c53f1201 0x28522d6c47b0c22 0x17a617282e7036e)))) (q (q (q (w 0x2a9a326c13d0ea1 0x174c145464f8466 0xb5c30f80c9049a 0x19b444b88b1021e) (w 0x77435e40c985ee 0x11ae2358ba4821f 0x2b92336c64d0f0d 0x18e44a8467f8c7a)) (q (w 0x1af631b891a8d13 0x30ca363c6391299 0x190427946c981be 0x1b4e3228c7289e7) (w 0x271a36dc649150d 0x191453646e98c76 0x1bde31c87428dd7 0xdba38ec14f1881))) (q (q (w 0x52c294436f8316 0x1c8e31f88408a53 0x27e2397c6371315 0x19144fb47318c72) (w 0x1e6e3208aae8e87 0x9d2410c64516f1 0x191456242758c7a 0x21863208a0e9083)) (q (w 0x2692437c6431479 0xc04548a58c86 0x191420340898112 0x101e32489788117) (w 0x221a463c63d17c9 0x4ec3cd48878c92 0x241e31e8a768f37 0x215248bc6471475))))) (q (q (q (q (w 0x192458a48558c72 0x19ce32486729237 0x172a4a4c1d70b19 0x14224a6ca290bea) (w 0xb341a1495189ee 0xae418b834292f3 0x1f94200876a9317 0x1d3c20087749347)) (q (w 0x10cc0eb81c2934b 0xae41a141c383fa 0x26fe15c81509367 0xf141d649c7857a) (w 0x279658e841693a3 0x27be137800502e9 0x27d60b5815d11d5 0x31b24fbc0190541))) (q (q (w 0x1b324fcc2a102d6 0x2acc2a646cd809e 0xaf40a849fb8a32 0x283e270878c9403) (w 0x15842af8053037d 0xee61dc852c9473 0x22296c2870c19 0xa0414f4a3b8102)) (q (w 0x27f42c84a3d8c1a 0xae445b4a458ac2 0x29b6608852094bf 0x50a537c39b0aad) (w 0x160c1b94a7780fe 0x29ee05d810486e7 0xba542c1af03f9 0x44c0a14a87872a)))) (q (q (q (w 0x2a9e1ea806a9533 0x2e2554c07f0149 0x2ec1724aaf846a 0x2b064cc82e49563) (w 0x2b16181814f11de 0x24e2567c1290285 0x179463f49398476 0x9946064ad18b5e)) (q (w 0x2bf61cd8c2c95cb 0x2ca2584c5830c61 0xb8a585c5830bde 0x6145654b1383ae) (w 0x9640a84b15965e 0x2cce1108b2c963b 0x2cde40785d51015 0xb1459ec2270685))) (q (q (w 0xb9c028810496a7 0x14942ff4b67977a 0x2dc60dc8a6296d3 0x1c4e36387130d11) (w 0xba4173830f1639 0x8cc11c8b1c96f3 0xa7c05d82e896ff 0x2b2c00f829e974b)) (q (w 0x2c7414f4bc984ca 0x1a225f2c01f02c6 0x53c6264bef8dea 0x304617582e2981b) (w 0x17c21f2c6c907c9 0x17c661e8c0716aa 0x2d5627e83710a3d 0x183a259c4b316cd)))))))) (q (q (q (q (q (q (q (w 0x16ea60dc5eb08a6 0x6c4fb419f833e 0xe341c5861093ef 0xd961b283f29867) (w 0x17ce13282590be5 0x31061748049125d 0xb8a626c1690405 0x7642194c419882)) (q (w 0x2e961318ba498af 0x31ce2f881dd180d 0x31fe52281dd0ac1 0xa7a109c2130ea1) (w 0x5ac14e4c8381ba 0xa840b28b1c990b 0x11bc0714c87853e 0x129c51f861e9913))) (q (q (w 0x217432f852f0e6e 0x13b443e86bc947f 0x21f65bb83268d7b 0xc1c2d24b778a7e) (w 0x32361ae87889917 0x1e64265863b14e5 0x322c183876d0612 0x16bc2b48738991f)) (q (w 0x132c31d82eb191e 0xc1c3b683090f32 0xc1418181510476 0x1a0631d8680991f) (w 0x2f0423d83c11305 0x12044c643c18c76 0xf043cb84e30f16 0xbac64586810f12)))) (q (q (q (w 0x18ec182830302a2 0x1db418487990996 0xf066478793060e 0x1e54340c0170f21) (w 0x18345ba86109783 0x121c06d882c991f 0xaec580482d8562 0x324e18682e49923)) (q (w 0xcd264ac2c70c1d 0x272c2e648a39146 0x325e0d58bbc9397 0x326626f84e30fb5) (w 0x326e3ee81570f59 0x183264ec25b0539 0x2c1c1a1862d0b46 0x168e1a1823513ba))) (q (q (w 0x177c30649dd95a6 0x312418e8142960f 0x327e4ee823b0b46 0x16cc619841106a5) (w 0x8ec2d186250bd6 0x327c30689dd0a7e 0x2db42d1c9dd0a7e 0x2db618482e293bb)) (q (w 0x18b264fc9ad0b45 0x3a42d94ca18612 0x168c18d862d0c0e 0x27764ee8c9f046a) (w 0x1a264fc6410a19 0x328e09581250086 0x1db2652c6411065 0x19042744ca781e6))))) (q (q (q (q (w 0xc5c1a24ca98926 0x7b444683de9957 0x19f633e8634911b 0x1d22207c40f0b61) (w 0x174c4b54cad8c72 0x1bf42ff88690a12 0x2a7a4b5c81d0d36 0x6cc60f4a9f84be)) (q (w 0x32be1088338983f 0x22658c3d50b21 0x7c143843f1562 0xa04142829d053e) (w 0x176434b87269967 0x1f4a12ac27304aa 0x1ff2139c94b0ea6 0x7bc42f87b102ae))) (q (q (w 0x1a5e0c682428bb3 0x90a3a9c00704d5 0x90e05380a3031e 0xd1a4a5c2ad1469) (w 0xa5c0fe4cb5845a 0x9942e64cb785c6 0x32ee11983469973 0x12a24aac14f12a9)) (q (w 0x5ac4d34895912a 0x78c0ee80a6997b 0x33060a989fa997f 0x1ae2661c15f0401) (w 0xadc36d4cc5898e 0x28b617d8a2c998f 0x1432202c4050add 0x8a40a8456f8b2e)))) (q (q (q (w 0x131c36045978446 0x13246624cc98992 0x332e2da844e998b 0x13a20adc00d02b5) (w 0xaa432a4bb99772 0x5740a842a9855e 0x31060db8c40855f 0x10aa666c0fb0011)) (q (w 0x10c41a94ccf815e 0x334e0ab850899a3 0x3356188830d02a1 0x154a66bc1bb03fd) (w 0x13042774cd9925a 0x209452c8a1c99b7 0xaa615486c0943b 0xa7a52cc4cb0eed))) (q (q (w 0xdac4c64cdd9562 0x3386298860c99bf 0x2402552c1611549 0x32b2671cc8103ae) (w 0x16ba66cc56b19b2 0x10042864ce58816 0x178c161860e99cf 0x18e42048cda99d3)) (q (w 0x9f413d88c299b7 0x33b629a8c2e99d7 0x160c3188a9314fd 0x8041f8852099df) (w 0x13bc2b4820c99e3 0x1ad447988830b3a 0x2a2c2e6420d8d66 0x33ce54984ce9517)))))) (q (q (q (q (q (w 0x2dea67ac01b1765 0x177c3174cf78986 0x6546178c7699f3 0x33f6261850c99f7) (w 0xd4a67fc14f058d 0x34062d788f107a2 0x103a2d9cbaf0b65 0x15ac2cd440f847e)) (q (w 0x341624784e89a07 0x544683c2c30689 0x342e260861e9a13 0x1592686c58106a5) (w 0x14e45b24d0f89f6 0x3446062826a96cb 0x3402689c5750b5d 0x8c42d74d0188a6))) (q (q (w 0x345e0d785629a2b 0x34660e881dd0ac5 0x16bc2d8858515a9 0xef620883bc95ab) (w 0x10cc62f441195aa 0x317e0b58bd1053a 0x346e6368281140d 0x18b268ec3eb0401)) (q (w 0x8ac67d4d1f8506 0x347e1428d1e99f7 0xa7c256844d146d 0x28de12e85e70b9a) (w 0x319a630c43318c1 0x2cc2690c5af1526 0x2cc63498b070722 0x2c1c67c839114fd)))) (q (q (q (w 0xe443074d238d26 0x349657385ed0a92 0x176a285c1530a15 0x349e2ff8603088e) (w 0x34a629984130b61 0x30f2695c2110e81 0x1c1c2ab4d2d8bda 0xa0c14e4557936e)) (q (w 0x6542d54d2f84fa 0x24d61cd89349a63 0x27a224ec49d0b55 0x34ce15f8531045e) (w 0x1fe212bc69504ad 0x4a234ac8110982 0x5a4630447588ea 0x2aee0db8aba9a6b))) (q (q (w 0x1f8a69bc6bf0f19 0x13b427784810802 0x1ae41df86209a73 0xb9a5c4c2a71712) (w 0x34f60f08d3b83ae 0x1eca69fc0830401 0x1e026a0c1510a7e 0x1b40a981e90402)) (q (w 0x13843af4d43840a 0x351e29f85b09a8b 0x4a26a4c0811261 0x15fc2b14d4b808a) (w 0x127629f849c9a9b 0x171c21a4d4f847a 0x7646404d518b8a 0xfec4574d5383c2))))) (q (q (q (q (w 0x35321abc35708fe 0x20c101447f8366 0x13b424087688107 0x26945a748af9a72) (w 0x268c5a7477d8efa 0x22bc3be84cb1022 0x127611d849c8efb 0x25043ad83ff0ec9)) (q (w 0x2cb40e8896e915f 0x10fe21f81509283 0x26724d2c18b0541 0x14e428f46a98d52) (w 0x46c08982e4933b 0x34e622c85f2969f 0x13c426084010fb5 0xe4424c4d5589da))) (q (q (w 0x355e307860d08a6 0x29426acc54306a5 0x88c0ff4a518982 0x120c4c64d5b8356) (w 0x2e161558b849abb 0x16f24a7c2ab129d 0x6cc5f545bd9586 0x8a40ae82009587)) (q (w 0x35862ef873a9abf 0x177c6b1c98302a1 0x2cd659a855e9acb 0x1e343ca84230b79) (w 0x22f418881509acf 0x2c4e1888b129ad3 0x32ce1868cb30c59 0x16aa560cac105c5)))) (q (q (q (w 0x2b1a6b5c53f047a 0xc4469d4ac78622 0x83c03986869a77 0x2c261888b089adb) (w 0x12e4029855b0381 0xb9431886ab1a76 0x134418980ff0c5e 0x24ac4c646ab971a)) (q (w 0x16c25c6c82f1257 0x33442e44d3b8a82 0x35be2a0853509fa 0x14e029855b1545) (w 0x1b4a2adc21113c5 0x1b4a37ac55b0dea 0x1fd24f1c3ff16ae 0x1d7a551c80f0982))) (q (q (w 0x203a5abc76b0982 0x4126b8c77b0602 0x35d60528d738092 0x35de369888510b1) (w 0x13ba679ccf30c61 0x54c0f84d798976 0x1e642408d3683e3 0x35f62708d7b8f2e)) (q (w 0xdca352c24d0d49 0x9026bfc0cf046e 0x6142d542418322 0x344c5498bcc9b03) (w 0x294a6c1c5750ac6 0x36163cb8783055a 0x2b026c3c5310c21 0xedc2544d8984be))))))) (q (q (q (q (q (q (w 0x12fc4db850d0dc6 0xc00281049b17 0xcdc42c8d709b1b 0x54458e8c929ae3) (w 0x40c08080089927 0xb9c0ea81208203 0xc3c61b4d8f861e 0x33265168cc8986f)) (q (w 0x42a6c8c28102a1 0x16a26c9c003000a 0x2f9a120c5af0482 0x113a5f3c32109aa) (w 0x365630886930316 0xeb423c800306e9 0x16bc69e8b1c9b2f 0x15f41908c3a9b33))) (q (q (w 0x22f450d80089b37 0x34ae3238d2a9b3b 0x158a6cfc5f30c1d 0x2f9c0d9857d075a) (w 0x14626d0c4df09c6 0x1e226d1c195030e 0x19ac07c4da5941e 0x3e605780018002)) (q (w 0x1e3a335cbdd180d 0xfec6824bdd82ae 0x369e2f1860e9a0b 0x36a6187830b02a1) (w 0x36ae3ef856b0fc1 0x1cca6d6c1370ee9 0x13043f941898312 0x77c09147339012)))) (q (q (q (w 0x74c51c4daf864a 0x3144394db18ac2 0x172a6d9c5c90b96 0x18b2688c5c91a22) (w 0x15826dac2e30b86 0x15ec59a4db783c2 0x178c3064b3586a6 0x36ee4e689fc9b73)) (q (w 0x1cc26dec5c30c19 0x130c3b94dbf8ad6 0x37060c8890a8ee7 0x1d426e1c15712a1) (w 0xc6c5854dc58802 0x371e18281509617 0x30f26e4c481105d 0x1e4a6e5c14f062e))) (q (q (w 0x1a3c0f782138426 0x191431d880e9b9b 0x374623d84789b9f 0x28de2f38a370c5d) (w 0x374e0a6814f0489 0x1d426bccd790c61 0x21543c94bc5978a 0x1f0a42ac7850f32)) (q (w 0x4041724dd597f2 0x24dc6e441019436 0x24de0a8879703ba 0x375e0a785e71879) (w 0x1db26ecc3051975 0x1e2a6edca0f0986 0xd0a6bec4e31afa 0x355c3174ddd846a))))) (q (q (q (q (w 0x1f4a6f0c5ed1bbf 0x2c344f94de38276 0x8cc11c89be961b 0x4fc1a38345137f) (w 0x379e20488329bcb 0xd143c9813f0ea2 0x1e2c24182bf0b46 0x1e4a6f4c4e3063a)) (q (w 0x138c3c584831bce 0x28dc5124de78ea2 0xdcc0a84a378686 0x28dc15c82bd144a) (w 0x138c18e8de51bce 0x174c52b829e946f 0xa94232862f01ae 0x2e3436e84bb0e3e))) (q (q (w 0x108c42e898d136e 0x37a43cb8a370f2a 0x13843c6878b0906 0x1e2a51bc31d09c6) (w 0xa9415c82bf126e 0x4b41a38345031a 0x24de271831d146e 0xb9445e8a7b053d)) (q (w 0xd0c1a2814316fe 0x1e2c6ed8d5c946f 0x24dc2d2893709c6 0xd0c11f8142926f) (w 0x24dc3c34a57868a 0x62c6b7844e926f 0x16bc2d88d130c4a 0x35be11d83170612)))) (q (q (q (w 0x4061a18b7f0201 0x1f8a679c58319e5 0x12540ac4ddb8926 0x17b450f862f0c5a) (w 0x50c119823902a2 0xafc26f83450686 0xc6c1528b8c82b3 0x124c15e82b902a2)) (q (w 0x18c25c6c2bf0f2e 0x23cc2ce8569136a 0x26d624984f10de6 0x26d43cb81591bc1) (w 0xffc119823902a2 0xd0c3c98143040a 0x32920acca57068a 0x1e5c3c4879307fe))) (q (q (w 0x35bc1fa8ca4936b 0x28941a4814311ae 0x2b4c18b84e5136a 0x124c5c6878902b2) (w 0x26bc3c648d78f2e 0x1e5c24988d709be 0xffc41948d78eda 0x36543c9847b135f)) (q (w 0xc5c56988d70b46 0x1e245c681590782 0x4fc65d41598b4a 0x160c11a89208b47) (w 0x235e18e8be70b46 0x18c2490c4930f89 0x7744a089b58226 0xc741a1834502a2)))))) (q (q (q (q (q (w 0x7744578d789977 0x1da246bc31d11ae 0x13bc6ed84010926 0x23242424d6f89da) (w 0x235c37c86ed0d1e 0x4fc0a88cbb03ba 0xc741a18205068a 0x124c2928b5891af)) (q (w 0x184428f87970f1e 0x32ee150846f08ee 0x16b4268893d1041 0x6140c88cbb09ca) (w 0x814512879311ae 0xd1409f87510686 0x19840a448d7863a 0x72c0be83bb00ae))) (q (q (w 0x25404983df007e 0x198c46481ef03da 0x13c437c86ed0d1e 0x374c4ee87970926) (w 0x1d4420088d704e2 0xd0c09f820517e2 0xc740868b8d068a 0xfe3c481e702b2)) (q (w 0x1d4202bc23302a1 0x4e41a28347137e 0xc7401f8093825a 0xfe49b878702b2) (w 0x18c204ac2bb16c1 0x22bc286415995a2 0x5442d1875082fb 0xeee2d181508397)))) (q (q (q (w 0x13c4276840116ae 0x35f43c445a38942 0x198441885a28cc3 0x198e24988108cc3) (w 0x379446bc8311add 0xdac27186630982 0x198615f82b90cc2 0x24de2508c391319)) (q (w 0x111c0ce85730c41 0x1cdc1bf83ff0736 0x7ac6c58a511372 0x329c17b865f0a1a) (w 0x198c2718ddb1242 0x128461c836b184a 0xafc3308937033b 0x15ce64c87d883d7))) (q (q (w 0x20c427884010395 0x19860f58da50572 0x1f661b584df184d 0x24863c684df0f15) (w 0x30e426f8a590fdd 0x26e66278798926f 0x26fe3ba84cb0fc9 0x20c452cc9b909d9)) (q (w 0xafc0f587d90cc2 0x4e40e5876c83d7 0x4c615c81eb0262 0x13043f784e31345) (w 0x35ec41884f109da 0x13046b741cb8942 0xdac33184e31062 0x2b5c50f41cb8396))))) (q (q (q (q (w 0x186c12285770ba6 0x217c2b481dd0f22 0x1e642608785090a 0x12840f384e517e2) (w 0x1be434782050396 0x1bbc45886ed1192 0x1e642418d3683d7 0x7ac330c4e30f16)) (q (w 0x13044d141eb8942 0x34ca42fc4f109da 0x287c19382351b22 0x22bc5fa84ee95a3) (w 0x217c23d8ad1171b 0x2fd42764c258942 0x138c3c584830942 0x7ae0e581eb184a))) (q (q (w 0x10043af84df0eb9 0x120c61a45738ae6 0x20c449087510f12 0xd14096813f03d6) (w 0x7ac50781310686 0xd0c1a2812d027e 0x313c36941eb8262 0x30d63cc87890f26)) (q (w 0x138c61c897f0fcd 0x1f9e4188c3509c2 0x13b461a84e318dd 0x3240a8497f8efe) (w 0x1e1465387990eda 0x1f9c4bf86ef0efe 0x7ac52b81430466 0x4c41a28343025a)))) (q (q (q (w 0xc9c0e587d88193 0x1374551413188f6 0x13b445784e116ae 0x15a441041eb89e2) (w 0x79c3a88793090a 0x20c40f544858d1e 0x8ec0c881310fcf 0xd141a1812d0472)) (q (w 0x542064c0c9057a 0x118427280ff15f6 0x2b443ec41318ae6 0x8d409884f108f6) (w 0x248423084e48263 0x4c4122894101fe 0x28da098c1e70286 0x324098813f0202))) (q (q (w 0x198a080c343068a 0x3094098cd6f0982 0x4fc51b497f90be 0x404250897f146f) (w 0x4061a183450192 0x2c7457d80fb1b39 0x25fe1a1823502a2 0x1e2a551c4830fdd)) (q (w 0x99450f85d31ace 0x22e423d836b049a 0x50c4bf824503d6 0x13842718343068a) (w 0x28dc0f380c90202 0x3241a2810109c2 0xb944cb8d988203 0x11843be84e501fe)))))))))) (q (q (q (q (w 0xafc15c81eb0ae6 0x26e22b9c4f107ea 0x1f6427685730776 0x40415f82b90192) (w 0x4c6098885e8777 0x1dfc26085a30fc9 0x2a1c6ba457389da 0x75c0f18d8d177a)) (q (w 0x2a5c2d781511a7a 0x13bc40b805707ea 0x37946ed877f0da6 0xeec25081310ae6) (w 0x40415f82b90192 0x15e08082bf1afa 0x15a080c0ff0f19 0x2e1c3cb40579062))) (q (q (w 0x7b4080884e8777 0x1f6427886f90d1e 0x1d4465d87928203 0x22bc08084a109ca) (w 0xdac3f3410197e2 0x2b2c43e810109c6 0x8ec0c281910286 0xd141a182050472)) (q (w 0x32402b814d057a 0x28e41d740578126 0x1c05d85910972 0x38c6ab83510896) (w 0x14dc237849909ca 0x287c306851119c2 0x34bc14f89e91436 0x24e0a7827d050e)))) (q (q (w 0x24843cc8c4f1ab9 0x30d2064c0570632 0x1dfc27783f50b5e 0xe6447b87908203) (w 0x329c16c84a90342 0x1bb432e86e10f0a 0x3243bf81010df2 0x54418c81d903c2)) (w 0x15c17581e70126 0x127 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(7,846849518089030855946956030024),(8,62871522110316105037914252),(11,16309379303),(21,954875282531164297),(27,127557845844088),(28,1135012671898730652),(30,106115221553185),(31,1139511319629135919),(41,130305953980587),(43,9298028311244071501871),(65,932341341542989959),(68,113261375783055),(69,1657386792527913033),(73,343046002256329056106873837555699524427808),(74,1139547609419407541),(92,9187347846252058771629),(95,16913465473),(101,85837127803408787548905491),(103,139104932995244),(108,1121502422369714342),(116,139104395862189),(120,13651113095330943262770),(124,3062420740409147867142),(131,119859250954395),(132,3383607),(135,130307833077937),(136,1085482423054246044),(151,119853948723275),(152,871585959134056316423593746464),(153,1139547610761617589),(164,222104838832168),(170,31131758528153741401669642),(172,5132056293794258388794976958283932),(173,10847144907794660253719),(190,8855364976077250986016),(191,891425031574052344718489616454),(196,126455515504777),(206,5111781294600513068193097349193760),(207,111834567592453638510764082),(211,32038452888361113923944458),(212,4362526768),(225,8744810635517526139046),(229,9298275985030629777440),(231,33853944816845430664527933),(245,106394770366043600984932384),(248,1360178899841269774),(260,1117024664621293736),(262,794833976715857056375408820256),(265,131951059410991),(266,1842034374364004401),(271,33851841631294956146851856),(288,72846488431838485972091024),(289,4868293345967603203088656224075916),(291,1080969475564880016),(292,136903694032953),(298,36272091640008663909163026),(299,34456525915544701164929030),(310,73146948904731627220058258),(313,8855301942176215605295),(314,114859759342597481028821024),(315,12765628834750780792858),(340,36573105438660073663946796),(343,824257699600760999),(356,136352328261814),(358,136351858475181),(403,1121523865061171383),(404,869295345141883040),(414,8523265060698026549423),(421,186372858675272),(427,4722758339472834953238),(432,134704335896755),(433,133605830836307),(434,7674777890850203615367),(437,16644751449),(438,1103483076057931942),(439,128105386942614),(441,139104395591853),(443,69520909405732027682111622),(452,9187577560622870315189),(464,13023977838920902246448),(465,1630361895557636173),(466,9039854957905986379926),(469,15200693639618629533776),(476,36271648864101102147436584),(477,136347831197728),(478,132505379938449),(480,12953559227),(481,1715941832947073056),(498,7932924208295196156042),(502,869298094525022383),(508,1139516820946280621),(510,4722911482202070597687),(514,13577380167729594302541),(515,391857152744497207),(517,132505379938511),(518,563012083009781840),(519,1085495067438227601),(520,9187564032777598115985),(524,131955422773392),(525,1139544860908757149),(526,131955691233424),(532,916177787583101432530488442964),(533,34457559077345613054541842),(534,846853145309220565352855535686),(537,96768768655499),(538,9187577560622870315190),(543,1103484724587069579),(548,576496490458308640),(551,8929061902373466046630),(561,1062978716488294539),(565,119861331779735),(570,4807475826508591366795195292188810),(574,626464157735231702525732356240),(575,1058458625931436205),(578,71951240190939676678370203021707960352),(582,15772475506),(589,16644776150),(590,76171514199743970781003945),(601,66800641758581733673107611),(615,139103053766856),(621,138553297944732),(622,1585329197147226129),(633,1585333595462565920),(643,34760233285634986286137366),(645,1612380482799722566),(646,70374918848544),(659,128104850071694),(660,9298280541963685331113),(662,1121523863249158325),(663,3514715),(677,623996742093032377856596476104),(683,576519582752784426),(685,111225898279994890541080623),(690,9335174031210683580598),(695,940873120095311652823767588896),(696,37783101318056363772248104),(711,11585118278274758623261),(715,98967926202513),(722,1277985),(726,127557711626329),(729,72846488431829688939323532),(732,921139219441970303187357958226),(734,576524531696025650),(748,747786514375139103323181146126),(756,6936818041062713122950),(759,9150688575525389566132),(760,626472622208523650349258932396),(761,9298262511619103187123),(794,3539072),(805,3099395317538511470598),(806,9664208929),(807,106114953126033),(808,17531121683048928624328710),(809,224851335921670),(810,224853617901608),(811,1508763056686546982),(812,3023169),(813,2810167),(814,3547451),(815,3383424),(816,138553096527904),(817,138555109113945),(818,977399328988913830),(819,3514649),(820,3547417),(821,9335169527061367193779),(822,12886081569),(823,3547421),(824,134704336044232),(825,616566985867709920896671514656),(826,3187015),(827,213310893555784),(828,3186983),(829,846779546028261515),(830,576487143736950822),(831,11806479192865622065184),(832,16309346410),(833,1139516821147066461),(834,3350827),(835,316932297315451575566866841614),(836,13577366650333239574576),(837,2482304),(839,3547439),(840,1139544861915447469),(841,1139547611231617208),(842,1135043460169924701),(843,8855301948225745174700),(844,3449175),(845,3449143),(848,3547447),(849,3383611),(850,806214706070511642),(852,7707912406611389056432115045597244),(853,9335169514413695025309),(855,1094503917571219657),(859,3547457),(860,222656742391880),(861,136355885326525),(862,316950433453550337914185416736),(863,68725584363552),(864,224306009833544),(865,116560246251666),(866,1085496716772614289),(867,14020088508102268911676),(868,968374537145409671),(869,2842959),(870,792729752087707787),(871,3481935),(872,3514703),(873,1585329197416046624),(874,3187027),(875,3383639),(876,316947410068982056475947171862),(877,175926223011896),(878,3514711),(880,3383643),(881,3416411),(883,1589803657770450970),(884,4612172457769041354808),(885,13577366650333239771215),(890,316946806196372558170414243872),(891,309519165923766777377276010522),(894,3449191),(895,3481959),(898,3383659),(899,3416427),(900,32342381650910976496230442),(903,869298643475431581),(905,37783101309053563100954672),(906,3088753),(907,3022976),(908,8892375597952793968813),(909,1099011914909311159),(910,76473413397078220452782240),(911,3416435),(912,3449203),(913,544999334170386520),(916,837771247530205330),(918,38690090862202111517982752),(919,563016481593032760),(920,37783212016548400826384464),(921,1135035763588415581),(922,1035941177416278159),(924,576529479028670524),(925,9003105606939157643476),(928,576496490458251296),(929,62128581705807),(930,576529479565672540),(931,3440768),(932,3473536),(933,38689869442725882091987023),(934,2842752),(937,837769598330101899),(947,9298248963432396005392),(952,837755298839748666),(953,864776896603971648),(959,138548934844507),(973,66526628028476),(1004,16643735641),(1024,136354877718617),(1033,14832836817),(1034,128650578813027),(1035,136355548889177),(1036,783720353071489158),(1037,8892393620597372297385),(1038,3449209),(1039,3088705),(1040,4169450597799847788561),(1041,3383599),(1042,1657386792527921231),(1043,4464621029225822355488),(1044,38690090862199911957856288),(1045,13872496542763753201752),(1046,4722911475605000609830),(1047,576527280542253112),(1048,2891904),(1049,70374650413088),(1050,38690238310039066073366557),(1051,1080990364070625361),(1052,9664602193),(1053,16107307089),(1054,824256599686439062),(1055,1094475326778589318),(1056,111228776327857510518947887),(1057,9150666051479267770566),(1058,119311240405195),(1059,792358097817877918741038563360),(1060,576522881690370096),(1061,71334740879533037279838348),(1062,1058448728514674830),(1064,91280836198875739233411086),(1065,76473524293741835720483018),(1066,623994322211679260863409545230),(1067,1094478076094898346),(1068,96718788444595699400957984),(1069,74960485190089013101658262),(1070,3506304),(1071,871585957584250582256518365216),(1072,4464634540574997348384),(1073,911162559004888571988586995760),(1074,124523824041323385426673696),(1075,1094477525801844870),(1076,11437526296992653131814),(1077,1135043461982617785),(1078,8892366588004559020166),(1079,596758433233301074223644999712),(1080,1085496714558021771),(1081,837771247731761298),(1082,139104596893867),(1083,1139543212648366288),(1084,1139547611231568050),(1085,851266649557827642),(1086,623997044361371742119478616244),(1087,1121530463808848073),(1088,103914385932352),(1089,3514721),(1090,2892097),(1091,37782289530702285125320736),(1092,1085473625417785504),(1093,1572993),(1094,24181431311148993462222862),(1095,3121473),(1096,102814874558598),(1097,2892123),(1098,27808651491857247890653210),(1099,3416379),(1100,3121499),(1101,3099395317540793450536),(1102,1040432131049119914),(1103,13023977812529401692192),(1104,3481903),(1105,316932297315487604913977212942),(1106,931027632500442595834974445600),(1107,4722830383871055749134),(1108,64685131804301781553561614),(1109,869298093920985248),(1110,1139516820342284448),(1111,131955220938833),(1112,3416445),(1113,1121530459983323305),(1114,869293696008708268),(1115,106114953126063),(1116,869297544769192109),(1117,1139516821147631770),(1118,103366643826827),(1119,1058448728581857446),(1120,1062978718233223343),(1121,1085473625686343855),(1122,1139547611231699122),(1123,96718677547955175890878481),(1124,3383631),(1125,4169360520861242884110),(1126,136352327803005),(1127,16644571265),(1128,15637422182),(1129,1139547611231748312),(1130,2031745),(1131,9150512881256603811872),(1132,1085494517078286505),(1133,1085473625686253728),(1134,3394597262067920928800),(1135,1044962120432017583),(1136,1040432130981970062),(1137,1134992872366907451),(1138,133056611278947),(1139,932347939015483531),(1140,72846340956976084891861126),(1141,9150670557827942449320),(1142,16644964481),(1143,869297544702107818),(1144,132505715417264),(1145,3481969),(1146,1117010367009726510),(1147,129206173802669),(1148,1135039063399211180),(1149,96718788228417968880746513),(1150,121510599155912),(1151,6494024117452704669832),(1152,9298244509318241452204),(1153,1035929631336022183),(1154,4722911480553876947000),(1155,562985691509030944),(1156,102816753819802),(1157,98967926169768),(1158,8633918497494601515146),(1159,9335151499467107565724),(1160,206716307144759),(1161,138555109056627),(1162,1053944579265749130),(1163,299615645461891771489036132384),(1164,1139543212648243404),(1165,616566985867709920896671506464),(1166,623997044361407791259610415304),(1167,129207784136843),(1169,129207784038539),(1170,13577380161131920097297),(1171,1139544862318485724),(1172,1360165705768886314),(1173,9334899248403575406624),(1174,3481963),(1175,103915594293390),(1176,96218677321870),(1177,1139544860908855477),(1178,109411771653779054783848495),(1179,138548934844502),(1180,1085473625686335657),(1181,4722848418613416312911),(1182,139102986403949),(1183,11437445227251558137903),(1184,869297544769151130),(1185,8707921672962785788108),(1186,1139544860908855483),(1187,13577871088677286715472),(1188,1080994218401956011),(1189,4722911454162376327200),(1190,9298276039463032750258),(1191,136352327213111),(1192,13208386729564038815782),(1193,9150670557827942711496),(1194,136352328261805),(1195,121510196502728),(1196,13577871061738244931632),(1197,864792845495984296),(1198,9187577558973267247304),(1199,1121515066820534441),(1200,1058442130840731787),(1201,1914089222441615402),(1202,69519986937908557633470598),(1203,106115020226720),(1204,9150454358654328406176),(1205,69955552220664109067963232467118645286),(1206,1094477526070542490),(1207,869297544030929050),(1208,139104060383445),(1209,1139547611231781084),(1210,16913006721),(1211,977398780709626007),(1212,9150454358654328373421),(1213,1094477526070509718),(1214,133605831188693),(1216,1121530462063894697),(1217,136905573990569),(1218,8154384215269987958920),(1219,118209782145162),(1220,1094498968359362743),(1221,1139516820879220912),(1222,70374918914080),(1223,576511335945879578),(1224,1085489020191482032),(1225,68725584314442),(1226,130304812941480),(1228,1053937981860438171),(1229,9298244509318241820880),(1230,1121523314097201318),(1231,13356005721448725102666),(1232,1121528813870252208),(1233,1135020365459718225),(1234,1049439880529387670),(1235,130303873360038),(1236,1558314196654440474),(1237,1085497818096238760),(1238,136902151184556),(1239,576522880616620064),(1240,8966176068551893532811),(1241,869298094457921712),(1242,9335115454173991379099),(1243,3408000),(1244,16912711773),(1245,3121280),(1246,576529477686001693),(1247,1135020366264770638),(1248,569517707998579937309006938246),(1249,65893393987040003142942866),(1250,1121502422705299632),(1251,106115288719532),(1252,13023977845518509113436),(1253,73753441168057331587858579),(1254,8966176068551625236614),(1255,56221766037669437796352171),(1256,981899631557959818),(1257,576491542320398358),(1258,6174736449),(1259,70374918914128),(1260,2629760),(1261,1049444827861950624),(1262,139104932995265),(1263,109413756493959),(1264,1121523865061089449),(1265,38689795660253736032665632),(1266,8006850813222993854608),(1267,623996742240588306150480822446),(1268,8486331036855090659496),(1269,13208413754460270772294),(1270,824256049930616982),(1271,599232499111751435999570624679),(1272,950360688727310483),(1273,1121523315976634537),(1274,74962293209700666021634215),(1275,101167351849095),(1276,75264635363083714307678358),(1277,9150666051479267508390),(1278,129207784546474),(1279,1121530463808970968),(1280,869296445190471852),(1281,75264598406563314047271062),(1282,972895731106103367),(1283,623997044361407791257462669479),(1284,1121529911972389045),(1285,896342341883292443312474710090),(1286,9298276039463033012434),(1287,1695834),(1288,1049444828667314345),(1289,851278747542053002),(1290,98416425255046),(1291,1121528814205984976),(1292,11806425149669825175584),(1293,101167352135815),(1294,911224822890965294150505324558),(1295,1121530462130938039),(1296,576522881958805552),(1297,1085473625149415596),(1298,132504104632497),(1299,76473708761179823231574216),(1300,133605831123122),(1301,9335151511563212128460),(1302,1842040971433844776),(1303,38690238400125353480118301),(1304,9187573055923462799573),(1305,869291496716894365),(1306,576496490189815840),(1309,932341339932188806),(1310,9187523484988258820246),(1311,601692661014597148005957599258),(1312,134156726722611),(1313,5030639290387257434695406313685142),(1314,9298240006267967209642),(1315,76171514199766513923891408),(1316,1139540462862344379),(1317,4722929494952654798896),(1318,828762948696940713),(1319,12322888955985366491143),(1320,576529479565533244),(1321,576496490458316832),(1322,7708172398800220013494626989596701),(1323,1085473625686343836),(1324,12987642820768119324704),(1325,1139544860908806301),(1326,9298240006267967611082),(1327,869296445190447279),(1328,188022327492663),(1329,846779546095444138),(1330,76473450479738995181469900),(1331,13577600845760602898512),(1332,72542670448848202592682128),(1333,1085473625619144864),(1334,8523413693231168536710),(1335,13355924648408021327914),(1336,76473745650166570851860680),(1337,114907555790880),(1338,75264524642109967228846280),(1339,932341340938928271),(1340,316946806048744554688024018976),(1341,981870491076845706),(1342,12765628834750780817487),(1343,139103053611165),(1344,1139540462862213293),(1345,132503232192657),(1346,1058442681200779430),(1347,128104380047494),(1348,1085494518957662409),(1349,104581086502245966033936410),(1350,1085473625686147217),(1351,1121523315976626377),(1352,132506990485703),(1353,132506990485680),(1354,959381633421082768),(1355,1085495067505336465),(1356,121506840666256),(1357,869289846577012881),(1358,1139544311555875029),(1359,1139544311555645621),(1360,1504253408134668358),(1361,138552827412569),(1362,1121523315976298665),(1363,1067447680156934282),(1364,62871780364736984255660168),(1365,38690238436154701194428448),(1366,1445725855304843296),(1367,9187564022332975931565),(1368,846779546229465235),(1369,127008761258150),(1370,1139516821147566234),(1371,73450951463264434129682638),(1372,9335174003719671251113),(1373,846779546028187787),(1374,1058449279075721355),(1375,9298276039463033012307),(1376,8633923006042299809964),(1377,1085496717980688557),(1378,70729281732942006387622062),(1379,1139539910891774106),(1380,1058452027854921882),(1381,1094477526137757862),(1382,6490997537324055928353631408422944),(1383,66497856779740531735527564),(1385,139101174472872),(1386,9187564032779745624237),(1387,136903762043084),(1388,8560329705974532849870),(1389,119305602301984),(1390,9298280542513911234761),(1391,76171514204260216671240372),(1392,1139541013624946888),(1393,96718788498638895130804256),(1394,76171477315281164759933111),(1395,1139547610493149365),(1396,1139539913106481325),(1397,1139547609687875765),(1398,100066766545042),(1399,8929070911221921120426),(1400,9298280542512233455817),(1401,17531343052985563827470346),(1402,127006881423459),(1403,842273746773524627),(1404,1121530462130856117),(1406,15237492540077366697998),(1407,1139539913106366621),(1408,1121498024323219628),(1409,1121523315305275561),(1410,9335174030111171870889),(1411,1139547611231748280),(1412,1139543211641364653),(1413,76473708765689469166059693),(1414,9187523510829668032681),(1415,1121529912375042229),(1416,8966176069101918019757),(1417,1139541010403442861),(1418,73450729886136926427553966),(1419,139104597278893),(1420,16912195675),(1421,2974049),(1422,842273747646120104),(1423,14564376781),(1424,544757697290793402271590924428),(1425,1094478076094898330),(1426,1121529911972421813),(1427,626472924476854018960980017339),(1428,1139544862318100653),(1429,76473745663681218024734920),(1430,869297544769175725),(1431,73450729886136926427529384),(1432,76473745663680668939780273),(1433,869297544769167533),(1434,9335110971468507898056),(1435,9298249016208954138736),(1436,995415378108162204),(1437,93696068076206599713513494),(1438,869298094524981417),(1439,869298094524833937),(1440,1121502422705299616),(1441,36272091640008665385730100),(1442,63140926257734053179022696360545189960),(1443,1121529913046393045),(1444,1085497268072095913),(1445,1094478076094660755),(1446,4169450606598625550368),(1447,995398333932773533),(1448,9150666051479267909830),(1449,1121502422705234089),(1450,8634121186418619629703),(1451,1135026962529230864),(1452,38689795660251534928904209),(1453,12618090910408166268950),(1454,12618090910408166268998),(1455,8965964399367460831366),(1456,1139547609419415733),(1457,1139547609687883957),(1458,9187577554022981533865),(1459,8043694750228364476572),(1460,113643749955257346237980728),(1461,1139544311153000629),(1462,1139516821147631786),(1463,1121523865061171369),(1464,1058449279075877039),(1465,1139544858761240749),(1466,1135041812513890484),(1467,5111783787408689352836095596200105),(1468,6899906535768945041562),(1469,12765561280206010277917),(1470,15680781871742624333872),(1471,7121285486199533084817),(1472,846779546028163211),(1473,136351656386614),(1474,136351656190009),(1476,34712091304458121553562306083374515965369677914159),(1477,102816485294234),(1478,871585958838962488525703872544),(1479,133605831155925),(1480,792729752825897095),(1481,1085463728873414798),(1482,1058449279075868826),(1483,1094503917571219669),(1484,72846377854976078946623630),(1485,1085463729074946190),(1486,981904030141407378),(1487,1139544860908757171),(1488,8633913992245169733770),(1489,1044962122311000233),(1490,842274297670353043),(1491,1094478076094881962),(1492,8670987648019868237962),(1493,106115557032093),(1494,8117414157133615882380),(1495,8597119583838905966732),(1496,139102986313901),(1497,1049465169229701254),(1498,128107668996300),(1499,1121529913046163637),(1500,7708187197865530127494981037555792),(1501,106115557187752),(1502,103366643761299),(1503,1085497266528559277),(1504,15503081578),(1505,544755278406032920444406988938),(1506,10470162465),(1507,75264487744115471537578184),(1508,1094477526137757831),(1509,9150670557827942441133),(1510,941365585442832528),(1511,8966135548799832473746),(1512,1040432681274695830),(1513,1085495065357689003),(1514,8523413684433464967302),(1515,69823804979450584575099014),(1516,1040450824424702118),(1517,11437499272096421175334),(1518,126447528566823),(1519,1085473625619234989),(1520,76171182131347188388020378),(1521,127008760782983),(1522,6899911046515666509959),(1523,139101979648157),(1524,9335174031210079281335),(1525,1085496717980573866),(1526,1121530463204548777),(1527,13023964328121953026096),(1528,113259361722383),(1529,1099011914909556936),(1530,16913219677),(1531,12322888959833724805134),(1532,111225898279992691517685777),(1533,576486593645559822),(1534,10469515297),(1535,12886179873),(1536,1135039056150757441),(1537,846779546095444141),(1538,737369),(1539,9335169527061367193780),(1540,842272098110234792),(1541,8892118868581959295122),(1542,9335133493863080468661),(1543,102816283992218),(1544,102816283967549),(1545,1094503917638443174),(1546,102816753819818),(1547,101716571013289),(1548,76473487157030168680571050),(1549,1139547609755197624),(1550,9335169526511208620205),(1551,1139539913509134509),(1552,1139539913509036205),(1553,833262149740863630),(1555,136354072313945),(1556,544997684231471121),(1557,4868362679073686027381537489682572),(1558,1860030631871332366),(1559,1139543212648366256),(1560,12322906976431257542726),(1561,136903225057464),(1563,842268248611438731),(1564,138553096110173),(1565,1139547611231781052),(1566,9335151511563211866284),(1567,626471413208682846405227020459),(1568,842270998598623371),(1569,71032730812578761746538634),(1570,1058470170803527855),(1571,1058448729185837225),(1572,1121502421899878560),(1573,128651249983597),(1574,824254950485901447),(1576,6899893028269067485329),(1577,788210208870621318),(1578,96217066512527),(1579,851276548451647627),(1580,130307765969102),(1581,96768768532615),(1582,130304208887976),(1583,1040432681274704047),(1584,828762948562706598),(1585,1085466478122492072),(1586,132503232192687),(1587,1139540462124204220),(1588,130304678682797),(1589,1085496717980590253),(1590,9187577558973266985127),(1591,1753177),(1592,35737886392352),(1593,626472622208523650349258932401),(1594,70729023428980979902275750),(1595,1053944579802652841),(1596,111225898316026438285582384),(1597,134705611301043),(1598,1139516821147680944),(1599,9298240006267967250602),(1600,1121528814205984944),(1601,968375087236792467),(1602,1040432681274720431),(1603,8523238036351483216022),(1604,119307146248326),(1605,106115557187617),(1606,113256610586695),(1607,9298280542513306992820),(1608,136901614297260),(1609,9334894775044209442970),(1610,75264635255001721230229672),(1611,846779546028318867),(1613,8486430115490425069607),(1614,828762948898177171),(1615,66526628151328),(1616,1139544861982597307),(1617,544755279439118145865691332752),(1618,66526359715872),(1619,85768014356507),(1620,193522167414864),(1621,1139516820946329760),(1622,28455182449),(1623,96718788444595699669393440),(1624,1135039063398908045),(1625,1139540460647669941),(1626,869298093920878737),(1627,56826413437437686773571754),(1628,1099011913835569335),(1630,1067480117562171565),(1631,8744693534779314937998),(1632,9150666051479267508263),(1633,792729753027199111),(1634,222659493994568),(1635,175929981149244),(1636,4612104892779514535976),(1637,6863017558368784269427),(1638,842259452384067718),(1639,34457559077345613054541851),(1640,1094495120135913672),(1641,13208337187768711438383),(1642,139100906021032),(1643,1058442681200525451),(1644,563012083009732650),(1645,12987070839973459787793),(1646,6936818046012461826195),(1647,1117010363922743328),(1648,1121530463808970936),(1649,623997044324487282614945054891),(1650,1085497266797142192),(1651,576511335140163601),(1652,1121529912375124149),(1653,1085473625216540847),(1654,9335137998015349260457),(1655,9335137972173134995613),(1656,8523413689380864647334),(1657,9335137989216370557101),(1658,1049465169229701263),(1659,1558295504352665629),(1660,1139547611231649980),(1661,9335137971074227364009),(1662,576510785451458589),(1663,864792845495935144),(1664,1085489020795486384),(1665,111225898334040836727963696),(1666,12987084355170455904329),(1667,1121502422705283232),(1668,9187347846801076322464),(1669,14020102025498824761404),(1670,1139543212782420168),(1671,9335174031210683621558),(1672,9003105606937009897652),(1673,1139543212648169648),(1674,1085497266528444561),(1675,1062978718233125037),(1676,129206173704365),(1677,623997044361407791257462661287),(1678,941366133386502310),(1679,139104060121269),(1680,1139543212715114672),(1681,9335174031207529119901),(1682,626472924366146514227314466984),(1683,7627107077052457967525339045756980),(1684,1085494517279621265),(1685,508942496047685664),(1686,76473745650166568704188588),(1687,103916131229862),(1688,1085497264984948905),(1690,828762948562706567),(1691,119855156756512),(1692,9298262516566905512115),(1693,1085481872895901865),(1694,130304678666394),(1695,932341891634348167),(1696,75264229273503114548084790),(1697,3288653839),(1698,113809117888528),(1699,1121528812326486185),(1700,932341341543014539),(1701,66497856824778177679360139),(1702,1058458625931321514),(1703,76171514199739022173347985),(1704,9187573052623585460403),(1705,1121528813870096557),(1706,871575681714711798665026207761),(1707,1121530462466654392),(1708,1121524414548639913),(1709,842269349196734606),(1710,70374918905888),(1711,824254950418817166),(1712,76473745663672971553325268),(1713,1121530462130831532),(1714,9335174031209408135340),(1716,9334894773395344654475),(1717,1121528814205477009),(1718,316936528740341710701602275345),(1719,106394622638968623977955360),(1720,6490995067489639504846907622416416),(1721,981870491076804751),(1723,316946805606018193319367401504),(1726,138555109793824),(1727,139104932995217),(1728,1085497268139008167),(1729,76473450479727997246324880),(1730,9150404786065225777184),(1731,1121528813870317752),(1732,73450877464594764864536748),(1734,119857237680263),(1735,6899861494274374975636),(1736,134702188298408),(1737,119859250946183),(1738,626472923480504640305651679401),(1739,38219726978965011892785803203463151766),(1741,9335174031210683146397),(1742,6936818046012461826194),(1743,623997043402050974995499638963),(1744,76473229028716674622398602),(1745,127008761127081),(1746,737358),(1747,1121529912375050421),(1748,103916399558813),(1749,8855491110951476633678),(1750,927827290380312609),(1751,41875144472763757057525538908229812372),(1752,8707921672960839467182),(1753,9003105606937009922230),(1754,76473524271219437389439146),(1755,1058470169930997930),(1756,1121529913448792245),(1757,73450914529229594131062918),(1758,9187573050975391776947),(1759,37783212016547851070570576),(1760,128105185681579),(1761,108203104088588605979025455),(1762,9664340047),(1763,869298644482162856),(1764,576527280542244920),(1765,9335151511563211907253),(1766,15975961310911032246286),(1767,16913399937),(1768,968389381894357081),(1769,1080963428250927248),(1770,7464521001582445145525462170468369),(1771,9335147007963584495797),(1772,869297544030847121),(1773,136353266999374),(1774,1085473625686343853),(1775,9335174031759029797048),(1777,131954281152545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2047224,get4 s2047224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2047224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b2064c7d914b1 0x20c4064877f033a 0x40602b83150193 0x4040a883190191) (w 0x287a049c0570126 0x337c2708c3915b6 0x15c18a82871872 0x40604984e109c6)) (q (w 0x9520cecc6f09d9 0x2dec2c780cb088a 0x1e143b6861f14aa 0x197437088b10f32) (w 0x1be437686ef0cde 0xc6461c8a0f033a 0xbac14685f702a2 0x24c27084e300ae))) (q (q (w 0x2eec0498d7d0202 0x2eac064409380ae 0x24c15c82bf1b8e 0x2eac2d2409380ae) (w 0x351a049c0570126 0x4fc62440c98476 0xfd406440cb8472 0x1212064c4f103d6)) (q (w 0x1bb4464849d0426 0xaf40a580c90df2 0x24c0658057060e 0x11bc4d240c9980a) (w 0x40615e8a1f0c1a 0x1bbc4588d0b0f31 0xc9c29f8b8c833b 0x174c0ce885f08f6)))) (q (q (q (w 0x32425084e50202 0x15c04982eb0196 0x8e409f83488193 0x1e5c2008ca48203) (w 0xaf408087510f12 0x72c06487d90126 0x24c15e81010192 0x32427086608193)) (q (w 0x644565887c8193 0x67615e814d030a 0x3240e5c3c10655 0x15c049814b029a) (w 0x376c1ff881680af 0x20c4064c4ed09de 0x95609c875083d7 0x15c146c5a50202))) (q (q (w 0x222202bc093057a 0x1cc3af4093857a 0x34bc22742d98fb6 0x1f946d58620864f) (w 0xfc02b87868657 0x49c22d80d4807f 0xc7459f40578242 0x2e3c2a184988243)) (q (w 0x2c2a093cb070d26 0xc145884445829e 0x15ce00c897a890b 0x4a22c7c2390285) (w 0x168e18c834303b6 0x2d5c3fd8c271aa9 0x135a098cd6f0262 0x1740944661879a))))) (q (q (q (q (w 0x4fc54d466f8632 0x1dfe12c8ac48efb 0x15241a7839115bd 0xafc4f4825910fa) (w 0xaf40a68b768fcf 0x1bb42008c2c909f 0x222618d8ddc90bf 0x1a42490cb731879)) (q (w 0x177c63646918636 0x27a40c2834292ff 0x1dc43de4997853a 0xa840c28b1c8ee3) (w 0xeaa4d2cc7d053e 0x1c8c3a1865f0c2a 0x24021d5c3ff0a4a 0x52c11d86158a6a))) (q (q (w 0x28e665382d6946f 0x295609c877d0ea1 0x91252cc32f007d 0x27bc227424583ba) (w 0x15ac63c444f93d2 0x1d8e3b587630eca 0x202c4028b3701e1 0x1d96204868881e3)) (q (w 0x223b5c56b0e89 0x20dc344480b837a 0x27be24187ea906f 0x2a6e3a784090ef5) (w 0x32fa3bbc4830eed 0x16262c58589079e 0x284053838f005d 0xe3e18c88da814f)))) (q (q (q (w 0x2a9a46dc197150d 0x78c6584a8783c6 0x9ce0f38272954f 0x3032562c0fd186d) (w 0x14e45864ad18506 0x11164ee844495bf 0x2ac251ec2bb1479 0x191c42c4ab1817a)) (q (w 0x101631c840490b3 0x341257dc63f18f1 0x2b146d04b0b8c82 0x213e4ee884e961b) (w 0x36524e5c2691395 0x52c6a74b3f8582 0x20a6320882896e7 0x29425acc64516b1))) (q (q (w 0x19246bb4a518c76 0x20d631d883496ef 0xb9a43ec2bf10f9 0x277424e44b38966) (w 0x2dee3208bb8893b 0x342a106c6450419 0xe2c5784b878c76 0x278e32289e295e3)) (q (w 0x2cfa2adc6470ab5 0x190c4a54b3f829a 0x292e31c8a4a9297 0x1bd2208c2370821) (w 0x4dc41a46f58c8e 0x2e361908cee906b 0xf7a5c4c63d1711 0xd3c54a4bb98802)))))) (q (q (q (q (q (w 0x203407887fe952b 0x2eee2928b5881e3 0x301618b8dd31365 0x1d5c3dd80731771) (w 0x30960e881c0981b 0x2692616c2b91955 0x32343c74c359402 0xc0c0ce8150986f)) (q (w 0x64443e419d83b2 0x3cc37b4c4f829a 0x215c48583468def 0x20aa63ccc2d0612) (w 0x22fa38acafb0e2a 0x98c004482b82ba 0x2bee0b589fa917f 0x542646cc5f0f01))) (q (q (w 0x24c3c0822f12ce 0x89c110870e9933 0x542387c349068a 0xae415e8a5f1466) (w 0xc64455470f8e1e 0x28ce292878e9157 0x99427e877f1299 0x1b542eb842894bf)) (q (w 0xd0a0a4c6770292 0x1b5618c84298442 0x1d443c4840310a9 0x100e5f887910426) (w 0x1db43c684c50ded 0x1e643c987850f22 0x100e20187928def 0x215615e822718bd)))) (q (q (q (w 0x1e4c3cb87230f1d 0x293652689e88e47 0x7f2655c69102a1 0x2eec3a84c7598ea) (w 0x224c13b4bbb8f2e 0x3ce07984c30da6 0xd1463982bd18f1 0x31ce6168309068e)) (q (w 0xb8a641c2631905 0x32c658e829d03e6 0x1d8e29289250ec5 0x1d8c40188370ff9) (w 0x1ff60ae84328ec7 0x245a401c07919ad 0x4ec3c34837856e 0x249609d87b8922f))) (q (q (w 0x2596132896512f5 0x2e1a65dcd370f31 0x324a1e1c4c10786 0x1b6265fc2e70622) (w 0x308c5654cd78986 0xc44024815102ba 0x6dc42b82e9061a 0x6c46494c2384ca)) (q (w 0x15a43194c93997e 0x66c17586868c67 0xb92343c2e905ca 0x10bc2e64cbf917e) (w 0x1dce3b987cc99df 0x15ba682c313197d 0x1cdc48382f10982 0x1174094456f8cbe))))) (q (q (q (q (w 0x23ee4ec88fa9a17 0x1e624ecc0791725 0x289c1a94b938d7e 0x1ff611587fc944f) (w 0x8ac699c15d03f9 0x2f2e2bc8bca9a9f 0x2b3632f86ad1599 0x27c25c0cb81197d)) (q (w 0xa045cf49f1818a 0x15040158396973f 0x32fe0a38ca28057 0x355606080c30ba1) (w 0x359e3c882770f11 0x135a6b7c78d17ea 0x112c1a94d7592fa 0xd8e12683629aef))) (q (q (w 0x302241bc8370f25 0x35e61008203031a 0x33ba6bdc0ff0251 0x10dc2e84d7d8bca) (w 0xa826cac2671b17 0x8442cd4d9992aa 0x371e06d878a9b43 0x30460cd8c110c39)) (q (w 0x25f4506895714b9 0xf1c1e8855e9bbb 0x37960ed806a9bc3 0x183c4c1895b0b95) (w 0x2b662988ad892b7 0xd126f3c15317b5 0x253c3d54de9935a 0x18fc31b880e9bd7)))) (q (q (q (w 0x37be0e185ae9bdb 0x37c631b86391019 0x1e343c4893b0f21 0x37d620f893a9be7) (w 0x1e6a6fbc41f1be5 0x2a543304df985e2 0x376c09c898c9bf7 0x37e43cb475b8eb6)) (q (w 0x22bc64f4df98f0e 0xc546834807900e 0x37fe37082769bfb 0x225233fc67f0f0d) (w 0x1b1a700c39b194e 0x1cdc2aa827705a6 0x217432f892d0a5e 0xe6c2b58639195a))) (q (q (w 0x380e31d84ec85a7 0x2ee4527806f0001 0x1a9451f406f8802 0x28fe15b87e28d4b) (w 0x135a527c1a11c01 0x35b2700c34d069e 0x13ba702c75f0342 0x217e200807310be)) (q (w 0x2fea703c205120d 0x1f441f4bfb82ae 0x13ec1e88d749c13 0x9d45a14d75956e) (w 0x22c422383f707f6 0x294435f850d0d6e 0x26aa223c635136e 0x26ae2d885af0a7e))))))) (q (q (q (q (q (q (w 0x1e246fc85f7088d 0x25d417885b50976 0x26425a1c787122e 0x2d0c3c64991879a) (w 0x35bc07a842a9687 0x1b8c221848f07ee 0x26dc6f986bf0a1a 0x1e5c2da84bb0f12)) (q (w 0x2a3654682548887 0x4b426d8a371756 0x37cc4be8abe9bf3 0x110c6fc8abf89fa) (w 0x28c433044438976 0x26b46d34661948e 0x2644518c235144a 0x198427e897d09ae))) (q (q (w 0x18ec5a184610886 0xf341e889528887 0x382e0968a8c9bf3 0x8ec2b489db0b55) (w 0x382c1758bab0c42 0x26dc45883bb025a 0x276e5a184db0976 0x26b44d5877d1529)) (q (w 0x135c22c860f0586 0x136c4ed8a311322 0x259a221c4431686 0x369c0a84967847e) (w 0x264411d82350682 0x28c66fe815093b7 0x2702221c63b0885 0x16ca5a1c005017a)))) (q (q (q (w 0xf441e6823f027e 0x110c3c645b387a6 0x2eae29f89e08887 0x287c3078b4310e5) (w 0x21ce22684590b9a 0xcaa221c4430f31 0x1f42195c7c905e2 0x1e426d3c7d305a6)) (q (w 0x378a6fec79305a6 0xb4c3c94e0d8ad6 0x12ec6fe878885a7 0x1032707c4431bfb) (w 0xffc3a1876b0bf2 0x10363fa87f90fe6 0x37c425d8e0f0fb6 0x110c3c945f98886))) (q (q (w 0x384617887869c1f 0x1d0a709c43704d5 0xd7c3294e159002 0x101427a86c113d6) (w 0x2c2c2928ddd0912 0x3d43c787890756 0x217444184bb01ee 0x1d1c37e865f0e22)) (q (w 0x12242b840f59be2 0x167c30b817b0e46 0x14241ed83590b32 0x1e2470a852513d6) (w 0xbcc1cc8a5d09ea 0x1e4c07a86a50952 0x26dc3718e010976 0x1d1c37e865f0e22))))) (q (q (q (q (w 0x110c6f885f91aea 0x111a07ac78d0f2e 0x18842da88051c1a 0x15ba07bc9b71162) (w 0x369c17880f70276 0x12ec4db88b10656 0x35d407a85f70886 0x174c708861e81ef)) (q (w 0x26dc4588e0112ba 0x3d422184bb01ee 0x1bac1aa8af481ef 0x1c144798c310aa2) (w 0xffc39b873d1192 0xcae1cd86c70ad6 0x1f4a1acc0bd0e51 0x3dc1d5c6390c7a))) (q (q (w 0xf4c5d740f78886 0x143c2e443db879a 0x8cc00844058c16 0x100e168840302a2) (w 0x186c2b7cc4b0f25 0x22bc27786ef1162 0x1e022fcc12d027e 0x100e0a888ab0806)) (q (w 0x185e2218d751bf9 0x17242e582c31c25 0x1e0a329ca1f0c1e 0x1e3c10988a714b2) (w 0x3122391cbf10d4b 0x100c394c2c512be 0x100e4ae85d30bf2 0x5f6096813f02f9)))) (q (q (q (w 0x54418c8d19068d 0xf1c201817d0e52 0xd4c2f183cd07a6 0x136c700895d10e6) (w 0x110c16884bb0c2e 0x383a07ac0f501ee 0x1e643c680f50c72 0x3de6f6881081eb)) (q (w 0x1e420bec2a50db5 0x245c4c6440394fa 0x11ec25d89750887 0xb4c40245f981ea) (w 0x9544c642d38e86 0x1e2416984bb0b66 0x135c26d847b0976 0x3d43c6863b08a6))) (q (q (w 0x1d0c3c942d38bf2 0x185e1cd899e8bf3 0x19fa36dc5f90f11 0x245c27686f90d6e) (w 0x11ec25d8d01040a 0x25d43c485f91026 0x19fe07a847b0976 0x7b434688831c05)) (q (w 0x814117878117e2 0x12ec2d98d0104aa 0x66c33f86db08f6 0x23f41e882d30ac6) (w 0x136c70084d71026 0x3d4229847b0976 0xb4e6fa8a0c81eb 0x1dd207ac0f50f31)))))) (q (q (q (q (q (w 0x1e5a33fc7db19ee 0x1cf64c6868d8926 0x1dd64db86e31acd 0x8dc3a84873994e) (w 0x27ae2ba8a9292bf 0x13ec1e88a9d09b1 0xd3459c4a5d956e 0x1e241ff879294fb)) (q (w 0xbac12686e6956f 0xfd46338d7d09de 0x15d46fc895309b2 0x1432373ca7d0976) (w 0x329c3738af5956e 0x1b9e07a8a5d0976 0x54239ec8cf0e79 0x12ec39e4b398bce))) (q (q (w 0xa0c163473d922e 0x19243e94baf921e 0xd6443c4c318c8a 0x11345d7435988e6) (w 0x2ebe6d9850f08f2 0x1f32202c40508f1 0x1b8419b867f0806 0x13bc37c86ed0d6e)) (q (w 0xc8c0ec83db115e 0x113426c890f05d6 0x2c3c0a28405083e 0x12ec2988c31175e) (w 0xa942ef89830c16 0x2ffc168869306b2 0x5440ec899087b7 0x172c26c890f04f6)))) (q (q (q (w 0xf6c27e895d153a 0x177c4c1869314fa 0x216432c884087b7 0xfc3c989170807) (w 0x7f42b487811862 0xc8443a862d1242 0x36cc14b827b02a2 0x14f429b84fd0b96)) (q (w 0x260c16883db14fe 0x182c2918693054a 0xf6e07a873d0bbe 0x23dc1e389571b2d) (w 0x15d461d8d1f02a2 0x1a4c53e8a5d12ba 0x2bd233fc5df1306 0x29fc29e89171862))) (q (q (w 0x182c1ac83db0cfe 0x12ec39e85df0d26 0x1e321edc0f505a2 0x309c3a1467f90e6) (w 0x235433f473d8fea 0x2d0c135467f8976 0x319c2268d7d062e 0x15d46fc895309b2)) (q (w 0xf6c168867f14ba 0x21ca33fca7d01ea 0x1b9a420c78d11da 0x12ec42088ed0b4a) (w 0x19fe33f878d0dcf 0x179c6758df70b99 0x230c5c68cfb02a2 0x19fc18e84bb045e))))) (q (q (q (q (w 0x210616880f507b6 0x2f45a486230b99 0x147c00f80e102e2 0x21ce299836708f2) (w 0x188c05e8a9108f1 0x13f42e48bcf0ba2 0x21046fb8a7f10e6 0x19fc1ed80f50976)) (q (w 0x952420c8d505a2 0x324439c12d196a 0xc7432f86ed11da 0x2bf4376495791da) (w 0x201c4578bf10eb6 0x25a4096813f0192 0x375c47689570f02 0x1cf43ed4807863a))) (q (q (w 0x19fc25d8841100e 0x2ce239ec0f507b6 0x27ac316823b046a 0x256468f48078aea) (w 0xd1c1a28969040a 0x17e409684e7102e 0x1bb438887890192 0x201c25d88ed0cbe)) (q (w 0x1cf407a831d14fe 0x37ba273c3db0cfe 0x2b4c0a889a718ce 0x25f427e885502d6) (w 0x8bc4c5899109b2 0x235452c467f94fa 0xb4433f87810e7b 0x13cc3cb467f81ea)))) (q (q (q (w 0x2962420c88309e7 0x1a9c51c87f90c82 0x4b463087811082 0x30bc04982bd0316) (w 0x8fc1758ad3049a 0xfd454a8c671afa 0x37e42ba895309b2 0x3d425d867f14ba)) (q (w 0xfc3c0467f94fa 0x139c33f86e68d4f 0x54233fc78d07b6 0x24e4117898b171a) (w 0x29643c046e7863a 0x19fc27386e71083 0x1b9e46a80f507b6 0x201e18e880714fd))) (q (q (w 0xf6c33f84bb12ad 0xcbc35380f50dce 0x1b9c47684e707b6 0x11341ac847889cf) (w 0xf4429b850f06a6 0x2b4c3488c3b09fa 0x260c32982c302a2 0x139c2ef86930c16)) (q (w 0xd6607a82d107b6 0x127a1edcdad0f91 0x139e1ac845314fa 0x143e53e8a5d1bf1) (w 0x110a329c9d50f91 0xd64467847b0976 0x1f4c09b877a8887 0x19fe4c683db0e86)))))))) (q (q (q (q (q (q (q (w 0x2632353cb850675 0xc7423d84bb1c16 0x3d4273835911aa 0x11ec25d86db0886) (w 0xffc6f1444386b2 0x30c427684e907b6 0x28e452084a687b7 0x1b8437c865d194e)) (q (w 0x285c1ed44e78dda 0x11a42e484e709fa 0x13641e883cd08f6 0x177c229890f05d6) (w 0x12ec07a83590886 0x5445b284fc89d3 0x372c18d84690b92 0x114c48784e913ba))) (q (q (w 0xd6422180f50bbe 0x125c07a8a7f0f1a 0x1732274c3590886 0x54413e86e788d2) (w 0x177c43b853f11ee 0x1dec27383da8ef7 0xf6e17585df08f6 0x16942738ab709d5)) (q (w 0x177c23d83db13ba 0xf341e3878d05d6 0x177c229890f09b2 0x110c25d80f509d2) (w 0x110c24b8a7f06b2 0x1f5a07ac0f506b2 0xd6646688110c86 0x24ec38385d31415)))) (q (q (q (w 0xf6e1cd89b70ed6 0x3da221c0f50f09 0xf6c3c440f79be2 0x13a63cc87910f26) (w 0x36ac3f086390c35 0x186e31c879289d7 0x30223b5c39b10bd 0x2d3c173877b84be)) (q (w 0x1e1442ac1130236 0x217e6fd899b0a6a 0x2d7a30ac14b0c29 0x376c32948cd9576) (w 0xd403880f88ca7 0x1b841ef84a504ee 0x100427786ed1192 0x12963a880718736))) (q (q (w 0x1dec17249578f22 0x1224667477b85ce 0x25663cb8df31ade 0x1d62505c16d1721) (w 0x1dae3e487d10ed6 0x198652388130cc1 0x2562520c8671219 0xfec4c689b70dc6)) (q (w 0x28124acc50d07ee 0xe6c49d83e3083e 0x11844ac8652940b 0x291e25d89750b6a) (w 0x5bc548c0df12f5 0x2c8c0278ccc95a7 0x19845234afd90ae 0xd6455f4a47922e))))) (q (q (q (q (w 0x1c255fc4bb148e 0x26441188757027a 0x1f1c3dc863d09ae 0x3d425d87bb0f82) (w 0x13f44be84db021a 0x31944c84071948e 0x25f40388bb709ae 0x1c655f8a4709fa)) (q (w 0x2d14223848b039d 0x24ec458837f1012 0x4f64db898d0a1a 0x73e3e481a90f59) (w 0x2d0c541814700ad 0xbac13b85d101de 0x1d04371847b083e 0x16d44db898d027a))) (q (q (w 0x8144ba84fd0b26 0x1e1c10281cf0f22 0x2edc2fb84bb0b5e 0xf441e683b51c02) (w 0x2afc22184d707a6 0x291c27e897d09b6 0x11ac501413d922e 0x2cbc303899a839f)) (q (w 0x262438d81cf1756 0x135c1e6813d04ca 0x25f455f80710886 0x1c63c68a4709fa) (w 0x5443be885f1155 0x173427e8ceb146e 0x135c226845912fa 0x4f607a822f1322)))) (q (q (q (w 0x10ac27a856d0aa1 0x264426b844112fa 0x2c2c60680af047e 0x1c1c37686cf04ee) (w 0x26dc32f87490dc6 0x16d425d84611326 0x136c038813d0f02 0x18dc3dd87c10736)) (q (w 0x3d43e280f50f8e 0x2b0412f8150839f 0x44c59182cc8857 0x10ac11a838f165a) (w 0x129a223c307146e 0x1d2437188a110a2 0x8fc3c08bf1136e 0xf341e885af040a))) (q (q (w 0x283420f80bf09ae 0xc1c22384fd12fa 0x1c409e84bb039e 0x9544ab413d89b6) (w 0x1e622b6c789039f 0x12ec2b688518c76 0x25f426b85b3021a 0x4f407a866109fa)) (q (w 0xd1a09ec07109b6 0x28dc223822f10aa 0x264426b4447860e 0xb64453456d845e) (w 0xf442d78205047e 0x297c3d784d7079a 0x1fc44be856d0f3e 0x1fe431b844709fa)))))) (q (q (q (q (q (w 0x3d409e87bd0ff6 0x339a16cc4db00e2 0x18ec2d9875f0272 0x198427e897d09ae) (w 0x4f43ed87fb05b2 0x1c626d84bb00e2 0x1c4439b8b7b0dd5 0x15ac38587051106)) (q (w 0x2e14451413d87fe 0x2aec66688cc85b3 0x194c48b8958888f 0x15b623083590b6a) (w 0x5942d9c47312f5 0x12ec2b646619972 0x1b4c19986888adb 0x1c2c38288830e22))) (q (q (w 0x37fc388433387fe 0x8540d286890076 0x155427c86fb0d0a 0xbfc17d8333133e) (w 0xe6c195856b07fe 0x1f043e387b90f86 0x1bae0f385030f76 0xbfc10c839f15e5)) (q (w 0xcdc19d899f0aa6 0x1adc38288b104ea 0x13b437c86ed0dde 0x1f843d6813b0556) (w 0x1f943e487df1b56 0x302410142ff92ea 0x11e428f80190a72 0x221cfc37102da)))) (q (q (q (w 0x305c23b81b7018e 0x260c308851f0b86 0xc3c0a881610a72 0xe7c2238115023a) (w 0x36ac2a940c7964a 0x1e4208ec7e50fbe 0x1b94496811d0e12 0xb8c077819b094e)) (q (w 0x260c6d484f505ca 0x31c20f85c70b82 0x19b44ab40c78976 0x6ac0f28223073f) (w 0x5b45aa853902a2 0x26722a9c10d088e 0x154c17f46e582c2 0x54418781ab10ae))) (q (q (w 0xf441e98b250dca 0x11ec56b846908da 0x79c4ba84f5018e 0x31e25d85b50dd6) (w 0xbfe1b8816d0a41 0x111c1878aa502a1 0x1bac0638bb705fe 0x1c407a85b50976)) (q (w 0x1c4a063c4db0ada 0x185c10883ff0666 0x1f1c3dc87c30f02 0x2862199c7bb0f82) (w 0x1f843d6813b155a 0x286440245538f92 0x185e53787d10f62 0x1be437686b70e0a))))) (q (q (q (q (w 0x15c0cd812d09da 0x25d400480fd05ce 0x1bd2375c47b09ea 0x28c1cf47098ade) (w 0x43425d8113073f 0x260c67f860e8e17 0x1bac23d85528e27 0x171c2e18045080a)) (q (w 0xb9c00480e104be 0x2bf44488b4b05ca 0xf4c1cf46eb92ea 0x170c26b8b4f079a) (w 0x14e4163860f08b2 0x4c00c801f0a3e 0x25d40868b2508f2 0xccc569878906e2))) (q (q (w 0xe7e25d80f509ea 0x171c2e087131581 0x13d41998ad3073e 0x185a1cfc4bb01ea) (w 0x359c07782e70336 0x1bb435b86e10e0a 0x154c48b84ed0df2 0x1bac569839f08f6)) (q (w 0x13d419989750f02 0x1c426d856d018e 0x1daa1cfc4bb01ea 0xa7230bcbf10d0e) (w 0x1a1e1328c9102ca 0x23fc48b82730c2d 0x1a5c0c9890d05d2 0x25d44c186110b86)))) (q (q (q (w 0x13d419987810a72 0x202230bc4bb01ea 0x66c2e98a6f1556 0x1bb438282e90b9a) (w 0x32bc40746e189da 0x61c30646eb8fae 0x245c370851f0b86 0x11ec2a9846908da)) (q (w 0x45417589750c2e 0x1a1c3c085390236 0xe7c187830b02a2 0x1c426d84f50666) (w 0x31c2b684bb01ea 0x15ac49286f4822b 0x1f1c3dc87c30f02 0x278a199c7bb0f82))) (q (q (w 0x227c3b5439f8422 0x2b140a8461789de 0x1bd64488a408dc3 0x11e42e2870b1219) (w 0x1e244ad801f002a 0xdc45698be30a42 0x1bd425d833312ea 0xf4c1e68adf0dc2)) (q (w 0x1bd625d8333176e 0x154e3c085f90aa5 0x1c2e4ba8afd08f6 0x12ec3858ad30aa5) (w 0x1f422a9c47b12ea 0x1bac3c98caf0d8e 0x1be437786b71162 0x25d43c0891709da))))))) (q (q (q (q (q (q (w 0x1bd42a982eb08f6 0x4544be84d70666 0x3d425d856d018e 0x31e3c6807109b6) (w 0x1f043e383db0f85 0x25a208ac0f70f76 0xc1c1a288911212 0x2401981a48667)) (q (w 0xbfc37d84370d0a 0x13e40e4897d141a 0x4f44cf855509ea 0x1f141cd856b0656) (w 0x1eec3e087c70f86 0x79c28185b50976 0x15341138a10827b 0x111c1b8816d0a3e))) (q (q (w 0x1d6a09ec13d060e 0x2bf4199813f039e 0x45418380f7021a 0x31c25d80f500e2) (w 0xb3421541a589b6 0x7261a38345031a 0xb9c0e082cd1281 0xc56981c90226)) (q (w 0x4f408a8307034a 0x136c07a84bb1c02 0x1fea08ac0c700e2 0x3dc08a87db081a) (w 0x73a08ac0710976 0x4f608684bb027e 0xb0c6e7864f039d 0x373c09e8347068a)))) (q (q (q (w 0xc1c08684bb0f12 0x4543c68785027b 0x1c426d80f5018e 0x3dc25d8df2818f) (w 0x13f44be8a0d083e 0xf6a063c071018e 0x18e43dd87c10976 0x1f5a08ac7c70f86)) (q (w 0x1c427483ab1802 0x44c1a341a58976 0x45409e81a48393 0x31c03884db01ea) (w 0xbac53140718f1a 0x2302063c337040a 0x16c208ac3d1078e 0x245d980791bf6))) (q (q (w 0x8ac0fe81ff02be 0x314209ecbcb02a2 0x1e3c336852514ce 0x220c3c483ff0da6) (w 0xd6432f871110ba 0x298a0afc7930f2e 0x4f40af88b7060e 0x32e42e6825f04d2)) (q (w 0x45426b844d08b2 0x136c25d81b91aea 0x25aa09ec44300e2 0x2f74147415f855a) (w 0x27520d2c7470d36 0x6965c281a51706 0x1f3c3d58deb127d 0x6963a3869b034a))))) (q (q (q (q (w 0x113422c85cd049a 0x12ec3c08df909ae 0x35d405f8e01027a 0x15644a9433380e2) (w 0x44c09f82e71bf6 0x25f42e6825f12d2 0x37e426b844d08b2 0x110c26d8333060e)) (q (w 0xcce0388d751c02 0x2c058839d04ad 0x3bc44884a70952 0x16d417582fb05ca) (w 0x8446f1400b849a 0x2e140058335066e 0x1b8c35687990f0e 0x26dc32f8653034a))) (q (q (w 0x3d425d8781017e 0x35d409e844309b6 0x7b2005c33300e2 0x4b406440b197e2) (w 0x3bc1428a8a84af 0x2d3c1728969068a 0x25a21acc3070976 0x220c1ac825f04ae)) (q (w 0x12ec4db885d0dc6 0x136c199800b060e 0x32e2005c0bf0886 0x32212bc44d08b2) (w 0x19b45f88dcd0df2 0x25ec0a9801b0486 0x37e423f847312ca 0x136c25d8b4f0f02)))) (q (q (q (w 0xf4c1e680bf1c02 0x279c65c84d7078e 0x9940388d7504ae 0x12144e38d9c8667) (w 0x32e421b8333060e 0x2c132825713ce 0x136c221813d1aea 0x84433e400b80e2)) (q (w 0x1eca09ec7e11936 0x2dda199c7ff02ae 0x363a1acc13b0556 0x9a442a81511816) (w 0x116459285cd1306 0x135c56b844d08b6 0x6a21cec1b9022a 0x32521d5c991040a))) (q (q (w 0x113422c8b251306 0x1e1c1d5878287b7 0x5421d5c3db09ae 0xf4459282411ad6) (w 0x2b5c409846908fe 0x136c1ce83ab11fa 0x1c400587851c02 0x2b5c5e3424181ea)) (q (w 0x278a1cece0109ae 0x4ec1088b770492 0x9263c487870f26 0x92409e847b0bf1) (w 0x158c3c0819b0f0e 0xe741e883c7022a 0x12ec4ba87850482 0x1c46ba800b01ea)))))) (q (q (q (q (q (w 0x276c11d8d08827b 0x9061e3899108fe 0x9265648113071d 0x113422c8b251ac5) (w 0x288a120c24109ae 0x204c2348d01164a 0x90618382490482 0x31ec0a88b4f0e51)) (q (w 0x1b6c23d895d0bc6 0xf441e3855f08fe 0x4f42218241073a 0x380400584db0976) (w 0x202a09ec0711aea 0x11fc6488bc91906 0x135c1e883c70ac6 0x1c4005844304ae))) (q (q (w 0x252a005c78d027a 0x1942038c991040a 0xbf40f4800d006a 0x21a45028a6f04ee) (w 0x1b8c06b80ad066e 0x1adc35086cf125a 0x1d244db894b13a6 0x1e44156893b0c6a)) (q (w 0x35f422984f5049a 0x12ec03884d912fa 0x3d43c387970eda 0x1e240058bff119e) (w 0x1004541875e801b 0x220c69384ef04e2 0x1ac435a8725103a 0x123c244833b0d72)))) (q (q (q (w 0x16a443782050a46 0xed41e683d11322 0x309c27640358976 0x349a038c6b51106) (w 0x1bc4247881d0a56 0xfd42ed84ef1052 0x19542d887030e4e 0x2ca40a881790a6a)) (q (w 0x81417582fd05f2 0x97c038833b066e 0x136422084591afa 0x1fe43e682ad006a) (w 0x2ffc3c4800d0ef2 0x184c2da84bb0b26 0x140c46784430016 0x233c5ff8af4801b))) (q (q (w 0x1e0c25d800d006b 0xf3453e8a26801b 0x3427e8a9d09b2 0x3625d80350016) (w 0x2dda01aca5d0015 0x1340504071855a 0x5140cb83ad008e 0x54416e8c2f0ac6)) (q (w 0xc341888d7d1506 0x254c63384d9152a 0x2c53e85750a1e 0x31e063833a815b) (w 0x35c426873508f1 0x424434829102a6 0x6e415680c70d5a 0x35f4229824d0f2e))))) (q (q (q (q (w 0x2c08a84d9089a 0x2ddc3c940c794fa 0x31c3c0894f027b 0x2b43c188cf0976) (w 0x3401a84430f12 0x1e4a006c78717fa 0x269c6da407180e2 0x14ec6eb81510356)) (q (w 0x5b417f8b550a66 0x1d7a056c313088e 0x8141078d29039e 0x2e1409e8b85146a) (w 0x43405687810ca6 0x29cc2d840c7919e 0x30740a885410456 0x7ac27e8a9f0976))) (q (q (w 0x29fc07a80c7119e 0x12ec221800d0016 0x24ec1b181a4827b 0x13f43c8878d119e) (w 0x31c09e87810ca6 0x110c53f80f50976 0x31e09d800b001a 0xe5c23d8aad0d4d)) (q (w 0x6440c784190cda 0x81412f81510452 0x298c17183690aea 0xc4c0dc84471182) (w 0x208c05840f5919e 0x1a9c0a886ad047a 0x158c10285e70336 0x4f62ba89eb0c5a)))) (q (q (q (w 0x1eca038c0710f2d 0x1e2409e807116ee 0x3d43c0813b170a 0x31c55e8b0d075a) (w 0x29fc46784d50976 0x2c00684430626 0x23b40f5400d8f0e 0xc244e18b6c80e3)) (q (w 0x3d621b85c5018f 0xf74097c12f0f21 0x232437684f2827b 0xfd41aa8789027a) (w 0x14d40c38a970a3e 0x13646be825f02a2 0x4b40a183411322 0xc2452b82cd0976))) (q (q (w 0x25a41178d88827b 0x295c166813d068e 0x4b40f5413d8612 0x4f46eb88ed12d2) (w 0x110c00683090976 0x289c038413d8016 0x13644b483cd025a 0x4f427e8a9d153e)) (q (w 0x110c00683090976 0x143209eca7d0016 0x16c41fa88d50976 0x307454f81510a82) (w 0x2b4439822f09fa 0x34184813d14fe 0x3622056c00b0886 0x14320b6c96914d6))))))))) (q (q (q (q (q (q (q (q (w 0x15042d883f511aa 0x97c5128c7d0596 0x2b40b6812d169e 0xc2409e8a7f0976) (w 0x2b60058443001a 0x25a4096813f11ad 0x12ec0568dd711da 0x110c0068309027a)) (q (w 0x319c4a940ad8016 0x2ac44e0413d8aea 0x31c24f8d8d086e 0x5b61848d7d05ca) (w 0x1241e884150149 0x2d9c08280430ac6 0x69653e8309156a 0x73e2e185591941))) (q (q (w 0x7a654e8de109b1 0x193c63e81930349 0x170c0e781431956 0x5b412f826912d2) (w 0x4f40f48a7d0612 0x341848a7d006a 0x5b6056800b0886 0x2db4531825f1169)) (q (w 0x347a0d2c3090372 0x25a40f4ca9f0ab2 0xc245b68b4f068a 0xe5c0c580248483) (w 0x188c2e4846908e6 0x106404481cf1286 0xa4089813f156a 0x219c0a8896906d2)))) (q (q (q (w 0x29fc26a824104be 0x6941848abd100e 0x34056816d161a 0x2cc2006c00b0886) (w 0x114c1ed40ad831a 0x237430b87cc82db 0x9cc6188bc5115e 0x14fc40d8b06834b)) (q (w 0x2ac0d241cf82a2 0x2c1c23d86970326 0x1e042ef85391306 0x172427e86e5028a) (w 0x73c4c1846908da 0xc441e683d302a2 0x13641758629061a 0x177c25d816d121e))) (q (q (w 0x5b6005800d0886 0xb744c1846910f1 0xc441e3856302a2 0x243c26c8629061a) (w 0xc4459441a58bbe 0x2c944c1895d02a2 0x29f40d2844d08a6 0x177c221816d006a)) (q (w 0x38201ac00b001a 0x257422684051b1a 0x2ad45de8a7d121e 0x1a4c4c182c318ba) (w 0xc2465083d115ae 0x177c221803513ba 0x256a01ac00b001a 0x2b5c305853709fa))))) (q (q (q (q (w 0x30540a8416d8bbe 0x5b42b2857d0ab2 0x177c26a8d231302 0x2ad20b6c31314fe) (w 0x32ac62e89210392 0x182c29e816d0586 0x29fc56b8d231302 0x13542698313164e)) (q (w 0x110c00685df006a 0x25545e4400d8016 0x13c42b40358382 0x261c4bd416d9646) (w 0x19820d2c16b1846 0x99445e8d690c4e 0x73e1328a428393 0x29040e780dd0209))) (q (q (w 0x2b4c0d28cb30392 0x69612b84d907a2 0x1aec591816d0209 0x69427e8d950e36) (w 0x69600684430016 0x215c0b686c90069 0x9940d2831315fa 0xd6006800b0886)) (q (w 0x25920d2c3111621 0x5444c3897b02c6 0x4542b18cb3037a 0x297426c83d1078e) (w 0x2c00681a504ae 0x58c0f482ce822b 0x215c06f8bc912f6 0x110c08a831315fa)))) (q (q (q (w 0xd6006800b006a 0x13f428a849f08f1 0x3d406e8d9515ee 0x9944878a7d018e) (w 0x31e2063c30904ae 0x31c5a78c730126 0x110c132800b006a 0x37c61a4093801a)) (q (w 0x4545a78afd185a 0x9941848093090a 0x3400580350886 0xc443438150806b) (w 0x2b4c004816d061a 0x24e2ef8cb9086e 0x3244349846b053d 0x32e404984fd034a))) (q (q (w 0x110c2ef8be904ca 0x2e005800d006a 0x274c41780d71ba1 0xd61f282a2801b) (w 0x54458e8c15053d 0x57460b82a08127 0x2be40a840938126 0x64421940c7887e)) (q (w 0x31e063815d13c2 0x19ea07ac0191899 0x7fc3c0411598ae 0x2dba039c06d00e6) (w 0x1b74233416d8a7e 0x7266e38782834b 0x2caa0e7c23515a9 0x35920f4c5df10fe)))))) (q (q (q (q (q (w 0x2dc06842418506 0x260a068c45f0b9e 0x293c3c242498bc2 0x95e3c4878d0f22) (w 0x7fa156c01b02ed 0x2ac2166c1fd19ea 0x2f9407181510606 0x213c58e829f01b2)) (q (w 0x2bba17cc2bf155e 0xbf663e83090586 0xbf40d589ad18f9 0xc360d581e485fb) (w 0xd8e24584910d81 0x22321c7c285058d 0x32321cec39b0342 0x32bc19b82a5040a))) (q (q (w 0xdb430743ab8672 0x6bc280436d8576 0x88c50581fd14da 0x2940308144876b) (w 0x183c29e8670878f 0x12fc27743d38c22 0x18418643db87ee 0x138c5a1430d861e)) (q (w 0x836106833a87bb 0x38a1f2c0ff16f1 0x1402202c003000e 0x10361f985210aba) (w 0x2a2215c583177d 0x7744d043c7878e 0x274095443f942e 0x110e00386cc813b)))) (q (q (q (w 0x24c222cc2eb0c65 0x115c361446b8372 0xb9c17280450252 0xba242c0fd000e) (w 0x11642ad44898726 0x1bcc35b88f30672 0x84432384f10df2 0xbac3a0445987fe)) (q (w 0x12463218acc891f 0x2372269c49309d9 0x12a226bc4c30422 0x7cc20644db9126) (w 0x12cc2b141f583ea 0x20e0418a3a881b 0x3102259c0f501c5 0xf7a274c115052e))) (q (q (w 0xb0414f44f38d96 0x143e211898e89f3 0x145629f8bed0b61 0xd54148865b08cd) (w 0x18ba295c51f049a 0x33c3cb453b8506 0x8945e98b9a8aa7 0xbbe17788948aab)) (q (w 0x37aa2b6cc1515dd 0x83c3b44593970a 0x27cc58285008b9f 0x1ea22edc53f11a6) (w 0x17662ec87bf114e 0x1dca30bc2a51469 0x319a313c88b066e 0xf144a146298aea))))) (q (q (q (q (w 0x89460146338abe 0x19460ae8c608c9f 0x6442a346538582 0x28d447988628cb7) (w 0x18e43f246618e92 0x19ee45b82008ce3 0x1c3439f8c110239 0x187208ec7e51b56)) (q (w 0x222c42e461d9376 0x1a1e1088a348d0b 0x1a5e143827d0b99 0x2cf235dc1af1b6d) (w 0x32c41a146c3857a 0xc0c363cb330d86 0x1b2e66e8d9c8d93 0x1b3615089770c21))) (q (q (w 0x169e2d3851103f9 0x13b236dc9630e91 0x14d42d846eb8982 0x1e3407987908ddf) (w 0x1db43c487850f26 0x18342e1851881e7 0x14b237ac18d030a 0x884531452d8506)) (q (w 0x36e237dc1ab060a 0xe3c30847038586 0x18e430e438f8c16 0xab40fe461d8ad6) (w 0x102427742ad83fe 0x1a1e32386868c73 0x7440ee8c3b0ad9 0x1c361ff84f08e17)))) (q (q (q (w 0x102431c86830b39 0x1c4e0a78d2c8d07 0x1d72393c21d0ec9 0x20c10147298c72) (w 0x1cd668f8c068107 0x361a39fc2b1105d 0x26623adcce116ea 0x347c60a89090aea)) (q (w 0x1b6e1cd86da8ebb 0x113425880c30875 0x16ac4788d0c8187 0x234c2e6818d0896) (w 0x10ee2ef853f160e 0x2292226c4c10a19 0x1eba258c6ad0e56 0x634485476596b6))) (q (q (w 0x1de61a383450ed7 0x143226dc4db09dd 0x20ca3d4c63b0996 0x69442e47af9116) (w 0xbc439c47b186ba 0x17562ea87448e73 0x3da3dcc4fb1751 0x28d207bc88b057e)) (q (w 0x2b442f847bf840a 0x80c03c824a8f83 0x26da125c1b70866 0x111447647c39116) (w 0xd0a3e2c88b017e 0x160c47547c78596 0x84c0f647df8296 0x6741a448058d1e))))))) (q (q (q (q (q (q (w 0x1b220cec2bf1682 0xc1465b46c98572 0x201e59982210356 0x331410d82170291) (w 0x336c34483a3098e 0x239431c84090116 0x1e643ca856f0f22 0x1c843a887930f1e)) (q (w 0x1d2449688f30e8e 0x5266e7865f0dda 0x159a10bc6590ab5 0x32ba10dc3a90376) (w 0x64443b4217842e 0x9c05543a39a26 0x3060608d72804f 0x209a1d0c3a109dd))) (q (q (w 0x27c04e43a987fe 0x27e4098d00813b 0x19b42b78b4d0f11 0x156e23d801918a6) (w 0xca41838c530285 0x64441585230ab6 0xa8400c853f0f26 0xd0a194cc8f0316)) (q (w 0x138c071455b8782 0x214024896e8c73 0x2cb459981d116fe 0xa6400c825902a2) (w 0x2140248ab48cb3 0x21655c8b7f1032 0xa640428c4f0ab5 0x21613280190cb2)))) (q (q (q (w 0x89c5a982dd03f9 0x21614d8659010a 0x239c5c083290f31 0xa6400c82630092) (w 0x31a194c26504b2 0x1d043c340c78296 0x2dd445983288cb3 0xa6412c8265018e)) (q (w 0x92c0ec85e8818f 0x12400c8c5f0eb6 0xd3c1c88d9e8497 0x9641328c8f0a92) (w 0x7f22f4c2990653 0x92c2f4880998c6 0xa6412c8265018e 0x31e04281b70536))) (q (q (w 0x92e12c8d4f1011 0x19fa2f4c39b0aad 0x12ec53e84e11116 0x25240a380570c62) (w 0x115424c834d00d2 0x18443068c8f08f6 0x6ac6af81910456 0x3d448582dd05c2)) (q (w 0x9944268d350cf6 0x27dc14d825904c6 0x3d614c88bf01be 0xc4c26880ff0249) (w 0x35ea33fc0a31bca 0x51404d831309a2 0x91a04dc2390cfe 0x1e4a33fc5f70aa6))))) (q (q (q (q (w 0x1e0452c88098c8a 0x19fc407c9dd1017 0x1e2c5ad878c8cff 0x222c3a386990f2a) (w 0x66433f82390136 0x30cc1a689f70296 0x51204dc39108f6 0xb9c31880a30226)) (q (w 0xf1c48581dd03b6 0x2dfc63e43c78622 0x50a1e3c259078e 0x31f45348245136a) (w 0x19fe18889dd1282 0x20165f888050c69 0x67e3e1871f033d 0xf1c33f88198f2a))) (q (q (w 0x26c0a8881b983e 0x183464784ff0ba6 0x99412683910a3e 0x37c4fb829b01ae) (w 0x30cc07a80210026 0x22fc1a780d50532 0x206a04dc25904c6 0x150c29b815109fe)) (q (w 0x183c30885d30be6 0x27dc132824d0136 0xa6461980f50026 0x26e12c88bf069e) (w 0x18ca058c2730161 0x2fe43a8481b91f2 0x2962415c8f30f26 0x2dfc1a4484d9b9e)))) (q (q (q (w 0x213e0968255122e 0x222c32282f90f25 0x37c06b84830f62 0x37c3c7878b04ca) (w 0x12846d24855917e 0x174c0cf485590aa 0xec41a884990c1e 0x20cc52c83f507e6)) (q (w 0x26c01089f7049a 0x37c2728299109e 0x67a1d8c265117e 0x11ec30785d314b2) (w 0x99414c824d0762 0x203c6e743b190aa 0x22fc06f888b05f2 0x1e52407c26501ea))) (q (q (w 0xec6132880f0762 0x1fd43e682eb1a55 0x17ac49389450c5e 0x203e3fd8b351836) (w 0x13c427684c31535 0x2a1c44183e70486 0xc4c42e8567028a 0x18ac23d888b05ba)) (q (w 0x183c49389450c5e 0x2cd460f8c1b0bd6 0x203c3cc84e509fe 0x213c04d80f513ee) (w 0x9941d884ff0532 0x22fc06f885509ca 0x14fc5618150901f 0xdfc2b88da090bf)))))) (q (q (q (q (q (w 0x1afc286827513de 0x18d435b84c1007e 0x197c39b874911e6 0x11ec220891c84eb) (w 0x1e3430986bf04ea 0x217c6e7832902f2 0x203c3098c8f0a46 0x26c12c83b110aa)) (q (w 0x37c27f8299109e 0x3d43c08265117e 0x133c53f810484eb 0x1e521bfcae9158e) (w 0x994126878b0a0e 0xb9c1758a508763 0x223c5c3444181de 0x1b8c3e145078672))) (q (q (w 0xfd41f983991352 0x110432f86ed09de 0x174c5518a590982 0x1e341d8847b0c1e) (w 0x37c4fb80d709ca 0xa643c0884f0042 0x2adc41943b19b9e 0x174c307847b07e7)) (q (w 0x1d1c39087950b76 0xdfc6e783b109c2 0x14040a885310366 0x148428f853909ea) (w 0x3d404d884f04ea 0x9641318265049a 0x22fc010829b0532 0x3d610886888137)))) (q (q (q (w 0x9d630785d31031 0x1db4262856f0e61 0xdfe3c687930f32 0x1e4c3cc856f0b35) (w 0x1094237878a8763 0x174c2eb81550c1e 0x23942dd85bf0a12 0x1bfc0e2879517d6)) (q (w 0x1e043e187490e3e 0x6c45ef824b1116 0x14fc27f878f02a2 0x323c3ad87990a46) (w 0xcc14d8259049a 0xce13282990136 0x1442e98563033d 0x6c46498a170c5a))) (q (q (w 0x52c2c1831101d2 0x1e5401989dd019e 0xce04d8265049a 0x38a0aac1b70495) (w 0x342c2f9419f95ae 0xa6c101424b9a72 0x33f2212c09b036e 0x1e243b6878d07fe)) (q (w 0x31c4458b810626 0xc2128049010a 0x137c01987930136 0xc0718299109e) (w 0x2163c082630136 0x2c82063c299109d 0x1096308854314fe 0x10940cf84d50909))))) (q (q (q (q (w 0x52c0228c3d0bd6 0x2af407e8c9305ce 0xc644419f8006 0x64463e8818884b) (w 0x161c0a884419606 0x174c12c8265049a 0x121614c86110c1e 0x77429b80b91031)) (q (w 0x934242858d06a6 0x184430785eb0ba6 0x98c04d8033084a 0x54205cc29904ca) (w 0x2e4574857b1ab2 0x183c2f586110c62 0x98c04d8259084a 0x6f420640b98532))) (q (q (w 0x174c2208610881b 0x278c3c944418c1e 0x54446d83c6890b 0xf1e14c824704b2) (w 0x1f841e3864514b1 0x5440f28205090a 0x10c26c83cd0882 0x93417380490206)) (q (w 0x148c2f580c70006 0x188c20684bb0c22 0x67c05c84250c1e 0xa64019808503ce) (w 0x99404d826304b2 0x26144458804833f 0x150c0cb8c7d06a6 0x12c1708c930322)))) (q (q (q (w 0x17ac05c819f0336 0x98c212860f0c22 0xcc04282990136 0x373c56d860e8173) (w 0xf1e0d881e4833f 0x31c25d8d39033d 0x67e05c80330532 0x4a4307845701a9)) (q (w 0x92e12c82630496 0x3f4125804505cd 0xa6405c809b033e 0x23fc34580b0879b) (w 0x2a4139440d8336 0x10341738049090a 0x24741a88789082a 0x51426f846f1872))) (q (q (w 0x65c1a183cd01c6 0x98c29c81910a86 0x31c042809b0006 0x323c29180331b9e) (w 0x99405c82590532 0xf3623b85208153 0x9ca1bfcab706fd 0xd0c1e381450b12)) (q (w 0x30e43c48485040a 0xb9c02481030086 0x103664781b10a46 0x103407e805d0495) (w 0x9940cf80a902a2 0xa64019809b04b2 0x2a605c80c7010a 0x1e643c98ab70e61)))))))) (q (q (q (q (q (q (w 0x1394237860f0ba6 0x158c2b48c390a46 0x2af417380510206 0x2e464780a9037a) (w 0xa6404d825904ca 0x137c07140a98066 0x174c1bf40b98006 0x1e4a063c6110a46)) (q (w 0xbac18487871a56 0x183c42780c701fb 0x21405482630172 0x31e019809b0532) (w 0xfc19c882b0d65 0x51400882730f12 0x54418281d903be 0x31c5f084ff1606))) (q (q (w 0x17cc1a78351082a 0x148c42780fd1b9e 0xb74175860f0c22 0xcc04280a905be) (w 0x4613282590532 0x1e4c3c4839f0f0d 0x2e461c8bff018f 0x98c04d8033010a)) (q (w 0xa641328c8f0a46 0x3f605483c104b2 0x1e1c3b684d70f19 0x3f41848bff0f26) (w 0x2e4175801108f6 0x26c01980850152 0x2fd4063401184c6 0x323c291884f018f)))) (q (q (q (w 0x2e400883070626 0xcc04280a904b2 0x99413182990136 0xce10885068023) (w 0x1e4c3c387990f1a 0x1f2401987da810b 0x212019c7e10fca 0x1e1c3b687990602)) (q (w 0x1e645fa87088153 0x2e63c987890f0e 0x3f609680a10cd9 0x40e277821117dd) (w 0x1e420cfcbf50a19 0x1e4c3c387990206 0x4400186388207 0x40a008c2630136))) (q (q (w 0x2841fa83e71a32 0x2ffc61c81450146 0x14e40a886e100b6 0xc46d8dcf09c2) (w 0x844681409b8f02 0x40e3f787eb0fd2 0x120c3cc86eb1b49 0x373c27183d90206)) (q (w 0x6f448f8be08207 0x92c48b81028497 0x1a1432f88830e22 0x1e0401f809b09fe) (w 0x148c6e7826504b2 0xafc5bf855a8137 0x62c370409b8136 0xafc0ce82a10286))))) (q (q (q (q (w 0x220c3888102833b 0x144412586850cbe 0x95429182a1140e 0x6746e78781007e) (w 0x1e0401f82730c2e 0x40e6e78255033a 0x994081807b0135 0x29a04dc01104b2)) (q (w 0x29e001805b80b6 0x40e5ff82731469 0x1efc081807b00b5 0x1e045ff8145007e) (w 0xa9416081510dc2 0x99404d8c8f10fa 0x16e6e7800304b2 0x238410182970651))) (q (q (w 0x16c0db80811a92 0x1ff45cd815080b7 0x1ee12c81b70102 0x26e150875b02e9) (w 0xcdc3cc83010e9d 0x23ec10286ad014e 0xa94081ca350cbe 0x1b845ff81450136)) (q (w 0x4412c826502a2 0x222c3c0803f0006 0xb0429f8c8e833b 0x34f45df82e68653) (w 0x6740d8804907d6 0x1ec17c832902a2 0x96413284e300b6 0x2ffc529803e80b7)))) (q (q (q (w 0x1e0444582a50dc2 0xc194809b057e 0xbac13282590022 0x12e025804905ce) (w 0x1ee4458a35007d 0x8dc0a081030f0d 0x5065ff888b0207 0x17c02a82df078d)) (q (w 0x29c20b8bcd0b0a 0x12c5788141028a 0x1e0437081510362 0x26c02d82a5057e) (w 0x99400880030652 0x83c3a8405584b2 0x294445803f00f6 0x16c42d788db03c6))) (q (q (w 0xafc5ff82a50006 0x1b845ff80550206 0x222c3c0804b02a2 0x4404d82a5057e) (w 0x99412c83290006 0x15661c850c8097 0x17cc307849909be 0xfd44458bff152a)) (q (w 0x323c69e853d0b5e 0xa5c5ef8c0b044a 0x27640aa80930dc2 0x994194804b036e) (w 0x16c008825904c6 0x13a40b58a068097 0x9940db8093022a 0xa8202fc01104b2)))))) (q (q (q (q (q (w 0x1ee00882591602 0xa5c049cc871a35 0x1ee008826500f6 0xec204dc88b007d) (w 0x1e0444587930422 0x148c32f87110f0e 0x9641328c8f1116 0x1e6430d86348207)) (q (w 0x2dfc3c08bf11b9a 0x14441258103165a 0x54c14b8175191e 0x16c001825904ca) (w 0x12c02f807b0296 0x1ab46b8878680b7 0x2ffc07b82a50cbe 0xa8415f8781158a))) (q (q (w 0x12c02f807b00b6 0x24c150404b8022 0x9940a882c10652 0x2202dc01104b2) (w 0x1f9c02582a102de 0x99415f8011155e 0x12e403814b04c6 0x12c05f88071081)) (q (w 0xafc3e288408097 0x301a02fc265100e 0x2cb40ee8b7f0cfe 0x52c12c826500be) (w 0x12e0258807060a 0x1e9c3d187150f41 0x842d6851f14b2 0x23b42e98a1501be)))) (q (q (q (w 0x1e7447a86d880bf 0x29643d289870f3e 0x2af402f89450976 0x17c447686ab0ad2) (w 0x35c00881430cd6 0x8140c2819116fe 0x213c1a28343134a 0x54436182bd1272)) (q (w 0x12c12c82650612 0x17c05f8a5880bf 0x1ec363878080f7 0x5441138d3280f7) (w 0x1ec16e884104b2 0x1ee02f80bf0096 0x1ea049c1b90ac1 0x16c02582591402))) (q (q (w 0xaba025c04b00be 0x2ac4004405b8d92 0x23bc181877f037a 0x265a02fc05b02a2) (w 0x286c02f81650782 0x36445c805b053e 0x1b2a02dc2bf0096 0x54202fc3c10096)) (q (w 0x1ee15e82b9100e 0x29644768d21017d 0xc1417181d103ae 0x16c02f804b138e) (w 0x12e02f807b0f02 0x1bb427187290fd5 0x263432f88af0902 0x4b4461822d193e))))) (q (w 0x19046168d1f1316 0x54202dc6310976 0x138c005405f87f2 0x1904396400b89be) (w 0x17c15285d300f7 0x17bc005836b10e6 0x18b431884bb00b6 0x5b8d86))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,16309264599),(6,4361238059448159983270460796624946),(7,846849518089030855946956030024),(8,1121499123834839191),(11,16309379303),(19,62870636635070970534658183),(21,4888595568657767060404891605606545),(25,343044507118254901572680678042301773504544),(26,7932924208295196278922),(27,127557845844088),(28,1135012671898730652),(30,106115221553185),(31,100613904400431),(37,12953542839),(41,130305953980587),(42,9298140883638878339104),(43,56826155070416369027793036),(45,626472621986951026993154875513),(55,6774579847146766026671019725570065),(56,1117024662808395808),(57,792726998207307791),(61,4464634533977927385120),(65,932341341542989970),(66,5111761497232619224612781397762080),(68,113261375783055),(69,1657386792527913033),(73,1062978719843836079),(74,1139547609419407541),(77,105565397712943),(78,66498631664601462463430801),(79,132505983983792),(83,53199119393185895252344971),(84,5111761497232619350720171791999008),(86,76473745663680668939722921),(88,91282754745906969293742122),(92,623994323983066660777060851744),(95,16913465473),(96,981883135527706767),(97,121510397894811),(99,623994323392716799520339779616),(100,106394622792125096169013280),(101,1121502421430018193),(103,139104932995244),(104,4949509650462526626770342456492188),(116,139104395862189),(120,7505115550093248009750285254524978),(121,72544183235002227500482592),(122,111225787599529898595065903),(124,3062420740409147867142),(126,7084342435913606955041),(128,869295894494945425),(131,119859250954395),(132,3383607),(135,130307833077937),(136,1085482423054246044),(142,588049805589606612796073845428567470260302),(144,1139516820946133137),(147,76473745663672971284644009),(151,128657490829387),(152,871585959134110393705056698400),(153,1139547610761617589),(158,76473708761182573486997692),(164,623994928667409467761119379488),(172,5132056293794258388794976958283932),(173,10847144907794660253719),(175,8539496120686536751460355525763110),(182,1121528812863496361),(190,175934276116540),(191,891425031574052344718489616454),(196,126455515504777),(207,1135026961455382560),(210,1932092624492609558),(211,32038452888361113923944458),(212,4362526768),(225,8744810635517526139046),(228,14362787863),(229,9298028311793626349724),(231,9187564032779745763501),(244,76473745663681218024767700),(245,9150666037728794869792),(248,1360178899841269774),(250,599232802154984686535585423531),(260,1117024664621293736),(262,5131915133868439472394516671365152),(265,131951059410991),(266,1842034374364004401),(267,316946806196314003678341488672),(269,1058470171138973835),(271,33851841631294956146851856),(288,76473745663667472048791724),(289,4868293345967603203088656224075916),(290,8855504605810728960144),(291,1080969475564880016),(292,1121529912375287977),(293,9298240006267967332491),(298,1179681),(299,579421832443623279609919275055),(310,73146948904731627220058258),(313,1080969473349263407),(314,616567288210318235135341166642),(315,12765628834750780792858),(326,106115221495841),(340,36573105438660073663946796),(342,8486322025807343861928),(356,136352328261814),(358,8597218666330316988586),(361,41875712506513726834234108301695213647),(364,5030488230567938718199066508181518),(375,227808473021317092718367973402),(382,626472924439766858985140256943),(383,1040455773166362759),(390,71333523232276441975726225),(403,8929075414271926919334),(405,571966081251154740567234699324),(409,8855473083357954695207),(414,8523265060698026549423),(421,186372858675272),(427,4722758339472834953238),(428,4169378535259148574767),(432,134704335896755),(433,27381145676),(434,7674777890850203615367),(437,16644751449),(438,1121515066753458342),(439,128105386942614),(441,139104395591853),(443,69520909405732027682111622),(452,9187577560622870315189),(455,9187523502581048852648),(462,264946674421302480245042307086),(464,38689795678268134609256480),(465,1139543212648169641),(466,9039854957905986379926),(468,4464621029225755246624),(469,792351447360810974627047637024),(474,599232802376341099175820443793),(476,36271648864101102147436584),(477,136347831197728),(478,132505379938449),(480,12953559227),(481,38690238436154151438614560),(486,1040455773166289047),(489,9187564034978970435768),(493,12987084338676909056032),(494,69521204589670402100715667),(498,8080516178031825715357),(502,869298094525022383),(505,1080977168857235488),(508,1139516820946280621),(510,4722911482202070597687),(513,4178651781483469062601989610135584),(514,14362534027),(515,391857152744497207),(517,132505379938511),(519,1085495067438227601),(520,1121528812594897041),(524,131955422773392),(525,1139544860908757149),(526,131955691233424),(532,869298094524981421),(533,1139543210836074669),(534,846853145309220565352855535686),(537,96768768655499),(538,9187577560622870315190),(541,9335174031211085840553),(543,1121528813870252205),(545,96768768565387),(546,1139543762806513837),(547,8965964399368870273158),(548,576496490458308640),(550,576529477887721504),(551,599232499111769452597506064552),(556,5132053810958133322158270595850272),(561,1062978716488294539),(565,1058448728514699406),(570,4807475826508591366795195292188810),(574,626464157735231702525732356240),(575,1058458625931436205),(580,119308287025286),(582,15772475506),(583,851250702679670816),(584,76472675203001665288863776),(589,16644776150),(590,9187564022332774514857),(594,2920983927918057883870672034463772),(600,124528251687765581851271200),(601,7896030718498174066834),(615,139103053766856),(617,1585337445699518496),(621,38689020838449247670239258),(622,1585329197147226129),(627,874059421176295198406792937531),(629,940906974040069923420387377230),(633,1562793056464879630),(636,1121496924475957398),(645,1612380482799722566),(646,70374918848544),(647,4722884447410435317786),(650,1121530463808782505),(659,128104850071694),(660,9298280541963685331113),(661,4706091010450892527194492555943958),(662,136904768463029),(663,3514715),(669,1139544860908789941),(677,623996742093032377856596476104),(681,139104395559032),(682,1085495065290580110),(683,576519582752784426),(690,9335174031210683580598),(694,8929070911222122463402),(695,131957099831405),(697,8965959893569615552647),(711,869292046204280988),(713,136352328237113),(715,98967926202513),(721,66498041350774506225090708),(722,1277985),(723,72846377854976078946623658),(726,127557711626329),(729,8966086009753754329254),(732,921139219441970303187357958226),(734,576524531696025650),(743,9150233644881339097135),(746,4722929499351238410332),(748,6125867125761287662362824324538382),(749,9335174030110903435433),(756,4722848421911951171626),(764,131947570069583),(778,9298244509318174343337),(782,563013732679901244),(787,792347518684064710203116290080),(788,9335137998013873062076),(793,8707921672962785812686),(794,3539072),(805,3099395317538511470598),(806,9664208929),(807,1085470876840091821),(808,828762948562706601),(809,1121496924341788841),(810,224853617901608),(811,1508763056686546982),(812,864761501226237984),(813,1117024664621465777),(814,3547451),(815,3383424),(816,316949224232465717916732882976),(817,138555109113945),(818,977399328988913830),(819,3514649),(820,3547417),(822,12886081569),(823,66498041301226114029617291),(824,1135020364452995150),(825,616566985867709920896671514656),(826,3187015),(827,213310893555784),(828,3186983),(829,869293695874416782),(830,576487143736950822),(832,16309346410),(833,61151627840742612990421985607289143313),(835,508942495779250208),(838,2031705),(839,3547439),(840,1139544861915488429),(841,1139547611231617208),(842,1135043460169924701),(843,133604757184693),(844,3449175),(845,3449143),(848,3547447),(849,3383611),(850,72544035548425558386139150),(851,96723215973956399202172960),(852,7707912406611389056432115045597244),(853,9335169514413695025309),(855,1094503917571219657),(859,3547457),(860,222656742391880),(861,1058470169931014317),(862,316950433453550337914185416736),(863,68725584363552),(864,224306009833544),(865,869298094457872553),(866,1085496716772614289),(870,616564265157791339876579729574),(871,3481935),(872,3514703),(873,1585329197416046624),(874,869295894897729693),(875,3383639),(876,316947410068982056475947171862),(877,4722852930459380867114),(878,3514711),(880,842272097640358027),(882,1121523314097250473),(883,1099011914305560754),(884,4612172457769041354808),(885,12987084357369412124704),(887,1085494517749383337),(890,75264598433592608124444841),(891,76171182126839190646915119),(893,106115422871725),(894,3449191),(895,3481959),(897,1121529913448865973),(898,3383659),(899,3416427),(901,626472922447491476327232839853),(902,12987084350772140957728),(903,869295345141809309),(905,9335174029561348718773),(907,3022976),(908,8892375597952793968813),(909,1099011914909311159),(910,76473413397078220452782240),(911,3416435),(912,3449203),(913,72544035606999292651241519),(915,13577366650333239451665),(919,563016481593032760),(921,1135035763588415581),(922,9335169527061367193785),(924,4722929492202868973627),(925,9003105606939157643476),(926,136352395354159),(927,576527280542253111),(928,576496490458251296),(929,62128581705807),(930,576529479565672540),(931,3440768),(932,3473536),(933,38689869442725882091987023),(934,2842752),(937,837769598330101899),(942,76473450263543670596026540),(945,61149599567608199878102809868120236080),(946,846816880043501910492797386774),(947,9298248963432396005392),(949,101716906614955),(952,981886983817895994),(953,981890282352779328),(954,8634004038394227417114),(955,117658213883932),(956,869298094256513184),(957,8965964399368870363290),(958,106114483200145),(973,66526628028476),(980,68724845707293),(983,105559022501920),(984,4722830402015615115286),(988,73450914551754740368490634),(992,626472622208523650349258973356),(993,3408064),(994,136355683606657),(995,74960522106096258303525032),(1004,16643735641),(1007,9335169526511208628397),(1022,1085468127255666827),(1024,136354877718617),(1025,1058442681200550027),(1028,1966209),(1029,131954348843182),(1033,14832836817),(1034,128650578813027),(1035,136355548889177),(1036,8929278100444950724658),(1037,623994324019996184319710838956),(1038,3449209),(1039,3088705),(1040,4169450597799847788561),(1041,3383599),(1042,1657386792527921231),(1043,4464621029225822355488),(1044,4464634531778367258656),(1046,4722911475605000609830),(1047,576527280542253112),(1048,2891904),(1049,70374650413088),(1050,562998336295469085),(1051,72540013752862732687106080),(1052,9664602193),(1053,16107307089),(1054,824256599686439062),(1055,1094475326778589318),(1057,9150666051479267770566),(1058,119311240405195),(1059,792358097817877918741038563360),(1060,576522881690370096),(1061,71334740879533037279838348),(1062,1135039060446208047),(1064,2064513),(1065,76473524293741835720483018),(1067,1094478076094898346),(1068,11806425149669892284448),(1069,74960485190089013101658262),(1070,3506304),(1071,75264524660128214834176180),(1072,4464634540574997348384),(1074,124523824041323385426673696),(1075,1094477525801844870),(1077,1135043461982617785),(1078,8892366588004559020166),(1080,1085496714558021771),(1082,139104596893867),(1084,1139547611231568050),(1085,851266649557827642),(1088,103914385932352),(1089,3514721),(1090,2892097),(1091,37782289530702285125320736),(1092,1139543209829400749),(1093,1572993),(1096,102814874558598),(1099,3416379),(1100,3121499),(1101,3099395317540793450536),(1102,1040432131049119914),(1104,3481903),(1107,4722830383871055749134),(1108,64685131804301781553561614),(1109,869290946961080477),(1110,1139516820342284448),(1111,131955220938833),(1112,3416445),(1115,106114953126063),(1116,869297544769192109),(1117,1139516821147631770),(1118,103366643826827),(1121,1085473625686343855),(1122,1139547611231699122),(1123,96718677547955175890878481),(1124,3383631),(1125,4169360520861242884110),(1128,15637422182),(1129,1139547611231748312),(1130,2031745),(1132,1085494517078286505),(1133,15637487750),(1135,1044962120432017583),(1137,1134992872366907451),(1140,72846340956976084891861126),(1141,9150670557827942449320),(1142,16644964481),(1144,132505715417264),(1145,3481969),(1147,129206173802669),(1152,9298244509318241452204),(1153,1035929631336022183),(1154,4722911480553876947000),(1155,562985691509030944),(1156,102816753819802),(1157,98967926169768),(1160,206716307144759),(1161,138555109056627),(1162,1053944579265749130),(1163,1572897),(1164,1139543212648243404),(1165,616566985867709920896671506464),(1167,129207784136843),(1168,9335151511563211866289),(1169,129207784038539),(1171,1139544862318485724),(1172,1360165705768886314),(1173,9334899248403575406624),(1174,3481963),(1175,103915594293390),(1177,1139544860908855477),(1178,109411771653779054783848495),(1179,138548934844502),(1181,4722848418613416312911),(1182,139102986403949),(1185,8707921672962785788108),(1186,1139544860908855483),(1187,13577871088677286715472),(1190,9298276039463032750258),(1192,13208386729564038815782),(1194,136352328261805),(1198,9187577558973267247304),(1199,132503030833168),(1200,1058442130840731787),(1202,73450729886136376067539078),(1203,1085473625216385169),(1204,9150454358654328406176),(1206,1094477526070542490),(1207,869297544030929050),(1208,139104060383445),(1209,1139547611231781084),(1212,9150454358654328373421),(1213,1094477526070509718),(1215,76473745663680668939780263),(1216,1121530462063894697),(1217,136905573990569),(1219,118209782145162),(1220,1094498968359362743),(1221,1139516820879220912),(1222,70374918914080),(1223,576511335945879578),(1224,132505983885488),(1226,130304812941480),(1232,1121528813870252208),(1233,1135020365459718225),(1235,130303873360038),(1237,9187564045424129376432),(1238,136902151184556),(1239,576522880616620064),(1240,8966176068551893532811),(1241,869298094457921712),(1243,3408000),(1244,16912711773),(1246,576529477686001693),(1247,1135020366264770638),(1250,1121502422705299632),(1252,13023977845518509113436),(1253,9003105611335123452051),(1254,8966176068551625236614),(1255,56221766037669437796352171),(1256,981899631557959818),(1257,576491542320398358),(1258,6174736449),(1259,70374918914128),(1262,139104932995265),(1263,109413756493959),(1264,1121523865061089449),(1265,4169432585602442068000),(1266,8006850813222993854608),(1267,623996742240588306150480822446),(1268,8486331036855090659496),(1269,1139543212648112304),(1270,824256049930616982),(1271,131955757547609),(1272,116010826260627),(1274,74962293209700666021634215),(1275,101167351849095),(1276,75264635363083714307678358),(1277,9150666051479267508390),(1278,129207784546474),(1279,1121530463808970968),(1284,1121529911972389045),(1285,1040428282691068039),(1286,9298276039463033012434),(1287,1695834),(1289,851278747542053002),(1291,1121528814205984976),(1294,911224822890965294150505324558),(1295,1121530462130938039),(1296,576522881958805552),(1298,132504104632497),(1299,76473708761179823500034248),(1300,133605831123122),(1301,9335151511563212128460),(1302,1842040971433844776),(1303,38690238400125353480118301),(1304,9187347838004714799261),(1305,126451958292585),(1306,576496490189815840),(1307,9298244509318174482601),(1308,11585257889863274291250),(1310,1121523862846480534),(1311,1117005962520567865),(1314,9298240006267967209642),(1316,1139540462862344379),(1317,563012083009585200),(1318,8486331036855090684078),(1320,68727262109756),(1321,576496490458316832),(1322,106114483200033),(1324,106115154051119),(1325,1139544860908806301),(1328,188022327492663),(1329,846779546095444138),(1330,76473450479738995181469900),(1335,13355924648408021327914),(1336,76473745650166570851860680),(1337,114907555790880),(1338,75264524642109967228846280),(1339,932341340938928271),(1340,316946806048744554688024018976),(1341,981870491076845706),(1342,121510666248348),(1343,139103053611165),(1344,1139540462862213293),(1345,132503232192657),(1346,1058442681200779430),(1347,130302598029450),(1348,1085494518957662409),(1350,1085473625686147105),(1351,1121523315976626377),(1352,8966085996559346221191),(1353,132506990485680),(1354,117112015798416),(1355,1085495067505336465),(1356,121506840666256),(1358,1139544311555875029),(1360,1504253408134668358),(1361,138552827412569),(1363,138554573168781),(1364,62871780364736984255660168),(1368,103366643605651),(1369,127008761258150),(1371,16107814993),(1372,9335174003719671251113),(1374,1058449279075721355),(1376,8633923006042299809964),(1381,1094477526137757862),(1383,66497856779740531735527564),(1385,8966158069546815512711),(1386,9187564032779745624237),(1387,136903762043084),(1388,75264524642109967430238414),(1390,9298280542513911234761),(1391,1121523315976626345),(1392,1139541013624946888),(1393,96718788498638895130804256),(1394,76171477315281164759933111),(1395,1139547610493149365),(1397,1139547609687875765),(1398,100066766545042),(1399,8929070911221921120426),(1402,1080977168857268256),(1405,74962256293718160435437736),(1407,1139539913106366621),(1409,1121523315305275561),(1411,1139547611231748280),(1412,1139543211641364653),(1415,1121529912375042229),(1417,1139541010403442861),(1418,73450729886136926427553966),(1419,139104597278893),(1420,16912195675),(1421,2974049),(1423,14564376781),(1425,1094478076094898330),(1426,1121529911972421813),(1428,1139544862318100653),(1429,76473745663681218024734920),(1430,869297544769175725),(1431,73450729886136926427529384),(1432,76473745663680668939780273),(1435,9298249016208954138736),(1437,93696068076206599713513494),(1439,9335174016363987919017),(1443,1121529913046393045),(1448,9150666051479267909830),(1449,1121502422705234089),(1450,8634121186418619629703),(1451,1135026962529230864),(1452,4169432583401338306577),(1453,12618090910408166268950),(1454,12618090910408166268998),(1456,1139547609419415733),(1457,1139547609687883957),(1459,8043694750228364476572),(1460,113643749955257346237980728),(1461,1139544311153000629),(1464,1058449279075877039),(1465,9298280541960329830545),(1467,34155548960842945191600160),(1470,15680781871742624333872),(1476,4237311744192104740624806865147942091033550895),(1477,102816485294234),(1478,1139543208688459933),(1479,133605831155925),(1481,138544572727328),(1482,1058449279075868826),(1483,1094503917571219669),(1484,72846377854976078946623630),(1485,1085463729074946190),(1486,981904030141407378),(1487,139102986346675),(1488,8633913992245169733770),(1489,1044962122311000233),(1490,842274297670353043),(1491,1094478076094881962),(1492,8670987648019868237962),(1493,1121528812863414441),(1494,8117414157133615882380),(1496,139102986313901),(1498,128107668996300),(1500,1504245711217238030),(1501,74958713987363625830318112),(1504,15503081578),(1505,544755278406032920444406988938),(1509,9150670557278186627245),(1511,8966135548799832473746),(1512,1040432681274695830),(1514,8523413684433464967302),(1515,69823804979450584575099014),(1516,1040450824424702118),(1517,11437499272096421175334),(1523,139101979648157),(1528,113259361722383),(1529,1099011914909556936),(1530,16913219677),(1531,12322888959833724805134),(1533,4722830383870988599310),(1535,12886179873),(1537,846779546095444141),(1538,76473413397076021429518480),(1543,102816283992218),(1545,1094503917638443174),(1546,102816753819818),(1547,101716571013289),(1548,76473487157030168680571050),(1549,1139547609755197624),(1551,1139539913509134509),(1552,1139539913509036205),(1554,1053939631262097546),(1556,544997684231471121),(1557,4868362679073686027381537489682572),(1558,1139516820879220896),(1559,1139543212648366256),(1561,136903225057464),(1563,126457662332999),(1564,138553096110173),(1565,1139547611231781052),(1566,9335151511563211866284),(1567,626471413208682846405227020459),(1568,842270998598623371),(1569,71032730812578761746538634),(1570,1058470170803527855),(1571,1058448729185837225),(1572,1121502421899878560),(1576,6899893028269067485329),(1577,788210208870621318),(1578,96217066512527),(1580,130307765969102),(1581,96768768532615),(1582,130304208887976),(1583,1040432681274704047),(1584,828762948562706598),(1588,130304678682797),(1589,1085496717980590253),(1590,9187577558973266985127),(1591,1753177),(1592,35737886392352),(1594,8633913992795529773222),(1595,1053944579802652841),(1598,1139516821147680944),(1599,9298240006267967250602),(1600,1121528814205984944),(1602,1040432681274720431),(1605,106115557187617),(1608,136901614297260),(1611,846779546028318867),(1612,8892199938872944361518),(1614,828762948898177171),(1615,66526628151328),(1617,544755279439118145865691332752),(1618,66526359715872),(1619,85768014356507),(1620,193522167414864),(1622,28455182449),(1623,96718788444595699669393440),(1628,1099011913835569335),(1629,138553095553056),(1630,1067480117562171565),(1631,544755279586764162646475440272),(1632,9150666051479267508263),(1633,792729753027199111),(1634,222659493994568),(1635,175929981149244),(1636,4612104892779514535976),(1637,6863017558368784269427),(1640,1094495120135913672),(1641,13208337187768711438383),(1642,139100906021032),(1643,316947410032075056976199131158),(1644,563012083009732650),(1647,1117010363922743328),(1648,1121530463808970936),(1649,623997044324487282614945054891),(1650,1085497266797142192),(1652,1121529912375124149),(1653,1085473625216540847),(1654,9335137998015349260457),(1655,1099011914171326642),(1656,8523413689380864647334),(1657,9335137989216370557101),(1660,1139547611231649980),(1662,576510785451458589),(1666,76471457997153916479946886),(1667,1121502422705283232),(1671,9335174031210683621558),(1672,9003105606937009897652),(1673,1139543212648169648),(1674,1085497266528444561),(1675,1062978718233125037),(1676,129206173704365),(1678,941366133386502310),(1679,139104060121269),(1680,1139543212715114672),(1682,626472924366146514227314466984),(1685,508942496047685664),(1687,103916131229862),(1688,1085497264984948905),(1690,828762948562706567),(1691,119855156756512),(1693,1085481872895901865),(1695,932341891634348167),(1696,75264229273503114548084790),(1697,3288653839),(1698,113809117888528),(1699,1121528812326486185),(1701,66497856824778177679360139),(1702,1058458625931321514),(1703,1085468127255675049),(1704,9187573052623585460403),(1705,1121528813870096557),(1706,133605830647955),(1707,1121530462466654392),(1709,842269349196734606),(1710,70374918905888),(1711,824254950418817166),(1712,76473745663672971553325268),(1715,12766200854575686836250),(1718,316936528740341710701602275345),(1723,119311173255368),(1724,6899915548466227757198),(1726,1139544310817661106),(1727,139104932995217),(1728,1085497268139008167),(1729,76473450479727997246324880),(1730,9150404786065225777184),(1731,1121528813870317752),(1733,1094498968694833299),(1734,119857237680263),(1735,6899861494274374975636),(1736,134702188298408),(1737,119859250946183),(1738,1094498968694874259),(1740,9150449852305317871766),(1741,9335174031210683146397),(1745,127008761127081),(1746,737358),(1751,41875144472763757057525538908229812372),(1752,8707921672960839467182),(1757,73450914529229594131062918),(1758,9187573050975391776947),(1759,37783212016547851070570576),(1760,128105185681579),(1761,108203104088588605979025455),(1762,9664340047),(1764,576527280542244920),(1765,9335151511563211907253),(1767,16913399937),(1769,1080963428250927248),(1770,7464521001582445145525462170468369),(1772,869297544030847121),(1773,136353266999374),(1775,9335174031759029797048),(1779,11437733490063571353655),(1780,1121502422705209504),(1785,8634058124473125273682),(1792,138553297944777),(1794,296750152655395844265341631511431131553824),(1795,797205857883873312),(1796,73448995856160250357997706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2047224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c0ae82bd18c1 0xc5c06cc15100bf 0x16e02d80f78636 0x4b432080df19bd) (w 0x2e7c25d8c2d0542 0xe82081c2b9053a 0x25840408115915e 0x15a432081030012)) (q (w 0x262c1168205025a 0xa046e58c2d193a 0x12ec02d80f71186 0x1e4c15c829d173e) (w 0x40e15c80f71186 0x2cc145862308e9 0x96c14f81430176 0x22bc51040b38012))) (q (q (w 0xd341e783c906ee 0x5a411682050c82 0x262c08181f702d6 0x1b0c0a882b91186) (w 0x50602d80f70ad2 0x159c48f8047159d 0x18bc2f3828909fe 0xa2c08c814282ab)) (q (w 0x45208cc1550c46 0x2e7c27f84bb0436 0x5042c6811904ba 0x5ac102812d0c82) (w 0x5a446181f30166 0xae44c5822d0206 0x15a43618151185a 0x230c3c9805b01ee)))) (q (q (q (w 0x3dc36181510572 0x40e2498ca48167 0x4b42c18081115e 0x22b411081d703fe) (w 0x18bc2e9882e8103 0x126c1b5839714fe 0x21c27183eb07e2 0x190401681430102)) (q (w 0x160c2a383f9054a 0x22b411081d703fe 0x1fc55b81028103 0x4b40b481ff0102) (w 0x269c2c18cbd03ae 0x1b0c05988ad0442 0x16e3cb805b01ee 0x1e042d2812d0e1d))) (q (q (w 0x2fc249898c80ff 0x1e0403f805b0f2e 0x1fe3c0805b1632 0x20609688ab0b49) (w 0x2fc04087d91319 0xd441d740b380b6 0x173405d886b0972 0x2ee21c82670546)) (q (w 0x3de1fa85af115d 0x180c40e86f109e2 0x1f400e88df0a46 0x4560b58c61054a) (w 0x30e426f80bb0769 0x45400480870efa 0x31842198cbd0976 0x19ec11081fd035e))))) (q (q (q (q (w 0x1fd205dc14f02d6 0x1ccc2d784f519b2 0x13841f58cf10ff6 0x19ec65e80810176) (w 0x7f40d7819b029e 0x2ee0b582210fb2 0xe5c2bf8cd10971 0xb42218463009a)) (q (w 0x1e4a016c0870832 0x2adc41441159196 0xe6447b8343054a 0x10e42e685d3022a) (w 0x1e44df800904ce 0x1f6424d802d0efa 0x13fc03684bb0102 0xde402f8bcb0a8e))) (q (q (w 0x13f40d781fd02d2 0x2cc05d84df0442 0xb602d80bf0f2e 0x23ac08ac8af1065) (w 0x10f20a0c0bf0233 0x50c4a6866f08a2 0x7841a18347052e 0x110c02684b90282)) (q (w 0x53c02f80070866 0x137c25d80810442 0x269c08c414180b6 0x17c0a0808702d2) (w 0xb43ec80810442 0x2fc3cb80b30176 0x2fc42e402d80b6 0x16bc55b405f80b6)))) (q (q (q (w 0x88428680bb87ea 0x1e64265863b03c2 0x29dc36a876d07f2 0x1b541a4892f0102) (w 0x46611082bf138a 0x2fc61c877d0261 0x7fc0eb89f48283 0x53c01688af0cf6)) (q (w 0x5043ec84f10442 0x2cc02f8883017e 0x16c04081e700fe 0x1df44dc402d8232) (w 0x16c0598a0f005a 0xb608c81e700fe 0x2ca202fc31b19e5 0xc6c5c6858302b2))) (q (q (w 0x1392040c0bf0f8a 0x8bc2d7846f0222 0x79c6368a1f1932 0x140457d40b3805a) (w 0x32141b6896104ba 0x3c208cc2b902d6 0x1d1c47987210ec6 0x8b40f98a450e92)) (q (w 0x16c3cb88ed040a 0x9744fc89b309fe 0x934675828104fa 0xb4150829f17a2) (w 0x10246a240f18572 0x1e4c292859f115e 0x23b43c7874911e6 0x8140f3879700fe)))))) (q (q (q (q (q (w 0x32b20a0c22d045e 0x2a8c4f785ad16fa 0x20e46e788331b9e 0x8bc15c82050f26) (w 0x5220aac12d045a 0xdb427f81f3148a 0x1184239846f1412 0x8b4117802d02aa)) (q (w 0x52609680f10282 0x2542f6846f1bbd 0xae419f81410292 0x1ec46d2409581e2) (w 0x2fc3c584810293 0x1e3c0f3879700fe 0x3c406b80951316 0x13942d08aa882ab))) (q (q (w 0x1e2a059cc6d0166 0x2cc25088510292 0x50c202835100d6 0x14f423d84890932) (w 0x5542968c6d143e 0x35c0a6802d0f1e 0xc5469a898b01e2 0x2541a182871a5e)) (q (w 0x1f6435e406b8572 0x1fc05f87fb0fee 0x24dc34b8a1f0f2e 0x118426f847308de) (w 0xbac18a828700d6 0x79c04a898b0686 0x1ae09680f10572 0x21843b38b59166d)))) (q (q (q (w 0x15341048365115e 0x1fe291879706d6 0xb6c3dd8dd50ead 0x1be4379865d11e6) (w 0x4a445780ef09e2 0xd4420e806903ea 0x355c29b847b0932 0x18b46e7807f143e)) (q (w 0x148429185590aba 0x845d0819b11be 0x38c20284b313ee 0xcf40a6802d0096) (w 0x9341178205193a 0x321412e827f0502 0x8b409680f10286 0xae4035816b18be))) (q (q (w 0x380402081288043 0x16c2a681190092 0x37c46f836d0012 0x8426f847708de) (w 0x8bc116827f0286 0x317c642833d193a 0x534078806b02d6 0x31b40a040218572)) (q (w 0xd146978287067a 0xae40108c990692 0x362010c02d03ce 0x2132010c021005a) (w 0x840a88781093a 0x373c352402d857e 0x12e010880a8083 0x1e62016c02d13ba))))) (q (q (q (q (w 0x1e0452c863b1112 0x12c01682bf0042 0x16e1268a38805b 0x2fc11a805f0101) (w 0x1e04016873c80bf 0x277439e402d8042 0x214452c406b8f02 0x1ae010878100d6)) (q (w 0x1fe096896704a9 0x355c60d84df09b1 0x18b431781210af6 0xc5c2f68713180a) (w 0xae401088ed1b9e 0x3382010c06b005a 0x53c20885e1058e 0x24240a8402d8296))) (q (q (w 0x23c424c4081830e 0x2566708d8708aa 0x2ce0a8815d18e9 0x372a06cc6710fc1) (w 0x4415040e38bda 0x3c600d85728023 0x4664b681d30101 0x222c3c3813b0109)) (q (w 0xa8c08c8b22810b 0x306208cc265053e 0x8a44854141829e 0x46008829c8293) (w 0x222a0aac1630582 0x177c2e440218042 0x67631e8ae282b3 0x1baa0d8c647195d)))) (q (q (q (w 0x8401f41e78c76 0x7ce322870c807f 0x24a0fac63b0785 0x52c053409398d2) (w 0x7de162849c814f 0x85a062c0c507b9 0x53c3ae42098c92 0x86e0ec870a842f)) (q (w 0x29e212cc63b1379 0xd3c015425b8c8e 0x98e19784028057 0x1bd2144c6470755) (w 0x373c05442af8a6a 0x57e321815e8153 0x832019c0d90065 0xcc45c440d98c92))) (q (q (w 0x7de0a581f6841b 0x175215cc63f1209 0x18f439c42bd8c6e 0x17e02f888a857f) (w 0x26ba16dc2bb1a49 0x104c01542df8c8a 0x2a65ff80a88057 0x151217cc4c10655)) (q (w 0x14e427e4315869a 0x55c292882c8653 0x251406185cc8657 0x30ea198c30905ca) (w 0x33541a9862f07a2 0xce62ef85390a6e 0x211a19ec0890049 0xffc37c88290d6e))))))) (q (q (q (q (q (q (w 0x3354317433f83e6 0xdb62e9894486cb 0x12a21bbc31716d5 0xb6c0a8437989e6) (w 0x2a8c3d4877685b7 0x195c5fb437f9066 0x1ac025439986ba 0x1e6446387508097)) (q (w 0x1e1416b86a30d5a 0x9340a3812301de 0x12c01f864d13d2 0xef41a989910f02) (w 0x77c17585e101aa 0xe40f081d90b5e 0x27a40a7844f04ce 0x1ae0258d530296))) (q (q (w 0x48c02884b713a1 0x211422b8833025a 0x2fcc27e856307ce 0x11ec02583f51116) (w 0x29e02480a6873f 0x77c0e98813073d 0xe40f081d90b5e 0x354c0a5814f089e)) (q (w 0x14f4035860f0096 0x275c23d82748073 0x12c126888b1872 0x137c07e837e80d7) (w 0x764025888b00d6 0x6241878b2f03be 0x217c0a58d530022 0x2cbc0ba84ff13ee)))) (q (q (q (w 0x16bc1fa80390022 0x27a40f081d9029e 0x16aa01ccd530296 0xe601c81e103b2) (w 0x113c349809f12e5 0x52c0a780390622 0xe60f08d5303b2 0x222c1de866d1065)) (q (w 0x16bc23d83f50096 0x20fa035c1e103b2 0x112c54a85cd00f2 0x18142d783eb00d6) (w 0x5a40f081d90b56 0xe40e98b9b03fa 0xef4043406b83b2 0x27e14d85d080f3))) (q (q (w 0x5a430785e100f1 0x27e04f84788313 0x183c04f84730749 0x36941cc878e813f) (w 0x27c3c584e50942 0x33940c4887109fa 0x1ac30785e110da 0x7f40b481531aa6)) (q (w 0x148c0e98b9b00da 0xe42d783f50b56 0x22035c1d903c2 0x1ac1328ba51882) (w 0x7640e981fd02d2 0x51c5e140398072 0x1f6c70287cc80d7 0xe7204fc88b0fe6))))) (q (q (q (q (w 0x1e1c3c48751041e 0x19b45f8809f0f22 0x62624186be813f 0x95a0efc48309e1) (w 0x138c61c878511c6 0x9d626f804b0136 0x6841cd84c305dd 0x1e443b68785194e)) (q (w 0x1e0404d87890f1a 0x26e27184df0096 0x12c5ff84e301e5 0x34543a842ef89be) (w 0xfd420085690f02 0xbdc1bc8a2f04ae 0x1e14653839b0c76 0x1e343c887990eda))) (q (q (w 0x1e5a12bcc390f12 0x33a17bc8d509a6 0xbdc3c989730b06 0x5f458343798da6) (w 0x20944a285230f0e 0x33c27387930f0a 0x33e42b481e105d6 0x1db426185df12e6)) (q (w 0x1bcc47986f90d6e 0xdfe46a865e82fb 0xdfa1ccc04b0f05 0x1e241bc86ed02fa) (w 0x5f63c6876d0986 0x139c2348cb90f09 0x7d415285d30c1e 0x1e3426181e7106a)))) (q (q (q (w 0x12c3c3830109be 0x178406841e78eda 0x1044068c4fd085e 0x2eac3a881510d8a) (w 0x1e4c1fa84010ce6 0x2c3c41886d309de 0x1e1c18081e708f6 0x18ec26187890096)) (q (w 0x2c0be87990776 0x1e343b684e30b4a 0xc0422441e789be 0x73a0fac7830c76) (w 0x26840a889ab01a2 0x1e4c1fa816d144a 0x33a431d86d309de 0x130c0f381f50f0e))) (q (q (w 0x5f43cc83bb0f12 0x1db427185a50016 0x11ec41884df0f1a 0x2c0be87990c76) (w 0x1afc26f84e30b4a 0x1e342d2817d0f32 0x34600584df09c6 0x5b6621892308d5)) (q (w 0x31ac0a885351745 0x1ee43a9894c82fb 0x2bec0d780931842 0x24e27d817d02a2) (w 0x8942d789d10ac5 0x5f62bc81af10e2 0x16044338d7d06a5 0xd9c1b881c30866)))))) (q (q (q (q (q (w 0x23640b085ab0c2a 0x310a0f3c5350456 0x16444a141f58496 0x16bc6e085a886f3) (w 0xdfe4fe85770c66 0x247c1cec12901a1 0x7840eb8ba9073f 0x2a740058591154e)) (q (w 0x250c21785c908ba 0xe861a884e309be 0x1e5c3c282b70dd1 0xfc1d2c79917ea) (w 0x7423c43ab89be 0x80463080090532 0x1e04115815d0ffa 0x2d1c54e82650756))) (q (q (w 0x5c0628569085e 0x5445c7834f1452 0xd444a183a10af2 0x2ffa1d5c4df09c6) (w 0x1e621d7c12d024a 0xebc1d8c78d0776 0x247c17343b585c2 0x4b41d843bb9752)) (q (w 0xeec1da823b068e 0xed64a1857902a2 0xc1ba80e108f1 0x2f3c1da82dd1752) (w 0x5c06283a10756 0xd3c00584df09c6 0x28a454e8b8f06a2 0x10bc2e4845d168e)))) (q (q (q (w 0x204448887b68743 0xbac5fa861e8757 0x152a1d5c3ab017e 0xed627780c907ea) (w 0xed40968969122d 0x1cac39b83ab17ea 0xd44271865f0dda 0x17242e98b47017e)) (q (w 0x2a7426f83a1085e 0xadc41743ab869e 0xf1e3ec87cd0787 0x130433183c30fad) (w 0x1bb41da8695078e 0x12c05f89170cbe 0xd441a784e30756 0x10bc2e485d3168e))) (q (q (w 0xeae54e84df0742 0x42c08380430255 0xed66d78124820f 0x2a7426f8b470761) (w 0xa340f543c3922e 0xa3605f8a371b46 0x54416585a301a1 0x2c2718bf5051a)) (q (w 0xe842e4845d168e 0x355454e83ab09be 0x10bc1e1804b179e 0xb9c0778d66851b) (w 0x6dc2608a5105d6 0x2174297879910ce 0xbfc3c684e3017e 0x10bc2e485d3168e))))) (q (q (q (q (w 0xa341d584df0742 0x25a217fca9d1452 0x4b448b85a5060e 0x148400f8478860f) (w 0x61430a43c386e2 0x1b8406843c782e2 0xf1c28c85350793 0xc1c1e1886703d6)) (q (w 0xa3413282ff17ea 0x2d1c05f83a10756 0x10bc5c78a9d1452 0xf22146c4df09c6) (w 0x11c42908bd502c2 0x9941468a0d10ce 0x14d46c0851885ff 0xe86584858102a2))) (q (q (w 0x5441a9816d17ad 0x137c2718c1f1b76 0x11e21d5c265051a 0xd4c2e2836716a2) (w 0x1e0a1e1c00b1456 0xf1e3cb84930e7e 0xf1a1e8c313088d 0x210c23885c90ba6)) (q (w 0x38447683c3069a 0xd4a1eec26904ca 0xeac1ee8a890742 0xbfe17f828d0016) (w 0xe862e4860508f1 0xbfc56f83c910cd 0x184187812885ff 0x13b467c8bf48757)))) (q (q (q (w 0xac407380e50f2e 0x220c350828f052a 0xc3c072c85d0c6a 0x544068878311a2) (w 0x145c290815302ce 0x93413282ff06e2 0x39e281800b09be 0x23441cd874d0955)) (q (w 0x140c3c4878d0d02 0x129c44c84ea82cf 0xa563ed87e50982 0xbfe1888b130c61) (w 0x107c60780ef02cd 0x11c428b84e309be 0x14840c581510ba2 0x39c2e884710a2e))) (q (q (w 0x1e64443878681cf 0x16920b3c78d0f0a 0x36fa1e4c12d0246 0x1e645fa8793156e) (w 0x231429185d30d02 0x11c428b85310b96 0xf7627184df0ba2 0xaa21f3c04b10b5)) (q (w 0x37cc2ff84bf097a 0x20743c687830f2e 0xdec29988ed0e8e 0x164c31342a98a46) (w 0x1adc1fa8bff09de 0xbac215831b1106 0x17c318885d0c6a 0xd4c4218be70b0e)))))))) (q (q (q (q (q (q (q (w 0x62c0a881c50552 0x107c23885210a2e 0x62c1f384e309be 0x11cc23885170a42) (w 0x15f46d8863080bf 0xf744a6805f0126 0x145c290818b02a2 0x17442e584710ba6)) (q (w 0xa3400584df09c6 0x15a41d2405f81ce 0x24e26f8781007e 0x51c0f28237018d) (w 0x4a4095804f025a 0x2c26f84e30126 0x17402587810a46 0x29c1da409381a2))) (q (q (w 0x1e5a053c12d04aa 0x24c1758bf50f36 0x35401f84690c1e 0x5bc14b8009051a) (w 0xd843c0816502a2 0x10dc135852102d6 0x39c02f84710a2e 0x5940a88b1709be)) (q (w 0x11c41b0826b0a42 0x17c073800b086e 0x27ec14d83c28127 0x52c2c185870afa) (w 0xaa619080d082df 0x177c0b783c38c62 0x11dc150416f8016 0xf7628c85210c0e)))) (q (q (q (w 0xf9e23685130c21 0xf9c1d0c3a10a2d 0x17241ee829b052e 0x5941e682a0852f) (w 0x17d40b781511b46 0x172402f828d052e 0x23b41e3416f8126 0x174c0a88535052f)) (q (w 0x10aa1e3c5190bbe 0x161c4fd863101d2 0xd4c2ef83c70296 0x5bc146800b1566) (w 0x24ba074c0930b92 0x5440b8842b00f2 0x1e429a8d8080f3 0x2a241a985810c62))) (q (q (w 0x3ce5ff80f280f3 0x177c0748079052d 0x174c146800b09c6 0x2f3c00380050b92) (w 0x1e6073809302de 0x792074c31901a1 0x25e04381f9012e 0x7fc14bc1d50739)) (q (w 0x25e271800b012e 0xd1c04b81e30739 0x2c163822101d2 0x34204bc3e702e2) (w 0x1941eb80990246 0x2c4d38ba1010e 0x19626f84e30766 0x2e2074c4df0ded))))) (q (q (q (q (w 0x48c2d18171825a 0x1943c080e900ce 0x5c00584df09c6 0x25c28c85310c0e) (w 0x2a3c0a883530742 0x2f403c8a0d15be 0x140038d55016e 0x24c2e4816f179e)) (q (w 0x5e14680e700be 0x247c06a81290151 0x78c1a18ba9000e 0x250c0f081dd18ba) (w 0x1e040a58549069a 0x4b4624891680bf 0x23244798a1c80cb 0x1e636986ed0de6))) (q (q (w 0x138c03287930f12 0x18c55389428127 0x1b45f880a5012f 0x2f627187888153) (w 0x3440548bf50125 0x206c0a881970322 0x137c271878100be 0x148c00b828d0016)) (q (w 0x1e4a02fc4350c0e 0x137c05e8bf500f2 0x5440d782ac80f3 0x31fa054c0650127) (w 0x1e412a80a90292 0x39e6e08c7e80f3 0x149c036801700f1 0x148c02f80e70126)))) (q (q (q (w 0xf2c2af405f802e 0x1dac63f407987aa 0x3a623d811481cf 0x8a4073866d0c22) (w 0x373c63f890b116e 0x2a41f9411589c6 0x138c6e7861108f6 0x10dc06285d08247)) (q (w 0x42c09480548293 0xd3403c814901aa 0x2a41928ab706f2 0x6ec0918609058a) (w 0x454049814b148a 0x2c26f84e303ea 0x10d46e78017051a 0x1e4c5fa8b768153))) (q (q (w 0x19426f80bd0f0e 0x2f615280e7058a 0x1be434780270161 0x1941a1814509da) (w 0x943478928804f 0x8140c2818f0df2 0x30e401383c909da 0x273417080d50252)) (q (w 0x17444e7826905ba 0x11ec234846f08da 0x66c03c80bd0c22 0x52c522881b06f2) (w 0xa3400584df09c6 0x9e05487811b9e 0x364c05ec0d50739 0xa3400584df000a)))))) (q (q (q (q (q (w 0x52412a80e881cf 0x2340178009014a 0x18cc4a1834d01ce 0x74c0da81d503ae) (w 0x373c00b81b303a2 0x23626f84e302a2 0x247c02381e10179 0x2ea42b38561000e)) (q (w 0x2a40138151011a 0x137c146800b00be 0x30e40f5402789c6 0xde418380790252) (w 0x284c0d982e101aa 0x10dc12581f51752 0x25342fa8a0d1a22 0x2c26f84e3004e))) (q (q (w 0x542013cdcf051a 0x244f381b302aa 0x92c132871b1752 0xc9403c839e80bf) (w 0x12c0058379037e 0x9c6ca805f01aa 0x137c271828d002e 0x754085839c8153)) (q (w 0x2c05481d3036a 0x9c6ca805f01aa 0x138c26f828d002e 0x11c0f0839c80bf) (w 0x2ea42b38561123e 0x138c06a805f148a 0x3654146800b09be 0x247c085405f804e)))) (q (q (q (w 0x2f635d83248153 0xed40a380970251 0x354073c0d1012f 0x3654054828d0016) (w 0x138c26f81f5017a 0x9e013804b00be 0x2a402580bd01cd 0x35400581f51a22)) (q (w 0x10dc14684e309be 0x17e01385d30b92 0x4a461c85a503d5 0x138c0df8a1305c2) (w 0x2a66e7800b09be 0x90c37c868f0161 0xebc61c81450192 0x34440258325012e))) (q (q (w 0x2a4125891f1246 0xde40cd898300f2 0x373c522881b02a2 0x137c06a84690b96) (w 0x172421b828d09c6 0x9c2e9805f0f02 0x78407340798016 0x6d468885610096)) (q (w 0x137c06a824b123e 0x172421b828d09c6 0x1e400580270ba6 0x9c0468ba8804f) (w 0x138c02f80790296 0x5542fa402789be 0x17e6ca871b0012 0x17445098ca301a1))))) (q (q (q (q (w 0x2240a3802508e6 0xda4308802b1206 0x7dc1a98ad70052 0x5c005800501aa) (w 0xa345d481bf00be 0x250c2bc81510a7e 0x137c271802706fe 0x10dc13485d080f3)) (q (w 0x9434781f0811b 0x4c40448bf10df2 0x11a4239802b060e 0x283405f802906d2) (w 0x234004807906a6 0x2ea40df819b00be 0x250c2bc8151051a 0x1e0426f84e306fe))) (q (q (w 0x32fc0684029804e 0x7dc015832500bf 0x2f3c2fa846908e2 0x15e40a8800b1a22) (w 0x9c1bf83531286 0xa3400380d509c6 0x1e626f8029037a 0x12c04bc3250739)) (q (w 0x2c0de804500f2 0xa400380d5123e 0xdfc4a18579051a 0x11601384df09c6) (w 0x2c02589b1012d 0xa3400380d5123e 0x138c1bf89430af2 0x159c023802709be)))) (q (q (q (w 0xec2023c029008a 0x25e12a807989be 0x51c17483b501a1 0xac04b81f71aa2) (w 0x247c005846908e2 0xa341a9800701aa 0xdfc4a1857902a2 0x11401384df09c6)) (q (w 0x23a2022c029008e 0x2b5c3088479031a 0x11c0708045141a 0xc00383530a82) (w 0x54400b828d0052 0x9c1bf89430af2 0x342014c4df09c6 0x51c0028d9300ae))) (q (q (w 0x6ec100808700d2 0x2f460b8187077a 0x23c40fb86111a8e 0x34441a985f50a82) (w 0xa40b6822b051a 0xdfc4a1857902a2 0x11627184df004e 0x2403e80d500bd)) (q (w 0x1ff46ca828d0016 0x8040b6804b017a 0xa4115804502ba 0xdfc4a1857902a2) (w 0x9e01384df09c6 0xb045d581850cc9 0x6144f640298a52 0x1141b78900808b))))))) (q (q (q (q (q (q (w 0x52c0148a0d08e6 0x283403280b88053 0xa8405984730f02 0x12c26f84e31596) (w 0xa3401380290296 0x1e0448b80b8808f 0x12c1608ae50166 0x41c1d740578296)) (q (w 0xc9405c805f825a 0x1e0400584df09c6 0x11cc4b240698096 0x57406a80691312) (w 0x52c6ca801702c6 0x1a614680270052 0x11a04bc5b31311 0x283414c86110322))) (q (q (w 0xa3423784730ba2 0x15c150404780d2 0xa40348047008a 0x9c14684df09c6) (w 0x11e05380b88053 0x5c41da40578012 0x138c02b8d9300d3 0x12c26f80270016)) (q (w 0x15e6ca828d01aa 0x10cc100801d0011 0x3cc23c80570f02 0x172450681510c12) (w 0x9c14684df09c6 0x25c014804b1b2a 0x1ac17740578542 0x804004810b00fa)))) (q (q (q (w 0x12c00584df0866 0x1840b880aa80d7 0x138c01280890136 0x29e025878109be) (w 0x24177804b008d 0x5440358781014e 0xe541a6838d01aa 0x137c271860b12ba)) (q (w 0x9c00b828d0016 0x11c423480291b2a 0xa8c04b805706c2 0x15e1cb884a808f) (w 0xa40258047059d 0x4a412b40478542 0x42c03681d303aa 0x1ae219820103fa))) (q (q (w 0x2c0a383b504e9 0x27c3c240a78096 0x26c1da810705d6 0x104456a814707ea) (w 0xb3c06a806b0f02 0x137c271804702a2 0x3654013828d0016 0xa8404b80290096)) (q (w 0x51c095809a808f 0x8940ed81d9046e 0x1ae06a804b0016 0x138c04fc0b90f01) (w 0x2c602580a989be 0x88c0a3812b05dd 0x137c06a805f0162 0x7640ed804b0016))))) (q (q (q (q (w 0x12408540b180d6 0x11c05881508093 0xa46ca8027051a 0x104404f4047812e) (w 0x13c02481470406 0x17c094812b0216 0x42c5e1405f8096 0x18402e8067028e)) (q (w 0x7f4042878080bb 0xbac01c81d903a6 0x2c271805d00be 0x25c02584df004e) (w 0xa40a88d9501aa 0x174414c85c90ba6 0x11c1468473141a 0x2e840d682028073))) (q (q (w 0xe601c80d0808f 0x17e14d84730ba1 0x4ac1da8049125d 0x4a40d6810a80cf) (w 0x88c042c92f03fe 0x19c0a38c5300ba 0x19e025805d02d2 0x364c053841100d1)) (q (w 0x544033878102ea 0x5c00584df09c6 0xe4014804b004e 0x365414680d501a2) (w 0x78447580b880d3 0x5d46c9812903b2 0x12c02e80670f02 0x354034891702a2)))) (q (q (q (w 0xa3400584e301a2 0x365426f8027002e 0x17601c80290096 0x1e0407e85ab0171) (w 0x540eb81d103aa 0x2442b816901e2 0x54402586e1061e 0x3634620817480cf)) (q (w 0x5443038067020a 0x99408c85f5053e 0xe402f805d0e36 0x137c2718d950052) (w 0xa60138017051a 0x1f5c26089e30f91 0xa9451a87d30f9a 0xe5c2e285230c1e))) (q (q (w 0x222c26f8ad708f2 0xe627184190cda 0x283432d8469072d 0x10641eb83530072) (w 0x8140ed81dd05c6 0x300c0d58d5b0c9e 0x24bc00584e30df6 0x88c20c80568073)) (q (w 0xe3a02ec1db03ba 0x1df402a40678296 0x1064050812d00ce 0x75c0ea805707ea) (w 0x15546e7805d055a 0x52c26f800b09c6 0x35404280d080af 0x1415681d50016)))))) (q (q (q (q (q (w 0xc1d9801f0072 0x5cc01184df09c6 0x5400d828d004e 0x52c00b802902ee) (w 0x4a4457805480bb 0x76c111866d01aa 0x364c0058dcf00ba 0x11a402b86070852)) (q (w 0x34442fa8005179e 0x138c00183b30072 0x9c00f80150046 0x6c497828d09be) (w 0x5c014817302ee 0x21402a405d8296 0x19b4445800b01aa 0x15c30384290822))) (q (q (w 0x24bc0028bcf08d2 0x2b541fa8b9b03aa 0x34442fa805d044a 0x138c00183b30072) (w 0x7c00a801b0046 0x9c0a5817302ee 0xa34014801709be 0x6e26f819e802b)) (q (w 0xeca011cd550091 0x373c57a4039809a 0x1e62024c25509c6 0x9542e984ef1392) (w 0xa468880d10efa 0x181c2d5856910a2 0x73c11a83f50686 0x3443be83190092)))) (q (q (q (w 0xa340148d110bea 0x21a024c4df17ea 0x354026c005000e 0x174202ac147076a) (w 0x74c21b8129016e 0x18403e81fd18a6 0x137c011800b0446 0x138c023802300aa)) (q (w 0x54013800b09be 0x5602480d1051a 0x11e06a80b71b15 0x7640f080f70035) (w 0x51c1da8d55020e 0x2c26f84e30cda 0x11c024888b01a2 0xffc14a4055851a))) (q (q (w 0x28c09687930036 0xe3c46d8549071a 0x8c5e7841f08d2 0x138c0778d931aaa) (w 0x52c26f8027002e 0x1044024888b0ba6 0xa41468d110bea 0x15e068805500c2)) (q (w 0x1e4c01983ff0035 0xed4094812d05d6 0x154208806100ae 0x222c00a8781008e) (w 0x174c2fa80d10092 0x2c26f84e31a22 0x51200ac029051a 0xa5a019c1470756))))) (q (q (q (q (w 0x2c019896f060a 0xce1468047002a 0x540198d8f01a1 0x67a00ac28d008e) (w 0x2fd43ba4033922e 0x3bc42880498f1a 0x137c01384e3002a 0x2bc09a806e802b)) (q (w 0x1243a8839b1276 0x1e343c78bf5033e 0x18ec3c8885d0da2 0x8ac6a382d280ab) (w 0x10040a88b570ebe 0x1e6431d805507ea 0x314202ac7890f22 0xd7c00040578452))) (q (q (w 0x37cc08680af07c6 0x344024839b0346 0x1e243c6879117ea 0x217436884e317f6) (w 0x3e2000c4df0c76 0x1dc03a8df3021a 0x1e245fa80d10092 0x18ec00084df09c6)) (q (w 0x373c0fb80be8003 0x43c740499116 0x1e043c180018f32 0x54404682d100ae) (w 0x5c0138029002a 0x373c457819e80af 0x1e0c000878100aa 0xa34271805704aa)))) (q (q (q (w 0xa426f8027002e 0x1692000c2d1002a 0x63412a89170202 0x1b4c275405580ca) (w 0x226c04587f080af 0x18743de82f505e6 0x130426384c90ad6 0x22c438880570e66)) (q (w 0x21744db865f1106 0x1543c981790f32 0x373c26f84e302a2 0x1e045f885d880af) (w 0x814115823d0d1e 0x54402485290c6a 0x34442e985f500ae 0x9c01480150002))) (q (q (w 0x600b828d09c6 0x154c00ac9110f05 0x177c46a8747103a 0x2a02013c0011a22) (w 0x177c01387df0b06 0x400b800b1a22 0x1ac4b988ea804f 0xa34005814b0b06)) (q (w 0xa66ca8001002e 0x95402bc1030f2d 0x1762d783f5077a 0xfd43a081030b9d) (w 0x150401585b104aa 0xd4c0a8846908e2 0x8417586250b92 0x1742c08781007e))))))))) (q (q (q (q (q (q (q (q (w 0x414680290166 0xd4c1de8d3a80cb 0x2c65f809a80cf 0x1940a880670096) (w 0x2cc023805d0b02 0x9c0148001051a 0x26c247847c80bb 0x9540a38047007e)) (q (w 0x2c115823d0f02 0x840258001051a 0x1740a882050052 0x54202ec0270052) (w 0x1742ef8b2b1302 0xa3400580270052 0x11403240278002 0x11cc01481e902a2))) (q (q (w 0x1724688862f08d2 0xa3400580270ba6 0xadc19a40278002 0x2032014c2110f2e) (w 0x18d435b8029198e 0x1962014c021007e 0x2cc114820504aa 0x12c01080290f02)) (q (w 0x24d43c240218296 0x1c1c3c4878d0f22 0x342014c04b0f86 0x2cc114814708fa) (w 0x18c42b480290f02 0x4005802105d6 0x12c01384df09c6 0x8614680470296)))) (q (q (q (w 0x56402ec469167d 0x25ca010c0010042 0x26a032ccf9132a 0x5d40238d930252) (w 0x317400b828d03fe 0xaa431881dd03c6 0x4010800b02a2 0x4a4177406789be)) (q (w 0x18c40f1828d008e 0x2c0a880270552 0x137c01180010042 0x1a610e86608047) (w 0x12c01180671b31 0x84005806502a2 0xa43c040238002 0x774011805f0386))) (q (q (w 0x54415486310ad2 0x137c000800b0042 0x124c417402189c6 0xa647687970047) (w 0x177c02fc5d30b26 0x8401380011a22 0x1e3c5b4879680cf 0x23b43c98747103a)) (q (w 0x1ecc488880c80d7 0x18c44a3834280df 0x81401e883280eb 0x1c44412859d0bf6) (w 0xf61ff82a50cbe 0x20742ca84930bf9 0x167a03bc8ed0e8e 0xffc01e80771466))))) (q (q (q (q (w 0x1bc476865f0e22 0x23b43a3881d00d6 0x19c3cb85d30bbe 0x8468885df002e) (w 0x1f8a01ec001004e 0x207401e87ad1222 0x174c2ef88ed0e8e 0x138c01380211a22)) (q (w 0x1c5c03a40218002 0xc7409088af0f26 0x2c27180d111da 0xa9401440278002) (w 0x9e68885d3004e 0x9e013805f1a21 0xb7a014c37f14c9 0xf63ee87ff1002))) (q (q (w 0x1e1c02fc2b7104d 0x245c01e8793156e 0x137c01487970096 0xa400b802709c6) (w 0x138c26f80010042 0x159402e8064804f 0x2c010802702b2 0x11a44c140218002)) (q (w 0x2c2ef815900ca 0xc4c06840278002 0x84005862f007b 0x1b6c3c8405d8002) (w 0x1f541d487d280cb 0x32fa033c7c90f9e 0x52c2c083530056 0x1e4c249833e8057)))) (q (q (q (w 0x222c03387890f2e 0x18c401583070b26 0xac4614406b8626 0x1e0c3cb87930ea2) (w 0x63c19e406f8f1e 0x19203ac227030a 0x30bc3c4878d11aa 0x1d41a1819500de)) (q (w 0x66c0358969027e 0x22f417185690012 0x11c06883130c62 0x400b828d0016) (w 0x8404684e309be 0x17142388473004e 0x20f44bd406580ba 0x11cc02e85c500ca))) (q (q (w 0xe0c20b405d8042 0x16ac2d88581077a 0x1ae52482c880cb 0x1d61c18353079e) (w 0xd342c681bd0775 0x1ba03bc00306ea 0xa340058075014a 0x44c48027002e)) (q (w 0x741a983d50042 0x19403b886706d2 0x138c26f8017051a 0x431280210ba2) (w 0x343cb40758b92 0x1744126878311aa 0x9c01089890ba6 0x1ac03a85c9054a)))))) (q (q (q (q (q (w 0x2c0c681950326 0x26240a580270002 0x1632006c02100ba 0xb9c53d802b062a) (w 0x1e4a015c14b0382 0xb841d7806704c6 0x15a401580290776 0x1e04291803d0c62)) (q (w 0x31f410081990b26 0x138c26f80010016 0x3400b80270ba2 0xc146804708ee) (w 0x3840098019003e 0x84046805d1312 0xe5c04e80d08007 0xa42bd824706a6))) (q (q (w 0xa3402384e309be 0xa600580010c62 0x4b4015ca3500cd 0x289c1ea82470486) (w 0xa4087839706a6 0x138c146888b0b26 0x18c41028017004e 0x1c8a014c00b0002)) (q (w 0xa411d823911da 0x5c013814b09c6 0x384009801908ee 0x644010808d1312) (w 0xf402e87810006 0xaa009c0210002 0x222c2c9802984aa 0x4c33d822b0452)))) (q (q (q (w 0x7c00c8003040a 0x262404684e301c2 0x5c013802100ba 0x81411480288007) (w 0x1dc433801d1986 0x164c44586310296 0xd4c2a080648027 0x4a00fc5810456)) (q (w 0xf4318801f07da 0x138c26f80010016 0x9c01089890ba2 0xc23c800d002e) (w 0x1ed2001c28d00ba 0x55c07240138046 0x222c2c980130f1e 0x8ec11c806e8027))) (q (q (w 0x1e0401e80130686 0x400584df0006 0x17242e985d1049a 0x5c01380211312) (w 0x2001c05d001a 0x23c2006c021007a 0x127c1a6858d0456 0xa3426f84e302da)) (q (w 0xc0a580270042 0x2c000800d0c62 0x1e3c41b8796803f 0x1e042c983af00ce) (w 0x22409f80d08047 0x25a41a18187004a 0xeec4e682e10046 0x138c26f88f10b1a))))) (q (q (q (q (w 0x11b4237847b0296 0x18c400b80211312 0x17440058001001a 0xe4c1a6804708d2) (w 0x9c146801f093e 0x1a9c03340238006 0x208c2c983af0d5a 0x1b404481ed0472)) (q (w 0x66c4e682e1004a 0x52c476858d0776 0xa60c282050f02 0x8c014823b0025) (w 0x11c24f834d0726 0x34318801f0f02 0x17244c4824d0ba6 0x11a4237846d0ba2))) (q (q (w 0x5c146800b0006 0x8427184df0002 0xbfc0a84003804e 0x7e5d88150801b) (w 0x2cb431785d30025 0x54416583110f02 0x7c006824d04ca 0x18c40ee82ac801b)) (q (w 0xbfc18881ab04ca 0x9c001800d02a2 0x137c00b80010042 0x51c09540018016) (w 0xc1c03c400381aa 0x42e1836504ca 0xc1c1d8400d8016 0xe6c5fa84da8027)))) (q (q (q (w 0x222c336819e802f 0x193c0a88223115e 0x137c2718c030df6 0x42e1836502a2) (w 0x1b14001401f8016 0xf142a483cb16ce 0x2b5c24a84971a9a 0x137c163860f0c1a)) (q (w 0x158c02189d08043 0x8d42bc81e50b5e 0x158c1e583ac8047 0x92013c1e30086) (w 0x224018846f08da 0x241a6877d12ba 0x138c02883ad16ce 0x102012c2e709be))) (q (q (w 0x38400c80a517e2 0xe5462c838708f2 0x158c56b860b12ba 0x9c012847f1a32) (w 0x13ec0b980210046 0x171c0a884df09c6 0xb9c1b2826504d2 0x170c00f8781001a)) (q (w 0x1a0200cc00b0002 0x1e246e7878d002e 0x34200bc255115e 0x137c00b80b90efa) (w 0x376448b402189c6 0x137c00b8021025a 0x8d438c401789c6 0x33842988495058e))))))) (q (q (q (q (q (q (w 0x6427e801713fe 0x3bc006801f0f02 0xd94132815105ce 0x3600580010b86) (w 0x1b4a009cc810025 0x2fd43c98a6f1636 0x138c3c4878d0d02 0x376412a401789be)) (q (w 0x4c00b812d122e 0x6cc0eb890b09fa 0x13d426f800d0336 0x170c1b2826502a2) (w 0x342006c00b0002 0x5440068013861e 0x6cc00982e2801b 0xe3a009c151001a))) (q (q (w 0xb8c54a890b0e32 0x354c298843f005a 0xb8c0d580a8802f 0x138c00b80d1061e) (w 0x2c0a8800d05fe 0x5e000801309fa 0x30aa00cc6090dcd 0x41421785370efa)) (q (w 0x2c4e585cd0c16 0xecc37d84fd181e 0x75c26f84e3117a 0x6418282e303aa) (w 0x2ac4576401f9172 0x342010c4790a3e 0x841b880239122 0x6400f85c10c0e)))) (q (q (q (w 0xb8c0eb890b1902 0x303c00b88b9060a 0x4c27e8151001a 0x1de417140178002) (w 0x660968917060a 0x137c00c80170761 0x2c0a8800d05fe 0x5c5698022802f)) (q (w 0x13f40a8800d181e 0x1ca006c0010026 0x1c145dc8a6f0336 0x100427786ed1192) (w 0x2fd442887510736 0x4e3c4878d0d02 0x371200bc4fb0125 0x2144068819f0efa))) (q (q (w 0x544271878909be 0x6452a80d08033 0x7743e3401982a2 0x6418d863119f2) (w 0x660a8800b0096 0x7e67c81e112e5 0x88c3368ab702cd 0x860a88205044a)) (q (w 0x5c011c01309f9 0x95427a8021004b 0x95427a80228043 0x1e0c453878e804f) (w 0xc22e8cee8053 0x95c5d6812b04d6 0x9c0ed81d9048e 0x1e045f8802909f6))))) (q (q (q (q (w 0x2c26f84e30042 0x222c006800102a2 0x8a001c019028e 0x95400084f509be) (w 0x8600184e3040a 0x15e42d783f5033d 0x222c0a882730042 0x81412a84df0032)) (q (w 0x943c040218006 0x95400182050042 0x427a84df09c6 0x1e1c15586e88007) (w 0x1e0c3cc8bf50f0a 0x6400685690043 0x2645d6402389be 0x2e6421981d30012))) (q (q (w 0x16bc03085110b4e 0x13f450582570b56 0x15bc01040258446 0x8c01280278f32) (w 0x5c00c800d0016 0x400181510446 0x9a011c4e309be 0x1b410085110aaa)) (q (w 0x13f400680190046 0xc0a88223002e 0x67a00bc00109be 0x15a43c98a830176) (w 0x2fd43c3802106b2 0x5c3c087890f06 0x3426f84e30006 0xe00c89171116)))) (q (q (q (w 0x1e1c3cb84930921 0x7c00bc593122e 0x640a8800b0006 0x1a040d08a6e8007) (w 0x863c4878d0f0a 0x317c3e187810e0e 0x13d42be81dd09fa 0x255426f84e30786)) (q (w 0x2ea011c00b003e 0x143410280258ad2 0x1e1c014c907057e 0xae3cc8bf50f0a) (w 0x8c48b888b09c6 0x246c3cb402389be 0xbc417c879b0f26 0x2fd43c287870d02))) (q (q (w 0x245c3c4878d0f32 0x1e4c10e8750805b 0x8c00140318f0e 0x40a8800d0032) (w 0x261c70482a28007 0x36001815d1abe 0x7f42ac8973002d 0x200c000800d0016)) (q (w 0x57a00cc0030452 0x1e5c3c987470a4a 0x222c3c187870f1e 0x61c5838c2f02a6) (w 0x427d80190316 0xc1148803001a 0x16c42ac82cc8033 0x125412440238b5e)))))) (q (q (q (q (q (w 0x8c1fa8032807b 0x10626f82291116 0x640208ab70065 0x138c1148803001a) (w 0x13ec445800309be 0x149412d400d8002 0x663c385930f2e 0x25cc01e898115c1)) (q (w 0x67c00c80338bbe 0x1d4455b8793043a 0x137c27187870f1e 0x13ec44580030016) (w 0xca020c66d0002 0x102019c0030016 0x6446de4041801a 0x52c6488653053a))) (q (q (w 0x17c3b0404382ba 0x1a45dd40478ed2 0x11c10e878f0f2e 0x19b400084fb1116) (w 0x203440b8ca4808f 0x138c457866d008e 0xc02080430f0e 0x34c2020c00d0002)) (q (w 0x5746a78c610ab2 0x214c5fa40438456 0x20cc286847b08f2 0x19b4445800b09be) (w 0x15740438c5b003a 0x138c0fe84330402 0x146617819e808f 0x222c26f80470316)))) (q (q (q (w 0xc020822b0cda 0x8c1fa800d0002 0xc020822b0086 0x142006c00109f6) (w 0x8e48b888b09be 0x6e48b888b0035 0x1da43b0815702bd 0xcdc6b686b10eaa)) (q (w 0x66c44587890f0e 0x1062c989171b06 0x179402083bd0745 0x6c09e892705d6) (w 0x138c01185230a82 0x427d80030016 0x249a011c00d0f02 0x2b2c14e83250b86))) (q (q (w 0x1060a5818b032a 0x25b444881631521 0x16ac19683250ab2 0x40058041185e) (w 0xe92020c0030296 0x16ac2b4855910ae 0x67a021c03f185e 0x1040218541027a)) (q (w 0x222c00184df0046 0x245c3c0800109f6 0x249c0b34023801a 0x13ec58a8a4d0b86) (w 0x1060c68205122e 0x10e48b888b033d 0x1e1c3c7815705b1 0x15d431882eb0f06))))) (q (q (q (q (w 0x8f45f880410086 0x137c2718023040a 0x13ec44580030016 0x8e00687810002) (w 0x6e01180330035 0x8e2d781910b51 0x245c26f853f0761 0xc00d83f50746)) (q (w 0x11e48b83b08083 0x6340238ad70c21 0x8c2bb80410b62 0x137c00d83f50746) (w 0x2adc021401b8006 0x62011c4df09c6 0x1e3c55b87930422 0x8c019859300ce))) (q (q (w 0x1e0400084fb09c6 0x6600d800d122e 0x2adc3c9805f0f2d 0x13ec27180330f1e) (w 0xfc00d89170002 0x8e00687810032 0x2784132846f09f1 0x1494108879702ce)) (q (w 0x31c55b87930a46 0xfc26f84e30f1e 0x245c00d80190046 0x427d800d0f02) (w 0x1c14010400d8006 0x18bc17583370d5a 0x13c200cc88b0172 0x232444183e11bb6)))) (q (q (q (w 0x28435686b500da 0xc8c02c8117066e 0xfd454a845f05d6 0x18542d880650c5e) (w 0x11b41b880090032 0x64c01f851f06aa 0x1e0415282c1032a 0x170c2e382670166)) (q (w 0x114151897b0542 0x13d400584df09c6 0x13f40b2888b0296 0xc48b8001001a) (w 0x82451f82628033 0x18bc2b482eb0f26 0x170c01f80b90c56 0x654219829d0f02))) (q (q (w 0x147c29185350322 0x11bc23b89871606 0x138c0b289170032 0x13f4001800b09be) (w 0x155a00cc001001a 0x1a043c2839b0342 0x13f444584f50f1a 0x1e2426f800d0002)) (q (w 0x11b4308401b89c6 0x9a010c5390dca 0x1e0463b8021002e 0xc00584df0036) (w 0x64000800d09fa 0x8e45787ae8037 0x222c0388a350ee5 0x2d541d883d10b26)))))))) (q (q (q (w 0x6426f82050322 0x13f448b81610036 0x138c0008003001a 0x34452d8012804f) (w 0xdc462d84790b82 0x9c2198201010e 0x13d400584df09c6 0x13f448b81610036)) (q (w 0x4e0008003001a 0x282c06883d10761 0x245c00d84df0452 0x4001800d09fa) (w 0x4c23d8022804f 0x4e2718917004e 0x1e243c685e90d01 0x23241f0811c8047))) (q (q (w 0x21ea013c6ad0d6e 0x1f243e887d305f2 0xfd401383370f9a 0x111c03182eb07ae) (w 0x222c27a800b01a2 0xd4c152835505a2 0x1b448b803d06ce 0x234c2c584df0072)) (q (w 0x260c2e185d30296 0x10cc04386e508da 0x846bc84e3031a 0x4c29c8b550036) (w 0x3427e800302c2 0x138002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605831139508),(1,133605092655272),(5,16309264599),(6,1094503916497273012),(7,846849518089030855946956030024),(8,1121499123901980838),(9,8966198601943797366959),(10,206720400826484),(11,1139547059932102838),(12,1094492919837417652),(13,8966198601943797416116),(15,1139547611231649965),(17,73450766919248753231413290),(18,113261509714001),(20,62264402639636807461330976),(21,76170370343984864208879648),(22,76171292793792835364585658),(24,131954281414705),(26,7932924208295196278922),(27,127557845844088),(30,1121529912308179113),(31,12281446447),(34,100617193595030),(35,138555109884096),(36,16912818305),(37,1581239),(38,113259563843727),(41,130305953980587),(42,16711491617),(43,16643653664),(45,11585361508390912098363),(50,76473450466220498912600240),(60,138555109859360),(61,4464634533977927385120),(63,132504104640545),(64,842274846687944858),(65,932341341542989970),(74,9187564043225508806832),(86,76473745663680668939722921),(92,623994323983066660777060851744),(93,129756197945425),(96,981883135527706767),(97,121510397894811),(98,8486475169636828995731),(101,1121502421430018193),(103,139104932995244),(104,16309215388),(108,626454483561248791036602744864),(113,9335174029561348759733),(122,111225787599529898595065903),(128,869295894494945425),(131,544759510679549847462451773586),(132,3383607),(136,1085482423054246044),(144,1139516820946133137),(147,76473745663672971284644009),(151,128657490829387),(153,1139547610761617589),(160,9335142475223409205418),(172,1139547611231699154),(173,10847144907794660253719),(190,8892389109301029232813),(191,891425031574052344718489616454),(196,68725584355360),(206,11806479192865622130720),(207,1135026961455382560),(210,1932092624492609558),(211,32038452888361113923944458),(212,4362526768),(216,11806425149670160719904),(228,14362787863),(229,9298028311793626349724),(239,1585337443417718816),(243,73451135926201571194822825),(249,1585329197147611168),(251,136905372475561),(262,517249968773450285720801619279105248075823),(265,131951059410991),(266,1842034374364004401),(267,9335137971623983227054),(269,76473745411448850015985837),(271,33851841631294956146851856),(288,76473745663667472048791724),(290,8855504605810728960144),(298,1179681),(300,68725382578205),(310,73146948904731627220058258),(315,12765628834750780792858),(324,96722588789153246367678496),(343,75264598474125004770779305),(348,544997684231733304),(350,563016481593196636),(351,563009333223759931),(358,8597218666330316988586),(365,76473745650164369345314984),(367,62128313196576),(379,193530690240544),(382,626472924439766858985140256943),(390,71333523232276441975726225),(403,8929075414271926919334),(404,1121524965713928361),(405,38690090848697359882706991),(408,76473561196225635710099634),(409,8855473083357954695207),(412,76473745663676820716421307),(421,186372858675272),(427,4722758339472834953238),(433,27381145676),(437,16644751449),(438,1139531664957333621),(441,139104395591853),(443,1139544311153041589),(452,9187577560622870315189),(460,1581110),(465,1139543212648169641),(472,138555109883936),(476,36271648864101102147436584),(480,12953559227),(489,9187564034978970435768),(493,12987084338676909056032),(498,8080516178031825715357),(510,4722911482202070597687),(515,391857152744497207),(517,132505379938511),(519,1085495067438227601),(520,1121528812594897041),(525,1139544860908757149),(534,846853145309220565352855535686),(537,96768768655499),(541,9335174031211085840553),(543,1121528813870252205),(546,1139543762806513837),(550,576529477887721504),(556,5132053810958133322158270595850272),(582,15772475506),(584,76472675203001665288863776),(594,2920983927918057883870672034463772),(600,124528251687765581851271200),(615,139103053766856),(622,1585329197147226129),(636,1121496924475957398),(645,1612380482799722566),(646,70374918848544),(647,4722884447410435317786),(650,1121530463808782505),(661,4706091010450892527194492555943958),(663,3514715),(669,1139544860908789941),(681,139104395559032),(690,9335174031210683580598),(694,8929070911222122463402),(711,869292046204280988),(715,98967926202513),(722,1277985),(732,921139219441970303187357958226),(734,576524531696025650),(749,9335174030110903435433),(764,131947570069583),(778,9298244509318174343337),(788,9335137998013873062076),(794,3539072),(805,3099395317538511470598),(808,828762948562706601),(809,1121496924341788841),(810,224853617901608),(814,3547451),(815,3383424),(817,138555109113945),(819,3514649),(820,3547417),(826,3187015),(827,213310893555784),(828,3186983),(830,576487143736950822),(832,16309346410),(833,61151627840742612990421985607289143313),(835,508942495779250208),(838,2031705),(840,1139544861915488429),(841,1139547611231617208),(843,133604757184693),(844,3449175),(845,3449143),(848,3547447),(852,7707912406611389056432115045597244),(853,9335169514413695025309),(855,1094503917571219657),(859,3547457),(860,222656742391880),(863,68725584363552),(864,224306009833544),(866,1085496716772614289),(870,616564265157791339876579729574),(871,3481935),(875,3383639),(876,316947410068982056475947171862),(877,4722852930459380867114),(878,3514711),(882,1121523314097250473),(887,1085494517749383337),(893,106115422871725),(894,3449191),(895,3481959),(897,1121529913448865973),(905,9335174029561348718773),(910,76473413397078220452782240),(911,3416435),(912,3449203),(915,13577366650333239451665),(919,563016481593032760),(922,9335169527061367193785),(925,9003105606939157643476),(927,576527280542253111),(928,576496490458251296),(929,62128581705807),(930,576529479565672540),(931,3440768),(932,3473536),(933,38689869442725882091987023),(946,846816880043501910492797386774),(952,981886983817895994),(956,869298094256513184),(957,8965964399368870363290),(958,106114483200145),(984,4722830402015615115286),(992,626472622208523650349258973356),(1025,1058442681200550027),(1028,1966209),(1034,128650578813027),(1036,8929278100444950724658),(1039,3088705),(1040,4169450597799847788561),(1042,1657386792527921231),(1044,4464634531778367258656),(1046,4722911475605000609830),(1047,576527280542253112),(1049,70374650413088),(1050,562998336295469085),(1053,16107307089),(1060,576522881690370096),(1064,2064513),(1068,11806425149669892284448),(1070,3506304),(1074,124523824041323385426673696),(1075,1094477525801844870),(1080,1085496714558021771),(1082,139104596893867),(1084,1139547611231568050),(1088,103914385932352),(1089,3514721),(1090,2892097),(1092,1139543209829400749),(1093,1572993),(1099,3416379),(1102,1040432131049119914),(1104,3481903),(1108,64685131804301781553561614),(1117,1139516821147631770),(1121,1085473625686343855),(1130,2031745),(1132,1085494517078286505),(1141,9150670557827942449320),(1142,16644964481),(1144,132505715417264),(1145,3481969),(1152,9298244509318241452204),(1156,102816753819802),(1160,206716307144759),(1161,138555109056627),(1162,1053944579265749130),(1163,1572897),(1164,1139543212648243404),(1168,9335151511563211866289),(1173,9334899248403575406624),(1174,3481963),(1177,1139544860908855477),(1181,4722848418613416312911),(1182,139102986403949),(1186,1139544860908855483),(1192,13208386729564038815782),(1199,132503030833168),(1204,9150454358654328406176),(1207,869297544030929050),(1208,139104060383445),(1212,9150454358654328373421),(1215,76473745663680668939780263),(1217,136905573990569),(1222,70374918914080),(1223,576511335945879578),(1232,1121528813870252208),(1233,1135020365459718225),(1235,130303873360038),(1237,9187564045424129376432),(1238,136902151184556),(1243,3408000),(1257,576491542320398358),(1258,6174736449),(1262,139104932995265),(1263,109413756493959),(1266,8006850813222993854608),(1268,8486331036855090659496),(1269,1139543212648112304),(1272,116010826260627),(1274,74962293209700666021634215),(1284,1121529911972389045),(1287,1695834),(1291,1121528814205984976),(1298,132504104632497),(1301,9335151511563212128460),(1302,1842040971433844776),(1304,9187347838004714799261),(1306,576496490189815840),(1310,1121523862846480534),(1316,1139540462862344379),(1317,563012083009585200),(1318,8486331036855090684078),(1321,576496490458316832),(1322,106114483200033),(1325,1139544860908806301),(1328,188022327492663),(1329,846779546095444138),(1335,13355924648408021327914),(1336,76473745650166570851860680),(1337,114907555790880),(1338,75264524642109967228846280),(1342,121510666248348),(1345,132503232192657),(1346,1058442681200779430),(1347,130302598029450),(1350,1085473625686147105),(1353,132506990485680),(1355,1085495067505336465),(1356,121506840666256),(1360,1504253408134668358),(1364,62871780364736984255660168),(1371,16107814993),(1372,9335174003719671251113),(1374,1058449279075721355),(1376,8633923006042299809964),(1387,136903762043084),(1388,75264524642109967430238414),(1390,9298280542513911234761),(1395,1139547610493149365),(1397,1139547609687875765),(1399,8929070911221921120426),(1402,1080977168857268256),(1407,1139539913106366621),(1411,1139547611231748280),(1415,1121529912375042229),(1423,14564376781),(1426,1121529911972421813),(1429,76473745663681218024734920),(1432,76473745663680668939780273),(1437,93696068076206599713513494),(1439,9335174016363987919017),(1449,1121502422705234089),(1453,12618090910408166268950),(1454,12618090910408166268998),(1456,1139547609419415733),(1457,1139547609687883957),(1464,1058449279075877039),(1465,9298280541960329830545),(1477,102816485294234),(1479,133605831155925),(1481,138544572727328),(1482,1058449279075868826),(1483,1094503917571219669),(1485,1085463729074946190),(1486,981904030141407378),(1487,139102986346675),(1491,1094478076094881962),(1498,128107668996300),(1504,15503081578),(1516,1040450824424702118),(1517,11437499272096421175334),(1530,16913219677),(1545,1094503917638443174),(1546,102816753819818),(1547,101716571013289),(1554,1053939631262097546),(1561,136903225057464),(1563,126457662332999),(1564,138553096110173),(1565,1139547611231781052),(1566,9335151511563211866284),(1567,626471413208682846405227020459),(1569,71032730812578761746538634),(1570,1058470170803527855),(1571,1058448729185837225),(1576,6899893028269067485329),(1578,96217066512527),(1583,1040432681274704047),(1589,1085496717980590253),(1591,1753177),(1592,35737886392352),(1594,8633913992795529773222),(1598,1139516821147680944),(1605,106115557187617),(1611,846779546028318867),(1615,66526628151328),(1618,66526359715872),(1619,85768014356507),(1620,193522167414864),(1629,138553095553056),(1630,1067480117562171565),(1632,9150666051479267508263),(1634,222659493994568),(1636,4612104892779514535976),(1637,6863017558368784269427),(1641,13208337187768711438383),(1643,316947410032075056976199131158),(1649,623997044324487282614945054891),(1652,1121529912375124149),(1654,9335137998015349260457),(1660,1139547611231649980),(1662,576510785451458589),(1666,76471457997153916479946886),(1667,1121502422705283232),(1671,9335174031210683621558),(1673,1139543212648169648),(1675,1062978718233125037),(1678,941366133386502310),(1679,139104060121269),(1680,1139543212715114672),(1685,508942496047685664),(1687,103916131229862),(1691,119855156756512),(1695,932341891634348167),(1696,75264229273503114548084790),(1697,3288653839),(1701,66497856824778177679360139),(1707,1121530462466654392),(1710,70374918905888),(1712,76473745663672971553325268),(1715,12766200854575686836250),(1723,119311173255368),(1727,139104932995217),(1730,9150404786065225777184),(1731,1121528813870317752),(1734,119857237680263),(1736,134702188298408),(1741,9335174031210683146397),(1746,737358),(1761,108203104088588605979025455),(1764,576527280542244920),(1769,1080963428250927248),(1775,9335174031759029797048),(1779,11437733490063571353655),(1780,1121502422705209504),(1795,797205857883873312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2047224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2e4155831301b1 0xffc108878301a2 0x137c48b878709c6 0x1e0400d800d0f26) (w 0x138c3c480190026 0x6e2e18ac08027 0x1292010c31314b6 0x8430a8bf5047a)) (q (w 0x1e3434080d1021a 0x222c0a5800b09be 0x13f400981e7122e 0xb44001800d0002) (w 0x2cac15788f08043 0x5c01e843b0bb6 0x6400180130016 0xb4006800109fa))) (q (q (w 0x13f426f84e30042 0x138c3c4800d0002 0x2514184801a801b 0x1e140d080228027) (w 0x1e0400988d50d02 0x138c27e861503ce 0x52c27a800b09be 0x400181f70476)) (q (w 0xc743144001801a 0x4e11d83a313d6 0xbac0ca87370d51 0x4b41a383490cbe) (w 0x4c1d8879917ea 0x8ec26f88d501a2 0x3400181f70002 0x4e18e80d08003)))) (q (q (q (w 0x1e4c3cb849305bd 0x33e44b4812d0f12 0x2c27180130096 0x1d0a009c001001a) (w 0x2fd412a80cb0d1a 0x2adc3c980d1033e 0x426f84e30f12 0xc0098049001a)) (q (w 0x178c2f388108003 0x2c49987988007 0x4fc61c400d8002 0xac4414807b1346) (w 0x1edc1a2812d0cc6 0xa142f382870006 0x138c00685d30bc6 0x17e2001c00109be))) (q (q (w 0x2fd41d8807f0926 0x3630987970f12 0xd14096847b1a6d 0xb0c67484690d2e) (w 0x138c26f8003001a 0xa43c240038002 0x179c20d400d8f32 0x5e08381248027)) (q (w 0xaa006cbf50019 0x9f41308017025a 0x137c271825f04fe 0x34400980031116) (w 0x263a00bc00b0002 0x3bc1d88b25083e 0x2fd4006830b05ca 0x5c445878d0f0e))))) (q (q (q (q (w 0xc068800b0026 0x245c27184df0002 0x245c03c40038006 0x18bc2348b0f0096) (w 0x11cc14f82850506 0x2c000800304ba 0x28242f380468017 0x12c12e800b0b9a)) (q (w 0x626f80010006 0x1a7c001c3550349 0x3609c88328017 0x142a00bc5e30711) (w 0x35dc2e640198a46 0x6e0a885e7173e 0xb5401d81c7034d 0xadc3cb402185ae))) (q (q (w 0x9e11586508047 0xa60968347122d 0xa60148c8b122d 0xa6014822d122d) (w 0xff2015c2b10f05 0xe6c1ef402d8846 0xe62ef89828067 0x1bba01ec4870961)) (q (w 0xa1429d40418476 0x11e2da8adc8087 0x1b5c0848b3b08c9 0xedc1df85508093) (w 0x33e4120869280a3 0x17631d874480b3 0x16202fc4811065 0xd7c3254059803e)))) (q (q (q (w 0x109c2108a6f0076 0x9dc1f1805106fa 0xe6c019893b09ee 0x14bc3a4892d0d9e) (w 0xc0c5d3403390ba 0x5440568ab88077 0x1abc1a940518076 0x10040064061972e)) (q (w 0x18e36e8464801b 0x19e3ac84dd0fa5 0x1a642c888503e5 0x1de2035c63b0899) (w 0x44137406f9a0e 0x183c0ba80c50502 0x1b02038cd8713d2 0x263441984bd07f6))) (q (q (w 0x217444183db06c6 0x82c15a8a3480e7 0x52c0c58c7480eb 0x1e625d849080ef) (w 0x338a03ec13719f9 0x244278407f8a62 0x121c248408581da 0xc42e4087856e)) (q (w 0x12f425f86768007 0x1c4437686828113 0x2360178aa88117 0x19446c8c371151) (w 0x16c41fa840b06d6 0xa142f282cb032a 0x43c581c90662 0xd0c37d89ad0096)))))) (q (q (q (q (q (w 0xc2453182e100da 0x1e5c4768dc880cb 0xd0c4d682a50f16 0x2dc40328c3d0ba6) (w 0x19600083090df6 0x1b74233851f186d 0x1e0c24382910d3e 0x65469f801d0f2e)) (q (w 0x22ec3bd824d10ce 0x6dc15281f900ca 0x1bec4d6878b14c6 0x12c0e483090686) (w 0x179c198401d8002 0x2040c382e102a2 0x19400e820080cb 0xd0c37d8a630002))) (q (q (w 0x17144a2401d8612 0x179c61f40658186 0x89c11081510076 0x76184801d045e) (w 0x251461e8a991729 0x54438e822d0612 0x1e5a01dc22f044e 0x22c3c9406d994a)) (q (w 0x17b4476865f0ea2 0x54438e812d0076 0x8141178227045a 0x61c68e85b08077) (w 0x4440464081832a 0x29f454381431b1a 0x54448480430226 0xd0c1a384e10102)))) (q (q (q (w 0x1f040db87350612 0x12c17e856d0372 0xc2400e803b0686 0x10c25784e48103) (w 0x3fc13640439212 0x2642728143009a 0x6540c385b10402 0x1f04040804302a2)) (q (w 0xd1c17e856d0372 0xc24025803b0686 0x6ac0a0403b803a 0x76025801d0076) (w 0x357201dc80915e9 0x4b4222878b1012 0x75c52484bb0ef2 0xc240258141029e))) (q (q (w 0x7442ef89788087 0x136184804b10ea 0xd141a3821b12d1 0x2060a783090096) (w 0x292467c824512f1 0x2a640a583090096 0x7463e88890466 0x10c026896f0102)) (q (w 0xbc53980a48117 0xd0453e8d8d0182 0x50c61d81e30976 0x277467c88090226) (w 0x25bc0a5814f0596 0xb8c040812d0116 0x12c1848043009a 0x3340c183b8805f))))) (q (q (q (q (w 0x3ac07688250eda 0x1bcc33488f30f26 0x11ec27687890df2 0x138419c837b0c16) (w 0x71401784cd099e 0x30ec2b484bb0bee 0x202408981c90a06 0x5642ef869109fa)) (q (w 0xb2c4ee8cf900ca 0xa944b7814b029e 0xb8c040812d0116 0x12c1848043009a) (w 0x15942ac8050805f 0x177c61d8c3d1a1e 0x277401783090096 0x11ec404898c8087))) (q (q (w 0x63425d89dd0c22 0xbc0a88ab90322 0x12c5778779025a 0x17b4026c3090086) (w 0x13413d8d5680a3 0x2d4069404d80a2 0xb0c145406588b6 0x5442c78ab88103)) (q (w 0x1bc08980650102 0x14402682e505c6 0x2082026c02f0612 0x15a43a887930906) (w 0x2bbc3bc812d1492 0x2774025830915d6 0x8e410280430f16 0x13457581511572)))) (q (q (q (w 0xcac3c74043805e 0x1e0c3c9879711da 0x10c00e878b0f02 0xae43fc404d8096) (w 0x143c25787f10fea 0xcc407784bb0f2a 0x9ec48488ed128a 0x25a41528217050a)) (q (w 0xc24025878b068a 0x146021836b003a 0x1962f3825f0661 0x722037c0db0f65) (w 0x103c3a840818096 0x55c320882d0a46 0x743c5804d0f02 0x65410b81508117))) (q (q (w 0xc2411f840f0686 0x1da40458760811b 0x10c017801d011a 0x7ba045c789009a) (w 0x22843338883010a 0xac4149869d0d3e 0x2160ab88d50aa6 0x220c076808f09e1)) (q (w 0xac4149869f0cce 0x55c04288d50aa6 0x4b4017808b0f1e 0xdac028804d0f02) (w 0x146040801d0086 0x1a8414982b10aa5 0x55c1ae84670dbe 0x1e0401780510f1e))))))) (q (q (q (q (q (q (w 0x1e2c021836b009a 0xdb2026c081003a 0x1341cc40518976 0x33b42958ac0809b) (w 0xa44005851c8103 0x30f43e0824d0b86 0x146a005c2a51582 0x15b439a85590006)) (q (w 0x204476800b1826 0xd0c1528187032a 0xe02583090472 0x20a427880490dd9) (w 0x335c3c684e1156e 0x23b43cb876d0562 0x5440328795027e 0x4b41b581c90006))) (q (q (w 0x74021804d0732 0x2e017804b0f16 0x2c11f82170685 0xdac0e4800302a2) (w 0xbc00e83090f16 0xe64026804b0086 0xb402886d88007 0x1aac46a85530f1a)) (q (w 0xbc00e878b0286 0xdac001812d0732 0x2e03287950086 0xd0c15281870101) (w 0x2c0a8823b0a6a 0xbc00e83090f16 0x10c1b5804d0732 0x3292005c04b0392)))) (q (q (q (w 0xc09687971076 0xe005804306d6 0xd1c102867d0f01 0x63402688ed1982) (w 0x30942ac82170336 0x24240278347003a 0x12c4b48d1f182a 0xc2400183450086)) (q (w 0x1e346538d668007 0x7643c87948017 0x202444589dd10a1 0xbe6878b30805b) (w 0x1c4a016c02d11a9 0x2b5c5b0404393ba 0x13601686348093 0x43ca40518d42))) (q (q (w 0xa601482548003 0x95452a80cb1461 0x20609680658b4a 0x2172042c02d1091) (w 0xa9c010408b805a 0x2a12010c18104a6 0x13ec00b408d844a 0xc2bd8048802f)) (q (w 0xe16180e30266 0xb4249892b0e7d 0x2461308794811f 0x1e52049c5e30f29) (w 0x16d428040978b9a 0x26e016833a8133 0x1e5204ec02d09d9 0xb4300409f8bbe))))) (q (q (q (q (w 0x28e21887948143 0x1662052c02d0b39 0xb431040a7805a 0x2be016859a8153) (w 0x1e52058c02d09dd 0x99c3ca40b38bc2 0x2de0168336816b 0x263205cc5b509fd)) (q (w 0xb44e940bd805a 0x3065048794817f 0x20ba061c02d0cbd 0xb43a340c5805a) (w 0x32601689b6818f 0x1e52065c02d0e91 0x2c3c3ca40cd8e76 0x34e016874a81a3))) (q (q (w 0x20ca06acb8f0f29 0xb428640d9805a 0x38e583879481c3 0x1d02072cb250f29) (w 0x33e43ca40e7805a 0x3ae0168d8481d3 0x2bba076c02d06ad 0x16d419340ef8b6a)) (q (w 0x3ce093879481e3 0x1e5207bc97f0f29 0x2b43ca40f99b36 0x3f66b08794815b) (w 0x1ec2081cce90f29 0x1c0c3ca4105805a 0x42601686da820f 0x77a085c6970f29)))) (q (q (q (w 0x16d440c410d805a 0x44601685bc821f 0x1e5200fc01f0f29 0x4c3ca411386ee) (w 0x4560168a528027 0x1e5208bc02d0e7d 0xb40cf40398072 0x6e00d87948233)) (q (w 0x1e5203ac02d00e9 0xb4019406180c2 0x1ce01680728067 0x1c202cc0590f29) (w 0xb400640718b6a 0x1f6016807c801b 0x1e52016c02d00bd 0x5c3ca402f805e))) (q (q (w 0x17e1558114802f 0x292027c04f1a95 0x2f208ec7931076 0x1dc405e41238976) (w 0x49e0e48104824b 0x31a094c0c30dd9 0x25a095cb5b0d32 0xa946384131849a)) (q (w 0x4d621181108267 0xa3a09bc6ff0195 0x2a3209cc29102b6 0x245c09685a5063a) (w 0xa1452a8150827b 0xd1c1a28921031a 0x50609e831d025a 0x26b20a2c4810571)))))) (q (q (q (q (q (w 0x1e2c0a2879701f2 0x4b41a282a50002 0x1e4c246878f063a 0x2adc654879681f3) (w 0x29542718345135a 0x30c37684bb025a 0x1e2c2118a60828b 0x22c36e878d028a)) (q (w 0x1e0c09e814101f2 0x3e618e84d10096 0x245a09ec38517b1 0x2ba07cc5a501f2) (w 0x6c410886b311e6 0x4c62e98130815f 0x2fa007c423001d 0x8dc04a414181b6))) (q (q (w 0x29d456c8046812b 0x516111830c808f 0x8343608a2d016d 0x51e10587370d5a) (w 0x1e5c23d84bb00b1 0x46401680d901c2 0x37a2016c78b1076 0x1660a186fb0782)) (q (w 0x7ec0a98051051d 0x325c1718c55049a 0xd0c15289ad0356 0xf040258783045a) (w 0x1e4407f8b9480a3 0x20ec3cc8a4b0232 0x230c00182050f26 0x1644d681510686)))) (q (q (q (w 0xf045a980290df6 0x345a001c78500a2 0x35406640298af2 0x16600084e480a3) (w 0x3e402589130029 0x30c05e87870e56 0x12ec3cb868d13aa 0x33624980bc802b)) (q (w 0x3e606b82a10391 0xb040b286cd0a3d 0x30dc23341198a72 0xb20a1c0c70d32) (w 0x4040e541498002 0x1540a4814b029a 0xb141a181f7058a 0x40411c802c8203))) (q (q (w 0xb600081f700aa 0x112c44b805b0039 0xbac09284990192 0x31f418e847b0a86) (w 0x27c0718ddf005e 0x1543c6802d0072 0x40fb82c50096 0x2c7c6ab8a2a805f)) (q (w 0xbc0168039013e 0xb600082c503ee 0xbe079832901c5 0x29c428a83e909c9) (w 0x147c09e849908a6 0x65404f8039163e 0xbe000802f030e 0x16e00080d501f9))))) (q (q (q (q (w 0xe402d802f09f9 0x4540a087aa805f 0xa94160878b01ab 0xbac000802d00aa) (w 0x74126845301d2 0x1eaa079c0390896 0x350207ec7cf19a6 0x1bf407e8d2b0556)) (q (w 0x5343c580d5018e 0x1e4a06ac5230296 0x1e0406a803f015e 0x38c07b852303fa) (w 0x1564175824d01e6 0x25c4074801d0ad2 0xb402a84530896 0x184056805b09ea))) (q (q (w 0x458f802f1232 0x1bc149401d8072 0x1a1c34d83330f66 0x1e1c000878b018e) (w 0x1bb405b8066807f 0x46c05580c30d5a 0x18ac1758323023e 0x305c62385590c5a)) (q (w 0xa94160803f0f02 0xe2c1c8839301c6 0x184056801d0932 0x2c7c02d802f1232) (w 0x401c809f08f6 0xb402a814b029a 0xb60008050803b 0x1e2a00ec01d0f31)))) (q (q (q (w 0x7402a80010312 0x1d432a40018f1a 0xfbc5cd401d80e6 0xbe0d7817d0052) (w 0x2d41a980b3012d 0x244758a930172 0xe9c25a816b02d2 0x31ac0468225005e)) (q (w 0x15e40a588710052 0x3694200810c8053 0x2adc6bf8798805f 0x62c008403989c2) (w 0x1407d8d048023 0x4c405f4005800e 0xc5c0214007818a 0x10e2cb8c50807f))) (q (q (w 0x30415d89f11739 0x4dc4a8405181a2 0x22c2db806280ab 0xac406d8117017e) (w 0x12ec3188bf480b7 0xfd421f8ab680c3 0x12c099878680c7 0x257c55b4067840a)) (q (w 0x1e0a037c7890802 0x364452640738352 0x1cc0338d870c1e 0x8fc11e878705ee) (w 0x100455b87510462 0x4a404e80b108f6 0x19e10284e30f12 0x138c033806f01c1)))))))) (q (q (q (q (q (q (q (w 0x7640ee806080cf 0x6340c280f080df 0x1d6189831f02a2 0x147c1268abd021d) (w 0x11dc14e8ccb0012 0x6140c880dd01be 0x138c02c8151008a 0x282004c04b09be)) (q (w 0x1a343cb809b103e 0x8140048b630046 0x18bc2e9804b0f0e 0x130c3b6806f00ea) (w 0x12ec27180590f1a 0x2626f806717ea 0x1160c6828502a1 0x16403a862f0012))) (q (q (w 0x1db45fa84bb09c6 0x19c037878d0986 0x289408e400989be 0x1e1a03ac2050242) (w 0x1db4102807500e6 0x1142b4878d0986 0x1c4403784bb0c5e 0x19c5fa80610186)) (q (w 0x1e5a022c4df0012 0x1cac0228b631222 0x12ec31785d30186 0x243c1806717ea) (w 0x39c440400989be 0x130c3b6800905d6 0x1e3410280670982 0x33c17b400989be)))) (q (q (q (w 0x1f40618ab70dda 0x137c3c6876d0986 0x1354024404589c6 0xa94011831f16c6) (w 0x362022c04518e2 0x4459f404988f6 0xb0455b80490c22 0x1242008c4e3019e)) (q (w 0x1e5c011868d002a 0x137c27180590022 0x1140a880730023 0x11ec29180368047) (w 0xb7c0428865054a 0x1e4c55b80c318e2 0x138c3c4802306e6 0x220449e40238012))) (q (q (w 0x130c388876d014a 0x2adc07080c30976 0x23a01bc6130f26 0x1e3c0208151062e) (w 0x1e44097855109ee 0xfd405d8d130ad2 0x1e24065892d00ae 0x154c02c804b0f06)) (q (w 0xdc020c373019e 0x1e3427180230f0e 0x269a011c00909be 0x1e044d680031bce) (w 0x4fc15282130d1a 0x220431883470686 0x12ec26186a10eda 0x2adc16f80e1009a))))) (q (q (q (q (w 0x12c3c180410f26 0x1e243c680590f0e 0x14142dd40038c26 0x93c153828f0272) (w 0x160028042806f 0x94416b84a30221 0x1e0c002878505da 0x19e410a8271006e)) (q (w 0x29c1c080890d82 0x1c8431785690ba6 0x18438886a10cba 0x1db425d84bd097e) (w 0x384061804d018e 0x8643c682df00fa 0x1da002c2110f02 0x3ac01086110a9e))) (q (q (w 0x1e1415280110f06 0xc4c18f811502a2 0x1db432e82eb0642 0x1f4026800508f6) (w 0xc4108878105be 0x1e3402c8793156e 0x8c001832f0f12 0x1627184df0012)) (q (w 0x1e0c07582eb011d 0xdcc2a980cf0006 0x13dc44e878e8043 0x24b408485510336) (w 0x34bc69040318196 0x4bc018403793ea 0xdc2b485750f22 0xde1b980cf0f1a)))) (q (q (q (w 0xdc3c082070039 0x1e34008815104e2 0x1641b980030f12 0x2401180050042) (w 0xd2001c4e309be 0x317c0dd800584f6 0x1e12008c89d02d6 0x15a440182bf1886)) (q (w 0x1ac20080bb0ea2 0x1e3402c80110172 0x137c5fa84e30f12 0x12c3c380030f32) (w 0x350c01940118012 0x10cc002402180aa 0x843c7816b18be 0x443c889010a46))) (q (q (w 0x138c3c4878d00b2 0x137c0018bf50012 0x244c346807a800b 0x9c16082a50f2e) (w 0xc5fa84e300b2 0x94018401189be 0x1e44097878900d6 0x8e3c4878d0052)) (q (w 0x44011800502a1 0x2426f84e300b2 0x2dca002c0030f32 0x9c400e40118582) (w 0x8e025878702a2 0xf4c4ef80df08f1 0x137c271805900e2 0x45417d801c804f)))))) (q (q (q (q (q (w 0xd4424a8027054a 0x440118411069e 0x81c3a880cd0f2e 0x1e340028781041e) (w 0x137c5fa84e30f12 0x12c3c380030f32 0x137c5fa84e30076 0x31143c240058006)) (q (w 0x840298bdb0f22 0x2e416682a502f6 0x2684307821f0f1e 0x1e5c2e985d7039a) (w 0x148c15e805d0152 0x1cdc35085b10ad2 0x100455b80bb08f6 0x30c02683f507fe))) (q (q (w 0x1e0c3c4806b017a 0x138c3c680590f02 0x1e6426f8bf50012 0x26b2008c0050006) (w 0x174c3c8860f0d8a 0x1e3c02e87871b86 0x1d442b481470a46 0x1bf424585b11342)) (q (w 0x100455b80bb08f6 0xec41fa83fb07ee 0x1ac05e80c3018e 0x16400287830022) (w 0x2427187890f1a 0xc3cc84df17ea 0x2c0778784800b 0x1df40eb86c503c2)))) (q (q (q (w 0x12c4d682c30ea2 0xfd420080bb0a5e 0x31c4035808b0f0e 0x16415287890f1a) (w 0x137c5fa800909c6 0x1600280030f32 0x2e15e8025193d 0x2c3cb80050075)) (q (w 0x240018bf50f32 0x1627184df00b2 0x461fa89a1156d 0x15a430785d300b9) (w 0x1ac05e80bb08f6 0x1640058797000a 0x2fd4004878d09c6 0xe001879909be))) (q (q (w 0x2da002c0790199 0x262ee82b304f2 0x174c48988810c5d 0xac408b872f002a) (w 0x12c3c187970d1a 0x245c2d280810276 0x138c26f80590006 0x24404980968007)) (q (w 0x760018c6e8017 0x21a010c6e50f01 0x1e5c3c383b1002a 0x56001878b0096) (w 0x1e5c0e4805b0ec9 0x7400a808b0dba 0x1fe200ac0030f16 0x1e0c06d805b16b6))))) (q (q (q (q (w 0x1e2c00a89170096 0xc04586dd003a 0x1cbc00287ee802b 0xc3f687cb056e) (w 0xf455b40238096 0x1b43cb878707ea 0x8c02584e10186 0x1e0a00ac015003a)) (q (w 0x1e2c011c79700b6 0x56001801d002a 0x1e2c48b804b0045 0x56001801d002a) (w 0x2f406286190229 0x143cc4023856e 0x1e1c00e82b70046 0x12c48b804b0f2e))) (q (q (w 0x107c0038782800b 0x1e2c00e81c908ca 0xac04586dd0006 0x163cb8005002a) (w 0x355a003c11302a1 0x2bac2f684af1212 0x14200ac0050006 0x6a011c0050006)) (q (w 0x2b9c58f84ad0722 0xc0a880d10182 0x28c5da401b800a 0x30415d8b1f0c1a) (w 0xc0a880d10126 0x30cc4f24025800a 0xc21f80951b0e 0xc2724027800a)))) (q (q (q (w 0x268470380388053 0x341fa8ab70ea2 0x1400e878501b2 0x156404c402b8f12) (w 0x3fc0238a171716 0x3643b683f5156e 0xac00a879904b2 0xc002801d0052)) (q (w 0x7403180d8802b 0x332402f402b800a 0xd540104031817a 0x2adc3c9840700d2) (w 0x3b40188799019e 0x4643c181c90556 0x74015815102f2 0x1e24001878b000a))) (q (q (w 0x19d40444015802a 0x1b745ae837d001e 0x283c04580bd01b2 0x1e2c3c3801507b2) (w 0x3e00e80030a06 0x1e3c3c480d30f19 0xc00e800f0f16 0x3e400c8a3c802b)) (q (w 0x31c08286fd01ae 0x1415d801d0006 0x1e3c61b81050392 0x542508da50f16) (w 0x66001800f003a 0x26ac380881502fd 0xfec01c8a83198a 0x1bf43a883f5156e))))))) (q (q (q (q (q (w 0x3405e80d905be 0x142fb801d018e 0x1e3c61b84a11b4a 0x3c00c80150f16) (w 0x13e416d400d8006 0x4d457f824d019e 0x1c942dc8009102a 0x2d743b6835b0d72)) (q (w 0x12ec25e84bf0986 0x1e6436e86ad0e3e 0x32405e80d70392 0x4ac35f808b0186) (w 0x1e3c00285f7003a 0x1e1c001878b0846 0x26007800d141e 0x74006c123003d))) (q (q (w 0x1fc1f2400f800a 0x26c0ce82050f0a 0x20d437c876d0d6e 0x9c1fa82a5021a) (w 0x4643c5801d087e 0x563cc80050006 0x1db43c28cbd0289 0xc0417887510f02)) (q (w 0x23cc144872701ea 0x43437c86f30d6e 0x1e6400a8ab70f26 0x2f0408c8025001e) (w 0x1424680030f16 0x3641028010802b 0x1e1c00a87830352 0x24002801d0052)))) (q (q (q (w 0xfec1a5842c8023 0x1a643678aa1098e 0x31c06580bd01b2 0x1e046ab8458802b) (w 0x2b432982c10f26 0xc04f801b019e 0x12846d28005003a 0x6e00a87988033)) (q (w 0x12846d2801d0032 0x66001878b186e 0x30dc00c800f0035 0x12846d2878b0f0e) (w 0x2400e80030052 0x49c3c440198022 0xc3c5801d0f1e 0xbac02f876e8037))) (q (q (w 0x12ec2618b630026 0x4e002801d017a 0x4600c80110035 0x8c35f80130f31) (w 0x1e640078151003a 0x4507801d0d7e 0x1e1c002800909c2 0x283a004c9170022)) (q (w 0x30e405e400f8256 0x20c02789148023 0xd14008813f1ba6 0x394085800b0686) (w 0xfc24c844b08ae 0x14dc29885111aae 0x41c1618017005a 0x3c00281030126))))) (q (q (q (w 0x12c3c581c909ca 0x283a005c01d0006 0x2c0a8800d1726 0x724272800f0002) (w 0x14004804b0f16 0x1d42005c003003a 0x2adc0178531152e 0x22c06c888307ea)) (q (w 0xc3c58005003a 0x2c27084a10012 0xc00784e48017 0x342708142801b) (w 0xc0e4878b003a 0x7c003400d8096 0x400e80bd0976 0x32ea000c005001a))) (q (q (w 0x240058001003a 0x369416f87928003 0x1e002801d13ba 0x746d28c370029) (w 0x1e6400680030f16 0x2c25084e1000e 0x12000c0010012 0x4096800900ca)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h76 h79 h95 h97 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2047224 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4156,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1180 u95 95) u119 119),(R u48 Z2020 48),(R Z3094 u59 59)⟩,⟨Z342,(R u82 Z1323 82),(R u48 Z2229 48),Z3521⟩,⟨Z663,Z1516,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3799⟩,⟨(R u18 Z981 18),(R u34 Z1813 34),Z2793,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1210,Z2070,(R Z3201 u61 61)⟩,⟨Z400,(R (R Z1392 u95 95) u123 123),Z2276,Z3579⟩,⟨Z718,Z1546,(R (R Z2646 u119 119) u123 123),Z3837⟩,⟨Z1038,(R Z1875 u33 33),Z2897,Z4028⟩⟩,⟨⟨(R u65 Z221 65),Z1229,Z2117,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u65 Z449 65),Z1429,(R u48 Z2332 48),Z3641⟩,⟨(R (R Z824 u76 76) u79 79),Z1649,Z2692,Z3880⟩,⟨(R Z1072 u81 81),(R u34 Z1918 34),Z2946,Z4060⟩⟩,⟨⟨Z287,Z1271,Z2170,Z3378⟩,⟨(R (R Z559 u76 76) u79 79),Z1490,(R u127 (R u111 Z2422 111) 127),Z3733⟩,⟨Z950,(R Z1769 u33 33),(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R u82 Z1120 82),(R (R Z1983 u47 47) u55 55),Z2994,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4161,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1186,(R u48 Z2031 48),Z3113⟩,⟨(R Z350 u79 79),(R u82 Z1334 82),(R u48 Z2235 48),Z3539⟩,⟨(R Z668 u79 79),Z1530,(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R u82 Z999 82),(R u98 Z1829 98),(R Z2800 u114 114),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z177,Z1214,(R Z2086 u33 33),Z3223⟩,⟨Z404,Z1398,(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z722,Z1550,Z2665,Z3854⟩,⟨(R Z1048 u17 17),Z1894,(R (R Z2906 u119 119) u128 128),Z4034⟩⟩,⟨⟨(R u65 Z231 65),Z1233,(R u34 Z2135 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z459,(R Z1443 u76 76),(R u48 Z2343 48),Z3680⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1657 u95 95) u128 128),(R Z2696 u114 114),Z3884⟩,⟨(R u18 Z1081 18),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z4067⟩⟩,⟨⟨(R Z296 u66 66),Z1280,(R u111 Z2197 111),Z3439⟩,⟨(R u12 Z581 12),(R (R Z1499 u95 95) u125 125),(R u48 (R Z2456 u47 47) 48),Z3741⟩,⟨Z960,Z1781,Z2753,Z3916⟩,⟨Z1135,(R u111 Z1989 111),Z3001,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4167,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,Z2053,(R (R Z3122 u123 123) u128 128)⟩,⟨Z372,(R (R Z1364 u31 31) u59 59),(R u48 (R u12 Z2241 12) 48),Z3546⟩,⟨Z695,Z1535,Z2624,Z3826⟩,⟨(R u82 Z1009 82),(R u98 Z1839 98),(R Z2805 u114 114),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1218,Z2096,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z426 1),(R u12 Z1404 12),Z2309,Z3616⟩,⟨(R u48 (R u12 Z790 12) 48),Z1617,Z2678,Z3864⟩,⟨Z1057,(R Z1903 u97 97),(R (R Z2910 u119 119) u128 128),Z4045⟩⟩,⟨⟨(R u65 Z238 65),Z1242,(R u98 Z2152 98),Z3325⟩,⟨(R (R Z506 u66 66) u76 76),Z1447,Z2365,Z3686⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4074⟩⟩,⟨⟨Z307,Z1288,(R u111 Z2207 111),Z3488⟩,⟨Z625,Z1504,(R u48 (R Z2460 u47 47) 48),Z3760⟩,⟨(R Z964 u81 81),Z1792,Z2768,Z3945⟩,⟨(R (R Z1155 u31 31) u55 55),(R u111 Z2002 111),(R Z3015 u114 114),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1200,(R Z2061 u112 112),Z3196⟩,⟨Z388,Z1370,(R (R Z2271 u76 76) u112 112),Z3572⟩,⟨Z710,Z1540,(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨Z1021,Z1852,(R Z2880 u55 55),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z207 1),Z1225,Z2109,(R u63 Z3266 63)⟩,⟨(R u65 Z441 65),Z1421,(R Z2327 u125 125),Z3620⟩,⟨(R u48 (R u12 Z795 12) 48),(R Z1630 u31 31),Z2682,Z3874⟩,⟨Z1064,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z4050⟩⟩,⟨⟨Z275,Z1262,(R u98 Z2160 98),Z3335⟩,⟨(R u12 Z515 12),(R (R Z1471 u31 31) u61 61),(R Z2377 u112 112),Z3719⟩,⟨Z936,Z1752,Z2733,Z3903⟩,⟨(R u82 Z1113 82),Z1958,(R Z2989 u50 50),Z4103⟩⟩,⟨⟨Z329,(R u18 Z1306 18),(R Z2220 u123 123),Z3495⟩,⟨(R Z639 u15 15),Z1512,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3764⟩,⟨Z970,(R Z1798 u97 97),Z2783,Z3951⟩,⟨Z1167,Z2014,Z3085,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4157,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1181 u95 95) u119 119),Z2021,(R Z3096 u59 59)⟩,⟨Z345,(R u82 Z1325 82),(R u48 (R u12 Z2230 12) 48),Z3524⟩,⟨Z664,Z1527,Z2594,Z3800⟩,⟨(R u18 Z986 18),(R u98 Z1826 98),Z2794,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1211,Z2076,Z3220⟩,⟨Z401,(R (R Z1393 u95 95) u123 123),Z2283,Z3589⟩,⟨Z719,Z1547,Z2647,Z3840⟩,⟨Z1039,(R Z1877 u33 33),Z2898,Z4030⟩⟩,⟨⟨(R u65 Z225 65),Z1230,(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨(R u65 Z450 65),Z1433,(R u48 Z2333 48),Z3642⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R (R Z1654 u95 95) u128 128),Z2693,Z3881⟩,⟨(R Z1074 u81 81),(R u34 Z1922 34),Z2947,Z4061⟩⟩,⟨⟨Z288,Z1273,(R (R Z2191 u47 47) u59 59),Z3399⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1495 u95 95) u125 125),(R u127 (R u111 Z2425 111) 127),Z3735⟩,⟨Z951,Z1778,(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u82 Z1121 82),(R (R Z1984 u47 47) u55 55),Z2995,Z4112⟩⟩⟩,⟨⟨⟨⟨Z88,Z4162,Z88,Z88⟩,Z1187,Z2040,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z351 u79 79),Z1337,(R u48 (R u12 Z2236 12) 48),Z3540⟩,⟨(R Z670 u79 79),Z1532,(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨(R u82 Z1000 82),(R u98 Z1836 98),(R Z2801 u114 114),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z186,Z1215,(R Z2088 u33 33),(R (R Z3224 u125 125) u128 128)⟩,⟨Z405,(R u12 Z1400 12),(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨Z723,Z1551,(R Z2670 u50 50),Z3858⟩,⟨Z1051,Z1898,(R (R Z2907 u119 119) u128 128),Z4035⟩⟩,⟨⟨(R u65 Z232 65),Z1234,(R u98 Z2145 98),Z3317⟩,⟨(R u12 Z460 12),(R Z1444 u76 76),(R u48 Z2345 48),Z3682⟩,⟨(R u82 Z906 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2697 u114 114),Z3885⟩,⟨(R u18 Z1082 18),(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z4068⟩⟩,⟨⟨(R Z298 u66 66),(R Z1282 u81 81),Z2200,Z3445⟩,⟨(R u12 Z588 12),Z1500,(R u48 (R Z2457 u47 47) 48),Z3756⟩,⟨Z961,Z1782,Z2755,Z3917⟩,⟨(R (R Z1151 u31 31) u55 55),(R u111 Z1993 111),Z3003,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1192,Z2056,Z3177⟩,⟨Z377,(R (R Z1366 u31 31) u59 59),(R u48 (R u12 Z2242 12) 48),Z3559⟩,⟨Z701,Z1536,Z2630,Z3827⟩,⟨(R u82 Z1010 82),(R u98 Z1840 98),Z2859,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z194,Z1222,Z2100,(R Z3228 u125 125)⟩,⟨(R u65 Z434 65),(R u12 Z1406 12),Z2311,Z3617⟩,⟨Z791,Z1620,Z2679,Z3866⟩,⟨Z1058,(R Z1904 u97 97),(R Z2911 u128 128),Z4046⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R u98 Z2154 98),Z3327⟩,⟨(R (R Z507 u66 66) u76 76),Z1455,Z2374,Z3688⟩,⟨Z917,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨(R u82 Z1107 82),(R u98 Z1949 98),Z2965,Z4075⟩⟩,⟨⟨Z310,(R u18 Z1297 18),(R u111 Z2209 111),Z3489⟩,⟨Z628,Z1507,(R u48 Z2461 48),Z3761⟩,⟨(R Z965 u81 81),(R Z1794 u97 97),(R Z2776 u50 50),Z3946⟩,⟨Z1156,(R Z2007 u119 119),(R Z3016 u114 114),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1201,(R Z2062 u112 112),(R Z3198 u61 61)⟩,⟨Z393,Z1381,(R (R Z2272 u76 76) u112 112),Z3575⟩,⟨Z713,Z1541,(R Z2643 u119 119),Z3831⟩,⟨Z1023,Z1866,(R Z2881 u55 55),Z4019⟩⟩,⟨⟨(R u1 Z211 1),Z1226,(R Z2112 u97 97),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u65 Z443 65),Z1424,Z2329,Z3632⟩,⟨(R u48 (R u12 Z796 12) 48),(R Z1631 u31 31),Z2683,Z3875⟩,⟨Z1065,(R u34 Z1912 34),(R (R Z2934 u59 59) u61 61),Z4053⟩⟩,⟨⟨Z276,Z1264,(R u98 Z2161 98),Z3337⟩,⟨(R u12 Z522 12),(R (R Z1473 u31 31) u61 61),(R Z2378 u112 112),Z3721⟩,⟨(R Z940 u17 17),Z1754,Z2736,Z3906⟩,⟨(R u82 Z1114 82),Z1959,(R Z2990 u50 50),Z4104⟩⟩,⟨⟨Z330,(R u82 Z1316 82),Z2223,Z3496⟩,⟨Z650,Z1513,Z2525,Z3774⟩,⟨(R u18 Z971 18),Z1799,Z2787,Z3957⟩,⟨(R Z1176 u95 95),(R u48 Z2016 48),Z3091,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u48 Z2025 48),Z3111⟩,⟨(R Z347 u79 79),(R u82 Z1329 82),Z2231,Z3525⟩,⟨(R Z666 u79 79),Z1528,Z2598,Z3801⟩,⟨(R u82 Z997 82),(R u98 Z1827 98),Z2795,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z139,Z1212,Z2080,Z3221⟩,⟨Z402,Z1394,(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z720,Z1548,Z2652,Z3848⟩,⟨(R Z1044 u17 17),Z1881,Z2901,Z4031⟩⟩,⟨⟨(R u65 Z226 65),Z1231,(R u34 Z2125 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u65 Z452 65),Z1438,Z2339,Z3661⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R (R Z1655 u95 95) u128 128),(R Z2694 u114 114),Z3882⟩,⟨Z1076,(R u98 Z1932 98),Z2948,Z4063⟩⟩,⟨⟨Z289,Z1274,(R (R Z2193 u47 47) u59 59),Z3432⟩,⟨(R u12 Z571 12),(R (R Z1496 u95 95) u125 125),(R (R u111 (R Z2430 u79 79) 111) u112 112),Z3738⟩,⟨Z952,Z1779,(R Z2751 u125 125),Z3914⟩,⟨Z1126,Z1985,Z2997,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2043,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z352 u79 79),Z1341,(R u12 Z2239 12),Z3542⟩,⟨Z671,Z1533,(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R u82 Z1007 82),(R u98 Z1837 98),(R Z2802 u114 114),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1216,(R Z2089 u33 33),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z421 1),Z1401,(R u111 Z2303 111),Z3614⟩,⟨Z777,Z1552,(R Z2671 u50 50),Z3860⟩,⟨Z1052,(R Z1900 u97 97),(R Z2908 u119 119),Z4038⟩⟩,⟨⟨(R u65 Z233 65),Z1235,(R u98 Z2148 98),Z3321⟩,⟨(R u12 Z471 12),(R Z1445 u76 76),Z2361,Z3683⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),(R Z2699 u114 114),Z3886⟩,⟨(R u18 Z1087 18),(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z4069⟩⟩,⟨⟨Z300,(R Z1285 u81 81),(R u111 Z2201 111),Z3452⟩,⟨(R u12 Z590 12),Z1501,(R u48 (R Z2458 u47 47) 48),Z3758⟩,⟨Z962,Z1789,Z2761,(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),Z1997,Z3004,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1197,(R Z2058 u112 112),Z3194⟩,⟨Z378,(R (R Z1367 u31 31) u59 59),Z2252,Z3560⟩,⟨Z707,Z1538,Z2636,Z3828⟩,⟨(R u82 Z1011 82),(R u98 Z1841 98),Z2872,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z205 1),Z1223,Z2102,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z437 65),(R u12 Z1411 12),(R u111 Z2313 111),Z3618⟩,⟨(R u48 Z792 48),(R Z1628 u31 31),Z2680,Z3868⟩,⟨Z1059,Z1905,Z2912,Z4048⟩⟩,⟨⟨Z244,(R Z1259 u17 17),(R u98 Z2157 98),Z3328⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1469 u31 31) u61 61),Z2375,Z3697⟩,⟨Z924,Z1746,(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨(R u82 Z1108 82),(R u98 Z1950 98),Z2966,Z4077⟩⟩,⟨⟨Z316,(R u18 Z1303 18),Z2211,Z3491⟩,⟨Z637,Z1509,Z2488,Z3762⟩,⟨(R Z966 u81 81),(R Z1795 u97 97),Z2781,Z3949⟩,⟨Z1158,Z2011,(R Z3017 u114 114),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1202,(R Z2063 u112 112),(R Z3199 u61 61)⟩,⟨Z395,(R (R Z1389 u95 95) u123 123),(R (R Z2274 u76 76) u112 112),Z3577⟩,⟨Z716,Z1542,(R Z2644 u123 123),Z3832⟩,⟨Z1025,Z1867,(R Z2883 u55 55),Z4023⟩⟩,⟨⟨(R u1 Z212 1),Z1227,(R Z2114 u97 97),(R u63 Z3268 63)⟩,⟨(R u65 Z446 65),Z1425,(R u48 Z2330 48),Z3635⟩,⟨(R u48 Z797 48),Z1643,Z2690,Z3877⟩,⟨Z1069,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z4055⟩⟩,⟨⟨Z281,Z1265,(R u98 Z2163 98),Z3339⟩,⟨Z554,Z1478,(R Z2379 u112 112),Z3722⟩,⟨Z948,Z1763,Z2745,Z3907⟩,⟨(R u82 Z1115 82),(R (R Z1979 u47 47) u55 55),(R Z2991 u50 50),Z4108⟩⟩,⟨⟨Z332,(R u82 Z1319 82),Z2226,Z3498⟩,⟨Z652,Z1514,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩,⟨(R u18 Z973 18),(R u34 Z1800 34),Z2788,Z3959⟩,⟨(R (R Z1177 u95 95) u119 119),Z2017,(R Z3092 u59 59),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1184,(R u48 Z2028 48),Z3112⟩,⟨(R Z348 u79 79),(R u82 Z1332 82),(R u12 Z2233 12),Z3536⟩,⟨(R Z667 u79 79),Z1529,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R u82 Z998 82),(R u98 Z1828 98),Z2799,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z173,Z1213,Z2083,Z3222⟩,⟨Z403,Z1395,(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z721,Z1549,Z2653,Z3849⟩,⟨(R Z1046 u17 17),Z1886,Z2904,Z4032⟩⟩,⟨⟨(R u65 Z227 65),Z1232,(R u34 Z2131 34),(R u63 Z3273 63)⟩,⟨Z455,(R Z1441 u76 76),(R u48 Z2341 48),Z3665⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R (R Z1656 u95 95) u128 128),(R Z2695 u114 114),Z3883⟩,⟨(R u18 Z1077 18),(R u98 Z1936 98),Z2958,Z4064⟩⟩,⟨⟨Z293,Z1277,(R (R Z2195 u47 47) u59 59),Z3437⟩,⟨(R u12 Z575 12),(R (R Z1497 u95 95) u125 125),(R u48 Z2453 48),Z3739⟩,⟨Z953,Z1780,(R (R Z2752 u119 119) u125 125),Z3915⟩,⟨Z1129,(R u111 Z1986 111),Z2998,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,Z2047,(R (R Z3120 u123 123) u128 128)⟩,⟨Z360,(R (R Z1363 u31 31) u59 59),(R u48 Z2240 48),Z3543⟩,⟨Z694,Z1534,Z2623,Z3816⟩,⟨(R u82 Z1008 82),(R u98 Z1838 98),(R Z2804 u114 114),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1217,Z2093,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z424 1),Z1403,(R u111 Z2306 111),Z3615⟩,⟨(R u12 Z789 12),Z1606,(R Z2673 u50 50),Z3861⟩,⟨Z1053,(R Z1901 u97 97),(R (R Z2909 u119 119) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z237 65),Z1239,(R u98 Z2151 98),Z3324⟩,⟨(R u12 Z472 12),(R Z1446 u76 76),Z2363,Z3684⟩,⟨(R u82 Z910 82),(R u98 Z1736 98),Z2700,Z3896⟩,⟨(R u18 Z1094 18),(R u98 Z1943 98),(R Z2962 u123 123),Z4073⟩⟩,⟨⟨Z304,(R Z1286 u81 81),(R u111 Z2203 111),Z3458⟩,⟨Z618,Z1503,(R u48 (R Z2459 u47 47) 48),Z3759⟩,⟨Z963,Z1791,Z2767,Z3944⟩,⟨(R (R Z1154 u31 31) u55 55),(R u111 Z1999 111),(R Z3013 u114 114),Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1198,(R Z2059 u112 112),Z3195⟩,⟨Z381,Z1369,Z2257,Z3561⟩,⟨Z709,Z1539,(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨(R u82 Z1012 82),Z1850,Z2875,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z206 1),Z1224,Z2106,(R u63 Z3265 63)⟩,⟨(R u65 Z440 65),(R u12 Z1413 12),(R u111 Z2317 111),Z3619⟩,⟨(R u48 Z793 48),(R Z1629 u31 31),Z2681,Z3873⟩,⟨Z1063,(R u34 Z1906 34),Z2922,Z4049⟩⟩,⟨⟨(R Z272 u2 2),(R Z1260 u17 17),(R u98 Z2158 98),Z3333⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),(R Z2376 u112 112),Z3716⟩,⟨Z935,Z1751,(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨(R u82 Z1109 82),Z1955,Z2972,Z4078⟩⟩,⟨⟨Z319,(R u18 Z1305 18),(R u111 Z2214 111),Z3493⟩,⟨Z638,Z1510,Z2499,Z3763⟩,⟨(R Z967 u81 81),(R Z1796 u97 97),Z2782,Z3950⟩,⟨Z1161,(R u48 Z2013 48),Z3071,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1205,Z2064,(R Z3200 u61 61)⟩,⟨Z399,(R (R Z1390 u95 95) u123 123),(R (R Z2275 u76 76) u112 112),Z3578⟩,⟨Z717,Z1545,(R (R Z2645 u119 119) u123 123),Z3835⟩,⟨Z1032,Z1872,(R Z2884 u55 55),Z4024⟩⟩,⟨⟨(R u1 Z213 1),Z1228,(R Z2115 u97 97),(R u63 Z3269 63)⟩,⟨(R u65 Z447 65),Z1427,(R u48 Z2331 48),Z3639⟩,⟨Z817,Z1646,Z2691,Z3879⟩,⟨(R Z1070 u81 81),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z4059⟩⟩,⟨⟨Z283,Z1268,Z2166,Z3341⟩,⟨Z558,Z1479,(R u127 (R u111 Z2420 111) 127),Z3724⟩,⟨Z949,Z1765,(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨(R u82 Z1119 82),(R (R Z1982 u47 47) u55 55),Z2992,Z4109⟩⟩,⟨⟨Z336,(R u82 Z1322 82),(R u48 Z2228 48),Z3517⟩,⟨Z654,Z1515,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨(R u18 Z974 18),(R u34 Z1810 34),Z2789,Z3960⟩,⟨(R (R Z1179 u95 95) u119 119),(R u48 Z2019 48),(R Z3093 u59 59),Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
