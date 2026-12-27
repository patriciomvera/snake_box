import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2545681 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15436914790) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878454323) (lf 8120901719) (lf 3211569)) (node (lf 26939175854093) (lf 16711622837) (lf 1876195) (lf 3162467)) (node (lf 51131384569869) (lf 7047028807) (lf 15906726093) (lf 15435874320)) (node (lf 32438747504683) (lf 7583965263) (lf 13872528070710125199416) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 133057014022256) (lf 10134610055) (lf 10134610055)) (lf 8929061901273753084066) (lf 12765570287955625001034) (lf 3473723)) (node (lf 14161240211) (lf 12550815898) (lf 15504007367) (lf 3506539)) (node (lf 1400995) (lf 58829174317131) (lf 1695919) (lf 16107044888)) (node (lf 8633913990596238000266) (lf 63227757764691) (lf 1999068) (lf 126456051843126))) (node (node (lf 2885804043) (lf 16443187381) (lf 6241820701) (lf 3162443)) (node (lf 12282159239) (lf 630857) (lf 136904835915977) (lf 3473779)) (node (lf 56628540153895) (lf 981897982156300426) (lf 64329148555347) (lf 16107044892)) (node (lf 1433647) (lf 1089988771796639890) (lf 3350935) (lf 13825065027))) (node (node (lf 13691363466) (lf 100617260679318) (lf 1585337443887579216) (lf 3424599)) (node (lf 32437539397643) (lf 56630687883271) (lf 1630361895557480490) (lf 3383707)) (node (lf 3825541159) (lf 15906480269) (lf 66528306159701) (lf 1335397)) (node (lf 62125695688749) (lf 12617996333166656897094) (lf 3391773) (lf 119861129461846)))) (node (node (node (node (lf 1204363) (lf 16108003440) (lf 1204363) (lf 1204363)) (lf 63225878437907) (lf 5973385241) (lf 3424565)) (node (lf 10035389090457605750792) (lf 34638710399019) (lf 1892455) (lf 3408231)) (node (lf 10478164998020038606860) (lf 99135754527527676485877768) (lf 16175177901) (lf 16643981328)) (node (lf 58827026554891) (lf 5436448785) (lf 136905641238713) (lf 126455514972206))) (node (node (lf 13355901063) (lf 1482805) (lf 121510733439179) (lf 3350935)) (node (lf 46731190542357) (lf 33539064438813) (lf 1908841) (lf 3309933)) (node (lf 1384611) (lf 50033081278475) (lf 13577380161132188991568) (lf 1335324)) (node (lf 4094009387) (lf 63228026183699) (lf 778303) (lf 136351656640566))) (node (node (lf 9597722763) (lf 11437260579666835947558) (lf 121510666338508) (lf 3408207)) (node (lf 963870385950048390) (lf 1679561) (lf 9150666052579048063144) (lf 3309941)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 1666395641519685682) (lf 11678277678)) (node (lf 11142112670088899641358) (lf 6241853525) (lf 3547567) (lf 16107044931))) (node (node (lf 43431850270731) (lf 31339772715033) (lf 63229100089443) (lf 3359067)) (node (lf 10404224881745549475850) (lf 127008023060679) (lf 130307900137643) (lf 3506559)) (node (lf 7046766601) (lf 12322848423588720623630) (lf 13724918087123332661300) (lf 15704342563)) (node (lf 62125695639569) (lf 119311441748167) (lf 3227941) (lf 128657222615126)))) (node (node (node (node (lf 1105927) (lf 16644874360) (lf 1105927) (lf 1105927)) (lf 133602945179827) (lf 136903762043093) (lf 3424567)) (node (lf 5570224147) (lf 32439015923739) (lf 1612345848116297798) (lf 3539303)) (node (lf 1237135) (lf 13490512009) (lf 1974503) (lf 12214255640)) (node (lf 102815948431499) (lf 132505178595533) (lf 136905574121656) (lf 136351119769646))) (node (node (lf 13745036271623) (lf 4094107701) (lf 120960977617098) (lf 3227973)) (node (lf 47830433718291) (lf 4228309039) (lf 66527500755017) (lf 3441009)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 16175177961) (lf 548892)) (node (lf 7315365933) (lf 120410953392339) (lf 1056881) (lf 119859250413626))) (node (node (lf 11476787339) (lf 101717107957927) (lf 6376087639) (lf 3539279)) (node (lf 48932092846103) (lf 1876181) (lf 1925227) (lf 3424633)) (node (lf 100617059360903) (lf 7315496973) (lf 133605898215603) (lf 12483584058)) (node (lf 97318524477583) (lf 14832804051) (lf 3457297) (lf 119860592590926))) (node (node (lf 9961593089371192508422) (lf 66524279021593) (lf 133606435250403) (lf 3318163)) (node (lf 14698111115) (lf 127008023044231) (lf 1062978719843958954) (lf 1335312)) (node (lf 12416589993) (lf 13893198023) (lf 16443662517) (lf 16241279011)) (node (lf 11879702697) (lf 118761685926086) (lf 3211559) (lf 14630559834)))) (node (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 133603213631667) (lf 136354006221000) (lf 3211577)) (node (lf 10403111059) (lf 11584825526706189451290) (lf 15638257891) (lf 3359083)) (node (lf 352291) (lf 14564270217) (lf 1925327) (lf 14630469656)) (node (lf 129205167022219) (lf 131955422773448) (lf 1121530463204868280) (lf 117659958689846))) (node (node (lf 11275411590) (lf 7852171285) (lf 1810525) (lf 3162439)) (node (lf 10256777027746147745798) (lf 581699) (lf 66528037642281) (lf 3539313)) (node (lf 1876149) (lf 120410282221707) (lf 16174948529) (lf 827420)) (node (lf 11879686285) (lf 120410953375891) (lf 3227907) (lf 128655343566906))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 8657805393) (lf 3342675)) (node (lf 10330573028832560971784) (lf 56630151028807) (lf 58830516477995) (lf 3187075)) (node (lf 8486322024707362447522) (lf 14832771277) (lf 1099011914909499570) (lf 14362001443)) (node (lf 11745419407) (lf 14564368533) (lf 3293463) (lf 128656685744206))) (node (node (lf 13892706439) (lf 136901614297269) (lf 827491) (lf 3473761)) (node (lf 981886983751221386) (lf 1035945575462789254) (lf 13429720636300764741676) (lf 548880)) (node (lf 15637881001) (lf 936862535504150670) (lf 9150688575524852891828) (lf 100067235512366)) (node (lf 1080961229026328744) (lf 118211594469526) (lf 3440943) (lf 131956025983066))))) (node (node (node (node (node (lf 1138823) (lf 15704342629) (lf 1138823) (lf 1138823)) (lf 32439284424723) (lf 5973401625) (lf 3244337)) (node (lf 26939175837705) (lf 16711622825) (lf 1908965) (lf 3309923)) (node (lf 10478020865789331144716) (lf 7047094345) (lf 15906726061) (lf 15704342544)) (node (lf 58827026571307) (lf 5436465169) (lf 13872528070710125068344) (lf 119858445107246))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 8929043885775664726162) (lf 12765570287955625000986) (lf 3522875)) (node (lf 14161436819) (lf 12550750362) (lf 15504007335) (lf 3539307)) (node (lf 1466531) (lf 43435877294091) (lf 1080992568866095278) (lf 16241279000)) (node (lf 8633913991695749628042) (lf 63228026200147) (lf 1933532) (lf 128655075131446))) (node (node (lf 5033287691) (lf 1098979476296319124) (lf 6241755165) (lf 3244363)) (node (lf 14429642887) (lf 696393) (lf 136904835915945) (lf 3506547)) (node (lf 30239724199943) (lf 1053955576194228362) (lf 64329148424243) (lf 16241279004)) (node (lf 11142112670088899674150) (lf 1089990970819895442) (lf 3449251) (lf 14362001475))) (node (node (lf 13691617421) (lf 1515577) (lf 1585337443887546448) (lf 3473751)) (node (lf 50029725442059) (lf 98530627489893313900199942) (lf 15906726115) (lf 3408255)) (node (lf 3825606697) (lf 1695823) (lf 66528306159669) (lf 1876131)) (node (lf 26941189333009) (lf 12617996333166656897046) (lf 3522845) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 16241279077) (lf 1335435) (lf 1335435)) (lf 92484965266054652776169490) (lf 8120901705) (lf 3506485)) (node (lf 10035389090457605734408) (lf 34638710399003) (lf 57731273482311) (lf 3424615)) (node (lf 10478164998020038557708) (lf 14027399367) (lf 15906480301) (lf 229400)) (node (lf 90067113590792198824411146) (lf 7583965257) (lf 136905641107641) (lf 128654538260526))) (node (node (lf 13356032135) (lf 3825639475) (lf 121510733439131) (lf 3547567)) (node (lf 14228299922) (lf 1423171020843745308) (lf 66528037642343) (lf 3342701)) (node (lf 1417379) (lf 58829174300683) (lf 13577380161132188991536) (lf 11677319196)) (node (lf 7315234859) (lf 102157552558725185994768402) (lf 210015311609918) (lf 12482797626))) (node (node (lf 10403029131) (lf 11437260579666835947542) (lf 778331) (lf 3440975)) (node (lf 31337759301653) (lf 1745097) (lf 8855486620552901755048) (lf 3342709)) (node (lf 100617059377319) (lf 7315497035) (lf 1666395090623021106) (lf 12214255651)) (node (lf 11142112669538808283150) (lf 7852499029) (lf 3383707) (lf 16241279043))) (node (node (lf 25839664226311) (lf 66524279136297) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 12550627475) (lf 118210990497927) (lf 15772442827) (lf 3539327)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 16712114419) (lf 15704809578)) (node (lf 11215841098488869093392) (lf 119311441748119) (lf 3260709) (lf 131955757547606)))) (node (node (node (node (lf 1543577607) (lf 128658296356966) (lf 1543577607) (lf 1543577607)) (lf 102816485367955) (lf 136903762043081) (lf 3473719)) (node (lf 5570256915) (lf 11584834534455804051498) (lf 1612345848116297766) (lf 3211625)) (node (lf 10403111055) (lf 14564335817) (lf 1974479) (lf 12482723864)) (node (lf 129205167038635) (lf 132505178595529) (lf 136905573990584) (lf 102266795671606))) (node (node (lf 22541666230281) (lf 3825639445) (lf 120960977617050) (lf 3260741)) (node (lf 30238247673863) (lf 1432179320012849198) (lf 66527500754985) (lf 3457393)) (node (lf 1876137) (lf 120410416455883) (lf 16175177937) (lf 13825064988)) (node (lf 7315234829) (lf 133605092925651) (lf 3162371) (lf 12483076154))) (node (node (lf 13624270987) (lf 101717107957911) (lf 6376087631) (lf 3162451)) (node (lf 10330573011789929414664) (lf 125358554317000) (lf 59930565173323) (lf 3449251)) (node (lf 127005875364007) (lf 14027432139) (lf 134156727894226) (lf 1335363)) (node (lf 11879702695) (lf 16443416787) (lf 3490065) (lf 13825253454))) (node (node (lf 11745222795) (lf 11511025036863824265240) (lf 1053968771944571042) (lf 3375457)) (node (lf 14698373275) (lf 1035945575865450695) (lf 1941613) (lf 11677319184)) (node (lf 11879653513) (lf 113813078204559) (lf 16712114389) (lf 16241680498)) (node (lf 16174686383) (lf 972895731106496662) (lf 3162411) (lf 15369715802)))) (node (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 133602945163411) (lf 136354006204616) (lf 3277113)) (node (lf 12013723795) (lf 11584834533905444192282) (lf 128108608643271) (lf 3391851)) (node (lf 417827) (lf 8560262142083443769480) (lf 1925295) (lf 1875992)) (node (lf 6862972516324592599178) (lf 131955422757064) (lf 16443613405) (lf 119858981978166))) (node (node (lf 13423149193) (lf 93091568025198314593337364) (lf 6241869909) (lf 3211591)) (node (lf 12282159251) (lf 614467) (lf 108807751456828358694338600) (lf 3359091)) (node (lf 1026919682631073954) (lf 129207314800843) (lf 132507057856721) (lf 1875996)) (node (lf 15906250925) (lf 133605092909203) (lf 3260675) (lf 131953878499386))) (node (node (lf 7453250302387237781643) (lf 101167352135846) (lf 12987084340327049003088) (lf 3391829)) (node (lf 1269787) (lf 56630687948871) (lf 1630362445917470794) (lf 3219847)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 1099011914909499570) (lf 14362632278)) (node (lf 792729753094504590) (lf 16443482325) (lf 3424537) (lf 131955220676686))) (node (node (lf 13892968591) (lf 12416639145) (lf 860261) (lf 3490145)) (node (lf 33537051025421) (lf 1035945575865442438) (lf 13429734148748914294828) (lf 13825064976)) (node (lf 15637749897) (lf 1712209) (lf 2039929) (lf 102266258800686)) (node (lf 1466419) (lf 1777753) (lf 3457327) (lf 133055537627226))))) (node (node (node (node (node (lf 1204359) (lf 15705350250) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 66526426882073) (lf 3309875)) (node (lf 10035244958226898321416) (lf 1116994424628740264) (lf 1941733) (lf 3342691)) (node (lf 10478164980977407000588) (lf 7047159881) (lf 130307900154029) (lf 16107044880)) (node (lf 32438747488267) (lf 62127843434513) (lf 13872528070709319761976) (lf 11677769774))) (node (node (node (lf 13355835527) (lf 136355683172466) (lf 13355835527) (lf 13355835527)) (lf 8929061900174174208146) (lf 12765570287955624935450) (lf 3277117)) (node (lf 15944596496403) (lf 102816283967642) (lf 15503777959) (lf 3178861)) (node (lf 1859747) (lf 58829979623499) (lf 1974385) (lf 16643981336)) (node (lf 1417261) (lf 63228026216531) (lf 1056863) (lf 131953610063926))) (node (node (lf 5033385995) (lf 1499191) (lf 14832853205) (lf 3342667)) (node (lf 14429905047) (lf 696397) (lf 136905372803273) (lf 3539315)) (node (lf 56628540203047) (lf 1053962173263995018) (lf 1666395641519816786) (lf 16643981340)) (node (lf 11142049619144025096206) (lf 5973385299) (lf 3482023) (lf 14630469699))) (node (node (lf 1171471) (lf 31339772813337) (lf 1585337443753328720) (lf 3490135)) (node (lf 50031738724379) (lf 98531217821732469624815622) (lf 15906726059) (lf 3441023)) (node (lf 7046832169) (lf 44535523139655) (lf 64329148440629) (lf 15435874339)) (node (lf 62125695688721) (lf 12617996333166656798742) (lf 3178789) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 16242221170) (lf 1335443) (lf 1335443)) (lf 102816619602099) (lf 5973286937) (lf 3359031)) (node (lf 1204243) (lf 33539064487979) (lf 57731273252903) (lf 3457383)) (node (lf 1269911) (lf 14564270279) (lf 8855504637150434525356) (lf 1335320)) (node (lf 102816082665643) (lf 5436416017) (lf 136904835801273) (lf 131953073193006))) (node (node (lf 7305658333200028598407) (lf 4094074931) (lf 121510733373595) (lf 3178821)) (node (lf 1237015) (lf 4228341815) (lf 62129454243913) (lf 3285391)) (node (lf 1482915) (lf 58829979607051) (lf 13577380161132188794928) (lf 12214255644)) (node (lf 4094042157) (lf 102158438002440724053245970) (lf 8658034801) (lf 113262180548666))) (node (node (lf 13624254603) (lf 11437260579666835849238) (lf 778327) (lf 3457359)) (node (lf 31337759301641) (lf 1876169) (lf 9150634525732254580904) (lf 3252619)) (node (lf 100616656707719) (lf 6241787981) (lf 134706483716275) (lf 12215148598)) (node (lf 97318524510375) (lf 102762974726248130400632852) (lf 3326217) (lf 16643981379))) (node (node (lf 43431850270727) (lf 66524279136281) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 14698111123) (lf 127008023109831) (lf 15772442795) (lf 196624)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 136905641320661) (lf 16107044899)) (node (lf 11216124826914660876304) (lf 119311441649815) (lf 3309861) (lf 133055269191766)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 133603213615283) (lf 119311374647496) (lf 3506487)) (node (lf 5570453523) (lf 11584834534455804051482) (lf 1612345848116068390) (lf 3309929)) (node (lf 10335993998) (lf 15638077641) (lf 1974447) (lf 13825064984)) (node (lf 102816082649227) (lf 114912791199944) (lf 1121530463204868280) (lf 12214362166))) (node (node (lf 40133852274697) (lf 7852204085) (lf 120960977551514) (lf 3293509)) (node (lf 47830433718279) (lf 1515697) (lf 57731273269289) (lf 3482023)) (node (lf 1482925) (lf 113813212455051) (lf 16175177905) (lf 14362001436)) (node (lf 11879686315) (lf 133605361361107) (lf 3187075) (lf 15369453626))) (node (node (lf 11476885643) (lf 101717107859607) (lf 6376054863) (lf 3277139)) (node (lf 10330573028832560988180) (lf 1630279) (lf 59930565173291) (lf 3473785)) (node (lf 127005875298439) (lf 14832738507) (lf 134156727894194) (lf 13825064995)) (node (lf 11745452199) (lf 14832836821) (lf 3522833) (lf 15369617486))) (node (node (lf 13892706443) (lf 11511308765289616048152) (lf 1089997568963535010) (lf 3408225)) (node (lf 120409073868947) (lf 963883583378350214) (lf 62129722712141) (lf 12214255632)) (node (lf 15637815465) (lf 13893197967) (lf 16712114357) (lf 16643981347)) (node (lf 16174686381) (lf 118761685926038) (lf 3359023) (lf 126458467762266)))) (node (node (node (node (lf 4765048839) (lf 133056611369066) (lf 4765048839) (lf 4765048839)) (lf 133603213598867) (lf 1794139) (lf 3391803)) (node (lf 14161207443) (lf 102816351084699) (lf 15638257863) (lf 3441003)) (node (lf 811043) (lf 1663051) (lf 1892559) (lf 15435874328)) (node (lf 8633913991695816810658) (lf 1728595) (lf 16376496348) (lf 12214640694))) (node (node (lf 1138699) (lf 12416622771) (lf 6241869901) (lf 3342663)) (node (lf 14429642899) (lf 680003) (lf 108807751488355205353373736) (lf 3391859)) (node (lf 1368103) (lf 120410416439435) (lf 1085497268139327664) (lf 15435874332)) (node (lf 15906218125) (lf 133605361344659) (lf 3293443) (lf 133053390143546))) (node (node (lf 15944059559947) (lf 101167352135830) (lf 1585318752055656528) (lf 3359063)) (node (lf 32437539397651) (lf 47834057990151) (lf 1630362445917470762) (lf 3416479)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 133605831098546) (lf 14630469667)) (node (lf 1450033) (lf 14832803989) (lf 3522841) (lf 133054732320846))) (node (node (lf 927837190347636870) (lf 16711622839) (lf 893029) (lf 3514795)) (node (lf 51129237069837) (lf 1646665) (lf 16175177963) (lf 14362001424)) (node (lf 8560118009301034123400) (lf 5436465229) (lf 66528306077753) (lf 11677491246)) (node (lf 32439284441139) (lf 5973401685) (lf 3506479) (lf 136354072559706))))) (node (node (node (node (node (lf 1335431) (lf 16107044965) (lf 1335431) (lf 1335431)) (lf 63225610002451) (lf 8120901717) (lf 3391797)) (node (lf 10035389090457605750796) (lf 1531963) (lf 2007269) (lf 3359079)) (node (lf 10478164998020038606868) (lf 7047028745) (lf 16175177933) (lf 16241278992)) (node (lf 58827831894059) (lf 7583965261) (lf 136905641238745) (lf 15369355310))) (node (node (lf 11208417415) (lf 8929061901273685835922) (lf 12765570287405265141786) (lf 3162431)) (node (lf 29139004497941) (lf 33539064504349) (lf 1044962122311188646) (lf 3244397)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 62129722695729) (lf 286748)) (node (lf 3288703019) (lf 50033618214931) (lf 1056831) (lf 133053121708086))) (node (node (lf 5033517067) (lf 31339772796967) (lf 14832853197) (lf 3359055)) (node (lf 118209782145159) (lf 11953940565911115726914) (lf 136904835670185) (lf 3277173)) (node (lf 56628540137479) (lf 1679437) (lf 1666395641519816754) (lf 11677319203)) (node (lf 11142112670088899674126) (lf 7852433491) (lf 3514795) (lf 15435874371))) (node (node (lf 25839664226315) (lf 66524279136309) (lf 1859683) (lf 3539287)) (node (lf 50031738707979) (lf 118211393167559) (lf 130307900334251) (lf 3473791)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 13724904574675183108148) (lf 15436374118)) (node (lf 62125695672337) (lf 12617996332616565440534) (lf 3195173) (lf 126458199326806)))) (node (node (node (node (lf 89070240874630) (lf 16643981413) (lf 89070240874630) (lf 89070240874630)) (lf 100617462112403) (lf 8120901657) (lf 3408183)) (node (lf 1812127763) (lf 33539064487963) (lf 56631493189671) (lf 3506535)) (node (lf 1269903) (lf 15638012103) (lf 1974507) (lf 11677319192)) (node (lf 96218878664843) (lf 7583965201) (lf 136905574121688) (lf 133052584837166))) (node (node (lf 1122313) (lf 7852171315) (lf 120410684874907) (lf 3195205)) (node (lf 30238247673875) (lf 4228341807) (lf 62129454243881) (lf 3375473)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 13577380161131920359472) (lf 12482723868)) (node (lf 7315267629) (lf 102158438020455122562727954) (lf 1056889) (lf 117660227125306))) (node (node (lf 10403045515) (lf 11437260579116744491030) (lf 778319) (lf 3490127)) (node (lf 48929945346057) (lf 1745101) (lf 9150666052578913616040) (lf 3375481)) (node (lf 127005875314855) (lf 7315628109) (lf 134706483585203) (lf 12482723875)) (node (lf 11879702699) (lf 14564368595) (lf 3326223) (lf 117661569302606))) (node (node (lf 43433863553039) (lf 66524279119897) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 12550627467) (lf 118211393151111) (lf 129207851638955) (lf 229392)) (node (lf 15637749927) (lf 114912858300559) (lf 16443662549) (lf 16107462768)) (node (lf 11879702701) (lf 118211661586583) (lf 3326245) (lf 136353804124246)))) (node (node (node (node (lf 4764852231) (lf 133056342933606) (lf 4764852231) (lf 4764852231)) (lf 102816619585683) (lf 136354006221012) (lf 3522871)) (node (lf 10403094675) (lf 11584834534455803985946) (lf 1612345298024710182) (lf 3342697)) (node (lf 319523) (lf 15638143177) (lf 1925351) (lf 14362001432)) (node (lf 129205167055019) (lf 131955422773452) (lf 136904768684216) (lf 113261912113206))) (node (node (lf 9740205152083657170950) (lf 7852236853) (lf 120410617757850) (lf 3342661)) (node (lf 47832447000599) (lf 1507504) (lf 66528037642313) (lf 3506545)) (node (lf 1876141) (lf 129207314784459) (lf 16175145137) (lf 14630469660)) (node (lf 15906218155) (lf 133605361377491) (lf 3195139) (lf 126456320278586))) (node (node (lf 13624369291) (lf 100617327796375) (lf 6241853521) (lf 3293523)) (node (lf 10330573028832560988168) (lf 47834058006599) (lf 59930564976683) (lf 3506553)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 134156727763122) (lf 13825761358)) (node (lf 11745452175) (lf 16443449557) (lf 3277079) (lf 126457662455886))) (node (node (lf 11745222791) (lf 12416639157) (lf 1089999767986790562) (lf 3440993)) (node (lf 120409073868939) (lf 1035941177416278150) (lf 62129722712109) (lf 12482723856)) (node (lf 12416524425) (lf 13893165199) (lf 16443416757) (lf 16644333688)) (node (lf 16174686377) (lf 118761685827734) (lf 3408175) (lf 128657491050586)))) (node (node (node (node (lf 13355786375) (lf 136355146301546) (lf 13355786375) (lf 13355786375)) (lf 6863008549520194945170) (lf 51133398278219) (lf 3440955)) (node (lf 12013756563) (lf 12550815914) (lf 15638257831) (lf 3457387)) (node (lf 1368227) (lf 50033081294923) (lf 1892527) (lf 15704342552)) (node (lf 8633859947400709554314) (lf 50033618231379) (lf 1999084) (lf 15369420854))) (node (node (lf 1812062219) (lf 16443154611) (lf 6241869853) (lf 3424585)) (node (lf 118209782145171) (lf 811075) (lf 136905372803303) (lf 3424627)) (node (lf 30239724216359) (lf 129207314768011) (lf 1990771) (lf 15704342556)) (node (lf 1062946280693907596) (lf 981902380739747986) (lf 3326211) (lf 136351925076026))) (node (node (lf 24740957921293) (lf 101167352037526) (lf 1585337443887579224) (lf 3408215)) (node (lf 50029725442067) (lf 56630151012359) (lf 1630362445917274154) (lf 3359103)) (node (lf 3288670247) (lf 14832738445) (lf 2007157) (lf 14631067738)) (node (lf 26941189365777) (lf 1761367) (lf 3244315) (lf 136353267253326))) (node (node (lf 9346855575561) (lf 136901614297257) (lf 958565) (lf 3539297)) (node (lf 51131384569883) (lf 5973286983) (lf 132507057873069) (lf 14630469648)) (node (lf 1400875) (lf 5436465225) (lf 13872528070710125199448) (lf 113261375242286)) (node (lf 63225610018867) (lf 5973401673) (lf 3522863) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e2413c3b707e1 0x113c1b3482988fa 0x1242416c3811057 0x124a417c2b9057e) (w 0xb4a418c117023a 0x1b8434348338626 0x20de36985f8906b 0x103c38e48398d16)) (q (w 0x208c20787209077 0x20fe04c82a0907b 0x1b4241dc83b1031 0x1b4c35848418da6) (w 0xc4c20d48438da2 0x17d637085f4908b 0x1b44423c6d30ced 0x160c425c4631093))) (q (q (w 0x213e255857e909b 0x21462e586df0b55 0x19ca429c6e10d9d 0x1b8436f48558dc2) (w 0x21662d5867310af 0x20d4367485b88c6 0x12ac427849110bb 0x20541c7870090bf)) (q (w 0x18d433885ec90c3 0x1a32431c2c7024e 0x219e24b88658b8a 0x16ac42bc8570d9d) (w 0x1832435c84f10d3 0xedc218485390a6 0x21be37086ae90db 0x19cc23148718dbe)))) (q (q (q (w 0x18c436686a690e7 0x174a318c2c709f2 0x5140e145d38cfa 0x21d62fa86ae8d4f) (w 0x1d0243bc219053d 0x16aa43cc7f9087e 0x1724375487b8dd2 0x3ac150487d8b56)) (q (w 0xe3c231487f843a 0x112c22687e09103 0x22160c381c69107 0x221e091821d001d) (w 0xfda444c0c50229 0x1a1a445c30b0626 0x210c295486f90de 0x12941fb488d8b0a))) (q (q (w 0x224611e821e911f 0x155a449c1b70b3d 0x1d6c00748958ad6 0x226633e867a912f) (w 0x193a326c6b50c99 0x226e2fe864f8cfa 0x19a244ec5c30c21 0x227e33986698dc2)) (q (w 0x3a30ec6dd0c39 0x1d44007475f8ebe 0x1b9637285aa8ea3 0x10d243ec87d0c2d) (w 0x1f42199c4470666 0x17ea450c75f00ea 0x1d400748a38b8a 0x113c226875b0f9e))))) (q (q (q (q (w 0x229e2268780914b 0x1d8e1698763001d 0x1832454c44b0fe5 0x171c30a48ab8dc2) (w 0x1214243859c8b8f 0x22be3698660915b 0x1ae232ec6e10cb9 0x3a458c52f0b92)) (q (w 0x1ad4373474d8e9a 0x17ee2d585fb1167 0x17242ff48b58392 0x22e622382d2916f) (w 0x19ca45dc4010f51 0x22fe1f288bd8cba 0x1d6e3f2875b0275 0x167a460c62d058d))) (q (q (w 0x231624288c3890e 0x170609385c10bdd 0x164a2f7c33d0869 0x6d414f48c78ad6) (w 0x112c3af48c9856e 0x233622687ae9197 0x233e03a80730efd 0x234608f812304c1)) (q (w 0x3cc07780eb0ebd 0x2356039811491a7 0x1ec08a48d781de 0x236e30e860e91b3) (w 0x3a46ec56b0aa9 0x1b8432348df81da 0xdac470c6730c8f 0x19ae36e866a91c7)))) (q (q (q (w 0x239e21188e58cbe 0x1ea2474c56b0b1d 0x20dc30848eb8b5e 0x23b619e8430906f) (w 0x23be40b83a50fe9 0x14ba478c4ab0929 0x1d2400748f390de 0x2346468800e8e93)) (q (w 0x20623abc757001d 0x121c2a948f58b5e 0x47c0ad48f78902 0x1ba633e86e891f3) (w 0x23ee2d885af1045 0x164247ec20d053d 0x1aca47fc483090e 0x10043c846b38b8a))) (q (q (w 0x1b8434c49018f02 0x240e42185848d33 0x241609781350509 0x241e18e839d086d) (w 0x1aea35fc6d30d7d 0xd541a146bb8dc2 0x1ec484c433086e 0x24362e486c49217)) (q (w 0x1fd2487c16d02b1 0x183a488c79b028a 0x1192489c6bd0dba 0x1b3c2c249159092) (w 0x246611e82a0922f 0x246e0e588370491 0x246a48ec8370395 0x246e2d48205030e)))))) (q (q (q (q (q (w 0x179448fc6d90b65 0x624490c1270002 0x15842c141838306 0x248e20785828313) (w 0x922492c6dd0d79 0x1aec367485390a6 0x244c12549278a8e 0x72a494c5a90a8e)) (q (w 0x244c127492b830e 0x2496c5a90a8e 0xada2d9c5b50b66 0x103c23245b5836a) (w 0x1a2630e8688925f 0x1884498c8a30385 0x24d636e85f69267 0x1e420acc11f02b1))) (q (q (w 0x1f7249bc7bf030e 0x113c3cb4939889e 0x24f622787de9277 0x1f4249fc0f30865) (w 0xa6a4a0c44b089e 0x72a4a1c5a9040a 0x17243114945828a 0x188e13689228b93)) (q (w 0x45248ac40f122a 0x51424b4923815a 0x4942408474928f 0x25262e2861288eb) (w 0x16124a5c44d0f9d 0x14ba4a6c4651092 0x16944a7c38f03ca 0x254e255858492a3)))) (q (q (q (w 0x16824aac55f0b39 0x240c29749578abe 0x256627e859c9207 0x10c445cc4451171) (w 0x252e227894a92b7 0x15e24a2c5a91289 0x51448d495d87ae 0x257e11f85a09237)) (q (w 0x255235ec9350d79 0xa8a4aac54509e6 0x10e44ab49618856 0x1a7e35a869e92c7) (w 0x250a4a4c9490d19 0x61c4b2c4970d12 0xa524b3c469028a 0x61c26f4969840a))) (q (q (w 0x25b636e869a92d7 0x113c3ab496f8c1e 0x25ce2af859e92e3 0x9b438b497589e6) (w 0x25e61e983c092ef 0x168a4bdc27b056d 0x1724149497d89e6 0x260645c843492ff)) (q (w 0x71c34dc9350d35 0x1eb249ac5a909c2 0x3cc1524983889e 0x1e422588a0930b) (w 0x922450c94106c6 0x112c3d84987828a 0x262e07680eb1313 0x1fda4c6c44b0fe9))))) (q (q (q (q (w 0xf6c2d1498f8896 0x264e22787d69323 0x9b44cac44f0e29 0x1b643294997927a) (w 0x25324ccc62d0ca7 0x19024a6c38f0956 0xcbc31686418db2 0x237c3fe432f858e)) (q (w 0x1e403d874891bf 0x26760ee852c9337 0x1aba4cfc5a512a5 0xedc21b49a18cba) (w 0x1a2e369868a9347 0x2696013802b07f1 0xde24d3c3d505a5 0x152a4d4c0230056))) (q (q (w 0x93c2348617121a 0x26ae35e854a921b 0x14aa4d6c0ed0229 0x13560e1849309aa) (w 0x70a4d7c2ef07f1 0x26ce12689b1906e 0x21764cf885d0925 0xa924dac4050b05)) (q (w 0x236c12549b783f6 0x25564aa84da91b7 0x13524dcc55f0b1d 0x171435785f90d1a) (w 0x184430985cb0b86 0x9b4255824d0c1a 0x13560a285a90b4a 0x163c2c981790995)))) (q (q (q (w 0x14bc43784948b87 0xcfc21b45c58b4a 0x17fe45885fe8b97 0x98412e816d11f1) (w 0x1c36386800e8c23 0x16a44a1820511b5 0x22c6358852e90df 0xb1c000891f0c59)) (q (w 0x29401a80310c5b 0x236e06a80d70152 0x247e28f851b08e5 0x26ee0fe82031241) (w 0x12ac0a288f30925 0x4a400748f38b4a 0x26f610c82608253 0x96a4dfc2190549))) (q (q (w 0x56e098827702b6 0x1ff24e0c2610f31 0x1fd43fc87f709aa 0x1cd24e1c7830e32) (w 0x93a4e2c7e101ca 0x5142d489b19362 0x11ce2408472938f 0x1dfa4e4c44f0fb1)) (q (w 0xc3417a49cb889e 0x273633e86b685eb 0x10d24e7c3b707e9 0x154a4e8c447066e) (w 0xed421989d387b6 0x163c0bc859293ab 0xfe418683f493af 0x6ce0d9886293b3))))))) (q (q (q (q (q (q (w 0x276e21b83550865 0x9724eec2190ab9 0x215c2c1420f841e 0x216422f48578b56) (w 0x278633586e293bf 0x18b24f1c5ab0842 0xd0a4f2c31f0652 0x279e219843100ae)) (q (w 0x27a611f854f0af1 0x1e4c4f5c0f30541 0x13bc15249ed855e 0x118a277c0f3086e) (w 0x18b24f7c3e5117a 0xa7a4f8c3a7073e 0x212c2c249f3847e 0xd02425c4ab081e))) (q (q (w 0xfe24fac2d30762 0x227c22f49f785da 0x19f436149f98846 0x19ea4fdc66f0a8a) (w 0x8642aa467b939a 0x12b41c58528939b 0x21f643e824a93fb 0x27fe23188e106cd)) (q (w 0x117a2e3c5c70cc9 0x1dea330c661108e 0xe042944847854a 0x280e1bf84629403) (w 0x23e2502c40f08bd 0x1ba43324a0782d6 0x1b8c2d546e98b56 0x282621c85a08dc7)))) (q (q (q (w 0x1a3231bc637058d 0x12ac24885ab1166 0x2154306468d8f1a 0x1b7c42a845a8c1b) (w 0x199633e86648dbf 0xa6c42ac5c90dd5 0x210c29448b38b56 0x1e243c684ab109e)) (q (w 0x185e31586169087 0x282e1f8802907e9 0x28362b784e30aa5 0x210e3c683811085) (w 0xfc2507c1f7056d 0x23e2508ca0b05ee 0x284e12d825d004e 0x283450ac50105a5))) (q (q (w 0x227c2304a0d8f0e 0xf3c1e985c2942f 0x28343c3850105a6 0x14a44d083e09433) (w 0x26862d8838105b6 0x268450dc5190efd 0xb4c1d987811202 0x28643c884ab0a02)) (q (w 0xe7427987870f1a 0x13f42258789141a 0x1e0c1da8a149343 0x26863c38a0d1342) (w 0x16aa506c0f30ef5 0x12ac248487190e2 0x19dc45783e2942b 0x287613d825a9433))))) (q (q (q (q (w 0x97a4d0c5171341 0x15ac2a94a1f84fa 0x288e2b5859e9443 0x15ac2ce4a259342) (w 0x28361568a0c944f 0x132a4adc33712b5 0x22f422d4a2982de 0x18d41634a2b87ca)) (q (w 0x1b4c0d788b08c6b 0x210c35286d109f2 0x1a042af86d90afe 0x1df4233846f0aa6) (w 0x134429f87850e8e 0xe043c484ab0b5a 0x10e42ce44f98f1a 0x19cc421c45b0da3))) (q (q (w 0x217c343855f0dc2 0x1e2425585ad0922 0x217e3c683810896 0x1464458c41b1421) (w 0x13e442f4a2d944a 0x240428c877f05b6 0x1e441a387891342 0x1e1c4ad87810f06)) (q (w 0x28943c382d3145a 0x256e0d7863089f3 0x16aa512c8490afd 0x143c27c46df8dbe) (w 0xda4470846089f3 0x26664cc82c6945b 0x19ba517c8e308c5 0xf54218466f8cfa)))) (q (q (q (w 0x28c607b84368cfb 0x167a42ac8550b55 0x28ce27c856d1342 0x1e2251ac86b0f19) (w 0x28d43c4468d8d1a 0x28de2b784f8946b 0x13e44d083d50b39 0xab43bd44f9946e)) (q (w 0x1e44480885e9473 0xb6c287855308ce 0x1e2428c877f0f02 0x28ee1c0845a90bf) (w 0x1e0c21884391202 0x1a1c370867310be 0x1e0425582db0922 0x13ac3bf8a110f1a))) (q (q (w 0x1e244d085190a1e 0x154c2338a330f22 0x1e0a27cc4f9146e 0x14644e546878896) (w 0x215414a44f989f2 0x215642c84608dc3 0x28cc3c885af09f1 0x16ac4f0842289f3)) (q (w 0x217e0bc82b690b3 0x20b24f0c2db06cd 0xbb41f84a3385b6 0x13e628b84f8946f) (w 0x283451ec27d0ef1 0x290616a836a947f 0x11ca521c27d0b25 0x48c1124473824a)))))) (q (q (q (q (q (w 0x55e08f8156844b 0x11da2bcc4870af1 0x48c1114477824a 0x66e090819a8447) (w 0x6820cec1210339 0x4840cf41a18242 0x57608f815c833f 0x882113c123044d)) (q (w 0x48c10f42218246 0x68e09081a2843f 0x1322286c4850a19 0x120c26544c98906) (w 0x133e24184ce8997 0x2242266c4830999 0x1d44cd48918246 0x243e08f890e9337))) (q (q (w 0x247a4aec48712b9 0x121c4f4491f824a 0x28361588a0c93d3 0x159a427c5ad109d) (w 0xae4172456788fe 0xcc615d833085cb 0x12f225dc47b0975 0x11fc2b444bd88f6)) (q (w 0x82e08d820a8ad3 0x13ea08bc1170291 0xaf41d7414988fa 0xeae15e83aa875f) (w 0x62a1d6c2bd0759 0xae4171418b8232 0x11b608e846c85c7 0x11ba235c11d08d5)))) (q (q (q (w 0x16bc311446f823a 0x188e2d8888089f7 0x237a440c9770fdd 0x4b40ad48df8eee) (w 0x24562d7891482b7 0x27ba0c1c1190305 0xaec4f249ef889a 0x27fe22789fe93cb)) (q (w 0x28aa4f8c2bd13e1 0x112c4fc4a2b889a 0x212e2d7884a93f3 0x24a6c5b11299) (w 0x16fc00045bd8b7a 0x16de2db80008b7f 0x22dcc5b90001 0x179409340018b76))) (q (q (w 0x17962f381268b77 0x49a2f3c5e9024d 0x17b409345e98bd6 0x17ae303823a824f) (w 0x8ea2f6c6090475 0x189c159423b8c16 0x181e31782c68567 0xc22163c633058d)) (q (w 0x196c1e643098c7e 0x182637585aa879b 0x17822d5c6e70b55 0x1b742f545e18dba) (w 0xf3636e83cc8bd7 0x17b22edc6d30bb5 0x1b4c18445ed8da6 0x174635a85d08613))))) (q (q (q (q (w 0x17722eac62b0ba9 0x18ac2f145dd8c56 0x182e36c86808bc7 0x17ca313c6d90c71) (w 0x1b6415945f38db2 0x16de36d85b68567 0x181a2f2c6db0bc9 0x1b342dc46078db6)) (q (w 0x179e36685e68b73 0x17a2000c6ad0001 0x1ab416345e98d5a 0x176633885d8858f) (w 0x16f2315c6710cad 0x19c431a45bd8ce2 0x173631485cc8c5f 0x16fa2e7c6290b9d))) (q (q (w 0x47c00745bf8c52 0x4b6096800e823f 0x3a092c125001d 0x48c00741218242) (w 0x4ae095800e8247 0x3a314c753001d 0x1d9c00746338ec2 0x18e63b9800e8c6b)) (q (w 0x3a31fc76f001d 0x1ddc00746578e52 0x19c63b5800e8cb7 0x4ea007c6f1001d) (w 0x2c09d4007800e 0x36006813a8017 0x11aa09dc2bf08d9 0xafc237446b857e)))) (q (q (q (w 0x4ee23c813a88db 0x11b2235c47908d5 0x120423b446d88f2 0x11de240891e88df) (w 0x27b2340c3d313d1 0xc9c4f046ad8562 0x1b3633586488d6b 0x1de2369c2ad1479)) (q (w 0x224236cc2ad018a 0x1c09146db84a6 0x162415b46dd8016 0x1bae02a819e8dcf) (w 0x1bc6002809d0c21 0x1812394c0a10541 0xce421a46058b7a 0x1d8630b824a8ea7))) (q (q (w 0x15723b3c3d113a5 0x1b8a3b5c55507a6 0x2741df476f8cd6 0x1dde05183be8ee7) (w 0x97a48fc4670ab9 0x16fc34249d382aa 0x1440cf49e18276 0x34003874893d3)) (q (w 0x1407c49ed8016 0x247e1ce891e947b 0x291610d80bb04b9 0x96a523c39d07c5) (w 0xe742194a4982d6 0xbc41fc4a4b81b6 0x1b416f836a949b 0x293e1d489e485bf)))))))) (q (q (q (q (q (q (q (w 0x1e1c140828313d9 0x1b6636c877a94a3 0x2672369c6d30ef5 0xf4c2d0499d89e6) (w 0x295613182b694a7 0x151252bc0b707c5 0x18bc34a4a598abe 0x1aa631786a88d2b)) (q (w 0x10d21b8c37107e1 0x2643a44a5b81e6 0x151a52ec3f51416 0x3b43a44a5f83f6) (w 0x15cc2d04a6181e2 0x29961ce83f494c7 0xa82533c0a30de1 0x1082534c0db03f6))) (q (q (w 0x177446d49fb93f6 0x29b628b878a94d7 0x168a537c39d07e1 0x141c2d14a718872) (w 0x27b63c389ec94e7 0x10821d6c9990759 0x11ca53ac39d064e 0xc9c4f14a778a22)) (q (w 0x10841b2845a93c7 0x22bc335889907c2 0x29e637286e310f6 0x20b453dc01705c9) (w 0x1e2253ec38106d2 0xe0436f4a7f8a22 0x5c2df863c8dbf 0xda453e83a9007e)))) (q (q (q (w 0xe042108425105a 0x2a0e207870e9503 0x1084542c2d514dd 0x2741e14a87905a) (w 0x1e32544c3f707e2 0xb6c53f4a8b8a1e 0x2a3628b878894ff 0x29ee1b48a7b06cd)) (q (w 0xdb2547c3830de5 0x27942d98425007e 0x11b41f284970032 0xdf431788c10d06) (w 0x19ac327889908b6 0x1b8c43d88af0d16 0x29e41cf83a70dca 0x159a00cc78905b6))) (q (q (w 0x154a1b6c585046a 0x15fa548c56f0766 0x107c416436d86da 0x15c42aa4a9387c2) (w 0x279a54bc211152b 0x125a54cc4fd0a0e 0x542df4117822e 0x2a6e1b583670086)) (q (w 0xf841f28091075d 0xebc54d8658953b 0x19661f083e50122 0x216a4ccc9991539) (w 0x2541d54a9f8702 0xcc204ac5470a8a 0xcc61b583670086 0x21ec44c8a8f08c5))))) (q (q (q (q (w 0x29360638a4c9543 0x14a4297834f12b5 0xb541fb4aa38956 0xd3c1a484da954b) (w 0x1e445418aa0954f 0x2a862e086969507 0x22e2554c5090b3d 0xcfc21a4aab85d2)) (q (w 0x16842a782a0955b 0x286650c845e955f 0x2a2a558c2f107ed 0x8542aa4a8b8702) (w 0x2841e04ab38ae2 0x27c12e4ab5886a 0x2ae62938580956f 0xf8255dc2db07c1))) (q (q (w 0x28c3944abd873a 0x1baa560c3c1157f 0xa8a561c2a1036a 0xc2c5444ac58326) (w 0xe742a44ac78596 0x2841a184349593 0x2b2e4f383c10012 0x2ac2566c21904b5)) (q (w 0x30c1fb4acf8186 0x27d43a482eb15a3 0x190446049f5867e 0xb6c1a486418662) (w 0xf241c08a3307fe 0x27441dc89f49467 0x27d63c38433086a 0x157c2dc82090a91)))) (q (q (q (w 0xcc42e180430c86 0xb54175882d06d6 0x110c3bd83f7073a 0x1cac07980c31416) (w 0x1e044fa8a610022 0x118423183fb1466 0x2264287878d0702 0x16ac43d86bf0c9a)) (q (w 0x1e1c28b87890dca 0xd8c3a3877d0f0a 0x2a0c26887830f1e 0x226454584608413) (w 0x826104843910f6 0xada321c6950975 0xc744aa49f584fa 0x25562198435073a))) (q (q (w 0x29f4519c4030e1d 0x1cac22188c10c4e 0x10d418e882d05fe 0xf24244877d0f0a) (w 0x29f63c185110f1a 0x98412f823d0449 0x2b56060815515a7 0x14b40b2830510c5)) (q (w 0xa9c2d184f30a52 0x1de410282950552 0x1dec395844315aa 0x36c0798a6101da) (w 0xf24288878d14fa 0x1acc44c846108c6 0x16ac43d861d0c9a 0x1d1c3be87850dc6)))))) (q (q (q (q (q (w 0x1e02182c7830f1e 0xac24b83f705b6 0x1de40608261027a 0x151a53ec1fb040a) (w 0x1dec53e8ad792ae 0x118c0798a6107f6 0x1afc4b6889912aa 0x1b94371887b0d16)) (q (w 0x2a3c182878908d2 0x8243c1878b0f1e 0x10e454784608413 0x826104887b1132) (w 0x4541fb80651481 0x104c20882d2860b 0xf541ac88329483 0x29f655a84309067))) (q (q (w 0x190a547ca3308c5 0x9540ab4ab582ca 0xfdc253802702da 0x15d413c859084ab) (w 0x95612a859695b3 0x168256dc5030b45 0x14042d14add8aea 0xa8c04f822295bf)) (q (w 0x2b8e2728ae1853e 0x62a572c51708e9 0x15120c5c5bb0be6 0x9822f9c6e50d7e) (w 0x9fc2cb4ae7842e 0xa0c2cb4ae98986 0x13cc29484a915d7 0xe042d1850f0f1a)))) (q (q (q (w 0x15d44f6850f0f1a 0x2a0c21c8adb0b42 0x165a576c8510d5e 0x19cc2304aef94a2) (w 0x2bb4287878d0702 0x2dc3bc4aed90a2 0xbfc5404af18e1e 0x29c44f186df074a)) (q (w 0xe04416852909e6 0x1df424484bf0f1a 0x12a41938a830e8e 0x19bc32788510d5e) (w 0x824576878b10f6 0x13cc53844bf8f1e 0x278a579c4db1503 0xb6c3c08af314de))) (q (q (w 0x1e24234849105aa 0x1b8c345896d097e 0x1e2c193878f0dca 0x12fe254820915da) (w 0x14b429483011569 0x14443c68381105a 0x15ec3be878509e6 0x10ec21e8a710912)) (q (w 0x1e242348af2956b 0x1abc327896d156a 0x1e3c428887b0dc6 0x824576878b064e) (w 0x14443c64ab59506 0xe943c08a8715eb 0x21ec4f1864f0cde 0x2bb43c583270f1e))))) (q (q (q (q (w 0x211a57bcab50412 0x157c2a381fb0522 0x138406d817f0b1e 0x19bc35f896d084a) (w 0x11a443d86e50dc6 0x12fc55a8af70f12 0x1e2c193878f1506 0x293a148c20915da)) (q (w 0x227c21244bf8746 0xe04231484788be 0x214433985110f1a 0x2ad61488a4f87f6) (w 0x116a55dc3a51575 0x19cc2808a8b14e2 0x1e043c38a4110a2 0x1e2443d86651576))) (q (q (w 0x1e3c10483fb156a 0x277a576c2911506 0x11a4579829107f6 0x25b4576878b064e) (w 0x82455a87890dc6 0x22e451342098f1e 0x26863c389a10523 0x1b4636885070a45)) (q (w 0x2a1e3238669150d 0x10c255ac4f30b3d 0x289a576c35d06ae 0xedc5208aed088e) (w 0x2be61ac82d295ef 0x6257dc2190541 0x134427c851705fa 0x14fc3a3877d0f0a)))) (q (q (q (w 0xfec53c839d0412 0xb6c55e85528033 0x277a27cc78908e6 0x14045138a798872) (w 0x2a0c1fd87871482 0x19945494abd8412 0xfec43d80190c9e 0x1e0428b878905b6)) (q (w 0x25643c64a93957a 0x15ac00c8a930872 0x2af43c082091506 0x191416283308033) (w 0x191c32e8a9b0cb2 0x116c51586730162 0x289c2818a5092b3 0x1e2416d89590872))) (q (q (w 0x2a2c38785910a2e 0x643c189a1062e 0x1df42688abd0f02 0x15ac1fd853f0e8e) (w 0x278a00cc2091506 0x11cc2a9839d0da2 0xd8c3c38a41149e 0x1e2c1048a830ad6)) (q (w 0x293c27c46d18032 0x21ec33286d10f02 0x824541856b07f6 0x3cc15144f98032) (w 0xe7437483e08da3 0x1e2423982db0aa6 0x1e0c57b8781149e 0xfec2b5801909f2))))))) (q (q (q (q (q (q (w 0x6654182090f0e 0x14a227cc2db1519 0xe0442886af156a 0x642b5858f0952) (w 0x2942374ca830412 0x164c374878d1552 0x2a0c10480190ad6 0x154c3bb85548033)) (q (w 0x1ba60ba84ca8413 0x12423bbc0191435 0x170a4acc2d508d2 0x15a24d0c2cb0ae6) (w 0x286e2a2854b045e 0x167a527c57305a5 0x100c52b4a838a06 0x298e53182d294af))) (q (q (w 0x2a2e00c851d0efd 0x1e34546c38f0de5 0x214433984610a26 0x1182549c0190efe) (w 0x19ec2964ab5871e 0xb2c1738a88957b 0x2126424845e95fb 0x13dc29581a709b9)) (q (w 0x124c3178161024e 0xe1c2b085630b0a 0x1e3451a84ab0716 0x11a43a3877d0f0a) (w 0x1a2c42886cf0d5e 0x1e24371896d0dca 0x2bfe303863a834f 0x124a580c2cb0891)))) (q (q (q (w 0x269a0a0c4b30282 0x2b45234b0386aa 0xeec05f83f4948f 0xecc2b68552960b) (w 0x2c261dd83f4960f 0x1b22434c8690b09 0x19ec2314b0b8c5e 0xf0a587c529161b)) (q (w 0x2644fb4b11879e 0x107c5794b138142 0x11a40d38a1b083f 0x1b8c492896d0f12) (w 0x1e341c5862f0d92 0x10f421d877d0f0a 0x1ddc3c54af39526 0x2144339846315e6))) (q (q (w 0x1e0c3c78a8b0a26 0x1512579c0190efe 0x12a42c7855f083e 0x2a4c34684910f22) (w 0x24944b6846907f6 0x1e24372868b0dc6 0x12ac5378a1a883f 0x1b24171801d0926)) (q (w 0xbfc460862f0c4e 0x1e143c6841f05aa 0x2a4c21d843d0efa 0x11a41fd80190f02) (w 0x1b9434586e3124a 0x1e2c28e85130f12 0x643bf8af30eee 0x2a4a20fc7830f1e))))) (q (q (q (q (w 0x2894231468d9412 0x289633286c28eef 0x115c4288673151d 0x107e549841f15e6) (w 0x10c418e897d09b5 0x29be2348439073a 0x15141e58b0b1435 0x2a9c0d3838b14de)) (q (w 0x19cc4b6892508c6 0x1e3423488510dc6 0x1e1428c85130f16 0x1dfc20f8a930efa) (w 0x1e3c54587890032 0x29764768a5c834f 0x1512519ca330f01 0x28cc52e839d12ae))) (q (q (w 0x1b8c4b6892512aa 0xfec28c878b08d2 0x107c5458789034e 0x10e400c877f0f1e) (w 0x28d43c841a79526 0x14a220fc55f0ad6 0x12ac42886af12fa 0x1e2422b84390f1a)) (q (w 0x15ac20f87911526 0xb3c28641a7834e 0x144c0d3868c883f 0x6600c877f0a3a) (w 0x188c0d3c67b0a5d 0xe941f1467b871e 0x28ce1d283e08d1b 0x28d61db82e707e1)))) (q (q (q (w 0x167a52ec5750b25 0xc5c2c382d306ba 0x293a537c3d50f0e 0x13142d185a10a0e) (w 0xf6c16944c58f0e 0x14ec26283590b3e 0x167a29dc787062a 0x14c629885370dce)) (q (w 0x27b4373c5750b21 0x293e0fa81f714a2 0x293c2848a51056d 0x1674419858e9517) (w 0x1e1c41985a2951f 0xe9456387809527 0x10e41ac89fb05a6 0x1e3c2348a930b46))) (q (q (w 0x2a3c2af856b0ae6 0x14c45278a8b0a7a 0x143c3c4878b064e 0x16c43c8878d0a22) (w 0x1dfc3c187870b5e 0x2a4e2b885a093f7 0x1a82563c5710b3d 0x27ec00c46a18c9e)) (q (w 0x16c4289878c93f7 0x27ee4fd8af38032 0x2a2e5278a8b0a79 0x2dc45f44c5898a) (w 0x2a2a45fc45d05b6 0x16bc3c884c514de 0x279a262c5b10f1a 0x141c27e82d3079e)))))) (q (q (q (q (q (w 0x131418988330b46 0x643c385b10f1a 0x1e42262caf313f6 0x14c45454a6f8b5e) (w 0x16bc2d887910f1a 0x2bba579c0191517 0x2bbe29d85a30a12 0x1dec36282050ec1)) (q (w 0xe7411182a10a8a 0xfc405680bd021a 0x1de43c7830b1116 0x1e0420188be8ec3) (w 0x1e3c3bc84690ec2 0x98c13e87890f16 0x143c2af856b0aea 0x163c2cb870f0a22))) (q (q (w 0x10e429d837b0efe 0x1e1c2628aef1172 0x16c43c68af313f6 0x16f4364453b8032) (w 0x6429d8a6e917f 0xe4c45c8a628a77 0x16c4545878d0722 0x27ec29d8a6f0f0e)) (q (w 0x6ec2cf40198032 0x14ee120859e8723 0x188a4fdc1dd056d 0x1612537c38f157a) (w 0x2a2e2d384b904e2 0x47a55ec0e50845 0x1572577c027013a 0x65415144ef89de)))) (q (q (q (w 0xfe41b9843695e7 0x103c3884b158772 0x6641524b178f52 0x2c6e07984369633) (w 0x1d3258ec3810f49 0x2c7e3cf800d0016 0x2c7a590c43f13f1 0xf3c2a94b1f800e)) (q (w 0xe944734b2387ae 0x143c3d248e79466 0x1dce1e78772964b 0xa7a48bc65d122d) (w 0x3ac3a64b27842a 0x23841b44b2981de 0x105c16584189657 0xdb6585836c882f))) (q (q (w 0x191c22a86b50cb1 0xc2433b44198cba 0x2c7a35ac03508c6 0x8741504b0b8f3e) (w 0x2cb60dd85a2963f 0x10da597c16f02b9 0x1e6c07986ad0d02 0xda418e83270b3e)) (q (w 0x14743d1879700de 0x14bc25587a10a2e 0x29bc32386b309e6 0xe3c0f286730cf2) (w 0xabc3c987a90c46 0x7ec3564b318dea 0xe743d384690a96 0x1e6c07984371346))))) (q (q (q (q (w 0xb6c18e83270f32 0x191c35d836b06d2 0xe0c03784630ce6 0x14443cb87a30f42) (w 0x2cc43d285130a1e 0x2cc615787930dea 0x2cce151809f053d 0xabc3d281e5038d)) (q (w 0xdbc18d4b35830e 0x111c21b834306e6 0xea1b7c4331172 0x1afc52c437382ee) (w 0x2cde26e869d0b42 0x255259cc8b90865 0x88a4aac96d124a 0x13cc2964b3b847e))) (q (q (w 0x1514489824c967b 0x163c2cb855f04c6 0x2cfe1ad85a29227 0x2bbe1f88aef07ed) (w 0x125a5a0c3d50865 0x22dc0e349499292 0x17fe2ff81c89687 0xb4a1a9c3530729)) (q (w 0xc3459c4b419682 0x26b25a2c3f907ea 0x2c441fb49ad817a 0x2d2604d8122968f) (w 0x10dc21a83d115f1 0x154c11f821e9697 0xc3417b4b4d8aba 0x2d461fc83f5169f)))) (q (q (q (w 0x1dc08889710772 0x252c4a0851f00e6 0xedc2ae4b538a42 0x154c11f855c96ab) (w 0x15d420d4b57876e 0xf640554b5987ae 0xfd41758b590486 0xf664a580c307f2)) (q (w 0x22e20d4c1a91241 0x157c1fc85a105d6 0x11a42a58547073a 0x2d5c10f855c96b3) (w 0xbac20d4b5b876e 0xfd41eb858b16bb 0x8941db855307f2 0x2d7e061826104be))) (q (q (w 0x250c30f86bf16b1 0x264c4e48939040a 0x11dc28f851b16b6 0x36c00282450faa) (w 0x30c08a80f30f5a 0x250403b844d0f9e 0x9225b0c17f089e 0x152c362861714aa)) (q (w 0x4f40e989a5073a 0x25f25b1c2050b52 0xf64359852d0856 0x1bec00386c1071e) (w 0xad40f781f116b2 0x45400287d50b4a 0x1dc22687cf0186 0x76c0ee844f1282))))))))) (q (q (q (q (q (q (q (q (w 0x89c234820516c6 0x264c3ed89c91272 0x145428d8b6116b6 0x3cc3d684770a3e) (w 0x1403b80c3022a 0x2504226844f0f9e 0x29042c94227848a 0x265c1ce855f13b6)) (q (w 0x92c2a5854704c6 0x25042d4889d0d7e 0x7c42ba800a87b3 0x157c494899703de) (w 0xc7426d84f30b3e 0x2b41ec869d086e 0x26b43ab80f1022a 0x11a44a0822716a6))) (q (q (w 0x147c4c9851b1392 0x113c3ea844d0f9e 0x14bc1c786fa9253 0x98c4cb85970952) (w 0x152c36286170496 0x774494839d07d6 0x169414d817f03b6 0x1ac428a87db0b52)) (q (w 0x45405683d90c3e 0x2d4c4d6875701e2 0x27242348941044e 0x1f3c28f89930a36) (w 0x2d6622787d5089a 0x16f429781e7024d 0x1ccc37d80dd071e 0x9940a385970952)))) (q (q (q (w 0x93c131899704d2 0x152c36286170496 0x16a42d2839d07d6 0x2b43aa87c10fa6) (w 0x113c22687cf0e2a 0x16449481da828f 0x1f6c5ac8147086e 0xf64358803d0a2a)) (q (w 0x1d5c0788115015a 0x25041138b53135a 0x264c28d89c908d2 0x1f5422687cf0a3e) (w 0x2bcc3d68205089e 0x2d4c4d6875701e2 0x2504226844f0f9e 0x2d120a3c939044e))) (q (q (w 0xc345a043d98772 0xf6605e83d88d63 0x276c44384ef0685 0x3cc4d18af301e6) (w 0x11dc5ad44ef876e 0x1ac41fa47558012 0x1d544b880bd07f2 0xedc12287d513b6)) (q (w 0x2504113814709de 0x51e226844f0f9e 0x250407880ed12e1 0x1ac64ed8b4089df) (w 0x1f3c3ea83d9023d 0x51c4a0844d089e 0x25321ecc22709de 0x265c21c8755881e))))) (q (q (q (q (w 0x183c2c88955127a 0x814496824f0abe 0x1f6c49c846902da 0x2d6c4c98b2f02ba) (w 0x272423b851f0a2a 0x2412289410b52 0x1f3c38a87ad0df6 0x1cc08a80ad089a)) (q (w 0x13bc0a3813d07b2 0x2bcc28d844f044e 0x51e11384ef07b2 0x98412f823d16bd) (w 0x45407984ef02a2 0x250423b8b53135a 0x1f3c0a3893b018a 0x97a0a3c44d089e))) (q (q (w 0x14840a3422782a6 0xf662ae87fa828f 0x1f4e2348949049d 0x1fda494c37707f1) (w 0xf3c1fb49498a32 0x26ca4aac2ef135e 0x20dc12749b38b52 0x2cbe2d48145128a)) (q (w 0x2d0638b80bd0e19 0x18d25a9c2e905a5 0x11a44b24b59828a 0x51428c8671030e) (w 0x1afc1ce854a92cb 0x250c16a861f07f2 0x18d40c3846912ca 0x81428c851d0ce2)))) (q (q (q (w 0x2d6c31c88d10e9a 0x2984092875111a2 0x36c07980f101da 0x2d86112825c92cb) (w 0x2b4c47c813102da 0xb545a383f896c7 0x26345b1879b12ce 0x14fc28c851d0fee)) (q (w 0x112c3d8878301b6 0x4344b288cb01de 0x2cfc1694b65828e 0xecc419888b16cf) (w 0x4341fc83f706f2 0x7942e24b699152 0x1ff437f84ab071e 0xa6c0fd85550ad6))) (q (q (w 0x112c3c181870b52 0x79437f4b6b828e 0x188445181c316db 0x5145b482d516d6) (w 0x11cc3fc898d030e 0x1464289851d0fee 0x112c3c180db0b52 0x112c3d88057028e)) (q (w 0x3bc0a3810d12ca 0x1acc4a886fe96df 0x7ec14d862116e3 0x43406d85a904c2) (w 0x1a2424a4b738896 0x36c5b9813d16d6 0x51c2258783030e 0x2dae1f485c28d13)))))) (q (q (q (q (q (w 0x12ac3fe856b0aa6 0x22a416a82e70d12 0x2da4225898d0ff2 0x144c28e87f708e6) (w 0x1fec5b7879b0a32 0x15c22587b116ca 0x4344b288cb01de 0x112c4a44689828e)) (q (w 0x259c23983d89293 0x1e0c3cd894909a2 0x18441fc82d50896 0x262c04f80a1131a) (w 0x51c4b286891626 0x11221ecc10d01b6 0x1a262d0859f06ba 0x12ac4278b710da9))) (q (q (w 0x1a242af856b0ffa 0x144c28e87f9131a 0x140a383c30f06 0xfdc1fd89af12aa) (w 0x112c08683d905de 0x25964568b668dab 0x25924c5c1e50ded 0xde4445842b12aa)) (q (w 0xbbc4d786d5085e 0x15221ecc10d07b2 0x5fc4db46d5840a 0x60a4b2c1c3049e) (w 0x16a40e181c900d6 0x26de47f88108307 0xb8a589c26d0ea9 0x138257fc2b915fe)))) (q (q (q (w 0x61c27a8409065e 0x22643c9852d08ca 0x1b0c15086b30d3e 0x15d42a282230d82) (w 0x1e743ca858f0abe 0x22e417e84390f4e 0x1192197c79b0f3e 0x1ea458b84ab034e)) (q (w 0xc5437a81e5065e 0xfbc234837906f6 0x10e445c839d07d6 0x268c21a84370f4e) (w 0x146401e833d0f46 0x2f4061874d0e22 0x1de4225879b022a 0xd8c0a385a50f3e))) (q (q (w 0x24da197c3d91112 0x1efa5b2c17f0546 0x271c0fd82050542 0x2d9626a882516ca) (w 0x9b4207846910b9 0x79438487070956 0x244a42ec14516ca 0x7944d94b6588d2)) (q (w 0x2d943de8707030e 0x15d413182230542 0x16a442e858f0b2e 0x24942a4485d828a) (w 0x2da6307820516cf 0x88c150824d0f72 0x165c2af857504c6 0x2074589881f0b1e))))) (q (q (q (q (w 0xe6c18a885d0e06 0x10e429281470b52 0x794479485d828a 0xc5448986ed0e4a) (w 0x1c7c39188b908d2 0x16a40a2885d0e36 0x1d8238dc37b0666 0x165c2af857504c6)) (q (w 0x1bcc58987910b1e 0x1e2c45c8469062a 0x1c6c3c3870f0f1e 0x2f405681470b52) (w 0xfbc1bc85190872 0x10d421b839d07d6 0xf64444833d1346 0x2db44e1471b865e))) (q (q (w 0x122429281470896 0x26841e1476189a2 0x22dc0c1485d87d6 0x12bc34881ff040e) (w 0x157c2e28497125a 0x2bf41f885c305aa 0x11a40a284890a4a 0xde44198b3e8307)) (q (w 0x7fe1f68a41066a 0x14943fd885d0305 0x1f143f880ad0912 0xb2422485a08307) (w 0x22a44d0856b0b86 0x2f42258182840f 0x22dc0e141839152 0xcbc1c781828b8b)))) (q (q (q (w 0x1a4622586fe8307 0x1d840ff82070305 0x79445484890a4a 0x1c6c19780ad0d22) (w 0x1c6c343871b1292 0x61c4e34183828e 0x7943388639040a 0x3c28c8b5b0ea2)) (q (w 0x232c0908b49054a 0x30c0c18749024a 0x22240a380ad017a 0x9220c1c32f07b2) (w 0x60c08a41ff840a 0x1474400418387b2 0x119420784ba840f 0x1acc44c869312a2))) (q (q (w 0x184c30a80dd0b6e 0x92c4378143027e 0x7942d485a51366 0x165c40c432f840a) (w 0x1cf238dc26304da 0x1d943e38187065e 0x167a197c789102e 0x14341118761847e)) (q (w 0x1edc15181910542 0xc54380871b065e 0xdec1ac8b4b05fa 0x204c1f583ef06f2) (w 0x10d421c8519086e 0x1c7401e833d1346 0x30c28e86350f42 0x51c08a89ad015a))))))) (q (q (q (q (q (q (w 0x81c29283d91112 0x14744c642078306 0x1e6a0c1c183040e 0x51c34342078896) (w 0x1a1e22587f8865f 0x248238dc44b0ff5 0xada23cc2bf08f2 0x144c34347c583ea)) (q (w 0x183412647f18306 0x208c41e826d08ca 0xdec5a5831516ca 0xe741f583ef06f2) (w 0x10d421b88210872 0x206c0a2833d1346 0x20543c6863f0e42 0x169428987a51012))) (q (q (w 0x30c28e80ad0b52 0x60c28c8889017a 0x4543f8814707b2 0x113c3ea418387b2) (w 0xc5c18783f687b3 0x5ee0bd803a8c1b 0x51401682f11325 0x51c0c189cb027a)) (q (w 0x20ce5ad89388fe3 0x19f242ec50f1391 0x9f420d84eb89d6 0x29345af82eb08e6) (w 0xedc10883f907ea 0x21be569826104be 0x168a454c1470a45 0x1a042d048cb89ca)))) (q (q (q (w 0x290413b825d125b 0x13c42818501000e 0x2bbc0a683d91196 0xedc23a88a90056) (w 0x25044378155134a 0x11a44be8b369197 0x232c28789c9030e 0x10bc21583b71272)) (q (w 0x5544d28993073a 0x13bc0a389cb10de 0x113c07987ad01e2 0x21be0c18941022a) (w 0x11a4465c5111325 0x250c30f86bf0a96 0x8140a389cb030e 0xe741db893910ba))) (q (q (w 0x259c419485d9282 0x264c28789c908e6 0x21741fc82d505e2 0x1eb40a389cb1282) (w 0x267a419c93b089e 0x16a449e899710a6 0x18840f2893090a7 0x13c40bf89430df6)) (q (w 0x214c5208aed066e 0x16a449c8475040a 0xf640a389cb1282 0x60c4c983fb0f5a) (w 0x10e4513893c866f 0x14b423288f309e6 0x1abc37d81e5071e 0x125c34788351132))))) (q (q (q (q (w 0x1fc419b8b5b08ce 0x7c1fd89931152 0xfe41fa82d505e2 0x1f6c0a389cb0b4a) (w 0x3cc437893b1066 0x45406d84ef1282 0x13c200fc183089e 0x564097819b0a02)) (q (w 0x4bc01d415988ea 0xb428084f10336 0xfa4520841302b2 0x10bc07883d9028e) (w 0x13bc43788331152 0x11d408a80db01e6 0x60c4a0801f076e 0xbac56f82d282b3))) (q (q (w 0x10ac1ec815907ee 0x13bc41988a90762 0x3cc437801f01b6 0x5660c18941022a) (w 0x24f4429840f0e29 0x272c244814502b2 0x13bc41987db028e 0xedc49c820501b6)) (q (w 0x3cc22787ad003e 0x21bc49d8941022a 0x145c4e441598306 0x184c45181c3030e) (w 0xc640f287f10492 0x16a44cb841b0df6 0x20cc3ed81471396 0x24e410283b101b6)))) (q (q (q (w 0x113c3d6801f076e 0x21bc49d894101e6 0x13bc0ac89931562 0x250a0cdc183022a) (w 0x7944e481871266 0x272c2d486fb0a2e 0x5ec2534337828e 0x145c09e87f108de)) (q (w 0x2ac40cd8413066e 0x24e40ac899305e2 0x20cc3ed801f076e 0x113c3d6886f1276) (w 0x45406d84ef01e6 0x25044d681831282 0xba4413401f8306 0xf6c2c182d307f6))) (q (q (w 0x92c0fd85570abe 0x16a42d2893d132e 0x31449d80ad07b2 0x60c4a089db0866) (w 0x16520acc01f021a 0xb4c1ed85571122 0x2904413849b05d2 0x1a7430b884102b2)) (q (w 0x119c23984e10d46 0x10cc06283d916b6 0x61c143831d13b6 0xcfc4e481471396) (w 0x30c4b8810d086e 0x60c4a0801f017a 0x25041748b3882b3 0x29041f8801f021a)))))) (q (q (q (q (q (w 0x1f4a0bdc18307b2 0xb540bd8993028a 0x272c2d48a4107e2 0x81405683d9028e) (w 0x7c062893b1272 0x2ce44a0417b8306 0x25cc2c1419b87b2 0xba41f883fb066f)) (q (w 0x13cc23489930336 0x1a7c36784df09c2 0x265c12586131156 0x24e4102817b127a) (w 0x16a42d2818702b2 0x24ec05681471396 0x272418e89db018a 0x25c40868437067e))) (q (q (w 0x250400f80bd0186 0xa8c4c141598306 0x250421b805902b2 0x2f40618971021a) (w 0x167a0acc183003e 0x24320bdc5110a1a 0x133a0cdc5a9028a 0x5ec28882c90b26)) (q (w 0x11bc0cd8993094e 0x55c15181991392 0x4c409a823d047e 0x51c4e581fb0446) (w 0x31449d810d015a 0xe7405e80c312e2 0x24e400f83ef07d6 0x60c4a08159076e)))) (q (q (q (w 0x55e00f810d0542 0x137a0bdc4c104a9 0x92c309869f12fa 0x66c4c9817b132e) (w 0xb4c4e4846f030e 0x10d418e8339067e 0xf640a389cb0b52 0x30c4b8810d015a)) (q (w 0xfbc1f5839d017a 0x55c4c182050762 0x25040ac83b71272 0x60c00f80c51276) (w 0x6dc0de805a82f7 0x14340cd88ca837b 0x111c0a389cb1392 0x260c102839d015a))) (q (q (w 0x24e4062893b02ae 0x5ec21481bd076e 0x30c4b8894102b2 0x7c08680bd0306) (w 0x1394031805a8337 0x25c42cf81bd0336 0x10a408680bd0186 0x24942a484470abe)) (q (w 0x2b44cb824b0c1e 0x260c102839d0b52 0x7c062893b02ae 0x25040ac83b71272) (w 0x264a0cdc17b0306 0x98c0a285970982 0x272c2d4824b049e 0xa040054255828e))))) (q (q (q (q (w 0x164c4eb859f037a 0x183c49285490abe 0x10a40cd88b904aa 0x55c4c1820502f6) (w 0xe741f583b71272 0x2b41ec894102b2 0x25c4062893b021a 0x60c00f80bd0186)) (q (w 0x55e22787da803f 0x249427089070a95 0x11a44a285f712da 0xfd40128b4e82b3) (w 0x8c569417b87f2 0xfec552418396c6 0x55c2558853092a 0x272430988650a1e))) (q (q (w 0x24f44cb891b0492 0x264c0a280650b52 0x60c49d82051396 0xedc49c81470772) (w 0x250400f811102f6 0x18344dc419b9306 0x24941698a410a92 0x9244e4860f13a2)) (q (w 0x43c03285a91236 0x5141d8839d07b2 0x24ec10289cb1326 0x24e40a383b90306) (w 0x7c088817b076e 0x9560cd89831282 0xb4c520860d0b2d 0x5660c3815889df)))) (q (q (q (w 0x98c27789d11392 0x24ec102819b04aa 0x43c03289830306 0x264c1ec81471396) (w 0xedc49c83b90762 0x250400f811102f6 0x25042238a728337 0x25c402882a284ab)) (q (w 0x43c52083f7004a 0x4440bd83b907b2 0x13be0cd8941003e 0x13bc4e882550a45) (w 0x250400f810f028e 0x1394340859e84ab 0x218a277c2a30542 0x1a762b0868f8ac6))) (q (q (w 0x66c08784ef1151 0x7c088817b04aa 0x67c34088928fa7 0x143c15182a100a2) (w 0x5ec0cd82550fa6 0x7c088810f028e 0x95602881a28337 0x1ac23e9c44f0df5)) (q (w 0x1ac61fc83f505d2 0x24ba3f8c5110335 0x24f40e485fd1132 0x129c209813d132a) (w 0x22e430682e907ee 0xf6403285a90b4a 0xe3c0a389cb03ca 0x10e43f881570fa6)))))))) (q (q (q (q (q (q (q (w 0x66c28b846f086a 0x250408780531346 0x168a029c01f0222 0x22e421a815786ae) (w 0x11bc253860d05a6 0x25c428b80250046 0x1ac41db83b10772 0x25041ec819b00a6)) (q (w 0x14e00f8111021e 0x26ac0e4419b8a32 0x81c4c48145040a 0x1c6c308872908d2) (w 0x26341dd80a303ca 0x1a1c4508691131e 0x1940a385a9065e 0xe7428e851300f2))) (q (q (w 0x444029837707f2 0xccc3b14207803e 0xfdc1e78207162a 0x444087837707f2) (w 0x7c029807900ea 0x10e458942e98336 0x1d3431a870d0cb6 0x10d4468800f0c7e)) (q (w 0x14741ba8207162a 0x1d4088810f0a26 0x104c00f805300f2 0x66c17482e707ee) (w 0x7e029801f0222 0x229a029c20502b1 0x10da0acc01f028e 0x168c1ed856b0782)))) (q (q (q (w 0x224c00480f1067a 0x218a0cdc19d0346 0xa6c14b8409045a 0x10dc21c80db08ca) (w 0x1b6c08a42078862 0x15ac21585550b22 0x452116c3c1144e 0x2682174c0ed013a)) (q (w 0x8b6174822d079e 0x24d42348a210fd9 0x1fbc1168207063a 0xd425484ab09e6) (w 0x14b41a8805f0066 0x1abc043808912a2 0x17d430e85d31132 0x61c0e385f70bfa))) (q (q (w 0x147423987e90fce 0x169439a87170a32 0x1d643f285250b52 0x79422687e30f86) (w 0x220c4a588cd071e 0x1e62103c159003e 0x5fc0fd8219165e 0x14743f382a30542)) (q (w 0x10d417484450782 0x2b40ac894b086e 0x7c44180f3022a 0x2cbc0608798845b) (w 0x5fc0fd8b490fce 0x2b415182a10a3a 0x30405d8896865f 0x1a1e28e87e687b3))))) (q (q (q (q (w 0x252c116833d065d 0x220c079811502b2 0x81e2268207003e 0x10dc051851d0de1) (w 0x1192116c10f06ea 0x10cc1b7843907f6 0xbc25482a10146 0x2264357808912a2)) (q (w 0x16942fe85f50ba6 0x11341c781e50fca 0x7240a28686865f 0x79422685a9065e) (w 0x1e6403a810f0a32 0x81c03c88a5045a 0x51c4a5888302b2 0x252a197c01f089a))) (q (q (w 0x1a1a348c01f0a32 0x1e641de87ed00a6 0xdd421b40538fd2 0x233434880530de3) (w 0x1e4452822d065e 0x252c0a38207021e 0x11340ac801f1106 0x14e226801f0dfa)) (q (w 0x28c41e083d10869 0xf4457d83c0840f 0xf6419e8a31086a 0x322116c0f30176) (w 0x67a197c0030012 0x7ec13182a51192 0x1a1c0a289c71366 0x51c1168799065e)))) (q (q (q (w 0x113434881591296 0x14c0328115015a 0x8b600f888301e6 0x8b4343c17f0545) (w 0x8b600f888301e6 0x1fba348c1e50df9 0x1f9c131827d0eaa 0x18c0dc851d056e)) (q (w 0x1bf438b894b06be 0x18e21c801f089a 0x98c3f787550fcd 0x6d415b819b0a3a) (w 0x16c0ce81bd033a 0xcf421a843900c6 0x220c4a5814707b2 0x1c5c0ac8691045a))) (q (q (w 0x45400f844d0dfa 0x18e268805300ca 0x26cc3f78263118d 0xc4c3f3814509aa) (w 0xde428e83590736 0xf4406483c10052 0x252c21b843505d2 0x2b438b85251106)) (q (w 0x61c0298065022a 0x564348822d119a 0x7c22680630f32 0x7c28e894a828f) (w 0x49c27b84de8337 0x17dc13485bd12da 0x70c4d9820303fa 0x66c3f38145138e)))))) (q (q (q (q (q (w 0x18c3cc8147063a 0x1f0c3ac85a9030e 0x1a4411688cd0fc6 0x1bf4033806b0e2e) (w 0x2b40ac801f089a 0x14e0298065022a 0x14c031c5190fd1 0x14e00f844d1296)) (q (w 0x51e09e81451381 0x18dc220840908c9 0x12bc25684f50b82 0x226435789510a5a) (w 0x51c0e185fd0bea 0xa5c0fd82a70552 0x1d642d485a50536 0xe3c22687e30f86))) (q (q (w 0x287c3cc4147830e 0x12ac09e81450fde 0x1acc45189510386 0x14743f381470c42) (w 0x18c22685a9030e 0x1bf402980db021a 0x23344a587350e2e 0x5642268691045a)) (q (w 0x15ac1124053803e 0x167c0dd850c80c7 0x3045a44147856e 0x1faa0acc25f04b6) (w 0x144c029801f089a 0x2ce200fc01f1296 0x2ce2029c2d3076a 0x66e165844514a6)))) (q (q (q (w 0x2a0dcc30f05f1 0x17c49041bd837e 0x11a42a3422d80ba 0xe6e2b589cc86bf) (w 0x16821dac5010b3d 0x22442cf84e512c2 0x290418b82090b22 0x154c05183b505a6)) (q (w 0xed6591856b0aaa 0xed61da84851445 0x8f42418a830db9 0xed42c989d70b1e) (w 0x15ac2aa85530146 0x111616d836a876b 0xb2232c3810df5 0xe1429744d585e6))) (q (q (w 0x16c41c08b0e8b4b 0xe0459584628e37 0x261c26247298b62 0x1d562d88a00898b) (w 0x10923b1c97f0c11 0x16a42d3843f142e 0x2c00386388fa7 0x2a0421247f1901a)) (q (w 0xa840bf80db09be 0x1a419c5a9053e 0x1b72429c1f103de 0x1d4242ec1f103de) (w 0x21be3da800b000e 0x220e3a682ad0ea1 0x22863d882ad0f35 0x572452c2b11471))))) (q (q (q (q (w 0x229e0ed815d8a3e 0x27e2454c40113f1 0x3443748cb874a 0x23ce07782a2919b) (w 0xf441e1490d8322 0xf6c2bc491b8856 0x24c62d1892f8b3e 0x1f4a493c9270b01)) (q (w 0x394499c3270706 0x21264248582926b 0x169c1c183271459 0x2842ab49398b52) (w 0x140c4978ada9277 0x18bc0f48126925f 0x169c1d288a8927b 0x25061e883be9153))) (q (q (w 0x14324a1c9910af1 0x167c0cf835d0a2a 0x67a4a2c8930b42 0x168c0db850d0a2a) (w 0x25264a282cf07b6 0x11ba4a5c43f1271 0x1e0a4a8c4a70a2e 0x258621c843f086a)) (q (w 0xa7a4b3c51b0f45 0x5b40ed4971847a 0xe3c3ed497382e2 0x24cc3d8497f8706) (w 0x1ee43d686f70e5e 0x36c07780f11307 0x3ac0768982930f 0x24cc469498381b6)))) (q (q (q (w 0x19c43ab86570ea2 0x36c4c38983001e 0x261e526817a9307 0x54c4c4c52105ed) (w 0xfd4186809f04c2 0x31446880a107f2 0x188c2328462931b 0x29ba232c5a90b4e)) (q (w 0x263e2d485a703ca 0x2634252c4a50c21 0x2841fc809f04c2 0x15524c6c0c511a2) (w 0x169c590499188ee 0x223c4c488f89327 0x106a4c4c88b07ee 0x26264458989079e))) (q (q (w 0x1ccc4cac4ab0e35 0x265e3a2873d0e82 0x1f443fc89950fe9 0x16a44cb89930ffa) (w 0x265606d81530a2a 0xabc3c189930e55 0x265430885171306 0xb3400581bf09e6)) (q (w 0xfa41e783790836 0x3c402580db07f6 0x5b44c4839d04a2 0x314027805500ae) (w 0x265e20789929313 0x1c4c39787b10f7e 0x223c308499f855e 0xe043ef49ab818a))))))) (q (q (q (q (q (w 0x19cc24a84610956 0x108c336866910ca 0x1c2a336c5a90b4e 0x19b24d9c745081e) (w 0x103c38c466d887e 0x26cc33689b98ffa 0x265441d883d0cdb 0xb3400581bf09e6)) (q (w 0x54c290851505ee 0x26241fb82d51356 0x12c02a80db073a 0x9440b6813d01e2) (w 0x263415a827704fa 0x14845a84989818a 0x26ae0628153132b 0x9444c483f9094a))) (q (q (w 0x24cc3c544a5818a 0x1e0c395877f0de6 0x145c4c182af1313 0x265c387498381b6) (w 0x265e3c887830e56 0x260c5a8839d133e 0x263413e80f101b6 0x14243dd4983818a)) (q (w 0x103c21f81bf129a 0x1edc37b87bf10de 0x98c389872f0f62 0x2534284878c933f) (w 0x1e240df843f081e 0x1e0c395870f0de6 0x267c15789ed0f22 0x9ec15a89830a3a)))) (q (q (q (w 0x12c02a826304fa 0x8f44c6800901e2 0x12e06284a504c2 0x12c4a6c2b503b5) (w 0x26340278055094a 0x13e1c2884a8097 0x5ec05181d904c1 0x260e30684cc894b)) (q (w 0x16a42d38383145d 0x267e0728992931b 0x1ec062851f0949 0x222403988d11112) (w 0x267a252c0c50096 0x1e0c395870f081e 0x26324cfc2af0f22 0x1bdc3df89c1881e))) (q (q (w 0x267c4e1c7130f5a 0x89409183b700ea 0x271e1ce80650146 0x1c3c37989c1119d) (w 0x1f44e182af0f22 0xb544e3861105da 0x19406283f507ee 0xee41ce899e919f)) (q (w 0x2706157899b13ee 0x2a2c19081890d1d 0xedc3c6878b0f1e 0x267c28485030602) (w 0xe741b485850b06 0x19dc1fc86471082 0x6fc23182d50ce6 0x1240288383131a))))) (q (q (q (w 0x16a42d3807d0efe 0x1df43c2806504c6 0x1bcc38787910e8e 0x212a0c4c1a5055e) (w 0x28c494468f871e 0x6244cd89c10c22 0x9f406282af13da 0x1ec20c4c27b04ee)) (q (w 0x13fc1db87b91296 0x1440058183037e 0x1eb40bd80090092 0x1a3c3dd851300fa) (w 0x19406285a90f6e 0x13fe3df86f70f6a 0x19dc2798841066d 0x1eec311898f066f))) (q (w 0x1cbc3df84ff0a22 0x624389877b0dee 0x9ec15a88cf07f6 0x2224252827d04ee) (w 0x98c2d485a70096 0x97 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948624),(12,95663820357678),(15,95),(37,7932937722942905696319),(39,299615645461918800783381569553),(41,8966144560948097646746),(49,9187582032882724921490),(74,916177787583101432530488442964),(139,7261830577983853547571568783458310),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(157,194621209362531),(160,13208413748962376736809),(163,1099010266178879672),(164,1639371844329504812),(171,14765629643),(172,101167352037514),(173,8486326532155951661190),(174,819751350724518022),(189,8486470663288824971407),(193,599232499111764944048062873743),(197,2028384577127457100133599765872650),(205,125359024152730),(206,1053944579064430763),(207,1053937981860438154),(208,1053944578930204810),(209,1053944579064422538),(211,13023977838920633810992),(212,16616688737389691836617105506075492358),(217,18112759891526742782501742838389424141),(220,1049465171377447046),(222,584376613956038117154964471947),(255,93695994050526330485137446),(259,599229175598864247485581377675),(260,9003105606939157643476),(261,11289668611578937106450),(263,828762948898046099),(271,837769598330101906),(272,1089973376620331187),(273,1089971177462849682),(274,1089973376486105234),(275,1040432681274695830),(278,16616688715103144019930474951534026758),(285,129359342613637189834522644),(298,1053944579064422543),(328,9187573053174482428104),(345,1751934893556154414),(355,14794739153262386675778),(367,100949106390483070995275783),(369,12027664488512367419398),(370,12027736550504451858438),(372,120410684416142),(378,977398780709625990),(386,827009236169686802115452338255),(388,127243279833567804797796360),(407,117659959222411),(408,6775141880085588885621298107613254),(409,120410416455834),(411,13023977843319015931960),(425,114912791191752),(431,13651113095330943262770),(438,511805949951477851509452113648690531991618),(439,38884624960303691042671299013081383048),(440,972895731106570443),(441,13423288457),(456,16376012973),(461,1121529913046163639),(469,12470404365078758055954),(470,2312442308819152052944432278290450),(471,12470512453668838203410),(474,1121529913650462902),(486,126034796753829742013726740),(492,963870935705796694),(523,16644776150),(524,4605259070036403376382635194481843891018940450),(527,1080994218402029740),(546,100949106390486919353589774),(562,1585380326116098111),(565,194620672491619),(566,194621209395299),(567,16242262243),(569,15705358563),(570,16242229475),(571,1859759),(572,245127845437653925773738852358),(605,13282196222757367775272),(606,13282196226605859799080),(607,2332724719933924086383570313297926),(610,6288084295701141292350960977764402),(612,1117024664621465768),(613,1080992019110232232),(614,1117020816129196200),(615,1117024664621220008),(618,4665484109443757495728421985124487),(629,8670992152169989972178),(631,1117021914365649050),(636,8670753388812709716014),(637,1693419988129865753),(646,1080994218401956012),(664,16712081641),(669,15839207605),(691,1675403390463148084),(692,1675405039931916340),(700,1117027414004367540),(722,111225898279992691517685777),(725,233105055793214),(729,14351864145614343323654),(730,12349448363),(731,14499438098204019736582),(732,14647012050793696149510),(733,14315123789751604543522),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(737,75264635363109006095352008),(738,15975159617400802197542),(739,2810167),(740,3547451),(741,1058466323049431179),(742,3350793),(743,3350799),(744,3481873),(745,3514641),(746,3547409),(748,3318039),(749,3449113),(750,3547417),(752,3416349),(753,3547421),(754,14499591230488700059682),(755,14647165183078376472610),(756,14794739135668052885538),(757,126034796609696959604080660),(758,127243722429311588778786836),(759,990912328437547147),(761,38689906390261073732845630),(762,3383599),(765,166584602312766),(767,2596428235151315378489095767769102),(770,11326598117525976858630),(771,14499591248083033849922),(772,237503102304318),(773,3187043),(774,128107534688406),(776,8486326530506415587462),(779,3547447),(782,3416379),(785,1585329197550338065),(787,3187015),(788,80273610948675),(789,3318099),(790,2028448957264014187361744988487686),(791,14942313105852063088706),(792,269902968788159846498022473772),(793,80273610948709),(794,1035908187906162790),(795,15052993570294320398402),(796,1089951383434608754),(799,1080944184179867760),(800,3724368744495445259213762556098501381221564482),(801,2434149150677748508063339809095720),(803,3383631),(806,3481935),(807,3514703),(809,3187027),(811,80273610948636),(812,31243321877580584061201579937868077580969868541986),(813,1116972981198831736),(814,3383639),(816,1544805047241244760),(818,3514711),(820,3383643),(821,3416411),(822,337596333626912278647450587445445800542234),(823,3514715),(824,1053922586415644778),(829,38689795660254836148273169),(830,986407629701660874),(832,136355885244595),(835,12550619179),(836,16376348884),(837,3449191),(838,103367400751576146292432918),(839,36574175471425633317494801),(840,963832448436019247),(842,13318999627365622546498),(844,3383659),(845,2973999),(846,20106946762926914808466907235166257186),(847,3481963),(848,2974031),(851,91277699689437103546294314),(852,13466573579955298959426),(854,986388385898160175),(856,69823878784448976383066262),(857,3481969),(858,2596405949208588921591292731006993),(861,3383667),(862,3039535),(863,3449203),(870,2842959),(872,14698373290),(873,9187316319954550644782),(874,13651113095329265180727),(876,7932937716893443678254),(877,837771247530205330),(878,8412526043962317013138),(879,38689795615217740363194430),(880,38689094494810157191938074),(881,228707009282110),(882,230906032537662),(883,136904768422069),(884,1080992019110232241),(885,1053937981860438171),(888,986403781007851663),(902,80273610948632),(909,4169450606599028277327),(916,4169387547407145320462),(932,783706608773414958),(934,819735405792378934),(936,837749804301860922),(937,990912328303329419),(938,1657386792527921231),(939,927821796849270862),(941,963869287847886934),(943,981864992377716826),(944,15839174835),(945,38689094494810157191938090),(947,133605831188693),(949,133605831123122),(951,190773858123838),(953,981904030141407383),(955,38690090862208708990664784),(994,16174743725),(1001,3357667750071486357530),(1016,8929034874177625145458),(1043,1094495120471548102),(1044,1639370194860736556),(1045,1504246261309063238),(1046,1504264403250921542),(1047,196819561537603),(1048,196819561537571),(1049,896373167425895967581601873983),(1050,3383655),(1051,2548015),(1052,2941231),(1053,136354877718617),(1054,136355548889177),(1055,102816283811987),(1056,3449209),(1057,106394475200115224747901008),(1058,136354006204625),(1059,38689094629935190389637146),(1060,38690090862203211298308152),(1061,36574175471425634928361497),(1062,38690090862203211029807160),(1063,13872496542763753201752),(1064,227057741840446),(1065,1026919682966675591),(1066,576512435524599870),(1067,38690090862203211029659704),(1068,38689094629935189986885658),(1069,576512435256164414),(1070,8412526043962652614802),(1071,15637807273),(1072,131956831207505),(1073,2028448957264014187371642338213922),(1074,3481959),(1075,1914086473058533414),(1076,38690090808160015501213752),(1077,316949224343254281396377288766),(1078,1094495670428688586),(1079,6862999537922155364410),(1080,202868486029374),(1081,1855553421529776208),(1082,3023151),(1083,133603213631658),(1084,131956025983069),(1085,235304079048766),(1086,38689094494807957900247062),(1087,16308986003),(1088,1117010361103884343),(1089,6863008530825745580095),(1090,91277847263391892245962766),(1091,1094477525801844870),(1092,118209782169742),(1093,118211527385238),(1094,316949224232551299505336025136),(1095,1040450275608158358),(1096,837771247731761298),(1097,16375980203),(1098,136905506832562),(1099,963850593868234838),(1100,3514721),(1101,2744623),(1102,3449143),(1103,2892123),(1104,981886985562701887),(1105,3481903),(1106,102266258841655),(1107,55012618834602977764950150),(1108,36574249208860685067870234),(1109,3383607),(1110,1876188),(1111,3449175),(1112,74961887286771397437276360),(1113,38689094494809606832078874),(1114,38689094494803559316766734),(1115,3547439),(1116,125359158419656),(1117,1116992769119412278),(1118,2892119),(1119,13761568335255637671942),(1120,14315123807345938333762),(1121,1933541),(1122,229),(1123,136905506881720),(1124,102816686686381),(1125,38689869393186286190911514),(1126,8412553066109837049914),(1128,824241204979908742),(1129,102814740168794),(1130,96217603424395),(1131,102816082477195),(1132,113811198787734),(1133,3122240455364105195389349438561857214248787978),(1134,136905506963634),(1135,9150283194377475915866),(1136,2892111),(1137,13023824698389683552270),(1138,2842967),(1139,284754622187009192525403045914),(1140,136905507012824),(1141,136351656714294),(1142,990912328639307915),(1143,8929260079443331440723),(1144,13208413754460270542886),(1145,12550750347),(1146,136354877939814),(1147,16309330130),(1148,1035923583082487942),(1149,16644964481),(1150,102816619602090),(1151,16711983288),(1152,1117010367009726510),(1153,316949224232533276310196650032),(1154,136351858475181),(1155,120406858686539),(1156,8634062630277010899082),(1157,70730241067212230855090314),(1158,12550774923),(1159,1035929631336022183),(1160,8486484158686758821927),(1161,41376927422658410936198717563786805270),(1162,4464634533977390506009),(1163,12655042961844489355320),(1164,102816753819802),(1165,1089992620019769490),(1166,11474154062865580212238),(1167,133602608963667),(1168,2028404384168011861222355525255174),(1169,10335928343),(1170,3416435),(1171,316949224343263289145656016946),(1172,968389382498336911),(1173,91277847263391892178780174),(1174,136354207522995),(1175,1117025764266901677),(1176,136355684122804),(1177,32342123337931752686698513),(1178,32342123337931754699989009),(1179,9150422825756194070571),(1180,32342160285471894008897550),(1181,1099011911687823507),(1182,153824246902122092289668271055942927532049),(1183,120960977617083),(1184,995415378779332754),(1185,1117027414004564148),(1186,134156123463818),(1187,13208332681418425950255),(1188,128657156038794),(1190,833262149740839054),(1191,13577380161131920089105),(1192,1089998668676251814),(1193,113643749955255696299327544),(1194,968391031765778567),(1195,1802357),(1196,13208765036330985783399),(1197,269902968788159846498022473777),(1198,1117027414004408500),(1199,14765433011),(1200,7453268316782458159133),(1201,958557),(1202,51513710587401913503921931202173648918),(1203,100067303047222),(1204,94904919870141509616984090),(1205,13355929156954310008879),(1206,3416427),(1207,2974007),(1208,102816753819818),(1209,833262149740863630),(1210,958573),(1211,963836846482595895),(1212,1103514963975757970),(1213,12282364073),(1214,1802349),(1215,131955220422673),(1216,1026941125121343642),(1217,9150634525731381903510),(1218,120409074057386),(1219,64987511364639414771900551),(1220,70730204155709129062989850),(1221,837731656990597167),(1222,3246982779830578323470),(1223,4169450597800854544401),(1224,134156727500975),(1225,3357703783266551832602),(1226,8486470663286744596614),(1227,74961444380194565563727898),(1228,3813582614325309221811945441273082303073534018),(1229,113809252540462),(1230,13577871088677286715472),(1231,9150566940941719429179),(1232,9187559539077065408725),(1233,1094495120404332698),(1234,118211594215559),(1235,1026942225639637192),(1236,936862535503896711),(1237,7933045808233914359942),(1238,120410952851598),(1239,968389382498336903),(1240,153521189446297461233054695446),(1241,16643727388),(1242,113643749955257344492765209),(1243,15369437304),(1244,136354072313945),(1245,16616688732438838669006218255830958086),(1246,1094477526070509718),(1247,1094477526070542490),(1250,981902372282785819),(1255,1094495120471548054),(1257,1040432681274491015),(1258,1094498968963555482),(1259,136905573990569),(1260,118211594494102),(1261,120410617782426),(1262,1094498968359362743),(1263,576512435524665406),(1264,282281160218219458583758716934),(1265,316944992291134308760995618878),(1266,2028466290842674116885172300431366),(1267,8634067138824709456076),(1268,1053937981860438159),(1269,14698373298),(1270,810743601982406702),(1271,4722762847470978908182),(1272,2028466291749516060052333485178886),(1273,134702725243050),(1274,16711606448),(1275,1040449725517127830),(1277,1507377),(1278,13577380161132188983369),(1279,4722762843622621134918),(1281,12987084340326780493897),(1282,12987084355170590228505),(1283,1035925232752582790),(1284,1998941),(1285,118761685926023),(1286,986383986308145207),(1287,16174743721),(1288,8486475169637500305608),(1289,8486331036855090659496),(1290,13208413754460270772294),(1291,1562819445750726736),(1292,38689094629933541055152150),(1293,112443752355270242096283730),(1294,100617260703910),(1295,136901479940246),(1296,136905506963666),(1297,16712098028),(1298,3039575),(1299,136905507045596),(1300,8855486620552901755047),(1301,38689020824942297481789462),(1304,986403780672577675),(1305,103367400751576146292432966),(1306,8966104026902922125513),(1307,1040450275608510671),(1309,106390195001528678133465167),(1310,981886983751155847),(1311,75263712778176549886615598),(1312,1121521666105204940),(1313,136905573990583),(1314,133603012305043),(1315,12618523288958145331287),(1316,828762948696940713),(1317,120960976576539),(1318,1040449725516931207),(1319,9187564043772781510702),(1320,1121498023719174190),(1321,14765695187),(1322,1441849),(1323,12617996332616565317657),(1324,1666466560019808338),(1325,120960977551547),(1326,136903694680245),(1327,1666430276203339874),(1328,986383986308726830),(1329,1121521666306441416),(1330,118761685434451),(1331,1035943925054292115),(1332,12549775387),(1333,4828247463051697865716831886419456869456289802),(1334,127005270818862),(1335,38689795678269234657755153),(1336,1933405),(1337,16175038669),(1338,104579868404601372392775759),(1339,16175153379),(1340,995365892702011454),(1341,6775131975356348764950071230414920),(1342,8929215044004330766538),(1343,8892114317697224335406),(1344,893021),(1345,16376488109),(1346,118761684885575),(1347,8377170021389043361204896317169738),(1348,8929206035155875692742),(1349,113643491664796120766554137),(1350,95665095581742),(1351,9187577556774378307793),(1352,133605831139541),(1353,16309256373),(1354,133605830860978),(1355,133605830877365),(1356,8892398117600668303566),(1357,67963555842068352477073370509482319890),(1358,6937420966373282454330931436748870),(1359,4722875441310490812478),(1360,13318999609771288756258),(1361,4103511361208363789542352484517682080536657986),(1363,1630361895557636173),(1364,16376537261),(1365,8523422704279586791623),(1366,1058466873409224843),(1367,1094495669891588250),(1368,1040450275608019079),(1369,133605830910133),(1370,12987084350772543717393),(1371,828762947153215635),(1372,930969599633468180381940777009),(1373,846785747288966696202599587919),(1374,104575551798932480008347677),(1375,14161502355),(1376,1089988771796639931),(1377,8633918497494803005611),(1378,129205167038618),(1379,16309387445),(1380,1666447868389384242),(1381,599233709292125307270466224332),(1382,1094477526137757862),(1383,127008090284167),(1384,118761685827719),(1385,8929061901822569136274),(1386,8929264565456209068167),(1387,1666452816124461106),(1388,136904768413877),(1389,15772385453),(1390,16711909557),(1392,1089973926376145066),(1393,8929291613992276902068),(1394,16242270435),(1395,842273746773524627),(1396,1121523315305275561),(1397,136904768684201),(1399,972895730300936330),(1400,819750795531894807),(1401,102816082509963),(1402,127005270868014),(1403,9187573048775831920855),(1404,1026942225304133832),(1405,133603213631642),(1406,8929206035155875651785),(1407,247614002861602096447494873094),(1408,121510666272969),(1409,1026942225639629000),(1410,1094493471136735379),(1411,1121529913046393045),(1412,1094493471136465043),(1413,819754099772031030),(1414,1661898637552844880),(1416,1089990971155439762),(1417,36574175471424533738758161),(1419,136351656386614),(1420,1058448728715903115),(1421,120410617757883),(1422,1080963971563511862),(1423,133603213394067),(1425,133605831155925),(1426,129204830994486),(1427,133603213615274),(1428,842273196279382070),(1429,13023824698389683585038),(1430,14765400237),(1432,614073270333130951594772709423),(1433,12550750355),(1434,6125881966531734112003490744246286),(1436,1026941125658214554),(1437,1103514961828012178),(1438,13577871061738244931632),(1440,680119419028553752),(1441,15975159617400802197518),(1442,8412701704141543784598),(1443,73148055835491134084399250),(1444,98416425255046),(1446,8966135548799832473746),(1448,8486470663288824971398),(1449,8523422700980582056135),(1450,1094498968963571890),(1451,1094498968963571893),(1452,69518621698681120282239015),(1453,73450582456316567458594962),(1454,9150562459890805694599),(1456,73146875104243433853862034),(1457,599232499111764944048062873734),(1459,1878064824006098994),(1460,11474397294631538090039),(1461,5050924178592472907227599921021127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545681,get4 s2545681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e43068511099d 0xbc41308551094e 0x31456a8155149a 0x142429e4189800a) (w 0x269457783cf108a 0x24e2252c0030056 0x1eb421f87b900de 0xedc28987b10a1e)) (q (w 0xb54037898c89ff 0x13fc4d783f90f5a 0x129456985150ef6 0x1bdc207868f0f76) (w 0x9dc15a872f10de 0x31413185a91306 0x1edc3df8713000a 0x2d720c4c04b0312))) (q (q (w 0x154c1fa83f907ae 0x45407c8477076e 0x1296002800300ee 0x13fe1ce83b7133d) (w 0x106c07c831d0cf9 0xbac08a838313fe 0xfe44c3877f05aa 0x103c27f83f5135e)) (q (w 0x12943c8870f0de6 0xc2d38189055e 0x14062827b15a6 0x1a3c3c644a58096) (w 0x1e4438786f30f12 0x183634787ba8aa3 0x13fc215895d0b41 0x4541ce8189133e)))) (q (q (q (w 0xac01189a515de 0x31413b84a502a2 0x12e025827b0006 0xfdc016841306e5) (w 0x12962a78b6a8313 0x452025c27d0095 0x13fe001807701f2 0x1cc08a80551299)) (q (w 0x13fe02584ff1106 0xedc1fa858b0aad 0x13fe025889109fe 0xc15a894503b5) (w 0x146c28f8b5102f6 0x1cc441467d8a42 0xfa433e48cf80ee 0x246c2d1467d8b16))) (q (q (w 0x6dc33e83f51297 0xad40ed851b0342 0x12c467811501e2 0x15409080f90312) (w 0x13fc08a82b503b6 0x2c2a0c4c04b119e 0x62227fc86f055a 0x76c0c788830186)) (q (w 0xa0c46784ff03de 0x26520c4c04b0502 0x1408a80a10a3e 0x24e437a467d817a) (w 0x1bda437c7a30f2e 0xab43d687b91272 0x10fc397488390de 0xab421f872c919f))))) (q (q (q (q (w 0x1ed2441c883119e 0x24e60068b0b055a 0x5ec1dc88831141 0x19403d851f0a36) (w 0x12c0c480bd0cfa 0x576002815c80f7 0xfdc215858b0b41 0xac001811501f2)) (q (w 0x5740ea88a7134a 0x12c15a807b0506 0xa0c0ea88a7004e 0x76402582b500f6) (w 0xabc3c9407b80f6 0x12c03d88a50da6 0x3e6535867e80f7 0x1e920aec64706d1))) (q (q (w 0x147c28a87a10d1e 0x1ea415787790dea 0x12c156871100f6 0x4ea0c4c5a904c6) (w 0x220e2e0867d8d0a 0xda24a6c32706cd 0x18343db4987864e 0x98c2d4851f0a2a)) (q (w 0x229403d87bf0e26 0x1ee02581890f26 0x1bda306c973114d 0x3a03dc18900f6) (w 0x229a0c4c07700e6 0x654453c973056a 0x1ec06180c5001e 0xac5a349958312)))) (q (q (q (w 0xe043e9499f934a 0x1bec28a83270e0a 0x1bbc28d87030a42 0x45407980db0dfe) (w 0x62603d8189132a 0x4544cac1d70545 0x1ec0c480eb017a 0x30c03b81148313)) (q (w 0xee448589ac9383 0x65407989c10242 0x75c08a490b832e 0x6544e08121017a) (w 0x1a3c40d49c380f6 0x271e409881f0e3e 0x1a4e4c0c511a1 0xdca4e5c2810506))) (q (q (w 0xdce1fb802d0632 0x1924335896d1065 0x20ce2d4832706ce 0x1fe44e5868f0ff9) (w 0x98c3f987190fea 0x20ce4bf8832939b 0x1f6c4e5868f0fbd 0x98c3ea87150fae)) (q (w 0x20144e589c693a3 0xb544e689d11066 0x145429081d506e6 0x63413185a90a3e) (w 0x24cc3cb4373832e 0x20ce396879b0f46 0x1ec48583730311 0x434075829d0242)))))) (q (q (q (q (q (w 0x1ec0ca89c3021e 0x1cc44488a68313 0x76a1b9c00301de 0x314468807702a2) (w 0xa142c58688914f 0xac5778971079e 0x25cc0ed80f3134a 0xad445380771382)) (q (w 0x242e0c4807b06e6 0x242c306810f0545 0x6241b982b5114e 0x624599437380f6) (w 0x29420c4c37300f6 0xa0413e8b0b0562 0xf3c34443738506 0x9408a460d8b16))) (q (q (w 0x48406183f7004b 0x229e1518191157e 0xa7423988dd1295 0x242e1b98193036e) (w 0x262415888330de9 0xa7c25282229067 0x2ac448588330a1e 0xfdc09582eb05de)) (q (w 0x36c08680ef01d6 0x9f403d860d114e 0x6241b981370502 0x183611182a0894b) (w 0x129407983b9076e 0x1296140827d00f6 0x16452083710685 0x10dc4ed86d1158a)))) (q (q (q (w 0x4521a1c13701e6 0xdc617783771692 0x229e5a4807d0229 0x229c012c0c30049) (w 0x4942a9437186e2 0x2f4061858b0446 0x6441b883f907e2 0x9f403d82a30542)) (q (w 0x12940c483730502 0x20cc282859e86e3 0x4ac2c58a41135e 0x43407780eb07ea) (w 0x12941a1837101b6 0xdcc09b827d00f6 0x243446843438312 0xd0c03d8905018a))) (q (q (w 0x129648c860c86e3 0xac43cd4505876e 0x164090460d8f06 0x2a419c4370da2) (w 0x1fcc306827b04ee 0x2224282490b8ebe 0x1b44419812100a2 0x62403d88d31216)) (q (w 0xfd44df83c28a0b 0xb44444841b00a2 0x234400580ef059a 0x20ce062827b04ee) (w 0x242e1588b171661 0x24363a482b10e99 0x242e2d485a71215 0x29401888bf0acd))))) (q (q (q (q (w 0x35c27d82c50472 0x177442088db01aa 0x103c22f867f0cee 0x1bcc395879112c2) (w 0x1df43a3870f0ef2 0x454056890b0f0a 0x129402880590a7e 0x243401e80ef0546)) (q (w 0xdc4282841d1066 0x1ec13185a90b4e 0x67a11cc3430312 0xa8410b89050a32) (w 0x45403e80090546 0x8e400480eb017a 0x8e61a1818900f6 0x1d1440f89330e11))) (q (q (w 0x169c42442c58fbe 0xf542d043718b52 0x26f4186895d0836 0x14164d28a0b07f2) (w 0x112400381b70b45 0x86416482cd053e 0x141e783c30836 0x98448d892c9067)) (q (w 0xfdc012802b137a 0x9ec13b85051066 0x67a282c0c3000a 0x265c06d82a309de) (w 0xf542244833873a 0x167c2d08a0b06ba 0x10fc1b8855f1066 0x1c3c3958791081e)))) (q (q (q (w 0x1414482860d1216 0xc1a1818904c6 0x2512282c07b0472 0xa841fc84ef0d02) (w 0x141407986d1004a 0x1ec11c80030186 0x14d42cf40258686 0xd0e2878a768473)) (q (w 0x1e32282c2230549 0x1e02419c7a50562 0x288a45fc7990562 0x24661518373036e) (w 0x98c2d4850f0aa1 0x24140cf85171216 0xa8c04d84a51232 0x1a32485c32f0542))) (q (q (w 0x1e3c20186618cc2 0x24b62d485a70e1e 0x242e012810d1215 0x1440028375114d) (w 0x10dc08a82a1094a 0x24b430680f30da2 0x295c1ce80b71216 0x169c22f86730cba)) (q (w 0x1c3c01288bf0806 0xdc21bac5a90562 0x18ac3c886c90ace 0x107407983af1232) (w 0x294339865d14ae 0x177406a80a9014e 0x16a42d3845f0cfe 0x9445f80b70806))))))) (q (q (q (q (q (q (w 0xac4387872b04c6 0x67a1d7c3750a7e 0x266c482877f09f2 0xa8c58f891900a2) (w 0x19741f2890b022a 0x16a42d3845f0ce6 0xac438780b70806 0xdd61ba8025117e)) (q (w 0xb43bf851d121d 0x43c212890d13ca 0xdd406d80ef01d6 0x19a43a387851216) (w 0x1cac06a80a9014a 0x35c0188035005e 0x1bcc131867f0bba 0x19cc32e83e505aa))) (q (q (w 0x100c2d485a708be 0x22fc158870f016e 0xbe1d7860d004a 0x35655780a312f1) (w 0x3cc21985a10542 0xbc21c843f0c1a 0xbe01282b10e56 0x1ab421980d50b41)) (q (w 0x10e421f860d01e6 0x153c4a240d58ef2 0xc743d084370a2e 0xe0c4c6836905b6) (w 0x12943a680790f2e 0x117c33986470dea 0x100c2d3872d01aa 0xa842d4802f0e22)))) (q (q (q (w 0x22fc151805100ca 0xdd64858115004a 0x229a1d7c4690f41 0xdd400280a30de2) (w 0x45415180510542 0x14743d043759216 0x2b141b987a889f3 0x11a424587a30b0a)) (q (w 0xe94519854b09f2 0x1458f88a70f4e 0x19cc35d865d04c6 0x35422f86771082) (w 0x1c4420185a70e5a 0xa840fd85a9005e 0x9445f82a300a2 0xdd4306890b022a))) (q (q (w 0x145c16d87a086e7 0x1e43cb886f131a 0xdd430683730e9a 0x454151806500a2) (w 0x35438884030dea 0x22fc485802f0e5a 0x169c50c402f804a 0x1bc37a40d58b52)) (q (w 0x1bcc15886f486e7 0x1e5c158877e86eb 0xca418f89f089f3 0x159e1ae850c863f) (w 0x1ab62d0859f032e 0x20b2378c2db1319 0x24ec58f486f8c9a 0x167c2b385a09217))))) (q (q (q (q (w 0x2502486c2410acf 0x103c537490f8856 0x24b61ed8af89233 0x16442c983171451) (w 0xe5c16483989277 0xe661c08460872f 0x168a4a5c3590891 0x1332496c59f125a)) (q (w 0x167a266c53d0a22 0x1afc2a549618aea 0x26fe14182b6932f 0xbda4e1c3270849) (w 0x271e1e18a89000a 0x16340bc8317099d 0x16360c384dc899f 0x96a4e6c89b0391))) (q (q (w 0x219c2d549d184fa 0x15d4585486788d2 0x164c15b81f103de 0xfec201879900f6) (w 0xab414382af0ef2 0x1ec20787a880f7 0x165a03dc2ad0e22 0x47c0ac49e584fa)) (q (w 0x1004201872493f3 0x28a620787169403 0x153c516c0a30449 0x3c408f4a2f847e) (w 0x28a43f74a3381da 0x293613e8a399402 0x10fc1c78a171579 0x285e2d485a70e8a)))) (q (q (q (w 0xb541ce813d0cd9 0x12c1fb83f504be 0x20ec41e82c51452 0x1f3a025c3fb1402) (w 0xada162c7150806 0x9f412f866d83a6 0x148406d810d0096 0x12e28f85150a36)) (q (w 0x12a514c23f04b5 0x972025c07b050e 0x290c517c3f5145e 0x100c3fe87e104fa) (w 0x12c38c810d081e 0x12e03d828707f6 0x97c0c4827d0fdd 0x3b407888d102a2))) (q (q (w 0x103c2018a51821a 0x9f4500871694d7 0x1c340a8825f0312 0x29ac08680ed01e2) (w 0x2842025c07b0096 0x1c7a500c3f1061e 0x100c3914a6b8806 0x18e11f806294ef)) (q (w 0x23420c4c1891499 0xfd412e80730146 0x293606288891382 0x2a9608a81d904bd) (w 0x96a557c4730ab9 0x2a9405d80630cda 0x293451c8a43050e 0xfec03d804b0312)))))) (q (q (q (q (q (w 0x6260f782b68097 0x97c12d809b0449 0x290c0628a2e8cdb 0x100c3c887810da6) (w 0x1ec025870f081e 0x12e157828707f6 0xe943468a250a95 0x3bc07588d080f7)) (q (w 0x19c2512c0c51112 0x20144e5800b001a 0x165a4e5c2830502 0x27ba517c3f1061e) (w 0x165c51c4a4d85b6 0x6545a44aa587f6 0x190a562c2a10546 0x190e23d82b905ae))) (q (q (w 0x2b7e21c897d0a59 0x2bb60fb81f51615 0xe4c1b9c3730f2d 0x1dce1f587728727) (w 0xf6248dc0a11235 0x3436e43d9818a 0x1a36228868c8dbb 0x2aea27fc93909fd)) (q (w 0x113c38d493988a6 0x47608e84788e37 0x24ba1ccc5b10731 0x104c5174479826a) (w 0xaf615e83ac925f 0x2b521d6c2d11341 0xb440cd49a1800a 0x24ee47f893a8337)))) (q (q (q (w 0x21aa321c2db0c85 0x16c436f486b8b5a 0x28be2d88a6e8dbf 0x154235ac38d0d69) (w 0x16bc3bb4551803e 0x24662d789188eef 0x295a4fec5b113f9 0x104c57e4a57889a)) (q (w 0xe66227839894df 0x1ca2485c21d1215 0x113c36f4729889e 0x278e22989e28dbf) (w 0x293a473c45111cd 0x103435a4a4f83e6 0x2a8e2d68aa28d6b 0xdaa55dc1b70a19))) (q (q (w 0x113416d838300de 0x82c022860495ab 0x108404780b5045e 0x1a342a585450846) (w 0x2d62d48469074a 0xd12105c905056d 0x2332117c057085a 0x169c23146058f6a)) (q (w 0x2be602588cd8b52 0x147c3d04afd8ce6 0x264a58ac2db161f 0xb741b54b21874a) (w 0x248a16ec5a900da 0x26344f78b2f80ca 0x2c3c3bc4b318b4e 0x10e42194b0f855e))))) (q (q (q (q (w 0x2cfe28f8778966f 0x1de25a3c2ad055e 0x2d2e15682af0a36 0x3640b081670929) (w 0x17c03f82a70b76 0x11040548105020e 0x2d2c3d183211182 0x26341b380690b66)) (q (w 0x36c5a387a105b6 0x1d2c3ca804b0b52 0x1cb438888350f3a 0x2be433f85e30bba) (w 0x2bf432386f505ba 0xb6c587405f855a 0x1bd4025805f1662 0x2c541f2405f855a))) (q (q (w 0x12c2d4805f0162 0x2bf432e82af0ef2 0x109202fc2ad0e22 0x24d44b3407f863e) (w 0x1bd439682af0ef2 0x11a408b4161855a 0xcc45a387a1096a 0x19142f881610cb2)) (q (w 0x1a40588a9b0b6e 0xb5c4c689ef0612 0x17c16082c3006a 0x12c2d485a705ba) (w 0x191c3a58795055e 0x1c4457e88350cba 0x2be433b82ad0dea 0x110c0d8886280bf)))) (q (q (q (w 0x29408281030882 0x1b9c3d4410381ba 0x12a45a387a10956 0x7c43d284ff0a5e) (w 0x169c0ee81f303de 0x19e435982af0ef2 0x17c3cc802515f2 0x9415b8287055a)) (q (w 0x17e156805f0f32 0x17c08bc5210f2d 0x17e15682af0ef2 0x10fc0b0c0e51195) (w 0x12c2d381608583 0xb0e234849282c3 0xc2608a80031479 0x14843cb85151639))) (q (q (w 0x17c15682af0ef2 0xc7e1c786f480bf 0x144c37983830efd 0x9dc15b43318a2a) (w 0x1bbc1c1873286cf 0xcc61578330896b 0x83a2f8c2db0929 0x1a14236420f8176)) (q (w 0x2a6c49c84970c8b 0x19cc323865d106a 0x16a42d3845b1456 0x1b9e51981148cb3) (w 0x1fd2465c0ed1211 0x204c380873d126a 0x39421f807e92cf 0x29fc598407f8b52)))))))) (q (q (q (q (q (q (q (w 0xabc28a87810de6 0x17c44483310096 0x28ac28a877e9457 0x28c5a84a2b855e) (w 0x28f6012825d11a2 0x1e3c2ae8251056d 0xf8424b839d08d2 0x143c3c4878b05b6)) (q (w 0x1dfc02f85110686 0x118c33988350cba 0x16a419885a70096 0x27b253fc13d055e) (w 0x89257cc27b04ee 0xf1c31b4afd813e 0x12c419080b11536 0x27bc1f0884d0b0a))) (q (q (w 0x9f416d879113fe 0x97c3c4878b04c6 0x2104288850f14fe 0x19cc33b86470cba) (w 0x169c08684630e1e 0xcc402f804b0b52 0x1dfc3be87850e8e 0xada258c2af0f02)) (q (w 0x28ac28a84b1004a 0x1447c44b18a26 0x29844844a2b844a 0x24e400280090f06) (w 0x2b42a9878f0306 0xf841f2855f073a 0x192c42088af0b06 0x1e043c882db06d6)))) (q (q (q (w 0xadc131802504fa 0x143c28987890efe 0x19428885150686 0xa1c2d485a70962) (w 0xcc402f804b055e 0xcc6010825e8307 0x24ea258c56b0b21 0x54c49d4a7f8ad6)) (q (w 0x2a6e16d8b309277 0x45412e823f15f9 0x58621f816095fb 0x118c232897f0e09) (w 0x1052587c5a90b4e 0x4c4062866d1646 0x11dc49d84cb04be 0x2c562c883170a3e))) (q (q (w 0x97a58ec9f500bd 0x1bc43844b479276 0x254c378c7df0fde 0x169c58786771082) (w 0x19458e81830096 0xc744c087f49697 0x1f9c39e872902c2 0x2d2c40088170fae)) (q (w 0x1ca608780650096 0x4340628a9b0fd5 0x2a6e1c1805f0096 0x2b4c05180091195) (w 0x24d43fc8a9b04c2 0x17c14387410e0a 0x147c40a85210fb6 0x232e0c1851b1036))))) (q (q (q (q (w 0xb6c20c83c707c1 0x98c01285830fd6 0x19dc12f865d1082 0x2c3c1c18a9b0ce6) (w 0x12c2d485a70e0a 0x208c3e4876d00be 0x14fc0c187db163a 0x60c40a881b1196)) (q (w 0x232e290851b0a3e 0xb6c255891707c9 0x196c31a85a90b4e 0x2b406083d90eae) (w 0x3a48bc05f0096 0x1d5c386865b009e 0x2264232404f8c6a 0x169c25585850dae))) (q (q (w 0x364019812688cb 0x16f414c80a9054e 0x2c42ee85c90832 0x27bc33f867300d2) (w 0xb6c1c78b0f0de2 0x1fbc384881f0e8a 0x1dd43e6880f0e4a 0x60c02585a708ca)) (q (w 0x1a3c37d4033963a 0x16a401987df0e2a 0x157c4a24033963a 0x2064380838f109a) (w 0x5fc0d081a50066 0x1dc08a81db01b6 0x2b4c29f804f0022 0x12c14385a90b4e)))) (q (q (q (w 0x148428d851f163a 0x7ec01282631196 0x1ca2019c05f04c2 0xbec01c81150636) (w 0xcc002821b013e 0x14841cb88cb04c2 0x17c13d84c904c6 0x9420b851f0306)) (q (w 0x2ec48b4033963a 0x2c7402f82630066 0xadc46585210a3e 0x13e2d38a4c8067) (w 0x10e406a41a18702 0x259c21b8435073a 0xa6602587d70fce 0x11941c0804f0fdd))) (q (q (w 0x10644a987de8833 0x169c58786771082 0x2224056829914aa 0x76c02a8059022a) (w 0x12c465803300e6 0x147c58e818300be 0x32019c5210a36 0x11143f5420f841e)) (q (w 0x1bfa20cc5a90fb6 0x148437d4465887e 0x25fa36bc381071e 0x1bc636b87050a42) (w 0xb6c32c470d8306 0x10fc1ce89ab0fd6 0x12c49a80e51326 0x1f243b68151027a)))))) (q (q (q (q (q (w 0x196602f8153102a 0x45451e80650831 0x1f6c32c87f901da 0x2404680bb0a42) (w 0xcc0a9881502a2 0x191c382874100be 0x12c0c184630ce6 0x106638685a90b4e)) (q (w 0x1ca65198a9b0229 0xe741d389ab0fd5 0x1fe407289930cb2 0x54402587db0e52) (w 0x1c1402f8153102a 0x106431f80730a42 0xcc0a881830e82 0x28f21d3c70d00be))) (q (q (w 0x1f5a20cc0bb0012 0x1c0447780ed1662 0x20d432e83e111e2 0x16a42d384630ce6) (w 0xda418e89808cb3 0x1fd4076811500ca 0x20043eb881702c2 0x19cc323805f0176)) (q (w 0x16a42d3804b08c6 0x1f4445c859c8e53 0x1f543ee84f302c2 0x12ac16d855f0a52) (w 0x1acc32c8729109e 0x118c33b88410cf2 0x19662d485a70096 0xb6c49c88df1661)))) (q (q (q (w 0x20643ef8709104a 0xbec18d80090cb2 0xe40c184c9072e 0x19cc32e84170296) (w 0x14840a8841908c6 0x4f402f8153074e 0x169c0258b1d0066 0x125a32cc70d0b52)) (q (w 0x1f7c16d83e1123e 0x1ca602585a91032 0x1ca4426855f1321 0x1964522821b04c6) (w 0x118c33988350cba 0x4f402f81530a42 0x169c0258b1d0066 0x20a232cc70d0b52))) (q (q (w 0x1aac23483690646 0x4742e087ed00d2 0x98c13781af148a 0xb7c249852f0a52) (w 0x1bf454584ab1096 0x1c5c3f387cf0fde 0x210432c87590fc6 0x19dc32388350d66)) (q (w 0x106423186730cf2 0x12c2d485a7011a 0x54c0a8813d163a 0xe9c386805f0066) (w 0xd4408140698a42 0xf42b085bd0c6e 0xc8e23f88970fda 0x1cc1e18a331111))))) (q (q (q (q (w 0x2d441fb8a3d079e 0x19660a98151018a 0x1f3c16c82df0645 0x18640f582730cb2) (w 0x49c2e085e50c02 0xb540d78163046a 0x20c429785290b0a 0x1acc42088f1105e)) (q (w 0x11fc2f18647106a 0x19fc33986790cee 0x16a42d384630eee 0x4f4156804b055e) (w 0x7ae255805f02a2 0x2224519851b12cd 0x18d43f387d700e6 0x17c019815302a2))) (q (q (w 0x285c3fe42738a42 0x222452882ad873a 0x1c2403980c516a2 0x9cc0f5865b0fde) (w 0xcc0a98151163a 0x14841d3870d00be 0x1b9c3fe41eb80d2 0x1cc0278161015a)) (q (w 0x206432d87df104a 0x17c0a981510096 0x16f405883e28647 0x1d5c0938541007a) (w 0x58c11a87150fba 0xb6c170847f035e 0x14a42c2882f1062 0x23c442784930a5e)))) (q (q (q (w 0x19742d485a70956 0x19e43598673106a 0x2ce2058c6771082 0x1fd45198115148e) (w 0x18d440b807302c2 0x19cc32e80b11002 0x12c2d485a708c6 0x17c0a98151027a)) (q (w 0xbec20b831b0646 0x54c26481eb07be 0x52c0a88039163a 0xe9c386805f0066) (w 0x1a40c18521072e 0x22e43b382088163 0x119c27987d50b3a 0x124c29482db0abe))) (q (q (w 0x169c25588f1109e 0x1fc55e416187be 0x1d4a03fc5a9087e 0x28cc029c0531172) (w 0x1ffc400807f0fea 0xb5c35a407f8eca 0x1c0416e807f096e 0x58431a871d0fae)) (q (w 0x19a441a86b31082 0x19cc33c86770c8e 0x12c2d485a708c6 0x1a41d3870d027a) (w 0xe5c20b831b0162 0xe458e81830992 0x54c1ef82fb0296 0x17c01981510a42))))))) (q (q (q (q (q (q (w 0x5860c4800a80ff 0x1ca412881eb8422 0x118c339865d106a 0x169c03f88110cb6) (w 0x4f458e804b0b52 0xcc0a981510296 0x1a4290870d00be 0xedc156407f8162)) (q (w 0x1fbc38480c516a2 0x1fcc0b0423580be 0xe7410880db1326 0x2d4412e83b71112) (w 0x52c0258025018a 0x1484019815302a2 0x586039805f0162 0x11b404084d306d1))) (q (q (w 0x170408e86850206 0x124c29782d9035e 0x20d435982df11e2 0x9c413785e30c8e) (w 0x212c33f86730cf2 0x1f3c37e84630e36 0x1d643e187e30e2e 0x16a42d3803d02c2)) (q (w 0x14fc386813d0096 0x148405882350956 0x17c019815102a6 0x1a403f8273163a) (w 0xf6451e4081874e 0x1a403f8081112e 0x17c019815302a2 0x7ac46840698a42)))) (q (q (q (w 0x31412e84190cb2 0x23c416a82db0e6a 0x118c1318673106a 0x1c2c39e87331096) (w 0x1484034873b0e8a 0x16a42d3870d074e 0x52c09e8b1d0096 0x17c019815302a2)) (q (w 0x137454588828067 0x19cc33b86991082 0x364041810a80d3 0x16f4070810880ff) (w 0x29c0528127045a 0x158431b407f80fe 0x137c03485c10642 0xb7403f8289054e))) (q (q (w 0x1cac3be87850e8e 0x178c2ee838f109a 0x19cc34c86470cfe 0x21042c284b71516) (w 0x169c38786230cee 0x2be40d28b1d0f22 0x12c51780250f02 0x1e3402f86f30b52)) (q (w 0x13cc15781830066 0x167c2d0877f0872 0xe3c426855f0a3a 0x169c0c1878d0de6) (w 0x12c2d48b1d0f22 0xadc15780330f12 0xe3c2a8884b14da 0x1e342d4870f0de6))))) (q (q (q (q (w 0x2c7401987910306 0x2622019ca55055e 0x274c53040698a3a 0xe8409d407f821a) (w 0x10dc18e84e114f6 0x1a428e877f00fe 0x18dc05483cd073a 0x1c3c53684d109ea)) (q (w 0x170431d860b0e56 0xa2411885e50b76 0x12c2d4828b0362 0x12243be87850e8e) (w 0x1a6157826300be 0x41c13780a910c5 0x1e143a3872b0e1e 0x1b4044407f8efa))) (q (q (w 0x1474018877f0103 0x38413785bb0b66 0x1cac38786f301ba 0x1e143a3803303ba) (w 0x13dc03f82af0efa 0x19fc2f185d509ea 0x12dc2be8069055e 0x19e4359852d0972)) (q (w 0x191c34c803303ba 0x16a422d86750ce6 0xabc536804b0b4e 0x1acc19b852c80ff) (w 0x12c2d4845b0cf2 0x1fc2d3803303ba 0xa9c053823a80ff 0x2a8425d40838402)))) (q (q (q (w 0x17400a862c8163 0x22405480a506a2 0x5a406c80d70116 0x34a02ec0830162) (w 0x16dc0188089002a 0x1524083809301c2 0x2c434982010466 0x1740b380690976)) (q (w 0x1e143a381dd0096 0x1e3c2af84890efa 0x27b437981a50e56 0x19b40a7870f0066) (w 0x12a456c85910ad6 0xa1c3c886d300be 0x19457e405d855e 0xc1c20a8089018a))) (q (q (w 0x15ac379805d05fa 0x1b4c4f2859107ae 0x1acc296807f0f22 0x178c32386990d76) (w 0x19d444c85d50bba 0x116c33f86730cf2 0x77402585a90b4e 0x17c15782870066)) (q (w 0x15342ce405d8952 0x27bc27982d5094e 0x2b436c8781145e 0x5ac336825f04b6) (w 0x169c57c81f90262 0x14940ee804b0b52 0x17c0198287151a 0x29c2034c2af0de6)))))) (q (q (q (q (q (w 0x17421c80690376 0x12a41578033151a 0x1a60b5866c80bb 0x176157805d15e9) (w 0x7742d38a8d0a5d 0x2c3402e82af0066 0x16a42d3878d151a 0x17628882af0096)) (q (w 0x8fc12e80c102b5 0x27b402e85350b3e 0x17c0fa8af903ee 0x154203fc2af0066) (w 0xabc02f826304fa 0x3045b0408380ba 0x5ac052c8f9000a 0x2b642c8856b0cda))) (q (q (w 0x14bc25484ab0f22 0x20c31186790d66 0x16a42d386f3071e 0xcc0ee805f0096) (w 0x1e3402e8789050e 0x47a02ec2af00fe 0x211a03fc15902a2 0x1b5c02e4083887e)) (q (w 0x2c6107807e8153 0x2092069c4a915b1 0x1a3a06bc8170956 0x3431a410384de) (w 0x7c40f788530016 0x12c2d38902820f 0x426054803303ba 0x41e4008277020d)))) (q (q (q (w 0x1c005800d0cb5 0x9dc13e810b9022 0xcc02f817103de 0x2ec55b415380ba) (w 0x5863598b3c82b7 0x96c0318b151485 0x24292828703a6 0x54c019805d00be)) (q (w 0x60e29087de80c7 0x1fbc28f8819009e 0x222408a80ad00c6 0x17c025807301e2) (w 0x2c2031c0a900ba 0x23fc05841af9022 0x17c03180b1835e 0x1740f881ef02a6))) (q (q (w 0x2c402f40638066 0x1740f881ef02a6 0x34c29740b18066 0x169c23186790d66) (w 0x2a40ee804b0b52 0x2c447f800b00be 0x1740f7815303e2 0x59c32140d38066)) (q (w 0x148446d852f0fbe 0x19e41a585dd0d66 0x28bc07287d30cfe 0x1d141cf862313de) (w 0x1ff439287ef142e 0x1dd43e6880f0e12 0x169c05680c501a6 0x77402f804b0b52))))) (q (q (q (q (w 0x18c02e80330152 0x1fba01ec0b1007a 0x285c1ce83a51356 0x1ff4384825f0006) (w 0x2c108882500c6 0x7c405881ef1022 0xf412e803300ba 0x2a031c15300be)) (q (w 0x18c47f893b047e 0x2c401e825f04ba 0x17c0a981ef03e2 0xf6292805d0066) (w 0x17c13b81d304bd 0x210a031c05d0066 0x12ac29786b71132 0x16a42d382271002))) (q (q (w 0x2a40ee805f0096 0x2c2428487007a 0xcc0f881ef00c6 0x18e01982b500ba) (w 0x424255851f020d 0x17401e805f04c6 0x56c08a40b18066 0x2c412f807f03a2)) (q (w 0x18c019805d00be 0x1740e9803280c7 0x1adc44c88cc8163 0x77402585a70a5e) (w 0x51a025c0a90066 0x43414c89670672 0x1f5c12d800b047e 0x148408386351002)))) (q (q (q (w 0x2b4292851f0a36 0x18c06280c10176 0x1740f881ef00be 0x12c25580b10066) (w 0x169c041403d807a 0x9412e404b8b52 0x147c54d881480c7 0xf438285210fb6)) (q (w 0x97a01ec05d0a2a 0x17c0e9803d056a 0xdc2019c05d0066 0xf4c1fa403d881e) (w 0x17e37582a080bb 0x168a041c13511fa 0x7dc4bd40a989fa 0x14244a18aa88163))) (q (q (w 0x18603081be81a7 0x41e0ed8251053d 0x1c005800d0249 0x83436e41098902) (w 0x54e006811e828f 0x6be47e81cd056d 0x73614181f1056d 0x154a0e8c4ab0b01)) (q (w 0xedc50541eb876e 0x16a42d38ab4841f 0x5360a682588423 0x13c2113c33f1461) (w 0x9c12e423395ca 0x2432013c219159a 0x169c4934235826a 0x16a42d38a048477))))))))) (q (q (q (q (q (q (q (q (w 0xfe418689a684df 0x21dc23c427187ea 0x10ac1df42738326 0x24c420f85788513) (w 0xe3c426428b8ace 0x16a42d3840f0533 0x15cc1ea8592855b 0x8e0118330855f)) (q (w 0xb5e18a83130b2d 0xb7614581bb1261 0x2cda16fc31d086d 0x81412542e1873a) (w 0x9e413f810885f7 0xc8e272819e862b 0x268a198c1b70a3e 0x2d0219bc05500b2))) (q (q (w 0x19c21a8c3df0186 0x2014006800b000e 0x340038120873f 0x2c00387568743) (w 0x1e5a1d3c7d5001a 0x11721e6c7d7028a 0xf6603783271656 0x106600c80330ef5)) (q (w 0x70a20fc25b15d9 0x2212264c5470d7a 0x1d44158867f116e 0xe0c14f841f08ba) (w 0x484007811f00de 0x2c003839f074e 0xfec00f86dd001a 0x293c2cb84390aea)))) (q (q (q (w 0x14d42d189b70b22 0x7d428785370a26 0x15ec50782b703ba 0x1eb421f83d8801f) (w 0x1ee439787b10dee 0xac43c943d9803e 0x25bc124441f8066 0x27b2269c1450b1a)) (q (w 0xa0428485298a2a 0x134a29bc00f0506 0x134e10282b108d2 0x18d4269829f0c09) (w 0x18e409085370a22 0x34003839f11ba 0x2c2c084800b0dba 0x121427984fd0a12))) (q (q (w 0xa0c13e828104c6 0xf1c34a4537801e 0xc040b284bd0696 0x125c270854b0a8e) (w 0x61c26981c30926 0x1a7c43288a308d2 0x92430789250c26 0x12f61588145040a)) (q (w 0x181425e850f1395 0x18d446e87f1053e 0x48c09086330c52 0x2c2c131857b0a4a) (w 0xa04141810904fa 0x230c00344d3801e 0x3c141828109a6 0x230c00544d38a6e))))) (q (q (q (q (w 0xa04141853709a6 0x230c00644d3801e 0xa0c140853709a6 0xa042948511001e) (w 0x1172269c00f0506 0x2dc201868d117a 0xbc51f84488a53 0x6429e857306b2)) (q (w 0x14c42cf85a30832 0x7c007827d0a2a 0x14c629b84d303ea 0x14f41ac85730891) (w 0x7d4007859f0b12 0x24222a0c53709a6 0x64415084a50146 0x144c2a086d101e6))) (q (q (w 0x288c007827d0a1e 0x1822a0c53709a6 0x8143dc40618346 0x68e489854908d2) (w 0x72c2bec06f0fb9 0x20743de8707030e 0x183c45189250346 0x68e0a2824d0c26)) (q (w 0x1edc40b8b6905f5 0x102435441a38346 0x137422e83210292 0x193434f889906d2) (w 0x11a42a286c10d86 0x1c443cb81870a8b 0x1e543ce87a10726 0x68c3c987a30f4e)))) (q (q (q (w 0x45421b80ad073a 0x7c2928049009a 0x13617e837b083e 0xe4c38885450f2d) (w 0x1e9c3ca879d0f42 0x2b41ce81a30f46 0x95402c8115086e 0x149402681bf02fe)) (q (w 0x107c0e081a5003e 0x14f41bd85130a22 0x112403080f105fa 0x144c21c81c1072a) (w 0x143c0fa853d06b2 0x157c2c4858b0ae6 0x3c13e82630b3e 0x14c429b84d31446))) (q (q (w 0x61c3d1400f8a82 0x3c2d1404d8f26 0x16bc42a400f8a6e 0x16bc20789de8347) (w 0x1d7a0dfc01f0e26 0x216a12ac657087e 0xcc0ff43938b5e 0x1e8c4c3879683ff)) (q (w 0x34003863489a7 0x1fc2298c8010016 0x226c1b44537801a 0x17143044541838e) (w 0x1ea40a288188a8b 0x1eb41c183d88b53 0xedc5a243d98dee 0xc3c18b88268b6f)))))) (q (q (q (q (q (w 0xc2c18988268b8b 0x48c19e8a008617 0x209c2ab849b0136 0x2c0c1ed8767041e) (w 0x16dc4d185c505a6 0xc4e1db843313b6 0x7240e180410351 0x6a601986e08083)) (q (w 0x93a2eec19310ed 0x178e019808f0406 0x1fa2f2c4c315d5 0x7c43d46018176) (w 0x18a61d286d48c33 0x18b624384830b1d 0x12602880490379 0x21420dec2190aad))) (q (q (w 0x102c5014633803e 0xe1c0d588288c73 0x1702321c52f0a56 0x18c232cc26b04ce) (w 0x18f41724631869e 0x1dac1df42e58b7e 0x28e414c463d8aba 0x19d651c89de8533)) (q (w 0x14b2349c03310a1 0xa3c43e4695871e 0x5942c0428f8066 0x1aa621f8abc82cb) (w 0x1b8a1e3c3c70ad1 0x157c56446b5803e 0xcc31946b78866 0x1b4e00f86088d7b)))) (q (q (q (w 0x25a2073c0e71165 0x1adc2d046d58066 0x1b9406d89c50d7e 0x168235bc0330352) (w 0xcc4ef46d78ad6 0x1b8615485ba8db3 0x14543f589570531 0x7c2d788810dfa)) (q (w 0x19d214cc7ef0f32 0x1ebc019801f0b5e 0xa6614c84390fde 0x7c40f78add0eb5) (w 0x1b9e1c788548ceb 0x1bae019843f10a9 0x404153893d0115 0x174420684090886))) (q (q (w 0x216c42a86b7019e 0x1f8c3e1887d0b56 0x1cd42d880330eb2 0x81400787eb071e) (w 0x1c5c0d286d70fda 0x98c14086fd0eb6 0x1e6400f82b7039a 0x4063d782990cea)) (q (w 0x7c2d886e70df9 0x3c3f580330ba3 0x1ebc14c81010872 0x80c2f181a88203) (w 0x6a601986090c2e 0x92214cc4f30b19 0x26ea135c26b027e 0x6040c28143027e))))) (q (q (q (q (w 0x116e205845a8bc7 0x19d601981870ec5 0x26ec2df86450281 0x7ec33a41418406) (w 0x119c1da88dd0fd2 0x15ac2c884a90926 0x1e64372868b028a 0x143c3f546458066)) (q (w 0x151c1e3854a8d6f 0x1b9e365846b078f 0x1c362dd85c10c16 0x39a238c4710769) (w 0x2441d585bd030a 0x24942a3854b0ac2 0x39e31580330dc6 0x540a081df0df9))) (q (q (w 0xfc3ac87e30f86 0x18ae52a824c8757 0x70c0e581dd0756 0xeae0a28033052e) (w 0x125435bc4ab0d6d 0x1adc24947298036 0x1964342846d88da 0x6040a08729049a)) (q (w 0x1f0c3f483ab030a 0x51401987590fc6 0xeae06d89228283 0x77431586b780ca) (w 0x61c14b81c30396 0x1ca4490462b8066 0x93c0c2818104ce 0x1f0c149826b0492)))) (q (q (q (w 0x51401987590fc6 0x99c102814084cf 0x185c345862b0fd2 0x1b940d4861d116e) (w 0xcc0a286e30c12 0x6a628b87e88283 0x1b8c30e88b70c56 0x1f9c01986090c2e)) (q (w 0x722133c5af0282 0x93c13186b713f6 0x1fac27b858c8c57 0x26ec34185110276) (w 0x1f0c39a80e10b7a 0x14fc3f387590fc6 0x145c14b87e90406 0x1d643f187c30bc6))) (q (q (w 0x4fc0a187e70066 0x13de33a81a8852f 0x5043f38267052e 0xcc371896d0c3a) (w 0x18ac0ff42678b5e 0x151a14bc033040a 0x1a0c093846b0ac6 0x16f406e87348bc7)) (q (w 0x60414b81430bc6 0x19d4149826b030a 0x99c3f682050daa 0x187449288b70c2e) (w 0x1f0c0a086e30c12 0x1ebc01987590fc6 0x7c08087810f32 0x11ca0a0c7ef0b5e))))))) (q (q (q (q (q (q (w 0x7ec51188dd0a06 0xa0414182490eb6 0x514244864504c6 0xcc3cc86090c2e) (w 0x1adc34881c884cf 0x1fb410286d5049e 0x187445b861704ce 0xcc0a286e30c12)) (q (w 0x3c3f585b10f32 0x16342798a2284cf 0x1d9c531426b88ce 0x168214bc2cb059e) (w 0x12c426082cf9172 0xa5c05182091122 0x188434f826b0aa6 0xcc3f281fb0526))) (q (q (w 0x11c43f481870ad6 0x82608087810f5e 0x2374135896d0dc5 0xcc23887e90412) (w 0x1f9c00787eb0b62 0x4043c0801f04ce 0x13da104c1410f5e 0x1f9c10487ed040a)) (q (w 0x7c3cc87af04ce 0x1fac2d881010f02 0x70a0a0c141001e 0x82601981ad0302) (w 0x1fbc2d78a390b09 0x180c03381ec84cf 0x12ac25985e71376 0x1f0c126801504ce)))) (q (q (q (w 0x51401987590fc6 0x77452a81fd0fde 0xcc14681cb0386 0x7b60a282091082) (w 0x99e29f84d108d9 0xa5e45986b70395 0x1a1413387e9030e 0x7b4124824f0cb2)) (q (w 0x22dc30b868b0412 0x1fbc2d786090dca 0x7c01987590fc6 0xa0c3ad41ed828a) (w 0x124c25484b10502 0x99e1da850308ce 0x4d4236c0a3043d 0x12ce28688dd0aa6))) (q (q (w 0x1b94345826708e6 0x1b5c3f5835d0b62 0x7b4007856b1446 0x50400f87af0066) (w 0x1e043cc81450912 0x22dc14b41ed8202 0x7fa133c0330c12 0x16bc30486171102)) (q (w 0xb8a14bc0330fde 0xe041c586a50c4e 0x16c424a852f0c86 0x186c0578274892b) (w 0x125425785e90082 0x8c40a281c9002a 0x98c133818713f6 0x1abc10481ff049e))))) (q (q (q (q (w 0x214445b86170d16 0x1fac2d886090dca 0x81414b857b001e 0x1f0c0a281ed0fda) (w 0x1ebc01987590fc6 0x7c08087810f32 0x157c0b240418282 0x13cc021859f1376)) (q (w 0x2e20b2c58d09c2 0x157c2ec81ed89f6 0x119c09d85550d06 0x5428b87e902ca) (w 0x70c0ee8a55049a 0x7ec101828d0396 0x25b43ac87e30f86 0x1b9442086170dc6))) (q (q (w 0x16bc30488b70412 0xa5c3f680330fde 0x7c0a080410fce 0x1ebc3cc81010f02) (w 0x594440824882cb 0x16bc30486170f32 0x1ebc019801f0fde 0x163402189e082cb)) (q (w 0x6b40d8888509be 0x157c55c42758066 0x10c2cf8149110a 0x163427084f30696) (w 0x170430586ab0276 0x1fa413a89bb0b76 0x80c14682470a2e 0x1d643f187c303fa)))) (q (q (q (w 0x4fc0a187e70066 0x149c0a440438a7e 0x16fc2af86ab0b02 0x13cc1a580450b3e) (w 0x1cd2022c58d09c2 0x19f4022413b81c2 0x23c44282750b7e 0x1d643e1824b0d6e)) (q (w 0xaaa022c13b0066 0x1120a4c62501ba 0x22cc28b87e912ee 0x22dc371896d0fce) (w 0x1b9442086090c2e 0x6a2022c53f0066 0x1f9c0218045030e 0x182445b86e312da))) (q (q (w 0x50c01986e51082 0x170411b84fa8087 0x39c23586850172 0x71c0d685e30bb2) (w 0x1f8c3e186b7011e 0x22dc37189250eb2 0x22cc37288410c12 0x1162d78033040a)) (q (w 0x13440228977051d 0x16bc01982051166 0x16ec11b81ec808b 0x42d981ad0bae) (w 0xbec35b808f110a 0x22dc3ac87e30f86 0x1b9442086090c2e 0x4ec4bb80330b5e)))))) (q (q (q (q (q (w 0x16bc45980450fd2 0x63f682050066 0x152434285630b81 0x178c073809108d6) (w 0x11601986e3124a 0x16f4022888110f9 0x61c0c281810bc6 0x10c3f682050002)) (q (w 0x24940b28143027e 0x1f0c3f785af0dc6 0x1ebc01987590fc6 0x7c08087810f32) (w 0x1fa2000c0410282 0x1fb423888dd04d6 0x10e3cc81fb040a 0x1fa41ae826b0965))) (q (q (w 0x11c42b58a230dae 0x3c08087810f5e 0x11602087e70002 0x1c2047c6850dcd) (w 0x14bc1c0838f002a 0x17040b181670392 0x61c0c2808f0b9e 0x924127823104ce)) (q (w 0x24943ac87e30412 0x182430b88b70dc6 0x16c401988510d5e 0x1adc34881c6802b) (w 0xaa439a40718066 0x23e3ac87e30b82 0x14b429583030975 0x47205cc1ad0362)))) (q (q (q (w 0x4ec05c85e90292 0x23c34b86cb078e 0x22cc038828f0462 0x15ec3cc87590fc6) (w 0x22dc492800f0fd6 0x10c42886af0c12 0x1f9c01986e312da 0x8c404882fa80e3)) (q (w 0x152423586850b7e 0x60438682370a8e 0x4fc0388187030a 0x1143f680150286) (w 0x25b449286170086 0x1f8c3e186e30c12 0x1e643d780330eb2 0x15ec3f38141003e))) (q (q (w 0x16c408087810082 0x6000800f0fd6 0x1ba200ac4690a95 0x10646384b1062e) (w 0x15d426583170b25 0x15d42b3404395b2 0x1c6193896a808b 0x19b2047c14b0cd9)) (q (w 0x21ca048c1c9027a 0xb541bc40b98706 0x1bec1c0870481cf 0x6d4151410192fe) (w 0xe0c3e8413b856e 0xf5418b84148283 0x165a0a4c5930b22 0x2c1d04163882a))))) (q (q (q (q (w 0x59e242859e82cb 0xa7a0d4c1451169 0x203429b405f80be 0x6c6080885a835b) (w 0x69e1c081a70731 0x7b622184410c6d 0x8260a289cd0889 0x15fa11bc14f0cd9)) (q (w 0xa82123c47f08f6 0x8fc36e4267828e 0x9d60b7866c84d7 0x72a146c937103d) (w 0x2474127428f8bf6 0x16e42ef80e8852f 0x2b5440c40e98126 0xc0e1bf845a8557))) (q (q (w 0xd2e21284bf0845 0x195a1d0c1450be1 0xf1e0058007001a 0xdfe1ff837f10b5) (w 0x2c003800d0c7d 0x1554051889088b7 0x15342c8446b8aa6 0x125622485a288ff)) (q (w 0x5d4259c1b502c9 0x51416144bb95c2 0xa2c0fb86dc897f 0x3c40f44f7918a) (w 0x215a29bc81b0a57 0x2b5437b457f8802 0x74440f45818f6e 0x159a0e8c8131036)))) (q (q (q (w 0x61c40d45b9826a 0x4d40fc45cf8f76 0x262c3dd45d78262 0x1f6c0f286fa8bb3) (w 0x178e234858c8bbf 0x15c42b345e78e7a 0x5d415b45e9826a 0x2c003875e8be3)) (q (w 0x12c4336400d801a 0x116a2fdc14f0986 0xb6c40a445b9012 0x1c5420787de8c07) (w 0x363f9800c8c13 0x1bb2305c40f0f7d 0x18241c18709081e 0xa7a30dc45f08c2))) (q (q (w 0x23140a3862182ca 0x182e30587128c4b 0x118430483811079 0x100c38e462b88be) (w 0x1f4403786fe8c87 0x19140f281c88c8b 0x1f5a32bc7f90dfe 0x1f7c37d87db0d1e)) (q (w 0xaac3f746598e2a 0x7d408042ab8e12 0x1a0e4db86dc8cfb 0x231c59184c70829) (w 0x52436b44c78962 0xf2c1b641498ad6 0x21ac1c5834d1082 0xe4c4ef86e50956)))))))) (q (q (q (q (q (q (w 0x34e09a80d28727 0x97c1fc802b16a1 0x2744251855c8797 0x11fe24c847e8d0b) (w 0x12764f2849d104d 0x161c12b83ed094d 0x1a1423f81eb093a 0x128c23943ed876e)) (q (w 0x1f741c1870688ff 0x2b4c0158b62893b 0xfd41fb858794ce 0x4c411b468587f6) (w 0x20e1068082846f 0xbc455884cf094d 0x85c128819111a2 0x572267c2a10546))) (q (q (w 0xfda0aec6730706 0x222c496469785da 0x1a9628481f50a7a 0x1aae36e80070c21) (w 0x260c1a18a970d4a 0x54a352c511001e 0x892005c00b000e 0xfb43b9415392be)) (q (w 0x12640a4825f0aa6 0x15ac25888c7093e 0x1284548841a87db 0x127e1fa83f9061a) (w 0x154a1c8c3910acd 0x1ade2b588c70ee6 0xfd41fc830d0835 0xb241a289a88d97)))) (q (q (q (w 0xbbc577841b108a 0x12ac43446d58006 0x98436a86108dcf 0x1ba653c85a08c23) (w 0x1ca61d38a9f08b5 0x15d4336816f0149 0x1bf2052c9e50b26 0x5be3f5885b071e)) (q (w 0x15e23a9c8cf0f61 0x48202ec95d00ba 0x594533827b004e 0x17742768a9713ba) (w 0xa8402a88c50a46 0x51a013c8770432 0xadc12e825f02d6 0x9ec355475f918a))) (q (q (w 0x9d613a853c8ec7 0x16923f8c1bb03f1 0x253a3f9c1e510e2 0xac47c47ff8956) (w 0x284c515866c9003 0x20a60f2867a900b 0x24b21e3c73b078d 0x1a54411473b85ae)) (q (w 0x56c45346958e12 0x1faa417c2250012 0x1d02418c7210806 0x1fa2421c6ef071e) (w 0x16043d6484594d6 0x100c3d745818f5e 0x100c39a48478e26 0x5540ac486b8e16))))) (q (q (q (q (w 0x1c4399487193f2 0x16da038c7370e7e 0x21ce1db80f111ee 0x83c36584eb1645) (w 0x212c39e44eb876e 0x220e38587410e8a 0x2216384806f0fbd 0x4522bec57d0e0d)) (q (w 0xd54117488b80ea 0x18e0628062845f 0xa52189c4830625 0xcc14d42958066) (w 0xa4e01982928537 0x1112159c0330565 0x114c4a6444588aa 0x1aa622586a888ab))) (q (q (w 0x20fa44bc00f01a5 0x113c31c483f8136 0xc0e2d783028c73 0x62a3ffc5ad0ffd) (w 0x11f431841198232 0x6a615881a88317 0x22ca13fc27f0bf5 0x16bc42645fb8066)) (q (w 0x19ee2d8867a8c63 0x26ea226c44d0a51 0x112c330411b8236 0xa5e15882968897) (w 0x2d21b6c24706d9 0xcc17d40b58066 0x14a62d7863885f7 0x270a181c44f0605)))) (q (q (q (w 0x16c40d3444f88a6 0x9fe098827e834f 0x1ea0d7c277035d 0xac4104407b88a2) (w 0xd2e229834a8413 0xda2155c2ab0fbd 0x267c51244518706 0x114e062810f01e6)) (q (w 0x133c46880790a45 0xa844f48051042e 0x14644480c50546 0x83427b84e51261) (w 0x133e15182a1036a 0x6ec0cf84f7053d 0x1bba31cc0831262 0x1d7a330c6ff087e))) (q (q (w 0x434077863904e6 0x133e15b81c1099e 0x16455d84370929 0x105416481590332) (w 0x16442cb89790ae6 0x59410b816b02ea 0x231415182a10276 0x148a0acc00f056e)) (q (w 0x48c43882331352 0xabc224835506b2 0x9740dd81b50b46 0x3bc075875f04be) (w 0x175c0ac810d01e6 0x70415b84cf001e 0xabe0db816482b3 0x1bf437f88a90e11)))))) (q (q (q (w 0x2c843a044958e0e 0x133e41087f90fd6 0x1bfc377843f0929 0x119224ac4cf131e) (w 0x216c43c8843071e 0x142424a846593be 0x1b44151814701b6 0x28e427982af053e)) (q (w 0x9ec13b827d1262 0x18820acc8c502b2 0x175c16e44958dba 0xf1c1608604899f) (w 0x36006875b035a 0xb062cf823f1425 0xf1e3a185e70e7d 0x1fd43fd85e30fed))) (q (q (w 0xb021e3c3c7087e 0x133c288800d0a6a 0xcc37445e38382 0xb022f3c6050af2) (w 0x66c2f385350382 0x1f1428881f70bc6 0xadc51c81c1099e 0x28bc37b42c182b2)) (q (w 0x15e42d046218f76 0x11944ef819b0872 0x7e42eb80688af3 0xadc16084790a1e) (w 0x34c1590382 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(3,1026919682631073927),(5,1026919682631073959),(6,4908882930625227017315673831374936),(7,2040049),(10,13651108587333000773682),(12,95663820357678),(15,95),(17,101167351849095),(18,14429921343),(19,73451099014685279491907758),(23,6899915549565672177727),(25,516155),(30,4464634533976249663513),(32,9187573055373639614641),(33,75264487744095128357609640),(34,1121528264315543724),(36,71335035883305434088595595),(37,3357703778868505321498),(38,8633913996085943459883),(39,31133086873890827478229014),(40,4868357729127028210169084003074202),(41,8966144560947828834443),(46,9150688575523980214422),(47,1053945129088696492),(48,584378428230256293931996520586),(49,118209782366271),(52,5030636809368948964637158251675695),(56,896339318646770991871876784156),(61,34760233285634986286137366),(63,828762948495360138),(64,82209907568657337390530567),(65,1053945129424298158),(71,73146875104243433854066857),(72,50183265644573969860544059963609571342),(74,916177787583101432530488442964),(82,616567288062681215657670271150),(84,16175161564),(88,16174735529),(90,2268352339660451890939053325606752926706107787283351748633),(92,15200693629171926687761),(105,136355684163757),(106,3394597274164025352214),(107,9150675058121249792105),(115,936862535503691847),(116,205517995937372217347250667526),(124,3936217655110472940055403155513522409217073162),(128,16107814993),(129,36574175471425633116168209),(131,56524108186546687029100686),(132,124806650757288),(133,1116991675178483832),(139,100067302817846),(140,247605539200129040543652315146),(141,2028404386284037923462673126735878),(142,29922832695026112912244742),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(157,102816686645402),(160,981897974504890385),(163,8412557571359201657000),(164,136905506865336),(166,6789226075724801294471),(169,1089992068586430610),(171,14765629643),(172,73147908135422356980744239),(173,101167351947411),(174,13023824697839591759886),(176,15680799886141133815856),(177,9187523501482879549624),(178,1026919682631098536),(179,1999077),(183,72543444959853733426675774),(189,8486470663288824971407),(193,136351186878542),(196,12349464749),(197,32947139713123221101887532),(205,14698586266),(206,1053944579064430763),(207,1053937981860438154),(208,34155954829757059619610646),(209,544987238133006398),(211,508963938672173104),(212,38689426680315922522431502),(214,1089970077414260850),(215,842273747780362407),(216,8855364967278876229694),(217,18112759891526742782501742838389424141),(220,1049465171377447046),(222,1099011913835569335),(223,837736057318916154),(230,16711540905),(232,7626800101776696917023053826572344),(245,1099011914909573335),(246,15052993575241854238749),(255,11437499272096421175334),(259,599229175598864247485581377675),(260,2089320948200596116642836349575182),(261,136351657099437),(263,1094495120471548039),(264,1585329197415915537),(271,837769598330101906),(272,1089973376620331187),(273,1089971177462849682),(274,1089973376486105234),(275,1058466323049701515),(278,16616688715103144019930474951534026758),(279,128657693171867),(281,1090000867967975594),(282,131957100322997),(283,8929264565456276480169),(284,16376537265),(285,299616552599050415966396022834),(291,1693423836756484184),(298,981864992377716829),(307,8412557571358731862170),(309,1103507265045233832),(311,1585333595462426649),(312,8412710711340798935190),(313,1117021912755003565),(314,40214035517578754756249343699296059561),(319,1121523313292009641),(324,8154424767462272884882),(325,9150675063626861543596),(326,9150639005139001606187),(327,38689094494803009225408526),(328,9187573053174482428104),(329,1414163272303001642),(330,1414163272303001626),(331,16624574905800796888285198),(332,13356510121307851415599),(333,1414162721943142426),(341,100954456558827671890362415),(342,36574286196909029418278929),(343,1067478468093370536),(345,213859239903278),(350,282280555275775397087943393298),(353,13208386729564038815782),(354,117661569327182),(355,14794739153262386675778),(359,134155721203912),(363,136903225057464),(366,9150675063626861543601),(367,120410617364555),(368,120406858768467),(369,12027664488512367419398),(370,2069018727022511956627962493747206),(372,120410684416142),(378,977398780709625990),(381,11437499272096421175318),(385,1585333595462557769),(386,827009236169686802115452338255),(388,981886983415644295),(389,1094495120404390089),(393,1094502817254269082),(394,1121521114201645228),(399,100063142092854),(401,1067448780742549642),(407,117659959222411),(408,130307631440010),(409,120410416455834),(411,1094495120404078731),(417,1974499),(421,57491443542417847953778846112267059206),(424,118207634554904),(425,114912791191752),(431,13651113095330943262770),(435,12282405040),(438,62476312249936261170533370821792563266),(439,38884624960303691042671299013081383048),(440,4464634533977927442488),(441,927841582420713487),(442,100067235586064),(447,4722789869068676046910),(456,134156526633137),(457,21270102386405180730532717362934202430),(459,16107839694),(460,193521630543951),(461,1121529913046163639),(463,1053941280395296874),(464,108202698242195238399959087),(467,927840490828922958),(469,9529679895),(470,1121528264047395029),(471,8486321992267675230262),(474,1121529913650462902),(483,7342831510231565749095767891992623),(485,69521167673662056447795350),(486,8486430115490425069607),(492,70730204155715727810576431),(502,1121529913381683383),(523,16644776150),(524,102266259095598),(527,102266795712559),(546,12322888959833724805134),(549,38689869393186286190911510),(550,34760011924705551545983001),(551,12765628834750780792858),(552,12322848423038628798478),(553,73147945028910507017592978),(554,12322906976431257542726),(557,1080962878159519856),(562,8855419010474404675646),(565,9003105606937009922230),(566,950361788171845811),(567,16242262243),(568,1121529913650503862),(569,15705358563),(570,16242229475),(571,1859759),(572,136355684114605),(575,15705333927),(586,1026923531458674856),(590,133054732320849),(591,9150679562277411766422),(594,8929066406522781909138),(600,136905507012792),(601,1026919682966642856),(602,13825089564),(605,73148609296346945313734833),(606,163354646046384696539016463816118745096239),(607,108203104088588605979025455),(610,6288084295701141292350960977764402),(611,9187573047675984478377),(612,2353044269853599608671035514503206),(613,1080992019110232232),(614,74962293209714411527602344),(615,9150675063626861519022),(617,6774904225824438227951665614864398),(618,4665484109443757495728421985124487),(629,74962366992193155058811015),(631,1117021914365649050),(635,74962330094179965119897772),(636,927841590474031167),(637,1693419988129865753),(639,6863008549519725232191),(642,73146911988722732079726738),(646,1080994218401956012),(660,193522167308361),(661,132506855604330),(664,1035926881885814886),(667,128650914431082),(669,15839207605),(672,1906744597028558015456429025345550),(674,38689094494803559316799526),(680,9150666050926021115950),(691,134156526633132),(692,1675405039931916340),(700,5030636817226819087560973084196926),(702,1089984367172116495),(703,38690090862203210962550840),(704,100953792403979024919380015),(707,599232500034174211926862971030),(710,13355929156955920621615),(722,111225898279992691517685777),(724,9150620988537844391975),(725,233105055793214),(729,14351864145614343323654),(730,12349448363),(731,8966144560948835467414),(732,134156526633141),(733,14315123789751604543522),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(737,75264635363109006095352008),(738,1094502817254269129),(739,2810167),(740,3547451),(741,1058466323049431179),(742,3350793),(743,8855491099955487432747),(744,963832448838975550),(745,3514641),(746,3547409),(747,131953543487662),(748,1080966169043017775),(749,3449113),(750,1094503914618151085),(751,1080977165501472815),(752,3416349),(753,185597739723477308861128753001924842107159880152055855),(754,136904701575337),(755,41210976737399274113476508956268150872),(756,133606770819253),(757,126034796609696959604080660),(758,127243722429311588778786836),(759,990912328437547147),(760,15637872809),(761,38689906390261073732845630),(762,3383599),(765,4722789853673566847002),(767,2596428235151315378489095767769102),(768,828762948495401098),(769,8855473044873370263623),(770,837768498281513018),(771,14499591248083033849922),(772,136353266999374),(773,136351924822074),(774,981884786002575423),(776,337598992569941680229547826355862196568214),(779,3547447),(780,28723642430),(781,12987624833857400586332),(782,3416379),(784,72542411852113613144145968),(785,1585329197550338065),(786,842273747713228968),(787,3187015),(788,111829918476942290041921591),(789,106394622792125096169029724),(790,16711983320),(791,14942313105852063088706),(792,4464634535077439209528),(793,27717009470),(794,1035908187906162790),(795,15052993570294320398402),(798,8966135553199758000274),(799,1080944184179867760),(800,3724368744495445259213762556098501381221564482),(801,126450683027543),(802,981897974504611855),(803,3383631),(806,3481935),(807,3514703),(809,3187027),(811,747788327321254770932340613158),(812,74962256289203559718305848),(813,1116972981198831736),(814,3383639),(816,14630494224),(818,3514711),(820,3383643),(821,3416411),(822,8929061902373466046630),(823,3514715),(824,1053922586415644778),(826,38689574254271261716135983),(829,4169432586702557675537),(830,113261577347153),(832,136355885244595),(833,6789212565475876470904),(834,599232500181689616071511949401),(835,12550619179),(836,16376348884),(837,3449191),(838,12618090910408166268950),(839,36574175471425633317494801),(840,963832448436019247),(841,227057741840443),(842,111230326070540731377614896),(843,1040450275608486038),(844,3383659),(845,2973999),(846,20106946762926914808466907235166257186),(847,3481963),(848,2974031),(850,601711705286010267157182873750),(851,91277699689437103546294314),(852,1558295504352665629),(853,569521333595312034896233693334),(854,9003092074696912765099),(856,69823878784448976383066262),(857,3481969),(858,27918336062),(859,9187573047676252913815),(861,3383667),(862,27717009467),(863,3449203),(869,1117010919316668566),(870,2842959),(872,14698373290),(873,28992077886),(874,614088989689744878776060534919),(875,16712098012),(876,576512435524665403),(877,837771247530205330),(878,1026919683100868776),(879,508957341333971006),(880,960671695881713977011655163933),(881,228707009282110),(882,230906032537662),(883,316949224232528776009641082936),(885,4722789871267766296605),(888,16107561041),(902,503637843795665278203456558679590902759458),(909,508966138500808783),(916,4868288390580594797715380146733118),(925,1121526064889864376),(932,783706608773414958),(934,819735405792378934),(936,837749804301860922),(937,119859250438202),(938,1657386792527921231),(939,927821796849270862),(941,963869287847886934),(943,842274297670369430),(944,15839174835),(945,569521333669112525288623145110),(947,133605831188693),(949,133605831123122),(951,190773858123838),(953,119861331779735),(955,4464634540575400067152),(994,16174743725),(1001,3357667750071486357530),(1016,1080994214576505000),(1017,316946806048807612779791245329),(1023,13577348635934461386769),(1024,1035937327380496551),(1026,599232499111769452597506064552),(1043,1094495120471548102),(1044,38689795660254836148264977),(1045,1504246261309063238),(1046,1504264403250921542),(1047,4908853211601729657425574858440838),(1048,131955757547609),(1049,1080963977804906559),(1050,3383655),(1051,2548015),(1052,2941231),(1053,136354877718617),(1054,136355548889177),(1055,12550594707),(1056,3449209),(1058,128657222615129),(1059,117660227149882),(1060,38690090862203211298308152),(1061,36574175471425634928361497),(1063,13872496542763753201752),(1064,227057741840446),(1065,1026919682966675591),(1066,576512435524599870),(1067,38690090862203211029659704),(1068,38689094629935189986885658),(1069,576512435256164414),(1070,8412526043962652614802),(1071,15637807273),(1072,131956831207505),(1073,2028448957264014187371642338213922),(1074,3481959),(1075,316947410622438425180156444710),(1076,38690090808160015501213752),(1077,14362026012),(1078,1094495670428688586),(1079,1914091969341636678),(1080,1040432681274458250),(1081,1094495120403906699),(1082,3023151),(1083,133603213631658),(1084,131956025983069),(1085,235304079048766),(1086,38689094494807957900247062),(1087,16308986003),(1088,1117010361103884343),(1089,74962256289141986127446044),(1090,1117005965338992655),(1091,1094477525801844870),(1092,118209782169742),(1093,113809789468811),(1094,316949224232551299505336025136),(1095,1040450275608158358),(1096,837771247731761298),(1097,16375980203),(1098,136905506832562),(1099,16242319533),(1100,3514721),(1102,3449143),(1103,2892123),(1104,981886985562701887),(1105,3481903),(1106,102266258841655),(1107,7600864798369482096774),(1109,3383607),(1110,1876188),(1111,3449175),(1112,74961887286771397437276360),(1115,3547439),(1116,125359158419656),(1117,1116992769119412278),(1119,963870387493060671),(1120,14315123807345938333762),(1122,229),(1123,136905506881720),(1124,102816686686381),(1127,102260823253050),(1128,824241204979908742),(1129,102814740168794),(1130,96217603424395),(1131,102816082477195),(1132,113811198787734),(1134,136905506963634),(1136,2892111),(1137,13023824698389683552270),(1138,2842967),(1139,34760011924706101771681818),(1140,136905507012824),(1141,136351656714294),(1142,990912328639307915),(1143,8929260079443331440723),(1145,12550750347),(1146,136354877939814),(1147,16309330130),(1148,1035923583082487942),(1149,16644964481),(1151,16711983288),(1152,1117010367009726510),(1154,136351858475181),(1155,120406858686539),(1156,8634062630277010899082),(1157,134156727574675),(1159,995413179554291858),(1160,8486484158686758821927),(1162,4464634533977390506009),(1164,36574175493943630917476369),(1165,133055739748507),(1168,2028404384168011861222355525255174),(1169,10335928343),(1170,3416435),(1172,968389382498336911),(1173,91277847263391892178780174),(1174,129757674610888),(1175,1121514518809747640),(1176,136355684122804),(1177,32342123337931752686698513),(1181,75264635363083714307678375),(1183,120960977617083),(1184,995415378779332754),(1186,134156123463818),(1187,13208332681418425950255),(1188,128657156038794),(1189,121510666338513),(1192,1089998668676251814),(1194,968391031765778567),(1195,1802357),(1196,13208765036330985783399),(1197,269902968788159846498022473777),(1198,1117027414004408500),(1200,16712040629),(1201,958557),(1202,51513710587401913503921931202173648918),(1206,3416427),(1208,102816753819818),(1209,833262149740863630),(1210,958573),(1213,12282364073),(1214,1802349),(1218,120409074057386),(1222,3246982779830578323470),(1223,4169450597800854544401),(1224,134156727500975),(1226,102816082509967),(1227,1896078671618916402),(1228,3813582614325309221811945441273082303073534018),(1229,113809252540462),(1230,13577871088677286715472),(1232,1089998115900416135),(1233,1094495120404332698),(1234,118211594215559),(1238,120410952851598),(1239,968389382498336903),(1240,153521189446297461233054695446),(1241,16643727388),(1242,113643749955257344492765209),(1243,15369437304),(1244,136354072313945),(1246,1094477526070509718),(1247,16711549097),(1248,118209245298823),(1251,4908912642396202648349303235002568),(1252,968374534997622918),(1255,1094495120471548054),(1256,136901480038566),(1258,1094498968963555482),(1259,136905573990569),(1260,118211594494102),(1261,120410617782426),(1262,1094498968359362743),(1263,576512435524665406),(1265,38689574245281106435366974),(1266,136904768684215),(1267,8634067138824709456076),(1268,1053937981860438159),(1269,14698373298),(1270,810743601982406702),(1271,4722762847470978908182),(1272,2028466291749516060052333485178886),(1273,134702725243050),(1274,16711606448),(1275,1040449725517127830),(1276,828762946549137542),(1278,1657386792527913033),(1279,4722762843622621134918),(1280,8597218685024632193230),(1282,12987084355170590228505),(1283,1035925232752582790),(1284,1998941),(1285,118761685926023),(1286,986383986308145207),(1287,16174743721),(1288,8486475169637500305608),(1289,8486331036855090659496),(1290,13208413754460270772294),(1292,38689094629933541055152150),(1293,112443752355270242096283730),(1294,100617260703910),(1295,136901479940246),(1296,136905506963666),(1297,16712098028),(1298,968376736503939206),(1299,136905507045596),(1300,1103483076057931942),(1302,1089987120784113843),(1303,4169450601101067157521),(1305,120407731691654),(1306,8966104026902922125513),(1307,1040450275608510671),(1308,16644751449),(1309,106390195001528678133465167),(1312,1121521666105204940),(1313,136905573990583),(1314,133603012305043),(1316,828762948696940713),(1317,120960976576539),(1321,14765695187),(1322,1441849),(1323,1540278906819895321),(1324,1666466560019808338),(1325,120960977551547),(1326,136903694680245),(1327,1666430276203339874),(1330,118761685434451),(1331,1035943925054292115),(1332,12549775387),(1335,9187568539678377894089),(1336,1933405),(1337,16175038669),(1338,104579868404601372392775759),(1339,133048558100567),(1341,6775131975356348764950071230414920),(1342,8929215044004330766538),(1343,9187573055373639614631),(1344,893021),(1345,16376488109),(1346,118761684885575),(1347,8377170021389043361204896317169738),(1348,8929206035155875692742),(1351,9187577556774378307793),(1352,133605831139541),(1353,16309256373),(1354,133605830860978),(1355,133605830877365),(1356,8892398117600668303566),(1358,6937420966373282454330931436748870),(1359,4722875441310490812478),(1361,500915750973232424705161973518060919259202),(1362,127557711626329),(1363,1630361895557636173),(1365,8523422704279586791623),(1366,1058466873409224843),(1367,1094503367748239538),(1369,133605830910133),(1374,104575551798932480008347677),(1375,14161502355),(1376,1089988771796639931),(1377,8633918497494803005611),(1378,842269347921715334),(1379,16309387445),(1381,599233709292125307270466224332),(1383,127008090284167),(1384,118761685827719),(1385,8929061901822569136274),(1386,12322888959833657434129),(1387,1666452816124461106),(1388,136904768413877),(1389,15772385453),(1390,16711909557),(1391,13577380161131182161968),(1392,1089973926376145066),(1393,8929291613992276902068),(1395,842273746773524627),(1396,1121523315305275561),(1399,972895730300936330),(1400,819750795531894807),(1401,102816082509963),(1403,9187573048775831920855),(1404,833266548055834670),(1405,133603213631642),(1407,247614002861602096447494873094),(1408,121510666272969),(1409,1026942225639629000),(1410,1094493471136735379),(1411,1121529913046393045),(1412,1094493471136465043),(1414,1661898637552844880),(1416,1089990971155439762),(1417,36574175471424533738758161),(1419,136351656386614),(1420,1058448728715903115),(1421,120410617757883),(1423,133603213394067),(1424,34759975017706604103704602),(1425,133605831155925),(1426,129204830994486),(1427,133603213615274),(1428,842273196279382070),(1430,14765400237),(1431,10334953487),(1433,12550750355),(1434,6125881966531734112003490744246286),(1436,1026941125658214554),(1437,1103514961828012178),(1439,127005807263790),(1441,15975159617400802197518),(1443,75264635363083714307678358),(1444,98416425255046),(1446,8966135548799832473746),(1448,8486470663288824971398),(1449,8523422700980582056135),(1450,1094498968963571890),(1451,1094498968963571893),(1452,69518621698681120282239015),(1453,73450582456316567458594962),(1456,73146875104243433853862034),(1459,1878064824006098994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545681 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x794160c4ab0cf5 0x1eec3db87bf0dee 0x3401982370c73 0x1ffc37b423788ca) (w 0x1acc3dd87b70f7e 0x117c4ef86790066 0x1ca401986048dd3 0x19a435d80b48e53)) (q (w 0x1d4c13786730cba 0x1d3c3df87130f62 0x1ebc3d587b70f7a 0x2d651c80330f72) (w 0xdec13a84f3078d 0x1b8c42d875312da 0x28e412280b513be 0x144c2c040b58a22))) (q (q (w 0x144c3d6426f8c8e 0x9bc33984630706 0xcec0d8426f8dee 0x119436c8439086a) (w 0x143c28b86390066 0x12dc25c869c84eb 0x19ec15681a509ea 0x1c4c30281e5131e)) (q (w 0x1d3c3d987bf0dee 0x1ee43dd87ab0f7a 0x13d62bc83c78066 0x179a2bcc0d30c09) (w 0x13d4069800d0336 0x1a4131827b04ee 0x1a651c815904ea 0x3b4112814d0251)))) (q (q (q (w 0x4bc11b814d81e2 0x28cc569419b8262 0x2c844d087b102b6 0x1ebc3de872f0c72) (w 0x284a11bc0db0066 0x10e408081530a3a 0x11944ef885b01da 0x5640e0819b046e)) (q (w 0x54e034810d1472 0x20920cdc5190e51 0x15fc0e8858d08d2 0x18e4430855f09e6) (w 0x14742d085a302de 0x10e4420896d0202 0x277c37286e310b6 0x98c51c8159078e))) (q (q (w 0x5be0a9827704f6 0x9dc0b784790335 0x28e40ac815304f6 0x7dc0a680b482a7) (w 0x143c034810d0262 0xd9a05ac15902a6 0x143c51c800d0bc6 0x2d40a987c502b2)) (q (w 0x10e44568006801b 0xcc12c89df11f2 0x2e2003c605044a 0x2e62c087ad0c8e) (w 0x29cc2bb85131595 0xcc4ef84390b42 0x3b4288800704de 0x1a40868a39001a))))) (q (q (q (q (w 0x1f140ac81c10a1e 0x15fa003c0b502a6 0x34c085875b12ae 0x15e401989df0872) (w 0x1c131827b04ee 0x1e0ac8a3902a6 0x4c4336816b13e9 0x135c0e2400d84fa)) (q (w 0x14743d6806f06d2 0x19fc33988b70c8e 0x1bdc3108623071e 0x402034c7b90f76) (w 0xcc05ac85b0a3a 0x19b409e800f00d2 0x3440282b703ba 0x1c13e81c102b2))) (q (q (w 0x21140c38544801b 0x77400688470066 0x9f4336813d056e 0xd9a006c159000e) (w 0x1a4c2c040698bae 0xfec23186730c8e 0x145c28c80a50202 0x5640e08069001a)) (q (w 0x1e003800f04fa 0x98431e84ed08fd 0xa8408680f301d6 0x27e2006c21910ee) (w 0x44408680c100b6 0x143412f835706c2 0x291415b85a302d6 0x6743748439025e)))) (q (q (q (w 0x3451c81c1025e 0x241c1b4405b800e 0xf643d683e300de 0x216c01987af0dee) (w 0x118c339865d0c8e 0x97c08080ad021a 0x3402d814f0a3a 0xada02dc0071472)) (q (w 0x10e445686dd165a 0x340e08a130dd2 0x29602d8a39000e 0xdac01c82d50635) (w 0xc07880530952 0x1eb4438882900de 0x1ed437b87bb07b2 0x19cc3238397148a))) (q (q (w 0x216a029c10108c6 0x40402981118066 0x3402d80a50a3a 0x14e51c8417000e) (w 0x1c2441181e50d29 0x168c2af84f30b06 0x10e442086b30b42 0xcc37486e50b56)) (q (w 0x26d202dca390c72 0x1efc3dd898f12ea 0xcc3d786f70e26 0x19dc420885b1472) (w 0x16c28e810108c6 0x1c006805304c6 0x2e437b40539472 0xdfc16d899880b7)))))) (q (q (q (q (q (w 0x1bf437c87010df6 0x19944ef885b069a 0xa642d140a590f6 0x195454e87d90916) (w 0x1f5c3e0836d058e 0x2941c1838d0f9e 0x10fc22082ab048e 0x193c332896d0872)) (q (w 0x277c1a684b50d9e 0x216c428887b0dc6 0x144c02d80330a7e 0x28e4003800d0a22) (w 0x16c034805280b7 0x40408840538382 0x1464287863900b7 0x3451c80530a2e))) (q (q (w 0x138c2394053800e 0x14c13e8148814b 0x6d40cf4007800e 0x14448d827080a7) (w 0x11bc2d082b706ba 0x31402e84cf1262 0x148a028c8c500d2 0x3ac46881550daa)) (q (w 0xa8402a894901e6 0x14410c89bd10ee 0x282437440b9818a 0x2e403480c500ba) (w 0x229a088c1c1000e 0x2404f80a313ee 0x18c05a4149844a 0x31408889a10292)))) (q (q (q (w 0x70400380b900d2 0x1aa444f862a816b 0x982088c9b9087e 0x161c4d08149111e) (w 0x2d41fd83f707ea 0x1c05c8069018a 0x153c34440b58382 0x1b2c1db86110293)) (q (w 0x31423985231522 0x53600380b50382 0x25f20a4c14904b9 0x1aa416480710892) (w 0x4f444786570836 0x1a64344868104c2 0x19fc33988b70cd2 0x4041ec84630066))) (q (q (w 0x14741ce83b70766 0x2e4062814d093e 0x1c600380b50382 0xedc4dc876f0d51) (w 0x182c1fa8033073a 0x2d403883fb1366 0x1c06281c10172 0x2d63b1875e80e3)) (q (w 0x2d820a6c8c504e6 0x1ca413a827b02b6 0x314034814d0a32 0x1c428b84790382) (w 0x145c0a68685000e 0x1c062806900e2 0xe4c39e41538382 0x1cc43a087450e72))))) (q (q (q (q (w 0xe741db86570d52 0x14fc12f83cb027a 0x19a433f88b70066 0x56608084630ce6) (w 0x1bfc3fe87ff0ff1 0x13ac5a8415b8fea 0xc245a8416f876e 0x1aa40ad417b82f6)) (q (w 0x98c33486b31106 0x118c0ac86730cf2 0x182a0acc1010c72 0xe740ac89b30222) (w 0x5340a9816f02f6 0x1a403885190a2e 0x1c600380c50382 0x34a05ac8c50169))) (q (q (w 0x144405a812f0d4a 0x2d628788c50106 0x44612e8a2d0795 0x44413d81670d55) (w 0x14d43b0405d80ba 0x17413b836704ba 0x17605a8513112e 0xedc2398a910291)) (q (w 0x1a9424386888293 0x1b2c1db814904f6 0x143c239805d1522 0x70400380c500e2) (w 0x4ea02ec0710a22 0x9743af821708a6 0x229a038c0c504be 0x27c05188891252)))) (q (q (q (w 0x1c411280050012 0x1a4062827d04ba 0xfb453f4149801e 0x9f4007825f0292) (w 0x1c06281c100ba 0x6dc27b897a800f 0x231415182a1055e 0x794381405d9262)) (q (w 0x1ea0a4c1870b9e 0x85c091407b88d2 0x1edc16086f6829b 0x1eba0a9c0330f76) (w 0x56601981530802 0x2854249801d15fd 0x20540f28700803b 0x5440398a2482cf))) (q (q (w 0x9410b825f00fe 0x462031c0c500c6 0x1062023c15f008e 0x4c40474073800e) (w 0x23e1fd8a6480ff 0x137203fc27b00fd 0x1a6424984db008e 0x22342b186cf106a)) (q (w 0x7ec202823b0b0a 0xabc131829f0e1e 0x4bc0d282b709e6 0xa2c49882dd08d2) (w 0x231414380830f16 0x1e34255878f0f0a 0x24040d040478f22 0x1dfc3af80ad0f02))))))) (q (q (q (q (q (q (w 0x11e457c878d0a32 0x1c3c08019008e 0x1c2023c0070f12 0x1892038c047056a) (w 0x1c415b836704f6 0x11e023805108f2 0x9c28c80b90019 0x143c0414047808e)) (q (w 0x2c4069862500e3 0x30405a800c8233 0x157402a8a670242 0x86443b84730542) (w 0x3602381190a1e 0x174157810f020d 0xadc1b3827b1262 0x43412c4047918a))) (q (q (w 0xb740a382a1035e 0x11c15a81ef03e2 0x3428d800d118a 0x63450e8624808f) (w 0x21dc2398a9503aa 0x1454023851b0432 0x11e039800d801a 0x284a02ec0c504bd)) (q (w 0x5643df40b59492 0x1bc442d41198066 0x7a408185ba828f 0x1edc38986f703ce) (w 0x1efc3dd87b30e9e 0x6c401982b30232 0x70400682451472 0x1eb2081c0470a42)))) (q (q (q (w 0x28a42b341198a42 0x1004085415983a6 0x10043f5415f8eb6 0x7740a9416f9046) (w 0x212c1c0811882a7 0x1edc302818904c6 0x54c1b387130f7e 0x3403f80330f7e)) (q (w 0x158400e4119808e 0xe7c255884f08d2 0x218a00ec531035a 0x158c2b087650f8e) (w 0x215c37384b901ae 0x6940c4826310d2 0xd341c0838b003a 0x210412389df10b6))) (q (q (w 0x60a00ec6e50d16 0xd9a0a9c85b0702 0x7413b813502b2 0x3403f811902a6) (w 0x76081804707be 0x743dd8033028d 0x76023851b001a 0x154c3d8843914e9)) (q (w 0x157c33481eb0b3a 0x118c3bb84f30ce6 0x1eb425583810e36 0xcc3df87b70f72) (w 0xe4c3eb411988e6 0x21041238a9f0f82 0x46429f86e502a6 0x11c28d801d0a42))))) (q (q (q (q (w 0x1eea00ec00d0206 0x34290801d00b6 0x256438f401d808e 0x12ac06283f70e46) (w 0x1b94345840f07f6 0x103c389883b0066 0x11c081851b003a 0x110c163405b801a)) (q (w 0x103450d88550d8e 0x1c941ce838f0812 0x3141fa87090e8a 0x249440787cd07f6) (w 0x1efc23480330dc6 0x16c40c8825103e 0x11c081851b001a 0x2a043aa405b803a))) (q (q (w 0x226435986090c56 0x1c4c019887b0b56 0x4662558521081e 0xc4442e817d0db9) (w 0x95c17b81890b8a 0x209c47b83f504a6 0x2a5c1db8b55041e 0x1bac3a24147960a)) (q (w 0x1efc3ef87fd0702 0x113a08cc5210232 0x39421f8399113e 0x20ec0a3811882a7) (w 0x11cc006805b0a42 0xfec02381030a36 0x3600e883d003a 0x360068515008d)))) (q (q (q (w 0x18dc16a832113fd 0x158c2b084a70b82 0x94425484b9096e 0xa7c1c0871b0c62) (w 0x24043bf878f04c6 0x1d1c3be878d0f16 0x6940db87910f0a 0xa2c00384f3056e)) (q (w 0x11bc028893105ba 0x3428e85170106 0x1e441b88018803b 0x98c05c80071472) (w 0x168c464855f0872 0x154198819f128a 0x7410c88770542 0x147c039800d0a2e))) (q (q (w 0x360068511001a 0x39a00ec18d02c9 0x10fc225404786f6 0xa8c0c8826680a3) (w 0xb9c19982d280b7 0xa8410b812080e7 0x3ac31f40b98546 0x10e450c40e781de)) (q (w 0x40e21b8435073a 0x155a08ccb0d0a5d 0xe9400a41478766 0x56621f873c802b) (w 0x81a05ccaf30171 0x1bfa0bdc009067e 0x2842ae41418282 0x2fc2db417d813e)))))) (q (q (q (q (q (w 0x25541e189ae8307 0x3c4445419b800a 0x6be0ca82a48343 0x81a0a3c56f028d) (w 0x10c207bc00901ee 0x3c42f741b18672 0x6c60d889e683cf 0x592103c33d01ed)) (q (w 0x2f4584422583ea 0x8ee1978114846f 0x209a128c0f11559 0xbbc568425796a6) (w 0xf441ed855884b3 0x29c0fe85ea84cf 0x9be03c811483fb 0x30c5a442758186))) (q (q (w 0x1bc0ae84608533 0x278a0aec01f0706 0x51414742ab873a 0xeec10f428f803e) (w 0xb0604d86da8567 0x154a173c62d0b85 0xaca177c58f0936 0x164c2a985550502)) (q (w 0xbbc1f842f79486 0xc2600f8a8685df 0xc463e883810ff1 0xcc4f18abd0e7d) (w 0x3145a6431b803e 0xc6a197c23707ea 0x7c01986e30cd6 0x207c502871e8637)))) (q (q (q (w 0x7c43d89e31132 0x7c4dc89de8663 0x21ec44c862a8673 0x1f443548732869b) (w 0x2d3404d855c86c3 0xb24580436d87ea 0x1d544ad852e86e3 0xe0436f84ab080e)) (q (w 0x1cc43a0873d0606 0x2af41b087450e72 0x21ec33986af0cde 0xc0e00f803310a2) (w 0xdfe2398a910d11 0xcbe1f884a1065d 0xa1c19783d10d11 0x16b440d437f86fe))) (q (q (w 0xacc2a9438b903e 0xace28f84731322 0x1ff43cd84fb0e31 0x1b3c33783610636) (w 0x7c019885110f6 0xe5e2d787de8637 0xe7e266885f0a79 0x7d41e3c5af0215)) (q (w 0x24b418d839f03ee 0xdb41ce83710872 0x166c243855f0686 0xc6e143837f0ae2) (w 0x145405880c50d49 0xc6e18d837f090e 0xd82197c32f1421 0xd8600f80330ede))))) (q (q (q (q (w 0xe741b083310671 0xcc21c88fb065e 0xc6e1b8831b050e 0xa1c146c5af0519) (w 0xcc62d787fc865f 0xc0a19cc1f50a79 0x21d432b430391f6 0x1e6c3fa814502b6)) (q (w 0xf4422483470606 0xdc428b8a11073a 0x134401984390a1e 0xa1c18d851b0832) (w 0x143c47d4303803e 0x7c18d8303001a 0xb4c1e883f08607 0x11cc1ae84c10936))) (q (q (w 0xa040848a831446 0x18b42c789d705ee 0xa1c181856b118e 0xc0e28483388213) (w 0x4241ea83710835 0x11cc35b8b468637 0x16e4159851f04fa 0x1a22159c56b001e)) (q (w 0xc6c2b5833987aa 0x51437a41098212 0xc9c0ae431b8e02 0x8540c686dc86c3) (w 0xf2e0df87be86ff 0x113c01f806d01d1 0x191c33483690842 0xc9c1c184610ce6)))) (q (q (q (w 0xdfc150406d803e 0x221c15040e98546 0x55406389bc86ff 0xfb60ca8120818f) (w 0x10061e883d51421 0x101640a81450f49 0x1ee423982ab0aa5 0x147c45283ca8557)) (q (w 0x182c51d43cb8f26 0x229433985150f76 0xe7421089e30cd2 0x10e41e584011162) (w 0x1eb43d887b9064e 0x4243df85af0f26 0xbda1e5c01f06e2 0xf6217bc58f0932))) (q (q (w 0x229415582f707f6 0x1ec421c82b30832 0x1eec2d8856b0f5a 0xf2c00f8109001e) (w 0x69a155c1090f26 0x1eec25587bb0bb2 0x10e428d84190a1e 0x145c3db87bf0f5a)) (q (w 0xace155801f0212 0x15ac1b8833905cd 0xaac1598471001e 0xace00f86e48557) (w 0xe64339841b0611 0x7c1a642f7864e 0xd3600f86588613 0x1454184c8fb0611)))))))) (q (q (q (q (q (q (q (w 0xe4410543cb8872 0x18cc33943d98ace 0x144421c8308882f 0x7dc0fa84948613) (w 0x11241ac835d073e 0x11cc20085231566 0xf2c184839f918a 0x167a184c3710556)) (q (w 0x13b4271829f0a9a 0x110600f88588797 0x1f6c38a8b130df5 0x112e3ef87970fae) (w 0x7c315810111c5 0x245437a445391f6 0x1bc44286ed0202 0xfdc16a844b08a6))) (q (q (w 0x106c50884ef021a 0x1a242af844b8a1e 0x641e58a9106e2 0x10e418485170a36) (w 0x1e82184c01f0556 0x7dc1124453891a 0xa7c0e782b6844b 0x106c508854f004a)) (q (w 0x11dc1ec8a9106e2 0xaac184851f0a2a 0x11e6158878a88cb 0x20cc2b782f70f46) (w 0xdc41cf851107b2 0x10e4232860d09f2 0x1e4217bc2ab0612 0x1de42a8870f04da)))) (q (q (q (w 0x1a241b8855f0896 0x146c28783cb1522 0xaac21c82f70a2e 0xbde0b880408557) (w 0x1a2417383d105dd 0x23141ae8a4106e2 0xaac2b5800f0b3e 0x2bec02a88768557)) (q (w 0x1efc2d7800c80ab 0xbbe08482ab003e 0x144428a8371073d 0xaac177800d11f6) (w 0x145c0134309803e 0x86414f81970a1e 0x9e15582ef0612 0xe6c06380550249))) (q (q (w 0x1562b581bd0776 0xc54463877304b9 0x6f402a84730bba 0x1562b5839b0432) (w 0x147c35b851b08e5 0x16c40038419168e 0x15413e800f0f76 0x42415580270ad6)) (q (w 0x10044e34027803e 0x212202ac0271422 0x7c1f040c7803e 0x6f600f84628213) (w 0x188a155c01f08bd 0x7c21242ef803e 0xc5600f84228613 0x11821cdc01f0841))))) (q (q (q (q (w 0x7c22e439f803e 0xf8600f83e48797 0xf8a1f2c01f07cd 0x7c21343e3803e) (w 0xda600f836887cf 0x277a1b5c01f06d5 0x7c4254421803e 0x109600f887c8847)) (q (w 0x16aa213c01f10ad 0x7c53d444b803e 0x117e00f85fa88bb 0x1902182c01f0609) (w 0x7c00c4461803e 0x118e00f8a2e8033 0x1312232c01f10b5 0x7c55e447f803e))) (q (q (w 0x124e00f88668917 0x18c224dc01f0be5 0x7c34744b7803e 0x131600f89188973) (w 0x134a266c01f10a9 0x7c2a044cf803e 0x106600f841889a7 0x68a26bc01f0cf5)) (q (w 0x7c33a41a3803e 0x13ae00f86ea89c7 0x6a2276c01f0a89 0x7c10441a9803e) (w 0x13be00f861a8413 0xe4a27ac01f0c55 0x7c0034393803e 0x13de00f87f2800f)))) (q (q (q (w 0x32228c01f08a1 0x7c08c400d803e 0x13e600f8a9e8233 0x208200fc01f0205) (w 0xb2081c5b1001e 0x51414b403b8076 0x15062b689d6852f 0x151615b828115c1)) (q (w 0x1514140818d0eb5 0x722a8c2b7137e 0x26fc2a28281118a 0x103431b401d856e) (w 0x61c26945598812 0x28a42c94561864e 0xbd4253456384f2 0x14b217ac4c315d2))) (q (q (w 0x19cc357839f069e 0xe3c044434f870e 0xe1e470839e8113 0x12da2b6c0ef1631) (w 0xe043ee4577871e 0x15fe0c3845e8af3 0x40e2d781031049 0x47a2c0c6cd06d1)) (q (w 0x97c12e8151042e 0x53e0a782f4823f 0x8be1bc8519045d 0xbd635b8af7118d) (w 0x20622c3c3a50881 0xd541a0459b85b6 0x16764b88ae08683 0xf9a2d5c51908e5)))))) (q (q (q (q (q (w 0x16407b43e78752 0x81426440f7833e 0x11ca264c5a7028a 0x28042c745ad8932) (w 0x2402c85048b77 0x3de07b819c8a0b 0xc5202dc0ef00b5 0x1acc225419d874a)) (q (w 0xf9633283e48b87 0x10da2e2cb670d69 0x27a411d45dd8676 0x10e436b423b833e) (w 0x179e34f844a8bc7 0x17422a0cb230a81 0x147c45f86d70872 0x1bf42af85768ba3))) (q (q (w 0x1e644408a3907b2 0x145c29285d10fde 0x22dc30b89648aef 0x1ae456f839e8ba3) (w 0x7941c785d10cfe 0x3cc08a80ad0dfa 0x10fc39a45d18b62 0x17ae1c785b1073e)) (q (w 0x1f8437e85b1082e 0x51445f80010ba2 0x105e03287810f32 0x17fc0b48307006d) (w 0x17f42e9838f0112 0xde2d881e50392 0xf2401b85cd0c6d 0xe7c0098307019e)))) (q (q (q (w 0xd3c04482ef0bfe 0x1f0c3f185b1071e 0x17d42fe88990ba6 0x51437e81e50392) (w 0xf240d940138f02 0xe7c0438169060e 0x22417785ff0a5a 0x174c2d8838f069e)) (q (w 0x17d435785fd1132 0x93c11581e50392 0x17e444e8013049a 0x105c37e81e50392) (w 0x1f0c3ac87e3028a 0x4e3c088bf0f32 0x1fbc49884f30989 0xf5c1868414806f))) (q (q (w 0xdc2f2859112a2 0x2b84259816b02ea 0x1bf438b81dd0bae 0x15dc29287e5056e) (w 0x4e00080130fce 0xe7a044c0a30445 0x12e437e40cf871e 0x98c2bb87e702d3)) (q (w 0x14ea0d9c7ef0e2e 0x1bf401b84c509e6 0x1c5c00981b30fde 0x167201bc7810d22) (w 0x6ce0da81bb1446 0x168c115c4390999 0x15ac1b882e6860f 0x1b441fd85770dae))))) (q (q (q (q (w 0x13cc0db84630a8a 0x6cc2d8838f060e 0xa0c140875b0dfa 0x14940008691006e) (w 0x4e0098781117e 0xc2201bc3810379 0x27ac3f041b3887e 0x2b7c0674307887e)) (q (w 0x220401e430d871e 0x8fc2ba83070fde 0x1c5c39a85670abe 0x14940f881ef0eb6) (w 0xab62af82ac807b 0x98c2a887ef07b2 0x1bf438b8525056e 0x1e64009853f007a))) (q (q (w 0x24cc3f043078002 0x148406d80f30f9e 0x108c3f781cd01d2 0x1bf41c782b704c6) (w 0x1e6401e87350e2e 0x15dc3f387e90fca 0xf600080130fda 0x5a21a7c5e30999)) (q (w 0xd3c3f787171102 0xd3e1c781698b62 0x1bf220bc51b0025 0xc1c30c88990bd6) (w 0x3cc3f087ed0b62 0x1bf2231c001082e 0x15dc01e87e7069e 0x105c3cc84630a7e)))) (q (q (q (w 0x15dc0b487e6869f 0x15d425941698f32 0x28e42b3801d039a 0x14943f2816908ca) (w 0xe3c151818d082e 0x41a785b10dfa 0xc1c01e40138026 0x592009c4170026)) (q (w 0x159c11f828b039a 0x4d4022403d831a 0x5964f9859e808b 0x1faa0b4c64f0c31) (w 0xaca183c0130a2a 0x1fb43f484bf0d16 0x6a403786fc869f 0x1f9c28987cf03ba))) (q (q (w 0x8ac52d41a98a22 0xc7419383650fc2 0x6a429e84f309b6 0x11a428987cf0002) (w 0x1fb40a287e90926 0x14443f3834f0952 0x112c34f87990f02 0x22fc00987eb0a1e)) (q (w 0x1b443f041a9860e 0xa3c1b4817f064e 0x6a41bd86fd00de 0x1fa43e786190c9e) (w 0x144428785130fce 0x4c3f587990002 0x6a61838781117e 0x1fac00785af0fdd))))))) (q (q (q (q (q (q (w 0x109a0d4c1a90026 0x28e42d7842112c6 0xadc1318515117e 0x3c3f7875b03ee) (w 0x1f12115c0130fd6 0x1fac0078307920a 0x242c48740138026 0xd3e15085a10aae)) (q (w 0x4c11582150ae2 0xa22000c0010352 0x4e150855d02fa 0xf4421580a1077d) (w 0x4d4287805e8353 0x5242ec422b842a 0x88a0a4c1c90396 0x6ca144c3b9076e))) (q (q (w 0xcc23241b381ca 0x54407380b886cb 0x105e47d800c8173 0xa2a05cc0b9143e) (w 0x39c0d74235846a 0x2e405d80c10c7e 0x2e20d7c0b904a6 0xa8a05cc1af0c02)) (q (w 0x2e40ca800301ce 0x6be2f384e08173 0x117a231c1990545 0x9b4384445f840a) (w 0x171c17d44c58dda 0x61c27644db87c2 0x1ef22a8c7bd103a 0x2afc48445778d7a)))) (q (q (q (w 0x23ca07ac00901ea 0xe0421141998332 0x1f5c00a87ce8847 0x563e887dd0fb2) (w 0x22bc21082e107c5 0x3040a642e18566 0xd7e1af87f6829b 0x1ec3c145c78ff6)) (q (w 0x1e3c3c0878b0f12 0x1fe403d88148b9b 0x40c2d887eb1036 0x3c05681fb000e) (w 0x1ee06283fb0432 0xb5e16b85f10995 0xb5c1bc80590545 0x6e400780ef00ea))) (q (q (w 0x14842e6807b0b2e 0x94c0fd8219015a 0x1ee062814d0006 0x279447f85f100b5) (w 0x1ec1fd814d04a6 0x16c0a6407b8a3a 0x3c56285228373 0xc0dc814f01de)) (q (w 0x31410c846f029a 0x165203dc07b029f 0x121c1688483082a 0x314129807b059a) (w 0x15241d285c680f7 0x3bc231807a8373 0x23fc0a7407b829a 0x81c077817b04a6))))) (q (q (q (q (w 0x53403d8219018a 0x5361e983c280f7 0x42c57c85af000d 0x31a0a7c27b04ee) (w 0x9f40c440c78b5e 0x5ac17b866c82f7 0xf2c4708ad4840f 0xb36007839684a7)) (q (w 0xf8216bc38506d5 0xe9a1c2c403016e 0x7c40f7846f808a 0x6a423b85528907) (w 0x9436b856b01d2 0x91415b801d137e 0xcc3d687d50906 0x147c1a640e98a36))) (q (q (w 0x1c5407487df04da 0x27b2074c5210a2a 0x7d40fb805f042a 0x297425d8596842b) (w 0x1e4401282b7118e 0xfec201840f117e 0xcc3bd870f0f0e 0x1aec52f805e8907)) (q (w 0x1e2433981b508d2 0x1474177855f15c2 0x3c3c68391008a 0x1e3c019877b0f16) (w 0x2b8411282dc8977 0x165428985d68b2b 0x120c37987870976 0xcc3bd8025056e)))) (q (q (q (w 0x135c25587908977 0x14743c687890082 0xadc0ee84bb042a 0xcc3bd86f3004a) (w 0xab41c844bb8906 0xcc3bd82150f1a 0xc9419680f8842b 0x1e0c21f804b0556)) (q (w 0xadc01780db01e6 0x1d1c2d3826d042a 0x1bcc38787850efa 0xcc3bd878b0e56) (w 0x12e12282b10906 0x354239839d1441 0x1e4436b84390a3a 0x405b84830096))) (q (q (w 0x91438785190976 0xbc2da404b8562 0x183450686d101ee 0x2dc025878f00a2) (w 0x146424184bb0002 0x1dec3bf870f0e56 0xcc12282b101d2 0x252c117404b8b4e)) (q (w 0x281c01580f30b46 0x1d7c12f81150376 0x85c03d85731336 0x27d405a85190722) (w 0x3428e827d001e 0x1dfc019877b0b4e 0x1a028c04b0ef2 0x14c15140d58b4e)))))) (q (q (q (q (q (w 0xcc3c980e9856e 0x1e5c01785190012 0x35402580330f26 0x1acc3ff40f780a2) (w 0x84417a86790f52 0x175c11187a108e6 0x144c150851d0f4a 0x146406486f50f3e)) (q (w 0xbc3a6888b056e 0x1e6a064c0330f26 0x32421c843f03ce 0x1e5c07b872d0e9a) (w 0x326025805101aa 0x324001851901d1 0x1e5c0198793005e 0xbe02880d50096))) (q (q (w 0x12b44d789f10f31 0x1acc18a852f073a 0x19e419683250cd2 0x79410887d30ce6) (w 0x14743d287a1063e 0x169c28c87a30a26 0x4437a874b0f3a 0x4343cd872d087e)) (q (w 0xbc06d8b2901e6 0x14406a87930f2e 0x45a008c04b0066 0x42017c0110096) (w 0x2b9c3ab404b8a42 0xc52064c07703b2 0xe9c33781bb14e2 0x5408389730d86)))) (q (q (q (w 0x7ec14e820d074a 0x5444de82610fba 0x3cc07587d10eae 0x47c064811501b6) (w 0x18c3e7851b0a3e 0xbc00880330f5a 0x1eb400888d70096 0x3200ac0330096)) (q (w 0x3bc2d382a500f6 0x1d5c01987ad032a 0xbc00a80c10176 0x1a0a008c04b0022) (w 0x2d1c0a5823f0312 0x9f42bd825f04ba 0x5ec0064015801a 0x24ec2ba83a6805f))) (q (q (w 0xbc006827d0296 0xc5c28f84ca805f 0x21742b1823f0b22 0x26c13e88ff03e2) (w 0xbc15b800d13a2 0x148400a800d04fa 0xbe2b58390802b 0x4400a80070031)) (q (w 0x12e2d887da802b 0x11cc17a85410829 0xc5c26181330a32 0x52031c4b1118e) (w 0x18c33640bb8b62 0x18e13d813104be 0x1f6c031816b056d 0x5447d827b0176))))) (q (q (q (q (w 0x2ee47d801480c7 0x1a4402804113e9 0x18c3ed85210a3a 0x542d880bb04fa) (w 0x9f40c4846e80c7 0x2ee2d7870880d3 0x1a060c51300c5 0x4400c80c1059a)) (q (w 0x18e031851500c6 0x9dc04185170169 0x1a2041c367041a 0x14842d8800d039a) (w 0x1a603180b90a36 0x8c2d1873b045d 0x200447c81bb0276 0x1ec12f875f02d6))) (q (q (w 0x16c43ed851d016a 0x5447d827d13ea 0x5603188c500d2 0x52011c07b04bd) (w 0x144c1cb4063801e 0x5600a8063001a 0x2bec009842b004d 0x1dac4ee85090b46)) (q (w 0x2fc1fc40638432 0x2b82034c2ed0776 0x15cc16740bf826a 0x8c12d40c18596) (w 0xb2c1d88b388047 0x35641f81148193 0x62074c485055d 0x1454115405180a2)))) (q (q (q (w 0x3e615886a681ef 0x53a067c5b1019d 0xb44060410784fa 0xde2d880368183) (w 0x4208bc9330021 0x23b40d8411f931a 0x32616880c88267 0x462027c04f0021)) (q (w 0xa9c0fe41198b62 0x5461658400829f 0x14120bdc0330ac1 0x28c1fa41b180ae) (w 0x4e133801283b3 0xa3a01ec1970079 0x9940a741e78562 0x76604d81d8829f))) (q (q (w 0x742021c2790085 0x16c427c41d18716 0x3b4178812483fb 0xedc43985b707f2) (w 0x84648288c8841b 0x85626f869b0395 0x3210bc0070831 0x6cc3a242198b5e)) (q (w 0x1c220d9c6490cd6 0x221419385af08a2 0xc9c2d783630366 0x41e08382b68367) (w 0x94a115c5150a12 0x3c444487ef1472 0x10e422380610092 0x144440c812f0b46))))))))) (q (q (q (q (q (q (q (q (w 0x143c40f81b30ffa 0x1efc40885150f22 0x543848383001a 0x1454083822b06ce) (w 0x2d427987608093 0x25b441284690b1a 0x71c08585f7152e 0x77415a81f503ee)) (q (w 0x541b188850092 0xcbc3c888190b4e 0x11cc40f800d0f7e 0x3628885150a1e) (w 0x34c139847300c5 0x42a024c01506c6 0x34058804900e2 0x86420b85110a2a))) (q (q (w 0x1262c08308801b 0x81a030c8c50929 0x18e098800d04fa 0x96a038c27f0019) (w 0x15ec4db86830016 0x18a005c00d04fa 0x2684417406380e2 0x6240dd8a230222)) (q (w 0x97400a8363026a 0x2c6006827d018a 0x6ec00c8a230121 0x3413e81350312) (w 0x1fa048c1dd0b4e 0x9f40388473098e 0x1bc38240b5801a 0x31600a80b90032)))) (q (q (q (w 0x9f40a5805d0169 0x11422d405d801a 0x640c4851b00ba 0x3413e801500de) (w 0x1762d38705018a 0x97c18b82f50829 0x11cc46384b11646 0x2c038807f0296)) (q (w 0x15ec4db81890a36 0x27d2038c00d04fa 0x1fe006800b00c6 0xf2c060843914f9) (w 0x2c40bd88310ff2 0xda428b831d0a6e 0x288c3278899100a 0x4043f881dd0bfa))) (q (q (w 0x1fc09782b70122 0x541b180710032 0x169c006827d0af6 0x1c62d887bb00ba) (w 0x39419381010091 0xb3c29b87f910f2 0x297402183170a2e 0x1c4098857515b2)) (q (w 0x15ec4db801506c6 0x1eec02e800d04fa 0xfe441840498b62 0x10e448d82d50796) (w 0x21dc2d1836b00f6 0x4ec0dd867d1192 0x226404180610966 0x5ac0e485fd0c9e))))) (q (q (q (q (w 0xadc09e801903ba 0x17402480230172 0x15ec4db801506c6 0x16c42d3800d04fa) (w 0x1762d887408093 0x147c02140498092 0x32021c00d0262 0x10c005407193ea)) (q (w 0x18c006827d0312 0x10e024821700e2 0x5ac2bd89b700b5 0x34038827d0046) (w 0x1c3a4405b8086 0x2ccc024815500b6 0x26dc0e980830966 0x9f4011816b0af6))) (q (q (w 0x1e0218071001a 0x8cc0cc842d0681 0x6ec2d180070a46 0x12cc00582a310ee) (w 0x8c0b581d30106 0x541b180710086 0x3413e857b136e 0x23ba003c00d001e)) (q (w 0x2e2e289250372 0xada006c26d084d 0x12e200ac5a3133a 0x1a841b4402384da) (w 0x12613684228087 0xf8a02dc2db0211 0x1c633280639472 0x203dc6030fb5)))) (q (q (q (w 0x2dc38e407f800e 0x20e02d83e30f42 0x1572048c3810f75 0x10cc5a48099024a) (w 0xedc505833f07ea 0xaec23040b190da 0x205205ac82b0692 0x2aba05cc7db0412)) (q (w 0x1a610d83bb00d2 0xc7419382331039 0x31619383688183 0x34e49289570c51) (w 0xe942c38a690b89 0x9b4003872c820f 0x1a34472848a8213 0x268c013410b874a))) (q (q (w 0x12d421f81408223 0x1c2a09dc42108ca 0x3f404341098212 0xe3c2e98899019e) (w 0x506235859281fb 0x1eda0a5c0b30239 0x1e8a0aac7b908d2 0x255c0a7417b875e)) (q (w 0x1d0c0f685c10872 0xe3c067852d03d2 0x1abc35a89fd0e0e 0x1ef42bb80330ce6) (w 0x1e9c4108723102e 0x202c3b887cb0206 0x1a220a7c1a5017e 0x28c44882a30856)))))) (q (q (q (q (q (w 0x15ac51088dd07a2 0x13cc482814f0dae 0x53e0db8509014a 0x154c1e8842b0891) (w 0x61c07c41b38b42 0x1b7417b89be8373 0x74e2b5834f164e 0xfc1d283a905c9)) (q (w 0x20ac227839b002e 0xc9c3238669018a 0xd4c1ac8430807f 0x7a618583b7072a) (w 0x14ba0f6c38308c9 0x2c35a42078b86 0x8262d785368017 0x85e1ac835d0a79))) (q (q (w 0x86606180bd0cb5 0x83407680f316b5 0xa8c5a6420d8b6e 0x191c415422b876e) (w 0x3c409242538ce6 0x8344ed80c3017a 0x106212dc481076e 0xc4040425d883e)) (q (w 0xca407187d28063 0x1b439f40818022 0x1b639387310dde 0x1ef2071c0d103d9) (w 0x1e3a12fc0330542 0x1c3d3803d0562 0xcc3de8525101a 0xcc3de82a304be)))) (q (q (q (w 0x7740b0867884bf 0x1f4c15b80cf0182 0x1d0c38387fb087e 0x1c2ce80f30202) (w 0x149400883630b4e 0xcc3de829d01b6 0x65c14f40c184be 0x1c1c3fd8117103a)) (q (w 0xac43c780f30e86 0x36c06080070f4e 0x30601987bd04be 0x20820b0c0b7009d) (w 0x1e9a060c0c10a2a 0x3043c782b1000e 0x1c8c07187068183 0x92412781030182))) (q (q (w 0x30408182b3113a 0x5140fd80070f4e 0x144428988170fba 0x38e00387a70f1e) (w 0x8f412fc5d7056d 0x98607180070446 0x1c1c0f28687038d 0x19408186d3116e)) (q (w 0x984075809b022a 0x1e3c06080e31042 0x9860a2881681c7 0x186444c80cf0e0d) (w 0x27ac3fd42678182 0x40c1338743087e 0x144c133c82101c6 0x10e4054881c84e7))))) (q (q (q (q (w 0x15f424e839f018a 0x186432788990fba 0x1e3c06087fb04e6 0x38c150426784ce) (w 0x38e081826701e6 0x20843838a7705dd 0x30430c88990a26 0x2072133c7dd0206)) (q (w 0xaf2139c7dd0a32 0x15fc21083c50406 0x13ac3548389071a 0x1d0c38380e5087e) (w 0x19bc00387a71016 0x1fec13980c10c32 0x38c3de878f04ce 0x127427542038206))) (q (q (w 0x40c10183630e86 0x80e07187bd0ff6 0x10d43f6810d07ed 0xfec53b843905aa) (w 0x7b4266836b063a 0x1c1c24e857d08a2 0xd8c06086190c9e 0x80e10181030f1e)) (q (w 0x99e10185190fb9 0x40c28e82610aa1 0x1c3d380c103ca 0x984289882084c3) (w 0x1f74071878f04ce 0xda2071c7070406 0x10cc18e8439070e 0x146c0714203886e)))) (q (q (q (w 0x10e40a785a284c3 0x624383838f099a 0x7340038045035a 0x304410848901c6) (w 0x10820a7c52504c2 0x145407141ad887e 0x205c081814e84c3 0x10820a7c2611042)) (q (w 0x147c0a742678872 0x25f43aa414f81c6 0x10e431986af01ae 0x147c08180c1099a) (w 0x1f72060c14f01c6 0x30607180c10a42 0x30606082611041 0x145429085791041))) (q (q (w 0xf62060c0c101c6 0x5a422a40d7800e 0x10ec21e88c081c7 0x53e1da80c08207) (w 0x1c820b4cb550181 0x16bc2d88725001e 0x117c52585c484c3 0x16c41034273840a)) (q (w 0x1abc339830c840f 0x19a40ce871884ef 0x304067867301e6 0x26520cec0db0dda) (w 0xb241794279821e 0x4a42d1802d0a1a 0x18414e817d0026 0x27ba009c1151566))))))) (q (q (q (q (q (q (w 0x4c05684b70b36 0x23ec51c8101069a 0x5dc13c81db032a 0x1842af856b02da) (w 0xadc13180010ace 0x2acc28a85210a36 0x4e003851f08ee 0x5b636b81a91441)) (q (w 0x5de0d4854f0b41 0x634151816d1209 0xadc00384770026 0x2c9c2b886ac8027) (w 0x7cc0f881ef00c2 0x146c2b340138026 0x73c4f9416d83e6 0x5b60f8806102da))) (q (q (w 0x16740cb85150469 0x1c0b682b7003a 0x63405f401d8026 0x4e0038013003a) (w 0xf2a00ec5b10f49 0x185444c82610806 0x1334003801d0496 0x5b414b886082db)) (q (w 0x5b405b826082db 0x1941b7800b003a 0x4402881150a3a 0x229c060800706c6) (w 0x7ec002883f0072 0x409782a1094a 0x157c44b819102fe 0x162c2c48439118a)))) (q (q (q (w 0xadc13181351262 0x168c1ed8ac1036a 0x2fc0c98893036e 0x1de2005c013000e) (w 0x1bd43cb879b06c2 0x11340ce40398f46 0x30426688330c1a 0x14608080010072)) (q (w 0x9842d8844d0ff1 0x3cc0808051003a 0x225c06080130002 0x168c00584390326) (w 0x14600380bf036e 0x16c420188e70ff1 0x19941c2416d84c2 0x41c30c87190f36))) (q (q (w 0xd6411782d502da 0x4408780f30892 0x2c06d805106c6 0x157c44b80010182) (w 0x224c2d183db0872 0x2e00380bf036e 0x224c0da856b0415 0x1fc41054051800e)) (q (w 0x4bc00385a30dae 0xe408b8478817f 0xdd4306836300da 0xd5427884210022) (w 0x28e447d86d10892 0x288c21c856f0a9a 0x1f140dd80bf0b3e 0x4c1438007056e))))) (q (q (q (q (w 0x14414f82a301b6 0x128c01d406d8016 0x4341b881250942 0x4bc36880ef021e) (w 0x2a0c23982a31666 0xa1436b856b1442 0xa8c14f817700da 0x4d4097800b00a2)) (q (w 0x139c0e9400b800e 0x288c2b38471076a 0x2c46280070ad6 0x25c055403b801e) (w 0xa04121406d87ba 0x5d41ea8598812f 0x18434489bf02e2 0xa844f5806d012e))) (q (q (w 0x166458d833880db 0x26fc0b8817509d2 0x1c0308ae10112 0x25e00785670b3e) (w 0x4c411e87f1056d 0x3c2cf806d012e 0x25e2ee88a680db 0x67c04b837102c5)) (q (w 0x22414e80050012 0x48204bc3db1676 0xdc428b851909aa 0x15b4075810f021a) (w 0x25c150805f13d6 0x5c40ba816b02e6 0x15d40308ae1137e 0x2c009800700da)))) (q (q (q (w 0x16c43fc406d8076 0x2c272805e812f 0x2b7457085a30026 0x2ae01d800700da) (w 0x2ac59d80090645 0x16842d18add15c2 0x4c003803b00da 0x13944f9403b8016)) (q (w 0x1c2d085a315c6 0x25c4272856680db 0x97c00582410a76 0x1d41bf40ab8026) (w 0xd6c1bc8079021e 0x1464145850d06ae 0x28e4133800b0b46 0x1e601d80ab11f6))) (q (q (w 0xe3c0a284c50499 0xaaa055c007063e 0x185c33980ab10f2 0xf8443086670cba) (w 0x28e403c82d513de 0xec009801911f6 0x67a03cc0070002 0x1b4400f833b067a)) (q (w 0x28e4005807901e6 0x401d801311f6 0x28c2ee401f800e 0x684137819f0246) (w 0x1e607989eb0da2 0x2ae39080b70f49 0x1c9437687ff0e39 0x1e843ff86f4817f)))))) (q (q (q (q (q (w 0x170c05f80b70f52 0x6447d801f0156 0x1c000803b0026 0x7c0808464803f) (w 0x7e01d88fb1472 0x41e3c482b10f41 0x41c0278ad515e1 0xe0433983750c8e)) (q (w 0x7c0088833006e 0x28e400980070002 0x2bc4027401f8076 0xdd408f838300de) (w 0x1c008810705b6 0x13c1308464809f 0x1c000803b1472 0x6b438c411f8026))) (q (q (w 0x47c1c1871500f2 0x2c376870b04c2 0x401d8a39009e 0x47e00380ad0026) (w 0x1e5c03c81ad0f35 0x1c396800b0706 0x23ac37a84650026 0x28e4027811f016e)) (q (w 0x2b400980010076 0x2b54262411f800e 0x198c30b864d049a 0x51416d83e10cce) (w 0x9b428987de825f 0xaac4b1858282c7 0x1b3c28983970fbe 0x93430a88ab1132)))) (q (q (q (w 0x640a2812f02c6 0xec51c801f009e 0x47c00980070002 0x144c0f687d682c7) (w 0x13c0b188f50e02 0x401d8a39003e 0x1c520b1c013000e 0x1c7408f812f0a26)) (q (w 0x7c027801902c6 0x1c000803b1472 0xe0c4f7404f8026 0x144c3cb412f85b6) (w 0x23ac3d086f5025e 0x28e400f811f009e 0x7e003803b0002 0x13e00387970a3a))) (q (q (w 0x133c3408b1b0f35 0x145c288805f0ace 0x6f4339864706c6 0x19cc3238451063a) (w 0x2c4758383037a 0xec00088bb003e 0x4c003877900de 0x16bc0de404f809e)) (q (w 0x1c02786f4823f 0x4be288801e809f 0x58e17786610555 0x3cc36885170475) (w 0x1c11d82a282d7 0x1e2a0b6c00b0026 0xac4306872b022e 0x5b406d813b06ea))))) (q (q (q (q (w 0x4c0b585170a3a 0x13c00f80070016 0x4bc01d88fb1472 0x17c14e81648017) (w 0x7dc287853500c2 0x3c2d885ce8027 0x82200fc419051a 0x70400f403b8b62)) (q (w 0x1c1403780b8803f 0x23a2027c3630f4a 0xd7452081b30b5a 0x2b842b58a230dae) (w 0x2c1518045118a 0x5fc05cc00711f6 0x4c15b4117803e 0x7d4009416b8f8a))) (q (q (w 0x5fc15181c1022e 0x1a043654013803e 0xd0c0138a910b42 0x4c15b859d0a26) (w 0xa7c15186d1021a 0x45c0bf80070016 0x2cbc1274013803e 0x45c0078012803f)) (q (w 0x3e441c84be8027 0x248c06d810481f3 0x214045806508b2 0x3340658269045a) (w 0x1dd43a280af0166 0x98426287cd101e 0x22742e982490b5e 0x17dc2fc85fd0bc2)))) (q (q (q (w 0x23ac0ee85a70386 0x2161148007001e 0x514045c51111e9 0x3c47581fb010a) (w 0x3c1e380070026 0x16a2042c1f703ea 0x2ce00780070a22 0x23ac05985a71361)) (q (w 0x4c0fd8007001e 0x21604281dd0b5e 0x14a059c48704d5 0x2b8459d80cb8012) (w 0xbc0038391008a 0x3340228220819b 0x70400388fb005e 0x16bc4424085810a))) (q (q (w 0x92430988a30396 0x144428988f5028a 0x3c00388eb0b4e 0xadc13181fb0026) (w 0x29041fa40cd810a 0x185c12580b70002 0x288423384dd0d46 0x2e416088910146)) (q (w 0x23141ae84f301d2 0x7ec2d386d71446 0x7401d823d04c6 0x23ec1308283000e) (w 0x224c2c583f4820b 0x2c2a28061107e 0x41411082230112 0x1c06688fb0506)))))))) (q (q (q (q (q (q (w 0x21415b823d0026 0x2262d787be810b 0xb32066c241056d 0x15c406041058a26) (w 0x5b644b805e822f 0x3c0b8c53f1261 0x193c22241318262 0x72c0f485fd0002)) (q (w 0xdec05d806f0892 0xadc0bc853d042e 0x3042d1859f07b6 0x7dc1b185a70262) (w 0x23ac28888f5028a 0x4c0828007001e 0x2ee03780ba8263 0x16e1ce8a3900b5))) (q (q (w 0xcc45aa80010aba 0x8542fc8327115e 0x4c2d380bb0396 0x13cc01d8105010a) (w 0x3c47581450262 0x22c2448473000e 0x10c26f4173801e 0x72c34d84dc8087)) (q (w 0x5de2d3814508d2 0x5cc06080bb0116 0x414009813109e6 0x1c00788eb0076) (w 0xadc29d82848117 0x22c00385390a66 0x16c2ad4131801e 0x12a418183c70ae2)))) (q (q (q (w 0xcc45aa80010742 0x17e419388af0d16 0x5dc0e582150182 0x169c23988f5028a) (w 0xec08280850026 0x3c045800711d6 0x22202dc5110262 0x167c2af805f0992)) (q (w 0x70428888f508d2 0x1c475803b010a 0x2b1c060801303ba 0x16c27981f5078e) (w 0x3c04581050176 0x167c06683c68113 0x33629f800f112e 0x3045638307078d))) (q (q (w 0x16c2798089019a 0x3c003808b0176 0xa0c47d405b820a 0xa4a044c2b700b6) (w 0x21c08d829b01f6 0xedc34440878656 0x40a3856b112a 0x9340ff80ab0182)) (q (w 0x1c00e88fb0b4e 0x1f6c04384d28117 0x50c202851d0202 0x22742e9808b027e) (w 0x17dc2fc85fd0c3a 0x21400985a7038e 0x1c00e803b04c6 0x1d043e48807056e))))) (q (q (q (q (w 0x22422d81a50e0a 0x21e02d88fb008a 0x17b401a85651181 0x30415380a701b2) (w 0x16fc10681270ab2 0xc8404b85bd0b66 0x176c00383270656 0x384153811c806b)) (q (w 0x25b414d829309c2 0x114432886490b92 0x2ac0578001006a 0x742d3824b015a) (w 0x201c3b68261000e 0x13cc02140358f92 0x46c060832b1446 0xa9c4904043840a))) (q (q (w 0xda4149832b014f 0xd4057864b0c3e 0x1c00e85a70496 0x1f24403876d04c2) (w 0xcac06e80a6806b 0x18741b4829b0526 0xd4309860f0c9a 0x147408085df0086)) (q (w 0x23140098143080a 0x1c00e803b04c6 0x1f24403876d056e 0x114044845b034a) (w 0x16c38281e311f6 0x52441b808a806b 0x1d043dd8087006a 0x98c04285a70b62)))) (q (q (q (w 0xfd201ac2b700b6 0x168c2c5891b021a 0x17c0db889300a2 0xd4005829f0542) (w 0x2140e082b711f6 0x2b0c14f403580b6 0x1462d887ba8087 0xddc1fd81010795)) (q (w 0x248c00083f907ea 0x1c00e80ad016e 0xaa408e40878872 0x50c118805d01c2) (w 0x2274127824b027e 0x1c02d801d0bf2 0x17dc30e82930536 0x22600985a7038e))) (q (q (w 0x21c0728433012d 0x22406d826100ba 0x151c2a4839d0126 0x30402882050536) (w 0x1c47d801d005e 0x187402d83910abe 0x17f444c85f7124a 0x4c2d381dd038e)) (q (w 0x70404280350086 0x21e01780c0806b 0x116a044c05b11f5 0x4340cd408b8b62) (w 0x2c15089eb01ce 0x237406084bd0f76 0x1f6c28e8473102a 0x201c3e4870500de)))))) (q (q (q (w 0x21415b82630af6 0x1c00e803b006a 0x24e02d80890b62 0x157c26480430f75) (w 0x13cc16a8379151e 0x138426e8497063a 0x17e4254896d0d16 0x7740e180f90bee)) (q (w 0x237406084690126 0x14742398405102a 0x2024382806f0fb6 0x22401d801d0b62) (w 0x1c2d3803500ca 0x16c04280130382 0xd62d888148027 0x16e15382010529))) (w 0x302042c2810115 0xdc402a4089912a 0x2a0c15b85a30b16 0x24e00985170a32)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,183),(5,1753275),(6,38690090862199910749888537),(7,2040049),(8,639039),(9,15704530991),(10,13577794531331912114256),(12,11677450286),(14,131953610203190),(15,93697432896561880404115471),(17,4464621029224144379921),(18,14429921343),(19,1094496220117393614),(23,1121529913986072753),(24,82209907568657337927475207),(25,516155),(26,131956831428710),(27,193521630511183),(28,579421832443605275109430624310),(29,15704531050),(30,73148867550763977046089899),(31,562165579976300144974562315531499812175906),(32,9187573055373639614641),(33,1053945129088721070),(34,136905305702581),(35,932356183070220359),(36,4464621029225755238425),(37,131955220815950),(38,8633913996085943459883),(39,4868347812304729431669085642817583),(40,131953878638650),(41,1053939631262097546),(42,69521389070625237620080840),(45,11585073224685896048666),(46,16107184156),(47,1053945129088696492),(48,102816418201768),(49,12618689956778504503318),(52,8966171580347039801491),(54,133056679346363),(56,15828423425603966484502),(57,68916852360328629752225946),(60,8080606252223664849046),(61,8855473096552094556231),(63,1753174),(64,409871550783922187),(65,103371643899028217363316815),(66,9187559514334295294081),(67,1121528264315510898),(68,136903291977842),(69,1080962878159519873),(71,118207567044691),(72,1080966170586767418),(73,616565474231225426846954823727),(74,916177787583101432530488442964),(75,131956026122330),(82,15906685155),(84,16175161564),(85,1080963973643952151),(88,8966176086696251818199),(89,134702188298408),(90,55497419007054343473973257905663180870),(92,1080992565980119169),(95,13577920657409238753304),(96,1982578),(98,12322906976431257542670),(99,544999332760977464),(100,120410953392282),(101,1053939631262097555),(103,193521630543889),(105,126038633780181514431455287),(106,102814673166478),(107,136355818373354),(113,38689574240771459292643390),(116,130304208887976),(122,1053962723153895571),(123,133606837543093),(126,129661463334018364190367758),(128,16107814993),(129,14315123812294747291714),(131,1035927981531119679),(132,8120639516),(133,284754017687192385712879280150),(136,8966113033551817031834),(139,16443154546),(140,508963938403745840),(141,2028404386284037923462673126735878),(143,193522167382096),(144,94018043199622),(145,98416089710726),(146,124804368777350),(148,92918531571846),(149,95117554827398),(150,99515601338502),(151,16174989499),(153,1053963273782313099),(157,981897977055084606),(160,75264635376617605148655798),(164,747788327911460493904329359374),(165,2008094739883495912427413026521098),(166,1103514964244193426),(167,1121525514999611506),(168,1035949424760234190),(169,4169446095851568455709),(170,8634112156672665083962),(171,14765629643),(172,126450683060315),(173,111230326070596813047152687),(174,4722780857471039037457),(175,9150548929847785488473),(176,31133086873890826404421657),(177,1585386924192702552),(178,129754922918058),(179,1080990361251618863),(180,1017933926738837618),(181,1085470326882943131),(182,8929309627841030537390),(183,1117024663345430617),(184,136355281010803),(189,8634112154473641828406),(190,133605830647955),(193,73450656243292862095245459),(196,12349464749),(197,32947139713123221101887532),(204,15772115083),(205,8929206034605582499975),(207,1053937981860438154),(208,120410416005259),(209,66526628151358),(211,508963938672173104),(215,4722848421910810181674),(216,8929138465216331677835),(220,91277847448039477437923375),(222,193522637144144),(223,837736057318916154),(230,16711540905),(232,931005871798913197877985361976),(236,118761685672083),(243,4722830383870988599310),(245,1099011914909573335),(246,576509136117153809),(254,62128313196606),(255,11437499272096421175334),(257,66196436950036622055432206),(259,508963937866727472),(263,1094495120471548039),(264,1116995524140351661),(268,1117010915222438008),(271,837769598330101906),(273,1089971177462849682),(274,1085492866602901675),(275,1058466323049701515),(277,601707171482145318420981432466),(281,1090000867967975594),(283,133605160050835),(284,16376537265),(291,1693423836756484184),(296,129207382007947),(297,1589814654229102662),(298,981864992377716829),(299,601708682971479263127449272524),(300,118761685901447),(301,73450766959788302542676150),(302,102266796621887),(303,131953744847022),(304,1056792),(312,8412710711340798935190),(313,4462672369230480880070081273847850),(314,118211392782471),(315,1855553422804516881),(324,8080642294215360282803),(328,9187573053174482428104),(332,118209513709706),(333,1414162721943142426),(341,193522637176920),(345,28186771518),(353,13208386729564038815782),(354,117661569327182),(355,14794739153262386675778),(359,134155721203912),(363,12322933991431280402446),(366,9150675063626861543601),(367,120410617364555),(368,66194370797584786511085590),(369,12027664488512367419398),(371,9187577558973267247304),(372,120410684416142),(375,193521630511121),(381,11437499272096421175318),(386,100953275899619970961244239),(387,136355616571565),(392,1080983771161509969),(393,1094502817254269082),(397,1035927973007777808),(399,100063142092854),(409,120410416455834),(411,1094495120404078731),(417,1974499),(421,57491443542417847953778846112267059206),(422,9150666050928168779832),(424,118207634554904),(431,916146359274931756155043266610),(434,70374650413115),(436,1504246261309063182),(437,1504246261309030414),(438,73450582442805770187129014),(440,14832845001),(441,927841582420713487),(442,100067235586064),(450,1540278906014588953),(457,2596448045215476163395106697134142),(460,193521630543951),(461,1558296054712647754),(463,193522637176912),(469,9529679895),(470,1121528264047395029),(474,1121529913650462902),(485,193520221225040),(486,8486430115490425069607),(492,1117026864114516150),(497,1540279456911474710),(498,1932092074401251350),(499,12765664862996902658067),(502,842269349062525062),(514,8855473083357954695207),(528,70374918914110),(530,4722645736836559159318),(544,4722780864068645797914),(549,28455206974),(551,12765628834750780792858),(553,8486321986767700803623),(554,12322906976431257542726),(558,827042477460455760500823244872),(559,4722884429266077171738),(560,454634856505781752285016908601761049657410),(561,129205166882955),(562,70374650413118),(566,950361788171845811),(568,1121529913650503862),(569,15705358563),(570,16242229475),(571,1859759),(575,767588415002580706571346960434),(585,38689869460746876463071270),(589,4722888963654916128830),(591,9150679562277411766422),(594,8929066406522781909138),(600,136905507012792),(601,1026919682966642856),(604,4464621029224211488785),(607,108203104088588605979025455),(610,136343267500048),(613,1080992019110232232),(614,70374918848574),(615,827014676003959742973000204302),(619,508963938403483665),(621,284752808613717738307371589654),(625,4722848401019082522671),(629,576510785451679773),(630,4722645732437975711782),(631,1585403422101733468),(634,12987624852554333028444),(635,38689795660246588066226193),(637,1693419988129865753),(639,6863008549519725232191),(660,193522167308361),(661,132506855604330),(664,1035926881885814886),(667,128650914431082),(674,9187568522633732817066),(684,15052993573043099418649),(692,1675405039931916340),(703,4722848400468722704410),(707,38689869393186286123597850),(710,13355929156955920621615),(722,111225898279992691517685777),(725,15436898511),(729,14351864145614343323654),(731,8966144560948835467414),(732,134156526633141),(733,75264635318065312367788238),(736,15089887040847405711394),(738,4722888963653842223154),(740,3547451),(741,1058466323049431179),(743,8855491099955487432747),(746,3547409),(747,131953543487662),(748,1080966169043017775),(750,1058466323049865370),(751,1080977165501472815),(756,133606770819253),(762,3383599),(770,837768498281513018),(771,14499591248083033849922),(772,136353266999374),(773,136351924822074),(774,981884786002575423),(779,3547447),(780,28723642430),(787,3187015),(791,14942313105852063088706),(793,27717009470),(794,1035908187906162790),(798,8966135553199758000274),(799,1080944184179867760),(801,126450683027543),(802,981897974504611855),(803,3383631),(806,3481935),(807,3514703),(809,3187027),(811,747788327321254770932340613158),(816,14630494224),(818,3514711),(820,3383643),(823,3514715),(824,1053922586415644778),(832,136355885244595),(835,12550619179),(836,16376348884),(837,3449191),(838,12618090910408166268950),(843,1040450275608486038),(844,3383659),(852,1558295504352665629),(856,69823878784448976383066262),(858,27918336062),(862,27717009467),(863,3449203),(869,1117010919316668566),(872,14698373290),(873,28992077886),(875,16712098012),(880,960671695881713977011655163933),(902,503637843795665278203456558679590902759458),(909,508966138500808783),(934,819735405792378934),(936,837749804301860922),(937,119859250438202),(938,1657386792527921231),(947,133605831188693),(953,119861331779735),(994,16174743725),(1023,13577348635934461386769),(1043,1094495120471548102),(1046,1504264403250921542),(1048,131955757547609),(1049,1080963977804906559),(1053,136354877718617),(1054,136355548889177),(1056,3449209),(1058,128657222615129),(1059,117660227149882),(1063,13872496542763753201752),(1065,1026919682966675591),(1070,8412526043962652614802),(1072,131956831207505),(1074,3481959),(1077,14362026012),(1078,1094495670428688586),(1079,1914091969341636678),(1084,131956025983069),(1087,16308986003),(1090,1117005965338992655),(1091,1094477525801844870),(1096,837771247731761298),(1099,16242319533),(1100,3514721),(1102,3449143),(1103,2892123),(1104,981886985562701887),(1105,3481903),(1107,7600864798369482096774),(1110,1876188),(1111,3449175),(1115,3547439),(1116,125359158419656),(1120,14315123807345938333762),(1122,229),(1123,136905506881720),(1127,102260823253050),(1129,102814740168794),(1130,96217603424395),(1132,113811198787734),(1134,136905506963634),(1140,136905507012824),(1149,16644964481),(1151,16711983288),(1156,8634062630277010899082),(1160,8486484158686758821927),(1169,10335928343),(1170,3416435),(1173,91277847263391892178780174),(1175,1121514518809747640),(1183,120960977617083),(1184,995415378779332754),(1186,134156123463818),(1187,13208332681418425950255),(1192,1089998668676251814),(1195,1802357),(1198,1117027414004408500),(1200,16712040629),(1201,958557),(1206,3416427),(1210,958573),(1214,1802349),(1218,120409074057386),(1223,4169450597800854544401),(1224,134156727500975),(1227,1896078671618916402),(1229,113809252540462),(1233,1094495120404332698),(1234,118211594215559),(1238,120410952851598),(1239,968389382498336903),(1241,16643727388),(1244,136354072313945),(1248,118209245298823),(1252,968374534997622918),(1255,1094495120471548054),(1258,1094498968963555482),(1260,118211594494102),(1261,120410617782426),(1267,8634067138824709456076),(1275,1040449725517127830),(1279,4722762843622621134918),(1284,1998941),(1285,118761685926023),(1287,16174743721),(1288,8486475169637500305608),(1293,112443752355270242096283730),(1296,136905506963666),(1297,16712098028),(1299,136905507045596),(1306,8966104026902922125513),(1307,1040450275608510671),(1308,16644751449),(1312,1121521666105204940),(1321,14765695187),(1322,1441849),(1323,1540278906819895321),(1324,1666466560019808338),(1325,120960977551547),(1326,136903694680245),(1335,9187568539678377894089),(1345,16376488109),(1346,118761684885575),(1348,8929206035155875692742),(1352,133605831139541),(1353,16309256373),(1356,8892398117600668303566),(1361,500915750973232424705161973518060919259202),(1362,127557711626329),(1363,1630361895557636173),(1365,8523422704279586791623),(1375,14161502355),(1383,127008090284167),(1384,118761685827719),(1387,1666452816124461106),(1389,15772385453),(1392,1089973926376145066),(1399,972895730300936330),(1403,9187573048775831920855),(1409,1026942225639629000),(1411,1121529913046393045),(1416,1089990971155439762),(1417,36574175471424533738758161),(1419,136351656386614),(1423,133603213394067),(1426,129204830994486),(1434,6125881966531734112003490744246286),(1436,1026941125658214554),(1437,1103514961828012178),(1439,127005807263790),(1441,15975159617400802197518),(1444,98416425255046),(1448,8486470663288824971398),(1451,1094498968963571893),(1452,69518621698681120282239015),(1453,73450582456316567458594962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545681 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc042c2830109 0x24e0078093014f 0x29a057c027144d 0x3c00980930a06) (w 0x165c0ba808a8127 0x21452080a794ba 0x4c24285030a02 0x21405340bb801e)) (q (w 0x17f444c83ca814f 0x2c0c278817f0386 0x104c08085a30872 0x21447f80a707f6) (w 0x740a280130b4e 0x2ec0ee8007001e 0x8cc1aa8448819b 0x2a0c0da85a30ae6))) (q (q (w 0x2ec0578475019a 0x146428b80350126 0x1512049c00f0026 0x2a0c2b580070326) (w 0x4342e5812a815f 0xe7450583f5017a 0x7fc30789250a92 0x3040578051040a)) (q (w 0x2a0c2af856b0b16 0x51415b8263010a 0x24c0098517006a 0x2be003800f003a) (w 0x282c03e89ad0255 0x6d41198429067e 0x288c45c8413014e 0x231405780bb0b46)))) (q (q (q (w 0x3c0e080930a32 0x13c3ed40938026 0x3c0ee81010b62 0x13e00380930002) (w 0x4042d888310795 0x98c0ff86151132 0x51428c804f056e 0x144003801d006a)) (q (w 0x15ac06080930016 0x140c2d184391506 0x4c28b800f0026 0x10e4552810a809f) (w 0x1a32053c4b10182 0x29c069865f154a 0x5d405b84b10182 0x70402e81f904c2))) (q (q (w 0x1440038001003a 0x13c04280930016 0x11c4020405d801e 0x25c02e82b6814f) (w 0x176007804f010a 0x120418b80a50521 0x11c41da88c70962 0x13c04280070026)) (q (w 0x1ea027c05d001e 0x4c2d883850a32 0x2dc12786150cca 0x8142d3800104c2) (w 0x2c028804f0182 0x7401a81450126 0x4c28b8007001e 0x23ec2878012809f))))) (q (q (q (q (w 0x145447d4013809e 0x13e2d380130032 0x22a02ec00f0089 0x63405c4085808a) (w 0x24e2d380130032 0x76c08783050095 0x2b405b813d0002 0x185c32682fb03fe)) (q (w 0x1c00e86c50d82 0x4c00c852104c2 0x147c01a404b8b4e 0x162c025854708d2) (w 0x4040c482630abe 0x4c00c81ef0a42 0x3c00e82050b4e 0xb3c3444097800e))) (q (q (w 0x2dc00084130822 0x1b14025861705f6 0x6241318137003a 0x1484080800704c2) (w 0x169c009801903de 0x1ea025c04f001e 0x2dc26d807b8b62 0x167c2858a410002)) (q (w 0x3c003801d0a3e 0x6241318137009e 0xfec2d380130032 0x4c00c852104c2) (w 0x1ec24840af8b4e 0x2dc17d861310ca 0x152c1ce83f10002 0xd42658469061e)))) (q (q (q (w 0x2bc2c784a90a3e 0x30410280970096 0x98c028803b003a 0x3c29082610312) (w 0x640278007039a 0x502025c5a70026 0x4c00c800708ee 0x224203dc56b0b4e)) (q (w 0x11dc4c88553077a 0x1b5c03d83d50d12 0x13c003804b0ad6 0x169c00980190312) (w 0xbec1d5829a8097 0x151c36286170b92 0x75c01a855f08d2 0x304102851f128a))) (q (q (w 0x5fc0c780e91446 0x4d40c482630096 0x169c0098019039a 0x14401d8007003a) (w 0x734042804f001e 0x3c2d380130032 0x24c045401d809e 0x640e6801d008a)) (q (w 0x13c00785a70026 0xd65208a5c803b 0x4c00c851b0039 0x1c1b940138b4e) (w 0xee00986d2803b 0x10e4013800b037d 0xad40808885002a 0x149401786330d5e)))))) (q (q (q (q (q (w 0x56009801d0562 0x12e57080cb0445 0xbc00a883d0275 0x3bc1518225066e) (w 0x2c462801d0562 0x153c24f40158026 0x5ac2d086d70a46 0x1b441518027021a)) (q (w 0x12c15a801500a6 0x2c0e080070086 0x1eb403786f6802b 0x2b840138ada805f) (w 0x1c25980610da2 0xfec0fe404f8016 0x1c1402488850b2e 0xac403786ed0e02))) (q (q (w 0x1460fb81750a2e 0x29c21f8b131109 0x5fc3688ae10c8a 0x1f6c13b85f50386) (w 0xf3438a87330df6 0x13c0fb80510fae 0xac40ee80070a2e 0x5400982b5003a)) (q (w 0xf3200ac8c5005e 0xd200ec31b00de 0x1144b0800b0a02 0x108201ac2810272) (w 0x4c207800d12c6 0x1461db80c0809f 0x30203dc5550181 0x155c06040858aa6)))) (q (q (q (w 0x24e44380c08117 0xf0a04bc53f0445 0x4c0de40a78a7e 0x2e600982aa815f) (w 0x30205dc56b0181 0x4c2c240cb8ade 0x34e1d980c0819b 0x30206cc53f0781)) (q (w 0xeec06040e7877a 0x3e62a780c081d3 0xe7a07dc0130a59 0x87406041058026) (w 0x43e10d80c08217 0x14ba08ec87f0181 0x268c06041278026 0x4de29f895c8263))) (q (q (w 0x30209cc0130841 0x4c4ff414193aa 0x5ae0098424828f 0x2a220b9ca270181) (w 0x2a4406041758a7e 0x5e6009863282ef 0x1ad20c7c0130565 0x4c30c41918026)) (q (w 0x65e009844a8327 0x3020cec7670181 0x209c06041a5960e 0x6b657b80c08353) (w 0x3020d9c0130d79 0x14fc53741b5946a 0x6ee5ad80c0836f 0x11920decb570181))))) (q (q (q (q (w 0x4c24941bf8026 0x73e58f80c08387 0x126a0e9c53f0949 0x4c2d241d78026) (w 0x7a646e80c083c7 0x3020f7c9910181 0x7ac06041f1841e 0x7ce00984cc83d7)) (q (w 0xb720faca230181 0xcdc06041f78a7e 0x80618980c083f3 0x138a104c5b70181) (w 0x1b5c060420b8026 0x83e46380c0841b 0x302020c0410181 0x11c406042158c7a))) (q (q (w 0x86e00984ea842f 0x91a10ec01309d9 0x4c27742218026 0x89600984f48447) (w 0xe4a114c53f15c1 0x4c27b422d8026 0x8c629f8896845f 0x3020cdc53f0335)) (q (w 0x5f406041838306 0x576009815c82fb 0x79a013c0270181 0xdb406041e78026) (w 0x8d643680c08467 0x110211dc2570181 0x8dc06042418026 0x90e0098586846f)))) (q (q (q (w 0x302123c53f12a1 0x23a406042499442 0x6c629f81b08497 0x117a12bc53f1675) (w 0x4c0d742618026 0x3de07b80c0835f 0xd9201ec53f0079 0x4c17042678026)) (q (w 0x9be29f8b1084d7 0x53213cc0130b89 0x4c09d414d8a7e 0x2c605880c08277) (w 0x302088c1110181 0x4c2bf427b9526 0x36009800c84fb 0x302034c0690181))) (q (q (w 0x4c101427f939e 0x7b600981ec8407 0x30212dc25b0181 0x4c071422b8456) (w 0x9ce009827281c7 0xe213bc01304ed 0x14fc03640398026 0x4e009816280db)) (q (w 0x3020b1c53f02d9 0x14fc02540c18bd2 0x1a2407c829e8097 0x269413780d303aa) (w 0x2bbc4e080f3000a 0x76a015c0030056 0x7344298061031a 0x145403b8035118a))))))) (q (q (q (q (q (q (w 0xc6401640358056 0xb6365841b07d2 0x1c01683d707b1 0x53408b8852805b) (w 0x941ec88ad056e 0xbac02a83f5000a 0x147c003802d07ee 0x146c290802b006a)) (q (w 0x3cc03b80c30a2a 0x11544dc40d39382 0x98c09d834d03a2 0x53408b8853056e) (w 0x193c1ec88ad0abe 0x34c0bc81930d9e 0xfd416a82eb00aa 0x14003802d07ee))) (q (q (w 0x146c28f80770186 0x40401589c101e6 0xae01a85210a2a 0x24a016c123053d) (w 0x23141508195007a 0xd628a802b0546 0x3ac07783ed0059 0x2422015c02b006a)) (q (w 0x27243a6402d80a2 0x1ee40e187b6806b 0x1de3548744807b 0x4e2049c4390271) (w 0xe040a340d38ea6 0x443dc87bb064e 0x7f43d641178066 0x81413e416d8f76)))) (q (q (q (w 0x6560728242831b 0x175a049c3fb0125 0x80c14486810472 0xa8437a838300de) (w 0x940798779056e 0x106c1b880110056 0x712049c09307aa 0xdac0bf851708a6)) (q (w 0x1e9408080390232 0x3c0ee80150452 0xac0128779056e 0x29041ae844712c2) (w 0x1e4c00883630f3e 0x191c33f88b70066 0xfec21c80b90ce6 0x5601987930016))) (q (q (w 0xe6019800b0f25 0x13cc3d2898f0de9 0xac3bc85a3001e 0x1e4c1fd80150072) (w 0x175c09b40158066 0x133c2d082b70152 0xda418e8a5b0f36 0x1bc05786730c8e)) (q (w 0x1de401286f50706 0xd8c019879307f6 0xe4049802b0022 0x560198793002a) (w 0x7ca01cc39d1435 0x21940cb409386f6 0x7d412283068153 0x1ff208cc2310a12))))) (q (q (q (q (w 0x98c107407780ee 0x37e06f83e6826f 0x1edc0e2c02b0015 0x146401341d18066) (w 0x213c4ba871a83ab 0x14643d087970956 0x210428787a50a2e 0x1ea421c80b90cee)) (q (w 0x5f404d820883b7 0x14a04dc1bb02d2 0xadc151885d03f2 0x29043d480c704c6) (w 0x7ac2af81bd07f6 0x1e7c04d81690216 0x10cc21c89db08e6 0xe0c37a405380a2))) (q (q (w 0x31c1298104818f 0x6a40da82d50f2e 0xb4c21c831d00a6 0x504219813113b6) (w 0x14e3cf847300a2 0x1443cf893f0135 0x1d341138052818f 0x276c52081f10476)) (q (w 0x26c0b4810b00a2 0x3cc04d41418f3e 0x76c029417d8f3e 0x269401483fb094e) (w 0x1e7c104820103e2 0x14e028819d0282 0x14c3a681f90455 0x1e7c04d81690216)))) (q (q (q (w 0x2c92029c0c702fa 0x1e5c23981470702 0xfe44d782d505e2 0x8d418e805300a2) (w 0x31e06181f107f6 0x15c06380ed0e99 0x31e02882350866 0xa8a085c79f1172)) (q (w 0x76c079802d03f2 0x31c085841307f6 0x13840c38b3e8283 0x119c0ed87a308e6) (w 0xdc339869900a6 0x42c20983fb0f2e 0x1e940a08793018e 0x30c07880348283))) (q (q (w 0x50418e81110132 0x14408582c904e2 0x14c1a1879f018e 0x42e05e8124806b) (w 0x14c01a851d0b55 0x264078874c806b 0x26601a827f03e2 0x4c419f810b00a5)) (q (w 0xd40f8827f0132 0x26455584728133 0x6a406380530f3e 0x10fc0ca4035806a) (w 0x14e38587190e26 0x5b204cc89f0209 0x3c43a840c7908e 0x1c3a6410b81da)))))) (q (q (q (q (q (w 0x1d4010806503ce 0x147429841119336 0x146433881870222 0x4b409482a50c0a) (w 0x266c5a481210256 0x8604e802100ea 0x4461e983d10b41 0x440c788af00c5)) (q (w 0xf940c9406386c6 0x63c10289968263 0x19c431a875108d2 0x51e21c820c8283) (w 0x25020bec20d1471 0xeb406c41958852 0x64c1738070833b 0xf3c1e985130a3a))) (q (q (w 0x2b41b180110596 0x1c60038001073a 0x41ce80ad00c5 0x1c406c820d000e) (w 0x502031c09d032a 0x147414c874d0542 0x44028833d085e 0x1c04e839d06c6)) (q (w 0xd540ab40718186 0x1efa06cc071068a 0x2fc390407780ee 0x157c106807709f6) (w 0x19bc239807b054a 0x1abc0c788410326 0x5641cd407782f2 0x7ec1278911028a)))) (q (q (q (w 0x22740c9866f00ee 0x10fc0674077831e 0x1e9437a879b0e5a 0x6444c8077017f) (w 0xd8c00885210326 0x16416983710a3a 0x144c06c8057066a 0xc74003839d015a)) (q (w 0x1c41f583ef02ea 0x26ca02bc8c500c6 0x15a02cc9b9087e 0xde202bc5190222) (w 0xd8c00883ef0126 0x7ca031c43900ae 0xd8c0088131008e 0xe7405680630002))) (q (q (w 0x15c21a8439000e 0x2ec0af40218042 0x6340df816900f6 0x4ac094812d0ce2) (w 0x2745a4874d0216 0xd8c008801901b6 0xdec07980f10a42 0x147428c847306f2)) (q (w 0x1c010811300ae 0x19940be83e2808f 0xe741b180110326 0xf8c1fd8a39033a) (w 0x30c00081930cca 0x44289851d008e 0x2741ce80ad06c6 0x86010842b000e))))) (q (q (q (q (w 0xb541f781310001 0x2b41b180110042 0xbe2010c007073a 0x841df82cb0a3a) (w 0xa601483ef013a 0x13ec12681370431 0x157c0c78841113a 0x51410a807b06a2)) (q (w 0x2d243a681250c6a 0x1dcc003809d015a 0x4429080190042 0x932023c51d06c6) (w 0x22740f284c50636 0x18e1b18011031e 0xdec031897d01f5 0xd8c00881790d5e))) (q (q (w 0xdec0f984390032 0x2c5c41e83630022 0x7cc0df8439041a 0xde41bd83630022) (w 0x148428e80750a26 0x2b400380570052 0x250452983be8053 0x27401480470186)) (q (w 0x5342d040298042 0x8401480a707a2 0x5140e14021813a 0xa63a686350ce2) (w 0x87401d801d1685 0x11e46282d2803b 0x290202bc8c51171 0x23140d64063918a)))) (q (q (q (w 0x1d64628b3880e3 0x82203bc8c50d61 0x23140c14093918a 0x1ce462807281b3) (w 0x1b8204dc8c50135 0x37410585b3054e 0x50c0c6820501c2 0x8434b40dd827e)) (q (w 0x2a424b40e1946e 0x14543be82b1028a 0xafc15c85110f8e 0xafc15c89468217) (w 0x65a054c2b10152 0x14743e0811190de 0xaec15c80a90f8e 0x2a608587c90562))) (q (q (w 0x44615d82b90221 0x1484054c0a90ef9 0x44c08887c08227 0x1eac08587c90066) (w 0x42c0e280a88217 0x2a400387948153 0x42e20781388153 0x1efc3db80490f75)) (q (w 0xcc00887930e26 0x6fc21f83108223 0x9409741138272 0x496003851504ba) (w 0x4ae38782b10e21 0x58a096c2b10f51 0x143c07b82390166 0x4943e282b700c2)))))))) (q (q (q (q (q (q (q (w 0x283c003851504ba 0x19406a40b3824a 0xa8414480970406 0xd8c080825d01e6) (w 0x97c00380b30022 0xac07bc0b3004a 0x1140e684fe824b 0x62428f81110a36)) (q (w 0x9400380f70166 0xc0401f40f7824a 0x145c08b80cd0f72 0x444305826d0092) (w 0x4043a787930f7e 0x2104339871306c6 0x228446783990cee 0x3dc05987bb0022))) (q (q (w 0xfe0548033000e 0x147c46082d903a1 0x16cc1f88063068e 0x37c16a839d0746) (w 0xc9c22a80170736 0xfc28d87b9018a 0xe6433986470cd2 0x1cbc08088cf0102)) (q (w 0x1eec3a787b31142 0x441b1803304ba 0x2a407b80b3000e 0xadc0258042802f) (w 0x1c022802b004a 0x229a01fc0170166 0x36c1508097000a 0x12b415887470696)))) (q (q (q (w 0x69c018801508f6 0x77402a85d50cd2 0xdc433f86730aea 0xe6434482b706ea) (w 0x10e40a880250332 0x1b4095860d020e 0xd8c01f851b0a2e 0xe04003801701ee)) (q (w 0xac00b40158022 0xc400a88328063 0x8a200ac0070166 0x175c0b881f709ca) (w 0x540598025056e 0x5c0158007002e 0x4042018160802b 0xd8c28f81d10e26))) (q (q (w 0x97400080b30022 0x1c019800b0f26 0x4b43c84015802a 0x12ac20784d6802f) (w 0xadc0ee8041002e 0x20cc00a800b004a 0x41c1ba812b0166 0xada018c007038a)) (q (w 0x2c10b8025010e 0xc400380150166 0x1e6c01a800a804b 0xac40378517099e) (w 0x191c0188375002a 0x5c207811f0ce6 0xd8c080812b004a 0x1c0e280b30022))))) (q (q (q (q (w 0x1c28b83d88067 0xcc3bc84fb0abe 0x103c08f86771082 0x4040188025002e) (w 0x441b181c50256 0x11b2008c0b3000e 0x11dc0f780850b72 0x147c08880bb0a36)) (q (w 0x4400a825d0166 0x157c03d4011800e 0x5e32187e6802b 0xea012c0110325) (w 0x440bc40318022 0x2ba01fc6730067 0x440df40418806 0x40c17f80e28087))) (q (q (w 0x116054801108ae 0x12607680bd0125 0x3b4055883104d5 0x12600880490fd6) (w 0x10e4044816f0271 0x43c07680d90866 0x12600880e70092 0x2d42025c01102d5)) (q (w 0x3b446c405580ee 0x194174406d813a 0x79c28e881480ef 0x1c3d285190b9e) (w 0x2afc036801900ee 0x7c495406d8022 0x1e94102874101ba 0x63c451889d000e)))) (q (q (q (w 0x201c3b68019032e 0x1b42ee881b0092 0x2a400887bb01da 0x1c3d2401f8a42) (w 0x11a434381ae80ef 0x10dc18e851d102a 0x1b42ee881b003e 0x7e008804901da)) (q (w 0x140048b4900a9 0x3b400f800b0146 0x1d202ac0ed0542 0x7b441883b9125e) (w 0x3b4131826d1046 0x1e94390801f0fb6 0x1b60088705000e 0x19408083b90405))) (q (q (w 0xbec05589230fd6 0x7c3ed80ed00da 0x1540c7889d0f76 0x4400387a50092) (w 0xfe01f8104803f 0x2e2024c0110271 0x93c068805590f2 0x6428e840503fe)) (q (w 0x5e433982050e42 0x7c3d2803b0c2e 0x1b600385210022 0x52a034c51900d1) (w 0x93c24b8181030a 0x1014134826503ce 0x45400c847f00ca 0x2340fd809f11b2)))))) (q (q (q (q (q (w 0xb5440a82370e42 0xec30b87a507f2 0x27dc034819710ca 0x1d6008806d01d2) (w 0x157c00680bb1045 0xfec39080750116 0x3a403487a5046e 0x46a034c01100da)) (q (w 0x6e4033806b03be 0x1c1428c881b0292 0x1014126824f04d2 0x91440a8287100e) (w 0x19e00880a9016e 0x1c8403385210031 0xec30b88b70fd6 0x147403b801100d2))) (q (q (w 0x19e41880548077 0xec05e81790ce6 0x1aa201dc011003e 0x1fe40338055011e) (w 0x20c408940678e82 0x19bc03340698022 0x440bc81930ce6 0xec3a08069017a)) (q (w 0x764150403b803e 0x5e4339805507f6 0xec3dd80eb003e 0xec3dd800b0022) (w 0xee00881c8803f 0x72a033c011038d 0x4412740698022 0x1b6008818e80d7)))) (q (q (q (w 0x65a03ac0110321 0x2a455140778022 0x20605482c680f7 0x2302042c0a90c5d) (w 0x2a430340878152 0x22e05484608113 0x75a00cc0110031 0x440d1408d8022)) (q (w 0x276054818a811f 0x195a051c0110439 0x4411640ab8022 0x4411740af8152) (w 0x2de00881fc8167 0x156205cc0110481 0x440d740c58152 0x3660088278819b))) (q (q (w 0x3206fc0110275 0x44103400d8022 0x39e00881ec81c7 0x13a074c01104e5) (w 0x44014404f8022 0x76008801c8053 0x502063c011018d 0x4406940ed8022)) (q (w 0x3de008816c81a7 0xf2029c01100a5 0x2a406e403d8022 0x376008810a8153) (w 0xc7a008c0110225 0x1c1084103800e 0x6840108436820b 0x10ca010c33d01e2))))) (q (q (q (q (w 0x2b4035410780a2 0x43e1fd80428217 0xdf41b48349007d 0x59a088c0250c9e) (w 0x9bc1fc4113828a 0x2764023411787ee 0x28605080a68237 0x2612053c0db04c1)) (q (w 0x10fc01f411f8532 0x1ea095c7f7024b 0xac04d412d8816 0x1ac247882c825f) (w 0x10d4056854b063a 0x4cc07888d5073a 0xb54221808a8263 0x200c06183f70e7e))) (q (q (w 0x2f41fa4133883a 0x4cc33881378772 0xac3dc82050262 0x1d449280250c9e) (w 0xfc21c80310c2e 0x206c3ec812f0702 0x145429084771026 0xfec00387a30a3e)) (q (w 0x1c7c422840d0812 0x2dc007881a8057 0x2dc28a881a825f 0x14843ec802b0263) (w 0x4c429087d88057 0xe04095873e8263 0x103c295881b0fb2 0x148401581310e3e)))) (q (q (q (w 0x1c0c0f282768057 0xac00c85131036 0x211409741318066 0x14da099c1310fb2) (w 0x4bc3ec4139816e 0x1740d8412f8262 0xe6421c8435020e 0x1444567881b0ce2)) (q (w 0xfec07980330ce6 0x1f6400380f5025e 0x148a02ec1330262 0x4c42bd805d0a56) (w 0x34409c405d8056 0x51410281ff00d6 0x1e8c23988130136 0x1f642bd871f000e))) (q (q (w 0x185c02e87b90266 0xac00c81310062 0x38c0f0870c81a3 0x9a413285970952) (w 0x2b410282fb04c6 0x19c40788305020e 0xfec21c8137159e 0x206c01b83810732)) (q (w 0x185c0688489001e 0xc4339864f124a 0x1da4019802500ea 0x1c7c00387a31006) (w 0x6409887d90af6 0x1743dc81330056 0x4ac1c187028057 0x4c43ec802b0e7e))))))) (q (q (q (q (q (q (w 0xac027881e8057 0xae38f80070f46 0x15a02ec439007d 0x15e106824b0982) (w 0x1152068c221101d 0x146c00c40e3950a 0x11ec23e875481e3 0x41e28f801881eb)) (q (w 0x4ae35784070259 0xe64294840700f5 0x1ee07a8381016e 0xe641fd84390161) (w 0x4ac0474037806e 0x1aba047c033016e 0x1eb2058c0f50366 0xeb40ba40918122))) (q (q (w 0x4ae0a3803e816f 0x296202bc07100ad 0x1c650882e7073a 0x4f425482d5048d) (w 0x1bdc01d81e305ae 0xb8a096c7bb0bb2 0x1edc01e82c30602 0x148400c403d8f72)) (q (w 0xb6c07a80b4825f 0xffc1fe83810732 0x176080805c816b 0x16ea098c60b01ed) (w 0x25201cc57b0072 0xe42af808d01c6 0x21c04086530d8e 0xf24553807105fa)))) (q (q (q (w 0x3dc048839907f6 0x193c3d987bb02aa 0x1b435f80251132 0xe61ef807512da) (w 0x892038c62708b9 0x11cc12d89e70872 0x72046c09b00a2 0x182c069409183ba)) (q (w 0x4ac04787a881a7 0x4c02a408f8f3a 0x1fc20180528027 0xfec070883a80ab) (w 0x1bdc30582ee81c7 0x149c0dc40f78f76 0x148400c858d097e 0x1a2c01888b708d2))) (q (q (w 0x1d603a896d00da 0x38c095c8610085 0xe7406189ae81c7 0x1d42a5801f0c7e) (w 0xac28e80e308d2 0x814010806d0d7e 0x1464012889901ee 0x11a428e886081c7)) (q (w 0x10e42d0855f0a8e 0x38c51c80430092 0x226401580f7040a 0x146403686bf004a) (w 0x150c00d806a81c7 0x2540a28947007a 0x1954363863b1436 0x2243db8155025e))))) (q (q (q (q (w 0x211c20680e10102 0x1041e4844307f6 0x1cbc1c780cf05de 0x1ecc3dd87130dee) (w 0x185c012889906c6 0x1b435f868b0062 0x3b200dc57b083a 0x1cc09b83f1073a)) (q (w 0xccc064827500c6 0x4bc28e818d01b6 0x5c095403d8042 0x157c5048048802f) (w 0x11a403a85471062 0x81401e851d002e 0x1afc01580e30036 0x4ba00dc51900da))) (q (q (w 0x26e44d980e5031a 0x33c37b403d81a6 0x86a031c7bb0ea6 0x11a43fa873d10c2) (w 0x384173855f0a8e 0x15403686bf036e 0xfec01e8063040a 0x9444c801b0026)) (q (w 0x7fa009c5190056 0x152c2b4848f04ca 0x1b1c1f9839d01b2 0x1034045808105aa) (w 0x94403d87250432 0x145c05889b91076 0x20f4102821b0886 0x182407b89b31472)))) (q (q (q (w 0x9444c864f09a2 0xcc35780310c2e 0xf2421c806d0d7e 0x40402183fb007e) (w 0xb5456887508037 0x1034221808b026e 0x1cbc46780c704a2 0x1ecc3d687530e26)) (q (w 0xfec1e4843909a2 0x7940a2803a807b 0x1d04377873d00de 0x6ac04e403b8e66) (w 0x177c20680fb003a 0xf2401986af0e2a 0x30c5ac806a80ab 0x255c06c4063815a))) (q (q (w 0x6403183f5073a 0xc430b851b026e 0x5a031c2510a2e 0x1fc1628831016a) (w 0x2264268841d00c6 0xfec21c80330d5e 0x193c01e82050a2e 0x40401f8043004a)) (q (w 0x1bc1b540178026 0x640ba805505aa 0x1344003851b075a 0xf61fd80250c9e) (w 0xf403f804100a5 0x145c00b88790cc2 0xfc02188990036 0x5e0098101004a)))))) (q (q (q (q (q (w 0x640c680ff0415 0x20ec01ec51f0037 0x26cc1028ad708d2 0x1b435f802b0262) (w 0x5c01f84390086 0x1f5a029c0130202 0x81456b8469007a 0x1afc01587ad0e66)) (q (w 0x5c01f843900da 0x31a01ec0130202 0x29c21a40398072 0x18ec22e831d09b2) (w 0x1c74221840d0112 0x2b5c23486430e7a 0x1b435f80250c9e 0x15610283c90872))) (q (q (w 0x21ac22a82d5016d 0x16ea031c3fb0e6e 0x1fc2a5855f073a 0x1fd4020846906be) (w 0x15403181530e32 0x22643278039040a 0xfc03686bf004a 0x1abc07a804307f6)) (q (w 0xbc09640398066 0x94327851f0032 0xcc3578031116e 0x61c4ab80e8805f) (w 0x1c2031c51f0032 0xc9c0228041081a 0x226432787370e16 0x116021803f004a)))) (q (q (q (w 0x147c00c80a90155 0x18c02281530eba 0x3d401c8489005e 0x1abc01888b70056) (w 0x5c01f84390066 0xf402980130202 0x21e40318054805f 0xf401787bb100e)) (q (w 0xfc21c80430056 0x4e0098101002e 0x1bdc3df80230f6d 0x42425c40178e26) (w 0x1bbc385873d0e8a 0x28e401b89b88047 0x9402188990c12 0x40400b80230436))) (q (q (w 0x39a017c0130a32 0xbc3ed8705107a 0x1740b9402f8a32 0x145c017814f014a) (w 0xbe00980070a32 0x8cc4dc839d0d51 0xde1fd8a390136 0x34443080af0e11)) (q (w 0x1b3c01b804305de 0x94019866f1132 0x11cc00380170046 0x3200bc013005e) (w 0x20f4411821f002a 0x30400b801f0e42 0xbc2398013000e 0x54c04689b8801b))))) (q (q (q (q (w 0x182c51c883d1366 0x9402188990c12 0x4c003851d0202 0x36006802f0056) (w 0x560f4846d0491 0x40424c810f0495 0x30400a84730a3a 0x4c006802f000e)) (q (w 0x332009c50f001b 0x1afc2a5839d05be 0x144c006401780da 0x1eb430580e6803f) (w 0x39c39940238dee 0x6a017c6ef1366 0x88c01582050a2a 0xbc01180251132))) (q (q (w 0x7c009800d001e 0x295c04187148037 0xe7454c85a28073 0x37c04d807f0072) (w 0x8c017801b006e 0x19bc44c82230872 0x11cc00380250cca 0x340078013003e)) (q (w 0x1f2006c00d0a22 0x7040cf40138382 0x7e0e085228037 0x17a011c1c10bad) (w 0x7040b1402f8382 0xe60e08078806f 0x5200cc1c50031 0x99a00ac0070182)))) (q (q (q (w 0xe0c3888793081e 0x3437a85190f2e 0x16c2e0403d800e 0x31407e81810b92) (w 0x9400e8031011e 0x12bc0f280430222 0x3c3d087a50166 0x1bc01e87a90a2e)) (q (w 0x3c428c87970706 0x1cb43ce874b0f26 0x1c3d187110dea 0x964014401d801a) (w 0x400a848d026e 0x1ea41fd81270146 0x1ffc17781e50082 0x4bc3d2804d0206))) (q (q (w 0xcc33986af0a26 0x1e8438886f50042 0x13442398007001a 0x3c3d44015803a) (w 0x1241c7840f0f4a 0x1e6c21f80070436 0x1c4437a872d002a 0x1474003800d0f26)) (q (w 0x2b5c2a18094801f 0x1b24329817b1436 0x40428087006a 0x100c20784390886) (w 0xfc35f8409081a 0x1cb43ce806d01ce 0xe0c00e84d10e22 0x3437a800f0f2e))))))))) (q (q (q (q (q (q (w 0x2cd2000c41d000e 0x22dc083851100de 0x1e4c00080070062 0x1bd40078797003a) (w 0x113a000c007001a 0x1e6c072843f0132 0x3c3cb83830002 0x1e4c39686f5003a)) (q (w 0x84c000c007001a 0x3e0798000801b 0x200ac0ef0001 0x3ac000401d853a) (w 0x1061518000807b 0x2022c8d30001 0x1b44000404d8542 0x1560e9800080a7))) (q (q (w 0x202dc2270001 0x594000405d853e 0xbe017800080bf 0x2031c4630001) (w 0x414000406b8332 0x1c606a800080df 0x2030c0610001 0xdc000400b8016)) (q (w 0xe601c8000806f 0x2039c1cf0001 0x47400040198032 0x608f800080eb) (w 0x1e61fa83ad0141 0x1ee04b823d056d 0xfe01f80590085 0x25c28780090035)))) (q (q (q (w 0x10e020804d0462 0x4d4017823f0b71 0x1dc451806680b3 0x14d402f406780ca) (w 0x27c00e809700f6 0x484020401d806e 0x1de178811680bf 0x104038817f00cd)) (q (w 0x25c09a801a80cf 0x45200dc04d0082 0x64009805f017a 0x30c0cd405f80c6) (w 0x845a4804c80c7 0xf4007807680fb 0x17c00540778186 0x16404b804c80bf))) (q (q (w 0x17c00c8059800e 0x242040c51100ff 0xdc020807b02fe 0x20403f80070032) (w 0x4c08a403780be 0x6401b8009017a 0x8c04b40098016 0x1c0268055056e)) (q (w 0x4e0048019000a 0x13f402682570b3d 0x6400d8013000e 0x240028003000e) (w 0x48c090805c8007 0x16001803d002a 0x30c03c83fb0021 0x9444c80bf0076))))) (q (q (q (q (w 0x640038031116e 0x1403b800f0a1e 0x4940ad40098006 0xec00480330d5e) (w 0x22642878101017e 0x6401888b7004a 0x1c0018077001e 0x7400f4009800a)) (q (w 0x6403b8009000e 0xe00580050006 0x11a40b340058a32 0xe400b80670462) (w 0x64010807d0242 0x1340fd804102fe 0x4628980588013 0x10c0348113017d))) (q (q (w 0x1c4033800d00ca 0x1340bf80090022 0x9444c80030082 0x640158031116e) (w 0x9d4002851d000e 0xfec1f840098006 0x2e402482d5073a 0x36c02282550052)) (q (w 0x1474007803d002a 0x24007800500c6 0x2c00180070032 0x2002c0570007) (w 0x24c02d80c30242 0x6007805100e6 0x3c02981f90059 0x12c056811a8013)))) (q (q (q (w 0xbc28381fb01f2 0x4640bb85a30b42 0x9a006c0030032 0x16001820d000a) (w 0x3e38e804f1031 0x4600c806f005d 0xbac08680f907f1 0x11c020805d0252)) (q (w 0x140427280cb00c2 0x1ac2d0827b15b6 0x40ea80750b46 0x4e00580018006) (w 0x16005851d0009 0x69405d81eb0d11 0x1423980158006 0xfa002c00b0026))) (q (q (w 0x5e00180090202 0x2200dc5110a3a 0x14d452a40098006 0x2401385a3001a) (w 0x1400d8473002e 0x42a004c0030026 0x7ec07c86cb028a 0x4406b8177001e)) (q (w 0x11cc00c806d113a 0x144c00980050036 0x1600580030012 0x1e5c193815d0de9) (w 0x6428b851d0056 0x1cb401a879b087e 0x1ea2004c0070006 0x4239801501ba)))))) (q (w 0xd43cd843f0012 0x1c001872d0e22 0xb000a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h48 h55 h59 h61 h79 h80 h94 h95 h96 h97 h111 h112 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2545681 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4142,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1242,(R u48 Z2229 48),Z3546⟩,⟨Z356,(R u96 Z1433 96),(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨Z691,(R u34 Z1802 34),(R u126 Z2787 126),(R Z3912 u72 72)⟩,⟨Z1025,(R u48 Z2019 48),(R Z3093 u59 59),Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1283,(R Z2297 u61 61),Z3594⟩,⟨(R u65 Z450 65),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u119 Z2632 119),Z3808⟩,⟨(R u82 (R u65 Z862 65) 82),Z1855,(R u127 (R u119 Z2852 119) 127),(R Z3936 u76 76)⟩,⟨Z1074,Z2067,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4044⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1329 82),(R u48 Z2342 48),Z3661⟩,⟨(R u79 Z555 79),(R u34 Z1719 34),Z2681,Z3839⟩,⟨Z926,(R Z1900 u97 97),Z2920,(R Z3957 u78 78)⟩,⟨Z1129,(R Z2114 u97 97),Z3328,Z4079⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z1393 u95 95) u123 123),(R u48 (R Z2459 u16 16) 48),Z3719⟩,⟨Z626,Z1766,(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z2968,Z4003⟩,⟨Z1186,(R Z2191 u59 59),Z3452,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1254,(R u48 Z2236 48),Z3566⟩,⟨(R Z378 u16 16),Z1449,Z2594,Z3786⟩,⟨(R Z695 u16 16),Z1824,(R u126 Z2794 126),(R Z3916 u72 72)⟩,⟨Z1039,(R u48 Z2026 48),Z3112,Z4028⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2307,Z3613⟩,⟨Z472,Z1508,Z2647,Z3816⟩,⟨(R u82 Z901 82),Z1867,(R Z2880 u55 55),(R Z3942 u78 78)⟩,⟨(R u18 Z1081 18),Z2083,(R u63 Z3246 63),Z4048⟩⟩,⟨⟨(R u65 Z221 65),(R Z1363 u59 59),(R (R Z2377 u78 78) u112 112),Z3682⟩,⟨(R Z562 u76 76),(R u98 Z1735 98),Z2695,Z3848⟩,⟨Z938,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3982⟩,⟨(R Z1154 u55 55),(R u34 Z2128 34),Z3339,Z4095⟩⟩,⟨⟨Z304,Z1402,Z2499,Z3733⟩,⟨(R Z639 u15 15),Z1780,Z2736,Z3885⟩,⟨(R u18 Z986 18),(R Z1982 u55 55),(R Z2991 u62 62),Z4007⟩,⟨Z1201,Z2198,Z3491,Z4119⟩⟩⟩,⟨⟨⟨⟨Z88,Z4150,Z88,Z88⟩,Z1265,Z2252,Z3575⟩,⟨(R u1 Z421 1),Z1464,(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1829 98),(R u127 (R u119 Z2837 119) 127),(R Z3923 u76 76)⟩,⟨Z1057,Z2040,(R (R Z3119 u123 123) u128 128),Z4032⟩⟩,⟨⟨Z146,(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z516,(R u63 Z1571 63),Z2655,Z3828⟩,⟨(R u82 Z907 82),Z1877,(R u119 Z2886 119),(R Z3947 u78 78)⟩,⟨(R u18 Z1094 18),Z2091,(R u63 (R u48 Z3272 48) 63),Z4055⟩⟩,⟨⟨(R u65 Z232 65),Z1369,(R u63 Z2394 63),Z3688⟩,⟨Z575,(R u98 Z1742 98),Z2700,Z3860⟩,⟨Z960,(R u34 Z1924 34),Z2958,Z3986⟩,⟨Z1161,(R u98 Z2148 98),Z3395,Z4104⟩⟩,⟨⟨(R Z322 u15 15),Z1414,Z2525,Z3756⟩,⟨(R u79 Z659 79),Z1792,(R Z2751 u125 125),(R Z3899 u72 72)⟩,⟨(R u82 Z1007 82),(R u119 Z1996 119),(R u126 Z2998 126),Z4011⟩,⟨(R u96 Z1213 96),(R (R Z2217 u111 111) u123 123),Z3500,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1274,(R (R Z2274 u76 76) u112 112),Z3582⟩,⟨(R u65 Z443 65),(R Z1472 u61 61),(R u119 Z2621 119),Z3801⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),(R u127 (R u119 Z2846 119) 127),(R Z3930 u76 76)⟩,⟨Z1069,(R (R Z2062 u72 72) u112 112),(R Z3123 u128 128),Z4039⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u18 Z1308 18),Z2329,Z3642⟩,⟨(R Z534 u15 15),(R u34 (R u1 Z1663 1) 34),Z2665,Z3832⟩,⟨(R u82 Z914 82),Z1887,(R u119 Z2895 119),(R Z3953 u78 78)⟩,⟨(R u82 Z1114 82),Z2103,Z3321,Z4060⟩⟩,⟨⟨(R u65 Z239 65),(R Z1388 u95 95),(R u48 Z2449 48),Z3706⟩,⟨(R Z591 u16 16),Z1752,Z2719,Z3866⟩,⟨Z965,(R u98 Z1942 98),(R Z2962 u123 123),Z3995⟩,⟨(R u119 Z1174 119),(R u98 Z2158 98),Z3428,Z4109⟩⟩,⟨⟨(R u79 Z344 79),Z1424,(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨(R Z669 u78 78),(R Z1796 u97 97),(R Z2778 u62 62),(R Z3904 u72 72)⟩,⟨(R u82 Z1011 82),(R Z2006 u111 111),Z3015,Z4017⟩,⟨(R Z1231 u72 72),(R (R Z2222 u111 111) u123 123),Z3539,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1247,(R u48 Z2230 48),Z3547⟩,⟨Z365,(R u96 Z1438 96),(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨(R Z692 u16 16),(R u34 Z1811 34),(R u126 Z2788 126),(R Z3913 u72 72)⟩,⟨Z1027,(R u48 Z2020 48),(R Z3094 u59 59),Z4024⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4163,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1285,(R Z2299 u61 61),Z3596⟩,⟨(R u65 Z452 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u119 Z2633 119),Z3809⟩,⟨(R u82 (R u65 Z864 65) 82),Z1856,(R u119 Z2855 119),(R Z3937 u76 76)⟩,⟨Z1075,Z2070,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4045⟩⟩,⟨⟨(R u1 Z207 1),(R Z1337 u94 94),(R u48 Z2344 48),Z3665⟩,⟨(R u79 Z556 79),(R u34 Z1720 34),Z2682,Z3840⟩,⟨Z934,(R Z1901 u97 97),Z2922,(R Z3958 u78 78)⟩,⟨(R Z1151 u55 55),(R Z2115 u97 97),Z3333,Z4081⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1394,(R u48 (R Z2460 u16 16) 48),Z3721⟩,⟨Z627,Z1768,(R u119 Z2727 119),Z3882⟩,⟨(R u18 Z981 18),Z1958,Z2969,Z4004⟩,⟨Z1188,(R Z2193 u59 59),Z3458,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4147,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1256,(R u48 Z2240 48),Z3569⟩,⟨(R Z379 u16 16),Z1450,Z2597,Z3787⟩,⟨(R Z697 u16 16),(R u98 Z1826 98),(R u126 Z2799 126),(R (R Z3918 u76 76) u78 78)⟩,⟨Z1044,(R u48 Z2028 48),Z3113,Z4029⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),Z2309,Z3620⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R (R Z1526 u32 32) u62 62),Z2652,Z3817⟩,⟨(R u82 Z902 82),Z1868,(R Z2881 u55 55),(R Z3943 u78 78)⟩,⟨(R u18 Z1083 18),Z2086,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4051⟩⟩,⟨⟨(R u65 Z225 65),(R Z1364 u59 59),(R u63 (R u48 Z2385 48) 63),Z3683⟩,⟨Z568,(R u98 Z1736 98),Z2696,Z3849⟩,⟨Z948,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨(R Z1155 u55 55),(R u34 Z2134 34),Z3341,Z4097⟩⟩,⟨⟨Z306,Z1403,Z2511,Z3735⟩,⟨(R u79 Z656 79),Z1781,(R u119 Z2738 119),Z3886⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),(R u126 Z2992 126),Z4008⟩,⟨(R Z1203 u32 32),Z2200,Z3493,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4153,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1267,Z2257,Z3577⟩,⟨(R u1 Z424 1),(R Z1469 u61 61),(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨(R u79 Z761 79),(R u98 Z1836 98),(R u127 (R u119 Z2840 119) 127),(R Z3924 u76 76)⟩,⟨Z1058,Z2043,(R (R Z3120 u123 123) u128 128),Z4034⟩⟩,⟨⟨Z158,(R u18 Z1302 18),(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z520,(R (R Z1574 u15 15) u32 32),Z2656,Z3829⟩,⟨(R u82 Z909 82),Z1880,(R u119 Z2888 119),(R Z3949 u78 78)⟩,⟨(R u18 Z1095 18),Z2093,Z3317,Z4057⟩⟩,⟨⟨(R u65 Z233 65),Z1370,(R u63 Z2396 63),Z3697⟩,⟨(R Z587 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2706,Z3861⟩,⟨Z961,(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z3991⟩,⟨(R u119 Z1162 119),(R u98 Z2151 98),Z3397,Z4106⟩⟩,⟨⟨(R u79 Z340 79),(R Z1415 u32 32),(R Z2537 u97 97),Z3758⟩,⟨(R u79 Z660 79),(R Z1793 u97 97),Z2753,(R Z3900 u72 72)⟩,⟨(R u82 Z1008 82),Z1997,(R u126 Z3003 126),Z4012⟩,⟨(R u96 Z1217 96),(R Z2218 u111 111),Z3517,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1277,(R (R Z2275 u76 76) u112 112),Z3585⟩,⟨(R u65 Z446 65),(R Z1473 u61 61),Z2623,Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R u127 (R u119 Z2847 119) 127),(R Z3933 u76 76)⟩,⟨Z1070,(R (R Z2063 u72 72) u112 112),(R u126 Z3220 126),Z4040⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1311,(R u48 Z2330 48),Z3644⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1666 1) 34),Z2671,Z3833⟩,⟨(R u82 (R Z916 u66 66) 82),Z1892,Z2897,(R Z3954 u78 78)⟩,⟨(R u82 Z1115 82),Z2106,Z3323,Z4061⟩⟩,⟨⟨Z244,(R (R Z1389 u95 95) u123 123),(R u48 Z2456 48),Z3708⟩,⟨Z618,Z1763,(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨Z966,(R u98 Z1943 98),(R Z2963 u125 125),Z3996⟩,⟨(R Z1176 u95 95),(R u98 Z2160 98),Z3434,Z4110⟩⟩,⟨⟨(R u79 Z346 79),(R u96 Z1425 96),(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨Z679,(R Z1798 u97 97),(R Z2779 u62 62),(R Z3906 u72 72)⟩,⟨(R u82 Z1012 82),Z2011,Z3071,Z4018⟩,⟨Z1235,Z2223,Z3540,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,Z2233,Z3560⟩,⟨(R Z374 u16 16),(R Z1444 u76 76),(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨(R Z693 u16 16),(R u34 Z1813 34),Z2789,(R Z3914 u72 72)⟩,⟨Z1037,Z2021,(R Z3096 u59 59),Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4165,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1286,(R Z2300 u61 61),Z3602⟩,⟨Z460,(R (R Z1499 u95 95) u125 125),(R u119 Z2639 119),Z3810⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,Z2859,(R Z3938 u76 76)⟩,⟨Z1076,Z2076,(R u63 Z3235 63),Z4046⟩⟩,⟨⟨(R u1 Z212 1),Z1341,(R u126 Z2361 126),Z3670⟩,⟨(R u79 Z557 79),(R u34 Z1723 34),Z2690,Z3841⟩,⟨Z935,(R Z1903 u97 97),(R (R Z2933 u59 59) u61 61),(R Z3959 u78 78)⟩,⟨(R Z1152 u55 55),(R u34 Z2119 34),Z3335,Z4083⟩⟩,⟨⟨Z300,Z1397,(R u48 (R Z2461 u16 16) 48),Z3722⟩,⟨Z628,Z1770,(R u119 Z2730 119),Z3883⟩,⟨(R u18 Z983 18),Z1959,Z2975,Z4005⟩,⟨Z1192,(R Z2195 u59 59),Z3488,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1262,(R u48 Z2241 48),Z3572⟩,⟨Z406,Z1452,Z2604,Z3789⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1827 98),Z2802,(R Z3921 u76 76)⟩,⟨Z1051,(R u48 Z2029 48),Z3117,Z4030⟩⟩,⟨⟨Z139,(R u18 Z1293 18),Z2311,Z3632⟩,⟨Z512,(R u63 Z1566 63),Z2653,Z3823⟩,⟨(R u82 Z903 82),Z1872,(R Z2883 u55 55),(R Z3944 u78 78)⟩,⟨(R u18 Z1087 18),Z2088,(R u63 Z3269 63),Z4053⟩⟩,⟨⟨(R u65 Z227 65),(R Z1366 u59 59),(R u63 (R u48 Z2388 48) 63),Z3684⟩,⟨Z573,(R u98 Z1737 98),Z2697,Z3854⟩,⟨Z951,(R u34 Z1916 34),Z2947,Z3984⟩,⟨Z1156,Z2140,Z3359,Z4099⟩⟩,⟨⟨Z307,Z1404,Z2512,Z3738⟩,⟨(R u79 Z657 79),Z1789,(R u119 Z2739 119),(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),Z2994,Z4009⟩,⟨(R Z1208 u32 32),Z2205,Z3495,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1268,(R (R Z2271 u76 76) u112 112),Z3578⟩,⟨(R u1 Z426 1),(R Z1470 u61 61),(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1837 98),(R u127 (R u119 Z2841 119) 127),(R Z3928 u76 76)⟩,⟨Z1063,(R (R Z2059 u72 72) u112 112),(R Z3121 u123 123),Z4036⟩⟩,⟨⟨Z159,(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z521,(R u96 (R u80 Z1649 80) 96),Z2657,Z3830⟩,⟨(R u82 Z910 82),Z1882,(R u119 Z2889 119),(R Z3950 u78 78)⟩,⟨(R u82 Z1103 82),Z2096,Z3318,Z4058⟩⟩,⟨⟨(R u65 Z237 65),Z1375,(R u63 Z2399 63),Z3703⟩,⟨(R Z588 u16 16),Z1746,Z2707,Z3862⟩,⟨Z963,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z3993⟩,⟨(R u119 Z1168 119),(R u98 Z2154 98),Z3399,Z4107⟩⟩,⟨⟨(R u79 Z341 79),(R Z1420 u32 32),(R Z2538 u97 97),Z3759⟩,⟨Z663,(R Z1794 u97 97),Z2756,(R Z3901 u72 72)⟩,⟨(R u82 Z1009 82),(R u119 Z2000 119),(R u126 Z3004 126),Z4013⟩,⟨(R u96 Z1223 96),(R (R Z2219 u111 111) u123 123),Z3536,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1280,Z2276,Z3591⟩,⟨(R u65 Z447 65),Z1490,(R u119 Z2626 119),Z3805⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u127 (R u119 Z2849 119) 127),(R Z3934 u76 76)⟩,⟨Z1071,Z2064,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4042⟩⟩,⟨⟨Z194,(R u82 Z1316 82),(R u48 Z2331 48),Z3651⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1668 1) 34),Z2673,Z3835⟩,⟨Z917,Z1893,(R Z2911 u128 128),(R Z3955 u78 78)⟩,⟨(R u82 Z1121 82),Z2109,Z3325,Z4062⟩⟩,⟨⟨Z249,(R (R Z1390 u95 95) u123 123),(R u48 (R Z2457 u16 16) 48),Z3716⟩,⟨Z624,Z1764,(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z967,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨Z1182,(R u98 Z2161 98),Z3439,Z4111⟩⟩,⟨⟨(R Z349 u72 72),(R u96 Z1427 96),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z680,Z1799,(R u126 Z2781 126),(R Z3907 u72 72)⟩,⟨Z1021,(R u48 Z2013 48),Z3086,Z4020⟩,⟨Z1236,(R u48 Z2224 48),Z3542,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1251,(R u48 Z2235 48),Z3564⟩,⟨(R Z377 u16 16),Z1447,(R u98 (R u82 Z2587 82) 98),Z3784⟩,⟨(R Z694 u16 16),(R u34 Z1815 34),(R u126 Z2793 126),(R Z3915 u72 72)⟩,⟨Z1038,(R u48 Z2025 48),Z3111,Z4027⟩⟩,⟨⟨(R u65 Z128 65),Z1287,(R Z2302 u61 61),Z3606⟩,⟨Z471,Z1506,(R Z2644 u123 123),Z3813⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2872,(R Z3941 u78 78)⟩,⟨(R u18 Z1077 18),Z2077,(R u63 Z3236 63),Z4047⟩⟩,⟨⟨(R u1 Z213 1),Z1343,(R u126 Z2363 126),Z3680⟩,⟨Z558,(R u34 (R Z1729 u2 2) 34),Z2693,Z3847⟩,⟨Z937,Z1905,(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R Z1153 u55 55),(R u34 Z2125 34),Z3337,Z4091⟩⟩,⟨⟨Z303,Z1398,Z2488,Z3724⟩,⟨Z638,Z1777,Z2733,Z3884⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),(R Z2990 u62 62),Z4006⟩,⟨Z1198,(R Z2196 u59 59),Z3489,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4149,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1264,(R u48 Z2242 48),Z3574⟩,⟨(R u1 Z417 1),Z1453,Z2610,Z3791⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1828 98),(R u127 (R u119 Z2834 119) 127),(R Z3922 u76 76)⟩,⟨Z1052,(R u48 Z2031 48),(R (R Z3118 u123 123) u128 128),Z4031⟩⟩,⟨⟨Z141,(R u18 Z1297 18),Z2320,Z3633⟩,⟨Z515,(R u63 Z1568 63),Z2654,Z3826⟩,⟨(R u82 Z906 82),Z1874,(R Z2884 u55 55),(R Z3945 u78 78)⟩,⟨(R u18 Z1089 18),Z2089,(R u63 (R u48 Z3270 48) 63),Z4054⟩⟩,⟨⟨(R u65 Z231 65),(R Z1367 u59 59),(R u63 (R u48 Z2390 48) 63),Z3686⟩,⟨Z574,(R u98 Z1739 98),Z2699,Z3858⟩,⟨Z952,(R u34 Z1922 34),Z2948,Z3985⟩,⟨(R u119 Z1159 119),(R u98 Z2145 98),Z3390,Z4103⟩⟩,⟨⟨Z310,Z1410,Z2513,Z3739⟩,⟨(R u79 Z658 79),Z1790,Z2745,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z1000 82),Z1988,(R u126 Z2997 126),Z4010⟩,⟨(R u96 Z1210 96),Z2211,Z3496,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1273,(R (R Z2272 u76 76) u112 112),Z3579⟩,⟨(R u65 Z437 65),(R Z1471 u61 61),(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R u127 (R u119 Z2843 119) 127),(R Z3929 u76 76)⟩,⟨Z1064,(R (R Z2061 u72 72) u112 112),(R (R Z3122 u123 123) u128 128),Z4038⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z522,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2664,Z3831⟩,⟨(R u82 Z912 82),Z1886,(R u119 Z2892 119),(R Z3951 u78 78)⟩,⟨(R u82 Z1109 82),Z2102,Z3319,Z4059⟩⟩,⟨⟨(R u65 Z238 65),Z1381,(R u48 Z2446 48),Z3704⟩,⟨(R Z590 u16 16),Z1751,Z2710,Z3863⟩,⟨Z964,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z3994⟩,⟨(R u119 Z1171 119),(R u98 Z2157 98),Z3427,Z4108⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1421 96),(R Z2539 u97 97),Z3760⟩,⟨Z664,(R Z1795 u97 97),Z2757,(R Z3902 u72 72)⟩,⟨(R u82 Z1010 82),(R u119 Z2003 119),(R u126 Z3010 126),Z4014⟩,⟨(R u96 Z1226 96),(R (R Z2221 u111 111) u123 123),Z3538,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4160,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1282,Z2281,Z3593⟩,⟨(R u65 Z449 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u119 Z2627 119),Z3806⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,(R u127 (R u119 Z2850 119) 127),(R Z3935 u76 76)⟩,⟨Z1072,Z2065,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4043⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R u48 Z2333 48),Z3654⟩,⟨Z554,(R u34 (R u1 Z1669 1) 34),Z2678,Z3837⟩,⟨Z922,Z1898,Z2912,(R Z3956 u78 78)⟩,⟨(R Z1126 u94 94),(R Z2112 u97 97),Z3327,Z4063⟩⟩,⟨⟨Z261,(R (R Z1392 u95 95) u123 123),(R u48 (R Z2458 u16 16) 48),Z3718⟩,⟨Z625,Z1765,(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z2965,Z3998⟩,⟨Z1185,Z2170,Z3445,Z4112⟩⟩,⟨⟨Z354,Z1429,(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨Z681,(R u34 Z1801 34),Z2783,(R Z3908 u72 72)⟩,⟨Z1023,(R u48 Z2016 48),(R Z3092 u59 59),Z4022⟩,⟨Z1239,(R u48 Z2228 48),Z3543,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
