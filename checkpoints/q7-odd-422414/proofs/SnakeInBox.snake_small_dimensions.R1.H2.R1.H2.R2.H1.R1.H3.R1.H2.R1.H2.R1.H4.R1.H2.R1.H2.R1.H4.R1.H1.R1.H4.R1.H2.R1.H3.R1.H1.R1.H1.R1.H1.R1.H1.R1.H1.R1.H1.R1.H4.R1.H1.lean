import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105563317338136) (lf 155655) (lf 155655)) (lf 12416524425) (lf 62127843434513) (lf 132506990739664)) (node (node (lf 927820697673220230) (lf 13825851470) (lf 927820697673220230) (lf 927820697673220230)) (lf 16308936883) (lf 66526426882121) (lf 136905641238745)) (node (node (lf 48929945329673) (lf 131956025983066) (lf 48929945329673) (lf 48929945329673)) (lf 9150418326558640242840) (lf 15101321423) (lf 3211559)) (node (lf 53328528777233) (lf 15638143177) (lf 66528037642313) (lf 3309929))) (node (node (node (lf 9597689991) (lf 10469687324) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 132505178546321) (lf 135805995344051)) (node (node (lf 114909770817679) (lf 119858981978166) (lf 114909770817679) (lf 114909770817679)) (lf 1499191) (lf 1794139) (lf 1711436585662906428)) (node (node (lf 1269787) (lf 16913309820) (lf 1269787) (lf 1269787)) (lf 4362543153) (lf 123709622460577) (lf 3547567)) (node (lf 1008894837687255184) (lf 120410416455883) (lf 9150634525732254580904) (lf 3539313))) (node (node (node (lf 900812294652559497) (lf 15033171998) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768655502) (lf 133605361344659) (lf 139104933028083)) (node (node (lf 12013723795) (lf 15369502784) (lf 12013723795) (lf 12013723795)) (lf 828762948696850582) (lf 999920078253867162) (lf 3326211)) (node (lf 51131384569883) (lf 1876173) (lf 827491) (lf 3490127)) (node (lf 1482925) (lf 14027432139) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 918820095555379338) (lf 1335382) (lf 918820095555379338) (lf 918820095555379338)) (lf 106114751766673) (lf 16443482325) (lf 16712130791)) (node (node (lf 17044108140551) (lf 131955220676686) (lf 17044108140551) (lf 17044108140551)) (lf 106115288719541) (lf 123709890978005) (lf 3522841)) (node (lf 2080595991) (lf 126457260597382) (lf 135805324288167) (lf 3375457)) (node (lf 127005875298439) (lf 122609573945547) (lf 9298240007368016167116) (lf 105562780467216)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 1342096881098178570) (lf 62127843385361) (lf 132506722107568)) (node (node (lf 26939175854089) (lf 1425509) (lf 26939175854089) (lf 26939175854089)) (lf 8929043885775664726162) (lf 66526963769417) (lf 1121531563521933528)) (node (node (lf 84628054252200188107210772) (lf 15369764960) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1458346) (lf 1585320401323098192) (lf 3391789)) (node (lf 53330676293657) (lf 1663051) (lf 136905372803303) (lf 3441003))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 8855446076609772716176) (lf 1108019665060905138)) (node (node (lf 7674638247921714299016) (lf 126456051843126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825655831) (lf 1558296054712647706) (lf 16980541676)) (node (node (lf 50029859659795) (lf 136354877866086) (lf 50029859659795) (lf 50029859659795)) (lf 12953518240) (lf 1013431976446263456) (lf 3293509)) (node (lf 417827) (lf 120410416439435) (lf 1630362445917470762) (lf 3473779))) (node (node (node (lf 11476770955) (lf 15704342558) (lf 11476770955) (lf 11476770955)) (lf 62125695639569) (lf 5973385299) (lf 139104664576181)) (node (node (lf 14161436819) (lf 133053792796736) (lf 14161436819) (lf 14161436819)) (lf 1107986125593821334) (lf 1810525) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 47834058006599) (lf 1876195) (lf 3408215)) (node (lf 1368103) (lf 14832771277) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 17043571204107) (lf 1876003) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607913) (lf 48934106587207) (lf 16577781943)) (node (node (lf 47832447000599) (lf 15033172054) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719513) (lf 139103053766861) (lf 3522845)) (node (lf 1318945) (lf 7047028807) (lf 1108013067185963206) (lf 3490145)) (node (lf 1384489) (lf 999913480378728646) (lf 9298240007367613317292) (lf 123154966773776)))) (node (node (node (node (lf 89070240874630) (lf 136349643374616) (lf 89070240874630) (lf 89070240874630)) (lf 129204227498123) (lf 123709085573321) (lf 1666395641519816754)) (node (node (lf 44533509398541) (lf 16107552880) (lf 44533509398541) (lf 44533509398541)) (lf 7852204085) (lf 123709622493337) (lf 1121530463204868280)) (node (node (lf 119307817394327) (lf 133055940280416) (lf 119307817394327) (lf 119307817394327)) (lf 68723839311901) (lf 12986944727638820388896) (lf 3277107)) (node (lf 106113677893777) (lf 58829040082955) (lf 136904835915945) (lf 3309933))) (node (node (node (lf 13356032135) (lf 1335326) (lf 13356032135) (lf 13356032135)) (lf 1062946280693907596) (lf 63227623530515) (lf 68727597867123)) (node (node (lf 3422724115) (lf 136351656640566) (lf 3422724115) (lf 3422724115)) (lf 135802102669491) (lf 122610379350171) (lf 2023647)) (node (node (lf 10537361547) (lf 136355146301546) (lf 10537361547) (lf 10537361547)) (lf 614467) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 1466531) (lf 1053955576194228362) (lf 130307900334251) (lf 3252619))) (node (node (node (lf 13624270987) (lf 16912449566) (lf 13624270987) (lf 13624270987)) (lf 97318524526737) (lf 7852499029) (lf 136905641074869)) (node (node (lf 29139004497941) (lf 1876035) (lf 29139004497941) (lf 29139004497941)) (lf 31339772715033) (lf 68725718605853) (lf 3244303)) (node (lf 121506572230805) (lf 47834057990151) (lf 1892455) (lf 3539287)) (node (lf 96218610196615) (lf 15906480269) (lf 132507057873069) (lf 3539325))) (node (node (node (lf 43432789794827) (lf 16107044899) (lf 43432789794827) (lf 43432789794827)) (lf 8855301943827363070096) (lf 1540278906820018198) (lf 66528306077753)) (node (node (lf 100615582834835) (lf 16107044950) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 139103322218701) (lf 3473695)) (node (lf 35736342749209) (lf 7047159881) (lf 1108013067185733798) (lf 3309923)) (node (lf 7046897705) (lf 999912930287337614) (lf 1657386792527921232) (lf 131951059927056)))) (node (node (node (node (lf 2617434119) (lf 11678220316) (lf 2617434119) (lf 2617434119)) (lf 15771984011) (lf 132505178595473) (lf 135806129692883)) (node (node (lf 82209907429036952849072136) (lf 105565330604086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16443154611) (lf 136903761928345) (lf 68727329235005)) (node (node (lf 7969822190145161576596) (lf 15705350250) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 532535) (lf 123710025179297) (lf 3277117)) (node (lf 123705863905425) (lf 58829979607051) (lf 136904835670185) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 548894) (lf 40133852274697) (lf 40133852274697)) (lf 96218744414351) (lf 102158438020455122562727954) (lf 68727597867093)) (node (node (lf 10403094675) (lf 12885606464) (lf 10403094675) (lf 10403094675)) (lf 100617327796375) (lf 122610245066907) (lf 3195139)) (node (node (lf 981870491076804746) (lf 138554572243056) (lf 981870491076804746) (lf 981870491076804746)) (lf 11953940565911115726914) (lf 1053968771944571042) (lf 3359055)) (node (lf 1417379) (lf 6241755211) (lf 129758144315562) (lf 3449251))) (node (node (node (lf 15944059559947) (lf 12215148598) (lf 15944059559947) (lf 15944059559947)) (lf 132503030849705) (lf 14295916693) (lf 9150688575524852891828)) (node (node (lf 954862087250813074) (lf 123159127523406) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524816023593) (lf 68725987057693) (lf 3522833)) (node (lf 990879889489084564) (lf 113812943986823) (lf 1612345848116068390) (lf 3473755)) (node (lf 127004935774343) (lf 1504246261309063238) (lf 139104396091597) (lf 9663922192))) (node (node (node (lf 96216999387271) (lf 16912769148) (lf 96216999387271) (lf 96216999387271)) (lf 12282405043) (lf 48934106603545) (lf 1693419987324829752)) (node (node (lf 100065692762246) (lf 123159932829786) (lf 100065692762246) (lf 100065692762246)) (lf 106115288604825) (lf 139103053652125) (lf 3227941)) (node (lf 53330676293663) (lf 15638012103) (lf 62129454243913) (lf 3424615)) (node (lf 15637749927) (lf 53331750412361) (lf 132507057856721) (lf 10200793112))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201251864) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 62128917192781) (lf 132506990739632)) (node (node (lf 1187857) (lf 1425494) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 66526426882073) (lf 136905641238713)) (node (node (lf 48932092846101) (lf 133055537627226) (lf 48932092846101) (lf 48932092846101)) (lf 9150449853405299277976) (lf 14967070927) (lf 3309863)) (node (lf 53330676293661) (lf 14564270217) (lf 66528037642281) (lf 3342697))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 132506252353681) (lf 135805995212979)) (node (node (lf 114910844559501) (lf 123157516910646) (lf 114910844559501) (lf 114910844559501)) (lf 3825655859) (lf 51133398278219) (lf 1711436585126035516)) (node (node (lf 50029859676187) (lf 128658296356966) (lf 50029859676187) (lf 50029859676187)) (lf 11806208974138999439392) (lf 1013431976714764496) (lf 3178821)) (node (lf 1008911880453062800) (lf 129206509478091) (lf 9150666052578913616040) (lf 3359091))) (node (node (node (lf 5033287691) (lf 827422) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 119860996235410) (lf 136905641320661)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (lf 1107986675685277862) (lf 999920078253801626) (lf 3350935)) (node (lf 51131384602653) (lf 1876181) (lf 860261) (lf 3539279)) (node (lf 1876141) (lf 14832738507) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 918828891648401546) (lf 14630469667) (lf 918828891648401546) (lf 918828891648401546)) (lf 132504104607917) (lf 14832803989) (lf 16712130743)) (node (node (lf 30238650343447) (lf 133054732320846) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 123709890977997) (lf 3244315)) (node (lf 2080595983) (lf 126457663250566) (lf 128108608413863) (lf 3408225)) (node (lf 6715398561535624495238) (lf 114912858300559) (lf 9298240007368016167084) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (lf 11745468587) (lf 62128917192721) (lf 1990771)) (node (node (lf 26940249612303) (lf 1876142) (lf 26940249612303) (lf 26940249612303)) (lf 1482805) (lf 66526963769369) (lf 1121531563521933496)) (node (node (lf 84628054252200188107210760) (lf 126458870415456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1458330) (lf 1585320401323098144) (lf 3522861)) (node (lf 53330676293649) (lf 50033081294923) (lf 132506789404873) (lf 3457387))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 1728595) (lf 1099011914909499570)) (node (node (lf 7674638256168252850316) (lf 128655075131446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405351) (lf 1558296054712582170) (lf 16980541660)) (node (node (lf 50029859659787) (lf 138553901154406) (lf 50029859659787) (lf 50029859659787)) (lf 12953452704) (lf 1013430876934635680) (lf 3342661)) (node (lf 811043) (lf 129206509461643) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 13624254603) (lf 16107044894) (lf 13624254603) (lf 13624254603)) (lf 62126769446929) (lf 5704933397) (lf 134706483601589)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1515577) (lf 68725987057755) (lf 3408135)) (node (lf 85837127663781805736280076) (lf 56630151028807) (lf 1908965) (lf 3424599)) (node (lf 30239321546759) (lf 15906513101) (lf 110016382146554406048989228) (lf 3441021))) (node (node (node (lf 43431850270731) (lf 1876131) (lf 43431850270731) (lf 43431850270731)) (lf 132503030800529) (lf 1540279456911474758) (lf 1117028513516142774)) (node (node (lf 47830836371475) (lf 1876054) (lf 47830836371475) (lf 47830836371475)) (lf 136902151184567) (lf 139103053766813) (lf 3359007)) (node (lf 35736342749213) (lf 4899528713) (lf 1108013067185963174) (lf 3514795)) (node (lf 3288670247) (lf 936862535504150670) (lf 1974385) (lf 15369109520)))) (node (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 11745452171) (lf 132505178595529) (lf 1666395641519685682)) (node (node (lf 82208726765350394861289480) (lf 16241770610) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7852236853) (lf 136903762026649) (lf 2072701)) (node (node (lf 119307817394325) (lf 136354475212896) (lf 119307817394325) (lf 119307817394325)) (lf 68723570810909) (lf 123710025212121) (lf 3309875)) (node (lf 123705863938193) (lf 58829979639883) (lf 136905372803273) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 1425438) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 63228026216531) (lf 66528306159701)) (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 121510733439131) (lf 2015454)) (node (node (lf 14698127515) (lf 138554169589866) (lf 14698127515) (lf 14698127515)) (lf 680003) (lf 106994141352965631956762658) (lf 3244363)) (node (lf 1859747) (lf 1053962173263995018) (lf 130307900137643) (lf 3375481))) (node (node (node (lf 11476885643) (lf 1425443) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 14564368595) (lf 139104664330421)) (node (node (lf 46731190542357) (lf 16107044931) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136281) (lf 68725987057749) (lf 3375377)) (node (lf 121506572230797) (lf 56630151012359) (lf 57731273482311) (lf 3359067)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 139104127639757) (lf 3383707))) (node (node (node (lf 9961593089371192508422) (lf 16107462768) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1466419) (lf 1777753) (lf 1693419988130267224)) (node (node (lf 100615582834823) (lf 16241279062) (lf 100615582834823) (lf 100615582834823)) (lf 106115288703129) (lf 123709890863261) (lf 3522847)) (node (lf 53328528793625) (lf 7047028745) (lf 1108012517094375590) (lf 3342691)) (node (lf 11879653543) (lf 1712209) (lf 1657386792527921200) (lf 133050571571216)))) (node (node (node (node (lf 4764917767) (lf 100066027552796) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 132506252353741) (lf 135806129692851)) (node (node (lf 82209907429036952849055752) (lf 12214362166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12416622741) (lf 1117015867454554312) (lf 68726792364093)) (node (node (lf 7969822186296669536392) (lf 16108003440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 532511) (lf 123710025113761) (lf 3350935)) (node (lf 123708011454617) (lf 99739700883462732043010058) (lf 9150666052579048063176) (lf 3457393))) (node (node (node (lf 756688309946753158) (lf 13825064990) (lf 756688309946753158) (lf 756688309946753158)) (lf 792729753094504590) (lf 133605361361107) (lf 68727597867061)) (node (node (lf 12013707411) (lf 119859653066816) (lf 12013707411) (lf 12013707411)) (lf 135801968418983) (lf 122610245001371) (lf 3227907)) (node (node (lf 1286173) (lf 136355683172466) (lf 1286173) (lf 1286173)) (lf 1679561) (lf 1089997568963535010) (lf 3408207)) (node (lf 1417385) (lf 7315497035) (lf 1062978719843958954) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 12885426211) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783057) (lf 14832836821) (lf 9298262528114529304756)) (node (node (lf 954862087519248530) (lf 15369617486) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524816023577) (lf 68725718556701) (lf 3375385)) (node (lf 990879889489084556) (lf 127007083520135) (lf 1612345298024710182) (lf 3490139)) (node (lf 100617059360903) (lf 1504246261309063182) (lf 139104396091565) (lf 10939924496))) (node (node (node (lf 113811198713999) (lf 12215238710) (lf 113811198713999) (lf 113811198713999)) (lf 100617462112403) (lf 53332287348809) (lf 136905775554777)) (node (node (lf 1253401) (lf 14630559834) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 8265136760400524181660) (lf 3260709)) (node (lf 18143888220177) (lf 13490512009) (lf 62129454243881) (lf 3457383)) (node (lf 12416589993) (lf 62127843434569) (lf 132507057856689) (lf 10939990040))))) (node (node (node (node (node (lf 1138823) (lf 123155503644696) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 62127843418129) (lf 1085497268139327664)) (node (node (lf 26939175854093) (lf 14631157850) (lf 26939175854093) (lf 26939175854093)) (lf 16308953267) (lf 66526963769429) (lf 136905641107641)) (node (node (lf 84626873552489231146975240) (lf 136354072559706) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12013887643) (lf 123160269373646) (lf 3162411)) (node (lf 35736342700049) (lf 15638012041) (lf 62129453998121) (lf 3359083))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 8265082710607389065360) (lf 1108019665061036242)) (node (node (lf 114910844559497) (lf 12214640694) (lf 114910844559497) (lf 114910844559497)) (lf 31339772796951) (lf 50033349713947) (lf 139104664527069)) (node (node (lf 50029725442067) (lf 131956831289446) (lf 50029725442067) (lf 50029725442067)) (lf 106115288670369) (lf 1013431976714764448) (lf 3227973)) (node (lf 319523) (lf 129207314784459) (lf 1925227) (lf 3391859))) (node (node (node (lf 5033385995) (lf 1875998) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 133055135768722) (lf 136905641320629)) (node (node (lf 12013756563) (lf 128655746220096) (lf 12013756563) (lf 12013756563)) (lf 1107986675685277846) (lf 990912328639266970) (lf 3482023)) (node (lf 51131384569877) (lf 125358554317000) (lf 893029) (lf 3342675)) (node (lf 1876149) (lf 15906480331) (lf 68726792478765) (lf 3375485))) (node (node (node (lf 918828892453707914) (lf 14631067738) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030833297) (lf 16443416725) (lf 16577880295)) (node (node (lf 47830836387863) (lf 136353267253326) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 139103322218715) (lf 3277083)) (node (lf 2080563215) (lf 1646665) (lf 135805190037671) (lf 3440993)) (node (lf 8486285992611741450374) (lf 122609439695047) (lf 8855504637150434525356) (lf 9664380944)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (lf 11611234443) (lf 123709085573325) (lf 64329148555347)) (node (node (lf 26939175837705) (lf 15436464230) (lf 26939175837705) (lf 26939175837705)) (lf 7852171315) (lf 66526426767385) (lf 1121531563521802424)) (node (node (lf 84628054252200188107194376) (lf 128657893703776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1392794) (lf 1585320401323032608) (lf 3211569)) (node (lf 88521223381137) (lf 58829174317131) (lf 132506789404841) (lf 3506539))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 50033618231379) (lf 1108019114164240562)) (node (node (lf 7674638256168252833928) (lf 131953610063926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107957927) (lf 1558295504352788506) (lf 16980476124)) (node (node (lf 10404368998033136959498) (lf 131957099724906) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 106115221553312) (lf 1859683) (lf 3162439)) (node (lf 1368227) (lf 129207314768011) (lf 1630361895557480490) (lf 3539315))) (node (node (node (lf 10403045515) (lf 16241279006) (lf 10403045515) (lf 10403045515)) (lf 11215908654132547092496) (lf 6241853525) (lf 139104933028053)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 31339772813337) (lf 53332555816989) (lf 3424519)) (node (lf 85837127663781805736230924) (lf 56630687899719) (lf 1941733) (lf 3473751)) (node (lf 10846928731713944436742) (lf 15906611405) (lf 139104396091627) (lf 3473789))) (node (node (node (lf 43431850270727) (lf 15436374118) (lf 43431850270727) (lf 43431850270727)) (lf 132504104607889) (lf 1540279456911474710) (lf 2039929)) (node (node (lf 47830836371463) (lf 15435874390) (lf 47830836371463) (lf 47830836371463)) (lf 101717107875993) (lf 139103322218709) (lf 3408159)) (node (lf 53328528793629) (lf 5973352521) (lf 1044962122311188646) (lf 3539297)) (node (lf 3825606697) (lf 999913480378728590) (lf 62129722695729) (lf 126453501706256)))) (node (node (node (node (lf 1543626759) (lf 10469228572) (lf 1543626759) (lf 1543626759)) (lf 15772016811) (lf 132506252353743) (lf 1666395090623021106)) (node (node (lf 82209907356971112272592904) (lf 16644423800) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12416622771) (lf 136904298930377) (lf 68727329366109)) (node (node (lf 119309428072601) (lf 138553498501216) (lf 119309428072601) (lf 119309428072601)) (lf 68723570745373) (lf 123710025212113) (lf 3211577)) (node (lf 123708011454621) (lf 50033081278475) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 13745036271623) (lf 12214255646) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510351) (lf 50033618214931) (lf 66528306159669)) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (lf 135802102669479) (lf 121510733373595) (lf 3162371)) (node (node (lf 14698111123) (lf 133057014022256) (lf 14698111123) (lf 14698111123)) (lf 811075) (lf 106994141370980030466244642) (lf 3342667)) (node (lf 10773348927599370633250) (lf 1053962173398212746) (lf 129758144512202) (lf 3408249))) (node (node (node (lf 13624369291) (lf 1425571) (lf 13624369291) (lf 13624369291)) (lf 106114751783081) (lf 14832804051) (lf 9298276040563618513108)) (node (node (lf 86321931657363) (lf 13825130574) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023605) (lf 53332555767837) (lf 3457297)) (node (lf 720662262378037388) (lf 98531217785703672605851654) (lf 1612345848116297798) (lf 3391835)) (node (lf 100616656707719) (lf 1695823) (lf 139104127639725) (lf 83572547584016))) (node (node (node (lf 9961593097067773902854) (lf 16241680498) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 63225610002451) (lf 53332287348821) (lf 1693419988130267192)) (node (node (lf 83573018345606) (lf 16643981398) (lf 83573018345606) (lf 83573018345606)) (lf 136902151184565) (lf 139103322218653) (lf 3178789)) (node (lf 35736342749201) (lf 14027399367) (lf 1908841) (lf 3359079)) (node (lf 12416524455) (lf 53331750412365) (lf 1657386792527724592) (lf 136349106503696)))) (node (node (node (node (lf 4765048839) (lf 105563585773596) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 132505178579089) (lf 134706483716275)) (node (node (lf 97316511015053) (lf 113261912113206) (lf 97316511015053) (lf 97316511015053)) (lf 16443187381) (lf 1008925627771322520) (lf 1711436585663037532)) (node (node (lf 7969822190145161576584) (lf 16242221170) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 450591) (lf 123709890961569) (lf 3375425)) (node (lf 123708011454609) (lf 99740291179273090748661770) (lf 9150666052579048063144) (lf 3482023))) (node (node (node (lf 900812294115631238) (lf 704542) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 120410819158163) (lf 112434528969722038816768052)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (lf 135801968418967) (lf 120410684874907) (lf 3260675)) (node (node (lf 33537319477275) (lf 138554706460786) (lf 33537319477275) (lf 33537319477275)) (lf 1745097) (lf 1089999767986790562) (lf 3440975)) (node (lf 1482921) (lf 6241787981) (lf 129207784521898) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607919) (lf 16443449557) (lf 9298276040562678857908)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 68725718491165) (lf 3424537)) (node (lf 990878240020267148) (lf 127007486173319) (lf 128108608643239) (lf 3244381)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 132507057627309) (lf 11678122000))) (node (node (node (lf 113811198697611) (lf 12886327360) (lf 113811198697611) (lf 113811198697611)) (lf 133602945179827) (lf 66526963769431) (lf 136905775456473)) (node (node (lf 31338296188951) (lf 15369715802) (lf 31338296188951) (lf 31338296188951)) (lf 136902151184537) (lf 9298154428528259072156) (lf 3309861)) (node (lf 53328528777241) (lf 14564335817) (lf 66527500755017) (lf 3506535)) (node (lf 11879653513) (lf 62128917192783) (lf 132507057660081) (lf 11678187544))))) (node (node (node (node (node (lf 1204359) (lf 15369175064) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 62128917192777) (lf 132506990543024)) (node (node (lf 44531361898509) (lf 15033811040) (lf 44531361898509) (lf 44531361898509)) (lf 16308920467) (lf 66526426865689) (lf 136904835801273)) (node (node (lf 84628054144109948558278664) (lf 138553095848026) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11946770586) (lf 1843297) (lf 3309867)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 108807751456828358694338600) (lf 3391851))) (node (node (node (lf 10134610055) (lf 15369207836) (lf 10134610055) (lf 10134610055)) (lf 90673421238059478307651596) (lf 8855378520966094717072) (lf 1108019665061036210)) (node (node (lf 114910844690577) (lf 15369420854) (lf 114910844690577) (lf 114910844690577)) (lf 3825655847) (lf 1558296054712647754) (lf 139104597410012)) (node (node (lf 50029725442059) (lf 133056342933606) (lf 50029725442059) (lf 50029725442059)) (lf 12953518256) (lf 1013431976714698912) (lf 3260741)) (node (lf 352291) (lf 129207314800843) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 5033517067) (lf 15435874334) (lf 5033517067) (lf 5033517067)) (lf 62125695672337) (lf 1744981) (lf 139104664576213)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 1107986675685179542) (lf 999919527894007962) (lf 3547567)) (node (lf 51131384569869) (lf 1630279) (lf 958565) (lf 3359063)) (node (lf 1026919682631073954) (lf 13758980237) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (lf 106114751733905) (lf 9003002018649834406036) (lf 16577880247)) (node (node (lf 47830433718279) (lf 138552290541646) (lf 47830433718279) (lf 47830433718279)) (lf 106115288719529) (lf 139103053766869) (lf 3490077)) (node (lf 10551681742394114621454) (lf 5973286983) (lf 127008828350631) (lf 3473761)) (node (lf 8486322021408760414342) (lf 122609439662223) (lf 9298226494919463764140) (lf 119856431841296)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 15772000427) (lf 132505178595533) (lf 1666395641519816786)) (node (node (lf 44531361882121) (lf 15704899690) (lf 44531361882121) (lf 44531361882121)) (lf 4094107701) (lf 136904298930389) (lf 1121531562716496056)) (node (node (lf 88520954929301) (lf 131956428636256) (lf 88520954929301) (lf 88520954929301)) (lf 11946770586) (lf 1585320401054597152) (lf 3162419)) (node (lf 106113677893785) (lf 58829979623499) (lf 136904835915977) (lf 3539307))) (node (node (node (lf 13355901063) (lf 286750) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 63227757764691) (lf 2007157)) (node (node (lf 1204243) (lf 133053121708086) (lf 1204243) (lf 1204243)) (lf 101717107957911) (lf 122610379350227) (lf 139104597410012)) (node (node (lf 10537361555) (lf 133056611369066) (lf 10537361555) (lf 10537361555)) (lf 581699) (lf 63229100089443) (lf 3342663)) (node (lf 1400995) (lf 981897982156300426) (lf 130307900334283) (lf 3309941))) (node (node (node (lf 11476787339) (lf 16643981342) (lf 11476787339) (lf 11476787339)) (lf 106114751783085) (lf 7852466261) (lf 139104933028021)) (node (node (lf 15944596496403) (lf 14630469699) (lf 15944596496403) (lf 15944596496403)) (lf 66524816023607) (lf 68725718605901) (lf 3211535)) (node (lf 121506840682651) (lf 56630687948871) (lf 2007269) (lf 3490135)) (node (lf 100617059377319) (lf 14832738445) (lf 132507057873101) (lf 3506557))) (node (node (node (lf 43432789811215) (lf 15704809578) (lf 43432789811215) (lf 43432789811215)) (lf 8855234388183685070992) (lf 1540279456911376406) (lf 66528306077785)) (node (node (lf 47832447049751) (lf 15704342614) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297257) (lf 123709890928797) (lf 3440927)) (node (lf 18144022437905) (lf 7047094345) (lf 9076843046387410583718) (lf 3162467)) (node (lf 7046832169) (lf 999913480378695822) (lf 62129454063665) (lf 128652524994576)))) (node (node (node (node (lf 4764852231) (lf 10940022812) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 123709085573265) (lf 135806129692899)) (node (node (lf 82209907429036952849072140) (lf 16912859260) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12148170901) (lf 136904298930329) (lf 68727329366077)) (node (node (lf 119309428007049) (lf 15436914790) (lf 119309428007049) (lf 119309428007049)) (lf 11658630518499183001628) (lf 123710025212065) (lf 3244349)) (node (lf 106113677861009) (lf 58829174300683) (lf 132506789159081) (lf 3408241))) (node (node (node (lf 22541666230281) (lf 12885426206) (lf 22541666230281) (lf 22541666230281)) (lf 97318524477583) (lf 63227757748243) (lf 68727329415221)) (node (node (lf 5570453523) (lf 113262583201856) (lf 5570453523) (lf 5570453523)) (lf 135802102669463) (lf 122610245066955) (lf 3187075)) (node (node (lf 14698111115) (lf 136355548954736) (lf 14698111115) (lf 14698111115)) (lf 630857) (lf 133606435250403) (lf 3457357)) (node (lf 1384611) (lf 1679437) (lf 129758144512170) (lf 3424633))) (node (node (node (lf 13624500363) (lf 12214255651) (lf 13624500363) (lf 13624500363)) (lf 97318524493969) (lf 16443416787) (lf 9298276040563618513076)) (node (node (lf 954848893111279762) (lf 119860592590926) (lf 954848893111279762) (lf 954848893111279762)) (lf 66524279119897) (lf 68725987057741) (lf 3490065)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 1612345848116297766) (lf 3440987)) (node (lf 127005875314855) (lf 43435743043599) (lf 130307900154029) (lf 85771570872336))) (node (node (node (lf 96216999387275) (lf 16644333688) (lf 96216999387275) (lf 96216999387275)) (lf 11289650596080848748562) (lf 66526426882133) (lf 1693419988130136120)) (node (node (lf 100065759912082) (lf 16912449622) (lf 100065759912082) (lf 100065759912082)) (lf 136901614280857) (lf 139103053717661) (lf 3195173)) (node (lf 53328528793617) (lf 14564270279) (lf 66528037642343) (lf 3408231)) (node (lf 11342766217) (lf 62127843434573) (lf 1657386792259289136) (lf 138548129792016)))) (node (node (node (node (lf 79187223900077411688054791) (lf 113260167282716) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288703019) (lf 132506252353737) (lf 134706483585203)) (node (node (lf 97317584773263) (lf 12214517814) (lf 97317584773263) (lf 97317584773263)) (lf 1098979476296319124) (lf 1117012018828214424) (lf 1711436585663037500)) (node (node (lf 7969822190145161560200) (lf 16644874360) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1581121) (lf 123709890896033) (lf 3522881)) (node (lf 864779649611399312) (lf 99740291233316286277107722) (lf 8855486620552901755048) (lf 3506545))) (node (node (node (lf 900812294652502150) (lf 14630469662) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688270) (lf 133604958691475) (lf 112434676543674628493180980)) (node (node (lf 10403111059) (lf 12885729344) (lf 10403111059) (lf 10403111059)) (lf 135801968320663) (lf 999920078253867210) (lf 3293443)) (node (node (lf 15944730714125) (lf 138555109113976) (lf 15944730714125) (lf 15944730714125)) (lf 1745101) (lf 1876069) (lf 3457359)) (node (lf 1876137) (lf 100344827939109294114947084) (lf 1941613) (lf 3539321))) (node (node (node (lf 774704907479523466) (lf 13825761358) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030849681) (lf 14564368533) (lf 16712130803)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 94298575369917379513745432) (lf 105181121517887267174711324) (lf 3490073)) (node (lf 990879889489035404) (lf 113263121064070) (lf 135805324288199) (lf 3318163)) (node (lf 127005338427527) (lf 1504245711217672206) (lf 139104127393965) (lf 100065222246416))) (node (node (node (lf 113811198697607) (lf 1425475) (lf 113811198697607) (lf 113811198697607)) (lf 12148170899) (lf 53332287348761) (lf 136905775456441)) (node (node (lf 48929945346057) (lf 128657491050586) (lf 48929945346057) (lf 48929945346057)) (lf 136901614182553) (lf 15101321435) (lf 3326245)) (node (lf 35736342732817) (lf 15638077641) (lf 66527500754985) (lf 3211625)) (node (lf 15637815465) (lf 53331750412305) (lf 132506789224625) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25063ee824b10f9 0xd124a1c3fd07b1 0xdd41f6494586fa 0x25042fb494787e2) (w 0x25263e987749283 0x244a4a5c7d30dd5 0x1c7a4a6c90b0aee 0x1ee43db471f8d8e)) (q (w 0x25463dc8798929f 0x14dc2b449538f6e 0x255e18c887a92ab 0x1d924acc94b0f65) (w 0x25763db895b8f72 0x258633b895f8a1e 0x19ca125c24b0bed 0x1f4c3d949638aee))) (q (q (w 0x259e3e9876092cb 0x15544b4c9490f65 0x1bf24b5c57712c6 0xce40da87290ebe) (w 0x25be362877a92db 0x168a4b8c3a7097d 0x1f4c3ca497383f2 0x1b1e36386f292eb)) (q (w 0x90a36bc76b0dad 0xa1416246f3842a 0x3cc0ed82c692ef 0x25ee090830c92f3) (w 0xfba4bec2850611 0x854419497f868e 0x260e0e482c89303 0x261620581870a1d)))) (q (q (q (w 0x226644c831d106d 0x1fa24a0c5771281 0x420bac17902ea 0x1c3a4c3c1b1050e) (w 0x158c2d0470f8f82 0xa7432e456386f2 0x262e4ba87749313 0x254c2f9498d8be2)) (q (w 0x17042bb898f8cf2 0x264e11686a89323 0x22ec45e84e51199 0x265e2e68600932b) (w 0x71a4ccc1dd0ad5 0x1f243b1499b85e6 0x2184008499d8f8e 0x268636487c4933f))) (q (q (w 0x1cfa4d1c76b0ed1 0x107c29449a58f3a 0x26a63b58740934f 0x1d844d5c7d30ea5) (w 0x21964328010935b 0x424d7c9ab0f89 0x217400849b190f2 0x219e433801090bb)) (q (w 0x26ce27184110689 0x26d627884ed0689 0x1ab44dbc22f0655 0x266e17c899a9373) (w 0x22dc206c40d0689 0x21ac00849bb9182 0x26f63dc874a90d7 0x270623789bf8dde))))) (q (q (q (q (w 0x1ecc4e1c7d30e8d 0x271e33b846f138b 0x42375c9750dd5 0x26f439e485990b2) (w 0x272e1ee846f1393 0xd124e6c24f0655 0x11f445844e989d2 0x1d824e7c8a3113e)) (q (w 0x1f243e349d19386 0x27560fc81c693a7 0x21e444b824f038d 0x27040b349d79242) (w 0x275c12a88969383 0x23ac43081c693af 0x23ae391833890c3 0x27660d781b10611))) (q (q (w 0x276e2a6854f0d51 0x71a4ecc9d91336 0x276443cc92110f2 0x20ca4ecc2f305f2) (w 0x277e43d89dd863a 0x1b0e0da86c30dfd 0x1bfe109807d0485 0x90a4f0c6670d65)) (q (w 0xab400889e3809a 0x82c1868309018a 0x279e3a3846e93cb 0xc224f4c3191069) (w 0x27524f5c3270452 0x1a34347854f0c8a 0x14c18449d5835a 0x84c43349ed8616)))) (q (q (q (w 0x85411e49ef910e 0x27ce10a85b893e3 0xc9a4fac9bd08dd 0x268439c49f784ba) (w 0x27ee29b85b693f3 0x1ce24fec5010d65 0x28063b089ff8fa6 0x107c4da4a0387ba)) (q (w 0x281e3e48754940b 0x282e2548a098e92 0x21144288a051095 0x28364d286f0940b) (w 0x11bc2ac896f0e99 0xba40cd8328941f 0x284e3dc873c9423 0x285641e89cb1075))) (q (q (w 0x90a50bc1dd0ae1 0xd8402b8a1983ba 0x286e03e83ef07da 0x287640c8311112d) (w 0x287e419831b10f9 0x212c510c5770ab1 0x262c2fb4a23908e 0x211c42585771446)) (q (w 0x84c4f1830c9317 0x288e42a801093c7 0x2e4231815101b5 0x22e44e588b682a3) (w 0x217e42f801088c7 0x272e426852f1091 0x213a06dc29701b5 0x84c11f498b9316)))))) (q (q (q (q (q (w 0x6b40f24a2580fa 0x180c1bf85a0944f 0x9541204a298c0e 0xc22516c1cf1457) (w 0x153c3454a2f84f2 0xa0c1624a318a96 0xe043044a3381e2 0xf042144a3586fa)) (q (w 0x1b16362879a946f 0x16e429e479b8bee 0x11f444a4a3980aa 0x134447c4a3b9106) (w 0x17a251ec825122a 0x19da51fc54d0796 0x1f4c3c24a418c62 0xfba522c7b31487))) (q (q (w 0x7041804a4786ba 0x1ee43d34a498376 0xfc41e083b28f4f 0x25d43c24a4b87de) (w 0x293e3e987a2949b 0xec2528ca4d0b51 0x294e26084c70786 0x1e8a52aca4f0f29)) (q (w 0x1ecc33c49a19342 0x296652685aa94af 0x15342f34a5b8bea 0x297e14a830a94bb) (w 0x1bd4530c7c10d69 0x19da531c1b50006 0x122c33b46338c66 0x299e318884e94cb)))) (q (q (q (w 0x1eca534c7c90f49 0x29b63088a6b949e 0x1e8e36487a30c21 0x1e963d287c90eed) (w 0x29be47a866111d9 0x23ca533ca6710a1 0x23ca538c8f50cbe 0xa539c89f0cce)) (q (w 0xd8235ac6b70d6a 0x8a419346b786ea 0x1e142d44a758436 0x274c3cb46c98d92) (w 0x29de12e86088f0b 0xfb253cc02f07dd 0x21f235bc3f10d6e 0xd12167c87b059e))) (q (q (w 0xe9c2da4a7b8826 0x29961698a6494fb 0x29fe0d985490a75 0x16f2540c4d90d39) (w 0xfc2541c05300aa 0x1442de4a85874e 0x257433c4a87809e 0x25d439c45118a22)) (q (w 0x2a26018824092eb 0x227a545c46109f5 0x197c29d4a8d8cc6 0x19a429d4a8f8cc2) (w 0x139c274453b8cce 0x2a4622e865889d3 0x1e2a549c1350981 0x7cc11f4a958f3a))))) (q (q (q (q (w 0x1e1e3e48786952f 0xc9a54cc4570889 0x104c1f74a9b85ce 0x2a7e2fe85e4953b) (w 0x29be537852f14e1 0x1442538c4610d59 0x1552288c40b0aee 0x1f043984aa18aea)) (q (w 0xce41cd87230e63 0x2a9631888e69547 0x148a4d9c4e11365 0x15d42b64aa7882a) (w 0xdec1bc82049553 0x2ab630488c69557 0x17d2557c5c10d45 0x10444dd4ab18b82))) (q (q (w 0x138c25f49bb916e 0x25964b287389567 0x180430381ff0b41 0x11741c18344956b) (w 0x2ae624a8344956f 0x1d2255dc1bb0605 0x120c33b4abd8f92 0x2b0629788c4957f)) (q (w 0x167a561c68d1195 0x2b16344868d0406 0x90a563c1ff0d1d 0x10442064ac9842e) (w 0x26de4db8a3e881b 0x42565c41507d1 0x298439147fb8ff6 0xd4530c3390006)))) (q (q (q (w 0x42c06980cf0072 0x420bdc17b0212 0x107c1a241b7836e 0x14a41e48524883f) (w 0x2b3619d833f093e 0x2b3e293837d0a49 0xd82353c45d0d4d 0x152429c4aab9556)) (q (w 0x2b46205850e8a73 0xb22569c76b0f3d 0xc2a56ac2850cce 0x11843124ad7850a) (w 0x2b6e1d383e895b3 0x1a3256ec4e50d55 0x225a56fc6890406 0xa143164ae18d56))) (q (q (w 0x2b963e486ec95c7 0x2b9e01b82dd0215 0x2ba61c5839514c1 0x2bae1bf83750ae1) (w 0xec2576c5370c49 0x2bbe26084bf00aa 0x2bc614c861f0cb1 0x227a2f3c3cd0bcd)) (q (w 0x9a43014af38866 0x2bde2e085a695eb 0x1822565c5011595 0x27442874af98b12) (w 0x63c1944afb88de 0x1d56572875495fb 0x3ac572c42d14c1 0x2b9257fc46f08d6))))))) (q (q (q (q (q (q (w 0x15ec0e64ae5886a 0x12a2580c55b0aaa 0x1dec3ce875902c2 0x11343af87031602) (w 0x2bfc0018ae90d7e 0xe541a780ed15ca 0x198434540ed8716 0x1c0e2478ab8889b)) (q (w 0x12aa20fc41b083d 0x179a55cc3930246 0x2bfe3048601045e 0x1e2e3c5879d0eb1) (w 0x19e2580c2990611 0x15dc4afc48b12be 0x2c1626584aa9607 0xfb254bca970485))) (q (q (w 0x142a583c055009a 0x1cd2584c4a9135a 0xc1ce86c10e36 0x2b4e56987689617) (w 0x17c2586c2850c4d 0xc32587c579080e 0x2c4629b85bd00aa 0x2c4e2878a0107b1)) (q (w 0xfcc20086091121 0x2c5e2e881c6962b 0x1a3456f8ac5052a 0x1d2c4ad850a9633) (w 0x2c6e1fe85f092b7 0x206258ec58d0ad5 0x14d42aa4b1f82da 0xba41944b218ee2)))) (q (q (q (w 0x2c960ae88189647 0x279a593c69d09a2 0x132c57049e78fa6 0x2cae18e887a9653) (w 0xc22596c833050a 0x2b8c1428b2f8b62 0x75417682c69663 0x2ca62648b289667)) (q (w 0x1ff2395c72b0671 0xb2c07e81690232 0x1d2433b850b08de 0x1f1c3e487b50ec6) (w 0x119444b84cb0d3a 0x3f6317845d0c8e 0x3743e38abd08dd 0x225c26580fd0d3a))) (q (q (w 0x142a07ec62f0c8e 0x2cc45954abd963e 0x2b8c5954b1f9066 0x76458e4b319066) (w 0x15aa0ecc1c70bd2 0x2c5c5624b1d8062 0xfcc2914b1795be 0x15544b48678966b)) (q (w 0x26342aa49698aee 0x2cde33389de931b 0x2cdc3594b1f963e 0x15dc1fe898c9673) (w 0x2cf63b5874e9677 0x287a59fc219130d 0x266c1964b418336 0x258c4a985f09687))))) (q (q (q (q (w 0x2d1644688910aee 0x20ca5a3c16d1065 0xac1f44b498246 0x1e743a64b4b87da) (w 0x2b4c2844b4d88de 0x255c43e4b4f8be2 0x1edc3dc875692af 0x1dac3e786a296a3)) (q (w 0x2ac3ee4b538ed2 0x19c0458169048a 0xfa45a583608117 0x2d561b083ea8157) (w 0xb145abc02d144d 0x2d343bd4b598586 0x275406e855b08e6 0xbbc16182c50392))) (q (q (w 0x26325a6c645038e 0xc459f4b5b8aea 0x26b42864b5d8ad6 0x2d7e22b8ac4935b) (w 0x48409e81591031 0x22c1ee413d82d2 0x1e5439e850f0bea 0x1d2c3e987b90ec2)) (q (w 0x22e1fe846b0e8e 0x1dc4347853516b5 0x1ca40e3875f05fe 0x2b143fe83390c8a) (w 0x11d623d847f08ea 0x11ee1e683cb0a45 0x1dc61a2870316bd 0xce43b787c10e45)))) (q (q (q (w 0x15541fd86390a6a 0x1ecc3be85f112c6 0x1d3c3e9876b0f2a 0xd3c2bb846b0e8e) (w 0xc7456b887a8a6b 0x55c40c47239066 0x1c8a0abc16902da 0x140c391c443018e)) (q (w 0x1dbe19f86b3163e 0x22c23984751475 0x1dbc44083fd069e 0xedc1e585d707a2) (w 0x222442a885310fe 0x16fc2d2860b1116 0x22444468b1f0856 0xcac43e44759106))) (q (q (w 0x2c223b7c16902f2 0x8bc116876f12f6 0x222c34984cb0bd2 0x2b1451d8ae11066) (w 0x114c22b8455110a 0x222c23a83450876 0x155223acb1f0856 0xcfc391497b8aee)) (q (w 0x11d444384ff163e 0x25442f84ad78d66 0x14d423583f70e96 0x1f7229ac577069e) (w 0xfcc58a852b0332 0xf620ccc5011102 0x1f4c2de87390712 0x17c44c687950a5a)))))) (q (q (q (q (q (w 0x14d424187fd0332 0x1a4c2f4822f045a 0x222c444885310fe 0x22041a785bf0b4a) (w 0x22442bb88830a02 0x14d60fd82c68333 0x22542cd819915c1 0x1dc4229845708aa)) (q (w 0x182c4458ad7068a 0x11d44438b1f0856 0x189a0ccc88d0d66 0x114c42a8b19165e) (w 0x6642e7834508ae 0x2d0a23acb1f1116 0x21f43ee87fd04da 0x5a40bc817702e6))) (q (q (w 0x11b22cdc88b10aa 0x5843a5c765137a 0x25462cd8b090a16 0x132c23a8a3b1066) (w 0x10ec44285d10856 0xd1444185cd112e 0x2c7c44581990b9e 0x2c5c17a8a1e88eb)) (q (w 0xb9c161498d8d1a 0x156c51781c9038e 0xa14313852d0b62 0x1d3c3b5877d143e) (w 0x215418e846b10f6 0xcb22d8c8331116 0x66c295874f8bfa 0x120c3fe8a1f1336)))) (q (q (q (w 0xd3c4c688950b62 0x11d444385011102 0x1744359842b10aa 0x220c22a845708a6) (w 0x222c0cc85cf068a 0x1a3a0ccc88d163e 0x11d62c8856b03ea 0x19141a285d7038d)) (q (w 0x11d434685b188ae 0x75c2b5498d8a6e 0x1aaa56bc5911337 0x174c320834508aa) (w 0xebc002835e962b 0x5a405687dc962f 0x1d8c284850b0816 0x132c34e87c70f92))) (q (q (w 0x16f418284c2815b 0x10ec1a283c5079a 0x1c9419c4b198a6e 0x7dc0f980ac8e4b) (w 0x16441e583d10ad6 0x18bc22b85b1068a 0x225c0cc85370b7e 0x21544458b1f162a)) (q (w 0x142c3b78832815b 0x129c3a987d30ec2 0x8bc11685bd0712 0x324221833f0bd2) (w 0x14dc21580ad0c4e 0x132c25088910332 0x222c58f8b15112e 0xbc417e8956815b))))) (q (q (q (q (w 0x2634441847f0ffa 0x2c7c0cc80ad08e6 0x16c2056c8551116 0xd7c31385690b22) (w 0x7de29b80070192 0x8b42de8b11075d 0x7dc221833f0bd2 0x128405688870a02)) (q (w 0x2c7c58a81990a6e 0x2b635988551116 0x136431382971649 0x16445a785b1038e) (w 0x22c1a385690aea 0x66429b842b0b7e 0x222c58f8b15112e 0x71a0fbc3fd10aa))) (q (q (w 0x11d44c687fd05ee 0xf440fb847308fe 0x221c44083cb0bae 0x13fc2818883068a) (w 0x221425c843b095e 0x222c42a86b3015a 0x22440cc8537163e 0x17c43c2869c815b)) (q (w 0x441d5835e83ef 0x16f42b4856b0062 0x16c60dd822d0b46 0x15a42b5803106bd) (w 0x15ca3b7c5750ea7 0x2c9a4b9c56912e6 0x2f444b86270c5e 0xf341e880c70192)))) (q (q (q (w 0x222c1a284430ba6 0x66429b8b1f0b7e 0x1aac2f4498d8942 0x10fc22b84550b62) (w 0x1f4c3e2898d067e 0x220c51d846b0e8e 0xd1c58f842b10aa 0x66429b80ad12e6)) (q (w 0x2d2c3b745b19116 0x14c31780110ce6 0x110458c84c30c4e 0xf142de83cb079a) (w 0x1dbe29b843b068a 0x1dbc281808b1101 0xf443a387d30f66 0x28ec1a2846b0796))) (q (q (w 0x16c4442843b1106 0x2c7c21585bf10aa 0x25cc1a388951122 0x222c0cc8537015a) (w 0x115435581d88117 0x6ec221833f08ae 0xd7c2d18007037a 0x128435985010ea6)) (q (w 0x2b44b98b1f10aa 0x221c44581990a6e 0x168c58e45b18116 0x197402981bd0022) (w 0xf3431385bd0986 0xd1458c83c50ba6 0x221421d844109fe 0x25cc04588870b62)))))))) (q (q (q (q (q (q (q (w 0x2c7c4458855015a 0x1a22045c1990a6e 0xa040e340ad8b12 0x163629b87530b1a) (w 0x221c2658a3b12a1 0x163435985011066 0x22144418627015a 0xd1421d845308ae)) (q (w 0x17342e885cf112e 0x10ac44588550116 0x2cdc0cc8537163e 0x6661d28ab28117) (w 0x14b431489eb1699 0x287c571828505d6 0x15e43af8b208b1b 0x540018ae50d7e))) (q (q (w 0x11ac2378395086a 0x1ce43a3894307ba 0x1d843b587d30efa 0xff41a785090ed2) (w 0x1dbe0fc859e8b63 0x64c3ee49518d1e 0x191413e86288327 0x44519849c931b)) (q (w 0xb14161802d13aa 0xa14107821905d6 0x16e418e887b143e 0x215428083a31066) (w 0x2756045888b068a 0xfcc20081930a55 0xc742c6887a8327 0x1636440834f1066)))) (q (q (q (w 0x220c445885513aa 0x14224eac6b3111a 0x1f72559c46f13a2 0x1ca419c4b118816) (w 0x15543af834b162b 0x18940da852d0dfa 0x18bc31c863b03da 0x1e7c4b186790bee)) (q (w 0x1da43b587bd0efa 0x15dc5a785090b92 0xb6c3fe434b87fa 0x18b414c865c9633) (w 0x25743394b1d8c4a 0x6f401681e4963f 0x262432e82c3058a 0xc7443d82850c52))) (q (q (w 0x222c42a86931066 0x132427c8abc83cb 0x2c860b6850a957b 0x1ee43b28abd0d59) (w 0x1aa431786730f6e 0x79444b85771066 0x2254448888d1476 0x225c4da86ac957b)) (q (w 0x275455e888703ca 0x796045888b068a 0x8a40e3898d1655 0x16e430086070b2a) (w 0x7941d1840f1066 0x2154445808b068a 0xf6c500850c931b 0x12844c6850493ab))))) (q (q (q (q (w 0x1464194498d8d66 0x71c32282f50d1a 0x181c2ca8a1f04c6 0x21544c6841b0c02) (w 0x79444583450116 0x10b4574498d8d66 0x11ac2be8019086a 0x1d1c2aa855b07b2)) (q (w 0x1dac3e9877d0e72 0x142455987690ec2 0x1ab444b4019869e 0x220c51d80190996) (w 0x22042da88870a5a 0x103c1e0841f0792 0x263444a8ab507e6 0x22c444885310fe))) (q (q (w 0x7944458345111a 0x140c2c68882885b 0x10d644588550d66 0x1bc2c6ca030a1d) (w 0x11f41a787dd02ee 0x220441983f3083a 0x140c55a8883110e 0x10d444a86b309fe)) (q (w 0xd140f2842d110a 0x796446808b1116 0x131a20ec76b0eb5 0x2cb4314442d826e) (w 0x1ce60f28643086b 0x16c626585c70b61 0x1d1e4a1896512c5 0xeba3adc5c7169d)))) (q (q (q (w 0x1f4e2db85b500ae 0x1f242ba87b50ce5 0x1a8413587c70c0a 0x172c10e8223038e) (w 0x1f74394875f0f22 0xfe41fa83ff0672 0x14b4448801907e6 0x21fc44087d30b62)) (q (w 0x222c444885510a6 0x6626584a10b4a 0x142c582813d0d41 0x132c3b287570f96) (w 0x22344bd8890827b 0xd2c1fe875a8447 0x1a544b5434b8aee 0xd2e1a7834b1676))) (q (q (w 0x1dd21faca130ef1 0x166c2aa850f12ce 0x28a430181bb0aea 0x109a1fcc88d1116) (w 0x14ac196811f014a 0x21ec3fe819b05d2 0x25ac50f831d0906 0x22041a788331122)) (q (w 0x98c0e340a5911a 0x287c2ba8af50c06 0x1d043b5877d0aaa 0xfcc3ee806f07ba) (w 0x14b40528ab50846 0x22043e98833069e 0x222c42a84ff0a02 0x16d2052c88d112a)))))) (q (q (q (q (q (w 0xd2c3a3852d0712 0x6407e411f869e 0x18bc223833f0c16 0xd3c32388970c96) (w 0x8ac2cd40199102 0xe2425d8b1302ae 0x3f641985b70b6a 0xfe41358265038d)) (q (w 0x221441980fd0a5a 0x2ad41f984250032 0x22041a7811f1122 0x222442a885310fe) (w 0x221c51d888d1116 0x11843238897014a 0x18bc325845d08ca 0x22543598883086a))) (q (q (w 0x1ce404581e5067e 0xcac04e815e8033 0x5b41f587dd1032 0xd1c1f9840b02d2) (w 0x25ac284850b0712 0x1ee42968765027a 0x287c59687b70c5a 0x20cc446889112c6)) (q (w 0xb0c167409d8996 0x8a40e38af503e6 0x19cc16585750c06 0x18743b587bd0cee) (w 0x14242dc85b50ed2 0x27455a83f307c2 0x6428188850996 0x225c05288871476)))) (q (q (q (w 0x1174323846508c2 0x220c21a862f0c96 0x1acc19f888b10aa 0x22c0f28739112a) (w 0x116c2944019966e 0xf6204ec6b10a4e 0x13fc35940a5869e 0x47e2808aa681fb)) (q (w 0x6433285371661 0x4f633286b28033 0x287a0abc19d143d 0x277443d815f85d6) (w 0x8ae0ce87dc83cb 0x996162802d0585 0x12b2135c0dd1305 0x12040b080eb01da))) (q (q (w 0x1d343ac846b08e2 0x2254111877b0f3a 0x214c43f88910ee2 0xd3c215888b1112) (w 0x156a075c31d111a 0x1d343be847104d6 0x1cfc3a0879d0ed6 0x88e03787dc81db)) (q (w 0x9ae1f9842307ba 0x2ad4167c2eb0d19 0x21ec07580ed04d6 0x20cc50f834f063a) (w 0x14b435985011102 0x10ac0458b2d0c4e 0x115c2298885111a 0x3ae00c888b068a))))) (q (q (q (q (w 0x3b61f984171281 0x36a075c0eb1105 0x6cc29c40db8176 0x78e0d681e28697) (w 0x19621f0c54f0ca9 0x153c32d43f98a9e 0x10960d9853c882f 0x86a144c1b10511)) (q (w 0x6b40f3421b835e 0x11962a5856283cf 0x2622294c54f0cad 0x153c32e45398a9e) (w 0x158e2a685e48a7b 0x167a2cdc54b0b39 0x152c2d1459d8a96 0x168e2a685e88b3f))) (q (q (w 0x178a2d8c54d0bc1 0x152c2d045cb8a9a 0x17863348a168b43 0x2a422f1c54f156d) (w 0x6cc54745e58a9e 0x14ee0d9853a8bd3 0x2bc2302c66715c5 0x1984056461d8a9e)) (q (w 0x18fe2a3863e815b 0xe721cfc331073d 0xcc41cd439d8662 0x161e2a185868737) (w 0x9da31ec5470c79 0x6940e641a98352 0x7361998438834b 0xd52104c1a70411)))) (q (q (q (w 0x6ac2994277865e 0x10e60d5853086ab 0x2cca298c54d153d 0x198c56b453381e6) (w 0x195e28189708cab 0x11d232cc1af14e9 0xcc458544758cc2 0x19760d98a388cb7)) (q (w 0x2b92198c33115d1 0x6e44f243338666 0x76600481d88e53 0xa35fc6bf0005) (w 0x1ae400146c18d82 0x1aee35d80028d73 0x7a001c6bd0005 0x1b2c00f46bd8d9a))) (q (q (w 0x1b2e37a81b4803f 0x6d2366c6f70369 0x1bec0da46f58df2 0x6d637e81b48def) (w 0x89a37cc709044d 0x1c9c19c42278e16 0xefe39b83be8673 0x1b7237cc7c90df1)) (q (w 0x1ee435e46dd8f72 0x1b563ce86d48d7b 0x1b7a1dfc79d077d 0x1dac37346df8ed6) (w 0x1b6639086d88dcf 0x1ba2370c7210dc1 0x1c8411346e98e42 0x1bee3e0872c844f))))))) (q (q (q (q (q (q (w 0x1ae237ec7c10e09 0x1f0c36646b98f86 0x1aee3d886ba8d9b 0x1c9237ac7b10de9) (w 0x1e4c00147058f62 0x1bde3c986f68007 0x1afa19cc7930671 0x1d7c58a46bf8ebe)) (q (w 0x1b0638d86c08e13 0x420d6c1ad0021 0x6bc00841b38366 0x6c60d88010835f) (w 0x420dcc1b90021 0x21b4008470b9062 0x1c8643a80108e37 0x42392c8730021))) (q (q (w 0x21dc0084727902e 0x1cde43780108e5b 0x71a008c7db0021 0x340e340098012) (w 0x3e00781c6801b 0x10e20e3c33506a9 0x15040e34355866a 0xd562a08354838f)) (q (w 0x1192212c5490849 0x115c30e443983f2 0x14c61e5853088cb 0x197230ec0051435) (w 0x15340ec465d80a6 0xd1421d80ea83b3 0x3ae59b888b0032 0x1c8e19f80fd0e45)))) (q (q (q (w 0x3aa39cc34707d1 0x3ae59b80190e46 0x1ab429c4723827a 0x7e40f182c50d06) (w 0x3241af86270ae6 0xf0c22180070186 0x13fc3a983af067e 0x16d402b87230a02)) (q (w 0x3ac29b89fb0cca 0x292075c08b0032 0x281c39d40a58726 0x105405288808e47) (w 0xbac43d473f87e6 0x3400481b08e83 0x110c06486268e8f 0xdb61b6896c8eb7))) (q (q (w 0x15f62be857f12d9 0x7042bfc0530435 0x26d429e830b0612 0xc2c02981388a7b) (w 0x1da609c830a8ebf 0x1c4a3b5c0c70615 0x271423647138d7e 0x27241ef47718cee)) (q (w 0x1de622a8ad88eeb 0x1dee31384570c59 0x2ae440c4791965a 0x140444084c909e6) (w 0x13ce27f88851066 0x2cb4316876b0885 0x1ac41a587910ed7 0x1e460758b3909fe))))) (q (q (q (q (w 0xfbc1f480510765 0x1e7609e87908f27 0x1804304822f14b9 0x1ede4d784aa8f63) (w 0xcca3dcc34712e5 0x133e25584ad099e 0x1f062c1858112d9 0x14b455c878b15ed)) (q (w 0x132427787791032 0x58c26747798726 0xf6c1a8834900e2 0x8ac295407187b2) (w 0x107403883f30802 0x14b457b878d1352 0x22245968a1f0ef6 0x20cc3bc839310a6))) (q (q (w 0xd143c886651122 0x140444088831116 0x223c3ce84ff110a 0x118421a422b81d6) (w 0x81c18444cf88aa 0x1e2e3c385ad0ef3 0xfcc211822307b5 0x48c03781668447)) (q (w 0x20643ee80dd0f87 0x5a40ca819d0592 0x88c3d8852b0aba 0x14b43c586ed0e76) (w 0x287c18e877b10f6 0xe4c4198665165a 0x2ae23e3c693111e 0x133c3e347c989a2)))) (q (q (q (w 0xd143c886650456 0x221428088811116 0x8ae075879d09fe 0x225c4da86470d55) (w 0x8ae44583450456 0x8ac229845d0869 0x1e44332888b068a 0x10d603783da8457)) (q (w 0x1c43e481931031 0x1cec3c6841d09e6 0x1dac296878b15ee 0xcfc4298889165a) (w 0xe4c41988830942 0x199444785011102 0x3ac3ce822b0f22 0x18a406184428327))) (q (q (w 0x16242ae853d0592 0x1f0a267c66515fe 0x1ff440c87dd01ca 0x5a45a08195033a) (w 0x1e2c37684cf0a56 0x287c18e852d10f6 0x19944458b2d0ed6 0x220c34984a10f22)) (q (w 0x3ac44783931066 0x22040c988910836 0x8ac19f879d0a02 0xcac130857e8327) (w 0x10043ee83090616 0x1e3439d841d00e2 0x14b41c98af70f16 0x22044198b2d143e)))))) (q (q (q (q (q (w 0x140428c88830ed6 0x199442988890f3a 0x1284115833f0f22 0x3ac4488193111e) (w 0x133e3c2869e80e3 0x2c8c24f44f38bea 0x3c00480f48a7b 0x9a413182c50c8a)) (q (w 0x2be424b82eb0d16 0xc7443d853d0b12 0x14644198b2d143e 0x1e44332888b0d66) (w 0x15760048a228a7b 0x98c3b5c00d001e 0xca419582f905e6 0x10ac31447859116))) (q (q (w 0x1c420d853c8f17 0x1c6115833f0326 0xc2c18485df0afd 0x225c59684f10d5a) (w 0x1c611580eb00e2 0x1e72075c7870b4d 0x1c6038888509fe 0x4f20c9c42b08d9)) (q (w 0x10ac260422b89fe 0x268434e453d8242 0x18c429785c10c1e 0x17dc122832a8f23) (w 0x12aa3cec7590d8a 0x16d41c488851692 0x13bc40c89b70f3a 0x1704447851f14fe)))) (q (q (q (w 0x1c427083f303ee 0x13b444b88910992 0x1a823cec88b068a 0x3b450e879713a6) (w 0x1e742df87d310fa 0x15dc0fb85c1111e 0x138427784c91122 0x13b444b88930c62)) (q (w 0x29fc446888b068a 0x1cf2076c3f300e2 0x1f0e307879d8f4e 0x120c3e3c2e90ff9) (w 0x1f6e44a88830cd6 0xd4e036835307b9 0xb2c4a787db0ced 0x17f434e832d0f96))) (q (q (w 0x225431887d30b7e 0x1f6e20a8a7f1126 0x10cc39f8723094d 0x205e20a88810726) (w 0x1e76308879d07b5 0x1f6c44788171105 0x1c444984c90d66 0x147c28a84ed112e)) (q (w 0x221444a80ed111a 0x1f6e445834509c2 0xe2c092848114c1 0x129c254846b072a) (w 0xd4c4418433069e 0x1f144ff89c31356 0x1f6c43e8a1d0d42 0x105421188810fba))))) (q (q (q (q (w 0x21fc44483f301da 0x2064264844710a6 0x18c4270888509de 0x225c0388893112a) (w 0x2234445834509da 0x12a45a8896281db 0x19d21a9c4330906 0x1f2c4a78b411632)) (q (w 0x1f6e43e8a1d0d42 0x1f4c3e285bf0d39 0x1e44254888f1356 0x220c41984330246) (w 0x206426486b30a02 0x18c4270888509de 0xd1427688971126 0x22440388a7f1116))) (q (q (w 0xd4c4414791911a 0x66c41987fd0246 0x225c31888190fb6 0x22443c8809d0aee) (w 0x138444284ef0992 0xd1427680711126 0x12a21a9c88d1116 0x10cc091869d135e)) (q (w 0x2ad444188330b7e 0x224c44a86311116 0x2824236479180e2 0x120c07287db8952) (w 0x1e4440c48178866 0x2214276889709de 0x22541a984c909c2 0x3b6076888b068a)))) (q (q (q (w 0xe4c34e89f907b1 0x19a44ef43538b82 0x17043e9888e8f23 0x183c34e852d0b7e) (w 0x1d5c4d587a70f8a 0x20cc21981230952 0x1e4435985011106 0x221427788190992)) (q (w 0x224c44a863109c2 0xd14276889700e2 0x20c644880ed1116 0x1a7429685bf0fa5) (w 0x26ac3d387c50c1e 0x1dc242ac4a90eae 0x1ff4241877181d2 0x18c419487850596))) (q (q (w 0x220c43d89570866 0x145428f86b30cd2 0xca228ac897110a 0x15d433a8a1f0596) (w 0x21543ab87b1129e 0x20cc21981230952 0x1acc28085171106 0x3b441885150f22)) (q (w 0x225c26488950c62 0x2214277881909da 0x224c445834509c2 0x3ac39d40ed80e2) (w 0x14bc2e080a50726 0x221444087d3111e 0x13be33189de81d7 0x1a3228ac6610d65))))))))) (q (q (q (q (q (q (q (q (w 0xc743a0479183ca 0x118422d87908e83 0x13bc076888b068a 0x1ee41a940ed81da) (w 0x18c4445888f084a 0xd4e4488893112a 0xc8a277c9a507bd 0x28c19547918e3e)) (q (w 0x14ac21380a382b6 0x48c40c8a1f032a 0x140442a88330242 0x10cc25080ed0d66) (w 0x1ec603888930c62 0x15723dcc195143d 0x4bc17081fb04c2 0x21ec194832b0262))) (q (q (w 0x222c50f831d0146 0x140421380a39066 0x20643dc85250a56 0x3b444b87b109a2) (w 0x48c40b455d912a 0xa740fd876a8f63 0x26e4194832b0d56 0x59a418c88b143e)) (q (w 0x1bc436c46d137e 0x1ff43ee848301ca 0x48c50f8b41033a 0x20c40b487b91032) (w 0x1acc28088811066 0x10cc44a80ed0aba 0x1aaa2aec0711126 0x1574441486f88ae)))) (q (q (q (w 0x21ce2c1896c8abb 0x16f443ac22d0b45 0xd4a43ec5b510ef 0x3ac40c888d09a2) (w 0x20c444b89b70146 0x22442508893143e 0x109c44083f3084a 0x149429585011106)) (q (w 0x28e2ae807101da 0x914075c2cb064d 0x1b143d985f70cf2 0x394236874d1386) (w 0x2d043fe84831066 0x281c25643538866 0x20643a481231283 0xe4c072819508da))) (q (q (w 0x20cc50f84330906 0x1acc28088831102 0x1c44498b410ffa 0x157444788950146) (w 0x15763a9888c8147 0x220c2bb8353143d 0xd4e4ef8669111a 0xd4a4a1c0e908d9)) (q (w 0x1c4449889107e6 0x28c35885230a4a 0x2d12051c89501da 0x15721a9c6310b82) (w 0x19cc4b1852d0aea 0x270c53487b30c1e 0x225c23686310e92 0x1404419883101ca))))) (q (q (q (q (w 0x157644180711126 0x1aca4b3c0290359 0x11cc44880ed0aba 0x220c21984910ffa) (w 0x1c4449888b068a 0x1dc22aec0a3112a 0x394419477185a6 0x258c3d989c308da)) (q (w 0x1dc443d8669111a 0x225a4b5c8910c62 0x10cc4b589719062 0x11cc44a80ed0aba) (w 0x28c44184910ffa 0x1c4449888b068a 0x205c2688ae08abb 0x1ee440c88330246))) (q (q (w 0x117444187fd0aba 0x222c1a280a30922 0x1c4449889501da 0xd441a483308147) (w 0x59c13582230252 0x1d443a686c7134a 0x120c072816f08da 0x222450f87850ffa)) (q (w 0x1f74037888310a6 0x1e02094c8330846 0x10cc09442238e12 0x47c29588811106) (w 0x3b44458345088e 0x28c0388893112a 0x1d4c1348b568253 0x15d419682c50586)))) (q (q (q (w 0x19cc139852d0596 0x1ecc309860f0cee 0x18c43a489c314d2 0xc7444b846d10f6) (w 0x1404419883101ca 0x220c21984730d66 0x1f4a198c0711126 0x19dc44782cb0e9e)) (q (w 0x270c4d287b30e7e 0x22341a7846b0e9a 0x1dc443d86690a76 0x105444084a11116) (w 0x108c31889708847 0x11cc0768331013a 0x220c21984910ffa 0x1c4449888b068a))) (q (q (w 0x19a4446409d943e 0x274094433190f6 0x1ec204ec0a3112a 0x65440c883309a2) (w 0x4a65a087fd143e 0x394037812310d9 0x67440c88330fba 0x120c50f8169032a)) (q (w 0x47c4408b410ffa 0x39423644238866 0x157633486b28a57 0x220a135c26b1065) (w 0x1c444980ed0846 0x169c54a874c8847 0xe4c1a7852f08d6 0x4a4570473f8866)))))) (q (q (q (q (q (w 0x1174038889301da 0x222c1a284231106 0x27644a80a3013a 0x2242051c4ff0a49) (w 0x16fc5a2412986a6 0x225c56e86ad0c5e 0x223c35986690252 0xd4e1f984ff0cae)) (q (w 0x2d1444785bf14f9 0x1acc334853b0252 0x277c27f888b0c62 0x2d043fe848307e6) (w 0x1d3e56e88968847 0x120c1a984570846 0x55c29184271106 0x28c4ef8b410ffa))) (q (q (w 0x222c1a280711126 0xf621a9c4ff01da 0x108e1a7896312ca 0x2204211855d1119) (w 0x277443d84bf0712 0x1acc33481288847 0x18c42118657111e 0xfcc4ee887b1122)) (q (w 0x1c4449852712e2 0xd4c229888308e6 0x3b427f888b068a 0x220420084228253) (w 0x258c5228af68847 0x25ca3c0c6310a5e 0x1e04446866906ba 0x108c32b888f084a)))) (q (q (q (w 0x2254449888b0c62 0x21ec25f83891122 0x1f74511874f13ba 0x1540948157026a) (w 0x117444184bf0982 0x1c41a9847308a6 0x2254076888b068a 0x4a604e888509fe)) (q (w 0x20cc39e80e513e9 0xd4e25f838907b2 0x11ac3a689a504d5 0x120c1a783530856) (w 0x2d041f987fd1106 0x47c05185231102 0x277c27f855d111a 0x22041a783528147))) (q (q (w 0x223429383f3082a 0x47e27f89df0aba 0x9ae1a7806f1381 0x59c237806712fd) (w 0x1e3c3c486c7137a 0x223c2df852f0b4e 0x9ac4408657156a 0x14843ee883301ca)) (q (w 0x48408f816902ae 0x12fc26087fd0712 0x11cc22984911106 0x277c2ae888d0146) (w 0x3b444583450252 0x13fc0388893112a 0x288a04ec09d110a 0x171c4b640a3817e))))) (q (q (q (q (w 0xbac194411f8b92 0x287c18e887b0253 0x98c19543539066 0xd4e1a9809c8847) (w 0x1344091862f10a9 0x65417588190d1a 0x277c3318833143e 0x10cc4414491910a)) (q (w 0x1c444984910b8f 0xd4c4458345091e 0xb3a038c885013a 0x1c444b8a1f0c9a) (w 0x222c1a2848f13fa 0x1c604e89df0cc6 0x48c3e4875502cd 0x39403781951032))) (q (q (w 0x22044418833143e 0x1f745a087fd02d2 0x277c33189fd02ae 0x223c4428353013a) (w 0x1934355407180e2 0xd140768071112e 0x198c07e809d1116 0x21f2038c09d13be)) (q (w 0xd3c2aa409d874e 0x48c26884a881db 0x12463d3875686a7 0x21ec3a7c2e915f9) (w 0x1daa3aac31d143e 0x13e41a2476b9116 0xe24253478589ee 0x6429b842b0b6a)))) (q (q (q (w 0x126e19f849a8033 0x19d2353c45b0d4d 0x1ec62c185f703da 0x180a3e4c5c10d39) (w 0x1822418c60706fe 0x14dc2da485584da 0x19e4148863e90db 0x192431342918ce6)) (q (w 0x10c00a86c08c7f 0x7343a283dd07b2 0x56235846f016a 0x137a05ac1910655) (w 0xb120e6c7050eba 0x9cc152887b0cd2 0xa9616580dd0c26 0x137e2e783a50b69))) (q (q (w 0xf741ec8043073d 0xa96152846c873f 0x142a3a2c6c30f05 0x1f223aec6a1133a) (w 0xcec2d147838c62 0x21b42de808b045a 0x270c23647c98a6e 0x15cc1bc856a92cb)) (q (w 0x1d2e3a5850a92d7 0x206441984d91641 0xdf41c0899692e3 0x25fe098830c92e7) (w 0x31c22249838432 0xe940cc89898986 0x66627f833f09c6 0x26361d7800b0885))))))) (q (q (q (q (q (q (w 0x25524cbc34f08d5 0x83c18649558cca 0x26264c484be933b 0x31c4d0c3b10985) (w 0x26de57784450016 0x26fe33382850585 0x14324e0ca0d07b5 0xf3443a49c589b2)) (q (w 0x161a43ac5b50b7a 0x25d42fa42238446 0xbac19349c987b6 0x15a401881e293bb) (w 0x11cc28741e38ad6 0x27d621584be93cb 0x1d4a4fcc5cf0b69 0xd124fdc56906ee))) (q (q (w 0x2512249c4990926 0x1a3a4a2c45b0792 0xb943454a0185fa 0x17543564a038c9e) (w 0x284e32786aa941b 0xa2250bc0650151 0x286e184830d018a 0x287636586fd0411)) (q (w 0xc2a51cc2830591 0xcfc0384a7584f2 0x29fc2da4a7d867a 0x265e2198996951f) (w 0x181a548c53713f5 0x11d40f14a9f87e6 0x2a9e569850c83c7 0x2ace1e683c5097d)))) (q (q (q (w 0x1aa255bc3c90689 0x1d6c3124abd8bb6 0x2b5e1428b588eb7 0x11ac25383890e71) (w 0x262256cc9c31356 0x27604e8875067e 0x1a2a570c1ff0b39 0xddc0554ae38c5e)) (q (w 0xe844c44ae587d2 0x1cbc19b827695d3 0x11405986c10cb6 0x11ac25384a90036) (w 0x1b34386433788da 0x23ac398839c8cb7 0x16542c48a26873b 0x1cc62ea86a88e5f))) (q (q (w 0x195e23084570cad 0x14324a1c47f1285 0xe72578c40b0302 0xe9c04e439d808a) (w 0x2bd656985f4813b 0x6c13b4af98a1a 0xcda00dc46d08d6 0x13c1f642778866)) (q (w 0x2a3a19bc3ab0b7a 0x27e2547c3890aa2 0x257428549f98746 0x2c2e19e84fa95ff) (w 0x129a56cc43315b1 0x16942198277151e 0xcc2547c9ab1386 0xd12198ca6512c6))))) (q (q (q (q (w 0x6441944b13887e 0x1c243d7863c962b 0xfa2227c293089e 0x113c34e463d86f2) (w 0x4d4263444f8d46 0x103c53d4b198882 0x29ee134876a881f 0x17344b986a70689)) (q (w 0x126e19d849a8d4f 0x1aaa4b9c62f0c51 0x1c440d444f789ee 0x142c54787609643) (w 0x1ebe38487ae951f 0x2c962f88ad30a1d 0x143a593c35d07e1 0x101c2c08b1f963e))) (q (q (w 0x23ac37d801a9657 0x1bee59e87aa8037 0x1aca475c62f0c25 0xf2c1a24b318a06) (w 0x2ce619f85629667 0x2b4459dcad30bed 0x10cc2364b438816 0x2d26219846a968b)) (q (w 0x1dc25a6c5770bed 0x26225a7c6310866 0x1e4a5a8c70309c6 0x1a9e19d86a706ee) (w 0x2d5e09e834b0c55 0x29ea5acc9a90f19 0x26f42954a7b84c6 0x2d6e06484448a57)))) (q (q (q (w 0xc9a5afc22f0d51 0x2d4c2854b61848a 0x19f43594b5389b2 0x1b145b085f68cfb) (w 0x22041fe850f0ece 0x1a1c19481690aea 0x644494b6388e6 0x17042a8888f04ee)) (q (w 0x7fc2f9859d0b7e 0x2244429887f048a 0x2cb444940198aea 0x1b1400c832684ef) (w 0x1d843b389c31356 0x220c4428b290a16 0x5a45b183d50a06 0x1a1c340867d0652))) (q (q (w 0x11cc44388971122 0x80c19340198702 0x641c0859f03fe 0x19f622e84168033) (w 0x2cb44f54b298d16 0xc74161887a96c7 0x7cc5b2c833165a 0x1aca5b3cb630ed6)) (q (w 0xc7443d8b698cc6 0x2bd45684b6b9066 0x13643ae4b6d8816 0x2dbe17589de8ebb) (w 0xb1401680bf01e9 0x20cc18e887b0586 0xa64137830b032e 0x2dc635881bd0382)))))) (q (q (q (q (q (w 0x105c19386b116cd 0x1174193832916e2 0x2dac5b786b10d16 0xc544b64b678032) (w 0x101c2c1863916d7 0x17cc34e86a30806 0x1d8c36289d30bea 0x1364145850b0ece)) (q (w 0x64413088190ed6 0x22245b687dd04ce 0x5a4122885310fe 0x2b444ae833096e3) (w 0x6440c787dd0ffa 0x10bc152433182d2 0x160c446811f1106 0x19cc4b186770626))) (q (q (w 0x293c4e9894f0d42 0x1d843b187651386 0xcc440c84d90a16 0x21fc44486311656) (w 0x224a152c16910a6 0x2dc435982a5166e 0x11cc44383270652 0x2d1c28542a5912a)) (q (w 0x1a824aec9a30663 0x47c38c84d3062e 0x19dc3d882d70dee 0x1d9436289d3129e) (w 0x102c56887670ec6 0x6440c787dd0ffa 0x214c43f88890276 0x18c459585c9063e)))) (q (q (q (w 0xa8c0d444d382d2 0xd5430786110862 0x1b0c36587730e1e 0xc4c2c18355823e) (w 0x1a8433989630cee 0x1d9452789d3129e 0x136428587610ec6 0x18c459584d31032)) (q (w 0x5a4429887f1112 0x9ba218c5c90b82 0x6445b18b6503e6 0x2a441f2886c89a7) (w 0x1ff21f2c6b112aa 0x47c3ee82dd032e 0x18ec31c84070816 0x15dc4b186790bee))) (q (q (w 0x1b144a783e5111a 0x136428587670eca 0x10c444984d31032 0x2dc42df85c1111e) (w 0xc9c194824502d2 0x2244429887f1112 0x224415286b108e6 0x1f72152c895110e)) (q (w 0xb844c2876b04c2 0xc743aa887b0ffa 0x11cc1f2c83303f6 0x268c4b884d38656) (w 0x11cc31886770f7a 0x4f4446470f8596 0x253c33c87558aee 0xb2c23984d30eca))))) (q (q (q (q (w 0x1ef2269c70f1126 0xb2c239867912ba 0x134c40c84d90eaa 0x224a269c70f1126) (w 0x19dc318870f827a 0x2c0c3b2888d129e 0x6443ee840b15a2 0x1ff40b482cb08e6)) (q (w 0x8223aac4d3022a 0x22321c8c5a90722 0x19dc2bb86310e1e 0x142c3b2894f0cf2) (w 0x5a43aa881909b2 0x134e165847309a6 0x19dc3de89a307c9 0xb2c23988930c62))) (q (q (w 0x6a387c32b1122 0x100c4418b2d0f16 0x18e408f85f507fa 0x160c2c0862f0c76) (w 0x253c33c86770aee 0x1d9c3b289c30d8a 0x214c43f88890ec2 0x1c3c1f2801b8d62)) (q (w 0x224426982cb08e6 0x224a201c32b048a 0x1d9400d894f1482 0x100c40c84d90662) (w 0xb2c239832b048a 0x19e2201c89109a6 0x1a8a387c6a30bda 0x1c64395831709ae)))) (q (q (q (w 0x87437b86c3023e 0x160c2c0863b0c72 0xb9c33c86770ed6 0x21ec4e9894f05c2) (w 0x2b4418e87630eca 0x4ec0c887dd1066 0xc7c429887f1112 0x68226bc1690596)) (q (w 0x1b34386824d0106 0x47c00d86a30442 0x18c431d86391126 0x19e433b85830b02) (w 0x1d8c3b289d3129e 0x135c40c84d90662 0xb2c2698403022a 0x645b38895054a))) (q (q (w 0x2244429887f1112 0x11cc443831f112e 0xe040ff859e8033 0x18ec31c811e822b) (w 0xcc61e38062854b 0xc4c2c1858106a9 0x19dc3398963062a 0x18c435087830d3a)) (q (w 0x1d8c4e98761149e 0x1a721aac765129e 0x19e21e3c6310862 0x223a201c58305ba) (w 0xefc1c487c90722 0x21ea1c8c24d00ba 0x134e18e81730f8e 0x101e20385810bed)))))))) (q (q (q (q (q (q (q (w 0x220c4428a8f1125 0x1acc3b585030c8a 0x223c44087dd04c2 0x16fc2e083fd0816) (w 0x15d40ff85f30bee 0x21fc331868f0d1a 0x142c3b386c510a6 0x28a31dc24502d2)) (q (w 0xc2c162802d0432 0x199c5b2888f0612 0x2dc444985c1165a 0x21ec31d8895078e) (w 0x1d8c4e98833063a 0x224419381690a16 0x225c44380190652 0x1ff423f88828147))) (q (q (w 0xf1e20587dd032e 0x18ee3b386c50bee 0x15d431d83c70a19 0xc7443d86630d1e) (w 0xf1e12281691066 0x19bc08f83130d41 0x274c2fb85f50b06 0x14343b387630d8a)) (q (w 0x65c40c87dd0816 0x122424587fd15fa 0x9141e38895090a 0x214c43f8889064e) (w 0xca444880a302d2 0x28e44b88870032 0x2dc21e3c6630d1d 0xf1c44a848b0862)))) (q (q (q (w 0x8a4449826f03fe 0x21ec185830d165a 0x20cc193831d0266 0x20640c8818f0ffa) (w 0x28c26584d9110a 0x221c44b88910652 0xa945b640198032 0x100c20386770fba)) (q (w 0x1ff4362894f04c2 0xba43b387650ed6 0x134c43d850b05c2 0x214c43f8889063a) (w 0x28e0fd82450596 0x2234449801b0279 0x19e433b85770c62 0x20ca00dc765129e))) (q (q (w 0xcac5b788950146 0x274c4a7870e8147 0xa963b187650036 0x79444a801b07c9) (w 0x136440c832b048a 0x28e16588910146 0x1ff40f2c2e913bd 0x28c5b788950916)) (q (w 0x1bf40e383908147 0x22343b9872b0e1a 0x18e436186cd0d96 0x17b42bb85810bde) (w 0x19e433b889303de 0x253c11083550626 0x1d9400d88191486 0xa9426b87610ece))))) (q (q (q (q (w 0x214c43f88890a16 0xb2c18f88971122 0x28c5b7889502d2 0x6e44b88870032) (w 0x71e41987411129 0x6c26c881909ae 0x221c00c80a31122 0x122c0e3401b912e)) (q (w 0x640f287fd0036 0x30c0d64019910e 0x77c1a5401b805a 0xc32051c2150482) (w 0x85418741c78426 0xe4623f889e854b 0x8fa1f2c3931141 0x3442c440780f6))) (q (q (w 0xc32218c8a7001e 0x133458444858266 0x10c600484308913 0x134e22e84530c49) (w 0x90226bc50315b5 0x97c11f45ed80f2 0x18e610a830c8bdf 0x134a31dca7f0b79)) (q (w 0x17fc12046a38a6e 0x1bf6129823e8def 0x110a2b0c5610ded 0x199435146f788a6) (w 0x2d242198a0a8d47 0x1c3e35688b28e1b 0x1c661a5862b0cd5 0x15d43a0c9c314ad)))) (q (q (q (w 0x1aac459475588da 0xd3c3ba89968ee7 0x12b4504846a8f17 0x1f1e14083088f63) (w 0x1dce26484d10ee5 0x16f42db83c5075d 0x25761c489f28f93 0x28d2148c7af0521)) (q (w 0x29400a47af84be 0x10c200ac9c313fe 0xbe41964431914e 0xa1c185497184ce) (w 0x282e3588ad89413 0x122c23f8a8d1161 0x295e03d82409483 0x1ac42af83790155))) (q (q (w 0x21b429b88768abf 0xa04322862690ef 0x2a460e9823c951f 0x2b6618680c50611) (w 0xe9c44e84351069 0xe240908b051142 0x206a21ac9ab13fe 0x132c26c88a10266)) (q (w 0x10d621a87610a1a 0x21ec11f80290479 0xf6c44e4adb848a 0x1f7a582c06700fe) (w 0xfe2595c8ad0802 0x102596c61908ae 0x205208bc1170402 0x13a426042018302)))))) (q (q (q (q (q (w 0x2d1e2df85a8966f 0x2d8e2ad87a50c1d 0x17da5b2c5bf0be9 0x2d9e2bb85ad149a) (w 0x2dbe0dd82531451 0x8fa5b8c7a50c21 0x29ac30745ff8bfe 0x3040d84a6b92c6)) (q (w 0x130c22a8ab696e7 0x91c0da4ab7898e 0x2dde0ee82c696eb 0x2de60d781ad0485) (w 0x2ada5bdc79b0f51 0xdd61f883ed06ea 0x1aac35483cd09f5 0x18bc26785f2956f))) (q (q (w 0x133e347868d0aea 0x1aa25beca31123d 0x15045314b7f8532 0x98c1934335866a) (w 0x2e063c387768a83 0x15ca2adc55b0b5a 0x17ca5c1c0290056 0x105c3454b858aea)) (q (w 0x2e261f985f4970f 0x10b422284550985 0x2e2e1178562885b 0x2cda54ec3591539) (w 0x139e19e84e710de 0x21be02c805b14c5 0x298e09280cf0291 0x158a59bc52f0c21)))) (q (q (q (w 0x1aac184822d09e2 0x12dc3594b8d8d52 0x1acc25786aa971f 0x134c32086250eb6) (w 0x1cc43a344af8cbe 0x2b7c34482950a96 0x189406484af0d1a 0x12be32f86410c4e)) (q (w 0x19062db83c50b79 0x17da398c3fd0fc5 0xc9c4ab4b918802 0x16740ff8687042a) (w 0xff459246878702 0x20dc0bb87e092af 0x1a1c3204b25917a 0x134c2a58381068a))) (q (q (w 0x197c07e46878cbe 0x175c10785ba9727 0xe9424e82ff0e8e 0xbfe14a833b0682) (w 0x2e4c17f8b8f10f9 0x1a1c34584d3095e 0x197c31386250192 0xbfe32f84d30eb6)) (q (w 0x1d1a24ec31d1095 0x15342eb85910502 0x140c436887713f6 0x12bc09e875b096e) (w 0x134c31386250192 0x1a2a17fc2ff0cbe 0xd142cc8a3503f6 0x2a3c107854d0e8e))))) (q (q (q (q (w 0x137c25b85b50b7a 0x134c17f86b30eb6 0x197c31386250192 0x12de2e885b685ff) (w 0x6c45c1823f0115 0x8bc2de830d00aa 0x83c25b8ac50b6e 0x1a3456f82950e8e)) (q (w 0x1a242a586270192 0x22e32f862505fe 0xcf43128b8f0eb5 0x1d1c10785bd0116) (w 0x152c56f868d052a 0x189406482ff0d12 0xf6a045c65f0c4e 0xcfc3ad42ff87fa))) (q (q (w 0x21d42da84c30b46 0x12aa269c05700a6 0x1c1a2ddc4cd135a 0x1c82104c2090d7e) (w 0x1a1e48e800d0012 0x2235fc4c90d59 0x1d1a383c255049e 0x3a43ac255049e)) (q (w 0x6bc11e487d908a 0x240d6800d0012 0x27ee42289ad801a 0x211400680090e15) (w 0xc74547c87d146b 0x181c4564b8f8862 0xf6a5c9c3f30802 0x2e5625587238e46)))) (q (q (q (w 0x21f4218831d13f5 0x2c2243ec431063a 0x2b6438549fb88fa 0x8fc11e8029009a) (w 0x259a5cbc20b061a 0x259e11f823d009a 0xc341058ad90416 0xba443e8b998416)) (q (w 0x7960f282f905e6 0x1c2a2ddc3930b75 0x2114383800d001e 0xba41278431063a) (w 0x7960f282f905e6 0xbce26484d10e1d 0x79617481e513bd 0x26b217ccad912cd))) (q (q (w 0xbe4186470f801e 0x21145cc870e85f3 0x26b618d89e890fb 0x1ca400748999132) (w 0x25741ed49e9800e 0x17044ff895d9092 0x5fc19184f30e3a 0x25720bfc4010622)) (q (w 0x1ea436289a51562 0x4cc41f84330c26 0x1004318817f102a 0xc341058a3482ff) (w 0xf6a38ec84513d2 0x10041c98ab112ea 0x19c0bf883c92bb 0xfe20bfc07f1076))))))) (q (q (q (q (q (w 0x1ab44f4c6a908c2 0x21340bf8851146b 0x76c13982850486 0x213c16587290612) (w 0x94c38e87d91096 0x914114822f04a2 0x1edc557417f951e 0x5fc43e471d8726)) (q (w 0x1ede536867482ff 0xa1442689cb14ce 0xc24536c84f04e6 0x20da5cdc84f0aee) (w 0xbc41718a1f02fe 0x5fe0f2889905da 0x245cec00f10b9 0x2e7e460820b0426))) (q (q (w 0x8bc30885b71581 0x1ecc527896714fe 0xc342a885770cea 0x230456c874704e6) (w 0x2e7c18482851192 0x18442ba8b7a9583 0x22dc29685710802 0x1fc5c1802b0fc2)) (q (w 0x90c394824504a2 0x2b0656088c312ce 0xc3417888cb0596 0x1d1c15682b104e6) (w 0xa1446488c115b2 0xb8c1768b9f0612 0x5fc18d8899143e 0x2d7c11e4b7b83ca)))) (q (q (q (w 0xab43a38b7b0c5e 0x2e7c460830915b2 0x287c44c82e305da 0x2dee0f2817f0636) (w 0x2304004800d1739 0x2e861298966973b 0x2dec56c830d118e 0xc6c5ce8a1f173e)) (q (w 0x226417182ed02fe 0x2b044634b7b83ca 0xab446486311742 0xc3413982850562) (w 0xbc446582cb0612 0xbb45ce8a1f173e 0x2dec466889905c6 0x2b060bf831b03ca))) (q (q (w 0x2dee11e82ad060d 0x287c5cf8ad91581 0x79444c82e305da 0x14e20bfc17f0636) (w 0x29720f2c6270ef6 0x2b0630186090796 0x12aa5d1c4cb0e39 0x2d8a5d2c6110922)) (q (w 0x19da5b1c34f0866 0x11f445c4ba795fe 0x2eae06484c69753 0x27561ff839313a9) (w 0xc225d6c6690ae5 0x2ec61078baf8562 0x16e429683890f39 0xd3c45c479d8b6e))))) (q (q (q (w 0x7d411e4bb39186 0x27a45064bb583f6 0x25242ab49e98baa 0x27ee21989fa976f) (w 0xfe25dcc4550885 0x13344ea4a7194e2 0x2dbe2ed8b6e9777 0xc225dec20b0619)) (q (w 0x29c42944bbf852a 0xffc20588e08a53 0x132c266882c94e3 0x2f060ed8242905b) (w 0x143a553caa70bed 0x1822398cad10e62 0xffc2c64bc3883e 0x61c2058b02978b))) (w 0x2f263648760978f 0x1604558870916e9 0x2d641ed44038806 0xb03))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,4605259070036403376382635194481843891018940450),(12,1135039062526664878),(13,116009685147786),(15,125730867955240634914242567),(56,123708749971630),(69,9187577560622870315190),(78,623994928667413969166959075535),(81,8375614539217297850503),(82,100949254004974105169363023),(85,8486502187386772472008),(86,1121530463808970968),(90,106114684526737),(109,116560246309013),(117,12953452601),(118,13208337187768711700559),(126,16510623963),(138,1117024664621359281),(139,977391082718494857),(143,20771479616325677961960456857401491490),(148,136902151168160),(158,16309346526),(168,121508115734677),(171,123706736386193),(175,136901614297262),(186,1008885485730537503),(189,3122240455364105195389349438561857214248787978),(191,1515673),(201,1540347076943732758),(204,1090000317541212365),(210,1324087979945549830),(212,1378131176279400466),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(227,11745312907),(230,2515266406971510306941989988876316),(236,5111776358256927579784468160151687),(241,616568497062355382568473772206),(242,76171477328801312108126386),(243,1035927981128999046),(251,37783212016548400826384464),(256,702614870398582801),(260,19948899530793344705839110),(269,1053937981860438154),(273,2434149150677748508063339809095720),(275,130870204740245898366631948),(277,133606166765787),(293,13577312602188096741393),(306,1107986675685277831),(309,2089306092920087586909012038434833),(315,12013912178),(324,1089971177462849682),(328,511805285337479959051515661745160391819330),(338,129204563075226),(359,9187586568370605531319),(377,8707682909056487833629),(380,11812593834),(383,12322934001327489499150),(408,914325292021031050),(409,2028466291749516060052333485178886),(410,245127845437653925773738852358),(411,8670987650219026014347),(412,14794739153262386675778),(421,15705358563),(425,12765709898993713274909),(426,480499473734255572127530993747382554083357),(438,16617155289764583561958767352223170594),(442,68916963058804721404035214),(456,819708464468508697),(461,12175256455500821782538),(462,2150183031385254387290908018622491),(463,827043686533867342118183862342),(479,128452353245149422426865676),(483,1121523865061097655),(496,1135043461982863572),(498,8043600130098720235574),(506,2941263),(508,1117027414004367540),(513,154695908942040670056164735454049429049322831961492369447328096273),(515,932341891634380945),(518,1026944424327389391),(519,1085492868750647503),(523,1135041812513849524),(526,3514715),(527,1085492869623087313),(529,132504104575136),(530,16242262243),(534,73148203427453171515146379),(536,819754099772031030),(538,39050190155988469843156792206879358993),(540,136355079839911),(550,1121530463204991160),(551,517249969341432039186687935647780430217282),(561,510089327871905458889097920526),(562,136355885244595),(570,1121523315976634537),(573,1067476821644869837),(578,14698234013),(580,29319808829438021958082586),(584,3039579),(585,1121521666105114777),(589,136354476007629),(590,16107044919),(599,1139547611231772898),(603,1085496717980573866),(615,5050929123097377566679299564994608),(617,343045504566686012028493839143023358075019),(619,1058466322915647686),(623,1085496717980950733),(627,9335079444072562860186),(628,1139536064883155144),(631,1914073277308387342),(633,37783212016548399215509552),(635,139104597221533),(648,2454451367624149555046293497446417),(650,16711999710),(660,1117027414004564148),(661,15532554874664910053401),(664,1067481768574460076),(665,1107986124989735047),(666,9076622340315030012054),(668,1135043461982617785),(669,135804988711095),(670,999920078252826651),(672,132504104665261),(685,32342566145363964701524006),(686,15503966391),(687,9113741025488798302407),(688,74660061741312600339505294),(689,1080994218401956012),(702,20106703344301110340738612848971055138),(703,1053937981860438171),(704,1634850650502807566),(707,13282196222757367775272),(710,29319698112943135964528654),(717,1117024664621465768),(718,1080992019110232232),(719,1117024664621220008),(720,1117020816129196200),(721,1135039063399170220),(728,1135039063399416012),(733,264948488215864786404084260890),(739,95665229881427),(741,1135039063399415980),(752,1044962120432017583),(753,134704738697353),(754,1117027414004408500),(755,9298226494919463903404),(756,136905775415523),(758,792729752825897095),(759,1085463728873414798),(767,8892380097151891751054),(770,133605831098551),(782,67103057766501668680491147),(793,13872496542212319518776),(796,15772016794),(797,1090000317876617386),(798,8597182651829029781705),(799,9335160520411197120690),(800,129207784546474),(810,1121523315976364201),(811,1103511116020621519),(812,8633945522390900760714),(813,11252964273515818975266),(814,8929287106547042967691),(830,1135041812513890484),(835,8929034874177625145458),(849,1094503917571219669),(851,5132046385739771224857775691129033),(858,14351864145614343323654),(859,8486502186836680622214),(860,14499438098204019736582),(861,14647012050793696149510),(862,127242025229758921382625287),(863,16980475997),(864,15089733908562725388294),(865,15089887040847405711394),(866,3481969),(867,3547423),(868,1860046026913366058),(869,14315123789751604543522),(870,14499591230488700059682),(874,3481873),(875,3514641),(876,3547409),(878,3449113),(879,3514649),(880,3547417),(883,3514653),(884,3547421),(885,3023135),(889,129204361674894),(890,14647165183078376472610),(891,119861331779730),(892,126034501461787381667807244),(893,3039575),(894,1085463729074946190),(895,113811198886027),(897,1121521666642092236),(898,14647165200672710262850),(899,8412584591307564245127),(900,14942313105852063088706),(901,80273610948638),(902,34760011924706101771681818),(903,8412526042313250930856),(905,11326598117525976858630),(908,614092919657974896442501152946),(909,1035908187906162790),(910,309519165923766794971609792538),(911,3547457),(912,1089951383434608754),(913,1562793056464879630),(914,1080944184179867760),(915,702641815480746012),(916,833266548122951814),(917,15052993570294320398402),(918,1116972981198831736),(919,9187564044322335940742),(920,106393072833226210968010784),(923,1053922586415644778),(924,999913480378728519),(927,284758853980834210783664201807),(928,1544801199621603384),(930,13318999609771288756258),(931,8412526043962317013138),(933,29319845722928921511723030),(935,106115154288793),(937,9076843046387410649288),(938,70424393500982588605923350),(941,9076897096180008960212),(942,37783211944479808718897181),(943,981882586778534034),(948,981882585771819146),(949,98967724851368),(951,8855486620552901755047),(952,36574286084332234618626073),(953,9002830814235840659485),(954,1544778107864006670),(956,1458219),(957,1108019114164265138),(960,309521584070648513799190675530),(961,114852565094406983399596124),(962,1139536064882999453),(963,3416427),(965,284757342233196325944452268046),(968,15975173134797358104608),(969,70730351783723615630491846),(973,1914091971019407408),(974,4787230549663885844985537347600398),(977,1860050425496748082),(978,3039591),(979,3449203),(983,1085486820698218641),(984,27506309415048039130251290),(987,36574286205938771480215602),(988,123706736386205),(992,20106865608529699711243525526577840162),(993,1508769654561849426),(995,16308936874),(996,8670987648019868237962),(1001,8707921672962785788108),(1005,27808651554922487624187926),(1021,684627416971264024),(1035,299616249518986732073845473305),(1046,1134992874514653275),(1048,132506990485680),(1066,1085495067505336465),(1068,819735405792378934),(1070,864771402066083904),(1071,927821796849270862),(1072,98967590600790),(1074,981864992377716826),(1075,1008886590141939808),(1077,125903880405126),(1078,1094504467595583690),(1079,16616688715103144019930474951534026758),(1081,164715443065075300034506988143020549177378),(1082,68915892971992665942253714),(1083,76171292834334579537576138),(1084,1135006073687965820),(1086,810744701695361054),(1100,1573046),(1141,1666466560019677234),(1184,1878051077896093722),(1185,12618009843415447429145),(1186,125359158403281),(1187,999912930287362190),(1188,3383655),(1189,3383583),(1190,9150621011627119288416),(1191,3449209),(1192,5050929130352630048749248535003303),(1193,3088753),(1194,1094503917638443206),(1195,34156139369260888915304480),(1196,3088671),(1197,1544788004676763680),(1198,309519165923762284772831928334),(1199,36573843403003012200005657),(1200,36574286124865180886564896),(1201,13872496542763753201752),(1202,1860035030454779926),(1203,792729753094414482),(1204,36574175471427834488602680),(1205,1108012517094400166),(1206,2028448957264014187371642338213922),(1207,3481959),(1208,869287647553724561),(1209,1108019113090236533),(1210,3023183),(1211,1108019111345447062),(1212,9076626847213594812551),(1213,13208413754460270772294),(1214,16308953258),(1215,11409793163),(1216,15771983902),(1217,15771869323),(1218,12987016787981636935697),(1219,133602676392070),(1220,8929224051753676865738),(1221,614090803520588094463159877662),(1222,8043735295270669877451),(1223,36574175493949131160223792),(1224,309521583996834513706558095408),(1225,139104596893867),(1226,8154325639884241059904),(1227,103367400792108542938767439),(1228,9076843046387410460847),(1229,9076843046387410460841),(1230,15772000410),(1231,80273610948694),(1232,579423041886100374585972310154),(1233,3514721),(1234,3481935),(1235,8892344075504450085024),(1236,3514703),(1237,3383643),(1238,1491009),(1239,3121499),(1240,1134987379708313724),(1241,8412728729038447321295),(1242,1139536065151606984),(1243,599233709365916789913710870732),(1244,1139531664957218976),(1245,8301989711202151415872),(1246,3449175),(1247,133603012305062),(1248,1292577078822649870),(1249,3383639),(1250,12987070831176628568093),(1251,36574286084332233813327894),(1252,34156139261164601313984526),(1253,1089999759597133854),(1254,106114617548960),(1255,1117015865104736310),(1256,2892119),(1257,3416445),(1258,264948488252807814147404341262),(1259,1135013221050491004),(1260,869296444452053116),(1261,2072805),(1262,136902151168176),(1263,1491118),(1264,16309272759),(1265,11745411211),(1266,1585386372356243488),(1267,1860035030454681622),(1268,9335169527061300019373),(1269,106115221569709),(1270,1458315),(1271,1008900334574157920),(1272,129204428857510),(1273,129758144315567),(1274,999920078253801555),(1275,132504104665263),(1276,1085496717980852429),(1277,299616249703458678613349761050),(1278,16510623951),(1279,3383631),(1280,9187586561773535764633),(1281,9335174032859749343413),(1282,8302030243594234626078),(1283,3416411),(1284,16308715667),(1285,8377246771559326952917788577693783),(1286,139103993299117),(1287,31435871735624143372337174),(1288,123708011634841),(1289,139104932823221),(1290,62262926697436830488510478),(1291,4219246330294658328979492876402824),(1292,1040432130981970062),(1293,133053122248874),(1294,30225064149931420949954570),(1295,1573038),(1296,13208413754460270542886),(1297,95667310641286),(1298,113811266068619),(1299,1035923583082487942),(1300,74962293209726508034556072),(1301,869290946692694158),(1302,869295345141883022),(1303,12282405034),(1304,136905708314808),(1305,1107986675685073043),(1306,1139547061408858292),(1307,8855446076609705607312),(1308,1107986124788383891),(1309,136351119581273),(1310,9298167939323382202461),(1311,1135039063399211180),(1312,9113511280876987007001),(1313,3383659),(1314,3088747),(1315,8523395675534191083655),(1316,1116994424628682904),(1317,70730351783723065270190218),(1318,3023211),(1319,3383667),(1320,1661887643309064234),(1321,70730351788228314701971594),(1322,3039601),(1323,932341891634348177),(1324,1661887643308867626),(1325,34156139382762341008801834),(1326,1135037413930401964),(1327,12416622746),(1328,2028448957264014187361744988487686),(1329,703177750965524787600633831443),(1330,13872496542762679066649),(1331,1135043453391888414),(1332,3416435),(1333,299616552599090951114170499154),(1334,5111781309108619257439356522528798),(1335,1112455085839638614),(1336,1080977166776803345),(1337,135797337145398),(1338,12282405018),(1339,1085495067505336495),(1340,8191291231259122057351),(1341,1085473625149415598),(1342,15101239470),(1343,16242229475),(1344,14020088509751603503133),(1345,129207784136843),(1346,8670969634171181908110),(1347,129207784038539),(1348,896313094615187591),(1349,9039913523944877555868),(1350,136905774252086),(1351,98967590600734),(1352,1040428282691272873),(1353,999920078253867155),(1354,3481963),(1355,96218677321870),(1356,134706416476306),(1357,106115154444457),(1358,8892330556458223648903),(1359,132506990280785),(1360,1612416766616289350),(1361,2028463814962558657141726528421898),(1362,9298086821201158496334),(1363,34155991763780352531103776),(1364,1040455772025438313),(1365,69520577260741613749321862),(1366,8560226104488653357120),(1367,14020088508102268911676),(1368,13577366650333239574576),(1369,1067475172176052429),(1370,74962293209726508034818248),(1371,9335151502766045298844),(1372,104576031414278396255133725),(1373,9150449853405299318936),(1374,139104597450925),(1375,13872496542762007986201),(1376,9298244509318241452204),(1377,74357940890290749482926144),(1378,616568497505117774933978185928),(1379,9187586552975295127721),(1380,1058442130840731787),(1381,1085491219147604166),(1382,9150598492535645274264),(1383,1013431976714641568),(1384,12987016787981636993041),(1385,3023201),(1386,133602945056918),(1387,74357904059848598733832360),(1388,1392787),(1389,819748599729930289),(1390,139104597319899),(1391,1121531563521802409),(1392,1080992019110232241),(1393,1121531562716233845),(1394,8486502192334641946826),(1395,693282995252667918627511648273),(1396,73148203431966120884166861),(1397,1108012515953549478),(1398,9076897096180613046482),(1399,70730351792736862400528588),(1400,12987016787981905403921),(1401,819718360207614006),(1402,1589832798117167152),(1403,13356005721448725102666),(1404,34156139337732942207516704),(1405,29319698144468883111936022),(1406,106115221397657),(1407,1697910392007360544),(1408,16443154602),(1409,299615645461932312132019552281),(1410,826998958824431004027525349430),(1411,999913480378343563),(1412,29319845736440270149648410),(1413,8265136760399987286172),(1414,1108019665061036215),(1415,13577312604388663763017),(1416,783705507583762513),(1417,8966144556550051135635),(1418,106115221397649),(1419,8043708269824413597895),(1420,1094496769940209811),(1421,13577312604388730871887),(1422,623996742277540349892034724050),(1423,36574286156395326617550880),(1424,1801469541252227090),(1425,106115154313369),(1426,1008911879311458337),(1427,8523395674984099725447),(1428,623997044508990752148120076468),(1429,8855256889683039871030),(1430,1117028513717313716),(1431,130307900334258),(1432,16510574799),(1433,1067478470241165512),(1434,1013431976714764369),(1435,13651113095330943262770),(1436,1080994218402029740),(1437,1589832797848731696),(1438,3514711),(1439,1094503914081181830),(1440,123706736386201),(1441,34155991763778151360233489),(1442,12618090910408166268950),(1443,1630433364417462314),(1444,12618090910408166268998),(1445,999913480378728583),(1446,13577348635934461657136),(1447,309521584070549424160954048537),(1448,5050919223205353812402477366673610),(1449,37782916796574629366071325),(1450,69520909405732027682111622),(1451,9003105611337472557234),(1453,133055135768755),(1454,4990074472390355851170062129324203),(1455,139104596926637),(1456,12953518129),(1457,287236849531992826346637746214),(1458,1657454962584191024),(1459,2454451368833296762607008112574506),(1460,16711925943),(1461,170157800514327138535910292746713447022621),(1462,34156139337730741036646417),(1463,76473708761179824573505709),(1464,1616856045618741298),(1465,98416425255046),(1467,9076838516946374090902),(1468,788210208669253766),(1469,6826119562773111586970),(1470,135255299653752),(1471,139104060088499),(1472,2974055),(1473,1108012517093924999),(1474,1657452763561164848),(1475,623997044508990752147784532148),(1476,1657439569421631536),(1477,1080994218401956017),(1478,9335151511563212169394),(1479,100067639132328),(1480,13577312602188029493265),(1481,71333338764784021524627473),(1482,27808651518889292021841934),(1483,96768768712734),(1484,11812593837),(1485,5111781309108619216911907678519326),(1486,864790096045736000),(1487,7084360468456138932288),(1488,8892118868581959295122),(1489,309519165923789312969746645018),(1490,287236849347498364010905354266),(1491,36574286124867380446691360),(1492,864757655418904640),(1493,8191340768108123209875),(1494,1040455772025577638),(1495,135802102669482),(1496,1112518312993415341),(1497,1035933472713662528),(1498,101716571013289),(1499,1860043827621675046),(1500,121510666330258),(1501,264948488215860256965732212750),(1502,11745468570),(1503,12416622762),(1504,824254950485901447),(1505,8892375604000980631728),(1506,29319698108434585984573454),(1507,36574175471427282584936465),(1508,1589830049271136298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d625a3ca43168d 0xbec00444ef89de 0xe0c08b4b5985ea 0xe0e1ff850e822f) (w 0x2dd652f82890615 0x20b441184d9120d 0x2a9655288e2905b 0x2f2e3fb86310fe5)) (q (w 0x2f363ab87a70c25 0x2d125a7c483169d 0xda42fb495b92b6 0x1b5c4ff879f07ba) (w 0x100401c80990da6 0x1b4e1e685628133 0x2f3e35586a9042a 0x2f4e14e8bd1977e))) (q (q (w 0x1ffc5eac17f0651 0x22645ea87f897af 0x2f6418e8bd697b3 0x6045dd4bd79132) (w 0x2eee1a78bc48303 0x2f6642c831d0e15 0x5540ac83cf00c5 0x56610a87c882ab)) (q (w 0x296a1e7c2150b79 0x19aa52dc3930802 0x13f22b6c4250ada 0x27ca27ec33b067a) (w 0x20b451e4bdb8b7e 0x28f618e88a2905b 0x12744564bdd9082 0x5f45338ba6893b)))) (q (q (q (w 0x213c40a884d0916 0x2f86195889897bf 0x19dc5f1c4831079 0x854332834a97cb) (w 0x31c56c862b0c52 0x4bc0aa4be79412 0x2f6c42441558016 0x1e0c34e838917b7)) (q (w 0x4d441f84d10956 0x274c3d989ab0242 0x20545f28a5f0f6a 0x2f9c4268a6702aa) (w 0xbd414e829b109e 0x9fc127825b0596 0x12745eb832910a2 0x93c12a8b8f04ba))) (q (q (w 0x2fa64ef889917c2 0x1b4e35486d30d55 0xca410a8beb853a 0x205c44f4bed95b2) (w 0x4d42e588a105e6 0x2b6418582150242 0x554457881b063a 0xa7414d88b117ce)) (q (w 0xc7413f8bd705ea 0x9545c78bed17d2 0x2f8412d824f04ba 0x226419489df1132) (w 0x2fa6194889882ab 0x291a5f6c48b16d9 0xfcc200889d0a02 0x15ac33288ae97df))))) (q (q (q (q (w 0x19dc29685750c62 0x290c4a785a90cf2 0x2fbc2fa87950f32 0x2fbe2e089911152) (w 0x228c5f78483113d 0x8cc45585c117da 0x8541098235035e 0x5545eb8bbf040e)) (q (w 0x91417a88b10596 0x97424e825b0fbe 0x22ca5f6c9df1132 0x1f7c0b78bed17a2) (w 0x2f5c4ef825b04ba 0x2fa414e81c1063a 0x2f4644c832b1132 0x2fa611e82151581))) (q (q (w 0x100e2f8838d0805 0x2f841278255171d 0x2f4644c89df17a2 0x2d2a5e9cbd30651) (w 0x21045f0c83b0a02 0xe241f9840b0802 0x290c36285ab0bea 0x2f825f6c7c50f9a)) (q (w 0x2ee25f0c3f30802 0x110a5dcc62b0966 0x102c5ee4bef89fe 0x1e5422a85f517de) (w 0x199452186b30c52 0x2ee4296834b0b52 0x17042648783109a 0x132c5ee4bf19092)))) (q (q (q (w 0x107441d84a90a02 0x16a441f878d14b6 0x18a4296842b0972 0x48442885c103ca) (w 0x2fd65a7883c97e7 0x4cc5ee84d91029 0x1e0c5fa883f09fe 0x20d43598bf3109a)) (q (w 0x2db25f9c84f10a2 0x109a5fac48b030e 0x2b34423803306ba 0x11cc08b899101ee) (w 0x1ac42928527159e 0x3ec52f8bf117e6 0x210414e82950596 0x2f5c17a884f17ea))) (q (q (w 0x6bc5f68233046a 0x1704103821302aa 0xca44248bd310a2 0x12741278255171e) (w 0x226412d87d904ba 0xc245e8824513be 0x9545c78329052a 0x3de44c89df049e)) (q (w 0xa5407b89810611 0x9545c78bd10652 0x3de44c89df049e 0x45e5c181df0481) (w 0x2a3c0aac1d10bd9 0x14961058213035e 0x8f403c80770359 0xf6a292c525047e)))))) (q (q (q (q (q (w 0x27fc362894f0806 0x17043e287cd0f96 0x3dc19544038802 0x2f6c2fa40f79132) (w 0xb412045279562 0xf2c2f145ed804e 0x1a3c301868b040a 0x1ac41778595039e)) (q (w 0x2b361168a8e8bc7 0x178e2fe85e3047a 0xb0c567c5ed16e5 0x2a3a5e8c6b1058e) (w 0x13ea5ebc25904a6 0x1e141e489b509d2 0x8bc5cb43c988c2 0x1a341c0876e88c3))) (q (q (w 0xcf44a8476f8d16 0x25463b7841708ba 0x7b414783bd06d9 0x1a7c34e85f10442) (w 0x123408f41ed8be6 0x211a147c2dd05ae 0x11f441e436d8aae 0x20ca5f6c96117b7)) (q (w 0x8cc1614bf18bc2 0x287c5eb82991602 0x2fce358831f1132 0xa6458080530615) (w 0x2fe60ee89e297ef 0x2fee116822f0479 0x17ca5fec3fd0a19 0x17343564bff8aee)))) (q (q (q (w 0x300e12988329803 0xf2635483c90d59 0x20c2602c4331079 0x21141e485db1806) (w 0x193c35448318bb6 0xbd417288989807 0xc9c44c4c078d1a 0x182460386630cfe)) (q (w 0x141c25084fb08b6 0x26d4420467f8276 0x1e1441f88150cfe 0x2114304859309d2) (w 0x300c50983cd0c9e 0x301e17a88988cff 0x251434486910cc6 0x20ea4a2c8450bf2))) (q (q (w 0x20fc3538c098e7e 0xca442a81a109d6 0x124c1a28319106e 0x301c348847308b6) (w 0x20d441e884d108e 0x1ac4331865f0cc2 0x1a9e283864f108a 0x1a9c3458a03180d)) (q (w 0x97c10d46a78c9e 0x269c5df819f00a6 0x1ac417a82f714be 0x125427a86890d22) (w 0x17ec3538841136a 0x173442489450cfe 0x284c60183cd0b7e 0x20ca0cfc8450c9e))))) (q (q (q (q (w 0x198c44c42f797ae 0x1a9e17d83268cff 0x226233fc2f70cfe 0x1a2c42ac2fb05de) (w 0x178c30449458b2a 0x9640e786b30c06 0x19fc2ca89ad143e 0x9a419345e3863e)) (q (w 0x251434285e3106e 0x11fc41e45e38cfe 0x178c42a868e8d0b 0x67c54785950cfe) (w 0x178e17783c6833f 0x86a33fc4190341 0xc2c029813917ce 0x86a42ac2810612))) (q (q (w 0xc24185805314ee 0x277a4a2c6a90b9a 0x269e13c829513ee 0x13a441d8393107d) (w 0x290c21084190b56 0x14240a787610342 0x28142fe88410656 0xc2c4a2820707e6)) (q (w 0x1a4c42289a70612 0x1fe441e84830bd6 0x16fc35584c9109e 0x67c35485cd1092) (w 0x10ac315884c8a13 0x211a2fecb0913f6 0x12c42ae89e11396 0x16a429685fd107e)))) (q (q (q (w 0x62428587611486 0x48442484c90906 0x1e4c60488468bfb 0xb241a386b10cd2) (w 0x8cc42680bf0e1a 0x2f0c41f88550272 0x2b7450284ed09ea 0x84c09085fd1082)) (q (w 0x9e4184830b040e 0x142441b8a1f1132 0x16fc2e685d91092 0x120c35586a90992) (w 0x17ac3498845107a 0x67e3fc819f109e 0x1d22284c3930955 0x4cc26045fd93a6))) (q (q (w 0xc4409988148e1b 0x199459f862c8f27 0x140c26949458a6e 0x32430f86f70e16) (w 0x187e0e9883289a7 0x189c32286f7951e 0x1904332894509a6 0x21b42e985d70a6e)) (q (w 0x211435183450746 0x189426986268baf 0x1a042eb856a89a7 0xe8c43685d309a6) (w 0x2114351834513f2 0xd5c1ae85370cca 0x164430f856a89a7 0x14dc3328645151e))))))) (q (q (q (q (q (q (w 0xcde28183368baf 0x199419f83cb0eb6 0x187e1d5886d0a6e 0xeac30f84af10ed) (w 0x189c05680c90e16 0x14dc33284d30bae 0xe8c58940ad86ba 0x8b4108886d0e16)) (q (w 0xd5c1ae8845015a 0xd1421f870a815b 0x2b42de86410756 0xd5c1ae8537108a) (w 0xd144a28640815b 0x211405686250c86 0xd5c1ae85370cca 0x11dc240839c815b))) (q (q (w 0x26ac23584a70952 0x134434e87c51386 0x31c41f815d102a 0x20f442188390882) (w 0xcdc221439d8856 0x18bc1ce43378e16 0xcdc22080bd0eb6 0xf2c2e98851163a)) (q (w 0x21b42df83cd07a2 0x211419f83b70746 0xf5429b86650b4a 0x85c4194337909e) (w 0x16f21cec5bd042f 0x261a21fc537167e 0xd143bd843f0756 0xd741ab80ad066e)))) (q (q (q (w 0xd1c29b8665108a 0xd7c0038442815b 0xd5e1a283a5066f 0x263422083ad0e15) (w 0xa642ea86f6887f 0x10fc312862d163a 0x211419e835b12d6 0x19042db80ad0cca)) (q (w 0xd7a257c5371302 0x12dc2cf44d3800e 0x1c2c0ec87530376 0x1894325864709a6) (w 0x16dc05683ad0876 0x260432084af068a 0x2c5c3328537108a 0x14dc4c08641095e))) (q (q (w 0x14dc1ce84af815a 0xcdc2e98b1c873b 0xcde29b8665068a 0x21b4116828103b1) (w 0x14dc3bd833f0b7a 0xfdc14844d38cca 0x1b143d985f107f6 0x120c235874d1386)) (q (w 0x10ac22c811b0ff2 0x212c2cf86250406 0x134c34985cd0c8e 0xbc19b84470d46) (w 0x1d4c1af8575004a 0x210c41c8845107a 0xd1c29b86650c16 0x16fc42780ad1076))))) (q (q (q (q (w 0x762148c4af10da 0x10ec312864b0c8e 0x1c120ecc665067e 0x11ac39984770902) (w 0x1e544ff89c3073e 0x2a43ec84010be2 0x167c58e81ff0856 0xf441e585d31096)) (q (w 0x7641a283b709be 0xd7c2ba8b83004a 0x20e4422883d0ea6 0xd1c33285a51086) (w 0x16fc42780ad1076 0x12bc2de886d045a 0x9614884a10a6e 0x2c7406286a50989))) (q (q (w 0x76622086250c5a 0x1fe4148c4830ee1 0x10ac00d80bd0236 0x75c41a82870c5a) (w 0x19943248a8f03ea 0x14dc2de886d045a 0xb1441a43378c5e 0x46c3fc84830ee2)) (q (w 0x10ac064801b017a 0x18bc19b8b1d0a72 0xe7438581d90eb6 0xd6c1bd896b107a) (w 0x21b4012833d06ee 0x1994422884f095e 0x11d454740258a6e 0x10fc43685bd045a)))) (q (q (q (w 0x14dc19d837706b6 0x943228643015a 0x21b42c88acc817b 0xd141ab87530c82) (w 0x14dc3328845017a 0x943228643015a 0x2a3c2c88b5c817b 0x83c01285370cca)) (q (w 0x190c42283450c82 0x14dc31680250c8a 0xd6c4c341d98cca 0x199405e862d03b2) (w 0xa1404540bd8a6e 0x14dc33280bd0c4e 0x8fc41940bd804a 0x8442db822f150e))) (q (q (w 0x19545478537017a 0x76629b802504fa 0x11d40f18461151d 0x19041a283770b1e) (w 0x190c3228b3f0b6e 0x1429b8665108a 0x22c0ec8025017a 0x96012853703b2)) (q (w 0x2b42de8641087d 0x1dec31680bd000a 0x85c3328537004a 0x162c1a24025817a) (w 0xa04313408b8b9e 0x2f619d859e815b 0x2b20ecc8310c0d 0x7e42ea8a8f0c92)))))) (q (q (q (q (q (w 0x944aa86650ae6 0x2b629b89810b6e 0x168c0f1c4611065 0x26042db80ad0c82) (w 0xa043bd40ad8a6e 0x2b425b808b151e 0x19942b981f9108a 0x26042db802512aa)) (q (w 0xe408640258a6e 0xc9c36182cb0e56 0x25b2045c2450492 0x2da442740ad806e) (w 0x43416882dd106a 0x13fc0a281430dc2 0x84601b84d1107e 0x211a10bc3a707d9))) (q (q (w 0x160c2bd884f0a2a 0x212c10887a10be6 0x134441f84ff0d36 0x9f60cd8bd48423) (w 0x26c36b879f0be9 0x1b0c39584090072 0xc4c13e87f90422 0x50c26d8147062a)) (q (w 0x210c41c882f09ba 0x50e34d84731096 0x11cc23e868f109d 0x9f617582c28423) (w 0x221a19bc24f047d 0x5fc08c43579476 0xdee241888286b7 0x21ec3fe8663112a)))) (q (q (q (w 0x22c424187fe873b 0x20f4241884e873f 0xfee1bf859e87ef 0x2df221fc2eb078d) (w 0x2012220c90908fa 0x244a223c47d0906 0x111e223881108fe 0x11d6474848b1005)) (q (w 0x11de12a82e70659 0x12061bf85ff0b39 0x109e19e833f084d 0x14bc21987c30149) (w 0x26241e089b6814b 0x11d447a44af8a3e 0xd2c3164475888e 0x134e1278326896f))) (q (q (w 0x96c3ec840b154d 0x27dc193884b048a 0x13e027823c89bf 0x213a29bc40d07d9) (w 0x27122e7c66317b6 0x63c3ec88150816 0x9022ebc169032e 0xbd4547404f809e)) (q (w 0x1bec30a45ff85f6 0x90230fc433168a 0x251a312c1ff03f2 0x2122321c33b0766) (w 0x82c5bd4645863a 0xc9c17382e10e1e 0x1a8e1a78afa8c97 0x1bde239868f08e9))))) (q (q (q (q (w 0xc2c186821316e5 0xcbc1a482228e0b 0xbf419442238a86 0x1f640c5884085fb) (w 0x854580417582ea 0xcbe2bb88a88317 0x17a2399c62f053d 0x152429d45e98a92)) (q (w 0x14c611785308a77 0x179a025c04b0661 0x5d459243318a9a 0x1d4e0cb89708bcf) (w 0x1d1a17ec18f05f9 0x198c1674747801e 0x1d6e0e18b6e859f 0x2b5a32ec5490cb9))) (q (q (w 0x6ac19a47718cce 0xcd60e089e88357 0x139a104c1a70411 0x7045e943438686) (w 0x1dbe518876e89cf 0x47a111c34f0445 0x140c1ba411f8a8a 0x150e2a1857c86eb)) (q (w 0x12ba2a2c48f16a1 0xa1c5f344af8a36 0x276281809c850f 0x158a2a2c4ff0a89) (w 0x114389457d845a 0x2cc073828d0352 0x185430784a9094e 0x2ce2978433168a)))) (q (q (q (w 0x1d1c5ec81d11455 0x277c1868bbd0426 0x1b4403940e79132 0x11bc0b380170d76) (w 0x68423f80e50106 0x5a442b889b0ffe 0x20d44e1894b0a0e 0x10c414e832680e7)) (q (w 0x74c56c820b0466 0xa3609a8a0883a7 0xa344ef82150c85 0xc2402986b110b2) (w 0x2c7a146c61b0616 0xfcc20888a3139e 0xd6445683ef0aee 0x22a444e828d153a))) (q (q (w 0x1ac407b81691162 0xa3631786650cbe 0x10462b2862114fd 0x10c602a84b50765) (w 0xf722b2c4330911 0x2caa036c06d06a2 0x142a1a8c25b04ba 0xb8419346bb9346)) (q (w 0x1c3a389c70f0da3 0x27ea3e1c2e705c2 0x15d456048318996 0xd042a687d290db) (w 0xb9c170876a8fa7 0x152c2a6860290ef 0x7740e78a28928b 0x255628c86b29297)))))))) (q (q (q (q (q (q (q (w 0x2aba4b6cbc50fc1 0x26363b1897193a6 0x26b633181dd0edd 0x143c3988a710fe1) (w 0x15ac4b5859e8e63 0x16361fe858c92d7 0x15dc3a0c74108dd 0xff435149c5869e)) (q (w 0x21040ce87d893d3 0xb7a4fcc3fd0802 0x210216fc6cd0e2a 0x15dc49f471593fa) (w 0xad43594a039256 0x69638081a49457 0x532380c7450b0d 0x100446c474590de))) (q (q (w 0x10cc3d84a3b8fd2 0x1fc03e870a8f63 0x29e603f8a7894ef 0x211a553c66916ed) (w 0x2b361a3834f0bc2 0x168a56bc51f0d55 0x24ea320c5b70c82 0x2de2589c9270aee)) (q (w 0x954383800d001e 0x3c38d4b17849e 0x9541278707001a 0x245c46182e1163b) (w 0x34007872c964b 0xbac595c91f0012 0x2cfe0fd824f05c2 0x12b25a8c5c116d9)))) (q (q (q (w 0x279c3ca4b5d8726 0x23cc31888f693cf 0x2dde1c985ac96df 0x21f22dac4b50b69) (w 0x27dc12e82e105ce 0x2dee10a82f896f3 0x4bc09a882d17bd 0x21f414e8a5f050e)) (q (w 0x82c2ff8ac10406 0x5fc3fc82cb15b2 0xbe25e9c25d16f6 0x9745e9870b0426) (w 0x2f6e2458ba697a7 0xc325e9cbd317b9 0x2f7e003820b1742 0x132c40a8133107d))) (q (q (w 0x1ef44d1850b09b2 0x122c43e867914be 0x2b0442785750406 0x21445e98bdf0bfe) (w 0x5fc3fc82cb02d2 0x2f4e5ee825d16f6 0x132457fcaff0cf1 0xa740cf86ab0aea)) (q (w 0x5fc3fc848b0596 0x1aac317896097cf 0x684304814f07e6 0x2f9c18085250406) (w 0x213c24582cb02d2 0x301e0bf87f917ba 0x132427589d5107d 0xfcc4b0862f0d56))))) (q (q (q (q (w 0x19c03f86091076 0x39c10187d90342 0x297c18583010a4a 0x17fc427848b180e) (w 0x5a44a2800717be 0x21240bf87f90596 0x2f4c5ee825d16f6 0x104c3c2815c93ab)) (q (w 0x28404080630342 0x180c30482410bb2 0x2f6410181f50176 0x297c18582130602) (w 0x18e0bf8945061a 0x301c050812f0341 0x80c0fa86090482 0x2f9c43e40a182fe))) (q (q (w 0x17fc42780630142 0x2f4c5ee816904ba 0x176c0ec40a193aa 0x28612e8bd30142) (w 0x1c14889f50271 0x15845338081107a 0xec409e86b3109a 0x106c28d84150a3e)) (q (w 0x9744a286071452 0x766427819d032a 0xe4c41f84ff1311 0x19d43d98a430b56) (w 0x16fc427884d14ce 0x2152209c3c5067e 0x157c359422b8456 0x104c41d85011596)))) (q (q (q (w 0xcec1e285a10456 0x76452e83310bf2 0x2efc52f82070426 0x15d4101870f053a) (w 0xb2c41a89451582 0x6545bd88490ff2 0x5fc0508b970bfe 0x7664fb825d16f2)) (q (w 0x1acc1a2858b0cd5 0x2b74276851710aa 0x80c387829d0d56 0x8ae0ca825d128a) (w 0xe4c03385810b55 0x2ed441f8241040e 0x2cb41808aef03ea 0x1aac359883b053a))) (q (q (w 0xfcc502851b082a 0x16fc2ec822b0c12 0x17fc5bd88490bd6 0x2de40bf80a1172e) (w 0x76434989f704ba 0x1ab450286068663 0x2840ec86930662 0x9742f58b7913ee)) (q (w 0xcb421187c28143 0x76612e894501ee 0x762198c0bf0271 0xe4c4e040a18142) (w 0x48c2dd441382ce 0x13b60bf89f68837 0x3042afc0bf0615 0x1606105823c8ac3)))))) (q (q (q (q (q (w 0x9744a287c30566 0xfe1c2803e8b17 0x158407c858b13ed 0x130a07cc25d0bda) (w 0x191c2b6458b89fe 0x147c28d86ab0d66 0x16ee30489451786 0x1aac58284eb07c9)) (q (w 0x25843b0862f13fe 0x228c0d0848b0a1e 0x18245f483f30b76 0xb2c5ac82031162) (w 0xac455889d13ee 0x90410a807f00f2 0x25140dd81d1047a 0x1ffc0ec816904ba))) (q (q (w 0xf96050831d09da 0x297c28f814f0341 0xa743048be90d56 0x191e1ff895e8b77) (w 0x227a4afc39f113d 0xe5c0bd89c181ca 0x229442b889b071a 0x16fc5c949d59156)) (q (w 0x290c4ea85ab160a 0x1efc3d986e113fe 0x65440d895f0cf2 0x16ec2ba864717ba) (w 0x85403c88ab0fbe 0x5a411e8241040e 0x22c416587ff03b2 0x25145ef8b590602)))) (q (q (q (w 0xf944fb84ed04ba 0x29722ddc0a1063a 0x28a42d0833b0456 0x2b02115c25d128a) (w 0x974115860915ae 0x13a4450422b93ee 0xfcc21086ab0836 0x22ac4a286091582)) (q (w 0xcec50b49d5863a 0x6844ea85a10bf2 0x251451481691036 0x2f224fac31d1146) (w 0xffc5e2850f0aa6 0x1f7c03786470916 0x8ac45189f50322 0x16fc10382151156))) (q (q (w 0x8c4548a29047e 0x5a42dd81df0052 0xb2c00287ff03b2 0x2d64180829d1162) (w 0x13b412e894517be 0x28418e83e513ee 0x2b0427b840e8047 0xeca27bc9450c12)) (q (w 0xcec54e83eb0a06 0x16ee00285a10bf2 0x16ec30484f70cfd 0xc410a8a290456) (w 0x1fc120823f03be 0xc0414e8023113a 0xf944fb8bdf16b2 0x76418e825d128a))))) (q (q (q (q (w 0x682011c4ed0142 0x192115c419082a 0x1ec054406587a2 0x90421c83ee8153) (w 0xf9621580ca87a3 0x270c0b3846d0242 0x19e43df87b30d8e 0x19c44f839f01ca)) (q (w 0x2a40d0850107a2 0x181c2ba803f00ca 0x7640b4822b0c12 0x269c27687ff01f2) (w 0xbd445882cb0536 0x2f6412e8945001e 0x27dc10580230426 0xc2a01fc0a1063a))) (q (q (w 0x269c01f8065825e 0x82c12e8945001e 0xfe011821317b2 0x80c17d80631581) (w 0x9740ca812f13ee 0x84c5ec820b03b2 0x80c4fb40a98046 0xfc054822b0c12)) (q (w 0xfe27681d904ba 0x228444f8773102d 0x22bc52f8121026a 0x27dc14e88b1050e) (w 0x18940f3800f0b12 0x25140ce80810482 0x13b43ff81d904ba 0x28418e802317b2)))) (q (q (q (w 0x22843b98ab881f3 0x297c3d981351356 0xbd4458848b0cf2 0xb2c101800f053a) (w 0x228c4fb8575063a 0x1ffc12e894501f2 0x22740118bd909da 0x3e6050831d1036)) (q (w 0xd1409a843d0989 0x275421088a10d4a 0x251445181a10836 0xc7440d88ab02d2) (w 0x180c30483cb07e6 0x74c0f3422b9582 0x204355824103ea 0xec4115819d0a3e))) (q (q (w 0x182456083cb064e 0x76412e80f90c06 0x2f6410588ab09da 0xfc44e80230426) (w 0x191a07cc0a1063a 0xbd4458806310da 0x1f7c451800f0596 0x65409780a913ee)) (q (w 0xfc44e80f90322 0x2514109820b17b2 0x1ffc0ec816904ba 0x8c050831d09da) (w 0x18e026830c807f 0x18c050cad917b1 0x2a612e823f0046 0x2a2031c063047d))))))) (q (q (q (q (q (q (w 0x974031403f807e 0x854050803f042a 0xc22011c023007e 0x8f44fb803f855a) (w 0x27da031c25d0046 0x2514031820b0f86 0x2772031c02304ba 0x9a44ee40a984c6)) (q (w 0xbac51889a70e8e 0x18c4ef80a90cc6 0x4442af80f48153 0xb4397843f0652) (w 0xbac05482c50586 0x2a603189df0cc6 0x704517857f0615 0xb0c01680f481f3))) (q (q (w 0x277c17082c50abe 0xa7a0e9c063134e 0x288c0e9810f17ee 0xb14161855f005a) (w 0x277c1708329134e 0x289c160410f80c6 0x2eea0e9c007017e 0x221c441888100de)) (q (w 0xd5c419888d0fba 0xb040148031150a 0x2d040c7813901e6 0x5a4193826d0152) (w 0x288c07c86b10652 0x6f4170866903a6 0x28bc4d3830b00a6 0x79e03189df021e)))) (q (q (q (w 0x1734115c4e50d59 0xa6e53e83e084c7 0xa6c14f8a7d01ad 0x2a409981a104c6) (w 0x199c193826d0652 0x19a418581d301f2 0x6f417089a7021e 0x79e0f3806313be)) (q (w 0x221c4418831112d 0x30044498895110a 0x79c09c87b9029e 0x3e4090805303a6) (w 0x19a43338a2f0616 0x269c1948169021e 0x18c4ef81bd05c2 0x9a454d410f8152))) (q (q (w 0x43c0318a7a83cf 0x4e2131c327021f 0x108c43b426d8cba 0x43c03189df065a) (w 0x18c43b89de8537 0x220c40b827687a3 0x176c44b84d10612 0x107c0918607045a)) (q (w 0x70c0ca8a7d1032 0x132c35d441b910a 0x176c33c88970f7a 0x108630486070aea) (w 0x10e631882770611 0x180c11685db112e 0x1d944a786790aea 0x10841f9850f12c2))))) (q (q (q (q (w 0x5a420d88870916 0x1ff444288950596 0x43c054806302fe 0x79220dc3d10536) (w 0x18c4194421850a 0x106e08783270836 0x1302276c4330c1d 0x2d041ab44f7888a)) (q (w 0x14a455e457f873a 0x8b418445bb8bb6 0x1acc30382b10bf3 0x15745144647882a) (w 0x70c20d810f09fe 0x277c13182e707a2 0x2e9a33fc0a900c6 0x157426c84b912e6))) (q (q (w 0x4cc107834b1032 0x199c185830903ca 0x225424582cb050a 0x25820f2c17f0ffa) (w 0x7944498631153e 0x106c0b4810f112e 0x277c1e8829b0596 0x225433f88870916)) (q (w 0x5fc03187fd0152 0x18bc5d341e584c6 0x1ab455e86bb8992 0x19fc443848b03ca) (w 0xf4414d82cb02d2 0x18c3fe80a9112a 0x2e9a0f2c26302fe 0x82233fc48b09b2)))) (q (q (q (w 0x16a42d380df008e 0x1ea43638a9502ce 0x14bc03786110f5a 0x1574323888d1102) (w 0x221c0ce84ff0fba 0x206431880130cfe 0x4dc13982771446 0x223c44b81210266)) (q (w 0x176c186830915b2 0x7942df822d0ba2 0x20cc43f88950ffa 0xb2c0bf83d1043a) (w 0xa6c0b4841b04c6 0x18c4ef80a9021e 0xe4c0378b9480c7 0x205c44140a98802))) (q (q (w 0x20cc268812301bf 0x7965d886b2821f 0x253c33b839d0d65 0x21ca131c0fb0f96) (w 0xa6e33b8675091a 0x25404b80ff0115 0x256200806f02ce 0x4342f983730159)) (q (w 0x103429184730116 0x1b8436280951102 0x1efc3dd86c70db2 0x5140a381410536) (w 0x132426d84dd0626 0x1704131869d0d3e 0x221427f81e5111e 0x225c0318891021e)))))) (q (q (q (q (q (w 0x2224429888b1066 0x8741508a7d10fe 0x65440c89df10ee 0x2782056c19d0fba) (w 0x18a418580c717de 0x3fe44982770cce 0x19b453e8539015a 0x171c44240ad93be)) (q (w 0xac413b861301fa 0xcac114830904e6 0x1ecc52789df10ee 0x4341bd8676821b) (w 0x51434f40ad815a 0xdac068811f0d3a 0x11b40858109085e 0x220c086c0e508de))) (q (q (w 0x7a40f989bf1126 0x214c448832704de 0x270c3df86e110fe 0x19dc3da89d30f66) (w 0x137418987c0821f 0x1a7434f85f309b6 0x394573810c83cb 0x43c4f582771106)) (q (w 0x1ed437089c313a6 0x277c33b87bf0f66 0x214c41980631122 0x20641bd87dd10fe) (w 0x225c1948195033a 0x2d0419440ad815a 0x21da087c17f021b 0x98e194832b04c2)))) (q (q (q (w 0x2b40b4816f0fba 0x20cc4ef810f0ffa 0x43e3758166815b 0xa1420b8955059d) (w 0x7043318a7d13d6 0x2e1a1b5c2eb0652 0x6f40f981ff137e 0x67419443738cc6)) (q (w 0xdac1b9826f06f7 0xe764ee82eb14fa 0x22143d984d11415 0x15fc441809d12c6) (w 0x222c448840d13fa 0x224c44a82a114fa 0x225407580ac87a3 0x3ae03189df073a))) (q (q (w 0xa0c2b8802f01e9 0x7cc0ff82c3058e 0x9b229cc9df0cd2 0x19a4359896b09fe) (w 0x134406f426d93be 0x7845118137110a 0xa1413b812104da 0x18c4f5830d15b2)) (q (w 0x20644ef88951066 0x8a41178329032a 0xca40ce853904de 0x1ff206fc06301f6) (w 0x47a06fc0df021a 0x47e2f985f70812 0xa3c2468b6b0d3d 0x1e644e9894f12c6))))) (q (q (q (q (w 0x136c26e811f0f2e 0xa3a08fc2d70aee 0x253c34e8963090e 0x9b63cb879913a6) (w 0x170444083d1111d 0x47c13685f31722 0x1ff419481951032 0x222442981e9021a)) (q (w 0x22342bb824510fe 0x3ac06f8a7f1122 0xe7444a80ad0596 0x43644b806313be) (w 0x17cc2e085b7111d 0x1ff416e811f04da 0x8bc0ca819b1032 0x43413783290452))) (q (q (w 0x21fc444885314fe 0x37c4468577048a 0x225405682cb01d6 0x22444ef8897073a) (w 0x26fa086c08300c6 0x1e0a08fc77103e6 0x1f720f4c60f0946 0x37c08f810d06f6)) (q (w 0x225405682cb01d6 0x225c03189df073a 0x37e43b8328815b 0x10e2075c19d04c5) (w 0xbac43b88950452 0x9ba086c32b0652 0x18c444a837306d6 0x29f4075810d064a)))) (q (q (q (w 0xc2c029801a81d7 0x26fc31482c50612 0x3ac44982770cce 0xc9c086862f064a) (w 0x18c4ef8897015a 0x225431880fe81d7 0x2b431780eb05d6 0x2b64ef889714fa)) (q (w 0x3ae1928b990f85 0xcac1848235162d 0x10842a480eb81d6 0xbac17082850cce) (w 0x2474318892081ff 0x18c4343410d923e 0x34007872d1362 0x8c208fc10d0012))) (q (q (w 0x192a030c5b100c2 0x2c4b34263849e 0xad44fe808084db 0xcac0ce823d03b6) (w 0x8fc086826304da 0x3fc08f824f0416 0x2b417082eb05ce 0x1404515823c851f)) (q (w 0x204003896685bb 0x70c131826d047e 0x93c195819d0416 0x93c10582dd015a) (w 0x2cfc3e14263815a 0x2bda136c2eb123e 0x290c52789d303d2 0x14bc33a87b30f6a))))))))) (q (q (q (q (q (q (q (q (w 0x23f448b89190aee 0x7a648d891d1242 0x16da075c2e101d5 0x15340f482dd842a) (w 0x27f415880eb03d3 0xa3c165806304da 0x2b407f8a7f04c6 0x7a653f81e886d7)) (q (w 0x3412d8081162d 0x9b40f487c30012 0xb9c17082cb00c6 0xa3c05680ff06d6) (w 0x3c0d941e984c6 0xdae2a48009001a 0x98c056874701d5 0x16a21b9c2e105ce))) (q (q (w 0x24642e0852f0ef2 0x3944e288db013a 0x1ecc4308a430906 0x15dc35986750562) (w 0xb2c0f4891709fe 0xb9c1b58a8f051e 0x246c131826d05c2 0x24740bf880700c6)) (q (w 0xdcc49080ad01fe 0x19a40ee896a813b 0x2b4031809d01ff 0xb9c131836b05d6) (w 0x9e43a3409d85c2 0x24e43188934815b 0x52c37487d083d3 0x98e18a805b155e)))) (q (q (q (w 0x28bc136c233064d 0xdce12a8326851f 0x213a1bdc6451155 0x1fe4428884d169e) (w 0x17ca1cec31d107e 0x14bc2bb861114aa 0x1bd438b831687a3 0x1f1434f81e5062f)) (q (w 0x1b142f98583149e 0xc7440d44398f52 0x1a145b644a3902a 0x12740b487f90fb2) (w 0x2f740c7819100c6 0x14e607b8899032a 0x1f7c3ff839116d9 0x6545ee8539063a))) (q (q (w 0xc542518191031e 0x3dc0b482210b92 0x88644c8063093a 0xc5a18ac3911309) (w 0x2ac434e82490526 0x2d944f942938b82 0xc345ec843515b6 0x22ac10a898315b2)) (q (w 0x16ac45543178526 0x131410382150712 0x1a6c4508133061a 0x10ac18b84c90996) (w 0x227c23f80e508da 0x270c52186c513a6 0xc543b087670ec6 0x22943ef87ff0816))))) (q (q (q (q (w 0xc7c4ef883510ae 0x884031849d02d2 0x6545ee818f0322 0xc5607b88990946) (w 0x149c41f83890955 0xc3412281210266 0xa4c424821516f6 0x1d8c4d586c513a6)) (q (w 0x277c28687610ece 0x20bc1108169063e 0xc743ec840b1086 0x6545ee8191062a) (w 0x18c24e80f70946 0x29dc12042939132 0x6bc19f81d10762 0xa5c05d80d9151e))) (q (q (w 0x213a025c04b02ba 0xc9c41e82910bfe 0x91402584c50856 0x84c10a820b0a72) (w 0x20fc099830d0616 0x132426586990d36 0xc5418e87f90526 0x6440c7819517ba)) (q (w 0x3dc4ef88990946 0x20fc18e88a08097 0xa4e31186b28177 0x213a18ac31d115e) (w 0x20f419382fb0522 0x21341408875171e 0xc5442287f9106a 0x16ac3c487a70c26)))) (q (q (q (w 0x9cc1c4842b0192 0x162c26082070416 0x66c4ef830d0616 0xc5627f80f71132) (w 0x134405d84ff0525 0xa4e02584d917ba 0x213c18bc5750d21 0x91421c85f30286)) (q (w 0xa643d483270d8a 0x21341448613177e 0xc7c13983050526 0xc5409a8063093a) (w 0x132434c869b06f6 0x134405d82210626 0x1f64421882f1072 0x12c26c8bdd033a))) (q (q (w 0xa4e215889901ee 0x10c01b82750355 0x26c2d485ab0c26 0x1b645218a4f012e) (w 0x2f842fa87a10f2a 0x18c24e8169048a 0x1f640cd87f90026 0x20d444c80f7033a)) (q (w 0x12343844037840e 0x794124808b036a 0x1eec37089d30d8a 0x213c14d87bf0f6a) (w 0x12740b482cb16b2 0x1374189822100c6 0x1a6c34c814509b6 0x210c4178839108a)))))) (q (q (q (q (q (w 0x6743ec819b0ff2 0x3dc02584d917ba 0x35c14f40439132 0x1acc42686190876) (w 0x10c1938707006e 0x12f414983090416 0x66c09d89df0856 0x4d45ec84ff1132)) (q (w 0x3dc1bd8315026e 0x1a6434d84d917ba 0x88418984c9028e 0x211402584d10176) (w 0x17d40a18b34806f 0x290c1938795048a 0x81c10585ab0086 0x1324031849d13be))) (q (q (w 0x134405d84ff0d36 0x13645ee819d0fb2 0x10e44c80f70096 0x119c1e0840d0761) (w 0x50c14c82970a46 0x2114264824510ea 0xe24021830905f2 0x277c3ec8037097e)) (q (w 0x13fc44c819d00c6 0xc5409b813517b2 0x13645ee80f706f6 0x2ec26486990d36) (w 0xc5a01bc04b09a2 0x1b1445885f30a8a 0x10ac30987a90872 0x215c44d84ff097e)))) (q (q (q (w 0x10e45788a7114a 0x14bc03f8a471151 0x17d457b889d07e6 0x1b843628a95012a) (w 0x1eb43d486c70db2 0xc7445288571136 0xec405e856c8117 0x90c330807f0056)) (q (w 0x14bc45481df0d66 0x10c1c4808b0c22 0x21d41408299115e 0xbe4122832504aa) (w 0x5a418f830904e6 0x4d409b84ff06f6 0x66c3ff819d0fbe 0x10e18e88a701ee))) (q (q (w 0x22c41d087030a45 0x17d40f2889d07e6 0x1b843ca87c5012a 0x1e3c52186c70db2) (w 0x226c27f83890b56 0xc7445388a510ae 0x116422b829e8117 0xa7c30c89888137)) (q (w 0x22c25f809b01ae 0x91419287070d66 0x1f7c27f813b02d2 0x229c0cd87ff033a) (w 0xfc2045c207063a 0xe2405ec07f1512 0x290c04a85ab113a 0x1ecc36386d90dc2))))) (q (q (q (q (w 0x2d64458829b0f7e 0xc1404583270596 0x229c02182070416 0x215c45287df0ffe) (w 0x2f6401b831d1136 0x277c18a8137026a 0x884031849d02d2 0x136c26e84c90626)) (q (w 0x1a640a08147028a 0x22640cd819d0d36 0xdec26880bb09fe 0x12c26c8bdd01ee) (w 0x27cc0cc85a2806f 0x22e200879c8087 0x2563ec884d1076 0x1f7c457808b1139))) (q (q (w 0x19c045c095063a 0x168c2db84110486 0xa0402183a7074a 0x9cc1278255171e) (w 0x2b6418686b312ce 0x13fc01b82150612 0x1a645ee819d0176 0x277c34984d909a2)) (q (w 0x2264031849d01ee 0x22c24e40378096 0x22c2021c89900c6 0x2132045c8af0c62) (w 0x22c18e809594ce 0x90c03380430283 0x16dc14085e90822 0x93c12a85a3171e)))) (q (q (q (w 0xe9c1d286b312ce 0x67403189df0d26 0x9cc27f889901ee 0x11b43068af68287) (w 0x3a43ca89c31486 0x148c41e85f508e6 0xec441d83c10802 0x1a420a3c5c10712)) (q (w 0x1c0c33085230902 0x29dc0ccc3a10d66 0x20d44268a67028e 0x277c34987f90fb2) (w 0x66c0ce8063093a 0x3dc1bd84ff1132 0x13fc03f8198828f 0x100403789c88333))) (q (q (w 0x1f7c0458199113a 0x6744ef8147063a 0xdec2e08bd90712 0x2264031849d01ee) (w 0x51e1a8889c8117 0x51c18e89f91075 0x18c24e80f713be 0x291c33541479132)) (q (w 0x51c03f81990d66 0x1f3436285f507e6 0xc9c122808b0d3a 0x7141408bbf0532) (w 0x13fc01b89df037a 0x170409b8bd9096a 0x2b64186814306f6 0x2264031849d0612))))))) (q (q (q (q (q (q (w 0xcdc54b8b8e8333 0x6ae4ef889900fe 0xd040f2c87505f1 0x50c0cc81ab0762) (w 0x2b64186813717b2 0x50e44c89df0612 0x127a0a0c6930281 0x1c1c193819996b2)) (q (w 0xcec10580f70336 0xf04291833f0682 0xec4271889909fe 0x277c10981af042a) (w 0x22640cc829e8357 0xa0427b41998c5e 0x35c0d58199060a 0x66c025813b035e))) (q (q (w 0x290c3e2869d0416 0x170410383890b56 0x18c24e80f706f6 0xcfc1a0833b006e) (w 0x226427f83c10a46 0x84c10a83b109c6 0xc2a0ccc9df0286 0x66409a8a930192)) (q (w 0x84c27f83b109c6 0x3264ef8143042a 0x2e3c0ccc2fb06e5 0x2264143827f0282) (w 0x1a420d5c62f13be 0xc9c3818245170a 0x5041448b75038a 0x18bc44c8063093a)))) (q (q (q (w 0x2e3c0df80e684eb 0x6bc03f82750502 0x82c10983050356 0x127410a837b0b82) (w 0x9d64ef889900c6 0x148c13fc37f0b39 0x71417a87030d22 0x5043308199171e)) (q (w 0xc2c25e84b516ae 0x3241d086b304ea 0x1e543e2869d0c5e 0xdec2e085ab1486) (w 0x50c10382150416 0x18c24e89df09fe 0x3261c48899006e 0xa7c10980b90271))) (q (q (w 0x20f205cc3090616 0x49c1b7882f0666 0x129c2fa85f30246 0x290c20e87950956) (w 0x4c1db85ab0f1a 0x8540d783b306f6 0x12744ef82070426 0x2ec1c4889900c6)) (q (w 0x9d602a81388287 0x2e40d58143061a 0x2e3c17a8327048a 0x32401b804b0276) (w 0x66434b862f0a8e 0x9d20a1c89913be 0x82c0d5c30d15b2 0x1a740a1849e84eb))))) (q (q (q (q (w 0x14042918a950f9a 0xf041e185c10b56 0xdec1da833b067e 0x81c10982150766) (w 0x277c06482750356 0x12c09d8063093a 0x3dc44c819b006e 0x3a45a240c98712)) (q (w 0x1fe441a884d107a 0x9145c483ec8287 0x20ea13aca2500fa 0x20f2149c89d063a) (w 0xefa18ac31d073a 0xa6c202805d071e 0x213c1698677090e 0x210c3fc87d9106a))) (q (q (w 0x18c24e8839105e 0x3dc44c819b033a 0x17fc10580608537 0xc743ef4061864a) (w 0x127407b89f90802 0x59a18bc89900c6 0x1ffc44f806f01ca 0x21f419bc31d0fbe)) (q (w 0x5a434e87d10d8e 0x3dc0ce819b006e 0x22641868121049e 0xd064ef8b8f0416) (w 0x16fc2e089f306f5 0xe76580868c86a3 0x1acc19288750a32 0x16f42a685e905f2)))) (q (q (q (w 0x8544f9830915b2 0x3dc4aa868c874b 0x2ec55c8142876b 0x11cc28e848f1312) (w 0x50e07b88990336 0x20f442389cb01d9 0x22a429780ec877f 0xefc18e88af151a)) (q (w 0x19840a186910aea 0x18bc1da86b10cbe 0x26ac4a489d30d3a 0x17d43ca87971386) (w 0xdc0258327048a 0xdec031849d06a2 0xc5c4ef80c9074a 0x3b644c80f7033a))) (q (q (w 0xe341a4844f02f5 0x26941ed83dd072e 0x1bc07289d30dba 0x227c37686ef0de2) (w 0x226c42b87df0ffe 0x182c43e831d066e 0xc2456c81210512 0xd04105830d0a8e)) (q (w 0xb2c19282f5171e 0xdc025816901da 0x18c24e83510336 0xe941bd81990cda) (w 0x67418b89df0192 0x3b6149889901ee 0x277c5c7820b1435 0x16741bf863c8287)))))) (q (q (q (q (q (w 0x14042908ae48513 0x194411a85368683 0xa241a086911602 0x50c0e282f5064e) (w 0x1404359865f0cc2 0x3dc4ef819901da 0x3b6064889900c6 0x18ac14f809b01ad)) (q (w 0x274c34e862f050e 0x2e3c1a587970502 0x91412a89f30bea 0x1a4c2698327147e) (w 0x66c01b804b0276 0x1274064835101ee 0xfcc4ef889900c6 0x2f635880bc8137))) (q (q (w 0x59c3ff80e514e5 0x1b1c4a7829b063a 0x1a743e887cd0f96 0x19c31780bb0242) (w 0x1adc1438b191412 0x27cc1bd80bd17b2 0xc945248a25147e 0x1a4c335860b0136)) (q (w 0x12c189822102d2 0xd4407b819b006e 0x2264031849d0192 0x26e35880ed13be) (w 0x35e423831d1151 0x19ac1b08b1909f9 0x2f6457285230d62 0x2d2c1f683e900fa)))) (q (q (q (w 0x12c09d86930136 0x1ac407689df0192 0xd4c57988ae8137 0x1a4c05d83150536) (w 0x66c02583130442 0x1f144d587cd01ee 0x50434e87cb129e 0x1274064835101da)) (q (w 0xdc4ef889900c6 0x4d45d5830a8287 0x1ac403f8b268513 0x8540a1837a8537) (w 0xa6c5ec8ad90512 0x1a743e686c504ea 0xdc04d86650282 0x18c24e80c906a2))) (q (q (w 0x1ac407689df1132 0xf6c03380e68137 0xc2c5c789a9037e 0x16ac09c88550f1a) (w 0x277c10382130416 0x39e05d83930b4a 0x50e3fc8be5109d 0xc74458895f0ced)) (q (w 0x91419382cb0286 0x1f2c362894f0bea 0x66c01b869d0f9a 0x18c24e80c906a2) (w 0xa4c18b80ed13be 0x226407b819d0136 0x3a424189c4837f 0x20d4427883d05a6))))) (q (q (q (q (w 0x2264031849d0ff2 0xd3c4f385f08513 0x29cc4af857701ca 0xa2418e87ff1162) (w 0x504305813d01ae 0x26c1498317037e 0x3dc0cd819d0d62 0x18c24e80c906a2)) (q (w 0x26e07689df1132 0x1acc1a785010525 0x227c4af80e508de 0x22640cd831d0ffe) (w 0x17c43ca89c301ee 0x2264031849d0aee 0xdea0dfc31d1162 0x1f6c054842b15da))) (q (q (w 0x2ec14980e50246 0x13fc280889f12be 0x1f7c031849d027a 0x66c18e87ff033a) (w 0x792054c0f71132 0xdec07383090502 0x21141448847004a 0x3dc0ce83170336)) (q (w 0x964ef82871132 0x9405481bf01ad 0x18bc0a086b309fe 0xd4401b804b0276) (w 0x3b4031849d0192 0x26c4fe8293062e 0x226407b819d13be 0x50c0918336804b)))) (q (q (q (w 0x6740b484ff0176 0x2a607b88990336 0x39e458831d109d 0xc9c16580a90d65) (w 0x1b144a785f5048a 0x1f443e687cb0d8e 0xa4c18b80250d3a 0xd44076809b13fa)) (q (w 0x3dc4ef819d0192 0x12c44c8063093a 0x27cc4554025806e 0x17d204dc5bf0b82) (w 0xe2404d80a996c2 0x1f7c0bf806f05fe 0x12c09d89df0342 0x1b143b089ff07fa))) (q (q (w 0x3dc0b48bfd0ece 0x2264031849d006e 0x26e18e802517ba 0x3260f7865b0499) (w 0x3b61fe8b1b0bea 0x3b42e08b7b1155 0x229404d808304b6 0xc7c4ef831d10ae)) (q (w 0x1b1402583130442 0x3dc0b48bfd0ece 0x2264031849d006e 0x212204dc02517ba) (w 0x3b412d85c116f6 0x88418f89df0fb2 0x1d9c362804b0626 0xdc07b816917fa)))))))) (q (q (q (q (w 0x2f7444c8063093a 0x26c421882f004a 0x1844140884c81db 0x2dec139852d10ea) (w 0x8541848ad90b6e 0x16fc2e086971092 0x2ff43b08a4f13be 0x127401b80f702d2)) (q (w 0x945ee889900c6 0x5fc054809b108a 0x1b1407680830342 0x5a41fe8bfd0ece) (w 0x2264031849d01ee 0x2f7401b804b0276 0x12f405e409b804a 0x215418586270c56))) (q (q (w 0x82c0e88b8f0502 0x2f6411f82410146 0x2dec512828714ee 0x82c20340a393be) (w 0xc9c0bf85ff0342 0x2f64ef80f71132 0x2f431780a30281 0x4ec012809b0526)) (q (w 0x29943fc40a38096 0x1f2c4d1894f0bae 0x213c051869d0f9e 0x18c24e80f7017a) (w 0xdc025813b1132 0x26c149802517ba 0x102c57a40a3906a 0x96c0d087d90bae)))) (q (q (q (w 0x3dc4ef80a3048a 0x4ec44c8063093a 0x28e0128bdd0096 0x1f7c05ec40b15f1) (w 0xc9a076c24504b6 0x4ec0d0814382fe 0x28c18e80ed0096 0x18c24e802517ba)) (q (w 0x277c44c80f702d2 0x3242f841bf806e 0x2bc03940c98bea 0x227c5ec81230732) (w 0xfac28180310176 0xe2406483f307da 0x81c10a88ab0b56 0x1ec0cb823f0482))) (q (w 0x290c36281bf0106 0x88418f87610ece 0x215c02583130276 0xc740768a25114a) (w 0xdc0128bdd0146 0x3dc0b48063093a 0x26c14989df1132 0xe7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,4605259070036403376382635194481843891018940450),(12,1135039062526664878),(13,116009685147786),(15,125730867955240634914242567),(17,132504104648879),(18,123707272962109),(27,100063947497533),(31,101717107884199),(33,40213934103054251808779631669421686798),(37,100063947235356),(39,96768768655499),(48,23021427557448894325356250945709627810658691137566),(49,1974465),(50,11946664083),(54,12322816898391328563207),(56,123708749971630),(57,1589870732409405501),(69,100387931900139733845839492989540924945501580872656383685186986032),(74,1135043461780512798),(76,279798327856874156190974746638),(77,100063947382845),(78,1135030814109016247),(80,100066967765126),(81,819723858906423326),(82,287236849679589296934451019855),(84,13577672934140966436944),(85,8486502187386772472008),(86,1026921332368310440),(89,276898478962457506218146157910980581873304172648218649),(90,106114684526737),(92,73752518605670366206877852),(93,14631223386),(94,34156139337732940059901969),(107,15436529766),(109,116560246309013),(111,869295345074798752),(115,16644489336),(117,8412584594056745992367),(118,32071317235142628618904863820283822112),(123,1491104),(124,1053942930266800302),(126,16510623963),(127,74962256293718160435437736),(134,1135043461781430389),(135,13613841258629900189710),(138,1117024664621359281),(139,9076838540035648512135),(143,76171477310752275358351477),(148,136902151168160),(158,16309346526),(160,1117025760709681269),(161,12953452697),(163,113261912924241),(168,121508115734677),(170,792729753027223687),(171,123706736386193),(172,8670987648019868278922),(175,136901614297262),(186,123154966519841),(189,3122240455364105195389349438561857214248787978),(191,1515673),(192,32342344752912628822712334),(197,134705946468527),(201,1540347076943732758),(204,136902151102633),(207,626471413245774489637514051614),(210,1765440743427858438),(212,1378131176279400466),(213,119860391919772),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(227,11745312907),(230,2515266406971510306941989988876316),(233,569508035411287266775788642451),(236,132504104591520),(241,15906218014),(243,132504104657065),(244,9298249016208954138736),(246,34714767393885933500583382057903757640672481845282),(251,37783212016548400826384464),(256,702614870398582801),(260,2435168399753973153798),(264,74357498024265559199899678),(267,8670969634171249090702),(269,1053937981860438154),(273,297137346941367964621597106216),(275,130870204740245898366631948),(277,139104060448987),(293,13577312602188096741393),(305,2535581007247497377216003957800977),(306,1107986675685277831),(309,2089306092920087586909012038434833),(310,869295894897713319),(314,911190971934890364102031319148),(315,12013912178),(318,9187586540330844307622),(319,1080992019110305960),(323,134156727476371),(324,9150404799261915602974),(326,611616435079452195250149900342),(327,7121271975400785174695),(328,4464634531228745654297),(329,13825917006),(338,129204563075226),(359,1121530462130938039),(366,129758144512175),(367,2028399433919380983149711151349784),(377,8707682909056487833629),(379,132503232192542),(380,11812593834),(382,136902150955161),(383,12322934001327489499150),(395,100065222467663),(407,8486321995566612815926),(408,981870491076845706),(409,2028466291749516060052333485178886),(410,1139547061408850093),(411,708156714204488743056650264602),(412,14794739153262386675778),(417,1139532766214004890),(421,15705358563),(425,12765709898993713274909),(426,480499473734255572127530993747382554083357),(427,136354475655257),(429,972865490711134356),(437,124806650757288),(438,13208904641871515795486),(441,106115221545129),(442,8412701699742960402574),(445,15704965226),(449,12986944725439192760337),(456,819708464468508697),(461,12175256455500821782538),(462,9187586552975295160490),(463,9150404799260976144438),(466,75264303254146289400930465),(474,9187586568371209437366),(479,108207790133609750181044254),(483,1121523865061097655),(484,1139540463399346376),(487,129207784521903),(488,2454458798891753094050231674617904),(496,1135043461982863572),(498,6567734527056520831059),(506,2941263),(507,136345414778905),(508,1117027414004367540),(509,1117024664621293736),(513,2335616751438270068001026381498245090850223945584962838542),(519,1085492868750647503),(520,135804921208999),(521,2170443156859309796560849382588430),(523,1135041812513849524),(525,16175022273),(526,3514715),(527,1085492869623087313),(528,76171477328801312108126391),(529,132504104575136),(530,16242262243),(531,1080981022584717456),(534,73148203427453171515146379),(536,1053963822531436699),(543,1121523865061171383),(544,9076829531737418309719),(547,1117015863091470423),(550,1121530463204991160),(560,130303873359902),(561,510089327871905458889097920526),(562,136355885244595),(570,136354475475033),(571,869295345141883040),(573,1067476821644869837),(578,14698234013),(580,29319808829438021958082586),(584,3039579),(585,1121521666105114777),(589,136354476007629),(590,16107618416),(593,12215091228),(599,599233709476592746907848786081),(603,9076892587632847634610),(615,5050929123097377566679299564994608),(617,106115221545133),(619,1058466322915647686),(623,477900472208687912545176256542),(627,9335133471322622255264),(628,1139536064883155144),(630,13651113095330339184727),(631,1562792506373488654),(633,37783212016548399215509552),(644,12765628834750780792858),(648,2454451367624149555046293497446417),(650,16711999710),(658,6641620596286922301470),(660,1117027414004564148),(661,15532554874664910053401),(664,130307833077937),(665,1107986124989735047),(666,9076622340315030012054),(668,819741451092361246),(669,16577749175),(670,999920078252826651),(672,132504104665261),(673,2454431560583041301546289728946210),(674,75264561522086766345658570),(685,32342566145363964701524006),(686,15503966391),(687,11946614931),(688,1237139),(689,1080994218401956012),(690,284755528844466903997535723546),(694,614092919584187921246369267878),(702,1080994218401956011),(703,9150697545336214986806),(704,96768768712870),(707,13282196222757367775272),(709,1013430877135913114),(710,34155733468823776454246414),(717,1117024664621465768),(718,1080992019110232232),(719,1117024664621220008),(720,1117020816129196200),(730,8707921672962987221147),(733,9335169527061702672557),(741,1135039063399415980),(743,1112489719784742942),(747,871568124268244830591187165214),(752,1044962120432017583),(753,1121523865061089449),(754,1117027414004408500),(755,123158188392481),(756,16712130787),(758,96768768532615),(759,1085463728873414798),(764,15906259117),(766,3121495),(767,1121502422503882782),(770,133605831098551),(782,67103057766501668680491147),(783,34760233285634986286137366),(786,128104850071694),(793,13872496542212319518776),(796,15772016794),(797,1090000317876617386),(799,9335160520411197120690),(800,9298240006267967209642),(801,70730351783723065471516810),(810,1121523315976364201),(811,1103511116020621519),(812,8633945522390900760714),(814,1090000867430719627),(830,1135041812513890484),(831,309521584107469916310260129817),(834,53332286881817),(835,8929034874177625145458),(849,255044967790932805512935505942),(851,136902151110825),(858,14351864145614343323654),(859,8486502186836680622214),(860,14499438098204019736582),(861,74054860457265503704383520),(862,127242025229758921382625287),(863,16980475997),(864,15089733908562725388294),(865,15089887040847405711394),(866,3481969),(867,3547423),(868,1860046026913366058),(869,14315123789751604543522),(870,14499591230488700059682),(872,106115154485424),(873,1139544862251368620),(874,3481873),(875,3514641),(879,3514649),(880,3547417),(883,3514653),(884,3547421),(889,129204361674894),(890,14647165183078376472610),(891,9076843042536300937305),(892,126034501461787381667807244),(893,3039575),(894,1085463729074946190),(895,113811198886027),(896,2434149150677748454006948261855266),(897,1121521666642092236),(898,96217603432582),(900,14942313105852063088706),(901,80273610948638),(902,999920078253867165),(903,8412526042313250930856),(905,68915892985501815422681256),(906,135253822537758),(908,614092919657974896442501152946),(909,1035908187906162790),(910,309519165923766794971609792538),(911,3547457),(912,1089951383434608754),(913,1562793056464879630),(914,1080944184179867760),(915,702641815480746012),(916,833266548122951814),(917,15052993570294320398402),(918,1116972981198831736),(920,106394327491063442544721952),(921,828761849185075317),(923,1053922586415644778),(924,999913480378728519),(927,284758853980834210783664201807),(928,36573843362474464784089110),(930,212523165492169373320940722182550256189169956884193286),(931,1026919683100868776),(933,29319845722928921511723030),(935,106115154288793),(937,106114214731921),(938,70424393500982588605923350),(941,9335169526511208620205),(942,37783211944479808718897181),(943,981882586778534034),(948,981882585771819146),(949,98967724851368),(951,75264709168105197135134887),(954,1544778107864006670),(957,1108019114164265138),(960,309521584070648513799190675530),(961,114852565094406983399596124),(962,1139536064882999453),(963,3416427),(965,284757342233196325944452268046),(968,15975173134797358104608),(969,8080372030950865346590),(973,1914091971019407408),(977,1860050425496748082),(978,3039591),(979,3449203),(983,1085486820698218641),(984,34759975017706604842237978),(987,36574286205938771480215602),(988,123706736386205),(995,16308936874),(996,8670987648019868237962),(1001,1058471821681836238),(1005,27808651554922487624187926),(1021,684627416971264024),(1046,1135030266030686301),(1068,819735405792378934),(1070,864771402066083904),(1071,927821796849270862),(1072,98967590600790),(1074,981864992377716826),(1075,1008886590141939808),(1077,125903880405126),(1079,16616688715103144019930474951534026758),(1082,68915892971992665942253714),(1083,869296445190422700),(1084,1135006073687965820),(1086,810744701695361054),(1100,1573046),(1141,1666466560019677234),(1184,1878051077896093722),(1185,12618009843415447429145),(1186,16175112368),(1187,999912930287362190),(1188,3383655),(1189,614091105974070521880817033383),(1190,9150621011627119288416),(1191,3449209),(1192,41875732796355807458372374231394975911),(1193,3088753),(1195,34156139369260888915304480),(1196,3088671),(1197,284755528881373903497283764246),(1198,309519165923762284772831928334),(1199,1116992773347287094),(1200,36574286124865180886564896),(1201,13872496542763753201752),(1202,1860035030454779926),(1203,792729753094414482),(1204,36574175471427834488602680),(1205,74962477695182193261084838),(1206,3894579199952133019351631326871566),(1207,3481959),(1208,15385147569556775731260),(1210,3023183),(1211,1108019111345447062),(1212,9076626847213594812551),(1213,13208413754460270772294),(1214,16308953258),(1215,11409793163),(1216,15771983902),(1217,15771869323),(1219,133602676392070),(1221,614090803520588094463159877662),(1222,13023964328121953124412),(1223,36574175493949131160223792),(1224,309521583996834513706558095408),(1225,139104596893867),(1226,8154325639884241059904),(1227,103367400792108542938767439),(1228,9076843046387410460847),(1229,9076843046387410460841),(1230,15772000410),(1231,80273610948694),(1232,579423041886100374585972310154),(1233,3514721),(1234,3481935),(1236,3514703),(1237,3383643),(1238,75264635363083714307678375),(1239,3121499),(1240,1134987379708313724),(1241,8412728729038447321295),(1242,1139536065151606984),(1243,599233709365916789913710870732),(1244,1139531664957218976),(1245,8301989711202151415872),(1246,3449175),(1247,133603012305062),(1248,819684821075959831),(1249,3383639),(1250,299615645461891783585207615510),(1251,36574286084332233813327894),(1253,1089999759597133854),(1254,106114617548960),(1255,1117015865104736310),(1256,2892119),(1257,3416445),(1259,1135013221050491004),(1260,869296444452053116),(1261,2072805),(1262,136902151168176),(1263,1491118),(1264,16309272759),(1265,11745411211),(1266,1585386372356243488),(1268,279805582297415733729370046486),(1269,106115221569709),(1270,1458315),(1271,1008900334574157920),(1272,129204428857510),(1273,129758144315567),(1276,7121168354119737008158),(1277,299616249703458678613349761050),(1278,16510623951),(1279,3383631),(1280,9187586561773535764633),(1281,9298276032309361516649),(1283,3416411),(1284,16308715667),(1286,139103993299117),(1287,31435871735624143372337174),(1288,123708011634841),(1289,139104932823221),(1290,62262926697436830488510478),(1292,1040432130981970062),(1293,133053122248874),(1294,30225064149931420949954570),(1295,1573038),(1296,13208413754460270542886),(1297,95667310641286),(1298,113811266068619),(1299,1035923583082487942),(1300,74962293209726508034556072),(1302,869295345141883022),(1303,12282405034),(1304,136905708314808),(1305,1107986675685073043),(1306,1139547061408858292),(1307,8855446076609705607312),(1308,1107986124788383891),(1309,8265069165717538734161),(1310,123157516910623),(1311,1135039063399211180),(1312,9113511280876987007001),(1313,3383659),(1314,3088747),(1315,8523395675534191083655),(1317,70730351783723065270190218),(1318,3023211),(1319,3383667),(1320,1661887643309064234),(1321,70730351788228314701971594),(1322,3039601),(1323,932341891634348177),(1324,1661887643308867626),(1325,279807093823638639888784769041),(1327,12416622746),(1328,2028448957264014187361744988487686),(1329,703177750965524787600633831443),(1331,1135043453391888414),(1332,3416435),(1333,299616552599090951114170499154),(1334,5111781309108619257439356522528798),(1335,1112455085839638614),(1336,1080977166776803345),(1337,135797337145398),(1338,12282405018),(1339,932341339932188702),(1340,8191291231260732743815),(1342,15101239470),(1343,16242229475),(1344,14020088509751603503133),(1345,129207784136843),(1346,8670969634171181908110),(1347,129207784038539),(1349,9039913523944877555868),(1351,98967590600734),(1352,1040428282691272873),(1353,999920078253867155),(1354,3481963),(1355,96218677321870),(1356,134706416476306),(1358,8892330556458223648903),(1360,1612416766616289350),(1361,2028463814962558657141726528421898),(1362,9298248997517256466510),(1363,1040432681274695830),(1364,1040455772025438313),(1365,69520577260741613749321862),(1366,8560226104488653357120),(1367,14020088508102268911676),(1368,13577366650333239574576),(1369,1067475172176052429),(1370,74962293209726508034818248),(1371,9335151502766045298844),(1373,9150449853405299318936),(1375,13872496542762007986201),(1376,9298244509318241452204),(1377,74357940890290749482926144),(1378,616568497505117774933978185928),(1379,9187586552975295127721),(1380,1058442130840731787),(1381,1085491219147604166),(1382,70124449834157238676676638),(1383,806241102067851402),(1384,12987016787981636993041),(1385,3023201),(1386,133602945056918),(1388,1392787),(1390,139104597319899),(1391,1121531563521802409),(1392,1080992019110232241),(1393,1121531562716233845),(1395,693282995252667918627511648273),(1396,73148203431966120884166861),(1397,1108012515953549478),(1400,12987016787981905403921),(1405,29319698144468883111936022),(1406,106115221397657),(1407,36573843403009611417452576),(1408,16443154602),(1409,299615645461932312132019552281),(1411,999913480378343563),(1412,29319845736440270149648410),(1413,8265136760399987286172),(1414,1108019665061036215),(1415,13577312604388663763017),(1416,783705507583762513),(1417,9150675058121249792105),(1418,106115221397649),(1419,8412584591307564245134),(1422,69521647212432485109850214),(1423,36574286156395326617550880),(1424,1801469541252227090),(1425,106115154313369),(1426,69520060747404500412448832),(1428,623997044508990752148120076468),(1429,1116991675178483832),(1431,130307900334258),(1432,16510574799),(1433,1067478470241165512),(1435,13651113095330943262770),(1436,1080994218402029740),(1437,1589832797848731696),(1438,3514711),(1439,7121276479000144109688),(1440,123706736386201),(1441,34155991763778151360233489),(1442,12618090910408166268950),(1443,1860116945413357610),(1444,12618090910408166268998),(1445,999913480378728583),(1446,13577348635934461657136),(1448,309519165923789311318398599185),(1449,37782916796574629366071325),(1450,69520909405732027682111622),(1451,9003105611337472557234),(1452,9187505475537685807239),(1453,133055135768755),(1454,12765628834200420999194),(1455,139104596926637),(1457,287236849531992826346637746214),(1459,2454451368833296762607008112574506),(1460,16711925943),(1462,34156139337730741036646417),(1463,1135040155125456982),(1464,1616856045618741298),(1465,98416425255046),(1467,13355924648408021327914),(1469,15772025007),(1470,135255299653752),(1471,139104060088499),(1472,2974055),(1473,1108012517093924999),(1477,1080994218401956017),(1478,9335151511563212169394),(1479,100067639132328),(1480,13577312602188029493265),(1482,27808651518889292021841934),(1485,5111781309108619216911907678519326),(1486,864790096045736000),(1487,7084360468456138932288),(1488,8892118868581959295122),(1489,309519165923789312969746645018),(1490,287236849347498364010905354266),(1491,36574286124867380446691360),(1492,864757655418904640),(1494,1040455772025577638),(1495,135802102669482),(1497,1035933472713662528),(1498,101716571013289),(1499,1860043827621675046),(1500,73753441132047226266411154),(1502,11745468570),(1503,12416622762),(1504,824254950485901447),(1506,29319698108434585984573454),(1507,36574175471427282584936465),(1509,9298248963432396005392),(1510,1562812850090164274),(1511,9335151511559252312235),(1512,67404403669590202182320266),(1514,12953321625),(1515,1085466478122491934),(1516,100065357152390),(1517,36574286124867378299011097),(1518,15033876576),(1521,66526426415129),(1525,9335133493862879109292),(1526,36574286124860781229244446),(1528,1044962120432017438),(1529,74055598786443448806809630),(1530,36574175493945280184918033),(1531,16443154571),(1532,127005875363979),(1533,130303873360038),(1534,12987016787981905813536),(1535,13577348635934797389872),(1536,139104396075228),(1537,139104932954293),(1538,63228026183710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1779136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7c0cb83910ffd 0x20e285850d0816 0x5a4051831d00e6 0x2264031849d01ee) (w 0x960128bdd006e 0x8544f983a70355 0x942df85c106f6 0x12c09d809b0526)) (q (w 0x2264031849d13be 0xde0ef8a7e804b 0x21d403f82810486 0xc2456c82f917b2) (w 0x12e2a489df1132 0x8542db89f30756 0x12742e0837b0b7e 0x1ce4ef889900c6))) (q (q (w 0x2e5428a84bb0175 0x19c02186950282 0xa0453f81df0486 0x96c0a3887517b2) (w 0xbe4139812100aa 0xa4c1848ad9061a 0x16dc1c4854900e6 0x17041bd821513e6)) (q (w 0x18c24e89df0b7e 0x279426740439132 0x16f41d285e917ba 0x277c01280f702d2) (w 0x10c2fa879f1346 0x1ce44c8063093a 0x190402a80370359 0xe241ed80670486)))) (q (q (q (w 0x5043ca89ff00e6 0x2e3c27985f50502 0xc941278255028e 0x127407b8693048a) (w 0x10c012889900c6 0x2b64184829313be 0x6745ee4037861a 0xf6c17f8073862e)) (q (w 0x2264031849d01ee 0x3dc1fe80728137 0x1ce44c8063093a 0xde01b82f913bd) (w 0x90c51f856707d5 0xeac03e865d14fe 0xc24186804b0502 0x93c12a8641171e))) (q (q (w 0xbe444c806313be 0xde4ef8693006e 0x272c297831d115d 0x140c26340a386f6) (w 0x8fc03f80a0815f 0x22c2050c9df144a 0x122c2398a41099e 0xc743ef87ff16da)) (q (w 0x63c0ca853917ba 0x94031849d02d2 0xc9412d82450086 0x32644c80f713be) (w 0x2982076c4d901d9 0x16406780d30026 0x2c1c0a5814917b2 0x101456c830d0242))))) (q (q (q (q (w 0x17d42f983f306de 0x1f443e686e90d8a 0xdc1bd8025155e 0x229442b889b048a) (w 0x1ffc280825b0fbe 0x128c0768bdd0336 0x127402180a10192 0x22644ef816900c6)) (q (w 0x13ca0dfc31d01ee 0xfbc1f883f30116 0x1fc121808b8062 0x2c04140813717b2) (w 0x2ec56c8309061a 0x14040df84c909a2 0x5a418e80ed17ba 0x10c0128063093a))) (q (q (w 0x3dc1928245006e 0x9541278b8f038a 0x32425189df1132 0x22c5ec40ed8142) (w 0x29dc14081370486 0x2b64184830d1602 0x13445ee80bb0a02 0x18c24e84c909b2)) (q (w 0x91401b8043004a 0x2e3c0e280f7064a 0x277c44c8255049e 0x3b405080c90946) (w 0xfbc0188bd88117 0xc3453b8b070486 0x2f7428089df15b2 0x1b142fa83f30816)))) (q (q (q (w 0x1f640458aaf0f9a 0x284122825b01da 0x2264031849d13be 0xdc1bd8043004a) (w 0x5c10f82088117 0x26c1ec85ab0bea 0x4944ff8a430d8a 0x1c743e287cd024e)) (q (w 0x18c24e84d1155e 0x1cc02180251132 0xdec04582930726 0x2e8c05d4017806e) (w 0xc345ee81210266 0x18c24e80f7032a 0xdc1bd80251132 0x21ba04dc08b0526))) (q (q (w 0x2f6406780d10026 0x48409b814b0292 0x3dc0b48ad9061a 0x33c068886e8143) (w 0x1b92076c14b0292 0x1fe2092c12d0006 0x6740cd87d90142 0x17c45fe81ef17ba)) (q (w 0x1ba436289a30bea 0x2abc3e887cd0f9e 0x18c24e80f702d2 0xdec02180251132) (w 0x22c1498073006e 0x5c05d8843105e 0x49e41c809b0946 0x1e544a48037077d)))))) (q (q (q (q (q (w 0x22c14980730be2 0x10c44c8063093a 0x20f41a78014837f 0x17c43ca81bf0c16) (w 0x10c44c8063093a 0x22c149807306f6 0x128c09384db105e 0xdc2a888390136)) (q (w 0x33c0448106802b 0x1b8436286c10bea 0x28543a8874d00d6 0x20f4074822308de) (w 0x15dc2bc857b0e56 0x18c24e8169002a 0x22c14980730086 0x137441a8843105e))) (q (q (w 0x1fe40ce87d909b6 0x49c26c8bdd0336 0x226441c809b0946 0x4542b6401581ee) (w 0x259c12186610056 0x211c09e81df0d66 0x277c2918473002a 0x13645ee803700c6)) (q (w 0x4c09384c91132 0xc3409a813717b2 0x26c25180170176 0xfec2b640159072) (w 0x90c33082550056 0x4f40ef86b312ce 0xdfc030868e80d7 0x11c2030c845068a)))) (q (q (q (w 0x18bc215869f0bfa 0xcec1e08ac5097e 0xd3c257865f00c2 0x3a403580d70512) (w 0x944ef8693107a 0x211414980370086 0x13240cd87f9106a 0xc3409a813717b2)) (q (w 0x109c29080170176 0x13645ee819d002a 0x20e404d84a3024e 0x2264031808b01ee) (w 0x49c26c8bdd09fe 0x26c25180170176 0x14f423840159072 0x1cf436389bd066e))) (q (q (w 0x1f7c03783dd0e86 0xc743ff889f01ca 0x344370810880c3 0x1a7c20187d105ae) (w 0x19840a088b112be 0xd3c454813d0d66 0x5a444f80e500c2 0x10c0128063093a)) (q (w 0x215c039803706f6 0x5c05d84ff114a 0x1f7c037819b0ffe 0xa4c44c80f7033a) (w 0x128c26d84c90116 0x5418e889b0136 0x17d412480a080c3 0x1f443e686e90d8a))))) (q (q (q (q (w 0x1f7c3ff8061155e 0x127407b819d0336 0x10c012889900c6 0xa4c039803706f6) (w 0x2ec45288570116 0x226c04d84a3002e 0x2ff200ac015063a 0x545ee84d9131a)) (q (w 0x22c149809b0946 0x3dc0b4803706f6 0x9444c8063093a 0x1f3c4d18082802b) (w 0x127407b8169155e 0xdec012889900c6 0x5e4ef8015042a 0x1f3c4d183910a1d))) (q (q (w 0x1a3414a8b8e806f 0x290424588b115be 0x3940c9406188e6 0x16ac1c4889f098a) (w 0x143c3b089c31486 0xdc34f862f00c2 0x1f7c3ff830b0816 0x2ec0c8818f0266)) (q (w 0x132426c84cb0946 0x127407b8169002e 0x10c012889900c6 0x8541bd820b040e) (w 0x5e41a89df002a 0xe8425e87030e31 0x2f6403f8a471696 0x134429180bb026a)))) (q (q (q (w 0x229c10a82130992 0x14041f981950946 0xa4c00a89fd060a 0x2f740ce87df0802) (w 0x18c24e80f7002e 0x1b0201bc9df1132 0x34c0b3872b01c2 0x5240438059019e)) (q (w 0x1f4436386e90296 0x1862028409155e 0x2f6403f828d093d 0x19ec22e813507c2) (w 0x134401b85230176 0x4844fe80610992 0x84c01281690d26 0x277c00a821506f6))) (q (q (w 0x229442b889b106a 0x66c3ff81950946 0x1004149850107e6 0x127407b819d0fbe) (w 0x5c5ee889900c6 0x227c2958788806f 0x13041c4842b0b56 0x148c05d84730b16)) (q (w 0x81c02184c909a2 0x277c00a821506f6 0x1ffc0ca84a3106a 0xa4c28083f30336) (w 0x3dc0ce87df0802 0x2f7444c8063093a 0x227a035c037002e 0x2bc1a3842b08e2))))))) (q (q (q (q (q (q (w 0x2ec2d5838907d2 0x48c0b089c31486 0x1ac55780610f8a 0x10041498501006e) (w 0x18c24e816907e6 0xdec1038043004a 0x20d44ef8015042a 0x128c45288571136)) (q (w 0x1ffc0ce87df032a 0x226400b8bdd0336 0x19842b4403781ee 0xd1c2a9895f1152) (w 0x15d4296847108da 0x2140b34061913e 0x13fc263406b8296 0x10ac03581230176))) (q (q (w 0x5a444f80e500c2 0x1f7c0ca84a3106a 0x22640cd87ff033a 0x17d42f8838901ee) (w 0x290c36285a90b56 0x1f3436386e91386 0x127455787d10f8a 0x81c021802500c6)) (q (w 0x277c00a821506f6 0xdc44c801717ba 0x1b0c31b88ae80c3 0x257c39586890cbe) (w 0x11c4236836708e6 0x15d4317889f01ca 0x17c434f8249048e 0x26f43ca87c50bea)))) (q (q (q (w 0x10ac2d587891486 0x13fc26184c10712 0x137426884db0176 0x18c24e80610992) (w 0xdec1038043004a 0x20d44ef8015042a 0x128c45288571136 0x1ffc0ce87df032a)) (q (w 0x226400b8bdd0336 0x2ac2030c03701ee 0x28c12285a9149a 0x19845ac80d7064e) (w 0x81c0218063093a 0x277c10a837b0416 0x5401b8899114e 0x1b1c03381668107))) (q (q (w 0x77c3e882450482 0x504335869f09e6 0x12740b489df0106 0xdc021802500c6) (w 0x1ffc07280610242 0x226400b8bdd0336 0x2d5a041c83501ee 0x11b434f842b0c5e)) (q (w 0x1e543cb89c313a6 0x22c44af85770be2 0x20c09e865f01ae 0x10c0128063093a) (w 0x3941828037042a 0x3dc44c819b0ffe 0x5c5ee84ff106a 0x84c030813517b2))))) (q (q (q (q (w 0x13fc35989df002a 0x17d2041c01717ba 0x1b1c37486c500d6 0xbcc55787d10f9a) (w 0x5a407280830176 0xdec0218025093a 0x277c10a820b0b96 0x128c41a869300c6)) (q (w 0x1ffc0ce87df032a 0x226400b8bdd0336 0x184090803701ee 0x20f200bc89f002a) (w 0x1863fc803781d2 0x226426c8bdd0336 0x1ae00b831d01ee 0x1ac251818f00c1))) (q (q (w 0x18c24e80f7155e 0x8541bd80251132 0x5c18e89df002a 0x121c53786b280c3) (w 0x18c24e84090e56 0x210c41c837b1132 0x5c18e803680d7 0x66c2eb8bdc806f)) (q (w 0x2264031849d01ee 0x1fe2041c017063a 0x1f3c4d18083006e 0xde00b831d00c2) (w 0x2cf401b846d1079 0x1d12030c017063a 0x22616682d10206 0x1b2c4378247044d)))) (q (q (q (w 0x23c04685f48117 0x1b9c36f8105029a 0x24c124808a811b 0x23409f80d10202) (w 0x5a425280610112 0x1b5c01b884301ee 0x1f3436287d10dce 0xe4c03a86b50fb2)) (q (w 0x2abc3e28a430b56 0x2264031849d004a 0x8541bd8043040e 0x1ae436789df002a) (w 0x5c18e882f1072 0x1cac2c285f280c3 0x52407680d30492 0x3dc0b4838f00c2))) (q (q (w 0x1f3436286e71086 0x2abc3e28a430b56 0x2264031849d004a 0x8541bd8043040e) (w 0x1b043ec89df002a 0x5c18e8839105e 0xe6c0398ab080c3 0x52c076805d0492)) (q (w 0x1b0439a8061024a 0x20bc41c80f702d2 0x1f3436286e71086 0x2abc3e28a430b56) (w 0x2264031849d004a 0x8541bd8043040e 0xc743ec89df002a 0x154c1ee4061802e)))))) (q (q (q (q (q (w 0x17d42f880850b0e 0xd141cd836500e6 0x1384271877f0e6a 0x13fc26186cd0d86) (w 0x17416682d305a2 0x23405d812100b6 0x33c5318149029a 0x20bc422816900c2)) (q (w 0x26a437380371086 0xe242d487cd0d8a 0x2abc3e28a430b56 0x2264031849d004a) (w 0x8541bd8043040e 0xc743ec89df002a 0x4ec07d81a1002e 0x1640a5406181ee))) (q (q (w 0xa9c0bd4045808a 0x1c241b48371003e 0x24404281b50be2 0x1f3436289d30492) (w 0x7a03ac05d006a 0xfa436183470396 0x21c149872b0a02 0x2ac41f989f90812)) (q (w 0x17406980d100ea 0x20e40a5814904c6 0x1b7c01b8843105e 0xe243e686c513a6) (w 0xd409d80fb0342 0x290c2d5804500c2 0x18c24e8aaf0f8a 0xdec02182071132)))) (q (q (q (w 0x1b9c4ef8015042a 0x1f6407b8169004a 0x1caa00fc017063a 0x1274204806b08f2) (w 0x210c41c889900c6 0x1c042a986bc80d7 0x17d42f8808506e2 0xe4c149850100d6)) (q (w 0x1bd436186e3025a 0xb3416982a705a2 0x16c02e808d020e 0x2264031849d027e) (w 0xc74421882f06f6 0x5a437380450dbe 0x16e01a800101ee 0xdc41b4846f1079))) (q (q (w 0xe3c38484090be2 0x1bd40da86e3025a 0x18c24e8249048e 0x210c41788391132) (w 0x14041f6405d967a 0xfcc4fc80670526 0x34402e8ab10126 0x7c02d814d01a6)) (q (w 0x1140308001006a 0x3dc0b487d90342 0x3ec01b8017063a 0x1b143e586e70dae) (w 0x16ac1c485a90f9a 0x9455787c51486 0x81c44c8063093a 0x5410a837b0086))))) (q (q (q (q (w 0x142a000c13b13be 0x5a40ce8bdd0d0a 0x143200fc89901ee 0x128c0ca8bdd0816) (w 0x5a400f87d90002 0x2264031849d01ee 0xc9a000c017063a 0x2b44245884f0bfe)) (q (w 0x65406487d917ba 0x127407b81690322 0x54105889900c6 0x7e00b831d13be) (w 0x18bc330827f0d21 0x66412284f3099e 0x12742ff83f3064e 0x82c021802500c6))) (q (q (w 0x5c18e89df002a 0x11644c84ff0a46 0x5c18e847307ee 0x19dc09e814080b7) (w 0x1be44c887b5108e 0xe438481b5048e 0x424085805901a2 0x19b41698ae702f6)) (q (w 0x18c24e80f702d2 0x81c02180251132 0x277c00a821506f6 0xc74421882f1072) (w 0x2a201bc037002e 0xa4c52180730f2a 0xf4c1c483a10b56 0x17fc02285210e06)))) (q (q (q (w 0x17c02d8037109e 0x2ec0ce84ff0fb2 0x137426884db17ba 0x1b7c00084c909b2) (w 0x81c021849d01ee 0x82c2e5837b0426 0x18c4ef8015042a 0xc7442286931132)) (q (w 0x600f84a3002e 0x1141da865f0a89 0x277c10588990bfe 0x5400b831d108a) (w 0x4f42bb80d6808b 0x213c0a082d30cf2 0x2ec27f805b008a 0x1364268862f17ba))) (q (q (w 0x2abc34f83890992 0x1ef43c687cf0b56 0x127400f84a30002 0x10c012889900c6) (w 0x5410a837b040e 0x600b831d13be 0x16c0228037109d 0x1f6426880bb09fe)) (q (w 0x3dc0ca819d0946 0x1db43708017063a 0x290c2d583b90712 0x18bc26482070ec2) (w 0x2abc021869f08a2 0xdec000876313a6 0x944ef8015042a 0x7e44c8063093a)))))))) (q (q (q (q (q (q (q (w 0x131421589431079 0x136405d84a30266 0x132400f8bdd0996 0x274c2d58aaf0712) (w 0x1d843b189c31486 0x2264031849d0002 0xdec1038043004a 0xc744ef8015042a)) (q (w 0x13644b84001802e 0x20c5ee84a30ec6 0x43fc819b031e 0x8541bd8017063a) (w 0x18c24e8025002a 0x644c89df01ee 0x562928251151d 0xb141638279039e))) (q (q (w 0x7e0b48328802f 0x2134012c6670c51 0x20da01bc42b0866 0x25200fc183003e) (w 0xefa021c6670cc6 0x20ec028857513e6 0x289411f860303ba 0xa1413c8bd7047a)) (q (w 0x40318a1f0426 0xdc09b883e808b 0x20f406e874b061e 0x10c4a48045058a) (w 0x1d743b085bf0c5e 0x4349850b16a6 0x20dc188818302fe 0xde0318a1f0426)))) (q (q (q (w 0x20ec30e8bf31449 0x1564286834f07e6 0x1f143e789491346 0x164c346862f0d42) (w 0x844423884f0aea 0x20f40e481dd08fa 0x287c41b817f0586 0x42e7847300c6)) (q (w 0xf419e80da808b 0x73c0d1811d0232 0x2f5c11e85250572 0xdc239804504f2) (w 0x4002800b0426 0x21040c1813b02fe 0x18c50f88370622 0x28cc4bc870a806f))) (q (q (w 0x11650c8a7e807b 0x2b202cc279060d 0x1e4160824104ae 0x2b202dc0f303b6) (w 0xb1202ec26104ce 0x17e14289bf005a 0xb40ea80ad0589 0x1ae5698ab080c3)) (q (w 0x286401380510e15 0x16dc4be8a7f154e 0x1d610a846113e6 0x2a3c05682e50585) (w 0x27cc2124083908a 0xf6c1a383890ae6 0x90c117806707ba 0xca2042c20b047a))))) (q (q (q (q (w 0x18c175884b13f2 0xa0c2c88014810f 0x1984161868b04f2 0x9442c0401583ba) (w 0x1f6400a82ef0106 0x560ee86610802 0x182422682e517ad 0x287c00a884b0b12)) (q (w 0x1ca200ac3f3010e 0x82c50c85710056 0x25d4042402b83ba 0x91433180151722) (w 0x8f44be82510fb2 0xc1a00ac20b03ba 0xa0c51c8085817e 0x5441d808794ee))) (q (q (w 0x2f5c425802b0aea 0x198c0ee8a19047a 0xbbc1728a8f0416 0x82c04382428113) (w 0x1e843c98790810f 0x10044ae8ab1107e 0x20fc052883c8117 0x1aa4359862f0962)) (q (w 0x61404588510d5a 0xb1c165817f0ff2 0x16dc0408849004e 0x25f44268837009a) (w 0x19c41d87d90802 0x21c121830d0117 0x21c41d408d8416 0x23200ac663002a)))) (q (q (q (w 0x8bc128897d14fe 0x211c331820b048a 0x1c2a047c2cf002a 0x9c05f8091809a) (w 0xe04047823c8127 0x20cc10580150b3a 0x560dd884b0aea 0x1842047c1db0119)) (q (w 0xb0c42382731396 0x18bc1fc86630caa 0x158c19f83cd0d56 0x21340dd81bd084a) (w 0x178431d4095937e 0xf741ed83470712 0x25410a86f300ce 0x17d43ca89ff149e))) (q (q (w 0x26fc0ff82450802 0x212c44c81fb039e 0x26e2df8a1f04b2 0x8543798ad914ed) (w 0x198c20587148143 0x1aac36283f90bea 0x25419f83cd0f52 0x26c41d80a10ac6)) (q (w 0x26fc0dd81bd048a 0x212c44c81fb039e 0x2562df8a1f04b2 0x13416380270e15) (w 0x1bcc1868ad90a76 0x2542e582150c82 0x7ec44c81cf0376 0x7b204aca1f04b2)))))) (q (q (q (q (q (w 0x19cc33a860f0892 0x253c3d387950f8a 0x15dc2d487891486 0x210c41788391396) (w 0x26e42688490b82 0x80c0db82830585 0x286334856b1706 0xb0c06085ed0e15)) (q (w 0x26c42740a3858e 0x29642886630086 0x17842418347138d 0x2a3c1778203109e) (w 0x18b452f862f0696 0x30c05f883d0c52 0x2b5406e85ed0e16 0x82c10a8899050a))) (q (q (w 0x1fe41658a1f0426 0x120c3a040a982fe 0x28e442780dd107a 0x15d438583470106) (w 0x15ac5c185730142 0x2860bf87f90596 0x17b438580bf14bd 0x211454780ad0592)) (q (w 0x287c44c820b0426 0x15dc301884a8183 0x1ecc2d486790b7e 0x213c3a689c3152a) (w 0x20fc598883a8193 0x3242378b45159a 0x28e406e883d0906 0x1fe41658849040e)))) (q (q (q (w 0x211c4e5884d02fe 0x84c12084250142 0x287c10a88990416 0x304101884f0152) (w 0x210427f8a5281a3 0x11ac5e2883f0856 0x85444c8acd132e 0x34e41d8a1f0426)) (q (w 0x299c2bb819f1095 0x5fc16586770cf2 0xdb206dc29d109e 0x1ecc0e481dd1292) (w 0x15d410186790182 0x213c1658a1f1132 0xd2c14e862681c3 0x2a40e781dd151e))) (q (q (w 0x82c10a8899050a 0xbbc04140a9943e 0x61418280d28107 0x3242f687d90592) (w 0x80c3858a770a4a 0x3040688483037a 0x211c4e58083109e 0x20dc12080670142)) (q (w 0x84c10582071132 0x5fc3fc82cb1092 0x287c10a860b084a 0x252c42540a1907a) (w 0x155c2d485770b7e 0x36c3d989491486 0x272c427848301c2 0x774547884705ca))))) (q (q (q (q (w 0x211405081c9039e 0x212410582071132 0x5fc3fc8a1f042a 0x212a050c83d0c16) (w 0x16fc3548603014a 0x36c3d98a430b52 0x211c4e5884d1092 0x213c24186670cd2)) (q (w 0x20f40bf87f90cc6 0x2d1c3d940c1853a 0x15d42cd86791452 0xb2c42488450182) (w 0x199c33488471396 0x1fe4331884f0906 0x306547883d02fe 0xfbc4a483bf1075))) (q (q (w 0x19e41bf83790f66 0x34642785750b42 0x1c442aa834d0671 0x2dc21781a90a86) (w 0x299c2e2860f0c22 0x16fc1dd86a910a2 0x290c52785ad0b52 0x34406d87b31292)) (q (w 0xa2c14e80c1046a 0x210c4178839151e 0x82c10388370632 0x213435882cb1092) (w 0x85433488471396 0x213c2418667143e 0x20f40bf87f90cc6 0xfcc12540b79132)))) (q (q (q (w 0x1b1452b83e90fb2 0xefc1a387bb1076 0x212c2bb89690cf2 0x16a41c485bf0c06) (w 0x1ac44a48a430b5a 0x211c4f889cb1092 0x21040ba850e8183 0x2b3441d8a571596)) (q (w 0x18241f9883d068e 0x2bc09a8a7681a3 0xf74215883f1076 0x2134068846b1692) (w 0x904033883d0cce 0xec2068c60907e6 0x1e344d480d107c6 0x18242ec85bf0b52))) (q (q (w 0x10c2bb884b0c06 0x1d843d986770cf2 0x21244e580c90182 0x287c4f8804f0482) (w 0xb9c10181fb106e 0x19a442382b50596 0x1fe441e84830cce 0x292021c84f02fe)) (q (w 0x83c11685290d52 0x18c170884b151e 0x199c4238043016e 0x2faa021c2070cd2) (w 0xa2414940b78382 0xfe433280d70156 0xf2c1e283cd0d56 0x1ac42b1833b067e))))))) (q (q (q (q (q (q (w 0x214444c89df0046 0x1ce423740ab8002 0x270c28f84f10766 0x29dc3d98bdd026a) (w 0x120c1498679174e 0x20f4144857701d2 0x199430d80d70616 0x1ab431785290992)) (q (w 0x90402780ab0d52 0x6ec35381f5109e 0x21445bd80b710fa 0x8c24e8169064a) (w 0x277c07b8001106a 0x5fc3fc82cb1132 0x2ed450f40ab8d62 0x10c18440c185ce))) (q (q (w 0x10e05586630562 0x145c420848b15fd 0x1edc31786ab0992 0x28d4117832b02d2) (w 0x15dc5cd89cb0d66 0xb2c212896b108e 0x212c021817f0ff2 0x2134175884f00c6)) (q (w 0xc24156827312fa 0x1fe2055c2e1151e 0x78c2db40c997c6 0x1ecc52786110a5a) (w 0xcd453380c90cee 0xb2c18482730156 0x2134175884f02fe 0x2ae1708a8f12fa)))) (q (q (q (w 0x20ca064c50b1081 0xb8454780ab0416 0x83c4be83348157 0xac341808881a3) (w 0x234425402b8086 0xbdc1178251055a 0x29fc43e8309048a 0xc0c4be802b108e)) (q (w 0x10c0bf81c10416 0x20fa044c0ab143e 0x270c1918b450f26 0x19dc3df87b30e3e) (w 0x1f640c2883d0906 0xb2442580dd04be 0x299c12282330136 0xd2c210884d0142))) (q (q (w 0x5fc3fc82cb108e 0x213c34988370086 0x23650f8215040e 0x26e3d9842b12c9) (w 0x15d421286790c52 0x20f42f085730906 0x37405f870b005e 0x85404681dd0592)) (q (w 0xb2c184830b0426 0x287c021817f0ff2 0x120c5a2408d909e 0xb9414e808c81a7) (w 0x211404480ad151e 0x28442640898156 0xb24119808d8152 0x2ac50f80430612))))) (q (q (q (q (w 0x944045884a8143 0x90c12282f7045e 0xc34043827910fa 0x287c42280ad0416) (w 0xc0c015884714fe 0xa1413c82ad015a 0x287c021817f108a 0x17ec354402b8156)) (q (w 0x112c0e64087833e 0x11b428583bd028a 0x2c0c1918109168a 0x1c7c37089c31346) (w 0xd343df87b30f7a 0x272c2cd896901b6 0x21342128573108e 0x10c16588431072))) (q (q (w 0x624425884f0906 0x2a3c14e8b8d1082 0x22e0bf87f910a2 0xd2c21587550bc1) (w 0x21c045863f0c52 0x20f41208483048a 0xa74013802f109e 0xacc547870b0106)) (q (w 0x84c10a80bf01ba 0xc2418580a10416 0x287c04488510056 0x1fe416580ab106e) (w 0x8f2015c04302fe 0x7ec0fa8043011a 0xae01582e7143e 0x2f7403d8bc70fb1)))) (q (q (q (w 0xa2414989fd0482 0x10c0bf87f90596 0xc944ef8023093a 0x213c015889901ee) (w 0xa742be86a88107 0x80c2cf83010676 0x28540398292810f 0x9041a383e700ce)) (q (w 0x20c42385710d66 0x20d407483250086 0x20f43fc884f0906 0x85410585ff010e) (w 0x8c07b800110a2 0x5fc015889913be 0x7d45f583008087 0x82c10a85ff0086))) (q (q (w 0x22644ef802302fe 0x10e015800110a2 0xbec548808301ad 0x10c5df887d03ea) (w 0x226407b832513be 0x13d409c402b8056 0x28d459c83f88087 0x102c4b040838da6)) (q (w 0xaac5db40878916 0x272c33a87b70f66 0x18bc24e88350aee 0x8c3698649109a) (w 0xc9c12a84d3171e 0x277c015800110a2 0x2acc2b140899132 0x10cc05d84e50d5a)))))) (q (q (q (q (q (w 0x1ac441e82910856 0x2f74044884712d6 0x127441a82d3010e 0x96c3ec80f702d2) (w 0x21343178233109e 0x8c3698649084a 0xc9c12a84d3171e 0x2264015800110a2)) (q (w 0x2fb2044c9df042a 0x1b4c317884f02d2 0x2f74205821509a6 0x3dc04487f90336) (w 0x2144193825b0fb2 0x8c24e802b0002 0x2aa2045c89913be 0x11f457d8b1f068e))) (q (q (w 0x8cc4278169107a 0x1b4c32484250c5e 0x85412a84d3171e 0x1fe40cd8bdd0816) (w 0x96c3ec80f70112 0xac0008851064e 0x22644ef8023093a 0x23641a808b0552)) (q (w 0x272c2fb8a550c21 0xa8c04680d70aee 0x66c5ee840b0116 0x192442680890ff2) (w 0x3dc10a86d30c5e 0x914011849d106a 0x1f6412a84d3171e 0x4428832704b6)))) (q (q (q (w 0x213c4ef88990056 0x22e25a81aa8113 0x2f74025850104e9 0x268c2fa8af1028e) (w 0x12743d487ab0d8a 0x91444c89df0046 0x2b7460280ba8097 0x1324251804b0c2a)) (q (w 0x96c3ec86a90b7e 0x22c2de852d04e6 0xc3435580f7029e 0x21340118b010da6) (w 0x134c5c783090502 0x4428832704aa 0x23644c89df0056 0x2f745b6866f09bd))) (q (q (w 0x14b40258611011a 0x2134251808b0b7a 0xa042df84c9029e 0x1aa435586d304e6) (w 0x224580830d0612 0x5a4011849d109e 0x134c5c7824501ee 0xc9c12d87d904aa)) (q (w 0x2264015800110a2 0x2f45ee404b93be 0x16fc2648215011a 0x193c6018a130da6) (w 0x9545c787d90096 0xc9c269824504b6 0x8c24e816910a2 0x22644ef80f70002))))) (q (q (q (q (w 0x116c34640238056 0x11a441e404b8c9a 0x268c2aa84a90a16 0x1ea43d5896f083a) (w 0x22642689cb0c22 0x2360118a191065 0x15d40468089108d 0x9cc011897d078e)) (q (w 0x1222044c02b003e 0x16e40448473180a 0x7c02686a90c5e 0x22c41f8139079a) (w 0x1e142748345102a 0x484184884d108a 0xc344be84c915b2 0xac01186630096))) (q (q (w 0x1d844e587a28113 0x7c045850b0b72 0x2134186802b0276 0xc24139802312fa) (w 0x624584408d8992 0x20fc1948433106e 0x23440a84eb029e 0x20f43fc862f0d4a)) (q (w 0x11cc1c084990d16 0x25f442686630056 0x132418681210046 0x94404740a18112) (w 0xca41188a1f048a 0x4c40a781530e16 0x46a047c0230056 0x20f423f87f901e6)))) (q (q (q (w 0x13ec04681370e16 0x212c056808f102a 0x16641c2862f0d4a 0x2841e3868d0b26) (w 0x2b64422884714fe 0xc2413c815112fa 0x8c331804b061a 0x22419d85070056)) (q (w 0x23e02e81a0811b 0x287c19489dd029e 0x1a3c1bb84990bc2 0x141c044808d0b1e) (w 0x8c331802b108a 0x2e92044c30d0612 0x20ec42489cb0726 0x1a9442383eb0b72))) (q (q (w 0xdfc2c783790c5e 0x125402683c70d1a 0x13d441f81ab0272 0x22442084e5136a) (w 0x198c01588450992 0x9cc011897d109a 0x2b6418681210612 0x277417c8a1e8113)) (q (w 0xc242cc80ad045e 0x259c50f408d8d5a 0x2b40ff83270143 0x8c01588450bbe) (w 0x8bc4ee80a08153 0x2a41a28599015a 0xc340158845078e 0x193456c83090046))))))))) (q (q (q (q (q (q (q (w 0x2a604486ad0d56 0x12ec11785bd0ac5 0x287c35982f917e6 0x2ae186802b106e) (w 0x2ac194808f13b9 0x126441e8565107e 0xc2433188450676 0x484011897d109a)) (q (w 0x22435686ab061a 0xac00f850708e6 0x1354551408f902a 0x142c02383fd099a) (w 0x2c3c2d385a90a1e 0x1eac3628a951346 0x21244e586110f52 0xedc2ec85d31096))) (q (q (w 0x211400f808f068a 0x213401588431072 0x1934317830904e6 0x22435685bf0d56) (w 0x8c4be8a7f108e 0x7e0548473102a 0x140268b551075 0x212441f81390e7e)) (q (w 0x174c1e5883d0a8a 0x21043818495078a 0x21140548473003e 0x8c4be884d061a) (w 0x22435685bf15b2 0xd3c238401f908e 0xfac59e84331076 0x9c01787ab107a)))) (q (q (q (w 0x272c163861101ba 0x177c2e983cb00c2 0x8c0158845078a 0x9c1634061909a) (w 0xdf434740298052 0xd641f5408f86fe 0xd1404683c68153 0xc34098870b00c2)) (q (w 0x211c00f8485107e 0xc2413986ad0c5e 0x193456c884512fa 0x8c33180890d56) (w 0x1bec309408d8056 0x11cc41e8433132e 0x121441f884d011a 0x1aac3178847003e))) (q (q (w 0x25f418482730112 0x2f34256408d8046 0x2a441e83890866 0xa4047808d1076) (w 0x20fc3858061068a 0x211c00f84850262 0x2134331802b108a 0xc24139802312fa)) (q (w 0x1ab456c830d0242 0x224355864d0c5e 0xfac5758b32803f 0x1c2c0f0802906ba) (w 0xe2426688150262 0x1eac20e84ad0952 0x20f441f84330c26 0x1acc28085031082))))) (q (q (q (q (w 0x484011802b108a 0x1a3c1bb8bf080c3 0xac42283450b1e 0xd7a046c0230cc6) (w 0x75c163856f005e 0x174c05684250b22 0x184046833b0bbe 0x1ab4317864d003e)) (q (w 0x213413980890d56 0x25f4184830d15b2 0x8c331802b108a 0x1860ff823c803f) (w 0x105a044c49701e9 0x19f2046c28504f2 0x2c04011801f12fa 0xac01186630d16))) (q (q (w 0x2a60318a1e811f 0x198c0ed81e10ede 0x8ec17b8ae08157 0xb0c13c88331432) (w 0x198c01580290156 0x23c1c086810046 0x2f65eb823c8157 0x1861c080610b39)) (q (w 0x540308591151d 0x9e40478681017a 0x8c01586630586 0x177430340159066) (w 0x186381848f083e 0x18442081750705 0x20ec2ab877d1346 0x2f5c03a8a251396)))) (q (q (q (w 0xa1413c80ad0fb2 0xac42282c5002e 0x20dc23980230cc6 0x2e84187401780c6) (w 0x4c402c4061951e 0x136401b80f480b3 0x21040308059102a 0x5c15c801f10a2)) (q (w 0xac4d681dd108e 0x7240fc88330d02 0x23c2ba80ab0e16 0x5c04480150046) (w 0x20cc4d681dd108e 0x1c2c00a81c903f2 0x23c2ba86810156 0x2f200ac0230056))) (q (q (w 0x2a3c5d0830f0572 0x198c1ce40178046 0xde011802b002a 0x21344e58b710aad) (w 0x7241628273050a 0x2a3c05e801700ea 0x1a343178575006e 0xf1c2c488470cc6)) (q (w 0x5e011802b002a 0xac01bc0291781 0x167202cc0230cc6 0xc24046833d17f2) (w 0x5c02c870b003e 0x54331868f0046 0x198c34680230056 0x5e011802b002a)))))) (q (q (q (q (q (w 0x198c00a8ac70479 0x5c01181cf0056 0x21416240159066 0x198c00a80178506) (w 0xc2200ac0230056 0x166011801f8506 0x1bca030c0270121 0x17041e84089950e)) (q (w 0x287c5eb82f8811b 0x28bc011408f80c6 0x212c047c08f0123 0x2ae00a884f0aee) (w 0x2f6041822f1469 0x16da06bc8751065 0x35a06dc641045e 0xac1938059108a))) (q (q (w 0x20dc048c3090122 0x95c04a87d881af 0x1d405685b712ce 0x164011802b108a) (w 0x69203aca1f061a 0x25ec2e1801d0d9a 0xb644b783d10aae 0x1edc3d4832105aa)) (q (w 0x1d442489cb0c22 0xc2413980d7063e 0x29fc055808f1096 0xa84421882f0aa2) (w 0x25f44268015109e 0x184553401d8046 0x164011802b1432 0x211c1868833011f)))) (q (q (q (w 0x2f44b3401d803a 0x287c0478a7f00ea 0xc3402c85eb0122 0x74533830904f2) (w 0x8c00a897d109a 0x18c17b80a0802b 0xc3413c80151096 0x5601180590612)) (q (w 0xb1401680bf0e15 0xac02983050586 0x2ac200ec0150046 0x1894056405992ea) (w 0x1d60ed80290586 0x1c2c047c2830615 0x8c015884500ea 0x5450f82130416))) (q (q (w 0x23c0114075803a 0x11cc064408f803a 0x1acc34784c90a26 0x16fc2e088510d5a) (w 0x1eac54a89a30b52 0x54103802b0f52 0x24457186108123 0x5410a88490056)) (q (w 0x2f453640919096 0x244427857705b6 0x95c42587d9030a 0x9cc13c80ad05ee) (w 0x76c01482c30482 0x211c4e5808f0e16 0xf43fc80751332 0x20dc011802b108a))))) (q (q (q (q (w 0x109442682130416 0xf600a8a1f042a 0x81c42580830149 0x198c00a82150416) (w 0x1d60118669108e 0xbdc12080210409 0x2b415d870b00ea 0xac42282790506)) (q (w 0x54109820b0046 0x24604982c0811f 0x2a3c17b81cf0482 0x5410580230056) (w 0xac11c80908127 0x20ea048c0150046 0x16b41a7838907e2 0x81c4e18a4308de))) (q (q (w 0x3343994095802a 0x1b6c3d981090cee 0xb6c2418185012a 0x3cc12f87f90fb2) (w 0xb0412080dd005e 0x20dc011802b03b6 0x5450f82151092 0x194c207883a8143)) (q (w 0x18bc560860916c6 0x20fc05c81c90466 0x2fc09781350582 0x211404980a10e16) (w 0x84c10580230056 0xc2c0488015042a 0x13b441f4093943e 0x1c2c3bb813514d2)))) (q (q (q (w 0x8c0e481db0aae 0x1eca055c0150426 0xb6c2418677012a 0x1c2c02d802f0ff2) (w 0x90406e80bf04e2 0x1b4c31780ab0582 0x1d40528577037a 0xc2c04880931096)) (q (w 0x81c0158845011e 0x2124109820b106e 0x198c42786b1109a 0x19a442389cb107a) (w 0x287c10a8023007a 0x18bc055405b802a 0x4bc09a82c10172 0x2a3c050870b017e))) (q (q (w 0xc2c04886250b36 0x84c10580230056 0x213c4238015143e 0x16fc55a408f8aea) (w 0x1e1c1ee85a907e6 0xd3c3be87771352 0x1fc033883b077e 0x1d438586250b2e)) (q (w 0x23c13c8283015a 0x20f44e5805b0aea 0x1ac43348663108e 0x81c0118845007a) (w 0x85442482130416 0xf64268015143e 0xb140ee801b096d 0xf41428667137e))))))) (q (q (q (q (q (q (w 0xac50f8213042a 0xc2a01ec0150046 0x8c333805b803a 0x8c331805a811f) (w 0xd3c4fc898a80b7 0x4e40188a851076 0x211c0e98a27107a 0xc2c00e86b10cd2)) (q (w 0x86c137809f0322 0x914114823303e6 0x8c01583270652 0xf4031884b002a) (w 0x20ca00ec05b0392 0xac01e832704aa 0x81c4c080a48063 0xf4031884b002a))) (q (q (w 0x16e0118669108e 0xfbc41d89f90d45 0x9bc0ab80a71082 0x5a401e80631096) (w 0x18bc3d989628123 0x212436989cb012a 0xc402d8091042a 0xbc07987f90906)) (q (w 0xca405f80610e16 0x213c41e830b064e 0x198c06e89eb108e 0xb0c16086b10cd2) (w 0x8c015808f003a 0xf4031884b002a 0x82c4ce8658803b 0xf40158845015a)))) (q (q (q (w 0x8c00e8015060a 0x21d403a80a28063 0xf4031802b108a 0xc40ea8279050a) (w 0x8c00e82830e16 0x75c056401d9066 0xae33482c5058e 0x5400e82131065)) (q (w 0xb1c08880f4802b 0x2b40ff81f3087e 0x198c18589dd0652 0xc620a8608803b) (w 0x201c006800f0ff5 0x45a01ec8070012 0x2439b405b8d62 0x18648c800f001a))) (q (q (w 0x6ba03ac20b15b1 0x217a047c00f0012 0x236c007800d0012 0x24e13d82c28123) (w 0x25646c839311f1 0x28607780e31005 0x34007800910cd 0x2844e087fe8147)) (q (w 0x5bc0b987e88143 0x2ae0068010814b 0x1a1a051c9090145 0xc6c00a40b9801e) (w 0xd3c1c989228193 0xb0a06bc3dd07b6 0x95404880ad051e 0x1ac446d832709a6))))) (q (q (q (q (w 0x67412d832a81c3 0xc24156823c81c7 0x244076c20b049e 0x220407082e705c2) (w 0x2460648293116e 0xf72012c2850049 0x70455d40e1869e 0x406281821681df)) (q (w 0x902081c1dd17f5 0x84c184410583a2 0x45636487b2820f 0x45e5da8bbf0605) (w 0x466316877b0885 0x2ba208ec3f30f35 0x49627f833f09c6 0x2d2093c1950651))) (q (q (w 0xa6435540b584b6 0x4ee050883c825b 0x4f631580c71771 0x4fe114822f0b71) (w 0x2a9c161804f159d 0xa644a8414183ba 0xa7435441458ede 0x5260278bd0828f)) (q (w 0x52e33482031335 0x5220a6c051027d 0x84c4bf415183b6 0x25e20abc85d02a7) (w 0x55e0ab81758d62 0x1ac45198a1f0192 0x61606488ca82f7 0x5ee0d1817b1131)))) (q (q (q (w 0x2400681ad0591 0x64e35880ad001e 0x1a1a0bdc17f02f5 0x29d41858285177a) (w 0x696116830c833f 0x22dc0cf805507d5 0x28841a78355068e 0x73c46188c7014e)) (q (w 0x28642f7823f0392 0x217410980770486 0x1d844a48a1f02ea 0x207423e84d90a16) (w 0x216c45a88cd1196 0x226451980c9117e 0x5ec0c686b102d2 0x1fc120417b82fe))) (q (q (w 0x5ec06488bc831b 0x67e03e8a9682f7 0x1d5c34687a711d5 0x10cc58484a908e6) (w 0x287a0d4c6b10246 0x1ac41788a3302ae 0x32444c817b0346 0x1dbc5fb8b9c82af)) (q (w 0x90c2f7825704a2 0x84c03b823f1432 0xbc4519817510ba 0x22640ab8a1f0d62) (w 0x90a0abc17b0192 0xff43f8417b80fe 0x22ca0d1ca710fc6 0x8e0008023063a)))))) (q (q (q (q (q (w 0x6ae19382290619 0x2b20dacbf70019 0x134c3588a310332 0x102c23e89368333) (w 0x2bc20dbc50d0a16 0x246c43c84d906aa 0x234422087eb104e 0x2cac343853f10d2)) (q (w 0x9e40cc8373015a 0x66626986b1050a 0x66416181070359 0x28cc031801902ea) (w 0x63c358802305d2 0x2f740ccc157032e 0xdcc43a870e837f 0x9e444381cb89a6))) (q (q (w 0x1ac41748a331212 0x3cc4f68866839b 0xba451981cd058a 0x1ac40ab8199037e) (w 0x82c128823e82af 0x28407487f88333 0x95c0e7824081d3 0x73c29a8240837f)) (q (w 0x1ac413241cd8d62 0x23e006808e83a3 0x756007800d0271 0x16e20ebcbb70ec1) (w 0xb8c0c941e18756 0x8640f041e385da 0x1ac40f182c483c3 0x2e648e80b883c7)))) (q (q (q (w 0x131402b85b30435 0xc2c3568465034a 0x121427581330d56 0x340d682c283cb) (w 0x86404141ed8012 0x2cec5fe41ef861a 0x132c48041f987fa 0x132c3f342059272)) (q (w 0x75418742098fee 0x2b40f14211811e 0x4644f681b283c7 0x6ce358828500be) (w 0x4e2106c20d0619 0x84210bc005000e 0x3c05542118e8e 0x1d1c0f640ab8012))) (q (q (w 0xa0c03241ed8d62 0x27b40e881ae80cb 0x2dfc51a421b8612 0x240078726843f) (w 0x3c3924221801a 0x23fa111c00d0012 0x2072113c9330996 0xe64256423182da)) (q (w 0x26bc34e412b8256 0x91e098885c8477 0x1f5a124c229011d 0x7b2125c16d02ee) (w 0x70413741ed801e 0x8043ec424d837a 0x83400e42018496 0x276c0798b73026e))))) (q (q (q (w 0x1ac41748a330436 0x8bc25886ac803b 0x18c00c424b8356 0x7cc125876a84c3) (w 0x2f4442801d058e 0x86c03782850302 0x20643ee8019049a 0x18c4438881111e)) (q (w 0x50c5ea8197002a 0x5fc4ef8a3315fa 0x84200eca1f0d62 0x23a0a1c36b0fa6) (w 0x6061b587c90fa6 0xb0c0e880f10359 0x288a125c6b1058a 0x55a131c1d113da))) (w 0x9e4056886113b6 0x2af 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,30),(11,1107986675685212307),(12,1135039062526664878),(13,116009685147786),(14,8634085155421973495961),(15,12282314899),(17,2064566),(18,134156727763127),(20,1107986675684991111),(21,8523422683936205406358),(24,1085495068646301872),(27,9076626847213594951815),(30,810742502202212376),(31,101717107884199),(33,76472860120873839417770122),(34,8929246549407895470222),(37,9335174032859011391672),(39,96768768655499),(44,12359881541468409167920),(45,8523413698176957669511),(46,8412584592956965920913),(47,1108019111345447047),(48,1053941280395296874),(49,1974465),(50,12282208403),(53,13023964328121953026096),(54,12322816898391328563207),(56,123708749971630),(57,12214476879),(58,11745468563),(65,76473708765688922161709228),(66,97867944616083),(67,299616552525231891382341410833),(68,1058470168991416459),(69,995407129488883867),(70,2535600817009057893946719939739696),(71,1026919682631098536),(72,14966964302),(73,9076626847213997572243),(74,8265123242997524987979),(76,279798327856874156190974746638),(77,1697973063901700118),(78,1135030814109016247),(80,100065758928919),(81,1008905284121591904),(82,1008885483583037465),(84,1974446),(85,8412526040113757683728),(86,1026921332368310440),(87,986403781008244890),(89,276898478962457506218146157910980581873304172648218649),(90,106114617417873),(91,1139542662825058485),(92,1089970077414260850),(93,14631223386),(94,76473708765688922161709233),(96,101717107884201),(100,65),(104,1139547060938662061),(105,103367622207080622914215958),(107,827014676888993628745944915982),(109,9298240006267967250602),(111,869295345074798752),(112,12322888959833724805134),(113,123708011569297),(115,16644489336),(116,819738700904062999),(117,8412584594056745992367),(118,869296445190430893),(119,1116998273120706712),(123,1491104),(124,1053942930266800302),(126,16510623963),(127,74962256293718160435437736),(128,1058466322915647630),(129,1067480117562171565),(130,792729753027199111),(131,11946811531),(134,1135043461781430389),(135,13613841258629900189710),(138,1697916440328028202),(139,9150449853404963750040),(140,9076892583233995554962),(142,1914144748181717040),(143,76171477310752275358351477),(146,1089994819580321997),(147,123708011643037),(148,136902151168160),(149,12765628834200420605963),(150,139102986346675),(157,100065759379479),(158,9003105606939358675099),(159,129206173704365),(160,9076838516946374099119),(161,71032435610616092207415452),(162,41875732796355807458372374231394967719),(163,139104060121269),(164,8228076619823022727334),(165,1040455771153162409),(166,1058443230822129803),(168,8228076619823022727303),(169,11745337483),(170,792729753027223687),(171,554664541966608448611568328857),(172,8670987648019868278922),(175,136901614297262),(186,8228076619822955438215),(189,932341341542989959),(191,1515673),(192,71032435610616092207415434),(194,16644571256),(197,134705946468527),(198,932341891634348167),(201,68916999790148436817674390),(204,96218878451854),(207,932341341543014539),(209,1080977169931051089),(210,15906218138),(212,2776746339662932678576267546895038339191398429),(213,106115221528730),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,8966122042398862663826),(218,1103507264575438987),(219,871584749912597875665628561425),(220,95117554827398),(223,824254950418817166),(227,11745312907),(229,68915892990007614341767314),(230,8228072111824878878862),(232,1004403884255756423),(233,569508035411287266775788642451),(234,68916815309192502525001883),(235,1589827849979445286),(236,132504104591520),(240,129758144356491),(241,68916999790144038502604950),(242,1139547059864846493),(243,132504104657065),(244,9298249016208954138736),(246,68916999794653686249390248),(247,626472622208523620661371027595),(251,37783212016548400826384464),(252,34155991763780352463994912),(256,85771571437601),(258,9298239996914467348573),(260,9298140877039728304144),(262,11611095179),(264,8412697181297912905884),(267,119857237680263),(269,1004403884255756434),(271,1139547061408858291),(272,8412526040113757782044),(273,8855464075063215849584),(275,9298212975316300472413),(277,139104060448987),(280,7084252339176946802719),(285,1562817797959811164),(291,7084256874667915132992),(292,1026919682966642856),(293,8228076619823156764810),(294,1080963428250927248),(304,138553499066542),(305,8228076619823156936850),(309,2089306092920087586909012038434833),(310,869295894897713319),(315,12013912178),(318,9187586540330844307622),(323,134156727476371),(327,7121271975400785174695),(329,13825917006),(338,129204563075226),(366,129758144512175),(367,2028399433919380983149711151349784),(380,11812593834),(382,136902150955161),(407,8486321995566612815926),(408,981870491076845706),(409,2028466291749516060052333485178886),(410,1139547061408850093),(417,1139532766214004890),(421,15705358563),(425,12765709898993713274909),(426,480499473734255572127530993747382554083357),(427,136354475655257),(429,972865490711134356),(437,124806650757288),(441,106115221545129),(442,8412701699742960402574),(445,15704965226),(463,9150404799260976144438),(483,1121523865061097655),(484,1139540463399346376),(487,129207784521903),(498,6567734527056520831059),(506,2941263),(508,1117027414004367540),(520,135804921208999),(521,2170443156859309796560849382588430),(525,16175022273),(529,132504104575136),(530,16242262243),(531,1080981022584717456),(534,73148203427453171515146379),(536,1053963822531436699),(543,1121523865061171383),(547,1117015863091470423),(561,510089327871905458889097920526),(570,136354475475033),(571,869295345141883040),(573,1067476821644869837),(578,14698234013),(580,29319808829438021958082586),(584,3039579),(585,1121521666105114777),(589,136354476007629),(590,16107618416),(593,12215091228),(617,106115221545133),(619,1058466322915647686),(627,9335133471322622255264),(631,1562792506373488654),(644,12765628834750780792858),(648,2454451367624149555046293497446417),(664,130307833077937),(665,1107986124989735047),(669,16577749175),(672,132504104665261),(685,32342566145363964701524006),(686,15503966391),(687,11946614931),(688,1237139),(689,1080994218401956012),(690,284755528844466903997535723546),(702,1080994218401956011),(703,9150697545336214986806),(710,34155733468823776454246414),(717,1117024664621465768),(730,8707921672962987221147),(733,9335169527061702672557),(752,1044962120432017583),(753,1121523865061089449),(754,1117027414004408500),(755,123158188392481),(758,96768768532615),(759,1085463728873414798),(764,15906259117),(770,133605831098551),(783,34760233285634986286137366),(786,128104850071694),(793,13872496542212319518776),(796,15772016794),(801,70730351783723065471516810),(811,1103511116020621519),(831,309521584107469916310260129817),(849,255044967790932805512935505942),(859,8486502186836680622214),(861,74054860457265503704383520),(863,16980475997),(866,3481969),(867,3547423),(872,106115154485424),(873,1139544862251368620),(874,3481873),(880,3547417),(889,129204361674894),(891,9076843042536300937305),(894,1085463729074946190),(895,113811198886027),(898,96217603432582),(901,80273610948638),(902,999920078253867165),(903,8412526042313250930856),(905,68915892985501815422681256),(909,1035908187906162790),(912,1089951383434608754),(913,1562793056464879630),(914,1080944184179867760),(915,702641815480746012),(918,1116972981198831736),(920,106394327491063442544721952),(923,1053922586415644778),(927,284758853980834210783664201807),(931,1026919683100868776),(933,29319845722928921511723030),(935,106115154288793),(937,106114214731921),(941,9335169526511208620205),(943,981882586778534034),(948,981882585771819146),(949,98967724851368),(954,1544778107864006670),(960,309521584070648513799190675530),(961,114852565094406983399596124),(965,284757342233196325944452268046),(978,3039591),(979,3449203),(983,1085486820698218641),(984,34759975017706604842237978),(987,36574286205938771480215602),(988,123706736386205),(995,16308936874),(1005,27808651554922487624187926),(1046,1135030266030686301),(1068,819735405792378934),(1070,864771402066083904),(1072,98967590600790),(1074,981864992377716826),(1075,1008886590141939808),(1077,125903880405126),(1082,68915892971992665942253714),(1083,869296445190422700),(1084,1135006073687965820),(1100,1573046),(1184,1878051077896093722),(1186,16175112368),(1187,999912930287362190),(1188,3383655),(1190,9150621011627119288416),(1191,3449209),(1193,3088753),(1195,34156139369260888915304480),(1196,3088671),(1197,284755528881373903497283764246),(1200,36574286124865180886564896),(1201,13872496542763753201752),(1203,792729753094414482),(1205,74962477695182193261084838),(1206,3894579199952133019351631326871566),(1207,3481959),(1211,1108019111345447062),(1213,13208413754460270772294),(1214,16308953258),(1215,11409793163),(1217,15771869323),(1219,133602676392070),(1223,36574175493949131160223792),(1224,309521583996834513706558095408),(1225,139104596893867),(1226,8154325639884241059904),(1228,9076843046387410460847),(1230,15772000410),(1231,80273610948694),(1232,579423041886100374585972310154),(1233,3514721),(1234,3481935),(1237,3383643),(1240,1134987379708313724),(1241,8412728729038447321295),(1243,599233709365916789913710870732),(1244,1139531664957218976),(1245,8301989711202151415872),(1246,3449175),(1247,133603012305062),(1249,3383639),(1250,299615645461891783585207615510),(1254,106114617548960),(1255,1117015865104736310),(1256,2892119),(1257,3416445),(1259,1135013221050491004),(1260,869296444452053116),(1261,2072805),(1262,136902151168176),(1263,1491118),(1264,16309272759),(1265,11745411211),(1268,279805582297415733729370046486),(1269,106115221569709),(1270,1458315),(1271,1008900334574157920),(1272,129204428857510),(1273,129758144315567),(1277,299616249703458678613349761050),(1278,16510623951),(1279,3383631),(1280,9187586561773535764633),(1281,9298276032309361516649),(1283,3416411),(1284,16308715667),(1286,139103993299117),(1287,31435871735624143372337174),(1288,123708011634841),(1292,1040432130981970062),(1293,133053122248874),(1294,30225064149931420949954570),(1295,1573038),(1297,95667310641286),(1298,113811266068619),(1302,869295345141883022),(1303,12282405034),(1304,136905708314808),(1305,1107986675685073043),(1306,1139547061408858292),(1307,8855446076609705607312),(1308,1107986124788383891),(1309,8265069165717538734161),(1310,123157516910623),(1313,3383659),(1314,3088747),(1317,70730351783723065270190218),(1319,3383667),(1320,1661887643309064234),(1321,70730351788228314701971594),(1324,1661887643308867626),(1325,279807093823638639888784769041),(1327,12416622746),(1328,2028448957264014187361744988487686),(1332,3416435),(1333,299616552599090951114170499154),(1337,135797337145398),(1338,12282405018),(1340,8191291231260732743815),(1342,15101239470),(1343,16242229475),(1344,14020088509751603503133),(1345,129207784136843),(1349,9039913523944877555868),(1353,999920078253867155),(1354,3481963),(1356,134706416476306),(1358,8892330556458223648903),(1360,1612416766616289350),(1362,9298248997517256466510),(1363,1040432681274695830),(1365,69520577260741613749321862),(1366,8560226104488653357120),(1368,13577366650333239574576),(1369,1067475172176052429),(1371,9335151502766045298844),(1375,13872496542762007986201),(1377,74357940890290749482926144),(1380,1058442130840731787),(1384,12987016787981636993041),(1386,133602945056918),(1388,1392787),(1390,139104597319899),(1400,12987016787981905403921),(1405,29319698144468883111936022),(1406,106115221397657),(1408,16443154602),(1413,8265136760399987286172),(1414,1108019665061036215),(1416,783705507583762513),(1417,9150675058121249792105),(1418,106115221397649),(1419,8412584591307564245134),(1422,69521647212432485109850214),(1423,36574286156395326617550880),(1424,1801469541252227090),(1425,106115154313369),(1426,69520060747404500412448832),(1428,623997044508990752148120076468),(1429,1116991675178483832),(1431,130307900334258),(1432,16510574799),(1435,13651113095330943262770),(1439,7121276479000144109688),(1440,123706736386201),(1441,34155991763778151360233489),(1442,12618090910408166268950),(1444,12618090910408166268998),(1446,13577348635934461657136),(1448,309519165923789311318398599185),(1453,133055135768755),(1454,12765628834200420999194),(1455,139104596926637),(1459,2454451368833296762607008112574506),(1460,16711925943),(1462,34156139337730741036646417),(1463,1135040155125456982),(1465,98416425255046),(1467,13355924648408021327914),(1469,15772025007),(1470,135255299653752),(1472,2974055),(1477,1080994218401956017),(1479,100067639132328),(1480,13577312602188029493265),(1482,27808651518889292021841934),(1486,864790096045736000),(1487,7084360468456138932288),(1491,36574286124867380446691360),(1492,864757655418904640),(1494,1040455772025577638),(1495,135802102669482),(1497,1035933472713662528),(1498,101716571013289),(1503,12416622762),(1504,824254950485901447),(1506,29319698108434585984573454),(1507,36574175471427282584936465),(1509,9298248963432396005392),(1511,9335151511559252312235),(1517,36574286124867378299011097),(1518,15033876576),(1530,36574175493945280184918033),(1535,13577348635934797389872),(1536,139104396075228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1779136 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55c4ce84bb027d 0xca4193850504c6 0xba400e86b11466 0x2db200eca1f13be) (w 0x55e3ee889106ae 0x55c433813703dd 0x64282821f0b7e 0x26fc16381111402)) (q (w 0x9a40ff81f304c6 0xca41938169048a 0x6ec29987531466 0x277c174801d037a) (w 0x2a2a00eca1f0d62 0x4fc35686a90746 0xc9c0cb826f045e 0x1b4a0abc5030652))) (q (q (w 0x106a0f7c1c10c92 0x98e50f801d0a06 0x2f444982730351 0x2064442897d0612) (w 0x8a412681691066 0x8bc35684c902ae 0x65c131832704de 0x742818afd0652)) (q (w 0x220c50f89df05d2 0x15940d4835682af 0x48c266827304ee 0x20644428a330436) (w 0x80428186b11066 0xba457e81570ea6 0x220c00e8a1f13be 0x7650f8261110e)))) (q (q (q (w 0x55e0bc81731001 0x6260bc81890ff1 0x3c006800910c9 0x6a648d82228013) (w 0xc22004c8fd0011 0x276c0568201811e 0x2ae3f580aa8447 0x98e49f84d91055)) (q (w 0x9960bb81870ff1 0x9943ec81730fa9 0x235c2b288e282e7 0x240a132c8d5103e) (w 0x241c431890106aa 0x9a646789051046 0x9bc04f80a70201 0x23c17086d10652))) (q (q (w 0x198c29d83350b7a 0x27e4ed83a71662 0x2d6a053c3f309ad 0x13ac386830b0686) (w 0x9e407c41018266 0x47c4b1891681f3 0x9e40d48b2b015a 0x9de5af86d284eb)) (q (w 0xb1416381f30159 0x9ba13dc9db064e 0x7a459b427f845e 0x24f2144c935125a) (w 0x13643c1428d8c1a 0x1c9439087270e6e 0x209c11042919362 0xc9c10780da8443))))) (q (q (q (q (w 0x4e42e685b481b7 0x74c02980f91802 0x2b4184830b011e 0x9ea029c9db0a82) (w 0xca4331843f0222 0x102c414420f85d2 0xfbc0d142958fae 0x47c5ed429b87e6)) (q (w 0x10c214fc03d1656 0x140404842a38786 0x9f6331827c8123 0x832074c2a101d1) (w 0x245c58e420d8262 0x6d62a781b4854f 0x2872154c1c10b75 0x3140e941a7834e))) (q (q (w 0x5f60be867e83a7 0xc32043c187010d 0x28c40a2408b8116 0x61e47d8268828b) (w 0x2c3202fc66700bd 0x19a44cc42698cce 0x50633481408557 0x10b2147c2e1051d)) (q (w 0x15343a3405180a2 0xb3651785b70612 0x47c11085c11501 0xb3e03081a910f2) (w 0x238446e8aa512c5 0x115419f89a085a3 0xc3a169ca53088a 0x8b404742d58362)))) (q (q (q (w 0x1f9c4fd87f485af 0x20a216cc7f30fca 0x24d448088f10aca 0x8063a3820085b7) (w 0xfc2171c5771685 0x1b42176c3ef146e 0xb84194424d849a 0x23e404a878a85e3)) (q (w 0x154c307409591b2 0x293c4a78b490ce6 0x10cc3e287cb1386 0x148c32b842685e7) (w 0x139456e85e507f2 0x4945c586ac85ef 0x1b145ff412589ca 0xb5c056830885ff))) (q (q (w 0x276c51a80bd0baa 0xc4620080e08607 0xc4e47784831015 0x25f419582290445) (w 0x254c4b1422985e2 0x17042bf831597fe 0x2254447888d0c62 0x9544eb88931122)) (q (w 0x242a18bc1bd048a 0x23a4488890d012a 0x19a418b8326812b 0xc5e17382a10d66) (w 0x22141a380a71101 0x34c2378b910bee 0x1ecc3dd89c30d8a 0x120c2bb80e512c6)))))) (q (q (q (q (q (w 0x15743fe888d1066 0x220c3ee86311682 0x224c4488019112a 0x91412a89d704ce) (w 0x27c2053c317037a 0x29c19340d3839e 0xa0c0d840a785ce 0xb2c14f80a2862f)) (q (w 0xb3c23e82f2853f 0x218408f80b90012 0x1da2153c24f054e 0x2422179c2c101e2) (w 0x93c0568279054e 0x8cc10982f2854f 0x1aa153c2a70612 0x24c43fa81b70816))) (q (q (w 0x244c47a893f126e 0x96c41682a700d7 0xc940b481a1048a 0x190c17641b784b6) (w 0x1bc01782a785a2 0x2fc16c816701ea 0xb0406e830b0242 0x11d41198213046a)) (q (w 0x253c13a8309002a 0x142c3b687650d8e 0x23448b42d988ea 0x434490891d1236) (w 0xa9a046c273015a 0x1b1c4a7816700de 0xa6c287876d0eca 0x48405f80f5005e)))) (q (q (q (w 0x8d416080dd0616 0x23418482330426 0x91416c82270412 0xc52113c01508ea) (w 0x243448585c10c62 0x89c48a8911121e 0x1fd2113c24508ea 0x24fc49b893116a2)) (q (w 0x63c23a82271226 0x93c192825b036e 0x35a0dbc169048a 0x1d840c38b6f13fe) (w 0x142c5d382db07fa 0xc1c090809504ca 0x1dc03c81b90506 0x82c11f806700f6))) (q (q (w 0x11d441682cb02d2 0x2414072895a812b 0x244c47a884f1022 0x68414f80951276) (w 0xba423a8169105a 0x24ac3188926812b 0x2e9c5e581e90a22 0x6a4043803c81af)) (q (w 0x18c45894187823e 0x25844a786791406 0x814568840b0eca 0x29aa06bc0d70412) (w 0x23e431884330a5e 0x2444487890d1216 0x35e06b891511d2 0x10cc07284cb0e95))))) (q (q (q (q (w 0x24fc4278811120a 0x35c49d891311ea 0xba423a80950322 0x6dc36883270596) (w 0x25600c80a702d2 0x236056808d1231 0x9140d081330616 0xa4206bc25b049e)) (q (w 0xb04109813501e6 0x9d41478a2f0616 0x1d944e9894f059e 0x2bf4193824f0ec6) (w 0x24e456887f6836f 0x142c287829509b2 0x2bf4193825b036e 0x136420581f6836f))) (q (q (w 0x20843f285c10aee 0x23dc47888ef11da 0x96c0db847d16de 0xb020dbcafd064e) (w 0xa3c09a89ef01e6 0x28c056830b0612 0xc9c12781b71212 0x29c0b480d70032)) (q (w 0x35e00c8327012a 0x98c5b6818f088d 0x24c43fa806b0b82 0x244c47a893f126e) (w 0xc9c122825b01ae 0x23a035c01902d2 0xc3410581870fd6 0x35e16581a10266)))) (q (q (q (w 0x21e401e817d0441 0x1e40dc4187823e 0x82c03a823f00ee 0xba417082cb030e) (w 0xc9417080d70322 0x82c18440d785d2 0x14bc3db8273036f 0x24344858631129a)) (q (w 0x28c48a8911121e 0x35e17082cb01ae 0x4cc0dc80790341 0x1d411f830d026e) (w 0xba406b8b2b0416 0x25403582e1064a 0x109407f8019014e 0xb32035c019014e))) (q (q (w 0xc9c1278095842a 0x2dea0f4ca7f01af 0x6405381e9064a 0xbfa035c55d00d6) (w 0x258c19387bb048a 0x18c404e85c10906 0x225c441888d0ffa 0x224c4488895111e)) (q (w 0x4e405f82c083d3 0xc2418582330426 0x258c2e0828c83ef 0x253c23685ab0b5a) (w 0x1e543cc89c31486 0x2ac2102c5770bee 0x81449585c114b2 0x29e41f883f30712))))))) (q (q (q (q (q (q (w 0xb42102c02f01ba 0x59c23785ab07ae 0x1b1c4e18a43129e 0x2ffc3d087950f32) (w 0x239c13587f68413 0x17d2104c2090b82 0x17040378401021e 0x82449587ed11ba)) (q (w 0x452087c0dd040a 0x23b44b185c10a5e 0x43c5b788f711e6 0x10dc0018b20821f) (w 0x59c236828900d2 0x1e2436389bd0f4e 0xfc41c485ad0f1e 0x14bc145826b11c2))) (q (q (w 0x234c47881a90fe2 0x43c492893510e2 0xe017801301ba 0x237c3dd811d14f1) (w 0x18c4135857712c6 0x24cc47787ef1246 0x374001892f125a 0x17045288bfe8007)) (q (w 0x203c409810f8a5e 0x43c47641159012 0x45424188f711e6 0x23c4241880c821f) (w 0x3d40018313021e 0x8d409081350582 0xc2418582070466 0x134c122808d03ee)))) (q (q (q (w 0xa8404e8015064e 0x654053816903d2 0xe035819b033a 0x1bc1f983ef11c9) (w 0x1b1c3ca81671562 0x3d43c78a43005e 0xb0409081350b52 0xa3c1858207046a)) (q (w 0x2cac05681f70612 0x247c19384d3048a 0x213c40880e50b82 0x1fd4297809d11ea) (w 0x24fc49b89311252 0x5a40f480031276 0x6740cd8195014e 0x36c137400380d6))) (q (q (w 0x23604e832701ae 0x35e04a824f16f5 0x29c53f808d0005 0xe2ae806b033a) (w 0xa035cbaf0d65 0x61c051400380c6 0xca416582e1167e 0x2c8c195824f04aa)) (q (w 0x2644030408d8032 0x11d44eb80d70352 0x2cfc122824f164a 0x1d3c16582e103f6) (w 0x29fc04683290656 0x64001831f0aba 0x23404e8328811b 0x76406f408d8006))))) (q (q (q (q (w 0x2784001808d0846 0x23609184128007 0x11e0f58047034d 0x20243f68bf51215) (w 0x29e0c78191032a 0x155c2d380470b51 0x18d43d989491486 0x120c3db8679131e)) (q (w 0xba418487fd04e6 0xc9c2df82d70596 0x2f429781bb043a 0x3e44478083146a) (w 0x15dc449888913b6 0x221a023c8951122 0x35e441835713d2 0x35c09c809f1101))) (q (q (w 0xc2c072821903a6 0x17400a87fd059a 0x1f7458a819704ce 0x5a453f88871686) (w 0x224444685771106 0x91419a8877112a 0x10cc09187da813f 0xbdc35588850992)) (q (w 0x1ff412683f901ca 0x67453e8819002a 0x15fc04f81950336 0xcd443b83270d66) (w 0x220c4468893008e 0x11e00189db0542 0xbc419482e70605 0x278400180470656)))) (q (q (q (w 0x30040a78052808f 0xbc418580f905c2 0x29fc1548223015a 0x11c4f081e713b6) (w 0x1cfc48040478006 0x14e478892d11c2 0x24143fa8a5b11c9 0x24d204fc3151262)) (q (w 0x2492029c09f00a6 0x29e40298929014e 0x53c35685bf0a62 0x3d423a81a10202) (w 0x9dc317825b048a 0x11f41714053817e 0x1c9438d872d0022 0x14c079899f13de))) (q (q (w 0x81c12d824502d2 0xb0405f8a2f0426 0x2f41858325051e 0x11c12a824f015a) (w 0x1ab2008c00313b6 0x49427289b71566 0x2a64008819503ee 0xa3c32982c1017e)) (q (w 0x2f413b80ad0616 0x276c192824f04aa 0x1aa008c003008e 0x1b441738a3505ae) (w 0xc4ed8011064e 0x25412a80d28023 0xbc405e4053866a 0x29fc02980110656)))))) (q (q (q (q (q (w 0x1c4a008c003008e 0x14e0f3825d0eb6 0x11c02989e10021 0x28a001c00313b6) (w 0x464308b2b08fa 0xa023c2e70e1d 0xb9c11440038aba 0xbc41958329017a)) (q (w 0x1ae0bb8ad080a7 0x25607a80bf0e09 0x27e16182330611 0x23a053c5ed0129) (w 0x8f443580bd8416 0x35e14182ad009e 0x20da06dc0ad013d 0x287a06fc1570312))) (q (q (w 0x32446340f98006 0x21745b9855e8203 0x456266895a821f 0x4bc45d85651039) (w 0x4761858121026a 0x2314285852f03ad 0x207445d85bd099a 0xc34098813700aa)) (q (w 0x1f82092c2130392 0x90c12280771686 0x4961098125009e 0x2174141811d1171) (w 0x217208ec8c3024a 0x472032c15300ca 0x47600188c30aee 0x2ea408e816d0029)))) (q (q (q (w 0xc4648065103a 0x3e406489e114fe 0x91a032c0030202 0x20dc0b6881d025e) (w 0xc2c14181ae8203 0x8c441b411d861a 0x854141830e824b 0x60c0bc88148273)) (q (w 0x5e43854125824a 0x22da0bbc85d02af 0x5e646288bb16ba 0x494080812f02ad) (w 0x194001818482af 0x11f4091856480cb 0xc6c46488b9103a 0x61603b85ee8307))) (q (q (w 0x61e09c821505a9 0x62612c81cf0479 0x15e02b800b0859 0x287c0c7c1c70239) (w 0x15c18641918006 0x2ecc45b4057823a 0x540c188ba823b 0x65e09881838192)) (q (w 0x69e385831b10b9 0x69a0e3c135026e 0x65e0c88003032e 0x65c09780030305) (w 0x64400181c70322 0x31c316418393c2 0x4c40ab40c5818a 0x84c0c24157824a))))) (q (q (q (q (w 0x61628380030bce 0x1ebc24d84530689 0x3c4064835b1182 0x179c0b482830196) (w 0x5dc06a80f10a0e 0x3e40c2812501be 0x55c00180650306 0x2f2032c1830006)) (q (w 0x2f6120824303f6 0x32e00581370859 0x32a01dc03b070d 0x3a409d40cb8752) (w 0x2014052884081ab 0x97c3f040a582e6 0x170411d850881d3 0x20940b5884081f3))) (q (q (w 0x2c2a092c125117a 0x82c3a3413b8676 0x55e186830b0502 0x4c409781af12cd) (w 0x36106800c825f 0xc220b5c38f14c1 0x9543a341738ebe 0x85418482f90502)) (q (w 0x2efc162417793b6 0xb1a0c1c193015a 0x60e0c181cf176a 0xae40d880270485) (w 0x9c5e041858506 0x28406a88348323 0xee1b1803a8143 0x3563fc831d0ffd)))) (q (q (q (w 0x64e17d82f50e1d 0x65e19382f51435 0x82c19389db0325 0x34c2124197832e) (w 0x3bc05681fb0296 0x52e0ee8aa70592 0x117c14b811301b1 0xc2c024815d02b6)) (q (w 0x2e098800b061a 0x73c1618185058d 0x13bc0bc4049842a 0x3661ea816102ca) (w 0x281c1ef816302f1 0x11c43a68749134a 0x20dc06cc3d501b2 0x12841a785a50726))) (q (q (w 0x4c608e896c8227 0x56e21580251191 0x17c012829d0179 0x230c23a826a82bb) (w 0xbc15b857301fa 0x20dc05e82e502fe 0x22644608a1f1172 0x9ac33488c281fb)) (q (w 0x232c07e84830592 0x20dc46080bd05ca 0x5fc4008899143e 0x264446640fd9172) (w 0x231433480b71186 0xb9446588c70596 0x16fc15186ae82c7 0x23344c7850307e2)))))))) (q (q (q (q (q (q (q (w 0x27144c88577116e 0x26c01241a7918a 0x962ba84250cf2 0x69c46185e10ae6) (w 0x3940b182c9005e 0x4d445c848310ba 0xa7452f88c71196 0x91412f80ad05ca)) (q (w 0x9040df80bd0426 0x20dc46082430332 0xb2c50f86f31132 0x22ea04dc17f1002) (w 0x9c44e1809b168a 0x15dc33c82410f66 0x3941658a1f118e 0x58e41b817f1002))) (q (q (w 0xe401a80b102d5 0x4242d6812b0c66 0x2a5450387b30216 0x1d343a489c30dc2) (w 0x10cc5a2861f0ea2 0x298201ac16f01ca 0x1a401c80cf0776 0x4242d685a90c66)) (q (w 0x2a543d981670216 0x1d344e186c70dc2 0x1aca01cc16f0ea2 0x11bc1a38033056e) (w 0x140c54e80410072 0x207442e88b70026 0x484099813504d6 0x5bc01a88bb14be)))) (q (q (q (w 0x81c109825f0fc2 0x14bc0b182430482 0xa7446582691192 0x22fc0de81c105ca) (w 0x231444c88b510b6 0x1bcc1a588c30596 0x5fc40080e5143e 0x287c46080bd106e)) (q (w 0x232c17280bc8027 0x287c46080130906 0x4e0bf88011132 0x16f4081897d14fd) (w 0x231410a89f30306 0xe646083890726 0x1d40dc81db02f5 0x2f2020c20b041a))) (q (q (w 0xb1c0d7827900fe 0x84c3588a390592 0x2e740978a7480d3 0x1a40ed81cf0466) (w 0x287c46080410306 0x662058c6b11132 0xcc4187407780ee 0x1061058041020e)) (q (w 0xacc0ed824b0129 0x33e44c8a1f0572 0x40e08a815b0911 0x40c239847d1585) (w 0xc3c40e81250242 0x33c10981b512fe 0x37415982b90082 0x22ec28288b90d62))))) (q (q (q (q (w 0x226450f81cf117a 0x14bc52786148083 0x2bc446284330ec2 0x1f840f082731192) (w 0x8bc08388c712fa 0x28940c186fd0332 0x287c460821300fa 0x133445c86b11132)) (q (w 0x2e72067c0b1103a 0x11fc081829d00ea 0xb140bf880101ca 0x48c06781ad0506) (w 0x104058881d024a 0x76c0ee81cf1186 0x1ac444c8a1f106e 0x22f445d85051172))) (q (q (w 0x5ec03e81b08083 0x1a413c80bd0163 0x1ac416482c71472 0x11b44e8806a80d3) (w 0x10cc23f88c70fc2 0x2e7c400825904ae 0x6140ba81491192 0xabc5b9828504f2)) (q (w 0x22e444c8a1f106e 0x94465406b81ba 0xb9414e85e10ae6 0xbc10a80bd0026) (w 0x374358817b004e 0x230450f889900d2 0x200423f80950596 0x1ac403582c302fe)))) (q (q (q (w 0x226403488bb1172 0x10437f88c1143e 0x9645e8a1f0a0a 0x12e407e815d0849) (w 0x1f8452f80950242 0x5fc04d80bd01be 0x1ac444c88c10586 0x9428188b7117a)) (q (w 0x10606e8a1f0de6 0x1bdc08e806f1789 0x189406f85730fc2 0x5d40178425037e) (w 0x2dcc14282790e8e 0x20dc4608041055e 0x22dc45e86b11132 0x82c37980250a06))) (q (q (w 0x10650f82430426 0x10416481cd0159 0x287c46082430416 0x4c2020c6b11132) (w 0x6bc212805b00f2 0x22dc10a8213046a 0x1b1c0b3405b80ce 0xc3439881210eda)) (q (w 0x60c11e825104a6 0x37c072847f00b6 0xb1c51c817f1002 0x287c41b88c115aa) (w 0x140c45e86b11132 0x10403380251172 0x278c56c81b880b7 0x212034ca1f0416)))))) (q (q (q (q (q (w 0x17845d9406b8506 0x278c42e4085868e 0x9c44c8a1f00d6 0x2ab204dc05b0082) (w 0x2bec2c680cf87e6 0x11fc0078203010a 0x2fc40080df14be 0x8d40d7814901e2)) (q (w 0x9c034809b0426 0x104033805b01ba 0x22f444c8a1f1182 0x9428188b71172) (w 0x27a406786a2801f 0x1f8403b885c8083 0x2f140bf8a3303c6 0x37407281651002))) (q (q (w 0x22f435888371182 0x73c0ed88b71172 0x287c00781dd023a 0x16e01285031132) (w 0x231c1ff80e90081 0x283c4f486a30aea 0x22dc45c88bd00b6 0x77408e88c30392)) (q (w 0x140c44c8a1f001e 0x4dc0c74041804a 0x20040bf8a3310ba 0x22e445e86b108fe) (w 0x287c00781db004a 0x2e7c242405b9132 0x104092810114ea 0x3c0ed81cf00b6)))) (q (q (q (w 0x226450f88bd004a 0x963ba846e801f 0x1063a689a507b9 0xf7c21989410e75) (w 0xa1408e80391192 0x278c08381dd0572 0x2443588899143e 0x13fc45d88b90a02)) (q (w 0x16e40e8123001e 0x5d442e821312fe 0x226450f88371466 0x3c27f88bb0d62) (w 0xb140e8809480d3 0x1ac444c8a1f04f2 0x5e358801680ef 0x20dc460800d00b5))) (q (q (w 0x3600784ff1176 0x5c006803710b9 0x287c0348077173e 0x2262006c6b11132) (w 0x2fc53a40178436 0x2b45ce82c5002e 0x19c03787e10332 0x287c41b88c1001a)) (q (w 0x3c04886b11132 0x232408e87b0801b 0x230405f82870296 0x14043588899143e) (w 0x120c09084ff1176 0x200400788b91196 0x19e45228b76802f 0x17842b985750a5a))))) (q (q (q (q (w 0xb24013802f0026 0xe4c00b885d03b6 0x84c46588c50906 0xa7452f8207042a) (w 0x287c13c8bbf05ca 0x22e404886b11132 0xb2c00784ff1176 0x3d200bc17f1002)) (q (w 0xab408340378322 0x1c8c256405b93c6 0xc3421984010242 0x19c46487e1118e) (w 0x2f456a825104a6 0xe442e81db047a 0x24435888c1006e 0x3c27f88bb1172))) (q (q (w 0x2e7402d8b9f02fe 0x287c44c800d002e 0x3400b8b9d00ea 0xe4c012400d943e) (w 0x19c07288c50906 0x200410a80851196 0x30410182ef017a 0x24441b88c102fe)) (q (w 0x3c27f88bb1172 0x287c00681cf037a 0x10423840179132 0x1f84219840100de) (w 0x3744648085118e 0x26fc0ff825904ae 0x73c00b8149058e 0x24445c88bb001a)))) (q (q (q (w 0x20dc358800f09fe 0x1f82006c899143e 0x62412b88c70802 0xe4c462821501a6) (w 0x226450f83df07ba 0x14ec0448158801f 0x3740b082c702f2 0x1cf450389bd08e2)) (q (w 0x128441b800f0e76 0x73c4df88c90866 0x3e1ea8899143e 0x2ecc04281ff0281) (w 0x23141c980d8802f 0x5c00780670de6 0x22e421984a1106e 0x287c0e789bf1192))) (q (q (w 0x3c4053400f9132 0x8d442e82830582 0x341098a4b00fe 0x73c250800f116e) (w 0xb02012c899143e 0x67c42e828300d6 0x226450f81cf02f6 0x3c45b8025006f)) (q (w 0x19c43074025868e 0xd44b78a690aaa 0x20043a687490906 0x37407888cb08e2) (w 0xb0c160852f0cc6 0x21740a082831186 0x1ec03f82350fc2 0x20dc45a885b117e))))))) (q (q (q (q (q (q (w 0x22644df88c90866 0x8544628213040e 0x1e944bd4039943e 0x198c13988cb0c2a) (w 0xbc29782c70582 0x9641b088c3118e 0x9043218a4b0556 0x109401280390c4a)) (q (w 0xdc1098215118a 0x1284219800f116e 0x73c4df88c9001a 0x3e45c8899143e) (w 0x231c2d68b8112f5 0x4141ba82590712 0xc140d888cb00fe 0xb0433188c30506))) (q (q (w 0x73c46082c7154e 0x287c10982071132 0x26543c088c6804b 0x232c03282590906) (w 0x198c1c488c31556 0x200405784c10cd2 0x4d407880c30586 0x34017885d16e6)) (q (w 0x287c0e789bf1192 0x3c45d88b91132 0x9429788c28073 0x23241a38039154e) (w 0x22ec44c81cf137e 0x9650f8213001e 0x231a01cc00d0d65 0x9641f9838916ce)))) (q (q (q (w 0x17b453c83f1048a 0x10650f800d00fe 0x10442e81350615 0x287c1098207057a) (w 0x226433188cb1186 0x4140fe80328083 0xb0414181b100fe 0x230c29780390082)) (q (w 0x22ec4648025175a 0x26fc21288c5001e 0x287c1098899039e 0xa0c18282d2804b) (w 0x1bc20084628067 0x20043f088c70906 0x17b407981bf04b2 0x226450f8837004e))) (q (q (w 0x10606e88b71172 0x16e09a80c314a5 0x232c02d804110b9 0xcc16182c10cc6) (w 0x84c01288b7002e 0x287c0e789bf001a 0x9600788bb1132 0x10650f81911131)) (q (w 0x217409b80510485 0x26fc006806b0082 0x9400788bb039e 0xc42020ca1f1132) (w 0x19c4bd87e107ea 0x90c465852f04ae 0x2a9c33188c3047a 0x22dc00b8041058e))))) (q (q (q (q (w 0x940c48037118e 0x73c4df88c9118a 0x5e45c8899143e 0x16dc1d6853b0091) (w 0x1e542fa85bf13e6 0x1f8420083dd13fe 0x95c46388b7010a 0xdc033824503fe)) (q (w 0x85437980d30312 0x73c00788bb002e 0x2262007c899143e 0x287c00bc005031e) (w 0x1409b8056804b 0x13450c88c2806f 0x22ec21980250226 0x3444c88b9006e))) (q (q (w 0x964648a1f0426 0x2b411e814d0485 0x2a0a01bc2130572 0xdc187804d008a) (w 0x22644608025118a 0x9650f8213001e 0x12b201bc4331171 0xe4c01b86150922)) (q (w 0x22ec2de88c50a5e 0x230c090813700aa 0xc241398aa714fe 0x287c10988c9004a) (w 0x287c002818f1132 0x3444c89e11132 0x181409c834a804b 0x21740ee801b017e)))) (q (q (q (w 0x44a00dc05f137e 0x22e446280378866 0x230c020ca7f02b2 0xf5444c8a1f03ba) (w 0x11646484a1004a 0x109401b8bad1185 0x9c01786f3118a 0x1264648899143e)) (q (w 0x230c01b81871189 0x2dcc05f82c30cd2 0x11445c804910ba 0x226450f801b1192) (w 0x199c0224037804a 0xdc44c82c1058a 0xa1402088c8808b 0xdc55388c3008a))) (q (q (w 0xf5444c8a1f0942 0x1644664037804a 0x28d42008311118a 0x8bc3f088c70b6e) (w 0x19c03c824504a6 0x22e45cf8243047a 0x9e414180ad0362 0x230416382c10cc6)) (q (w 0x29fc4618025001e 0x10644c8a1f154e 0x76c42e8135031d 0xdc45d80250082) (w 0x25da020c899143e 0x10644c80410cce 0x11609a813900b5 0x9c37980330321)))))) (q (q (q (q (q (w 0xf54022885d03b6 0xce50f8899001a 0x1f841f9806f01c1 0x15d42df825f0c02) (w 0x25ec2aa85a9118e 0x1d344d2896f152a 0x81c297848308de 0x17b4461811d1196)) (q (w 0xb0c33486630322 0x1bcc40088c50066 0x21740ed802701e6 0x6c46488b9008a) (w 0xdc45d804101ba 0x287c41b83d5004a 0x22f2012c00d1132 0x9c40b784150a1e))) (q (q (w 0x231a019c3f30fc2 0x1e540198419169a 0x1e3452184831346 0x14bc33185ad1196) (w 0x2b41c488c30586 0x2eb41f98801048a 0x17b4103820b07e2 0x1fc0178a7901e6)) (q (w 0x20dc46081db02f6 0x9445b800f001a 0x109446288b91192 0x43c50f88990036) (w 0x1ac0c8885c8037 0x226450f801b042a 0x90c15f80388037 0x287c00d821300fa)))) (q (q (q (w 0x6e01288b71132 0x3418482bb0d65 0x22dc03e82431132 0xce0128a1f0426) (w 0xb140ed82830359 0xaec0bd4037858e 0x22dc18482830362 0x6c0198037004a)) (q (w 0x2a4a020c899143e 0xfbc4d989bb087a 0xe242ad83471496 0x6b403286b7117a) (w 0xb040e481db0472 0x82c46280ad0a5e 0x23240208207042a 0xdc33186671196))) (q (q (w 0x6c55388c30066 0x23040078025116e 0x3e0068899143e 0x42423680cd07c9) (w 0x1efc3d986e11386 0xc446385770cf2 0x4d452f8b9d0406 0x1f8401a816f1176)) (q (w 0x22d442d88bf00f6 0x20dc07280ef0596 0x200433188cb0906 0x4c11a820702fe) (w 0x14bc00782b51172 0x230c50f8215118a 0x226433388c90cd2 0x25bc55086088037))))) (q (q (q (q (w 0x118c463874d07e6 0x22dc08e89c508de 0x2314297801b004b 0xb2c50f8215046a) (w 0x39433388c91186 0x198c4658483106e 0x4c033817f1002 0x226415a86691172)) (q (w 0x19445e401b801e 0x19a400680070036 0x226433181171196 0x1e50f800f02fe) (w 0x1c42e807f0049 0x85411a88c50a5e 0x4c2418067022e 0x22e446588c901ca))) (q (q (w 0x198c33382b51186 0x226450f88370cd2 0x3c0bf88010596 0xe2003c00d0d66) (w 0x1c44c800f0562 0x287c0268016800f 0xfc121400d800e 0x84c007800d1132)) (q (w 0xe2003ca1f000e 0x22640078007056e 0x3624f847a800f 0x286a007c3c3075d) (w 0x5c445e4013977e 0x324003401781be 0x6e0ce832c800f 0x28344ce8055001d)))) (q (q (q (w 0x2c5c120400f827e 0x6e133801a804b 0x81c1058b77111d 0x2a5414280910612) (w 0x27aa018c52d0eb2 0x223a019c007013a 0xc24264820b0a12 0xc401985f90d5a)) (q (w 0xa1418581210122 0xc2410588848063 0x46201ac28509fe 0xc2c01a8031018a) (w 0xc627f86b1050a 0x17e403a815f1469 0x1ac418580bf058a 0xd404e8006806b))) (q (q (w 0xc2c35880bf058a 0x17e402186ac806b 0x13fc01a803313da 0x26e2019c30b0062) (w 0x14a01ac4f5032a 0x177c03840378252 0x1464280859b0076 0x10944ee896b0a36)) (q (w 0x8bc19382ad0d62 0x1ab40d28217033a 0xd427f80370a2e 0xc9c10b80d71422) (w 0x145c356822f034a 0xc427f8035006e 0x75415240318066 0xdc23b82f10e8e))))))))) (q (q (q (q (q (q (q (w 0xdca019c9db139a 0xa3c049403985ce 0x2b4108817305c2 0x1754018403b93b6) (w 0x145c356803b0382 0x18c27f86b10066 0xbc40c040338072 0x65401a8153006e)) (q (w 0x13fc28080390066 0x5dc50d403380c6 0x1aac50682151602 0x28404688aa806b) (w 0x66c037881b006a 0x2ec0b48517032a 0xcc07b87df00e6 0x5418e84ff01c6))) (q (q (w 0x36c19340338122 0xd626986b10072 0xcc011809d1242 0xfe40ff85e28067) (w 0x1aac126826f0366 0x145c28c819d0ac2 0x21dc193832904f6 0x277c03184ff0d62)) (q (w 0xde019889714fa 0xc4068800f13b9 0x277c01b81c10376 0x13fc2808033112e) (w 0x1b4199400f80c6 0xe5450389a506a6 0x26437686f10716 0x10040378167172a)))) (q (q (q (w 0x20643ee812309a2 0x5a43dc819d01ca 0xc9c19487fd048a 0x27404880151422) (w 0x221400780010d26 0x18c448888309fe 0x202018c8531112 0x54451681cf009e)) (q (w 0x27428082550036 0xc400780010d26 0x1a4c04e81268037 0xd2019c00f0002) (w 0x9a40864037838a 0x153c518812301f2 0xdac11084d100c2 0x6a400481430422))) (q (q (w 0x134c00d8033006e 0x1a4c000809d0062 0x540488063001e 0x627f85010d62) (w 0x26105824f05f1 0x3e44f831d1079 0x5ea00dc19b0039 0x193c369403183be)) (q (w 0x51c51a40338382 0x12cc06384428077 0x7ec124403f88aa 0x2d12020c32b0652) (w 0x10e23f850f13a2 0x25c28786d50ecd 0x1264c986d2808b 0xab405684d3000d))))) (q (q (q (q (w 0x13e0e7891b0612 0x8cc04786d1000d 0x73c48d804f0416 0x7e136801e809f) (w 0x14613c8875000d 0xa02ac003000d 0x15e13e82c90d62 0x21d401c80090e1d)) (q (w 0x1c02b828304f2 0x11a027c04f1236 0x20a023c1490012 0xb9c0034057816e) (w 0xb8400340598352 0x13c15781b700b2 0x90c026818480b3 0x13c184830d0572))) (q (q (w 0x1c94078809480b7 0x13e0278213004e 0x14202ac6b100a9 0x90402a82c30506) (w 0x16c02780591236 0x1c9400f8006809f 0x164109804f03b6 0x2ca41e3401f80b6)) (q (w 0x6f40e78046809f 0x11e3f580090e26 0x134a01bc2e1006d 0x954023405181da) (w 0x11e01b80510156 0x18841a58b2f0d51 0x5202ac6650c2e 0x198c0274059863a)))) (q (q (q (w 0x8f41298746809f 0x1a02dc2790312 0xa415c8279004a 0xabc3318a31062e) (w 0x6840a786ac8053 0x6ac193832904fe 0x450f405f80c6 0x17419640618052)) (q (w 0x201400b884080cb 0x5a4052806501be 0x27a40318890802f 0x1ff4441847f143e) (w 0xa406e888d110e 0x198c5188061002e 0x19618b82af01e6 0x224402e8b110085))) (q (q (w 0x140c0318327110a 0x224c4418881143e 0xa1403288870ffa 0x18400b802901ba) (w 0xc5c07986631462 0x17402f4043855e 0x287c00c805f864e 0xdac2c486631462)) (q (w 0x10c5d685710b22 0x9e4331802900c2 0xbc07982b9055e 0x16a014cb69062e) (w 0x18c00340438426 0x18624980f480b7 0x198c51880430151 0x10e15c8029055e)))))) (q (q (q (q (q (w 0xa4002828301e9 0x7e413f86be80cb 0x444347857503fe 0x5b4094824500ba) (w 0x22444408833064e 0x72c44380191032 0x9e41418a1105fa 0xabc3318a310086)) (q (w 0x2a032c00700ca 0x28ec487400b89f2 0x198c4fe40698346 0x72c03280430032) (w 0xabc14186631462 0x6c359404384f2 0x28c4124897f0342 0x6e19483270cc6))) (q (q (w 0x83c030800b0341 0x6c0dd81ff087e 0xc9c3318a31000a 0x284407a400b8652) (w 0x10c193805d0016 0x1413c82830396 0xabc3318a310052 0x13a005c007000b)) (q (w 0x51200dc2ef0b2a 0xbbc00d82c70056 0x9e414286630e8e 0x144130400b8016) (w 0x220c26480b28037 0x26ac52786ab110a 0x1ecc31785031386 0x255c33c87b71102)))) (q (q (q (w 0x2234245852f0aee 0x21fc3fe8891111e 0x225444388531126 0x10940b4896b003a) (w 0xec19a85bf00a6 0xa8416582ad05d6 0x1440dd82730d62 0x6ec02f828500c6)) (q (w 0x6c028801d0386 0x224418a888c8037 0xbc37b8571112a 0x74358862f16e6) (w 0x220c1ab895a8053 0x13244438893110a 0x16fc4c180290d56 0x68410f808303ca))) (q (q (w 0x7fc02e80dd000a 0xc9c13d824503e6 0x79c00e80170652 0x276c3a3803905ce) (w 0x6c13c82850d62 0x15dc0088b1e800b 0x2ac07f840b122e 0x152448f810d1212)) (q (w 0xd412d8255003e 0x6c13c82850032 0xc9c1948169000a 0x79c12e876a8023) (w 0x6c13c83270022 0x14bc16e89188023 0x19dc3d98a4f0c22 0x15ac245891710ee))))) (q (q (q (q (w 0x47c01e854b0a9a 0x2e41b580a31656 0xab417482e70e8e 0x9cc35880110596) (w 0x1400d8279050a 0xbac5be800a8023 0x6c00280110cda 0x73c0f640058d62)) (q (w 0x1584511400b806e 0x744005801193da 0x9f45be89eb058a 0x14358866d05d6) (w 0x1ac400882c4802f 0x27ac005800503a2 0x2e00286b10586 0x2c445809f064d))) (q (q (w 0x2512005c0050d62 0x2d4413401184ba 0x246c5e3804702fa 0x21dc15589170022) (w 0x9a4354811f1242 0x153448f8909100e 0x15242a781c30a96 0xb8417482cb002e)) (q (w 0x1ab2008c00b05ce 0x225424586a90d76 0x5a444387fd04c2 0x21dc184822d0082) (w 0xba4170801101d6 0x1400b800b0596 0x7d452f808e800b 0x1ac433180028017)))) (q (q (q (w 0x216200bc6b30023 0x53c045401980fa 0x6e184830d025a 0x64c05b81f50601) (w 0x8cc10a832702fe 0x6c2de86d2803b 0xbe443a82990822 0x18c00e830915b2)) (q (w 0x7600380230012 0x5ec1218ad90031 0xfb429883c88033 0xf142be401f928e) (w 0xc2c00f82a30d5a 0x1b4c1208b170532 0x59a00fc009042a 0x2840908abf12b2))) (q (q (w 0x20c3058a0914e6 0x64c05b87ff1162 0x216419382cb02fe 0x7c033807f046a) (w 0x84c10a86d30c5e 0x18c359801d0032 0x2407b8169114e 0xc7443d80070046)) (q (w 0x1ffc04388b08033 0xc9c165817f0326 0x229c03d82350fbe 0x25ac1978b42803b) (w 0x1f7c21288b1139e 0x96c12a81ef0066 0x229c1208025048a 0x2e3a00fc8a30d62))))))) (q (q (q (q (q (w 0x8cc19381f5053a 0x124317801d003e 0x5a4031849d042a 0x1c011800901ee) (w 0x12c458401d9146 0x13240a78ab713f6 0x4841928b01115e 0xbe443a8281025a)) (q (w 0x74184830d15b2 0x140c45188a1113e 0x5a400c86b10122 0x8c453889d01ee) (w 0x54003831d10f6 0x1c04880048033 0x6400886b30032 0x70450d4011800e))) (q (q (w 0x7600280028033 0x4200fc05b0939 0x140c065402580e6 0xfc02a86288053) (w 0xae18586ab027a 0xe00e80010005 0x1aca00ec9db0401 0xe00186630002)) (q (w 0xe0018005002d 0x2c4121400593be 0x60008006802f 0x42017c2170619) (w 0x6c273403387aa 0xc10a83cf1436 0xb401386f28037 0x158c19d800c804f)))) (q (q (q (w 0x253c55f80e6801b 0x5a416581670dde 0x18bc09080670656 0x3c5bd805b0da6) (w 0xc9c4ed80090326 0x35400a80030142 0x4451402d8006 0x186c20086b312c2)) (q (w 0xc36988ad0c5e 0xcac0b483270596 0xe7c45887df00b6 0x3c4ed8193063a) (w 0xa4c00a8003064e 0x55c4c38155031a 0x2dec11c802d0616 0x276c00482f90426))) (q (q (w 0x1924015400f8006 0x2c0fa8305003a 0x3c120400b93b6 0xc9c00482f90016) (w 0x1f7c037889c8017 0x244ec800a801f 0x2f3a004c3270d26 0x93c00e87c70c92)) (q (w 0x26004825d04aa 0xfac4fe813b0851 0x8dc20885670052 0x85401880170362) (w 0x4282400b94fe 0x2b2409b84110d66 0x8541848639009a 0xa65b687de802f))))) (q (q (q (q (w 0x28f4239801f00b2 0x212c5b688408057 0x46c239802b0fb2 0x8401784e50342) (w 0x6c401381df0de6 0x29fc2d7800b002e 0xc2456c82970036 0x174c31c8215029e)) (q (w 0x1aa435586d30b7e 0x96c12280090006 0x74273832502d2 0xb7a005c25d04aa) (w 0x7c40228b6d044a 0x22c43ef800f174e 0x2f740fc8857114a 0x54008801f00b2))) (q (q (w 0x273a00bc003063e 0x3ec00b801b80b2 0x53c0b480030342 0xa45ee40178992) (w 0x16fc00d801f00b2 0xc03480170d5a 0x5a4145825b048a 0xc2c327862f09ce)) (q (w 0x74005825d0532 0x3c046401784aa 0x5401284a30176 0x8ac008805906f6) (w 0x6540cd800d0142 0x96c00180170002 0x62c12e84e702d2 0x74005864f0ca6)))) (q (q (w 0x15a000c03304aa 0x65c009821500b6 0x2400083270006 0x410580188003) (w 0x1c00280030012 0x380030046 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h23 h31 h55 h59 h61 h79 h93 h94 h95 h97 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3925,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1010 82),Z2021,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z348 u79 79),(R Z4022 u23 23),(R Z348 u79 79),(R Z348 u79 79)⟩,(R u93 Z1268 93),Z2231,Z3111⟩,⟨⟨Z580,Z4129,Z580,Z580⟩,Z1444,(R u127 Z2416 127),Z3500⟩,⟨Z792,(R u98 Z1839 98),Z2664,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3950 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1087 18),Z2056,Z2953⟩,⟨⟨Z388,Z4040,Z388,Z388⟩,Z1341,Z2276,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R u31 Z1611 31),Z2479,Z3620⟩,⟨(R Z825 u79 79),Z1880,Z2697,Z3832⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3972 u79 79),(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2109,Z2992⟩,⟨⟨(R u65 Z446 65),Z4072,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1388 u95 95),(R Z2325 u125 125),Z3327⟩,⟨Z681,(R u98 Z1740 98),(R u34 (R u18 Z2551 18) 34),Z3686⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z2755,Z3866⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z3996 u107 107),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1222,(R u98 Z2160 98),(R u127 Z3049 127)⟩,⟨⟨Z517,Z4110,Z517,Z517⟩,Z1421,Z2356,Z3439⟩,⟨(R u31 Z736 31),(R (R Z1796 u97 97) u107 107),Z2629,Z3758⟩,⟨Z963,Z1986,Z2800,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1044 u23 23) u29 29),Z2030,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z359,(R Z4026 u23 23),Z359,Z359⟩,Z1285,Z2240,(R Z3118 u128 128)⟩,⟨⟨Z588,Z4134,Z588,Z588⟩,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3528⟩,⟨Z796,Z1852,Z2678,Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2063,(R Z2961 u125 125)⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,(R u31 Z1347 31),(R (R Z2299 u47 47) u61 61),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z631,Z4156,Z631,Z631⟩,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2486 u128 128),Z3639⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R (R Z2722 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3976 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1201,(R u34 Z2119 34),Z2998⟩,⟨⟨(R u65 Z452 65),Z4076,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1393 u95 95),Z2329,Z3341⟩,⟨Z694,Z1751,(R u98 (R u82 Z2577 82) 98),Z3718⟩,⟨Z917,(R u98 Z1942 98),Z2768,Z3875⟩⟩,⟨⟨⟨Z302,Z4002,Z302,Z302⟩,Z1226,Z2172,(R u127 Z3062 127)⟩,⟨⟨Z522,(R Z4115 u107 107),Z522,Z522⟩,Z1426,Z2363,Z3458⟩,⟨Z777,(R u34 Z1802 34),(R Z2641 u119 119),Z3762⟩,⟨Z970,(R Z2005 u119 119),Z2805,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3938,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1059,Z2042,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z369,(R Z4030 u23 23),Z369,Z369⟩,(R u18 Z1303 18),Z2262,(R Z3123 u128 128)⟩,⟨⟨Z598,Z4138,Z598,Z598⟩,Z1516,(R Z2461 u64 64),Z3559⟩,⟨Z817,Z1862,Z2682,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3962 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1126 u94 94),Z2074,Z2966⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1371,Z2306,(R u127 Z3258 127)⟩,⟨⟨(R u93 Z652 93),Z4160,(R u93 Z652 93),(R u93 Z652 93)⟩,(R u34 (R u1 Z1666 1) 34),Z2511,Z3661⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),Z2733,Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3980 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1211,(R u34 Z2134 34),Z3007⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,Z1402,Z2339,Z3385⟩,⟨Z704,Z1764,Z2594,Z3724⟩,⟨Z949,(R u98 Z1950 98),Z2783,Z3879⟩⟩,⟨⟨⟨Z315,Z4009,Z315,Z315⟩,Z1234,(R (R Z2196 u47 47) u59 59),Z3086⟩,⟨⟨Z541,(R Z4120 u107 107),Z541,Z541⟩,Z1430,Z2369,Z3464⟩,⟨Z783,(R u34 Z1813 34),(R Z2645 u119 119),Z3773⟩,⟨(R u18 Z985 18),(R Z2010 u119 119),(R (R Z2880 u55 55) u64 64),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3943 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1069 93),Z2047,Z2941⟩,⟨⟨Z378,Z4035,Z378,Z378⟩,(R u82 Z1323 82),Z2269,Z3196⟩,⟨⟨Z614,Z4144,Z614,Z614⟩,(R u63 (R u31 Z1560 31) 63),Z2468,Z3602⟩,⟨Z821,Z1872,Z2693,Z3828⟩⟩,⟨⟨⟨Z159,(R Z3967 u79 79),Z159,Z159⟩,Z1167,Z2089,Z2977⟩,⟨⟨(R u65 Z437 65),(R Z4068 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1381,Z2315,Z3319⟩,⟨⟨(R Z666 u79 79),Z4164,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u34 (R Z1729 u2 2) 34),(R Z2537 u97 97),Z3680⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),(R (R Z2750 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z249,Z3984,Z249,Z249⟩,Z1215,(R u98 Z2152 98),Z3015⟩,⟨⟨(R Z509 u66 66),Z4105,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1412,Z2345,Z3399⟩,⟨(R Z720 u94 94),Z1779,(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨Z953,(R (R Z1979 u47 47) u55 55),Z2793,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z332,Z4016,Z332,Z332⟩,(R u93 Z1262 93),Z2227,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4124,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1437,Z2375,Z3491⟩,⟨Z787,(R u98 Z1828 98),Z2653,Z3787⟩,⟨(R u82 Z1000 82),Z2016,Z2897,(R Z3919 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3929 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z2025,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z353,(R (R Z4023 u23 23) u107 107),Z353,Z353⟩,(R u93 Z1273 93),Z2233,Z3112⟩,⟨⟨Z581,Z4130,Z581,Z581⟩,Z1446,(R u127 Z2422 127),Z3505⟩,⟨Z793,(R u98 Z1840 98),Z2665,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),Z2057,Z2954⟩,⟨⟨Z395,Z4041,Z395,Z395⟩,(R u31 Z1342 31),Z2281,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,(R Z1632 u64 64),(R Z2482 u128 128),Z3632⟩,⟨(R Z827 u79 79),Z1881,Z2699,Z3833⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3973 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2112 u97 97) u107 107),Z2994⟩,⟨⟨(R u65 Z447 65),Z4073,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1389 u95 95),(R Z2326 u125 125),Z3328⟩,⟨Z687,(R u98 Z1742 98),(R u34 (R u18 Z2557 18) 34),Z3688⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z2757,Z3868⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3997,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1223,(R u98 Z2161 98),(R u127 Z3051 127)⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,Z1423,Z2357,Z3445⟩,⟨(R u31 Z738 31),(R (R Z1798 u97 97) u107 107),Z2630,Z3759⟩,⟨Z964,Z1988,Z2801,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1051 93),Z2031,Z2912⟩,⟨⟨Z361,(R Z4027 u23 23),Z361,Z361⟩,Z1288,Z2242,(R Z3119 u128 128)⟩,⟨⟨Z590,Z4135,Z590,Z590⟩,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3534⟩,⟨Z797,Z1854,Z2679,Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),Z2064,(R Z2963 u125 125)⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,(R u31 Z1352 31),(R (R Z2300 u47 47) u61 61),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z633,Z4157,Z633,Z633⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2487 u128 128),Z3641⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3977 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1202,(R u34 Z2126 34),Z3001⟩,⟨⟨Z455,Z4077,Z455,Z455⟩,Z1394,Z2332,Z3342⟩,⟨Z695,Z1752,(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨Z925,(R u98 Z1943 98),Z2776,Z3876⟩⟩,⟨⟨⟨Z304,Z4004,Z304,Z304⟩,Z1227,(R (R Z2191 u47 47) u59 59),(R Z3068 u107 107)⟩,⟨⟨Z525,(R Z4117 u107 107),Z525,Z525⟩,Z1427,Z2365,Z3460⟩,⟨Z780,(R u34 Z1803 34),(R Z2642 u119 119),Z3763⟩,⟨(R u18 Z971 18),(R Z2007 u119 119),Z2859,Z3911⟩⟩⟩,⟨⟨⟨⟨Z88,Z3939,Z88,Z88⟩,(R u93 Z1063 93),Z2043,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z374,(R Z4031 u23 23),Z374,Z374⟩,(R u18 Z1306 18),Z2265,Z3177⟩,⟨⟨Z604,Z4139,Z604,Z604⟩,Z1519,Z2462,Z3560⟩,⟨Z818,Z1866,Z2690,Z3823⟩⟩,⟨⟨⟨Z139,(R (R Z3963 u23 23) u79 79),Z139,Z139⟩,Z1156,Z2076,Z2968⟩,⟨⟨(R u1 Z417 1),Z4049,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1375,Z2309,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u93 Z654 93),Z4161,(R u93 Z654 93),(R u93 Z654 93)⟩,(R u34 (R u1 Z1668 1) 34),Z2512,Z3665⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),Z2736,Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3981 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,(R u98 Z2145 98),Z3010⟩,⟨⟨Z472,Z4095,Z472,Z472⟩,Z1404,Z2341,Z3392⟩,⟨Z706,Z1765,Z2597,Z3733⟩,⟨Z950,Z1955,Z2787,Z3881⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4010,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1235,Z2223,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z546,(R Z4121 u107 107),Z546,Z546⟩,Z1432,Z2370,Z3467⟩,⟨Z784,(R u34 Z1815 34),(R Z2646 u119 119),Z3774⟩,⟨(R u82 Z997 82),Z2011,(R (R Z2881 u55 55) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3944,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,Z2051,Z2942⟩,⟨⟨Z379,Z4036,Z379,Z379⟩,(R u82 Z1328 82),(R Z2270 u107 107),Z3197⟩,⟨⟨Z615,Z4146,Z615,Z615⟩,(R u63 (R u31 Z1563 31) 63),Z2470,Z3613⟩,⟨Z822,Z1874,Z2694,Z3829⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3969 u79 79),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1176 u95 95),Z2096,Z2978⟩,⟨⟨(R u65 Z440 65),Z4069,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1382,Z2317,Z3321⟩,⟨⟨Z671,Z4165,Z671,Z671⟩,(R u98 Z1735 98),(R Z2538 u97 97),Z3682⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R Z2751 u125 125),Z3862⟩⟩,⟨⟨⟨Z261,Z3987,Z261,Z261⟩,Z1216,(R u98 Z2154 98),Z3016⟩,⟨⟨(R Z510 u66 66),Z4107,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1413,Z2348,Z3432⟩,⟨(R Z721 u94 94),Z1782,(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨Z960,(R (R Z1982 u47 47) u55 55),Z2794,Z3899⟩⟩,⟨⟨⟨Z336,(R Z4017 u23 23),Z336,Z336⟩,Z1264,Z2228,Z3100⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,Z1438,Z2377,Z3493⟩,⟨Z788,(R u98 Z1829 98),Z2654,Z3789⟩,⟨(R u82 Z1007 82),Z2017,Z2898,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3931,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z2027,(R Z2908 u119 119)⟩,⟨⟨Z356,(R Z4024 u23 23),Z356,Z356⟩,(R u93 Z1274 93),Z2235,Z3113⟩,⟨⟨Z586,Z4131,Z586,Z586⟩,(R u93 Z1490 93),(R (R Z2430 u79 79) u107 107),Z3517⟩,⟨Z794,(R u98 Z1841 98),Z2666,Z3801⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1095 18),Z2059,(R Z2959 u125 125)⟩,⟨⟨Z398,Z4042,Z398,Z398⟩,Z1344,Z2294,Z3220⟩,⟨⟨Z625,Z4154,Z625,Z625⟩,Z1649,(R Z2484 u128 128),Z3635⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z2700,Z3835⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3974 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R (R Z2114 u97 97) u107 107),Z2995⟩,⟨⟨(R u65 Z449 65),Z4074,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1390 u95 95),(R Z2327 u125 125),Z3335⟩,⟨Z690,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z2762,Z3873⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3998,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1224,(R u98 Z2163 98),(R u127 Z3055 127)⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,Z1424,Z2358,Z3446⟩,⟨(R u31 Z741 31),Z1799,Z2635,Z3760⟩,⟨Z966,Z1995,Z2802,(R Z3907 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3936,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1057 93),Z2039,Z2920⟩,⟨⟨Z365,(R Z4028 u23 23),Z365,Z365⟩,(R u18 Z1297 18),Z2243,(R Z3120 u128 128)⟩,⟨⟨Z591,Z4136,Z591,Z591⟩,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3546⟩,⟨Z814,Z1855,Z2680,Z3808⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2065,(R Z2964 u125 125)⟩,⟨⟨Z405,Z4046,Z405,Z405⟩,Z1369,(R (R Z2302 u47 47) u61 61),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z644 u29 29),Z4158,(R Z644 u29 29),(R Z644 u29 29)⟩,(R (R Z1657 u95 95) u128 128),Z2488,Z3642⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R (R Z2726 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3978 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1203 u23 23),(R u34 Z2128 34),Z3003⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,Z1397,Z2333,Z3343⟩,⟨Z697,Z1754,(R u98 (R u82 Z2586 82) 98),Z3721⟩,⟨(R Z938 u23 23),(R u98 Z1948 98),Z2781,Z3877⟩⟩,⟨⟨⟨Z307,Z4006,Z307,Z307⟩,Z1228,(R (R Z2193 u47 47) u59 59),Z3071⟩,⟨⟨Z530,(R Z4118 u107 107),Z530,Z530⟩,Z1428,Z2367,Z3462⟩,⟨Z781,(R u34 Z1810 34),(R Z2643 u119 119),Z3764⟩,⟨(R u18 Z981 18),(R Z2008 u119 119),Z2872,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3940 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1064 93),Z2045,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z375,(R Z4032 u23 23),Z375,Z375⟩,(R u82 Z1316 82),Z2266,Z3194⟩,⟨⟨Z610,Z4140,Z610,Z610⟩,Z1520,Z2463,Z3582⟩,⟨Z819,Z1867,Z2691,Z3826⟩⟩,⟨⟨⟨Z146,(R Z3964 u79 79),Z146,Z146⟩,Z1158,Z2077,Z2969⟩,⟨⟨(R u1 Z421 1),Z4065,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1376,Z2311,Z3317⟩,⟨⟨(R u93 Z663 93),Z4162,(R u93 Z663 93),(R u93 Z663 93)⟩,(R u34 (R u1 Z1669 1) 34),Z2513,Z3670⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1904 u97 97),(R (R Z2747 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3982 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1213,(R u98 Z2148 98),Z3012⟩,⟨⟨Z486,(R Z4103 u107 107),Z486,Z486⟩,Z1407,Z2342,Z3395⟩,⟨(R Z718 u94 94),Z1769,(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨Z951,Z1958,Z2788,Z3895⟩⟩,⟨⟨⟨(R Z326 u23 23),Z4012,(R Z326 u23 23),(R Z326 u23 23)⟩,Z1251,Z2224,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4122 u107 107),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1433,Z2371,Z3488⟩,⟨Z785,(R u98 Z1826 98),Z2647,Z3784⟩,⟨(R u82 Z998 82),Z2013,(R (R Z2883 u55 55) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3946,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,Z2053,Z2947⟩,⟨⟨Z382,Z4038,Z382,Z382⟩,(R u82 Z1329 82),(R Z2271 u107 107),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z616,Z4148,Z616,Z616⟩,(R u63 (R u31 Z1572 31) 63),Z2474,Z3614⟩,⟨Z823,Z1875,Z2695,Z3830⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3970 u79 79) u107 107),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2097,Z2989⟩,⟨⟨(R u65 Z441 65),Z4070,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1383,Z2320,Z3323⟩,⟨⟨Z674,Z4166,Z674,Z674⟩,(R u98 Z1736 98),(R Z2539 u97 97),Z3683⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R (R Z2752 u119 119) u125 125),Z3863⟩⟩,⟨⟨⟨Z262,Z3988,Z262,Z262⟩,Z1217,(R u98 Z2157 98),Z3017⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,Z1414,Z2349,Z3434⟩,⟨(R Z722 u94 94),Z1791,Z2624,Z3745⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),Z2795,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z342,(R Z4019 u23 23),Z342,Z342⟩,Z1265,Z2229,Z3105⟩,⟨⟨Z571,Z4126,Z571,Z571⟩,Z1439,Z2380,Z3495⟩,⟨Z790,(R u98 Z1836 98),Z2655,Z3791⟩,⟨(R u82 Z1008 82),Z2019,Z2901,(R Z3922 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z2028,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z357,(R Z4025 u23 23),Z357,Z357⟩,(R u93 Z1280 93),Z2239,Z3117⟩,⟨⟨Z587,Z4132,Z587,Z587⟩,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2435,Z3524⟩,⟨Z795,Z1850,Z2671,Z3803⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1100,Z2060,(R Z2960 u125 125)⟩,⟨⟨Z399,Z4043,Z399,Z399⟩,(R u31 Z1346 31),(R (R Z2297 u47 47) u61 61),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z627,Z4155,Z627,Z627⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2485 u128 128),Z3637⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3975 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1198,Z2117,Z2997⟩,⟨⟨(R u65 Z450 65),Z4075,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1392 u95 95),(R Z2328 u125 125),Z3339⟩,⟨Z691,Z1746,(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),Z2767,Z3874⟩⟩,⟨⟨⟨Z300,Z4000,Z300,Z300⟩,Z1225,Z2166,(R u127 Z3057 127)⟩,⟨⟨Z521,Z4113,Z521,Z521⟩,Z1425,Z2361,Z3456⟩,⟨(R Z746 u47 47),(R u34 Z1801 34),Z2636,Z3761⟩,⟨Z967,Z2002,Z2804,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1058 93),Z2040,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z366,(R Z4029 u23 23),Z366,Z366⟩,(R u18 Z1299 18),Z2261,(R Z3122 u128 128)⟩,⟨⟨Z592,Z4137,Z592,Z592⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3553⟩,⟨Z815,Z1860,Z2681,Z3809⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3961 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),Z2067,Z2965⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,Z1370,Z2303,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨(R u93 Z650 93),Z4159,(R u93 Z650 93),(R u93 Z650 93)⟩,(R u34 (R u1 Z1663 1) 34),Z2499,Z3651⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),Z2732,Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3979 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1210,(R u34 Z2131 34),Z3004⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,Z1401,Z2337,Z3384⟩,⟨Z701,Z1763,(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨Z948,(R u98 Z1949 98),Z2782,Z3878⟩⟩,⟨⟨⟨Z309,Z4008,Z309,Z309⟩,Z1231,(R (R Z2195 u47 47) u59 59),Z3085⟩,⟨⟨Z531,(R Z4119 u107 107),Z531,Z531⟩,Z1429,Z2368,Z3463⟩,⟨Z782,(R u34 Z1811 34),Z2644,Z3765⟩,⟨(R u18 Z983 18),(R Z2009 u119 119),Z2878,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3942,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,Z2046,Z2940⟩,⟨⟨Z377,(R Z4033 u23 23),Z377,Z377⟩,(R u82 Z1322 82),Z2268,Z3195⟩,⟨⟨Z611,Z4142,Z611,Z611⟩,(R Z1521 u29 29),Z2465,Z3601⟩,⟨Z820,Z1868,Z2692,Z3827⟩⟩,⟨⟨⟨Z158,(R Z3966 u79 79),Z158,Z158⟩,Z1161,Z2080,Z2972⟩,⟨⟨(R u1 Z426 1),Z4067,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1377,Z2313,Z3318⟩,⟨⟨(R u93 Z664 93),Z4163,(R u93 Z664 93),(R u93 Z664 93)⟩,(R u34 Z1719 34),Z2525,Z3675⟩,⟨(R u82 Z901 82),Z1905,(R (R Z2748 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3983,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1214,(R u98 Z2151 98),Z3013⟩,⟨⟨(R Z507 u66 66),Z4104,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1410,Z2343,Z3397⟩,⟨Z719,Z1778,(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨Z952,Z1971,Z2789,Z3896⟩⟩,⟨⟨⟨Z329,Z4014,Z329,Z329⟩,(R Z1256 u29 29),Z2226,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4123 u107 107),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1436,Z2374,Z3489⟩,⟨Z786,(R u98 Z1827 98),Z2652,Z3786⟩,⟨(R u82 Z999 82),Z2014,(R (R Z2884 u55 55) u64 64),Z3917⟩⟩⟩,⟨⟨⟨⟨Z113,Z3949,Z113,Z113⟩,(R u18 Z1077 18),Z2054,Z2948⟩,⟨⟨Z387,(R Z4039 u107 107),Z387,Z387⟩,(R Z1337 u94 94),(R Z2273 u107 107),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z617,Z4150,Z617,Z617⟩,Z1606,Z2476,Z3619⟩,⟨(R Z824 u79 79),Z1877,Z2696,Z3831⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3971 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2100,Z2990⟩,⟨⟨(R u65 Z443 65),Z4071,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1387,(R Z2323 u125 125),Z3325⟩,⟨⟨Z676,Z4167,Z676,Z676⟩,(R u98 Z1739 98),Z2541,Z3684⟩,⟨(R u82 Z909 82),Z1929,Z2753,Z3864⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3994,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1218,(R u98 Z2158 98),(R u127 Z3045 127)⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,Z1415,Z2354,Z3437⟩,⟨(R Z723 u94 94),(R (R Z1794 u97 97) u107 107),Z2628,Z3756⟩,⟨Z962,(R (R Z1984 u47 47) u55 55),Z2799,Z3901⟩⟩,⟨⟨⟨Z345,(R Z4020 u23 23),Z345,Z345⟩,(R u93 Z1267 93),Z2230,Z3106⟩,⟨⟨Z574,Z4128,Z574,Z574⟩,Z1440,(R u127 Z2411 127),Z3496⟩,⟨Z791,(R u98 Z1837 98),Z2656,Z3794⟩,⟨(R u82 Z1009 82),Z2020,Z2904,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
