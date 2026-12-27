import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 155655) (lf 62125695688721) (lf 119311441649815) (lf 3375377)) (node (lf 927820697673220230) (lf 66524816023577) (lf 9298167940976811344076) (lf 3408225)) (node (lf 14698127515) (lf 1035941177416278150) (lf 136904835915945) (lf 12214255640)) (node (lf 1026919682631073954) (lf 62127843434569) (lf 1099011914909499570) (lf 133052584837166))) (node (node (lf 13355786375) (lf 106114751733905) (lf 123709622509781) (lf 3195173)) (node (lf 7674638256168252850316) (lf 1392794) (lf 15101305049) (lf 3506539)) (node (lf 990878240020267148) (lf 14564270217) (lf 129758144512202) (lf 15369207836)) (node (lf 1384489) (lf 132506252353737) (lf 139104933028021) (lf 138550679928886))) (node (node (lf 5033385995) (lf 8929043885775664726162) (lf 14832853203) (lf 3522881)) (node (lf 46731190542357) (lf 106115221553312) (lf 827491) (lf 3375481)) (node (lf 18143888220177) (lf 129207314784459) (lf 139104396091565) (lf 16107044894)) (node (lf 15772000427) (lf 120410819158163) (lf 136905574121656) (lf 128656685744206))) (node (node (lf 918828891648401546) (lf 101717107957927) (lf 68725987057693) (lf 3457359)) (node (lf 48929945346069) (lf 125358554317000) (lf 127558852821158) (lf 3383707)) (node (lf 352291) (lf 14832771277) (lf 132507057660081) (lf 16107462768)) (node (lf 1433647) (lf 14832836821) (lf 3162371) (lf 138553498501216)))) (node (node (node (lf 1335431) (lf 106114751783085) (lf 972895731106496662) (lf 3490073)) (node (lf 26939175854093) (lf 106115288719529) (lf 1843419) (lf 3514795)) (node (lf 1286173) (lf 7047028807) (lf 9150666052579048063144) (lf 1875992)) (node (lf 96218610196615) (lf 62127843434513) (lf 66528306159701) (lf 12214362166))) (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 136904298930389) (lf 3326245)) (node (lf 3422724115) (lf 68723570745373) (lf 15101206689) (lf 3441009)) (node (lf 2080595983) (lf 50033081294923) (lf 1941613) (lf 11677319198)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 9298276040562678857908) (lf 119859653066816))) (node (node (lf 13624254603) (lf 7852204085) (lf 14698569931) (lf 3293509)) (node (lf 30238650343447) (lf 106115221553312) (lf 1908965) (lf 3473785)) (node (lf 53330676293661) (lf 981897982156300426) (lf 8855504637150434525356) (lf 11677319203)) (node (lf 129204361715851) (lf 133605361344659) (lf 68727329366109) (lf 15369683030))) (node (node (lf 25840603766799) (lf 101167352135846) (lf 123709890978005) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 56630687899719) (lf 1908841) (lf 95667175669776)) (node (lf 1400995) (lf 1695823) (lf 132506722107568) (lf 100067235512366)) (node (lf 97318524510375) (lf 14832803989) (lf 3260675) (lf 16242221170)))) (node (node (node (lf 89070240874630) (lf 97318524493969) (lf 53332287348761) (lf 3490077)) (node (lf 44533509398541) (lf 136902151184553) (lf 1794255) (lf 3359079)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877768) (lf 1925227) (lf 16912449560)) (node (lf 127004935774343) (lf 62127843385361) (lf 112434676543674628493180980) (lf 123157516910646))) (node (node (lf 13745036271623) (lf 12282405043) (lf 1117015867454554312) (lf 3309867)) (node (lf 10403111059) (lf 532511) (lf 63229100089443) (lf 3539313)) (node (lf 35736342749213) (lf 58829979639883) (lf 68727060930605) (lf 13825064990)) (node (lf 11879653513) (lf 63227757764691) (lf 1693419988130267192) (lf 126456722931776))) (node (node (lf 11476885643) (lf 16443154611) (lf 1810525) (lf 3375433)) (node (lf 47832447000599) (lf 811075) (lf 57731273482311) (lf 3219847)) (node (lf 53330676293649) (lf 1679437) (lf 62129722695729) (lf 12885426211)) (node (lf 3288703019) (lf 5973385299) (lf 1711436585663037500) (lf 128657491050586))) (node (node (lf 43433863667727) (lf 1515577) (lf 139103053766813) (lf 3359067)) (node (lf 50029725442067) (lf 127007486189767) (lf 66527500755017) (lf 123154966773776)) (node (lf 1384611) (lf 1504246261309030414) (lf 1666395641519685682) (lf 117659421818926)) (node (lf 792729753094504590) (lf 1540279456911474710) (lf 3482023) (lf 131957099724906)))) (node (node (node (lf 4764917767) (lf 132503030849681) (lf 66526426865689) (lf 3440927)) (node (lf 97316511015053) (lf 12013887643) (lf 1585320401323098192) (lf 3359083)) (node (lf 121506572230797) (lf 13490512009) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 127005875298439) (lf 132506252353743) (lf 139104664576213) (lf 128655075131446))) (node (node (lf 109962438189190) (lf 12282388627) (lf 1558296054712647754) (lf 3309875)) (node (lf 14161240211) (lf 1581121) (lf 133606435250403) (lf 3473779)) (node (lf 53328528793625) (lf 99739700883462732043010058) (lf 139104127639757) (lf 827422)) (node (lf 1400875) (lf 50033618214931) (lf 136905641238713) (lf 136352327729216))) (node (node (lf 24740957921293) (lf 3825655859) (lf 68725718605853) (lf 3457357)) (node (lf 118209782145171) (lf 1745097) (lf 1612345298024710182) (lf 3441021)) (node (lf 123708011454609) (lf 14027432139) (lf 1657386792527724592) (lf 14631067738)) (node (lf 11879686315) (lf 7852466261) (lf 139104597410012) (lf 126458870415456))) (node (node (lf 96216999387271) (lf 66524279136281) (lf 123709890863261) (lf 3490139)) (node (lf 10404098780955983101962) (lf 127008023109831) (lf 136905372803303) (lf 10469212184)) (node (lf 1876137) (lf 13893165199) (lf 133605898215603) (lf 15369355310)) (node (lf 96218677297294) (lf 119311441748167) (lf 3490059) (lf 96218677297294))))) (node (node (node (node (lf 9518817198302440800262) (lf 62125695672337) (lf 14430134471) (lf 3490065)) (node (lf 927837190414786698) (lf 66524279021593) (lf 8265136760400524181660) (lf 3440993)) (node (lf 14698111123) (lf 1035945575462789254) (lf 136905372803273) (lf 12885426200)) (node (lf 1368103) (lf 44535523123217) (lf 133605831098546) (lf 136351119769646))) (node (node (lf 10134610055) (lf 132504104607913) (lf 136903762043093) (lf 3227941)) (node (lf 7674638256168252850312) (lf 11946770586) (lf 15101305041) (lf 3285391)) (node (lf 990879889489035404) (lf 15638012041) (lf 129758144512170) (lf 138548935098396)) (node (lf 3825606697) (lf 132505178546321) (lf 9298276040563618513076) (lf 12885450816))) (node (node (lf 5033517067) (lf 1482805) (lf 14832853147) (lf 3547567)) (node (lf 116558702747794) (lf 12953518256) (lf 893029) (lf 3408249)) (node (lf 35736342732825) (lf 129207314800843) (lf 132507057627309) (lf 16241279006)) (node (lf 129204227498123) (lf 133604958691475) (lf 136905573990584) (lf 131955220676686))) (node (node (lf 918828892453707914) (lf 101717107957911) (lf 68725718556701) (lf 3490127)) (node (lf 48929945329673) (lf 1630279) (lf 1044962122311188646) (lf 9663873040)) (node (lf 417827) (lf 15906513101) (lf 132506990739664) (lf 16241680498)) (node (lf 3288719403) (lf 16443449557) (lf 3187075) (lf 15436914790)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 1777753) (lf 3522841)) (node (lf 26940249612303) (lf 136902151184567) (lf 1843415) (lf 3539297)) (node (lf 33537319477275) (lf 4899528713) (lf 8855486620552901755048) (lf 15435874328)) (node (lf 127005338443943) (lf 62128917192781) (lf 68727597867093) (lf 113261912113206))) (node (node (lf 13355901063) (lf 8855301943827363070096) (lf 136904298930377) (lf 3211559)) (node (lf 1812127763) (lf 11658630518499183001628) (lf 123709890896033) (lf 3457393)) (node (lf 10551681742394114621454) (lf 58829174317131) (lf 68727060930667) (lf 12214255646)) (node (lf 11342766217) (lf 8855446076609772716176) (lf 2039929) (lf 123158187999296))) (node (node (lf 10403045515) (lf 7852236853) (lf 14698569883) (lf 3342661)) (node (lf 47830836387863) (lf 581699) (lf 1941733) (lf 3506553)) (node (lf 35736342700049) (lf 1053955576194228362) (lf 9298226494919463764140) (lf 11678277678)) (node (lf 15771984011) (lf 981902380739747986) (lf 68727329235005) (lf 136353804124246))) (node (node (lf 43432789811215) (lf 101167352135830) (lf 139103322218715) (lf 3473751)) (node (lf 84628054252200188107210760) (lf 56630687948871) (lf 66528037642343) (lf 100065222246416)) (node (lf 1466531) (lf 44535523139655) (lf 1990771) (lf 105564793733166)) (node (lf 97318524510351) (lf 16443416725) (lf 3293443) (lf 16644874360)))) (node (node (node (lf 1105927) (lf 132503030849705) (lf 66526426882121) (lf 3522845)) (node (lf 82208726765350394861289480) (lf 864792845495992488) (lf 1761487) (lf 3408231)) (node (lf 85837127663781805736280076) (lf 14027399367) (lf 1630362445917470794) (lf 10469228572)) (node (lf 100617059360903) (lf 62128917192721) (lf 139104933028083) (lf 12214640694))) (node (node (lf 22541666230281) (lf 100617462112403) (lf 1794139) (lf 3522861)) (node (lf 12013723795) (lf 450607) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 53328528793629) (lf 50033081278475) (lf 139104396091627) (lf 14362001438)) (node (lf 15637815465) (lf 63228026200147) (lf 1693419988130136120) (lf 128655746220096))) (node (node (lf 13624369291) (lf 16443187381) (lf 68725987057755) (lf 3162443)) (node (lf 47830836371475) (lf 630857) (lf 1612345848116297798) (lf 3375485)) (node (lf 106113677893777) (lf 6241787981) (lf 62129454063665) (lf 12886237248)) (node (lf 4094042157) (lf 6241820755) (lf 1711436585662906428) (lf 131956025983066))) (node (node (lf 81605370723237347941498886) (lf 31339772813337) (lf 139103322218709) (lf 3391835)) (node (lf 50029725442059) (lf 113812943986823) (lf 66528037642313) (lf 15369109520)) (node (lf 1417379) (lf 1504245711217672206) (lf 1666395090623021106) (lf 119858445107246)) (node (lf 96768768688294) (lf 1540279456911376406) (lf 3547567) (lf 136355548954736)))) (node (node (node (lf 4765048839) (lf 106114751766673) (lf 53332287234073) (lf 3473695)) (node (lf 114909770817679) (lf 11946770586) (lf 1585320401323098144) (lf 3391851)) (node (lf 720662262378037388) (lf 14564335817) (lf 130307900334283) (lf 105563585773596)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 139104664576181) (lf 131953610063926))) (node (node (lf 1138699) (lf 16308953267) (lf 1558296054712647706) (lf 3244349)) (node (lf 14161436819) (lf 4362543153) (lf 1053968771944571042) (lf 3506547)) (node (lf 35736342749201) (lf 99740291179273090748661770) (lf 139104127639725) (lf 1875998)) (node (lf 10994466657705893576714) (lf 63228026183699) (lf 136905641107641) (lf 138551351017536))) (node (node (lf 42333143965709) (lf 3825655847) (lf 68725987057749) (lf 3359055)) (node (lf 118209782145159) (lf 1745101) (lf 128108608643239) (lf 3473789)) (node (lf 123156108116112) (lf 14832738507) (lf 1657386792259289136) (lf 15033720928)) (node (lf 15906218155) (lf 14564368595) (lf 16980541676) (lf 128657893703776))) (node (node (lf 113811198713999) (lf 66524816023605) (lf 139103322218653) (lf 3244381)) (node (lf 10404368998033136959498) (lf 127007486173319) (lf 132506789404873) (lf 245784)) (node (lf 1482925) (lf 936862535504150670) (lf 134156727894226) (lf 126455514972206)) (node (lf 1450033) (lf 119311441748119) (lf 3326221) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695639569) (lf 14430134423) (lf 3522833)) (node (lf 927837190414786694) (lf 106115288719541) (lf 9298167940976811344028) (lf 3473761)) (node (lf 14698111115) (lf 1035945575865442438) (lf 136905372803241) (lf 14362001432)) (node (lf 88858040197222780681601030) (lf 62128917192783) (lf 2007157) (lf 138550143057966))) (node (node (lf 11208351879) (lf 132503030800529) (lf 136904298930391) (lf 3260709)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 15101304993) (lf 3375473)) (node (lf 2214846491) (lf 8560262142083443769480) (lf 129758144315562) (lf 286750)) (node (lf 7046832169) (lf 132506252353681) (lf 9150688575524852891828) (lf 113262583201856))) (node (node (lf 80396297311661228071944203) (lf 7852171315) (lf 121510733439131) (lf 3178821)) (node (lf 116560313360530) (lf 12953518240) (lf 958565) (lf 3424633)) (node (lf 53328528777241) (lf 129206509461643) (lf 139104127393965) (lf 16643981342)) (node (lf 11745452171) (lf 133605361377491) (lf 136904768684216) (lf 138552290541646))) (node (node (lf 1171471) (lf 101717107859607) (lf 68725718491165) (lf 3359063)) (node (lf 48932092846101) (lf 47834058006599) (lf 127558852591782) (lf 9663922192)) (node (lf 811043) (lf 15906611405) (lf 132506990739632) (lf 16644333688)) (node (lf 3288719399) (lf 14564368533) (lf 3195139) (lf 15705350250)))) (node (node (node (lf 1335435) (lf 132503030849709) (lf 66526426882133) (lf 3244315)) (node (lf 26939175837705) (lf 136901614297257) (lf 1843407) (lf 3162467)) (node (lf 15944730714125) (lf 5973352521) (lf 9150634525732254580904) (lf 16107044888)) (node (lf 100616656707719) (lf 62127843418129) (lf 68727597867061) (lf 117659958689846))) (node (node (lf 13356032135) (lf 1466419) (lf 1008925627905638600) (lf 3309863)) (node (lf 12013707411) (lf 532535) (lf 1013430876934635680) (lf 3482023)) (node (lf 1318945) (lf 58829979623499) (lf 62129722712109) (lf 12885426206)) (node (lf 15637749927) (lf 1728595) (lf 66528306077785) (lf 12885729344))) (node (node (lf 11476787339) (lf 12416622771) (lf 14698504347) (lf 3162439)) (node (lf 30238247673863) (lf 614467) (lf 2007269) (lf 3539321)) (node (lf 53328528744465) (lf 1053962173263995018) (lf 9298240007367613317292) (lf 12214255651)) (node (lf 8633859947400709554314) (lf 1089990970819895442) (lf 68726792364093) (lf 123159932829786))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 139103053766869) (lf 3490135)) (node (lf 1269787) (lf 47834057990151) (lf 62129454243913) (lf 105562780467216)) (node (lf 1859747) (lf 1504246261309063238) (lf 1666395641519816786) (lf 11677491246)) (node (lf 97318524477583) (lf 1761367) (lf 3326211) (lf 16913309820)))) (node (node (node (lf 4764852231) (lf 106114751783057) (lf 66526426882073) (lf 3359007)) (node (lf 82209907429036952849072140) (lf 1116994424628740264) (lf 123159933796558) (lf 3457383)) (node (lf 85837127663781805736230924) (lf 14564270279) (lf 1630362445917470762) (lf 10940022812)) (node (lf 127005875364007) (lf 132505178595533) (lf 136905641320661) (lf 15369420854))) (node (node (lf 40133852274697) (lf 133602945179827) (lf 51133398278219) (lf 3211569)) (node (lf 14161207443) (lf 450591) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 18144022437905) (lf 58829174300683) (lf 132507057873101) (lf 14630469662)) (node (lf 15637881001) (lf 63227623530515) (lf 1693419987324829752) (lf 131954281152576))) (node (node (lf 13624500363) (lf 1098979476296319124) (lf 53332555816989) (lf 3244363)) (node (lf 47830836371463) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3391869)) (node (lf 123705863938193) (lf 5436448781) (lf 1657386792527921232) (lf 13825761358)) (node (lf 4094009357) (lf 5704933397) (lf 1711436585126035516) (lf 138553095848026))) (node (node (lf 81605370723245044522893318) (lf 66524816023607) (lf 123709890928797) (lf 3440987)) (node (lf 50029859659795) (lf 127008023060679) (lf 66528037642281) (lf 131951059927056)) (node (lf 1417385) (lf 14027448523) (lf 134706483716275) (lf 123156980039726)) (node (lf 96768768688270) (lf 1540278906820018198) (lf 3383707) (lf 138555109113976)))) (node (node (node (lf 79187223900077411688054791) (lf 132504104607917) (lf 66526963769369) (lf 3522847)) (node (lf 114910844559501) (lf 1458346) (lf 1585320401323032608) (lf 3441003)) (node (lf 990879889489084564) (lf 15638077641) (lf 130307900334251) (lf 119857237147676)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 134706483601589) (lf 133053121708086))) (node (node (lf 1812045835) (lf 133602945163411) (lf 1558296054712582170) (lf 3277117)) (node (lf 15944596496403) (lf 11806208974138999439392) (lf 1089997568963535010) (lf 3309941)) (node (lf 53328528793617) (lf 99740291233316286277107722) (lf 130307900154029) (lf 15435874334)) (node (lf 11745468587) (lf 133605092925651) (lf 136904835801273) (lf 119860592590926))) (node (node (lf 9887797121271134814221) (lf 3691405351) (lf 53332555767837) (lf 3408207)) (node (lf 100065692762246) (lf 1876173) (lf 127008828350631) (lf 3506557)) (node (lf 123158188531856) (lf 15906480331) (lf 132507057856721) (lf 1876131)) (node (lf 15906250925) (lf 14832804051) (lf 16980541660) (lf 131956428636256))) (node (node (lf 113811198697611) (lf 66524279119897) (lf 139103053717661) (lf 3318163)) (node (lf 10537361555) (lf 127008023044231) (lf 132506789404841) (lf 1335320)) (node (lf 1876141) (lf 1712209) (lf 134156727894194) (lf 128654538260526)) (node (lf 62125695688745) (lf 14564384967) (lf 3211535) (lf 62125695688745))))) (node (node (node (node (lf 1204359) (lf 91880723694654925561987088) (lf 14430036119) (lf 3424537)) (node (lf 1187857) (lf 136901614297269) (lf 9298167940976811278492) (lf 3490145)) (node (lf 981870491076804746) (lf 5436416071) (lf 136904835670185) (lf 15033171992)) (node (lf 100617059377319) (lf 53331750412305) (lf 68727597867123) (lf 105565330604086))) (node (node (lf 13355835527) (lf 132504104607889) (lf 136903762043081) (lf 3309861)) (node (lf 1204243) (lf 68723570810909) (lf 15101272225) (lf 3408241)) (node (lf 2080595991) (lf 1663051) (lf 129207784521898) (lf 1335326)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 9298262528114529304756) (lf 117660629778496))) (node (node (lf 11476770955) (lf 4094107701) (lf 121510733373595) (lf 3227973)) (node (lf 1237015) (lf 12953452704) (lf 1876195) (lf 3449251)) (node (lf 53328528777233) (lf 129207314768011) (lf 9298240007368016167084) (lf 16912449566)) (node (lf 15772016811) (lf 133605092909203) (lf 2072701) (lf 123159664394326))) (node (node (lf 43431850270727) (lf 100617327796375) (lf 105181121517887267174711324) (lf 3408215)) (node (lf 84626873552489231146975240) (lf 56630151028807) (lf 127008761233574) (lf 10939924496)) (node (lf 1368227) (lf 15906480269) (lf 132506990543024) (lf 16912769148)) (node (lf 3288719375) (lf 16443482325) (lf 3227907) (lf 16108003440)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 66526963769431) (lf 3277083)) (node (lf 44531361882121) (lf 136902151184565) (lf 1794263) (lf 3342691)) (node (lf 51131384569877) (lf 7047159881) (lf 9150666052578913616040) (lf 16643981336)) (node (lf 127005875314855) (lf 62128917192777) (lf 112434528969722038816768052) (lf 119858981978166))) (node (node (lf 7305658333200028598407) (lf 11289650596080848748562) (lf 1117012018962530504) (lf 3162411)) (node (lf 14161191059) (lf 532527) (lf 1859683) (lf 3506545)) (node (lf 18144022470681) (lf 58829040082955) (lf 68727060930637) (lf 548894)) (node (lf 12416589993) (lf 50033618231379) (lf 1693419988130267224) (lf 15369502784))) (node (node (lf 13624270987) (lf 12148170901) (lf 990912328639266970) (lf 3342663)) (node (lf 47830433718279) (lf 680003) (lf 1892455) (lf 3187075)) (node (lf 53330676293657) (lf 1053962173398212746) (lf 1974385) (lf 12215148598)) (node (lf 1417261) (lf 1744981) (lf 1711436585663037532) (lf 15369715802))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 139103053766861) (lf 3539287)) (node (lf 50029859676187) (lf 98531217785703672605851654) (lf 62129454243881) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 1504246261309063182) (lf 1666395641519816754) (lf 113261375242286)) (node (lf 96218744414351) (lf 1540279456911474758) (lf 3350935) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 132504104607919) (lf 53332287332377) (lf 3408159)) (node (lf 82209907429036952849072136) (lf 1116998273120764072) (lf 1843297) (lf 3506535)) (node (lf 121506840682651) (lf 15638012103) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 127005338427527) (lf 132505178595529) (lf 136905641320629) (lf 126456051843126))) (node (node (lf 92368641532038) (lf 16308936883) (lf 50033349713947) (lf 3162419)) (node (lf 12013756563) (lf 385055) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 35736342749209) (lf 58829979607051) (lf 132507057873069) (lf 15033171998)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 136905641238745) (lf 133053792796736))) (node (node (lf 15944059559947) (lf 1499191) (lf 68725718605901) (lf 3342667)) (node (lf 47832447049751) (lf 1679561) (lf 1612345848116068390) (lf 3416479)) (node (lf 123708011454621) (lf 100344827939109294114947084) (lf 1657386792527921200) (lf 14362632278)) (node (lf 90673421238059478307651596) (lf 6241853525) (lf 139104664527069) (lf 15369764960))) (node (node (lf 96216999387275) (lf 31339772715033) (lf 139103322218701) (lf 3473755)) (node (lf 50029859659787) (lf 127007083520135) (lf 62129453998121) (lf 138548129792016)) (node (lf 1482921) (lf 13893198023) (lf 134706483585203) (lf 11677769774)) (node (lf 96768768655502) (lf 14564384979) (lf 3408135) (lf 96768768655502)))) (node (node (node (lf 11208302727) (lf 132503030833297) (lf 66526426767385) (lf 3178789)) (node (lf 7674638247921714299016) (lf 1458330) (lf 1585320401054597152) (lf 3457387)) (node (lf 990879889489084556) (lf 15638143177) (lf 130307900137643) (lf 123155772080156)) (node (lf 8486322021408760414342) (lf 132505178579089) (lf 139104933028053) (lf 136351656640566))) (node (node (lf 5033287691) (lf 16308920467) (lf 1558295504352788506) (lf 3350935)) (node (lf 29139004497941) (lf 106115288670369) (lf 1089999767986790562) (lf 3252619)) (node (lf 53330676293663) (lf 129206509478091) (lf 139104396091597) (lf 15704342558)) (node (lf 11611234443) (lf 133605361361107) (lf 136905574121688) (lf 15369617486))) (node (node (lf 95118293082253) (lf 3691307031) (lf 68725987057741) (lf 3440975)) (node (lf 117657878806662) (lf 1876181) (lf 127558852821190) (lf 3539325)) (node (lf 319523) (lf 13758980237) (lf 132507057856689) (lf 15704809578)) (node (lf 1062946280693907596) (lf 16443416787) (lf 16980476124) (lf 136354475212896))) (node (node (lf 113811198697607) (lf 66524816023593) (lf 139103053652125) (lf 3375457)) (node (lf 10537361547) (lf 963883583378350214) (lf 136904835915977) (lf 11677319192)) (node (lf 1876149) (lf 62127843434573) (lf 134156727763122) (lf 131953073193006)) (node (lf 62126769446959) (lf 14564384919) (lf 3244303) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb823fbc38506d9 0x1b8434847f98636 0x185637086148ff7 0x13ac385c41d0e15) (w 0x1f7420e870c8ffb 0x17cc320470d8fe6 0x1fbc38587d88c83 0x1f6636386c48e17)) (q (w 0x1b143eec6c70d51 0x1ffe25c84de8fdf 0x200615782ad0ed1 0x1b14401c6c70d05) (w 0x16cc403c49f100b 0x202e27585ae9013 0x19fa406c6e10d81 0x1fec360480f8dc2))) (q (q (w 0x13ac40584d31023 0x20562f886949027 0x1c1240bc1a904d5 0x6b42874819883a) (w 0x207637086a49037 0x180a2f9c5f30c39 0x71c0fc46038d12 0x207e20a87068c3b)) (q (w 0xa72410c0ed0541 0x71c39448238476 0x209e0c1826e904b 0x20a61c9814d093d) (w 0x1e1e3c382b50e59 0x4ee09f813b0de1 0x20ae0b5823f0021 0x16a231bc6cf0c6d)))) (q (q (q (w 0x13d42ab482d84a6 0x207434841fd83fa 0x1fbc2ab482f8aaa 0x20c629584eb0b6a) (w 0x1382419c1db0bb5 0x1b5c3404835832a 0x17d436948378daa 0x20ee34486869073)) (q (w 0xb2241ec6ad0cc1 0x1a24331483f8446 0x210e37086709083 0x1d6400848458cfe) (w 0x211e42186d28eb3 0x42424c7670021 0x1d6c00847538ea6 0xb542f7864a8eb7))) (q (q (w 0x11cc170484b8c52 0x774163484d88ee 0x42428c5df109f 0x13342ec475d8eba) (w 0x1b1c33448538996 0xfcc42bc61910ab 0x216e370866490b3 0x16cc1f9885d8d82)) (q (w 0x1d3e3a7801090bf 0xfcc430c8550cbd 0x824163486386e2 0x11be23782e090cb) (w 0x1e443c6840f0f3d 0x21a642d867e90cf 0x602435c6d70da9 0x8240c0486d835a))))) (q (q (q (q (w 0x1d9e3f687670f0a 0x1e1242cc8590255 0x6023b3c767041e 0xb523abc7c90eae) (w 0x13342ed47c98c8a 0xad4394486f8996 0x1caa439c76910e3 0x21cc159c2b70566)) (q (w 0x5bc2f7862890eb 0x71403e81f88bdf 0x21de02581f88c53 0xa7405b82610022) (w 0x1caa43cc1bd0542 0x164c2e142ad855a 0xb0c0ec829c90f7 0x13342cb886c90fb))) (q (q (w 0x21b60b385c30b8a 0x21fe14f80510539 0x1492440c1c703e5 0x85c1614883838e) (w 0x20e641c865a910b 0x196a443c4b90a45 0x222e33f88898dc2 0xe84426488d86e2)) (q (w 0x224636b8672911f 0x223c3a048938cce 0x186a447c73b0e8e 0x20543354895907a) (w 0xdc244bc3f309ae 0x218c398489990c2 0x654272489b8e66 0x227e0ca81f8913b)))) (q (q (q (w 0x228639682af0e51 0x228415882b70ed5 0x71443b82a09143 0x228e3a5801090ef) (w 0x1cfa3aac7550021 0x15ea452c7430962 0x7d2453c4c7099a 0x672454c07d038a)) (q (w 0xc7428648ab82ce 0x7da456c5670aca 0x22c60c388af841e 0x1702459c2310539) (w 0x15a245ac4c9099a 0x1aaa45bc31b063e 0x149425f45f18be2 0x103c3c148b980a6))) (q (q (w 0x11643e648bb8ee2 0x15323f0c71f0fc2 0x1a6245ec4cb06c6 0x230636088bf8dc2) (w 0x230e0ba817b0529 0x1a6235bc6c70d6d 0x1b8435948c5903a 0x15544628514918f)) (q (w 0x232e11c829e9193 0x16d2466c8c70d49 0x231428b48cf8d82 0x132c2a548c58ab2) (w 0x234e126829e91a3 0x178246ac86b0d85 0xc30f88d78d9e 0x16242d948d982de)))))) (q (q (q (q (q (w 0x236e20e85b28b13 0x1ad246ec5870e89 0x231c36048df8dae 0x1acc2b748e18ade) (w 0x1b5c34946b38bea 0x23743a346938d6a 0x178c2f080028d6b 0x7340ec82c28bc3)) (q (w 0x17d434c85148bc7 0x1a6643586a68beb 0x1daa46ec2170ad1 0xb8213ac76904ea) (w 0x9e446d48e3872e 0x5b426384bc91b7 0x1340278526897b 0x207640e865a91cb))) (q (q (w 0x1a7a236c46d08dd 0x69c0fa446f8d5a 0x1a6e36b869a91cf 0x177a474c2890585) (w 0x1b3c32948eb87ce 0xb5419c86450ca7 0x23be2b487b491db 0x1eea478c52b0ba9)) (q (w 0x14ac2ac47bb8bbe 0x2036406865a91e7 0x158c2b381b30a19 0xf8c19082e091eb) (w 0x23de21582e08643 0x169a47cc175052d 0x23ee2df85c504a6 0x142a47ec4150b65)))) (q (q (q (w 0x23fe2df85c3036a 0x22f2480c1b30b89 0x6a4455484f909e 0x2416137890384d6) (w 0x191237ec6fd0021 0x235e16a800311ae 0x30405e80350062 0x5060a080e901d6)) (q (w 0x42483c1af0301 0x6bc14a417182e2 0xb82484c2c7058a 0x8ec13743a18742) (w 0x212e425816e9217 0x121a25dc4c70975 0x127a242c48505b6 0x1a2435744878726))) (q (q (w 0x243e11d829e921b 0x1772488c3e70af5 0x6d42e1491388d6 0x17743c249158b7e) (w 0x36406d8010922f 0x246e11d85829233 0x3aa48ec6d70c2d 0x235a019c0330506)) (q (w 0x139248fc3290666 0x15ea490c31d0626 0x15dc2d249238972 0xd942a5492584a2) (w 0x249e11185648a97 0x15a2494c52b0a25 0x21a424f492b89f2 0x165c483492d87e6))))) (q (q (q (q (w 0x23ee2df85c511f6 0x235a339c91d0ce5 0xfbc0698907875e 0xee4483491d87e6) (w 0x134c2778184920f 0x49c21d44ef89b2 0x13bc34a86ad0cee 0x17ac1eb867d0c5a)) (q (w 0x241c48e8003123e 0xca419982eb01aa 0x13be21488f681ab 0x10f21d0c39d0741) (w 0x152a316c33101de 0x152e2b4856303ba 0x1a7e34f86ad0ced 0xcc447bc5190872))) (q (q (w 0x24be128829c923b 0x201e20e88070b69 0x114c21e493189d6 0x239e47381f89267) (w 0x24d621d88450935 0xcec2f6863f0cad 0x243434349378006 0x24e611d857c921b)) (q (w 0x13b6276838f0aa9 0x149c49dc0530541 0x1bfa49fc4b9127b 0x222c1b649418272) (w 0x14dc0c04943893e 0x245447f824d128b 0x200c24d49478b86 0xe142aa48038cd2)))) (q (q (q (w 0x252e27e84e09293 0x208a4a6c23b0afd 0x4cc38b494f80a2 0x254e090871692a3) (w 0x245a4aac5cf08b2 0xad43b4495788a6 0x256e394823b12b3 0x16544aec94d10e5)) (q (w 0x258628e829c92bf 0x255a4b1c91b0476 0x258c4ac495788a2 0x107437f49638e52) (w 0x192e32582d492cb 0x1bfa4a8c9510935 0x6444a54967882a 0x23fa0c8c1810a9a))) (q (q (w 0x16d24a2c915128a 0x204627584d31022 0x24b2417c82f09a5 0x1bfa4a5c0d1029e) (w 0xe1441749698822 0x1a24336496b89d6 0x25be0e5882a92db 0x1ca24b8c7ef0aa9)) (q (w 0x25a43b849738266 0xfcc356866a92eb 0x1554486849892ef 0x1a2436e85d492f3) (w 0x284374497b8d0e 0x194045812d03f6 0x286015826c8117 0x15624bec28d0b89))))))) (q (q (q (q (q (q (w 0xc0c1bd497f870a 0x22aa4c0c4930607 0x9a413589838052 0x102c4bb8694930b) (w 0x60c43680c709b2 0x604146826904d6 0x5dc4c149778b2e 0x25e24c3c26904d6)) (q (w 0xb44b74989870a 0x211424e498b89c2 0x263e1ef88fe931b 0x3b4085811d0e2d) (w 0x22c1b8410b825a 0x1a9432f849f0ab2 0x19a437086c70cfe 0x22e1c283ef0cca))) (q (q (w 0x4763b782eb12d2 0x263e17084ef131d 0xb5434686cf0c89 0x134c1c0858b096e) (w 0x1b0434b85551016 0x19b437086890d4a 0xbac27583ef0cca 0x19160ac88a0896f)) (q (w 0x49624e81250875 0x1b5c37086810ce2 0x492346c6d50da6 0x1aac35686770d0a) (w 0x23fc3c184eb0aaa 0x114c34685cf0b0a 0xb841c285390f0a 0xfdc394876f0ee6)))) (q (q (q (w 0x1de4249848f077a 0x1dec4b183ad0a52 0x243c3b441258efe 0xf2c05c8729056a) (w 0x4944b184910d1b 0xd8c1b3811d05b6 0x1dec4b183ad0a52 0x47609287710efe)) (q (w 0x4b409f82c70ed5 0x1aac41089348d57 0x114c2a681dd03b6 0x245c39487790b8e) (w 0xf743b988ff1176 0xb841df83db07be 0xeb43bc8125023a 0x13ac269411d92c6))) (q (q (w 0x258c16d868c824b 0x4743ba848b0912 0x19a43ee85549043 0xbac25b83ef06fe) (w 0x1d243b6896709d6 0x1dbc29485110eee 0x1dfc2458771091a 0x19a60d7826c896f)) (q (w 0xf743c184b7122d 0x2084170898f07be 0x258c1d6856b0ef2 0x4763bd811d0eea) (w 0x1d2c4a389610af9 0x14d417083df07b6 0x12de4b18779023a 0x1f76341885507e1))))) (q (q (q (q (w 0x250449a849b024e 0x12dc45d87291043 0xefc3b983ad08a6 0xef43b885330f0a) (w 0x1de408e853505c2 0xa3c45044b792c6 0x9a242ac5c3128a 0x22cc0c181810512)) (q (w 0x15f4257851d09b2 0x1a2434b88a10476 0xad41f787690cda 0x259c39487790e96) (w 0x1dbc17588550f06 0x1d2c25b8775091a 0xf7c1ed8537075a 0x14d417083bd0ee2))) (q (q (w 0x1dec4b18779023a 0x13840d485c4823b 0x14f40c044b78a02 0x19b61ef859705c2) (w 0x215625c84b70b86 0x137c3b784e91311 0x13824a2c4030926 0x25862808947831e)) (q (w 0x164c17083dd0bb9 0xef44ba49898a72 0x9340c0853d05c2 0x29437449758afa) (w 0x126424d8393025a 0x173c36a86d70d02 0x191c16a40a588a6 0x12e425b866c8c8f)))) (q (q (q (w 0x1de44b1840b023a 0x69c05246d58e96 0xd8c1b384e10356 0xf7c33682e10a02) (w 0x47425c85290b0a 0x1de44b189890f0a 0x1aac39440a58e96 0x19c4370867f0936)) (q (w 0x76c29383270872 0xf2c16d854d03ba 0x2942be80bb128a 0x47425c83ad0a52) (w 0x1e1422984330efe 0x2963bc89631312 0x1b5425b897510a9 0x47425c80a50816))) (q (q (w 0x2963a5877912c6 0x15f426f85010cd9 0x12e400380bb05fe 0x149c49f83488357) (w 0xf2c16d854d03b6 0x1dd4246848b0356 0x47425c8433014a 0x1d2c3bc89631312)) (q (w 0x15f41278952814b 0x25e4336818108c2 0xb8c26f84e90a02 0x12e41d685290116) (w 0x258c4c48785023a 0x25a41c2874b0ef2 0x1dbc1b1853d06ce 0x12443b882e10eea)))))) (q (q (q (q (q (w 0xf141df84410912 0x1de405287730896 0xbfa052c77f12c6 0x13840168011068a) (w 0x76c287852709be 0xb417f41ab82ea 0x139a336c4df09c2 0x2552338c4df1036)) (q (w 0x2bc3c2857d0b0a 0xd941b380b90176 0x1de417083cb0a72 0x47425c89630a52) (w 0x17742a646ab8866 0xf0c1ef83dd0356 0x1b8436986ab05b6 0x1dc445d83ef0cca))) (q (q (w 0x258c1d6874b0806 0x12e4052867105c6 0x1dba0d5c779023a 0xd8c1b384910116) (w 0xefc3b888bb05c2 0x14a40d58773078a 0xb8c3bf8963075a 0x47425c80a50ce2)) (q (w 0x100c4b1408b8ef2 0xf742ee81908357 0x5d41e582db07be 0xbfc287800702ee) (w 0x10cc0d5848d0cda 0x29433889630e96 0x1dd43bc811d0972 0x12243b940a58116)))) (q (q (q (w 0x22c3ba80a50357 0x29627c85be8117 0x19b427e82370301 0x22ec41046ab8972) (w 0x1234394877508a6 0x1dc42be80a50d56 0xef41ed83df0ee6 0x14d43c282e1077e)) (q (w 0x1d2c04585330a6e 0x12e44b183ad0ef2 0x256c2c1408b823a 0x1aae2c985da823b) (w 0x21b236ac0db1215 0x9ac134887d07fe 0x1da4450823b0516 0x25da36bc729056a))) (q (q (w 0xa2c257857f10fa 0x206e450891b0476 0x1ba2410c1ad0a15 0x8d42bf415582aa) (w 0x10b443648558b2e 0x8ec0e0828b04d2 0x149415a87691142 0xb84246833f0e52)) (q (w 0x12b2436c08b0ef2 0x5561be838902aa 0x1ca415a881b0ed1 0x21b440dc76f05d6) (w 0x1b5c3b887790e96 0x21a424c486d8ef6 0x20b4135493f87e6 0x8ec0e5857f1232))))) (q (q (q (q (w 0x25161c986e89233 0xb9c16ac64905a9 0x12bc31384d30cfa 0x16340d1857b02de) (w 0x16d42ad85850b16 0x1b2c34b86af1016 0x126429886870d12 0x19261c284eb12f2)) (q (w 0x15ec2c182510b51 0x255642685de92a7 0x1db422989650c91 0x258e3c187770e92) (w 0x12644bac8050b5d 0x177c2ed84510b0a 0xe144b1878512ca 0x123c3ba876f0ee6))) (q (q (w 0x13ac1a8848b0926 0x258e3bd877f0f06 0x9ac0bb80290339 0x15fc41685a904d2) (w 0x1ca415a87690476 0x6763bc874b0b8e 0x177c228847f12a1 0x16bc36286c70d06)) (q (w 0x13ac39485db0b0a 0x1dec45d819d0f0a 0x25464b187830efe 0x1dd40ce89550f09) (w 0x1de4170886d12a2 0x21544ac419d8116 0x159c28281d90302 0xe5439485250ac6)))) (q (q (q (w 0x22c170819d067e 0x1272436c74b0ef2 0x1ac4a8c36f1116 0x1da42dc826c92ab) (w 0x60c063825f0af6 0x134c26b83f3095e 0x1a2437086970cca 0x97e27486870cfe)) (q (w 0x1dac0c088551001 0xe1c3748227043e 0x159c282825f0932 0xbac3bc874b0ac6) (w 0x76421688fa8ed7 0x1264292825f0aca 0x114c3b5837d06b2 0xb8435587850eea))) (q (q (w 0xbac3a587790116 0x1b5c3b889690ee2 0x1dec3ba886d0ede 0x129c162425f833a) (w 0x6042cb828f0b86 0x159c28288a1043a 0x1d2c12f839d0ac6 0x6743bc82e10116)) (q (w 0x171c48c895884bf 0x1b5e39487790e96 0x1b5c3b5c5df0f09 0xee41d7891e8daf) (w 0xdb41f784f1002e 0x196c33284d309b2 0x19fc34486e10d2e 0xbac24c893f0d0e)))))))) (q (q (q (q (q (q (q (w 0x5c229876a802f 0x12bc36b87711176 0x1dbc29085250eea 0xe541ac83a106c2) (w 0x97c3c188f506fa 0x22c3bb87490eda 0x6743bc82e10ef6 0x124440d8770802f)) (q (w 0x97e3bc874b091e 0x1ac1acc88d093d 0x103c17586e9027a 0x1dbc394837d073e) (w 0x124447a87710eea 0x97c3c1848f0912 0xb840ce80170ee6 0x5e3bd808b0ef2))) (q (q (w 0x5a0cec6890cf1 0x2034405425f92be 0x14bc4bc43af8fee 0x148402a83488773) (w 0x259c409465b8a46 0x24cc08585d28ccb 0x1a0c33a86d90936 0x4943bf410b88a6)) (q (w 0xe141dc46798ef6 0x204a1dcc4eb0c92 0xbac1dc896b0b92 0x127c40786908c93) (w 0x1594274894109a6 0x19943bf46918ef6 0x19963bd876f05d6 0x249c2b2821d0301)))) (q (q (q (w 0x1a5c26988a109d2 0x1ac1b886630d12 0x23d41d2837d0dd2 0x1ca417584af0cca) (w 0x1224246876f0cb6 0x1dec3c187790e96 0x12bc19385208ccb 0xebe1758649075e)) (q (w 0x148419389411285 0x87c0c046498e52 0x19242578691044a 0x23d41be83a70e52) (w 0x1dbc17583af0efe 0x1ddc3a587490eda 0x1dd445d877b0ef2 0x16742cc87850cca))) (q (q (w 0x1e0c3b8895d0b0a 0x97c045801705b6 0xb1c04c8122843f 0x4cc1bd86e90e2e) (w 0xb8c1be8393025a 0x204c24c849b064e 0x1b1c25786830216 0x22844ad86c50b06)) (q (w 0x1ca43bd877f1016 0x9a413a409988a6 0x7640c08927034e 0x16bc13884e90aca) (w 0x15d434486cb0b66 0x126429285210d0e 0x26447a837d06ea 0x87c248877308a6))))) (q (q (q (q (w 0x1e1433287751176 0x16742cc83eb07ce 0x1d2c3b8895d0b0a 0x97c3c182db0ef2) (w 0xee204cc08b002e 0x1d243b6877f12ca 0x42e229877b0eee 0x89c3b488e91159)) (q (w 0x23d41d388a1056a 0x25742cc87850216 0x1dd4394876f0ee6 0x2642458493091e) (w 0x5c16d825f0f06 0xb0a00bc08b0ef2 0xbac1b64099836a 0x5c25c811c8217))) (q (q (w 0x476144826a802f 0x21c43b4828b1141 0x87e0ac86e88247 0x896035889907e9) (w 0x89e135802904d1 0x10fa12fc0c7104d 0x104c09380d301aa 0x19ac33b83ef07ea)) (q (w 0x1e0c33c86950d5a 0x1d243b6877f131e 0xbac1d687790eee 0xd22069c2b50ef6) (w 0x97c26c40d580a6 0x1a24335869707ea 0x49e33086630d5a 0xdc412fc06b0dd1)))) (q (q (q (w 0x170a13ac37d074a 0x9d447a83758516 0xad43b480d3024e 0x1dbc39488a105d6) (w 0x256c2be84af091a 0x1dcc3bd83ad0116 0x1de417083df07b6 0x12ea069c771002e)) (q (w 0x59c0cd412782da 0xebe26685a48337 0x12fa1dcc4cd0b4d 0x5ac12043eb82da) (w 0x7360b481cc8483 0x168a0cfc167033d 0x133441644bb899a 0x136626685a8897f))) (q (q (w 0x14222a4c4cb0a91 0x132428545098992 0x143e264850e8a17 0x151a2a6c4cb0a99) (w 0x132428645478996 0xc8626683208a1b 0x16422d1c4cd1249 0xb3419e4591898a)) (q (w 0xcee166833a867b 0x163a19cc2cd0671 0x58c117458f898a 0x57e0af818482c7) (w 0xbba0c2c1610375 0x59425a41bb8596 0x5960b284b2845f 0x24da165c1690bc5)))))) (q (q (q (q (q (w 0x5b445c42ef859a 0xb36166891e8967 0x21e2167c2cf120d 0x10444a544b582e6) (w 0x64600481908b4b 0xa2d3c5eb0005 0x179400145a98bda 0x17962f380028bc7)) (q (w 0x72001c5e90005 0x17e4022401d8bee 0x179e30f816e808b 0x5ba2f4c62102dd) (w 0x18940b745eb8c46 0x5be313816e8bdb 0xc420ebc63303ad 0x19641ab43118ca2))) (q (q (w 0x17de363860686af 0x18221abc6ad06ad 0x1a2430845f98d12 0x11634480448c0f) (w 0x182a302c6430c09 0x190c30946098c86 0x75e32181d68c17 0x18ba308c6cf0c99)) (q (w 0x1b442f146138d9e 0x17a636885e88bc7 0x17aa2f2c6bf0bc9 0x1afc32345eb8d7e) (w 0xe35180028c3f 0x169a2f6c6a30bd9 0x19f416a45a78cfa 0x17ee31f85fa85ab)))) (q (q (q (w 0x422d4c63f0b51 0x5b4008416782ce 0x5a60b4801082db 0x420b5c16b0021) (w 0x1c9c008417382e6 0x188e3b180108c43 0x42312c7610021 0x1d9400846278e2a)) (q (w 0x18ce3af80108c5f 0x602008c6e70021 0x340c040098012 0x3e0078180801b) (w 0x5920c0c2d1045d 0x13040c0416585a2 0x59626081648303 0x168a117c4c707d5))) (q (q (w 0x14425942d187be 0x646265819087d7 0xb841de83bf01a5 0x1a32069c779002e) (w 0x34c16d84890916 0xbf41e540d3802e 0x12fa259c0bb02d6 0x66c13585b90bbe)) (q (w 0xbfc2be84e7035a 0xf2c00380b50176 0x19b41a482db06b6 0x154245848d0912) (w 0x34c25c88870a42 0x42a069c08b002e 0x224432e410b8662 0x168e14587688983))))) (q (q (q (q (w 0x5aa31fc0bb0af9 0xf2a321c00d0012 0x159a31fc57b0c7e 0xc34425464786ca) (w 0x192602881cc861b 0x136414f829d02f6 0x144083464d909a 0xa7a328c29d053e)) (q (w 0x18e232cc3cb0172 0xa406f46398b4e 0xfc2330c26904d6 0xdca331c5b310ba) (w 0xf74488466590c2 0x15f41ef85828cf3 0x1c5a33ec95b07bf 0x1dbc22884790c5a))) (q (q (w 0x12243b98729091a 0x256c32c858288f3 0x122c093867d0cb3 0x257233ec0d30912) (w 0x2342343c3dd07ce 0x1a262b1856903ba 0x19c2346c8470879 0x115c167467185c6)) (q (w 0x24a2348c43d087e 0x1c5c257862d0d3e 0xcc422884750cf2 0x1bc09486908d2b) (w 0xdb41b782ed05ca 0xe2410f84ac80df 0x21040ce806f06fa 0xf7c25789290d42)))) (q (q (q (w 0x1d243bb895b1142 0x1dfc39486950662 0x122c3b8877905c2 0x12243b9848d0ede) (w 0xa72094c0d30efa 0x87e34d85190372 0xdf41d2825f06dd 0x3bc035812a84bf)) (q (w 0x1c5c37480c70d23 0x4b40ab815904de 0x97c34484ad09b6 0x12bc10f86170cba) (w 0x228415a83df0ed2 0x1df4198872912b6 0x116431646958b8e 0x4a434386948d3f))) (q (q (w 0x1dbc3bc82e10cfa 0x34c2448773091a 0x21342cc85dc8253 0x1de417081290f0a) (w 0xf6c1f1895c8253 0x4a63bc82e10252 0x1c5a343c06b06dd 0x11e4037869f02aa)) (q (w 0x24a432e86a1033a 0x256c32c84af043e 0x10cc16d87490eee 0xcc4394848b0ee2) (w 0x4a43be848d0ede 0x2d41e5415581a6 0x1934137857f08f3 0x19362a584f909b6))))))) (q (q (q (q (q (q (w 0x1c5c37480cb0d21 0x4b40ab81590dfe 0x87c30b864d095a 0x228415a84af0ed2) (w 0x19f43bc895b0cb2 0x1ca43b885c70866 0xe74069877d0662 0x12343b781550efe)) (q (w 0x55609482db0916 0xa7c163821b0c91 0x1bc1c486e9053a 0x87c350865d033a) (w 0x228425783311252 0x19643b7872912b6 0x122c24684a70ee2 0x4a416d87490eee))) (q (q (w 0x1dfc0aa877d0866 0x1a642e8406f81a6 0x24e2326c559043f 0x2406f46598b0a) (w 0x8741358597001e 0x24ac14585c10446 0xad43b4842f09f2 0x122c394895b1142)) (q (w 0x228a217c67d0ef2 0x34007867d8012 0x1a561d6857e8d23 0x554037839d085d) (w 0x1922037c12905b6 0x177c14f829d0a8a 0x63c14b415588ee 0x5521cec90b04d6)))) (q (q (q (w 0x1bc3c280d312b6 0x13e42a5406f8252 0x4a634d851281a7 0x228a0aac3ad07e1) (w 0x6aa217c0d901b6 0x1adc32f406f80de 0xb3232fc56d0a97 0x152c1b746998776)) (q (w 0x14a42e7454b8ade 0x10ec44983f08d37 0xedc20a80cb0d47 0x173c41c836c8d5b) (w 0x1df235fc52b0662 0x12bc294852b0cb6 0x1adc369856d0b9e 0x3bc21d86751086))) (q (q (w 0x12343b88729076e 0x11d438b84510916 0x1e0c2c384690ee6 0x11cc3c2806f0f02) (w 0x1b163bf877905c2 0x173c25785290cb5 0x210c35b86d30ada 0x198a363c43b0cea)) (q (w 0x9c4162466381a2 0x1f6427485b11142 0x10ec36386750d12 0x1dc439483b701de) (w 0x128c245848d094a 0x11443c185870d8a 0x11d438b84730f0a 0x1de417084690ee6))))) (q (q (q (q (w 0x1972234c06f0f02 0x14ac08583310252 0x1dbc32d877d0962 0xa2c43941298ee6) (w 0x128e09185c288eb 0x128a2d1c2b50b45 0x1de417083e707c2 0x19c435f446988d2)) (q (w 0x161c3bc877d045e 0x128e3bf87810f06 0xb1a338c6410579 0xea404ec11f013a) (w 0x1c5c4508157095a 0x1b1c39480ed01de 0xedc2198469091a 0x1a2603787810b0e))) (q (q (w 0x19f235fc1571141 0x3f414281af0436 0x1da416282c701fe 0x1de445082b5013a) (w 0x12341d4809d8e52 0x116438b86bf095a 0x1e0c23487850d12 0x94c0d786908cfb)) (q (w 0x214416282c70bba 0x4aa344c7791142 0x1ac362c3f110ae 0x1bfc37484150196) (w 0x1c5c07788a102b2 0x1ca4344812d0d7e 0x11a433e848d0ede 0x1bc3c083b70f06)))) (q (q (q (w 0x1b3e24587708cfb 0x76c2a6467d8cfa 0x1b5e29086d18a4e 0x1c5c3bd84590945) (w 0x1e14427809d0252 0x10cc3c088a10d12 0x1dbc1be822f0efe 0x122c24687710752)) (q (w 0x19f40378469095a 0x4a613882c2813b 0x3bc1d4c891087d 0x55c1f887170cce) (w 0xedc20a83310196 0x1dc43b787291142 0x1e0437f848b091a 0x1df43c1809d00de))) (q (q (w 0x19b43bd409d8cfa 0x19f606883f08947 0x202c25784e90945 0x237c360856d0b5e) (w 0xfc42c3866710b6 0x1ca434480cb0f0a 0x1dc40378781091a 0x1b8601281668947)) (q (w 0x102c3bf84690945 0x10843b883b70dfe 0x1bc3c0877905c2 0x198a251c09d0f06) (w 0x116448b466384f2 0x1c5c39480ef0d5a 0x1dc437f84a30d7e 0xb8404e842107c6)))))) (q (q (q (q (q (w 0x1e043c184690ef2 0xb94166409d80de 0x9d412f80f505da 0x19ac2f9883d0256) (w 0x32c09a83f10cde 0x1d243bb86ff082a 0x1ba4035848b0ee2 0xb841e78729074a)) (q (w 0xedc246876f0ef2 0x11a42458771095a 0x1e0c04e806f0f02 0x19b4111898281eb) (w 0x13a4164826b04d2 0x16bc11684af04e2 0x1b042b8856d0b66 0x161c333885b11be))) (q (q (w 0xad43c283f10ed2 0x123439486890196 0x1e043b883b70816 0x108437f846900de) (w 0x3d4450877905c2 0x1b1204ec09d0f06 0x1ba4065806b01de 0x55c0ac87170e52)) (q (w 0x1bfc20a88a1025a 0x1b3c1db848d0ede 0x19aa07ac06f0f02 0x12c41f7851308de) (w 0x97e1db833105d6 0x2763c180f50139 0x3d6175806b10b1 0x228a04ec09d0355)))) (q (q (q (w 0x14bc42542758162 0xa2c16242cd8a62 0x228415a8769074b 0x87416344218e52) (w 0x1086210809c8947 0x116407785850d8d 0x55c14587170b86 0x1dcc43987291142)) (q (w 0x12b41db8770895b 0x10a403787810916 0x274210877905c2 0x167c1ba406f8ee6) (w 0x123403787851142 0x21cc3bc82e10852 0x19cc095406f813a 0x55c38b80ef0d3e))) (q (q (w 0x1ca445080cb00d6 0x4b43b7848b0ee2 0x123432286e90dfe 0x1bc3be87730842) (w 0x1e142cf85dc80df 0x1de4170846900de 0x10ea037c489013a 0x19d204ec0ef08b2)) (q (w 0x1de434844218d6e 0x11f423f82e088d3 0x1484193843888ff 0x12b600b84b9075a) (w 0x13d42ad81a30b61 0x19ce29585ce8c8b 0x1592344c9650f05 0x1482348c567063a))))) (q (q (q (q (w 0x9242c8469f8972 0xef42bd42498b6a 0x9242d745918b32 0x1b162cd857c8493) (w 0x119a363c153058d 0x1482233c61f0cf6 0xcf233dc5350682 0xfe1b8836d007e)) (q (w 0x19ca19ec8370935 0xb5c2a646738b0e 0x1a7c293808b03b6 0x216c1f846e78972) (w 0x139c18b84e08e2b 0x1d2e3ee849a8e4f 0x1d7e26c84bf130d 0x196a3b0c101053d))) (q (q (w 0x1d8e25c869f06b6 0x72c3b2c0ff0541 0xd2400583ca8ed7 0x200617583ee8fbb) (w 0x9a2406c1c10541 0x22541b7480f8476 0x206e40e85589027 0x66a413c28b0585)) (q (w 0x20b627084df005a 0xb8241bc40b093d 0x19b2211c4270846 0x1fe241cc4df062a) (w 0xb823fcc3e106c2 0xa1c2e0484f8a72 0x14ec2ef48558b42 0x21662d085dc90af)))) (q (q (q (w 0x90242ec063013d 0x218614e82a1016e 0x364436c23904dd 0x21ce118829e90e3) (w 0x1ba43cc50112f9 0x1482446c2d905b6 0xf446b4895897a 0xece1d98698807b)) (q (w 0x9ac0c7823108d1 0x72c0e0842f04da 0x126c422843c8d33 0x22661fe84de908b) (w 0x5a400c3b71001 0x12e418a883907f2 0x70414e40178ffe 0x12dc41643f98476))) (q (q (w 0x22e6486849c9073 0x15fa216c2d70859 0x176a46fc597046e 0x8ec4c248fb8a82) (w 0x24460d9850a920f 0x137a48bc5850b81 0xb4c0dd491985f2 0x2ac2d482ef0c9e)) (q (w 0x10e421d80190082 0x18d2169c3f107de 0x194c19d42ef8bd2 0x13e4455433b8f92) (w 0x14ec2ed464f8a0a 0x19f6208867c8ca7 0x247e1c981470939 0x156219dc0410675))))))))) (q (q (q (q (q (q (q (q (w 0x249e24e8925921a 0xfc41f780190375 0x6ee1db82d28033 0xb4e19384cf1129) (w 0x120a402c8050935 0xb4c21c489585b2 0x216c28883b70376 0xf0c17042d39086)) (q (w 0xb5435e858e9257 0x17542e7824b07b2 0xe561ca88e287b3 0x15fa2c7c22308d1) (w 0x11f42ee48e38b0a 0x126c169867e88fb 0x1af616a86bc85a7 0x24de2aa890d093d))) (q (q (w 0x13cc49fc975093d 0x184400c4941871e 0x25b435d40198f92 0x250e1b182e08c23) (w 0x156a4a5c2db0a91 0xe4c2438959921a 0x257e1db83f092bb 0x198a4b1c82b053d)) (q (w 0x170a4b2c587076e 0x210435049678b42 0x163e10e858e92d3 0x156c4b5c1fb0585) (w 0xe1424f86850be2 0x11844bd849a92eb 0x25e60d982c292ef 0x4b427489750edd)))) (q (q (q (w 0x25d620585bd058a 0x1df40dd84ad0f01 0x142c294852b099e 0x1db40fd81b30aae) (w 0x6ee274877f0e92 0xb0a256c95b0f01 0x216c42185f10376 0x255c24d867f0d0a)) (q (w 0x124c24887710ee6 0xb14096897506d2 0x1e143bf85bd0b6e 0x6ee18f840b0eea) (w 0xc7c28781b30131 0xf8c1dc41bb8376 0x21f24bac5c10b7b 0x9a43b4497b92b6))) (q (q (w 0x260e394895b056a 0x26164bd8469034e 0x24961c98925090d 0x37a4c3c3b90b81) (w 0x9ac1ff80290162 0x1ca415a876904d2 0xb0a4c4c251053e 0xf8c4c483b9130a)) (q (w 0x26160dd84750b82 0x162c425c2a91095 0x17541c5838f09ea 0x21ac2ac85570b9e) (w 0x126c34286810be2 0x1c5c23484610486 0x1ba411081530436 0x1d243b68777124a))))) (q (q (q (q (w 0x126a121c12d03f6 0xaac2e9497392e6 0x17b4166863d08b6 0x1f642d9864504fa) (w 0x1a0434185f110d6 0x1bfc1c984870d0a 0x1ddc08481530dd2 0x14c415c87490eda)) (q (w 0x116e09685871282 0x15bc1da825902c5 0x1a3c31b81650ada 0x59616685ef0bce) (w 0x202c2d982a709ea 0x21ac3ec85d30b5e 0x19fc3408683118e 0x116c38b84610936))) (q (q (w 0x1db43bb85871282 0x14c4295812d0e92 0x260c0d3822884b3 0x1a7a1dac15312f6) (w 0x5e3ff801706ee 0xe3c16682830dfd 0x16d42ad858d0b16 0x5c3bd84eb1016)) (q (w 0x1a1434185f10fb2 0xed438b84610936 0x14ac3be82590f02 0x7ec09682430a52) (w 0x1db43bb82c3058a 0x1dd4205877f0e92 0x86c37440178f06 0x1bfc142882908d2)))) (q (q (q (w 0x1ca40d782b50ed2 0xe3e163840b06ef 0x161c2d986cb1076 0x14541978184876b) (w 0x102c1da8780865f 0x621dac77f04e2 0x124c3b8895b0d2a 0x15641c2838b0ede)) (q (w 0x16142c6858b059a 0x16cc27584f509e6 0x216c2f887d90b6a 0x1ddc33f86850d06) (w 0xe3c00cc7490eda 0x1dfc138840b076a 0x16d21c5c2c703f6 0x17521c7c5d50aa2))) (q (q (w 0x18f432582ab08be 0x73c2f685ef059a 0x13d4279858d0b16 0xa242da85b308d2) (w 0x1da443587d9050a 0x121c15a86810d06 0x4240a986e90e52 0xae43a4876d0eee)) (q (w 0x56a1dac12d04e2 0x18d4103845b810e 0x642ea81d30bd2 0x16342c58781059a) (w 0x16cc27a84f30b0e 0x1a0c43587d90b6a 0x1c5c23089730d02 0x5c138838b076a)))))) (q (q (q (q (q (w 0x1ddc0dd89850f06 0x1e143bf87490eda 0x5e20587750572 0x5920ddc35f00c1) (w 0xaa415384f509e6 0x173c2d985af1016 0x231c2c385d30ce6 0x1f64340886b0cfe)) (q (w 0x9642e741658d06 0xa0c2da435f8b0e 0xcbc3be438b89ea 0x16c1ab83270dce) (w 0xb4c3c0432f840e 0x12442cb87710ee6 0x1ba410d84690926 0xe141c9877d0ede))) (q (q (w 0x155c2ad85290a56 0x17142e184e90366 0x1a142f887490eda 0xb4e0fd812d0936) (w 0x9ac01481cb04e9 0x260c3be829d053e 0x90c3c0852b12b6 0x1da4169878306be)) (q (w 0x1a044358729056a 0x1dfc161812d0936 0x1e143ba8017058a 0x124c208877084eb) (w 0xb4e1c2876f0dfe 0xd5e34285f10ab6 0x13a41ab82d30939 0x1a240fd812d0b8a)))) (q (q (q (w 0xb143bf82750586 0x90a13ac775002e 0x17143c1841d04b2 0x7643c082290366) (w 0x40414f82a112b6 0x1c5c0a986ff0586 0x9d422984610ee6 0x1dd43c2877f058a)) (q (w 0x643c04017802e 0x1a0c3ec85b30b0e 0x21ac3ec838e8033 0x90e34086830032) (w 0x48c3c1801906ed 0x9c43bf82c703f6 0x48c23a86888247 0x184c0c0832e8247))) (q (q (w 0x1dec347864b0c6a 0x162c2f785e90bce 0x154427584f30aa6 0x16d42d98781034a) (w 0x1f640e98165054e 0x1a0c00c8717117e 0x90c1da867f0d0a 0x1d243b687770936)) (q (w 0x9c415c87850efe 0x48c23a8783025a 0x663c28775002e 0x59639485a30f05) (w 0x642308717076a 0x1dd400b81230efe 0x10740b240198f0a 0x1dd400b86ff0032))))) (q (q (q (q (w 0xa405a8166802f 0x7dc0cb81268033 0x7141504123838e 0x1e7c20a870082cb) (w 0x90e0e382a28303 0x7d212cc3310f1d 0x343a7427580f6 0xa82169c795001e)) (q (w 0x115449a432f8202 0xb4e00482d286af 0xd7e1f183db0af5 0x1c021bbc07903ed) (w 0x71c150438f8196 0x117e25e8526876b 0x7d223ac4b906bd 0xf6c1e544f5841a))) (q (q (w 0x154e0c584e08aa3 0x233a1edc3db08f1 0xfc4274847990b6 0x174e2ee87a08b47) (w 0x175621f889307dd 0x174a2f6c2370539 0xd222e9c45108b2 0x184e293852306ba)) (q (w 0x92231ac88b06dd 0x1e5416942498d7a 0x18de11f829e85a7 0x18f634f84b90da1) (w 0x191611b85970af9 0xa72344c18b03e5 0x1caa347c2a1016e 0x1e3c1a1878b0d0e)))) (q (q (q (w 0x222419380ed1266 0x40438c46879086 0x127422984610f1e 0x7ca343c6870cfe) (w 0x8043b481f5004a 0xdbc3c5469583f6 0x23d235ec06500fe 0xe2437546d186ca)) (q (w 0x14a42ac46e78f36 0x1a4e349856e9117 0x9b2449c0b302d5 0x59c0fc48cf832a) (w 0x6b40cd48f582d2 0x1c1a0cdc4df09ce 0xd9424149418286 0x160a4adc5dd0bb6))) (q (q (w 0x87c2ab4973824e 0x17142e184e90b0a 0x25ee45a87ea843f 0x139a4c1c2510bb5) (w 0x17424c2c025004e 0x16446c48d591aa 0x2f408848d980ae 0x164c49c498981e2)) (q (w 0x76c23b8548931f 0x11de2ed85dd053a 0x17724c8c5390bb5 0x2644211863f0882) (w 0x11061af85930af6 0x164c22084cb0bb5 0x132432986428883 0x170c48a85bf049a))))))) (q (q (q (q (q (q (w 0x15f42bd80bb0882 0xd7429344418b26 0x1c437246538a46 0x1a4377407180da) (w 0x1bba034c0710e62 0xe242ad4071870a 0x24de1c289369323 0x127a045c2b30115)) (q (w 0x264e1c286358c6a 0x122421684490dad 0x15ec1af8441078a 0x10b41fb863e885b) (w 0x1702216c35f0af6 0xb8428388b7035e 0x19140e084cb0c86 0x19ec22485210a4e))) (q (q (w 0xd7c21683f70c7e 0xd7e2be857b0176 0x22a216c5370a45 0x14c0b5898503ea) (w 0x148c0ee85270542 0x190c0e0842d11fe 0x2ec2e18915049a 0xd7c2df84c90afa)) (q (w 0x112431f408b8af6 0x124c06a44498af6 0xb6422483c50542 0x70432985270116) (w 0x24542e1824d0c86 0x2ec1af85bf0992 0xdba045c57d0af6 0x206c3fb40d5870a)))) (q (q (q (w 0x149c29183270a52 0x263421e435f870a 0xadc25643c588aa 0x6142d386308893) (w 0x340048622830b 0x82400444ad8fd2 0x82432145a7841e 0x159c3cd4623841e)) (q (w 0xdba318c37d0712 0x1b5e21e84c18982 0x240b4816703e5 0x103c49a47f7801a) (w 0x7cc02586e09037 0xcc41e246e183ea 0x263634786e091ff 0xa823fbc00f0fed))) (q (q (w 0x26560de898d931a 0xab24cbc73b0fee 0x1e1e3c382ad8562 0xf3622283dd0799) (w 0x1cec004800d0c41 0x23cc40e836e9333 0x26624cdc3890662 0xeba4ccc73b001e)) (q (w 0x177c4cec5db07ce 0xcc434688f0933f 0x238647085b08d1b 0x8ec3a188a50d6a) (w 0x16c24d0c745045a 0x268414e48d591aa 0x1d4a4d1c74509d6 0x71400489a5801e))))) (q (q (q (q (w 0x20ba4d3c7af037a 0x344d2482f85d6 0x1b824d2c7af0012 0xf7c25f49a9841a) (w 0xd8c46849ab8afa 0x1a324d6c5650ad2 0x108421e49af88a6 0x20142d944218ade)) (q (w 0xe1c19889509363 0x26ce39382fe92a3 0x149425783270a95 0xbac3d3454b8a46) (w 0x6a40f949b58f62 0x267442b49b7835e 0x1fec26a499d8a76 0x206e1db881a9373))) (q (q (w 0x2542475c8eb075d 0x6f415049bb88aa 0x26fe126829c937b 0x1f0a475c8eb0975) (w 0x1c8a4e0c3870726 0x156a391c45308aa 0x14dc45648b99172 0x1c424f49c382fa)) (q (w 0x8044924071890e 0x271e1d08568938b 0x24c24e4c38706b1 0x19fa4e5c14d0726) (w 0x25a41b745f58bea 0x27360c9826e92d3 0x273e14782910011 0xa824e8c387093d)))) (q (q (q (w 0x11843ea49d3837e 0x15c238ec7230e3a 0x259233ac6750d6e 0x1b44314723882a) (w 0x257a036c2eb0712 0x12c43cb48039006 0xdc4444831090c7 0xc461c1803509e2)) (q (w 0x1abc1b883090ab5 0x25c30086031112 0x152204bc389006a 0x176c0e3838386ca) (w 0x18064df84f18bba 0xad437d496584a6 0x51c4dd49d58e02 0x1d3c15a8620828f))) (q (q (w 0x266415a82d28e9f 0x275e0e386129377 0x23124ecc1c70a4d 0x220a462c3310712) (w 0x1c743f049db8a52 0x1cdc15a87908e3b 0x1e6c15a87408fc3 0x51435a89b093bb)) (q (w 0x1d143898743083a 0x2786163878693bf 0x278e2d984150e65 0x18de31b80b90afd) (w 0x1cca4edc9db0e7d 0xe0c2ee49e58916 0x279e12983838bb6 0x1e1a4f4c4930f15)))))) (q (q (q (q (q (w 0x107449249eb858a 0xe24246878a93db 0x12bc27484e093df 0x22fc3ec85150b6a) (w 0x27bc2ac86a50d52 0x20c629588310f2e 0x10544f7c48b0f19 0x14ac4f687911062)) (q (w 0x6e40e381e90f32 0x1e7c13889d5137e 0x85437581fb051e 0x21d43c3821713ba) (w 0x20c430087a09063 0x85410b86eb026a 0x5ec15a89d510ea 0xb1c3c389eb04a6))) (q (q (w 0x71c4d646018f0e 0x83c4dd483183e6 0x21d430089e10412 0x259416246018f0e) (w 0x27ae246873093c3 0x27b61c983890e6e 0x1b6c2f889f18ab2 0x122424583ca93e7)) (q (w 0x123422987e093eb 0x23140ce87310876 0x112c28a87350d42 0x26ac2bf84af075a) (w 0x231607687470a56 0x1ccc4fbc48b0e6d 0x1c8e391845313f3 0x4043f084610e25)))) (q (q (q (w 0x19cc39187350912 0x1d1c39588c50e86 0x53449247238e8a 0x1c8c46948c5883a) (w 0x27541478253049a 0x1d1c29581b913e6 0x26ec162873f13c2 0x85c4ee8209041e)) (q (w 0x21d43c382150dca 0x93414e860103f6 0x82410789bb058a 0xa72391c78710ea) (w 0xb141268723104a 0x83c4dd860103c2 0x7863c388750412 0x18064c2819703ed))) (q (q (w 0x2664391c18906ed 0x20960de81c502d2 0x7cc03c807702cd 0xb1a412c82503ea) (w 0x15620f0c78703c2 0x7da4edc8f313b6 0xc824f9c0230052 0x15942e081b706c6)) (q (w 0xa3428281870b8a 0xc860ed8998836f 0x6de2b081b703e6 0x9b413489f31125) (w 0x84c106899893f7 0x2134236848293fb 0x27fe1f3847f06c2 0x28060ba817b132d))))) (q (q (q (q (w 0xc7c4104a0383ba 0x1712502c5c10b86 0xee41f182d91042 0xd4c18643e3940a) (w 0x15540e981a3048e 0x68e2ab85d10b9e 0xa0c13e841f0599 0xc3626a873c848f)) (q (w 0x2086399840f1011 0x9a2503c2db074d 0x27f4128892f03d2 0x282615c87871142) (w 0x9444978051053d 0x28360ca88769417 0x283e0ed81dd03e5 0x155a508c3850939))) (q (q (w 0xd842414a1389d6 0x176c4ff85de942b 0x83410e88a093ff 0x1cec4ff85410d22) (w 0x16842ed46918a82 0xa3c143878693ff 0x10cc24183e10b86 0x1cda50bc109092e)) (q (w 0x1cd43898a17109a 0x15a4281846d08fe 0x21641b285a10e76 0xa3c3c34a1793fe) (w 0x15743fc85be9433 0x215450c47f98e76 0x285c2af85a10b82 0x168442c89ff0ff2)))) (q (q (q (w 0xa4414687868ff3 0x1bea50bc5c510ab 0xa441614a19829e 0x16962d286fa9437) (w 0x215628288550b81 0x61c2b281b70ad1 0x141415688a10426 0x88c16141b78572)) (q (w 0x21542dd81b70e5a 0x1fe44cc8505142e 0xab61cd815a836f 0xa7c0288637020d) (w 0x7323fcc237053a 0xa7414f805111ba 0x21d242ac5db0a66 0x2376118824d110a))) (q (q (w 0x11b439883310e69 0x22fc1d1839b0a2e 0x126408b867f02b6 0x158439b839b858e) (w 0x21540dc837d111e 0x1cec46e829d053e 0x1ccc20a854f0b8e 0x177422887450df6)) (q (w 0x176c299873f0a52 0x16043a14499836e 0x158649a881b075a 0x12bc2b084430e69) (w 0x126c33f88bf0a2a 0x1cfc2288415029e 0x2c4137456181da 0x11ec4e3810703d2)))))))) (q (q (q (q (q (q (q (w 0x158439b891308e6 0xa7414f81b9038a 0x1cb445087870462 0x176c29485330932) (w 0x1d1439d87330bba 0x10f2239c6fb036e 0x1cc439a84998662 0x19fc24984431086)) (q (w 0x1144396814f0936 0xdf41cd456181da 0x10742b08855042e 0x1440e6848b0e6e) (w 0x1cec14e829f0372 0x114437d81b70e8a 0x14cc39f85290bba 0xe8c17041b78bb6))) (q (q (w 0x6de0db84728737 0x1c4a1ccc3990559 0x1542152c2a50202 0x25bc2c144738846) (w 0x12442a845618972 0x62c43a45518176 0x165c4cc8581831e 0x194c2b085510afa)) (q (w 0xcfc34f853d0972 0x11d639d847505c2 0x15462bd85510af9 0x15442db847509c1) (w 0xbc417d82f90972 0x154625b899888eb 0x18fa42ac4b90b2e 0x223e25c82db0922)))) (q (q (q (w 0xd1444784410c79 0x15f405280bb0c42 0xbe425c847510aa 0xcfc49540a585f6) (w 0x76c0e1869f0c42 0xbc417d873b014a 0xb841e18620814b 0x2942938653068a)) (q (w 0xbc417d84b90e76 0xb842b08652814b 0x1cec052857b0b2a 0x29617882fb0972) (w 0x10ec20684130675 0x216c42183ef0872 0x1c4c22c85cf0da6 0xf2405c87350242))) (q (q (w 0xeb439987390e5e 0xf0e24883ca8677 0x2bc31f85850675 0x1d1c4a983c30792) (w 0x14a41b283670a72 0xb6c1a8833f0d3e 0xda425c85110e76 0x25bc29340af8e8a)) (q (w 0xd14415433b8972 0x2bc17083df0676 0xbe417d82f1014a 0x29617184b90e76) (w 0x1cdc39683850b49 0x1cc417184890586 0x254a057c0a50e66 0xd2416d84b30bbe))))) (q (q (q (q (w 0x6cc3a080af0ec6 0x266433684fd036a 0x70439582fd05ee 0x1cec11b823b1056) (w 0x15428f80a50972 0xbfc00383ca815f 0xbf41e3862085e3 0xb841a082f085f3)) (q (w 0x196c1e48620867f 0xbe419f82d705ee 0x154057858307be 0x29425c873b0a3e) (w 0xf241a38620815f 0x7fc1af43418fba 0x122416187370e5a 0x62c394893b0692))) (q (q (w 0x1d044cc81a9034e 0x254c12885330a76 0x1c9c1a0857b0b06 0x1cec16c82f505ee) (w 0x148c052873105c6 0xd7e25c80af0ca6 0xf0e003848f05fd 0x19b40ba842d0a1d)) (q (w 0xf0c31082fd0322 0xefc2bd859d0b32 0xb8429180a5068e 0x1cec057865306be) (w 0x8ec41643c38972 0x2664216850f1406 0x194c17083df0a46 0x1382220c4b90e76)))) (q (q (q (w 0x5d42a684fd0b02 0x16442bd859d0882 0xd2400282ff077a 0x194c1af82e10786) (w 0x12e439d80af0a46 0xcec1ef40af814a 0x72c293433b8972 0x254a1afc4b9015e)) (q (w 0xbf417c833b109e 0x2bc34f84b90e76 0xbc429c89528677 0x642178c4b905c2) (w 0x149c34f81db046e 0xef625c83df05b6 0x15541c0837f0491 0x19ac42d85f10d82))) (q (q (w 0xeb437d841507de 0x14cc2cc87410af6 0xbc41e783bd0b8e 0x1ccc33682ff09d2) (w 0x1cbc39d835f0676 0xb8c25c856b0e72 0x14a43a280a50e62 0x642124c0af0d3e)) (q (w 0xefc2bd859d0b32 0x104c30f419185b6 0xfc1f78655081a 0x1554352888910b6) (w 0xeb404f86e50712 0x1d0428789530366 0x19ec1b383630a72 0x840c882e106a2)))))) (q (q (q (q (q (w 0x19b417f84e9130a 0x1ce4397873b0e66 0x29439882e30a22 0x1a7c0ed85290e8a) (w 0x10cc25c80af0a4e 0x86124848f0492 0x254c05b85d7089d 0xfe1e4857b0b06)) (q (w 0x1bec05bc4150cc5 0x8fc2c183ad0323 0x166c4cc818f0e56 0x12e4293869f03b6) (w 0x9ac39542498b0a 0x6437d84150cc6 0x254c25f83ad0176 0xfc31f85850492))) (q (q (w 0x1c9c399835f0c42 0x8416c82f505ee 0x1cec3a280af0d3e 0x76c2a840218972) (w 0xbdc1a0869f0a4e 0x29425c82d7062a 0xfe01085970b2a 0x194c34f85010641)) (q (w 0xfc170833f0cda 0x29425c873b05f2 0xfe01085970b2a 0x12e44cc85011315) (w 0xb8432981c10042 0x842cb85950e76 0x20aa057c4b90b06 0xfc2c180af05ee)))) (q (q (q (w 0x8ec045403f8972 0x8425c803f0afa 0x100c27f82fe807f 0x1cec2bd84730b7e) (w 0xd1c329800b000a 0x8401f81c30a4e 0x1712057c0a50972 0xc5427f872704c2)) (q (w 0x194c057859505c2 0x8d44b089990386 0x12e4010803f0e76 0x20e45018998815f) (w 0xb8418a84ff096e 0x165c4b785230ca6 0x1425c873b0b2a 0x22c0578021007e))) (q (q (w 0x8601084b9015e 0x194c17082f50681 0x14052873b0a4e 0x841ef8583007e) (w 0x8601f81cb0972 0xfe29a84fb05c1 0xfc28782d70c79 0x15f41ef85970b36)) (q (w 0x1a7c0cd8999046a 0x1402a81c90386 0x12e427381ad0e76 0x15f2052c0210ffe) (w 0x9ac43a40af846e 0x1cec2ce89530032 0x2bc12882530b36 0x8427380a50c8a))))) (q (q (q (q (w 0x64439940bb8972 0x2ec0cb8621078e 0xeb400c826b0e56 0x944129859b12a6) (w 0x2bc3a285850b3a 0x12e4273873b0c8a 0x159a052c0a50042 0x7044cc40bb8d22)) (q (w 0x12e427381ad014a 0x2ba052c0210ffe 0x14ec4cc81918b36 0x843ff84e7035a) (w 0x70e25c80a50a46 0x280c0e4c23b10e9 0x143c16c84d90afa 0x843ff84e7035a))) (q (q (w 0x70c329854d02f6 0x70e25c80a50a46 0x13fc17085950115 0x29432980210ffe) (w 0xf7c11d873b0972 0x1cec0e184ff05c2 0x29432980210ffe 0x8dc1ef408b8972)) (q (w 0x22c216803f1332 0x1ffc27381ad0e76 0x12e405285230042 0x54c02380628043) (w 0xb5c18c80a3013e 0x86c0d98998807f 0x22e1458268808f 0x1712051c8bb0ee9)))) (q (q (q (w 0x103c40f40a58516 0x1c3c20887de8387 0x20643e341c38386 0x83c14482c8846b) (w 0xedc32f810a8493 0x8d43e5410b8962 0x188c16141c38386 0xbc610482c2846b)) (q (w 0x85437283931171 0x2214161874103f6 0x7dc02681f285eb 0xbe61b3806085ef) (w 0xc66111821d1331 0xc86148828f1331 0x15ca19dc0d10df5 0xcfe1db895f0c22))) (q (q (w 0xd060d981ad03ed 0x24b21a3c2b50e7d 0x17140e1435f85d6 0x62c3fb437f8816) (w 0x224a1c0c4c7024e 0xef614f82a1038a 0x4ec37281510e6d 0x54627587968277)) (q (w 0xf6a1c7c38f0f19 0x2e41e643bf87f6 0x12602481ba8787 0x27320ddc00f0c85) (w 0x131c1f543c981b6 0xf3e0bd899c879b 0x27820b0c1610309 0x22d4502418582f6))))))) (q (q (q (q (q (w 0xfae0ba89c287b7 0xc42166c4c30599 0x1404242e785ce 0x8fc31b40838106) (w 0xb9e20f82e6810b 0x1522188c1c70d31 0x10431c43ef83b6 0x2ac067824502c6)) (q (w 0x15cc2b6843b0872 0x33e25883b712be 0x6ec3a78189115d 0x21d415089bd038a) (w 0x17fc03941638f0e 0xfcc09580150bca 0x56c20880cb010e 0x4b43a687890e02))) (q (q (w 0x1cac42d8615092e 0x94c16140738566 0x1a3c0de81e905a6 0x13642be42458316) (w 0xedc1ab42d387be 0x19c176837087f7 0x85410b86e680cf 0x103641d849a85db)) (q (w 0x1bda209c2850585 0x1fda21cc7c5070e 0xa143fb44418826 0x13a44d644738512) (w 0x12ce265865a88eb 0xa1423444c385ba 0x132c2b244fb8512 0x61c45644fd8992)))) (q (q (q (w 0x27243764511832a 0x1a0443588f08a6b 0x15860ca83da8aa3 0x127c03889c10de9) (w 0x1384393850e80e3 0x165624487348b03 0xfca1acc38506b1 0xbac275847988f2)) (q (w 0x16961c2835e8b3b 0xe2439b81590dc9 0x18ac0af45bf870a 0x179646c811482bf) (w 0x17522ffc4551089 0x1f431045d5876e 0x53437d461580fe 0xbac44e873c8c3f))) (q (q (w 0x12ac2ee462b85c6 0x148c329854c8c6f 0x3400788f48a9b 0x18e6104820f0b4e) (w 0x24006800f0c5d 0xa14145863d8fd6 0x139a31fc1af0412 0x12f429146439366)) (q (w 0x195619885188ca7 0xa244cb465b917e 0x197e4428217050a 0x277a331c1c71319) (w 0x21407e81030e3a 0x6d44cb825311a6 0x1a3c0de8321135a 0x85c33186fb04e2))))) (q (q (q (w 0x18840e2898c8cdb 0x26c2336c2170cda 0x19b43f0467b883a 0x6f44d482a08cdb) (w 0x40439a4691800e 0x126c23084530e26 0x16d446986cb1076 0x13a40da841d132e)) (q (w 0x1a4419089ad0e8a 0x9c409687470cda 0x1f8410b86630df6 0x1a6640285b48cdb) (w 0x6dc2ee84e908a2 0x1bec20e827104a6 0x17742c288088d3f 0x56c2b4811706fa))) (q (q (w 0x1a7c14a8825036a 0x1074138812d0532 0x1b9e37d87e10e8a 0x114423889510e69) (w 0xdf440485850bba 0x19403f85690e62 0x58c0da86e502b6 0x234c14f8295104a)) (q (w 0xc843a2841d0dce 0x13f40038691131a 0x1cfc37d8271025a 0x19b43f082170cc6) (w 0xdef 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,9298240000218438680622),(12,116009685147786),(14,125730867955240634914242567),(16,133606435250206),(25,693282995252667918627511648273),(30,16617053857906804222867419894030376966),(31,4219238909606520932819894937985166),(34,129660024460957366941220875),(35,8597052032044659515422),(36,111611974123661),(51,12322816898391328563207),(52,113259361722383),(54,279805581965369832402776670225),(55,1013422079767593006),(56,106394327491063442544721952),(57,562176713356148661277440600423220889403402),(65,113261375783055),(66,16376553619),(69,1121502422369714342),(75,279798327856874156190974746638),(76,128106058088617),(78,12765709898993713274909),(80,896317493198766215),(81,9150593984535890436142),(82,1121523865061171383),(87,134156727894197),(91,4464634531228745654297),(93,9335137998561414062110),(103,276898478962457506218146157910980581873304172648218649),(105,623997044324487282064988283088),(106,12322934001327489499150),(122,2089306092920087586909012038434833),(133,287236849679589296934451019855),(142,869295345343209622),(145,8375614539217297850503),(146,13208413754460270772294),(147,15705358563),(148,12953452601),(157,123154966519841),(160,3122240455364105195389349438561857214248787978),(163,32342344752912628822712334),(168,8486321995566612815926),(170,1540347076943732758),(175,14462490573459618586630),(176,19948973322278186973741062),(177,68915487143623042788376718),(178,11745312907),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(192,1116992769119412278),(194,9335133471322622255264),(200,139104530219189),(205,8523413684433464967302),(206,3514715),(207,1035927981128999046),(209,34714767393885933500583382057903757640672481845282),(213,123706735804462),(219,626471413245774489637916868638),(221,1026919683100868776),(225,136354475982937),(228,16308920494),(230,1053937981860438154),(235,130870204740245898366631948),(240,1491104),(254,13577348635934796931113),(271,616559428347343398083389521968),(274,215426352766793142379607146513),(275,101167352135815),(279,16242262243),(282,68915892990007614341767314),(288,1089971177462849682),(289,129204563075226),(290,606660441837182043337954320438),(291,170161290326087664951897333753144326504473),(292,869295345141883040),(300,8043600130098720235574),(303,284758853980834210783664201807),(314,932341891634380945),(338,8080372030950865346590),(342,8892339564757392826524),(345,1490991),(357,8633945522390900760714),(358,2535581007851665260734022372622370),(359,2028466291749516060052333485178886),(360,136355885244595),(361,9298276039463032750258),(362,14942313105852063088706),(371,36573806428446221117038606),(374,58337386208482034704834614),(375,11252964273515818975266),(376,106115221545133),(378,477900472208687912545176256542),(379,96768768655499),(380,1067447679351627914),(385,569517103277402199964580429958),(390,13208904641871515795486),(392,71032915266496605063569454),(396,1085473625149415454),(400,1121502422503882782),(407,14698234013),(412,12175256455500821782538),(413,47832447041559),(414,1715924790516842528),(415,34760233285634986286137366),(416,128104850071694),(419,15704342583),(427,29319808829438021958082586),(428,34155733468823776454246414),(431,255044967790932805512935505942),(442,1121530462130938039),(443,792729752825897095),(447,1044958273215070297),(448,70730536080009972552138919),(449,1139544862251368620),(453,13872496541112807530521),(455,963870379439546391),(458,1085492868750647503),(460,1085482423054246044),(461,8892357580805304320145),(462,614091710252350758871991992470),(464,1085492869623087313),(466,136902151168160),(468,1878051077896093722),(471,1117027414004367540),(473,2332724719933924086383570313297926),(474,15772016794),(476,1135041812513849524),(478,96217603432582),(479,119861331779735),(481,133055739748507),(482,29319808793404826892607514),(484,968374537145409671),(486,1090000867430719627),(487,1139547061408850093),(492,517249969341432039186687935647780430217282),(493,9187577558973266985127),(495,133605831123122),(497,5111783787408652626005323712725159),(501,9150670557278186635437),(503,1080994218401956011),(508,133606434857133),(509,284755528844466903997535723546),(518,1932097572630626336),(521,106115154485424),(528,287236849347498364010905354266),(529,1121521666105204940),(534,1085496717980573866),(535,7932924206094562181166),(540,9298086833846011830353),(544,68915892985501815422681256),(548,98417968562207),(557,123156108115985),(559,1090000317876617386),(563,2515266406971510306941989988876316),(564,810743601982406702),(566,1139536064883155144),(567,3481963),(569,68915892994512863035252908),(570,9298244509314483322985),(571,9335151511563212169394),(572,36573843362474464784089110),(574,139104597221533),(575,1139536064882999453),(578,1135030266232520860),(579,12987016787981636993041),(588,12765628834750780792858),(593,132504104575136),(598,8929034874177625145458),(601,8671001163217602461900),(602,833266548122951814),(603,1121523315976634537),(605,1135043461982863540),(606,16242229475),(607,1135043461982617785),(608,1562793056464879630),(609,1058471821681836238),(620,1135043461982617780),(630,13577312604388663763017),(631,1121521666642092236),(632,9335151511559252312235),(634,1085463729074946190),(637,7121276478999942758446),(638,16175112368),(644,1117024664621465768),(645,1080992019110232232),(646,1117020816129196200),(647,1117024664621220008),(648,614091105974070521880817033383),(666,3894579199952133019351631326871566),(675,1135039063399415980),(676,1080994218401956012),(677,4787230549663885844985537347600398),(678,9298240006267967209642),(680,13023964328121953124412),(681,1044962122311000233),(688,75264635363083714307678375),(704,9150666051479267508390),(708,13872496542212319518776),(711,8892199937224012578862),(712,1139544311555875029),(714,15100231710),(718,299615645461891783585207615510),(721,70424393500982588605923350),(722,279805582297415733729370046486),(723,8412584591307564245127),(724,15089733908562725388294),(734,1135041812513890484),(735,7121168354119737008158),(745,9002830814235840659485),(746,34759975017706604842237978),(752,14351864145614343323654),(753,14499438098204019736582),(754,212523165492169373320940722182550256189169956884193286),(755,14315123789751604543522),(756,14499591230488700059682),(757,14647165183078376472610),(758,16308936874),(759,15089887040847405711394),(760,3481969),(761,3547423),(762,1589830049271136298),(763,3449113),(764,3514649),(765,3350797),(767,29319808829433623911571482),(768,1040455770549117063),(769,3514641),(770,3547409),(771,3514653),(772,3547417),(773,3547421),(776,3039575),(777,8670987648019868237962),(778,932341339932188702),(782,129204361674894),(783,53328528785425),(784,80273610948638),(785,68915892971992665942253714),(786,1080944184179867760),(787,702641815480746012),(788,113811198886027),(789,70124449834157238676676638),(790,104576031414278396255133725),(791,1116972981198831736),(792,71333338764784021524627473),(793,1053922586415644778),(794,29319698112943136232964110),(795,1139544861244530849),(796,8412584591307564245134),(798,1116991675178483832),(799,7121276479000144109688),(800,3547457),(801,8523413693231168536710),(802,136905506963637),(803,1085489020191482032),(804,1053937981860438171),(805,15052993570294320398402),(806,37783212016548399215509552),(807,9187564044322335940742),(808,119858714083474),(809,1090000867968204970),(810,13355924648408021327914),(812,133605830877301),(813,15237492543926395592746),(815,1085473625350725662),(816,963871487609421970),(817,15772025007),(818,1544778107864006670),(820,824256049930616982),(822,5111763974926123675024892739461150),(824,15975173134797358104608),(825,114852565094406983399596124),(826,1562812850090164274),(828,133605831188693),(829,36574286124867378299011097),(830,12618009843415447429145),(835,39050190155988469843156792206879358993),(836,1040428282691272873),(838,309519165923766794971609792538),(839,1392787),(840,132502896615559),(841,1616856045618741298),(842,55012397293498764422946833),(844,36573843403009611417452576),(845,1711498158918238300),(847,42041723885504969529898909155228647454),(849,27808651554922487624187926),(853,139104933011692),(854,299616249518986732073845473305),(857,1860050425496748082),(858,1135043453391888414),(859,3449203),(862,826998958824431004027525349430),(863,123706736386205),(866,1139544311555596466),(867,106114684526737),(871,123706735771694),(872,614091105752709613889171071176),(874,1094492919233298567),(875,27808651518889292021841934),(880,792729753094414482),(883,189339732056219189573455161905795619553200843686821918),(891,4888615369955149333998922835746846),(894,80273610948632),(901,1117019166458298457),(902,1117024664016519257),(906,1860035030454779926),(910,1135030266030686301),(913,792729753027223687),(933,29319845722928921511723030),(935,100065357152390),(937,864771402066083904),(938,927821796849270862),(939,963869287847886934),(940,981864992377716826),(941,1008886590141939808),(942,125903880405126),(943,623996742240588306150480822446),(944,14698299549),(945,73450951463264434129682638),(946,11409793163),(947,9298028306845622304814),(949,15771869323),(963,1573046),(989,1062970471224410176),(996,14315123807345938333762),(1004,3449209),(1008,15033876576),(1015,3088753),(1019,8412526042313250930856),(1020,1099011914372391068),(1021,3383655),(1022,8486047271590759768153),(1024,103367400792108542938767439),(1025,284755528881373903497283764246),(1027,36573843403003012200005657),(1028,36574286124865180886564896),(1029,13872496542763753201752),(1030,15772000410),(1031,133603012305062),(1032,36574175471427834488602680),(1033,1292577078822649870),(1034,3481959),(1035,824256599686439062),(1037,299616249703458678613349761050),(1038,3023183),(1040,529874911100267618438054412318),(1041,16308953258),(1042,6641620596286922301470),(1043,136902151168176),(1044,12987016787981636935697),(1045,133602676392070),(1047,279807093713012229090033926223),(1048,76171219011297048329027750),(1049,139104596893867),(1050,1044962122311065775),(1051,1585386372356243488),(1053,3514721),(1054,3481935),(1055,1085473625417785504),(1056,3514703),(1057,3383643),(1059,3121499),(1060,1134987379708313724),(1061,170157800514327138535910292746713447022621),(1062,1139536065151606984),(1064,1139531664957218976),(1065,16980418780),(1067,139103993299117),(1068,139104932823221),(1069,3383639),(1070,4219246330294658328979492876402824),(1071,36574286084332233813327894),(1072,133053122248874),(1073,8486321992267675230262),(1074,106114617548960),(1075,9150593984536427307062),(1076,2892119),(1077,3416445),(1078,100616455241875),(1079,2072805),(1080,118209782268051),(1081,12282405018),(1082,1491118),(1083,11745411211),(1084,1121523315305275561),(1085,1139547611231617208),(1086,106115221569709),(1087,1458315),(1088,129204428857510),(1089,129758144315567),(1090,132504104665263),(1091,1094504467595583658),(1092,3383631),(1093,1657454962584191024),(1094,123709353738286),(1096,3416411),(1097,98416425255046),(1098,8265136760399987286172),(1099,31435871735624143372337174),(1100,1044962122311344343),(1101,529900599740840194487313678350),(1102,1044962120432017583),(1103,1040432130981970062),(1104,1573038),(1105,783706608773414958),(1106,1089999759597133854),(1107,16309330130),(1108,113811266068619),(1109,1035923583082487942),(1110,74962293209726508034556072),(1112,869295345141883022),(1113,12282405034),(1114,16711983288),(1115,132505715417264),(1118,1135039063399211180),(1119,3383659),(1120,3088747),(1121,136351858475181),(1122,36574175493945280184918033),(1123,3383667),(1124,34156139382775536759210026),(1125,12282183827),(1126,3039601),(1127,1040432681274695830),(1128,1135037413930401964),(1129,12416622746),(1130,37783396497499936803749944),(1131,2028448957264014187361744988487686),(1132,16616688715103144019930474951534026758),(1133,13872496542762679066649),(1134,132504104640691),(1135,136905506832565),(1136,36574286205938771480215602),(1137,133604757094517),(1138,129207784038539),(1139,96218677321870),(1140,106115154444457),(1141,1117027414004564148),(1142,2028463814962558657141726528421898),(1143,8560226104488653357120),(1144,14020088508102268911676),(1145,13577366650333239574576),(1146,788210208669253766),(1147,32342381650910976496189482),(1148,1116998273120764077),(1149,139104597450925),(1150,13872496542762007986201),(1151,264948488215864786404084260890),(1152,1121515066820534441),(1153,69519986937908557633470598),(1154,8486326530506415587462),(1155,8966153548904489402536),(1156,1116998822675251360),(1157,133602945056918),(1158,3023201),(1159,16308953242),(1160,1080992019110232241),(1162,136905573990569),(1163,136904768422005),(1164,1044962122311327951),(1165,133605831098551),(1166,32342381650910976496230442),(1167,12987016787981905403921),(1168,127007620407462),(1169,1099011915513651410),(1170,34156139337730741036646417),(1171,34156139337732942207516704),(1172,13356005721448725102666),(1174,29319698144468883111936022),(1175,16443154602),(1176,299615645461932312132019552281),(1177,12765709902292852490266),(1178,29319845736440270149648410),(1179,34156139369260888915304480),(1180,134156727894199),(1182,129207784259723),(1183,36574286156395326617550880),(1184,1008859097451470877),(1185,1067478470241165512),(1186,6420115518126182506542),(1187,1044962122311065769),(1188,13577312604388730871887),(1189,1080994218402029740),(1190,134156727763127),(1191,133602944966795),(1194,240188175867049786649616834577),(1195,9002794787637979471918),(1196,1589832797848731696),(1197,9335151502766045298844),(1198,34155991763778151360233489),(1199,12618090910408166268950),(1200,1121523315976364201),(1201,133600998670470),(1202,9335133466924575744172),(1203,1139547609419415733),(1204,1634850650502807566),(1205,12953518129),(1206,3514711),(1208,1697919189174255696),(1209,1094503367748239538),(1210,76171514204269013099806900),(1211,37782916796574629366071325),(1212,128106058154153),(1213,15369437304),(1214,1121523865061089449),(1215,13577312604388260962352),(1216,69520909405732027682111622),(1217,139104060088499),(1218,127008760782983),(1219,76171514204269012764262580),(1220,703177750965524787600633831443),(1222,11812593834),(1223,1139547611231699127),(1224,13577312602188029493265),(1225,34155733468823776722681870),(1226,11812593837),(1227,810744701695361054),(1228,98967590600734),(1229,309519165923762284772831928334),(1231,1139547061408858292),(1232,5111781309108619257439356522528798),(1233,5111781309108619216911907678519326),(1234,864790096045736000),(1235,7084360468456138932288),(1236,8892118868581959295122),(1237,9298276039463032791218),(1238,9298244509318241452204),(1239,309519165923789312969746645018),(1240,36574286124867380446691360),(1242,8486466149785069477952),(1243,101716571013289),(1244,1860043827621675046),(1245,100067639132328),(1246,11745468570),(1247,12416622762),(1248,1080977166776803345),(1250,34156139337730740969537553),(1252,29319698108434585984573454),(1253,36574175471427282584936465),(1255,9187505475537685807239),(1256,12986944725439192760337),(1257,11611095179),(1258,1490968),(1259,8670987648019868278922),(1260,129207784521903),(1261,911184926124853858978618540062),(1262,16107618416),(1263,5111781311525474403186864887676953),(1265,113646922795238020455055385),(1266,15100198942),(1267,9335133493862879109292),(1268,118209714438198),(1269,15100133406),(1270,62127843033105),(1271,123707272642614),(1272,13577312604384972226577),(1273,96768768532615),(1274,123709286932626),(1275,14429192222),(1276,6443155486),(1277,6789226074625692450954),(1278,1085466478122491934),(1279,139104932954293),(1280,96768768712734),(1281,130303873359902),(1283,8265100726655300206736),(1284,9039990064794825138206),(1285,16443154571),(1286,127005875363979),(1287,130303873360038),(1288,12987016787981905813536),(1289,13577348635934797389872),(1290,8265136760400524222620),(1292,53330676293662),(1293,136902151110825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c1cb847f0241 0x14fc04d808100c2 0x2b42b2856903ee 0xa543a781b50352) (w 0xa84469829f038a 0x3f40ad406189fa 0x15a40fb86e70136 0x26e0da81a9136e)) (q (w 0x26c4cb88dd0d3d 0x85c190874500c2 0x1bdc33687e1025a 0x26c2a080ba8137) (w 0x159a04dc2170cda 0xe5e10b80bb8952 0x22fc28b83310b29 0x1d0c35a85b10d82))) (q (q (w 0x1fe22cac5290e8a 0x16544f5466d8912 0x26fc0dc83970cda 0x13a40da87f704a6) (w 0x1cfc13884fd135a 0x280419081570cc6 0x221410b865f0136 0x94c25285dc872f)) (q (w 0x85c27e81b50fee 0x19b625485688b2b 0x197c04d8a010b2a 0x26e1cb8885042e) (w 0x78416484a308e5 0x26c1cbc21709fa 0x4ac19888128137 0xa7a32fc0ef0f32)))) (q (q (q (w 0x1b9e059869f8162 0x7ca37bc0ef11fd 0xc8c01c470f837a 0x1af423882588073) (w 0x19fc2c288890bba 0x56c20e849f1012 0x20c41be866d0f22 0x273c0da879f0ad2)) (q (w 0x1e643c5888504e2 0x7dc0e3807f00f2 0x13f40ba818903e6 0x1c041cb812d042e) (w 0x56a12cc09b056a 0x234c2558323822e 0x94c2b488310bba 0x1c9e1c388068cdb))) (q (q (w 0x1e3a3e3c18113dd 0x1f2e3cc83310912 0x145c35e85290c61 0x1b0444488bf0f96) (w 0x1c9c3f087c70b6a 0x1e64375866d09d2 0x7dc0dc81c700f2 0x1c041cb812d03e6)) (q (w 0x273c14a879f04e2 0x221410b84fd0d22 0x18c604d82b504b2 0x143416b859511a1) (w 0x165610b84fd115a 0x16542b486371359 0x1e3a2cac885042e 0xe8c2ee86f708da))))) (q (q (q (q (w 0x13f42b489ad06fa 0x217231bc2b50f32 0x18dc286855d05ae 0x22b4096871902b6) (w 0x19b615a879109fa 0x272424f84d10be9 0x1ac393841d070e 0x1e4433681530dd6)) (q (w 0x6e40e387990b2a 0x1e5c45681f50a52 0x18c40cb8025003e 0x143808397025a) (w 0xa54129879f04e2 0x85c27e8691139e 0x26c15a8259110a 0x26b423e8394803f))) (q (q (w 0xd321cac4fd0ad2 0x157416b837b0922 0xab21a6c0050a1a 0x16541a68569072a) (w 0x65c01681c7115a 0x1e2c03f81f703ea 0x273c14a8253003e 0x13f412c88850d22)) (q (w 0x26c1cb82b5042e 0x18e1b38062803f 0x56a04fc07b013d 0xe4031809f091a) (w 0xe5c1cc85690ace 0x6f400f81c5042e 0xe407e829e8073 0x85c27e800f11ba)))) (q (q (q (w 0x7c0e2874f037a 0xa4403089ac8073 0x55c07e8885036a 0x1d3c0de8397042e) (w 0x2212031c01f038a 0x18c1cc8569036a 0xe61cb82170072 0x1e3c3c685d30d59)) (q (w 0x234c07681030916 0x94c3cf80850f3a 0x67c00784f9110a 0x56404081f70682) (w 0x1c041cb821709fa 0x26c15a801f0e9e 0x1e3c2e9862c813f 0x234c36081031086))) (q (q (w 0xa3c3cf841d0b6a 0x9c40da800f04a6 0x1e4444284e9056a 0x1c0410b84fd013e) (w 0x1c643c5801f0e9e 0x113a04fc09b056a 0x175c17081030782 0x1bdc31b83a30f1e)) (q (w 0x4b427e879102b6 0xdf415a87190f32 0x26b42b2856906c6 0x6a4122819e84b3) (w 0x12ac04085dd03ee 0xb0c1a5825902b2 0x15942b489ad06c6 0x1e641cb8217013e)))))) (q (q (q (q (q (w 0x7c0e2874f037a 0x26c15a80390f16 0x18423a8726813f 0x3c138828f0f3e) (w 0x18c44286eb0f22 0x27c0a9815701fa 0x6f43a780390f16 0x4b410b84fd038a)) (q (w 0x26c15a8701072e 0x12c1504039803e 0x18e347874e80c3 0x85c0fa801f00c2) (w 0x18603081f48137 0x18201cc0390135 0x18c01c81c7042e 0x7e00f8039038e))) (q (q (w 0x221401cc2610539 0x18610b801f03e6 0x1840de84731109 0x18600f821709fa) (w 0x209a04dc21d104d 0x22d446e81bb0446 0x18443a809b0516 0xc6415b84688137)) (q (w 0x9161ff80de813f 0xa432780a50d3e 0xa2c04d826b04d2 0x188204dc06110ea) (w 0x72c1888259856e 0xab643a82851166 0x22cc188c649053d 0x964451434d82f6)))) (q (q (q (w 0x37c156834c84b3 0x9a401481771156 0x21d4142826b0d3e 0xb0a156c06111ba) (w 0x161c4d882710b1e 0x1dd43c28957083a 0x1e0437f87830ee6 0x9c44d843678976)) (q (w 0xb0c35a841d08a6 0x1bec3a287350e6e 0xadc18c87430e8e 0xab404d806106ce) (w 0xc64299899e8633 0x177a1b3c2ad0136 0x88c47443958a66 0xb4c2638009072f))) (q (q (w 0x45c07e8259072a 0x8ec14e829f0382 0x26c43a876b06ce 0xe8e0968061055a) (w 0x41c058811d001d 0x131c14e81c10396 0x26c43a823b05a6 0x4761d18061055a)) (q (w 0x18410e8223013d 0x3c12c409f855a 0x9b210ec009001a 0x27c1614223885e) (w 0x87408e880c8783 0x21d41e082890632 0x27c27e8061055a 0x166450a411d825a))))) (q (q (q (q (w 0x176c1ca83670ace 0x27c1d1811d0a66 0xf34083411d825a 0x10b4347888706cf) (w 0x7041f58537101a 0x26c43a8289043a 0x27c27e8061055a 0x27c161811d02ae)) (q (w 0x128c144821c823b 0x21d427e811d0592 0x47604f82ad00c2 0x13ec1cac2b71331) (w 0xb2425182890747 0x27c156806110ea 0x1841d1887487d7 0x1ab422443a3855a))) (q (q (w 0x1164245829d0ee2 0x159c0ed85410f0a 0x223438b83a101de 0xadc3b9817d02ae) (w 0x1b2c229840c885b 0x13a42a085b50f0a 0xa72206c5690ace 0x1e1423ac5870892)) (q (w 0x13a42b281db0a82 0x202434187d90b6a 0x1074206837d093e 0x9c4096842d0eea) (w 0xadc37f87730f06 0xfac04f809b00c2 0x8ec4d5440d8746 0x1cc41cc8568885b)))) (q (q (q (w 0x10f42d8833109d2 0x1b4c36c88430fb2 0x8ec3a186b50b9e 0x1164150829d01da) (w 0x14a40ed85410e8e 0x21d40ab87130176 0xe8c1f58271013e 0x1d1408e873f00c2)) (q (w 0x2ee20687350136 0xa7c1d680ed1269 0x23ec18c823b0afe 0x18443a89b10b0a) (w 0x177a08ec3eb025a 0x114422987470a82 0x1cdc20e8735023a 0x2ec37d809b0e8a))) (q (q (w 0x2ee13883a3081a 0xb0a08ec39508d1 0x21d4474809f0176 0x1dea05dc09f00c2) (w 0x1e1218cc73d056e 0x1bea1cac747056e 0x238c4104399882a 0x159c247844b06fa)) (q (w 0xa7c14e81db0476 0x10363a282710476 0x118437281530e25 0x1ad440489b1070e) (w 0x1d1420e8271072a 0xe8c20687430df6 0x4b405d83c10512 0x21d404d809f07d6))))))) (q (q (q (q (q (q (w 0x23ac47d446980c2 0x1244398447d8a82 0x103423e84690947 0x2ec096809f055a) (w 0x21d414483a307d6 0xab61e0809b00c2 0x2ea206c1db0539 0xab439b84698912)) (q (w 0x238c4d842ad856e 0x1c5c230844b08fb 0x9c411d829f0202 0x12ae37f8783083a) (w 0x161c404837d0acd 0x27c1ca84ab0f02 0xfac13880bb025a 0x11a43ba841d10ea))) (q (q (w 0xab437f809b0f06 0x26c204fc3c100c2 0x23ec255c4510b0a 0x1dd420e809f0bbe) (w 0xfac138812d08d2 0x1e0c43a82890746 0x18415686ff0136 0x11844d8409f8782)) (q (w 0x12243ba4469883a 0x112438b858708d2 0xa8414e83950202 0x1bfc04f81db0a82) (w 0xe8c15687290f06 0x2ec1e082710512 0x21d404d83eb025a 0x1ab4367406180c2)))) (q (q (q (w 0x27e3b984590137 0xe24198806b0dad 0x1164077809a8177 0x1c5c1ca81ab0e52) (w 0x2e44fa409b82ae 0x1e04224857f053e 0x12fc394809b0357 0x1b3a04dc5ab111a)) (q (w 0x15c42448773076e 0x1ca414e822d0892 0x21d427d82c703b2 0x1b3a156c6c1118e) (w 0xab42d983a3882a 0x43c2e8409b8136 0xc2c05f82cd0b9e 0xfc407580e90762))) (q (q (w 0x1562156c0cb07e6 0x31c0a0838d0a5e 0x1dc4111826d0076 0x69c4078781055a) (w 0xb0c0fd82290342 0x1db43bb87490efe 0x216c36686090dd2 0x17c4361886b0d82)) (q (w 0xab201dc5b30d92 0x122c3b880cb0066 0x21ac01d887d0892 0x1b04361860910b6) (w 0x1dfc43a85b30d9a 0x1db43a4872900c2 0x56438b83a30dd2 0x26c1ca82c502ae))))) (q (q (q (q (w 0xb1c10d84fa8067 0x4d4374803b858a 0x21d437f8033025a 0x129c1ba40338e52) (w 0x223443e823b0772 0x26e14582c502f6 0x69c0d9880f130d 0x564162422382ee)) (q (w 0x26c1118229055b 0xc2e413828b111a 0xc2c3c181290065 0x37a094c06110ea) (w 0x8e4272848b0056 0x69c0d9826904da 0x12241b3438d90ea 0x41404f43678b02))) (q (q (w 0x3b41b3819904b2 0xa84347823b0892 0x1e0c394806110fa 0xb140ab871710ea) (w 0xe3411481d903ba 0x1bfc03082c502b2 0x156c1c882cc813f 0x212c2e842cd8aae)) (q (w 0x1f644058247083e 0xb3435386a910d6 0x9f4275846308ca 0x202c20c824684fb) (w 0x1aa443587d90b9e 0x12343b742478d4e 0x1c5c13e82471322 0x68437f82c502ae)))) (q (q (q (w 0x7ec3b687770e92 0x27c3bf831909d6 0x1e0c01982710252 0xe5403088750616) (w 0x14ac291877c8343 0xa0c13e82470aae 0x7740ab87170dfe 0x68411482c503b2)) (q (w 0x1db43bb8749097a 0x27c18c84eb03f6 0x1e0c01982710252 0x1dfc43a83950616) (w 0x203a0d0c08700c2 0x19ca123c907034e 0x1ba213ec56d086a 0x27c12381a1055a))) (q (q (w 0x1e0c01982710252 0xe5403088750616 0xee0ac803a8067 0x13ec3c181d908e9) (w 0x27e16382c50516 0x1e0c111809b0451 0xec04f82bf0b0e 0x14400c403b911a)) (q (w 0x15fc135829d053e 0xec3c08449101e 0xb0c04f8585057e 0x21d41ca87290066) (w 0x161c0d5403b80c2 0x161401d828b0f06 0xe54394888d0066 0x2654239403390ea)))))) (q (q (q (q (q (w 0x7ac31c403b857e 0x131c01d82c7053a 0xa2c142823b085a 0x1fa42c387ec8077) (w 0x161c256409b8fd6 0x34007862f1092 0x7c204fc09b0012 0x68602581298072)) (q (w 0x7cc0c9848d0101 0x26f40d082c702b2 0x27c10481bd0252 0xa1414582890076) (w 0x1c37041ab8066 0x26f40d081290102 0x8241638159037a 0x11ca094c48d0066))) (q (q (w 0x68614587eb0c7e 0x231c435827d1251 0x16c436086c3117e 0x1f8c3f284eb0962) (w 0x1f9c3f487ed0f9e 0x91e0e385228447 0x88e25e84cb0446 0x3410a80810c71)) (q (w 0x68411184730012 0xa24142827100c2 0x88e0b4829c8343 0x240dd800d001e) (w 0xec24681a084fb 0xee09481ab0066 0x24006800f02d9 0x122401d41a1898e)))) (q (q (q (w 0x6ae0ca85808077 0xa2c01980610076 0xa1414481290342 0xee11881ba8067) (w 0x266a094c00f02cd 0x182c36f428392d6 0xaa402c88f10226 0xb360f482c2855b)) (q (w 0xd1c3cc430b9166 0x15bc46685568633 0xaaa1a3c4b109d6 0x1c62155c5eb0c76) (w 0x1cd21b3c713056a 0x26ec22982510ec2 0x20ec107849d0b86 0x102c19086af0586))) (q (q (w 0xe4c49287450ab2 0x21d437d86e5118a 0x54c03089dd025a 0x7843c381570fc2) (w 0x25403589e8871b 0x1044358878d0c0a 0x1c041c989250ab2 0x1f841c682b50dd6)) (q (w 0x7541b3815302ae 0x73c0e985310552 0x1844ee81e1025a 0x123c3c740958f0e) (w 0x127420884530f1a 0xe4c0f0812d1052 0x81412582aa83a7 0x75629588f30b9e))))) (q (q (q (q (w 0x1a1c34a888b1105 0x1dac34782a10e9e 0x92e0ea8799038e 0x21d4247878f08a6) (w 0xe4c3c9874d025a 0x1a0443586850be2 0x54c375870103a6 0xd9c0f081570fc2)) (q (w 0xae403089dd012a 0x145c3cc42a98f0e 0x113c0dc81c7064e 0x17343c781010542) (w 0xeb4125845108a6 0x1e3420880cb07e2 0x22fc2f8886b0552 0x19fc342868110b6))) (q (q (w 0x1bac380839303a6 0x21d4395874d0f26 0x1844ee812d0572 0x55c3f08153012a) (w 0x74e0f0878706ce 0x276c39a83270879 0xa840fd80ed0202 0x75439f81c70cc6)) (q (w 0x1a0442185f110d6 0x21d424e867f0d0a 0x1c9404a812d0572 0xad437283930e72) (w 0x55c3f0815303a6 0x1844ee81e106ce 0x18540fb41d58f0e 0x5a416d81890696)))) (q (q (q (w 0x93c05680c51332 0x1d12024c0490242 0xb0c39980b70642 0x124227848f075a) (w 0x71c0de838d03f6 0x404150829f038a 0x114c2e585cd0e6a 0xad437d81d508a2)) (q (w 0x54c0ab87e103a6 0x78443a878706ce 0x1cd415a878e8093 0x2de1c4854a815b) (w 0x48637287430e62 0x1bac3ce80b70f15 0x2b205bc121056a 0x11643f081218912))) (q (q (w 0x75602481d388c2 0x1e1c03080b713b9 0x1e742c3879e816f 0xad435a87428497) (w 0xbb43c5424b8496 0xad42df8730849f 0x27740f08875049e 0x92a127c78700c2)) (q (w 0x83c161424b8b8e 0x41a155c2910553 0xbb634782a100a6 0x7140e3848d069d) (w 0x42443a848905da 0xad4398434b8092 0x6043c6434f8f16 0xe2415a86ea872b)))))))) (q (q (q (q (q (q (q (w 0x1844ee81e10b7e 0x32c09543a38f0e 0x1bac380878d00d6 0x17cc4cb83b1856a) (w 0x75409685cf0dbe 0x3b410481e102b2 0x26ec0de87870542 0x220c18c43c190ea)) (q (w 0x170a1f5c5290a56 0x188c2538419925e 0x1a3c265898d057e 0x107e0e38883053a) (w 0x16140f084a70b85 0x1564353886b0b9e 0xfac0ea82c303f6 0x21d41a5806113ba))) (q (q (w 0x1e1c0f081590746 0xb941ec8140886b 0xdbc1b883350656 0x32c43585f7107a) (w 0x185c30c861b00d6 0x1d3437587010f1a 0x265c15a83b10f12 0x1a3c07682410ad6)) (q (w 0x6f415084c5053a 0xafc14789bb0782 0x124096843504e2 0x1844ee83eb03aa) (w 0x107c18c82ab0b56 0x5641d188750696 0xd3c245878703c2 0x26ec0de88608483)))) (q (q (q (w 0x123412042e590ea 0x1cf415a87968483 0xcd627585b08657 0x5e41b7806502c5) (w 0x1a8414f89bb1082 0x6f428b81070ff2 0xcc443a81b9038a 0x10542ce4163815a)) (q (w 0x1d14399827901a2 0x1844ee86fb0e56 0x12341a741798f0e 0x32c1f982eb0783) (w 0xad4380878d072a 0x1554352885b0916 0x1e1c03089dd09d6 0xc621ecc2b50f3e))) (q (q (w 0x1a8c05d83ad1246 0x2b41a780cb01de 0x1224246878d072a 0x1bac03089dd0916) (w 0x1e1c15a870102b2 0x188c4c640bb83c2 0x58c14e8237072b 0x5e439e80210632)) (q (w 0x7840ac83a30e76 0x8643a80850f0e 0x8405d83d90655 0x1614125848b0912) (w 0xfac0ea80490212 0x90403089dd0696 0x21d4246834f0746 0x863c381e102b2))))) (q (q (q (q (w 0x1d1205dc0ef0761 0x2b405d86fb13c6 0x564096848b0912 0x1d1205dc1e10f0e) (w 0x2ea0b1c79f056a 0x15640fd82c304e2 0x1b642f985f10fb2 0x842e786df0db6)) (q (w 0x904246834f0746 0x21d40ac834b07d6 0x1e1c03089dd03c2 0x56a010c1d50092) (w 0x840f080490212 0x69417782068177 0xe144a48559040f 0x14ac33187988483))) (q (q (w 0x2ec04382150482 0x21d415a874d0f26 0xa9c04a82b90566 0x284434285f10092) (w 0x27740ea81e1025a 0x843f0878700c2 0x14ac331873e85df 0x21d43728241042a)) (q (w 0xa9c04a82b90566 0x284434285f10092 0x27740ea81e1025a 0x843f0878700c2) (w 0x116c17787390e4a 0x84024810903c2 0x62405789ba8483 0x7d40fb8123037a)))) (q (q (q (w 0x22a404286150e9e 0x6f413a40af90ea 0x1e1c161832102b6 0x92a091c87503c2) (w 0xd3c0918585015e 0x12408480210482 0x1f6446d86fa815f 0x1d1405785cf0db2)) (q (w 0x75402481090246 0x9041a780210fc2 0x8540ad40af8e56 0x1e1c0f08875015e) (w 0x2be01080490212 0x1bac091c393124d 0x15520c4c1fb042a 0x1ca103c559040e))) (q (q (w 0x1d3c0778337014e 0x124c01680ad0f1a 0x81c1be837b0922 0x71c3cc8517064e) (w 0x1ec0fa81f70372 0x22fc2f880bb010e 0xae4159867f0d0a 0x1241538109012a)) (q (w 0x62445487930e9a 0x843f080af056a 0x4b403089dd03aa 0xd3c43a878703c2) (w 0x124c3c6402d8482 0x126c039c7010822 0x4b405782b5005a 0x843f081d503c2)))))) (q (q (q (q (q (w 0xbb2010c241069e 0xc640e388830686 0xd3c01085290a56 0x21d402481090482) (w 0x863c3806113ba 0x7e4016c1970979 0x1d3c311807f046e 0x1e1c14e868f131a)) (q (w 0xd14024c4c710ea 0x14a40e385231106 0x1844ee852b0632 0x2b2043c8750f0e) (w 0x2dc2e486d7089a 0x12f40cb81f900ca 0x93c311874f046e 0x8b40768053042a))) (q (q (w 0xa7434782a1131a 0xc9c2638087069e 0xc640e388830a46 0x277443a85290a56) (w 0x87a043c78700c2 0x4b420f87e1106e 0x20ec43a802103c2 0x277404385590d5e)) (q (w 0x59a04ac78700c2 0x7e42a68053005a 0x254193836f00ca 0x8dc12586a51112) (w 0x93c4dd864d0ab2 0x7ec15f8209041e 0x1844ee81e10b8e 0x21d404380210f0e)))) (q (q (q (w 0xa84347829d069e 0xe8c0ac87e0805b 0x7841b780d5012b 0x29e3c3806113ba) (w 0x27740f083850129 0x21d204ac78700c2 0xdea016c02d131a 0x12f40fc88bd09ba)) (q (w 0x8dc1a2807d079a 0x26ec14e82a10092 0x21d4104820f0a9a 0xb44c6878700c2) (w 0x18a016c8750b8e 0x21d445481f500fe 0x102c10f879e8093 0x1bac3808925083a))) (q (q (w 0x55c1c687e1056a 0x8403089dd025a 0xafc10a81fb010e 0x1e1c0f088750412) (w 0x2be230818880c7 0x2bc05bc48d0fc1 0x1844ee812d056a 0x21d43c381e1010e)) (q (w 0x2be024806306ce 0x18c1b38461016d 0xe4c05b40bb8092 0x23c436d85f10ab2) (w 0x85405786e50176 0x277443a804903f6 0x21c010878700c2 0x582024c02d0632))))) (q (q (q (q (w 0x145c2ac801503a2 0x22fc2f880a706da 0x1b6c07980f11112 0x1164478868d0da6) (w 0x1e1c03089dd0566 0xcc404a80870042 0xb418c8049069e 0x4044d780ac802b)) (q (w 0x55c15087e101da 0x1e1c03089dd03c2 0xd3c01683190042 0x4c46c40a78092) (w 0x4443a780bd017e 0xa8407681050226 0x2be0f0812d0d1e 0x44405e80bf11b1))) (q (q (w 0xc30740bb8226 0x2bc37d40bd81f6 0x6943f081590dca 0x20ec2ac85551422) (w 0x1b6c36e860b0be2 0x78409688f10dbe 0x843c3806113ba 0x2540168319010e)) (q (w 0x1ce43928049069e 0x29c1b38015015a 0x12243f040af8e5e 0x5405680af08c2) (w 0x2be39780a706ce 0x29c1b380150241 0x5605782b50f12 0x1f8423085511421)))) (q (q (q (w 0xd3c0538367002a 0x4b401683190092 0x1e1c03089dd03c2 0x1cc1a740158042) (w 0x1b7441d8a110936 0x27740f0812d11e2 0xc64010878700c2 0xb643a8015038e)) (q (w 0x127c208848f0f19 0x26ea024c6dd1076 0x1e7c48a85c3049a 0x552039c40b083a) (w 0xc9c3c6844f0196 0x216c45f8517091e 0x1614039849f0cfe 0xa7c1c980490ba2))) (q (q (w 0x54c08086eb0e02 0x11842298367015a 0x784096802d08a2 0x843c3806113ba) (w 0xc640de81b9010e 0x1cac43a8015038e 0x1bac1c483c0805b 0x1844ee81e102b2)) (q (w 0x12601687e10f0e 0x1ce08980890255 0x32c03980ef0241 0xd9c395812d0f1a) (w 0x1c040ac86eb02ae 0x156424581e10f0e 0x1b6c2f9860b0be2 0x1844ee88f10dbe))))))) (q (q (q (q (q (q (w 0x71c18c80870042 0xb43f08875002a 0x482024c0490f0e 0xd9c024807388b2) (w 0x1e1c01687e102ae 0x33405d402d83c2 0x1f840ab83670df6 0x7840968787093a)) (q (w 0xad439c87250e5e 0x1ccc24780ac8093 0x1bec3f080d108a6 0x74c1b380a782ae) (w 0x20ec2ac82050092 0x1b6c36e860b0be2 0x1844ee81e10dbe 0xad404380210f0e))) (q (q (w 0x29c3c34049805a 0x29e01682b503c2 0x23c405381d306cd 0x843c3806113ba) (w 0x21d400a81c70632 0xe4c05b834e814f 0x78405380490b7e 0xad43c3806113ba)) (q (w 0x182c0884049805a 0x25dc47880e10dbe 0x1f841b386fb08c2 0x124372815902a6) (w 0x1844ee81e1025a 0xc6404380210f0e 0xad443a8015038e 0xd5401e4049805a)))) (q (q (q (w 0x182c41d8115093a 0x105c07086df0dba 0x25dc06688f10836 0x1f841b386fb08c2) (w 0x784096815902a6 0x843c3806113ba 0x540e38319010e 0x1ce4392872f10ea)) (q (w 0x124055802d056a 0x3444f2815a807b 0xf401682b503c2 0xc30780f90212) (w 0x145c02086fb019a 0x2ac05386d3117e 0xc640dc80870092 0x1cbc43a8015038e))) (q (q (w 0xe01682b50e4a 0x179c2128203043d 0x9cc13c82770e8a 0xfc40a0873304e2) (w 0x21c010806113ba 0xc39c87250e5e 0xad4372896d0bf2 0x784084815b005a)) (q (w 0x3942f2403d8f0e 0x75a024c27304ee 0x29e2f388d90406 0x454047808d0ab1) (w 0x23630385f901ce 0x38c0498205014d 0x124046810d017e 0x7840968437007a))))) (q (q (q (q (w 0x181c30180030e72 0x1b9436d85f10dbe 0xcc403a832d0bc2 0x23c436988bf0a2e) (w 0x1e1c03089dd0042 0x71c18c80870372 0x178c2fe8875002a 0xad415987250e5e)) (q (w 0x13dc2ab403d805a 0x2ec06082050c96 0x4b4196803d0222 0x17c4303873903c2) (w 0x1b4c45f85170db6 0x1844ee802111e2 0xc6404381b90f0e 0x1b9443a8015038e))) (q (q (w 0xad439787250b52 0x254479403d805a 0x2ec02d82050672 0x195c01e80bd0226) (w 0x1cbc0f0812d0b52 0x17c430387390e4a 0x1b4c45f85170db6 0x1844ee802111e2)) (q (w 0xc6404381b90f0e 0x1b9443a8015038e 0x48201ec02d056a 0x181c096803d1312) (w 0x784084815b0042 0x10402b8112807b 0x7412d81408083 0x155416a8309061e)))) (q (q (q (w 0x814048808902de 0xc436d85f110d6 0x16fc1e0401d80b6 0x2fc00e804991e6) (w 0x44c08882ad0182 0xc39c87250e5e 0x56c36d85f10bf2 0x145c020803d0212)) (q (w 0x277447886d3117e 0x21c0dc878700c2 0x21d400a81c70632 0x78409680210c0e) (w 0x7601682b50dca 0x183407d83310781 0x23413982770bd6 0x1844ee810d00b2))) (q (q (w 0x1ce439283190f0e 0x4b43038041056a 0x1cca02bc00103c2 0xc241f980598926) (w 0xb541c88555061e 0x3ec198832d069e 0x80c2f5816f0c1a 0x1e1c03089dd040a)) (q (w 0x25b439c87250e5e 0x45406080bf0092 0xf4000801d00ae 0x4b4372815b0082) (w 0xc01682b503c2 0x145c36d85f10c0e 0x8447886d3117e 0x6e43c3806113ba)))))) (q (q (q (q (q (w 0x540e38319010e 0xd3a000c10910ea 0x126c508841100b2 0x78409681590fc2) (w 0xe3c3806113ba 0x55c3f083930939 0xc372800106ce 0x1844ee81e1025a)) (q (w 0x601682b50f0e 0x10743a283210585 0x18c37287e1090e 0x784096815302ae) (w 0x6f43c3806113ba 0xb415a8875002a 0xd9c0e980008007 0x74c47840018006))) (q (q (w 0xc1b380010dba 0x843c3806113ba 0x21d400a81c70632 0x55c03983668003) (w 0x1a0443588f103c2 0x540e383190002 0x1844ee802110ea 0x19f439940038f0e)) (q (w 0x40422783ad091e 0x114c23080ad06ce 0xc9c22880030fc2 0x22fc435851711e2) (w 0x433f868110b6 0x843c3806113ba 0x71c18c81b9010e 0xb415a8875002a)))) (q (q (q (w 0x601682b50df6 0x86c4cc803b0699 0xe39d82150442 0x56412820b1331) (w 0x9ac1368231030e 0x280c0ca8652803b 0x63c25e40219142 0xb611d803b0a9a)) (q (w 0x77402983cd0a41 0xb401082c3101a 0x411d873b0b8e 0x4b416240218396) (w 0x1492016c1490e5a 0x40439a8933064e 0x1cfc29482a101da 0x210c2f888f30ab2))) (q (q (w 0x53424e867f0d0a 0x1d0439482010726 0xea01ec8a100c2 0xb04020c21b0442) (w 0xf437281530093 0x15e00088a10e76 0x439d80410585 0x16c0ad82c480b7)) (q (w 0x228437d873700ae 0x21ac34d81de80af 0x1b94361804100be 0xec01e841d0b66) (w 0xa244ef87450d6a 0x1d0c02b82710516 0x1cec00085c70476 0xa7445086fb0e6e))))) (q (q (q (q (w 0x15e05882a2807b 0x107423e405b84d6 0x9c4145874513be 0x51400085c704d6) (w 0x3f405c80b10e26 0x8e437d8737053e 0x19ca02fc8a10002 0x1d0a031c41d067a)) (q (w 0x145433984af085a 0x19fc34088bf10d6 0x14ac3a280010b8e 0x26640ec82c680e7) (w 0x4b400082850512 0x1d6450812d058a 0x2664043c1a70585 0x4134834d10fa))) (q (q (w 0x102c05240899142 0xec37281b3138a 0x18c0ec80030e8a 0x411d87430586) (w 0x1d0439f852b0e76 0x2284394808900c2 0x1cdc37d803d00ea 0x66405084e480c7)) (q (w 0x202c2d7873d09d2 0x203c014826a8113 0xec135408d8476 0x128a047c029031a) (w 0xe4c39e873506be 0x1d2c37284e5076e 0x1ccc11081b30822 0x31c01580db0586)))) (q (q (q (w 0x23c134826d0076 0x704310808d0e86 0x1cec00080630396 0x1bec01e805f00ea) (w 0x1cdc45080610e82 0x126c039873e80bf 0x1d144cc841d0382 0x17c142828b0512)) (q (w 0x1d0401e81b900ea 0x1cdc00088a100c2 0x13c310403d8df6 0x12f4467889f0046) (w 0x280c44185231046 0xa1c134404f838e 0x17e39d89990076 0xc9c2738883045d))) (q (q (w 0x1941b8836f05c6 0x6f40f981f903ba 0x1ce2df82c480c7 0x1d6030828b0e82) (w 0x8c411c85010029 0x560ca82690b82 0xa3402f820b0e1d 0x6541c486e5002a)) (q (w 0x170414389fc802b 0x543a084f90ad2 0x561be80751142 0x227c27280270969) (w 0x18a03ac195037a 0x7ec00a8991103a 0x7cc411820b0dca 0x21b200ac1bd032a))))))))) (q (q (q (q (q (q (q (w 0x18e30a823900ae 0x1d427480150e62 0x227c0f989fd0e82 0xa1c4cc81bd032a) (w 0x18c0fc4091851a 0xa943384063837a 0x266c47987350d62 0x42c39940938712)) (q (w 0x16ec22184090e6a 0x177c2ed83c30b0a 0x1bec0a580930e8e 0x9c1368271052e) (w 0x148c040873f0046 0x208c3a1872d0096 0x19439886e50712 0x5ec0fc82a10127))) (q (q (w 0x2860de806302ea 0xf9406181530451 0x95416282c30d3e 0x37a053c0611332) (w 0x2c439b80ab884a 0x1b94096829b124a 0x11c16281fb03b2 0x9ac053817b104e)) (q (w 0x6b41ba840b0e82 0x1841ed81990b82 0x24942538736808f 0x86c09686e5014f) (w 0xec41382c503f6 0x1d0439d81ad008e 0x17041ba840b00c2 0x113419f8734808f)))) (q (q (q (w 0xffc29284af0e66 0x2be20580c70a46 0x2bc39f852b014d 0x4b40ee81fb0816) (w 0x2282053c1d90542 0x1d0a057c06113fa 0x18c39840a7814e 0x29c3724015802a)) (q (w 0x544508041058a 0x1d1c05787410a16 0x6cc02f81dd0bb6 0x8c4116880f0e76) (w 0x170c18f84e904da 0x228414582c304d2 0x208c25e80a0814f 0x6f40fd81dd0416))) (q (q (w 0x2ee1ba80150e7a 0x7ca05ec04b0c41 0x54285831f0176 0x1d0427480a7037a) (w 0x64c050401582ea 0x8b4452856e814f 0xebc4b082690e7a 0xb6c1b285dd0b0a)) (q (w 0x5d40bb822f0a92 0x117a05dc80f0e86 0xdbc1718327113a 0x71c30e806506e2) (w 0x1a9444488c70176 0x6cc0fd83890ab2 0x1e1c0d78187101e 0x14a445082130e82))))) (q (q (q (q (w 0x18743478614817f 0x123439b40c1838e 0x1ae42f885590726 0x2fc39880c10176) (w 0x1e1c0d7818703f6 0x14a445082130e82 0x9b401186208177 0x1874150868f0096)) (q (w 0x5d405d8547038e 0x84c0d78787030e 0xf440d140bb9142 0x1b4c2d785b10ada) (w 0x22fc3ec86b70d4a 0x229427585150d3a 0x14ac39c87250e5e 0x9a205fc7430e7e))) (q (q (w 0x26140da81710472 0x27cc31040c189c2 0x2ce13682690166 0x227420a82e310bd) (w 0x266414681b50e8a 0x160c4698585024e 0x2d405887330afe 0x31c4f9862101b2)) (q (w 0x71c3c3823b1216 0x9c445081c5037a 0x105423c40b58df6 0x3643a280c70e66) (w 0x1884171805f10da 0x261427380c109d2 0x30637d827109c2 0x27cc31080b111a5)))) (q (q (q (w 0x1cec4cc803b04de 0x22843c381bd038a 0x13ac2b287408187 0x1b0428a85b50a52) (w 0x1d14335885b08de 0x18ac2518734819b 0x105406683f312be 0x21b406c80c70e66)) (q (w 0x1bec138873f0372 0x30439e88a50e86 0x6f40e281f7045e 0x2d445081c70f0e) (w 0x35606181b50e8a 0x272439a84890e6d 0x22843c3862b1002 0xecc31a40e18e62))) (q (q (w 0x123c39b8735070e 0x38e39c87250916 0x14a42c285db0d69 0x11bc36085150b66) (w 0x38c2b986b9118e 0x1cc437282e70296 0x8b4032861500f2 0x4c0c983c903ee)) (q (w 0x7140dc872d0c42 0x9c445081c70e7e 0x38e3c387450df6 0x396198848f0e69) (w 0x1ad427581b70e81 0x1d1413885b30b6a 0x124c39840e784a6 0x22fc28c80e501e3)))))) (q (q (q (q (q (w 0x61c4cc80e70d82 0x6e4071823901aa 0x22840e3873f037a 0x20d439e40e58f0e) (w 0x15ac117878701ca 0xc32072c8a1038e 0x1b040c181950ff6 0x13a40da85b50186)) (q (w 0x1d1413888a10f0e 0x49c129857c81e7 0x2d40c381951332 0x6f40e387870476) (w 0x3cc07240b59142 0x6f40c38999050e 0x1e1c0ca873d114a 0x3962b588a1038e))) (q (q (w 0x39407cc41d13ed 0x61c4cc82870e8a 0x1e1c37d88a1037a 0x35407c80e281cb) (w 0x1cf445286fb0e8a 0x39411781f70182 0x71c3c381bd038a 0x17a071c56b1142)) (q (w 0x39407180f9851a 0x38e45081bd0f0e 0x334372814b01c1 0x5dc0da8615104a) (w 0x1d1406180d5082a 0x30439e88a501f2 0x1e1c39681f700ca 0x1cfc0e281bd0372)))) (q (q (q (w 0x15ac11786fb04e2 0x38c39988a1038e 0x14a428887408183 0x22fc26a851509d6) (w 0x3cc07386c10ff6 0xa1c4528745082a 0x65413089990e7a 0x1cec0608183030e)) (q (w 0x1cfc0de81b90f0e 0x15ac37d88a1038e 0x279a060c0e30e66 0x26dc45040c382f6) (w 0x107434c40cd8512 0x177422884a50e6e 0xb1c09688e10b0a 0x268c452899f03ba))) (q (q (w 0x8bc2c0873d09d6 0x1843a086fb04e2 0x208c3a1828b0e8a 0x266414e8261045a) (w 0xeec2f040d5850a 0x17408080450e6a 0x17ec2f782a70e26 0x135c18387c90c96)) (q (w 0x7940f181e706a6 0x155c2aa83d30402 0x17c42b885cf03fa 0x1b2c3fd88c710d6) (w 0x4c36086c30d92 0x1ad431088d50b62 0x14ec19380530e8e 0x12f429185270a52))))) (q (q (q (q (w 0x1c9439784cf09d6 0x1d0c0e787450e72 0x10744fc401381da 0x1ca2022c6fb082a) (w 0x148c39e8a030026 0x231c2b784af0b02 0x1ad402285b30d82 0x8b413080d5079e)) (q (w 0x9c414e82a10d1e 0xa2c3a280610e82 0xa144cc88230e86 0x115c19688f68027) (w 0x12bc1d6844b0e6a 0x24e42bf864b053e 0x16343a185ef0476 0x20cc3a386b50b16))) (q (q (w 0x1d1439c87250e5e 0x70439f81b9039e 0x16d41c584f30b0a 0x1d0437d82710b66) (w 0xa2c3a2804500c2 0x1cd422c871280bb 0xa7c310810301fa 0x1cf42c082610332)) (q (w 0x10b43a188a50ce6 0x1d1c2958515095e 0x6e43a280610e82 0xa2c0e0873f037e) (w 0x1b0c43586c1117e 0xa144cc801300ba 0x38624d873681ab 0x3542ef8451094a)))) (q (q (q (w 0x1b2c41d82c7025a 0x7640ed804500ba 0x266414587450026 0x208c1e74013850a) (w 0x16e4048405d8382 0x2843a0407580ea 0x2bc0ee820b04c2 0x12f44cb829d03f6)) (q (w 0xa5c41180750e7a 0x4c450817b037a 0x257c15287348123 0x1b04320885b057a) (w 0x1ccc20a85b30d9a 0x188437283c90296 0x1d0406380b10432 0x7ec0f480bf04de))) (q (q (w 0x10b43a180c10d6a 0x1bec138873d024e 0x6e43a285c70e5a 0x28645081c7038a) (w 0x2fe36083ad0e29 0x13a411785b50afe 0x1ccc44e84e7082a 0x2c431083c90056)) (q (w 0x2840ca826f018e 0xa7414f81c5038e 0x1d1445086fb04e2 0x35620a895e8143) (w 0x266414382530141 0x4c39d80910076 0x2d406087428123 0xa7413781e90143))))))) (q (q (q (q (q (q (w 0x1d0205ac0131142 0x2bc0ee820b0126 0x8c44cb81f903f6 0xec0de82a100c6) (w 0x1cf425e88a10e76 0x98401d829700ea 0x228439d823b0462 0x157c2ed40638026)) (q (w 0xf542334075836e 0xfc424d8353021e 0x24c415e80e912be 0x1904304885b1076) (w 0xba436686c10d96 0x2294284881101ce 0x1d0c11784e70e7a 0x105413887390e5e))) (q (q (w 0x1cdc0a787410e8a 0x1d1c4cc825308ee 0x168c44e40938df6 0x1b142bf8127075a) (w 0x10540fd80750126 0xac3a2873303ee 0x3e412983c90046 0x31c13289990c42)) (q (w 0x6f40e281c70162 0x18c14e829f016a 0x1cb445080910e8e 0x4e37d82710026) (w 0x6bc0d480a103e5 0x4e00982891142 0x1f8403d89cb0dc9 0x5e41a7848d03ee)))) (q (q (q (w 0x7c4ee86fb04e2 0x1e1c0f082bf10ea 0x176a031c7450026 0xa5416b825307de) (w 0xd3a03ac1b50a1e 0xde4032889b012a 0x1cf427281f705c6 0x1cac06882bf00c6)) (q (w 0x1ccc37d8745082a 0x71c0de832100ea 0x7c0f080010e8e 0x1d6009878710ea) (w 0x1d40d489e70529 0x7c0de81c70642 0x43a3878710ea 0x18c19540758026))) (q (q (w 0x265c0d482910d12 0xafc43a8075137e 0x18e009878703c2 0x21d203ac47b020d) (w 0x1e1c0f082bf03e6 0x24e24587e08123 0x28609684510cf6 0x1a743ec80450b65)) (q (w 0xd3c05683310a2e 0x177c294848f0926 0x18c37d82710142 0x1d1c1c185850e7e) (w 0x21d400f81e10002 0xeba031c0130f0e 0x2861c1899f1296 0x71c0dc80630e89))))) (q (q (q (q (w 0x18e00988751186 0x2d620e83931011 0x18e00980630121 0xa44048c28f132d) (w 0x78415f887500c6 0x21d2031c0130f0e 0x1e1c0f082bf0122 0x24603181a90026)) (q (w 0x24446189650529 0x7c3a380630352 0x4c3c388750002 0x1b0412e89b88027) (w 0x13ac45285b111c2 0x1d0c2c289dd0e56 0x26ec00f83830b36 0x1d1c161820f05e2))) (q (q (w 0x1e1c43a80130002 0x18c2c0873c80c7 0x7a43a2872b04f2 0x7c1c1859b045e) (w 0xb0c10782f11376 0x1e1c00980010e8e 0x18e37d8875038e 0x93a048c44705d9)) (q (w 0x20ec2ac891f016e 0x277435c86bb0be2 0x7ec3c38875003e 0x177425281e0816f) (w 0x83c17889bb125e 0x4c00087470586 0xbd2060c78710ea 0x3043f089250b5a)))) (q (q (q (w 0x149c25780b70ade 0x45c3a183670122 0x8b411b852908a2 0xa742ed85dd0706) (w 0x1d14031892f0542 0x784096801f13ba 0x83c17889bb03f6 0x1d1c16182150dca)) (q (w 0x21d43c380130002 0x30409187e080c7 0xe0c2948451038e 0x18c2d089ff10b2) (w 0x85410789bb0dca 0x1d1c16182f103f6 0x400f89dd025a 0x4c3c3887503c2))) (q (q (w 0x167c1f085c2803f 0xe4c4ac891e80c7 0x209c0fd821b0dca 0x13e4450803b0e82) (w 0x13a439d889f10f2 0x2de00f80130b8a 0x10f44c0836b0e61 0x20ec0ce84d3093a)) (q (w 0x15bc35c86bb102a 0x13a405b873d114a 0x7c41187430b8a 0x2de009802d045a) (w 0xedc19880f10e65 0x2dc20583570bfe 0x176c2c285250e7e 0xd8401680050096)))))) (q (q (q (q (q (w 0x24439a810706ca 0x11fc23682e10e26 0x3b414e87430e76 0xa8441184510d1e) (w 0x2de009801f00c6 0x149433f88a50d65 0x42401680910936 0x208c3a182a10026)) (q (w 0x114414e822d003e 0x1cb40a789348183 0x45c39a82c5076e 0x175c060871308e2) (w 0x170439986fb0b0a 0x4c205831f084e 0x3b400f88230e86 0x30605b84510542))) (q (q (w 0x22840fd820b014d 0x46431082c503be 0x7c00980ff022e 0x29c2218482814f) (w 0x141c2eb87410076 0x3042e285c30a06 0x1a3c39d873d097a 0x18c150829d1046)) (q (w 0xb5c24b8013003e 0x1040ad40a7816e 0xb1441381170183 0x171418a889d1142) (w 0x125c05b80a709fe 0xa7400f80130e76 0xcc421040a78542 0x1494398873f114a)))) (q (q (q (w 0x16142eb873d06f6 0x170c18e84ff062e 0x41c215804b0b8a 0x213423d873505da) (w 0x1144053873708d6 0x208c3a180130e76 0x3b414e822d003e 0x2282053c68f0542)) (q (w 0xec0ee8827131a 0x2de2ef829d0a0e 0xb0c068c6e11141 0x1cec2a2803b0366) (w 0x342071c01f0026 0x141c01d81dd104e 0x1cec2e280e305c2 0xa7400f82a10026))) (q (q (w 0x177c2ee859f0d1e 0x149c2a440e3814e 0x2634504844d03ba 0xa84009872d1142) (w 0xb14060882681cb 0x1ccc1fd873501ca 0xa7439d82d7084e 0x3b400f88230e86)) (q (w 0x29c2ef85dd0542 0x4c01684970816 0x117447640c18e26 0x126c021838508aa) (w 0x13b42898515093e 0x1aec2f8846f1076 0x1cfc452856f0d72 0xd4429f85390e82))))) (q (q (q (w 0x1cec01680c105c2 0x1d0c00987390e5e 0x167c2c2829d045a 0x29c2ef85290bba) (w 0x7c41184bd0e7a 0xb6071840b0e26 0x1402583030e61 0x1cfc39a810704be)) (q (w 0x14e41b187330912 0x13bc212842b06ba 0x38c205802d0e6e 0x208c3a182a10e76) (w 0x177c294868f003e 0xfd2016c73d014e 0x25b41db873105d6 0xac35d873306f6))) (q (q (w 0x15bc063802301b6 0xd8c04788a504da 0x1cec1ae85450a72 0x10e3a1801f0026) (w 0x23e012802304d9 0x30618e831b0b89 0x1712071c2f306f5 0x188402182e1016e)) (q (w 0xcbc39a82a101fe 0x177c2c2873d005a 0x1cec411829d045a 0x29c2ee859f0d1e) (w 0x5bc013003e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491069),(1,8633945521841346060318),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,1515550),(10,616567892894602463990108176414),(11,9298240000218438680622),(12,116009685147786),(14,55617339998816327693377566),(15,1490974),(16,594282250038092946692558004254),(22,9335174024059495350302),(25,9298172429181061095470),(28,101717107884199),(29,1026921332368310440),(30,1008901982431969310),(31,4219238909606520932819894937985166),(32,8412584592956965920913),(33,42041744296667589235494367652875747358),(34,8120901662),(35,5050924164385897223616399665889310),(36,68915892990009263609086097),(39,71031181128433539816243230),(43,97867944616083),(44,13892239390),(45,828762948696883347),(46,1139547060938662061),(47,9187302802008441143326),(48,1974465),(49,1139547609755197624),(51,12322816898391328563207),(52,113259361722383),(54,279805581965369832402776670225),(55,1013422079767593006),(56,106394327491063442544721952),(57,7121271936911166529566),(58,76472860120873839417770122),(65,113261375783055),(66,16376553619),(67,106115221495975),(68,7626641628220822512613849853263902),(69,1121502422369714342),(70,133603012305031),(71,101167351849095),(72,995407129488883867),(73,14429896800),(74,12214476879),(75,279798327856874156190974746638),(76,128106058088617),(77,1135043461781430389),(78,12765709898993713274909),(79,76171477310752275358351477),(80,76473708765688922161709228),(81,9150593984535890436142),(82,1121523865061171383),(83,1139547609754845214),(85,9187491977930661314694),(86,14631223386),(87,132503232192542),(89,55617340003333672558215198),(90,299616552525231891382341410833),(91,9335174024062582472734),(93,8744621479384903303185),(94,698138216188919838),(95,1697973063901700118),(96,136903225057464),(97,1139542662825058485),(102,101717107884201),(103,276898478962457506218146157910980581873304172648218649),(104,864787896888156306),(105,623997044324487282064988283088),(106,103367622207080622914215958),(112,12987516684791496048670),(113,7674777890850203615367),(122,2089306092920087586909012038434833),(142,98967724851368),(146,13208413754460270772294),(147,15705358563),(148,68915413320611904489603206),(157,123154966519841),(163,32342344752912628822712334),(168,8486321995566612815926),(175,14462490573459618586630),(177,16644489336),(178,11745312907),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,92918531571846),(185,95117554827398),(192,1116992769119412278),(194,9335133471322622255264),(200,139104530219189),(205,8523413684433464967302),(206,3514715),(207,1035927981128999046),(208,124806650757288),(209,34714767393885933500583382057903757640672481845282),(213,74962256293718160435437736),(221,1026919683100868776),(225,136354475982937),(228,16308920494),(230,1053937981860438154),(240,1491104),(270,1026919682765324456),(273,97866333896838),(274,215426352766793142379607146513),(275,101167352135815),(279,16242262243),(282,68915892990007614341767314),(289,129204563075226),(290,119307146248326),(291,129758144512175),(292,869295345141883040),(300,95667310641286),(318,125356406571176),(321,3914960653222330720815995653595150),(340,106115221545129),(341,136902151102633),(357,8633945522390900760714),(358,869295894897713319),(359,2028466291749516060052333485178886),(360,136355885244595),(361,9298276039463032750258),(370,133053122248872),(374,119860391919772),(376,106115221545133),(379,96768768655499),(380,1067447679351627914),(389,7121271975400785174695),(392,1053940181017919659),(396,15704965226),(401,1008927823371657360),(405,15436529766),(407,14698234013),(410,13872496542763753201720),(413,47832447041559),(415,34760233285634986286137366),(416,128104850071694),(419,2454458798891753094050231674617904),(423,13825917006),(427,29319808829438021958082586),(428,34155733468823776454246414),(431,255044967790932805512935505942),(435,12215091228),(442,1121530462130938039),(443,792729752825897095),(447,1044958273215070297),(448,70730536080009972552138919),(449,1139544862251368620),(455,963870379439546391),(458,68915892971992665807995026),(459,132504104657065),(460,66526426882078),(461,8892357580805304320145),(462,614091710252350758871991992470),(464,1085492869623087313),(466,136902151168160),(468,1878051077896093722),(471,1117027414004367540),(474,15772016794),(476,1135041812513849524),(478,96217603432582),(479,119861331779735),(482,29319808793404826892607514),(484,968374537145409671),(486,1090000867430719627),(487,1139547061408850093),(493,9187577558973266985127),(495,133605831123122),(497,5111783787408652626005323712725159),(508,133606434857133),(518,15906259117),(521,106115154485424),(524,1121515066820567210),(529,1121521666105204940),(534,9298276039463032791223),(535,7932924206094562181166),(540,9298086833846011830353),(544,68915892985501815422681256),(564,309521584107469916310260129817),(567,3481963),(578,1135030266232520860),(579,12987016787981636993041),(588,12765628834750780792858),(597,74054860457265503704383520),(598,8929034874177625145458),(601,8671001163217602461900),(603,1121523315976634537),(606,16242229475),(608,1562793056464879630),(609,1058471821681836238),(620,1135043461982617780),(631,1121521666642092236),(632,9335151511559252312235),(634,1085463729074946190),(637,7121276478999942758446),(638,16175112368),(644,1117024664621465768),(645,1080992019110232232),(647,1117024664621220008),(666,3894579199952133019351631326871566),(676,1080994218401956012),(678,9298240006267967209642),(681,1044962122311000233),(688,75264635363083714307678375),(704,9150666051479267508390),(708,13872496542212319518776),(712,1139544311555875029),(718,299615645461891783585207615510),(722,279805582297415733729370046486),(723,8412584591307564245127),(734,1135041812513890484),(746,34759975017706604842237978),(756,14499591230488700059682),(758,16308936874),(760,3481969),(761,3547423),(767,29319808829433623911571482),(768,1040455770549117063),(772,3547417),(776,3039575),(777,8670987648019868237962),(782,129204361674894),(783,53328528785425),(784,80273610948638),(785,68915892971992665942253714),(786,1080944184179867760),(787,702641815480746012),(788,113811198886027),(793,1053922586415644778),(796,8412584591307564245134),(798,1116991675178483832),(801,8523413693231168536710),(802,136905506963637),(803,1085489020191482032),(807,9187564044322335940742),(808,119858714083474),(810,13355924648408021327914),(812,133605830877301),(813,15237492543926395592746),(815,318534537220799876854692193471059435110414),(816,963871487609421970),(817,15772025007),(818,1544778107864006670),(820,824256049930616982),(825,114852565094406983399596124),(826,1562812850090164274),(828,133605831188693),(839,1392787),(841,1616856045618741298),(847,11946614931),(853,139104933011692),(858,1135043453391888414),(863,123706736386205),(867,106114684526737),(872,614091105752709613889171071176),(874,1094492919233298567),(875,27808651518889292021841934),(880,792729753094414482),(883,1237139),(894,80273610948632),(901,1117019166458298457),(902,1117024664016519257),(910,1135030266030686301),(913,792729753027223687),(937,864771402066083904),(938,927821796849270862),(939,963869287847886934),(940,981864992377716826),(941,1008886590141939808),(942,125903880405126),(943,623996742240588306150480822446),(945,73450951463264434129682638),(946,11409793163),(947,9298028306845622304814),(949,15771869323),(963,1573046),(989,1062970471224410176),(1004,3449209),(1008,15033876576),(1015,3088753),(1019,8412526042313250930856),(1022,8486047271590759768153),(1024,103367400792108542938767439),(1025,284755528881373903497283764246),(1028,36574286124865180886564896),(1029,13872496542763753201752),(1030,15772000410),(1031,133603012305062),(1034,3481959),(1035,824256599686439062),(1037,299616249703458678613349761050),(1041,16308953258),(1043,136902151168176),(1045,133602676392070),(1047,279807093713012229090033926223),(1049,139104596893867),(1050,1044962122311065775),(1053,3514721),(1054,3481935),(1055,1085473625417785504),(1057,3383643),(1059,3121499),(1064,1139531664957218976),(1065,16980418780),(1067,139103993299117),(1069,3383639),(1072,133053122248874),(1073,8486321992267675230262),(1074,106114617548960),(1075,9150593984536427307062),(1076,2892119),(1078,100616455241875),(1079,2072805),(1080,118209782268051),(1081,12282405018),(1082,1491118),(1083,11745411211),(1084,1121523315305275561),(1085,1139547611231617208),(1086,106115221569709),(1087,1458315),(1088,129204428857510),(1089,129758144315567),(1094,123709353738286),(1096,3416411),(1097,98416425255046),(1098,8265136760399987286172),(1099,31435871735624143372337174),(1100,1044962122311344343),(1102,1044962120432017583),(1103,1040432130981970062),(1104,1573038),(1106,1089999759597133854),(1107,16309330130),(1108,113811266068619),(1112,869295345141883022),(1113,12282405034),(1114,16711983288),(1115,132505715417264),(1119,3383659),(1120,3088747),(1122,36574175493945280184918033),(1123,3383667),(1124,34156139382775536759210026),(1125,12282183827),(1127,1040432681274695830),(1129,12416622746),(1131,2028448957264014187361744988487686),(1135,136905506832565),(1136,36574286205938771480215602),(1138,129207784038539),(1139,96218677321870),(1143,8560226104488653357120),(1145,13577366650333239574576),(1146,788210208669253766),(1148,1116998273120764077),(1150,13872496542762007986201),(1152,1121515066820534441),(1153,69519986937908557633470598),(1154,8486326530506415587462),(1156,1116998822675251360),(1157,133602945056918),(1158,3023201),(1159,16308953242),(1160,1080992019110232241),(1163,136904768422005),(1164,1044962122311327951),(1165,133605831098551),(1166,32342381650910976496230442),(1167,12987016787981905403921),(1168,127007620407462),(1170,34156139337730741036646417),(1174,29319698144468883111936022),(1175,16443154602),(1179,34156139369260888915304480),(1180,134156727894199),(1182,129207784259723),(1183,36574286156395326617550880),(1184,1008859097451470877),(1185,1067478470241165512),(1186,6420115518126182506542),(1187,1044962122311065769),(1188,13577312604388730871887),(1190,134156727763127),(1191,133602944966795),(1194,240188175867049786649616834577),(1197,9335151502766045298844),(1198,34155991763778151360233489),(1199,12618090910408166268950),(1201,133600998670470),(1203,1139547609419415733),(1204,1634850650502807566),(1208,1697919189174255696),(1209,1094503367748239538),(1210,76171514204269013099806900),(1212,128106058154153),(1213,15369437304),(1214,1121523865061089449),(1215,13577312604388260962352),(1216,69520909405732027682111622),(1217,139104060088499),(1222,11812593834),(1223,1139547611231699127),(1225,34155733468823776722681870),(1228,98967590600734),(1231,1139547061408858292),(1232,5111781309108619257439356522528798),(1234,864790096045736000),(1235,7084360468456138932288),(1236,8892118868581959295122),(1240,36574286124867380446691360),(1242,8486466149785069477952),(1243,101716571013289),(1245,100067639132328),(1247,12416622762),(1248,1080977166776803345),(1250,34156139337730740969537553),(1252,29319698108434585984573454),(1253,36574175471427282584936465),(1255,9187505475537685807239),(1256,12986944725439192760337),(1257,11611095179),(1258,1490968),(1259,8670987648019868278922),(1260,129207784521903),(1262,16107618416),(1270,62127843033105),(1272,13577312604384972226577),(1273,96768768532615),(1277,6789226074625692450954),(1278,1085466478122491934),(1279,139104932954293),(1283,8265100726655300206736),(1285,16443154571),(1286,127005875363979),(1287,130303873360038),(1288,12987016787981905813536),(1289,13577348635934797389872),(1292,53330676293662),(1293,136902151110825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc40086110ae1 0x2dc20584230e66 0x188402187430e76 0x1cd434782a101fe) (w 0x161439e802d065e 0x8b405385df0bba 0x2de00f8823053a 0xc9c1db8675087d)) (q (w 0x1cc424980e30e66 0xb8404780c1016e 0x3fc39a86210086 0x1cec39e802d065e) (w 0x7c41187430026 0xa84076829d045a 0x167c2c285df0d1e 0x250a016c0a70bba))) (q (q (w 0x23c17d837b1242 0x1c4c07f86210332 0x10fc21d832708aa 0xedc2b886bb033a) (w 0x124439b87330e6a 0x4c39d848d0926 0x1b92021c0ed003e 0x1d040968041138a)) (q (w 0x1ca403082c5104e 0xc5439b889d1142 0x13fc2e2840b09de 0x7c009873b05c2) (w 0xac20082fe816f 0x21e40c7826d09c6 0x14e401d822f0a02 0x10c05b82d70a8a)))) (q (q (q (w 0x16142cf8529005a 0x8b405385dd0bbe 0xa74150868f0e86 0x7c009873b1046) (w 0x11843b28712805b 0xee201ec737007a 0x16f2021c23b0462 0x24bc00f802d1046)) (q (w 0x7e2053c0130b82 0x18445040b78326 0x3060c9819907b6 0x18400a89791331) (w 0x30413482311142 0x38e00f80130b6e 0x227c0f880af1221 0x304134823101c6))) (q (q (w 0x16dc00f8013011e 0x7ca060c0a7063e 0x6cc0f940e393fa 0x2662072c31f0a16) (w 0x38c00a80e50a02 0x9a411880a70b6e 0xf200ac01f0026 0x4c13680150156)) (q (w 0x18840168747003e 0x8439f40158182 0x37c023826b0a56 0x193c01e8741084a) (w 0x1d1c00f80131142 0x30431085b7005a 0x159a010c0a7002a 0x13bc21483a10a86))))) (q (q (q (q (w 0x1cdc09d89d0808f 0x135434b883b008e 0x13c45488a50e62 0x8c401d86e513fa) (w 0x1cec135801d0476 0x1cb4205801f0026 0x65439e824500c2 0x842db80130ac2)) (q (w 0x3043108183035a 0x5400f80a709d2 0xa8c13380e2802b 0x7600f89991352) (w 0x8600980150831 0x1d0c452869309a9 0x60c135822d0476 0x2664071801d009e))) (q (q (w 0x170c2c284e90042 0x542e284f90e7a 0x2da00ec01f0026 0x7c0098021811e) (w 0xb64506850a808f 0x1884016829d0086 0x171400f801d008e 0x542e18013002a)) (q (w 0x24040f9401d8026 0x7c0c38013002a 0x6cc413401d803a 0x7c00e88a1014a) (w 0x101c06f4047802a 0xedc21f40a78056 0x36c0ce87350e66 0x188435d8327089a)))) (q (q (q (w 0x8bc1e6856f0a4a 0x3b405384e7095e 0x1d0c13685850542 0xb0c0ee822d101e) (w 0x10c16c850b00be 0xb41ba801304d2 0x18400a801f014a 0x10e023801d1142)) (q (w 0x1cd439880690505 0xf4082873f091a 0x66426d86210a46 0xa8441186e507c6) (w 0x2664161821b03ba 0x4c39d80431166 0x294394802d0e8e 0x1843a08015003e))) (q (q (w 0x56023801d1142 0x5400ec23900b5 0x16a00ac01f0026 0xb600f82390026) (w 0x2f201ec2390539 0x27f44c640438046 0x7a023c0611142 0x11e023805b9166)) (q (w 0x543a284eb0e82 0x19cc1eb81a280bf 0x7744cf40698a56 0x1d1c16180a78142) (w 0x1b04369880b00d2 0x238435c88c70be2 0x1cbc39f88a50ade 0x1d1400987390e4a)))))) (q (q (q (q (q (w 0x7c4118743002a 0x1d0414e822d00b6 0x202a034c05f008e 0x155c35487d9008a) (w 0xb0c0fd899f0a52 0x208c00a87450026 0x11c3a0805b003e 0x148a02dc72d00be)) (q (w 0x4c161854d03ba 0x7c41184cf097a 0x16c3968069008e 0x1a600982c280b7) (w 0x1b8410880bb0dc9 0x1cec027803b0a46 0xa84016801f0026 0x17a40af404f9142))) (q (q (w 0x1354092852d0036 0x9ec13f8815068e 0x15bc47086b90576 0xabc027873f114a) (w 0xa74116805b0572 0x12f402f80470e82 0x95c39c8725099e 0x208c3a180150e8a)) (q (w 0x10c467401b803e 0xb400f8013113e 0x9b401584e68087 0x6c39e80130332) (w 0x267c3a34047803e 0x228202dc5290a56 0x2464398405f80d2 0xedc19884e90e66)))) (q (q (q (w 0x17c421d843d0aae 0x19cc36986db1086 0x7ec053874708b2 0x1c4c39a805b00be) (w 0x11c31080ff020a 0xa8411880ed0086 0xb400a8745053a 0x1cfc00d873d0e86)) (q (w 0x153c00f8823045e 0x38c11882688157 0x4c03088a1032a 0x14c31040bb803e) (w 0xa840168527008e 0x1cf405d87410156 0x11404440478036 0x1b92044c01f0026))) (q (q (w 0x1cec0fd804113e2 0xf34294805f003e 0x17c415080431142 0x11c257856f0d72) (w 0x8b400f88230e86 0x1cf405d8741053a 0x224310405f8036 0x15bc46386c100be)) (q (w 0xa741168047095e 0x6c39e80bb0e82 0x1d0c01680150e8a 0x1cca00dc01f1046) (w 0x101c39a87371036 0x9b42728443094a 0x1d140098527097a 0x244228812d01da))))) (q (q (q (q (w 0xa842c285dd022e 0x208c3a1801b0d6a 0x69c0d98015003e 0x29c16283cf0076) (w 0x8c4009873b0586 0x1d0c00d86b5053a 0x153c00f80151046 0x13c05386e0808f)) (q (w 0x11c4508043097a 0x8c4150802d0a9e 0x1d0c00d86b5053a 0x5600f80151046) (w 0x1d0403080af01a1 0xa741508231002a 0x188200ac01f005a 0x9a413580290162))) (q (q (w 0x7c00980510532 0xb614f801b802a 0x23c13483410075 0x232c31040438326) (w 0x7c009873b0086 0x5445081c5037a 0x232c00f40438036 0x102c070401b8036)) (q (w 0x177c2e284510942 0x1454294852b0e8e 0x1ae435d846f1076 0x11e00a81b90026) (w 0x4c02389170add 0x1d0400a81c70e7e 0xa0405389a0808f 0x52c023874509d6)))) (q (q (q (w 0x2bc10887410dca 0x7dc11682310076 0x18840c9808f04d2 0x20d439e88a50036) (w 0x4c39d86fb0086 0x7140de872d003e 0x22840e3822f0e86 0x364135401b802a)) (q (w 0x65400c89728087 0x6c11d880f04d6 0x4c45081c5038e 0xb2a00cc015003e) (w 0x1cec01d81bd101a 0x5414c80190026 0x2ca00dc01f005a 0x64009873b0c46))) (q (q (w 0x188400d818d0462 0x11e00f802d0472 0x352027c0690031 0x22439a86c110b6) (w 0x1bec3a186b50922 0x1b439885ab0476 0x1ca406d8733008a 0x1b940308741008e)) (q (w 0x1cf439d80190082 0x13c0d9802b09ca 0x634009826d018e 0xb411c86210036) (w 0x14a4462405f803e 0x17c246899f0e6e 0x16ac022806d0e62 0x8c411d80610e82))))))) (q (q (q (q (q (q (w 0x1b940fd80470e52 0x1bec39d80190082 0x1cf406d8733018e 0x4c136802b09ca) (w 0xb411c8621031a 0x6c02781b3003e 0x1cd442d895e808b 0x1cc424384910cfe)) (q (w 0x4b4253806d0e6e 0x1d1405282c50816 0x1ccc272873d008a 0x9b406380db0056) (w 0x1d0c03087410026 0x8e4310818d0476 0x6c0d980470e52 0x6402780410dca))) (q (q (w 0x6e00f873b005a 0x6403089ed0e81 0x2604001803e808b 0x1400c801f06f6) (w 0x13402a81bf0396 0x1b941be80150036 0x63c01d403f808a 0x1ca022c26b04da)) (q (w 0x6403087410026 0xfc06f8044808f 0x4c39d80470e62 0x6fc0058005003e) (w 0xb0a01fc0150036 0x6400f80130006 0xe00a801b0396 0xfc43a183ad1235)))) (q (q (q (w 0x2292026c01f12be 0x11439e880b0cb2 0x1454257804d018e 0x1aa442d88bf0fb2) (w 0x4c29588f30d4a 0x1cfc0df81b9003e 0x1b94100803f0396 0x71439483ed0006)) (q (w 0x1cd400c80610e82 0x5400d873b0922 0x8ec11880a08007 0x7c0018747053e) (w 0x16ac02881bf0396 0x6403080150036 0x1360c786428007 0x1cf427588a5105d))) (q (q (w 0xec01f8731009a 0x8c402d822f0e76 0x72c39f823b0e82 0x140df83ed005a) (w 0x5400c80610036 0xa01fc5ab003e 0x164001c03f0732 0x7c11d802c807f)) (q (w 0x640098086809b 0x13ac45288c8809f 0x6403087410372 0x5400d81cb0e7e) (w 0x13401f8731008e 0x1cf420384e6807f 0x16c027826d007e 0x4c39d82310076))))) (q (q (q (q (w 0x6fc00c80610e82 0xc39985ab0e7e 0x72c026822f003e 0xe01680150036) (w 0x69c052824504d9 0xa7c413803b0366 0x1440018745005b 0x6c002800b037e)) (q (w 0x4c00f80150032 0x26dc0d040038e76 0xa340d0400b937e 0x3c37e4013850e) (w 0x1c240048709001a 0x340048632802b 0x1a3a00cc7e5001e 0x240b4401b837a))) (q (q (w 0x684169403f801e 0x1d52023c28b0512 0x1efc007800d0012 0x13e1198268809b) (w 0x16606b80c90e09 0x3400780090eb5 0x16602c838e80b7 0x17e09a81390de1)) (q (w 0x16a008c00d0021 0x3c256405b8fae 0x1b609b873680d3 0xa4505869f02cd) (w 0x944129826904d6 0x1b603687068053 0xa039c2b10005 0xc2c1344087856e)))) (q (q (q (w 0xbc4107804d0076 0xb1a044c7bf0586 0x7ca052c159042a 0x6f4104829d04c2) (w 0xa24142804d0157 0xd3c3d2876f0112 0x23e2026c073010e 0x654507408982f6)) (q (w 0x2ce02c8732815f 0x127205dc1c50539 0xf7c1e540bd88a6 0x55c16240c18b06) (w 0x2f61c980bc8193 0x1772068c2150d8d 0x77429240d58b26 0xe7c1cd40d783b2))) (q (q (w 0xf6c12883e281c3 0x39612985da81c7 0x251a073c2f713f5 0x16841c140f1836a) (w 0x3e60c980e681e7 0x9ba07dc1c50ec9 0x3c004800d02ce 0x76c15041098076)) (q (w 0x43603f81f68217 0x43e0e0853d0a49 0x1bd2088c07f03f1 0x44e4e086ef070a) (w 0x400f82b50f41 0xb0c0ec82a0803f 0x46628084e4822b 0x1c0a090c117053d)))))) (q (q (q (q (q (w 0x82c0fa41238822 0x16419d4125837a 0x61c0fb413b87da 0x19a40fb41418422) (w 0x3401f414b830e 0x3c0068106807f 0x72c1a28524829f 0xa601485da82ab)) (q (w 0x1a20afc3110539 0x147c0e640698fd2 0xb44085844f00aa 0x4042ee829f0bbe) (w 0x25fa02ac32f08e2 0x59c134410183fe 0x5be004800d02c3 0xb7416f848310a5))) (q (q (w 0x6264868a1082f3 0x53c15141018202 0x21fc0b6418f807e 0x30611d808d0182) (w 0x1e0028007020d 0x420c7c1bb031d 0x5ba008c009001e 0x5ac0b0416f8376)) (q (w 0x21fc113816882c3 0x260c4cf419d853a 0x1f0429587c28347 0x240078626834b) (w 0x3c31241b7801a 0x1c6a0dfc00d0012 0xcdc21f41c18266 0x211c2e740f781ee)))) (q (q (q (w 0x74607f8752839f 0x1d5a0e9c1d9007d 0x5ba0eac18f091e 0x5ec114416f801e) (w 0x18400b41d782ee 0x684261818e83bf 0x184c261803e83c7 0x166c1c141e58342)) (q (w 0x4e438141e782f6 0x4fc50c41fd827e 0x80644c84b683ff 0x3c00680090eb1) (w 0x6fe3f381be8407 0x177a101c7cf0405 0xfc14e4205822e 0x86e437803b040f))) (q (q (w 0x1fd2008c6f30021 0x187a10fc711083a 0x4e43714233827a 0x20fa09cc2330dca) (w 0xfa406242338512 0x1202062c11b023e 0xa14023411b86c2 0x36406d816c808f)) (q (w 0x6ec0048904823f 0x3400481288483 0x9b40d3803a8253 0x91643782c304d6) (w 0x8a2120c2890481 0x1c840db424b83ba 0x9360e58160836f 0x4ea026c48d0099))))) (q (q (q (q (w 0x3fc4e9413b84ae 0x8062808200849f 0x11a2019c0870065 0x53405a4145828a) (w 0x24604882a0816b 0xc2a071c8b501c5 0x454016414d850a 0x95616c8a06805b)) (q (w 0xb120ebc1d70825 0x904122425b850a 0x76410d424190de 0x76612d8823058e) (w 0x86e50987ef1015 0x5aa12ec1871101 0x6f414e425f8472 0x9ce043801684cb))) (q (q (w 0x1d5c31e840f00b5 0x9de14487f684eb 0x76213dc8330705 0xb1c16280a70512) (w 0x8e402140a784b6 0x9fe09e84868087 0xa0606f80b10779 0xa0e13481e90539)) (q (w 0x1d7414dc1bd007d 0x8e413082f703e6 0xa9e01d8282854b 0x7f60fe81ff0e59) (w 0x7fe11d89031215 0x5860b6842d02c1 0x200a156c41d0e05 0x3f40e842af88aa)))) (q (q (q (w 0x4ce39681330e36 0xa8414f823902d1 0x7060e0872c83a3 0x7040a4813f0e25) (w 0x5960b281d08293 0x1e920e0c2510bb9 0x19e424041d1936a 0xace216808c8563)) (q (w 0x7dc0fc81af0535 0x8f41e385828573 0xde01b8324847b 0xaee26484cb0ac5) (w 0x1482059c13b0165 0xb1209dc35b06ca 0x95408d42bd939e 0x1c1c02f87368237))) (q (q (w 0x4fc3d9405f8272 0x4fc3d441398fb6 0x4e439f413f8e6a 0x95610c86ec8273) (w 0x1c6c381812f0e59 0x4de09b86f8825f 0x1202160c4c70965 0xac2165c2d705b2)) (q (w 0xac63b184b906ca 0x1262168c3610c8d 0x4da0e7c52b039e 0x4e450841318262) (w 0x1c7a09bc7db0fe2 0x4e60a487ab1282 0x1b60fe806d0f55 0x1324453840309bd)))))))) (q (q (q (q (q (q (q (w 0x16442414149898e 0xb4e3b184b906ca 0x1d7a16ac2d71129 0x1c4a16cc9390476) (w 0x4bc09886fb0286 0x4c62458484825f 0x6ea0a1c5770ca1 0xa8416dc237037a)) (q (w 0x255216fc1170242 0x3ec4b142e1870e 0xa8416d829e85cf 0x2240e2800a85b7) (w 0x203c06c842d02c2 0x8ec0ca83c904de 0xaec069400b8f0e 0x34e245811b0016))) (q (q (w 0x1b8208dc19706ed 0x58607f80fd02d2 0x34c10c811b05ce 0x1b52069c8a10262) (w 0x3f40b4411b8332 0x666411890f00a2 0x120416e83610da1 0x49c33c848b0596)) (q (w 0x20447a42bb81a6 0x864004800f001a 0xb741688213041a 0x19e4322848b0902) (w 0x228415d80d3024e 0xb7c163400980c2 0xb9c07e816c81a7 0x2c45042bb81f6)))) (q (q (q (w 0x7e40de81a08017 0x102427280230a02 0x237c15d82fd032e 0x1f040d285148577) (w 0x247409b41a58f8a 0x210c237867f034a 0x3b40dc843b0cee 0x15e4257829f053a)) (q (w 0x122c22882bb075a 0x4660c58118826f 0x6840de88230f0d 0xfdc1fe88df0232) (w 0x65c2734119826e 0x3f4111413785fa 0x69607d82e71056 0x2c0048119026e))) (q (q (w 0x46c0cc400b8262 0x36127800c8233 0x622005c00b1141 0x13942748949027e) (w 0x14ac0d282fd032e 0x4020c4c7d30fa2 0x1f340c48773027e 0x1f443e9852b0916)) (q (w 0x2c3de87d50f52 0x2e004813108a2 0x1394287820f0131 0x2660d282fd032e) (w 0xb2c04c819910e9 0x4c400580090916 0x26408d88748203 0x2c098848b0596))))) (q (q (q (q (w 0xb8204cc1010012 0x219415e4101827a 0x6940a482db022e 0x26424582730556) (w 0x2e00481310016 0x49c0d282b3003d 0x26416c801e8133 0x2c09386790262)) (q (w 0x8ec1e481988133 0x4f609887871142 0x69415585a701a5 0x120416e813d04e6) (w 0x2409886450916 0x26400581270cf2 0xd941ad88828013 0x8fc1ca87868017))) (q (q (w 0xf9c4a6857f046e 0x2c24082c107ba 0x26600481c70916 0xf9c4a640d390ea) (w 0x11c0ce413187ba 0x25341e388a107f2 0x34c11d81310ebe 0x2404c848b0562)) (q (w 0x234021824c808f 0x1484292810f0026 0x4c4240836506b6 0x7c004848b008e) (w 0x11e19688d68013 0x50a04cc2f71055 0x83c0ea40d3878e 0xa744c682370412)))) (q (q (q (w 0x120a087c86f038e 0x6ea09dc5910276 0xa744c68237041e 0x39209ec86f038e) (w 0xc6209fc1910a3a 0x43c04a83c50662 0xd3c00187e101de 0x122c1b380ad10ea)) (q (w 0x4b43c3800907da 0xcc4080410f83c2 0xad40e387990dd6 0xd3c00187e10542) (w 0x45c0a980ad10ea 0x1e1c0f0810f08f6 0x232087c00908a2 0x243a0a1c1cd0112))) (q (q (w 0x8ec1ce4189929e 0x64406c81068323 0x46c014818912c6 0x4c4245848306ca) (w 0x243c0c481068323 0x240c88127047a 0xf240a14107821e 0x41c0cc88230312)) (q (w 0x7fa083c10f0476 0x75408f890b031a 0x2c29280290396 0xb4c241836506b6) (w 0x4c41f681790276 0x122c004810f07f2 0x63409f82968017 0x208c06d808d1216)))))) (q (q (q (q (q (w 0x24083800b0332 0x10c42044029821e 0x8f4436812709ba 0xb5432880d301b2) (w 0x34e098823b12b6 0x484053823303b1 0x24014848b01a6 0x902069c10f0476)) (q (w 0x4640cc825b01b6 0xfe40e3800b0242 0xa411d829d01a6 0x5b2005c10f0012) (w 0xf1c4c7811b0312 0x9aa014c593129a 0xfe4009887b077e 0x8ec4a68029024e))) (q (q (w 0x43c0058593131e 0x3640b440098012 0x9aa005c26f0792 0x4e084803b137e) (w 0x4c0c389b704d9 0x5ac01181f88027 0x2da014c23904ce 0x2cc39540b78046)) (q (w 0xc1401b405980b2 0x96012819e806f 0x2ce148828f0fed 0x34e161828f10c1) (w 0x34c147886f0535 0x149a069c2c31436 0x8ba083c1c705da 0xec0d780f104ba)))) (q (q (q (w 0x654467826f0112 0x4260e388e681e3 0x14d2087c1230f55 0x25343db411983a2) (w 0x94c15c411b875a 0x3d2046c08d129a 0x139c24487b10386 0x1cb415c82870056)) (q (w 0x1e1c3d788a10f4e 0x1e9208fc78704de 0x48e2ce81218922 0x8bc2da80bf1299) (w 0x227427380bf89d2 0x9bc01581230f62 0x1e9c20a87530196 0x1ed400587b90206))) (q (q (w 0xec143825311a6 0x50415c81c50432 0x1ebc0fc812503ee 0x228430e87870e5a) (w 0x1ea2091c70304e2 0x8ac42d812312be 0x13ac2da81f70d82 0x32c13888a10f6a)) (q (w 0x11a098c72d0e06 0x162401a80310152 0x3ac074851901ee 0x182423788910d82) (w 0x19bc335866710b6 0x32c1db895f067e 0x3d40904031826a 0xc43d488d301da))))) (q (q (q (q (w 0x6e410c86ed026a 0x12c409881f903ee 0x94c3dc89390f6e 0x1eb40bb817b050e) (w 0x1ecc3c387a30ea2 0x187409387b104e2 0x1cb438180cb1142 0xc645087af0572)) (q (w 0x10543dc82870571 0x1e1c45087af0062 0x6c4d240318e06 0x59c0218287006b) (w 0x1e1c45081870326 0xab424587aa808f 0xa8a054c0470f72 0x8e40c388d3134e))) (q (q (w 0x22840c981670086 0x11c04440e98f0e 0x1e1c0c981670086 0xcc43d240479142) (w 0x1eca044c5ff0926 0x122c3d58089020e 0x2694129894d097a 0x1ea438d812f008e)) (q (w 0x3b408180fd0172 0x59c05480e90086 0x22840c381950326 0x208c25e40438f0e) (w 0x220c0098527015e 0xc9c19887b3038e 0xbe42b240478f5e 0x264c0ae87b5018a)))) (q (q (q (w 0x6d40d7806500f2 0xa6411881bb0572 0x21c4137826d02d2 0x1ebc00981c50086) (w 0x7f424b87871142 0x1ed403289928113 0x10c00d89a903f2 0x2240de824f0542)) (q (w 0x22841b48047092a 0x10cc0fe84970f0e 0x5cc0c981108113 0x2a60de824f0036) (w 0x5a4118807f0571 0x714436826f04da 0x26940b0887280ff 0x1fc0c9818703d2))) (q (q (w 0x22843d780a90026 0x71402140a98f0e 0x61c01d829d1142 0x2be3c388a10f5e) (w 0x7e401188770ea5 0x21c445087af0026 0x1c6a062c787015e 0x1bb420e81470112)) (q (w 0x19403c87030f72 0x6ec13682b9051a 0x2c3d980db0462 0x3140e381c502d2) (w 0x22843d780af10e2 0x22624987a50f0e 0x40422884530f75 0x1e406d86ed008e))))))) (q (q (q (q (q (q (w 0x283c43b81f90ea6 0x1e943c3872d10e2 0x228404481bd0926 0x1bb403b8124815f) (w 0x93c38d84550202 0x228439680470086 0x22424987a50f0e 0x2ec0b94043815e)) (q (w 0x64c02180d904ce 0x1e1c4508089015e 0x10c0c982808087 0x1e1c45087ab0f52) (w 0xabc08d835680ef 0x12c446385728113 0x247c3d983b70cfe 0x1bb40aa822d0f6e))) (q (q (w 0x77405d87b51046 0x22a400984f5024a 0x22843d781c500fa 0x115402187a70f0e) (w 0xd2057c0a90e36 0x32c208808904a6 0x59c11c826b0e06 0x1c6c09c80ef015e)) (q (w 0x61c3d880770152 0x22843968193032a 0x10c24a87a70f0e 0x5aa01ac7ab0f52) (w 0xae403bc11100fa 0x9b4436807f0462 0x21a413f407d84de 0x10443da86ed07e2)))) (q (q (q (w 0x1c0c1098211076e 0xa407387b7134e 0x1cb4131823b0462 0x10c3d387871142) (w 0x2fc3dc4029818e 0xa1c129889d09ce 0xac0e382b90062 0x1f406381110046)) (q (w 0x9c43d788a10f0e 0x9a438184110502 0x1ea402187a70052 0x1ebc450878700fa) (w 0x10c24a80350c52 0xa63d588a10f52 0x112c08f808d045d 0x1bb4469828101da))) (q (q (w 0x9a409182b903fa 0x123c3d587870f5e 0x187401484910f4a 0x272201ac0c71142) (w 0x1bb41bf81d100d6 0x5041a081fd09ce 0x8c40dd802b045e 0xd413188930476)) (q (w 0x1eac3c3872d0f5e 0xa424887a5091e 0x7e40e281bd0c3a 0x52c01d40359142) (w 0x7e40de803504de 0xd63c388a10f5e 0x8bc30080790231 0x71c0e281eb02d2))))) (q (q (q (q (w 0x4aa021c0650f4a 0x1c4076868b0be6 0x7cc105820d0542 0x32c20880430026) (w 0x242c436870303fa 0x1e1c450872d0f5e 0x123c3d384910f56 0x4e01a80650052)) (q (w 0x6f443b868f02e5 0x8e402b40439142 0xb8c44e89b480af 0x1e1c02b80de80e3) (w 0x4c01a8023091e 0xdf447740798052 0x1c4496835900fb 0x234c208800f036a))) (q (q (w 0x39c058870303fa 0x1e40e281eb02d2 0x4c06380230086 0x22843d7803500ca) (w 0x123c3d387ab0f0e 0x3e01484910f4a 0x4e2d2807d06bd 0x1e9c39680cb0e05)) (q (w 0x4a01ac029091e 0x13a43da838704aa 0xd444b85a506be 0x60c3d287a70f56) (w 0x3c0ca81d10f62 0x124424787871142 0x43c3d340138052 0xcba01ac029091e)))) (q (q (q (w 0x4e40998873134e 0x64c0c380350026 0x22843d58029001e 0x19941f9400f8f0e) (w 0xedc1d4865c8027 0x74402387b706e6 0x2ec0ca82670476 0x1343c388a110ee)) (q (w 0x1ea424587a7091a 0xa02014c00f0912 0x2284118826b044e 0xd6007848b0f0e) (w 0x3401480ef0e35 0x12243d4872d0f5e 0x843a9400d801e 0xd44d3801d001a))) (q (q (w 0x1e1a006c7871142 0x76007848b0cc2 0x9ac00e80b110e5 0x1bb4092803b134a) (w 0x1ebc006806500d6 0x1343c388a10e5a 0x7442ea400d801e 0x2c404280f10f6e)) (q (w 0x12343c388a10f5e 0x105407684890f52 0x3c24587a70f72 0x230432a401d8e06) (w 0x139c27484af0b6a 0x8c0158031113a 0x743a9819304de 0x1ee43d984150662)))))) (q (q (q (q (q (w 0x234c0dc81c7038a 0x8c44df828704a6 0x1e9c02687871142 0x3c24487a90916) (w 0x37a00ec70304e2 0x98405d4021816e 0x130421f402990ee 0xa841db838901da)) (q (w 0x1943db86ed0f6a 0xae4485820b041a 0x11c3a9819303e6 0x1e9c02687af0042) (w 0x3c24487a90916 0x744d28029134e 0x6c4508787001a 0x2284006801d134a))) (q (q (w 0x10541988012801b 0x1ee403280cb0f66 0xae438181c700e2 0x1ebc06681b5051a) (w 0x122c3d3804d0e5a 0x5dc00784890f52 0x1e1c450800d030e 0xedc1c482248027)) (q (w 0x1edc03887b50dda 0x6cc1098211018e 0x4c073826d101e 0x1e9c3d4800d030e) (w 0x3c2458489009a 0x363c388a10e5a 0x2182007c35b0691 0x1cc0064013937e)))) (q (q (q (w 0x760ac82c8801b 0x215c4068053001d 0x18e40fb400f81ae 0x76110801c8043) (w 0x1aac25280a70019 0x21f2014c40d0bbe 0xa4018c00d0066 0xa2c00640298476)) (q (w 0x2c4135840d133e 0xcc0064035853e 0xa7c058826b006a 0x103403a85de806b) (w 0x122401a803110fe 0x2142018c29f0052 0x29a01ac47b02ae 0x21c0374043874a))) (q (q (w 0x123428480370a8a 0x209c2c084a9094e 0x7741618261045e 0x42c00381590916) (w 0x122402184a50bbe 0xb0c00382a5006a 0x12942ef81dd0216 0xa424480350086)) (q (w 0x53c12140298062 0x10c124825b0376 0xaa2018c86f10ca 0x53402740378512) (w 0xec0c78651050a 0x14ec014403b90de 0x12942ef803b02f6 0xdc03084890062))))) (q (q (q (q (w 0x10c12d81e48063 0xc40ab803501f6 0x184244848d006e 0x24bc09e88608063) (w 0xd62ee8857038e 0x1c6401a80590cbd 0x4b4252815700d6 0x7843758095015a)) (q (w 0x122c24480a50062 0xc60268003056a 0xbc401b82a70585 0x7c01987ed006b) (w 0x6cc4be40318062 0x75c11480c1075e 0x129c0ac86e70bba 0xb0c1628245094a))) (q (q (w 0x184245848909f6 0xc43c2888d10ea 0x3c413403b810e 0x5ec0ba802900ba) (w 0xc43c288750076 0x1840438489091a 0x27403382ce801f 0xca41998891107a)) (q (w 0x1b5c04b86170c36 0x11641c4806b0256 0x32c38b86e901de 0x7ec09686bf02b2) (w 0xc16182c50dfe 0x42e38033009a 0x1dc42448773001e 0x1ddc030877f0916)))) (q (q (q (w 0x202014c0870e92 0x3e4458818705ee 0xcc246820f003a 0xa400780010b8e) (w 0x171c01980c8803b 0xd2018c00f0002 0x24e404d403b82fe 0x133445a80ef039e)) (q (w 0x6840db84590032 0x6fc10181e3031e 0xbc400e80310076 0x171c00080330052) (w 0xc0268061001e 0x2632007c489091a 0x1cca00cc1bd0412 0x7ca00ec78d056a))) (q (q (w 0x3ca012c1f5004a 0x24bc2ed402982f6 0xce072899e8063 0xf7422280b90795) (w 0xb140d781d28087 0x21a44af4047858e 0x32027c411093e 0x64c0b2405385e2)) (q (w 0xf6166803c80bb 0xf4142801b037d 0xe401a401b830e 0x3400d862500a2) (w 0x6e3f3819300ba 0x8c401cc6230019 0xdc00c87f680a3 0x9bc11c82310c46))))))))) (q (q (q (q (q (q (q (w 0x6e00d87e7001a 0x176073801904ed 0x32033c0c30141 0x32035c1bf0512) (w 0x98c132806b050a 0xe40f8406b8036 0xa8414e87e70096 0x7c42d3800c8073)) (q (w 0x99c01c88930046 0x1f9c02b829d0462 0x2c14040398036 0x7140f780231126) (w 0x8e4028400b8036 0x1ac3f381f704d2 0x32005c0390016 0x2c0c98625007a))) (q (q (w 0x2e01c806b038a 0x17200dc9750b89 0x642208177030e 0xa1401d40238de6) (w 0xee05582f08073 0xec008820f0045 0xad400140238072 0x17744978860807b)) (q (w 0x8c4010800c8097 0x22d412f808f04ce 0x8140ad405184c6 0x45416182c50496) (w 0x3c006405780c2 0x17c024806c80bb 0x1843bf4049825a 0x1dc420888a10b4a)))) (q (q (q (w 0x21c3bd87750dfe 0x17413188b50092 0x31c12f80db00a2 0x1044a2804e80bf) (w 0x18416187730efe 0x1dc43b788a10922 0x21c3ba86ff0f02 0x36c063823b00be)) (q (w 0x22d402e804900a2 0x15a027c26304be 0x5c02bc2c30082 0x98c04388b51142) (w 0x139428081a109f2 0x14402e804f09ce 0x97c01582670462 0x146030800c809f))) (q (q (w 0x8e402fc2350019 0x1ae13188b50462 0x122c01680ff02b5 0x228416183a50082) (w 0x1411c80df00d6 0xb613188b5009e 0x6e14685050035 0x6c136804501c5)) (q (w 0x8c411d81bb051a 0x21c0ef401b805a 0x114406740458076 0x231c2ee87730ee2) (w 0x1244249885b1086 0x23843b786c10b0a 0x12c427589370b6a 0x1dfc3be877b083a))))) (q (q (q (q (w 0x1d243c0876d0dfe 0x160404387830eea 0x14a4053822f025a 0x9841458033079e) (w 0x5d4116825704e2 0x15c11d80610076 0x11401d817d02ea 0x1dfc10d877a8067)) (q (w 0xdfc27280870f06 0x161444980db0056 0x1dc405188028057 0x1dd43c0842f0ee6) (w 0xac2ee8451010e 0x28402a85290ed6 0x31c016815b0346 0x7ec0d381b30082))) (q (q (w 0x12416282c3048a 0x6ec01b8289072e 0xcc118823b10de 0x20ec05e87ce8057) (w 0x156c13a86af091e 0xe4c3f184eb127e 0x26c3eb80110356 0x83c00584c70fd6)) (q (w 0x5c3b38035042a 0xcc118823b010e 0x7ec162812d0056 0x85c08e400b8586) (w 0x8c4161800b072e 0x91c3f2400b8066 0x1b04463856f0962 0x10743f184fb0b66)))) (q (q (q (w 0x132426584e1010e 0x16c31e809f002a 0xa240dd80690342 0x8b4005827104c2) (w 0xac01982310476 0xa2c4bd801a8017 0xcc015800b0b56 0xe40c3816e8017)) (q (w 0x21fc37382588023 0x9ac1138011002b 0xa2c045897b10fa 0x9aa00bc00b0b56) (w 0x440058227002a 0x46005826910fa 0x21c3bc82830585 0x13f2008c00b0022))) (q (q (w 0x3443904015842e 0x1f9c4e58023028a 0x13ec41a87e3002a 0x176c043809f0fda) (w 0x1fac3eb87091272 0x13340be84c90996 0xa141388017098e 0x81a00ac0110512)) (q (w 0x6e14482850076 0x177a011c08709f5 0x1e0c20e85db0956 0x21c3ba86ff03be) (w 0xa740ed8047025a 0xa1400a801b0046 0x2c00b801104e2 0x123c24980088017)))))) (q (q (q (q (q (w 0x6a4469803e8023 0x5e026800a802b 0xa840e081170121 0x2d43cf401b853a) (w 0xb0c13880b30e02 0x1e5403d81eb0dd6 0x16040a8895c8047 0x1bac117879f10ce)) (q (w 0x85410781e70052 0x1e540fb802103f6 0x94c4dd40218f22 0x840f482c30352) (w 0x71c13d85850046 0x784096806113ba 0x124c006801f0032 0x18c3cf40218f22))) (q (q (w 0x114408b895b1036 0x3b415f892f0f3a 0x263431182370382 0x8414e82a10d1e) (w 0x124c3c8878f0f1a 0x784096804d0922 0x1da400f87950f16 0xc00682b7056a)) (q (w 0x218200bc00d002e 0x1444ee402182f6 0xae04a80168047 0x15fa016c5930af5) (w 0xce14f85dd0086 0x2a017c083005d 0x242ec400b801e 0x2626684cb0fd2)))) (q (q (q (w 0x32007c86f04f9 0x177400f40358016 0x4401bc00d0016 0x275c47281088073) (w 0xfe49e86128077 0x10601a8591003d 0x8ec0dd829500a5 0x154c0d980988087)) (q (w 0x5240e480430316 0x15ec2db84088087 0xfdc2bb85c2808b 0x66c00c8293008a) (w 0x52410081bb09be 0x11611f823b01ba 0x114201802d003d 0x722016c23b0086))) (q (q (w 0x177a016c02d026e 0x9ac00f4043881a 0x4a402184d90b72 0x100c26f84e7035a) (w 0xb42c1857d080a 0xb60a480410022 0x160a022c035003d 0x352023c3c7047e)) (q (w 0x1942024c0450022 0xcd2026c047091e 0x202438587fd12e2 0x1c34404404f82c6) (w 0x13e089804f0fe6 0x83c0d381b1005d 0x14a402787e0805f 0xbc161827100a2))))) (q (q (q (q (w 0x34484812d02a6 0x1342ef887f02e2 0x11401680110916 0x101402480470926) (w 0xe42bb85850806 0xbc40b890a805f 0xbe20280390aee 0x14fc0708313074d)) (q (w 0xfa026c5650ad2 0xc0416b85490396 0xae40e44005800a 0x123c2b580450012) (w 0x20ac01385830926 0x104245804d000a 0x123c2b58009005a 0x1602285830926))) (q (q (w 0x10242c189f30391 0x246c02380dd000a 0x6d42ef80050812 0x11400881af0352) (w 0x17a002c02f02ea 0x123c2b580450012 0x142c180470926 0xbc2c181c9005e)) (q (w 0x152410988b6800b 0x124c01d843105ae 0x124020848b091e 0x1142ef800502ea) (w 0xfdc2c181c90022 0x10c10e4005800a 0x77401240278392 0x10c0de823b0bbe)))) (q (q (q (w 0x24002802704fa 0x124c2b5802d008a 0xda002c011091e 0x2600280110aea) (w 0x4400480430089 0x144a004c0050342 0x15d40af402592d2 0x5d409e40278bba)) (q (w 0x21d2016c00d0012 0xb4006802f8016 0xc641988024805b 0x19400b80ad0056) (w 0x14a4107838103ee 0x4424785df004e 0x2c0048175095e 0x7c002802d001a))) (q (q (w 0x24a002c00d0016 0x166c3fa4009806a 0x54c38e40118b2e 0x9e440489b10872) (w 0xb140968711043e 0x94c2cd80110f42 0x124c01c85850b2e 0x24002848b091e)) (q (w 0x601a800d0002 0xa82002c07703f1 0x218c3cc4007800e 0x2c01e879c8013) (w 0x6c0c24011801a 0x2c0e389d910c2 0x1f6447e81628037 0x4b4138812b0c32))))))) (q (q (q (q (q (w 0x16140768065058e 0x7433180510706 0xb0c43780190166 0x2754001800b00b2) (w 0x1e42012c0010016 0x16141c4880900ba 0x9c400583830f36 0x144163812d0586)) (q (w 0xad40c0879f0dd6 0x400e886f0166 0xd3c001800b0586 0xb6c4158723021a) (w 0x198c0f78025053e 0x21bc00c898d038a 0x166c01940038016 0x540d48299001e))) (q (q (w 0xc0fb401590de 0x644c68001002a 0x166c27840038586 0x83c104800f0bda) (w 0xeaa001c003042e 0x12441bd848d05aa 0x71c00281ed09ba 0x17424a4005897a)) (q (w 0x1baa00ac3b5020a 0x11ac0ad401d924a 0x1400a816b000e 0xa74347801b0a36) (w 0x14e41da81c7022e 0xc2ed85dd0706 0x83c0078185042a 0x743f04005842e)))) (q (q (q (w 0x219a003c023007a 0x177c2948007007a 0x8540fd800b0646 0xa7c2d08185025a) (w 0x3c002821704a2 0x19a002c05d041e 0x34c00981c700a2 0xc00282c30016)) (q (w 0x140de8020800b 0xe017800b0006 0x1e7a002c42312cd 0x1e01e800d0016) (w 0x27fc00185390009 0x16147817f0052 0x12f2007c56b045d 0x15ac17240158ad6))) (q (q (w 0x862b580a0803b 0x4a012c56b10c1 0x15ac02540138ad6 0x60008010804f) (w 0x19a008c56b0035 0xc006401b8ad6 0x34155801c8007 0xe001801e803b)) (q (w 0xa00fc00b0655 0x8a014c00d0016 0x94c00e4023806a 0x4c0de83830036) (w 0x4e02280510016 0x11402880050039 0x1600588750016 0x156c0dc865b0d49))))) (q (q (q (w 0x841c181fb125e 0xc6400482f10586 0x7c00884eb0026 0x1140288017002a) (w 0x2b4015803d0046 0xbc003848f0016 0x7a42c04007800a 0xe0c1618177125e)) (q (w 0x14400780130042 0x1140038019000a 0x12743f04005805e 0x1564357883b0916) (w 0xc4013852908a2 0x198c0e381fb004a 0xbc011802b000a 0x2c0f0812d008a))) (w 0x400140058052 0x680050016 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h76 h79 h93 h94 h95 h97 h119 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1192,Z2205,Z3392⟩,⟨(R Z348 u79 79),Z1413,Z2376,Z3759⟩,⟨(R u93 Z654 93),(R Z1795 u97 97),Z2682,(R Z3923 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2017,(R Z2963 u125 125),Z4031⟩⟩,⟨⟨(R u65 Z118 65),Z1225,Z2250,Z3489⟩,⟨Z403,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R u111 Z2462 111),Z3808⟩,⟨(R Z722 u94 94),(R u98 Z1840 98),(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨Z970,Z2054,Z3004,Z4049⟩⟩,⟨⟨(R u1 Z212 1),Z1285,(R u111 Z2303 111),Z3619⟩,⟨Z472,(R (R Z1653 u94 94) u95 95),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨Z788,Z1886,Z2794,(R Z3977 u79 79)⟩,⟨(R u93 Z1058 93),Z2097,(R (R Z3119 u123 123) u128 128),Z4109⟩⟩,⟨⟨(R Z296 u66 66),Z1369,Z2345,Z3684⟩,⟨Z569,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z2901,Z4010⟩,⟨Z1129,(R u98 Z2154 98),Z3317,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1210,(R Z2220 u123 123),Z3437⟩,⟨Z356,Z1425,(R u127 (R u111 Z2411 111) 127),Z3763⟩,⟨Z671,(R u34 Z1802 34),Z2695,(R Z3933 u76 76)⟩,⟨Z949,Z2021,Z2968,Z4036⟩⟩,⟨⟨(R u65 Z128 65),Z1231,Z2261,Z3496⟩,⟨(R u1 Z414 1),Z1520,(R u111 Z2470 111),Z3828⟩,⟨(R u31 Z738 31),Z1854,Z2753,(R Z3963 u79 79)⟩,⟨(R u82 Z998 82),Z2060,Z3017,Z4069⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),(R u111 Z2313 111),Z3639⟩,⟨Z518,(R (R Z1657 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3862⟩,⟨Z793,(R Z1900 u97 97),Z2802,Z3981⟩,⟨Z1065,Z2109,Z3194,Z4117⟩⟩,⟨⟨Z308,(R (R Z1389 u95 95) u123 123),Z2356,Z3719⟩,⟨Z588,Z1754,Z2647,Z3900⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R (R Z2910 u119 119) u128 128),Z4017⟩,⟨Z1156,(R u98 Z2161 98),Z3323,Z4148⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1214,Z2230,Z3456⟩,⟨Z369,Z1438,(R u127 (R u111 Z2422 111) 127),Z3784⟩,⟨Z694,Z1824,Z2700,(R Z3939 u76 76)⟩,⟨Z953,Z2030,Z2990,Z4041⟩⟩,⟨⟨Z146,(R u93 Z1262 93),(R Z2275 u76 76),Z3524⟩,⟨(R u65 Z443 65),(R u63 (R u31 Z1563 31) 63),Z2499,Z3832⟩,⟨Z780,Z1866,Z2768,(R Z3969 u79 79)⟩,⟨(R u82 Z1008 82),Z2067,(R (R Z3093 u59 59) u64 64),Z4073⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2329,Z3652⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),Z2597,Z3868⟩,⟨Z797,Z1905,Z2872,Z3987⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64),Z4128⟩⟩,⟨⟨Z320,Z1394,Z2365,Z3733⟩,⟨Z625,Z1778,Z2655,Z3909⟩,⟨(R u82 Z901 82),(R (R Z1983 u47 47) u55 55),(R (R Z2935 u59 59) u61 61),Z4023⟩,⟨(R Z1176 u95 95),(R (R Z2193 u47 47) u59 59),Z3335,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1218,Z2239,Z3463⟩,⟨Z382,(R u93 Z1490 93),(R (R Z2456 u47 47) u64 64),Z3801⟩,⟨Z706,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨Z963,Z2045,Z2997,Z4045⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u93 Z1273 93),(R (R Z2297 u47 47) u61 61),Z3560⟩,⟨(R u65 Z450 65),Z1606,Z2525,Z3839⟩,⟨Z784,Z1874,Z2787,(R Z3973 u79 79)⟩,⟨Z1023,Z2077,Z3112,Z4077⟩⟩,⟨⟨Z261,(R u31 Z1342 31),Z2339,Z3675⟩,⟨Z554,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3876⟩,⟨Z823,(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),Z3998⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128),Z4135⟩⟩,⟨⟨Z332,Z1404,Z2370,Z3739⟩,⟨(R Z639 u29 29),Z1789,Z2678,(R Z3918 u76 76)⟩,⟨(R u82 Z909 82),(R u111 Z2002 111),Z2958,Z4027⟩,⟨(R (R Z1181 u95 95) u119 119),Z2198,Z3368,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1198,(R u111 Z2207 111),Z3397⟩,⟨(R Z350 u79 79),Z1414,Z2377,Z3760⟩,⟨(R u93 Z663 93),(R Z1796 u97 97),Z2690,(R Z3925 u76 76)⟩,⟨Z917,Z2018,(R (R Z2964 u123 123) u125 125),Z4032⟩⟩,⟨⟨(R u65 Z125 65),Z1226,Z2252,Z3491⟩,⟨Z404,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u111 Z2463 111),Z3823⟩,⟨(R Z723 u94 94),(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3960⟩,⟨(R u18 Z981 18),Z2056,Z3013,Z4065⟩⟩,⟨⟨(R u1 Z213 1),Z1288,(R u111 Z2306 111),Z3620⟩,⟨(R (R Z507 u66 66) u76 76),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨Z789,Z1892,Z2795,(R Z3978 u79 79)⟩,⟨Z1059,Z2100,(R (R Z3120 u123 123) u128 128),Z4110⟩⟩,⟨⟨(R Z298 u66 66),Z1370,Z2348,Z3686⟩,⟨Z580,Z1746,(R Z2644 u123 123),(R Z3895 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),Z4012⟩,⟨(R u31 Z1131 31),(R u98 Z2157 98),Z3318,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,Z2223,Z3439⟩,⟨Z361,Z1427,(R u127 (R u111 Z2414 111) 127),Z3764⟩,⟨Z674,(R u34 Z1803 34),Z2696,(R Z3934 u76 76)⟩,⟨Z950,Z2025,Z2977,Z4038⟩⟩,⟨⟨(R u65 Z129 65),Z1234,Z2266,Z3500⟩,⟨(R u1 Z417 1),(R Z1521 u29 29),Z2476,Z3829⟩,⟨(R Z746 u47 47),Z1855,Z2755,(R Z3964 u79 79)⟩,⟨(R u82 Z999 82),Z2063,Z3071,Z4070⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),(R u111 Z2315 111),Z3641⟩,⟨Z519,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨Z794,(R Z1901 u97 97),Z2804,Z3982⟩,⟨(R u93 Z1069 93),(R Z2112 u97 97),Z3196,Z4122⟩⟩,⟨⟨Z309,(R (R Z1390 u95 95) u123 123),Z2358,Z3721⟩,⟨Z590,Z1763,Z2652,Z3901⟩,⟨(R u82 (R u65 Z864 65) 82),Z1959,Z2912,Z4019⟩,⟨Z1158,(R u98 Z2163 98),Z3325,Z4150⟩⟩⟩,⟨⟨⟨Z88,Z1215,Z2231,Z3458⟩,⟨Z374,(R Z1441 u76 76),(R u127 (R u111 Z2425 111) 127),Z3786⟩,⟨Z695,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨Z960,Z2031,Z2992,Z4042⟩⟩,⟨⟨Z158,Z1264,Z2276,Z3534⟩,⟨(R u65 Z446 65),(R u63 (R u31 Z1571 31) 63),Z2511,Z3833⟩,⟨Z781,Z1867,Z2781,(R Z3970 u79 79)⟩,⟨(R u82 Z1009 82),Z2070,(R (R Z3094 u59 59) u64 64),Z4074⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1329 82),Z2332,Z3661⟩,⟨Z525,(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z817,(R u34 Z1916 34),Z2878,Z3988⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),(R (R Z3200 u61 61) u64 64),Z4129⟩⟩,⟨⟨Z323,Z1397,Z2367,Z3735⟩,⟨Z627,Z1779,Z2664,Z3911⟩,⟨(R u82 Z902 82),(R (R Z1984 u47 47) u55 55),(R (R Z2938 u59 59) u61 61),Z4024⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3339,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1222,Z2241,Z3464⟩,⟨Z388,(R (R (R u93 Z1494 93) u94 94) u95 95),(R (R Z2458 u47 47) u64 64),Z3803⟩,⟨(R Z718 u94 94),(R u98 Z1836 98),Z2732,Z3946⟩,⟨Z964,Z2047,Z2998,Z4046⟩⟩,⟨⟨Z194,(R u93 Z1274 93),(R (R Z2299 u47 47) u61 61),Z3601⟩,⟨(R u65 Z452 65),(R u31 Z1611 31),(R Z2537 u97 97),Z3840⟩,⟨Z785,Z1875,Z2788,(R Z3974 u79 79)⟩,⟨(R Z1044 u29 29),Z2083,Z3113,Z4078⟩⟩,⟨⟨Z262,(R u31 Z1346 31),Z2341,Z3680⟩,⟨Z558,(R u98 Z1739 98),Z2624,Z3877⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),Z4000⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4136⟩⟩,⟨⟨Z336,Z1407,Z2371,Z3745⟩,⟨(R Z644 u29 29),Z1791,Z2679,(R (R Z3919 u76 76) u79 79)⟩,⟨(R u82 Z910 82),(R Z2007 u119 119),(R (R Z2959 u123 123) u125 125),Z4028⟩,⟨Z1182,Z2200,Z3380,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1201,(R u111 Z2209 111),Z3399⟩,⟨(R Z351 u79 79),Z1421,Z2378,Z3761⟩,⟨(R u93 Z664 93),(R Z1798 u97 97),Z2691,(R Z3929 u76 76)⟩,⟨Z938,Z2019,Z2965,Z4033⟩⟩,⟨⟨(R u65 Z126 65),Z1227,Z2255,Z3493⟩,⟨Z405,Z1516,(R u111 Z2465 111),Z3826⟩,⟨(R u31 Z727 31),Z1850,(R (R Z2750 u119 119) u125 125),(R Z3961 u79 79)⟩,⟨(R u18 Z983 18),Z2057,Z3015,Z4067⟩⟩,⟨⟨Z218,(R u18 Z1297 18),Z2309,Z3632⟩,⟨(R (R Z509 u66 66) u76 76),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z790,Z1894,Z2799,(R Z3979 u79 79)⟩,⟨(R u93 Z1063 93),Z2102,(R (R Z3122 u123 123) u128 128),Z4113⟩⟩,⟨⟨Z300,Z1375,Z2349,Z3716⟩,⟨Z581,Z1751,(R (R Z2645 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z4014⟩,⟨(R u31 Z1134 31),(R u98 Z2158 98),Z3319,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1212,Z2226,Z3445⟩,⟨Z365,Z1429,(R u127 (R u111 Z2416 111) 127),Z3765⟩,⟨Z676,(R u34 Z1810 34),Z2697,(R Z3936 u76 76)⟩,⟨Z951,Z2027,Z2978,Z4039⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R Z2271 u76 76),Z3505⟩,⟨(R u65 Z440 65),(R u63 (R u31 Z1560 31) 63),(R Z2487 u128 128),Z3830⟩,⟨Z777,Z1860,Z2757,(R Z3966 u79 79)⟩,⟨(R u82 Z1000 82),Z2064,Z3085,Z4071⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),(R u111 Z2317 111),Z3642⟩,⟨Z520,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨Z795,(R Z1903 u97 97),Z2805,Z3983⟩,⟨Z1072,(R Z2115 u97 97),Z3197,Z4124⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),Z2361,Z3722⟩,⟨Z618,Z1764,Z2653,Z3903⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),(R (R Z2933 u59 59) u61 61),Z4020⟩,⟨Z1161,Z2170,Z3327,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1216,Z2233,Z3460⟩,⟨Z377,(R Z1444 u76 76),(R u111 (R Z2430 u79 79) 111),Z3789⟩,⟨Z697,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨Z961,Z2040,Z2994,Z4043⟩⟩,⟨⟨Z159,Z1265,Z2281,Z3546⟩,⟨(R u65 Z447 65),(R u63 (R u31 Z1572 31) 63),Z2512,Z3835⟩,⟨Z782,Z1868,Z2782,(R Z3971 u79 79)⟩,⟨(R u82 Z1011 82),Z2074,(R (R Z3096 u59 59) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z239 65),(R Z1337 u94 94),Z2333,Z3665⟩,⟨Z530,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨Z818,(R u34 Z1918 34),(R (R Z2880 u55 55) u64 64),Z3994⟩,⟨(R u18 Z1093 18),(R u34 Z2126 34),(R (R Z3201 u61 61) u64 64),Z4132⟩⟩,⟨⟨Z326,Z1401,Z2368,Z3737⟩,⟨Z631,Z1780,Z2665,Z3914⟩,⟨(R u82 Z906 82),(R u111 Z1986 111),Z2947,Z4025⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3341,Z4167⟩⟩⟩,⟨⟨⟨Z113,Z1223,Z2242,Z3467⟩,⟨Z395,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3805⟩,⟨(R Z720 u94 94),(R u98 Z1837 98),Z2733,Z3951⟩,⟨Z966,Z2051,Z3001,Z4047⟩⟩,⟨⟨(R u1 Z199 1),Z1277,(R (R Z2300 u47 47) u61 61),Z3602⟩,⟨Z460,(R Z1632 u64 64),(R Z2538 u97 97),Z3848⟩,⟨Z786,Z1877,Z2789,(R Z3975 u79 79)⟩,⟨(R u93 Z1051 93),Z2093,Z3117,Z4104⟩⟩,⟨⟨(R Z273 u2 2),(R u31 Z1352 31),Z2342,Z3682⟩,⟨(R (R Z559 u76 76) u79 79),(R u98 Z1740 98),Z2636,Z3878⟩,⟨(R (R Z828 u76 76) u79 79),(R u98 Z1937 98),Z2897,Z4004⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4137⟩⟩,⟨⟨Z342,Z1410,Z2374,Z3756⟩,⟨(R u93 Z650 93),Z1792,Z2680,(R Z3921 u76 76)⟩,⟨(R u82 Z912 82),Z2011,(R (R Z2960 u123 123) u125 125),Z4029⟩,⟨Z1189,(R u111 Z2201 111),Z3384,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1203,(R u111 Z2214 111),Z3434⟩,⟨Z353,Z1424,Z2379,Z3762⟩,⟨(R Z666 u79 79),(R u34 Z1800 34),Z2693,(R Z3931 u76 76)⟩,⟨Z948,Z2020,Z2966,Z4035⟩⟩,⟨⟨(R u65 Z127 65),Z1228,Z2257,Z3495⟩,⟨Z406,Z1519,(R u111 Z2468 111),Z3827⟩,⟨(R u31 Z736 31),Z1852,(R (R Z2752 u119 119) u125 125),(R Z3962 u79 79)⟩,⟨(R u82 Z997 82),Z2059,Z3016,Z4068⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1299 18),Z2311,Z3635⟩,⟨Z512,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z792,Z1898,Z2801,(R Z3980 u79 79)⟩,⟨(R u93 Z1064 93),Z2106,Z3177,Z4115⟩⟩,⟨⟨Z307,Z1381,Z2354,Z3718⟩,⟨Z586,Z1752,(R (R Z2646 u119 119) u123 123),Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128),Z4016⟩,⟨(R u31 Z1137 31),(R u98 Z2160 98),Z3321,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,Z2229,Z3446⟩,⟨Z366,Z1433,(R u127 (R u111 Z2420 111) 127),Z3774⟩,⟨Z690,(R u34 Z1813 34),Z2699,(R Z3938 u76 76)⟩,⟨Z952,Z2028,Z2989,Z4040⟩⟩,⟨⟨Z139,(R Z1256 u29 29),(R Z2273 u76 76),Z3517⟩,⟨(R u65 Z441 65),(R u63 (R u31 Z1562 31) 63),Z2488,Z3831⟩,⟨Z778,Z1862,Z2767,(R Z3967 u79 79)⟩,⟨(R u82 Z1007 82),Z2065,(R (R Z3092 u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),(R Z2327 u125 125),Z3651⟩,⟨Z521,(R u34 (R u1 Z1668 1) 34),Z2594,Z3866⟩,⟨Z796,(R Z1904 u97 97),Z2859,Z3984⟩,⟨Z1076,Z2117,(R (R Z3198 u61 61) u64 64),Z4126⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),Z2363,Z3724⟩,⟨Z622,Z1769,Z2654,Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1982 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z4022⟩,⟨Z1167,(R (R Z2191 u47 47) u59 59),Z3328,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1217,Z2236,Z3462⟩,⟨Z378,(R Z1446 u76 76),Z2435,Z3791⟩,⟨Z701,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨Z962,Z2043,Z2995,Z4044⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u93 Z1268 93),Z2294,Z3553⟩,⟨(R u65 Z449 65),(R u63 (R u31 Z1573 31) 63),Z2513,Z3837⟩,⟨Z783,Z1872,Z2783,(R Z3972 u79 79)⟩,⟨Z1021,Z2076,Z3111,Z4076⟩⟩,⟨⟨Z249,Z1341,Z2337,Z3670⟩,⟨Z531,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z819,Z1929,(R (R Z2881 u55 55) u64 64),Z3996⟩,⟨Z1100,(R u34 Z2128 34),Z3220,Z4134⟩⟩,⟨⟨Z329,Z1402,Z2369,Z3738⟩,⟨Z633,Z1782,Z2666,Z3917⟩,⟨(R u82 Z907 82),(R u111 Z1995 111),Z2948,Z4026⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 Z2197 111),Z3342,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1224,Z2243,Z3488⟩,⟨Z402,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3806⟩,⟨(R Z721 u94 94),(R u98 Z1839 98),Z2736,Z3952⟩,⟨Z967,Z2053,Z3003,Z4048⟩⟩,⟨⟨(R u1 Z207 1),(R u93 Z1280 93),(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨Z471,Z1649,(R Z2539 u97 97),Z3854⟩,⟨Z787,Z1881,Z2793,(R Z3976 u79 79)⟩,⟨(R u93 Z1057 93),Z2096,(R (R Z3118 u123 123) u128 128),Z4107⟩⟩,⟨⟨Z287,(R u31 Z1358 31),Z2343,Z3683⟩,⟨(R (R Z560 u76 76) u79 79),(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),Z2898,Z4008⟩,⟨(R Z1126 u94 94),(R u98 Z2151 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4139⟩⟩,⟨⟨Z345,Z1412,Z2375,Z3758⟩,⟨(R u93 Z652 93),(R Z1794 u97 97),Z2681,(R Z3922 u76 76)⟩,⟨(R u82 Z914 82),Z2014,(R (R Z2961 u123 123) u125 125),Z4030⟩,⟨Z1191,(R u111 Z2203 111),Z3385,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
